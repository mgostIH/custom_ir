use ir_core::{
    ast::{
        Access, Binary, Binding, Bits, Block, BlockId, Edge, Endian, Function, Inst, Op, Operand,
        Term, Unary, ValueId, Width,
    },
    text::parse,
};
use ir_cranelift::{
    CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, Native, compile_object_with,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use std::{
    cell::Cell,
    sync::atomic::{AtomicUsize, Ordering},
};

fn make_bits(width: u16, words: &[u64]) -> Bits {
    let mut bytes = Vec::with_capacity(words.len() * 8);
    for w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    Bits::from_le_bytes(Width::new(width).expect("width"), &bytes)
}

#[derive(Default)]
struct CountingHost<'m> {
    ram: Ram,
    regions: Vec<FastRegion<'m>>,
    backing: Option<(u64, &'m [Cell<u8>])>,
    callbacks: AtomicUsize,
}

impl<'m> MachineEnv for CountingHost<'m> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        self.callbacks.fetch_add(1, Ordering::Relaxed);
        if let Some((base, slice)) = self.backing {
            match event {
                Event::ReadMem(addr, access) => {
                    let len = usize::from(access.width.bits() / 8);
                    let off = usize::try_from(addr.wrapping_sub(base)).ok();
                    if let Some(off) = off
                        && addr >= base
                        && off.checked_add(len).is_some_and(|e| e <= slice.len())
                    {
                        let mut bytes: Vec<u8> = slice[off..off + len].iter().map(Cell::get).collect();
                        if access.endian == Endian::Big {
                            bytes.reverse();
                        }
                        return Ok(Some(Bits::from_le_bytes(access.width, &bytes)));
                    }
                    return Err(format!("unmapped read {addr:#x} len={len}"));
                }
                Event::WriteMem(addr, access, value) => {
                    let len = usize::from(access.width.bits() / 8);
                    let off = usize::try_from(addr.wrapping_sub(base)).ok();
                    if let Some(off) = off
                        && addr >= base
                        && off.checked_add(len).is_some_and(|e| e <= slice.len())
                    {
                        let mut bytes = value.to_le_bytes();
                        bytes.resize(len, 0);
                        if access.endian == Endian::Big {
                            bytes.reverse();
                        }
                        for (cell, b) in slice[off..off + len].iter().zip(bytes) {
                            cell.set(b);
                        }
                        return Ok(None);
                    }
                    return Err(format!("unmapped write {addr:#x} len={len}"));
                }
                Event::ReadReg(..)
                | Event::WriteReg(..)
                | Event::ReadInput(..)
                | Event::Trap(_)
                | Event::Barrier(_)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..) => {}
            }
        }
        self.ram.event(event)
    }
}

impl<'m> FastMemoryEnv<'m> for CountingHost<'m> {
    fn fast_regions(&self) -> &[FastRegion<'m>] {
        &self.regions
    }
}

fn check_pure_parity(f: &Function, args: &[Bits], label: &str) {
    let interp = Executable::new(f).unwrap_or_else(|e| panic!("{label}: interp new: {e}"));
    let native = Native::compile(f).unwrap_or_else(|e| panic!("{label}: compile: {e}"));
    let mut ih = CountingHost::default();
    let mut nh = CountingHost::default();
    let expected = interp
        .start(args)
        .expect("interp start")
        .run(&mut ih, 1024)
        .unwrap_or_else(|e| panic!("{label}: interp run: {e}"));
    let actual = native
        .start(args)
        .expect("native start")
        .run(&mut nh, 1024)
        .unwrap_or_else(|e| panic!("{label}: native run: {e}"));
    assert_eq!(actual, expected, "{label}: mismatch for args={args:?}");
    // Pure callback fallbacks do not emit `MachineEnv::event`; native-classification
    // coverage is enforced by `ops::tests`.
    assert_eq!(
        nh.callbacks.load(Ordering::Relaxed),
        0,
        "{label}: expected 0 host events for pure/SIMD op"
    );
}

#[test]
fn wide_extract_concat_and_odd_widths_match_interpreter() {
    let widths = [72u16, 96, 128, 130, 136, 160, 192, 208, 224, 256];
    let sample_words = [
        0x0123_4567_89ab_cdef,
        0xfedc_ba98_7654_3210,
        0xdead_beef_cafe_babe,
        0x8000_0000_0000_0001,
    ];
    for &w in &widths {
        let wt = Width::new(w).expect("w");
        let a = make_bits(w, &sample_words);
        let b = make_bits(w, &[sample_words[2], sample_words[3], sample_words[0], sample_words[1]]);
        // Concat two halves summing to w
        let lo_w = w / 2;
        let hi_w = w - lo_w;
        let lo_t = Width::new(lo_w).expect("lo");
        let hi_t = Width::new(hi_w).expect("hi");
        let f_cat = Function {
            name: format!("cat_{w}"),
            params: vec![
                Binding { id: ValueId(0), width: hi_t },
                Binding { id: ValueId(1), width: lo_t },
            ],
            returns: vec![wt],
            blocks: vec![Block {
                params: vec![],
                insts: vec![Inst {
                    results: vec![Binding { id: ValueId(2), width: wt }],
                    op: Op::Concat,
                    args: vec![Operand::Value(ValueId(0)), Operand::Value(ValueId(1))],
                }],
                term: Term::Return(vec![Operand::Value(ValueId(2))]),
            }],
        };
        check_pure_parity(
            &f_cat,
            &[make_bits(hi_w, &sample_words[1..]), make_bits(lo_w, &sample_words)],
            &format!("concat_{w}"),
        );

        // Extract across limb boundaries into 1, 8, 32, 64, and (if fits) 128 bits.
        for &(lo, out_w) in &[(0u16, 1u16), (63, 1), (63, 8), (39, 32), (8, 64), (w - 1, 1)] {
            if lo + out_w > w {
                continue;
            }
            let ot = Width::new(out_w).expect("out");
            let f_ext = Function {
                name: format!("ext_{w}_{lo}_{out_w}"),
                params: vec![Binding { id: ValueId(0), width: wt }],
                returns: vec![ot],
                blocks: vec![Block {
                    params: vec![],
                    insts: vec![Inst {
                        results: vec![Binding { id: ValueId(1), width: ot }],
                        op: Op::Extract { lo, width: ot },
                        args: vec![Operand::Value(ValueId(0))],
                    }],
                    term: Term::Return(vec![Operand::Value(ValueId(1))]),
                }],
            };
            check_pure_parity(&f_ext, std::slice::from_ref(&a), &format!("ext_{w}_{lo}_{out_w}"));
        }

        // Not, And, Or, Xor, Add, Sub, Eq, Ne, Select, Trunc
        for op in [
            Binary::And,
            Binary::Or,
            Binary::Xor,
            Binary::Add,
            Binary::Sub,
            Binary::Eq,
            Binary::Ne,
        ] {
            let rw = if op.is_comparison() { Width::B1 } else { wt };
            let f = Function {
                name: format!("bin_{w}_{op:?}"),
                params: vec![
                    Binding { id: ValueId(0), width: wt },
                    Binding { id: ValueId(1), width: wt },
                ],
                returns: vec![rw],
                blocks: vec![Block {
                    params: vec![],
                    insts: vec![Inst {
                        results: vec![Binding { id: ValueId(2), width: rw }],
                        op: Op::Binary(op),
                        args: vec![Operand::Value(ValueId(0)), Operand::Value(ValueId(1))],
                    }],
                    term: Term::Return(vec![Operand::Value(ValueId(2))]),
                }],
            };
            check_pure_parity(&f, &[a.clone(), b.clone()], &format!("bin_{w}_{op:?}"));
            check_pure_parity(&f, &[a.clone(), a.clone()], &format!("bin_eq_{w}_{op:?}"));
        }

        let f_not = Function {
            name: format!("not_{w}"),
            params: vec![Binding { id: ValueId(0), width: wt }],
            returns: vec![wt],
            blocks: vec![Block {
                params: vec![],
                insts: vec![Inst {
                    results: vec![Binding { id: ValueId(1), width: wt }],
                    op: Op::Unary(Unary::Not),
                    args: vec![Operand::Value(ValueId(0))],
                }],
                term: Term::Return(vec![Operand::Value(ValueId(1))]),
            }],
        };
        check_pure_parity(&f_not, std::slice::from_ref(&a), &format!("not_{w}"));

        // Select on wide values (true and false arms).
        let f_sel = Function {
            name: format!("sel_{w}"),
            params: vec![
                Binding { id: ValueId(0), width: Width::B1 },
                Binding { id: ValueId(1), width: wt },
                Binding { id: ValueId(2), width: wt },
            ],
            returns: vec![wt],
            blocks: vec![Block {
                params: vec![],
                insts: vec![Inst {
                    results: vec![Binding { id: ValueId(3), width: wt }],
                    op: Op::Select,
                    args: vec![
                        Operand::Value(ValueId(0)),
                        Operand::Value(ValueId(1)),
                        Operand::Value(ValueId(2)),
                    ],
                }],
                term: Term::Return(vec![Operand::Value(ValueId(3))]),
            }],
        };
        check_pure_parity(&f_sel, &[Bits::from_u64(Width::B1, 1), a.clone(), b.clone()], &format!("sel_t_{w}"));
        check_pure_parity(&f_sel, &[Bits::from_u64(Width::B1, 0), a.clone(), b.clone()], &format!("sel_f_{w}"));

        // Trunc from w down to w - 9 and to 32.
        for &tw in &[w - 9, 32] {
            let tt = Width::new(tw).expect("trunc width");
            let f_tr = Function {
                name: format!("trunc_{w}_{tw}"),
                params: vec![Binding { id: ValueId(0), width: wt }],
                returns: vec![tt],
                blocks: vec![Block {
                    params: vec![],
                    insts: vec![Inst {
                        results: vec![Binding { id: ValueId(1), width: tt }],
                        op: Op::Trunc(tt),
                        args: vec![Operand::Value(ValueId(0))],
                    }],
                    term: Term::Return(vec![Operand::Value(ValueId(1))]),
                }],
            };
            check_pure_parity(&f_tr, std::slice::from_ref(&a), &format!("trunc_{w}_{tw}"));
        }

        // Shifts including exact oversized counts (count == w - 1, w, 64, 128, > u64::MAX).
        for shift_op in [Binary::Shl, Binary::LShr, Binary::AShr] {
            let f_sh = Function {
                name: format!("sh_{w}_{shift_op:?}"),
                params: vec![
                    Binding { id: ValueId(0), width: wt },
                    Binding { id: ValueId(1), width: wt },
                ],
                returns: vec![wt],
                blocks: vec![Block {
                    params: vec![],
                    insts: vec![Inst {
                        results: vec![Binding { id: ValueId(2), width: wt }],
                        op: Op::Binary(shift_op),
                        args: vec![Operand::Value(ValueId(0)), Operand::Value(ValueId(1))],
                    }],
                    term: Term::Return(vec![Operand::Value(ValueId(2))]),
                }],
            };
            for &cnt in &[0u64, 1, 7, 63, 64, 65, u64::from(w - 1), u64::from(w), 128, 300] {
                check_pure_parity(
                    &f_sh,
                    &[a.clone(), make_bits(w, &[cnt, 0, 0, 0])],
                    &format!("sh_{w}_{shift_op:?}_{cnt}"),
                );
            }
            check_pure_parity(
                &f_sh,
                &[a.clone(), make_bits(w, &[0, 1, 0, 0])],
                &format!("sh_{w}_{shift_op:?}_hi"),
            );
        }

        // ZExt & SExt from w - 5 -> w and w -> 256.
        let src_w = Width::new(w - 5).expect("src");
        for signed in [false, true] {
            let op = if signed { Op::SExt(wt) } else { Op::ZExt(wt) };
            let f_ext = Function {
                name: format!("ext_s_{signed}_{w}"),
                params: vec![Binding { id: ValueId(0), width: src_w }],
                returns: vec![wt],
                blocks: vec![Block {
                    params: vec![],
                    insts: vec![Inst {
                        results: vec![Binding { id: ValueId(1), width: wt }],
                        op,
                        args: vec![Operand::Value(ValueId(0))],
                    }],
                    term: Term::Return(vec![Operand::Value(ValueId(1))]),
                }],
            };
            check_pure_parity(
                &f_ext,
                &[make_bits(w - 5, &[u64::MAX, u64::MAX, u64::MAX, u64::MAX])],
                &format!("ext_neg_{signed}_{w}"),
            );
        }
    }
}

#[test]
fn lane_map_and_byte_select_all_256_indices_match_interpreter() {
    let ops = [
        Binary::Add,
        Binary::Sub,
        Binary::Mul,
        Binary::UDiv,
        Binary::URem,
        Binary::SDiv,
        Binary::SRem,
        Binary::And,
        Binary::Or,
        Binary::Xor,
        Binary::Shl,
        Binary::LShr,
        Binary::AShr,
        Binary::Rol,
        Binary::Ror,
    ];
    let va_words = [
        0x807f_0100_fffe_1234,
        0x00ff_7fff_8000_0001,
        0x55aa_33cc_0f0f_f0f0,
        0xffff_ffff_0000_0000,
    ];
    let vb_words = [
        0x0102_0304_0508_1040,
        0x7fff_8000_0001_00ff,
        0x0001_0002_0007_0040,
        0x0000_003f_0000_0040,
    ];
    // Include sub-64-bit multi-lane width (bv24 with bv8 lanes).
    for &total in &[24u16, 64, 128, 256] {
        let wt = Width::new(total).expect("wt");
        let va = make_bits(total, &va_words);
        let vb = make_bits(total, &vb_words);
        for &lane in &[8u16, 16, 32, 64] {
            if !total.is_multiple_of(lane) {
                continue;
            }
            let lt = Width::new(lane).expect("lane");
            for op in ops {
                let f = Function {
                    name: format!("lm_{total}_{lane}_{op:?}"),
                    params: vec![
                        Binding { id: ValueId(0), width: wt },
                        Binding { id: ValueId(1), width: wt },
                    ],
                    returns: vec![wt],
                    blocks: vec![Block {
                        params: vec![],
                        insts: vec![Inst {
                            results: vec![Binding { id: ValueId(2), width: wt }],
                            op: Op::LaneMap { lane: lt, op },
                            args: vec![Operand::Value(ValueId(0)), Operand::Value(ValueId(1))],
                        }],
                        term: Term::Return(vec![Operand::Value(ValueId(2))]),
                    }],
                };
                check_pure_parity(&f, &[va.clone(), vb.clone()], &format!("lm_{total}_{lane}_{op:?}"));
            }
        }
    }

    // Test every single ByteSelect index value 0x00..=0xff against ir-eval.
    let w128 = Width::new(128).expect("128");
    let f_bs = Function {
        name: "bs128".into(),
        params: vec![
            Binding { id: ValueId(0), width: w128 },
            Binding { id: ValueId(1), width: w128 },
        ],
        returns: vec![w128],
        blocks: vec![Block {
            params: vec![],
            insts: vec![Inst {
                results: vec![Binding { id: ValueId(2), width: w128 }],
                op: Op::ByteSelect,
                args: vec![Operand::Value(ValueId(0)), Operand::Value(ValueId(1))],
            }],
            term: Term::Return(vec![Operand::Value(ValueId(2))]),
        }],
    };
    let table_bytes: Vec<u8> = (0..16u8).map(|i| 0xa0 + i).collect();
    let table = Bits::from_le_bytes(w128, &table_bytes);
    for chunk in 0..16u8 {
        let idx_bytes: Vec<u8> = (0..16u8).map(|i| chunk * 16 + i).collect();
        let idx = Bits::from_le_bytes(w128, &idx_bytes);
        check_pure_parity(&f_bs, &[table.clone(), idx], &format!("bs128_{chunk}"));
    }
}

#[test]
fn fast_memory_wide_16_32_bytes_unaligned_endian_and_boundary() {
    let base: u64 = 0x10_0000;
    for &(bits_w, endian) in &[
        (128u16, Endian::Little),
        (128, Endian::Big),
        (256, Endian::Little),
        (256, Endian::Big),
    ] {
        let wt = Width::new(bits_w).expect("w");
        let nbytes = usize::from(bits_w / 8);
        let acc = Access { width: wt, endian, align: 1 };
        let f = Function {
            name: format!("wide_mem_{bits_w}_{endian:?}"),
            params: vec![
                Binding { id: ValueId(0), width: Width::B64 },
                Binding { id: ValueId(1), width: Width::B64 },
            ],
            returns: vec![wt],
            blocks: vec![Block {
                params: vec![],
                insts: vec![
                    Inst {
                        results: vec![Binding { id: ValueId(2), width: wt }],
                        op: Op::ReadMem(acc),
                        args: vec![Operand::Value(ValueId(0))],
                    },
                    Inst {
                        results: vec![],
                        op: Op::WriteMem(acc),
                        args: vec![Operand::Value(ValueId(1)), Operand::Value(ValueId(2))],
                    },
                ],
                term: Term::Return(vec![Operand::Value(ValueId(2))]),
            }],
        };
        let native = Native::compile_with(&f, CompileOptions { fast_regions: 1 }).expect("compile");
        let interp = Executable::new(&f).expect("interp");
        let initial: Vec<Cell<u8>> = (0..96u8).map(|i| Cell::new(i.wrapping_mul(3).wrapping_add(7))).collect();
        let expected_mem: Vec<Cell<u8>> = initial.clone();

        // Hit path: align=1 unaligned offset 3 -> offset 35, strictly inside 96-byte window.
        let src = Bits::from_u64(Width::B64, base + 3);
        let dst = Bits::from_u64(Width::B64, base + 35);
        let mut nh = CountingHost {
            backing: Some((base, &initial)),
            regions: vec![FastRegion::writable(base, &initial, FastAlignment::AccessAlign)],
            ..Default::default()
        };
        let mut ih = CountingHost {
            backing: Some((base, &expected_mem)),
            ..Default::default()
        };
        let actual = native.start(&[src.clone(), dst.clone()]).expect("n start").run_fast(&mut nh, 16).expect("n run");
        let expected = interp.start(&[src.clone(), dst.clone()]).expect("i start").run(&mut ih, 16).expect("i run");
        assert_eq!(actual, expected, "hit {bits_w} {endian:?}");
        assert_eq!(nh.callbacks.load(Ordering::Relaxed), 0, "align=1 hit must use 0 callbacks");
        assert_eq!(
            initial.iter().map(Cell::get).collect::<Vec<_>>(),
            expected_mem.iter().map(Cell::get).collect::<Vec<_>>(),
            "hit memory {bits_w} {endian:?}"
        );

        // NaturalOnly forces slow-path callback for unaligned address, matching exact trace.
        let mut nh_nat = CountingHost {
            backing: Some((base, &initial)),
            regions: vec![FastRegion::writable(base, &initial, FastAlignment::NaturalOnly)],
            ..Default::default()
        };
        let nat_out = native
            .start(&[src.clone(), dst.clone()])
            .expect("nat start")
            .run_fast(&mut nh_nat, 16)
            .expect("nat run");
        assert_eq!(nat_out, expected, "natural miss {bits_w} {endian:?}");
        assert_eq!(
            nh_nat.callbacks.load(Ordering::Relaxed),
            2,
            "expected read+write miss callbacks"
        );

        // Boundary straddle by 1 byte: must fail via single miss callback without partial store!
        let straddle = Bits::from_u64(Width::B64, base + (96 - nbytes + 1) as u64);
        let snap: Vec<u8> = initial.iter().map(Cell::get).collect();
        let mut nh_oob = CountingHost {
            backing: Some((base, &initial)),
            regions: vec![FastRegion::writable(base, &initial, FastAlignment::AccessAlign)],
            ..Default::default()
        };
        let err = native
            .start(&[src, straddle])
            .expect("oob start")
            .run_fast(&mut nh_oob, 16)
            .expect_err("straddling write must fail");
        assert!(err.contains("unmapped write"), "{err}");
        assert_eq!(nh_oob.callbacks.load(Ordering::Relaxed), 1, "single miss callback");
        assert_eq!(initial.iter().map(Cell::get).collect::<Vec<_>>(), snap, "no partial store");
    }
}

#[test]
fn hot_avx2_integer_loop_executes_with_zero_callbacks_and_aot_emits() {
    let f = parse(
        "fn @avx2_xor_loop(%dst: bv64, %src: bv64, %n: bv64, %mask: bv256) -> bv256 {
        entry:
            jump loop(%dst, %src, %n, 0:bv256)
        loop(%d: bv64, %s: bv64, %k: bv64, %acc: bv256):
            %done: bv1 = eq %k, 0:bv64
            br_if %done, exit(%acc), body
        body:
            %v: bv256 = read_mem[bv256, le, align=1] %s
            %x: bv256 = xor %v, %mask
            %sum: bv256 = lane_map[bv32, add] %acc, %x
            write_mem[bv256, le, align=1] %d, %sum
            %d2: bv64 = add %d, 32:bv64
            %s2: bv64 = add %s, 32:bv64
            %k2: bv64 = sub %k, 1:bv64
            jump loop(%d2, %s2, %k2, %sum)
        exit(%out: bv256):
            ret %out
        }",
    )
    .expect("parse avx2 loop");
    let obj = compile_object_with(&f, CompileOptions { fast_regions: 1 }).expect("AOT emit");
    assert!(!obj.is_empty());

    let base: u64 = 0x20_0000;
    let buf_n: Vec<Cell<u8>> = (0..512).map(|i| Cell::new((i as u8).wrapping_mul(7))).collect();
    let buf_i: Vec<Cell<u8>> = buf_n.clone();
    let mask = make_bits(256, &[0x1122_3344, 0x5566_7788, 0x99aa_bbcc, 0xddee_ff00]);
    let args = [
        Bits::from_u64(Width::B64, base + 129), // unaligned align=1 destination
        Bits::from_u64(Width::B64, base + 1),   // unaligned align=1 source
        Bits::from_u64(Width::B64, 4),
        mask,
    ];
    let native = Native::compile_with(&f, CompileOptions { fast_regions: 1 }).expect("compile");
    let interp = Executable::new(&f).expect("interp");
    let mut nh = CountingHost {
        backing: Some((base, &buf_n)),
        regions: vec![FastRegion::writable(base, &buf_n, FastAlignment::AccessAlign)],
        ..Default::default()
    };
    let mut ih = CountingHost {
        backing: Some((base, &buf_i)),
        ..Default::default()
    };
    let actual = native.start(&args).expect("ns").run_fast(&mut nh, 1024).expect("nr");
    let expected = interp.start(&args).expect("is").run(&mut ih, 1024).expect("ir");
    assert_eq!(actual, expected);
    assert!(matches!(actual, Exit::Return(_)));
    assert_eq!(nh.callbacks.load(Ordering::Relaxed), 0, "hot AVX2 loop must have 0 callbacks");
    assert_eq!(
        buf_n.iter().map(Cell::get).collect::<Vec<_>>(),
        buf_i.iter().map(Cell::get).collect::<Vec<_>>()
    );
}

#[test]
fn block_param_limit_accounts_for_hidden_fuel_param() {
    let params: Vec<Binding> = (0..u16::MAX as u32)
        .map(|i| Binding { id: ValueId(i), width: Width::B64 })
        .collect();
    let f = Function {
        name: "many_params".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![
            Block {
                params: vec![],
                insts: vec![],
                term: Term::Jump(Edge {
                    block: BlockId(1),
                    args: vec![Operand::Imm(Bits::from_u64(Width::B64, 0)); u16::MAX as usize],
                }),
            },
            Block {
                params,
                insts: vec![],
                term: Term::Return(vec![]),
            },
        ],
    };
    // `u16::MAX` visible limbs leave index `u16::MAX` for the hidden fuel parameter (accepted).
    assert!(
        Native::compile(&f).is_ok(),
        "u16::MAX visible limbs + fuel at index u16::MAX must compile"
    );
    // `u16::MAX + 1` visible limbs must be rejected cleanly.
    let mut too_many = f;
    too_many.blocks[1].params.push(Binding {
        id: ValueId(u16::MAX as u32),
        width: Width::B64,
    });
    if let Term::Jump(edge) = &mut too_many.blocks[0].term {
        edge.args.push(Operand::Imm(Bits::from_u64(Width::B64, 0)));
    }
    let Err(err) = Native::compile(&too_many) else {
        panic!("u16::MAX + 1 visible limbs must be rejected");
    };
    assert!(err.contains("too many block parameter limbs"), "{err}");
}
