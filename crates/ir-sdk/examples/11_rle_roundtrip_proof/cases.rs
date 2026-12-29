//! Execute the three original linked bodies, never their summaries.
use super::{Body, CheckedSummary, Error, FRAME, Register, Result, Variant, X86Reg};
use ir_core::ast::{Bits, Width};
use ir_eval::{Executable, Exit, memory::Ram};

pub(super) fn check(
    body: &Body,
    enc: &CheckedSummary,
    dec: &CheckedSummary,
    variant: Variant,
) -> Result<()> {
    const SP: usize = 0x4008;
    const TOKEN: u64 = 0x1234;
    let wrapper = Executable::new(body.function())?;
    let encoder = Executable::new(enc.program().original().function())?;
    let decoder = Executable::new(dec.program().original().function())?;
    let calls = &body
        .program()
        .machine_body()
        .ok_or(Error::AbiMismatch)?
        .calls;
    let reg = |ram: &Ram, r: X86Reg| ram.regs[&r.id()].low_u64();
    let run = |input: &[u8], encoded: &[u8]| -> Result<()> {
        let n = input.len();
        let mut ram = Ram {
            bytes: vec![0x5a; SP + 16],
            ..Ram::default()
        };
        ram.bytes[0x1000..0x1000 + n].copy_from_slice(input);
        ram.bytes[SP..SP + 8].copy_from_slice(&TOKEN.to_le_bytes());
        for (r, value) in [
            (X86Reg::RDI, 0x1000),
            (X86Reg::RSI, n as u64),
            (X86Reg::RDX, 0x2000),
            (X86Reg::RCX, 0x3000),
            (X86Reg::RSP, SP as u64),
            (X86Reg::RBX, 0x5555),
        ] {
            ram.regs.insert(r.id(), Bits::from_u64(Width::B64, value));
        }
        let mut machine = wrapper.start(&[])?;
        for (summary, callee) in [(enc, &encoder), (dec, &decoder)] {
            let at = summary.address();
            let site = body.call_site_to(at.pc)?;
            assert_eq!(machine.run(&mut ram, 1000)?, Exit::Call(at));
            assert_eq!(reg(&ram, X86Reg::RSP), SP as u64 - FRAME);
            let returned = callee.start(&[])?.run(&mut ram, 1_000_000)?;
            assert_eq!(returned, Exit::IndirectJump(calls[&site].resume()));
            if at == enc.address() {
                assert_eq!(reg(&ram, X86Reg::RAX), encoded.len() as u64);
                assert_eq!(&ram.bytes[0x2000..0x2000 + encoded.len()], encoded);
            }
        }
        let Exit::IndirectJump(target) = machine.run(&mut ram, 1000)? else {
            return Err("wrapper did not RET".into());
        };
        assert_eq!(target.pc, TOKEN);
        assert_eq!(reg(&ram, X86Reg::RSP), SP as u64 + 8);
        assert_eq!(reg(&ram, X86Reg::RBX), 0x5555);
        assert_eq!(&ram.bytes[0x1000..0x1000 + n], input);
        let returned = reg(&ram, X86Reg::RAX);
        if variant == Variant::Original {
            assert_eq!(returned, n as u64);
            assert_eq!(&ram.bytes[0x3000..0x3000 + n], input);
        } else {
            // With input 'A', the shifted pointer reads a count of 65.
            // An extra pair reads the 0x5a fill. A zero count emits nothing.
            let expected = match variant {
                Variant::Base => 65,
                Variant::EncodedLength => 1 + 0x5a,
                Variant::Corrupt => 0,
                Variant::Original
                | Variant::Count
                | Variant::Map
                | Variant::ReturnToken
                | Variant::Continuation
                | Variant::ReadSet
                | Variant::WriteSet
                | Variant::ShortFrame
                | Variant::StackAlias => {
                    return Err("logical control has no machine discrepancy".into());
                }
            };
            assert_eq!(returned, expected);
            assert_ne!(returned, n as u64);
            println!("{variant:?}: original linked bodies returned {returned}, expected {n}");
        }
        Ok(())
    };
    run(&[0x41], &[1, 0x41])?;
    if variant != Variant::Original {
        return Ok(());
    }
    run(&[], &[])?;
    run(&[0x41; 255], &[255, 0x41])?;
    run(&[0x41; 256], &[255, 0x41, 1, 0x41])?;
    run(&[0x41; 765], &[255, 0x41, 255, 0x41, 255, 0x41])?;
    let alternating: [u8; 256] = std::array::from_fn(|i| (i % 2) as u8);
    let pairs: Vec<_> = alternating.iter().flat_map(|&v| [1, v]).collect();
    run(&alternating, &pairs)?;
    println!(
        "two-call original-body cases: empty, single, 255, 256, 3x255 and alternating (2*N) passed"
    );
    Ok(())
}
