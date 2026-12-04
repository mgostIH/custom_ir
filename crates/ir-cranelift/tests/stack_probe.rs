//! A verified function whose native frame spans many pages. Each loaded word is
//! reread from its frame cell right after its load callback; the read cannot move
//! past later callbacks, so every such CLIF value is live across all of them and
//! Cranelift spills it to its own frame, which the prologue must probe page by page.
use ir_core::{
    ast::{Bits, Function, Width},
    text::parse,
};
use ir_cranelift::Native;
use ir_eval::{Executable, Exit, memory::Ram};

/// 2304 live 64-bit spills: at least 18 KiB of native frame, beyond four 4 KiB pages.
const WORDS: u64 = 2304;
const BASE: u64 = 0x1_0000;

fn word(i: u64) -> u64 {
    (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn function() -> Result<Function, String> {
    let mut text = String::from("fn @frame(%base: bv64) -> bv64 {\nentry:\n");
    for i in 0..WORDS {
        text += &format!(
            "    %a{i}: bv64 = add %base, {}:bv64\n    %v{i}: bv64 = read_mem[bv64, le, align=8] %a{i}\n    \
             %w{i}: bv64 = add %v{i}, {i}:bv64\n",
            8 * i
        );
    }
    // Sum in reverse so the first word is live across every later load.
    text += &format!("    %s{}: bv64 = add %w{}, 0:bv64\n", WORDS - 1, WORDS - 1);
    for i in (0..WORDS - 1).rev() {
        text += &format!("    %s{i}: bv64 = add %s{}, %w{i}\n", i + 1);
    }
    text += "    ret %s0\n}";
    parse(&text)
}

#[test]
fn multi_page_native_frame_runs_with_inline_stack_probes() -> Result<(), String> {
    let f = function()?;
    let ram = || Ram { base: BASE, bytes: (0..WORDS).flat_map(|i| word(i).to_le_bytes()).collect(), ..Ram::default() };
    let args = [Bits::from_u64(Width::B64, BASE)];
    let sum = (0..WORDS).map(|i| word(i).wrapping_add(i)).fold(0, u64::wrapping_add);
    let expected = Exit::Return(vec![Bits::from_u64(Width::B64, sum)]);
    // The interpreter's fuel counts steps; native fuel counts entered blocks.
    let interpreted = Executable::new(&f)?.start(&args)?.run(&mut ram(), 8 * WORDS as usize)?;
    assert_eq!(interpreted, expected);
    // A modest dedicated stack: the frame is a large share of it, not a rounding error.
    let native = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || -> Result<Exit, String> {
            let native = Native::compile(&f)?;
            let mut machine = native.start(&args)?;
            machine.run(&mut ram(), 1)
        })
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "native frame thread panicked".to_owned())??;
    assert_eq!(native, expected);
    Ok(())
}

/// The same body, as host code: the prologue probes one page at a time (no
/// `__cranelift_probestack` call) before reserving a frame of several pages.
#[cfg(target_arch = "x86_64")]
#[test]
fn x86_64_prologue_probes_each_page_of_the_frame() -> Result<(), String> {
    use object::{Object, ObjectSection};
    let object = ir_cranelift::compile_object(&function()?)?;
    let file = object::File::parse(&*object).map_err(|e| e.to_string())?;
    let text = file.section_by_name(".text").ok_or("missing .text")?.data().map_err(|e| e.to_string())?;
    // `sub rsp, imm32`: the probe step and the frame reservation.
    let reservations: Vec<u32> = text.windows(7)
        .filter(|w| w[..3] == [0x48, 0x81, 0xec])
        .map(|w| u32::from_le_bytes([w[3], w[4], w[5], w[6]]))
        .collect();
    assert!(reservations.contains(&0x1000), "no page-sized probe step: {reservations:x?}");
    assert!(reservations.iter().any(|&frame| frame >= 4 * 0x1000), "no multi-page frame: {reservations:x?}");
    Ok(())
}
