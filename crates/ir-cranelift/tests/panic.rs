use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use ir_core::{ast::Bits, text::parse};
use ir_cranelift::Native;
use ir_eval::{Event, MachineEnv};

/// A panic payload whose destructor itself panics. Dropping it inside the
/// `extern "C"` callback would abort the process.
struct Bomb {
    drops: Arc<AtomicUsize>,
    explode: bool,
}

impl Drop for Bomb {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
        if self.explode {
            panic!("payload destructor panicked");
        }
    }
}

struct Host {
    drops: Arc<AtomicUsize>,
    explode: bool,
}

impl MachineEnv for Host {
    fn event(&mut self, _: Event<'_>) -> Result<Option<Bits>, String> {
        std::panic::panic_any(Bomb {
            drops: Arc::clone(&self.drops),
            explode: self.explode,
        })
    }
}

#[test]
fn host_panic_payload_is_dropped_on_the_rust_side_without_aborting() -> Result<(), String> {
    let f = parse("fn @f() -> () {\nentry:\n write_reg[7, bv8] 42:bv8\n ret\n}")?;
    let native = Native::compile(&f)?;
    for explode in [false, true] {
        let drops = Arc::new(AtomicUsize::new(0));
        let mut host = Host {
            drops: Arc::clone(&drops),
            explode,
        };
        let outcome = native.start(&[])?.run(&mut host, 8);
        assert_eq!(outcome, Err("host panicked during native callback".into()));
        assert_eq!(drops.load(Ordering::SeqCst), 1, "payload dropped exactly once");
    }
    Ok(())
}
