//! How much heap memory it takes, at its peak, to check each workload or to
//! print it. Unlike the times, these numbers are the same on every run:
//!
//!     cargo bench --bench memory

mod workloads;

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use workloads::Workload;

/// The system allocator, tracking the bytes in use and their peak.
struct Counting;

static USED: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every call is passed on to the system allocator unchanged.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let used = USED.fetch_add(layout.size(), Relaxed) + layout.size();
        PEAK.fetch_max(used, Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        USED.fetch_sub(layout.size(), Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// Reports the most heap memory that `run` uses at once, on each input, with
/// its size in bits.
fn report<T>(inputs: impl IntoIterator<Item = (&'static str, usize, T)>, run: impl Fn(&T)) {
    for (name, bits, input) in inputs {
        let before = USED.load(Relaxed);
        PEAK.store(before, Relaxed);
        run(&input);
        let peak = PEAK.load(Relaxed) - before;
        println!("{name:<22} {bits:>7} bits {:>9} KB", peak / 1024);
    }
}

fn main() {
    println!("{:<22} {:>12} {:>12}", "workload", "input", "peak heap");
    let programs = |workloads: Vec<Workload>| {
        workloads.into_iter().map(|w| (w.name, w.program.len(), w.program))
    };
    report(programs(workloads::checks()), |program| bloop::check_bits(program).unwrap());
    report(programs(workloads::prints()), |program| drop(bloop_ascii::spell(program)));
    let texts = workloads::parses().into_iter().map(|(name, text)| (name, 8 * text.len(), text));
    report(texts, |text| drop(bloop_ascii::parse(text).unwrap()));
    let large = workloads::large();
    let bits = bloop::encode(&large).len();
    report([("claims_large", bits, large)], |program| drop(bloop_ascii::claims(program).unwrap()));
    let many = workloads::many_claims(100_000);
    let bits = bloop::encode(&many[1]).len();
    report([("many_claims", bits, many)], |[claims, program]| {
        bloop::check_claims(claims, program.clone()).unwrap();
    });
}
