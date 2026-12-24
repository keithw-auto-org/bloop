//! How much heap memory the checker uses at its peak on each workload. Unlike
//! the times, these numbers are the same on every run:
//!
//!     cargo bench --bench memory

mod workloads;

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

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

fn main() {
    println!("{:<22} {:>12} {:>12}", "workload", "program", "peak heap");
    for w in workloads::all() {
        let before = USED.load(Relaxed);
        PEAK.store(before, Relaxed);
        bloop::check_bits(&w.program).unwrap();
        let peak = PEAK.load(Relaxed) - before;
        println!("{:<22} {:>7} bits {:>9} KB", w.name, w.program.len(), peak / 1024);
    }
}
