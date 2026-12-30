//! Counts the heap memory in use, and reports the most at once.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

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

    /// The system can make a large block larger without having both, so this doesn't count
    /// them both. By default, this would be an `alloc`, a copy, and a `dealloc`.
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let used = USED.fetch_add(size, Relaxed) + size - layout.size();
        PEAK.fetch_max(used, Relaxed);
        USED.fetch_sub(layout.size(), Relaxed);
        unsafe { System.realloc(ptr, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// Reports the most heap memory that `run` uses at once, on each input, with
/// its size in bits.
#[allow(dead_code)]
pub fn report<T>(inputs: impl IntoIterator<Item = (&'static str, usize, T)>, mut run: impl FnMut(&T)) {
    for (name, bits, input) in inputs {
        let before = USED.load(Relaxed);
        PEAK.store(before, Relaxed);
        run(&input);
        let peak = PEAK.load(Relaxed) - before;
        println!("{name:<22} {bits:>7} bits {:>9} KB", peak / 1024);
    }
}

/// The most heap memory that `run` uses at once, in bytes.
#[allow(dead_code)]
pub fn of(run: impl FnOnce()) -> usize {
    let before = USED.load(Relaxed);
    PEAK.store(before, Relaxed);
    run();
    PEAK.load(Relaxed) - before
}
