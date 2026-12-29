//! The first functions of the printer, by number. `lib/decimal.md` describes
//! each one. Before them come those of the layer below, which is Bloop itself.

pub use bloop::AND;

/// The number of the first one.
const FIRST: u32 = bloop::WELL_FORMED + 1;

pub const TAIL: u32 = FIRST;
pub const SUCC: u32 = FIRST + 1;
pub const APPEND: u32 = FIRST + 2;
pub const NOT: u32 = FIRST + 3;
pub const NONEMPTY: u32 = FIRST + 4;
pub const DROP: u32 = FIRST + 5;
pub const GE10: u32 = FIRST + 6;
pub const ONES: u32 = FIRST + 7;
pub const CARRY: u32 = FIRST + 8;
pub const TOTAL: u32 = FIRST + 9;
pub const FINISH: u32 = FIRST + 10;
pub const DOUBLE: u32 = FIRST + 11;
pub const DIGITS: u32 = FIRST + 12;
pub const BYTE: u32 = FIRST + 13;
pub const TEXT: u32 = FIRST + 14;
pub const DECIMAL: u32 = FIRST + 15;
