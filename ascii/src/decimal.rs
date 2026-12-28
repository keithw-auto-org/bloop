//! The first functions of the printer, by number. `lib/decimal.md` describes
//! each one. Before them come the two that every layer starts with.

pub use bloop::AND;

pub const TAIL: u32 = 2;
pub const SUCC: u32 = 3;
pub const APPEND: u32 = 4;
pub const NOT: u32 = 5;
pub const NONEMPTY: u32 = 6;
pub const DROP: u32 = 7;
pub const GE10: u32 = 8;
pub const ONES: u32 = 9;
pub const CARRY: u32 = 10;
pub const TOTAL: u32 = 11;
pub const FINISH: u32 = 12;
pub const DOUBLE: u32 = 13;
pub const DIGITS: u32 = 14;
pub const BYTE: u32 = 15;
pub const TEXT: u32 = 16;
pub const DECIMAL: u32 = 17;
