use vstd::prelude::*;

fn main() {}

pub type NodeId = nat;
pub type LogicalLogIdx = int;

verus!{

// File: constants.rs
pub open const LOG_SIZE: usize = 512 * 1024;

// File: spec/cyclicbuffer.rs
/// the value the alive but must have for the entry to be alive, this flips on wrap around
pub open spec fn log_entry_alive_value(logical: LogicalLogIdx, buffer_size: nat) -> bool
    recommends
        buffer_size == LOG_SIZE,
{
    ((logical / buffer_size as int) % 2) == 0
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    reveal(log_entry_alive_value);
    let lhs = log_entry_alive_value(i, buffer_size);
    let rhs = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // lhs = (i / buffer_size as int) % 2
    // rhs = ((i + buffer_size as int) / buffer_size as int) % 2
    // Since (i + buffer_size) / buffer_size == i / buffer_size + 1,
    // we have: rhs = (i / buffer_size + 1) % 2 = (i / buffer_size) % 2 ^ 1
    // This means lhs != rhs when (i / buffer_size) % 2 == 0, or when (i / buffer_size) % 2 == 1.
    // More precisely, if (i / buffer_size) % 2 == 0, then lhs == 0, rhs == 1.
    // If (i / buffer_size) % 2 == 1, then lhs == 1, rhs == 0.
    // Therefore lhs != rhs always holds.

    // Let's prove this by case analysis.
    let quotient = i / buffer_size as int;
    let remainder = i % buffer_size as int;
    
    // We know that i = quotient * buffer_size + remainder, and 0 <= remainder < buffer_size
    // So, i + buffer_size = (quotient + 1) * buffer_size + remainder
    
    // Now we compute both expressions:
    // lhs = (i / buffer_size) % 2 = quotient % 2
    // rhs = ((i + buffer_size) / buffer_size) % 2 = (quotient + 1) % 2
    
    // If quotient % 2 == 0, then rhs = 1, hence lhs != rhs.
    // If quotient % 2 == 1, then rhs = 0, hence lhs != rhs.
    // Therefore, lhs != rhs always.
    
    assert(lhs == quotient % 2);
    assert(rhs == (quotient + 1) % 2);
    
    // Now we prove that quotient % 2 != (quotient + 1) % 2
    // This holds for any integer quotient.
    assert(quotient % 2 != (quotient + 1) % 2);
}


}
