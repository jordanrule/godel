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
    
    // Unfold the definition of log_entry_alive_value
    assert(lhs == ((i / buffer_size as int) % 2) == 0);
    assert(rhs == (((i + (buffer_size as int)) / buffer_size as int) % 2) == 0);
    
    // Simplify the expression for rhs
    let quotient = i / buffer_size as int;
    let remainder = i % buffer_size as int;
    
    // Since (i + buffer_size) / buffer_size = i / buffer_size + 1
    assert((i + (buffer_size as int)) / buffer_size as int == quotient + 1);
    
    // So the right-hand side becomes:
    // ((quotient + 1) % 2) == 0
    // Which is the opposite of:
    // (quotient % 2) == 0
    
    // Prove that these are not equal
    assert(lhs != rhs) by {
        // lhs is (quotient % 2) == 0
        // rhs is ((quotient + 1) % 2) == 0
        // These are equal iff quotient % 2 == 0 and (quotient + 1) % 2 == 0
        // But if quotient % 2 == 0, then (quotient + 1) % 2 == 1
        // So they cannot both be 0
        assert((quotient % 2) == 0 ==> ((quotient + 1) % 2) != 0);
        assert((quotient % 2) != 0 ==> ((quotient + 1) % 2) == 0);
    }
}


}
