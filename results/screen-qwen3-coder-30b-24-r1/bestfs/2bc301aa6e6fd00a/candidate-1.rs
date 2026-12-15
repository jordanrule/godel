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
    let left = log_entry_alive_value(i, buffer_size);
    let right = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // Unfold the definition of log_entry_alive_value
    assert(left == ((i / buffer_size as int) % 2) == 0);
    assert(right == (((i + (buffer_size as int)) / buffer_size as int) % 2) == 0);

    // Simplify the right-hand side expression
    let shifted_i = i + (buffer_size as int);
    let quotient_shifted = shifted_i / buffer_size as int;
    let quotient_original = i / buffer_size as int;
    
    // Use the property that (i + buffer_size) / buffer_size = i / buffer_size + 1
    assert(quotient_shifted == quotient_original + 1);
    
    // Now we can rewrite the right-hand side
    assert(right == ((quotient_original + 1) % 2) == 0);
    
    // Since (a + 1) % 2 != a % 2 for any integer a, we conclude:
    assert(left != right);
}


}
