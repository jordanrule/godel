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
    let a = log_entry_alive_value(i, buffer_size);
    let b = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // The two values differ because one has an extra wrap-around cycle
    // i.e., (i + buffer_size) / buffer_size == i / buffer_size + 1
    // So the parity flips.
    
    assert(a == ((i / buffer_size as int) % 2 == 0));
    assert(b == (((i + (buffer_size as int)) / buffer_size as int) % 2 == 0));
    
    // Simplify the second expression
    let quotient_i = i / buffer_size as int;
    let quotient_i_plus_buffer = (i + (buffer_size as int)) / buffer_size as int;
    
    // The quotient increases by 1 due to the addition of buffer_size
    assert(quotient_i_plus_buffer == quotient_i + 1) by {
        // This is a standard property of integer division:
        // (i + n) / n == i / n + 1 if i % n < n - (n - 1) = 1
        // But more generally, we know that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // because buffer_size divides evenly
        assert((i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1);
    };
    
    // Now we know that b is based on (quotient_i + 1) % 2
    assert(b == ((quotient_i + 1) % 2 == 0));
    
    // Since a = quotient_i % 2 == 0, then b = (quotient_i + 1) % 2 != 0
    // So a != b
    assert(a != b);
}


}
