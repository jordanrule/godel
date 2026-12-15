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
    
    let offset = buffer_size as int;
    let val1 = log_entry_alive_value(i, buffer_size);
    let val2 = log_entry_alive_value(i + offset, buffer_size);
    
    // Case analysis based on whether i / buffer_size is even or odd
    assert(val1 == ((i / offset) % 2) == 0);
    assert(val2 == (((i + offset) / offset) % 2) == 0);
    
    // Simplify the second expression:
    // (i + buffer_size) / buffer_size = i / buffer_size + 1
    let q1 = i / offset;
    let q2 = (i + offset) / offset;
    assert(q2 == q1 + 1);
    
    // So we're comparing:
    // val1 = (q1 % 2) == 0
    // val2 = (q2 % 2) == 0
    // Since q2 = q1 + 1, we know that:
    // if q1 is even, then q2 is odd, so (q1 % 2) == 0 but (q2 % 2) == 1
    // if q1 is odd, then q2 is even, so (q1 % 2) == 1 but (q2 % 2) == 0
    
    assert((q1 % 2) != (q2 % 2));
    assert(val1 != val2);
}


}
