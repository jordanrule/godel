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
    let logical1 = i;
    let logical2 = i + offset;
    
    // The key insight is that adding buffer_size flips the parity of the quotient
    // (logical / buffer_size) % 2
    
    // Case analysis on whether logical1 / buffer_size is even or odd
    assert(logical1 / offset == logical2 / offset);
    assert((logical1 / offset) % 2 == (logical2 / offset) % 2);
    
    // But we need to examine what happens when we add offset to logical1
    let q1 = logical1 / offset;
    let q2 = logical2 / offset;
    
    // Since logical2 = logical1 + offset, we have:
    // q2 = (logical1 + offset) / offset = logical1 / offset + 1
    assert(q2 == q1 + 1);
    
    // Now check the parity:
    // If q1 is even, then q2 = q1 + 1 is odd, so (q1 % 2) != (q2 % 2)
    // If q1 is odd, then q2 = q1 + 1 is even, so (q1 % 2) != (q2 % 2)
    // Therefore, (q1 % 2) != (q2 % 2) always holds.
    
    assert(q1 % 2 != q2 % 2);
    
    // This means that:
    // (logical1 / buffer_size) % 2 != (logical2 / buffer_size) % 2
    // Which is exactly what we want to prove.
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
