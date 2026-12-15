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
    
    // The key insight is that adding buffer_size to logical index
    // changes the quotient when divided by buffer_size, which flips the parity
    // of the quotient, thus flipping the result of the modulo operation.
    
    // Case analysis on whether i is divisible by buffer_size
    assert(logical1 / offset == logical2 / offset - 1);
    
    // We know that (logical1 / offset) % 2 == (logical2 / offset) % 2 XOR 1
    // because (logical2 / offset) = (logical1 / offset) + 1
    
    // Now we can compute both expressions:
    let q1 = logical1 / offset;
    let q2 = logical2 / offset;
    
    // By properties of integer division:
    assert(q2 == q1 + 1);
    
    // Now consider the parity of these quotients:
    let p1 = q1 % 2;
    let p2 = q2 % 2;
    
    // Since q2 = q1 + 1, we have:
    assert(p2 == (p1 + 1) % 2);
    
    // Therefore:
    assert(p1 != p2);
    
    // So:
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
