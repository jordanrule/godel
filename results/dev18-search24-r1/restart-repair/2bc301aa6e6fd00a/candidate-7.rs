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
    let half_buffer_size = buffer_size as int;
    let logical1 = i;
    let logical2 = i + half_buffer_size;

    // Case analysis based on the parity of (logical1 / half_buffer_size)
    assert(log_entry_alive_value(logical1, buffer_size) == ((logical1 / half_buffer_size) % 2 == 0));
    assert(log_entry_alive_value(logical2, buffer_size) == ((logical2 / half_buffer_size) % 2 == 0));

    // The key insight: when we add half_buffer_size to logical1,
    // the quotient changes by 1 modulo 2 because half_buffer_size is the buffer size,
    // so (logical1 + half_buffer_size) / half_buffer_size = logical1 / half_buffer_size + 1.
    // Therefore, (logical1 / half_buffer_size) % 2 != ((logical1 / half_buffer_size) + 1) % 2.
    let q1 = logical1 / half_buffer_size;
    let q2 = logical2 / half_buffer_size;
    
    assert(q2 == q1 + 1);
    
    // Now show that the parity flips:
    let r1 = q1 % 2;
    let r2 = q2 % 2;
    
    assert(r2 == (r1 + 1) % 2);

    // So the two values differ
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
