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
    let half_size = buffer_size as int / 2;
    let full_size = buffer_size as int;

    // Case analysis on whether i is in the first or second half of the buffer
    assert(log_entry_alive_value(i, buffer_size) == ((i / full_size) % 2) == 0);
    assert(log_entry_alive_value(i + full_size, buffer_size) == ((i / full_size + 1) % 2) == 0);

    // The logical index i+full_size corresponds to the same physical location but in the next cycle
    // So we compare the parity of (i / full_size) and ((i / full_size) + 1)

    // If (i / full_size) is even, then (i / full_size + 1) is odd, so they differ
    // If (i / full_size) is odd, then (i / full_size + 1) is even, so they also differ

    assert((i / full_size) % 2 != (i / full_size + 1) % 2);
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + full_size, buffer_size));
}


}
