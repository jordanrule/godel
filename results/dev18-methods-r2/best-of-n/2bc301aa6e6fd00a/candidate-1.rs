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

    // Case analysis on whether i / buffer_size is even or odd
    assert(i / offset % 2 == i / offset % 2);
    assert((i / offset) % 2 == (i / offset) % 2);

    // Case 1: i / buffer_size is even
    if (i / offset) % 2 == 0 {
        // Then i / buffer_size is even, so (i / buffer_size) % 2 == 0
        // Therefore, log_entry_alive_value(i) = true
        assert(val1 == true);
        // Now consider i + buffer_size
        // (i + buffer_size) / buffer_size = i / buffer_size + 1
        // So (i + buffer_size) / buffer_size is odd
        // Therefore, (i + buffer_size) / buffer_size % 2 == 1
        // So log_entry_alive_value(i + buffer_size) = false
        assert(val2 == false);
        assert(val1 != val2);
    } else {
        // Case 2: i / buffer_size is odd
        // Then i / buffer_size is odd, so (i / buffer_size) % 2 == 1
        // Therefore, log_entry_alive_value(i) = false
        assert(val1 == false);
        // Now consider i + buffer_size
        // (i + buffer_size) / buffer_size = i / buffer_size + 1
        // So (i + buffer_size) / buffer_size is even
        // Therefore, (i + buffer_size) / buffer_size % 2 == 0
        // So log_entry_alive_value(i + buffer_size) = true
        assert(val2 == true);
        assert(val1 != val2);
    }
}


}
