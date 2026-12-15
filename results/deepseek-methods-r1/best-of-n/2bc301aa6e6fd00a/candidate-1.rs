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

    assert((i + buffer_size as int) / (buffer_size as int) == i / (buffer_size as int) + 1);

    if (i / (buffer_size as int)) % 2 == 0 {
        assert(0 <= (i / (buffer_size as int)) % 2 < 2);
        assert(((i / (buffer_size as int)) + 1) % 2 == 1);
        assert(((i + buffer_size as int) / (buffer_size as int)) % 2 == 1);
        assert(log_entry_alive_value(i, buffer_size));
        assert(!log_entry_alive_value(i + (buffer_size as int), buffer_size));
    } else {
        assert(0 <= (i / (buffer_size as int)) % 2 < 2);
        assert((i / (buffer_size as int)) % 2 == 1);
        assert(((i / (buffer_size as int)) + 1) % 2 == 0);
        assert(((i + buffer_size as int) / (buffer_size as int)) % 2 == 0);
        assert(!log_entry_alive_value(i, buffer_size));
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size));
    }

    assert(log_entry_alive_value(i, buffer_size)
        != log_entry_alive_value(i + (buffer_size as int), buffer_size));

}


}
