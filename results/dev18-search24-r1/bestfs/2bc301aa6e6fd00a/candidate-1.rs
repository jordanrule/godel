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
    let i_div = i / buffer_size as int;
    let i_mod = i % buffer_size as int;
    let next_i_div = (i + (buffer_size as int)) / buffer_size as int;
    let next_i_mod = (i + (buffer_size as int)) % buffer_size as int;

    assert(i_div == next_i_div - 1 && i_mod == next_i_mod || i_mod == 0 && next_i_mod == buffer_size as int - 1);

    if i_mod == 0 {
        // When i is a multiple of buffer_size, the next index wraps around
        assert(log_entry_alive_value(i, buffer_size) == ((i_div % 2) == 0));
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((next_i_div) % 2) == 0));
        assert(i_div % 2 != (next_i_div % 2));
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    } else {
        // Otherwise, the modulo stays the same, but division increases by 1
        assert(log_entry_alive_value(i, buffer_size) == ((i_div % 2) == 0));
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((next_i_div % 2) == 0));
        assert(i_div % 2 != (next_i_div % 2));
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    }
}


}
