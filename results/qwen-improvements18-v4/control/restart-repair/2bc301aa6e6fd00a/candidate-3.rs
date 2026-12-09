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
    let log_i = i / buffer_size as int;
    let log_i_plus_1 = (i + buffer_size as int) / buffer_size as int;
    assert(log_i_plus_1 == log_i + 1) by {
        // Since buffer_size > 0, we have (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This is a property of integer division.
        // Let i = q * buffer_size + r where 0 <= r < buffer_size
        // Then i + buffer_size = (q + 1) * buffer_size + r
        // So (i + buffer_size) / buffer_size = q + 1 = i / buffer_size + 1
        assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
    };
    let alive_i = log_entry_alive_value(i, buffer_size);
    let alive_i_plus = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    assert(alive_i == ((log_i % 2) == 0));
    assert(alive_i_plus == ((log_i_plus_1 % 2) == 0));
    assert(log_i_plus_1 % 2 == (log_i % 2) + 1 || log_i_plus_1 % 2 == (log_i % 2) - 1) by {
        // Since log_i_plus_1 = log_i + 1, we have:
        // log_i_plus_1 % 2 == (log_i + 1) % 2
        // If log_i % 2 == 0, then (log_i + 1) % 2 == 1
        // If log_i % 2 == 1, then (log_i + 1) % 2 == 0
        // Thus, the two values differ.
    };
    assert(alive_i != alive_i_plus);
}


}
