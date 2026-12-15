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
    assert(i / buffer_size as int == (i + buffer_size as int) / buffer_size as int || i / buffer_size as int == (i + buffer_size as int) / buffer_size as int - 1);
    if i / buffer_size as int == (i + buffer_size as int) / buffer_size as int {
        // In this case, both expressions evaluate to the same quotient
        // so their mod 2 will also be equal
        assert(log_entry_alive_value(i, buffer_size) == log_entry_alive_value(i + (buffer_size as int), buffer_size));
        // This contradicts our goal, so we must have the other case
        assert(false);
    } else {
        // The quotient increases by 1, so the parity flips
        let q1 = i / buffer_size as int;
        let q2 = (i + buffer_size as int) / buffer_size as int;
        assert(q2 == q1 + 1);
        assert((q1 % 2) != (q2 % 2));
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    }
}


}
