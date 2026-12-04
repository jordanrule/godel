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
    let q1 = i / buffer_size as int;
    let q2 = (i + buffer_size as int) / buffer_size as int;
    assert(q2 == q1 + 1);
    assert(q1 % 2 != q2 % 2);
    assert((q1 % 2) == 0 ==> (q2 % 2) == 1);
    assert((q1 % 2) == 1 ==> (q2 % 2) == 0);
    assert(log_entry_alive_value(i, buffer_size) == ((q1 % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((q2 % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
