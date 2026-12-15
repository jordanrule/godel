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
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    let q1 = logical1 / buffer_size as int;
    let q2 = logical2 / buffer_size as int;
    let r1 = logical1 % buffer_size as int;
    let r2 = logical2 % buffer_size as int;

    // Since logical2 = logical1 + buffer_size, we have:
    // q2 = (logical1 + buffer_size) / buffer_size = q1 + 1
    assert(q2 == q1 + 1);

    // The value depends on (q % 2)
    let v1 = q1 % 2;
    let v2 = q2 % 2;

    // Since q2 = q1 + 1, either:
    // - q1 is even => q2 is odd => v1 = 0, v2 = 1
    // - q1 is odd => q2 is even => v1 = 1, v2 = 0
    assert(v1 != v2);

    // Thus, the values differ
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
