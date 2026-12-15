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

    assert(q1 * buffer_size as int + r1 == logical1);
    assert(q2 * buffer_size as int + r2 == logical2);

    assert(r1 == r2);
    assert(q2 == q1 + 1);

    let q1_mod_2 = q1 % 2;
    let q2_mod_2 = q2 % 2;

    assert(q2_mod_2 == (q1 + 1) % 2);
    assert(q2_mod_2 == (q1_mod_2 + 1) % 2);

    assert(log_entry_alive_value(logical1, buffer_size) == (q1_mod_2 == 0));
    assert(log_entry_alive_value(logical2, buffer_size) == (q2_mod_2 == 0));

    assert(q1_mod_2 != q2_mod_2);
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
