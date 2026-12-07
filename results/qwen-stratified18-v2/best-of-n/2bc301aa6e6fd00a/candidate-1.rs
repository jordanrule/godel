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
    let half = buffer_size as int;
    let quotient_i = i / half;
    let quotient_i_plus = (i + half) / half;
    assert(quotient_i_plus == quotient_i + 1);
    assert((quotient_i % 2) != ((quotient_i + 1) % 2));
    assert(log_entry_alive_value(i, buffer_size) == ((quotient_i % 2) == 0));
    assert(log_entry_alive_value(i + half, buffer_size) == ((quotient_i_plus % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + half, buffer_size));
}


}
