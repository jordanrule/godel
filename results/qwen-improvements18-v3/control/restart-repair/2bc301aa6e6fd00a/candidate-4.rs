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
    let log_i_plus = (i + buffer_size as int) / buffer_size as int;
    let mod_i = log_i % 2;
    let mod_i_plus = log_i_plus % 2;
    assert(mod_i == 0 ==> mod_i_plus == 1);
    assert(mod_i == 1 ==> mod_i_plus == 0);
    assert(mod_i != mod_i_plus);
    assert(log_entry_alive_value(i, buffer_size) == (mod_i == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (mod_i_plus == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
