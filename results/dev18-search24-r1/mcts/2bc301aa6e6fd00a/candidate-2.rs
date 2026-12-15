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
    let lhs = i / buffer_size as int;
    let rhs = (i + buffer_size as int) / buffer_size as int;
    let lhs_mod = lhs % 2;
    let rhs_mod = rhs % 2;
    
    assert(lhs_mod == 0 ==> rhs_mod == 1);
    assert(lhs_mod == 1 ==> rhs_mod == 0);
    
    assert(lhs_mod != rhs_mod);
}


}
