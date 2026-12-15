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
    let lhs = log_entry_alive_value(i, buffer_size);
    let rhs = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // lhs = (i / buffer_size) % 2
    // rhs = ((i + buffer_size) / buffer_size) % 2
    // Since (i + buffer_size) / buffer_size = i / buffer_size + 1,
    // we get rhs = (i / buffer_size + 1) % 2
    
    assert(lhs == (i / buffer_size as int) % 2);
    assert(rhs == ((i + buffer_size as int) / buffer_size as int) % 2);
    
    // Use modular arithmetic property:
    // (a + 1) % 2 != a % 2 for any integer a
    // So if a = i / buffer_size, then (a + 1) % 2 != a % 2
    let a = i / buffer_size as int;
    assert((a + 1) % 2 != a % 2);
    
    assert(lhs != rhs);
}


}
