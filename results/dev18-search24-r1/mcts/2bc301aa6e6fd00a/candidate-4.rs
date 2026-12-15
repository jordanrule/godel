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
    let offset = buffer_size as int;
    let val1 = log_entry_alive_value(i, buffer_size);
    let val2 = log_entry_alive_value(i + offset, buffer_size);
    
    // The key insight: (i + buffer_size) / buffer_size = i / buffer_size + 1
    // So the parity of the quotient changes, which flips the boolean value
    
    assert(val1 == ((i / buffer_size as int) % 2 == 0));
    assert(val2 == (((i + offset) / buffer_size as int) % 2 == 0));
    
    // Since (i + buffer_size) / buffer_size = i / buffer_size + 1
    // We know (i + buffer_size) / buffer_size % 2 != i / buffer_size % 2
    // Therefore the two boolean values are different
    
    assert((i / buffer_size as int) % 2 != (i / buffer_size as int + 1) % 2);
    
    // This proves the two values are different
    assert(val1 != val2);
}


}
