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
    let half_buffer_size = buffer_size as int / 2;
    let full_buffer_size = buffer_size as int;
    
    // The key insight is that adding buffer_size flips the parity of the quotient
    // when dividing by buffer_size. That is, (i + buffer_size) / buffer_size 
    // differs from i / buffer_size by 1 in the quotient, which flips the parity.
    assert((i + full_buffer_size) / full_buffer_size == i / full_buffer_size + 1);
    
    // Now we show the parity of (i / buffer_size) and ((i + buffer_size) / buffer_size)
    // differ, which means the result of log_entry_alive_value differs.
    let q1 = i / full_buffer_size;
    let q2 = (i + full_buffer_size) / full_buffer_size;
    
    // Since q2 = q1 + 1, their parity differs
    assert(q1 % 2 != q2 % 2);
    
    // The definition of log_entry_alive_value depends on the parity of the quotient
    // when dividing by buffer_size. So if the quotients differ in parity,
    // the function values must differ.
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + full_buffer_size, buffer_size));
}


}
