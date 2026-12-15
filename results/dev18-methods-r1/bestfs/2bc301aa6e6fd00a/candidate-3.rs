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
    let wrapped_i = i + (buffer_size as int);
    
    // The key insight is that adding buffer_size to i effectively adds 1 to the quotient
    // when dividing by buffer_size, which flips the parity of the result of the modulo operation.
    assert((i / buffer_size as int) % 2 != (wrapped_i / buffer_size as int) % 2) by {
        reveal(log_entry_alive_value);
        let q1 = i / buffer_size as int;
        let q2 = wrapped_i / buffer_size as int;
        assert(q2 == q1 + 1);
        assert((q1 % 2) != (q2 % 2));
    }
    
    // Now we can conclude that the two values are different
    reveal(log_entry_alive_value);
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(wrapped_i, buffer_size));
}


}
