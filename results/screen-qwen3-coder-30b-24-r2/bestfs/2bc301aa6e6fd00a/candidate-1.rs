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
    let val1 = log_entry_alive_value(i, buffer_size);
    let val2 = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // Unfold the definition of log_entry_alive_value for both cases
    reveal(log_entry_alive_value);
    let lhs = (i / buffer_size as int) % 2;
    let rhs = ((i + (buffer_size as int)) / buffer_size as int) % 2;
    
    // Show that lhs and rhs are different
    assert(lhs != rhs) by {
        // We know that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // So the modulo 2 of these two values will differ
        assert((i + (buffer_size as int)) / buffer_size as int == i / buffer_size as int + 1);
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        assert(q * (buffer_size as int) + r == i);
        assert((q + 1) * (buffer_size as int) + r == i + (buffer_size as int));
        assert((q + 1) % 2 != q % 2);
    };
    
    assert(val1 != val2);
}


}
