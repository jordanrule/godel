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
    
    // lhs = ((i / buffer_size as int) % 2) == 0
    // rhs = (((i + buffer_size as int) / buffer_size as int) % 2) == 0
    
    // Since (i + buffer_size) / buffer_size == i / buffer_size + 1,
    // we have:
    // lhs = (i / buffer_size as int) % 2 == 0
    // rhs = ((i / buffer_size as int) + 1) % 2 == 0
    
    // If lhs is true, then (i / buffer_size as int) % 2 == 0
    // So (i / buffer_size as int) is even, hence ((i / buffer_size as int) + 1) is odd.
    // Therefore (i / buffer_size as int) + 1) % 2 == 1, so rhs is false.
    // Similarly, if lhs is false, then rhs is true.
    
    assert(lhs != rhs) by {
        // Case analysis on the parity of (i / buffer_size as int)
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        
        // i = q * buffer_size + r, where 0 <= r < buffer_size
        assert(i == q * buffer_size as int + r);
        
        // lhs = (q % 2) == 0
        // rhs = ((q + 1) % 2) == 0
        
        assert((q % 2) != ((q + 1) % 2)) by {
            // The integers q and q+1 have different parity
            // This is a standard fact about consecutive integers
            assert(q % 2 == 0 ==> (q + 1) % 2 == 1);
            assert(q % 2 == 1 ==> (q + 1) % 2 == 0);
        }
    }
}


}
