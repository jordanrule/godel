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
    
    // lhs = ((i / buffer_size) % 2) == 0
    // rhs = (((i + buffer_size) / buffer_size) % 2) == 0
    
    // Since (i + buffer_size) / buffer_size == i / buffer_size + 1
    // We have:
    // lhs = ((i / buffer_size) % 2) == 0
    // rhs = (((i / buffer_size) + 1) % 2) == 0
    
    // If lhs is true, then (i / buffer_size) % 2 == 0
    // So (i / buffer_size) is even, and (i / buffer_size + 1) is odd.
    // Therefore (i / buffer_size + 1) % 2 == 1, so rhs is false.
    
    // If lhs is false, then (i / buffer_size) % 2 == 1
    // So (i / buffer_size) is odd, and (i / buffer_size + 1) is even.
    // Therefore (i / buffer_size + 1) % 2 == 0, so rhs is true.
    
    // Thus, lhs != rhs always.
    
    assert(lhs != rhs) by {
        // Case analysis on the parity of (i / buffer_size)
        let q = i / buffer_size;
        let r = i % buffer_size;
        
        // We know that i = q * buffer_size + r, where 0 <= r < buffer_size
        // So (i + buffer_size) = (q + 1) * buffer_size + r
        // Thus (i + buffer_size) / buffer_size = q + 1
        
        assert((i + buffer_size as int) / buffer_size == i / buffer_size + 1);
        
        // Now we analyze the two cases for the parity of q
        assert forall |k: int| k >= 0 && k < buffer_size implies (k % 2) != ((k + 1) % 2) by {
            // For any integer k, exactly one of k and k+1 is even.
            // So (k % 2) != ((k + 1) % 2)
            assert(k % 2 != (k + 1) % 2);
        }
        
        // Apply the case analysis:
        if q % 2 == 0 {
            // q is even, so q % 2 == 0 -> lhs is true
            // (q + 1) is odd, so (q + 1) % 2 == 1 -> rhs is false
            assert(lhs == true);
            assert(rhs == false);
            assert(lhs != rhs);
        } else {
            // q is odd, so q % 2 == 1 -> lhs is false
            // (q + 1) is even, so (q + 1) % 2 == 0 -> rhs is true
            assert(lhs == false);
            assert(rhs == true);
            assert(lhs != rhs);
        }
    }
}


}
