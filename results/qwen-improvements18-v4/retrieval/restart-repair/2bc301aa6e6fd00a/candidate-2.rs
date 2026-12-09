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
    
    // If lhs is true, then i / buffer_size as int is even,
    // so (i / buffer_size as int) + 1 is odd,
    // so rhs is false.
    // If lhs is false, then i / buffer_size as int is odd,
    // so (i / buffer_size as int) + 1 is even,
    // so rhs is true.
    
    // So lhs != rhs always holds.
    
    assert(lhs == ((i / buffer_size as int) % 2 == 0));
    assert(rhs == (((i + buffer_size as int) / buffer_size as int) % 2 == 0));
    
    // Use modular arithmetic properties
    let q = i / buffer_size as int;
    let r = i % buffer_size as int;
    
    // i = q * buffer_size + r, where 0 <= r < buffer_size
    assert(i + buffer_size as int == (q + 1) * buffer_size + r);
    
    // Now, (i + buffer_size) / buffer_size == q + 1
    assert((i + buffer_size as int) / buffer_size as int == q + 1);
    
    // So:
    // lhs = (q % 2) == 0
    // rhs = ((q + 1) % 2) == 0
    
    // The two are equal iff q % 2 == 0 and (q + 1) % 2 == 0
    // But (q + 1) % 2 == 0 means q is odd, contradiction.
    // So they are never equal.
    
    assert(lhs != rhs) by {
        // Proof by cases
        if q % 2 == 0 {
            // lhs = true
            // rhs = (q + 1) % 2 == 0 => q is odd => contradiction
            assert(rhs == false);
        } else {
            // lhs = false
            // rhs = (q + 1) % 2 == 0 => q + 1 is even => q is odd => consistent
            // But we know q is odd, so (q + 1) % 2 == 0, so rhs = true
            assert(rhs == true);
        }
    }
}


}
