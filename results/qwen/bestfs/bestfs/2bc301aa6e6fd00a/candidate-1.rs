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
    
    // val1 = ((i / buffer_size) % 2) == 0
    // val2 = (((i + buffer_size) / buffer_size) % 2) == 0
    
    // Since (i + buffer_size) / buffer_size == i / buffer_size + 1,
    // we have val2 = ((i / buffer_size + 1) % 2) == 0
    
    // So val1 = (i / buffer_size % 2 == 0) and val2 = ((i / buffer_size + 1) % 2 == 0)
    // These can only be equal if (i / buffer_size % 2) == 0 and ((i / buffer_size + 1) % 2) == 0
    // But that would mean 0 == 1 mod 2, which is a contradiction.
    
    let q = i / buffer_size;
    let r = i % buffer_size;
    
    // i = q * buffer_size + r, where 0 <= r < buffer_size
    // i + buffer_size = q * buffer_size + r + buffer_size = (q + 1) * buffer_size + r
    
    // So (i + buffer_size) / buffer_size = q + 1
    // And (i + buffer_size) % buffer_size = r
    
    // val1 = (q % 2) == 0
    // val2 = ((q + 1) % 2) == 0
    
    assert((q + 1) % 2 == q % 2 + 1 || (q + 1) % 2 == q % 2 - 1);
    
    assert(q % 2 != (q + 1) % 2) by {
        // We know that (q + 1) % 2 = (q % 2 + 1) % 2
        // If q % 2 == 0, then (q % 2 + 1) % 2 == 1
        // If q % 2 == 1, then (q % 2 + 1) % 2 == 0
        // So (q % 2) != ((q + 1) % 2)
        if q % 2 == 0 {
            assert((q % 2 + 1) % 2 == 1);
        } else {
            assert((q % 2 + 1) % 2 == 0);
        }
    }
    
    assert(val1 == (q % 2 == 0));
    assert(val2 == ((q + 1) % 2 == 0));
    
    assert(val1 != val2);
}


}
