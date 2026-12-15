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
    let logical1 = i;
    let logical2 = i + offset;
    
    // Compute the two values step by step
    let val1 = (logical1 / buffer_size as int) % 2;
    let val2 = (logical2 / buffer_size as int) % 2;
    
    // Since logical2 = logical1 + offset, we can write:
    // logical2 / buffer_size = (logical1 + offset) / buffer_size
    // Let q1 = logical1 / buffer_size and r1 = logical1 % buffer_size
    // Then logical1 = q1 * buffer_size + r1
    // And logical2 = q1 * buffer_size + r1 + offset = (q1 + 1) * buffer_size + (r1 - buffer_size)
    // If r1 < buffer_size, then r1 - buffer_size < 0, so (q1 + 1) * buffer_size + (r1 - buffer_size) 
    // means we get quotient q1 + 1 and remainder r1 - buffer_size.
    // But in integer division, we don't allow negative remainders, so actually:
    // (logical1 + offset) / buffer_size = logical1 / buffer_size + 1 if r1 >= 0
    // This is because offset = buffer_size, so adding it increases the quotient by 1.
    
    // More carefully, since offset == buffer_size:
    // logical2 = logical1 + buffer_size
    // So logical2 / buffer_size = (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + 1
    
    // Therefore:
    // val1 = (logical1 / buffer_size) % 2
    // val2 = ((logical1 / buffer_size) + 1) % 2
    
    // Now, val1 and val2 differ by 1 modulo 2, so they cannot be equal.
    assert(val1 != val2);
    assert(val1 == (logical1 / buffer_size as int) % 2);
    assert(val2 == (logical2 / buffer_size as int) % 2);
    
    // Use the fact that (a + 1) % 2 != a % 2 for any integer a
    // We know that val1 = logical1 / buffer_size % 2
    // And val2 = (logical1 / buffer_size + 1) % 2
    // Since (a + 1) % 2 != a % 2, we conclude val1 != val2
    
    // Explicitly show that val1 != val2
    assert(val1 != val2) by {
        // Case analysis over parity of (logical1 / buffer_size)
        let q = logical1 / buffer_size as int;
        let r = logical1 % buffer_size as int;
        
        // We have logical1 = q * buffer_size + r where 0 <= r < buffer_size
        // So logical2 = logical1 + buffer_size = q * buffer_size + r + buffer_size = (q+1)*buffer_size + r
        
        // Thus logical2 / buffer_size = q + 1
        // And logical2 % buffer_size = r
        // So val1 = q % 2 and val2 = (q + 1) % 2
        // These are different since one is even and one is odd
        
        assert((q % 2) != ((q + 1) % 2));
    }
}


}
