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
    reveal(log_entry_alive_value);
    
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    
    let q1 = logical1 / buffer_size as int;
    let r1 = logical1 % buffer_size as int;
    let q2 = logical2 / buffer_size as int;
    let r2 = logical2 % buffer_size as int;
    
    // Since logical2 = logical1 + buffer_size, we have:
    // logical2 / buffer_size = logical1 / buffer_size + 1
    // logical2 % buffer_size = logical1 % buffer_size
    
    assert(q2 == q1 + 1) by {
        // Use arithmetic properties of division and modulo
        // logical2 = logical1 + buffer_size
        // q2 = (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + buffer_size / buffer_size = q1 + 1
        // r2 = (logical1 + buffer_size) % buffer_size = logical1 % buffer_size = r1
        assert(logical2 == logical1 + buffer_size as int);
        assert(logical2 / buffer_size as int == (logical1 + buffer_size as int) / buffer_size as int);
        assert((logical1 + buffer_size as int) / buffer_size as int == logical1 / buffer_size as int + 1);
    };
    
    assert(r2 == r1);
    
    let v1 = (q1 % 2) == 0;
    let v2 = (q2 % 2) == 0;
    
    assert(v1 != v2) by {
        // q2 = q1 + 1, so if q1 is even, q2 is odd, and vice versa
        // Therefore (q1 % 2) == 0 iff (q2 % 2) == 1
        assert(q2 == q1 + 1);
        assert(q1 % 2 == 0 <==> q2 % 2 == 1) by {
            // Case analysis on q1 being even or odd
            assert(q1 % 2 == 0 ==> q2 % 2 == 1);
            assert(q1 % 2 == 1 ==> q2 % 2 == 0);
        }
    };
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
