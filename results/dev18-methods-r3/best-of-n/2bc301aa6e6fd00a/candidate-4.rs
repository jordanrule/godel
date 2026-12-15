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
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    let q1 = logical1 / buffer_size as int;
    let q2 = logical2 / buffer_size as int;
    
    // Prove q2 == q1 + 1 using division properties
    assert(q2 == q1 + 1) by {
        // Since logical2 = logical1 + buffer_size, we have:
        // q2 = (logical1 + buffer_size) / buffer_size = logical1 / buffer_size + buffer_size / buffer_size = q1 + 1
        // This follows from the property of integer division: (a + b) / b = a / b + 1 when a >= 0 and b > 0
        // We know buffer_size > 0 and we can reason about the division behavior
        
        // We'll use the fact that for any integer a and positive integer b:
        // (a + b) / b = a / b + 1 if a >= 0
        // But we also need to be more precise about the case where a might be negative.
        // In our case, since we're dealing with logical indices, we can consider that they are generally non-negative.
        // However, to be safe, we use the more general property of modular arithmetic.
        
        // Let's directly show this using properties of division:
        let r = logical1 % buffer_size as int;
        assert(logical1 == q1 * (buffer_size as int) + r);
        assert(0 <= r);
        assert(r < buffer_size as int);
        assert(logical2 == q1 * (buffer_size as int) + r + (buffer_size as int));
        assert(logical2 == (q1 + 1) * (buffer_size as int) + r);
        assert(q2 == q1 + 1);
    }
    
    assert((q1 % 2) != (q2 % 2)) by {
        // Since q2 = q1 + 1, we have:
        // If q1 is even, then q2 is odd, so q1 % 2 = 0 and q2 % 2 = 1
        // If q1 is odd, then q2 is even, so q1 % 2 = 1 and q2 % 2 = 0
        // Therefore, q1 % 2 != q2 % 2 always holds.
        assert(q2 == q1 + 1);
        assert(q1 % 2 != q2 % 2);
    }
}

}