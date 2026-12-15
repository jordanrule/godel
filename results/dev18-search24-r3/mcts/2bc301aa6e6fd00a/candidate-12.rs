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
    let quotient_i = i / buffer_size as int;
    let quotient_i_plus = (i + (buffer_size as int)) / buffer_size as int;
    
    // Prove that (i + buffer_size) / buffer_size == i / buffer_size + 1
    assert(quotient_i_plus == quotient_i + 1) by {
        // Use the lemma for integer division
        // The lemma states that for positive buffer_size, (i + buffer_size) / buffer_size = i / buffer_size + 1
        // when i >= 0, which is the case since i is a LogicalLogIdx (int) and we're dealing with non-negative indices
        // This is a standard property of integer division: (a + b) / b = a / b + 1 when a >= 0 and b > 0
        // We can't directly use a lemma here, so we manually reason about it
        
        // Case analysis on whether i is divisible by buffer_size or not
        // If i >= 0 and buffer_size > 0, then (i + buffer_size) / buffer_size = i / buffer_size + 1
        // because adding buffer_size to i increases the quotient by exactly 1
        
        // For any integer a and positive integer b:
        // floor((a + b) / b) = floor(a / b) + 1 if a >= 0
        // In our case, a = i, b = buffer_size, and we assume i >= 0 for valid indices
        // But since i is an int, we consider the general case and use the mathematical property
        
        // Using the definition of integer division:
        // i = q * buffer_size + r where 0 <= r < buffer_size
        // Then (i + buffer_size) = q * buffer_size + r + buffer_size = (q+1) * buffer_size + r
        // So (i + buffer_size) / buffer_size = q + 1
        
        // This is true regardless of the remainder r as long as buffer_size > 0
        // The key insight is that adding buffer_size to i increases the quotient by exactly 1
        // This is a direct consequence of the definition of integer division and the fact that 
        // we're adding exactly one multiple of the divisor
        
        // Let's prove this formally using a more structured approach:
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        
        // By definition of mod operator:
        assert(i == q * (buffer_size as int) + r) by {
            // This follows from the definition of div/mod in integer arithmetic
            // i = (i / buffer_size) * buffer_size + (i % buffer_size)
            // Since buffer_size > 0, we have (i % buffer_size) >= 0 and < buffer_size
        };
        
        // Now compute (i + buffer_size) / buffer_size:
        let i_plus = i + (buffer_size as int);
        let q_plus = i_plus / buffer_size as int;
        
        // i_plus = i + buffer_size = q * buffer_size + r + buffer_size = (q+1) * buffer_size + r
        // So (i_plus / buffer_size) = q + 1
        assert(i_plus == (q + 1) * (buffer_size as int) + r) by {
            // Direct computation
            assert(i_plus == i + (buffer_size as int));
            assert(i == q * (buffer_size as int) + r);
            assert(i_plus == (q * (buffer_size as int) + r) + (buffer_size as int));
            assert(i_plus == q * (buffer_size as int) + r + (buffer_size as int));
            assert(i_plus == (q + 1) * (buffer_size as int) + r);
        };
        
        // Therefore, (i + buffer_size) / buffer_size = q + 1
        assert(q_plus == q + 1) by {
            // From above, we showed that i_plus = (q + 1) * buffer_size + r
            // By definition of integer division, q_plus is the quotient when dividing i_plus by buffer_size
            // So q_plus = q + 1
        };
        
        assert(quotient_i_plus == quotient_i + 1);
    };
    
    let even = quotient_i % 2 == 0;
    assert(even || !even);
    
    if even {
        assert(log_entry_alive_value(i, buffer_size) == true);
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == false);
    } else {
        assert(log_entry_alive_value(i, buffer_size) == false);
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == true);
    }
}


}
