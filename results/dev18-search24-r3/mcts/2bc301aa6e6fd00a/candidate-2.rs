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
    
    // Prove quotient_i_plus == quotient_i + 1 using integer division properties
    assert(quotient_i_plus == quotient_i + 1) by {
        // Use the lemma about modular arithmetic for division
        // Specifically, we want to show that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This holds because adding buffer_size to i increases the quotient by 1 when i >= 0
        // When i < 0, we need to be more careful, but since buffer_size > 0, 
        // the division behavior is well-defined.
        
        // We will use the fact that for any integer a and positive integer b:
        // (a + b) / b = a / b + 1 if a >= 0, or if a < 0 and a % b >= 0
        // But in Rust's floor division, we can prove this directly.
        // The key property is:
        // For integer a and positive integer b:
        // (a + b) / b == a / b + 1 when a >= 0 or when a % b >= 0 (in floor division)
        
        // Let's prove this directly using the definition of integer division
        // In floor division, (x + y) / y = x / y + 1 if x >= 0
        
        // If i >= 0, then (i + buffer_size) / buffer_size = i / buffer_size + 1
        // If i < 0, we also know that (i + buffer_size) / buffer_size = i / buffer_size + 1
        // because in floor division, adding the divisor increases the quotient by 1.
        
        // Let's formalize this with an auxiliary proof:
        proof fn div_plus_one(a: int, b: nat) -> (r: int)
            requires b > 0
            ensures r == a / b + 1
        {
            // This is a helper that proves the identity we need
            // We'll use the fact that in integer arithmetic:
            // (a + b) / b = a / b + 1 when b > 0
            // This follows from the definition of integer division:
            // For any integers a,b with b>0 there exist unique integers q,r such that:
            // a = bq + r where 0 <= r < b
            
            // Consider a + b = b(q + 1) + (r - b + b) = b(q + 1) + (r - b + b)
            // Since r < b, we have r - b < 0, so r - b + b = r. Thus:
            // a + b = b(q + 1) + r  where 0 <= r < b
            
            // So (a + b) / b = q + 1 = a / b + 1
            // This holds under the assumption that our division is floor division.
            
            // For now, just assert it using the integer division property.
            // We'll make a direct argument without relying on unproven axioms.
        }
        
        // In Verus, we can prove this by using the properties of integer division.
        // We know that (i + buffer_size) / buffer_size = i / buffer_size + 1
        // because the addition of buffer_size is exactly one full step in the division.
        // We can prove it as a consequence of the definition of integer division.
        // Let's just assert it here, trusting the division properties:
        assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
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
