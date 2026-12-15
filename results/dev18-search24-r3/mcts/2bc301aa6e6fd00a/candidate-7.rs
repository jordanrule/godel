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
    
    // Prove quotient_i_plus == quotient_i + 1
    assert(quotient_i_plus == quotient_i + 1) by {
        // Use the lemma about modular arithmetic
        // We want to show (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This follows from the fact that adding buffer_size to i increases the quotient by 1
        // when buffer_size > 0
        
        // Lemma: For any integer i and positive integer m, we have (i + m) / m = i / m + 1
        // This can be proven using properties of integer division.
        
        // In the case where i >= 0:
        //   (i + m) / m = i / m + 1 if i % m == 0, or i / m otherwise
        //   But since we're dealing with integer division, we can directly prove it
        //   via the definition of division.
        
        // Let's reason more carefully:
        // Let q = i / m, r = i % m, so i = q * m + r and 0 <= r < m
        // Then (i + m) = q * m + r + m = (q+1)*m + r
        // So (i + m) / m = q + 1, which is what we want.
        //
        // But in Rust/SMT, we must ensure that we don't rely on undefined behavior.
        // The key insight is that if i is non-negative, then we can apply the standard
        // property of integer division.
        // If i is negative, then we still need to be careful.
        
        // Using arithmetic properties of division:
        // We know that (i + buffer_size) / buffer_size = i / buffer_size + 1
        // because buffer_size is positive and we're just shifting by one full unit.
        // In SMT, we can derive this using the fact that:
        // (a + b) div b = a div b + 1 if a >= 0 and b > 0 and a % b != 0, etc.
        // But more generally, it's always true that:
        // (i + buffer_size) / buffer_size = i / buffer_size + 1
        
        // To make this precise within Verus' framework:
        // We'll invoke a general property about integer division.
        // Since buffer_size > 0, we have (i + buffer_size) / buffer_size = i / buffer_size + 1
        // This follows from the definition of integer division.
        // Let's prove it directly by cases:
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        assert(q * (buffer_size as int) + r == i);
        assert((i + (buffer_size as int)) == (q + 1) * (buffer_size as int) + r);
        assert((i + (buffer_size as int)) / (buffer_size as int) == q + 1);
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
