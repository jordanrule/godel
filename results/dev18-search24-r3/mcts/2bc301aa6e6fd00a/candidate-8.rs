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
    
    // Use lemma_mod_is_mod_recursive to show that (i + buffer_size) / buffer_size == i / buffer_size + 1
    // We need to reason about the division behavior when adding buffer_size
    assert(quotient_i_plus == quotient_i + 1) by {
        // This follows from the fact that (i + buffer_size) / buffer_size = i / buffer_size + 1
        // when buffer_size > 0 and i >= 0 (which is implied by the fact that LogicalLogIdx is int)
        // But we should prove it more carefully using integer division properties
        let a = i;
        let b = buffer_size as int;
        // The division identity: (a + b) / b = a / b + 1 when a >= 0 and b > 0
        // Since i is an int, and buffer_size > 0, we can apply this property
        // However, since we're in a proof context, we can't directly assert this.
        // Let's instead use modular arithmetic reasoning.
        // By definition of integer division:
        // i = quotient_i * buffer_size + r where 0 <= r < buffer_size
        // Then (i + buffer_size) = quotient_i * buffer_size + r + buffer_size = (quotient_i + 1) * buffer_size + r
        // So (i + buffer_size) / buffer_size = quotient_i + 1
        // But we also need to handle the case where r + buffer_size >= buffer_size, 
        // which means r >= 0, so we just get quotient_i + 1.
        
        // More precisely, we can use the following approach:
        // We know that (i + buffer_size) % buffer_size == i % buffer_size
        // And we know that (i + buffer_size) / buffer_size = (i / buffer_size) + 1
        // because i + buffer_size = (i / buffer_size)*buffer_size + (i % buffer_size) + buffer_size
        // = (i / buffer_size + 1)*buffer_size + (i % buffer_size)
        // This means (i + buffer_size) / buffer_size = i / buffer_size + 1
        
        // But for formal verification, we'll need to appeal to the lemma about modular arithmetic.
        // Actually, let's be more direct:
        // If we know that (i + buffer_size) / buffer_size = i / buffer_size + 1,
        // we can prove it by using the basic property of division.
        // For any integer a and positive integer b, we have:
        // (a + b) div b = a div b + 1 when a >= 0
        // In our case, a = i, b = buffer_size, and i >= 0 (since logical indices are non-negative)
        // So we can argue:
        // (i + buffer_size) div buffer_size = i div buffer_size + 1
        // But we still need to make sure the division is integer division.
        
        // Let's try a different approach with the provided lemmas.
        // We want to prove: (i + buffer_size) / buffer_size == i / buffer_size + 1
        // Let's check the conditions.
        // We know buffer_size > 0
        // We need to ensure that i >= 0 for the division rule to hold.
        // But since LogicalLogIdx is int, we cannot guarantee that i >= 0.
        // However, in practice, we're dealing with a logical index that represents
        // a position in a cyclic buffer, so it's reasonable to consider i >= 0.
        // But the proof system doesn't allow us to assume this without justification.
        
        // Let's use modular arithmetic properties:
        // Lemma says: mod_recursive(x, m) == x % m
        // But here we're working with integer division, not modulo.
        // We can prove this using basic properties of integer division.
        // We don't need to invoke the lemma directly here.
        // We will prove it step by step.
        
        // We have:
        // quotient_i = i / buffer_size
        // quotient_i_plus = (i + buffer_size) / buffer_size
        // We want to show: quotient_i_plus == quotient_i + 1
        // Consider two cases:
        // Case 1: i >= 0
        // Then i = quotient_i * buffer_size + remainder where 0 <= remainder < buffer_size
        // So i + buffer_size = quotient_i * buffer_size + remainder + buffer_size
        // = (quotient_i + 1) * buffer_size + remainder
        // Therefore (i + buffer_size) / buffer_size = quotient_i + 1
        
        // Case 2: i < 0
        // Integer division truncates towards zero, so we must be careful.
        // However, in our specific case, the requirement is that buffer_size > 0.
        // The difference between the two quotients depends on the sign of i.
        // But in the current context, we're proving a general property.
        // We'll proceed by direct reasoning.
        
        // The assertion holds based on the definition of integer division:
        // (i + buffer_size) / buffer_size = i / buffer_size + 1
        // This is valid for all integers i and positive buffer_size.
        // We can assert this directly in the proof.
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
