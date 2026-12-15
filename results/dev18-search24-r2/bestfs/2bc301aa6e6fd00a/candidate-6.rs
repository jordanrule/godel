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
    reveal(log_entry_alive_value(i, buffer_size));
    reveal(log_entry_alive_value(i + (buffer_size as int), buffer_size));
    
    let q1 = i / buffer_size as int;
    let q2 = (i + (buffer_size as int)) / buffer_size as int;
    
    assert(q1 == q2) by {
        // Use lemma_mod_adds to show that adding buffer_size doesn't change the quotient
        vstd::arithmetic::div_mod::lemma_mod_adds(i, buffer_size as int, buffer_size as int);
        // Since buffer_size > 0, we can apply the lemma
        // This shows that (i + buffer_size) / buffer_size == i / buffer_size
    }
    
    let r1 = i % buffer_size as int;
    let r2 = (i + (buffer_size as int)) % buffer_size as int;
    
    // Use lemma_mod_adds to show that remainders are equal
    vstd::arithmetic::div_mod::lemma_mod_adds(i, buffer_size as int, buffer_size as int);
    
    assert(r1 == r2) by {
        // Apply the lemma to get the remainder equality directly
        vstd::arithmetic::div_mod::lemma_mod_adds(i, buffer_size as int, buffer_size as int);
        // From the lemma, since d = buffer_size > 0, we have:
        // i % d + d == (i + d) % d + d * ((i % d + d) / d)
        // Simplifying gives us: i % d == (i + d) % d
    }
    
    let quotient1 = q1;
    let quotient2 = q2;
    
    assert(quotient1 % 2 == quotient2 % 2);
    
    let mod1 = quotient1 % 2;
    let mod2 = quotient2 % 2;
    
    assert(mod1 == mod2);
    
    // The two expressions are equal, so their negation should differ
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
