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
        // Use the fundamental division/modulus converse lemma to prove the identity
        // We want to show that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This can be derived from the lemma about division and modulus
        // by setting up the appropriate parameters and invoking the lemma.
        
        // We know that (i + buffer_size) = (i / buffer_size + 1) * buffer_size + (i % buffer_size)
        // This is true because:
        // i + buffer_size = i + buffer_size
        // = (i / buffer_size) * buffer_size + (i % buffer_size) + buffer_size
        // = (i / buffer_size + 1) * buffer_size + (i % buffer_size)
        //
        // Since 0 <= i % buffer_size < buffer_size, we have:
        // 0 <= (i % buffer_size) < buffer_size
        // which satisfies the precondition of the lemma.
        //
        // Apply the lemma with:
        // x = i + buffer_size
        // d = buffer_size
        // q = i / buffer_size + 1
        // r = i % buffer_size
        lemma_fundamental_div_mod_converse_div(
            i + buffer_size as int,
            buffer_size as int,
            i / buffer_size as int + 1,
            i % buffer_size as int
        );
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
