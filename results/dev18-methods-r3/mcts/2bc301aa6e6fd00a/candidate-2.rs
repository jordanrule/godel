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
    let left = log_entry_alive_value(i, buffer_size);
    let right = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    // Unfold the definition of log_entry_alive_value
    assert(left == ((i / buffer_size as int) % 2 == 0));
    assert(right == (((i + (buffer_size as int)) / buffer_size as int) % 2 == 0));

    // Simplify the right-hand side expression
    let q = i / buffer_size as int;
    let r = i % buffer_size as int;
    
    // Use the fundamental division/modulo property
    assert((i + (buffer_size as int)) / buffer_size as int == q + 1) by {
        // We know that i = q * buffer_size + r where 0 <= r < buffer_size
        // So i + buffer_size = q * buffer_size + r + buffer_size = (q + 1) * buffer_size + r
        // Therefore (i + buffer_size) / buffer_size = q + 1
        lemma_fundamental_div_mod_converse(i, buffer_size as int, q, r);
    };

    // Now we have:
    // left = (q % 2 == 0)
    // right = ((q + 1) % 2 == 0)
    // These are equal iff q % 2 == (q + 1) % 2, which is impossible.
    assert((q % 2 == 0) != ((q + 1) % 2 == 0));
}


}
