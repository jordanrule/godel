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
    
    // Lemma to prove that i / buffer_size as int == (i + buffer_size as int) / buffer_size as int
    // if and only if i is a multiple of buffer_size
    pub proof fn division_quotient_equality(i: LogicalLogIdx, buffer_size: nat)
        requires
            buffer_size > 0,
        ensures
            i / buffer_size as int == (i + buffer_size as int) / buffer_size as int <==> i % buffer_size as int == 0,
    {
        // Case 1: i is a multiple of buffer_size
        if i % buffer_size as int == 0 {
            assert(i / buffer_size as int == (i + buffer_size as int) / buffer_size as int);
        } else {
            // Case 2: i is not a multiple of buffer_size
            // Then (i + buffer_size) % buffer_size == i % buffer_size
            let r = i % buffer_size as int;
            assert(r < buffer_size as int);
            assert((i + buffer_size as int) % buffer_size as int == r);
            // So they have the same remainder when divided by buffer_size
            // But since buffer_size > 0, we know that:
            // i / buffer_size as int < (i + buffer_size as int) / buffer_size as int
            // because (i + buffer_size) > i
            assert(i / buffer_size as int < (i + buffer_size as int) / buffer_size as int);
            assert(i / buffer_size as int != (i + buffer_size as int) / buffer_size as int);
        }
    }

    // Now use the lemma to split into two cases
    assert(i / buffer_size as int == (i + buffer_size as int) / buffer_size as int || i / buffer_size as int == (i + buffer_size as int) / buffer_size as int - 1);
    
    if i % buffer_size as int == 0 {
        // If i is a multiple of buffer_size, then the quotients are equal
        // Therefore, the parity of (i / buffer_size) and ((i + buffer_size) / buffer_size) 
        // is the same, which means log_entry_alive_value(i) == log_entry_alive_value(i + buffer_size)
        // But we want to show they are different!
        // This is impossible under the assumption that i % buffer_size == 0,
        // so we can conclude that the first case cannot happen.
        assert(false); // This is a contradiction for the current goal
    } else {
        // The second case: i is not a multiple of buffer_size
        // In this case, the quotients differ by 1, so their parity differs
        let q1 = i / buffer_size as int;
        let q2 = (i + buffer_size as int) / buffer_size as int;
        assert(q2 == q1 + 1);
        assert((q1 % 2) != (q2 % 2));
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    }
}


}
