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
    let offset = buffer_size as int;
    let i_div = i / offset;
    let i_plus_offset_div = (i + offset) / offset;
    
    // Case analysis on whether i is divisible by buffer_size
    assert(i_div % 2 != i_plus_offset_div % 2) by {
        if i % offset == 0 {
            // If i is divisible by buffer_size, then i_div = i / buffer_size and
            // (i + buffer_size) / buffer_size = i_div + 1
            assert(i_div % 2 != (i_div + 1) % 2);
        } else {
            // Otherwise, both divisions are equal modulo 2 since adding buffer_size
            // does not change the quotient when divided by buffer_size
            // But we still need to check the remainder
            let q = i / offset;
            let r = i % offset;
            assert(q % 2 != (q + 1) % 2) by {
                // Because q and q+1 have different parity
                assert(q % 2 == 0 ==> (q + 1) % 2 == 1);
                assert(q % 2 == 1 ==> (q + 1) % 2 == 0);
            }
        }
    }

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + offset, buffer_size));
}


}
