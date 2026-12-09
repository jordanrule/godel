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
    let a = i / buffer_size as int;
    let b = (i + (buffer_size as int)) / buffer_size as int;
    assert(a != b ==> a % 2 != b % 2) by {
        // Case analysis on whether a and b are equal
        if a == b {
            // If a == b, then a % 2 == b % 2
            assert(a % 2 == b % 2);
        } else {
            // If a != b, then a and b differ by 1 (mod 2)
            // because (i + buffer_size) / buffer_size = i / buffer_size + 1
            assert(a + 1 == b);
            assert(a % 2 != b % 2);
        }
    }
    assert(log_entry_alive_value(i, buffer_size) == ((i / buffer_size as int) % 2 == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (((i + (buffer_size as int)) / buffer_size as int) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
