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
    assert(a != b) by {
        // Since buffer_size > 0, we have (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This is true because adding buffer_size to i increases the quotient by 1
        // This holds for all integer values of i and buffer_size > 0
        assert((i + (buffer_size as int)) / (buffer_size as int) == i / (buffer_size as int) + 1);
    }
    let a_mod_2 = a % 2;
    let b_mod_2 = b % 2;
    assert(a_mod_2 != b_mod_2) by {
        // a = i / buffer_size, b = (i + buffer_size) / buffer_size = a + 1
        // so a % 2 != (a + 1) % 2
        assert(a_mod_2 == 0 ==> b_mod_2 == 1);
        assert(a_mod_2 == 1 ==> b_mod_2 == 0);
    }
}


}
