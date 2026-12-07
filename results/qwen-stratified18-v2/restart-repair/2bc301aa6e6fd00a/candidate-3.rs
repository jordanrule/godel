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
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    let half1 = logical1 / buffer_size as int;
    let half2 = logical2 / buffer_size as int;
    let mod1 = half1 % 2;
    let mod2 = half2 % 2;
    assert(mod1 != mod2) by {
        // Since logical2 = logical1 + buffer_size, we have:
        // half2 = (logical1 + buffer_size) / buffer_size = half1 + 1
        // So mod2 = (half1 + 1) % 2 = (mod1 + 1) % 2
        // If mod1 is 0, then mod2 is 1, and vice versa.
        assert(half2 == half1 + 1);
        assert(mod2 == (mod1 + 1) % 2);
        assert(mod1 == 0 ==> mod2 == 1);
        assert(mod1 == 1 ==> mod2 == 0);
        assert(mod1 != mod2);
    }
    assert(log_entry_alive_value(logical1, buffer_size) == (mod1 == 0));
    assert(log_entry_alive_value(logical2, buffer_size) == (mod2 == 0));
    assert(log_entry_alive_value(logical1, buffer_size) != log_entry_alive_value(logical2, buffer_size));
}


}
