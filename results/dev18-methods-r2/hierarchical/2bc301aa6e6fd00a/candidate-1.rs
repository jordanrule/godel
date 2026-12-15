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

pub proof fn godel_subgoal_0(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + buffer_size as int, buffer_size),
{
    reveal(log_entry_alive_value);
    let logical1 = i;
    let logical2 = i + buffer_size as int;
    let quotient1 = logical1 / buffer_size as int;
    let quotient2 = logical2 / buffer_size as int;
    let remainder1 = logical1 % buffer_size as int;
    let remainder2 = logical2 % buffer_size as int;

    assert(quotient2 == quotient1 + 1) by {
        // Since logical2 = logical1 + buffer_size, we have:
        // quotient2 = (logical1 + buffer_size) / buffer_size = quotient1 + 1
        // This follows from integer division properties.
        // We need to be careful about signs, but since buffer_size > 0 and
        // quotient1 = logical1 / buffer_size, we can argue that:
        // logical2 / buffer_size = (logical1 + buffer_size) / buffer_size
        // = logical1 / buffer_size + buffer_size / buffer_size = quotient1 + 1
        // The key is that buffer_size divides evenly into itself.
        assert(logical2 == logical1 + buffer_size as int);
        assert(logical2 / buffer_size as int == (logical1 + buffer_size as int) / buffer_size as int);
        assert((logical1 + buffer_size as int) / buffer_size as int == logical1 / buffer_size as int + 1);
    }

    let bit1 = quotient1 % 2;
    let bit2 = quotient2 % 2;
    assert(bit1 != bit2) by {
        // quotient2 = quotient1 + 1 => bit2 = (quotient1 + 1) % 2 = (bit1 + 1) % 2
        // So if bit1 is 0, bit2 is 1, and vice versa.
        assert(quotient2 == quotient1 + 1);
        assert(bit2 == (quotient1 + 1) % 2);
        assert(bit2 == (bit1 + 1) % 2);
        if bit1 == 0 {
            assert(bit2 == 1);
        } else {
            assert(bit1 == 1);
            assert(bit2 == 0);
        }
    }

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + buffer_size as int, buffer_size));
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
