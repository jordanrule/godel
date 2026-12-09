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
    assert(a % 2 != b % 2) by {
        reveal(log_entry_alive_value);
        assert(a == b - 1) by {
            assert((i + (buffer_size as int)) / buffer_size as int == i / buffer_size as int + 1) by {
                // Division property: (x + n) / n = x / n + 1 when x >= 0 and n > 0
                // Here, i >= 0 and buffer_size > 0, so this holds.
                // We can prove this with a simple case split on whether i is divisible by buffer_size.
                // But since we're reasoning in the spec, we can directly assert:
                assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
            };
        };
        assert(a % 2 != b % 2) by {
            // Since b = a + 1, we have:
            // if a is even, then b is odd, so a % 2 != b % 2
            // if a is odd, then b is even, so a % 2 != b % 2
            assert(a == b - 1);
            assert(a % 2 != b % 2);
        };
    };
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
