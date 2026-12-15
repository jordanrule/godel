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
    assert((i / buffer_size as int) % 2 == 0) != ((i + (buffer_size as int)) / buffer_size as int) % 2 == 0) by {
        let x = i / buffer_size as int;
        let y = (i + (buffer_size as int)) / buffer_size as int;
        assert(x % 2 == 0) != (y % 2 == 0) by {
            // Since y = x + 1, we have y % 2 != x % 2
            assert(y == x + 1) by {
                // This follows directly from the definition of y
            };
            // Now we show that (x % 2 == 0) != (y % 2 == 0)
            if x % 2 == 0 {
                assert(y % 2 == 1);
            } else {
                assert(y % 2 == 0);
            }
        }
    }
}


}
