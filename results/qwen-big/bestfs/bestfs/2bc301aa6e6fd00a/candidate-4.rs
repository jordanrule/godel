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
        assert forall|x: int, y: int| #[trigger] (x + y) / buffer_size as int == x / buffer_size as int + y / buffer_size as int && y % buffer_size as int == y && 0 <= y % buffer_size as int < buffer_size as int implies x / buffer_size as int + y / buffer_size as int == (x + y) / buffer_size as int by {
            // This is a known property of integer division
        };
        assert((i + (buffer_size as int)) / buffer_size as int == i / buffer_size as int + 1);
    };
    let parity_a = a % 2;
    let parity_b = b % 2;
    assert(parity_a != parity_b) by {
        assert(parity_a == 0 && parity_b == 1 || parity_a == 1 && parity_b == 0) by {
            assert(parity_b == (a + 1) % 2);
            assert(parity_a == a % 2);
            assert(a % 2 != (a + 1) % 2) by {
                lemma_mod_subtraction(a, 1, 2);
            }
        }
    };
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
