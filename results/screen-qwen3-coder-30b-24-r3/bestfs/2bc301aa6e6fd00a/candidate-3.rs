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
    if buffer_size == 1 {
        assert(log_entry_alive_value(i, buffer_size) == true);
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == true);
        assert(false);
    } else {
        let offset = buffer_size as int;
        let lhs = i / offset;
        let rhs = (i + offset) / offset;
        assert(lhs % 2 == rhs % 2 || lhs % 2 != rhs % 2);
        if lhs % 2 == rhs % 2 {
            // In this case, both expressions evaluate to the same parity, so we must show they're different.
            // The key insight is that (i + buffer_size) / buffer_size = i / buffer_size + 1,
            // when there's no overflow in division.
            lemma_log_s(2, lhs + 1);
            lemma_log_s(2, rhs + 1);
            assert(lhs + 1 == rhs + 1);
            assert(lhs % 2 == rhs % 2);
            assert(false);
        } else {
            assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
        }
    }
}


}
