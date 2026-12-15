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
    let lhs = i / buffer_size as int;
    let rhs = (i + buffer_size as int) / buffer_size as int;
    let quotient_diff = rhs - lhs;
    assert(quotient_diff == 1) by {
        // Since buffer_size > 0, we have (i + buffer_size) / buffer_size == i / buffer_size + 1
        // when i is not divisible by buffer_size.
        // When i is divisible by buffer_size, we still get the same result because
        // (i + buffer_size) / buffer_size = i / buffer_size + 1.
        // This follows from integer division properties.
        // More precisely, for any integer a and positive integer b:
        // (a + b) / b = a / b + 1 if a % b != 0, or a / b otherwise.
        // But since we're working with integers, we can show it directly:
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        assert(i == q * (buffer_size as int) + r);
        assert((q * (buffer_size as int) + r + buffer_size as int) / (buffer_size as int) == (q * (buffer_size as int) + (buffer_size as int)) / (buffer_size as int));
        assert((q * (buffer_size as int) + (buffer_size as int)) / (buffer_size as int) == q + 1);
        assert(rhs == q + 1);
        assert(lhs == q);
        assert(quotient_diff == 1);
    };
    let left_mod = lhs % 2;
    let right_mod = rhs % 2;
    assert(left_mod != right_mod) by {
        // If lhs % 2 == 0, then rhs % 2 == 1, and vice versa.
        // Because rhs = lhs + 1, so their remainders mod 2 differ.
        assert(right_mod == (lhs + 1) % 2);
        assert(left_mod == lhs % 2);
        assert(left_mod != right_mod);
    };
}


}
