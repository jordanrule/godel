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
        // We know that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // when i is not divisible by buffer_size, or i / buffer_size + 1 if it is,
        // since adding buffer_size shifts us to the next "cycle".
        // More precisely, we can reason:
        //   (i + buffer_size) / buffer_size = i / buffer_size + (i % buffer_size + buffer_size) / buffer_size
        //   Since buffer_size > 0 and i % buffer_size < buffer_size, we have:
        //   (i % buffer_size + buffer_size) / buffer_size == 1
        // So (i + buffer_size) / buffer_size = i / buffer_size + 1
        // The difference is exactly 1.
        // This follows from integer division properties.
        // Specifically, for any integer a and positive integer b:
        //   (a + b) / b = a / b + 1 if a % b != 0
        //   (a + b) / b = a / b + 1 if a % b == 0 (since a + b = (a/b + 1)*b)
        // So in both cases, the quotient increases by 1.
        // Thus, rhs - lhs == 1.
        assert(rhs - lhs == 1);
    };
    // Now we want to show that:
    // (lhs % 2) != (rhs % 2)
    // Which is equivalent to:
    // (lhs % 2) != ((lhs + 1) % 2)
    // Which is always true because lhs % 2 and (lhs + 1) % 2 are always different.
    assert(lhs % 2 != (lhs + 1) % 2);
}


}
