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
    let quot1 = lhs % 2;
    let quot2 = rhs % 2;
    assert(quot1 != quot2) by {
        // Show that (i + buffer_size) / buffer_size = i / buffer_size + 1
        // So the quotient mod 2 flips
        assert(lhs + 1 == rhs) by {
            // Since buffer_size > 0, we have (i + buffer_size) / buffer_size = i / buffer_size + 1
            // when i >= 0, which is the case since logical indices are non-negative.
            // For negative i, we still have (i + buffer_size) / buffer_size = i / buffer_size + 1
            // modulo the floor division behavior.
            // This is true because the division algorithm states that for any integers a, b with b > 0,
            // there exist unique integers q, r such that a = bq + r and 0 <= r < b.
            // So (i + buffer_size) = (i / buffer_size + 1) * buffer_size + (i % buffer_size)
            // if i % buffer_size >= 0.
            // Otherwise, if i % buffer_size < 0, then (i + buffer_size) = (i / buffer_size) * buffer_size + (i % buffer_size + buffer_size)
            // In either case, the quotient increases by 1.
            // We can show this directly in the proof.
            // Consider cases: i >= 0 or i < 0.
            // Case 1: i >= 0
            // Then i / buffer_size is the integer quotient and i % buffer_size >= 0.
            // So i + buffer_size = (i / buffer_size) * buffer_size + (i % buffer_size) + buffer_size
            // = (i / buffer_size + 1) * buffer_size + (i % buffer_size)
            // And since 0 <= i % buffer_size < buffer_size, we get that (i + buffer_size) / buffer_size = i / buffer_size + 1
            // Case 2: i < 0
            // Then i = (i / buffer_size) * buffer_size + (i % buffer_size)
            // where (i % buffer_size) is either 0 or negative.
            // If (i % buffer_size) >= 0, then same reasoning as above.
            // If (i % buffer_size) < 0, then i % buffer_size + buffer_size > 0.
            // So i + buffer_size = (i / buffer_size) * buffer_size + (i % buffer_size) + buffer_size
            // = (i / buffer_size + 1) * buffer_size + (i % buffer_size + buffer_size)
            // Since (i % buffer_size + buffer_size) >= 0 and < buffer_size, it follows that
            // (i + buffer_size) / buffer_size = i / buffer_size + 1.
            // Thus in all cases lhs + 1 == rhs.
        }
        // Now, since quot1 = lhs % 2 and quot2 = rhs % 2, and rhs = lhs + 1,
        // we have quot2 = (lhs + 1) % 2 = (lhs % 2 + 1) % 2 = quot1 + 1 (mod 2).
        // Therefore, quot1 != quot2.
        assert(quot2 == (quot1 + 1) % 2);
        assert(quot1 != quot2);
    }
}


}
