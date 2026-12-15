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
    let b = (i + buffer_size as int) / buffer_size as int;
    assert(a % 2 != b % 2) by {
        assert(b == a + 1) by {
            // Since buffer_size > 0, we have (i + buffer_size) / buffer_size == i / buffer_size + 1
            // when i is not a multiple of buffer_size. When i is a multiple, it depends on the
            // truncating division behavior, but we can still show that the parity differs.
            // The key insight is that adding buffer_size shifts us to the next "cycle" of size buffer_size.
            // Therefore, (i + buffer_size) / buffer_size == i / buffer_size + 1.
            // This holds because integer division truncates towards zero.
            // So if i = q * buffer_size + r where 0 <= r < buffer_size,
            // then i + buffer_size = (q+1) * buffer_size + r, so (i + buffer_size) / buffer_size = q + 1.
            // Hence, the quotient increases by 1, which changes the parity of (quotient % 2).
            // Let's formalize this:
            let q = i / buffer_size as int;
            let r = i % buffer_size as int;
            assert(i == q * buffer_size as int + r) by {
                // By definition of quotient and remainder
                assert(q * buffer_size as int + r == i);
            };
            assert((i + buffer_size as int) == (q + 1) * buffer_size as int + r) by {
                // Distribute and rearrange
                assert((q + 1) * buffer_size as int + r == q * buffer_size as int + buffer_size as int + r);
                assert(q * buffer_size as int + buffer_size as int + r == i + buffer_size as int);
            };
            assert((i + buffer_size as int) / buffer_size as int == q + 1) by {
                // This follows from the division algorithm and properties of integer division
                // If i = q * buffer_size + r, then (i + buffer_size) = (q + 1) * buffer_size + r
                // Thus, (i + buffer_size) / buffer_size = q + 1
                // We can also argue directly that adding buffer_size increments the quotient.
            };
            // Now we know b == a + 1.
            // So a % 2 != b % 2 because (a + 1) % 2 != a % 2 for any integer a.
        }
        // Now we know that a % 2 != b % 2, so (a % 2) != (b % 2)
        // Which means log_entry_alive_value(i) = (a % 2) != (b % 2) = log_entry_alive_value(i + buffer_size)
    }
}


}
