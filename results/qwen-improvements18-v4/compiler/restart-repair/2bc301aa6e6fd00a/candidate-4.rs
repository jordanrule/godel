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
    let log_i = i / buffer_size as int;
    let log_i_plus = (i + buffer_size as int) / buffer_size as int;
    assert(log_i_plus == log_i + 1) by {
        // Prove that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This follows from the definition of integer division and the fact that buffer_size > 0
        // We use the lemma that for integers a, b with b > 0, (a + b) / b = a / b + 1 when a >= 0
        // When a < 0, we need to be more careful, but in our case, i is an int, and buffer_size > 0
        // We can prove this directly using arithmetic properties.
        // Let's break it down:
        // Let q = i / buffer_size, r = i % buffer_size, so i = q * buffer_size + r where 0 <= r < buffer_size
        // Then (i + buffer_size) = (q * buffer_size + r) + buffer_size = (q + 1) * buffer_size + r
        // So (i + buffer_size) / buffer_size = q + 1
        // This is valid for all integers i, buffer_size > 0
        // We can also use the fact that for integer division:
        // (a + b) / b = a / b + (a % b + b) / b - (a % b) / b = a / b + 1 (when a % b + b < b)
        // which simplifies to a / b + 1 when a % b >= 0.
        // This is a general property of integer arithmetic.
        // Z3 can prove this directly, but to make it explicit:
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        assert(i == q * buffer_size + r);
        assert(i + buffer_size as int == (q + 1) * buffer_size + r);
        assert((i + buffer_size as int) / buffer_size as int == q + 1);
        assert(log_i_plus == log_i + 1);
    };
    let parity_i = log_i % 2;
    let parity_i_plus = log_i_plus % 2;
    assert(parity_i_plus == 1 - parity_i) by {
        // log_i_plus = log_i + 1
        // parity_i = log_i % 2
        // parity_i_plus = (log_i + 1) % 2
        // We need to show that (log_i + 1) % 2 == 1 - (log_i % 2)
        // Case 1: log_i % 2 == 0, then (log_i + 1) % 2 == 1, and 1 - 0 = 1
        // Case 2: log_i % 2 == 1, then (log_i + 1) % 2 == 0, and 1 - 1 = 0
        assert(log_i_plus == log_i + 1);
        assert(parity_i == log_i % 2);
        assert(parity_i_plus == log_i_plus % 2);
        assert(parity_i_plus == (log_i + 1) % 2);
        assert(log_i % 2 == 0 ==> (log_i + 1) % 2 == 1);
        assert(log_i % 2 == 1 ==> (log_i + 1) % 2 == 0);
        assert(parity_i_plus == 1 - parity_i);
    };
    // Now we can prove the main equivalences:
    // log_entry_alive_value(i, buffer_size) == (parity_i == 0)
    // log_entry_alive_value(i + buffer_size, buffer_size) == (parity_i_plus == 0)
    // and their negation.
    // We need to unfold the spec definition.
    reveal(log_entry_alive_value);
    assert(log_entry_alive_value(i, buffer_size) == (parity_i == 0)) by {
        // This is the definition of log_entry_alive_value
        reveal(log_entry_alive_value);
        assert(log_i == i / buffer_size as int);
        assert(parity_i == log_i % 2);
        assert(log_entry_alive_value(i, buffer_size) == ((i / buffer_size as int) % 2 == 0));
        assert(log_entry_alive_value(i, buffer_size) == (parity_i == 0));
    };
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (parity_i_plus == 0)) by {
        reveal(log_entry_alive_value);
        assert(log_i_plus == (i + buffer_size as int) / buffer_size as int);
        assert(parity_i_plus == log_i_plus % 2);
        assert(log_entry_alive_value(i + buffer_size as int, buffer_size) == ((i + buffer_size as int) / buffer_size as int) % 2 == 0);
        assert(log_entry_alive_value(i + buffer_size as int, buffer_size) == (parity_i_plus == 0));
    };
    // Finally, the negation:
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size)) by {
        // From earlier:
        // log_entry_alive_value(i, buffer_size) == (parity_i == 0)
        // log_entry_alive_value(i + buffer_size, buffer_size) == (parity_i_plus == 0)
        // parity_i_plus == 1 - parity_i
        // So if parity_i == 0 then parity_i_plus == 1, and vice versa.
        // Therefore (parity_i == 0) != (parity_i_plus == 0)
        assert(log_entry_alive_value(i, buffer_size) == (parity_i == 0));
        assert(log_entry_alive_value(i + buffer_size as int, buffer_size) == (parity_i_plus == 0));
        assert(parity_i_plus == 1 - parity_i);
        assert(parity_i == 0 ==> parity_i_plus == 1);
        assert(parity_i == 1 ==> parity_i_plus == 0);
        assert(parity_i == 0 != parity_i_plus == 0);
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + buffer_size as int, buffer_size));
    };
}


}
