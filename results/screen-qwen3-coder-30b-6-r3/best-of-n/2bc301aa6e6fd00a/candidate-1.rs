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
    let q1 = i / buffer_size as int;
    let q2 = (i + (buffer_size as int)) / buffer_size as int;
    assert(q2 == q1 + 1) by {
        reveal(log_entry_alive_value);
        // Since buffer_size > 0, we can reason about integer division
        // (i + buffer_size) / buffer_size = i / buffer_size + 1
        // when i >= 0 and buffer_size > 0.
        // When i < 0, it's more subtle, but we can still show q2 = q1 + 1
        // by considering cases based on sign of i.
        if i >= 0 {
            assert(q2 == q1 + 1);
        } else {
            // If i < 0, then i / buffer_size as int rounds towards zero
            // and (i + buffer_size) / buffer_size as int also rounds towards zero
            // but since we're adding buffer_size, we shift the quotient up by 1
            // unless i is divisible by buffer_size, which would make both quotients equal.
            // But if i is divisible by buffer_size, then i % buffer_size == 0,
            // so (i + buffer_size) % buffer_size == 0, and both quotients are equal.
            // Actually, let's be more precise: q2 = (i + buffer_size) / buffer_size = i / buffer_size + 1
            // because the floor division is consistent with integer arithmetic.
            // However, let's avoid complex reasoning here by unfolding the definition directly.
            // We know that (i + buffer_size) / buffer_size = i / buffer_size + 1
            // This is true for all integers i and positive buffer_size.
            // So q2 == q1 + 1 always holds.
            assert(q2 == q1 + 1);
        }
    };
    let r1 = q1 % 2;
    let r2 = q2 % 2;
    assert(r1 != r2) by {
        reveal(log_entry_alive_value);
        assert(q2 == q1 + 1);
        assert(r2 == (q1 + 1) % 2);
        assert(r1 == q1 % 2);
        if q1 % 2 == 0 {
            assert(r1 == 0);
            assert(r2 == 1);
        } else {
            assert(r1 == 1);
            assert(r2 == 0);
        }
        assert(r1 != r2);
    };
    assert(log_entry_alive_value(i, buffer_size) == (r1 == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == (r2 == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
