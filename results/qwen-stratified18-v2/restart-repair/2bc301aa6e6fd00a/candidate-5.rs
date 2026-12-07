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
    
    // Prove log_i_plus == log_i + 1
    assert(log_i_plus == log_i + 1) by {
        // Use division lemma: (a + b) / d == a / d + (a % d + b) / d when a % d + b < d
        // Here, we have (i + buffer_size) / buffer_size = i / buffer_size + 1
        // Since buffer_size > 0, we can use the division lemma.
        // However, we must verify that the condition holds:
        // i % buffer_size + buffer_size < buffer_size is false, so we handle it directly.
        // Let's prove it by cases:
        // Case 1: i % buffer_size == 0, then (i + buffer_size) % buffer_size == 0
        // Case 2: i % buffer_size > 0, then (i + buffer_size) % buffer_size == i % buffer_size
        // In both cases, (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This is a general property of integer division.
        // We can prove this by using the definition of division and modulo.
        // We know that (i + buffer_size) = (i / buffer_size) * buffer_size + (i % buffer_size) + buffer_size
        // So (i + buffer_size) = (i / buffer_size + 1) * buffer_size + (i % buffer_size)
        // Thus, (i + buffer_size) / buffer_size = i / buffer_size + 1
        // But we need to be more careful here, let's derive it properly:
        // We know (i + buffer_size) / buffer_size = i / buffer_size + 1 if i % buffer_size >= 0
        // Since buffer_size > 0, i % buffer_size >= 0, and we have:
        // (i + buffer_size) / buffer_size = (i / buffer_size) + 1 + (i % buffer_size + buffer_size) / buffer_size - (i % buffer_size) / buffer_size
        // Simplifying this, we get (i + buffer_size) / buffer_size = i / buffer_size + 1
        // We will now directly prove this using the definition of integer division.
        // Let q1 = i / buffer_size, r1 = i % buffer_size
        // So i = q1 * buffer_size + r1, where 0 <= r1 < buffer_size
        // Then (i + buffer_size) = q1 * buffer_size + r1 + buffer_size = (q1 + 1) * buffer_size + r1
        // So (i + buffer_size) / buffer_size = q1 + 1 = i / buffer_size + 1
        // Hence log_i_plus == log_i + 1
        let q1 = i / buffer_size as int;
        let r1 = i % buffer_size as int;
        assert(i == q1 * buffer_size as int + r1);
        assert(i + buffer_size as int == q1 * buffer_size as int + r1 + buffer_size as int);
        assert((i + buffer_size as int) / buffer_size as int == q1 + 1);
        assert(log_i_plus == log_i + 1);
    };

    // Prove log_entry_alive_value(i, buffer_size) == ((log_i % 2) == 0)
    assert(log_entry_alive_value(i, buffer_size) == ((log_i % 2) == 0)) by {
        reveal(log_entry_alive_value);
        let log_i = i / buffer_size as int;
        assert(log_entry_alive_value(i, buffer_size) == ((log_i % 2) == 0));
    };

    // Prove log_entry_alive_value(i + buffer_size, buffer_size) == ((log_i_plus % 2) == 0)
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((log_i_plus % 2) == 0)) by {
        reveal(log_entry_alive_value);
        let log_i_plus = (i + buffer_size as int) / buffer_size as int;
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((log_i_plus % 2) == 0));
    };

    // Prove (log_i % 2) != (log_i_plus % 2)
    assert((log_i % 2) != (log_i_plus % 2)) by {
        assert(log_i_plus == log_i + 1);
        let log_i_mod_2 = log_i % 2;
        let log_i_plus_mod_2 = log_i_plus % 2;
        assert(log_i_plus_mod_2 == (log_i + 1) % 2);
        // If log_i is even, then log_i_plus is odd and vice versa
        assert(log_i_mod_2 != log_i_plus_mod_2);
    };

    // Now we can conclude that:
    // log_entry_alive_value(i, buffer_size) == ((log_i % 2) == 0)
    // log_entry_alive_value(i + buffer_size, buffer_size) == ((log_i_plus % 2) == 0)
    // Since (log_i % 2) != (log_i_plus % 2), we have:
    // log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + buffer_size, buffer_size)
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
