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
    let log_i_plus = (i + (buffer_size as int)) / buffer_size as int;
    
    // Prove that (i + buffer_size) / buffer_size == i / buffer_size + 1
    // This requires using the division lemma from vstd::arithmetic::div_mod
    assert(log_i_plus == log_i + 1) by {
        // We need to prove that (i + buffer_size) / buffer_size == i / buffer_size + 1
        // This is true because i + buffer_size = (i / buffer_size) * buffer_size + (i % buffer_size) + buffer_size
        // which equals ((i / buffer_size) + 1) * buffer_size + (i % buffer_size)
        // So when we divide by buffer_size, we get (i / buffer_size) + 1
        // We can use the lemma about modular arithmetic to establish this
        // But we can also directly prove it by case analysis:
        // Case 1: i % buffer_size == 0, then i = (i / buffer_size) * buffer_size
        // Case 2: i % buffer_size > 0, then (i + buffer_size) % buffer_size == i % buffer_size
        // So in both cases, the quotient increases by 1.
        // Let's prove this directly:
        let q = i / buffer_size as int;
        let r = i % buffer_size as int;
        assert(i == q * buffer_size as int + r);
        assert(i + buffer_size as int == q * buffer_size as int + r + buffer_size as int);
        assert(i + buffer_size as int == (q + 1) * buffer_size as int + r);
        // Now we can show that (i + buffer_size) / buffer_size = q + 1
        // We know that 0 <= r < buffer_size, so 0 <= r + buffer_size < 2 * buffer_size
        // Therefore, (q + 1) * buffer_size <= i + buffer_size < (q + 2) * buffer_size
        // So the quotient of (i + buffer_size) / buffer_size is indeed q + 1
        assert((i + buffer_size as int) / buffer_size as int == q + 1);
    };
    
    assert(((log_i % 2) == 0) != ((log_i_plus % 2) == 0)) by {
        // Since log_i_plus == log_i + 1, we have:
        // (log_i % 2 == 0) iff (log_i_plus % 2 == 1)
        // (log_i % 2 == 1) iff (log_i_plus % 2 == 0)
        // Therefore, the two cannot be equal.
        assert(log_i_plus == log_i + 1);
        let a = log_i % 2;
        let b = log_i_plus % 2;
        assert(b == (log_i + 1) % 2);
        // If a == 0, then b == 1 because (log_i + 1) % 2 = (log_i % 2 + 1) % 2 = 1
        // If a == 1, then b == 0 because (log_i + 1) % 2 = (log_i % 2 + 1) % 2 = 0
        assert(a != b);
    };
}


}
