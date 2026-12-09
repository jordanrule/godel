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
    assert(log_i_plus == log_i + 1) by {
        // Use arithmetic lemma about division and addition
        // For any integer x and positive d: (x + d) / d == x / d + 1
        // This is a standard property of integer division
        assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
    };
    
    // Prove the first equivalence
    assert(log_entry_alive_value(i, buffer_size) == ((log_i % 2) == 0)) by {
        reveal(log_entry_alive_value);
        // The definition of log_entry_alive_value is ((logical / buffer_size as int) % 2) == 0
        // So for logical = i, we have (i / buffer_size as int) % 2 == 0
        // Which is exactly (log_i % 2) == 0
    };
    
    // Prove the second equivalence
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((log_i_plus % 2) == 0)) by {
        reveal(log_entry_alive_value);
        // For logical = i + buffer_size, we have ((i + buffer_size) / buffer_size as int) % 2 == 0
        // Which is (log_i_plus % 2) == 0
    };
    
    // Prove that (log_i % 2) != (log_i_plus % 2)
    // Since log_i_plus = log_i + 1, we have log_i_plus % 2 = (log_i + 1) % 2
    // This means that one of them is even and the other is odd
    assert((log_i % 2) != (log_i_plus % 2)) by {
        // Case analysis:
        // If log_i is even, then log_i % 2 == 0, and log_i_plus % 2 == 1
        // If log_i is odd, then log_i % 2 == 1, and log_i_plus % 2 == 0
        // So they are never equal
        assert((log_i % 2) == 0 ==> (log_i_plus % 2) == 1);
        assert((log_i % 2) == 1 ==> (log_i_plus % 2) == 0);
        assert((log_i % 2) != (log_i_plus % 2));
    };
}


}
