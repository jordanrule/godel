use vstd::prelude::*;
use vstd::arithmetic::logarithm::lemma_log_s;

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
        if buffer_size as int > 0 {
            // Use lemma_log_s to show that (i + buffer_size) / buffer_size == i / buffer_size + 1
            // when i >= 0 and buffer_size > 0
            lemma_log_s(buffer_size as int, i + buffer_size as int);
            lemma_log_s(buffer_size as int, i);
            
            // Since we're dealing with integer division, we can show that:
            // (i + buffer_size) / buffer_size = i / buffer_size + 1
            // This holds because we're adding exactly one buffer_size
            assert(log_i_plus == log_i + 1);
        } else {
            // This case should not happen due to precondition buffer_size > 0
            assert(false);
        }
    };
    
    let parity_i = log_i % 2;
    let parity_i_plus = log_i_plus % 2;
    
    assert(parity_i_plus == (log_i + 1) % 2) by {
        assert(log_i_plus == log_i + 1);
        assert((log_i + 1) % 2 == log_i % 2 + 1 - 2 * ((log_i % 2 + 1) / 2));
        assert((log_i + 1) % 2 == (log_i % 2 + 1) % 2);
        assert((log_i % 2 + 1) % 2 == (log_i % 2 + 1) - 2 * ((log_i % 2 + 1) / 2));
        assert((log_i % 2 + 1) % 2 == (log_i % 2) + 1 - 2 * ((log_i % 2 + 1) / 2));
        assert(parity_i_plus == parity_i + 1 - 2 * ((parity_i + 1) / 2));
        assert(parity_i_plus == (parity_i + 1) % 2);
    };
    
    // Now we analyze the two cases for parity
    if parity_i == 0 {
        assert(parity_i_plus == 1);
        assert(log_entry_alive_value(i, buffer_size) == true);
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == false);
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    } else {
        assert(parity_i == 1);
        assert(parity_i_plus == 0);
        assert(log_entry_alive_value(i, buffer_size) == false);
        assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == true);
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
    }
}

}