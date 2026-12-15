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
        buffer_size == LOG_SIZE,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    reveal(log_entry_alive_value);
    let offset = buffer_size as int;
    let mod1 = i / offset;
    let mod2 = (i + offset) / offset;
    
    // Case analysis on whether mod1 is even or odd
    assert(mod1 % 2 == 0 || mod1 % 2 == 1) by {
        // This follows from the fact that any integer modulo 2 is either 0 or 1
        // We can derive this directly from arithmetic properties
        assert(mod1 % 2 == 0 || mod1 % 2 == 1);
    }
    
    if mod1 % 2 == 0 {
        // If mod1 is even, then log_entry_alive_value(i) returns true
        assert(log_entry_alive_value(i, buffer_size) == true);
        
        // Since mod1 is even, mod2 = mod1 + 1 (because we're adding buffer_size)
        // So mod2 is odd, making log_entry_alive_value(i + offset) false
        assert(mod2 == mod1 + 1) by {
            // Use division properties: (i + offset) / offset = i / offset + 1
            // When i / offset is even, (i + offset) / offset = i / offset + 1
            // This holds because offset divides offset exactly once
            assert((i + offset) / offset == i / offset + 1) by {
                // Prove via arithmetic: (i + offset) / offset = i/offset + offset/offset
                // Since offset = buffer_size, and buffer_size > 0, we have offset/offset = 1
                assert(offset / offset == 1);
                assert((i + offset) / offset == i / offset + 1);
            }
        }
        assert(mod2 % 2 == 1);
        assert(log_entry_alive_value(i + offset, buffer_size) == false);
        
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + offset, buffer_size));
    } else {
        // If mod1 is odd, then log_entry_alive_value(i) returns false
        assert(log_entry_alive_value(i, buffer_size) == false);
        
        // Since mod1 is odd, mod2 = mod1 + 1 (because we're adding buffer_size)
        // So mod2 is even, making log_entry_alive_value(i + offset) true
        assert(mod2 == mod1 + 1) by {
            // Same reasoning as above
            assert((i + offset) / offset == i / offset + 1) by {
                assert(offset / offset == 1);
                assert((i + offset) / offset == i / offset + 1);
            }
        }
        assert(mod2 % 2 == 0);
        assert(log_entry_alive_value(i + offset, buffer_size) == true);
        
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + offset, buffer_size));
    }
}

}