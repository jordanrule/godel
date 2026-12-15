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
    let logical1 = i;
    let logical2 = i + (buffer_size as int);
    let quot1 = logical1 / buffer_size as int;
    let quot2 = logical2 / buffer_size as int;
    let rem1 = quot1 % 2;
    let rem2 = quot2 % 2;
    
    assert(quot2 == quot1 + 1) by {
        assert(quot2 * buffer_size as int == logical2);
        assert(quot1 * buffer_size as int == logical1);
        assert(logical2 == logical1 + buffer_size as int);
        assert(quot2 * buffer_size as int == quot1 * buffer_size as int + buffer_size as int);
        assert(quot2 == quot1 + 1);
    }
    
    assert(rem2 == (quot1 + 1) % 2) by {
        assert(quot2 == quot1 + 1);
        assert(rem2 == quot2 % 2);
        assert((quot1 + 1) % 2 == quot2 % 2);
    }
    
    assert(rem1 != rem2) by {
        assert(rem1 == quot1 % 2);
        assert(rem2 == (quot1 + 1) % 2);
        if quot1 % 2 == 0 {
            assert(rem1 == 0);
            assert(rem2 == 1);
        } else {
            assert(rem1 == 1);
            assert(rem2 == 0);
        }
    }
    
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
