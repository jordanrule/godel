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
    let val1 = log_entry_alive_value(i, buffer_size);
    let val2 = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    
    assert(val1 == ((i / buffer_size as int) % 2) == 0);
    assert(val2 == (((i + (buffer_size as int)) / buffer_size as int) % 2) == 0);
    
    // Prove (i + buffer_size) / buffer_size == i / buffer_size + 1
    assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1) by {
        lemma_div_nonincreasing(i + buffer_size as int, buffer_size as int);
        lemma_div_by_self(buffer_size as int);
        assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
    };
    
    // Prove ((i + buffer_size) / buffer_size) % 2 == (i / buffer_size + 1) % 2
    assert(((i + buffer_size as int) / buffer_size as int) % 2 == (i / buffer_size as int + 1) % 2) by {
        assert((i + buffer_size as int) / buffer_size as int == i / buffer_size as int + 1);
        assert((i / buffer_size as int + 1) % 2 == (i / buffer_size as int) % 2 + 1);
    };
    
    // Prove that val1 and val2 are different
    assert(val1 == ((i / buffer_size as int) % 2) == 0);
    assert(val2 == (((i + (buffer_size as int)) / buffer_size as int) % 2) == 0);
    assert(val1 == val2 ==> false);
}


}
