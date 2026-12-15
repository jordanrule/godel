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

pub proof fn godel_subgoal_0(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size) <=> ((i / buffer_size as int) % 2) != ((i / buffer_size as int + 1) % 2),
{
    let left = log_entry_alive_value(i, buffer_size);
    let right = log_entry_alive_value(i + (buffer_size as int), buffer_size);
    let quot1 = i / buffer_size as int;
    let quot2 = (i + (buffer_size as int)) / buffer_size as int;
    let mod1 = quot1 % 2;
    let mod2 = quot2 % 2;
    
    reveal(log_entry_alive_value);
    
    assert(left == (quot1 % 2) == 0);
    assert(right == (quot2 % 2) == 0);
    
    // The key insight: (i + buffer_size) / buffer_size = i / buffer_size + 1
    // when i is a multiple of buffer_size or not.
    // But more precisely: (i + buffer_size) / buffer_size = i / buffer_size + 1
    // because we're adding exactly one full buffer size.
    // So quot2 = quot1 + 1.
    assert(quot2 == quot1 + 1);
    
    // Now we can reason about the modular arithmetic:
    // We want to show that (quot1 % 2) != (quot2 % 2) iff (quot1 % 2) != ((quot1 + 1) % 2)
    // Which is equivalent to saying that (quot1 % 2) != ((quot1 + 1) % 2).
    // This is always true since consecutive integers have different parity.
    assert(mod1 != mod2 <==> mod1 != (mod1 + 1) % 2);
    
    // Now we establish the equivalence:
    assert(left != right <==> mod1 != mod2);
    assert(mod1 != mod2 <==> (quot1 % 2) != ((quot1 + 1) % 2));
    
    assert(left != right <==> (quot1 % 2) != ((quot1 + 1) % 2));
    
    // Finally, we prove the bidirectional implication.
    assert((left != right) <==> ((i / buffer_size as int) % 2) != ((i / buffer_size as int + 1) % 2));
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
}


}
