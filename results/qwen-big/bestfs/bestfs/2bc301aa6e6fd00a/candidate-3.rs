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
    let a = i / buffer_size as int;
    let b = (i + (buffer_size as int)) / buffer_size as int;
    let c = a % 2;
    let d = b % 2;

    // Use lemma_mod_adds to split the modular arithmetic
    lemma_mod_adds(i, buffer_size as int, buffer_size);
    assert((i + (buffer_size as int)) % buffer_size == i % buffer_size);

    // Prove that a % 2 != b % 2
    assert(a % 2 != b % 2) by {
        // Since (i + buffer_size) / buffer_size = i / buffer_size + 1,
        // we have b = a + 1, so b % 2 = (a + 1) % 2 = (a % 2 + 1) % 2
        assert(b == a + 1);
        assert(b % 2 == (a % 2 + 1) % 2);
        assert((a % 2 + 1) % 2 != a % 2);
    }

    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
