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
    let a = i / buffer_size as int;
    let b = (i + (buffer_size as int)) / buffer_size as int;
    assert(a % 2 != b % 2) by {
        assert(b == a + 1) by {
            let q = i / buffer_size as int;
            let r = i % buffer_size as int;
            assert(i == q * buffer_size as int + r) by {
                arithmetic::lemma_div_mod(i, buffer_size as int);
            };
            assert(i + (buffer_size as int) == (q + 1) * buffer_size as int + r) by {
                arithmetic::lemma_div_mod(i + (buffer_size as int), buffer_size as int);
            };
            assert((i + (buffer_size as int)) / buffer_size as int == q + 1) by {
                arithmetic::lemma_div_mod(i + (buffer_size as int), buffer_size as int);
            };
        };
        assert(a % 2 != (a + 1) % 2);
    };
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));
}


}
