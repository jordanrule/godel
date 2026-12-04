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
    assert(a != b) by {
        // We show that (i + buffer_size) / buffer_size = i / buffer_size + 1
        // by using the property that (i + buffer_size) % buffer_size == i % buffer_size
        // and the fact that buffer_size > 0.
        let r = i % buffer_size as int;
        assert(r >= 0) by {
            vstd::arithmetic::div_mod::lemma_mod_self_0(buffer_size as int);
        }
        assert(r < buffer_size as int) by {
            vstd::arithmetic::div_mod::lemma_mod_self_0(buffer_size as int);
        }
        assert((i + (buffer_size as int)) % buffer_size as int == i % buffer_size as int) by {
            vstd::arithmetic::div_mod::lemma_mod_adds(i, buffer_size as int, buffer_size as int);
        };
        // Now, using the definition of integer division:
        // i = q * buffer_size + r where 0 <= r < buffer_size
        // (i + buffer_size) = (q + 1) * buffer_size + r
        // So the quotient increases by 1.
        assert(a + 1 == b);
    };
    assert(a % 2 != b % 2);
}


}
