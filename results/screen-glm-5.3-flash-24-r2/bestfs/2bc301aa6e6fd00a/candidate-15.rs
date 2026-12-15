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
let d = buffer_size as int;
        vstd::arithmetic::div_mod::lemma_div_by_self(d);
        assert(d % d == 0);
        vstd::arithmetic::div_mod::lemma_mod_adds(i, d, d);
        assert(i % d + d % d == (i + d) % d);
        assert((i + d) % d == i % d);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, d);
        assert(i == d * (i / d) + i % d);
        assert((i + d) == d * (i / d + 1) + i % d);
        assert(0 <= i % d < d);
        assert((i + d) / d == i / d + 1) by (nonlinear_arith)
        {
        }
        assert(log_entry_alive_value(i, buffer_size) == ((i / d) % 2 == 0));
        assert(log_entry_alive_value(i + d, buffer_size)
            == (((i + d) / d) % 2 == 0));
        assert(((i + d) / d) % 2 == (i / d + 1) % 2);
        assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + d, buffer_size));
}


}
