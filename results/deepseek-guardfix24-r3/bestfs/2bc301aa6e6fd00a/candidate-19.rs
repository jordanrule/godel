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

proof fn lemma_quotient_parity_flip(i: int, d: nat)
    requires
        d > 0,
    ensures
        log_entry_alive_value(i, d) != log_entry_alive_value(i + (d as int), d),
{
    let q: int = i / (d as int);
    assert((i + (d as int)) / (d as int) == q + 1);
    assert(0 <= q % 2 && q % 2 < 2);
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
        assert(log_entry_alive_value(i, d));
        assert(!log_entry_alive_value(i + (d as int), d));
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
        assert(!log_entry_alive_value(i, d));
        assert(log_entry_alive_value(i + (d as int), d));
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
let q: int = i / (d as int);
    assert(i == q * (d as int) + i % (d as int));
    assert(0 <= i % (d as int) < d as int);
    assert((i + (d as int)) == (q + 1) * (d as int) + i % (d as int));
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        i + (d as int),
        d as int,
        q + 1,
        i % (d as int),
    );
    assert((i + (d as int)) / (d as int) == q + 1);
    assert(0 <= q % 2 && q % 2 < 2);
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
        assert(log_entry_alive_value(i, d));
        assert(!log_entry_alive_value(i + (d as int), d));
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
        assert(!log_entry_alive_value(i, d));
        assert(log_entry_alive_value(i + (d as int), d));
    }
}


}
