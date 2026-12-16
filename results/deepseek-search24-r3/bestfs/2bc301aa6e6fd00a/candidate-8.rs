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

proof fn lemma_div_add_one(i: int, b: int)
    requires
        b > 0,
    ensures
        (i + b) / b == i / b + 1,
{
    let q: int = i / b;
    let r: int = i % b;
    assert(0 <= r && r < b);
    assert(i == q * b + r);
    assert(i + b == (q + 1) * b + r);
    lemma_fundamental_div_mod_converse(i + b, b, q + 1, r);
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{

    let b: int = buffer_size as int;
    let q: int = i / b;
    assert(b > 0);
    lemma_div_add_one(i, b);
    assert((i + b) / b == q + 1);
    assert(0 <= q % 2 && q % 2 < 2);
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
    }
    assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((q + 1) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));

}


}
