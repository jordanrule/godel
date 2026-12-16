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

proof fn lemma_div_add_one(i: int, b: nat)
    requires
        b > 0,
    ensures
        (i + (b as int)) / (b as int) == i / (b as int) + 1,
{
    vstd::arithmetic::div_mod::lemma_div_plus_one(i, b as int);
    assert((i + (b as int)) / (b as int) == i / (b as int) + 1);
}

proof fn lemma_mod2_flip(q: int)
    ensures
        (q % 2 == 0) != ((q + 1) % 2 == 0),
{
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
    }
}

proof fn lemma_div_add_one(i: int, b: nat)
    requires
        b > 0,
    ensures
        (i + (b as int)) / (b as int) == i / (b as int) + 1,
{
    assert((i + (b as int)) / (b as int) == i / (b as int) + 1);
}

proof fn lemma_mod2_flip(q: int)
    ensures
        (q % 2 == 0) != ((q + 1) % 2 == 0),
{
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let b: int = buffer_size as int;
    assert(b > 0);
    lemma_div_add_one(i, buffer_size);
    lemma_mod2_flip(i / b);
    assert((i + b) / b == i / b + 1);
    assert(log_entry_alive_value(i, buffer_size) == (((i / b) % 2) == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((((i + b) / b) % 2) == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((((i / b) + 1) % 2) == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));
}


}
