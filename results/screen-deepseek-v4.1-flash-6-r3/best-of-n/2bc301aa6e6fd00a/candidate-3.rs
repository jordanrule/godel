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

proof fn lemma_div_shift(x: int, b: nat)
    requires
        b > 0,
    ensures
        (x + b as int) / (b as int) == x / (b as int) + 1,
{
    let d: int = b as int;
    let q: int = x / d;
    let r: int = x % d;
    assert(d > 0);
    assert(x == q * d + r);
    assert(0 <= r && r < d);
    assert(x + d == (q + 1) * d + r);
    assert((x + d) / d == q + 1);
}

proof fn lemma_mod2_neq(q: int)
    ensures
        (q + 1) % 2 != q % 2,
{
    let k: int = q / 2;
    let r: int = q % 2;
    assert(q == k * 2 + r);
    assert(0 <= r && r < 2);
    if r == 0 {
        assert(q + 1 == k * 2 + 1);
        assert((q + 1) % 2 == 1);
    } else {
        assert(r == 1);
        assert(q + 1 == (k + 1) * 2);
        assert((q + 1) % 2 == 0);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    assert(log_entry_alive_value(i, buffer_size)
        == (((i / (buffer_size as int)) % 2) == 0));
    assert(log_entry_alive_value(i + (buffer_size as int), buffer_size)
        == ((((i + (buffer_size as int)) / (buffer_size as int)) % 2) == 0));
    lemma_div_shift(i, buffer_size);
    let q: int = i / (buffer_size as int);
    lemma_mod2_neq(q);
    assert((q + 1) % 2 != q % 2);
    assert(((q + 1) % 2 == 0) != (q % 2 == 0));
}


}
