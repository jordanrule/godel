use vstd::prelude::*;
use vstd::arithmetic::fundamental_div_mod::lemma_fundamental_div_mod;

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

proof fn div_shift(x: int, b: nat)
    requires
        b > 0,
    ensures
        (x + b as int) / b == x / b + 1,
{
    let bi: int = b as int;
    lemma_fundamental_div_mod(x, bi);
    lemma_fundamental_div_mod(x + bi, bi);
    let q: int = x / bi;
    let r: int = x % bi;
    assert(0 <= r < bi);
    let d: int = (x + bi) / bi;
    let m: int = (x + bi) % bi;
    assert(0 <= m < bi);
    assert(x + bi == bi * q + r);
    assert(x + bi == bi * d + m);
    assert(bi * d + m == bi * q + r);
    if d < q
    {
        assert(q - d >= 1);
        assert(bi * q - bi * d == m - r);
        assert(bi * (q - d) == m - r);
        assert(bi * (q - d) >= bi);
        assert(m - r < bi);
        assert(false);
    }
    else if d == q
    {
        assert(m == r);
        assert(x + bi == bi * q + r);
        assert(x + bi == x);
        assert(false);
    }
    else if d == q + 1
    {
        assert((x + bi) / bi == x / bi + 1);
    }
    else
    {
        assert(d - q >= 2);
        assert(bi * d - bi * q == r - m);
        assert(bi * (d - q) == r - m);
        assert(bi * (d - q) >= 2 * bi);
        assert(r - m < bi);
        assert(false);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let bs: int = buffer_size as int;
    div_shift(i, buffer_size);
    assert((i + bs) / bs == i / bs + 1);
    assert(log_entry_alive_value(i, buffer_size) == ((i / bs) % 2 == 0));
    assert(log_entry_alive_value(i + bs, buffer_size) == (((i / bs) + 1) % 2 == 0));
    assert((i / bs) % 2 != ((i / bs) + 1) % 2);
}

}