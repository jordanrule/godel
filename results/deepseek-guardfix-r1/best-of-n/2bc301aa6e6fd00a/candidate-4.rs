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

proof fn lemma_div_mod_decomp(x: int, d: int)
    requires
        d > 0,
    ensures
        0 <= x % d < d,
        x == (x / d) * d + x % d,
    decreases if x < 0 { -x + d } else { x },
{
    if x < 0 {
        if x + d < 0 {
            assert(-(x + d) + d == -x);
            assert(-x < -x + d);
        } else {
            assert(x + d < d);
            assert(d < -x + d);
        }
        lemma_div_mod_decomp(x + d, d);
        let q: int = (x + d) / d - 1;
        let r: int = (x + d) % d;
        assert(0 <= r < d);
        assert(x == q * d + r);
        lemma_fundamental_div_mod_converse(x, d, q, r);
    } else if x >= d {
        assert(x - d < x);
        lemma_div_mod_decomp(x - d, d);
        let q: int = (x - d) / d + 1;
        let r: int = (x - d) % d;
        assert(0 <= r < d);
        assert(x == q * d + r);
        lemma_fundamental_div_mod_converse(x, d, q, r);
    } else {
        assert(0 <= x < d);
        lemma_fundamental_div_mod_converse(x, d, 0, x);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let b: int = buffer_size as int;
    lemma_div_mod_decomp(i, b);

    let q: int = i / b;
    let r: int = i % b;

    assert(i == q * b + r);
    assert(0 <= r);
    assert(r < b);
    assert(i + b == (q + 1) * b + r);

    lemma_fundamental_div_mod_converse_div(i + b, b, q + 1, r);
    lemma_fundamental_div_mod_converse_mod(i + b, b, q + 1, r);

    assert((i + b) / b == q + 1);
    assert((i + b) % b == r);

    assert(0 <= q % 2);
    assert(q % 2 < 2);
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
