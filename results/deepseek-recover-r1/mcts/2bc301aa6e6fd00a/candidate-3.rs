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

proof fn lemma_euclid_decomp(x: int, m: int)
    requires
        m > 0,
    ensures
        x == (x / m) * m + x % m,
        0 <= x % m < m,
    decreases if x < 0 { -x + m } else { x },
{
    if x < 0 {
        lemma_euclid_decomp(x + m, m);
        let q: int = (x + m) / m - 1;
        let r: int = (x + m) % m;
        assert(x == q * m + r);
        lemma_fundamental_div_mod_converse_div(x, m, q, r);
        lemma_fundamental_div_mod_converse_mod(x, m, q, r);
    } else if x >= m {
        lemma_euclid_decomp(x - m, m);
        let q: int = (x - m) / m + 1;
        let r: int = (x - m) % m;
        assert(x == q * m + r);
        lemma_fundamental_div_mod_converse_div(x, m, q, r);
        lemma_fundamental_div_mod_converse_mod(x, m, q, r);
    } else {
        let q: int = 0;
        let r: int = x;
        assert(x == q * m + r);
        assert(0 <= r && r < m);
        lemma_fundamental_div_mod_converse_div(x, m, q, r);
        lemma_fundamental_div_mod_converse_mod(x, m, q, r);
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    let b: int = buffer_size as int;
    let q: int = i / b;
    let r: int = i % b;
    lemma_euclid_decomp(i, b);
    lemma_euclid_decomp(i + b, b);
    assert(b > 0);
    assert(i == q * b + r);
    assert(0 <= r && r < b);
    assert(i + b == (q + 1) * b + r);
    lemma_fundamental_div_mod_converse_div(i + b, b, q + 1, r);
    lemma_fundamental_div_mod_converse_mod(i + b, b, q + 1, r);
    assert((i + b) / b == q + 1);
    assert((i + b) % b == r);
    assert(0 <= q % 2 && q % 2 < 2);
    assert(q % 2 == 0 || q % 2 == 1);
    assert((q + 1) % 2 == 0 || (q + 1) % 2 == 1);
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
    }
    assert((q % 2 == 0) != ((q + 1) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) == (q % 2 == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == ((q + 1) % 2 == 0));
    assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + b, buffer_size));
}


}
