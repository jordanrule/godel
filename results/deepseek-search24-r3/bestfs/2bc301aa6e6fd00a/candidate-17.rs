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

proof fn div_mod_decomp(i: int, b: int)
    requires
        b > 0,
    ensures
        i == (i / b) * b + i % b,
    decreases if i >= 0 { i } else { -i },
{
    if 0 <= i && i < b {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, b, 0, i);
        assert(i / b == 0);
        assert(i % b == i);
    } else if -b <= i && i < 0 {
        assert(0 <= i + b && i + b < b);
        assert(i == (-1) * b + (i + b));
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, b, -1, i + b);
        assert(i / b == -1);
        assert(i % b == i + b);
    } else if i >= b {
        div_mod_decomp(i - b, b);
        let qp: int = (i - b) / b;
        let r: int = (i - b) % b;
        assert(0 <= r && r < b);
        assert(i - b == qp * b + r);
        assert(i == (qp + 1) * b + r);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, b, qp + 1, r);
        assert(i / b == qp + 1);
        assert(i % b == r);
    } else {
        assert(i < -b);
        div_mod_decomp(i + b, b);
        let qp: int = (i + b) / b;
        let r: int = (i + b) % b;
        assert(0 <= r && r < b);
        assert(i + b == qp * b + r);
        assert(i == (qp - 1) * b + r);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i, b, qp - 1, r);
        assert(i / b == qp - 1);
        assert(i % b == r);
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
    assert(b > 0);
    div_mod_decomp(i, b);
    assert(i == q * b + i % b);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, i, b);
    assert((i + b) % b == i % b);
    assert(0 <= i % b && i % b < b);
    assert(i + b == q * b + i % b + b);
    assert(i + b == (q + 1) * b + i % b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        i + b, b, q + 1, i % b
    );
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
