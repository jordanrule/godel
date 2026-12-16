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

proof fn lemma_int_div_mod_identity(i: int, b: int)
    requires
        b > 0,
    ensures
        i == (i / b) * b + i % b,
        0 <= i % b < b,
    decreases (if i >= 0 { i } else { -i }),
{
    if i == 0 {
        lemma_fundamental_div_mod_converse(0, b, 0, 0);
        assert(0 == (0 / b) * b + 0 % b);
        assert(0 <= 0 % b < b);
    } else if i > 0 {
        lemma_int_div_mod_identity(i - 1, b);
        let q: int = (i - 1) / b;
        let r: int = (i - 1) % b;
        assert(i - 1 == q * b + r);
        assert(0 <= r < b);
        if r + 1 < b {
            assert(i == q * b + (r + 1));
            assert(0 <= r + 1 < b);
            lemma_fundamental_div_mod_converse(i, b, q, r + 1);
            assert(i == (i / b) * b + i % b);
            assert(0 <= i % b < b);
        } else {
            assert(r + 1 == b);
            assert(i == (q + 1) * b + 0);
            lemma_fundamental_div_mod_converse(i, b, q + 1, 0);
            assert(i == (i / b) * b + i % b);
            assert(0 <= i % b < b);
        }
    } else {
        lemma_int_div_mod_identity(i + 1, b);
        let q: int = (i + 1) / b;
        let r: int = (i + 1) % b;
        assert(i + 1 == q * b + r);
        assert(0 <= r < b);
        if r > 0 {
            assert(i == q * b + (r - 1));
            assert(0 <= r - 1 < b);
            lemma_fundamental_div_mod_converse(i, b, q, r - 1);
            assert(i == (i / b) * b + i % b);
            assert(0 <= i % b < b);
        } else {
            assert(r == 0);
            assert(i == (q - 1) * b + (b - 1));
            assert(0 <= b - 1 < b);
            lemma_fundamental_div_mod_converse(i, b, q - 1, b - 1);
            assert(i == (i / b) * b + i % b);
            assert(0 <= i % b < b);
        }
    }
}

pub proof fn log_entry_alive_value_wrap_around(i: LogicalLogIdx, buffer_size: nat)
    requires
        buffer_size > 0,
    ensures
        log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size),
{
    reveal(log_entry_alive_value);
    let b: int = buffer_size as int;
    assert(b > 0);
    assert((i + b) / b == i / b + 1) by {
        let q: int = i / b;
        let r: int = i % b;
        lemma_int_div_mod_identity(i, b);
        assert(i == q * b + r && 0 <= r < b);
        assert(i + b == (q + 1) * b + r);
    };
    assert(((i / b + 1) % 2 == 0) != ((i / b) % 2 == 0));
}


}
