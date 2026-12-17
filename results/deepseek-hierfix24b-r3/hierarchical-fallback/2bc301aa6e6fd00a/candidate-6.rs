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

let b: int = buffer_size as int;
assert(b > 0);

let q: int = i / b;
let r: int = i % b;
assert(0 <= r && r < b);
vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, b);
assert(i == b * (i / b) + i % b);
assert(i == b * q + r);
assert(q * b == b * q) by (nonlinear_arith);
assert(q * b + r == b * q + r);
assert(q * b + r == i);

vstd::arithmetic::div_mod::lemma_mod_self_0(b);
vstd::arithmetic::div_mod::lemma_mod_adds(i, b, b);
assert(r + b % b < b);
assert((i + b) % b == r);

assert(i + b == q * b + r + b);
assert((q + 1) * b == q * b + b) by (nonlinear_arith);
assert(i + b == (q + 1) * b + r);
vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i + b, b, q + 1, r);
assert((i + b) / b == q + 1);
assert((i + b) / b == i / b + 1);

vstd::arithmetic::div_mod::lemma_mod_adds(q, 1, 2);
assert(0 <= q % 2 && q % 2 < 2);
assert(0 <= (q + 1) % 2 && (q + 1) % 2 < 2);
assert(q % 2 != (q + 1) % 2) by {
    if q % 2 == 0 {
        assert((q + 1) % 2 == 1);
    } else {
        assert(q % 2 == 1);
        assert((q + 1) % 2 == 0);
    }
}

assert(log_entry_alive_value(i, buffer_size) == (((i / b) % 2) == 0));
assert(log_entry_alive_value(i + (buffer_size as int), buffer_size) == ((((i + b) / b) % 2) == 0));
assert(log_entry_alive_value(i, buffer_size) != log_entry_alive_value(i + (buffer_size as int), buffer_size));

}


}
