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

    let b = buffer_size as int;
    vstd::arithmetic::lemma_fundamental_div_mod(i, b);
    vstd::arithmetic::lemma_fundamental_div_mod(i + b, b);
    let q = i / b;
    let r = i % b;
    assert(i == b * q + r);
    assert(0 <= r < b);
    assert(i + b == b * (q + 1) + r);
    assert((i + b) / b == q + 1) by {
        vstd::arithmetic::lemma_fundamental_div_mod(i + b, b);
        // uniqueness of quotient/remainder: i+b == b*((i+b)/b) + (i+b)%b
        // and 0 <= (i+b)%b < b, so (i+b)%b == r and (i+b)/b == q+1
        assert((i + b) % b == r) by {
            let q2 = (i + b) / b;
            let r2 = (i + b) % b;
            assert(i + b == b * q2 + r2);
            assert(b * (q + 1) + r == b * q2 + r2);
            assert(r2 == r) by {
                if q2 >= q + 1 {
                    assert(b * q2 >= b * (q + 1));
                    assert(b * q2 + r2 >= b * (q + 1) + b);
                    assert(r2 >= b) if false {};
                    assert(false);
                }
                if q2 <= q {
                    assert(b * q2 + r2 <= b * q + b - 1 + r2);
                    assert(b * q2 + r2 < b * q + b + r) if false {};
                    assert(b * q2 + r2 < b * (q + 1) + r);
                    assert(false);
                }
            };
            assert(q2 == q + 1);
        };
        assert((i + b) / b == q + 1);
    };
    assert(log_entry_alive_value(i, buffer_size) == ((i / b) % 2 == 0));
    assert(log_entry_alive_value(i + b, buffer_size) == (((i / b) + 1) % 2 == 0));
    assert(((i / b) % 2 == 0) != (((i / b) + 1) % 2 == 0));

}


}
