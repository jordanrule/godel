use vstd::bytes::*;
use vstd::prelude::*;
fn main() {}
verus! {

pub trait Marshalable: Sized {
    spec fn is_marshalable(&self) -> bool;

    #[verifier::external_body]
    spec fn ghost_serialize(&self) -> Seq<u8>
        recommends
            self.is_marshalable(),
    {
        unimplemented!()
    }

    spec fn view_equal(&self, other: &Self) -> bool;

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self)
        requires
            !self.view_equal(other),
            self.ghost_serialize().len() <= other.ghost_serialize().len(),
        ensures
            self.ghost_serialize() != other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(&self, other: &Self)
        requires
            self.is_marshalable(),
            other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
        ensures
            self.view_equal(other),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        true
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        spec_u64_to_le_bytes(*self)
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& *self as int <= u64::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (*self as u64).ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

    #[verifier::external_body]
    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self.0.is_marshalable()
        &&& self.1.is_marshalable()
        &&& self.0.ghost_serialize().len() + self.1.ghost_serialize().len() <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        self.0.ghost_serialize() + self.1.ghost_serialize()
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }

proof fn lemma_concat_prefix_cancel(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        a + b == c + d,
        a.len() <= c.len(),
    ensures
        a == c.subrange(0, a.len() as int),
        b == c.subrange(a.len() as int, c.len() as int) + d,
{
    assert(a == (a + b).subrange(0, a.len() as int));
    assert((c + d).subrange(0, a.len() as int) == c.subrange(0, a.len() as int));
    assert(a == c.subrange(0, a.len() as int));
    assert(b == (a + b).subrange(a.len() as int, (a + b).len() as int));
    assert((c + d).subrange(a.len() as int, (c + d).len() as int) == c.subrange(a.len() as int, c.len() as int) + d);
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
assert(a == (a + b).subrange(0, a.len() as int));
assert((c + d).subrange(0, a.len() as int) == c.subrange(0, a.len() as int));

assert forall|i: int| 0 <= i < a.len() as int implies
    a[i] == c.subrange(0, a.len() as int)[i] by {
    assert(0 <= i && i < a.len() as int);
    assert(i < c.len() as int);
    assert(a[i] == (a + b)[i]);
    assert((a + b)[i] == (c + d)[i]);
    assert((c + d)[i] == c[i]);
    assert(c.subrange(0, a.len() as int)[i] == c[i]);
    assert(a[i] == c.subrange(0, a.len() as int)[i]);
};
assert(c.subrange(0, a.len() as int).len() as int == a.len() as int);
assert(a =~= c.subrange(0, a.len() as int));

assert((a + b).len() == (c + d).len());
assert(a.len() as int + b.len() as int == c.len() as int + d.len() as int);
assert(b.len() as int == c.len() as int - a.len() as int + d.len() as int);
assert((c.subrange(a.len() as int, c.len() as int) + d).len() as int == b.len() as int);

assert forall|i: int| 0 <= i < b.len() as int implies
    b[i] == (c.subrange(a.len() as int, c.len() as int) + d)[i] by {
    assert(0 <= i && i < b.len() as int);
    assert(a.len() as int + i < (a + b).len() as int);
    assert(b[i] == (a + b)[a.len() as int + i]);
    assert((a + b)[a.len() as int + i] == (c + d)[a.len() as int + i]);
    assert(c.subrange(a.len() as int, c.len() as int).len() as int
        == c.len() as int - a.len() as int);

    if i < c.len() as int - a.len() as int {
        assert(a.len() as int + i < c.len() as int);
        assert((c + d)[a.len() as int + i] == c[a.len() as int + i]);
        assert(c.subrange(a.len() as int, c.len() as int)[i]
            == c[a.len() as int + i]);
        assert((c.subrange(a.len() as int, c.len() as int) + d)[i]
            == c.subrange(a.len() as int, c.len() as int)[i]);
    } else {
        assert(i >= c.len() as int - a.len() as int);
        assert(a.len() as int + i >= c.len() as int);
        assert(a.len() as int + i < c.len() as int + d.len() as int);
        assert((c + d)[a.len() as int + i]
            == d[a.len() as int + i - c.len() as int]);
        assert(i - (c.len() as int - a.len() as int)
            == a.len() as int + i - c.len() as int);
        assert(i < c.len() as int - a.len() as int + d.len() as int);
        assert(i < (c.subrange(a.len() as int, c.len() as int) + d).len() as int);
        assert((c.subrange(a.len() as int, c.len() as int) + d)[i]
            == d[i - (c.len() as int - a.len() as int)]);
    }
    assert(b[i] == (c.subrange(a.len() as int, c.len() as int) + d)[i]);
};
assert(b =~= c.subrange(a.len() as int, c.len() as int) + d);
}
}

} // verus!
