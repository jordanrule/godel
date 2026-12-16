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
        let a = self.0.ghost_serialize();
        let b = self.1.ghost_serialize();
        let c = other.0.ghost_serialize();
        let d = other.1.ghost_serialize();
        assert(a + b == c + d);
        if a.len() <= c.len() {
            lemma_concat_prefix_cancel(a, b, c, d);
            assert(a == c.subrange(0, a.len() as int));
            self.0.lemma_serialize_injective(&other.0);
            assert(self.0.view_equal(&other.0));
            assert(a == c);
            assert(b == d);
            self.1.lemma_serialize_injective(&other.1);
            assert(self.1.view_equal(&other.1));
        } else {
            lemma_concat_prefix_cancel(c, d, a, b);
            assert(c == a.subrange(0, c.len() as int));
            other.0.lemma_serialize_injective(&self.0);
            assert(other.0.view_equal(&self.0));
            assert(c == a);
            assert(d == b);
            other.1.lemma_serialize_injective(&self.1);
            assert(other.1.view_equal(&self.1));
            assert(self.1.view_equal(&other.1));
        }
    }
}

} // verus!
