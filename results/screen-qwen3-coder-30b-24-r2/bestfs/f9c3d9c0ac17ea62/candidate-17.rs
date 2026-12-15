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

proof fn lemma_concat_injective<T>(s1: Seq<T>, s2: Seq<T>, t1: Seq<T>, t2: Seq<T>)
    requires
        s1.len() == t1.len(),
        s2.len() == t2.len(),
        s1 + s2 == t1 + t2,
    ensures
        s1 == t1,
        s2 == t2,
{
    assert(s1 + s2 == t1 + t2);
    assert(s1.len() + s2.len() == t1.len() + t2.len());
    assert forall|i: int| 0 <= i < s1.len() implies s1[i] == t1[i] by {
        assert(s1 + s2 == t1 + t2);
        assert(s1.len() == t1.len());
        assert(0 <= i < s1.len());
        assert(s1[i] == (s1 + s2)[i]);
        assert(t1[i] == (t1 + t2)[i]);
        assert((s1 + s2)[i] == (t1 + t2)[i]);
    }
    assert(s1 == t1);
    assert forall|i: int| 0 <= i < s2.len() implies s2[i] == t2[i] by {
        assert(s1 + s2 == t1 + t2);
        assert(s1.len() == t1.len());
        assert(0 <= i < s2.len());
        assert(s2[i] == (s1 + s2)[s1.len() + i]);
        assert(t2[i] == (t1 + t2)[t1.len() + i]);
        assert((s1 + s2)[s1.len() + i] == (t1 + t2)[t1.len() + i]);
    }
    assert(s2 == t2);
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
        assert(self.0.is_marshalable() && self.1.is_marshalable());
        assert(other.0.is_marshalable() && other.1.is_marshalable());
        assert(self.ghost_serialize() == other.ghost_serialize());
        assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());
        lemma_concat_injective::<u8>(
            self.0.ghost_serialize(),
            self.1.ghost_serialize(),
            other.0.ghost_serialize(),
            other.1.ghost_serialize(),
        );
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
    }
}
}

} // verus!
