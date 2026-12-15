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

proof fn lemma_concat_injective<T: Marshalable, U: Marshalable>(
    left1: &T,
    right1: &U,
    left2: &T,
    right2: &U,
) 
requires
    left1.is_marshalable(),
    right1.is_marshalable(),
    left2.is_marshalable(),
    right2.is_marshalable(),
    left1.ghost_serialize() + right1.ghost_serialize() == left2.ghost_serialize() + right2.ghost_serialize(),
ensures
    left1.view_equal(left2) && right1.view_equal(right2),
{
    let len1 = left1.ghost_serialize().len();
    let len2 = left2.ghost_serialize().len();
    let total_len = len1 + right1.ghost_serialize().len();
    reveal(Marshalable::ghost_serialize);
    assert(left1.ghost_serialize() + right1.ghost_serialize() == left2.ghost_serialize() + right2.ghost_serialize());
    assert(left1.ghost_serialize().len() == left2.ghost_serialize().len());
    assert(left1.ghost_serialize() == left2.ghost_serialize());
    assert(right1.ghost_serialize() == right2.ghost_serialize());
    left1.lemma_serialize_injective(left2);
    right1.lemma_serialize_injective(right2);
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
        assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == other.0.ghost_serialize().len() + other.1.ghost_serialize().len());
        reveal(Marshalable::ghost_serialize);
        assert(self.ghost_serialize() == other.ghost_serialize());
        lemma_concat_injective(&self.0, &self.1, &other.0, &other.1);
    }
}
}

} // verus!
