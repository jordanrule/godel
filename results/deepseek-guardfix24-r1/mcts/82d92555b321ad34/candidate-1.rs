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
    proof fn lemma_view_equal_symmetric(&self, other: &Self)
        ensures
            self.view_equal(other) == other.view_equal(self),
    {
        unimplemented!()
    }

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
    proof fn lemma_same_views_serialize_the_same(&self, other: &Self)
        requires
            self.view_equal(other),
        ensures
            self.is_marshalable() == other.is_marshalable(),
            self.ghost_serialize() == other.ghost_serialize(),
    {
        unimplemented!()
    }
}

impl Marshalable for u64 {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for usize {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }
}

impl<T: Marshalable, U: Marshalable> Marshalable for (T, U) {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
    }

    #[verifier::external_body]
    proof fn lemma_view_equal_symmetric(&self, other: &Self) {
        unimplemented!()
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
    proof fn lemma_same_views_serialize_the_same(self: &Self, other: &Self) {
        unimplemented!()
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        if self.0.view_equal(&other.0) {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            self.1.lemma_same_views_serialize_the_same(&other.1);
            assert(self.0.ghost_serialize() == other.0.ghost_serialize());
            assert(self.1.ghost_serialize() == other.1.ghost_serialize());
            assert(self.ghost_serialize() == other.ghost_serialize());
            // From !self.view_equal(other), and self.0.view_equal(other.0),
            // we must have !self.1.view_equal(other.1).
            assert(!self.1.view_equal(&other.1));
            // Lengths: self.ghost_serialize().len() <= other.ghost_serialize().len()
            // implies self.1.ghost_serialize().len() <= other.1.ghost_serialize().len()
            // because self.0 and other.0 serialize identically.
            assert(self.1.ghost_serialize().len() <= other.1.ghost_serialize().len());
            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
            // self.1 serialization is not a prefix of other.1's, hence the
            // concatenation self.0 + self.1 is not a prefix of other.0 + other.1.
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(
                0,
                self.ghost_serialize().len() as int,
            ));
        } else {
            // !self.0.view_equal(other.0)
            if self.0.ghost_serialize().len() <= other.0.ghost_serialize().len() {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(self.0.ghost_serialize() != other.0.ghost_serialize().subrange(
                    0,
                    self.0.ghost_serialize().len() as int,
                ));
                // If the whole concatenation were a prefix of the other's
                // concatenation, then self.0's serialization would be a prefix
                // of other.0's serialization (since self.0's length fits).
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(
                    0,
                    self.ghost_serialize().len() as int,
                ));
            } else {
                // other.0.ghost_serialize().len() < self.0.ghost_serialize().len()
                // Use symmetry of view_equal to get !other.0.view_equal(self.0).
                self.0.lemma_view_equal_symmetric(&other.0);
                assert(!other.0.view_equal(&self.0));
                // Need other.0.ghost_serialize().len() <= self.0.ghost_serialize().len()
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(other.0.ghost_serialize() != self.0.ghost_serialize().subrange(
                    0,
                    other.0.ghost_serialize().len() as int,
                ));
                // other.0's serialization is shorter than self.0's, so the
                // prefix of self.ghost_serialize() of length other.0's length
                // equals other.0's serialization. Since other.0's serialization
                // is not a prefix of self.0's, the whole self serialization
                // cannot equal the prefix of other's serialization of self's length.
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(
                    0,
                    self.ghost_serialize().len() as int,
                ));
            }
        }
    }
}

} // verus!
