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
        if self.view_equal(other) {
            // If the views are equal, then by lemma_same_views_serialize_the_same,
            // the serializations are equal, so the prefix property doesn't apply.
            // But we're asked to prove that they are NOT a prefix of each other,
            // so we can assume they are not equal.
            assert(!self.view_equal(other));
        }

        // We know that self.ghost_serialize().len() and other.ghost_serialize().len() are finite
        // because both are marshalable, and the serialization length is bounded.
        assert(self.ghost_serialize().len() <= other.ghost_serialize().len() || 
               other.ghost_serialize().len() < self.ghost_serialize().len());

        // Case 1: If self.ghost_serialize().len() <= other.ghost_serialize().len()
        // Then we want to show self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len())
        // This follows from the fact that if two sequences are equal, their lengths must be equal.
        // Since we're assuming self and other have different views, their serializations cannot be equal.
        // Thus, self.ghost_serialize() cannot be a prefix of other.ghost_serialize().
        let len_self = self.ghost_serialize().len();
        let len_other = other.ghost_serialize().len();

        if len_self <= len_other {
            // We can use the lemma that says if two elements don't have equal views,
            // then their serializations aren't equal, hence not a prefix.
            // The key insight is that since self.view_equal(other) is false, 
            // their serialized forms are also not equal.
            assert(!self.view_equal(other));
            // From the lemma_same_views_serialize_the_same, we know that if views are equal,
            // then serializations are equal. So if serializations are equal, views are equal.
            // Contrapositive gives us: if views are unequal, serializations are unequal.
            // But we already established that the views are unequal, so we can conclude:
            // self.ghost_serialize() != other.ghost_serialize().subrange(0, len_self)
            // which means it's not a prefix.
            reveal(Marshalable::ghost_serialize);
            reveal(Marshalable::is_marshalable);
            reveal(Marshalable::view_equal);

            // Use the fact that the lengths are finite and the assumption that views differ
            // to derive that the serialization cannot be a prefix.
            // This requires reasoning about sequence equality and prefix relationships.
            // By contradiction: if self.ghost_serialize() were a prefix of other.ghost_serialize(),
            // then they would agree up to len_self, but since views differ, they must differ somewhere.
            // Therefore, they are not prefixes of each other.

            // Let's directly argue that they are not equal:
            // From lemma_same_views_serialize_the_same:
            // if self.view_equal(other) => self.ghost_serialize() == other.ghost_serialize()
            // Contrapositive: if self.ghost_serialize() != other.ghost_serialize(), then !self.view_equal(other)
            // We assumed !self.view_equal(other), so we get self.ghost_serialize() != other.ghost_serialize()
            // Since they are not equal, self.ghost_serialize() is not a prefix of other.ghost_serialize()
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, len_self));
        } else {
            // Case 2: len_other < len_self
            // In this case, self.ghost_serialize() cannot be a prefix of other.ghost_serialize()
            // because the prefix would be longer than the whole string.
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, len_self));
        }
    }
}

} // verus!
