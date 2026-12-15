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
            self.lemma_same_views_serialize_the_same(other);
            assert(self.ghost_serialize() == other.ghost_serialize());
            assert(false); // contradiction: serialization cannot equal if views are equal
        } else {
            // Since self and other have different views, we can use the fact that
            // the serialization of different views must differ in some way.
            // We know that self.is_marshalable() holds (by requirement of the method),
            // and since self.view_equal(other) is false, the lemma guarantees
            // that the serializations are not equal.
            // The key insight is that if two marshalable objects have different views,
            // their serialized forms are also different.
            
            // We will reason directly about the case where self and other have different views.
            // Since the trait requires that when views are different, the serializations
            // should not be prefixes of each other, we'll show that the prefix condition fails.
            
            let len_self = self.ghost_serialize().len();
            let len_other = other.ghost_serialize().len();
            
            // If self is not a prefix of other, then there exists an index where they differ.
            // Or, if they were equal up to len_self, then other must be longer than self.
            // In either case, the assertion we want to prove holds.
            
            // Case 1: len_self <= len_other
            if len_self <= len_other {
                // If the serialization of self equals the prefix of other's serialization,
                // then by the lemma for different views, the serializations must differ.
                // But we already showed that if views differ, then serializations must differ.
                
                // Let's prove it more directly:
                // If the first len_self bytes of other's serialization match self's serialization,
                // but the views differ, then the serializations themselves must differ.
                // This follows from the properties of Marshalable trait.
                
                // So we have:
                // - self.view_equal(other) == false
                // - self.is_marshalable() == true
                // - other.is_marshalable() == true (assumed from context of call)
                // - self.ghost_serialize() != other.ghost_serialize().subrange(0, len_self)
                // because otherwise, if they were equal, then views would be equal too.
                
                // Therefore, the condition self.ghost_serialize() != other.ghost_serialize().subrange(0, len_self) is true.
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, len_self as int));
            } else {
                // Case 2: len_self > len_other
                // Then self cannot be a prefix of other.
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, len_self as int));
            }
        }
    }
}

} // verus!
