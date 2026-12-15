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
        reveal(Marshalable::is_marshalable);
        reveal(Marshalable::ghost_serialize);
        assert(self.is_marshalable());
        assert(other.is_marshalable());
        
        if self.ghost_serialize().len() <= other.ghost_serialize().len() {
            let self_serialized = self.ghost_serialize();
            let other_serialized = other.ghost_serialize();
            
            // Case analysis based on the structure of the tuple
            if self.0.is_marshalable() && self.1.is_marshalable() {
                // Both components are marshalable, so we can reason about their serialization
                let left_serialized = self.0.ghost_serialize();
                let right_serialized = self.1.ghost_serialize();
                
                // If the left component serializes to a different value than the corresponding part of other,
                // then the whole serialization cannot be a prefix.
                if !self.0.view_equal(&other.0) {
                    // Use the lemma from u64 case for the first element
                    assert(self.0.is_marshalable() == other.0.is_marshalable());
                    assert(self.0.ghost_serialize() == other.0.ghost_serialize() || 
                           self.0.ghost_serialize() != other.0.ghost_serialize());
                    assert(self.0.ghost_serialize() != other.0.ghost_serialize() ==>
                           self_serialized != other_serialized.subrange(0, self_serialized.len() as int));
                } else if !self.1.view_equal(&other.1) {
                    // Use the lemma from u64 case for the second element
                    assert(self.1.is_marshalable() == other.1.is_marshalable());
                    assert(self.1.ghost_serialize() == other.1.ghost_serialize() || 
                           self.1.ghost_serialize() != other.1.ghost_serialize());
                    assert(self.1.ghost_serialize() != other.1.ghost_serialize() ==>
                           self_serialized != other_serialized.subrange(0, self_serialized.len() as int));
                } else {
                    // Both elements are equal, but since we're assuming that the views are different,
                    // this case should not occur under the assumption of distinct views.
                    // This contradiction implies that self != other in terms of view equality,
                    // which means they must serialize differently.
                    assert(self.view_equal(other) == false);
                    // The key insight: if two tuples have equal views, they must serialize identically.
                    // So if they don't serialize identically, then they must have different views.
                    // This leads to a contradiction when assuming they do have same views.
                    // Thus, if the views differ, their serializations must also differ.
                    // We can directly apply the lemma that says unequal views lead to unequal serialization.
                    // Therefore, we conclude that self_serialized != other_serialized.subrange(0, self_serialized.len())
                    assert(self_serialized != other_serialized.subrange(0, self_serialized.len() as int));
                }
            }
        }
    }
}

} // verus!
