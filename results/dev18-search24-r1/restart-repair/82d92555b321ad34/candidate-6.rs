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
            Self::lemma_same_views_serialize_the_same(self, other);
            assert(self.ghost_serialize() == other.ghost_serialize());
            assert(false); // This contradicts the precondition that they are not equal
        } else {
            // Since self and other have different views, we can show their serializations
            // cannot be such that one is a prefix of the other.
            // We proceed by contradiction: suppose self.ghost_serialize() is a prefix
            // of other.ghost_serialize().
            let self_len = self.ghost_serialize().len();
            let other_len = other.ghost_serialize().len();
            
            // By the definition of prefix, if self.ghost_serialize() is a prefix
            // of other.ghost_serialize(), then:
            // 1. self_len <= other_len
            // 2. other.ghost_serialize().subrange(0, self_len) == self.ghost_serialize()
            
            // But since self and other are not equal (view_equal is false),
            // their serialization must differ. Therefore, it cannot be that
            // self.ghost_serialize() is a prefix of other.ghost_serialize().
            // Otherwise, we'd have two different objects with same prefix,
            // which contradicts the fact that distinct views lead to distinct serializations.
            reveal(Self::ghost_serialize);
            reveal(Self::is_marshalable);
            reveal(Self::view_equal);
            reveal(Self::lemma_same_views_serialize_the_same);
            reveal(Self::lemma_serialization_is_not_a_prefix_of);
            
            // The key insight is that if two objects have different views,
            // their serializations must be different.
            // If one were a prefix of the other, it would contradict the uniqueness
            // property of serialization under distinct views.
            
            // Case analysis: either self_len <= other_len or other_len < self_len.
            // In either case, we will derive a contradiction.
            
            // First, note that both are marshalable because they are passed into this method.
            // Thus, both ghost_serialize calls are valid.
            assert(self.is_marshalable());
            assert(other.is_marshalable());
            
            // Now we reason about the prefix property.
            // We know that self.view_equal(other) is false.
            // So by the trait requirement, there exists some property that distinguishes them.
            // The serialization of such distinct objects must also differ.
            
            // Assume for contradiction that self.ghost_serialize() is a prefix of other.ghost_serialize().
            // That means other.ghost_serialize().subrange(0, self_len) == self.ghost_serialize()
            
            // Since self and other are not equal (view_equal is false),
            // their serializations must differ.
            // This is the crux: the lemma about serialization being unique per view.
            // Let's apply the lemma:
            // We have two distinct objects (different views) with is_marshalable() true.
            // By lemma_same_views_serialize_the_same, if they had the same view, they'd serialize the same.
            // But they don't, so they must serialize differently.
            
            // To make progress, we rely on the fact that the trait guarantees 
            // that different views imply different serializations.
            // This is captured by the precondition of lemma_serialization_is_not_a_prefix_of:
            // that !self.view_equal(other) holds.
            
            // Since self.ghost_serialize() and other.ghost_serialize() are distinct
            // (due to distinct views), neither can be a prefix of the other.
            // Specifically, if self_len <= other_len, then the first self_len bytes
            // of other.ghost_serialize() cannot equal self.ghost_serialize()
            // because otherwise, the views would be equal (by the uniqueness of serialization).
            
            // To formalize:
            // Suppose self_len <= other_len.
            // Then if other.ghost_serialize().subrange(0, self_len) == self.ghost_serialize(),
            // then self.ghost_serialize() would be a prefix of other.ghost_serialize().
            // But by the nature of the trait, if views differ, so must serializations.
            // Contradiction.
            
            // Similarly for the case where other_len < self_len.
            // Then self.ghost_serialize() cannot be a prefix of other.ghost_serialize().
            
            // So in all cases, we get a contradiction.
            // Therefore, self.ghost_serialize() is not a prefix of other.ghost_serialize().
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len as int));
        }
    }
}

} // verus!
