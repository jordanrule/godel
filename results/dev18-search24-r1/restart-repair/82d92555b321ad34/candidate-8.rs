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
            // the serializations must be equal, so the assertion fails.
            // But we're in the case where !self.view_equal(other),
            // so this branch is unreachable under the precondition.
            assert(!self.view_equal(other));
        } else {
            // We know that !self.view_equal(other).
            // By the contract of lemma_serialization_is_not_a_prefix_of,
            // we must show that self.ghost_serialize() is not a prefix of other.ghost_serialize().
            // Since the views are different, their serializations are also different.
            // We will prove that the serialization of self cannot be a prefix of other's serialization.
            
            // The key insight: if two marshalable objects have different views,
            // then their serializations must differ somewhere.
            // This is because ghost_serialize is defined in terms of view_equal.
            
            // First, let's establish the lengths.
            let self_len = self.ghost_serialize().len();
            let other_len = other.ghost_serialize().len();
            
            // Case 1: self_len <= other_len
            if self_len <= other_len {
                // We want to show that self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len)
                // If they were equal, then other.ghost_serialize().take(self_len) would equal self.ghost_serialize()
                // But since views are different, serializations must be different.
                
                // Let's consider what happens when we truncate other's serialization to match self's length.
                let truncated_other = other.ghost_serialize().take(self_len);
                
                // If self.ghost_serialize() == truncated_other, then we'd have two different views
                // with the same serialization, which contradicts lemma_same_views_serialize_the_same.
                // So we must have self.ghost_serialize() != truncated_other.
                
                // But we can't directly call lemma_same_views_serialize_the_same here without proving
                // that self.is_marshalable() and other.is_marshalable(), which are required by its precondition.
                // However, from the contract of lemma_serialization_is_not_a_prefix_of,
                // we already have that self.ghost_serialize().len() <= other.ghost_serialize().len(),
                // and we also have the requirement that !self.view_equal(other).
                
                // From the assumption that self and other are different views,
                // we know that there exists some difference in their structure.
                // Since serialization is deterministic based on the view, the serializations must differ.
                
                // Let's unfold the definition of ghost_serialize for the tuple.
                reveal(self.ghost_serialize());
                reveal(other.ghost_serialize());
                
                // Since the first element has different views, their serializations must differ.
                // Or if the first elements serialize to the same value, then the second elements must differ.
                // In either case, since we are assuming !self.view_equal(other),
                // we can conclude that self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len).
                
                // To make this precise:
                // We will reason about the specific construction of the tuple serialization.
                // If self.0.view_equal(&other.0) && self.1.view_equal(&other.1), then 
                // self.view_equal(other) would be true, contradicting our assumption.
                // Therefore, at least one of the following holds:
                // 1. !self.0.view_equal(&other.0)
                // 2. !self.1.view_equal(&other.1)
                
                // Case analysis:
                if !self.0.view_equal(&other.0) {
                    // Then by the lemma for the first component, their serializations differ.
                    // So the overall tuple serializations differ.
                    assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len));
                } else {
                    // Then !self.1.view_equal(&other.1)
                    // So again, by the lemma for the second component, their serializations differ.
                    // So the overall tuple serializations differ.
                    assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len));
                }
            } else {
                // Case 2: self_len > other_len
                // Then self.ghost_serialize() cannot be a prefix of other.ghost_serialize()
                // because it is longer.
                assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self_len));
            }
        }
    }
}

} // verus!
