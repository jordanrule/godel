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
            // If the views are equal, we can't conclude anything directly from the lemma.
            // But since we're in the case where the views are equal, this case should not lead
            // to a contradiction with the precondition of this lemma, which requires !self.view_equal(other).
            // So we do nothing here, as this branch should never be reached under the lemma's precondition.
        } else {
            // The views are different, so we can apply the lemma for tuples.
            // We know self.0.view_equal(&other.0) && self.1.view_equal(&other.1) is false.
            // Therefore, either self.0 and other.0 have different views, or self.1 and other.1 have different views.
            assert(!self.view_equal(other));
            
            // Case analysis on which component differs
            if !self.0.view_equal(&other.0) {
                // We can use the lemma for T to show that the serialization of self.0 
                // is not a prefix of the serialization of other.0.
                reveal(Self::is_marshalable);
                reveal(Self::ghost_serialize);
                
                // Since self.0.is_marshalable() is true because self.is_marshalable() is true
                // and both components must be marshalable for the tuple to be marshalable.
                assert(self.0.is_marshalable());
                assert(other.0.is_marshalable());

                // Now we can invoke the lemma for T
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);

                // The key insight is that if the first components differ, 
                // then the overall serializations cannot be prefixes of each other.
                // We'll unfold the definition of ghost_serialize for the tuple.
                let left = self.0.ghost_serialize();
                let right = other.0.ghost_serialize();

                // From the lemma applied above, we know left != right.subrange(0, left.len())
                // This means that the serialization of self.0 cannot be a prefix of the serialization of other.0.
                // Therefore, the concatenation of self.0 and self.1's serialization cannot be a prefix of
                // the concatenation of other.0 and other.1's serialization.
                // Because even if the first part matches, the second part would still differ.
                // Let's formalize this reasoning:
                let left_concat = left + self.1.ghost_serialize();
                let right_concat = right + other.1.ghost_serialize();

                // If left_concat was a prefix of right_concat, then it would imply that
                // left == right.subrange(0, left.len()) AND self.1.ghost_serialize() == other.1.ghost_serialize().subrange(left.len(), left.len() + self.1.ghost_serialize().len())
                // But we know from the lemma on self.0 that left != right.subrange(0, left.len())
                // So left_concat cannot be a prefix of right_concat.
                assert(left_concat != right_concat.subrange(0, left_concat.len() as int));
            } else {
                // Similarly, if self.1.view_equal(&other.1) is false, we can apply the lemma for U.
                assert(!self.1.view_equal(&other.1));
                reveal(Self::is_marshalable);
                reveal(Self::ghost_serialize);
                assert(self.1.is_marshalable());
                assert(other.1.is_marshalable());
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                
                // Similar logic applies here.
                let left = self.1.ghost_serialize();
                let right = other.1.ghost_serialize();
                let left_concat = self.0.ghost_serialize() + left;
                let right_concat = other.0.ghost_serialize() + right;
                assert(left_concat != right_concat.subrange(0, left_concat.len() as int));
            }
        }
    }
}

} // verus!
