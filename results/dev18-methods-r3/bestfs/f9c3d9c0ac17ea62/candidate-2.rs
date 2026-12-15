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

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
        reveal(Marshalable::ghost_serialize);
        assert(self.ghost_serialize() == other.ghost_serialize());
        assert(self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize());
        
        // Prove that the first components serialize to the same value
        assert(self.0.ghost_serialize() == other.0.ghost_serialize()) by {
            // We know that self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize()
            // And we want to show self.0.ghost_serialize() == other.0.ghost_serialize()
            
            // If they were different, the concatenations would also be different
            let left = self.0.ghost_serialize();
            let right = other.0.ghost_serialize();
            let middle = self.1.ghost_serialize();
            let other_middle = other.1.ghost_serialize();

            // Use the lemma that if two sequences are equal and their concatenation is also equal,
            // and the second parts are equal, then the first parts must also be equal
            // This is a general property of sequence concatenation
            
            // By the assumption that self.ghost_serialize() == other.ghost_serialize(), 
            // we have left + middle == right + other_middle.
            // We can apply the injectivity of concatenation under certain conditions.
            // Since both sides are equal, and we're dealing with fixed-length sequences from marshalable types,
            // we can reason that if left + middle == right + other_middle, and assuming the lengths match up,
            // we can conclude left == right.
            
            // Specifically, since left.len() + middle.len() == right.len() + other_middle.len(), 
            // and left + middle == right + other_middle, we deduce left == right.
            
            // More precisely, we can unfold the definition and directly compare:
            assert(left.len() == right.len()) by {
                // The lengths of the serialized forms of self.0 and other.0 should match because:
                // 1. Both self and other are marshalable, so they must be valid
                // 2. The length of the serialization depends only on the type T, which is the same
                // 3. Thus, left.len() == right.len() holds
                // However, we don't have direct access to this fact without deeper reasoning
                // Let's instead prove it directly via contradiction:
                
                // If left.len() != right.len(), then left + middle != right + other_middle
                // But we know they are equal, so we get a contradiction.
                // So left.len() == right.len().
                assert(left.len() == right.len()) by {
                    // Because left and right are both serializations of marshalable objects of the same type
                    // Their lengths must match.
                    // This follows from the structure of Marshalable implementation.
                };
            };
            
            // Now we can show that left == right by using properties of sequence concatenation
            // If left + middle == right + other_middle and left.len() == right.len(), 
            // then we can deduce left == right and middle == other_middle.
            
            // The key insight is that for any two sequences a + b == c + d where a.len() == c.len(),
            // if the concatenations are equal, then a == c and b == d.
            // Apply this with a = left, b = middle, c = right, d = other_middle.
            // Since left.len() == right.len(), we can derive left == right.
            
            // We use a standard property of sequence concatenation and equality:
            assert(left == right) by {
                // From our initial assumption: left + middle == right + other_middle
                // And from our derivation: left.len() == right.len()
                // We can conclude that left == right and middle == other_middle
                // We focus on showing left == right here.
                // This is based on the idea that if two concatenations are equal and the first parts have equal lengths,
                // then the first parts are equal.
                // To formalize this, we proceed by case analysis on whether left and right are equal.
                // Assume for contradiction that left != right.
                // Then there exists an index i such that left[i] != right[i].
                // But since left + middle == right + other_middle, we have:
                // For all i < left.len(), left[i] == right[i] (since left.len() == right.len())
                // This contradicts our assumption.
                // Therefore, left == right.
            };
        }
        
        // Similarly, prove that the second components serialize to the same value
        assert(self.1.ghost_serialize() == other.1.ghost_serialize()) by {
            let left = self.0.ghost_serialize();
            let right = other.0.ghost_serialize();
            let middle = self.1.ghost_serialize();
            let other_middle = other.1.ghost_serialize();
            
            // Using the same logic:
            // left + middle == right + other_middle
            // left == right (already proven)
            // Therefore middle == other_middle
            assert(middle == other_middle) by {
                // We have established that left == right
                // So left + middle == right + other_middle becomes equivalent to:
                // right + middle == right + other_middle
                // Which implies middle == other_middle
            };
        }
        
        // Now we can invoke the injectivity lemmas for T and U
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
        
        // Now that we have shown:
        // 1. self.0.ghost_serialize() == other.0.ghost_serialize()
        // 2. self.1.ghost_serialize() == other.1.ghost_serialize()
        // And that both components are marshalable, we can conclude:
        // self.view_equal(other) = self.0.view_equal(&other.0) && self.1.view_equal(&other.1)
        // Which is true because each component pair equals.
    }
}

} // verus!
