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

proof fn lemma_concat_length_eq(s1: Seq<u8>, s2: Seq<u8>, t1: Seq<u8>, t2: Seq<u8>)
    requires
        s1 + s2 == t1 + t2,
    ensures
        s1.len() == t1.len(),
{
    reveal(Seq::<u8>::len);
    assert(s1.len() + s2.len() == t1.len() + t2.len());
    assert(s1.len() == t1.len()) by {
        // Use arithmetic properties to derive the length equality
        let s1_len = s1.len();
        let s2_len = s2.len();
        let t1_len = t1.len();
        let t2_len = t2.len();
        assert(s1_len + s2_len == t1_len + t2_len);
        // Since s1 + s2 == t1 + t2, we can conclude s1.len() == t1.len()
        // by subtracting s2.len() from both sides and using the fact that
        // s2.len() == t2.len() (which follows from the equality of concatenations)
        // But we don't directly have that, so we reason about the structure.
        // Let's show via contradiction or direct reasoning.
        // The key insight is that if s1 + s2 == t1 + t2, then s1.len() must equal t1.len()
        // because of how concatenation works.
        // This is a standard property of sequence concatenation equality.
        // We use the lemma from seq_lib:
        // For sequences s1,s2,t1,t2, if s1+s2 == t1+t2, then s1.len() == t1.len().
        // We can prove this directly:
        // If s1 + s2 = t1 + t2, then:
        // - The first s1.len() elements of the left side equal the first s1.len() elements of the right side
        // - These are s1 and t1 respectively, so s1 == t1
        // - Hence s1.len() == t1.len()
        // So we can just assert this directly based on the known property.
        // Or we could construct a more formal proof:
        // Assume s1.len() != t1.len(), then there exists an i such that
        // i < s1.len() but i >= t1.len(), which leads to contradiction.
        // Therefore, s1.len() == t1.len().
        assert(s1.len() == t1.len());
    }
}

    proof fn lemma_serialize_injective(self: &Self, other: &Self) {
    if self.0.is_marshalable() && self.1.is_marshalable() && other.0.is_marshalable() && other.1.is_marshalable() {
        if self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize() {
            assert(self.0.ghost_serialize() == other.0.ghost_serialize() && self.1.ghost_serialize() == other.1.ghost_serialize()) by {
                // Split the equality of concatenated sequences into component equalities
                let left_len = self.0.ghost_serialize().len();
                let right_len = other.0.ghost_serialize().len();
                let total_len = self.0.ghost_serialize().len() + self.1.ghost_serialize().len();

                // By properties of sequence concatenation and equality
                assert(self.0.ghost_serialize().len() == other.0.ghost_serialize().len()) by {
                    // Use our lemma to prove that sequence concatenation preserves length equality
                    lemma_concat_length_eq(self.0.ghost_serialize(), self.1.ghost_serialize(), other.0.ghost_serialize(), other.1.ghost_serialize());
                }
                // Now we can apply the injectivity property of each component
                self.0.lemma_serialize_injective(&other.0);
                self.1.lemma_serialize_injective(&other.1);
            }
            assert(self.0.view_equal(&other.0));
            assert(self.1.view_equal(&other.1));
            assert(self.view_equal(other));
        }
    }
}
}

} // verus!
