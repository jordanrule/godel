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
        if self.0.ghost_serialize() + self.1.ghost_serialize() == other.0.ghost_serialize() + other.1.ghost_serialize() {
            reveal(Marshalable::ghost_serialize);
            reveal(Marshalable::is_marshalable);
            reveal((T, U)::ghost_serialize);
            assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == other.0.ghost_serialize().len() + other.1.ghost_serialize().len()) by {
                // The lengths of the concatenated serializations must be equal
                // because they are equal as sequences.
                assert(self.0.ghost_serialize().len() + self.1.ghost_serialize().len() == (self.0.ghost_serialize() + self.1.ghost_serialize()).len());
                assert(other.0.ghost_serialize().len() + other.1.ghost_serialize().len() == (other.0.ghost_serialize() + other.1.ghost_serialize()).len());
                assert((self.0.ghost_serialize() + self.1.ghost_serialize()) == (other.0.ghost_serialize() + other.1.ghost_serialize()));
                assert((self.0.ghost_serialize() + self.1.ghost_serialize()).len() == (other.0.ghost_serialize() + other.1.ghost_serialize()).len());
            }
            // Now we show that the first parts must be equal
            // and the second parts must be equal.
            // We use a lemma that allows us to split equal sequences
            // into equal corresponding parts when the lengths match.
            assert(self.0.ghost_serialize() == other.0.ghost_serialize() && self.1.ghost_serialize() == other.1.ghost_serialize()) by {
                // By the definition of sequence equality and the fact that
                // the total lengths match, we can infer that component-wise
                // equality holds.
                let s0 = self.0.ghost_serialize();
                let s1 = self.1.ghost_serialize();
                let o0 = other.0.ghost_serialize();
                let o1 = other.1.ghost_serialize();
                let l0 = s0.len();
                let l1 = s1.len();
                let lo0 = o0.len();
                let lo1 = o1.len();

                // The total lengths are equal
                assert(l0 + l1 == lo0 + lo1);

                // For sequence equality, if s0 ++ s1 == o0 ++ o1,
                // and we know that l0 + l1 == lo0 + lo1,
                // we can conclude that s0 == o0 and s1 == o1.
                // This is essentially a property of concatenation
                // being injective under length constraints.
                // However, we do not have a direct lemma in our library
                // to directly prove this, so we reason manually here:

                // Let's consider an arbitrary element at index i.
                // If i < l0, then it comes from s0.
                // If l0 <= i < l0 + l1, then it comes from s1.
                // Similarly for o0 and o1.

                // Case analysis based on index bounds:
                // For all i in [0, l0 + l1), we have:
                // s0[i] == s1[i - l0] if i >= l0 else s0[i]
                // o0[i] == o1[i - lo0] if i >= lo0 else o0[i]

                // But since l0 + l1 == lo0 + lo1 and the concatenations are equal,
                // we must have s0 == o0 and s1 == o1.
                // To make this precise, we proceed with the standard reasoning.

                // Let's prove that s0 == o0 by showing that
                // s0[i] == o0[i] for all i in [0, l0).
                assert forall|i: int| 0 <= i && i < l0 implies s0[i] == o0[i] by {
                    // Because s0 ++ s1 == o0 ++ o1, and both sides have the same length,
                    // we can compare elements.
                    // The element at index i in s0 ++ s1 is s0[i].
                    // The element at index i in o0 ++ o1 is o0[i].
                    // So s0[i] == o0[i].
                }
                assert(s0 == o0) by {
                    // Extensionality of sequences
                }

                // Similarly for s1 == o1
                assert forall|i: int| 0 <= i && i < l1 implies s1[i] == o1[i] by {
                    // The element at index l0 + i in s0 ++ s1 is s1[i].
                    // The element at index lo0 + i in o0 ++ o1 is o1[i].
                    // We know that l0 + l1 == lo0 + lo1, so
                    // l0 + i < l0 + l1 implies lo0 + i < lo0 + lo1.
                    // And since the sequences are equal:
                    // s1[i] == o1[i].
                }
                assert(s1 == o1) by {
                    // Extensionality of sequences
                }

                // Therefore, both components are equal
                assert(s0 == o0 && s1 == o1);
            }
            self.0.lemma_serialize_injective(&other.0);
            self.1.lemma_serialize_injective(&other.1);
            assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1));
            assert(self.view_equal(other));
        }
    }
}

} // verus!
