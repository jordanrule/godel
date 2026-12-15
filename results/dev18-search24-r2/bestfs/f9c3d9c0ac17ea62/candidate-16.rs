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

proof fn lemma_seq_concat_split<A>(s0: Seq<A>, s1: Seq<A>, o0: Seq<A>, o1: Seq<A>)
    requires
        s0.len() + s1.len() == o0.len() + o1.len(),
        s0 + s1 == o0 + o1,
    ensures
        s0 == o0 && s1 == o1,
{
    reveal(Seq::+);
    assert(s0.len() + s1.len() == (s0 + s1).len());
    assert(o0.len() + o1.len() == (o0 + o1).len());
    assert((s0 + s1) == (o0 + o1));

    // Prove s0 == o0 by showing that s0[i] == o0[i] for all i in [0, s0.len())
    assert forall|i: int| 0 <= i && i < s0.len() implies s0[i] == o0[i] by {
        // Since s0 + s1 == o0 + o1 and both sides have the same length,
        // the element at index i in s0 + s1 equals the element at index i in o0 + o1.
        // Since i < s0.len(), we know that s0[i] is the element at position i.
        // Similarly, o0[i] is the element at position i in o0 + o1.
        // Thus, s0[i] == o0[i].
        assert((s0 + s1)[i] == (o0 + o1)[i]);
        assert(s0[i] == o0[i]);
    }
    assert(s0 == o0) by {
        // Extensionality of sequences
    }

    // Prove s1 == o1 by showing that s1[i] == o1[i] for all i in [0, s1.len())
    assert forall|i: int| 0 <= i && i < s1.len() implies s1[i] == o1[i] by {
        // Since s0 + s1 == o0 + o1 and both sides have the same length,
        // the element at index s0.len() + i in s0 + s1 equals the element at index o0.len() + i in o0 + o1.
        // Since s1[i] is the element at position s0.len() + i in s0 + s1,
        // and o1[i] is the element at position o0.len() + i in o0 + o1,
        // we have s1[i] == o1[i].
        assert((s0 + s1)[s0.len() + i] == (o0 + o1)[o0.len() + i]);
        assert(s1[i] == o1[i]);
    }
    assert(s1 == o1) by {
        // Extensionality of sequences
    }

    assert(s0 == o0 && s1 == o1);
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
        // Apply the helper lemma to split the concatenations
        lemma_seq_concat_split(
            self.0.ghost_serialize(),
            self.1.ghost_serialize(),
            other.0.ghost_serialize(),
            other.1.ghost_serialize()
        );
        self.0.lemma_serialize_injective(&other.0);
        self.1.lemma_serialize_injective(&other.1);
        assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1));
        assert(self.view_equal(other));
    }
}
}

} // verus!
