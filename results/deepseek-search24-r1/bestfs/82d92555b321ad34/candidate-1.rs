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
        let s0 = self.0.ghost_serialize();
        let s1 = self.1.ghost_serialize();
        let o0 = other.0.ghost_serialize();
        let o1 = other.1.ghost_serialize();
        if s0.len() <= o0.len() {
            if !self.0.view_equal(&other.0) {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(s0 != o0.subrange(0, s0.len() as int));
                assert(s0 + s1 != (o0 + o1).subrange(0, (s0 + s1).len() as int));
            } else {
                self.0.lemma_same_views_serialize_the_same(&other.0);
                assert(s0 == o0);
                assert(self.1.ghost_serialize().len() <= other.1.ghost_serialize().len());
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                assert(s1 != o1.subrange(0, s1.len() as int));
                assert(s0 + s1 != (o0 + o1).subrange(0, (s0 + s1).len() as int));
            }
        } else {
            // s0.len() > o0.len(); then the prefix of other's serialization of length
            // s0.len() + s1.len() contains all of o0 and part of o1, so it cannot equal s0 + s1.
            // Use the fact that s0 is longer than o0: the first o0.len() bytes of s0 + s1
            // equal the first o0.len() bytes of s0, which is o0 (since o0 is a prefix of s0? no).
            // Instead: (o0 + o1).subrange(0, s0.len() + s1.len()) has length s0.len() + s1.len()
            // and its first o0.len() bytes are o0. If it equaled s0 + s1, then the first o0.len()
            // bytes of s0 would be o0, i.e. o0 is a prefix of s0. That's not contradictory directly.
            // We instead note: the subrange has length min(s0.len()+s1.len(), o0.len()+o1.len()).
            // Since s0.len() > o0.len() and the total length condition holds, the subrange
            // length is o0.len() + o1.len() if that is smaller, or s0.len()+s1.len() otherwise.
            // In either case, the subrange's length is at most o0.len() + o1.len().
            // If s0.len() + s1.len() > o0.len() + o1.len(), lengths differ, so unequal.
            // If equal, then the subrange is the whole of o0 + o1, and since s0.len() > o0.len(),
            // the first o0.len() bytes of s0 + s1 must equal o0. Also the last s1.len() bytes
            // must equal o1. But s0.len() > o0.len() means the byte at index o0.len() of s0
            // is part of s0, and it would have to equal the byte at index o0.len() of o0+o1,
            // which is o1[0] if o1 is nonempty... This case analysis is getting complex.
            // Use symmetry: since !self.view_equal(other) and the tuple view_equal is componentwise,
            // either !self.0.view_equal(other.0) or !self.1.view_equal(other.1).
            // By lemma_view_equal_symmetric, view_equal is symmetric, so we can swap roles.
            // Actually the contract gives us the prefix lemma for the *shorter* side.
            // Here s0 is longer than o0, so o0 is shorter than s0. We can apply the lemma
            // to other.0 vs self.0? But the lemma requires !other.0.view_equal(&self.0) and
            // other.0.ghost_serialize().len() <= self.0.ghost_serialize().len().
            // We have !self.0.view_equal(&other.0); by symmetry, !other.0.view_equal(&self.0).
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            assert(o0 != s0.subrange(0, o0.len() as int));
            // Now o0 != s0.subrange(0, o0.len()). Suppose s0 + s1 == (o0 + o1).subrange(0, (s0+s1).len()).
            // Then the first o0.len() bytes of s0 + s1 equal the first o0.len() bytes of o0 + o1,
            // which is o0 (since o0.len() <= o0.len() + o1.len()).
            // The first o0.len() bytes of s0 + s1 equal s0.subrange(0, o0.len()) since o0.len() < s0.len().
            // Contradiction with o0 != s0.subrange(0, o0.len()).
            let total = s0.len() + s1.len();
            let ototal = o0.len() + o1.len();
            if total <= ototal {
                // subrange(0, total) has length total
                assert((o0 + o1).subrange(0, total as int).len() == total);
                assert((o0 + o1).subrange(0, total as int).subrange(0, o0.len() as int) == o0);
                assert((s0 + s1).subrange(0, o0.len() as int) == s0.subrange(0, o0.len() as int));
                if s0 + s1 == (o0 + o1).subrange(0, total as int) {
                    assert(s0.subrange(0, o0.len() as int) == o0);
                    assert(false);
                }
            } else {
                // total > ototal, so subrange(0, total) has length ototal
                assert((o0 + o1).subrange(0, total as int).len() == ototal);
                assert((s0 + s1).len() == total);
                assert(s0 + s1 != (o0 + o1).subrange(0, total as int));
            }
        }
    }
}

} // verus!
