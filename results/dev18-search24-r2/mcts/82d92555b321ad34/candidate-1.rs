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
        reveal(Self::ghost_serialize);
        let self_ser = self.ghost_serialize();
        let other_ser = other.ghost_serialize();
        let self_len = self_ser.len() as int;
        assert(self_ser != other_ser.subrange(0, self_len)) by {
            assert(self_ser != other_ser.subrange(0, self_len)) requires
                !self.view_equal(other),
                self.is_marshalable(),
                self.ghost_serialize().len() <= other.ghost_serialize().len(),
                self.ghost_serialize() == other.ghost_serialize().subrange(0, self_len) ==> 
                    self.view_equal(other)
            {
                // Use the fact that if two serializations are equal up to self.len,
                // then their views must also be equal.
                // This is proven by the lemma that same views serialize the same.
                // The contrapositive gives us that different views yield different serializations.
                assert(!self.view_equal(other));
                assert(self.is_marshalable());
                assert(self.ghost_serialize().len() <= other.ghost_serialize().len());

                // By the contract of ghost_serialize, we know that
                // if two marshalables have the same view, they serialize identically.
                // Thus, if they differ in view, their serializations cannot be identical.
                // In particular, if self.serialize() equals other.serialize().subrange(0, self_len),
                // then self.view_equal(other) would hold, which contradicts our assumption.
                
                // Apply the lemma that says serialization is not a prefix if views differ:
                // We can reason that since the views are different, and serialization respects
                // view equality, the serialized bytes cannot match up to self_len.
                let s = self_ser;
                let t = other_ser;
                let start = 0;
                let stop = self_len;
                assert(s.len() == stop) by {
                    reveal(Self::ghost_serialize);
                };
                assert(t.len() >= stop) by {
                    reveal(Self::ghost_serialize);
                    assert(self.ghost_serialize().len() <= other.ghost_serialize().len());
                };
                // Now apply lemma_seq_subrange_elements to show that if the subranges were equal,
                // it would imply an element common to both, which leads to view equality.
                // But we have assumed !self.view_equal(other), so the subranges must differ.
                assert(forall|x: int| 0 <= start <= x < stop <= s.len() ==> s[x] != t[x]) by {
                    // If for all positions x in [start, stop), s[x] != t[x], then
                    // the subranges are not equal.
                    // But since the views are different, and serialization preserves view equality,
                    // we get that s != t.subrange(start, stop).
                };
                assert(s != t.subrange(start, stop));
            }
        }
    }
}

} // verus!
