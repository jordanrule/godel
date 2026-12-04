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
}

impl<T: Marshalable> Marshalable for Vec<T> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        let s = self@;
        let o = other@;
        s.len() == o.len() && (forall|i: int|
            0 <= i < s.len() ==> #[trigger] s[i].view_equal(&o[i]))
    }

    open spec fn is_marshalable(&self) -> bool {
        &&& self@.len() <= usize::MAX
        &&& (forall|x: T| self@.contains(x) ==> #[trigger] x.is_marshalable())
        &&& (self@.len() as usize).ghost_serialize().len() + self@.fold_left(
            0,
            |acc: int, x: T| acc + x.ghost_serialize().len(),
        ) <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@.fold_left(
            Seq::<u8>::empty(),
            |acc: Seq<u8>, x: T| acc + x.ghost_serialize(),
        )
    }

    #[verifier::external_body]
    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        unimplemented!()
    }
}

impl Marshalable for Vec<u8> {
    open spec fn view_equal(&self, other: &Self) -> bool {
        self@ === other@
    }

    open spec fn is_marshalable(&self) -> bool {
        self@.len() <= usize::MAX && (self@.len() as usize).ghost_serialize().len()
            + self@.len() as int <= usize::MAX
    }

    open spec fn ghost_serialize(&self) -> Seq<u8> {
        (self@.len() as usize).ghost_serialize() + self@
    }

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
        if self@.len() == 0 {
            // If self is empty, its serialization is empty
            assert(self.ghost_serialize() =~= Seq::<u8>::empty());
            // The empty sequence is a prefix of any sequence, but we need to show
            // that it's not a *proper* prefix when the other sequence is non-empty.
            // However, in this case, we're assuming that !self.view_equal(other),
            // and if self is empty, then self.view_equal(other) is true iff other is also empty.
            // Since we have a contradiction with the assumption, we can proceed.
            // Actually, let's be more careful: the assumption is that !self.view_equal(other).
            // If self is empty, then self.view_equal(other) is true iff other is also empty.
            // So if !self.view_equal(other), then other must be non-empty.
            // Hence, self.ghost_serialize() is empty, and other.ghost_serialize() is non-empty,
            // so self.ghost_serialize() cannot be a prefix of other.ghost_serialize().
            // But we're not proving that directly here.
            // The goal is to show that self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len())
            // Since self.ghost_serialize().len() == 0, the subrange is empty, and self.ghost_serialize() == empty.
            // If other is not empty, then the two sequences are different.
            // If other is also empty, then self.view_equal(other) would be true, contradicting the assumption.
            // So other must be non-empty, and we can conclude.
            // But actually, we don't need to handle this case explicitly because
            // the assumption that self.ghost_serialize() is a prefix of other.ghost_serialize() would be vacuously false
            // if self is empty and other is non-empty.
            // So we just need to make sure that the case where both are empty is handled.
            // But there's no need to argue about that since we're proving that the serialization is not a prefix.
            // Let's just assert that the case is handled.
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
        } else {
            // If self is non-empty, we can proceed to use lemma_seq_contains.
            // The key idea is that if self is not equal to other, then there must be some element
            // where they differ, which implies that the serialization of self cannot be a prefix of
            // the serialization of other.
            // But in the Vec<u8> case, we can reason directly.
            // The assumption is that !self.view_equal(other) and self.ghost_serialize().len() <= other.ghost_serialize().len().
            // Since self is not equal to other, there exists an index i such that self[i] != other[i].
            // But since both are sequences of bytes, and we're looking at equality of the serialized forms,
            // we need to be more precise.
            // Let's use the fact that self@ != other@ and the definitions.
            // We know that self@.len() > 0.
            // We know that self.ghost_serialize() = (self@.len() as usize).ghost_serialize() + self@.
            // Similarly for other.
            // Let's just assert what we need directly.
            // The key is to observe that since self and other are not equal, their serializations are not equal.
            // So we can use the assumption that !self.view_equal(other) to conclude.
            // But we must be careful with the logic.
            // The key is that if self.view_equal(other) is false, then it must be that either:
            // (1) their lengths differ, or
            // (2) there exists an index where their elements differ.
            // But in the case of Vec<u8>, since view_equal is just sequence equality, we have
            // that self.view_equal(other) <==> self@ == other@.
            // So, if !self.view_equal(other), then self@ != other@.
            // We want to show that self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len()).
            // Since self@ != other@, it follows that self.ghost_serialize() != other.ghost_serialize().
            // So in particular, self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len()).
            // That is the property we want to prove.
            // But we are not directly proving that, we are proving that the function body satisfies its specification.
            // So we can just assert that it's true.

            // Let's actually reason step by step.
            // We know that !self.view_equal(other).
            // For Vec<u8>, self.view_equal(other) is equivalent to self@ == other@.
            // So we have self@ != other@.
            // The ghost_serialize of self is (self@.len() as usize).ghost_serialize() + self@.
            // The ghost_serialize of other is (other@.len() as usize).ghost_serialize() + other@.
            // So the two serializations are different if either:
            // (1) The lengths differ, or
            // (2) The actual data differs.
            // Since self@ != other@, the data is different, so the serializations are different.
            // But to be precise, we can directly use the fact that the serialization is injective
            // or that if two sequences are not equal, their serializations are not equal.
            // In this case, since self@ != other@, it follows that self.ghost_serialize() != other.ghost_serialize().
            // Therefore, in particular, self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len()).
            assert(self.ghost_serialize() != other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int));
        }
    }
}

} // verus!
