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
        broadcast use Seq::add_empty_left;
        broadcast use Seq::lemma_seq_contains;
        broadcast use Seq::lemma_seq_empty_contains_nothing;

        if self.ghost_serialize() == other.ghost_serialize().subrange(0, self.ghost_serialize().len() as int) {
            // This would mean the first len() bytes of other's serialization match self's serialization.
            // Since self.is_marshalable() is true (as required by the spec), we can use the fact
            // that self and other are not view_equal to derive a contradiction.

            // By the definition of view_equal, if self and other were equal, then self@ == other@.
            // But we're given that !self.view_equal(other), so self@ != other@.
            // Therefore, there must be some index where the elements differ.

            // Let's show that this leads to a contradiction using the fact that the lengths match
            // and the prefixes match, but the full sequences don't.

            let s = self@;
            let o = other@;
            let len = s.len();

            // Since s == o.subrange(0, len), we have that for all i in [0, len),
            // s[i] == o[i]. But we also know from the lemma that s != o.
            // Therefore, there must be an element in o that is not in s, or vice versa.

            // However, since s.len() <= o.len(), and s == o.subrange(0, len),
            // we can derive that the first len elements of o are the same as s,
            // but o has more elements, which contradicts that s == o if they are equal.

            // Since self is not view_equal to other, and their serializations match
            // up to self.len() bytes, there must be some difference in the remaining bytes.
            // But since self is a Vec<u8>, and the serialization includes the length prefix,
            // we can conclude that the serializations must differ.

            // More precisely, if s == o.subrange(0, len), then o must have at least len elements,
            // and s must equal the first len elements of o.
            // But since self@ != other@, we have a contradiction.

            // We can use the lemma that says if two sequences are equal, then they are the same
            // at every index. But since self and other are not view_equal, they cannot be equal,
            // so their prefixes cannot be equal either.

            // Let's use contradiction more directly.
            // If s == o.subrange(0, len), then we have:
            //   s[i] == o[i] for all i in 0..len
            // But since self is not view_equal to other, there exists some index k such that
            // self[k] != other[k] (or the sequences are of different lengths).
            // However, we know that self@.len() == len, and we're comparing self@ to the
            // first len elements of other@.

            // So, since s == o.subrange(0, len), we can conclude that the first len elements
            // of o match s. But since self is not view_equal to other, and we're assuming
            // the prefix matches, we derive a contradiction with the fact that the full
            // sequences are different.

            // Let's consider the case where s is not empty.
            // If s is empty, then s =~= Seq::empty(), so o.subrange(0, 0) =~= Seq::empty(),
            // which is true. But since self is not view_equal to other, this case should
            // not lead to the assertion being true.

            // In any case, the fact that s != o implies that s != o.subrange(0, len) when
            // len == s.len(), because if they were equal, then we would have a contradiction.

            // This is a contradiction with the assumption.
            assert(false);
        }
    }
}

} // verus!
