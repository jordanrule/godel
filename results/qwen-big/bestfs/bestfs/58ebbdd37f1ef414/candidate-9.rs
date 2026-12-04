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

proof fn lemma_take_equal_iff_elements_equal<T>(s1: Seq<T>, s2: Seq<T>, n: int)
    requires
        0 <= n <= s1.len() && 0 <= n <= s2.len(),
    ensures
        s1.take(n) == s2.take(n) <==> (forall|i: int| 0 <= i < n ==> s1[i] == s2[i]),
{
    assert forall|i: int| 0 <= i < n implies s1[i] == s2[i] by {
        assert(s1.take(n)[i] == s1[i]);
        assert(s2.take(n)[i] == s2[i]);
        assert(s1.take(n) == s2.take(n));
    }
    assert(forall|i: int| 0 <= i < n ==> s1[i] == s2[i]) by {
        assert forall|i: int| 0 <= i < n implies s1[i] == s2[i] by {
            assert(s1.take(n)[i] == s2.take(n)[i]);
            assert(s1[i] == s2[i]);
        }
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    assert(self@ != other@);
    assert(self@.len() != other@.len() || exists|i: int| 0 <= i < self@.len() && self@[i] != other@[i]));
    assert forall|i: int| 0 <= i < self@.len() && self@[i] != other@[i] implies #[trigger] self@.subrange(0, i+1) != #[trigger] other@.subrange(0, i+1) by {
        assert(self@.subrange(0, i+1) == self@.take(i+1));
        assert(other@.subrange(0, i+1) == other@.take(i+1));
        lemma_take_equal_iff_elements_equal(self@, other@, i+1);
        assert(self@.take(i+1) != other@.take(i+1));
    }
    assert(self@.subrange(0, self@.len()) != other@.subrange(0, self@.len()));
    assert(self@.subrange(0, self@.len()) == self@);
    assert(other@.subrange(0, self@.len()) == other@.take(self@.len()));
    assert(self@ != other@.take(self@.len()));
    assert(self@.len() == self@.len());
    assert(self@.len() <= other@.len());
    assert(self@ != other@.subrange(0, self@.len() as int));
}
}

} // verus!
