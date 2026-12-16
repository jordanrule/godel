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
        let total_self = s0 + s1;
        let total_other = o0 + o1;
        let prefix_len = total_self.len() as int;

        if self.0.view_equal(&other.0) {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            assert(s0 == o0);
            assert(total_self.len() == s0.len() + s1.len());
            assert(total_other.len() == o0.len() + o1.len());
            assert(s1.len() <= o1.len());
            if self.1.view_equal(&other.1) {
                self.1.lemma_same_views_serialize_the_same(&other.1);
                assert(s1 == o1);
                assert(total_self == total_other);
                assert(total_other.subrange(0, prefix_len) == total_other);
                assert(total_self != total_other.subrange(0, prefix_len));
            } else {
                self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                assert(s1 != o1.subrange(0, s1.len() as int));
                if total_self == total_other.subrange(0, prefix_len) {
                    assert forall|i: int| 0 <= i < s1.len() implies s1[i] == o1.subrange(0, s1.len() as int)[i] by {
                        assert(total_self[i + s0.len() as int] == s1[i]);
                        assert(total_other.subrange(0, prefix_len)[i + s0.len() as int]
                            == total_other[i + s0.len() as int]);
                        assert(total_other[i + s0.len() as int]
                            == o1[i + s0.len() as int - o0.len() as int]);
                        assert(o0.len() == s0.len());
                    }
                    assert(s1 =~= o1.subrange(0, s1.len() as int));
                    assert(false);
                }
            }
        } else {
            if s0.len() <= o0.len() {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(s0 != o0.subrange(0, s0.len() as int));
                if total_self == total_other.subrange(0, prefix_len) {
                    assert forall|i: int| 0 <= i < s0.len() implies s0[i] == o0.subrange(0, s0.len() as int)[i] by {
                        assert(total_self[i] == s0[i]);
                        assert(total_other.subrange(0, prefix_len)[i] == total_other[i]);
                        assert(total_other[i] == o0[i]);
                    }
                    assert(s0 =~= o0.subrange(0, s0.len() as int));
                    assert(false);
                }
            } else {
                self.0.lemma_view_equal_symmetric(&other.0);
                assert(!other.0.view_equal(&self.0));
                assert(o0.len() <= s0.len());
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(o0 != s0.subrange(0, o0.len() as int));
                if total_self == total_other.subrange(0, prefix_len) {
                    assert forall|i: int| 0 <= i < o0.len() implies o0[i] == s0.subrange(0, o0.len() as int)[i] by {
                        assert(total_self[i] == s0[i]);
                        assert(total_other.subrange(0, prefix_len)[i] == total_other[i]);
                        assert(total_other[i] == o0[i]);
                    }
                    assert(o0 =~= s0.subrange(0, o0.len() as int));
                    assert(false);
                }
            }
        }
    }
}

} // verus!
