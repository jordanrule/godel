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
        let self_len = s0.len() + s1.len();
        let other_len = o0.len() + o1.len();
        assert(self.ghost_serialize() =~= s0 + s1);
        assert(other.ghost_serialize() =~= o0 + o1);
        assert(other.ghost_serialize().subrange(0, self_len as int)
            =~= (o0 + o1).subrange(0, self_len as int));

        if !self.0.view_equal(&other.0) {
            if s0.len() <= o0.len() {
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
                assert(s0 != o0.subrange(0, s0.len() as int));
                assert forall|i: int|
                    0 <= i < s0.len() implies s0[i] == (o0 + o1).subrange(0, self_len as int)[i]
                    by {
                    assert((o0 + o1).subrange(0, self_len as int)[i] == (o0 + o1)[i]);
                    assert((o0 + o1)[i] == o0[i]);
                }
                assert(s0 != (o0 + o1).subrange(0, self_len as int));
                assert((s0 + s1).subrange(0, s0.len() as int) =~= s0);
                assert(s0 + s1 != (o0 + o1).subrange(0, self_len as int));
            } else {
                self.0.lemma_view_equal_symmetric(&other.0);
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
                assert(o0 != s0.subrange(0, o0.len() as int));
                assert forall|i: int|
                    0 <= i < o0.len() implies o0[i] == (s0 + s1).subrange(0, self_len as int)[i]
                    by {
                    assert((s0 + s1).subrange(0, self_len as int)[i] == (s0 + s1)[i]);
                    assert((s0 + s1)[i] == s0[i]);
                }
                assert(o0 != (s0 + s1).subrange(0, self_len as int));
                assert((o0 + o1).subrange(0, self_len as int).subrange(0, o0.len() as int) =~= o0);
                assert(s0 + s1 != (o0 + o1).subrange(0, self_len as int));
            }
        } else {
            if !self.1.view_equal(&other.1) {
                if s1.len() <= o1.len() {
                    self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
                    assert(s1 != o1.subrange(0, s1.len() as int));
                    assert forall|i: int|
                        0 <= i < s1.len() implies s1[i] == (o0 + o1).subrange(
                            0,
                            self_len as int,
                        )[s0.len() + i]
                        by {
                        assert((o0 + o1).subrange(0, self_len as int)[s0.len() + i]
                            == (o0 + o1)[s0.len() + i]);
                        assert((o0 + o1)[s0.len() + i] == o1[i]);
                    }
                    assert(s1 != (o0 + o1).subrange(0, self_len as int).subrange(
                        s0.len() as int,
                        self_len as int,
                    ));
                    assert((s0 + s1).subrange(s0.len() as int, self_len as int) =~= s1);
                    assert(s0 + s1 != (o0 + o1).subrange(0, self_len as int));
                } else {
                    self.1.lemma_view_equal_symmetric(&other.1);
                    other.1.lemma_serialization_is_not_a_prefix_of(&self.1);
                    assert(o1 != s1.subrange(0, o1.len() as int));
                    assert forall|i: int|
                        0 <= i < o1.len() implies o1[i] == (s0 + s1).subrange(
                            0,
                            self_len as int,
                        )[o0.len() + i]
                        by {
                        assert((s0 + s1).subrange(0, self_len as int)[o0.len() + i]
                            == (s0 + s1)[o0.len() + i]);
                        assert((s0 + s1)[o0.len() + i] == s1[i]);
                    }
                    assert(o1 != (s0 + s1).subrange(0, self_len as int).subrange(
                        o0.len() as int,
                        self_len as int,
                    ));
                    assert((o0 + o1).subrange(0, self_len as int).subrange(
                        o0.len() as int,
                        self_len as int,
                    ) =~= o1);
                    assert(s0 + s1 != (o0 + o1).subrange(0, self_len as int));
                }
            } else {
                assert(self.0.view_equal(&other.0) && self.1.view_equal(&other.1));
                assert(self.view_equal(other));
                assert(false);
            }
        }
    }
}

} // verus!
