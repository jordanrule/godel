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
let sa = self.0.ghost_serialize();
    let sb = self.1.ghost_serialize();
    let sc = other.0.ghost_serialize();
    let sd = other.1.ghost_serialize();
    let total = sa.len() + sb.len();

    if self.ghost_serialize() == other.ghost_serialize().subrange(0, total) {
        assert(self.ghost_serialize() == sa + sb);
        assert(other.ghost_serialize() == sc + sd);
        assert(total <= (sc + sd).len());
        assert((sa + sb).take(total) == (sc + sd).take(total));

        if !self.0.view_equal(&other.0) {
            if sa.len() <= sc.len() {
                vstd::seq_lib::subrange_of_matching_take(
                    sa + sb,
                    sc + sd,
                    0,
                    sa.len(),
                    total,
                );
                assert(sa == sc.subrange(0, sa.len()));
                self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            } else {
                self.0.lemma_view_equal_symmetric(&other.0);
                assert(!other.0.view_equal(&self.0));
                vstd::seq_lib::subrange_of_matching_take(
                    sa + sb,
                    sc + sd,
                    0,
                    sc.len(),
                    total,
                );
                assert(sc == sa.subrange(0, sc.len()));
                other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            }
        } else {
            self.0.lemma_same_views_serialize_the_same(&other.0);
            assert(sa == sc);
            assert(sb.len() <= sd.len());
            assert(!self.1.view_equal(&other.1));
            vstd::seq_lib::subrange_of_matching_take(
                sa + sb,
                sc + sd,
                sa.len(),
                total,
                total,
            );
            assert(sb == sd.subrange(0, sb.len()));
            self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
        }
    }
}
}

} // verus!
