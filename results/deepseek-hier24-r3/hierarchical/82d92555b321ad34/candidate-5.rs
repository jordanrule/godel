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

proof fn godel_subgoal_0<T: Marshalable, U: Marshalable>(
    a0: &T,
    a1: &U,
    b0: &T,
    b1: &U,
)
requires
    !a0.view_equal(b0),
    a0.ghost_serialize().len() + a1.ghost_serialize().len()
        <= b0.ghost_serialize().len() + b1.ghost_serialize().len(),
ensures
    a0.ghost_serialize() + a1.ghost_serialize()
        != (b0.ghost_serialize() + b1.ghost_serialize()).subrange(
            0,
            (a0.ghost_serialize().len() + a1.ghost_serialize().len()) as int,
        ),
{
    let sa = a0.ghost_serialize();
    let ta = a1.ghost_serialize();
    let sb = b0.ghost_serialize();
    let tb = b1.ghost_serialize();
    let n = (sa.len() + ta.len()) as int;

    assert(n <= (sb + tb).len());

    if sa.len() <= sb.len() {
        a0.lemma_serialization_is_not_a_prefix_of(b0);

        if sa + ta == (sb + tb).subrange(0, n) {
            assert forall|i: int| 0 <= i < sa.len() implies
                sa[i] == sb.subrange(0, sa.len() as int)[i]
            by {
                assert(i < sb.len());
                assert(i < n);
                assert((sa + ta)[i] == sa[i]);
                assert((sb + tb)[i] == sb[i]);
                assert((sa + ta)[i] == (sb + tb).subrange(0, n)[i]);
                assert((sb + tb).subrange(0, n)[i] == (sb + tb)[i]);
                assert(sb.subrange(0, sa.len() as int)[i] == sb[i]);
            }

            assert(sa =~= sb.subrange(0, sa.len() as int));
            assert(false);
        }
    } else {
        a0.lemma_view_equal_symmetric(b0);
        assert(!b0.view_equal(a0));
        b0.lemma_serialization_is_not_a_prefix_of(a0);

        if sa + ta == (sb + tb).subrange(0, n) {
            assert forall|i: int| 0 <= i < sb.len() implies
                sb[i] == sa.subrange(0, sb.len() as int)[i]
            by {
                assert(i < sa.len());
                assert(i < n);
                assert((sa + ta)[i] == sa[i]);
                assert((sb + tb)[i] == sb[i]);
                assert((sa + ta)[i] == (sb + tb).subrange(0, n)[i]);
                assert((sb + tb).subrange(0, n)[i] == (sb + tb)[i]);
                assert(sa.subrange(0, sb.len() as int)[i] == sa[i]);
            }

            assert(sb =~= sa.subrange(0, sb.len() as int));
            assert(false);
        }
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
