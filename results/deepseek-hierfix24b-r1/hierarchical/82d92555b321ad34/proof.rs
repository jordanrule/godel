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
let a = self.0.ghost_serialize();
    let b = other.0.ghost_serialize();
    let c = self.1.ghost_serialize();
    let d = other.1.ghost_serialize();
    assert(self.ghost_serialize() == a + c);
    assert(other.ghost_serialize() == b + d);
    assert(a.len() + c.len() <= b.len() + d.len());

    if self.0.view_equal(&other.0) {
        assert(!self.1.view_equal(&other.1));
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(a == b);
        assert(c.len() <= d.len());
        self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
        godel_subgoal_1(a, b, c, d);
    } else {
        if a.len() <= b.len() {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            godel_subgoal_0(a, b, c, d);
        } else {
            assert(b.len() <= a.len());
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            godel_subgoal_2(a, b, c, d);
        }
    }
}
}


proof fn godel_subgoal_0(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        a.len() <= b.len(),
        a.len() + c.len() <= b.len() + d.len(),
        a != b.subrange(0, a.len() as int),
    ensures
        a + c != (b + d).subrange(0, (a.len() + c.len()) as int),
{
    if a + c == (b + d).subrange(0, (a.len() + c.len()) as int) {
        assert forall|i: int| 0 <= i && i < a.len() implies
            a[i] == b.subrange(0, a.len() as int)[i]
        by {
            assert(0 <= i && i < a.len());
            assert(i < b.len());
            assert((a + c)[i] == a[i]);
            assert((b + d).subrange(0, (a.len() + c.len()) as int)[i] == (b + d)[i]);
            assert((b + d)[i] == b[i]);
            assert(b.subrange(0, a.len() as int)[i] == b[i]);
        };
        assert(a =~= b.subrange(0, a.len() as int));
    }
}

proof fn godel_subgoal_1(
    a: Seq<u8>,
    b: Seq<u8>,
    c: Seq<u8>,
    d: Seq<u8>,
)
    requires
        a == b,
        c.len() <= d.len(),
        a.len() + c.len() <= b.len() + d.len(),
        c != d.subrange(0, c.len() as int),
    ensures
        a + c != (b + d).subrange(0, (a.len() + c.len()) as int),
{
    if a + c == (b + d).subrange(0, (a.len() + c.len()) as int) {
        assert(a.len() == b.len());
        assert forall|i: int| 0 <= i && i < c.len() implies
            c[i] == d.subrange(0, c.len() as int)[i]
        by {
            assert(0 <= i && i < c.len());
            assert(a.len() + i < a.len() + c.len());
            assert(a.len() + i < b.len() + d.len());
            assert((a + c)[a.len() + i] == c[i]);
            assert((b + d).subrange(0, (a.len() + c.len()) as int)[a.len() + i]
                == (b + d)[a.len() + i]);
            assert((b + d)[a.len() + i] == d[i]);
            assert(d.subrange(0, c.len() as int)[i] == d[i]);
        };
        assert(c =~= d.subrange(0, c.len() as int));
    }
}

proof fn godel_subgoal_2(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        b.len() <= a.len(),
        a.len() + c.len() <= b.len() + d.len(),
        b != a.subrange(0, b.len() as int),
    ensures
        a + c != (b + d).subrange(0, (a.len() + c.len()) as int),
{
    if a + c == (b + d).subrange(0, (a.len() + c.len()) as int) {
        assert forall|i: int| 0 <= i && i < b.len() implies
            b[i] == a.subrange(0, b.len() as int)[i]
        by {
            assert(0 <= i && i < b.len());
            assert(i < a.len());
            assert(i < a.len() + c.len());
            assert(i < b.len() + d.len());
            assert((a + c)[i] == a[i]);
            assert((b + d).subrange(0, (a.len() + c.len()) as int)[i]
                == (b + d)[i]);
            assert((b + d)[i] == b[i]);
            assert(a.subrange(0, b.len() as int)[i] == a[i]);
        };
        assert(b =~= a.subrange(0, b.len() as int));
    }
}
} // verus!
