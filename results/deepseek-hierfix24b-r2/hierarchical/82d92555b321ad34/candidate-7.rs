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
let b = self.1.ghost_serialize();
let c = other.0.ghost_serialize();
let d = other.1.ghost_serialize();
assert(a.len() + b.len() <= c.len() + d.len());
assert(!(self.0.view_equal(&other.0) && self.1.view_equal(&other.1)));
if a + b == (c + d).subrange(0, (a.len() + b.len()) as int) {
    if self.0.view_equal(&other.0) {
        self.0.lemma_same_views_serialize_the_same(&other.0);
        assert(a == c);
        assert(b.len() <= d.len());
        assert(!self.1.view_equal(&other.1));
        self.1.lemma_serialization_is_not_a_prefix_of(&other.1);
        godel_subgoal_3(a, b, c, d);
        assert(false);
    } else {
        assert(!self.0.view_equal(&other.0));
        if a.len() <= c.len() {
            self.0.lemma_serialization_is_not_a_prefix_of(&other.0);
            godel_subgoal_1(a, b, c, d);
            assert(false);
        } else {
            assert(c.len() < a.len());
            assert(c.len() <= a.len());
            self.0.lemma_view_equal_symmetric(&other.0);
            assert(!other.0.view_equal(&self.0));
            other.0.lemma_serialization_is_not_a_prefix_of(&self.0);
            godel_subgoal_2(a, b, c, d);
            assert(false);
        }
    }
}
assert(a + b != (c + d).subrange(0, (a.len() + b.len()) as int));
}
}


proof fn godel_subgoal_1(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        a.len() <= c.len(),
        a.len() + b.len() <= c.len() + d.len(),
        a + b == (c + d).subrange(0, (a.len() + b.len()) as int),
    ensures
        a == c.subrange(0, a.len() as int),
{
    assert(a.len() == c.subrange(0, a.len() as int).len());
    assert forall|i: int| 0 <= i < (a.len() as int) implies a[i] == c.subrange(0, a.len() as int)[i] by {
        assert((a + b)[i] == a[i]);
        assert((c + d).subrange(0, (a.len() + b.len()) as int)[i] == (c + d)[i]);
        assert((c + d)[i] == c[i]);
        assert(c.subrange(0, a.len() as int)[i] == c[i]);
    }
    assert(a =~= c.subrange(0, a.len() as int));
}

proof fn godel_subgoal_2(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        c.len() <= a.len(),
        a.len() + b.len() <= c.len() + d.len(),
        a + b == (c + d).subrange(0, (a.len() + b.len()) as int),
    ensures
        c == a.subrange(0, c.len() as int),
{
    assert(c.len() == a.subrange(0, c.len() as int).len());
    assert forall|i: int| 0 <= i < (c.len() as int) implies c[i] == a.subrange(0, c.len() as int)[i] by {
        assert(0 <= i < (a.len() + b.len()) as int);
        assert((a + b)[i] == a[i]);
        assert((a + b)[i] == (c + d).subrange(0, (a.len() + b.len()) as int)[i]);
        assert((c + d).subrange(0, (a.len() + b.len()) as int)[i] == (c + d)[i]);
        assert((c + d)[i] == c[i]);
        assert(a.subrange(0, c.len() as int)[i] == a[i]);
    }
    assert(c =~= a.subrange(0, c.len() as int));
}

proof fn godel_subgoal_3(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    requires
        a == c,
        b.len() <= d.len(),
        a.len() + b.len() <= c.len() + d.len(),
        a + b == (c + d).subrange(0, (a.len() + b.len()) as int),
    ensures
        b == d.subrange(0, b.len() as int),
{
    assert(a.len() == c.len());
    assert(b.len() == d.subrange(0, b.len() as int).len());
    assert forall|i: int| 0 <= i < (b.len() as int) implies b[i] == d.subrange(0, b.len() as int)[i] by {
        let k: int = a.len() as int + i;
        assert(0 <= i < (b.len() as int));
        assert(0 <= k < ((a.len() + b.len()) as int));
        assert((a + b)[k] == b[i]);
        assert((c + d).subrange(0, (a.len() + b.len()) as int)[k] == (c + d)[k]);
        assert(k >= c.len() as int);
        assert(k < c.len() as int + d.len() as int);
        assert((c + d)[k] == d[i]);
        assert(d.subrange(0, b.len() as int)[i] == d[i]);
    }
    assert(b =~= d.subrange(0, b.len() as int));
}
} // verus!
