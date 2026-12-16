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

proof fn godel_subgoal_0(
    a: Seq<u8>,
    b: Seq<u8>,
    c: Seq<u8>,
    d: Seq<u8>,
)
    requires
        a.len() + b.len() <= c.len() + d.len(),
        (a.len() <= c.len() && a != c.take(a.len()))
            || (c.len() <= a.len() && c != a.take(c.len())),
    ensures
        a + b != (c + d).take(a.len() + b.len()),
{
    let n = a.len();
    let m = b.len();
    let p = c.len();
    let q = d.len();

    if a.len() <= c.len() && a != c.take(a.len()) {
        if a + b == (c + d).take(n + m) {
            lemma_seq_take_len(a + b, n);
            lemma_seq_take_len(c + d, n + m);
            lemma_seq_take_len((c + d).take(n + m), n);
            lemma_seq_take_len(c, n);

            assert((a + b).take(n).len() == n);
            assert(((c + d).take(n + m)).take(n).len() == n);
            assert(c.take(n).len() == n);

            assert forall|i: int| 0 <= i < n implies (a + b).take(n)[i] == a[i] by {
                assert((a + b)[i] == a[i]);
            };

            assert forall|i: int| 0 <= i < n implies
                ((c + d).take(n + m)).take(n)[i] == c.take(n)[i]
            by {
                assert((c + d)[i] == c[i]);
                assert(c.take(n)[i] == c[i]);
            };

            assert((a + b).take(n) =~= a);
            assert(((c + d).take(n + m)).take(n) =~= c.take(n));

            assert((a + b).take(n) == ((c + d).take(n + m)).take(n));
            assert(a == c.take(n));
            assert(false);
        }
    } else {
        assert(c.len() <= a.len() && c != a.take(c.len()));

        if a + b == (c + d).take(n + m) {
            lemma_seq_take_len(a + b, p);
            lemma_seq_take_len(c + d, n + m);
            lemma_seq_take_len((c + d).take(n + m), p);
            lemma_seq_take_len(a, p);

            assert((a + b).take(p).len() == p);
            assert(a.take(p).len() == p);
            assert(((c + d).take(n + m)).take(p).len() == p);

            assert forall|i: int| 0 <= i < p implies
                (a + b).take(p)[i] == a.take(p)[i]
            by {
                assert((a + b)[i] == a[i]);
                assert(a.take(p)[i] == a[i]);
            };

            assert forall|i: int| 0 <= i < p implies
                ((c + d).take(n + m)).take(p)[i] == c[i]
            by {
                assert((c + d)[i] == c[i]);
            };

            assert((a + b).take(p) =~= a.take(p));
            assert(((c + d).take(n + m)).take(p) =~= c);

            assert((a + b).take(p) == ((c + d).take(n + m)).take(p));
            assert(a.take(p) == c);
            assert(false);
        }
    }
}

    proof fn lemma_serialization_is_not_a_prefix_of(&self, other: &Self) {
    }
}

} // verus!
