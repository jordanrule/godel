use vstd::prelude::*;
fn main() {}
verus! {

pub struct AbstractEndPoint {
    pub id: Seq<u8>,
}

#[derive(PartialEq, Eq, Hash)]
pub struct EndPoint {
    pub id: Vec<u8>,
}

impl EndPoint {
    pub open spec fn view(self) -> AbstractEndPoint {
        AbstractEndPoint { id: self.id@ }
    }
}

pub open spec fn abstractify_end_points(end_points: Vec<EndPoint>) -> Seq<AbstractEndPoint> {
    end_points@.map(|i, end_point: EndPoint| end_point@)
}

#[verifier::opaque]
pub open spec fn seq_is_unique<T>(s: Seq<T>) -> bool {
    forall|i: int, j: int|
        #![trigger s[i], s[j]]
        0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j
}

#[verifier::external_body]
pub fn do_end_points_match(e1: &EndPoint, e2: &EndPoint) -> (eq: bool)
    ensures
        eq == (e1@ == e2@),
{
    unimplemented!()
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
let ghost s = abstractify_end_points(*endpoints);
assert(s.len() == endpoints.len());

let mut i: usize = 0;
while i < endpoints.len()
    invariant
        i <= endpoints.len(),
        s.len() == endpoints.len(),
        forall|p: int, q: int|
            0 <= p && p < (i as int)
                && 0 <= q && q < (endpoints.len() as int)
                && p != q
                ==> s[p] != s[q],
    decreases endpoints.len() - i,
{
    let mut j: usize = 0;
    while j < endpoints.len()
        invariant
            i < endpoints.len(),
            j <= endpoints.len(),
            s.len() == endpoints.len(),
            forall|p: int, q: int|
                0 <= p && p < (i as int)
                    && 0 <= q && q < (endpoints.len() as int)
                    && p != q
                    ==> s[p] != s[q],
            forall|q: int|
                0 <= q && q < (j as int) && q != (i as int)
                    ==> s[i as int] != s[q],
        decreases endpoints.len() - j,
    {
        assert(s[i as int] == (endpoints@[i as int])@);
        assert(s[j as int] == (endpoints@[j as int])@);

        if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
            assert((endpoints@[i as int])@ == (endpoints@[j as int])@);
            assert(s[i as int] == s[j as int]);
            proof {
                reveal(seq_is_unique);
                assert((i as int) != (j as int));
                assert(0 <= (i as int) && (i as int) < s.len());
                assert(0 <= (j as int) && (j as int) < s.len());
                assert(!seq_is_unique(s));
            }
            return false;
        }

        assert(i == j || s[i as int] != s[j as int]);
        j = j + 1;
    }

    i = i + 1;
}

assert(i == endpoints.len());
proof {
    reveal(seq_is_unique);
    assert forall|p: int, q: int|
        0 <= p && p < s.len()
            && 0 <= q && q < s.len()
            && s[p] == s[q]
        implies p == q
    by {
        assert(p == q || s[p] != s[q]);
    };
    assert(seq_is_unique(s));
}
return true;
}

} // verus!
