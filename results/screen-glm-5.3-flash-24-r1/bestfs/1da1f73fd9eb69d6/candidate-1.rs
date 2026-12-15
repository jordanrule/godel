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
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            i <= endpoints.len(),
            forall|p: int, q: int| 0 <= p < q < endpoints.len() && p < i ==> endpoints[p]@ != endpoints[q]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                forall|q: int| 0 <= q < j && q != i ==> endpoints[i]@ != endpoints[q]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                let s = abstractify_end_points(*endpoints);
                assert(s[i] == endpoints[i]@);
                assert(s[j] == endpoints[j]@);
                assert(s[i] == s[j]);
                assert(i != j);
                assert(!seq_is_unique(s));
                return false;
            }
            j = j + 1;
        }
        assert(forall|q: int| 0 <= q < endpoints.len() && q != i ==> endpoints[i]@ != endpoints[q]@);
        assert(forall|p: int, q: int|
            0 <= p < q < endpoints.len() && p < i + 1 ==> endpoints[p]@ != endpoints[q]@) by {
            assert(forall|p: int, q: int|
                0 <= p < q < endpoints.len() && p < i ==> endpoints[p]@ != endpoints[q]@);
        };
        i = i + 1;
    }
    reveal(seq_is_unique);
    let s = abstractify_end_points(*endpoints);
    assert forall|a2: int, b2: int|
        0 <= a2 && a2 < s.len() && 0 <= b2 && b2 < s.len() && s[a2] == s[b2]
        implies a2 == b2 by {
        if a2 != b2 {
            assert(s[a2] == endpoints[a2]@);
            assert(s[b2] == endpoints[b2]@);
            if a2 < b2 {
                assert(endpoints[a2]@ != endpoints[b2]@);
                assert(false);
            } else {
                assert(endpoints[b2]@ != endpoints[a2]@);
                assert(false);
            }
        }
    };
    assert(seq_is_unique(s));
    return true;
}

} // verus!
