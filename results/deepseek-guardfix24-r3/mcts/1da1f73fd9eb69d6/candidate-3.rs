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
            forall|a: int, b: int|
                0 <= a && a < i && 0 <= b && b < i && a != b
                    ==> endpoints[a]@ != endpoints[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|k: int|
                    0 <= k && k < j && k != i
                        ==> endpoints[i]@ != endpoints[k]@,
            decreases endpoints.len() - j,
        {
            assert(i < endpoints.len());
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(endpoints[i]@ == endpoints[j]@);
                assert(abstractify_end_points(*endpoints)[i as int] == endpoints[i]@);
                assert(abstractify_end_points(*endpoints)[j as int] == endpoints[j]@);
                reveal(seq_is_unique);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            j = j + 1;
        }
        assert forall|k: int| 0 <= k && k < i ==> endpoints[i]@ != endpoints[k]@ by {
            assert(k < j);
            assert(k != i);
        };
        i = i + 1;
    }
    assert(i == endpoints.len());
    reveal(seq_is_unique);
    assert(abstractify_end_points(*endpoints).len() == endpoints.len());
    assert forall|p: int, q: int|
        0 <= p && p < abstractify_end_points(*endpoints).len() &&
        0 <= q && q < abstractify_end_points(*endpoints).len() &&
        abstractify_end_points(*endpoints)[p] == abstractify_end_points(*endpoints)[q]
            ==> p == q
    by {
        if p != q {
            assert(0 <= p && p < endpoints.len());
            assert(0 <= q && q < endpoints.len());
            assert(endpoints[p]@ != endpoints[q]@);
            assert(abstractify_end_points(*endpoints)[p] == endpoints[p]@);
            assert(abstractify_end_points(*endpoints)[q] == endpoints[q]@);
        }
    }
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;

}

} // verus!
