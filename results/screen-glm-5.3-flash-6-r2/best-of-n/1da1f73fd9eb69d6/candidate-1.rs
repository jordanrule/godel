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
            forall|p: int, q: int|
                0 <= p < i && 0 <= q < endpoints.len() && p != q
                    ==> abstractify_end_points(*endpoints)[p]
                        != abstractify_end_points(*endpoints)[q],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                forall|p: int, q: int|
                    (0 <= p < i || (p == i && 0 <= q < j)) && 0 <= q < endpoints.len() && p != q
                        ==> abstractify_end_points(*endpoints)[p]
                            != abstractify_end_points(*endpoints)[q],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    let a = abstractify_end_points(*endpoints);
                    assert(endpoints[i]@ == endpoints[j]@);
                    assert(a[i] == a[j]);
                    assert(0 <= i < a.len() && 0 <= j < a.len() && i != j);
                    assert(!seq_is_unique(a));
                }
                return false;
            }
            proof {
                let a = abstractify_end_points(*endpoints);
                assert(a[i] != a[j] || i == j);
            }
            j = j + 1;
        }
        proof {
            assert(j == endpoints.len());
            assert(forall|p: int, q: int|
                0 <= p < i + 1 && 0 <= q < endpoints.len() && p != q
                    ==> abstractify_end_points(*endpoints)[p]
                        != abstractify_end_points(*endpoints)[q]);
        }
        i = i + 1;
    }
    proof {
        assert(i == endpoints.len());
        let a = abstractify_end_points(*endpoints);
        assert(forall|p: int, q: int|
            0 <= p < a.len() && 0 <= q < a.len() && p != q ==> a[p] != a[q]);
        reveal(seq_is_unique);
        assert forall|i2: int, j2: int|
            #![trigger a[i2], a[j2]]
            0 <= i2 && i2 < a.len() && 0 <= j2 && j2 < a.len() && a[i2] == a[j2]
                ==> i2 == j2 by {
            if 0 <= i2 && i2 < a.len() && 0 <= j2 && j2 < a.len() && a[i2] == a[j2] && i2 != j2 {
                assert(a[i2] != a[j2]);
            }
        }
        assert(seq_is_unique(a));
    }
    return true;
}

} // verus!
