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
                endpoints@.len() == abstractify_end_points(*endpoints).len(),
                forall|p: int, q: int|
                    0 <= p < endpoints@.len() && 0 <= q < endpoints@.len() && p != q
                        ==> #[trigger] abstractify_end_points(*endpoints)[p]
                                != #[trigger] abstractify_end_points(*endpoints)[q],
            decreases endpoints.len() - i,
        {
            let mut j: usize = 0;
            while j < endpoints.len()
                invariant
                    j <= endpoints.len(),
                    i <= endpoints.len(),
                    i < endpoints.len(),
                    endpoints@.len() == abstractify_end_points(*endpoints).len(),
                    forall|p: int, q: int|
                        0 <= p < endpoints@.len() && 0 <= q < endpoints@.len() && p != q
                            ==> #[trigger] abstractify_end_points(*endpoints)[p]
                                    != #[trigger] abstractify_end_points(*endpoints)[q],
                    forall|q: int|
                        0 <= q < j && q != i
                            ==> abstractify_end_points(*endpoints)[i]
                                    != abstractify_end_points(*endpoints)[q],
                decreases endpoints.len() - j,
            {
                if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                    return false;
                }
                proof {
                    assert(abstractify_end_points(*endpoints)[i as int] == endpoints[i as int]@);
                    assert(abstractify_end_points(*endpoints)[j as int] == endpoints[j as int]@);
                    if i != j {
                        assert(!do_end_points_match(&endpoints[i], &endpoints[j]));
                        assert(endpoints[i as int]@ != endpoints[j as int]@);
                        assert(abstractify_end_points(*endpoints)[i as int]
                            != abstractify_end_points(*endpoints)[j as int]);
                    }
                }
                j = j + 1;
            }
            proof {
                assert forall|q: int|
                    0 <= q < endpoints@.len() && q != i
                    implies abstractify_end_points(*endpoints)[i]
                        != abstractify_end_points(*endpoints)[q] by {
                    assert(abstractify_end_points(*endpoints)[q] == endpoints[q]@);
                    assert(!do_end_points_match(&endpoints[i], &endpoints[q]));
                    assert(endpoints[i as int]@ != endpoints[q]@);
                }
            }
            i = i + 1;
        }
        proof {
            assert forall|p: int, q: int|
                0 <= p < abstractify_end_points(*endpoints).len()
                    && 0 <= q < abstractify_end_points(*endpoints).len()
                    && abstractify_end_points(*endpoints)[p]
                        == abstractify_end_points(*endpoints)[q]
                implies p == q by {
                assert(abstractify_end_points(*endpoints)[p] == endpoints[p]@);
                assert(abstractify_end_points(*endpoints)[q] == endpoints[q]@);
                if p != q {
                    assert(abstractify_end_points(*endpoints)[p]
                        != abstractify_end_points(*endpoints)[q]);
                }
            }
            assert(seq_is_unique(abstractify_end_points(*endpoints)));
        }
        return true;
}

} // verus!
