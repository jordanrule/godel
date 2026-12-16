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
                0 <= p && p < endpoints.len()
                && 0 <= q && q < endpoints.len()
                && p != q && p < i
                ==> endpoints@[p]@ != endpoints@[q]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                i < endpoints.len(),
                forall|p: int, q: int|
                    0 <= p && p < endpoints.len()
                    && 0 <= q && q < endpoints.len()
                    && p != q && (p < i || (p == i && q < j))
                    ==> endpoints@[p]@ != endpoints@[q]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    assert((i as int) != (j as int));
                    assert(endpoints@[i as int]@ == endpoints@[j as int]@);
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == endpoints@[i as int]@);
                    assert(abstractify_end_points(*endpoints)[j as int]
                        == endpoints@[j as int]@);
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == abstractify_end_points(*endpoints)[j as int]);
                    assert(seq_is_unique(abstractify_end_points(*endpoints))
                        ==> (i as int) == (j as int));
                    assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                }
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    proof {
        reveal(seq_is_unique);
        assert(i == endpoints.len());
        let s = abstractify_end_points(*endpoints);
        assert forall|p: int, q: int|
            0 <= p && p < endpoints.len()
            && 0 <= q && q < endpoints.len()
            && s[p] == s[q]
            implies p == q
        by {
            if p != q {
                assert(p < i);
                assert(endpoints@[p]@ != endpoints@[q]@);
                assert(s[p] == endpoints@[p]@);
                assert(s[q] == endpoints@[q]@);
            }
        }
        assert(seq_is_unique(s));
    }
    return true;

}

} // verus!
