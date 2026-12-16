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
            0 <= i <= endpoints.len(),
            forall|p: int, q: int|
                #![trigger endpoints[p]@, endpoints[q]@]
                0 <= p && p < q && q < i ==> endpoints[p]@ != endpoints[q]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= j <= endpoints.len(),
                0 <= i < endpoints.len(),
                forall|p: int, q: int|
                    #![trigger endpoints[p]@, endpoints[q]@]
                    0 <= p && p < q && q < i ==> endpoints[p]@ != endpoints[q]@,
                forall|k: int|
                    #![trigger endpoints[k]@]
                    0 <= k && k < j && k < i ==> endpoints[k]@ != endpoints[i]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(endpoints[i]@ == endpoints[j]@);
                reveal(seq_is_unique);
                let (p, q): (int, int) = if i < j { (i as int, j as int) } else { (j as int, i as int) };
                assert(0 <= p && p < q && q < endpoints.len());
                assert(abstractify_end_points(*endpoints)[p] == endpoints[p]@);
                assert(abstractify_end_points(*endpoints)[q] == endpoints[q]@);
                assert(abstractify_end_points(*endpoints)[p] == abstractify_end_points(*endpoints)[q]);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            j = j + 1;
        }
        assert forall|k: int|
            #![trigger endpoints[k]@]
            0 <= k && k < i ==> endpoints[k]@ != endpoints[i]@
        by {
            if 0 <= k && k < i {
                assert(0 <= k && k < j && k < i);
            }
        }
        i = i + 1;
    };
    reveal(seq_is_unique);
    assert forall|p: int, q: int|
        #![trigger abstractify_end_points(*endpoints)[p], abstractify_end_points(*endpoints)[q]]
        0 <= p && p < abstractify_end_points(*endpoints).len()
        && 0 <= q && q < abstractify_end_points(*endpoints).len()
        && abstractify_end_points(*endpoints)[p] == abstractify_end_points(*endpoints)[q]
        ==> p == q
    by {
        if 0 <= p && p < abstractify_end_points(*endpoints).len()
            && 0 <= q && q < abstractify_end_points(*endpoints).len()
            && abstractify_end_points(*endpoints)[p] == abstractify_end_points(*endpoints)[q]
        {
            assert(abstractify_end_points(*endpoints).len() == endpoints.len());
            assert(abstractify_end_points(*endpoints)[p] == endpoints[p]@);
            assert(abstractify_end_points(*endpoints)[q] == endpoints[q]@);
            if p < q {
                assert(0 <= p && p < q && q < i);
                assert(endpoints[p]@ != endpoints[q]@);
            } else if q < p {
                assert(0 <= q && q < p && p < i);
                assert(endpoints[q]@ != endpoints[p]@);
            }
        }
    }
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;
}

} // verus!
