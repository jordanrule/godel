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
                #![trigger endpoints@[p]@, endpoints@[q]@]
                0 <= p && p < q && q < i as int ==>
                    endpoints@[p]@ != endpoints@[q]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|p: int, q: int|
                    #![trigger endpoints@[p]@, endpoints@[q]@]
                    0 <= p && p < q && q < i as int ==>
                        endpoints@[p]@ != endpoints@[q]@,
                forall|q: int|
                    #![trigger endpoints@[q]@]
                    0 <= q && q < j as int && q != i as int ==>
                        endpoints@[i as int]@ != endpoints@[q]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                assert(0 <= i as int && i as int < endpoints@.len());
                assert(0 <= j as int && j as int < endpoints@.len());
                assert(endpoints@[i as int]@ == endpoints@[j as int]@);
                assert(abstractify_end_points(*endpoints)[i as int]
                    == endpoints@[i as int]@);
                assert(abstractify_end_points(*endpoints)[j as int]
                    == endpoints@[j as int]@);
                assert(abstractify_end_points(*endpoints)[i as int]
                    == abstractify_end_points(*endpoints)[j as int]);
                assert(i as int != j as int);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            assert(i == j || endpoints@[i as int]@ != endpoints@[j as int]@);
            j = j + 1;
        }
        assert(j == endpoints.len());
        assert forall|p: int, q: int|
            0 <= p && p < q && q < i as int + 1
            implies endpoints@[p]@ != endpoints@[q]@ by {
                if q < i as int {
                    assert(endpoints@[p]@ != endpoints@[q]@);
                } else {
                    assert(q == i as int);
                    assert(p < i as int);
                    assert(p != i as int);
                    assert(endpoints@[i as int]@ != endpoints@[p]@);
                    assert(endpoints@[p]@ != endpoints@[i as int]@);
                }
            };
        i = i + 1;
    };
    assert(i == endpoints.len());
    reveal(seq_is_unique);
    assert forall|p: int, q: int|
        0 <= p && p < endpoints@.len()
        && 0 <= q && q < endpoints@.len()
        && abstractify_end_points(*endpoints)[p]
            == abstractify_end_points(*endpoints)[q]
        implies p == q by {
            assert(abstractify_end_points(*endpoints)[p] == endpoints@[p]@);
            assert(abstractify_end_points(*endpoints)[q] == endpoints@[q]@);
            if p < q {
                assert(endpoints@[p]@ != endpoints@[q]@);
            } else if q < p {
                assert(endpoints@[q]@ != endpoints@[p]@);
            }
        };
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;

}

} // verus!
