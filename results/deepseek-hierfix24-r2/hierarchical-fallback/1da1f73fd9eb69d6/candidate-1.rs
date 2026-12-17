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
    reveal(seq_is_unique);
    assert(s.len() == endpoints.len());

    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            0 <= i && i <= endpoints.len(),
            forall|p: int, q: int|
                #![trigger s[p], s[q]]
                0 <= p && p < i && 0 <= q && q < endpoints.len() && p != q
                    ==> s[p] != s[q],
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= i && i < endpoints.len(),
                0 <= j && j <= endpoints.len(),
                forall|p: int, q: int|
                    #![trigger s[p], s[q]]
                    0 <= p && p < i && 0 <= q && q < endpoints.len() && p != q
                        ==> s[p] != s[q],
                forall|q: int|
                    #![trigger s[i], s[q]]
                    0 <= q && q < j && q != i ==> s[i] != s[q],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(s[i] == endpoints[i]@);
                assert(s[j] == endpoints[j]@);
                assert(s[i] == s[j]);
                assert(!seq_is_unique(s)) by {
                    if seq_is_unique(s) {
                        assert(i != j);
                        assert(s[i] == s[j]);
                        assert(i == j);
                        assert(false);
                    }
                }
                return false;
            }

            if i != j {
                assert(s[i] == endpoints[i]@);
                assert(s[j] == endpoints[j]@);
                assert(s[i] != s[j]);
            }

            j = j + 1;
        }

        assert forall|p: int, q: int|
            #![trigger s[p], s[q]]
            0 <= p && p < i + 1 && 0 <= q && q < endpoints.len() && p != q
                implies s[p] != s[q]
        by {
            if p < i {
                assert(s[p] != s[q]);
            } else {
                assert(p == i);
                assert(s[p] != s[q]);
            }
        };

        i = i + 1;
    }

    assert(seq_is_unique(s)) by {
        assert forall|p: int, q: int|
            #![trigger s[p], s[q]]
            0 <= p && p < s.len() && 0 <= q && q < s.len() && s[p] == s[q]
                implies p == q
        by {
            if p != q {
                assert(s[p] != s[q]);
            }
        };
    };

    return true;

}

} // verus!
