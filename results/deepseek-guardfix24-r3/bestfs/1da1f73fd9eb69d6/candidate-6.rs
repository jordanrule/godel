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
                #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                0 <= a && a < i && 0 <= b && b < endpoints.len()
                    && abstractify_end_points(*endpoints)[a] == abstractify_end_points(*endpoints)[b]
                    ==> a == b,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|a: int, b: int|
                    #![trigger abstractify_end_points(*endpoints)[a], abstractify_end_points(*endpoints)[b]]
                    0 <= a && a < i && 0 <= b && b < endpoints.len()
                        && abstractify_end_points(*endpoints)[a] == abstractify_end_points(*endpoints)[b]
                        ==> a == b,
                forall|b: int|
                    #![trigger abstractify_end_points(*endpoints)[b]]
                    0 <= b && b < j && b != i as int
                        ==> abstractify_end_points(*endpoints)[i as int] != abstractify_end_points(*endpoints)[b],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(abstractify_end_points(*endpoints)[i as int] == abstractify_end_points(*endpoints)[j as int]);
                assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                return false;
            }
            j = j + 1;
        }
        assert forall|b: int|
            0 <= b && b < endpoints.len() && b != i as int
                implies abstractify_end_points(*endpoints)[i as int] != abstractify_end_points(*endpoints)[b]
        by {
            assert(0 <= b && b < endpoints.len() && b != i as int);
            assert(0 <= b && b < j && b != i as int);
        }
        assert forall|a: int, b: int|
            0 <= a && a <= i as int && 0 <= b && b < endpoints.len()
                && abstractify_end_points(*endpoints)[a] == abstractify_end_points(*endpoints)[b]
                implies a == b
        by {
            assert(0 <= a && a <= i as int && 0 <= b && b < endpoints.len()
                && abstractify_end_points(*endpoints)[a] == abstractify_end_points(*endpoints)[b]);
            if a < i as int {
                assert(a == b);
            } else {
                assert(a == i as int);
                if b != i as int {
                    assert(abstractify_end_points(*endpoints)[i as int] != abstractify_end_points(*endpoints)[b]);
                }
            }
        }
        i = i + 1;
    };
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;
}

} // verus!
