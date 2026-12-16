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
                    0 <= b && b < j && b != i
                        && abstractify_end_points(*endpoints)[i] == abstractify_end_points(*endpoints)[b]
                        ==> false,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(abstractify_end_points(*endpoints)[i as int]
                    == abstractify_end_points(*endpoints)[j as int]);
                assert(false);
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    assert(seq_is_unique(abstractify_end_points(*endpoints))) by {
        reveal(seq_is_unique);
        assert forall|x: int, y: int|
            0 <= x && x < abstractify_end_points(*endpoints).len()
                && 0 <= y && y < abstractify_end_points(*endpoints).len()
                && abstractify_end_points(*endpoints)[x] == abstractify_end_points(*endpoints)[y]
                implies x == y
        by {
            assert(abstractify_end_points(*endpoints).len() == endpoints.len());
            if x < y {
                assert(0 <= x && x < i);
            } else if y < x {
                assert(0 <= y && y < i);
            }
        };
    };
    return true;
}

} // verus!
