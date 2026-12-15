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

proof fn lemma_match_eq_view(e1: &EndPoint, e2: &EndPoint)
    ensures
        do_end_points_match(e1, e2) == (e1@ == e2@),
{
    // This is just a wrapper around the external body contract
    assert(do_end_points_match(e1, e2) == (e1@ == e2@));
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        invariant
            [
                i <= endpoints.len(),
                forall|k: int| 0 <= k && k < i ==> 
                    !exists|j: int| 0 <= j && j < i && j != k && do_end_points_match(&endpoints[k], &endpoints[j]),
            ];
        let mut j: usize = 0;
        while j < endpoints.len() {
            decreases endpoints.len() - j;
            invariant
                [
                    j <= endpoints.len(),
                    i < endpoints.len(),
                    forall|k: int| 0 <= k && k < i ==> 
                        !exists|j_: int| 0 <= j_ && j_ < i && j_ != k && do_end_points_match(&endpoints[k], &endpoints[j_]),
                    forall|k: int| 0 <= k && k < i ==> 
                        !exists|j_: int| 0 <= j_ && j_ < j && j_ != k && do_end_points_match(&endpoints[k], &endpoints[j_]),
                ];
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    return true;
}

} // verus!