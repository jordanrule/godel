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

proof fn check_unique_at_index(endpoints: &Vec<EndPoint>, i: usize)
    requires
        i < endpoints.len(),
    ensures
        forall|j: usize| 0 <= j && j < endpoints.len() && j != i ==> !do_end_points_match(&endpoints[i], &endpoints[j]),
{
    assert forall|j: usize| 0 <= j && j < endpoints.len() && j != i implies !do_end_points_match(&endpoints[i], &endpoints[j]) by {
        if j < endpoints.len() && j != i {
            let mut k: usize = 0;
            while k < endpoints.len() {
                decreases endpoints.len() - k;
                if k == i {
                    k = k + 1;
                    continue;
                }
                if k == j {
                    // We know that for all k != i, if k != j then do_end_points_match(&endpoints[i], &endpoints[k]) is false
                    // So do_end_points_match(&endpoints[i], &endpoints[j]) must also be false
                    assert(!do_end_points_match(&endpoints[i], &endpoints[j]));
                    break;
                }
                k = k + 1;
            }
        }
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        let mut j: usize = 0;
        while j < endpoints.len() {
            decreases endpoints.len() - j;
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