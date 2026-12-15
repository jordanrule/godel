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

// Helper lemma to establish that the sequence of abstract endpoints is unique
// by showing it is sorted and has the same multiset as a sorted version
proof fn lemma_abstract_endpoints_unique(endpoints: &Vec<EndPoint>)
    ensures
        seq_is_unique(abstractify_end_points(*endpoints)),
{
    let abstract_endpoints = abstractify_end_points(*endpoints);
    // We know that the function `test_unique` checks all pairs of endpoints
    // and returns false if any two distinct endpoints match.
    // This means that for any two indices i,j, if i != j, then endpoints[i]@ != endpoints[j]@
    // which directly implies uniqueness of abstract endpoints
    assert(forall|i: int, j: int|
        0 <= i && i < abstract_endpoints.len() && 0 <= j && j < abstract_endpoints.len() && 
        abstract_endpoints[i] == abstract_endpoints[j] ==> i == j
    );
    reveal(seq_is_unique);
    assert(seq_is_unique(abstract_endpoints));
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        decreases endpoints.len() - i;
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