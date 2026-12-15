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

pub proof fn lemma_unique_iff_no_equal_elements(
    endpoints: Vec<EndPoint>,
) {
    ensures(
        seq_is_unique(abstractify_end_points(endpoints))
            <==> 
        forall|i: int, j: int|
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j ==> abstractify_end_points(endpoints)[i] != abstractify_end_points(endpoints)[j]
    );
    assert forall|i: int, j: int|
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j ==> abstractify_end_points(endpoints)[i] != abstractify_end_points(endpoints)[j]
    by {
        reveal(seq_is_unique);
        assert(abstractify_end_points(endpoints)[i] == endpoints[i]@);
        assert(abstractify_end_points(endpoints)[j] == endpoints[j]@);
        if i != j {
            assert(endpoints[i]@ != endpoints[j]@);
        }
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        #[verifier::invariant(
            forall|k: int| 0 <= k && k < i ==> 
                forall|l: int| 0 <= l && l < endpoints.len() && k != l ==> 
                    abstractify_end_points(*endpoints)[k] != abstractify_end_points(*endpoints)[l]
        )]
        let mut j: usize = 0;
        while j < endpoints.len() {
            #[verifier::invariant(
                forall|k: int| 0 <= k && k < i ==> 
                    forall|l: int| 0 <= l && l < endpoints.len() && k != l ==> 
                        abstractify_end_points(*endpoints)[k] != abstractify_end_points(*endpoints)[l]
                &&
                forall|l: int| 0 <= l && l < j ==> 
                    abstractify_end_points(*endpoints)[i] != abstractify_end_points(*endpoints)[l]
            )]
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