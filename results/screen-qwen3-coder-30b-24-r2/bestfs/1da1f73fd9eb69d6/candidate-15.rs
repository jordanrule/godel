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

// Helper lemma to establish that abstractify_end_points produces a sequence with unique elements
// when the input vector has unique EndPoint IDs
proof fn lemma_abstractify_unique(end_points: Vec<EndPoint>)
    requires
        seq_is_unique(abstractify_end_points(end_points)),
    ensures
        forall|i: int, j: int|
            0 <= i && i < end_points@.len() && 0 <= j && j < end_points@.len() &&
            end_points[i].id@ == end_points[j].id@ ==> i == j,
{
    assert forall|i: int, j: int|
        0 <= i && i < end_points@.len() && 0 <= j && j < end_points@.len() &&
        end_points[i].id@ == end_points[j].id@ implies i == j by {
        let abstract_i = end_points[i]@;
        let abstract_j = end_points[j]@;
        assert(abstract_i == abstract_j <==> end_points[i]@ == end_points[j]@);
        assert(abstract_i == abstract_j ==> i == j) by {
            reveal(seq_is_unique);
            assert(forall|k: int, l: int|
                #![trigger end_points@.map(|i, ep: EndPoint| ep@)[k], end_points@.map(|i, ep: EndPoint| ep@)[l]]
                0 <= k && k < end_points@.len() && 0 <= l && l < end_points@.len() && 
                end_points@.map(|i, ep: EndPoint| ep@)[k] == end_points@.map(|i, ep: EndPoint| ep@)[l] ==> k == l);
            assert(end_points@.map(|i, ep: EndPoint| ep@)[i] == end_points@.map(|i, ep: EndPoint| ep@)[j]);
            assert(i == j);
        }
    }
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