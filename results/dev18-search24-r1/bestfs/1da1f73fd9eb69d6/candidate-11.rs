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

proof fn lemma_unique_iff_no_duplicates<T>(s: Seq<T>) -> (result: bool)
    requires
        s.len() >= 0,
    ensures
        result == seq_is_unique(s) && result == s.no_duplicates(),
{
    assert(s.no_duplicates() <==> seq_is_unique(s)) by {
        assert forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j by {
            if i != j {
                assert(s.no_duplicates() == false);
            }
        }
        assert forall|k: int| 0 <= k && k < s.len() ==> s.no_duplicates() == true by {
            if s.no_duplicates() == false {
                assert(false);
            }
        }
    }
}

proof fn lemma_abstractify_unique(endpoints: Vec<EndPoint>)
    ensures
        seq_is_unique(abstractify_end_points(endpoints)) <==> endpoints@.no_duplicates(),
{
    reveal(seq_is_unique);
    lemma_unique_iff_no_duplicates(abstractify_end_points(endpoints));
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