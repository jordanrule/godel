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

proof fn lemma_unique_iff_no_duplicates<T>(s: Seq<T>) -> (res: bool)
    ensures
        res == seq_is_unique(s) <==> s.no_duplicates(),
    decreases s.len(),
{
    if s.no_duplicates() {
        assert(seq_is_unique(s));
    } else {
        assert(!seq_is_unique(s));
    }
}

proof fn lemma_abstractify_end_points_unique(endpoints: Vec<EndPoint>) -> (res: bool)
    ensures
        seq_is_unique(abstractify_end_points(endpoints)) <==> endpoints@.no_duplicates(),
    decreases endpoints@.len(),
{
    reveal(seq_is_unique);
    assert forall|i: int, j: int| 0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && abstractify_end_points(endpoints)[i] == abstractify_end_points(endpoints)[j] implies i == j by {
        if i == j {
            assert(i == j);
        } else {
            assert(endpoints[i].id@ == endpoints[j].id@);
            assert(endpoints[i]@ == endpoints[j]@);
        }
    }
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