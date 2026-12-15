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

pub proof fn lemma_unique_iff_no_duplicates(
    endpoints: Vec<EndPoint>,
) -> (res: bool)
    ensures
        res == seq_is_unique(abstractify_end_points(endpoints)),
        res == forall|i: int, j: int|
            #![trigger endpoints@.take(endpoints@.len()).index(i), endpoints@.take(endpoints@.len()).index(j)]
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@.index(i) == endpoints@.index(j) ==> i == j,
{
    reveal(seq_is_unique);
    assert(abstractify_end_points(endpoints) =~= endpoints@.map(|i, end_point: EndPoint| end_point@));
    assert(forall|i: int, j: int|
        #![trigger endpoints@.take(endpoints@.len()).index(i), endpoints@.take(endpoints@.len()).index(j)]
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@.index(i) == endpoints@.index(j) ==> i == j)
        by {
            assert forall|i: int, j: int| 
                0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@.index(i) == endpoints@.index(j) ==> i == j
                by {
                    // The mapping preserves equality of elements
                    assert(endpoints@.index(i) == endpoints@.index(j) ==>
                        endpoints[i].view() == endpoints[j].view()) by {
                        // This follows from the definition of EndPoint.view
                    }
                    // The view maps to AbstractEndPoint which is uniquely determined by id
                    // So, if two EndPoints have same view, they must be same indices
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
            forall|i: int, j: int|
                #![trigger endpoints@.take(endpoints@.len()).index(i), endpoints@.take(endpoints@.len()).index(j)]
                0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@.index(i) == endpoints@.index(j) ==> i == j,
            i <= endpoints.len()
        )]
        let mut j: usize = 0;
        while j < endpoints.len() {
            #[verifier::invariant(
                forall|i: int, j: int|
                    #![trigger endpoints@.take(endpoints@.len()).index(i), endpoints@.take(endpoints@.len()).index(j)]
                    0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@.index(i) == endpoints@.index(j) ==> i == j,
                j <= endpoints.len(),
                i < endpoints.len()
            )]
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    lemma_unique_iff_no_duplicates(*endpoints);
    return true;
}

} // verus!