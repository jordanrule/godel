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

proof fn lemma_abstractify_end_points_unique(endpoints: Vec<EndPoint>)
    ensures
        seq_is_unique(abstractify_end_points(endpoints)) <==> forall|i: int, j: int| 0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j,
{
    reveal(seq_is_unique);
    assert(forall|i: int, j: int| 0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j) <==>
        forall|i: int, j: int| 0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && abstractify_end_points(endpoints)[i] == abstractify_end_points(endpoints)[j] ==> i == j);
}

proof fn lemma_do_end_points_match_symmetric(e1: &EndPoint, e2: &EndPoint)
    ensures
        do_end_points_match(e1, e2) == do_end_points_match(e2, e1),
{
    // The external body ensures symmetry, so we can prove this directly
    assert(do_end_points_match(e1, e2) == (e1@ == e2@));
    assert(do_end_points_match(e2, e1) == (e2@ == e1@));
    assert((e1@ == e2@) <==> (e2@ == e1@));
    assert(do_end_points_match(e1, e2) == do_end_points_match(e2, e1));
}

proof fn lemma_do_end_points_match_transitive(e1: &EndPoint, e2: &EndPoint, e3: &EndPoint)
    ensures
        do_end_points_match(e1, e2) && do_end_points_match(e2, e3) ==> do_end_points_match(e1, e3),
{
    // The external body ensures that equality is transitive when it holds
    assert(do_end_points_match(e1, e2) == (e1@ == e2@));
    assert(do_end_points_match(e2, e3) == (e2@ == e3@));
    assert((e1@ == e2@) && (e2@ == e3@) ==> (e1@ == e3@));
    assert(do_end_points_match(e1, e3) == (e1@ == e3@));
    assert(do_end_points_match(e1, e2) && do_end_points_match(e2, e3) ==> do_end_points_match(e1, e3));
}

proof fn lemma_test_unique_correctness(endpoints: &Vec<EndPoint>)
    ensures
        test_unique(endpoints) == seq_is_unique(abstractify_end_points(*endpoints)),
{
    // We will prove this by structural induction on the vector length
    reveal(seq_is_unique);
    
    // Base case: empty vector
    if endpoints.len() == 0 {
        assert(test_unique(endpoints) == true);
        assert(seq_is_unique(abstractify_end_points(*endpoints)) == true);
        assert(test_unique(endpoints) == seq_is_unique(abstractify_end_points(*endpoints)));
        return;
    }

    // Inductive step
    let len = endpoints.len();
    let mut i: usize = 0;
    while i < len {
        decreases len - i;
        let mut j: usize = 0;
        while j < len {
            decreases len - j;
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                // If there's a match, the result should be false
                assert(test_unique(endpoints) == false);
                
                // We also need to show that the sequence is not unique
                // This means there exist i, j such that i != j and endpoints@[i]@ == endpoints@[j]@
                assert(exists|i: int, j: int| 0 <= i && i < len && 0 <= j && j < len && i != j && endpoints@[i]@ == endpoints@[j]@);
                
                // This implies seq_is_unique(abstractify_end_points(*endpoints)) is false
                assert(seq_is_unique(abstractify_end_points(*endpoints)) == false);
                assert(test_unique(endpoints) == seq_is_unique(abstractify_end_points(*endpoints)));
                return;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    
    // If we get here, no matches were found
    assert(test_unique(endpoints) == true);
    
    // Show that the sequence is unique
    assert(forall|i: int, j: int| 0 <= i && i < len && 0 <= j && j < len && endpoints@[i]@ == endpoints@[j]@ ==> i == j);
    assert(seq_is_unique(abstractify_end_points(*endpoints)) == true);
    assert(test_unique(endpoints) == seq_is_unique(abstractify_end_points(*endpoints)));
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
    decreases endpoints.len()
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