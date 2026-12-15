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

proof fn lemma_endpoints_match_equiv(e1: &EndPoint, e2: &EndPoint)
    ensures
        do_end_points_match(e1, e2) <==> (e1@ == e2@),
{
    reveal(seq_is_unique);
    assert(do_end_points_match(e1, e2) <==> (e1@ == e2@));
}

proof fn lemma_match_equiv(endpoints: Vec<EndPoint>)
    ensures
        forall|i: int, j: int|
            0 <= i < endpoints@.len() && 0 <= j < endpoints@.len() && do_end_points_match(&endpoints[i], &endpoints[j]) ==> endpoints@[i]@ == endpoints@[j]@,
        forall|i: int, j: int|
            0 <= i < endpoints@.len() && 0 <= j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> do_end_points_match(&endpoints[i], &endpoints[j]),
{
    assert forall|i: int, j: int|
        0 <= i < endpoints@.len() && 0 <= j < endpoints@.len() && do_end_points_match(&endpoints[i], &endpoints[j]) implies endpoints@[i]@ == endpoints@[j]@ by {
        lemma_endpoints_match_equiv(&endpoints[i], &endpoints[j]);
    }
    assert forall|i: int, j: int|
        0 <= i < endpoints@.len() && 0 <= j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ implies do_end_points_match(&endpoints[i], &endpoints[j]) by {
        lemma_endpoints_match_equiv(&endpoints[i], &endpoints[j]);
    }
}

proof fn lemma_unique_equiv(endpoints: Vec<EndPoint>)
    ensures
        seq_is_unique(abstractify_end_points(endpoints)) <==>
        forall|i: int, j: int|
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j,
{
    reveal(seq_is_unique);
    assert(forall|i: int, j: int|
        #![trigger endpoints@[i], endpoints@[j]]
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j)
        <==>
        seq_is_unique(abstractify_end_points(endpoints)));
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        decreases(endpoints.len() - i);
        let mut j: usize = 0;
        while j < endpoints.len() {
            decreases(endpoints.len() - j);
            invariant(
                forall|i0: int, j0: int|
                    0 <= i0 < i && 0 <= j0 < j && endpoints@[i0]@ == endpoints@[j0]@ ==> i0 == j0
                    ==>
                    forall|i0: int, j0: int|
                        0 <= i0 < i && 0 <= j0 < j && do_end_points_match(&endpoints[i0], &endpoints[j0]) ==> i0 == j0
            );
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