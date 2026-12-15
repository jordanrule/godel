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

pub proof fn lemma_abstractify_end_points_unique(endpoints: Vec<EndPoint>)
    ensures
        seq_is_unique(abstractify_end_points(endpoints)) <==> forall|i: int, j: int|
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j,
{
    reveal(seq_is_unique);
    assert(forall|i: int, j: int|
        #![trigger endpoints@[i]@, endpoints@[j]@]
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j)
        <==> seq_is_unique(abstractify_end_points(endpoints)))
        by {
            assert forall|i: int, j: int| #![trigger endpoints@[i]@, endpoints@[j]@] 0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j
                implies seq_is_unique(abstractify_end_points(endpoints))
                by {
                    reveal(seq_is_unique);
                    assert(0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j);
                }
            assert forall|i: int, j: int| seq_is_unique(abstractify_end_points(endpoints)) implies 0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j
                by {
                    reveal(seq_is_unique);
                    assert(0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && endpoints@[i]@ == endpoints@[j]@ ==> i == j);
                }
        }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        invariant(
            0 <= i && i <= endpoints.len(),
            forall|k: int, l: int| 0 <= k && k < i && 0 <= l && l < endpoints@.len() && k != l && do_end_points_match(&endpoints[k], &endpoints[l]) ==> false,
        );
        decreases(endpoints.len() - i);
        let mut j: usize = 0;
        while j < endpoints.len() {
            invariant(
                0 <= j && j <= endpoints.len(),
                0 <= i && i < endpoints.len(),
                forall|k: int, l: int| 0 <= k && k < i && 0 <= l && l < endpoints@.len() && k != l && do_end_points_match(&endpoints[k], &endpoints[l]) ==> false,
            );
            decreases(endpoints.len() - j);
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    lemma_abstractify_end_points_unique(*endpoints);
    assert(seq_is_unique(abstractify_end_points(*endpoints)));
    return true;
}

} // verus!