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

pub proof fn lemma_abstractify_end_points_unique(endpoints: &Vec<EndPoint>)
    requires
        seq_is_unique(abstractify_end_points(*endpoints)),
    ensures
        forall|i: int, j: int|
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j
            ==> !do_end_points_match(&endpoints[i], &endpoints[j]),
{
    assert forall|i: int, j: int|
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j
        implies !do_end_points_match(&endpoints[i], &endpoints[j]) by {
        reveal(seq_is_unique);
        let abstract_endpoints = abstractify_end_points(*endpoints);
        assert(abstract_endpoints[i] == endpoints[i]@);
        assert(abstract_endpoints[j] == endpoints[j]@);
        assert(abstract_endpoints[i] != abstract_endpoints[j]) by {
            assert(abstract_endpoints[i] == endpoints[i]@);
            assert(abstract_endpoints[j] == endpoints[j]@);
            assert(abstract_endpoints[i] == abstract_endpoints[j] ==> i == j);
            assert(i != j);
        }
        reveal(do_end_points_match);
    }
}

pub proof fn lemma_abstractify_end_points_not_unique(endpoints: &Vec<EndPoint>)
    requires
        exists|i: int, j: int|
            0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j
            && do_end_points_match(&endpoints[i], &endpoints[j]),
    ensures
        !seq_is_unique(abstractify_end_points(*endpoints)),
{
    assert(exists|i: int, j: int|
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j
        && do_end_points_match(&endpoints[i], &endpoints[j]));
    assert forall|i: int, j: int|
        0 <= i && i < endpoints@.len() && 0 <= j && j < endpoints@.len() && i != j
        implies do_end_points_match(&endpoints[i], &endpoints[j]) by {
        reveal(do_end_points_match);
    }
    reveal(seq_is_unique);
    let abstract_endpoints = abstractify_end_points(*endpoints);
    assert(abstract_endpoints[i] == endpoints[i]@);
    assert(abstract_endpoints[j] == endpoints[j]@);
    assert(abstract_endpoints[i] == abstract_endpoints[j]);
    assert(i != j);
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
    decreases endpoints@.len(),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        invariant(
            i <= endpoints.len(),
            forall|k: int| 0 <= k && k < i ==> 
                forall|l: int| 0 <= l && l < endpoints@.len() && k != l ==> 
                    !do_end_points_match(&endpoints[k], &endpoints[l])
        );
        decreases endpoints@.len() - i;
        let mut j: usize = 0;
        while j < endpoints.len() {
            invariant(
                j <= endpoints.len(),
                i < endpoints.len(),
                forall|k: int| 0 <= k && k < i ==> 
                    forall|l: int| 0 <= l && l < endpoints@.len() && k != l ==> 
                        !do_end_points_match(&endpoints[k], &endpoints[l]),
                forall|k: int| 0 <= k && k < i ==> 
                    forall|l: int| 0 <= l && l < j ==> 
                        !do_end_points_match(&endpoints[k], &endpoints[l])
            );
            decreases endpoints@.len() - j;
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