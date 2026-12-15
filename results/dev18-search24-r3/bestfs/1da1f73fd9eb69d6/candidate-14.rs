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

proof fn lemma_unique_helper(endpoints: Vec<EndPoint>, i: int)
    requires
        0 <= i <= endpoints.len(),
    ensures
        seq_is_unique(abstractify_end_points(endpoints.take(i))) <==>
        forall|k1: int, k2: int| 0 <= k1 < i && 0 <= k2 < i && k1 != k2 ==> abstractify_end_points(endpoints.take(i))[k1] != abstractify_end_points(endpoints.take(i))[k2],
{
    reveal(seq_is_unique);
    assert forall|k1: int, k2: int| 0 <= k1 < i && 0 <= k2 < i && k1 != k2 ==> abstractify_end_points(endpoints.take(i))[k1] != abstractify_end_points(endpoints.take(i))[k2] by {
        let map_def = abstractify_end_points(endpoints.take(i));
        assert(map_def[k1] == endpoints.take(i)[k1]@);
        assert(map_def[k2] == endpoints.take(i)[k2]@);
        if k1 != k2 {
            assert(endpoints.take(i)[k1]@ != endpoints.take(i)[k2]@);
        }
    }
    assert forall|k1: int, k2: int| 0 <= k1 < i && 0 <= k2 < i && k1 != k2 ==> abstractify_end_points(endpoints.take(i))[k1] != abstractify_end_points(endpoints.take(i))[k2] ==>
        seq_is_unique(abstractify_end_points(endpoints.take(i))) by {
        reveal(seq_is_unique);
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        decreases endpoints.len() - i;
        invariant forall|i0: int| 0 <= i0 < i ==> seq_is_unique(abstractify_end_points(endpoints.take(i0)));
        let mut j: usize = 0;
        while j < endpoints.len() {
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