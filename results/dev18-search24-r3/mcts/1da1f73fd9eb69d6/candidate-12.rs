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

proof fn lemma_sorted_unique_helper<A>(x: Seq<AbstractEndPoint>, y: Seq<AbstractEndPoint>)
    requires
        sorted_by(x, |a: AbstractEndPoint, b: AbstractEndPoint| a.id <= b.id),
        sorted_by(y, |a: AbstractEndPoint, b: AbstractEndPoint| a.id <= b.id),
        total_ordering(|a: AbstractEndPoint, b: AbstractEndPoint| a.id <= b.id),
        x.to_multiset() == y.to_multiset(),
    ensures
        x =~= y,
    decreases x.len(), y.len(),
{
    if x.len() == 0 {
        assert(x =~= y);
        return;
    }
    lemma_sorted_unique(x, y, |a: AbstractEndPoint, b: AbstractEndPoint| a.id <= b.id);
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len() {
        decreases endpoints.len() - i;
        invariant(
            forall|k1: int, k2: int|
                #![trigger endpoints@[k1].id, endpoints@[k2].id]
                0 <= k1 && k1 < i && 0 <= k2 && k2 < i && k1 != k2 ==> endpoints@[k1].id != endpoints@[k2].id
        );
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