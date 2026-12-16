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

proof fn lemma_seq_is_unique_unfold<T>(s: Seq<T>)
    ensures
        seq_is_unique(s) == (forall|i: int, j: int|
            #![trigger s[i], s[j]]
            0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j),
{
    reveal(seq_is_unique);
}

proof fn lemma_seq_is_unique_fold<T>(s: Seq<T>)
    ensures
        (forall|i: int, j: int|
            #![trigger s[i], s[j]]
            0 <= i && i < s.len() && 0 <= j && j < s.len() && s[i] == s[j] ==> i == j)
        ==> seq_is_unique(s),
{
    reveal(seq_is_unique);
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            0 <= i <= endpoints.len(),
            forall|a: int, b: int|
                #![trigger endpoints@[a], endpoints@[b]]
                0 <= a && a < i && 0 <= b && b < endpoints.len()
                    && endpoints@[a]@ == endpoints@[b]@ ==> a == b,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= i < endpoints.len(),
                0 <= j <= endpoints.len(),
                forall|a: int, b: int|
                    #![trigger endpoints@[a], endpoints@[b]]
                    0 <= a && a < i && 0 <= b && b < endpoints.len()
                        && endpoints@[a]@ == endpoints@[b]@ ==> a == b,
                forall|b: int|
                    #![trigger endpoints@[i], endpoints@[b]]
                    0 <= b && b < j && endpoints@[i]@ == endpoints@[b]@ ==> i == b,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    let s = abstractify_end_points(*endpoints);
                    assert(s[i as int] == endpoints@[i as int]@);
                    assert(s[j as int] == endpoints@[j as int]@);
                    assert(s[i as int] == s[j as int]);
                    assert(0 <= i as int && i as int < s.len());
                    assert(0 <= j as int && j as int < s.len());
                    assert(i as int != j as int);
                    assert(!(forall|a: int, b: int|
                        #![trigger s[a], s[b]]
                        0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] ==> a == b));
                    lemma_seq_is_unique_unfold(s);
                }
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    proof {
        let s = abstractify_end_points(*endpoints);
        assert forall|a: int, b: int|
            #![trigger s[a], s[b]]
            0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] ==> a == b
        by {
            assert(s[a] == endpoints@[a]@);
            assert(s[b] == endpoints@[b]@);
        };
        lemma_seq_is_unique_fold(s);
    }
    return true;
}

} // verus!
