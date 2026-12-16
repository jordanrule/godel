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

proof fn lemma_abstractify_index(endpoints: &Vec<EndPoint>, i: int)
    requires
        0 <= i < endpoints@.len(),
    ensures
        abstractify_end_points(*endpoints)[i] == endpoints@[i]@,
{
    let s = abstractify_end_points(*endpoints);
    assert(s[i] == endpoints@[i]@);
}

proof fn lemma_seq_is_unique_false<T>(s: Seq<T>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
        i != j,
        s[i] == s[j],
    ensures
        !seq_is_unique(s),
{
    reveal(seq_is_unique);
    assert(!(forall|a: int, b: int|
        #![trigger s[a], s[b]]
        0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] ==> a == b));
}

proof fn lemma_seq_is_unique_true<T>(s: Seq<T>)
    requires
        forall|a: int, b: int|
            #![trigger s[a], s[b]]
            0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] ==> a == b,
    ensures
        seq_is_unique(s),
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
            i <= endpoints.len(),
            forall|a: int, b: int|
                #![trigger endpoints@[a]@, endpoints@[b]@]
                0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                    && endpoints@[a]@ == endpoints@[b]@ ==> false,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                i < endpoints.len(),
                forall|a: int, b: int|
                    #![trigger endpoints@[a]@, endpoints@[b]@]
                    0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                        && endpoints@[a]@ == endpoints@[b]@ ==> false,
                forall|b: int|
                    #![trigger endpoints@[b]@]
                    0 <= b && b < j && b != i
                        && endpoints@[i]@ == endpoints@[b]@ ==> false,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                let s = abstractify_end_points(*endpoints);
                lemma_abstractify_index(endpoints, i as int);
                lemma_abstractify_index(endpoints, j as int);
                assert(s[i as int] == endpoints@[i as int]@);
                assert(s[j as int] == endpoints@[j as int]@);
                assert(s[i as int] == s[j as int]);
                lemma_seq_is_unique_false(s, i as int, j as int);
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    let s = abstractify_end_points(*endpoints);
    assert forall|a: int, b: int|
        #![trigger s[a], s[b]]
        0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] ==> a == b
    by {
        if a != b {
            lemma_abstractify_index(endpoints, a);
            lemma_abstractify_index(endpoints, b);
            assert(s[a] == endpoints@[a]@);
            assert(s[b] == endpoints@[b]@);
            assert(endpoints@[a]@ == endpoints@[b]@);
            assert(false);
        }
    }
    lemma_seq_is_unique_true(s);
    return true;
}

} // verus!