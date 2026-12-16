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

proof fn lemma_abstractify_index(endpoints: &Vec<EndPoint>, k: int)
    requires
        0 <= k < endpoints.len(),
    ensures
        abstractify_end_points(*endpoints)[k] == endpoints[k]@,
{
    let s = endpoints@;
    assert(abstractify_end_points(*endpoints) =~= s.map(|i, end_point: EndPoint| end_point@));
    assert(s.map(|i, end_point: EndPoint| end_point@)[k] == endpoints[k]@);
}

proof fn lemma_row_extends_unique(endpoints: &Vec<EndPoint>, i: int)
    requires
        0 <= i < endpoints.len(),
        seq_is_unique(abstractify_end_points(*endpoints).take(i)),
        forall|j: int|
            0 <= j < endpoints.len() && j != i
                ==> endpoints[i]@ != endpoints[j]@,
    ensures
        seq_is_unique(abstractify_end_points(*endpoints).take(i + 1)),
{
    reveal(seq_is_unique);
    let s = abstractify_end_points(*endpoints);
    assert forall|a: int, b: int|
        #![trigger s.take(i + 1)[a], s.take(i + 1)[b]]
        0 <= a && a < s.take(i + 1).len() && 0 <= b && b < s.take(i + 1).len()
            && s.take(i + 1)[a] == s.take(i + 1)[b]
        implies a == b
    by {
        lemma_seq_take_len(s, i + 1);
        lemma_seq_take_index(s, i + 1, a);
        lemma_seq_take_index(s, i + 1, b);
        assert(s.take(i + 1)[a] == s[a]);
        assert(s.take(i + 1)[b] == s[b]);
        if a < i && b < i {
            lemma_seq_take_len(s, i);
            lemma_seq_take_index(s, i, a);
            lemma_seq_take_index(s, i, b);
            assert(s.take(i)[a] == s[a]);
            assert(s.take(i)[b] == s[b]);
        } else if a == i && b == i {
        } else if a == i {
            assert(b < i);
            assert(s[a] == endpoints[i]@);
            assert(s[b] == endpoints[b]@);
            assert(endpoints[i]@ != endpoints[b]@);
        } else {
            assert(a < i);
            assert(b == i);
            assert(s[b] == endpoints[i]@);
            assert(s[a] == endpoints[a]@);
            assert(endpoints[i]@ != endpoints[a]@);
        }
    }
}

proof fn lemma_take_full_unique(s: Seq<AbstractEndPoint>)
    requires
        seq_is_unique(s.take(s.len())),
    ensures
        seq_is_unique(s),
{
    reveal(seq_is_unique);
    lemma_seq_take_len(s, s.len());
    assert forall|a: int, b: int|
        #![trigger s[a], s[b]]
        0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b]
        implies a == b
    by {
        lemma_seq_take_index(s, s.len(), a);
        lemma_seq_take_index(s, s.len(), b);
        assert(s.take(s.len())[a] == s[a]);
        assert(s.take(s.len())[b] == s[b]);
    }
}

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            0 <= i <= endpoints.len(),
            seq_is_unique(abstractify_end_points(*endpoints).take(i)),
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= j <= endpoints.len(),
                i < endpoints.len(),
                seq_is_unique(abstractify_end_points(*endpoints).take(i)),
                forall|k: int|
                    0 <= k < j && k != i
                        ==> endpoints[i]@ != endpoints[k]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                let s = abstractify_end_points(*endpoints);
                lemma_abstractify_index(endpoints, i as int);
                lemma_abstractify_index(endpoints, j as int);
                assert(s[i as int] == endpoints[i]@);
                assert(s[j as int] == endpoints[j]@);
                assert(s[i as int] == s[j as int]);
                assert(!seq_is_unique(s));
                return false;
            }
            j = j + 1;
        }
        assert forall|k: int|
            0 <= k < endpoints.len() && k != i
                ==> endpoints[i]@ != endpoints[k]@
        by {
            assert(0 <= k < j);
        }
        lemma_row_extends_unique(endpoints, i as int);
        i = i + 1;
    };
    let s = abstractify_end_points(*endpoints);
    lemma_take_full_unique(s);
    return true;
}

} // verus!