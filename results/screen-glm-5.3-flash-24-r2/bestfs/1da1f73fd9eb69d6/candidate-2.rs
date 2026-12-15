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

proof fn lemma_index(endpoints: &Vec<EndPoint>, k: int)
    requires
        0 <= k < endpoints@.len(),
    ensures
        abstractify_end_points(*endpoints)[k] == endpoints[k]@,
{
    assert(abstractify_end_points(*endpoints) =~= endpoints@.map(|i, ep: EndPoint| ep@));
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
                0 <= a < endpoints@.len() && 0 <= b < endpoints@.len() && a < i && a != b
                    ==> endpoints[a]@ != endpoints[b]@,
        decreases endpoints.len() - i
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                i <= endpoints.len(),
                forall|a: int, b: int|
                    0 <= a < endpoints@.len() && 0 <= b < endpoints@.len() && a < i && a != b
                        ==> endpoints[a]@ != endpoints[b]@,
                forall|a: int, b: int|
                    0 <= a < endpoints@.len() && 0 <= b < endpoints@.len() && a == i && b < j
                        ==> endpoints[a]@ != endpoints[b]@,
            decreases endpoints.len() - j
        {
            assert(0 <= i as int < endpoints@.len()) by {
                lemma_index(endpoints, i as int);
            }
            assert(0 <= j as int < endpoints@.len()) by {
                lemma_index(endpoints, j as int);
            }
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                let s = abstractify_end_points(*endpoints);
                reveal(seq_is_unique);
                assert(s[i as int] == endpoints[i]@);
                assert(s[j as int] == endpoints[j]@);
                assert(s[i as int] == s[j as int]);
                assert(i as int != j as int);
                assert(0 <= i as int < s.len() && 0 <= j as int < s.len());
                assert(!forall|a: int, b: int|
                    #![trigger s[a], s[b]]
                    0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] ==> a == b);
                assert(!seq_is_unique(s));
                return false;
            }
            assert(forall|a: int, b: int|
                0 <= a < endpoints@.len() && 0 <= b < endpoints@.len() && a == i && b == j as int
                    ==> endpoints[a]@ != endpoints[b]@) by {
                if endpoints[i]@ == endpoints[j]@ {
                    assert(i as int != j as int);
                    assert(do_end_points_match(&endpoints[i], &endpoints[j]) == false);
                    assert(false);
                }
            }
            j = j + 1;
        }
        assert(forall|a: int, b: int|
            0 <= a < endpoints@.len() && 0 <= b < endpoints@.len() && a == i && a != b
                ==> endpoints[a]@ != endpoints[b]@);
        i = i + 1;
    }
    let s = abstractify_end_points(*endpoints);
    assert(forall|k: int| 0 <= k < endpoints@.len() ==> s[k] == endpoints[k]@) by {
        assert forall|k: int| 0 <= k < endpoints@.len() implies s[k] == endpoints[k]@ by {
            lemma_index(endpoints, k);
        }
    }
    reveal(seq_is_unique);
    assert forall|a: int, b: int|
        #![trigger s[a], s[b]]
        0 <= a && a < s.len() && 0 <= b && b < s.len() && s[a] == s[b] implies a == b by {
        if a != b {
            assert(endpoints[a]@ != endpoints[b]@);
            assert(s[a] != s[b]);
        }
    }
    assert(seq_is_unique(s));
    return true;
}

} // verus!