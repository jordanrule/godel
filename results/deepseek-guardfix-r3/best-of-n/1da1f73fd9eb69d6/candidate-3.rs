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

pub fn test_unique(endpoints: &Vec<EndPoint>) -> (unique: bool)
    ensures
        unique == seq_is_unique(abstractify_end_points(*endpoints)),
{
    let mut i: usize = 0;
    while i < endpoints.len()
        invariant
            0 <= i <= endpoints.len(),
            seq_is_unique(abstractify_end_points(*endpoints).take(i as int)),
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                0 <= j <= endpoints.len(),
                seq_is_unique(abstractify_end_points(*endpoints).take(i as int)),
                forall|k: int|
                    #![trigger abstractify_end_points(*endpoints)[k]]
                    0 <= k && k < j && k < i ==>
                        abstractify_end_points(*endpoints)[k]
                            != abstractify_end_points(*endpoints)[i as int],
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                reveal(seq_is_unique);
                let s = abstractify_end_points(*endpoints);
                assert(s[i as int] == s[j as int]);
                assert(0 <= i as int && i as int < s.len());
                assert(0 <= j as int && j as int < s.len());
                assert(i as int != j as int);
                assert(!seq_is_unique(s));
                return false;
            }
            j = j + 1;
        }
        reveal(seq_is_unique);
        let s = abstractify_end_points(*endpoints);
        assert forall|a: int, b: int|
            #![trigger s.take(i as int + 1)[a], s.take(i as int + 1)[b]]
            0 <= a && a < s.take(i as int + 1).len()
                && 0 <= b && b < s.take(i as int + 1).len()
                && s.take(i as int + 1)[a] == s.take(i as int + 1)[b]
            implies a == b by {
            if a < i as int && b < i as int {
                assert(s.take(i as int + 1)[a] == s.take(i as int)[a]);
                assert(s.take(i as int + 1)[b] == s.take(i as int)[b]);
                assert(seq_is_unique(s.take(i as int)));
            } else if a == i as int && b == i as int {
            } else if a == i as int {
                assert(s.take(i as int + 1)[a] == s[i as int]);
                assert(s.take(i as int + 1)[b] == s[b]);
                assert(b < i as int);
                assert(s[b] != s[i as int]);
            } else if b == i as int {
                assert(s.take(i as int + 1)[b] == s[i as int]);
                assert(s.take(i as int + 1)[a] == s[a]);
                assert(a < i as int);
                assert(s[a] != s[i as int]);
            } else {
                assert(false);
            }
        };
        assert(s.take(i as int + 1) =~= s.take(i as int + 1));
        assert(seq_is_unique(s.take(i as int + 1)));
        i = i + 1;
    };
    reveal(seq_is_unique);
    let s = abstractify_end_points(*endpoints);
    assert(s.take(endpoints.len() as int) =~= s);
    assert(seq_is_unique(s.take(endpoints.len() as int)));
    assert(seq_is_unique(s));
    return true;
}

} // verus!
