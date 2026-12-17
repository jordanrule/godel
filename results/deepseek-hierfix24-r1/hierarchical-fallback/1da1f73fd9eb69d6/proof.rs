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
            i <= endpoints.len(),
            forall|a: int, b: int|
                #![trigger endpoints@[a]@, endpoints@[b]@]
                0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                    ==> endpoints@[a]@ != endpoints@[b]@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                i < endpoints.len(),
                j <= endpoints.len(),
                forall|a: int, b: int|
                    #![trigger endpoints@[a]@, endpoints@[b]@]
                    0 <= a && a < i && 0 <= b && b < endpoints.len() && a != b
                        ==> endpoints@[a]@ != endpoints@[b]@,
                forall|k: int|
                    #![trigger endpoints@[i as int]@, endpoints@[k]@]
                    0 <= k && k < j && k != i
                        ==> endpoints@[i as int]@ != endpoints@[k]@,
                forall|k: int|
                    #![trigger endpoints@[k]@]
                    0 <= k && k < j && k != i
                        ==> endpoints@[i as int]@ != endpoints@[k]@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                assert(!seq_is_unique(abstractify_end_points(*endpoints))) by {
                    reveal(seq_is_unique);
                    assert(abstractify_end_points(*endpoints).len() == endpoints.len());
                    assert(abstractify_end_points(*endpoints)[i as int] == endpoints@[i as int]@);
                    assert(abstractify_end_points(*endpoints)[j as int] == endpoints@[j as int]@);
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == abstractify_end_points(*endpoints)[j as int]);
                    assert(0 <= (i as int) && (i as int) < abstractify_end_points(*endpoints).len());
                    assert(0 <= (j as int) && (j as int) < abstractify_end_points(*endpoints).len());
                    assert(i != j);
                }
                return false;
            }
            if i != j {
                assert(endpoints@[i as int]@ != endpoints@[j as int]@);
            }
            assert forall|k: int|
                #![trigger endpoints@[k]@]
                0 <= k && k < (j as int) + 1 && k != i
                    implies endpoints@[i as int]@ != endpoints@[k]@
            by {
                if k < j as int {
                    assert(endpoints@[i as int]@ != endpoints@[k]@);
                } else {
                    assert(k == j as int);
                    assert(i as int != j as int);
                    assert(endpoints@[i as int]@ != endpoints@[j as int]@);
                }
            }
            j = j + 1;
        }
        assert(j == endpoints.len());
        assert forall|k: int|
            #![trigger endpoints@[k]@]
            0 <= k && k < endpoints.len() && k != i
                implies endpoints@[i as int]@ != endpoints@[k]@
        by {
            assert(endpoints@[i as int]@ != endpoints@[k]@);
        }
        i = i + 1;
    };
    assert(seq_is_unique(abstractify_end_points(*endpoints))) by {
        reveal(seq_is_unique);
        assert(abstractify_end_points(*endpoints).len() == endpoints.len());
        assert forall|a: int, b: int|
            0 <= a && a < abstractify_end_points(*endpoints).len()
                && 0 <= b && b < abstractify_end_points(*endpoints).len()
                && abstractify_end_points(*endpoints)[a]
                    == abstractify_end_points(*endpoints)[b]
                implies a == b
        by {
            assert(abstractify_end_points(*endpoints)[a] == endpoints@[a]@);
            assert(abstractify_end_points(*endpoints)[b] == endpoints@[b]@);
            if a != b {
                assert(endpoints@[a]@ != endpoints@[b]@);
            }
        }
    }
    return true;

}

} // verus!
