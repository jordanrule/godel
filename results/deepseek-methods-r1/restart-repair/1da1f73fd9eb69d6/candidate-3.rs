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
            forall|k: int, l: int|
                #![trigger endpoints@[k], endpoints@[l]]
                0 <= k && k < i as int
                && 0 <= l && l < endpoints@.len()
                && k != l
                ==> (endpoints@[k])@ != (endpoints@[l])@,
        decreases endpoints.len() - i,
    {
        let mut j: usize = 0;
        while j < endpoints.len()
            invariant
                j <= endpoints.len(),
                forall|k: int, l: int|
                    #![trigger endpoints@[k], endpoints@[l]]
                    0 <= k && k < i as int
                    && 0 <= l && l < endpoints@.len()
                    && k != l
                    ==> (endpoints@[k])@ != (endpoints@[l])@,
                forall|l: int|
                    #![trigger endpoints@[i as int], endpoints@[l]]
                    0 <= l && l < j as int && l != i as int
                    ==> (endpoints@[i as int])@ != (endpoints@[l])@,
            decreases endpoints.len() - j,
        {
            if i != j && do_end_points_match(&endpoints[i], &endpoints[j]) {
                proof {
                    reveal(seq_is_unique);
                    assert(i as int < endpoints@.len());
                    assert(j as int < endpoints@.len());
                    assert(abstractify_end_points(*endpoints).len() == endpoints@.len());
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == (endpoints@[i as int])@);
                    assert(abstractify_end_points(*endpoints)[j as int]
                        == (endpoints@[j as int])@);
                    assert(abstractify_end_points(*endpoints)[i as int]
                        == abstractify_end_points(*endpoints)[j as int]);
                    assert(0 <= i as int
                        && i as int < abstractify_end_points(*endpoints).len());
                    assert(0 <= j as int
                        && j as int < abstractify_end_points(*endpoints).len());
                    assert(i as int != j as int);
                    assert(!seq_is_unique(abstractify_end_points(*endpoints)));
                }
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    };
    proof {
        reveal(seq_is_unique);
        assert(i == endpoints.len());
        assert(abstractify_end_points(*endpoints).len() == endpoints@.len());
        assert forall|k: int, l: int|
            #![trigger abstractify_end_points(*endpoints)[k],
                abstractify_end_points(*endpoints)[l]]
            0 <= k && k < abstractify_end_points(*endpoints).len()
            && 0 <= l && l < abstractify_end_points(*endpoints).len()
            && abstractify_end_points(*endpoints)[k]
                == abstractify_end_points(*endpoints)[l]
            ==> k == l
        by {
            if 0 <= k && k < abstractify_end_points(*endpoints).len()
                && 0 <= l && l < abstractify_end_points(*endpoints).len()
                && abstractify_end_points(*endpoints)[k]
                    == abstractify_end_points(*endpoints)[l]
            {
                assert(abstractify_end_points(*endpoints)[k]
                    == (endpoints@[k])@);
                assert(abstractify_end_points(*endpoints)[l]
                    == (endpoints@[l])@);
                if k != l {
                    assert((endpoints@[k])@ != (endpoints@[l])@);
                }
            }
        }
        assert(seq_is_unique(abstractify_end_points(*endpoints)));
    }
    return true;
}

} // verus!
