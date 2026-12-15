use vstd::prelude::*;

fn main() {}

verus!{

// File: defs.rs
pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {

    pub open spec fn suffix(self, pos: nat) -> Self {
        Execution {
            nat_to_state: |i: nat| (self.nat_to_state)(i + pos),
        }
    }

}


#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(Execution<T>) -> bool,
}

impl<T> TempPred<T> {

    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            pred: pred,
        }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution)
    }

    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }

}


pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn leads_to_rank_step_one_usize_help<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>, n: usize)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
	{
		unimplemented!()
	}

pub proof fn leads_to_rank_step_one_usize<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    assert forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        if n == 0 {
            // Base case: p(0) leads_to p(0) is trivially true
            // Unfold leads_to: p(0).leads_to(p(0)) = always(p(0).implies(eventually(p(0))))
            // Since p(0) implies p(0) is always true, we have validity.
            let temp_pred = p(0);
            let implies_temp = temp_pred.implies(temp_pred);
            let eventually_temp = eventually(temp_pred);
            let always_temp = always(implies_temp);
            
            // Show that always(p(0).implies(eventually(p(0)))) holds
            assert(forall |ex: Execution<T>| always_temp.satisfied_by(ex)) by {
                assert forall |ex: Execution<T>| #[trigger] always_temp.satisfied_by(ex) by {
                    // For any execution ex, we check if always(p(0).implies(eventually(p(0)))) holds
                    // This means for all suffixes of ex, the implication holds
                    assert forall |i: nat| #[trigger] implies_temp.satisfied_by(ex.suffix(i)) by {
                        // Check that p(0).implies(eventually(p(0))) holds for suffix starting at i
                        let suffix_ex = ex.suffix(i);
                        let suff_p0 = temp_pred.satisfied_by(suffix_ex);
                        let suff_eventually_p0 = eventually_temp.satisfied_by(suffix_ex);
                        
                        // suff_eventually_p0 is true because there exists j >= 0 such that p(0) holds at position i+j
                        // In particular, at position i (j=0), p(0) holds since we're looking at the same execution
                        assert(suff_eventually_p0);
                        
                        // Since suff_eventually_p0 is true, suff_p0 ==> suff_eventually_p0 is true
                        assert(suff_p0 ==> suff_eventually_p0);
                    }
                }
            }
            assert(valid(always_temp));
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the hypothesis and the helper lemma
            leads_to_rank_step_one_usize_help(spec, p, n);
        }
    }
}
}
