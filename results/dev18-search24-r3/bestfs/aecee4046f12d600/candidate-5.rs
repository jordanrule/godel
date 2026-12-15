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
            // We need to show that spec.entails(p(0).leads_to(p(0)))
            // This means forall ex, spec.satisfied_by(ex) ==> (p(0).leads_to(p(0))).satisfied_by(ex)
            // Which is equivalent to forall ex, spec.satisfied_by(ex) ==> forall i, p(0).satisfied_by(ex.suffix(i)) || exists j, p(0).satisfied_by(ex.suffix(j))
            // Since p(0) is identical to p(0), we have p(0).satisfied_by(ex.suffix(i)) iff p(0).satisfied_by(ex.suffix(i))
            // So we just need to show that for any execution ex, p(0).satisfied_by(ex.suffix(i)) holds for all i >= 0.
            // But that's the definition of "always" applied to p(0), which is what p(0).leads_to(p(0)) is.
            // Let's unfold the definitions.
            reveal(TempPred::<T>::leads_to);
            reveal(always);
            reveal(eventually);
            reveal(valid);
            reveal(TempPred::<T>::implies);
            reveal(TempPred::<T>::satisfied_by);
            
            // The goal is to show that for all executions ex:
            // spec.satisfied_by(ex) implies (p(0).leads_to(p(0))).satisfied_by(ex)
            // Which is equivalent to:
            // spec.satisfied_by(ex) implies forall i, p(0).satisfied_by(ex.suffix(i)) || exists j, p(0).satisfied_by(ex.suffix(j))
            // But since p(0) leads_to p(0), this becomes:
            // spec.satisfied_by(ex) implies (forall i, p(0).satisfied_by(ex.suffix(i)))
            // Since p(0).satisfied_by(ex.suffix(i)) is just p(0).satisfied_by(ex.suffix(i)), and they're equal, 
            // we can simplify to:
            // spec.satisfied_by(ex) implies (forall i, p(0).satisfied_by(ex.suffix(i)))
            // Which is true if p(0).satisfied_by(ex.suffix(i)) holds for all i, which is the definition of "always"
            // Therefore, we can directly use that p(0).leads_to(p(0)) is valid.
            // But we can also directly see that p(0).leads_to(p(0)) is equivalent to always(p(0) => always(p(0))) = always(p(0)).
            // And since p(0).satisfied_by(ex.suffix(i)) is true for all i (by definition of always), 
            // the statement is valid.
            // Let's make it more precise:
            assert(valid(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the precondition
            assert(n > 0);
            assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
            leads_to_rank_step_one_usize_help(spec, p, n);
        }
    }
}
}
