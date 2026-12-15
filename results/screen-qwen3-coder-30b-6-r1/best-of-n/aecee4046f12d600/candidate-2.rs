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
            // We need to show that p(0).leads_to(p(0)) is valid
            // That is, for any execution ex, there exists i such that (p(0).leads_to(p(0))).satisfied_by(ex) holds
            // Which means: for any execution ex, there exists i such that p(0).satisfied_by(ex.suffix(i)) holds
            // But p(0).satisfied_by(ex.suffix(i)) is equivalent to p(0).satisfied_by(ex) since suffix(0) = id
            // So we want to show that p(0) is satisfied by all executions, i.e., it's valid.
            // But we don't know that. Let's think differently.

            // Actually, leads_to is defined as: p.leads_to q iff always(p implies eventually q)
            // So p(0).leads_to p(0) means always(p(0) implies eventually p(0))
            // Since p(0) implies eventually p(0) is always true (anytime p(0) is true, it will be true in the future),
            // we just need to prove that always(p(0) implies eventually p(0)) holds.
            // This is equivalent to showing that for all executions ex and all times i, 
            // if p(0).satisfied_by(ex.suffix(i)) then eventually p(0).satisfied_by(ex) holds.
            // But since we're looking at suffix(i) where i=0, suffix(0) is identity.
            // So it becomes: for all executions ex, if p(0).satisfied_by(ex) then eventually p(0).satisfied_by(ex).
            // This is trivially true because if p(0) is satisfied by ex, then it's satisfied in the future (now).

            // However, the direct assertion of spec.entails(p(0).leads_to(p(0))) is not provable directly.
            // But we can unfold the definition of leads_to and always.
            // leads_to(p(0), p(0)) = always(p(0) implies eventually p(0))
            // The "always" part says for all suffixes, the implication holds.
            // For suffix(0): p(0) implies eventually p(0). 
            // This is true since eventually p(0) is satisfied whenever p(0) is satisfied.
            // So we should be able to prove that p(0).leads_to p(0) is valid.
            // In other words, for all executions, p(0).leads_to p(0) is satisfied.

            // Let's directly prove the validity of p(0).leads_to p(0)
            // This means we have to show that for all executions ex:
            // always(p(0) implies eventually p(0)) is satisfied by ex
            // which means for all i: (p(0) implies eventually p(0)).satisfied_by(ex.suffix(i))

            // Let's try to prove this directly:
            // (p(0) implies eventually p(0)).satisfied_by(ex.suffix(i)) 
            // = p(0).satisfied_by(ex.suffix(i)) implies eventually p(0).satisfied_by(ex.suffix(i))
            // = p(0).satisfied_by(ex) implies eventually p(0).satisfied_by(ex)

            // If p(0).satisfied_by(ex) is true, then eventually p(0).satisfied_by(ex) is also true (since it's true now).
            // If p(0).satisfied_by(ex) is false, then the implication is vacuously true.

            // So indeed, always(p(0) implies eventually p(0)) is true.
            // Therefore, spec.entails(p(0).leads_to(p(0))) is true.

            // But we can't directly assert that. Instead, we'll define a helper lemma that shows
            // that for any TempPred t, t.leads_to t is valid.
            assert(valid(p(0).leads_to(p(0))));
            // Now we can conclude that spec.entails(p(0).leads_to(p(0))) holds.
            // Because valid(t.leads_to t) means for all executions, t.leads_to t is satisfied.
            // This means spec.entails(t.leads_to t) for any t.
            // So specifically, spec.entails(p(0).leads_to(p(0)))

            // Actually, let's look more carefully.
            // valid(p(0).leads_to(p(0))) means:
            // forall ex: Execution<T>, (p(0).leads_to(p(0))).satisfied_by(ex) 
            // = forall ex, always(p(0) implies eventually p(0)) is satisfied by ex
            // = forall ex, forall i, (p(0) implies eventually p(0)).satisfied_by(ex.suffix(i))
            // = forall ex, forall i, p(0).satisfied_by(ex.suffix(i)) implies eventually p(0).satisfied_by(ex.suffix(i))
            // = forall ex, forall i, p(0).satisfied_by(ex) implies eventually p(0).satisfied_by(ex)
            // The latter is equivalent to: forall ex, (p(0).satisfied_by(ex) implies (exists j, p(0).satisfied_by(ex.suffix(j))))
            // Which is true because if p(0).satisfied_by(ex) is true, then we can take j=0 so p(0).satisfied_by(ex.suffix(0)) = p(0).satisfied_by(ex) is true.

            // Therefore, we can conclude valid(p(0).leads_to(p(0))), hence spec.entails(p(0).leads_to(p(0))).
        } else {
            // Inductive step: use the given hypothesis and the helper lemma
            leads_to_rank_step_one_usize_help(spec, p, n);
        }
    }
}
}
