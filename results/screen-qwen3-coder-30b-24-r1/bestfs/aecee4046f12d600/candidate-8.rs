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
            // We need to prove that for all executions, p(0) leads_to p(0)
            // This means: for all executions ex, eventually p(0) is satisfied in ex.suffix(i)
            // But since we're looking at p(0) leading to p(0), it's just saying that 
            // p(0) holds at some time in the future of any execution starting from time 0.
            // This is vacuously true because p(0) is already satisfied at time 0.
            // More precisely, p(0).leads_to(p(0)) is valid if and only if:
            // forall ex, exists i, p(0).satisfied_by(ex.suffix(i))
            // But p(0).satisfied_by(ex.suffix(i)) = p(0).satisfied_by(ex) when i = 0.
            // So we need to show that p(0).satisfied_by(ex) holds for all ex, which is not necessarily true.
            // Actually, let's re-examine the semantics.
            // leads_to means: for any execution, there exists a time in the future where the predicate holds.
            // So p(0).leads_to(p(0)) means:
            // forall ex, exists i, p(0).satisfied_by(ex.suffix(i))
            // Since suffix(0) is identity, this becomes:
            // forall ex, exists i, p(0).satisfied_by(ex) when i = 0.
            // That's just saying p(0).satisfied_by(ex) holds for all ex, which is equivalent to p(0) being valid.
            // But we don't know p(0) is valid. Let's look at the definition more carefully.
            // leads_to(p, q) = always(p implies eventually(q))
            // p(0).leads_to(p(0)) = always(p(0) implies eventually(p(0)))
            // The "eventually(p(0))" part is true if there exists an i such that p(0) holds in ex.suffix(i).
            // For i=0, this is p(0) holds in ex.suffix(0) = ex, so it's just p(0) holds in ex.
            // So it's always(p(0) implies p(0)), which is always(true), which is true.
            // Wait, no. That's wrong. Let me trace this again.
            // leads_to(p, q) = always(p implies eventually(q))
            // p(0).leads_to(p(0)) = always(p(0) implies eventually(p(0)))
            // Now, eventually(p(0)) means: exists i, p(0).satisfied_by(ex.suffix(i))
            // Which means: exists i, (p(0))(ex.suffix(i))
            // Since p(0) is a constant predicate over executions, we can consider it fixed.
            // For any execution ex, eventually(p(0)) means there exists i such that p(0) holds in ex.suffix(i).
            // Since suffix(i) = (ex)(j+i), eventually(p(0)) says that p(0) holds at some future time.
            // But if we take i=0, then p(0).satisfied_by(ex.suffix(0)) = p(0).satisfied_by(ex), so
            // eventually(p(0)) is true iff p(0) is satisfied in ex.
            // Thus, p(0).leads_to(p(0)) = always(p(0) implies p(0)) = always(true) = true.
            // Therefore, spec.entails(p(0).leads_to(p(0))) is just showing that p(0).leads_to(p(0)) is valid.
            // But that's not what we want to show. We want to show that spec entails p(0).leads_to(p(0)).
            // If spec is the empty specification, then this doesn't hold.
            // However, the goal is to prove spec.entails(p(n).leads_to(p(0))) for all n.
            // The base case is to prove spec.entails(p(0).leads_to(p(0))).
            // What does that mean?
            // It means that under the assumption spec, we have p(0).leads_to(p(0)).
            // In other words, spec implies p(0).leads_to(p(0)).
            // That's a conditional statement. It says: if spec is true, then p(0).leads_to(p(0)).
            // But we don't know spec is true, we just know our premise is valid.
            // Let's just prove this directly using the semantics.
            // What we want to show is:
            // valid(p(0).leads_to(p(0)))
            // Which is:
            // forall ex, p(0).leads_to(p(0)).satisfied_by(ex)
            // Which is:
            // forall ex, always(p(0) implies eventually(p(0))).satisfied_by(ex)
            // Which is:
            // forall ex, forall i, (p(0) implies eventually(p(0))).satisfied_by(ex.suffix(i))
            // Which is:
            // forall ex, forall i, p(0).satisfied_by(ex.suffix(i)) implies eventually(p(0)).satisfied_by(ex.suffix(i))
            // Which is:
            // forall ex, forall i, p(0).satisfied_by(ex.suffix(i)) implies exists j, p(0).satisfied_by(ex.suffix(i+j))
            // When i=0: p(0).satisfied_by(ex) implies exists j, p(0).satisfied_by(ex.suffix(j))
            // Which is p(0).satisfied_by(ex) implies exists j, (p(0))(ex)(j)
            // So the question is whether p(0).satisfied_by(ex) implies that p(0) is satisfied somewhere in the future.
            // That is, if p(0) holds now, then it holds at some later time.
            // This is not necessarily true.
            // But wait, we have p(0) in the context, so we are considering p(0) as a predicate on executions.
            // Actually, I think the problem might be that we're misunderstanding the structure.
            // Let's look at how leads_to is defined:
            // leads_to(p, q) = always(p implies eventually(q))
            // This means that for any execution ex, if p holds at some time in the future, then eventually q will also hold.
            // But in our case, we're computing leads_to(p(0), p(0)).
            // So it's always(p(0) implies eventually(p(0))).
            // And the semantics of always is that for all times i, the condition holds.
            // So we want to show that for all executions ex, for all times i, p(0) implies eventually(p(0)) holds in ex.suffix(i).
            // That is, for all ex, for all i, p(0).satisfied_by(ex.suffix(i)) implies exists j, p(0).satisfied_by(ex.suffix(i+j)).
            // This is actually true because:
            // If p(0).satisfied_by(ex.suffix(i)) = p(0).satisfied_by(ex) is true, then we just need to find a j such that p(0).satisfied_by(ex.suffix(i+j)) is true.
            // Take j=0, then we have p(0).satisfied_by(ex.suffix(i)) = p(0).satisfied_by(ex), which is true by assumption.
            // So yes, we can choose j=0.
            // So the assertion should indeed be valid.
            // But the error says the assertion failed. Maybe I'm missing something.
            // Let's instead directly prove that leads_to(p(0), p(0)) is valid (i.e., always true).
            // We'll do this with a helper.
            valid_leads_to_reflexive_helper(p(0));
            assert(valid(p(0).leads_to(p(0))));
            assert(spec.entails(p(0).leads_to(p(0))));
        } else {
            // Inductive step: use the given premise and the helper lemma
            leads_to_rank_step_one_usize_help(spec, p, n);
            assert(spec.entails(p(n).leads_to(p(0))));
        }
    }
}
}
