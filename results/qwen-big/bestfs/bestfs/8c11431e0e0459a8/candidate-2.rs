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

pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn tla_exists<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}


// File: rules.rs
	#[verifier::external_body]
proof fn implies_apply<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
	{
		unimplemented!()
	}

	#[verifier::external_body]
proof fn tla_forall_leads_to_equality1<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).leads_to(q)) == tla_exists(a_to_p).leads_to(q),
	{
		unimplemented!()
	}

	#[verifier::external_body]
pub proof fn spec_entails_tla_forall<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| spec.entails(#[trigger] a_to_p(a)),
    ensures spec.entails(tla_forall(a_to_p)),
	{
		unimplemented!()
	}

pub proof fn leads_to_exists_intro<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    requires forall |a: A| #[trigger] spec.entails(a_to_p(a).leads_to(q)),
    ensures spec.entails(tla_exists(a_to_p).leads_to(q)),
{
    proof fn helper<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
        requires forall |a: A| #[trigger] spec.entails(a_to_p(a).leads_to(q)),
        ensures spec.entails(tla_exists(a_to_p).leads_to(q)),
    {
        // Let ex be an arbitrary execution
        assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies tla_exists(a_to_p).leads_to(q).satisfied_by(ex) by {
            // Assume spec.satisfied_by(ex)
            assume(spec.satisfied_by(ex));
            // We want to show tla_exists(a_to_p).leads_to(q).satisfied_by(ex)
            // which means: forall i, exists j, (tla_exists(a_to_p).satisfied_by(ex.suffix(i))) ==> (q.satisfied_by(ex.suffix(i+j)))
            // In other words, for any suffix, if the exists condition holds, then q eventually holds.
            assert forall |i: nat| #[trigger] exists |j: nat| q.satisfied_by(ex.suffix(i + j)) by {
                // Since spec.entails(a_to_p(a).leads_to(q)) for all a, we know that for any a, spec.entails(a_to_p(a).leads_to(q))
                // i.e., for any execution ex, if spec.satisfied_by(ex), then a_to_p(a).leads_to(q).satisfied_by(ex)
                // That means, for any a, if a_to_p(a).satisfied_by(ex), then exists j, q.satisfied_by(ex.suffix(j))
                // But we don't know which a to choose yet. We'll use the fact that tla_exists(a_to_p) is true for ex.
                // So there exists some a such that a_to_p(a).satisfied_by(ex)
                let a = choose|a: A| a_to_p(a).satisfied_by(ex);
                // By assumption, spec.entails(a_to_p(a).leads_to(q)), so spec.satisfied_by(ex) implies a_to_p(a).leads_to(q).satisfied_by(ex)
                // Since spec.satisfied_by(ex) and a_to_p(a).satisfied_by(ex), we get that exists j, q.satisfied_by(ex.suffix(j))
                let j = choose|j: nat| q.satisfied_by(ex.suffix(j));
                assert(q.satisfied_by(ex.suffix(j)));
            }
        }
        // So for any ex such that spec.satisfied_by(ex), we have tla_exists(a_to_p).leads_to(q).satisfied_by(ex)
        // Which means spec.entails(tla_exists(a_to_p).leads_to(q))
    }

    // Apply the helper
    helper(spec, a_to_p, q);
}


}
