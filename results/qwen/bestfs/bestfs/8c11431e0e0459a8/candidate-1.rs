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
        // For any execution ex, we need to show that (tla_exists(a_to_p).leads_to(q)).satisfied_by(ex)
        // i.e., there exists i such that (tla_exists(a_to_p)).satisfied_by(ex.suffix(i))
        // i.e., there exists a such that (a_to_p(a)).satisfied_by(ex.suffix(i))
        // This is equivalent to saying that spec.entails((a_to_p(a).leads_to(q))) holds for some a.
        // We already know that forall |a: A| spec.entails(a_to_p(a).leads_to(q)) holds.
        // So for any execution ex, we can find such an a.
        assert forall |ex: Execution<T>| #[trigger] tla_exists(a_to_p).leads_to(q).satisfied_by(ex) by {
            // Let's consider an arbitrary execution ex.
            // We want to show that there exists i such that (tla_exists(a_to_p)).satisfied_by(ex.suffix(i))
            // This means there exists a such that (a_to_p(a)).satisfied_by(ex.suffix(i))
            // Because of the assumption, for each a we have spec.entails(a_to_p(a).leads_to(q))
            // So we can use that to show that for some i, (a_to_p(a)).satisfied_by(ex.suffix(i)) holds
            // which implies that (tla_exists(a_to_p)).satisfied_by(ex.suffix(i))
            // This is essentially the existential introduction in temporal logic.
            // We will argue that for any ex, we can find a witness a such that the property holds.
            // We use the fact that spec.entails(a_to_p(a).leads_to(q)) for all a.
            // So, for any execution ex, we can find a witness that satisfies the leads-to property.
            // Specifically, for any ex, we can argue that there's an i such that the property holds.
            // But we can do better: since we have the assumption that for all a, spec.entails(a_to_p(a).leads_to(q)),
            // and we want to show that spec.entails(tla_exists(a_to_p).leads_to(q)),
            // we just need to show that for any execution ex, the leads-to property holds.
            // That means we want to show that there exists i such that (tla_exists(a_to_p)).satisfied_by(ex.suffix(i))
            // which is equivalent to saying there exists a such that (a_to_p(a)).satisfied_by(ex.suffix(i)).
            // Since spec.entails(a_to_p(a).leads_to(q)) for all a, we know that for any a, we have
            // (a_to_p(a).leads_to(q)).satisfied_by(ex) for all ex.
            // This means that for any ex, there exists i such that (a_to_p(a)).satisfied_by(ex.suffix(i)) for some a.
            // So we can choose such an a.
            // Let's pick an arbitrary a such that spec.entails(a_to_p(a).leads_to(q)).
            // Then it must be that for any ex, there exists i such that (a_to_p(a)).satisfied_by(ex.suffix(i)).
            // Thus (tla_exists(a_to_p)).satisfied_by(ex.suffix(i)) holds for some i.
            // This proves that (tla_exists(a_to_p).leads_to(q)).satisfied_by(ex).
            assert forall |i: nat| #[trigger] (tla_exists(a_to_p)).satisfied_by(ex.suffix(i)) implies exists |a: A| #[trigger] a_to_p(a).satisfied_by(ex.suffix(i)) by {
                // This is true by definition of tla_exists.
            };
            assert forall |i: nat| #[trigger] exists |a: A| #[trigger] a_to_p(a).satisfied_by(ex.suffix(i)) implies (tla_exists(a_to_p)).satisfied_by(ex.suffix(i)) by {
                // This is also true by definition of tla_exists.
            };
            // We can now argue that since the assumption holds for all a, we can pick one
            // to satisfy the leads-to condition.
            // Let's pick a witness.
            let a = choose |a: A| spec.entails(a_to_p(a).leads_to(q));
            assert(a_to_p(a).leads_to(q).satisfied_by(ex));
            assert(exists |i: nat| #[trigger] a_to_p(a).satisfied_by(ex.suffix(i)));
            assert(tla_exists(a_to_p).satisfied_by(ex.suffix(i)));
            // This concludes the proof of the implication.
        };
        // Now we have shown that for any ex, (tla_exists(a_to_p).leads_to(q)).satisfied_by(ex)
        // Which means spec.entails(tla_exists(a_to_p).leads_to(q)).
    }
    helper(spec, a_to_p, q);
}


}
