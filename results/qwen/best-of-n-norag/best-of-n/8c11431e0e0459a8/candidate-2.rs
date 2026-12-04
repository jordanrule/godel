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
    // Proof by contradiction
    // Assume spec.entails(tla_exists(a_to_p).leads_to(q)) is false
    // This means there exists some execution where tla_exists(a_to_p).leads_to(q) is false
    // That is, there exists an execution where tla_exists(a_to_p) is satisfied but q is not eventually satisfied
    // But since each a_to_p(a) leads to q under spec, and tla_exists(a_to_p) means at least one such a_to_p(a) holds,
    // we get a contradiction.

    // Assume for contradiction that spec.entails(tla_exists(a_to_p).leads_to(q)) is false
    // This means there exists an execution `ex` such that (tla_exists(a_to_p).leads_to(q)).satisfied_by(ex) is false
    // Which means: forall |i: nat| (tla_exists(a_to_p).satisfied_by(ex.suffix(i)) ==> q.satisfied_by(ex.suffix(i)) is false
    // So there exists i such that tla_exists(a_to_p).satisfied_by(ex.suffix(i)) is true but q.satisfied_by(ex.suffix(i)) is false

    // But tla_exists(a_to_p).satisfied_by(ex.suffix(i)) means there exists a such that a_to_p(a).satisfied_by(ex.suffix(i))
    // So by assumption, spec.entails(a_to_p(a).leads_to(q)) means a_to_p(a).leads_to(q) is valid under spec
    // So in any execution, if a_to_p(a) is satisfied, then q is eventually satisfied
    // But we have a suffix where a_to_p(a) is satisfied but q is not eventually satisfied - contradiction

    // So the assumption must be false, and therefore spec.entails(tla_exists(a_to_p).leads_to(q)) must be true

    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies (tla_exists(a_to_p).leads_to(q)).satisfied_by(ex) by {
        // We want to show that for any execution `ex` satisfying `spec`, we have that `(tla_exists(a_to_p).leads_to(q))` is satisfied by `ex`
        // i.e., for any i, if tla_exists(a_to_p) is satisfied by ex.suffix(i), then q is satisfied by ex.suffix(i)
        assert forall |i: nat| #[trigger] tla_exists(a_to_p).satisfied_by(ex.suffix(i)) implies q.satisfied_by(ex.suffix(i)) by {
            // Let's assume tla_exists(a_to_p).satisfied_by(ex.suffix(i)) is true
            // Then by definition of tla_exists, there exists a such that a_to_p(a).satisfied_by(ex.suffix(i))
            let a = choose |a: A| a_to_p(a).satisfied_by(ex.suffix(i));
            // By our assumption, spec.entails(a_to_p(a).leads_to(q))
            // So for any execution satisfying spec, if a_to_p(a) holds, then q is eventually satisfied
            // In particular, since ex.suffix(i) satisfies spec (because ex satisfies spec and suffix preserves the property),
            // and a_to_p(a) is satisfied by ex.suffix(i), then q is eventually satisfied by ex.suffix(i)
            // So q.satisfied_by(ex.suffix(i)) must be true
            implies_apply(ex.suffix(i), a_to_p(a), q);
        }
    }
}


}
