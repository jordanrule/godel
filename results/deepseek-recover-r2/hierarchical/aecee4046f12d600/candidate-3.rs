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

pub proof fn godel_subgoal_0<T>(
    spec: TempPred<T>,
    p: spec_fn(usize) -> TempPred<T>,
    n: usize,
)
    requires
        forall |m: usize| #![trigger p(m)] (m > 0 ==> spec.entails(p(m).leads_to(p((m - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
{
    leads_to_rank_step_one_usize_help(spec, p, n);
}

pub proof fn godel_subgoal_1<T>(
    spec: TempPred<T>,
    p: spec_fn(usize) -> TempPred<T>,
)
    requires
        forall |m: usize| #![trigger p(m)] (m > 0 ==> spec.entails(p(m).leads_to(p((m - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    assert forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        godel_subgoal_0(spec, p, n);
    };
}

proof fn lemma_leads_to_rank_step_one_usize_at<T>(
    spec: TempPred<T>,
    p: spec_fn(usize) -> TempPred<T>,
    n: usize,
)
    requires
        forall |m: usize| #![trigger p(m)] (m > 0 ==> spec.entails(p(m).leads_to(p((m - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
{
    leads_to_rank_step_one_usize_help(spec, p, n);
}

proof fn lemma_leads_to_rank_step_one_usize_all<T>(
    spec: TempPred<T>,
    p: spec_fn(usize) -> TempPred<T>,
)
    requires
        forall |m: usize| #![trigger p(m)] (m > 0 ==> spec.entails(p(m).leads_to(p((m - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    assert forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        lemma_leads_to_rank_step_one_usize_at(spec, p, n);
    };
}

pub proof fn leads_to_rank_step_one_usize<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    lemma_leads_to_rank_step_one_usize_all(spec, p);
}
}
