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

proof fn suffix_add<T>(ex: Execution<T>, i: nat, j: nat, t: TempPred<T>)
    ensures
        t.satisfied_by(ex.suffix(i).suffix(j)) <==> t.satisfied_by(ex.suffix(i + j)),
{
    assert(ex.suffix(i).suffix(j) =~= ex.suffix(i + j)) by {
        assert forall |m: nat|
            (ex.suffix(i).suffix(j).nat_to_state)(m) == (ex.suffix(i + j).nat_to_state)(m) by {};
    }
}

proof fn leads_to_trans<T>(spec: TempPred<T>, a: TempPred<T>, b: TempPred<T>, c: TempPred<T>)
    requires
        spec.entails(a.leads_to(b)),
        spec.entails(b.leads_to(c)),
    ensures
        spec.entails(a.leads_to(c)),
{
    assert forall |ex: Execution<T>| (a.leads_to(c)).satisfied_by(ex) by {
        assert forall |i: nat| a.satisfied_by(ex.suffix(i))
            implies exists |j: nat| #[trigger] c.satisfied_by(ex.suffix(i).suffix(j)) by {
            if a.satisfied_by(ex.suffix(i)) {
                assert((a.leads_to(b)).satisfied_by(ex));
                let j = choose |j: nat| b.satisfied_by(ex.suffix(i).suffix(j));
                assert(b.satisfied_by(ex.suffix(i).suffix(j)));
                suffix_add(ex, i, j, b);
                assert(b.satisfied_by(ex.suffix(i + j)));
                assert((b.leads_to(c)).satisfied_by(ex));
                let k = choose |k: nat| c.satisfied_by(ex.suffix(i + j).suffix(k));
                suffix_add(ex, i + j, k, c);
                assert(c.satisfied_by(ex.suffix(i + j + k)));
                suffix_add(ex, i, j + k, c);
                assert(c.satisfied_by(ex.suffix(i).suffix(j + k)));
            }
        };
    };
}

proof fn leads_to_rank_step_one_usize_help<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>, n: usize)
    requires
        forall |m: usize| #![trigger p(m)] (m > 0 ==> spec.entails(p(m).leads_to(p((m - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
    decreases n,
{
    if n == 0 {
        assert(p(0).leads_to(p(0)) implies p(0).leads_to(p(0)));
    } else {
        leads_to_rank_step_one_usize_help(spec, p, (n - 1) as usize);
        assert(spec.entails(p(n).leads_to(p((n - 1) as usize))));
        leads_to_trans(spec, p(n), p((n - 1) as usize), p(0));
    }
}

pub proof fn leads_to_rank_step_one_usize<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    assert forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        leads_to_rank_step_one_usize_help(spec, p, n);
    };
}
}
