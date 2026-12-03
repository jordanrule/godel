use vstd::prelude::*;
use vstd::set::Set;
use vstd::cmp::max_by_with_key;

fn main() {
    let s: Set<nat> = std::iter::from_fn(| mut x | x).take(5).collect();
    
    verus!{
        proof fn max_of_set(s: Set<nat>) -> (r: nat)
            requires
                s.finite(),
            ensures
                forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
        {
            let pred = |s: Set<nat>, a: nat| s.finite() && s.remove(a).finite() && max_of_set(s).as_ref().unwrap_or(0) >= a;
            lemma_finite_set_induct(s, |s, a| {
                if s.is_empty() {
                    return Some(a);
                }
                let x = s.into_iter().next().unwrap();
                let s' = s.remove(x);
                let r' = max_of_set(s');
                if x > r' {
                    return Some(x);
                }
                return r';
            })
        }
    };
}