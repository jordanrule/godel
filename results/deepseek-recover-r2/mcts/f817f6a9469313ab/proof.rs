use vstd::prelude::*;

fn main() {}
pub type ReqId = nat;

verus!{

// File: exec/utils.rs
pub open spec fn rids_match(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
) -> bool
    decreases bools_end - bools_start,
    when 0 <= bools_start <= bools_end <= bools.len() && 0 <= rids_start <= rids_end <= rids.len()
{
    if bools_end == bools_start {
        rids_end == rids_start
    } else {
        if bools[bools_end - 1].is_Some() {
            &&& rids_end > rids_start
            &&& rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            &&& rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        } else {
            rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end)
        }
    }
}

proof fn lemma_seq_push_index<A>(s: Seq<A>, x: A, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s.push(x).len() == s.len() + 1,
        s.push(x)[i] == s[i],
{
    assert(s.push(x).len() == s.len() + 1);
    assert(s.push(x)[i] == s[i]);
}

proof fn rids_match_add_rid_aux(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
    decreases bools_end - bools_start,
{
    let nb = bools.push(Option::Some(rid));
    let nr = rids.push(rid);
    assert(nb.len() == bools.len() + 1);
    assert(nr.len() == rids.len() + 1);

    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(nb, nr, bools_start, bools_end, rids_start, rids_end));
    } else {
        assert(bools_end > bools_start);
        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            lemma_seq_push_index(bools, Option::Some(rid), (bools_end - 1) as int);
            lemma_seq_push_index(rids, rid, (rids_end - 1) as int);
            assert(nb[bools_end - 1] == bools[bools_end - 1]);
            assert(nr[rids_end - 1] == rids[rids_end - 1]);

            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );

            assert(nb[bools_end - 1].is_Some());
            assert(nr[rids_end - 1] == nb[bools_end - 1].get_Some_0());
            assert(rids_match(nb, nr, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(!bools[bools_end - 1].is_Some());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));

            lemma_seq_push_index(bools, Option::Some(rid), (bools_end - 1) as int);
            assert(nb[bools_end - 1] == bools[bools_end - 1]);

            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );

            assert(!nb[bools_end - 1].is_Some());
            assert(rids_match(nb, nr, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    rids_match_add_rid_aux(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        rid,
    );
}


}
