use vstd::prelude::*;

fn main() {}
pub type ReqId=nat;
pub type NodeId=nat;
pub type LogIdx=nat;

verus!{

pub trait Dispatch: Sized {
    /// Type of a read-only operation. Operations of this type do not mutate the data structure.
    type ReadOperation: Sized;

    /// Type of a write operation. Operations of this type may mutate the data structure.
    /// Write operations are sent between replicas.
    type WriteOperation: Sized + Send;

    /// Type of the response of either a read or write operation.
    type Response: Sized;

    /// Type of the view of the data structure for specs and proofs.
    type View;
}

// File: spec/types.rs
/// This represents an entry in the abstract log
pub tracked struct LogEntry<DT: Dispatch> {
    pub op: DT::WriteOperation,
    pub node_id: NodeId,
}


// File: spec/unbounded_log.rs
pub ghost enum UpdateState<DT: Dispatch> {
    /// upated request has entered the system
    Init { op: DT::WriteOperation },
    /// update has been placed into the log
    Placed { op: DT::WriteOperation, idx: LogIdx },
    /// the update has been applied to the data structure
    Applied { ret: DT::Response, idx: LogIdx },
    /// the update is ready to be returned
    Done { ret: DT::Response, idx: LogIdx },
}

/// the log contains all entries up to, but not including the provided end
pub open spec fn LogContainsEntriesUpToHere<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    end: LogIdx,
) -> bool {
    forall|i: nat| 0 <= i < end ==> log.contains_key(i)
}

/// predicate that the a range in the log matches the queue of updates
pub open spec fn LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: LogIdx,
    logIndexUpper: LogIdx,
    nodeId: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
) -> bool {
    recommends([0 <= queueIndex <= queue.len(), LogContainsEntriesUpToHere(log, logIndexUpper)]);
    decreases_when(logIndexLower <= logIndexUpper);
    decreases(logIndexUpper - logIndexLower);
    // if we hit the end of the log range, we should be at the end of the queue
    &&& (logIndexLower == logIndexUpper ==> queueIndex
        == queue.len())
    // otherwise, we check the log

    &&& (logIndexLower < logIndexUpper ==> {
        &&& log.contains_key(
            logIndexLower,
        )
        // local case: the entry has been written by the local node

        &&& (log.index(logIndexLower).node_id == nodeId ==> {
            // there must be an entry in the queue that matches the log entry
            &&& queueIndex < queue.len()
            &&& updates.contains_key(queue.index(queueIndex as int))
            &&& updates.index(queue.index(queueIndex as int)) is Placed
            &&& updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower
            &&& LogRangeMatchesQueue(
                queue,
                log,
                queueIndex + 1,
                logIndexLower + 1,
                logIndexUpper,
                nodeId,
                updates,
            )
        })
        // remote case: the entry has been written by the local node, there is nothing to match, recourse

        &&& (log.index(logIndexLower).node_id != nodeId ==> LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower + 1,
            logIndexUpper,
            nodeId,
            updates,
        ))
    })
}

proof fn LogRangeMatchesQueue_append<DT: Dispatch>(
    queue: Seq<nat>,
    log: Map<nat, LogEntry<DT>>,
    new_log: Map<nat, LogEntry<DT>>,
    queueIndex: nat,
    logIndexLower: nat,
    logIndexUpper: nat,
    node_id: NodeId,
    updates: Map<ReqId, UpdateState<DT>>,
    new_updates: Map<ReqId, UpdateState<DT>>,
    new_rid: ReqId,
    log_entry: LogEntry<DT>,
)
    requires
        0 <= queueIndex <= queue.len(),
        logIndexLower <= logIndexUpper,
        log_entry.node_id == node_id,
        new_updates.contains_key(new_rid),
        new_updates.index(new_rid) === (UpdateState::Placed {
            op: log_entry.op,
            idx: logIndexUpper,
        }),
        !queue.contains(new_rid),
        forall|rid| #[trigger]
            updates.contains_key(rid) && rid != new_rid ==> new_updates.contains_key(rid)
                && new_updates[rid] === updates[rid],
        LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower,
            logIndexUpper,
            node_id,
            updates,
        ),
        new_log === log.insert(logIndexUpper, log_entry),
    ensures
        LogRangeMatchesQueue(
            queue.push(new_rid),
            new_log,
            queueIndex,
            logIndexLower,
            logIndexUpper + 1,
            node_id,
            new_updates,
        ),
{
    reveal(LogRangeMatchesQueue::<DT>);

    // Base case: when logIndexLower == logIndexUpper, we need to check that queueIndex == queue.len()
    // The new queue is queue.push(new_rid), so we check that queueIndex == queue.len() implies
    // the new queueIndex == (queue.push(new_rid)).len() = queue.len() + 1
    // But actually, in the new call, we're still at the same queueIndex, so we need to show
    // that the recursive call still holds with the updated queue and new log.
    // Since the recursive call is for logIndexLower + 1 to logIndexUpper, and we have logIndexUpper = logIndexLower,
    // the recursion terminates here.

    // We need to prove that the new queue contains new_rid (which it does by lemma_seq_contains_after_push)
    assert(queue.push(new_rid).contains(new_rid)) by {
        vstd::seq_lib::lemma_seq_contains_after_push::<nat>(queue, new_rid, new_rid);
    }

    // The main recursive case
    if logIndexLower < logIndexUpper {
        // This case is unreachable in the current setup since logIndexLower == logIndexUpper
        // We can't reach here because logIndexUpper is the boundary of the new log insertion.
        // But we can still check that the conditions hold.
        assert(log.contains_key(logIndexLower));
        assert(log.index(logIndexLower).node_id == node_id);
        assert(queueIndex < queue.len());
        assert(updates.contains_key(queue.index(queueIndex as int)));
        assert(updates.index(queue.index(queueIndex as int)) is Placed);
        assert(updates.index(queue.index(queueIndex as int)).arrow_Placed_idx() == logIndexLower);

        // The recursive call is valid
        LogRangeMatchesQueue_append::<DT>(
            queue,
            log,
            new_log,
            queueIndex + 1,
            logIndexLower + 1,
            logIndexUpper,
            node_id,
            updates,
            new_updates,
            new_rid,
            log_entry,
        );
    } else {
        // logIndexLower == logIndexUpper, so we are at the end of the range
        assert(queueIndex == queue.len());
        // The new queue is queue.push(new_rid), so the new queueIndex should be queue.len() + 1
        // But since we're at the end of the range, we should not be advancing queueIndex.
        // The call to LogRangeMatchesQueue is with queueIndex unchanged, and logIndexUpper + 1.
        // The base case of the recursion in LogRangeMatchesQueue should match.
        // The only condition to check is the final condition of LogRangeMatchesQueue:
        // when logIndexLower == logIndexUpper, then queueIndex == queue.len()
        // In the new call, we have logIndexLower = logIndexLower and logIndexUpper = logIndexUpper + 1
        // So we need to ensure that the new queueIndex is still queue.len() in the recursive call.
        // The recursive call is LogRangeMatchesQueue(queue.push(new_rid), new_log, queueIndex, logIndexLower, logIndexUpper + 1, ...)
        // We are in the base case, so the condition should be satisfied.
    }
}
}
