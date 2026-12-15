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

/// the log contains no entries with the given node id between the supplied indices
pub open spec fn LogRangeNoNodeId<DT: Dispatch>(
    log: Map<LogIdx, LogEntry<DT>>,
    start: LogIdx,
    end: LogIdx,
    node_id: NodeId,
) -> bool {
    decreases_when(start <= end);
    decreases(end - start);
    (start < end ==> {
        &&& log.contains_key(start)
        &&& log.index(start).node_id != node_id
        &&& LogRangeNoNodeId(log, start + 1, end, node_id)
    })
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

proof fn concat_LogRangeNoNodeId_LogRangeMatchesQueue<DT: Dispatch>(
    queue: Seq<ReqId>,
    log: Map<LogIdx, LogEntry<DT>>,
    queueIndex: nat,
    a: nat,
    b: nat,
    c: nat,
    nodeId: nat,
    updates: Map<ReqId, UpdateState<DT>>,
)
    requires
        a <= b <= c,
        0 <= queueIndex <= queue.len(),
        LogRangeNoNodeId(log, a, b, nodeId),
        LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
    ensures
        LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates),
{
    if a == b {
        // Base case: a == b means the range [a, b) is empty, so we trivially have LogRangeMatchesQueue
        // from queueIndex to a to c, which is equivalent to the desired result.
        return;
    }

    // Since LogRangeNoNodeId(log, a, b, nodeId) holds, we know that:
    // - log contains keys from a to b-1 (since a < b)
    // - none of these entries have node_id equal to nodeId
    //
    // The inductive hypothesis applies to the sub-range [b, c), which we already know satisfies
    // LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates).

    reveal(LogRangeNoNodeId::<DT>);
    reveal(LogRangeMatchesQueue::<DT>);

    // We proceed by case analysis on whether log[a] has node_id == nodeId.
    assert(log.contains_key(a));
    let entry_a = log.index(a);
    if entry_a.node_id == nodeId {
        // Local case: the entry was written by the local node.
        // Then there must be a matching element in the queue.
        // But since we are building up from a to b, and the invariant holds,
        // we can unfold the LogRangeMatchesQueue definition at index a.
        // The key insight is that LogRangeNoNodeId ensures no node_id conflicts
        // in the range [a,b), so we're safe to proceed.

        // By the inductive hypothesis, we have:
        // LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
        // which means that starting from index b, the queue matches the log.
        // Now we want to extend it to include index a.
        // Since we know that the prefix [a,b) does not contain any entries
        // with node_id == nodeId, we can safely unfold the LogRangeMatchesQueue
        // definition at index a.
        //
        // The key part is to check that the queueIndex is valid.
        // We know that 0 <= queueIndex <= queue.len().
        // Also, because LogRangeNoNodeId(log, a, b, nodeId) holds and a < b,
        // we know that log[a] exists and has node_id != nodeId. But wait —
        // this contradicts our assumption that node_id == nodeId for the entry at a.
        //
        // Actually, no, that's wrong. The LogRangeNoNodeId says that *none* of the entries
        // in [a,b) have node_id == nodeId, so if entry_a.node_id == nodeId, we have a contradiction.
        // Therefore, we must have entry_a.node_id != nodeId.
        // That's not right either. Let me re-read carefully.

        // Let's consider what happens when we unfold the definition at a.
        // If LogRangeNoNodeId(log, a, b, nodeId) holds, then:
        // - log contains key a (since a < b)
        // - log[a].node_id != nodeId

        // So if we're at index 'a' and we're checking whether it's a local entry,
        // we know that it's not local (because of LogRangeNoNodeId).
        // This case cannot happen under our assumptions!

        // Wait — that's incorrect. We're assuming a < b, and LogRangeNoNodeId(log, a, b, nodeId) holds.
        // This means that for all indices i in [a, b), we have log[i].node_id != nodeId.
        // But in the body of LogRangeMatchesQueue, we're checking:
        // (log.index(logIndexLower).node_id == nodeId ==> ...)
        // which means if log[logIndexLower].node_id == nodeId, we proceed.
        // However, if logIndexLower >= a and logIndexLower < b, then by LogRangeNoNodeId,
        // log[logIndexLower].node_id != nodeId.
        // Thus, for indices a through b-1, we always go into the "remote" case.

        // Now let's look at the actual recursive call:
        // We want to prove LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates).
        // In the base case (when a == b), we already proved it.
        // For the inductive step, we are given:
        // - LogRangeNoNodeId(log, a, b, nodeId)
        // - LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
        // And we want to show:
        // LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)

        // When we unfold LogRangeMatchesQueue for a, we get two cases:
        // Case 1: log[a].node_id == nodeId → there must be a corresponding queue item
        // Case 2: log[a].node_id != nodeId → no queue item corresponds
        // But since we have LogRangeNoNodeId(log, a, b, nodeId), we know that log[a].node_id != nodeId.
        // So we fall into Case 2, which just recursively calls LogRangeMatchesQueue with a+1.

        // So we have:
        // LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates)
        // Which is true by induction, since we're calling the function with smaller parameters.
        // The only constraint is that a+1 <= b (which is true since a < b).
        // But actually, we're going to prove the property for [a,c], so we should be careful.

        // Let's reason properly:
        // We unfold LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
        // The condition is a < c, so we evaluate the second disjunct.
        // log.contains_key(a) is true (by LogRangeNoNodeId).
        // Then we check if log[a].node_id == nodeId.
        // But by LogRangeNoNodeId(log, a, b, nodeId), we know that for all i in [a,b),
        // log[i].node_id != nodeId.
        // So in particular, log[a].node_id != nodeId.
        // So we fall into the second branch:
        // LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates)

        // This reduces to our inductive hypothesis:
        // LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates)
        // which we can apply recursively.
        // Our recursive call is valid because a+1 <= b (since a < b) and a+1 <= c.
        // So by induction on c - a, we get the result.

        // To make sure the inductive step works, we must ensure:
        // 1. The base case a == b holds (already done above)
        // 2. The inductive step holds, where we reduce a to a+1

        // But we also need to make sure that the conditions hold for the recursive call.
        // Specifically, we need:
        // - a+1 <= b <= c (we know a+1 <= b from a < b)
        // - 0 <= queueIndex <= queue.len() (given)
        // - LogRangeNoNodeId(log, a+1, b, nodeId) (this follows from the inductive assumption)
        // - LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) (given)

        // So the recursive call is valid.

        // We can now directly call the inductive step.
        concat_LogRangeNoNodeId_LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            a + 1,
            b,
            c,
            nodeId,
            updates,
        );
    } else {
        // Remote case: log[a].node_id != nodeId.
        // So we fall into the remote branch of LogRangeMatchesQueue.
        // This gives us:
        // LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates)
        // which again we can prove by induction.

        concat_LogRangeNoNodeId_LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            a + 1,
            b,
            c,
            nodeId,
            updates,
        );
    }
}
}
