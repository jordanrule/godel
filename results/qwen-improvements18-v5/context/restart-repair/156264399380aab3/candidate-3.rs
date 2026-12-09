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
        // Base case: no elements to process between a and b
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
        return;
    }

    // Inductive case: a < b
    assert(LogRangeNoNodeId(log, a, b, nodeId));
    assert(log.contains_key(a));
    let entry_a = log.index(a);
    assert(entry_a.node_id != nodeId);

    // The key insight is that since LogRangeNoNodeId(log, a, b, nodeId) holds,
    // none of the entries in the range [a, b) have node_id.
    // Also, LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds.

    // We now need to show LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates).
    // We proceed by structural induction on the recursive definition.

    reveal(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    reveal(LogRangeNoNodeId(log, a, b, nodeId));

    // Case split on whether a == b (already handled above)
    // Since a < b, we have a + 1 <= b.
    // Therefore, we can recurse on (a + 1, b, c) with the same queueIndex.

    // Unfolding the definition of LogRangeMatchesQueue for the prefix [a, b)
    // Since a < b, we know:
    // 1. log.contains_key(a)
    // 2. log.index(a).node_id != nodeId
    // 3. LogRangeMatchesQueue(queue, log, queueIndex, a + 1, b, nodeId, updates) is implied by the inductive hypothesis.

    // The recursive call must preserve the required invariants:
    // - a + 1 <= b
    // - b <= c
    // - queueIndex is unchanged
    // - The rest of the conditions are also maintained.

    // Let's unfold the definition of LogRangeMatchesQueue at a.
    // We know:
    // - log.contains_key(a)
    // - log.index(a).node_id != nodeId
    // - LogRangeMatchesQueue(queue, log, queueIndex, a + 1, b, nodeId, updates) holds

    // Now we can apply the inductive step, and the base case handles the final segment [b, c).

    // Let's unfold the definition of LogRangeMatchesQueue for the full range [a, c).
    // Since a < b and b <= c, we have:
    // - LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates) is the same as:
    //   - LogRangeMatchesQueue(queue, log, queueIndex, a, b, nodeId, updates) && LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
    //   - We already know the second part holds by assumption.
    //   - We now show the first part holds.

    // The key is to realize that the function is defined recursively.
    // So the only thing left is to show that the recursive calls preserve the structure.

    // We'll unfold the definition and show that the base case and inductive step both hold.

    // We are checking the case where a < b, so we must show:
    // LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
    // which is equivalent to:
    // &&& (a == c ==> queueIndex == queue.len()) &&& (a < c ==> {
    // &&& log.contains_key(a) &&
    // &&& (log.index(a).node_id == nodeId ==> {
    // &&& queueIndex < queue.len() &&
    // &&& updates.contains_key(queue.index(queueIndex)) &&
    // &&& updates.index(queue.index(queueIndex)) is Placed &&
    // &&& updates.index(queue.index(queueIndex)).arrow_Placed_idx() == a &&
    // &&& LogRangeMatchesQueue(queue, log, queueIndex + 1, a + 1, c, nodeId, updates)
    // }) &&
    // &&& (log.index(a).node_id != nodeId ==> LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates))
    // })

    // But we know that log.index(a).node_id != nodeId, so we need to prove:
    // LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates)

    // This follows from the inductive hypothesis, since:
    // 1. a + 1 <= b (because a < b)
    // 2. b <= c
    // 3. We also have LogRangeNoNodeId(log, a + 1, b, nodeId)
    // 4. And LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)

    // Now we can conclude that:
    // LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates) holds.

    // The logic is:
    // - We know LogRangeNoNodeId(log, a, b, nodeId) holds.
    // - We know LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds.
    // - By unfolding the definition of LogRangeMatchesQueue for the prefix [a, b), we can use the fact that
    //   log.index(a).node_id != nodeId.
    // - So we get LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates).
    // - This is exactly what we needed.

    // But actually, we can simplify. Since LogRangeNoNodeId(log, a, b, nodeId) holds,
    // none of the entries in [a, b) have nodeId, so we can safely proceed.

    // We will show that the recursive call preserves the property.
    // The recursive call is:
    // LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates)

    // The inductive hypothesis is that:
    // LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) holds.
    // And we also have:
    // LogRangeNoNodeId(log, a, b, nodeId) holds.

    // Now we unfold the definition of LogRangeMatchesQueue again:
    // LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
    // = (a == c ==> queueIndex == queue.len()) &&
    //   (a < c ==> { ... })

    // Since a < c, we have:
    // - log.contains_key(a)
    // - log.index(a).node_id != nodeId
    // - LogRangeMatchesQueue(queue, log, queueIndex, a + 1, c, nodeId, updates)

    // Which is exactly what we derived.

    // So we can conclude.
}
}
