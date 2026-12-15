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

    // Inductive step: process the first element in the range [a, b)
    let logIndexLower = a;
    let logIndexUpper = b;

    // By the precondition, LogRangeNoNodeId(log, a, b, nodeId) holds
    // This means that for all i in [a, b), log contains key i and log[i].node_id != nodeId
    assert(log.contains_key(logIndexLower));
    assert(log.index(logIndexLower).node_id != nodeId);

    // We can now proceed with the recursive case in LogRangeMatchesQueue
    // Since log[logIndexLower].node_id != nodeId, we take the "remote case"
    // and recursively call with logIndexLower + 1
    let new_queueIndex = queueIndex;
    let new_logIndexLower = logIndexLower + 1;
    let new_logIndexUpper = logIndexUpper;

    // The recursive call maintains the invariant:
    // LogRangeMatchesQueue(queue, log, queueIndex, new_logIndexLower, new_logIndexUpper, nodeId, updates)
    // which is equivalent to LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)

    // The base case already handles the case when a == b, so we proceed by induction
    // on (c - b) where b starts at a+1 and increases until it reaches c.
    // However, since we're proving the outermost call from a to c via a to b followed by b to c,
    // we just need to ensure that the inductive hypothesis applies correctly.

    // Since we know LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates),
    // and we're trying to show LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates),
    // we must verify that the conditions hold at the beginning of the interval [a,b).

    // Specifically, we must ensure that:
    // 1. LogContainsEntriesUpToHere(log, logIndexUpper) = LogContainsEntriesUpToHere(log, c)
    //    This is guaranteed by the recommends clause in the definition of LogRangeMatchesQueue.
    // 2. The base case of the recursion (when logIndexLower == logIndexUpper) matches correctly.

    // But wait: there is another issue here.
    // Let's carefully inspect what happens in the recursive call:

    // In LogRangeMatchesQueue(queue, log, queueIndex, logIndexLower, logIndexUpper, nodeId, updates),
    // we have logIndexLower = a, logIndexUpper = b.

    // So we're calling:
    // LogRangeMatchesQueue(queue, log, queueIndex, a, b, nodeId, updates)

    // But we already know that LogRangeNoNodeId(log, a, b, nodeId) holds.

    // Now, according to the definition:
    // If logIndexLower < logIndexUpper, then we check:
    // 1. log.contains_key(logIndexLower)
    // 2. log.index(logIndexLower).node_id != nodeId (this is true by assumption)
    // 3. Then, we recurse into LogRangeMatchesQueue(queue, log, queueIndex, a+1, b, nodeId, updates)

    // But in our current context, we're checking whether:
    // LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)

    // That is, we want to see what happens when logIndexLower = a and logIndexUpper = c.

    // So, we need to do the following:
    // 1. Check log[logIndexLower].node_id != nodeId (which we have)
    // 2. Then recurse to check LogRangeMatchesQueue(queue, log, queueIndex, a+1, c, nodeId, updates)

    // But we're assuming LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates)
    // and we're given LogRangeNoNodeId(log, a, b, nodeId)
    // The key insight is that we're building the range [a,c] by concatenating [a,b) and [b,c].
    // We already know the second part holds.
    // For the first part, we know that [a,b) satisfies LogRangeNoNodeId(log, a, b, nodeId)
    // So for any index i in [a,b), we have log[i].node_id != nodeId.
    // This means that when processing from a to b, we never advance the queueIndex,
    // because all nodes are remote.
    // Therefore, we can safely proceed to the next index.

    // Thus, we prove it by unfolding the recursive calls appropriately.
    // We unfold the definition of LogRangeMatchesQueue starting from a, and apply the
    // inductive hypothesis.

    // Let's unfold once:
    reveal(LogRangeMatchesQueue::<DT>);
    if logIndexLower < logIndexUpper {
        // We must prove:
        // &&& log.contains_key(logIndexLower)
        // &&& log.index(logIndexLower).node_id != nodeId
        // &&& LogRangeMatchesQueue(queue, log, queueIndex, logIndexLower + 1, logIndexUpper, nodeId, updates)

        assert(log.contains_key(logIndexLower));
        assert(log.index(logIndexLower).node_id != nodeId);

        // Now apply induction on (logIndexUpper - (logIndexLower + 1)) = (logIndexUpper - logIndexLower - 1)
        // which is strictly less than (logIndexUpper - logIndexLower)
        concat_LogRangeNoNodeId_LogRangeMatchesQueue(
            queue,
            log,
            queueIndex,
            logIndexLower + 1,
            logIndexUpper,
            c,
            nodeId,
            updates,
        );
    }
}
}
