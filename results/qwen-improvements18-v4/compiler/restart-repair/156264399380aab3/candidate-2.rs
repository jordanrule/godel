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
    // Base case: when a == b, the range is empty, so the result is trivially true
    if a == b {
        return;
    }

    // Induction step: we need to prove that LogRangeMatchesQueue holds
    // for the extended range [a, c) given that it holds for [b, c) and
    // LogRangeNoNodeId holds for [a, b).

    // Since a < b, we know that log contains keys in [a, b) due to LogRangeNoNodeId.
    // We also know that LogRangeMatchesQueue holds for [b, c).

    // We will prove the property by structural induction on the range [a, b).
    // For this, we will unfold the LogRangeMatchesQueue definition step by step.
    
    assert(LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates));
    
    // Now we unfold LogRangeMatchesQueue for the range [a, b).
    // We know that LogRangeNoNodeId(log, a, b, nodeId) holds, so
    // for each i in [a, b), log contains_key(i) and log[i].node_id != nodeId.

    // We proceed by induction on b - a.
    // The base case is when a == b, which we already handled.
    // The inductive step considers a < b.

    // We will show that for any index i in [a, b), the log entry at i does not involve nodeId,
    // and then use the fact that LogRangeMatchesQueue holds for [b, c) to show the full range.
    
    // Let's pick an arbitrary index i such that a <= i < b.
    // We know from LogRangeNoNodeId that log.contains_key(i) and log[i].node_id != nodeId.
    let i = choose|i: nat| a <= i < b;
    assert(log.contains_key(i));
    assert(log.index(i).node_id != nodeId);

    // The key insight is that since the range [a, b) is handled by LogRangeNoNodeId,
    // and [b, c) is handled by LogRangeMatchesQueue, we can concatenate the two.

    // We need to show that LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates)
    // holds by reasoning about the two sub-ranges.

    // The main property to establish is that for any i in [a, c),
    // the conditions of LogRangeMatchesQueue hold.
    // We already know that for i in [b, c), the conditions hold.
    // For i in [a, b), the conditions hold due to LogRangeNoNodeId and the fact that
    // log[i].node_id != nodeId.

    // We can now unfold the definition:
    if a < c {
        // Case 1: The range [a, c) is not empty.
        // We need to show:
        // 1. If a == c, then queueIndex == queue.len().
        // 2. Otherwise, log.contains_key(a) and log[a].node_id != nodeId.
        //    Then, we recursively check the rest of the range.
        assert(log.contains_key(a));
        assert(log.index(a).node_id != nodeId);
        
        // Now we can recursively apply the same logic.
        // Since we know the property holds for [b, c), and we're adding a prefix [a, b),
        // we can build the full range.
        
        // The key is to show that the recursive structure is consistent.
        // We have:
        // - LogRangeNoNodeId(log, a, b, nodeId) ensures all entries in [a, b) have node_id != nodeId
        // - LogRangeMatchesQueue(queue, log, queueIndex, b, c, nodeId, updates) ensures
        //   that for [b, c), the entries match the queue properly.
        
        // Hence, the concatenation is valid.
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
        // Case 2: a == c, which means the range is empty, so it's trivially true.
        assert(queueIndex == queue.len());
    }
}
}
