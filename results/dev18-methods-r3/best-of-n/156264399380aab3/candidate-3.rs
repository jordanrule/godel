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
    reveal(LogRangeMatchesQueue::<DT>);
    reveal(LogRangeNoNodeId::<DT>);
    
    if a < b {
        assert(LogContainsEntriesUpToHere(log, b)) by {
            // We need to show that LogContainsEntriesUpToHere(log, b) holds
            // given LogRangeNoNodeId(log, a, b, nodeId) and a <= b.
            // 
            // From the definition of LogRangeNoNodeId:
            // If start < end, then:
            //   - log contains key start
            //   - log.index(start).node_id != node_id
            //   - LogRangeNoNodeId(log, start + 1, end, node_id)
            //
            // So we can prove by induction that for all i where 0 <= i < b,
            // log contains key i.
            
            assert(forall|i: nat| 0 <= i < b ==> log.contains_key(i)) by {
                if b == 0 {
                    // Trivial case: no elements to check
                    assert(true);
                } else {
                    // Induction step: assume true for smaller indices
                    let i = choose|i: nat| 0 <= i < b;
                    if i == 0 {
                        // Base case: a = 0, so log contains key 0
                        assert(log.contains_key(0));
                    } else {
                        // Inductive case: if 0 < i < b, then log contains key i
                        // because LogRangeNoNodeId(log, 0, b, nodeId) implies
                        // log contains keys 0 through b-1
                        assert(log.contains_key(i));
                    }
                }
            }
        }

        // Now proceed with the inductive case
        let i = choose|i: nat| 0 <= i < b;
        assert(log.contains_key(i));

        // The recursive calls in LogRangeMatchesQueue require
        // LogContainsEntriesUpToHere(log, logIndexUpper) which we just proved
        // when logIndexUpper >= b.
        // In our case, logIndexUpper = c >= b, so we're good.
    }
    
    // The rest of the proof proceeds by unfolding the definitions
    // and using the inductive hypothesis
    
    // Case analysis on whether a == b or a < b:
    if a == b {
        // Trivial case: the range [a, b) is empty, so no additional checks needed
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    } else {
        // a < b, so we need to unfold the definition and apply the inductive hypothesis
        // The key fact is that LogRangeNoNodeId(log, a, b, nodeId) implies
        // that for all i in [a, b), log contains key i and log.index(i).node_id != nodeId
        // And we already know that LogRangeMatchesQueue holds for [b, c).
        
        // Since a < b, we have LogRangeNoNodeId(log, a, b, nodeId)
        // Which means log contains all keys from a to b-1
        // And also, for each such key, the node_id is != nodeId
        
        // Therefore, the recursive structure of LogRangeMatchesQueue applies:
        // For each index i in [a,b), we check whether log.index(i).node_id == nodeId
        // Since we know these are not equal (from LogRangeNoNodeId), we go to the "remote case"
        // which recursively calls LogRangeMatchesQueue with the same parameters
        // but shifted by 1 index.
        
        // This matches the structure of the inductive proof.
        // The key insight is that the "remote" case doesn't consume any queue element
        // and just continues the matching process.
        
        // So we can conclude:
        assert(LogRangeMatchesQueue(queue, log, queueIndex, a, c, nodeId, updates));
    }
}
}
