# Observed search trajectories

Nodes are actual checked candidates or output failures, not imagined tactic steps. A model call used for planning does not itself produce a proof node. A helper-only pass is not a solved original task.

| Run / method | Task | Trace / outcome |
|---|---|---|
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/AL__tla_exists_equality | [model_budget](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/5d85525485c94fe5.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/NO__exec__utils__rids_match_add_none | [model_budget](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/ade5b8616dd50703.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/AC__vreplicaset_controller__proof__liveness__proof__spec_before_phase_n_entails_true_leads_to_current_state_matches | [context_limit](traces/screen-deepseek-v4.1-flash-6-r1/direct/788c211ec509feca.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/NO__spec__cyclicbuffer__log_entry_alive_value_wrap_around | [model_budget](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/2bc301aa6e6fd00a.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/NO__spec__cyclicbuffer__log_entry_alive_value_wrap_around | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/direct/2bc301aa6e6fd00a.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/AC__vreplicaset_controller__proof__helper_invariants__proof__lemma_always_every_msg_from_vrs_controller_carries_vrs_key | [context_limit](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/17333b71d9548808.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/IR__verus_extra__lemma_set_map_insert | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/direct/0c005034988aff7a.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/AL__len_is_zero_means_count_for_each_value_is_zero | [solved](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/468589d40786a6f8.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/NO__spec__unbounded_log__element_outside_set | [solved](traces/screen-deepseek-v4.1-flash-6-r1/direct/62c3c174006924a5.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/IR__verus_extra__lemma_set_map_insert | [invalid_plan](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/0c005034988aff7a.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/IR__marshal_v__impl5__lemma_serialize_injective | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/direct/f9c3d9c0ac17ea62.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/NO__exec__utils__rids_match_add_rid | [solved](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/f817f6a9469313ab.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/AL__always_p_or_eventually_q | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/f95283680ab1ca2e.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/AL__leads_to_rank_step_one_usize | [solved](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/aecee4046f12d600.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/NO__spec__unbounded_log__element_outside_set | [solved](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/62c3c174006924a5.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/NO__spec__unbounded_log__LogRangeMatchesQueue_update_change | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/direct/abcbea2b55cc3e1c.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/IR__delegation_map_v__impl3__set | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/a3a07d328c2876b3.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/IR__seq_is_unique__test_unique | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/direct/1da1f73fd9eb69d6.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/AC__vreplicaset_controller__proof__helper_invariants__proof__lemma_always_every_msg_from_vrs_controller_carries_vrs_key | [context_limit](traces/screen-deepseek-v4.1-flash-6-r1/direct/17333b71d9548808.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/IR__delegation_map_v__impl3__set | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/direct/a3a07d328c2876b3.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/AL__always_p_or_eventually_q | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/direct/f95283680ab1ca2e.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/IR__seq_is_unique__test_unique | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/1da1f73fd9eb69d6.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/IR__net_sht_v__sht_marshal_data_injective | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/direct/0b18d2576fb3a3d0.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/IR__marshal_v__impl5__lemma_serialization_is_not_a_prefix_of | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/direct/82d92555b321ad34.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/IR__marshal_v__impl5__lemma_serialize_injective | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/f9c3d9c0ac17ea62.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/AL__len_is_zero_means_count_for_each_value_is_zero | [solved](traces/screen-deepseek-v4.1-flash-6-r1/direct/468589d40786a6f8.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/NO__spec__unbounded_log__concat_LogRangeNoNodeId_LogRangeMatchesQueue | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/direct/156264399380aab3.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/AL__tla_exists_equality | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/direct/5d85525485c94fe5.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/NO__exec__utils__rids_match_add_rid | [solved](traces/screen-deepseek-v4.1-flash-6-r1/direct/f817f6a9469313ab.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/AL__leads_to_rank_step_one_usize | [solved](traces/screen-deepseek-v4.1-flash-6-r1/direct/aecee4046f12d600.svg) |
| screen-deepseek-v4.1-flash-6-r1 / direct | VeruSAGE-Bench/NO__exec__utils__rids_match_add_none | [solved](traces/screen-deepseek-v4.1-flash-6-r1/direct/ade5b8616dd50703.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/AC__vreplicaset_controller__proof__liveness__proof__spec_before_phase_n_entails_true_leads_to_current_state_matches | [context_limit](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/788c211ec509feca.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/NO__spec__unbounded_log__concat_LogRangeNoNodeId_LogRangeMatchesQueue | [unsolved](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/156264399380aab3.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/IR__marshal_v__impl5__lemma_serialization_is_not_a_prefix_of | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/82d92555b321ad34.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/NO__spec__unbounded_log__LogRangeMatchesQueue_update_change | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/abcbea2b55cc3e1c.svg) |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | VeruSAGE-Bench/IR__net_sht_v__sht_marshal_data_injective | [invalid_candidate](traces/screen-deepseek-v4.1-flash-6-r1/best-of-n/0b18d2576fb3a3d0.svg) |
