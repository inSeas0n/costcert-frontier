/-
  CostCert v1.0.0 — Complete Axiom Audit (`VerifyAxioms.lean`)
  Audits every public theorem across the 5-module Pure-Init Lean 4.37.0 proof tower.
  Expected: 0 sorryAx, 0 Lean.ofReduceBool, 0 custom axioms, 0 Classical.choice on constructive core.
-/
import CertificateCheckerAndSoundness

open CostCert

-- Module 1: TropicalCostMonoid (17)
#print axioms tJoin_comm
#print axioms tJoin_assoc
#print axioms tJoin_idem
#print axioms tJoin_zero_left
#print axioms tJoin_zero_right
#print axioms tSeq_assoc
#print axioms tSeq_zero_left
#print axioms tSeq_zero_right
#print axioms tSeq_tJoin_distrib_left
#print axioms tSeq_tJoin_distrib_right
#print axioms tJoin_mono
#print axioms tSeq_mono
#print axioms cfgkat_early_exit_absorption
#print axioms while_scaled_potential_sound
#print axioms while_potential_sound
#print axioms scaled_bound_div_nat
#print axioms evalCmd_le_staticCmdBound

-- Module 2: FarkasIntegerChecker (31)
#print axioms intEqBool_eq_true_iff
#print axioms listIntEq_eq_true_iff
#print axioms vecZero_length
#print axioms vecScale_length
#print axioms vecAdd_length
#print axioms dotInt_vecZero
#print axioms dotInt_vecScale
#print axioms dotInt_vecAdd
#print axioms matTransposeMul_length
#print axioms dotInt_matTransposeMul_le
#print axioms farkas_integer_sound
#print axioms farkas_rejects_negative_multiplier
#print axioms overshoot_psi_nonneg_pre
#print axioms overshoot_psi_nonneg_post
#print axioms overshoot_psi_step_drop
#print axioms overshoot_affine_exec_sound
#print axioms overshoot_stride_bug1b_exact
#print axioms tri_step_identity
#print axioms tri_mono_int
#print axioms triTwoPhi_nonneg
#print axioms triTwoPhi_inner_drop
#print axioms triTwoPhi_outer_wrap
#print axioms triangular_exec_bound_aux
#print axioms triangular_exec_sound
#print axioms twoPhase_nonneg
#print axioms twoPhase_phase0_drop
#print axioms twoPhase_flip_mono
#print axioms twoPhase_phase1_drop
#print axioms twoPhase_exec_sound_aux
#print axioms twoPhase_exec_sound
#print axioms checkCrossPhaseMono_rejects_bug2

-- Module 3: HalvingAndBitwidthNoWrap (17)
#print axioms halving_invariant_step
#print axioms lt_pow_divStepsAux
#print axioms lt_pow_divSteps
#print axioms pow_le_implies_lt_divSteps
#print axioms halving_exec_iters_pow
#print axioms halving_exec_sound
#print axioms halving_zero_fixed_point
#print axioms signed_ashr32_neg_one_fixed_point
#print axioms signed_ashr64_neg_one_fixed_point
#print axioms checkHalvingGuard_rejects_zero_guard
#print axioms checkHalvingGuard_rejects_signed_neg_one
#print axioms bitvec_unsigned_nowrap_add
#print axioms bitvec32_unsigned_nowrap_add
#print axioms bitvec64_unsigned_nowrap_add
#print axioms bitvec_signed_nowrap_add
#print axioms bitvec32_wraparound_bug4_witness
#print axioms bitvec_nowrap_strided_exec_sound

-- Module 4: CoreFiPipelineAndEffects (14)
#print axioms ringBuf_pushDrop_preserves_cap
#print axioms checkChannelsDag_mem
#print axioms dag_rank_strict_edge
#print axioms dag_rank_strict_path
#print axioms corefi_dag_acyclic_deadlock_free
#print axioms checkNodeLatenciesAux_get
#print axioms checkEdgeLatencies_mem
#print axioms corefi_critical_path_sound
#print axioms dred_invalidation_sound
#print axioms dred_clean_subtree_preserved
#print axioms effectUnion_comm
#print axioms effectUnion_assoc
#print axioms effect_purity_sound
#print axioms effect_purity_compose

-- Module 5: CertificateCheckerAndSoundness (10)
#print axioms exitOverhead_le_padded
#print axioms master_checkCert_sound
#print axioms inhabitation_farkasLinear
#print axioms inhabitation_overshootAffine
#print axioms inhabitation_overshootWithBreak
#print axioms inhabitation_degree2Triangular
#print axioms inhabitation_twoPhase
#print axioms inhabitation_halvingLog
#print axioms inhabitation_coreFiPipeline
#print axioms goldenVectors_self_consistent

-- Constructive Decidable Checker Core (must depend on 0 axioms, 0 Classical.choice)
#print axioms checkEffectPurity
#print axioms checkFarkasLe
#print axioms checkNoWrap
#print axioms overshootAffineBound
#print axioms checkCrossPhaseMono
#print axioms checkHalvingGuard
#print axioms divSteps
#print axioms checkCoreFiCert
#print axioms checkPayload
#print axioms checkCert
#print axioms exactComputedBound
