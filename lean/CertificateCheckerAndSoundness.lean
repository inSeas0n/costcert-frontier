/-
  CostCert v1.0.0 — Module 5: Unified Constructive Decidable Integer Certificate
  Checker (`checkCert : CostCert → Bool`), Master Soundness Theorem,
  Non-Vacuity Inhabitation Witnesses, and Shared Executable Golden-Vector Oracle.

  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind,
  0 Classical.choice on the constructive decidable core.
-/
import CoreFiPipelineAndEffects

namespace CostCert

/-- Unified payload covering all CostCert (`CC1`–`CC5`) pure-integer certificate classes. -/
inductive CertPayload where
  | farkasLinear
      (rows : List (List Int))
      (rhs : List Int)
      (lam : List Int)
      (obj : List Int)
      (bound : Int)
  | overshootAffine
      (i0 : Nat)
      (n : Nat)
      (stride : Nat)
      (stepCost : Nat)
      (bitwidth : Nat)
      (isSigned : Bool)
      (earlyBreakPossible : Bool)
      (breakPotential : Int)
      (breakExitCost : Nat)
      (claimedBound : Nat)
  | degree2Triangular
      (n : Nat)
      (stepCost : Nat)
      (scale : Nat)
      (claimedBound : Nat)
  | twoPhase
      (x0 : Nat)
      (limitN : Nat)
      (stepCost0 : Nat)
      (stepCost1 : Nat)
      (flipCost : Nat)
      (phi0AtFlip : Int)
      (phi1AtFlip : Int)
      (reverseFlipAllowed : Bool)
      (phi1AtRevFlip : Int)
      (phi0AtRevFlip : Int)
      (claimedBound : Nat)
  | halvingLog
      (v0 : Nat)
      (divisor : Nat)
      (stepCost : Nat)
      (guardMin : Int)
      (isSignedShift : Bool)
      (initialSignedVal : Int)
      (claimedBound : Nat)
  | coreFiPipeline
      (numNodes : Nat)
      (nodeWcets : List Nat)
      (channels : List Channel)
      (ranks : List Nat)
      (latencies : List Nat)
      (claimedBound : Nat)
  deriving DecidableEq, Repr

/-- Top-level proof-carrying WCET & Real-Time Pipeline certificate. -/
structure CostCert where
  payload : CertPayload
  effects : EffectFlags
  policy : EffectPolicy
  deriving DecidableEq, Repr

/-- Constructive pure-integer payload checker (0 floats, 0 logs, 0 solver TCB). -/
def checkPayload : CertPayload → Bool
  | .farkasLinear rows rhs lam obj bound =>
      checkFarkasLe rows rhs lam obj bound
  | .overshootAffine i0 n stride stepCost bitwidth isSigned
      earlyBreakPossible breakPotential breakExitCost claimedBound =>
      decide (1 ≤ stride) &&
      decide (1 ≤ stepCost) &&
      checkNoWrap bitwidth isSigned n stride &&
      (!earlyBreakPossible || decide (0 ≤ breakPotential)) &&
      decide (overshootAffineBound i0 n stride stepCost +
        (if earlyBreakPossible then breakExitCost else 0) ≤ claimedBound)
  | .degree2Triangular n stepCost scale claimedBound =>
      (scale == 2) &&
      decide (1 ≤ n) &&
      decide (1 ≤ stepCost) &&
      decide (triangularBound n stepCost ≤ claimedBound)
  | .twoPhase x0 limitN stepCost0 stepCost1 flipCost
      phi0AtFlip phi1AtFlip reverseFlipAllowed phi1AtRevFlip phi0AtRevFlip claimedBound =>
      decide (1 ≤ limitN) &&
      decide (x0 ≤ limitN) &&
      decide (1 ≤ stepCost0) &&
      decide (1 ≤ stepCost1) &&
      checkCrossPhaseMono phi0AtFlip phi1AtFlip flipCost
        reverseFlipAllowed phi1AtRevFlip phi0AtRevFlip &&
      decide (twoPhaseBound x0 limitN stepCost0 stepCost1 flipCost ≤ claimedBound)
  | .halvingLog v0 divisor stepCost guardMin isSignedShift initialSignedVal claimedBound =>
      checkHalvingGuard divisor guardMin isSignedShift initialSignedVal &&
      decide (1 ≤ stepCost) &&
      decide (halvingBound divisor v0 stepCost ≤ claimedBound)
  | .coreFiPipeline numNodes nodeWcets channels ranks latencies claimedBound =>
      checkCoreFiCert numNodes nodeWcets channels ranks latencies claimedBound

/-- Unified constructive decidable certificate checker (`0 Classical.choice`). -/
def checkCert (cert : CostCert) : Bool :=
  checkEffectPurity cert.effects cert.policy && checkPayload cert.payload

/-- Compute the tightest certified pure-integer bound for a payload (used for 4-way parity checks). -/
def exactComputedBound : CertPayload → Int
  | .farkasLinear _ rhs lam _ _ => dotInt lam rhs
  | .overshootAffine i0 n stride stepCost _ _ earlyBreakPossible _ breakExitCost _ =>
      ((overshootAffineBound i0 n stride stepCost +
        (if earlyBreakPossible then breakExitCost else 0) : Nat) : Int)
  | .degree2Triangular n stepCost _ _ => ((triangularBound n stepCost : Nat) : Int)
  | .twoPhase x0 limitN stepCost0 stepCost1 flipCost _ _ _ _ _ _ =>
      ((twoPhaseBound x0 limitN stepCost0 stepCost1 flipCost : Nat) : Int)
  | .halvingLog v0 divisor stepCost _ _ _ _ =>
      ((halvingBound divisor v0 stepCost : Nat) : Int)
  | .coreFiPipeline _ _ _ _ latencies _ =>
      ((latencies.foldl max 0 : Nat) : Int)

/-- Semantic soundness specification for each `CertPayload`. -/
def PayloadSound : CertPayload → Prop
  | .farkasLinear rows rhs _ obj bound =>
      ∀ x, SatisfiesLinear rows rhs x → dotInt obj x ≤ bound
  | .overshootAffine i0 n stride stepCost bitwidth isSigned
      earlyBreakPossible breakPotential breakExitCost claimedBound =>
      1 ≤ stride ∧
      1 ≤ stepCost ∧
      checkNoWrap bitwidth isSigned n stride = true ∧
      (earlyBreakPossible = true → 0 ≤ breakPotential) ∧
      (∀ sf breakCond st totalCost,
        (earlyBreakPossible = false → st = .normal) →
        StridedExec n stride stepCost breakExitCost breakCond i0 sf st totalCost →
        totalCost ≤ claimedBound) ∧
      (bitwidth = 32 → isSigned = false →
        ∀ (i0b nb kb sf : BitVec 32) breakCond st totalCost,
          i0b.toNat = i0 → nb.toNat = n → kb.toNat = stride →
          (earlyBreakPossible = false → st = .normal) →
          BitVecStridedExec 32 nb kb stepCost breakExitCost breakCond i0b sf st totalCost →
          totalCost ≤ claimedBound) ∧
      (bitwidth = 64 → isSigned = false →
        ∀ (i0b nb kb sf : BitVec 64) breakCond st totalCost,
          i0b.toNat = i0 → nb.toNat = n → kb.toNat = stride →
          (earlyBreakPossible = false → st = .normal) →
          BitVecStridedExec 64 nb kb stepCost breakExitCost breakCond i0b sf st totalCost →
          totalCost ≤ claimedBound)
  | .degree2Triangular n stepCost scale claimedBound =>
      scale = 2 ∧
      1 ≤ n ∧
      1 ≤ stepCost ∧
      (∀ totalCost, TriExec n stepCost 0 0 totalCost → totalCost ≤ claimedBound)
  | .twoPhase x0 limitN stepCost0 stepCost1 flipCost
      phi0AtFlip phi1AtFlip reverseFlipAllowed phi1AtRevFlip phi0AtRevFlip claimedBound =>
      1 ≤ limitN ∧
      x0 ≤ limitN ∧
      checkCrossPhaseMono phi0AtFlip phi1AtFlip flipCost
        reverseFlipAllowed phi1AtRevFlip phi0AtRevFlip = true ∧
      (∀ totalCost,
        TwoPhaseExec limitN stepCost0 stepCost1 flipCost 0 x0 totalCost →
        totalCost ≤ claimedBound)
  | .halvingLog v0 divisor stepCost guardMin isSignedShift initialSignedVal claimedBound =>
      2 ≤ divisor ∧
      1 ≤ guardMin ∧
      checkHalvingGuard divisor guardMin isSignedShift initialSignedVal = true ∧
      (∀ totalCost, HalvingExec divisor stepCost v0 totalCost → totalCost ≤ claimedBound)
  | .coreFiPipeline _ nodeWcets channels _ _ claimedBound =>
      (∀ u, ¬ NonEmptyEdgePath channels u u) ∧
      (∀ u v lat, PipelinePath nodeWcets channels u v lat → lat ≤ claimedBound)

/-- Helper: `exitOverhead` is bounded by `if earlyBreakPossible then breakExitCost else 0`. -/
theorem exitOverhead_le_padded
    (earlyBreakPossible : Bool) (breakExitCost : Nat) (st : ExitStatus)
    (hNoBrk : earlyBreakPossible = false → st = .normal) :
    exitOverhead breakExitCost st ≤ (if earlyBreakPossible then breakExitCost else 0) := by
  cases earlyBreakPossible with
  | false =>
    have hNorm := hNoBrk rfl
    subst hNorm
    simp [exitOverhead]
  | true =>
    cases st <;> simp [exitOverhead]

/--
  Master Soundness Theorem (`CostCert v1.0.0`):
  whenever the pure-integer decidable checker accepts (`checkCert cert = true`),
  both Real-Time Effect Purity AND the exact operational WCET/deadlock-freedom
  guarantee (`PayloadSound cert.payload`) hold universally across all executions.
-/
theorem master_checkCert_sound (cert : CostCert) (hOk : checkCert cert = true) :
    EffectPurityValid cert.effects cert.policy ∧ PayloadSound cert.payload := by
  unfold checkCert at hOk
  simp only [Bool.and_eq_true] at hOk
  rcases hOk with ⟨hEff, hPay⟩
  refine ⟨effect_purity_sound cert.effects cert.policy hEff, ?_⟩
  cases hP : cert.payload with
  | farkasLinear rows rhs lam obj bound =>
    rw [hP] at hPay
    unfold PayloadSound
    exact farkas_integer_sound rows rhs lam obj bound hPay
  | overshootAffine i0 n stride stepCost bitwidth isSigned
      earlyBreakPossible breakPotential breakExitCost claimedBound =>
    rw [hP] at hPay
    unfold checkPayload at hPay
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hPay
    rcases hPay with ⟨⟨⟨⟨hStride, hStep⟩, hNoWrap⟩, hBrk⟩, hBound⟩
    have hBrkImp : earlyBreakPossible = true → 0 ≤ breakPotential := by
      intro hT
      cases hBrk with
      | inl hF => rw [hT] at hF; cases hF
      | inr hGe => exact hGe
    refine ⟨hStride, hStep, hNoWrap, hBrkImp, ?_, ?_, ?_⟩
    · intro sf breakCond st totalCost hNoBrk hExec
      have hBase := overshoot_affine_exec_sound hStride hExec
      have hPad := exitOverhead_le_padded earlyBreakPossible breakExitCost st hNoBrk
      exact Nat.le_trans hBase (Nat.le_trans (Nat.add_le_add_left hPad _) hBound)
    · intro hW32 hUnsigned i0b nb kb sf breakCond st totalCost hI hN hK hNoBrk hExec
      subst hW32; subst hUnsigned
      have hNW : n + stride ≤ 2 ^ 32 - 1 := by
        simp [checkNoWrap] at hNoWrap
        exact hNoWrap
      have hBase := bitvec_nowrap_strided_exec_sound (w := 32)
        (by omega : 1 ≤ kb.toNat) (by rw [hN, hK]; exact hNW) hExec
      rw [hI, hN, hK] at hBase
      have hPad := exitOverhead_le_padded earlyBreakPossible breakExitCost st hNoBrk
      exact Nat.le_trans hBase (Nat.le_trans (Nat.add_le_add_left hPad _) hBound)
    · intro hW64 hUnsigned i0b nb kb sf breakCond st totalCost hI hN hK hNoBrk hExec
      subst hW64; subst hUnsigned
      have hNW : n + stride ≤ 2 ^ 64 - 1 := by
        simp [checkNoWrap] at hNoWrap
        exact hNoWrap
      have hBase := bitvec_nowrap_strided_exec_sound (w := 64)
        (by omega : 1 ≤ kb.toNat) (by rw [hN, hK]; exact hNW) hExec
      rw [hI, hN, hK] at hBase
      have hPad := exitOverhead_le_padded earlyBreakPossible breakExitCost st hNoBrk
      exact Nat.le_trans hBase (Nat.le_trans (Nat.add_le_add_left hPad _) hBound)
  | degree2Triangular n stepCost scale claimedBound =>
    rw [hP] at hPay
    unfold checkPayload at hPay
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPay
    rcases hPay with ⟨⟨⟨hScale, hN⟩, hStep⟩, hBound⟩
    refine ⟨hScale, hN, hStep, ?_⟩
    intro totalCost hExec
    exact Nat.le_trans (triangular_exec_sound hN hExec) hBound
  | twoPhase x0 limitN stepCost0 stepCost1 flipCost
      phi0AtFlip phi1AtFlip reverseFlipAllowed phi1AtRevFlip phi0AtRevFlip claimedBound =>
    rw [hP] at hPay
    unfold checkPayload at hPay
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPay
    rcases hPay with ⟨⟨⟨⟨⟨hN, hX0⟩, _⟩, _⟩, hMono⟩, hBound⟩
    refine ⟨hN, hX0, hMono, ?_⟩
    intro totalCost hExec
    exact Nat.le_trans (twoPhase_exec_sound hX0 hExec) hBound
  | halvingLog v0 divisor stepCost guardMin isSignedShift initialSignedVal claimedBound =>
    rw [hP] at hPay
    unfold checkPayload at hPay
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPay
    rcases hPay with ⟨⟨hGuard, _⟩, hBound⟩
    have hGuardUnfold := hGuard
    unfold checkHalvingGuard at hGuardUnfold
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuardUnfold
    refine ⟨hGuardUnfold.1.1, hGuardUnfold.1.2, hGuard, ?_⟩
    intro totalCost hExec
    exact Nat.le_trans (halving_exec_sound hGuardUnfold.1.1 hExec) hBound
  | coreFiPipeline numNodes nodeWcets channels ranks latencies claimedBound =>
    rw [hP] at hPay
    exact corefi_critical_path_sound hPay

/-! ### Concrete Non-Vacuity Inhabitation Witnesses (Constructive, `rfl`) -/

def witnessFarkasLinear : CostCert :=
  { payload := .farkasLinear
      [[1, 0], [0, 1], [-1, 0]]
      [10, 5, 0]
      [2, 3, 0]
      [2, 3]
      35
    effects := pureEffects
    policy := strictRealtimePolicy }

def witnessOvershootAffine : CostCert :=
  { payload := .overshootAffine 0 7 3 1 32 false false 0 0 3
    effects := pureEffects
    policy := strictRealtimePolicy }

def witnessOvershootWithBreak : CostCert :=
  { payload := .overshootAffine 0 100 4 2 64 false true 10 5 55
    effects := pureEffects
    policy := strictRealtimePolicy }

def witnessDegree2Triangular : CostCert :=
  { payload := .degree2Triangular 16 1 2 120
    effects := pureEffects
    policy := strictRealtimePolicy }

def witnessTwoPhase : CostCert :=
  { payload := .twoPhase 0 10 1 1 1 11 10 false 0 0 21
    effects := pureEffects
    policy := strictRealtimePolicy }

def witnessHalvingLog : CostCert :=
  { payload := .halvingLog 1024 2 1 1 false 1024 11
    effects := pureEffects
    policy := strictRealtimePolicy }

def witnessCoreFiPipeline : CostCert :=
  { payload := .coreFiPipeline
      4
      [10, 25, 15, 12]
      [ { src := 0, dst := 1, capacity := 8, sendCost := 2 },
        { src := 0, dst := 2, capacity := 8, sendCost := 2 },
        { src := 1, dst := 3, capacity := 8, sendCost := 3 },
        { src := 2, dst := 3, capacity := 8, sendCost := 3 } ]
      [0, 1, 1, 2]
      [10, 37, 27, 52]
      52
    effects := pureEffects
    policy := strictRealtimePolicy }

theorem inhabitation_farkasLinear : ∃ c : CostCert, checkCert c = true :=
  ⟨witnessFarkasLinear, rfl⟩

theorem inhabitation_overshootAffine : ∃ c : CostCert, checkCert c = true :=
  ⟨witnessOvershootAffine, rfl⟩

theorem inhabitation_overshootWithBreak : ∃ c : CostCert, checkCert c = true :=
  ⟨witnessOvershootWithBreak, rfl⟩

theorem inhabitation_degree2Triangular : ∃ c : CostCert, checkCert c = true :=
  ⟨witnessDegree2Triangular, rfl⟩

theorem inhabitation_twoPhase : ∃ c : CostCert, checkCert c = true :=
  ⟨witnessTwoPhase, rfl⟩

theorem inhabitation_halvingLog : ∃ c : CostCert, checkCert c = true :=
  ⟨witnessHalvingLog, rfl⟩

theorem inhabitation_coreFiPipeline : ∃ c : CostCert, checkCert c = true :=
  ⟨witnessCoreFiPipeline, rfl⟩

/-! ### Shared Executable Golden-Vector Suite (4-Way Parity Source of Truth) -/

structure GoldenVector where
  id : String
  category : String
  description : String
  cert : CostCert
  expectedAccept : Bool
  expectedBound : Int
  deriving Repr

/-- Canonical 20-vector golden suite covering CC1–CC5, Effect Purity, and BUG1a–BUG5 rejections. -/
def goldenVectors : List GoldenVector :=
  [ { id := "GV-01-farkas-linear-ok"
      category := "farkas_linear"
      description := "Valid pure-integer Farkas linear certificate (2x + 3y <= 35)"
      cert := witnessFarkasLinear
      expectedAccept := true
      expectedBound := 35 },
    { id := "GV-02-farkas-neg-lam-bug1a"
      category := "farkas_linear"
      description := "BUG1a/ATK-01: Negative Farkas multiplier lam=-1 must be rejected"
      cert := { payload := .farkasLinear [[1]] [0] [-1] [-1] 0
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 0 },
    { id := "GV-03-farkas-equality-mismatch"
      category := "farkas_linear"
      description := "Farkas A^T lam != objective mismatch must be rejected"
      cert := { payload := .farkasLinear [[1, 0], [0, 1]] [10, 5] [1, 1] [2, 1] 15
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 15 },
    { id := "GV-04-overshoot-stride-exact-cc1"
      category := "overshoot_affine"
      description := "CC1: Strided loop i0=0, n=7, k=3 exact ceiling bound = 3"
      cert := witnessOvershootAffine
      expectedAccept := true
      expectedBound := 3 },
    { id := "GV-05-overshoot-naive-floor-bug1b"
      category := "overshoot_affine"
      description := "BUG1b/ATK-02: Naive floor bound 2 < 3 for i0=0, n=7, k=3 rejected"
      cert := { payload := .overshootAffine 0 7 3 1 32 false false 0 0 2
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 3 },
    { id := "GV-06-overshoot-u32-nowrap-ok"
      category := "overshoot_affine"
      description := "CC4a: uint32 loop i0=10, n=1000, k=7, stepCost=3 under NO_WRAP"
      cert := { payload := .overshootAffine 10 1000 7 3 32 false false 0 0 426
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := true
      expectedBound := 426 },
    { id := "GV-07-overshoot-u32-wrap-bug4"
      category := "overshoot_affine"
      description := "BUG4/ATK-05: uint32 wraparound n=4294967294, k=3 violates NO_WRAP"
      cert := { payload := .overshootAffine 0 4294967294 3 1 32 false false 0 0 1431655765
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 1431655765 },
    { id := "GV-08-overshoot-i32-overflow-atk06"
      category := "overshoot_affine"
      description := "ATK-06: Signed int32 overflow n=2147483647, k=1 violates signed NO_WRAP"
      cert := { payload := .overshootAffine 0 2147483647 1 1 32 true false 0 0 2147483647
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 2147483647 },
    { id := "GV-09-cfgkat-early-break-ok-cc4b"
      category := "overshoot_affine"
      description := "CC4b: Valid CFGKAT early break with non-negative breakPotential=10"
      cert := witnessOvershootWithBreak
      expectedAccept := true
      expectedBound := 55 },
    { id := "GV-10-cfgkat-neg-break-atk10"
      category := "overshoot_affine"
      description := "ATK-10: CFGKAT early break with negative breakPotential=-3 rejected"
      cert := { payload := .overshootAffine 0 100 4 2 64 false true (-3) 5 55
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 55 },
    { id := "GV-11-deg2-triangular-exact-cc2a"
      category := "degree2_triangular"
      description := "CC2a: Degree-2 triangular nested loop n=16 exact cost 120 (half of 256)"
      cert := witnessDegree2Triangular
      expectedAccept := true
      expectedBound := 120 },
    { id := "GV-12-deg2-wrong-scale-reject"
      category := "degree2_triangular"
      description := "Degree-2 triangular certificate with wrong scale=1 rejected"
      cert := { payload := .degree2Triangular 16 1 1 120
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 120 },
    { id := "GV-13-twophase-lex-ok-cc2b"
      category := "two_phase"
      description := "CC2b: 2-phase ascend/descend loop x0=0, N=10, flipCost=1 exact bound 21"
      cert := witnessTwoPhase
      expectedAccept := true
      expectedBound := 21 },
    { id := "GV-14-twophase-oscillation-bug2"
      category := "two_phase"
      description := "BUG2/ATK-03: Cyclic 2-phase oscillation missing cross-phase drop rejected"
      cert := { payload := .twoPhase 0 10 1 1 0 1 9 true 1 9 20
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 20 },
    { id := "GV-15-halving-log2-ok-cc3"
      category := "halving_log"
      description := "CC3: Pure-integer halving loop v0=1024, d=2 exact bound 11"
      cert := witnessHalvingLog
      expectedAccept := true
      expectedBound := 11 },
    { id := "GV-16-halving-zero-guard-bug3"
      category := "halving_log"
      description := "BUG3/ATK-04a: Halving loop without v>=1 guard (guardMin=0) rejected"
      cert := { payload := .halvingLog 16 2 1 0 false 16 5
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 5 },
    { id := "GV-17-halving-signed-neg1-bug3"
      category := "halving_log"
      description := "BUG3/ATK-04b: Signed arithmetic right-shift on -1 rejected"
      cert := { payload := .halvingLog 1 2 1 1 true (-1) 1
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 1 },
    { id := "GV-18-corefi-diamond-dag-ok-cc5"
      category := "corefi_pipeline"
      description := "CC5: CoreFi 4-node diamond drop-on-full DAG exact critical-path WCET 52"
      cert := witnessCoreFiPipeline
      expectedAccept := true
      expectedBound := 52 },
    { id := "GV-19-corefi-cyclic-bug5"
      category := "corefi_pipeline"
      description := "BUG5/ATK-07: Cyclic 2-node CoreFi channel graph rejected"
      cert := { payload := .coreFiPipeline
                  2
                  [10, 10]
                  [ { src := 0, dst := 1, capacity := 4, sendCost := 1 },
                    { src := 1, dst := 0, capacity := 4, sendCost := 1 } ]
                  [0, 1]
                  [10, 21]
                  21
                effects := pureEffects
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 21 },
    { id := "GV-20-effect-purity-heap-alloc-atk08"
      category := "overshoot_affine"
      description := "ATK-08: Valid loop with hidden heap allocation rejected under zero_alloc policy"
      cert := { payload := .overshootAffine 0 10 1 1 64 false false 0 0 10
                effects := { hasHeapAlloc := true
                             hasThrow := false
                             hasIndirectCall := false
                             hasUnboundedRecursion := false }
                policy := strictRealtimePolicy }
      expectedAccept := false
      expectedBound := 10 } ]

/-- Verify inside the Lean kernel that every golden vector matches `checkCert` and `exactComputedBound`! -/
theorem goldenVectors_self_consistent :
    goldenVectors.all (fun gv =>
      (checkCert gv.cert == gv.expectedAccept) &&
      intEqBool (exactComputedBound gv.cert.payload) gv.expectedBound) = true := by
  rfl

end CostCert
