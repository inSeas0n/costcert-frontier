import CertificateCheckerAndSoundness

/-!
# The Theorems of CostCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `List`, `BitVec`).
- Each theorem `example` restates all 28 audited headline theorems across the five-module
  `CostCert` proof tower (`CC1`–`CC5`, `BUG1a`–`BUG5`, `DRed`, Effect Purity, and Master Soundness)
  with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Classical.choice, Quot.sound}` (`6` zero-axiom,
  `4` `[propext]`-only, `18` `[propext, Classical.choice, Quot.sound]`; `0` `sorryAx`,
  `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open CostCert

namespace CostCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example : tZero = (0 : Nat) := rfl
example (a b : Cost) : tJoin a b = max a b := rfl
example (a b : Cost) : tSeq a b = a + b := rfl

example (c : Cost) :
    exitOverhead c .normal = 0 ∧
    exitOverhead c .broke = c ∧
    exitOverhead c .returned = c :=
  ⟨rfl, rfl, rfl⟩

example (c : Cost) (c1 c2 : StructuredCmd) :
    staticCmdBound .skip = tZero ∧
    staticCmdBound (.tick c) = c ∧
    staticCmdBound (.seq c1 c2) = tSeq (staticCmdBound c1) (staticCmdBound c2) ∧
    staticCmdBound (.ite c1 c2) = tJoin (staticCmdBound c1) (staticCmdBound c2) ∧
    staticCmdBound (.call c) = c :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (v : List Int) : dotInt [] v = 0 := rfl
example (a b : Int) (as bs : List Int) :
    dotInt (a :: as) (b :: bs) = a * b + dotInt as bs := rfl

example (v : List Int) : vecAdd [] v = [] := rfl
example (a b : Int) (as bs : List Int) :
    vecAdd (a :: as) (b :: bs) = (a + b) :: vecAdd as bs := rfl

example (s : Int) : vecScale s [] = [] := rfl
example (s a : Int) (as : List Int) :
    vecScale s (a :: as) = (s * a) :: vecScale s as := rfl

example : vecZero 0 = [] := rfl
example (n : Nat) : vecZero (n + 1) = 0 :: vecZero n := rfl

example (dim : Nat) (lam : List Int) : matTransposeMul dim [] lam = vecZero dim := rfl
example (dim : Nat) (row : List Int) (rows : List (List Int)) (l : Int) (ls : List Int) :
    matTransposeMul dim (row :: rows) (l :: ls) =
      vecAdd (vecScale l row) (matTransposeMul dim rows ls) := rfl

example : allNonneg [] = true := rfl
example (l : Int) (ls : List Int) :
    allNonneg (l :: ls) = (decide (0 ≤ l) && allNonneg ls) := rfl

example (dim : Nat) : allRowsDim dim [] = true := rfl
example (dim : Nat) (r : List Int) (rs : List (List Int)) :
    allRowsDim dim (r :: rs) = ((r.length == dim) && allRowsDim dim rs) := rfl

example (a b : Int) : intEqBool a b = (decide (a ≤ b) && decide (b ≤ a)) := rfl

example (rows : List (List Int)) (rhs lam obj : List Int) (bound : Int) :
    checkFarkasLe rows rhs lam obj bound =
      ((rows.length == rhs.length) &&
       (rows.length == lam.length) &&
       allRowsDim obj.length rows &&
       allNonneg lam &&
       listIntEq (matTransposeMul obj.length rows lam) obj &&
       decide (dotInt lam rhs ≤ bound)) := rfl

example (cStep n i k : Int) :
    overshootPsi cStep n i k = cStep * (n - i + k - 1) := rfl

example (i0 n stride stepCost : Nat) :
    overshootAffineBound i0 n stride stepCost =
      (if i0 < n ∧ 1 ≤ stride then ((n - i0 + stride - 1) / stride) * stepCost else 0) := rfl

example (n i j : Int) :
    triTwoPhi n i j = n * (n - 1) - i * (i - 1) - 2 * j := rfl

example (n stepCost : Nat) :
    triangularBound n stepCost = (n * (n - 1) / 2) * stepCost := rfl

example (c0 c1 cFlip limitN phase : Nat) (x : Int) :
    twoPhasePhi c0 c1 cFlip limitN phase x =
      (if phase == 0 then
        (c0 : Int) * ((limitN : Int) - x) + (cFlip : Int) + (c1 : Int) * (limitN : Int)
      else
        (c1 : Int) * x) := rfl

example (x0 limitN c0 c1 cFlip : Nat) :
    twoPhaseBound x0 limitN c0 c1 cFlip = (limitN - x0) * c0 + cFlip + limitN * c1 := rfl

example (phi0AtFlip phi1AtFlip : Int) (flipCost : Nat)
    (reverseFlipAllowed : Bool) (phi1AtRevFlip phi0AtRevFlip : Int) :
    checkCrossPhaseMono phi0AtFlip phi1AtFlip flipCost reverseFlipAllowed phi1AtRevFlip phi0AtRevFlip =
      (decide (0 ≤ phi1AtFlip) &&
       decide (phi1AtFlip + (flipCost : Int) ≤ phi0AtFlip) &&
       if reverseFlipAllowed then
         decide (0 ≤ phi0AtRevFlip) &&
         decide (phi0AtRevFlip + (flipCost : Int) ≤ phi1AtRevFlip) &&
         decide (phi1AtFlip + phi0AtRevFlip < phi0AtFlip + phi1AtRevFlip)
       else
         true) := rfl

example (d v : Nat) : divSteps d v = divStepsAux v d v := rfl
example (d v0 stepCost : Nat) : halvingBound d v0 stepCost = divSteps d v0 * stepCost := rfl

example (divisor : Nat) (guardMin : Int) (isSignedShift : Bool) (initialSignedVal : Int) :
    checkHalvingGuard divisor guardMin isSignedShift initialSignedVal =
      (decide (2 ≤ divisor) &&
       decide (1 ≤ guardMin) &&
       !(isSignedShift && decide (initialSignedVal < 0))) := rfl

example (bitwidth : Nat) (isSigned : Bool) (n stride : Nat) :
    checkNoWrap bitwidth isSigned n stride =
      (if bitwidth == 0 then
        true
      else if bitwidth == 32 || bitwidth == 64 then
        if isSigned then
          decide (n + stride ≤ 2 ^ (bitwidth - 1) - 1)
        else
          decide (n + stride ≤ 2 ^ bitwidth - 1)
      else
        false) := rfl

example (n : Nat) : getNat [] n = 0 := rfl
example (x : Nat) (xs : List Nat) : getNat (x :: xs) 0 = x := rfl
example (x : Nat) (xs : List Nat) (n : Nat) : getNat (x :: xs) (n + 1) = getNat xs n := rfl

example (numNodes : Nat) (channels : List Channel) (ranks : List Nat) :
    checkDagRanks numNodes channels ranks =
      (decide (1 ≤ numNodes) &&
       (ranks.length == numNodes) &&
       checkChannelsDag numNodes ranks channels) := rfl

example (numNodes : Nat) (nodeWcets : List Nat) (channels : List Channel)
    (ranks latencies : List Nat) (claimedBound : Nat) :
    checkCoreFiCert numNodes nodeWcets channels ranks latencies claimedBound =
      (checkDagRanks numNodes channels ranks &&
       (nodeWcets.length == numNodes) &&
       (latencies.length == numNodes) &&
       checkNodeLatenciesAux claimedBound nodeWcets latencies &&
       checkEdgeLatencies nodeWcets latencies channels) := rfl

example (a b : EffectFlags) :
    effectUnion a b =
      { hasHeapAlloc := a.hasHeapAlloc || b.hasHeapAlloc
        hasThrow := a.hasThrow || b.hasThrow
        hasIndirectCall := a.hasIndirectCall || b.hasIndirectCall
        hasUnboundedRecursion := a.hasUnboundedRecursion || b.hasUnboundedRecursion } := rfl

example (flags : EffectFlags) (policy : EffectPolicy) :
    checkEffectPurity flags policy =
      ((!(policy.requireZeroAlloc && flags.hasHeapAlloc)) &&
       (!(policy.requireNoThrow && flags.hasThrow)) &&
       (!(policy.requireNoIndirectCall && flags.hasIndirectCall)) &&
       (!(policy.requireNoUnboundedRecursion && flags.hasUnboundedRecursion))) := rfl

example (cert : CostCert.CostCert) :
    checkCert cert = (checkEffectPurity cert.effects cert.policy && checkPayload cert.payload) := rfl

/-! ## Theorem Family 1: Tropical `(max, +)` Semiring, Scaled Potential & CFGKAT Early-Exit (`CC4b`) -/

example (a b c : Cost) :
    tSeq a (tJoin b c) = tJoin (tSeq a b) (tSeq a c) :=
  tSeq_tJoin_distrib_left a b c

example (phiInit phiBreak cSpent cExit : Int)
    (hNonnegBreak : 0 ≤ phiBreak)
    (hSpent : cSpent ≤ phiInit - phiBreak) :
    cSpent + cExit ≤ phiInit + cExit :=
  cfgkat_early_exit_absorption phiInit phiBreak cSpent cExit hNonnegBreak hSpent

example {σ : Type}
    {step : σ → σ → Prop}
    {guard breakCond inv : σ → Prop}
    {stepCost breakExitCost D : Nat}
    (Ψ : σ → Int)
    (hInvStep : ∀ s s', inv s → guard s → ¬ breakCond s → step s s' → inv s')
    (hNonnegExit : ∀ s, inv s → ¬ guard s → 0 ≤ Ψ s)
    (hNonnegBreak : ∀ s, inv s → guard s → breakCond s → 0 ≤ Ψ s)
    (hDrop : ∀ s s', inv s → guard s → ¬ breakCond s → step s s' →
      Ψ s' + (D : Int) * (stepCost : Int) ≤ Ψ s)
    {s0 sf : σ} {st : ExitStatus} {totalCost : Cost}
    (hExec : WhileExec step guard breakCond stepCost breakExitCost s0 sf st totalCost)
    (hInv0 : inv s0) :
    (D : Int) * (totalCost : Int) ≤ Ψ s0 + (D : Int) * (exitOverhead breakExitCost st : Int) :=
  while_scaled_potential_sound Ψ hInvStep hNonnegExit hNonnegBreak hDrop hExec hInv0

example {D totalCost : Nat} {psi0 : Int}
    (hD : 1 ≤ D)
    (hNonneg : 0 ≤ psi0)
    (hLe : (D : Int) * (totalCost : Int) ≤ psi0) :
    totalCost ≤ psi0.toNat / D :=
  scaled_bound_div_nat hD hNonneg hLe

example {cmd : StructuredCmd} {k : Cost} (h : EvalCmd cmd k) :
    k ≤ staticCmdBound cmd :=
  evalCmd_le_staticCmdBound h

/-! ## Theorem Family 2: Pure-Integer Farkas, Overshoot Ceiling (`CC1`), Degree-2 (`CC2a`) & 2-Phase (`CC2b`) -/

example (rows : List (List Int)) (rhs lam obj : List Int) (bound : Int)
    (hCheck : checkFarkasLe rows rhs lam obj bound = true)
    (x : List Int)
    (hSat : SatisfiesLinear rows rhs x) :
    dotInt obj x ≤ bound :=
  farkas_integer_sound rows rhs lam obj bound hCheck x hSat

example (rows : List (List Int)) (rhs : List Int) (l : Int) (ls obj : List Int) (bound : Int)
    (hNeg : l < 0) :
    checkFarkasLe rows rhs (l :: ls) obj bound = false :=
  farkas_rejects_negative_multiplier rows rhs l ls obj bound hNeg

example {n stride stepCost breakExitCost i0 sf : Nat}
    {breakCond : Nat → Prop} {st : ExitStatus} {totalCost : Cost}
    (hStride : 1 ≤ stride)
    (hExec : StridedExec n stride stepCost breakExitCost breakCond i0 sf st totalCost) :
    totalCost ≤ overshootAffineBound i0 n stride stepCost + exitOverhead breakExitCost st :=
  overshoot_affine_exec_sound hStride hExec

example : overshootAffineBound 0 7 3 1 = 3 ∧ 7 / 3 < overshootAffineBound 0 7 3 1 :=
  overshoot_stride_bug1b_exact

example {n stepCost : Nat} {totalCost : Cost}
    (hn : 1 ≤ n)
    (hExec : TriExec n stepCost 0 0 totalCost) :
    totalCost ≤ triangularBound n stepCost :=
  triangular_exec_sound hn hExec

example (c0 c1 cFlip limitN : Nat) :
    twoPhasePhi c0 c1 cFlip limitN 0 (limitN : Int) -
    twoPhasePhi c0 c1 cFlip limitN 1 (limitN : Int) = (cFlip : Int) :=
  twoPhase_flip_mono c0 c1 cFlip limitN

example {limitN c0 c1 cFlip x0 : Nat} {totalCost : Cost}
    (hLe : x0 ≤ limitN)
    (hExec : TwoPhaseExec limitN c0 c1 cFlip 0 x0 totalCost) :
    totalCost ≤ twoPhaseBound x0 limitN c0 c1 cFlip :=
  twoPhase_exec_sound hLe hExec

example : checkCrossPhaseMono 1 9 0 true 1 9 = false :=
  checkCrossPhaseMono_rejects_bug2

/-! ## Theorem Family 3: Pure-Integer Multiplicative Halving (`CC3`) & `BitVec 32`/`64` `NO_WRAP` (`CC4a`) -/

example {d stepCost v0 : Nat} {totalCost : Cost}
    (hd : 2 ≤ d)
    (hExec : HalvingExec d stepCost v0 totalCost) :
    totalCost ≤ halvingBound d v0 stepCost :=
  halving_exec_sound hd hExec

example : BitVec.sshiftRight (BitVec.ofInt 32 (-1)) 1 = BitVec.ofInt 32 (-1) :=
  signed_ashr32_neg_one_fixed_point

example : BitVec.sshiftRight (BitVec.ofInt 64 (-1)) 1 = BitVec.ofInt 64 (-1) :=
  signed_ashr64_neg_one_fixed_point

example (i n k : BitVec 32)
    (hkPos : 0 < k.toNat)
    (hiLt : i.toNat < n.toNat)
    (hNoWrap : n.toNat + k.toNat ≤ 2 ^ 32 - 1) :
    (i + k).toNat = i.toNat + k.toNat ∧ i.toNat < (i + k).toNat :=
  bitvec32_unsigned_nowrap_add i n k hkPos hiLt hNoWrap

example {w : Nat} (hw : 1 ≤ w) (i k : BitVec w)
    (hLow : -(2 ^ (w - 1) : Int) ≤ i.toInt + k.toInt)
    (hHigh : i.toInt + k.toInt ≤ (2 ^ (w - 1) : Int) - 1) :
    (i + k).toInt = i.toInt + k.toInt :=
  bitvec_signed_nowrap_add hw i k hLow hHigh

example :
    let i : BitVec 32 := BitVec.ofNat 32 4294967293
    let k : BitVec 32 := BitVec.ofNat 32 3
    let n : BitVec 32 := BitVec.ofNat 32 4294967294
    i.toNat < n.toNat ∧
    (i + k).toNat < i.toNat ∧
    (i + k).toNat < n.toNat ∧
    checkNoWrap 32 false n.toNat k.toNat = false :=
  bitvec32_wraparound_bug4_witness

example {w stepCost breakExitCost : Nat}
    {n stride i0 sf : BitVec w}
    {breakCond : BitVec w → Prop}
    {st : ExitStatus} {totalCost : Cost}
    (hStride : 1 ≤ stride.toNat)
    (hNoWrap : n.toNat + stride.toNat ≤ 2 ^ w - 1)
    (hExec : BitVecStridedExec w n stride stepCost breakExitCost breakCond i0 sf st totalCost) :
    totalCost ≤ overshootAffineBound i0.toNat n.toNat stride.toNat stepCost +
                exitOverhead breakExitCost st :=
  bitvec_nowrap_strided_exec_sound hStride hNoWrap hExec

/-! ## Theorem Family 4: CoreFi Acyclic DAG Deadlock Freedom, Critical-Path WCET, `DRed` & Effect Purity (`CC5`) -/

example (rb : RingBuf) :
    rb.pushDrop.count ≤ rb.capacity ∧ rb.pushDrop.capacity = rb.capacity :=
  ringBuf_pushDrop_preserves_cap rb

example {numNodes : Nat} {channels : List Channel} {ranks : List Nat}
    (hCheck : checkDagRanks numNodes channels ranks = true) :
    ∀ u : Nat, ¬ NonEmptyEdgePath channels u u :=
  corefi_dag_acyclic_deadlock_free hCheck

example {numNodes : Nat} {nodeWcets : List Nat} {channels : List Channel}
    {ranks latencies : List Nat} {claimedBound : Nat}
    (hCheck : checkCoreFiCert numNodes nodeWcets channels ranks latencies claimedBound = true) :
    (∀ u, ¬ NonEmptyEdgePath channels u u) ∧
    (∀ u v lat, PipelinePath nodeWcets channels u v lat → lat ≤ claimedBound) :=
  corefi_critical_path_sound hCheck

example {edges : List (Nat × Nat)} {dirty certValid : Nat → Bool}
    (hDRed : DRedSound edges dirty certValid)
    {caller seed : Nat}
    (hDep : DependsOn edges caller seed)
    (hDirty : dirty seed = true) :
    certValid caller = false :=
  dred_invalidation_sound hDRed hDep hDirty

example {edges : List (Nat × Nat)} {dirty cleanMask : Nat → Bool}
    (hDisjoint : ∀ u, dirty u = true → cleanMask u = false)
    (hClosed : ∀ u v, CallsEdge edges u v → cleanMask u = true → cleanMask v = true) :
    DRedSound edges dirty cleanMask :=
  dred_clean_subtree_preserved hDisjoint hClosed

example (a b : EffectFlags) (policy : EffectPolicy)
    (ha : checkEffectPurity a policy = true)
    (hb : checkEffectPurity b policy = true) :
    checkEffectPurity (effectUnion a b) policy = true :=
  effect_purity_compose a b policy ha hb

/-! ## Theorem Family 5: Master Soundness & Golden-Vector Kernel Self-Consistency -/

example (cert : CostCert.CostCert) (hOk : checkCert cert = true) :
    EffectPurityValid cert.effects cert.policy ∧ PayloadSound cert.payload :=
  master_checkCert_sound cert hOk

example :
    goldenVectors.all (fun gv =>
      (checkCert gv.cert == gv.expectedAccept) &&
      intEqBool (exactComputedBound gv.cert.payload) gv.expectedBound) = true :=
  goldenVectors_self_consistent

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Classical.choice, Quot.sound}`, `0 sorryAx`) -/

/-- info: 'CostCert.tSeq_tJoin_distrib_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.tSeq_tJoin_distrib_left

/-- info: 'CostCert.cfgkat_early_exit_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.cfgkat_early_exit_absorption

/-- info: 'CostCert.while_scaled_potential_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.while_scaled_potential_sound

/-- info: 'CostCert.scaled_bound_div_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.scaled_bound_div_nat

/-- info: 'CostCert.evalCmd_le_staticCmdBound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.evalCmd_le_staticCmdBound

/-- info: 'CostCert.farkas_integer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.farkas_integer_sound

/-- info: 'CostCert.farkas_rejects_negative_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.farkas_rejects_negative_multiplier

/-- info: 'CostCert.overshoot_affine_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.overshoot_affine_exec_sound

/-- info: 'CostCert.overshoot_stride_bug1b_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.overshoot_stride_bug1b_exact

/-- info: 'CostCert.triangular_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.triangular_exec_sound

/-- info: 'CostCert.twoPhase_flip_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.twoPhase_flip_mono

/-- info: 'CostCert.twoPhase_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.twoPhase_exec_sound

/-- info: 'CostCert.checkCrossPhaseMono_rejects_bug2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.checkCrossPhaseMono_rejects_bug2

/-- info: 'CostCert.halving_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.halving_exec_sound

/-- info: 'CostCert.signed_ashr32_neg_one_fixed_point' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.signed_ashr32_neg_one_fixed_point

/-- info: 'CostCert.signed_ashr64_neg_one_fixed_point' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.signed_ashr64_neg_one_fixed_point

/-- info: 'CostCert.bitvec32_unsigned_nowrap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.bitvec32_unsigned_nowrap_add

/-- info: 'CostCert.bitvec_signed_nowrap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.bitvec_signed_nowrap_add

/-- info: 'CostCert.bitvec32_wraparound_bug4_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.bitvec32_wraparound_bug4_witness

/-- info: 'CostCert.bitvec_nowrap_strided_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.bitvec_nowrap_strided_exec_sound

/-- info: 'CostCert.ringBuf_pushDrop_preserves_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.ringBuf_pushDrop_preserves_cap

/-- info: 'CostCert.corefi_dag_acyclic_deadlock_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.corefi_dag_acyclic_deadlock_free

/-- info: 'CostCert.corefi_critical_path_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.corefi_critical_path_sound

/-- info: 'CostCert.dred_invalidation_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.dred_invalidation_sound

/-- info: 'CostCert.dred_clean_subtree_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.dred_clean_subtree_preserved

/-- info: 'CostCert.effect_purity_compose' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.effect_purity_compose

/-- info: 'CostCert.master_checkCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.master_checkCert_sound

/-- info: 'CostCert.goldenVectors_self_consistent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CostCert.goldenVectors_self_consistent

end CostCert.Challenge
