/-
  CostCert v1.0.0 — Module 3: Pure-Integer Multiplicative-Halving / Logarithmic
  Potential (CC3 / BUG3) & Fixed-Width BitVec 32/64 NO_WRAP Bridge (CC4a / BUG4).

  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind,
  0 floats, 0 Real.log.
-/
import FarkasIntegerChecker

namespace CostCert

/-! ### 1. Pure-Integer Multiplicative-Halving / Logarithmic Potential (`CC3`) -/

/--
  Structural-fuel helper for pure-integer logarithmic iteration count.
  Terminates in `⌊log_d v⌋ + 1` steps as soon as `v = 0` and reduces cleanly by `rfl`.
-/
def divStepsAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, d, v =>
      if 2 ≤ d ∧ 0 < v then
        1 + divStepsAux fuel d (v / d)
      else
        0

/--
  Pure-integer logarithmic iteration count `divSteps d v`:
  counts integer divisions by `d ≥ 2` needed to reach `0` (for `d = 2`, equals `⌊log₂ v⌋ + 1` for `v ≥ 1`).
-/
def divSteps (d v : Nat) : Nat := divStepsAux v d v

/-- Binary bit-length (`⌊log₂ v⌋ + 1` for `v ≥ 1`, `0` for `v = 0`). -/
def bitLen (v : Nat) : Nat := divSteps 2 v

/-- Exact halving/logarithmic WCET bound `divSteps d v0 * stepCost`. -/
def halvingBound (d v0 stepCost : Nat) : Nat :=
  divSteps d v0 * stepCost

/-- Pure-integer inductive invariant step (`CC3`): `d * vNext ≤ v ∧ v ≥ 1 ∧ powDK * v ≤ v0`. -/
theorem halving_invariant_step
    {d v vNext v0 powDK : Nat}
    (hv : 1 ≤ v)
    (hShrink : d * vNext ≤ v)
    (hInv : powDK * v ≤ v0) :
    (d * powDK) * vNext ≤ v0 ∧ powDK ≤ v0 := by
  have h1 : powDK * (d * vNext) ≤ powDK * v := Nat.mul_le_mul_left powDK hShrink
  have hComm : (d * powDK) * vNext = powDK * (d * vNext) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  have h2 : powDK * 1 ≤ powDK * v := Nat.mul_le_mul_left powDK hv
  rw [Nat.mul_one] at h2
  exact ⟨by omega, by omega⟩

/-- Key pure-integer helper: for `d ≥ 2` and `v ≤ fuel`, `v < d ^ (divStepsAux fuel d v)`. -/
theorem lt_pow_divStepsAux (d : Nat) (hd : 2 ≤ d) :
    ∀ fuel v : Nat, v ≤ fuel → v < d ^ (divStepsAux fuel d v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    have hv0 : v = 0 := by omega
    subst hv0
    simp [divStepsAux]
  | succ f ih =>
    intro v hvLe
    by_cases hvPos : 0 < v
    · have hLt : v / d < v := Nat.div_lt_self hvPos (by omega)
      have hRec := ih (v / d) (by omega)
      have hCond : 2 ≤ d ∧ 0 < v := ⟨hd, hvPos⟩
      have hUnfold : divStepsAux (f + 1) d v = 1 + divStepsAux f d (v / d) := by
        simp [divStepsAux, hCond]
      rw [hUnfold, Nat.add_comm, Nat.pow_succ]
      have hDivMod : v = d * (v / d) + v % d := (Nat.div_add_mod v d).symm
      have hMod : v % d < d := Nat.mod_lt v (by omega)
      have hMulLe : (v / d + 1) * d ≤ d ^ divStepsAux f d (v / d) * d :=
        Nat.mul_le_mul_right d hRec
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / d) d] at hMulLe
      omega
    · have hv0 : v = 0 := by omega
      subst hv0
      simp [divStepsAux]

/-- Key pure-integer inequality: for `d ≥ 2`, `v < d ^ (divSteps d v)`. -/
theorem lt_pow_divSteps (d : Nat) (hd : 2 ≤ d) (v : Nat) : v < d ^ (divSteps d v) :=
  lt_pow_divStepsAux d hd v v (Nat.le_refl v)

/-- Converse exponent bound: if `d ^ k ≤ v0` with `d ≥ 2`, then `k < divSteps d v0`. -/
theorem pow_le_implies_lt_divSteps {d k v0 : Nat}
    (hd : 2 ≤ d) (hPow : d ^ k ≤ v0) : k < divSteps d v0 := by
  have hStrict : d ^ k < d ^ (divSteps d v0) := Nat.lt_of_le_of_lt hPow (lt_pow_divSteps d hd v0)
  by_cases hCmp : k < divSteps d v0
  · exact hCmp
  · have hGe : divSteps d v0 ≤ k := by omega
    have hMono : d ^ (divSteps d v0) ≤ d ^ k := Nat.pow_le_pow_right (by omega) hGe
    omega

/-- Concrete big-step execution for a multiplicative-halving loop (`v ≥ 1`, `d * v' ≤ v`). -/
inductive HalvingExec (d stepCost : Nat) : Nat → Cost → Prop where
  | done : HalvingExec d stepCost 0 0
  | step {v v' : Nat} {c : Cost} :
      1 ≤ v →
      d * v' ≤ v →
      HalvingExec d stepCost v' c →
      HalvingExec d stepCost v (stepCost + c)

theorem halving_exec_iters_pow
    {d stepCost v : Nat} {totalCost : Cost}
    (hExec : HalvingExec d stepCost v totalCost) :
    ∃ iters : Nat,
      totalCost = iters * stepCost ∧
      (iters = 0 ∨ d ^ (iters - 1) ≤ v) := by
  induction hExec with
  | done => exact ⟨0, by simp, Or.inl rfl⟩
  | @step v' vNext c' hv hShrink _ ih =>
    rcases ih with ⟨iters, hEq, hPow⟩
    refine ⟨iters + 1, ?_, Or.inr ?_⟩
    · rw [hEq, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · cases hPow with
      | inl hZero =>
        subst hZero
        simp only [Nat.add_sub_cancel, Nat.pow_zero]
        exact hv
      | inr hLe =>
        cases iters with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.pow_zero]
          exact hv
        | succ m =>
          have hSub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hSub] at hLe
          have hStepSub : m + 1 + 1 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
          rw [hStepSub, Nat.pow_succ, Nat.mul_comm]
          exact Nat.le_trans (Nat.mul_le_mul_left d hLe) hShrink

/--
  Pure-Integer Multiplicative-Halving Logarithmic Soundness (`CC3`):
  any halving execution (`d ≥ 2`, strict positive guard `v ≥ 1`) terminates with
  `totalCost ≤ divSteps d v0 * stepCost` (0 floating-point, 0 `Real.log`).
-/
theorem halving_exec_sound
    {d stepCost v0 : Nat} {totalCost : Cost}
    (hd : 2 ≤ d)
    (hExec : HalvingExec d stepCost v0 totalCost) :
    totalCost ≤ halvingBound d v0 stepCost := by
  rcases halving_exec_iters_pow hExec with ⟨iters, hEq, hPow⟩
  rw [hEq]
  unfold halvingBound
  cases hPow with
  | inl hZero =>
    subst hZero
    simp
  | inr hLe =>
    have hLt := pow_le_implies_lt_divSteps hd hLe
    have hItersLe : iters ≤ divSteps d v0 := by omega
    exact Nat.mul_le_mul_right stepCost hItersLe

/-! ### 2. Zero Fixed Point & Signed Arithmetic Right-Shift Rejection (`BUG3`) -/

/-- Without the positive guard `v ≥ 1`, `0 / 2 = 0` is a non-terminating fixed point. -/
theorem halving_zero_fixed_point : (0 : Nat) / 2 = 0 := rfl

/-- `BUG3`: 32-bit signed arithmetic right-shift on `-1` is a non-zero fixed point. -/
theorem signed_ashr32_neg_one_fixed_point :
    BitVec.sshiftRight (BitVec.ofInt 32 (-1)) 1 = BitVec.ofInt 32 (-1) := by
  decide

/-- `BUG3`: 64-bit signed arithmetic right-shift on `-1` is a non-zero fixed point. -/
theorem signed_ashr64_neg_one_fixed_point :
    BitVec.sshiftRight (BitVec.ofInt 64 (-1)) 1 = BitVec.ofInt 64 (-1) := by
  decide

/-- Decidable guard check closing `BUG3`: requires `divisor ≥ 2`, `guardMin ≥ 1`, and rejects negative signed shift. -/
def checkHalvingGuard
    (divisor : Nat) (guardMin : Int) (isSignedShift : Bool) (initialSignedVal : Int) : Bool :=
  decide (2 ≤ divisor) &&
  decide (1 ≤ guardMin) &&
  !(isSignedShift && decide (initialSignedVal < 0))

theorem checkHalvingGuard_rejects_zero_guard :
    checkHalvingGuard 2 0 false 16 = false := by rfl

theorem checkHalvingGuard_rejects_signed_neg_one :
    checkHalvingGuard 2 1 true (-1) = false := by rfl

/-! ### 3. Fixed-Width `BitVec 32` / `BitVec 64` `NO_WRAP` Bridge (`CC4a`, closing `BUG4`) -/

/--
  Decidable `NO_WRAP` side-condition checker:
  - `bitwidth == 0`: mathematical unbounded integers (no wraparound)
  - `bitwidth ∈ {32, 64}`, unsigned: `n + stride ≤ 2^W - 1`
  - `bitwidth ∈ {32, 64}`, signed:   `n + stride ≤ 2^(W-1) - 1`
  - any other bitwidth: fails closed (`false`).
-/
def checkNoWrap (bitwidth : Nat) (isSigned : Bool) (n stride : Nat) : Bool :=
  if bitwidth == 0 then
    true
  else if bitwidth == 32 || bitwidth == 64 then
    if isSigned then
      decide (n + stride ≤ 2 ^ (bitwidth - 1) - 1)
    else
      decide (n + stride ≤ 2 ^ bitwidth - 1)
  else
    false

/--
  Unsigned `BitVec w` `NO_WRAP` Addition Bridge (`CC4a`):
  when `0 < k.toNat`, `i.toNat < n.toNat`, and `n.toNat + k.toNat ≤ 2^w - 1`,
  modular addition `i + k` equals exact `Nat` addition with zero wraparound and strictly increases `i`.
-/
theorem bitvec_unsigned_nowrap_add
    {w : Nat} (i n k : BitVec w)
    (hkPos : 0 < k.toNat)
    (hiLt : i.toNat < n.toNat)
    (hNoWrap : n.toNat + k.toNat ≤ 2 ^ w - 1) :
    (i + k).toNat = i.toNat + k.toNat ∧ i.toNat < (i + k).toNat := by
  have hSumLt : i.toNat + k.toNat < 2 ^ w := by omega
  have hToNat : (i + k).toNat = (i.toNat + k.toNat) % 2 ^ w := BitVec.toNat_add i k
  rw [Nat.mod_eq_of_lt hSumLt] at hToNat
  exact ⟨hToNat, by omega⟩

/-- Specialized 32-bit unsigned `NO_WRAP` bridge (`CC4a` on `BitVec 32`). -/
theorem bitvec32_unsigned_nowrap_add
    (i n k : BitVec 32)
    (hkPos : 0 < k.toNat)
    (hiLt : i.toNat < n.toNat)
    (hNoWrap : n.toNat + k.toNat ≤ 2 ^ 32 - 1) :
    (i + k).toNat = i.toNat + k.toNat ∧ i.toNat < (i + k).toNat :=
  bitvec_unsigned_nowrap_add i n k hkPos hiLt hNoWrap

/-- Specialized 64-bit unsigned `NO_WRAP` bridge (`CC4a` on `BitVec 64`). -/
theorem bitvec64_unsigned_nowrap_add
    (i n k : BitVec 64)
    (hkPos : 0 < k.toNat)
    (hiLt : i.toNat < n.toNat)
    (hNoWrap : n.toNat + k.toNat ≤ 2 ^ 64 - 1) :
    (i + k).toNat = i.toNat + k.toNat ∧ i.toNat < (i + k).toNat :=
  bitvec_unsigned_nowrap_add i n k hkPos hiLt hNoWrap

/--
  Signed `BitVec w` `NO_WRAP` Addition Bridge (`CC4a` signed):
  if `-(2^(w-1)) ≤ i.toInt + k.toInt ≤ 2^(w-1) - 1` (for `w ≥ 1`),
  then two's-complement `BitVec` addition equals exact mathematical `Int` addition.
-/
theorem bitvec_signed_nowrap_add
    {w : Nat} (hw : 1 ≤ w) (i k : BitVec w)
    (hLow : -(2 ^ (w - 1) : Int) ≤ i.toInt + k.toInt)
    (hHigh : i.toInt + k.toInt ≤ (2 ^ (w - 1) : Int) - 1) :
    (i + k).toInt = i.toInt + k.toInt := by
  have hMod : (i + k).toInt = (i.toInt + k.toInt).bmod (2 ^ w) := BitVec.toInt_add i k
  rw [hMod]
  have hPowSplit : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have hCastHalf : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by
    rw [Int.natCast_pow]; rfl
  have hCastW : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hPowSplit, Int.natCast_mul]; rfl
  have hHalfPos : (0 : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    have : 0 < 2 ^ (w - 1) := Nat.pow_pos (by omega : 0 < 2)
    omega
  unfold Int.bmod
  dsimp only
  have hDivHalf : (((2 ^ w : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by
    omega
  rw [hDivHalf]
  by_cases hNonneg : 0 ≤ i.toInt + k.toInt
  · have hEmod : (i.toInt + k.toInt) % ((2 ^ w : Nat) : Int) = i.toInt + k.toInt :=
      Int.emod_eq_of_lt hNonneg (by omega)
    rw [hEmod]
    have hLt : i.toInt + k.toInt < ((2 ^ (w - 1) : Nat) : Int) := by omega
    simp only [hLt, ↓reduceIte]
  · have hShiftNonneg : 0 ≤ i.toInt + k.toInt + ((2 ^ w : Nat) : Int) := by omega
    have hShiftLt : i.toInt + k.toInt + ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := by omega
    have hEmod : (i.toInt + k.toInt) % ((2 ^ w : Nat) : Int) = i.toInt + k.toInt + ((2 ^ w : Nat) : Int) := by
      have hAdd := Int.add_emod_right (i.toInt + k.toInt) ((2 ^ w : Nat) : Int)
      rw [← hAdd]
      exact Int.emod_eq_of_lt hShiftNonneg hShiftLt
    rw [hEmod]
    have hNotLt : ¬ (i.toInt + k.toInt + ((2 ^ w : Nat) : Int) < ((2 ^ (w - 1) : Nat) : Int)) := by omega
    simp only [hNotLt, ↓reduceIte]
    omega

/-- Concrete `BUG4` witness: `uint32_t i = 4294967293, k = 3, n = 4294967294` wraps around to `0 < n`! -/
theorem bitvec32_wraparound_bug4_witness :
    let i : BitVec 32 := BitVec.ofNat 32 4294967293
    let k : BitVec 32 := BitVec.ofNat 32 3
    let n : BitVec 32 := BitVec.ofNat 32 4294967294
    i.toNat < n.toNat ∧
    (i + k).toNat < i.toNat ∧
    (i + k).toNat < n.toNat ∧
    checkNoWrap 32 false n.toNat k.toNat = false := by
  decide

/-- Concrete `BitVec w` strided execution with optional CFGKAT early exit. -/
abbrev BitVecStridedExec (w : Nat) (n stride : BitVec w) (stepCost breakExitCost : Nat)
    (breakCond : BitVec w → Prop) :=
  WhileExec
    (fun i i' => i' = i + stride)
    (fun i => i.toNat < n.toNat)
    breakCond
    stepCost
    breakExitCost

/--
  End-to-end `BitVec` `NO_WRAP` + Overshoot-Safe Affine Soundness (`CC1` + `CC4a` + `CC4b`):
  under `NO_WRAP` (`n.toNat + stride.toNat ≤ 2^w - 1`), any fixed-width `BitVec w` strided
  loop execution lifts faithfully to exact `Nat` `StridedExec` and obeys the exact ceiling bound.
-/
theorem bitvec_nowrap_strided_exec_sound
    {w stepCost breakExitCost : Nat}
    {n stride i0 sf : BitVec w}
    {breakCond : BitVec w → Prop}
    {st : ExitStatus} {totalCost : Cost}
    (hStride : 1 ≤ stride.toNat)
    (hNoWrap : n.toNat + stride.toNat ≤ 2 ^ w - 1)
    (hExec : BitVecStridedExec w n stride stepCost breakExitCost breakCond i0 sf st totalCost) :
    totalCost ≤ overshootAffineBound i0.toNat n.toNat stride.toNat stepCost +
                exitOverhead breakExitCost st := by
  -- Lift `BitVecStridedExec` directly into exact `Nat` `StridedExec` via `bitvec_unsigned_nowrap_add`.
  let natBreak : Nat → Prop := fun m => ∃ b : BitVec w, b.toNat = m ∧ breakCond b
  have hLift : ∀ {a b : BitVec w} {st' : ExitStatus} {c : Cost},
      BitVecStridedExec w n stride stepCost breakExitCost breakCond a b st' c →
      StridedExec n.toNat stride.toNat stepCost breakExitCost natBreak a.toNat b.toNat st' c := by
    intro a b st' c h
    induction h with
    | exitNormal hNotG => exact WhileExec.exitNormal hNotG
    | exitBreak hG hBrk => exact WhileExec.exitBreak hG ⟨_, rfl, hBrk⟩
    | exitReturn hG hBrk => exact WhileExec.exitReturn hG ⟨_, rfl, hBrk⟩
    | @iterStep s s' sf' st'' c' hG hNotBrk hStep _ ih =>
      have hNotNatBrk : ¬ natBreak s.toNat := by
        intro ⟨b', hEq, hB⟩
        have hBvEq : b' = s := BitVec.eq_of_toNat_eq hEq
        subst hBvEq
        exact hNotBrk hB
      have hExact := bitvec_unsigned_nowrap_add s n stride (by omega) hG hNoWrap
      have hStepNat : s'.toNat = s.toNat + stride.toNat := by
        rw [hStep]
        exact hExact.1
      exact WhileExec.iterStep hG hNotNatBrk hStepNat ih
  exact overshoot_affine_exec_sound hStride (hLift hExec)

end CostCert
