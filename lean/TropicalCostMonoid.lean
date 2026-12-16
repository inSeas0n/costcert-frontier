/-
  CostCert v1.0.0 — Module 1: Tropical (max, +) Cost Monoid,
  Big-Step Imperative Cost Semantics, Potential Telescoping &
  CFGKAT Early-Exit Absorption (CC4b).

  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind.
-/

namespace CostCert

/-- Quantitative WCET cost domain (tropical `(max, +)` carrier). -/
abbrev Cost := Nat

/-- Additive identity of `(max, +)` and sequential zero cost. -/
def tZero : Cost := 0

/-- Tropical addition: worst-case envelope across control-flow branches or paths. -/
def tJoin (a b : Cost) : Cost := max a b

/-- Tropical multiplication: sequential cost composition. -/
def tSeq (a b : Cost) : Cost := a + b

theorem tJoin_comm (a b : Cost) : tJoin a b = tJoin b a := by
  exact Nat.max_comm a b

theorem tJoin_assoc (a b c : Cost) : tJoin (tJoin a b) c = tJoin a (tJoin b c) := by
  exact Nat.max_assoc a b c

theorem tJoin_idem (a : Cost) : tJoin a a = a := by
  exact Nat.max_self a

theorem tJoin_zero_left (a : Cost) : tJoin tZero a = a := by
  exact Nat.zero_max a

theorem tJoin_zero_right (a : Cost) : tJoin a tZero = a := by
  exact Nat.max_zero a

theorem tSeq_assoc (a b c : Cost) : tSeq (tSeq a b) c = tSeq a (tSeq b c) := by
  exact Nat.add_assoc a b c

theorem tSeq_zero_left (a : Cost) : tSeq tZero a = a := by
  exact Nat.zero_add a

theorem tSeq_zero_right (a : Cost) : tSeq a tZero = a := by
  exact Nat.add_zero a

theorem tSeq_tJoin_distrib_left (a b c : Cost) :
    tSeq a (tJoin b c) = tJoin (tSeq a b) (tSeq a c) := by
  dsimp [tSeq, tJoin, Cost] at *; omega

theorem tSeq_tJoin_distrib_right (a b c : Cost) :
    tSeq (tJoin a b) c = tJoin (tSeq a c) (tSeq b c) := by
  dsimp [tSeq, tJoin, Cost] at *; omega

theorem tJoin_mono {a b c d : Cost} (h1 : a ≤ c) (h2 : b ≤ d) :
    tJoin a b ≤ tJoin c d := by
  dsimp [tJoin, Cost] at *; omega

theorem tSeq_mono {a b c d : Cost} (h1 : a ≤ c) (h2 : b ≤ d) :
    tSeq a b ≤ tSeq c d := by
  exact Nat.add_le_add h1 h2

/-- Non-local control-flow exit status following CFGKAT (`normal`, `break`, `return`). -/
inductive ExitStatus where
  | normal
  | broke
  | returned
  deriving DecidableEq, Repr

/-- Extra cost incurred upon non-local early exit (`break` or `return`). -/
def exitOverhead (breakExitCost : Cost) : ExitStatus → Cost
  | .normal => 0
  | .broke => breakExitCost
  | .returned => breakExitCost

/--
  Big-step operational cost semantics for a loop with transition relation `step`,
  entry guard `guard`, non-local early-exit guard `breakCond`, per-iteration cost
  `stepCost`, and early-exit cleanup cost `breakExitCost`.
-/
inductive WhileExec {σ : Type}
    (step : σ → σ → Prop)
    (guard : σ → Prop)
    (breakCond : σ → Prop)
    (stepCost : Cost)
    (breakExitCost : Cost) :
    σ → σ → ExitStatus → Cost → Prop where
  | exitNormal {s : σ} :
      ¬ guard s →
      WhileExec step guard breakCond stepCost breakExitCost s s .normal 0
  | exitBreak {s : σ} :
      guard s →
      breakCond s →
      WhileExec step guard breakCond stepCost breakExitCost s s .broke breakExitCost
  | exitReturn {s : σ} :
      guard s →
      breakCond s →
      WhileExec step guard breakCond stepCost breakExitCost s s .returned breakExitCost
  | iterStep {s s' sf : σ} {st : ExitStatus} {c : Cost} :
      guard s →
      ¬ breakCond s →
      step s s' →
      WhileExec step guard breakCond stepCost breakExitCost s' sf st c →
      WhileExec step guard breakCond stepCost breakExitCost s sf st (stepCost + c)

/--
  CFGKAT Early-Exit Absorption (`CC4b` algebraic core):
  if the remaining potential at `break`/`return` is non-negative (`0 ≤ phiBreak`),
  then early exit strictly preserves the initial potential envelope plus `cExit`.
-/
theorem cfgkat_early_exit_absorption
    (phiInit phiBreak cSpent cExit : Int)
    (hNonnegBreak : 0 ≤ phiBreak)
    (hSpent : cSpent ≤ phiInit - phiBreak) :
    cSpent + cExit ≤ phiInit + cExit := by
  omega

/--
  Scaled Potential Telescoping Induction with CFGKAT Early-Exit Absorption:
  for integer scale `D ≥ 1`, if potential `Ψ : σ → Int` is non-negative on every
  normal exit and every early-exit state, and drops by at least `D * stepCost` on
  each continuing iteration, then every terminating execution satisfies
  `D * totalCost ≤ Ψ s0 + D * exitOverhead`.
-/
theorem while_scaled_potential_sound
    {σ : Type}
    {step : σ → σ → Prop}
    {guard breakCond : σ → Prop}
    {inv : σ → Prop}
    {stepCost breakExitCost : Cost}
    {D : Nat}
    (Ψ : σ → Int)
    (hInvStep : ∀ s s', inv s → guard s → ¬ breakCond s → step s s' → inv s')
    (hNonnegExit : ∀ s, inv s → ¬ guard s → 0 ≤ Ψ s)
    (hNonnegBreak : ∀ s, inv s → guard s → breakCond s → 0 ≤ Ψ s)
    (hDrop : ∀ s s', inv s → guard s → ¬ breakCond s → step s s' →
      Ψ s' + (D : Int) * (stepCost : Int) ≤ Ψ s)
    {s0 sf : σ} {st : ExitStatus} {totalCost : Cost}
    (hExec : WhileExec step guard breakCond stepCost breakExitCost s0 sf st totalCost)
    (hInv0 : inv s0) :
    (D : Int) * (totalCost : Int) ≤ Ψ s0 + (D : Int) * (exitOverhead breakExitCost st : Int) := by
  induction hExec with
  | exitNormal hNotG =>
    have hnn := hNonnegExit _ hInv0 hNotG
    simp [exitOverhead]
    omega
  | exitBreak hG hBrk =>
    have hnn := hNonnegBreak _ hInv0 hG hBrk
    simp [exitOverhead]
    omega
  | exitReturn hG hBrk =>
    have hnn := hNonnegBreak _ hInv0 hG hBrk
    simp [exitOverhead]
    omega
  | @iterStep s s' _ _ c hG hNotBrk hStep _ ih =>
    have hInvNext := hInvStep s s' hInv0 hG hNotBrk hStep
    have hRec := ih hInvNext
    have hD := hDrop s s' hInv0 hG hNotBrk hStep
    have hAdd : ((stepCost + c : Nat) : Int) = (stepCost : Int) + (c : Int) := Int.natCast_add stepCost c
    have hMul : (D : Int) * ((stepCost + c : Nat) : Int) = (D : Int) * (stepCost : Int) + (D : Int) * (c : Int) := by
      rw [hAdd, Int.mul_add]
    omega

/-- Unscaled (`D = 1`) potential telescoping specialization for `WhileExec`. -/
theorem while_potential_sound
    {σ : Type}
    {step : σ → σ → Prop}
    {guard breakCond : σ → Prop}
    {inv : σ → Prop}
    {stepCost breakExitCost : Cost}
    (Φ : σ → Int)
    (hInvStep : ∀ s s', inv s → guard s → ¬ breakCond s → step s s' → inv s')
    (hNonnegExit : ∀ s, inv s → ¬ guard s → 0 ≤ Φ s)
    (hNonnegBreak : ∀ s, inv s → guard s → breakCond s → 0 ≤ Φ s)
    (hDrop : ∀ s s', inv s → guard s → ¬ breakCond s → step s s' →
      Φ s' + (stepCost : Int) ≤ Φ s)
    {s0 sf : σ} {st : ExitStatus} {totalCost : Cost}
    (hExec : WhileExec step guard breakCond stepCost breakExitCost s0 sf st totalCost)
    (hInv0 : inv s0) :
    (totalCost : Int) ≤ Φ s0 + (exitOverhead breakExitCost st : Int) := by
  have h := while_scaled_potential_sound (D := 1) Φ hInvStep hNonnegExit hNonnegBreak
    (by
      intro s s' hi hg hnb hs
      have hd := hDrop s s' hi hg hnb hs
      omega)
    hExec hInv0
  omega

/--
  Integer division extraction from a scaled potential inequality:
  if `D ≥ 1`, `0 ≤ psi0`, and `D * totalCost ≤ psi0`, then `totalCost ≤ psi0.toNat / D`.
-/
theorem scaled_bound_div_nat
    {D totalCost : Nat} {psi0 : Int}
    (hD : 1 ≤ D)
    (hNonneg : 0 ≤ psi0)
    (hLe : (D : Int) * (totalCost : Int) ≤ psi0) :
    totalCost ≤ psi0.toNat / D := by
  have hNat : D * totalCost ≤ psi0.toNat := by omega
  have hPos : 0 < D := by omega
  exact (Nat.le_div_iff_mul_le hPos).mpr (by rw [Nat.mul_comm]; exact hNat)

/-- Structured command syntax for tropical `(max, +)` composition (`skip`/`tick`/`seq`/`ite`/`call`). -/
inductive StructuredCmd where
  | skip
  | tick (c : Cost)
  | seq (c1 c2 : StructuredCmd)
  | ite (thenBr elseBr : StructuredCmd)
  | call (calleeBound : Cost)
  deriving DecidableEq, Repr

/-- Big-step cost relation for `StructuredCmd`. -/
inductive EvalCmd : StructuredCmd → Cost → Prop where
  | skip : EvalCmd .skip 0
  | tick (c : Cost) : EvalCmd (.tick c) c
  | seq {c1 c2 : StructuredCmd} {k1 k2 : Cost} :
      EvalCmd c1 k1 → EvalCmd c2 k2 → EvalCmd (.seq c1 c2) (tSeq k1 k2)
  | iteThen {b1 b2 : StructuredCmd} {k : Cost} :
      EvalCmd b1 k → EvalCmd (.ite b1 b2) k
  | iteElse {b1 b2 : StructuredCmd} {k : Cost} :
      EvalCmd b2 k → EvalCmd (.ite b1 b2) k
  | call {bound actual : Cost} :
      actual ≤ bound → EvalCmd (.call bound) actual

/-- Tropical `(max, +)` static WCET bound of a `StructuredCmd`. -/
def staticCmdBound : StructuredCmd → Cost
  | .skip => tZero
  | .tick c => c
  | .seq c1 c2 => tSeq (staticCmdBound c1) (staticCmdBound c2)
  | .ite b1 b2 => tJoin (staticCmdBound b1) (staticCmdBound b2)
  | .call b => b

/-- Soundness of tropical `(max, +)` composition for `StructuredCmd`. -/
theorem evalCmd_le_staticCmdBound {cmd : StructuredCmd} {k : Cost}
    (h : EvalCmd cmd k) : k ≤ staticCmdBound cmd := by
  induction h with
  | skip => exact Nat.le_refl 0
  | tick c => exact Nat.le_refl c
  | seq _ _ ih1 ih2 => exact tSeq_mono ih1 ih2
  | iteThen _ ih =>
    exact Nat.le_trans ih (Nat.le_max_left _ _)
  | iteElse _ ih =>
    exact Nat.le_trans ih (Nat.le_max_right _ _)
  | call hle => exact hle

end CostCert
