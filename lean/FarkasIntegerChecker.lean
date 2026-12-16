/-
  CostCert v1.0.0 — Module 2: Exact Pure-Integer Farkas Lemma Checker,
  Overshoot-Safe Scaled Strided Affine Ceiling Bound (CC1 / BUG1a / BUG1b),
  Degree-2 Lifted Bilinear Triangular Exact Potential (CC2a), and
  2-Phase Lexicographic Piecewise-Affine Potential with Cross-Phase Monotonicity (CC2b / BUG2).

  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind.
-/
import TropicalCostMonoid

namespace CostCert

/-! ### 1. Exact Pure-Integer Farkas Lemma Soundness -/

/-- Exact integer inner product of two vectors. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- Componentwise integer vector addition. -/
def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: vecAdd as bs

/-- Scalar multiplication of an integer vector. -/
def vecScale (s : Int) : List Int → List Int
  | [] => []
  | a :: as => (s * a) :: vecScale s as

/-- Zero integer vector of length `dim`. -/
def vecZero : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: vecZero n

/-- Exact integer matrix-transpose times multiplier vector (`A^T * lam`). -/
def matTransposeMul (dim : Nat) : List (List Int) → List Int → List Int
  | [], _ => vecZero dim
  | _, [] => vecZero dim
  | row :: rows, l :: ls => vecAdd (vecScale l row) (matTransposeMul dim rows ls)

/-- Decidable check that every integer Farkas multiplier is non-negative (`lam_j >= 0`). -/
def allNonneg : List Int → Bool
  | [] => true
  | l :: ls => decide (0 ≤ l) && allNonneg ls

/-- Decidable check that every matrix row has exact dimension `dim`. -/
def allRowsDim (dim : Nat) : List (List Int) → Bool
  | [] => true
  | r :: rs => (r.length == dim) && allRowsDim dim rs

/-- Constructive zero-axiom integer equality (avoids `Int.decEq`'s `Classical.choice`). -/
def intEqBool (a b : Int) : Bool :=
  decide (a ≤ b) && decide (b ≤ a)

theorem intEqBool_eq_true_iff (a b : Int) : intEqBool a b = true ↔ a = b := by
  unfold intEqBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩; exact Int.le_antisymm h1 h2
  · intro h; subst h; exact ⟨Int.le_refl _, Int.le_refl _⟩

/-- Structural equality on integer vectors (pure constructive, zero axioms). -/
def listIntEq : List Int → List Int → Bool
  | [], v =>
      match v with
      | [] => true
      | _ :: _ => false
  | a :: as, v =>
      match v with
      | [] => false
      | b :: bs => intEqBool a b && listIntEq as bs

theorem listIntEq_eq_true_iff (u v : List Int) : listIntEq u v = true ↔ u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [listIntEq]
    | cons _ _ => simp [listIntEq]
  | cons a as ih =>
    cases v with
    | nil => simp [listIntEq]
    | cons b bs =>
      simp only [listIntEq, Bool.and_eq_true, intEqBool_eq_true_iff, ih bs, List.cons.injEq]

/--
  Constructive decidable pure-integer Farkas certificate checker for `A x <= b |= c · x <= bound`:
  verifies exact dimensions, non-negativity `lam >= 0`, `A^T lam = c`, and `lam · b <= bound`.
-/
def checkFarkasLe
    (rows : List (List Int))
    (rhs : List Int)
    (lam : List Int)
    (obj : List Int)
    (bound : Int) : Bool :=
  let dim := obj.length
  (rows.length == rhs.length) &&
  (rows.length == lam.length) &&
  allRowsDim dim rows &&
  allNonneg lam &&
  listIntEq (matTransposeMul dim rows lam) obj &&
  decide (dotInt lam rhs ≤ bound)

/-- Proposition that integer vector `x` satisfies all linear inequalities `A x <= b`. -/
def SatisfiesLinear : List (List Int) → List Int → List Int → Prop
  | [], [], _ => True
  | row :: rows, b :: bs, x => dotInt row x ≤ b ∧ SatisfiesLinear rows bs x
  | _, _, _ => False

theorem vecZero_length (n : Nat) : (vecZero n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [vecZero, ih]

theorem vecScale_length (s : Int) (v : List Int) : (vecScale s v).length = v.length := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp [vecScale, ih]

theorem vecAdd_length (u v : List Int) (h : u.length = v.length) :
    (vecAdd u v).length = u.length := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h
  | cons _ _ ih =>
    cases v with
    | nil => simp at h
    | cons _ _ =>
      simp only [List.length_cons] at h
      simp [vecAdd, ih _ (Nat.succ.inj h)]

theorem dotInt_vecZero (n : Nat) (x : List Int) : dotInt (vecZero n) x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    cases x with
    | nil => rfl
    | cons a as => simp [vecZero, dotInt, ih as]

theorem dotInt_vecScale (s : Int) (u x : List Int) :
    dotInt (vecScale s u) x = s * dotInt u x := by
  induction u generalizing x with
  | nil => simp [vecScale, dotInt]
  | cons a as ih =>
    cases x with
    | nil => simp [vecScale, dotInt]
    | cons b bs =>
      simp only [vecScale, dotInt, ih bs]
      rw [Int.mul_add, Int.mul_assoc]

theorem dotInt_vecAdd (u v x : List Int) (huv : u.length = v.length) :
    dotInt (vecAdd u v) x = dotInt u x + dotInt v x := by
  induction u generalizing v x with
  | nil =>
    cases v with
    | nil => simp [vecAdd, dotInt]
    | cons _ _ => simp at huv
  | cons a as ih =>
    cases v with
    | nil => simp at huv
    | cons b bs =>
      simp only [List.length_cons] at huv
      cases x with
      | nil => simp [vecAdd, dotInt]
      | cons c cs =>
        simp only [vecAdd, dotInt, ih bs cs (Nat.succ.inj huv)]
        rw [Int.add_mul]
        omega

theorem matTransposeMul_length (dim : Nat) (rows : List (List Int)) (lam : List Int)
    (hLen : rows.length = lam.length) (hDim : allRowsDim dim rows = true) :
    (matTransposeMul dim rows lam).length = dim := by
  induction rows generalizing lam with
  | nil =>
    cases lam with
    | nil => exact vecZero_length dim
    | cons _ _ => simp at hLen
  | cons r rs ih =>
    cases lam with
    | nil => simp at hLen
    | cons l ls =>
      simp only [List.length_cons] at hLen
      simp only [allRowsDim, Bool.and_eq_true, beq_iff_eq] at hDim
      have hTail := ih ls (Nat.succ.inj hLen) hDim.2
      have hSc : (vecScale l r).length = dim := by
        rw [vecScale_length, hDim.1]
      simp only [matTransposeMul]
      rw [vecAdd_length _ _ (by rw [hSc, hTail]), hSc]

theorem dotInt_matTransposeMul_le
    (dim : Nat) (rows : List (List Int)) (rhs lam x : List Int)
    (hRhs : rows.length = rhs.length)
    (hLam : rows.length = lam.length)
    (hDim : allRowsDim dim rows = true)
    (hNN : allNonneg lam = true)
    (hSat : SatisfiesLinear rows rhs x) :
    dotInt (matTransposeMul dim rows lam) x ≤ dotInt lam rhs := by
  induction rows generalizing rhs lam with
  | nil =>
    cases rhs with
    | nil =>
      cases lam with
      | nil =>
        simp only [matTransposeMul, dotInt, dotInt_vecZero]
        exact Int.le_refl 0
      | cons _ _ => simp at hLam
    | cons _ _ => simp at hRhs
  | cons r rs ih =>
    cases rhs with
    | nil => simp at hRhs
    | cons b bs =>
      cases lam with
      | nil => simp at hLam
      | cons l ls =>
        simp only [List.length_cons] at hRhs hLam
        simp only [allRowsDim, Bool.and_eq_true, beq_iff_eq] at hDim
        simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hNN
        simp only [SatisfiesLinear] at hSat
        have hTail := ih bs ls (Nat.succ.inj hRhs) (Nat.succ.inj hLam) hDim.2 hNN.2 hSat.2
        have hScLen : (vecScale l r).length = (matTransposeMul dim rs ls).length := by
          rw [vecScale_length, hDim.1, matTransposeMul_length dim rs ls (Nat.succ.inj hLam) hDim.2]
        simp only [matTransposeMul, dotInt]
        rw [dotInt_vecAdd _ _ x hScLen, dotInt_vecScale]
        have hStep : l * dotInt r x ≤ l * b :=
          Int.mul_le_mul_of_nonneg_left hSat.1 hNN.1
        omega

/--
  Exact Pure-Integer Farkas Lemma Soundness Theorem:
  any certificate accepted by `checkFarkasLe` soundly certifies `c · x <= bound`
  over all integer states `x` satisfying `A x <= b`.
-/
theorem farkas_integer_sound
    (rows : List (List Int)) (rhs lam obj : List Int) (bound : Int)
    (hCheck : checkFarkasLe rows rhs lam obj bound = true)
    (x : List Int)
    (hSat : SatisfiesLinear rows rhs x) :
    dotInt obj x ≤ bound := by
  unfold checkFarkasLe at hCheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, listIntEq_eq_true_iff] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hRhs, hLam⟩, hDim⟩, hNN⟩, hEq⟩, hBound⟩
  have hMain := dotInt_matTransposeMul_le obj.length rows rhs lam x hRhs hLam hDim hNN hSat
  rw [hEq] at hMain
  omega

/-- Negative Farkas multiplier rejection (`BUG1a` fail-closed property). -/
theorem farkas_rejects_negative_multiplier
    (rows : List (List Int)) (rhs : List Int) (l : Int) (ls obj : List Int) (bound : Int)
    (hNeg : l < 0) :
    checkFarkasLe rows rhs (l :: ls) obj bound = false := by
  unfold checkFarkasLe
  have hNotNN : allNonneg (l :: ls) = false := by
    unfold allNonneg
    have hDec : decide (0 ≤ l) = false := decide_eq_false (by omega)
    simp [hDec]
  simp [hNotNN]

/-! ### 2. Overshoot-Safe Scaled Strided Affine Ceiling Bound (`CC1`, closing `BUG1a`/`BUG1b`) -/

/-- Overshoot-padded scaled integer potential `Ψ(n, i) = cStep * (n - i + k - 1)`. -/
def overshootPsi (cStep n i k : Int) : Int :=
  cStep * (n - i + k - 1)

/-- Exact overshoot-safe ceiling bound for strided loop `while (i < n) { i += k }`. -/
def overshootAffineBound (i0 n stride stepCost : Nat) : Nat :=
  if i0 < n ∧ 1 ≤ stride then
    ((n - i0 + stride - 1) / stride) * stepCost
  else
    0

theorem overshoot_psi_nonneg_pre
    (cStep n i k : Int) (hc : 1 ≤ cStep) (hk : 1 ≤ k) (hGuard : i < n) :
    0 ≤ overshootPsi cStep n i k := by
  unfold overshootPsi
  have h1 : 0 ≤ cStep := by omega
  have h2 : 0 ≤ n - i + k - 1 := by omega
  exact Int.mul_nonneg h1 h2

/-- Post-exit overshoot non-negativity: holds even when `i + k > n` (`BUG1b` closed). -/
theorem overshoot_psi_nonneg_post
    (cStep n i k : Int) (hc : 1 ≤ cStep) (hGuard : i < n) :
    0 ≤ overshootPsi cStep n (i + k) k := by
  unfold overshootPsi
  have h1 : 0 ≤ cStep := by omega
  have h2 : 0 ≤ n - (i + k) + k - 1 := by omega
  exact Int.mul_nonneg h1 h2

theorem overshoot_psi_step_drop (cStep n i k : Int) :
    overshootPsi cStep n i k - overshootPsi cStep n (i + k) k = cStep * k := by
  unfold overshootPsi
  have h : (n - i + k - 1) - (n - (i + k) + k - 1) = k := by omega
  rw [← Int.mul_sub, h]

/-- Concrete strided loop operational semantics with optional CFGKAT early exit. -/
abbrev StridedExec (n stride stepCost breakExitCost : Nat) (breakCond : Nat → Prop) :=
  WhileExec
    (fun i i' => i' = i + stride)
    (fun i => i < n)
    breakCond
    stepCost
    breakExitCost

/--
  Overshoot-Safe Strided Affine Loop Soundness (`CC1` + `CC4b`):
  every strided execution (normal exit or CFGKAT early exit) satisfies
  `totalCost ≤ overshootAffineBound i0 n stride stepCost + exitOverhead`.
-/
theorem overshoot_affine_exec_sound
    {n stride stepCost breakExitCost i0 sf : Nat}
    {breakCond : Nat → Prop} {st : ExitStatus} {totalCost : Cost}
    (hStride : 1 ≤ stride)
    (hExec : StridedExec n stride stepCost breakExitCost breakCond i0 sf st totalCost) :
    totalCost ≤ overshootAffineBound i0 n stride stepCost + exitOverhead breakExitCost st := by
  suffices hCount :
      ∃ iters : Nat,
        totalCost = iters * stepCost + exitOverhead breakExitCost st ∧
        (i0 < n → stride * iters ≤ n - i0 + stride - 1) ∧
        (¬ i0 < n → iters = 0) by
    rcases hCount with ⟨iters, hEq, hLt, hGe⟩
    by_cases hIn : i0 < n
    · have hPos : 0 < stride := by omega
      have hItersLe : iters ≤ (n - i0 + stride - 1) / stride :=
        (Nat.le_div_iff_mul_le hPos).mpr (by rw [Nat.mul_comm]; exact hLt hIn)
      have hMulLe : iters * stepCost ≤ ((n - i0 + stride - 1) / stride) * stepCost :=
        Nat.mul_le_mul_right stepCost hItersLe
      unfold overshootAffineBound
      have hCond : i0 < n ∧ 1 ≤ stride := ⟨hIn, hStride⟩
      simp only [hCond]
      rw [hEq]
      exact Nat.add_le_add_right hMulLe _
    · have hZero := hGe hIn
      unfold overshootAffineBound
      have hNotCond : ¬ (i0 < n ∧ 1 ≤ stride) := fun h => hIn h.1
      simp only [hNotCond, ↓reduceIte]
      rw [hEq, hZero, Nat.zero_mul, Nat.zero_add]
      exact Nat.le_refl _
  induction hExec with
  | exitNormal hNotG =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [exitOverhead]
    · intro hIn; exact False.elim (hNotG hIn)
    · intro _; rfl
  | exitBreak _ _ =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [exitOverhead]
    · intro _; omega
    · intro _; rfl
  | exitReturn _ _ =>
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [exitOverhead]
    · intro _; omega
    · intro _; rfl
  | @iterStep s s' _ _ _ hG _ hStep _ ih =>
    rcases ih with ⟨iters, hEq, hLt, hGe⟩
    refine ⟨iters + 1, ?_, ?_, ?_⟩
    · rw [hEq, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_comm stepCost (iters * stepCost)]
    · intro _
      by_cases hNext : s' < n
      · have hSub := hLt hNext
        have hStepEq : s' = s + stride := hStep
        rw [hStepEq] at hSub hNext
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · have hZero := hGe hNext
        rw [hZero]
        omega
    · intro hNot; exact False.elim (hNot hG)

/-- Concrete `BUG1b` closure witness: `i0 = 0, n = 7, stride = 3` gives safe bound `3 > 7 / 3 = 2`. -/
theorem overshoot_stride_bug1b_exact :
    overshootAffineBound 0 7 3 1 = 3 ∧ 7 / 3 < overshootAffineBound 0 7 3 1 := by
  decide

/-! ### 3. Degree-2 Lifted Bilinear Triangular Exact Potential (`CC2a`) -/

/-- Scaled degree-2 triangular potential `2 * Φ(n, i, j) = n*(n-1) - i*(i-1) - 2*j`. -/
def triTwoPhi (n i j : Int) : Int :=
  n * (n - 1) - i * (i - 1) - 2 * j

/-- Exact degree-2 triangular nested-loop WCET bound: `(n * (n - 1) / 2) * stepCost`. -/
def triangularBound (n stepCost : Nat) : Nat :=
  (n * (n - 1) / 2) * stepCost

/-- Helper identity: `(i + 1) * i = i * (i - 1) + 2 * i`. -/
theorem tri_step_identity (i : Int) : (i + 1) * i = i * (i - 1) + 2 * i := by
  have h1 : (i + 1) * i = i * i + i := by
    rw [Int.add_mul, Int.one_mul]
  have h2 : i * (i - 1) = i * i - i := by
    rw [Int.mul_sub, Int.mul_one]
  omega

/-- Monotonicity of `k * (k - 1)` for `0 ≤ i ≤ n`. -/
theorem tri_mono_int (i n : Int) (hi : 0 ≤ i) (hle : i ≤ n) :
    i * (i - 1) ≤ n * (n - 1) := by
  have hDiff : n * (n - 1) - i * (i - 1) = (n - i) * (n + i - 1) := by
    have h1 : n * (n - 1) = n * n - n := by rw [Int.mul_sub, Int.mul_one]
    have h2 : i * (i - 1) = i * i - i := by rw [Int.mul_sub, Int.mul_one]
    have h3 : (n - i) * (n + i - 1) = n * n - i * i - n + i := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
      have hComm : i * n = n * i := Int.mul_comm i n
      omega
    omega
  by_cases hEq : n = i
  · subst hEq; exact Int.le_refl _
  · have hPos1 : 0 ≤ n - i := by omega
    have hPos2 : 0 ≤ n + i - 1 := by omega
    have hProd := Int.mul_nonneg hPos1 hPos2
    omega

/-- Non-negativity of `triTwoPhi` on every reachable triangular loop state (`CC2a`). -/
theorem triTwoPhi_nonneg (n i j : Int)
    (hi0 : 0 ≤ i) (hin : i < n) (hj : j ≤ i) :
    0 ≤ triTwoPhi n i j := by
  unfold triTwoPhi
  have hStep : i * (i - 1) + 2 * i = (i + 1) * i := (tri_step_identity i).symm
  have hMono : (i + 1) * ((i + 1) - 1) ≤ n * (n - 1) :=
    tri_mono_int (i + 1) n (by omega) (by omega)
  have hSimp : (i + 1) - 1 = i := by omega
  rw [hSimp] at hMono
  omega

/-- Inner loop step drops `2 * Φ` by exactly `2`. -/
theorem triTwoPhi_inner_drop (n i j : Int) :
    triTwoPhi n i j - triTwoPhi n i (j + 1) = 2 := by
  unfold triTwoPhi
  omega

/-- Outer wrap `(i, i) ↦ (i + 1, 0)` conserves `2 * Φ` exactly (`drop = 0`). -/
theorem triTwoPhi_outer_wrap (n i : Int) :
    triTwoPhi n i i - triTwoPhi n (i + 1) 0 = 0 := by
  unfold triTwoPhi
  have hId := tri_step_identity i
  have hSimp : (i + 1) - 1 = i := by omega
  rw [hSimp]
  omega

/-- Concrete big-step execution for the triangular nested loop `for i < n, for j < i`. -/
inductive TriExec (n stepCost : Nat) : Nat → Nat → Cost → Prop where
  | done {i j : Nat} : i ≥ n → TriExec n stepCost i j 0
  | inner {i j : Nat} {c : Cost} :
      i < n → j < i → TriExec n stepCost i (j + 1) c → TriExec n stepCost i j (stepCost + c)
  | outerWrap {i : Nat} {c : Cost} :
      i < n → TriExec n stepCost (i + 1) 0 c → TriExec n stepCost i i c

/-- Reachable state invariant for `TriExec`. -/
def TriInv (n i j : Nat) : Prop :=
  (i < n ∧ j ≤ i) ∨ (i = n ∧ j = 0)

theorem triangular_exec_bound_aux
    {n stepCost i j : Nat} {totalCost : Cost}
    (hExec : TriExec n stepCost i j totalCost)
    (hInv : TriInv n i j) :
    ∃ iters : Nat,
      totalCost = iters * stepCost ∧
      (2 * iters : Int) ≤ triTwoPhi (n : Int) (i : Int) (j : Int) := by
  induction hExec with
  | @done i' j' hGe =>
    rcases hInv with ⟨hLt, _⟩ | ⟨hEqI, hEqJ⟩
    · omega
    · subst hEqI; subst hEqJ
      refine ⟨0, by simp, ?_⟩
      unfold triTwoPhi
      omega
  | @inner i' j' c' hLtI hLtJ _ ih =>
    have hNextInv : TriInv n i' (j' + 1) := Or.inl ⟨hLtI, by omega⟩
    rcases ih hNextInv with ⟨iters, hEq, hPhi⟩
    have hDrop := triTwoPhi_inner_drop (n : Int) (i' : Int) (j' : Int)
    refine ⟨iters + 1, ?_, ?_⟩
    · rw [hEq, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · have hCast : ((j' + 1 : Nat) : Int) = (j' : Int) + 1 := Int.natCast_add j' 1
      rw [hCast] at hPhi
      omega
  | @outerWrap i' c' hLtI _ ih =>
    have hNextInv : TriInv n (i' + 1) 0 := by
      by_cases hMore : i' + 1 < n
      · exact Or.inl ⟨hMore, Nat.zero_le _⟩
      · exact Or.inr ⟨by omega, rfl⟩
    rcases ih hNextInv with ⟨iters, hEq, hPhi⟩
    have hWrap := triTwoPhi_outer_wrap (n : Int) (i' : Int)
    have hCast : ((i' + 1 : Nat) : Int) = (i' : Int) + 1 := Int.natCast_add i' 1
    rw [hCast, Int.natCast_zero] at hPhi
    refine ⟨iters, hEq, ?_⟩
    omega

/--
  Degree-2 Triangular Nested-Loop Soundness (`CC2a`):
  starting from `(0, 0)` with `n ≥ 1`, any execution satisfies
  `totalCost ≤ (n * (n - 1) / 2) * stepCost` (exact tight quadratic bound, half of `n^2`).
-/
theorem triangular_exec_sound
    {n stepCost : Nat} {totalCost : Cost}
    (hn : 1 ≤ n)
    (hExec : TriExec n stepCost 0 0 totalCost) :
    totalCost ≤ triangularBound n stepCost := by
  have hInv0 : TriInv n 0 0 := Or.inl ⟨by omega, Nat.le_refl 0⟩
  rcases triangular_exec_bound_aux hExec hInv0 with ⟨iters, hEq, hPhi⟩
  rw [Int.natCast_zero] at hPhi
  have hPhi0 : triTwoPhi (n : Int) 0 0 = ((n * (n - 1) : Nat) : Int) := by
    unfold triTwoPhi
    have hSub : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    have hMul : ((n * (n - 1) : Nat) : Int) = (n : Int) * ((n - 1 : Nat) : Int) := Int.natCast_mul n (n - 1)
    rw [hMul, hSub]
    omega
  rw [hPhi0] at hPhi
  have hNat : 2 * iters ≤ n * (n - 1) := by omega
  have hDiv : iters ≤ n * (n - 1) / 2 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
  unfold triangularBound
  rw [hEq]
  exact Nat.mul_le_mul_right stepCost hDiv

/-! ### 4. 2-Phase Lexicographic Piecewise-Affine Potential (`CC2b`, closing `BUG2`) -/

/-- Piecewise 2-phase potential: phase 0 ascends `x -> N`, flips at `x = N`, phase 1 descends `x -> 0`. -/
def twoPhasePhi (c0 c1 cFlip limitN : Nat) (phase : Nat) (x : Int) : Int :=
  if phase == 0 then
    (c0 : Int) * ((limitN : Int) - x) + (cFlip : Int) + (c1 : Int) * (limitN : Int)
  else
    (c1 : Int) * x

/-- Exact 2-phase WCET bound starting in phase 0 at `x0 ≤ limitN`. -/
def twoPhaseBound (x0 limitN c0 c1 cFlip : Nat) : Nat :=
  (limitN - x0) * c0 + cFlip + limitN * c1

theorem twoPhase_nonneg (c0 c1 cFlip limitN phase : Nat) (x : Int)
    (hLow : 0 ≤ x) (hHigh : x ≤ (limitN : Int)) :
    0 ≤ twoPhasePhi c0 c1 cFlip limitN phase x := by
  unfold twoPhasePhi
  split
  · have h1 : 0 ≤ (c0 : Int) * ((limitN : Int) - x) := Int.mul_nonneg (Int.natCast_nonneg c0) (by omega)
    have h2 : 0 ≤ (c1 : Int) * (limitN : Int) := Int.mul_nonneg (Int.natCast_nonneg c1) (Int.natCast_nonneg limitN)
    omega
  · exact Int.mul_nonneg (Int.natCast_nonneg c1) hLow

theorem twoPhase_phase0_drop (c0 c1 cFlip limitN : Nat) (x : Int) :
    twoPhasePhi c0 c1 cFlip limitN 0 x - twoPhasePhi c0 c1 cFlip limitN 0 (x + 1) = (c0 : Int) := by
  unfold twoPhasePhi
  simp only [beq_self_eq_true, ↓reduceIte]
  have h1 : (c0 : Int) * ((limitN : Int) - x) - (c0 : Int) * ((limitN : Int) - (x + 1)) = (c0 : Int) := by
    have hsub : ((limitN : Int) - x) - ((limitN : Int) - (x + 1)) = 1 := by omega
    rw [← Int.mul_sub, hsub, Int.mul_one]
  omega

/-- Cross-phase monotonicity (`CC2b` closing `BUG2` oscillation): `Φ0(N) - Φ1(N) = cFlip ≥ 0`. -/
theorem twoPhase_flip_mono (c0 c1 cFlip limitN : Nat) :
    twoPhasePhi c0 c1 cFlip limitN 0 (limitN : Int) -
    twoPhasePhi c0 c1 cFlip limitN 1 (limitN : Int) = (cFlip : Int) := by
  unfold twoPhasePhi
  simp only [beq_self_eq_true, ↓reduceIte]
  have hNe : (1 == 0) = false := rfl
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have hZero : (limitN : Int) - (limitN : Int) = 0 := by omega
  rw [hZero, Int.mul_zero]
  omega

theorem twoPhase_phase1_drop (c0 c1 cFlip limitN : Nat) (x : Int) :
    twoPhasePhi c0 c1 cFlip limitN 1 x - twoPhasePhi c0 c1 cFlip limitN 1 (x - 1) = (c1 : Int) := by
  unfold twoPhasePhi
  have hNe : (1 == 0) = false := rfl
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have hsub : x - (x - 1) = 1 := by omega
  rw [← Int.mul_sub, hsub, Int.mul_one]

/-- Concrete big-step execution for a 2-phase mode-switching loop. -/
inductive TwoPhaseExec (limitN c0 c1 cFlip : Nat) : Nat → Nat → Cost → Prop where
  | donePhase1 : TwoPhaseExec limitN c0 c1 cFlip 1 0 0
  | stepPhase0 {x : Nat} {c : Cost} :
      x < limitN →
      TwoPhaseExec limitN c0 c1 cFlip 0 (x + 1) c →
      TwoPhaseExec limitN c0 c1 cFlip 0 x (c0 + c)
  | flip01 {c : Cost} :
      TwoPhaseExec limitN c0 c1 cFlip 1 limitN c →
      TwoPhaseExec limitN c0 c1 cFlip 0 limitN (cFlip + c)
  | stepPhase1 {x : Nat} {c : Cost} :
      0 < x →
      TwoPhaseExec limitN c0 c1 cFlip 1 (x - 1) c →
      TwoPhaseExec limitN c0 c1 cFlip 1 x (c1 + c)

/-- 2-Phase execution soundness via piecewise-affine telescoping potential (`CC2b`). -/
theorem twoPhase_exec_sound_aux
    {limitN c0 c1 cFlip phase x : Nat} {totalCost : Cost}
    (hExec : TwoPhaseExec limitN c0 c1 cFlip phase x totalCost) :
    (totalCost : Int) ≤ twoPhasePhi c0 c1 cFlip limitN phase (x : Int) := by
  induction hExec with
  | donePhase1 =>
    unfold twoPhasePhi
    have hNe : (1 == 0) = false := rfl
    simp [hNe]
  | @stepPhase0 x' c' _ _ ih =>
    have hDrop := twoPhase_phase0_drop c0 c1 cFlip limitN (x' : Int)
    have hCast : ((x' + 1 : Nat) : Int) = (x' : Int) + 1 := by omega
    rw [hCast] at ih
    omega
  | @flip01 c' _ ih =>
    have hFlip := twoPhase_flip_mono c0 c1 cFlip limitN
    omega
  | @stepPhase1 x' c' hPos _ ih =>
    have hDrop := twoPhase_phase1_drop c0 c1 cFlip limitN (x' : Int)
    have hCast : ((x' - 1 : Nat) : Int) = (x' : Int) - 1 := by omega
    rw [hCast] at ih
    omega

/-- Top-level 2-Phase WCET bound from initial state `(phase = 0, x = x0)`. -/
theorem twoPhase_exec_sound
    {limitN c0 c1 cFlip x0 : Nat} {totalCost : Cost}
    (hLe : x0 ≤ limitN)
    (hExec : TwoPhaseExec limitN c0 c1 cFlip 0 x0 totalCost) :
    totalCost ≤ twoPhaseBound x0 limitN c0 c1 cFlip := by
  have hMain := twoPhase_exec_sound_aux hExec
  unfold twoPhasePhi at hMain
  simp only [beq_self_eq_true, ↓reduceIte] at hMain
  unfold twoPhaseBound
  have hSub : ((limitN - x0 : Nat) : Int) = (limitN : Int) - (x0 : Int) := by omega
  have h1 : (((limitN - x0) * c0 : Nat) : Int) = (c0 : Int) * ((limitN : Int) - (x0 : Int)) := by
    rw [Int.natCast_mul, hSub, Int.mul_comm]
  have h2 : ((limitN * c1 : Nat) : Int) = (c1 : Int) * (limitN : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  have hBoundInt :
      (((limitN - x0) * c0 + cFlip + limitN * c1 : Nat) : Int) =
      (c0 : Int) * ((limitN : Int) - (x0 : Int)) + (cFlip : Int) + (c1 : Int) * (limitN : Int) := by
    rw [Int.natCast_add, Int.natCast_add, h1, h2]
  have hIntLe : (totalCost : Int) ≤ (((limitN - x0) * c0 + cFlip + limitN * c1 : Nat) : Int) := by
    omega
  exact Int.ofNat_le.mp hIntLe

/--
  Cross-phase monotonicity checker (`BUG2` fail-closed gate):
  rejects any phase switch where `phi0AtFlip < phi1AtFlip + flipCost` or any
  oscillatory cycle where both forward and reverse flips lack strict net drop.
-/
def checkCrossPhaseMono
    (phi0AtFlip phi1AtFlip : Int)
    (flipCost : Nat)
    (reverseFlipAllowed : Bool)
    (phi1AtRevFlip phi0AtRevFlip : Int) : Bool :=
  decide (0 ≤ phi1AtFlip) &&
  decide (phi1AtFlip + (flipCost : Int) ≤ phi0AtFlip) &&
  if reverseFlipAllowed then
    decide (0 ≤ phi0AtRevFlip) &&
    decide (phi0AtRevFlip + (flipCost : Int) ≤ phi1AtRevFlip) &&
    decide (phi1AtFlip + phi0AtRevFlip < phi0AtFlip + phi1AtRevFlip)
  else
    true

theorem checkCrossPhaseMono_rejects_bug2 :
    checkCrossPhaseMono 1 9 0 true 1 9 = false := by
  rfl

end CostCert
