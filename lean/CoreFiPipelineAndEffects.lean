/-
  CostCert v1.0.0 — Module 4: CoreFi Drop-on-Full Bounded Shared-Memory
  Ring-Buffer DAG Deadlock Freedom (CC5 / BUG5), Tropical (max, +) Critical-Path
  WCET Composition, Incremental DRed Call-Graph Invalidation Soundness,
  and Real-Time Effect Purity (zero_alloc / no_throw / no_indirect_call / no_unbounded_recursion).

  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind.
-/
import HalvingAndBitwidthNoWrap

namespace CostCert

/-! ### 1. Total List Lookup Helper -/

/-- Total safe lookup into a `List Nat` defaulting to `0` out-of-bounds. -/
def getNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getNat xs n

/-! ### 2. CoreFi Drop-on-Full Bounded Shared-Memory Ring Buffer (`CC5`) -/

/-- Bounded shared-memory ring buffer with positive capacity `capacity ≥ 1`. -/
structure RingBuf where
  capacity : Nat
  count : Nat
  hCapPos : 1 ≤ capacity
  hBounded : count ≤ capacity

/-- Non-blocking O(1) drop-on-full enqueue: never blocks producer and preserves capacity bound. -/
def RingBuf.pushDrop (rb : RingBuf) : RingBuf :=
  if h : rb.count < rb.capacity then
    { capacity := rb.capacity
      count := rb.count + 1
      hCapPos := rb.hCapPos
      hBounded := by omega }
  else
    rb

/-- Non-blocking O(1) pop: returns element count decremented if non-empty. -/
def RingBuf.popNonBlock (rb : RingBuf) : RingBuf :=
  if rb.count > 0 then
    { capacity := rb.capacity
      count := rb.count - 1
      hCapPos := rb.hCapPos
      hBounded := by have := rb.hBounded; omega }
  else
    rb

theorem ringBuf_pushDrop_preserves_cap (rb : RingBuf) :
    rb.pushDrop.count ≤ rb.capacity ∧ rb.pushDrop.capacity = rb.capacity := by
  unfold RingBuf.pushDrop
  split
  · dsimp only; exact ⟨by omega, rfl⟩
  · exact ⟨rb.hBounded, rfl⟩

/-- Directed CoreFi shared-memory channel between component `src` and `dst`. -/
structure Channel where
  src : Nat
  dst : Nat
  capacity : Nat
  sendCost : Nat
  deriving DecidableEq, Repr

/-- Channel membership predicate. -/
def HasChannel (channels : List Channel) (u v cCh : Nat) : Prop :=
  ∃ ch, ch ∈ channels ∧ ch.src = u ∧ ch.dst = v ∧ ch.sendCost = cCh

/-- Non-empty directed edge path in a CoreFi channel graph. -/
inductive NonEmptyEdgePath (channels : List Channel) : Nat → Nat → Prop where
  | single {u v cCh : Nat} :
      HasChannel channels u v cCh → NonEmptyEdgePath channels u v
  | snoc {u v w cCh : Nat} :
      NonEmptyEdgePath channels u v → HasChannel channels v w cCh → NonEmptyEdgePath channels u w

/-- Decidable topological-rank DAG check for all channels (`rank[src] < rank[dst]` and `capacity ≥ 1`). -/
def checkChannelsDag (numNodes : Nat) (ranks : List Nat) : List Channel → Bool
  | [] => true
  | ch :: rest =>
      decide (ch.src < numNodes) &&
      decide (ch.dst < numNodes) &&
      decide (1 ≤ ch.capacity) &&
      decide (getNat ranks ch.src < getNat ranks ch.dst) &&
      checkChannelsDag numNodes ranks rest

def checkDagRanks (numNodes : Nat) (channels : List Channel) (ranks : List Nat) : Bool :=
  decide (1 ≤ numNodes) &&
  (ranks.length == numNodes) &&
  checkChannelsDag numNodes ranks channels

theorem checkChannelsDag_mem
    {numNodes : Nat} {ranks : List Nat} {channels : List Channel} {ch : Channel}
    (hCheck : checkChannelsDag numNodes ranks channels = true)
    (hMem : ch ∈ channels) :
    ch.src < numNodes ∧ ch.dst < numNodes ∧ 1 ≤ ch.capacity ∧
    getNat ranks ch.src < getNat ranks ch.dst := by
  induction channels with
  | nil => cases hMem
  | cons c cs ih =>
    simp only [checkChannelsDag, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    rcases hCheck with ⟨⟨⟨⟨hSrc, hDst⟩, hCap⟩, hRank⟩, hRest⟩
    cases hMem with
    | head => exact ⟨hSrc, hDst, hCap, hRank⟩
    | tail _ hIn => exact ih hRest hIn

theorem dag_rank_strict_edge
    {numNodes : Nat} {channels : List Channel} {ranks : List Nat} {u v cCh : Nat}
    (hCheck : checkDagRanks numNodes channels ranks = true)
    (hEdge : HasChannel channels u v cCh) :
    getNat ranks u < getNat ranks v := by
  unfold checkDagRanks at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hEdge with ⟨ch, hMem, hSrc, hDst, _⟩
  have hProps := checkChannelsDag_mem hCheck.2 hMem
  rw [← hSrc, ← hDst]
  exact hProps.2.2.2

theorem dag_rank_strict_path
    {numNodes : Nat} {channels : List Channel} {ranks : List Nat} {u v : Nat}
    (hCheck : checkDagRanks numNodes channels ranks = true)
    (hPath : NonEmptyEdgePath channels u v) :
    getNat ranks u < getNat ranks v := by
  induction hPath with
  | single hEdge => exact dag_rank_strict_edge hCheck hEdge
  | snoc _ hEdge ih =>
    have hStep := dag_rank_strict_edge hCheck hEdge
    omega

/--
  `CoreFi` Acyclic Deadlock Freedom Theorem (`CC5`, closing `BUG5`):
  any pipeline certified by `checkDagRanks` has zero directed cycles (`¬ NonEmptyEdgePath u u`),
  eliminating circular-wait channel deadlock.
-/
theorem corefi_dag_acyclic_deadlock_free
    {numNodes : Nat} {channels : List Channel} {ranks : List Nat}
    (hCheck : checkDagRanks numNodes channels ranks = true) :
    ∀ u : Nat, ¬ NonEmptyEdgePath channels u u := by
  intro u hCycle
  have hLt := dag_rank_strict_path hCheck hCycle
  omega

/-! ### 3. Tropical `(max, +)` Critical-Path End-to-End WCET Composition -/

/-- Decidable check that every node's latency potential covers its own WCET and stays within `claimedBound`. -/
def checkNodeLatenciesAux (claimedBound : Nat) : List Nat → List Nat → Bool
  | [], ls =>
      match ls with
      | [] => true
      | _ :: _ => false
  | w :: ws, ls =>
      match ls with
      | [] => false
      | l :: lt =>
          decide (w ≤ l) &&
          decide (l ≤ claimedBound) &&
          checkNodeLatenciesAux claimedBound ws lt

/-- Decidable check of tropical `(max, +)` Bellman-Ford potential inequalities across all channels. -/
def checkEdgeLatencies (nodeWcets latencies : List Nat) : List Channel → Bool
  | [] => true
  | ch :: rest =>
      decide (getNat latencies ch.src + ch.sendCost + getNat nodeWcets ch.dst ≤ getNat latencies ch.dst) &&
      checkEdgeLatencies nodeWcets latencies rest

/-- Complete constructive decidable CoreFi pipeline certificate checker (`CC5`). -/
def checkCoreFiCert
    (numNodes : Nat)
    (nodeWcets : List Nat)
    (channels : List Channel)
    (ranks : List Nat)
    (latencies : List Nat)
    (claimedBound : Nat) : Bool :=
  checkDagRanks numNodes channels ranks &&
  (nodeWcets.length == numNodes) &&
  (latencies.length == numNodes) &&
  checkNodeLatenciesAux claimedBound nodeWcets latencies &&
  checkEdgeLatencies nodeWcets latencies channels

/-- Directed pipeline path accumulating tropical `(max, +)` end-to-end latency. -/
inductive PipelinePath (nodeWcets : List Nat) (channels : List Channel) : Nat → Nat → Cost → Prop where
  | single {u : Nat} :
      u < nodeWcets.length →
      PipelinePath nodeWcets channels u u (getNat nodeWcets u)
  | snoc {u v w : Nat} {lat cCh : Cost} :
      PipelinePath nodeWcets channels u v lat →
      HasChannel channels v w cCh →
      w < nodeWcets.length →
      PipelinePath nodeWcets channels u w (tSeq (tSeq lat cCh) (getNat nodeWcets w))

theorem checkNodeLatenciesAux_get
    {claimedBound : Nat} {ws ls : List Nat}
    (hCheck : checkNodeLatenciesAux claimedBound ws ls = true) :
    ∀ u, u < ws.length → getNat ws u ≤ getNat ls u ∧ getNat ls u ≤ claimedBound := by
  induction ws generalizing ls with
  | nil =>
    intro u hLt; simp at hLt
  | cons w wt ih =>
    cases ls with
    | nil => simp [checkNodeLatenciesAux] at hCheck
    | cons l lt =>
      simp only [checkNodeLatenciesAux, Bool.and_eq_true, decide_eq_true_eq] at hCheck
      rcases hCheck with ⟨⟨hWL, hLB⟩, hRest⟩
      intro u hLt
      cases u with
      | zero => exact ⟨hWL, hLB⟩
      | succ k =>
        simp only [List.length_cons] at hLt
        exact ih hRest k (by omega)

theorem checkEdgeLatencies_mem
    {nodeWcets latencies : List Nat} {channels : List Channel} {ch : Channel}
    (hCheck : checkEdgeLatencies nodeWcets latencies channels = true)
    (hMem : ch ∈ channels) :
    getNat latencies ch.src + ch.sendCost + getNat nodeWcets ch.dst ≤ getNat latencies ch.dst := by
  induction channels with
  | nil => cases hMem
  | cons c cs ih =>
    simp only [checkEdgeLatencies, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    cases hMem with
    | head => exact hCheck.1
    | tail _ hIn => exact ih hCheck.2 hIn

/--
  CoreFi Tropical `(max, +)` Critical-Path WCET Soundness (`CC5`):
  any pipeline certified by `checkCoreFiCert` is deadlock-free AND every directed
  end-to-end execution path has latency `≤ claimedBound`.
-/
theorem corefi_critical_path_sound
    {numNodes : Nat} {nodeWcets : List Nat} {channels : List Channel}
    {ranks latencies : List Nat} {claimedBound : Nat}
    (hCheck : checkCoreFiCert numNodes nodeWcets channels ranks latencies claimedBound = true) :
    (∀ u, ¬ NonEmptyEdgePath channels u u) ∧
    (∀ u v lat, PipelinePath nodeWcets channels u v lat → lat ≤ claimedBound) := by
  unfold checkCoreFiCert at hCheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
  rcases hCheck with ⟨⟨⟨⟨hDag, _⟩, _⟩, hNodes⟩, hEdges⟩
  refine ⟨corefi_dag_acyclic_deadlock_free hDag, ?_⟩
  have hPathLeLat : ∀ u v lat,
      PipelinePath nodeWcets channels u v lat →
      lat ≤ getNat latencies v ∧ getNat latencies v ≤ claimedBound := by
    intro u v lat hPath
    induction hPath with
    | single hLt =>
      exact checkNodeLatenciesAux_get hNodes _ hLt
    | snoc _ hEdge hLtW ih =>
      rcases hEdge with ⟨ch, hMem, hSrc, hDst, hCost⟩
      have hEdgeLe := checkEdgeLatencies_mem hEdges hMem
      rw [hSrc, hDst, hCost] at hEdgeLe
      have hWBound := checkNodeLatenciesAux_get hNodes _ hLtW
      unfold tSeq
      exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ih.1 _) _) hEdgeLe, hWBound.2⟩
  intro u v lat hPath
  have h := hPathLeLat u v lat hPath
  exact Nat.le_trans h.1 h.2

/-! ### 4. Incremental `DRed` Call-Graph Invalidation Soundness -/

/-- Direct call-graph edge: `caller` invokes `callee`. -/
def CallsEdge (edges : List (Nat × Nat)) (caller callee : Nat) : Prop :=
  (caller, callee) ∈ edges

/-- Transitive call-graph dependency relation (`u` transitively depends on `w`). -/
inductive DependsOn (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (u : Nat) : DependsOn edges u u
  | step {u v w : Nat} : CallsEdge edges u v → DependsOn edges v w → DependsOn edges u w

/-- Soundness invariant of an incremental `DRed` call-graph retraction state. -/
def DRedSound (edges : List (Nat × Nat)) (dirty : Nat → Bool) (certValid : Nat → Bool) : Prop :=
  (∀ u, dirty u = true → certValid u = false) ∧
  (∀ u v, CallsEdge edges u v → certValid v = false → certValid u = false)

/--
  Incremental `DRed` Zero-Stale-Certificate Soundness:
  any function transitively depending on a modified (`dirty`) callee is guaranteed
  to be invalidated (`certValid caller = false`).
-/
theorem dred_invalidation_sound
    {edges : List (Nat × Nat)} {dirty certValid : Nat → Bool}
    (hDRed : DRedSound edges dirty certValid)
    {caller seed : Nat}
    (hDep : DependsOn edges caller seed)
    (hDirty : dirty seed = true) :
    certValid caller = false := by
  induction hDep with
  | refl u => exact hDRed.1 u hDirty
  | step hCall _ ih => exact hDRed.2 _ _ hCall (ih hDirty)

/--
  Incremental `DRed` Clean-Subtree Preservation:
  if `cleanMask` is closed under outgoing calls and disjoint from `dirty`,
  retaining cached certificates for every `u` with `cleanMask u = true` preserves `DRedSound`.
-/
theorem dred_clean_subtree_preserved
    {edges : List (Nat × Nat)} {dirty cleanMask : Nat → Bool}
    (hDisjoint : ∀ u, dirty u = true → cleanMask u = false)
    (hClosed : ∀ u v, CallsEdge edges u v → cleanMask u = true → cleanMask v = true) :
    DRedSound edges dirty cleanMask := by
  refine ⟨hDisjoint, ?_⟩
  intro u v hCall hInvalidV
  cases hU : cleanMask u with
  | false => rfl
  | true =>
    have hV := hClosed u v hCall hU
    rw [hV] at hInvalidV
    cases hInvalidV

/-! ### 5. Real-Time Effect Purity (`zero_alloc`, `no_throw`, `no_indirect_call`, `no_unbounded_recursion`) -/

/-- Observed static effect flags for a function or pipeline component. -/
structure EffectFlags where
  hasHeapAlloc : Bool
  hasThrow : Bool
  hasIndirectCall : Bool
  hasUnboundedRecursion : Bool
  deriving DecidableEq, Repr

/-- Enforced real-time purity policy. -/
structure EffectPolicy where
  requireZeroAlloc : Bool
  requireNoThrow : Bool
  requireNoIndirectCall : Bool
  requireNoUnboundedRecursion : Bool
  deriving DecidableEq, Repr

/-- Pure zero-effect flags. -/
def pureEffects : EffectFlags :=
  { hasHeapAlloc := false
    hasThrow := false
    hasIndirectCall := false
    hasUnboundedRecursion := false }

/-- Strict hard real-time policy (forbids heap allocation, exceptions, indirect calls, and unbounded recursion). -/
def strictRealtimePolicy : EffectPolicy :=
  { requireZeroAlloc := true
    requireNoThrow := true
    requireNoIndirectCall := true
    requireNoUnboundedRecursion := true }

/-- Componentwise union of effect flags across sequential/parallel composition. -/
def effectUnion (a b : EffectFlags) : EffectFlags :=
  { hasHeapAlloc := a.hasHeapAlloc || b.hasHeapAlloc
    hasThrow := a.hasThrow || b.hasThrow
    hasIndirectCall := a.hasIndirectCall || b.hasIndirectCall
    hasUnboundedRecursion := a.hasUnboundedRecursion || b.hasUnboundedRecursion }

/-- Constructive decidable real-time effect purity checker. -/
def checkEffectPurity (flags : EffectFlags) (policy : EffectPolicy) : Bool :=
  (!(policy.requireZeroAlloc && flags.hasHeapAlloc)) &&
  (!(policy.requireNoThrow && flags.hasThrow)) &&
  (!(policy.requireNoIndirectCall && flags.hasIndirectCall)) &&
  (!(policy.requireNoUnboundedRecursion && flags.hasUnboundedRecursion))

/-- Semantic proposition matching `checkEffectPurity`. -/
def EffectPurityValid (flags : EffectFlags) (policy : EffectPolicy) : Prop :=
  (policy.requireZeroAlloc = true → flags.hasHeapAlloc = false) ∧
  (policy.requireNoThrow = true → flags.hasThrow = false) ∧
  (policy.requireNoIndirectCall = true → flags.hasIndirectCall = false) ∧
  (policy.requireNoUnboundedRecursion = true → flags.hasUnboundedRecursion = false)

theorem effectUnion_comm (a b : EffectFlags) : effectUnion a b = effectUnion b a := by
  cases a; cases b
  simp only [effectUnion, Bool.or_comm]

theorem effectUnion_assoc (a b c : EffectFlags) :
    effectUnion (effectUnion a b) c = effectUnion a (effectUnion b c) := by
  cases a; cases b; cases c
  simp only [effectUnion, Bool.or_assoc]

private theorem not_and_imp_false (p f : Bool) (h : (!(p && f)) = true) :
    p = true → f = false := by
  cases p <;> cases f <;> simp at h ⊢

private theorem not_and_or_compose (p f1 f2 : Bool)
    (h1 : (!(p && f1)) = true) (h2 : (!(p && f2)) = true) :
    (!(p && (f1 || f2))) = true := by
  cases p <;> cases f1 <;> cases f2 <;> simp at h1 h2 ⊢

theorem effect_purity_sound (flags : EffectFlags) (policy : EffectPolicy)
    (hCheck : checkEffectPurity flags policy = true) :
    EffectPurityValid flags policy := by
  unfold checkEffectPurity at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨not_and_imp_false _ _ h1, not_and_imp_false _ _ h2,
         not_and_imp_false _ _ h3, not_and_imp_false _ _ h4⟩

theorem effect_purity_compose (a b : EffectFlags) (policy : EffectPolicy)
    (ha : checkEffectPurity a policy = true)
    (hb : checkEffectPurity b policy = true) :
    checkEffectPurity (effectUnion a b) policy = true := by
  unfold checkEffectPurity at ha hb ⊢
  simp only [Bool.and_eq_true] at ha hb ⊢
  rcases ha with ⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩
  rcases hb with ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩
  exact ⟨⟨⟨not_and_or_compose _ _ _ ha1 hb1, not_and_or_compose _ _ _ ha2 hb2⟩,
          not_and_or_compose _ _ _ ha3 hb3⟩,
         not_and_or_compose _ _ _ ha4 hb4⟩

end CostCert
