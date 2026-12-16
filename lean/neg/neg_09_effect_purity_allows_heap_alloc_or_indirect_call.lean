/-
  Negative Control 09 (ATK-08 / ATK-09):
  Real-time effect purity gate must NEVER accept heap allocation or indirect calls
  under `strictRealtimePolicy`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_09_effect_purity_allows_heap_alloc_or_indirect_call :
    checkCert
      { payload := .overshootAffine 0 10 1 1 64 false false 0 0 10
        effects := { hasHeapAlloc := true
                     hasThrow := false
                     hasIndirectCall := true
                     hasUnboundedRecursion := false }
        policy := strictRealtimePolicy } = true := by
  rfl
