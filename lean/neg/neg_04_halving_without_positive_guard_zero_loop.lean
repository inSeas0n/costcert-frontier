/-
  Negative Control 04 (BUG3 / ATK-04a):
  Halving loop lacking strict positive guard (`guardMin = 0`, allowing `0 >> 1 == 0`)
  must NEVER be accepted by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_04_halving_without_positive_guard_zero_loop :
    checkCert
      { payload := .halvingLog 16 2 1 0 false 16 5
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
