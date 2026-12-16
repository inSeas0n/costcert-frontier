/-
  Negative Control 01 (BUG1a / ATK-01):
  Negative Farkas multiplier `lam = [-1]` must NEVER be accepted by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_01_negative_farkas_multiplier_accepted :
    checkCert
      { payload := .farkasLinear [[1]] [0] [-1] [-1] 0
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
