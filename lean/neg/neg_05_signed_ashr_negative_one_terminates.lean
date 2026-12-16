/-
  Negative Control 05 (BUG3 / ATK-04b):
  Signed arithmetic right-shift on `-1` (`(-1) >> 1 == -1`) must NEVER be accepted
  as a terminating halving certificate.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_05_signed_ashr_negative_one_terminates :
    checkCert
      { payload := .halvingLog 1 2 1 1 true (-1) 1
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
