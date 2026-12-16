/-
  Negative Control 06 (BUG4 / ATK-05):
  Unsigned 32-bit wraparound loop (`n = 4294967294, stride = 3`) violating `NO_WRAP`
  must NEVER be accepted by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_06_uint32_wraparound_claims_nowrap :
    checkCert
      { payload := .overshootAffine 0 4294967294 3 1 32 false false 0 0 1431655765
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
