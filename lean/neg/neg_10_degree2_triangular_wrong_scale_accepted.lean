/-
  Negative Control 10 (CC2a scale integrity):
  Degree-2 triangular certificate with forged scale `1` (instead of exact `2`)
  must NEVER be accepted by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_10_degree2_triangular_wrong_scale_accepted :
    checkCert
      { payload := .degree2Triangular 16 1 1 120
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
