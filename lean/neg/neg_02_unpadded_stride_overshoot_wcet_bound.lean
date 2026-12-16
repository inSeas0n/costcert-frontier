/-
  Negative Control 02 (BUG1b / ATK-02):
  Naive unpadded stride floor bound `2` for `i0 = 0, n = 7, stride = 3` (real iters = 3)
  must NEVER be accepted by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_02_unpadded_stride_overshoot_wcet_bound :
    checkCert
      { payload := .overshootAffine 0 7 3 1 32 false false 0 0 2
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
