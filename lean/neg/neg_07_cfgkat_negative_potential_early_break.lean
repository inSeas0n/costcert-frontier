/-
  Negative Control 07 (CC4b converse / ATK-10):
  CFGKAT early `break` from negative potential state (`breakPotential = -3 < 0`)
  must NEVER be accepted by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_07_cfgkat_negative_potential_early_break :
    checkCert
      { payload := .overshootAffine 0 100 4 2 64 false true (-3) 5 55
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
