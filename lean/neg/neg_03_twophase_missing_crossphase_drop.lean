/-
  Negative Control 03 (BUG2 / ATK-03):
  2-phase loop missing cross-phase potential drop (`phi0=1 < phi1=9` oscillation)
  must NEVER be accepted by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_03_twophase_missing_crossphase_drop :
    checkCert
      { payload := .twoPhase 0 10 1 1 0 1 9 true 1 9 20
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
