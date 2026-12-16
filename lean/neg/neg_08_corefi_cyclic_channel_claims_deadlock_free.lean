/-
  Negative Control 08 (BUG5 / ATK-07):
  Cyclic 2-node CoreFi channel graph (`0 -> 1 -> 0`) violating DAG rank order
  must NEVER be accepted as deadlock-free by `checkCert`.
  Expected: FAIL on kernel elaboration (rc = 1).
-/
import CertificateCheckerAndSoundness

open CostCert

theorem neg_08_corefi_cyclic_channel_claims_deadlock_free :
    checkCert
      { payload := .coreFiPipeline
          2
          [10, 10]
          [ { src := 0, dst := 1, capacity := 4, sendCost := 1 },
            { src := 1, dst := 0, capacity := 4, sendCost := 1 } ]
          [0, 1]
          [10, 21]
          21
        effects := pureEffects
        policy := strictRealtimePolicy } = true := by
  rfl
