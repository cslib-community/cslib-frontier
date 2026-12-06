/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO

/-!
# Tests for the Global Random Oracle (`gRO`)

Behavioral checks for `GlobalRO.lean`:
* Concrete `gRO` semantics: cache hit returns the stored digest deterministically (`PMF.pure`),
  a fresh 2-bit cache miss assigns exact probability `1 / 4` to `[true, false]`, and querying the
  same key twice returns equal digests with probability `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCGlobalRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal

/-! ### Concrete `gRO` hit, miss, and consistency behavior -/

private theorem gRO_cache_hit_concrete :
    Machine.closeEval
        (((gRO (fun _ => 2) 0).handle [true]).run [([true], [false, true])]) =
      PMF.pure ([false, true], [([true], [false, true])]) := by
  rw [closeEval_gRO_handle, memoize_of_some _ _ _ _ (by rfl)]
  rfl

private theorem gRO_cache_miss_concrete :
    (Machine.closeEval (((gRO (fun _ => 2) 0).handle [true]).run []))
        ([true, false], [([true], [true, false])]) = (1 / 4 : ℝ≥0∞) := by
  rw [closeEval_gRO_handle, memoize_of_none _ _ _ (by rfl)]
  change ((BitString.uniformList 2).map fun v => (v, [([true], v)]))
      ([true, false], [([true], [true, false])]) = (1 / 4 : ℝ≥0∞)
  rw [Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hvec : List.ofFn ![true, false] = [true, false] := rfl
  rw [BitString.uniformList, ← hvec,
    Probability.PMF.map_apply_of_injective _ List.ofFn_injective]
  simp [Probability.PMF.uniformOfFintype_apply]

private theorem gRO_two_query_consistent (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool) :
    ((gRO outLen κ).run do
      let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      return decide (v₁ = v₂)).eval = PMF.pure true := by
  rw [Machine.eval_run_eq_bind_closeEval]
  change (ProbComp.eval (pure ([] : List (List Bool × List Bool)))).bind
    (fun s : List (List Bool × List Bool) =>
      (Machine.closeEval ((gRO outLen κ).runFrom _ s)).map Prod.fst) = PMF.pure true
  rw [ProbComp.eval_pure, PMF.pure_bind,
    gRO_runFrom_query_bind_query outLen κ q [] (fun v₁ v₂ => pure (decide (v₁ = v₂)))]
  simp only [Machine.closeEval, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    gRO, StateT.run, Machine.closeProgram_bind, Machine.closeProgram_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, decide_true, PMF.bind_const]

end CslibFrontierTests.Crypto.UCGlobalRO
