/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalRO

/-!
# Tests for the Global Random Oracle (`gRO`)

Behavioral checks for `GlobalRO.lean`:
* Concrete `gRO` semantics: cache hit returns the stored digest deterministically (`PMF.pure`),
  a fresh 2-bit cache miss assigns exact probability `1 / 4` to `[true, false]`, and querying the
  same key twice returns equal digests with probability `1`.
-/

namespace CslibFrontierTests.Crypto.UCGlobalRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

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
  rw [PMF.map_apply, tsum_eq_single [true, false]]
  · simp only [↓reduceIte, BitString.uniformList_succ, BitString.uniformList_zero, PMF.bind_apply,
      PMF.map_apply, PMF.pure_apply, tsum_bool, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, List.cons.injEq, Bool.true_eq_false, false_and, true_and,
      tsum_zero, mul_zero, zero_add]
    rw [tsum_eq_single [false]]
    · simp only [↓reduceIte, List.cons.injEq, Bool.false_eq_true, false_and, true_and, tsum_zero,
        mul_zero, add_zero]
      rw [tsum_eq_single []]
      · simp only [↓reduceIte, mul_one]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      · intro a ha; simp [ha]
    · intro a ha; simp [Ne.symm ha]
  · intro v hv
    have hne : ([true, false], [([true], [true, false])]) ≠ (v, [([true], v)]) :=
      fun h => hv (congrArg Prod.fst h).symm
    simp [hne]

private theorem gRO_two_query_consistent (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool) :
    ((gRO outLen κ).run do
      let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      return decide (v₁ = v₂)).eval = PMF.pure true := by
  have hrun : (gRO outLen κ).run (do
      let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      return decide (v₁ = v₂)) =
      Prod.fst <$> Machine.closeProgram ((gRO outLen κ).runFrom (do
        let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
        let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
        pure (decide (v₁ = v₂))) []) := by
    change Machine.closeProgram
      (ProbOracleComp.sample (pure ([] : List (List Bool × List Bool))) >>=
        fun s => Prod.fst <$> (gRO outLen κ).runFrom _ s) = _
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.closeProgram_map]
  rw [hrun, gRO_runFrom_query_bind_query outLen κ q [] (fun v₁ v₂ => pure (decide (v₁ = v₂)))]
  simpa only [decide_true] using eval_gRO_runFrom_query_const outLen κ q [] true

end CslibFrontierTests.Crypto.UCGlobalRO
