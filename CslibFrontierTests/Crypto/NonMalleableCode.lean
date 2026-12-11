/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.NonMalleableCode
import CslibFrontier.Crypto.Primitives.NonMalleableCode.Existence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Checked Witnesses for Non-Malleable Codes

Non-vacuity witnesses for `CslibFrontier.Crypto.Primitives.NonMalleableCode` and
`CslibFrontier.Crypto.Primitives.NonMalleableCode.Existence`:
* additive non-malleability of the CDFPW polynomial and cubic AMD codes over `ZMod 7`,
* impossibility against all functions `Set.univ` for `Bool` messages at `ε = 1 / 3`,
* explicit 3-coloring and concentrated-decoder witnesses,
* DPW probabilistic existence strictly below the `1 / 2` impossibility barrier.
-/

namespace CslibFrontierTests.Crypto.NonMalleableCode

open scoped Cslib.Probability.PMF
open Cslib.Crypto.Primitives
open Cslib.Crypto.Primitives.NonMalleableCode

/-- Non-vacuity: the CDFPW polynomial AMD code over `ZMod 7` with `d = 1` gives an explicit
`(2 / 7)`-non-malleable code against all additive tampering offsets. -/
example :
    IsNonMalleableCode (AMDCode.cdfpwAMD (ZMod 7) 1).toAMDCode.toCodingScheme
      {f | ∃ Δ : (Fin 1 → ZMod 7) × ZMod 7 × ZMod 7, f = (· + Δ)}
      ((2 : ℝ) / 7) := by
  have h3 : ((1 + 2 : ℕ) : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa [ZMod.card] using cdfpwAMD_isNonMalleableCode_additive (F := ZMod 7) 1 h3

/-- Non-vacuity: the cubic CDFPW AMD code over `ZMod 7` gives an explicit `(2 / 7)`-non-malleable
code against all additive offsets on `ZMod 7 × ZMod 7 × ZMod 7`. -/
example :
    IsNonMalleableCode (AMDCode.cdfpwCubicAMD (ZMod 7)).toAMDCode.toCodingScheme
      {f | ∃ Δ : ZMod 7 × ZMod 7 × ZMod 7, f = (· + Δ)}
      ((2 : ℝ) / 7) := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa [ZMod.card] using cdfpwCubicAMD_isNonMalleableCode_additive (F := ZMod 7) h3

/-- Non-vacuity: no coding scheme for `Bool` messages is `(1 / 3)`-non-malleable against all
functions `Set.univ`, whereas every coding scheme is `0`-non-malleable against `{id}` and all
constant functions. -/
example {C : Type*} (cs : CodingScheme Bool C) :
    ¬ IsNonMalleableCode cs Set.univ (1 / 3) ∧
      IsNonMalleableCode cs {id} 0 ∧
      IsNonMalleableCode cs {f : C → C | ∃ c₀ : C, f = Function.const C c₀} 0 :=
  ⟨not_isNonMalleableCode_allFunctions cs (by decide) (by norm_num),
    isNonMalleableCode_singleton_id cs, isNonMalleableCode_const cs⟩

/-- Non-vacuity: 3-coloring of a 5-cycle functional graph and the fiber coding scheme + canonical
simulator APIs on a concrete surjective decoder `Fin 4 → Bool`. -/
example :
    (∃ col : Fin 5 → Fin 3, ∀ c : Fin 5, c + 1 ≠ c → col (c + 1) ≠ col c) ∧
    (∀ s : Bool, dist (tamperExp (CodingScheme.ofTotalDecoder (fun c : Fin 4 => decide (c.val < 2))
        (fun s => by cases s <;> decide)) id s)
      (evalSim (dpwCanonicalSim (fun c : Fin 4 => decide (c.val < 2)) id) s) = 0) := by
  refine ⟨exists_three_coloring_functional_graph (fun c : Fin 5 => c + 1), fun s => ?_⟩
  have hsim : evalSim (dpwCanonicalSim (fun c : Fin 4 => decide (c.val < 2)) id) s =
      PMF.pure (some s) := by
    rw [evalSim_dpwCanonicalSim]
    simp only [id_eq, ite_true]
    exact PMF.map_const (Cslib.Probability.PMF.uniformOfFintype (Fin 4)) (some s)
  rw [tamperExp_id, hsim, dist_self]

/-- Non-vacuity of `dpw_probabilistic_existence` strictly below the `1 / 2` impossibility barrier:
for `Bool` messages, `C = Fin 7000`, and `{id, (· + 1)}`, there exists a `(1 / 3)`-non-malleable
code. -/
example :
    ∃ cs : CodingScheme Bool (Fin 7000),
      IsNonMalleableCode cs
        (({id, fun x : Fin 7000 => x + 1} : Finset (Fin 7000 → Fin 7000)) :
          Set (Fin 7000 → Fin 7000)) (1 / 3) := by
  let ℱ : Finset (Fin 7000 → Fin 7000) := {id, fun x : Fin 7000 => x + 1}
  refine dpw_probabilistic_existence ℱ (by norm_num) (by norm_num) ?_
  rw [dpwThreshold]
  simp only [Fintype.card_bool, Fintype.card_fin]
  have hcard_le : (ℱ.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have harg_pos : (0 : ℝ) < (2 : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ 2) := by positivity
  have harg_le : (2 : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ 2) ≤ 66 := by linarith
  have hlog_lt : Real.log 66 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog_le : Real.log ((2 : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ 2)) < 5 :=
    (Real.log_le_log harg_pos harg_le).trans_lt hlog_lt
  have hcoef : (75 * (2 : ℝ) / ((1 : ℝ) / 3) ^ 2) = 1350 := by norm_num
  push_cast
  rw [hcoef]
  linarith

end CslibFrontierTests.Crypto.NonMalleableCode
