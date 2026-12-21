/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Complexity
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Decode
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Concrete instances of the direct-product decoder

The decoder is evaluated on a perfect direct product of `not` on `Bool`. The trial count is
compared with a direct computation, and the per-seed theorem is instantiated at `ε = 1/2`,
`δ = 1`, which shows that its hypotheses are satisfiable.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.IJKWDecode

open Cslib.Circuits.Boolean.DirectProduct Finset

/-- The perfect direct product of `not`. -/
private def notK (k : ℕ) (y : Fin k → Bool) : Fin k → Bool := fun j => !y j

/-! ### The decoder -/

-- A trial with free position `1 ∉ {0}`: the tuple is `b₀ = (true, false)` on `{0}` and `x` at `1`.
example : trialTuple {0} ![true, false] false ((1 : Fin 2), ![false, false]) = ![true, false] := by
  ext i
  rw [trialTuple_eq]
  fin_cases i <;> decide

-- The perfect product accepts that trial, so the decoder outputs `not false = true`.
example : dpDecode (notK 2) false {0} ![true, false] ![((1 : Fin 2), ![false, false])] false =
    true := by
  change dpDecode (notK 2) false {0} ![true, false]
    (Fin.cons ((1 : Fin 2), ![false, false]) ![]) false = true
  rw [dpDecode_cons, dpDecode_zero, accepts_eq]
  simp [notK, trialTuple_eq]

-- With no trial accepted (the only free position lies in `P`), the decoder outputs the default.
example : dpDecode (notK 2) false {0, 1} ![true, false] ![((1 : Fin 2), ![false, false])] false =
    false := by
  change dpDecode (notK 2) false {0, 1} ![true, false]
    (Fin.cons ((1 : Fin 2), ![false, false]) ![]) false = false
  rw [dpDecode_cons, dpDecode_zero, accepts_eq]
  simp

/-! ### Counting trials -/

-- For `k = 2` and `P = {0}`, the trials with free position outside `P` whose tuple has `x = true`
-- at that position number `2 ^ 2` times the single pair `(1, (true, true))`.
example : #{t : Trial Bool 2 | t.1 ∉ ({0} : Finset (Fin 2)) ∧
      (fun j y => y j = true) t.1 (trialTuple {0} ![true, false] true t)} =
    Fintype.card Bool ^ (#({0} : Finset (Fin 2)) + 1) *
      #{p : Fin 2 × (Fin 2 → Bool) | p.1 ∉ ({0} : Finset (Fin 2)) ∧
        (∀ i ∈ ({0} : Finset (Fin 2)), p.2 i = ![true, false] i) ∧ p.2 p.1 = true ∧
          p.2 p.1 = true} :=
  card_filter_trialTuple {0} ![true, false] true fun j y => y j = true

example : #{t : Trial Bool 2 | t.1 ∉ ({0} : Finset (Fin 2)) ∧
      (trialTuple {0} ![true, false] true t) t.1 = true} = 4 := by
  simp only [trialTuple_eq]
  decide

/-! ### The per-seed theorem -/

private theorem log_four_lt : Real.log 4 < 1.3863 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

private theorem log_sixteen_lt : Real.log 16 < 2.7726 := by
  have h : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

-- With `P = ∅`, every tuple is consistent and a perfect product has no disagreements, so the
-- hypotheses hold for `k = 178` and `m = 45`: half of the trial vectors decode `not` with error
-- at most `1`, that is, on at least one of the two inputs.
example : (Fintype.card (Trial Bool 178) ^ 45 : ℝ) / 2 ≤
    #{v : Fin 45 → Trial Bool 178 |
      (#{x | dpDecode (notK 178) false ∅ (fun _ => false) v x ≠ !x} : ℝ) ≤
        1 / 2 * Fintype.card Bool} := by
  have hcons : consistent (notK 178) ∅ (fun _ => false) = univ := by
    ext y; simp
  have hdis : ∀ y, disagreements (notK 178) (fun x => !x) y = ∅ := by
    intro y; ext j; simp [notK]
  refine card_filter_dpDecode_err_le_ge (notK 178) (fun x => !x) false ∅ (fun _ => false) 45
    (ε := 1 / 2) (δ := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (by simp) ?_ ?_ ?_ ?_
  · rw [compl_empty, card_univ, Fintype.card_fin]
    norm_num [div_div_eq_mul_div]
    linarith [log_four_lt]
  · norm_num
    linarith [log_sixteen_lt]
  · rw [hcons, compl_empty, card_univ, card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin]
    norm_num
  · simp only [hcons, hdis, card_empty, Nat.cast_zero]
    norm_num

end CslibFrontierTests.IJKWDecode

/-! ### Decoder circuit complexity and counting-bound checks -/

namespace CslibFrontierTests.IJKWDecodeComplexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.DirectProduct Finset

example : complexity interpretation
    (single fun x : BitString 3 => if x 0 then x 1 else x 2) ≤ 4 := by
  have h := complexity_ite_le (fun x : BitString 3 => x 0) (fun x => x 1) (fun x => x 2)
  have h0 : complexity interpretation (single fun x : BitString 3 => x 0) ≤ 0 := by simp
  have h1 : complexity interpretation (single fun x : BitString 3 => x 1) ≤ 0 := by simp
  have h2 : complexity interpretation (single fun x : BitString 3 => x 2) ≤ 0 := by simp
  exact h.trans (by omega)

example : complexity interpretation
    (single fun x : BitString 3 => decide (∀ i ∈ (univ : Finset (Fin 3)), x i = true)) ≤ 4 := by
  simpa using complexity_decide_forall_mem_le (univ : Finset (Fin 3)) (fun i x => x i) (c := 0)
    fun i _ => by simp

example : complexity interpretation
    (single fun x : BitString 3 => decide (∃ i ∈ (univ : Finset (Fin 3)), x i = true)) ≤ 4 := by
  simpa using complexity_decide_exists_mem_le (univ : Finset (Fin 3)) (fun i x => x i) (c := 0)
    fun i _ => by simp

example {k : ℕ} (P : Finset (Fin k)) (b₀ : Fin k → BitString 1) {m : ℕ}
    (v : Fin m → Trial (BitString 1) k) :
    complexity interpretation (single (dpDecode (fun z j => z j 0) false P b₀ v)) ≤
      m * (#P + 1) * 4 + 3 * m + 1 := by
  simpa using complexity_dpDecode_le (fun z j => z j 0) false P b₀ v (c := 0) fun j => by simp

example (b₀ : Fin 2 → BitString 1) (v : Fin 2 → Trial (BitString 1) 2) :
    complexity interpretation (single (dpDecode (fun z j => z j 0) false {0} b₀ v)) ≤ 23 :=
  complexity_dpDecode_le (fun z j => z j 0) false {0} b₀ v (c := 0) fun j => by simp

example {k : ℕ} (P : Finset (Fin k)) (b₀ : Fin k → BitString 1) {m : ℕ}
    (v : Fin m → Trial (BitString 1) k) :
    complexity interpretation (single fun wx : BitString (k + 1) =>
      dpDecode (fun (z : Fin k → BitString 1) j => wx (Fin.castAdd 1 j) && z j 0) false P b₀ v
        fun i => wx (Fin.natAdd k i)) ≤ m * (#P + 1) * 12 + 1 := by
  refine (complexity_dpDecode_answers_le (fun w (z : Fin k → BitString 1) j => w j && z j 0) false
    P b₀ v (c := 1) fun j => (complexity_and_le _ _).trans ?_).trans_eq (by norm_num)
  simp

example : computableFunctionsLogBound 2 3 = 36 := by decide

end CslibFrontierTests.IJKWDecodeComplexity
