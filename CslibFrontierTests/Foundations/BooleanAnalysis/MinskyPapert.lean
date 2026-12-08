/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert

/-!
# Client Tests for Minsky–Papert Threshold Degree Lower Bounds

Exercises `CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert`:
1. Boundary cases `m = 0` and `m = 1` of `isPTF_tribes` and `le_of_isPTF_tribes`.
2. Concrete multi-block Minsky–Papert symmetrization
   (`exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage`) on a degree-`1` sum over two blocks.
3. Exact threshold degree witnesses for `tribes (4 * m ^ 2) m` at `m = 1, 2, 3`, and general
   `min_sqrt_le_of_isPTF_tribes` on `tribes 9 5` and `tribes 1 3`.
4. Depth-2 AC⁰ separations (`minskyPapertLang_mem_AC0GateDepth_two`, `minskyPapertLang_slice_cube`,
   `not_forall_isPTF_minskyPapertLang`, `not_forall_isPTF_minskyPapertLang_of_littleO` on a
   constant degree envelope, and `exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF` for `d = 0, 2`).
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.MinskyPapert

open Cslib.BitString Cslib.Circuits.Boolean

/-! ### Boundary cases (`m = 0`, `m = 1`) and concrete Tribes degrees -/

example : IsPTF 0 (tribes 0 0) := isPTF_tribes 0 0

example : IsPTF 1 (tribes 1 1) ∧ ¬ IsPTF 0 (tribes 1 1) :=
  ⟨isPTF_tribes 1 1, fun h => by
    have := le_of_isPTF_tribes (m := 1) le_rfl (by decide) h
    omega⟩

example : IsPTF 1 (tribes (4 * 1 ^ 2) 1) ∧ ¬ IsPTF 0 (tribes (4 * 1 ^ 2) 1) :=
  ⟨isPTF_tribes (4 * 1 ^ 2) 1, not_isPTF_minskyPapert_of_lt (by decide)⟩

example : IsPTF 2 (tribes (4 * 2 ^ 2) 2) ∧ ¬ IsPTF 1 (tribes (4 * 2 ^ 2) 2) :=
  ⟨isPTF_tribes (4 * 2 ^ 2) 2, not_isPTF_minskyPapert_of_lt (by decide)⟩

example : IsPTF 3 (tribes (4 * 3 ^ 2) 3) ∧ ¬ IsPTF 2 (tribes (4 * 3 ^ 2) 3) :=
  ⟨isPTF_tribes (4 * 3 ^ 2) 3, not_isPTF_minskyPapert_of_lt (by decide)⟩

example {d : ℕ} (h : IsPTF d (tribes 9 5)) : 2 ≤ d := by
  have hle := min_sqrt_le_of_isPTF_tribes h
  have hsq : Nat.sqrt 9 = 3 := Nat.sqrt_eq' 3
  rw [hsq] at hle
  exact (show min 5 ((3 + 1) / 2) = 2 by decide) ▸ hle

example {d : ℕ} (h : IsPTF d (tribes 1 3)) : 1 ≤ d := by
  have hle := min_sqrt_le_of_isPTF_tribes h
  have hsq : Nat.sqrt 1 = 1 := Nat.sqrt_eq' 1
  rw [hsq] at hle
  exact (show min 3 ((1 + 1) / 2) = 1 by decide) ▸ hle

/-! ### Multi-block symmetrization witness -/

example : ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 1 ∧
    ∀ k : Fin 2 → ℕ, (∀ j, k j ≤ 2) →
      MvPolynomial.eval (fun j => (k j : ℝ)) Q =
        multiLayerAverage 2 2 (fun x => bitVal ℝ (x 0)) k :=
  exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage (bitVal_mem_lowDegree (0 : Fin (2 * 2)))

/-! ### Depth-2 AC⁰ language separation and strict PTF-degree hierarchy -/

example : minskyPapertLang ∈ AC0GateDepth 2 :=
  minskyPapertLang_mem_AC0GateDepth_two

example : minskyPapertLang.slice (2 * (4 * 2 ^ 2)) = tribes (4 * 2 ^ 2) 2 :=
  minskyPapertLang_slice_cube 2

example : ¬ ∀ n, IsPTF 5 (minskyPapertLang.slice n) :=
  not_forall_isPTF_minskyPapertLang ⟨6, by decide⟩

/-- A constant degree envelope `D _ = 5` is `o(n ^ (1 / 3))`, exercising the asymptotic theorem. -/
example : ¬ ∀ n, IsPTF 5 (minskyPapertLang.slice n) := by
  refine not_forall_isPTF_minskyPapertLang_of_littleO (D := fun _ => 5) fun c hc => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (5 / c)
  refine ⟨K ^ 3 + 1, fun n hn => ?_⟩
  have hKpos : (0 : ℝ) < K := (div_pos (by norm_num) hc).trans hK
  have hKc : (5 : ℝ) < c * (K : ℝ) := by
    have := (div_lt_iff₀ hc).1 hK
    linarith
  have hKcube : ((K : ℝ) ^ (3 : ℕ)) ≤ (n : ℝ) := by
    have hnat : K ^ 3 ≤ n := by omega
    exact_mod_cast hnat
  have hKpow : (K : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    calc (K : ℝ) = ((K : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
          norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hKcube (by norm_num)
  have hmul : c * (K : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left hKpow hc.le
  linarith

example : ∃ L ∈ AC0GateDepth 2,
    (∀ n, IsPTF 1 (L.slice n)) ∧ ¬ (∀ n, IsPTF 0 (L.slice n)) :=
  exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF 0

example : ∃ L ∈ AC0GateDepth 2,
    (∀ n, IsPTF 3 (L.slice n)) ∧ ¬ (∀ n, IsPTF 2 (L.slice n)) :=
  exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF 2

end CslibFrontierTests.Foundations.BooleanAnalysis.MinskyPapert
