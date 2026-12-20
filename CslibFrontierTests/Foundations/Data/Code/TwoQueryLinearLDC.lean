/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.Code.TwoQueryLinearLDC

import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# Non-vacuity tests for simple 2-query linear LDC and LCC bounds

Verifies joint satisfiability (and tightness) of:
* `Cslib.Code.TwoQueryLinearLDC.messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC`
  ([BrakensiekConlonGuruswamiHeNieSankar2026, Lemma 2.9]) via the 2-dimensional Hadamard/hypercube
  LDC (`n = 4, k = 2, δ = 1`) over `ZMod 2` and `ℚ`, attaining exact tightness `k = log₂ n / δ = 2`.
* `Cslib.Code.TwoQueryLinearLDC.messageLength_le_of_simpleTwoQueryLinearLCC_real`
  ([BrakensiekConlonGuruswamiHeNieSankar2026, Lemma 2.11]) via a 2-dimensional real moment-curve
  LCC on `n = 5` vertices with `C₅`-edge matchings (`δ = 2 / 5`).
-/

@[expose] public section

namespace Cslib.Code.Tests

open Finset Cslib.Combinatorics.Additive Cslib.Code.TwoQueryLinearLDC

/-! ### Tight `n = 4, k = 2, δ = 1` simple 2-query linear LDC over any field `K` -/

/-- The 4-vector 2-dimensional Hadamard/hypercube simple 2-query linear LDC (`n = 4, k = 2, δ = 1`)
over any field `K`, with `v₀ = e₀, v₁ = e₁, v₂ = 0, v₃ = e₀ + e₁`. -/
def hypercubeLDC (K : Type*) [Field K] : SimpleTwoQueryLinearLDC K 4 2 1 where
  hk_le := by decide
  vecs x j :=
    match x.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 3, _ => 1
    | _, _ => 0
  span_first := by
    rw [eq_top_iff]
    intro w _
    have hw : w = w 0 • (fun j : Fin 2 => if j.val = 0 then (1 : K) else 0) +
        w 1 • (fun j : Fin 2 => if j.val = 1 then (1 : K) else 0) := by
      ext j; fin_cases j <;> simp
    rw [hw]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (w 0) (Submodule.subset_span ⟨0, by ext j; fin_cases j <;> rfl⟩))
      (Submodule.smul_mem _ (w 1) (Submodule.subset_span ⟨1, by ext j; fin_cases j <;> rfl⟩))
  matching i := if i.val = 0 then {s(0, 2), s(3, 1)} else {s(1, 2), s(3, 0)}
  isMatching i := by
    fin_cases i <;>
    · constructor
      · intro e he
        simp only [↓reduceIte, one_ne_zero, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> decide
      · intro e₁ he₁ e₂ he₂ hne v hv
        simp only [↓reduceIte, one_ne_zero, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact hne rfl
        · fin_cases v <;> simp_all
        · fin_cases v <;> simp_all
        · exact hne rfl
  card_ge i := by
    fin_cases i
    · have hc : ({s((0 : Fin 4), 2), s(3, 1)} : Finset (Sym2 (Fin 4))).card = 2 :=
        Finset.card_pair (by decide)
      simp only [↓reduceIte, hc]; norm_num
    · have hc : ({s((1 : Fin 4), 2), s(3, 0)} : Finset (Sym2 (Fin 4))).card = 2 :=
        Finset.card_pair (by decide)
      simp only [one_ne_zero, ↓reduceIte, hc]; norm_num
  diff_mem i a b hab := by
    fin_cases i <;>
    · simp only [↓reduceIte, one_ne_zero, Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_iff] at hab
      rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨1, one_ne_zero, by ext j; fin_cases j <;> simp⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by ext j; fin_cases j <;> simp⟩
      · exact ⟨1, one_ne_zero, by ext j; fin_cases j <;> simp⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by ext j; fin_cases j <;> simp⟩

/-- Tightness and non-vacuity of Lemma 2.9 over `ZMod 2` and `ℚ`: `k = 2 = log₂ 4 / 1`. -/
example :
    ((2 : ℕ) : ℝ) ≤ Real.logb 2 ((4 : ℕ) : ℝ) / 1 ∧ Real.logb 2 ((4 : ℕ) : ℝ) / 1 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZ2 := messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC
    (by norm_num) (by norm_num) (hypercubeLDC (ZMod 2))
  have _hQ := messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC
    (by norm_num) (by norm_num) (hypercubeLDC ℚ)
  refine ⟨hZ2, ?_⟩
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-! ### Non-vacuity witness for Lemma 2.11: real simple 2-query linear LCC (`n = 5, k = 2`) -/

/-- Moment-curve 2-dimensional real simple 2-query linear LCC on `n = 5` vertices with `C₅`-edge
matchings (`δ = 2 / 5`). -/
def momentCurveLCC : SimpleTwoQueryLinearLCC ℝ 5 2 (2 / 5) where
  vecs i j := if j.val = 0 then 1 else (i.val : ℝ)
  span_all := by
    rw [eq_top_iff]
    intro w _
    have hw : w = (w 0 - w 1) • (fun j : Fin 2 => if j.val = 0 then (1 : ℝ) else 0) +
        w 1 • (fun j : Fin 2 => if j.val = 0 then (1 : ℝ) else 1) := by
      ext j; fin_cases j <;> simp
    rw [hw]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by ext j; fin_cases j <;> simp⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by ext j; fin_cases j <;> simp⟩))
  matching i := {s(i + 1, i + 2)}
  isMatching i :=
    ⟨fun e he => by rw [Finset.mem_singleton.mp he]; fin_cases i <;> decide,
     fun e₁ he₁ e₂ he₂ hne => by
       rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne; exact absurd rfl hne⟩
  avoids_self i e he := by rw [Finset.mem_singleton.mp he]; fin_cases i <;> decide
  card_ge i := by rw [Finset.card_singleton]; norm_num
  mem_span_pair i a b hab := by
    have heq : s(a, b) = s(i + 1, i + 2) := Finset.mem_singleton.mp hab
    have hne : a ≠ b := fun h => by
      subst h; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact absurd (h1.symm.trans h2) (by fin_cases i <;> decide)
    have hdiff : ((b.val : ℝ) - (a.val : ℝ)) ≠ 0 := fun h0 =>
      hne (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h0).symm))
    rw [Submodule.mem_span_pair]
    refine ⟨((b.val : ℝ) - (i.val : ℝ)) / ((b.val : ℝ) - (a.val : ℝ)),
      ((i.val : ℝ) - (a.val : ℝ)) / ((b.val : ℝ) - (a.val : ℝ)), ?_⟩
    ext j; fin_cases j
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, mul_one]
      field_simp [hdiff]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte]
      field_simp [hdiff]; ring
  edge_disjoint i j hij := by
    rw [Finset.disjoint_singleton]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Non-vacuity of Lemma 2.11 over `ℝ` (`k = 2 ≤ 36 / (2 / 5) = 90`). -/
example : ((2 : ℕ) : ℝ) ≤ 36 / (2 / 5 : ℝ) :=
  messageLength_le_of_simpleTwoQueryLinearLCC_real (by norm_num) momentCurveLCC

end Cslib.Code.Tests
