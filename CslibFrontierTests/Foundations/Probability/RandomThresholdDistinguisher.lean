/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Probability.RandomThresholdDistinguisher

set_option linter.privateModule false

/-!
# Strict Client Tests for `Cslib.Probability.RandomThresholdDistinguisher`

Exercises Part A (`thresholdAcceptProb`, `intervalIntegral_thresholdAcceptProb`,
`abs_thresholdAcceptProb_sub_le`, `abs_thresholdAcceptProb_sup'_sub_le`,
`expected_abs_thresholdAcceptProb_four_fifths_sub_le`,
`avg_abs_thresholdAcceptProb_four_fifths_sub_le`), Part B (`OracleTree`, `abs_avgFun_prgAdv_le`,
`avgFun_prgAdv_sq_le`, `prob_abs_prgAdv_ge_le`, `prob_abs_prgAdv_ge_le_two_pow`, randomized-mixture
lifts `avgFun_mix_prgAdv_sq_le` / `prob_abs_mix_prgAdv_ge_le` / `prob_abs_mix_prgAdv_ge_le_two_pow`,
and the `n = 8` refutation witnesses `zeroQuery_refutes_three_quarters` and
`zeroQueryFirstBit_refutes_three_quarters`), plus the `@[simp]` / `scoped grind` API.
-/

namespace CslibFrontierTests.Foundations.Probability.RandomThresholdDistinguisher

open Finset
open Cslib.Probability.RandomThresholdDistinguisher
open scoped Cslib.Probability.RandomThresholdDistinguisher

/-! ### Part A: Random-threshold score comparison witnesses -/

/-- Concrete evaluation, integral identity, Lipschitz contraction, and supremum comparison on
`[4/5, 1]`. -/
example :
    thresholdAcceptProb (4 / 5) 1 (9 / 10) = 1 / 2 ∧
    ((1 : ℝ) - 4 / 5)⁻¹ * ∫ θ in (4 / 5 : ℝ)..1, (if θ ≤ (9 / 10 : ℝ) then (1 : ℝ) else 0) =
      1 / 2 ∧
    |thresholdAcceptProb (4 / 5) 1 (9 / 10) - thresholdAcceptProb (4 / 5) 1 (17 / 20)| ≤ 1 / 4 ∧
    |thresholdAcceptProb (4 / 5) 1 ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty
          (fun k => if k.val = 0 then (9 / 10 : ℝ) else 4 / 5)) -
        thresholdAcceptProb (4 / 5) 1 ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty
          (fun k => if k.val = 0 then (17 / 20 : ℝ) else 4 / 5))| ≤ 1 / 4 := by
  have hval : thresholdAcceptProb (4 / 5) 1 (9 / 10) = 1 / 2 := by
    rw [thresholdAcceptProb_eq_div_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [intervalIntegral_thresholdAcceptProb (by norm_num), hval]
  · have h := abs_thresholdAcceptProb_sub_le (a := 4 / 5) (b := 1) (by norm_num) (9 / 10) (17 / 20)
    norm_num at h
    exact h
  · have h := abs_thresholdAcceptProb_sup'_sub_le (K := (Finset.univ : Finset (Fin 2)))
      univ_nonempty (a := 4 / 5) (b := 1) (by norm_num)
      (fun k => if k.val = 0 then (9 / 10 : ℝ) else 4 / 5)
      (fun k => if k.val = 0 then (17 / 20 : ℝ) else 4 / 5)
    have hsup : (Finset.univ : Finset (Fin 2)).sup' univ_nonempty
        (fun k => |(if k.val = 0 then (9 / 10 : ℝ) else 4 / 5) -
          (if k.val = 0 then (17 / 20 : ℝ) else 4 / 5)|) ≤ 1 / 20 := by
      refine sup'_le univ_nonempty _ fun k _ => ?_
      by_cases hk : k.val = 0 <;> simp only [hk, ite_true, ite_false] <;> norm_num
    have h5 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
    rw [h5] at h
    linarith

/-- Non-uniform weighted tail-to-expectation witness for
`expected_abs_thresholdAcceptProb_four_fifths_sub_le` on `Ω = Fin 3` (`w = [1/2, 1/4, 1/4]`,
`η = 1/4`, `δ = 1/20`, total bound `≤ 1/2`). -/
example :
    let w : Fin 3 → ℝ := fun ω => if ω.val = 0 then 1 / 2 else 1 / 4
    let s₁ : Fin 3 → Fin 2 → ℝ := fun ω k =>
      if ω.val = 2 then (if k.val = 0 then 1 else 0) else (9 / 10 : ℝ)
    let s₂ : Fin 3 → Fin 2 → ℝ := fun ω _ =>
      if ω.val = 2 then (4 / 5 : ℝ) else (88 / 100 : ℝ)
    ∑ ω : Fin 3, w ω *
        |thresholdAcceptProb (4 / 5) 1 ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty (s₁ ω)) -
          thresholdAcceptProb (4 / 5) 1
            ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty (s₂ ω))| ≤
      1 / 2 := by
  intro w s₁ s₂
  have hw_nn : ∀ ω : Fin 3, 0 ≤ w ω := fun ω => by
    by_cases h0 : ω.val = 0 <;> simp only [w, h0, ite_true, ite_false] <;> norm_num
  have hw_sum : ∑ ω : Fin 3, w ω = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [w]
  have hbad : (Finset.univ.filter (fun ω : Fin 3 =>
      ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|)).sum w ≤ 1 / 4 := by
    have hsub : Finset.univ.filter (fun ω : Fin 3 =>
        ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|) ⊆ {2} := by
      intro ω hω
      obtain ⟨k, _, hk⟩ := (mem_filter.1 hω).2
      by_cases h2 : ω.val = 2
      · exact mem_singleton.2 (Fin.ext h2)
      · exfalso
        simp only [s₁, s₂, h2, ite_false] at hk
        norm_num at hk
    calc (Finset.univ.filter (fun ω : Fin 3 =>
            ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|)).sum w
        ≤ ({2} : Finset (Fin 3)).sum w := sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hw_nn ω
      _ = 1 / 4 := by simp [w]
  have h := expected_abs_thresholdAcceptProb_four_fifths_sub_le hw_nn hw_sum
    (K := (Finset.univ : Finset (Fin 2))) univ_nonempty s₁ s₂ (δ := 1 / 20) (η := 1 / 4)
    (by norm_num) (by convert hbad)
  linarith

/-- Concrete tail-to-expectation transfer witness on `[4/5, 1]` over `Ω = Fin 4`, `K = Fin 2`:
with 1 bad outcome (`η = 1/4`) and good-outcome score gap `≤ δ = 1/20`, the expected threshold
acceptance gap is at most `1/4 + 5 * (1/20) = 1/2`. -/
example :
    let s₁ : Fin 4 → Fin 2 → ℝ := fun ω k =>
      if ω.val = 0 then (if k.val = 0 then 1 else 0) else (9 / 10 : ℝ)
    let s₂ : Fin 4 → Fin 2 → ℝ := fun ω _ =>
      if ω.val = 0 then (4 / 5 : ℝ) else (88 / 100 : ℝ)
    ((Fintype.card (Fin 4) : ℝ)⁻¹ *
      ∑ ω : Fin 4,
        |thresholdAcceptProb (4 / 5) 1 ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty (s₁ ω)) -
          thresholdAcceptProb (4 / 5) 1
            ((Finset.univ : Finset (Fin 2)).sup' univ_nonempty (s₂ ω))|) ≤
      1 / 2 := by
  intro s₁ s₂
  have hbad : (Fintype.card (Fin 4) : ℝ)⁻¹ *
      ((Finset.univ.filter (fun ω : Fin 4 =>
        ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|)).card : ℝ) ≤
      1 / 4 := by
    have hsub : Finset.univ.filter (fun ω : Fin 4 =>
        ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|) ⊆ {0} := by
      intro ω hω
      obtain ⟨k, _, hk⟩ := (mem_filter.1 hω).2
      by_cases h0 : ω.val = 0
      · exact mem_singleton.2 (Fin.ext h0)
      · exfalso
        simp only [s₁, s₂, h0, ite_false] at hk
        norm_num at hk
    have hcard : (Finset.univ.filter (fun ω : Fin 4 =>
        ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|)).card ≤ 1 :=
      (card_le_card hsub).trans (by simp)
    have hcast : ((Finset.univ.filter (fun ω : Fin 4 =>
        ∃ k ∈ (Finset.univ : Finset (Fin 2)), (1 / 20 : ℝ) ≤ |s₁ ω k - s₂ ω k|)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    have h4 : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
    rw [h4]
    linarith
  have h := avg_abs_thresholdAcceptProb_four_fifths_sub_le (K := (Finset.univ : Finset (Fin 2)))
    univ_nonempty s₁ s₂ (δ := 1 / 20) (η := 1 / 4) (by norm_num) (by convert hbad)
  linarith

/-! ### Part B: Adaptive oracle query trees & random-function PRG witnesses -/

/-- A concrete adaptive 2-query oracle tree on `S = Fin 4`, `Y = Bool` that branches on the first
oracle answer `G 0` to choose whether to query `1` or `2`. -/
private def adaptiveTree : OracleTree (Fin 4) Bool Bool :=
  .query 0 (fun b => if b then .query 1 (fun c => .ret c) else .query 2 (fun c => .ret (!c)))

/-- Concrete evaluation, query-set, depth, and agreement witness for `adaptiveTree`. -/
example :
    adaptiveTree.depth = 2 ∧
    adaptiveTree.queries (fun i : Fin 4 => i.val == 0) = {0, 1} ∧
    adaptiveTree.queries (fun _ : Fin 4 => false) = {0, 2} ∧
    adaptiveTree.eval (fun i : Fin 4 => i.val == 0) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold adaptiveTree
    simp only [OracleTree.depth_query, Fintype.univ_bool]
    decide
  · unfold adaptiveTree
    simp only [OracleTree.queries_query]
    decide
  · unfold adaptiveTree
    simp only [OracleTree.queries_query]
    decide
  · unfold adaptiveTree
    simp only [OracleTree.eval_query]
    decide

/-- Concrete strictly nontrivial (`< 1`) PRG security witnesses (`abs_avgFun_prgAdv_le`,
`avgFun_prgAdv_sq_le`, `prob_abs_prgAdv_ge_le`, `prob_abs_prgAdv_ge_le_two_pow`) on
`S = Fin 256`, `Y = Bool` (`n = 8`, `q = 1 ≤ 2^(8/4)`, `ε = 1/2`), yielding `≤ 9/64 < 1` and
`≤ 9/16 < 1`. -/
example :
    let T : Bool → OracleTree (Fin 256) Bool Bool :=
      fun y => .query 0 (fun b => .ret (y == b))
    |avgFun (prgAdv T)| ≤ 1 / 256 ∧
    avgFun (fun G => (prgAdv T G) ^ 2) ≤ 9 / 256 ∧
    probFun (fun G => (1 / 2 : ℝ) ≤ |prgAdv T G|) ≤ 9 / 64 ∧
    probFun (fun G => (1 / 2 : ℝ) ≤ |prgAdv T G|) ≤ 9 / 16 := by
  intro T
  have hq : ∀ y : Bool, (T y).depth ≤ 1 := by
    intro y
    simp only [T, OracleTree.depth_query, OracleTree.depth_ret]
    decide
  have h1 := abs_avgFun_prgAdv_le T hq
  have h2 := avgFun_prgAdv_sq_le T hq
  have h3 := prob_abs_prgAdv_ge_le T hq (ε := 1 / 2) (by norm_num)
  have h4 := prob_abs_prgAdv_ge_le_two_pow T (n := 8)
    (by rw [Fintype.card_fin]; norm_num) (by decide) hq
    (ε := 1 / 2) (by norm_num)
  have h256 : (Fintype.card (Fin 256) : ℝ) = 256 := by norm_num
  rw [h256] at h1 h2 h3
  norm_num at h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Concrete randomized-mixture PRG security witnesses (`avgFun_mix_prgAdv_sq_le`,
`prob_abs_mix_prgAdv_ge_le`, `prob_abs_mix_prgAdv_ge_le_two_pow`) for an equal mixture of two
`1`-query adaptive trees on `S = Fin 256`, `Y = Bool` (`n = 8`, `ε = 1/2`, bounds `9/64 < 1` and
`9/16 < 1`). -/
example :
    let w : Bool → ℝ := fun _ => 1 / 2
    let T : Bool → Bool → OracleTree (Fin 256) Bool Bool :=
      fun r y => if r then .query 0 (fun b => .ret (y == b))
        else .query 1 (fun b => .ret (y != b))
    avgFun (fun G => (mixPrgAdv w T G) ^ 2) ≤ 9 / 256 ∧
    probFun (fun G => (1 / 2 : ℝ) ≤ |mixPrgAdv w T G|) ≤ 9 / 64 ∧
    probFun (fun G => (1 / 2 : ℝ) ≤ |mixPrgAdv w T G|) ≤ 9 / 16 := by
  intro w T
  have hw_nn : ∀ r : Bool, 0 ≤ w r := fun _ => by norm_num [w]
  have hw_sum : ∑ r : Bool, w r = 1 := by rw [Fintype.sum_bool]; norm_num [w]
  have hq : ∀ r y : Bool, (T r y).depth ≤ 1 := by
    intro r y
    cases r
    · simp only [T, Bool.false_eq_true, ite_false, OracleTree.depth_query, OracleTree.depth_ret]
      decide
    · simp only [T, eq_self, ite_true, OracleTree.depth_query, OracleTree.depth_ret]
      decide
  have h2 := avgFun_mix_prgAdv_sq_le hw_nn hw_sum T hq
  have h3 := prob_abs_mix_prgAdv_ge_le hw_nn hw_sum T hq (ε := 1 / 2) (by norm_num)
  have h4 := prob_abs_mix_prgAdv_ge_le_two_pow hw_nn hw_sum T (n := 8)
    (by rw [Fintype.card_fin]; norm_num) (by decide) hq
    (ε := 1 / 2) (by norm_num)
  have h256 : (Fintype.card (Fin 256) : ℝ) = 256 := by norm_num
  rw [h256] at h2 h3
  norm_num at h4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Concrete exact moments and `n = 8` refutation witnesses for both `Bool`-valued
(`zeroQuery_refutes_three_quarters`) and length-expanding `Fin (8 + 4) → Bool`
(`zeroQueryFirstBit_refutes_three_quarters`) `0`-query distinguishers. -/
example :
    avgFun (fun G : Fin 4 → Bool => (prgAdv (zeroQueryDistinguisher 4) G) ^ 2) = 1 / 16 ∧
    avgFun (fun G : Fin 4 → Bool => (prgAdv (zeroQueryDistinguisher 4) G) ^ 4) = 5 / 512 ∧
    1 / (2 * Real.sqrt 768) ≤
      avgFun (fun G : Fin 256 → Bool => |prgAdv (zeroQueryDistinguisher 256) G|) ∧
    (2 : ℝ) ^ (-(3 * (8 : ℝ) / 4)) <
      avgFun (fun G : Fin (2 ^ 8) → Bool => |prgAdv (zeroQueryDistinguisher (2 ^ 8)) G|) ∧
    (2 : ℝ) ^ (-(3 * (8 : ℝ) / 4)) <
      avgFun (fun G : Fin (2 ^ 8) → (Fin (8 + 4) → Bool) =>
        |prgAdv (zeroQueryFirstBitDistinguisher (2 ^ 8) (8 + 4) (by decide)) G|) := by
  refine ⟨?_, ?_, ?_, zeroQuery_refutes_three_quarters (n := 8) (by decide),
    zeroQueryFirstBit_refutes_three_quarters (n := 8) (r := 4) (by decide)⟩
  · rw [zeroQuery_avgFun_prgAdv_sq (by decide)]; norm_num
  · rw [zeroQuery_avgFun_prgAdv_pow_four (by decide)]; norm_num
  · simpa only [Nat.cast_ofNat, show (3 : ℝ) * 256 = 768 by norm_num] using
      zeroQuery_avgFun_abs_prgAdv_ge (N := 256) (by decide)

/-! ### Automation API checks (`@[simp]` and `scoped grind`) -/

example {a b : ℝ} (hab : a < b) : thresholdAcceptProb a b a = 0 := by simp [hab]
example {a b : ℝ} (hab : a < b) : thresholdAcceptProb a b b = 1 := by simp [hab]
example (a b x : ℝ) : 0 ≤ thresholdAcceptProb a b x ∧ thresholdAcceptProb a b x ≤ 1 := by grind
example {a b : ℝ} (hab : a < b) :
    thresholdAcceptProb a b a + thresholdAcceptProb a b b = 1 := by grind

example {S Y α : Type*} (a : α) (G : S → Y) :
    (OracleTree.ret a : OracleTree S Y α).eval G = a := by simp

example {S Y α : Type*} [DecidableEq S] (a : α) (G : S → Y) :
    (OracleTree.ret a : OracleTree S Y α).queries G = ∅ := by simp

example {S Y α : Type*} [Fintype Y] (a : α) :
    (OracleTree.ret a : OracleTree S Y α).depth = 0 := by simp

example {S Y α : Type*} (s : S) (k : Y → OracleTree S Y α) (G : S → Y) :
    (OracleTree.query s k).eval G = (k (G s)).eval G := by grind

example {S Y α : Type*} [DecidableEq S] (s : S) (k : Y → OracleTree S Y α) (G : S → Y) :
    (OracleTree.query s k).queries G = insert s ((k (G s)).queries G) := by grind

example {S Y α : Type*} [DecidableEq S] [Fintype Y] (t : OracleTree S Y α) (G : S → Y) :
    (t.queries G).card ≤ t.depth := by grind

example {S Y α : Type*} [DecidableEq S] [Fintype Y] (s : S) (k : Y → OracleTree S Y α)
    (G : S → Y) :
    ((OracleTree.query s k).queries G).card ≤ 1 + Finset.univ.sup (fun y => (k y).depth) := by
  grind

end CslibFrontierTests.Foundations.Probability.RandomThresholdDistinguisher
