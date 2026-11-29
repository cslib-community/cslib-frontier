/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chvátal's Hypergeometric Hoeffding Tail Inequality

Proves Chvátal's exponential lower tail inequality for hypergeometric sampling without
replacement on a finite universe: if a subset `A` of a finite type `α` has density at least `p`,
then the fraction of `r`-element subsets intersecting `A` in fewer than `(p - t) * r` elements is
strictly less than `exp (-2 * t^2 * r)`.

## Main results

- `Cslib.Hypergeometric.bernoulli_mgf_le_exp`:
  Bernoulli Hoeffding moment generating function bound `1 - u + u * exp s ≤ exp (u * s + s^2 / 8)`.
- `Cslib.Hypergeometric.chvatal_hypergeometric_tail`:
  exponential lower tail bound for sampling without replacement.
-/

public section

namespace Cslib.Hypergeometric

open scoped BigOperators

/-- Bernoulli Hoeffding moment generating function bound: for all `u ∈ [0, 1]` and `s ≥ 0`,
`1 - u + u * exp s ≤ exp (u * s + s^2 / 8)`. -/
theorem bernoulli_mgf_le_exp {u s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 0 ≤ s) :
    1 - u + u * Real.exp s ≤ Real.exp (u * s + s ^ 2 / 8) := by
  by_cases h0 : u = 0
  · subst h0; simp only [sub_zero, zero_mul, add_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : u = 1
  · subst h1; simp only [sub_self, one_mul, zero_add]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg s])
  have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
  have hu1' : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 h1)
  have hpos : ∀ x : ℝ, 0 < 1 - u + u * Real.exp x := fun x => by
    have := Real.exp_pos x; positivity
  let g : ℝ → ℝ := fun x => 1 - u + u * Real.exp x
  let ψ : ℝ → ℝ := fun x => Real.log (g x) - u * x - x ^ 2 / 8
  let ψ' : ℝ → ℝ := fun x => u * Real.exp x / g x - u - x / 4
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (u * Real.exp x) x := fun x => by
    have h1 := (Real.hasDerivAt_exp x).const_mul u
    simpa [g] using h1.const_add (1 - u)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x => by
    have hlog : HasDerivAt (fun t => Real.log (g t)) (u * Real.exp x / g x) x :=
      (hg_deriv x).log (hpos x).ne'
    have hlin : HasDerivAt (fun t => u * t) u x := by
      simpa using (hasDerivAt_id x).const_mul u
    have hsq : HasDerivAt (fun t => t ^ 2 / 8) (x / 4) x := by
      have h := (hasDerivAt_pow 2 x).div_const 8
      convert h using 1; ring
    exact (hlog.sub hlin).sub hsq
  have hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ'
      ((u * Real.exp x / g x) * (1 - u * Real.exp x / g x) - 1 / 4) x := fun x => by
    have hnum : HasDerivAt (fun t => u * Real.exp t) (u * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul u
    have hquot := hnum.div (hg_deriv x) (hpos x).ne'
    have hq_simp : (u * Real.exp x * g x - u * Real.exp x * (u * Real.exp x)) / g x ^ 2 =
        (u * Real.exp x / g x) * (1 - u * Real.exp x / g x) := by
      have hgne : g x ≠ 0 := (hpos x).ne'
      field_simp [hgne]
    rw [hq_simp] at hquot
    have hlin : HasDerivAt (fun t => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact (hquot.sub_const u).sub hlin
  have hψ'_anti : Antitone ψ' := by
    refine antitone_of_deriv_nonpos (fun x => (hψ'_deriv x).differentiableAt) fun x => ?_
    rw [(hψ'_deriv x).deriv]
    nlinarith [sq_nonneg (u * Real.exp x / g x - 1 / 2)]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', g]
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hψ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hψ_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hψ_deriv x).deriv]
    exact (hψ'_anti (le_of_lt (by simpa [interior_Ici] using hx))).trans hψ'0.le
  have hψ_le : ψ s ≤ ψ 0 := hψ_anti (by simp) hs hs
  have hψ0 : ψ 0 = 0 := by simp [ψ, g]
  rw [hψ0] at hψ_le
  have hlog_le : Real.log (g s) ≤ u * s + s ^ 2 / 8 := by dsimp only [ψ] at hψ_le; linarith
  calc g s = Real.exp (Real.log (g s)) := (Real.exp_log (hpos s)).symm
    _ ≤ Real.exp (u * s + s ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

private theorem choose_div_choose_le_pow {M q : ℕ} (hMq : M ≤ q) (hq : 0 < q) :
    ∀ j : ℕ, j ≤ q → (M.choose j : ℝ) / (q.choose j : ℝ) ≤ ((M : ℝ) / (q : ℝ)) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hqj_pos : (0 : ℝ) < (q.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hqj1_pos : (0 : ℝ) < (q.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    by_cases hMj : M < j + 1
    · rw [Nat.choose_eq_zero_of_lt hMj, Nat.cast_zero, zero_div]
      positivity
    · push Not at hMj
      have hM_rec : (M.choose (j + 1) : ℝ) * (j + 1 : ℝ) = (M.choose j : ℝ) * (M - j : ℝ) := by
        have hnat := Nat.choose_succ_right_eq M j
        have hsub : j ≤ M := by omega
        have hcast : ((M.choose (j + 1) * (j + 1) : ℕ) : ℝ) =
            ((M.choose j * (M - j) : ℕ) : ℝ) := by
          exact_mod_cast (by linarith [hnat] : M.choose (j + 1) * (j + 1) = M.choose j * (M - j))
        push_cast [hsub] at hcast
        linarith
      have hq_rec : (q.choose (j + 1) : ℝ) * (j + 1 : ℝ) = (q.choose j : ℝ) * (q - j : ℝ) := by
        have hnat := Nat.choose_succ_right_eq q j
        have hsub : j ≤ q := by omega
        have hcast : ((q.choose (j + 1) * (j + 1) : ℕ) : ℝ) =
            ((q.choose j * (q - j) : ℕ) : ℝ) := by
          exact_mod_cast (by linarith [hnat] : q.choose (j + 1) * (j + 1) = q.choose j * (q - j))
        push_cast [hsub] at hcast
        linarith
      have hstep : (M.choose (j + 1) : ℝ) / (q.choose (j + 1) : ℝ) =
          ((M.choose j : ℝ) / (q.choose j : ℝ)) * (((M : ℝ) - j) / ((q : ℝ) - j)) := by
        have hqj_sub : (0 : ℝ) < (q : ℝ) - j := by
          have : (j : ℝ) < q := by exact_mod_cast (by omega : j < q)
          linarith
        have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
        rw [div_mul_div_comm, div_eq_div_iff hqj1_pos.ne' (mul_pos hqj_pos hqj_sub).ne']
        have h1 : (M.choose (j + 1) : ℝ) * ((q.choose j : ℝ) * ((q : ℝ) - j)) * (j + 1 : ℝ) =
            ((M.choose j : ℝ) * ((M : ℝ) - j)) * (q.choose (j + 1) : ℝ) * (j + 1 : ℝ) := by
          calc _ = ((M.choose (j + 1) : ℝ) * (j + 1 : ℝ)) *
                    ((q.choose j : ℝ) * ((q : ℝ) - j)) := by ring
            _ = ((M.choose j : ℝ) * ((M : ℝ) - j)) *
                    ((q.choose (j + 1) : ℝ) * (j + 1 : ℝ)) := by rw [hM_rec, hq_rec]
            _ = _ := by ring
        exact mul_right_cancel₀ hj1 h1
      have hfrac : ((M : ℝ) - j) / ((q : ℝ) - j) ≤ (M : ℝ) / (q : ℝ) := by
        have hqj_sub : (0 : ℝ) < (q : ℝ) - j := by
          have : (j : ℝ) < q := by exact_mod_cast (by omega : j < q)
          linarith
        rw [div_le_div_iff₀ hqj_sub hq_pos]
        have hMqR : (M : ℝ) ≤ q := by exact_mod_cast hMq
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hM_nn : (0 : ℝ) ≤ ((M : ℝ) - j) / ((q : ℝ) - j) := by
        have h1 : (j : ℝ) ≤ M := by exact_mod_cast (by omega : j ≤ M)
        have h2 : (j : ℝ) < q := by exact_mod_cast (by omega : j < q)
        exact div_nonneg (by linarith) (by linarith)
      rw [hstep, pow_succ]
      calc ((M.choose j : ℝ) / (q.choose j : ℝ)) * (((M : ℝ) - j) / ((q : ℝ) - j))
          ≤ ((M : ℝ) / (q : ℝ)) ^ j * (((M : ℝ) - j) / ((q : ℝ) - j)) :=
            mul_le_mul_of_nonneg_right (ih (by omega)) hM_nn
        _ ≤ ((M : ℝ) / (q : ℝ)) ^ j * ((M : ℝ) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)

private theorem sum_powersetCard_inter_choose {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) {r j : ℕ} (hj : j ≤ r) :
    ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), (S ∩ B).card.choose j =
      B.card.choose j * (Fintype.card α - j).choose (r - j) := by
  let P : Finset (Finset α × Finset α) :=
    (Finset.powersetCard r (Finset.univ : Finset α) ×ˢ Finset.powersetCard j B).filter
      fun p => p.2 ⊆ p.1
  have h1 : P.card = ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α),
      (S ∩ B).card.choose j := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.card_filter, ← Finset.card_powersetCard j (S ∩ B)]
    congr 1; ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  have h2 : P.card = B.card.choose j * (Fintype.card α - j).choose (r - j) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hcol : ∀ T ∈ Finset.powersetCard j B,
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), (if T ⊆ S then 1 else 0) =
          (Fintype.card α - j).choose (r - j) := by
      intro T hT
      have hTcard : T.card = j := (Finset.mem_powersetCard.mp hT).2
      rw [← Finset.card_filter]
      have hcard_sdiff : (Finset.univ \ T).card = Fintype.card α - j := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hTcard]
      rw [← hcard_sdiff, ← Finset.card_powersetCard (r - j) (Finset.univ \ T)]
      refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hTcard]
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [Finset.mem_filter] at hS₁ hS₂
        calc S₁ = S₁ \ T ∪ T := (Finset.sdiff_union_of_subset hS₁.2).symm
          _ = S₂ \ T ∪ T := by rw [hEq]
          _ = S₂ := Finset.sdiff_union_of_subset hS₂.2
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hdisj : Disjoint U T := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
        refine ⟨U ∪ T, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hU.2, hTcard]
          omega
        · exact Finset.union_sdiff_cancel_right hdisj
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  exact h1.symm.trans h2

/-- Chvátal's hypergeometric Hoeffding lower tail bound: for a finite universe `α` of size `q > 0`,
subset `A` of density at least `p`, sample size `r ≤ q`, and `t > 0`, the fraction of `r`-subsets
`S₁` satisfying `|S₁ ∩ A| < (p - t) * r` is strictly less than `exp (-2 * t^2 * r)`. -/
theorem chvatal_hypergeometric_tail {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) {p t : ℝ} {r : ℕ} (hq : 0 < Fintype.card α) (hr : r ≤ Fintype.card α)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (hA : p * (Fintype.card α : ℝ) ≤ (A.card : ℝ)) :
    (((Finset.powersetCard r (Finset.univ : Finset α)).filter fun S₁ =>
      ((S₁ ∩ A).card : ℝ) < (p - t) * (r : ℝ)).card : ℝ) /
      ((Fintype.card α).choose r : ℝ) <
      Real.exp (-2 * t ^ 2 * (r : ℝ)) := by
  set q := Fintype.card α
  set Ω := Finset.powersetCard r (Finset.univ : Finset α)
  set bad := Ω.filter fun S₁ => ((S₁ ∩ A).card : ℝ) < (p - t) * (r : ℝ)
  have hqr_pos : (0 : ℝ) < (q.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  by_cases hbad : bad.card = 0
  · rw [hbad, Nat.cast_zero, zero_div]
    exact Real.exp_pos _
  have hbad_ne : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad)
  have hr_pos : 0 < r := by
    obtain ⟨S₁, hS₁⟩ := hbad_ne
    have hlt := (Finset.mem_filter.mp hS₁).2
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.cast_zero, mul_zero] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) (S₁ ∩ A).card]
  set B : Finset α := Finset.univ \ A
  set M := B.card
  have hMq : M ≤ q := by
    have : M = q - A.card := by
      simp [M, B, q, Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    omega
  have hM_le : (M : ℝ) / (q : ℝ) ≤ 1 - p := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hsum : (M : ℝ) + (A.card : ℝ) = (q : ℝ) := by
      have hnat : M + A.card = q := by
        simp [M, B, q, Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Nat.sub_add_cancel (Finset.card_le_univ A)]
      exact_mod_cast hnat
    rw [div_le_iff₀ hq_pos]
    linarith
  set s : ℝ := 4 * t
  have hs_pos : 0 < s := by positivity
  set v : ℝ := Real.exp s - 1
  have hv_pos : 0 < v := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs_pos)
  set u : ℝ := 1 - p
  have hmarkov : (bad.card : ℝ) * Real.exp (s * ((u + t) * (r : ℝ))) <
      ∑ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ)) := by
    have hbad_lt : (bad.card : ℝ) * Real.exp (s * ((u + t) * (r : ℝ))) <
        ∑ S₁ ∈ bad, Real.exp (s * ((S₁ ∩ B).card : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_lt_sum_of_nonempty hbad_ne fun S₁ hS₁ => ?_
      rw [Finset.mem_filter] at hS₁
      have hcardS₁ : S₁.card = r := (Finset.mem_powersetCard.mp hS₁.1).2
      have hpart : (S₁ ∩ A).card + (S₁ ∩ B).card = r := by
        have hdisj : Disjoint (S₁ ∩ A) (S₁ ∩ B) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_inter, B, Finset.mem_sdiff] at hx1 hx2
          exact hx2.2.2 hx1.2
        have hunion : (S₁ ∩ A) ∪ (S₁ ∩ B) = S₁ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, B, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          by_cases hxA : x ∈ A <;> simp [hxA]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardS₁]
      have hY_gt : (u + t) * (r : ℝ) < ((S₁ ∩ B).card : ℝ) := by
        have hpartR : ((S₁ ∩ A).card : ℝ) + ((S₁ ∩ B).card : ℝ) = (r : ℝ) := by exact_mod_cast hpart
        have hlt := hS₁.2
        dsimp only [u]
        linarith
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hY_gt hs_pos)
    refine hbad_lt.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    intro S₁ _ _
    exact (Real.exp_pos _).le
  have hmgf : (∑ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ))) / (q.choose r : ℝ) ≤
      (p + u * Real.exp s) ^ r := by
    have hexpand : ∀ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ)) =
        ∑ j ∈ Finset.range (r + 1), ((S₁ ∩ B).card.choose j : ℝ) * v ^ j := by
      intro S₁ hS₁
      have hcardS₁ : S₁.card = r := (Finset.mem_powersetCard.mp hS₁).2
      have hle_r : (S₁ ∩ B).card ≤ r :=
        (Finset.card_le_card Finset.inter_subset_left).trans hcardS₁.le
      calc Real.exp (s * ((S₁ ∩ B).card : ℝ))
          = (Real.exp s) ^ (S₁ ∩ B).card := by rw [mul_comm, Real.exp_natCast_mul]
        _ = (v + 1) ^ (S₁ ∩ B).card := by simp [v]
        _ = ∑ j ∈ Finset.range ((S₁ ∩ B).card + 1),
              v ^ j * 1 ^ ((S₁ ∩ B).card - j) * ((S₁ ∩ B).card.choose j : ℝ) := by
            rw [add_pow]
        _ = ∑ j ∈ Finset.range ((S₁ ∩ B).card + 1), ((S₁ ∩ B).card.choose j : ℝ) * v ^ j := by
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j ∈ Finset.range (r + 1), ((S₁ ∩ B).card.choose j : ℝ) * v ^ j := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not => ?_
            simp only [Finset.mem_range, not_lt] at hj_not
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.sum_div]
    have hbinom : (p + u * Real.exp s) ^ r =
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (u * v) ^ j := by
      have hrew : p + u * Real.exp s = u * v + 1 := by dsimp only [u, v]; ring
      rw [hrew, add_pow]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hbinom]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsum_j : ∑ S₁ ∈ Ω, ((S₁ ∩ B).card.choose j : ℝ) * v ^ j =
        ((M.choose j * (q - j).choose (r - j) : ℕ) : ℝ) * v ^ j := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      congr 2
      exact sum_powersetCard_inter_choose B hjr
    rw [hsum_j, mul_div_right_comm]
    have habsorb : (q.choose r : ℝ) * (r.choose j : ℝ) =
        (q.choose j : ℝ) * ((q - j).choose (r - j) : ℝ) := by
      have hnat : q.choose r * r.choose j = q.choose j * (q - j).choose (r - j) :=
        Nat.choose_mul (n := q) hjr
      exact_mod_cast hnat
    have hqj_pos : (0 : ℝ) < (q.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hjr.trans hr))
    have hratio : ((M.choose j * (q - j).choose (r - j) : ℕ) : ℝ) / (q.choose r : ℝ) =
        (r.choose j : ℝ) * ((M.choose j : ℝ) / (q.choose j : ℝ)) := by
      rw [Nat.cast_mul, mul_div_assoc', div_eq_div_iff hqr_pos.ne' hqj_pos.ne']
      calc (M.choose j : ℝ) * ((q - j).choose (r - j) : ℝ) * (q.choose j : ℝ)
          = (M.choose j : ℝ) * ((q.choose j : ℝ) * ((q - j).choose (r - j) : ℝ)) := by ring
        _ = (M.choose j : ℝ) * ((q.choose r : ℝ) * (r.choose j : ℝ)) := by rw [habsorb]
        _ = (r.choose j : ℝ) * (M.choose j : ℝ) * (q.choose r : ℝ) := by ring
    rw [hratio, mul_pow]
    have hpow_le : (M.choose j : ℝ) / (q.choose j : ℝ) ≤ u ^ j :=
      (choose_div_choose_le_pow hMq hq j (hjr.trans hr)).trans
        (pow_le_pow_left₀ (by positivity) hM_le j)
    have hmul_le : (r.choose j : ℝ) * ((M.choose j : ℝ) / (q.choose j : ℝ)) ≤
        (r.choose j : ℝ) * u ^ j :=
      mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    calc (r.choose j : ℝ) * ((M.choose j : ℝ) / (q.choose j : ℝ)) * v ^ j
        ≤ ((r.choose j : ℝ) * u ^ j) * v ^ j :=
          mul_le_mul_of_nonneg_right hmul_le (pow_nonneg hv_pos.le j)
      _ = (r.choose j : ℝ) * (u ^ j * v ^ j) := by ring
  have hbern : (p + u * Real.exp s) ^ r ≤ Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := by
    have h1 : p + u * Real.exp s ≤ Real.exp (u * s + s ^ 2 / 8) := by
      have := bernoulli_mgf_le_exp (u := u) (s := s) (by dsimp only [u]; linarith)
        (by dsimp only [u]; linarith) hs_pos.le
      have hp_eq : 1 - u = p := by dsimp only [u]; ring
      rwa [hp_eq] at this
    calc (p + u * Real.exp s) ^ r
        ≤ (Real.exp (u * s + s ^ 2 / 8)) ^ r :=
          pow_le_pow_left₀ (by have := Real.exp_pos s; dsimp only [u]; positivity) h1 r
      _ = Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
  have hstep : ((bad.card : ℝ) / (q.choose r : ℝ)) * Real.exp (s * ((u + t) * (r : ℝ))) <
      Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := by
    calc ((bad.card : ℝ) / (q.choose r : ℝ)) * Real.exp (s * ((u + t) * (r : ℝ)))
        = ((bad.card : ℝ) * Real.exp (s * ((u + t) * (r : ℝ)))) / (q.choose r : ℝ) := by ring
      _ < (∑ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ))) / (q.choose r : ℝ) :=
          div_lt_div_of_pos_right hmarkov hqr_pos
      _ ≤ (p + u * Real.exp s) ^ r := hmgf
      _ ≤ Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := hbern
  have hexp_eq : Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) /
      Real.exp (s * ((u + t) * (r : ℝ))) = Real.exp (-2 * t ^ 2 * (r : ℝ)) := by
    rw [← Real.exp_sub]; congr 1; dsimp only [s]; ring
  rw [← hexp_eq, lt_div_iff₀ (Real.exp_pos _)]
  exact hstep

end Cslib.Hypergeometric
