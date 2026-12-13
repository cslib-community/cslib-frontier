/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.SocialChoice.Ranking
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order stochastic dominance on strict rankings

Defines first-order stochastic dominance (`SDDominates`, `SDDominatesStrict`) for real-valued
weight vectors `x y : A → ℝ` on a finite set of alternatives `A` relative to a strict preference
ranking `r : Ranking A`, via upper contour masses `upperMass r x a`.

This module provides the shared foundation consumed by both random social choice
(`CslibFrontier.GameTheory.SocialChoice.RandomSocialChoice`) and random assignment
(`CslibFrontier.GameTheory.RandomAssignment.Basic`, through `Ranking.ofPerm`).

## Main definitions

* `upperMass`: cumulative mass assigned to alternatives ranked at least as high as `a` under `r`.
* `SDDominates`: weak first-order stochastic dominance relative to a strict ranking `r`.
* `SDDominatesStrict`: strict first-order stochastic dominance relative to a strict ranking `r`.

## Main results

* `SDDominates.antisymm`, `SDDominates.add`, `SDDominates.sum_mul`: partial-order and convex-cone
  structure of first-order stochastic dominance.
* `SDDominatesStrict.iff_ne`: strict dominance equals weak dominance together with inequality.
* `sdDominates_single_iff`: characterization of stochastic dominance between point masses.
* `SDDominates.upperMass_eq`, `SDDominates.adjacentSwap_eq`: upper-contour invariance and
  adjacent-swap localization / non-perversity / pair-sum conservation.
* `sdDominates_iff_forall_monotone`, `sdDominates_iff_forall_strictMono`: expected-utility
  characterizations of first-order stochastic dominance for weakly and strictly monotone utility
  functions.
-/

public section

namespace Cslib.GameTheory.SocialChoice

variable {A : Type*}

open Classical in
/-- Upper contour mass of `x : A → ℝ` at `a` under strict ranking `r`: the total weight assigned to
alternatives ranked at least as high as `a`. -/
@[expose] noncomputable def upperMass [Fintype A] (r : Ranking A) (x : A → ℝ) (a : A) : ℝ :=
  ∑ z ∈ Finset.univ.filter fun z => z = a ∨ r.Prefers z a, x z

/-- **First-order stochastic dominance** relative to a strict ranking `r`: `x` weakly dominates `y`
when every upper contour set `{z | z = a ∨ r.Prefers z a}` carries at least as much mass under `x`
as under `y`. -/
@[expose] def SDDominates [Fintype A] (r : Ranking A) (x y : A → ℝ) : Prop :=
  ∀ a : A, upperMass r y a ≤ upperMass r x a

/-- **Strict first-order stochastic dominance** relative to a strict ranking `r`: `x` weakly
dominates `y` and strictly dominates it at some alternative `a`. -/
@[expose] def SDDominatesStrict [Fintype A] (r : Ranking A) (x y : A → ℝ) : Prop :=
  SDDominates r x y ∧ ∃ a : A, upperMass r y a < upperMass r x a

/-! ### Basic properties of `upperMass` -/

theorem upperMass_add [Fintype A] (r : Ranking A) (x y : A → ℝ) (a : A) :
    upperMass r (x + y) a = upperMass r x a + upperMass r y a := by
  classical
  simp [upperMass, Finset.sum_add_distrib]

theorem upperMass_of_isTop [Fintype A] (r : Ranking A) (x : A → ℝ) {c : A} (hc : r.IsTop c) :
    upperMass r x c = x c := by
  classical
  unfold upperMass
  have hset : (Finset.univ.filter fun z => z = c ∨ r.Prefers z c) = {c} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.elim id fun hzc => absurd hzc (r.asymm (hc z (r.ne_of_prefers hzc))), Or.inl⟩
  rw [hset, Finset.sum_singleton]

theorem upperMass_of_adjacent [Fintype A] (r : Ranking A) (x : A → ℝ) {p c : A}
    (hadj : r.Adjacent p c) :
    upperMass r x c = upperMass r x p + x c := by
  classical
  unfold upperMass
  have hset : (Finset.univ.filter fun z => z = c ∨ r.Prefers z c) =
      insert c (Finset.univ.filter fun z => z = p ∨ r.Prefers z p) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    have h := Finset.ext_iff.1 (r.aboveSet_of_adjacent hadj) z
    simp only [Ranking.mem_aboveSet, Finset.mem_insert] at h
    rw [h]
  have hnot : c ∉ Finset.univ.filter fun z => z = p ∨ r.Prefers z p := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨(r.ne_of_prefers hadj.1).symm, r.asymm hadj.1⟩
  rw [hset, Finset.sum_insert hnot, add_comm]

/-- On a permutation ranking `Ranking.ofPerm π`, `upperMass` equals the decidable filtered sum over
all objects ranked at least as high as `a`. -/
theorem upperMass_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (a : Fin n) :
    upperMass (Ranking.ofPerm π) x a = ∑ o : Fin n with π.symm o ≤ π.symm a, x o := by
  classical
  unfold upperMass
  refine Finset.sum_congr (Finset.ext fun o => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ranking.ofPerm_prefers, le_iff_eq_or_lt,
    π.symm.injective.eq_iff]

/-- On a permutation ranking `Ranking.ofPerm π`, the upper contour mass at the `k`-th ranked object
`π k` equals the prefix sum `∑ r ∈ Finset.Iic k, x (π r)`. -/
theorem upperMass_ofPerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (k : Fin n) :
    upperMass (Ranking.ofPerm π) x (π k) = ∑ r ∈ Finset.Iic k, x (π r) := by
  rw [upperMass_ofPerm, Equiv.symm_apply_apply]
  exact (Finset.sum_nbij' π π.symm (by simp) (by simp) (by simp) (by simp) (by simp)).symm

private theorem upperMass_equiv_Iic [Fintype A] {m : ℕ} (r : Ranking A) (e : Fin m ≃ A)
    (he : ∀ j k, r.Prefers (e j) (e k) ↔ j < k) (x : A → ℝ) (k : Fin m) :
    upperMass r x (e k) = ∑ j ∈ Finset.Iic k, x (e j) := by
  classical
  unfold upperMass
  refine Finset.sum_nbij' e.symm e (fun z hz => ?_) (fun j hj => ?_)
    (fun z _ => e.apply_symm_apply z) (fun j _ => e.symm_apply_apply j)
    (fun z _ => by rw [e.apply_symm_apply])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hz ⊢
    rcases hz with rfl | h
    · rw [e.symm_apply_apply]
    · exact ((he _ _).1 (by simpa only [e.apply_symm_apply] using h)).le
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hj ⊢
    exact hj.lt_or_eq.elim (fun hlt => Or.inr ((he _ _).2 hlt)) fun h => Or.inl (congrArg e h)

/-! ### Order and linear structure of `SDDominates` and `SDDominatesStrict` -/

theorem SDDominates.refl [Fintype A] (r : Ranking A) (x : A → ℝ) : SDDominates r x x :=
  fun _ => le_rfl

theorem SDDominates.trans [Fintype A] {r : Ranking A} {x y z : A → ℝ}
    (hxy : SDDominates r x y) (hyz : SDDominates r y z) : SDDominates r x z :=
  fun a => (hyz a).trans (hxy a)

theorem SDDominates.antisymm [Fintype A] {r : Ranking A} {x y : A → ℝ}
    (hxy : SDDominates r x y) (hyx : SDDominates r y x) : x = y := by
  funext a
  have heq (c : A) : upperMass r x c = upperMass r y c := le_antisymm (hyx c) (hxy c)
  rcases r.isTop_or_exists_adjacent a with htop | ⟨p, hp⟩
  · simpa only [upperMass_of_isTop r _ htop] using heq a
  · have ha := heq a
    rw [upperMass_of_adjacent r _ hp, upperMass_of_adjacent r _ hp, heq p] at ha
    linarith

theorem SDDominates.add [Fintype A] {r : Ranking A} {x₁ y₁ x₂ y₂ : A → ℝ}
    (h₁ : SDDominates r x₁ y₁) (h₂ : SDDominates r x₂ y₂) :
    SDDominates r (x₁ + x₂) (y₁ + y₂) := fun a => by
  rw [upperMass_add, upperMass_add]
  exact add_le_add (h₁ a) (h₂ a)

/-- Nonnegative linear combinations preserve first-order stochastic dominance. -/
theorem SDDominates.sum_mul [Fintype A] {ι : Type*} [Fintype ι] {r : Ranking A}
    {w : ι → ℝ} (hw : ∀ t, 0 ≤ w t) {x y : ι → A → ℝ}
    (h : ∀ t, SDDominates r (x t) (y t)) :
    SDDominates r (fun a => ∑ t, w t * x t a) (fun a => ∑ t, w t * y t a) := fun a => by
  classical
  simp only [upperMass]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h t a) (hw t)

theorem SDDominatesStrict.not_reverse [Fintype A] {r : Ranking A} {x y : A → ℝ}
    (h : SDDominatesStrict r x y) : ¬ SDDominates r y x :=
  fun hrev => match h with | ⟨_, a, ha⟩ => ha.not_ge (hrev a)

theorem SDDominatesStrict.iff_ne [Fintype A] {r : Ranking A} {x y : A → ℝ} :
    SDDominatesStrict r x y ↔ SDDominates r x y ∧ x ≠ y := by
  refine ⟨fun ⟨hdom, a, ha⟩ => ⟨hdom, ?_⟩, fun ⟨hdom, hne⟩ => ⟨hdom, ?_⟩⟩
  · rintro rfl
    exact lt_irrefl _ ha
  · by_contra! hle
    exact hne (hdom.antisymm hle)

/-- Point-mass stochastic dominance: for `0 < c`, mass `c` on `a` weakly dominates mass `c` on `b`
under `r` if and only if `r` does not strictly prefer `b` to `a`. -/
theorem sdDominates_single_iff [Fintype A] [DecidableEq A] (r : Ranking A) (a b : A)
    {c : ℝ} (hc : 0 < c) :
    SDDominates r (fun o => if o = a then c else 0) (fun o => if o = b then c else 0) ↔
      ¬ r.Prefers b a := by
  classical
  have heval (z d : A) : upperMass r (fun o => if o = z then c else 0) d =
      if z = d ∨ r.Prefers z d then c else 0 := by
    unfold upperMass
    rw [Finset.sum_filter, Finset.sum_eq_single z]
    · simp
    · exact fun o _ ho => by simp [ho]
    · exact fun hz => (hz (Finset.mem_univ z)).elim
  constructor
  · intro h hba
    have hb := h b
    rw [heval, heval] at hb
    have hnot : ¬ (a = b ∨ r.Prefers a b) := fun hab =>
      hab.elim (fun he => r.irrefl b (he ▸ hba)) (r.asymm hba)
    simp only [true_or, hnot, ite_true, ite_false] at hb
    linarith
  · intro h d
    rw [heval, heval]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      rcases eq_or_ne a b with rfl | hab
      · exact h1
      · have hpa : r.Prefers a b := r.prefers_of_not_prefers hab.symm h
        rcases h1 with rfl | hbd
        · exact Or.inr hpa
        · exact Or.inr (r.trans a b d hpa hbd)
    · exact hc.le
    · exact le_rfl

/-! ### Upper-contour invariance and adjacent-swap localization -/

/-- If `x` weakly dominates `y` under `r`, `y` weakly dominates `x` under `r'`, and the upper
contour of `a` in `r` coincides with the upper contour of `a'` in `r'`, then `x` and `y` assign the
same total mass to that upper contour. -/
theorem SDDominates.upperMass_eq [Fintype A] {r r' : Ranking A} {x y : A → ℝ} {a a' : A}
    (hxy : SDDominates r x y) (hyx : SDDominates r' y x)
    (hset : ∀ z, (z = a ∨ r.Prefers z a) ↔ (z = a' ∨ r'.Prefers z a')) :
    upperMass r x a = upperMass r y a := by
  have hcongr (v : A → ℝ) : upperMass r v a = upperMass r' v a' := by
    classical
    unfold upperMass
    refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hset]
  exact le_antisymm (by rw [hcongr, hcongr]; exact hyx a') (hxy a)

/-- **Adjacent-swap localization and non-perversity**: if `x` dominates `y` under `r` and `y`
dominates `x` after swapping adjacent alternatives `(a, b)` in `r`, then `x` and `y` agree outside
`{a, b}`, `y a ≤ x a`, and `x a + x b = y a + y b`. -/
theorem SDDominates.adjacentSwap_eq [Fintype A] [DecidableEq A] {r : Ranking A} {a b : A}
    {x y : A → ℝ} (hadj : r.Adjacent a b) (hxy : SDDominates r x y)
    (hyx : SDDominates (r.relabel (Equiv.swap a b)) y x) :
    (∀ z, z ≠ a → z ≠ b → x z = y z) ∧ y a ≤ x a ∧ x a + x b = y a + y b := by
  have hab : a ≠ b := r.ne_of_prefers hadj.1
  have hupper : ∀ c, c ≠ a → upperMass r x c = upperMass r y c := by
    intro c hca
    refine hxy.upperMass_eq hyx (a' := Equiv.swap a b c) fun z => ?_
    by_cases hcb : c = b
    · subst hcb
      have h := Finset.ext_iff.1 (r.aboveSet_of_adjacent hadj) z
      simp only [Ranking.mem_aboveSet, Finset.mem_insert] at h
      rw [Equiv.swap_apply_right, Ranking.adjacent_relabel_swap_prefers hadj, h]
      by_cases hza : z = a <;> by_cases hzc : z = c <;> simp [hza, hzc, hab, hab.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Ranking.adjacent_relabel_swap_prefers hadj]
      simp [hca, hcb]
  have hloc : ∀ z, z ≠ a → z ≠ b → x z = y z := fun z hza hzb => by
    rcases r.isTop_or_exists_adjacent z with htop | ⟨p, hp⟩
    · simpa only [upperMass_of_isTop r _ htop] using hupper z hza
    · have hpa : p ≠ a := fun h => hzb (hadj.unique_right (h ▸ hp)).symm
      have hz := hupper z hza
      have hp' := hupper p hpa
      rw [upperMass_of_adjacent r _ hp, upperMass_of_adjacent r _ hp] at hz
      linarith
  have hba : upperMass r x a + x b = upperMass r y a + y b := by
    simpa only [upperMass_of_adjacent r _ hadj] using hupper b hab.symm
  have hpair : y a ≤ x a ∧ x a + x b = y a + y b := by
    have ha := hxy a
    rcases r.isTop_or_exists_adjacent a with htop | ⟨p, hp⟩
    · rw [upperMass_of_isTop r _ htop, upperMass_of_isTop r _ htop] at ha hba
      exact ⟨ha, hba⟩
    · have hprev := hupper p (r.ne_of_prefers hp.1)
      rw [upperMass_of_adjacent r _ hp, upperMass_of_adjacent r _ hp] at ha hba
      exact ⟨by linarith, by linarith⟩
  exact ⟨hloc, hpair.1, hpair.2⟩

/-! ### Expected-utility characterizations -/

private theorem sdDominates_imp_forall_monotone [Fintype A] {r : Ranking A} {x y : A → ℝ}
    (hsum : ∑ a, x a = ∑ a, y a) (hdom : SDDominates r x y) :
    ∀ u : A → ℝ, (∀ a b, r.Prefers a b → u b ≤ u a) →
      ∑ a, y a * u a ≤ ∑ a, x a * u a := by
  intro u hu
  cases hm : Fintype.card A with
  | zero =>
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hm
    simp
  | succ m =>
    let e : Fin (m + 1) ≃ A := (finCongr hm.symm).trans r.rankEquiv
    have he_pref : ∀ j k : Fin (m + 1), r.Prefers (e j) (e k) ↔ j < k := fun j k => by
      simp only [e, Equiv.trans_apply, r.rankEquiv_prefers_iff, Fin.lt_def, finCongr_apply,
        Fin.val_cast]
    have hupper := upperMass_equiv_Iic r e he_pref
    have hdiff : ∑ a, x a * u a - ∑ a, y a * u a =
        ∑ j : Fin (m + 1), (x (e j) - y (e j)) * u (e j) := by
      rw [← Equiv.sum_comp e (fun a => x a * u a), ← Equiv.sum_comp e (fun a => y a * u a),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm
    have habel := Fin.sum_univ_smul_by_parts_prefix
      (fun j => x (e j) - y (e j)) (fun j => u (e j))
    simp only [smul_eq_mul] at habel
    rw [← sub_nonneg, hdiff, habel]
    have htot : ∑ j : Fin (m + 1), (x (e j) - y (e j)) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp e x, Equiv.sum_comp e y, hsum, sub_self]
    rw [htot, zero_mul, zero_add]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ ?_
    · rw [Finset.sum_sub_distrib, ← hupper x k.castSucc, ← hupper y k.castSucc, sub_nonneg]
      exact hdom (e k.castSucc)
    · rw [sub_nonneg]
      exact hu (e k.castSucc) (e k.succ) ((he_pref _ _).2 k.castSucc_lt_succ)

private theorem sdDominates_of_forall_strictMono [Fintype A] {r : Ranking A} {x y : A → ℝ}
    (hutil : ∀ u : A → ℝ, (∀ a b, r.Prefers a b → u b < u a) →
      ∑ a, y a * u a ≤ ∑ a, x a * u a) :
    SDDominates r x y := by
  classical
  intro a
  by_contra hlt
  push Not at hlt
  set δ := upperMass r y a - upperMass r x a
  have hδ : 0 < δ := sub_pos.2 hlt
  set S := ∑ z : A, |x z - y z| * (r.rankNat z : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  let ε : ℝ := δ / (2 * (S + 1))
  have hε : 0 < ε := div_pos hδ (by linarith)
  let u : A → ℝ := fun z =>
    (if z = a ∨ r.Prefers z a then (1 : ℝ) else 0) - ε * (r.rankNat z : ℝ)
  have hu : ∀ z w, r.Prefers z w → u w < u z := by
    intro z w hzw
    have hmul : ε * (r.rankNat z : ℝ) < ε * (r.rankNat w : ℝ) :=
      mul_lt_mul_of_pos_left (Nat.cast_lt.2 (r.rankNat_lt_iff.2 hzw)) hε
    have hind : (if w = a ∨ r.Prefers w a then (1 : ℝ) else 0) ≤
        if z = a ∨ r.Prefers z a then 1 else 0 := by
      split_ifs with hw hz
      · exact le_rfl
      · exfalso
        exact hz (Or.inr (hw.elim (fun h => h ▸ hzw) (r.trans z w a hzw)))
      · norm_num
      · exact le_rfl
    dsimp only [u]
    linarith
  have hge := hutil u hu
  have hcalc : ∑ z, x z * u z - ∑ z, y z * u z =
      -δ - ε * ∑ z : A, (x z - y z) * (r.rankNat z : ℝ) := by
    have hup (v : A → ℝ) :
        ∑ z : A, v z * (if z = a ∨ r.Prefers z a then (1 : ℝ) else 0) = upperMass r v a := by
      unfold upperMass
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hexp (v : A → ℝ) : ∑ z, v z * u z =
        upperMass r v a - ε * ∑ z, v z * (r.rankNat z : ℝ) := by
      simp only [u, mul_sub, Finset.sum_sub_distrib, hup v, Finset.mul_sum]
      exact congrArg (upperMass r v a - ·) (Finset.sum_congr rfl fun z _ => by ring)
    rw [hexp x, hexp y]
    have hsub : ∑ z : A, x z * (r.rankNat z : ℝ) - ∑ z : A, y z * (r.rankNat z : ℝ) =
        ∑ z : A, (x z - y z) * (r.rankNat z : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => (sub_mul _ _ _).symm
    have hδeq : upperMass r x a - upperMass r y a = -δ := by
      simp only [δ]
      ring
    linarith [congrArg (ε * ·) hsub]
  have habs : |∑ z : A, (x z - y z) * (r.rankNat z : ℝ)| ≤ S :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun z _ => by
      rw [abs_mul, abs_of_nonneg (a := (r.rankNat z : ℝ)) (Nat.cast_nonneg _)]
  have hneg : -ε * ∑ z : A, (x z - y z) * (r.rankNat z : ℝ) ≤ ε * S := by
    linarith [mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs) hε.le]
  have hεS : ε * S < δ := by
    have hdenom : 0 < 2 * (S + 1) := by linarith
    have heq : ε * S = δ * S / (2 * (S + 1)) := by
      simp only [ε]
      ring
    rw [heq, div_lt_iff₀ hdenom]
    linarith [mul_lt_mul_of_pos_left (show S < 2 * (S + 1) by linarith) hδ]
  linarith

/-- **Stochastic dominance characterizes expected utility (weakly monotone utilities)**: given two
vectors `x, y : A → ℝ` with equal total mass, `x` weakly first-order stochastically dominates `y`
under `r` if and only if `x` achieves at least as high expected utility as `y` under every weakly
monotone utility function respecting `r`. -/
theorem sdDominates_iff_forall_monotone [Fintype A] (r : Ranking A) {x y : A → ℝ}
    (hsum : ∑ a, x a = ∑ a, y a) :
    SDDominates r x y ↔
      ∀ u : A → ℝ, (∀ a b, r.Prefers a b → u b ≤ u a) →
        ∑ a, y a * u a ≤ ∑ a, x a * u a :=
  ⟨sdDominates_imp_forall_monotone hsum,
    fun h => sdDominates_of_forall_strictMono fun u hu => h u fun a b hab => (hu a b hab).le⟩

/-- **Stochastic dominance characterizes expected utility (strictly monotone utilities)**: given two
vectors `x, y : A → ℝ` with equal total mass, `x` weakly first-order stochastically dominates `y`
under `r` if and only if `x` achieves at least as high expected utility as `y` under every strictly
monotone utility function representing `r`. -/
theorem sdDominates_iff_forall_strictMono [Fintype A] (r : Ranking A) {x y : A → ℝ}
    (hsum : ∑ a, x a = ∑ a, y a) :
    SDDominates r x y ↔
      ∀ u : A → ℝ, (∀ a b, r.Prefers a b → u b < u a) →
        ∑ a, y a * u a ≤ ∑ a, x a * u a :=
  ⟨fun hdom u hu =>
      (sdDominates_iff_forall_monotone r hsum).mp hdom u fun a b hab => (hu a b hab).le,
    sdDominates_of_forall_strictMono⟩

end Cslib.GameTheory.SocialChoice
