/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared linear-algebra, puncturing, and slicing helpers for affine-subspace MCA and tensor codes

Provides reusable helpers shared across the dimension-independent affine-subspace MCA, list-decoding
puncturing induction, and 2D tensor-code soundness theorems:

* `card_proper_submodule_le`: every proper subspace of `F^m` has cardinality at most `|F|^(m - 1)`.
* `card_affine_roots_le_one`: nontrivial affine equation `a + t * b = 0` has at most one root.
* `lt_of_cubic_gap`, `sq_gap_of_cubic_gap`, `curveMcaBound_line_nonneg`: elementary cubic-gap
  consequences shared across Theorems 5 and 6.
* `puncturing_params_mono`: monotonicity of the cubic gap, Johnson list-size bound, and affine-line
  MCA bound under puncturing at `k ≤ e` coordinates.
* `mem_tensorCode_of_many_cols_mem`: tensor-code extension lemma from `> n₂ - d₂` valid columns.
* `card_prod_eq_sum_slice`: fiber-sum cardinality identity for finite subsets of a product.

## Main results

* `Cslib.Code.LinearCodeIOPP.card_proper_submodule_le`: cardinality upper bound for proper
  subspaces of `Fin m → F`.
* `Cslib.Code.LinearCodeIOPP.card_affine_roots_le_one`: root bound for nontrivial affine equations.
* `Cslib.Code.LinearCodeIOPP.puncturing_params_mono`: puncturing invariance and monotonicity of
  `curveMcaBound` and `johnsonListBound`.
* `Cslib.Code.LinearCodeIOPP.mem_tensorCode_of_many_cols_mem`: tensor-code column extension lemma.
* `Cslib.Code.LinearCodeIOPP.card_prod_eq_sum_slice`: product-subset fiber-slicing identity.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- A proper `F`-submodule `W < (Fin m → F)` over a finite field `F` has cardinality at most
`|F| ^ (m - 1)`. -/
theorem card_proper_submodule_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (W : Submodule F (Fin m → F)) (hW : W ≠ ⊤)
    (S : Finset (Fin m → F)) (hSW : ∀ x ∈ S, x ∈ W) :
    S.card ≤ (Fintype.card F) ^ (m - 1) := by
  classical
  have hlt : Module.finrank F W < Module.finrank F (Fin m → F) := by
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
    rwa [finrank_top] at this
  have hfin : Module.finrank F (Fin m → F) = m := Module.finrank_fin_fun F
  rw [hfin] at hlt
  have hcardW : Fintype.card W = (Fintype.card F) ^ (Module.finrank F W) :=
    Module.card_eq_pow_finrank (K := F) (V := W)
  have hcard_le : S.card ≤ Fintype.card W := by
    have hinj :
        Function.Injective (fun p : {x // x ∈ S} => (⟨p.val, hSW p.val p.property⟩ : W)) := by
      intro a b hab
      exact Subtype.ext (Subtype.mk.inj hab)
    have := Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_coe] using this
  have hpow : (Fintype.card F) ^ (Module.finrank F W) ≤ (Fintype.card F) ^ (m - 1) :=
    Nat.pow_le_pow_right (Fintype.card_pos) (by omega)
  omega

/-- Over a field `F`, if `(a, b) ≠ (0, 0)`, then `{t : F | a + t * b = 0}` has size at most `1`. -/
theorem card_affine_roots_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} (hne : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter (fun t : F => a + t * b = 0)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t₁ ht₁ t₂ ht₂
  have h1 : a + t₁ * b = 0 := (Finset.mem_filter.mp ht₁).2
  have h2 : a + t₂ * b = 0 := (Finset.mem_filter.mp ht₂).2
  have hdiff : (t₁ - t₂) * b = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp hdiff with hsub | hb0
  · exact sub_eq_zero.mp hsub
  · exfalso
    rcases hne with ha | hb
    · rw [hb0, mul_zero, add_zero] at h1; exact ha h1
    · exact hb hb0

/-- Strict cubic proximity gap `(1 - e/n)^3 > 1 - d/n` implies `e < d`. -/
theorem lt_of_cubic_gap {n d e : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) : e < d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_contra hge
  push Not at hge
  have hde : (d : ℝ) / n ≤ (e : ℝ) / n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) hn_pos.le
  have h1me_nn : 0 ≤ 1 - (e : ℝ) / n := by
    have : (e : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr he)
    linarith
  have h1me_le1 : 1 - (e : ℝ) / n ≤ 1 := by
    have : 0 ≤ (e : ℝ) / n := by positivity
    linarith
  have hpow : (1 - (e : ℝ) / n) ^ 3 ≤ 1 - (e : ℝ) / n := by
    have : (1 - (e : ℝ) / n) ^ 3 = (1 - (e : ℝ) / n) * (1 - (e : ℝ) / n) ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right h1me_nn (pow_le_one₀ h1me_nn h1me_le1)
  linarith

/-- Strict cubic proximity gap `(1 - e/n)^3 > 1 - d/n` implies the quadratic Johnson gap
`(1 - e/n)^2 > 1 - d/n`. -/
theorem sq_gap_of_cubic_gap {n d e : ℕ} (hn : 0 < n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1me_le1 : 1 - (e : ℝ) / n ≤ 1 := by
    have : 0 ≤ (e : ℝ) / n := by positivity
    linarith
  have hpow : (1 - (e : ℝ) / n) ^ 3 ≤ (1 - (e : ℝ) / n) ^ 2 := by
    have : (1 - (e : ℝ) / n) ^ 3 = (1 - (e : ℝ) / n) ^ 2 * (1 - (e : ℝ) / n) := by ring
    rw [this]
    exact mul_le_of_le_one_right (sq_nonneg _) h1me_le1
  linarith

private lemma curveMcaBound_line_denom {n d e : ℕ} (hn : 0 < n) (he : e ≤ n) :
    (((n - e : ℕ) : ℝ) / ((1 : ℕ) * n)) ^ (1 + 2) - (1 - (d : ℝ) / n) =
      (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_sub he, Nat.cast_one, one_mul]
  have : ((n : ℝ) - (e : ℝ)) / (n : ℝ) = 1 - (e : ℝ) / n := by field_simp [hn_pos.ne']
  rw [this]

/-- Nonnegativity of the affine-line MCA bound `curveMcaBound n d 1 1 (n - e)`. -/
theorem curveMcaBound_line_nonneg {n d e : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    0 ≤ curveMcaBound n d 1 1 (n - e) := by
  unfold curveMcaBound
  rw [curveMcaBound_line_denom hn he]
  positivity

/-- Monotonicity of the cubic gap, Johnson list bound, and line MCA bound under puncturing at a
subset `E` of size `k ≤ e` (so `n' = n - k`, `d' = d - k`, `e' = e - k`). -/
theorem puncturing_params_mono {n d e k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (he : e ≤ n) (hke : k ≤ e) (hkn : k < n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :
    let n' := n - k
    let d' := d - k
    let e' := e - k
    0 < n' ∧ 0 < d' ∧ d' ≤ n' ∧ e' ≤ n' ∧
    (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n') ∧
    curveMcaBound n' d' 1 1 (n' - e') ≤ curveMcaBound n d 1 1 (n - e) ∧
    johnsonListBound n' d' e' ≤ johnsonListBound n d e := by
  intro n' d' e'
  have _ := hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn'_pos_nat : 0 < n' := by omega
  have hn'_pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'_pos_nat
  have hed : e < d := lt_of_cubic_gap hn he hη
  have hd'_pos_nat : 0 < d' := by omega
  have hdn' : d' ≤ n' := by omega
  have hen' : e' ≤ n' := by omega
  have hkd : k ≤ d := by omega
  have h1me'_eq : 1 - (e' : ℝ) / n' = ((n : ℝ) - (e : ℝ)) / (n' : ℝ) := by
    have h1 : (n' : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkn)
    have h2 : (e' : ℝ) = (e : ℝ) - (k : ℝ) := Nat.cast_sub hke
    field_simp [hn'_pos.ne']
    linarith
  have h1md'_eq : 1 - (d' : ℝ) / n' = ((n : ℝ) - (d : ℝ)) / (n' : ℝ) := by
    have h1 : (n' : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkn)
    have h2 : (d' : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hkd
    field_simp [hn'_pos.ne']
    linarith
  have hr_le1 : (n' : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr (Nat.sub_le n k)
  have hr_pos : 0 < (n' : ℝ) / (n : ℝ) := div_pos hn'_pos hn_pos
  have h1me_eq : 1 - (e : ℝ) / n = ((n : ℝ) - (e : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  have h1md_eq : 1 - (d : ℝ) / n = ((n : ℝ) - (d : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  have hratio_e : 1 - (e' : ℝ) / n' = (1 - (e : ℝ) / n) / ((n' : ℝ) / (n : ℝ)) := by
    rw [h1me'_eq, h1me_eq]; field_simp [hn_pos.ne', hn'_pos.ne']
  have hratio_d : 1 - (d' : ℝ) / n' = (1 - (d : ℝ) / n) / ((n' : ℝ) / (n : ℝ)) := by
    rw [h1md'_eq, h1md_eq]; field_simp [hn_pos.ne', hn'_pos.ne']
  have h1md_nn : 0 ≤ 1 - (d : ℝ) / n := by
    have : (d : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hdn)
    linarith
  have hη_mono : (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n') := by
    rw [hratio_e, hratio_d]
    set s := (n' : ℝ) / (n : ℝ)
    have hs3 : 0 < s ^ 3 := pow_pos hr_pos 3
    have hs3_le1 : s ^ 3 ≤ 1 := pow_le_one₀ hr_pos.le hr_le1
    have hs2_le1 : s ^ 2 ≤ 1 := pow_le_one₀ hr_pos.le hr_le1
    have hident : ((1 - (e : ℝ) / n) / s) ^ 3 - (1 - (d : ℝ) / n) / s =
        ((1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) * s ^ 2) / s ^ 3 := by
      field_simp [hr_pos.ne']
    rw [hident, le_div_iff₀ hs3]
    have h1 : ((1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) * s ^ 3 ≤
        (1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n) :=
      mul_le_of_le_one_right hη.le hs3_le1
    have h2 : (1 - (d : ℝ) / n) * s ^ 2 ≤ 1 - (d : ℝ) / n :=
      mul_le_of_le_one_right h1md_nn hs2_le1
    linarith
  have hδ_mono : (d' : ℝ) / n' ≤ (d : ℝ) / n := by
    have h1 : 1 - (d : ℝ) / n ≤ 1 - (d' : ℝ) / n' := by
      rw [hratio_d, le_div_iff₀ hr_pos]
      exact mul_le_of_le_one_right h1md_nn hr_le1
    linarith
  have hη₂_pos : 0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) :=
    sq_gap_of_cubic_gap hn hη
  have hη₂_mono : (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) ≤
      (1 - (e' : ℝ) / n') ^ 2 - (1 - (d' : ℝ) / n') := by
    rw [hratio_e, hratio_d]
    set s := (n' : ℝ) / (n : ℝ)
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hr_pos
    have hs2_le1 : s ^ 2 ≤ 1 := pow_le_one₀ hr_pos.le hr_le1
    have hident : ((1 - (e : ℝ) / n) / s) ^ 2 - (1 - (d : ℝ) / n) / s =
        ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) * s) / s ^ 2 := by
      field_simp [hr_pos.ne']
    rw [hident, le_div_iff₀ hs2]
    have h1 : ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) * s ^ 2 ≤
        (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) :=
      mul_le_of_le_one_right hη₂_pos.le hs2_le1
    have h2 : (1 - (d : ℝ) / n) * s ≤ 1 - (d : ℝ) / n :=
      mul_le_of_le_one_right h1md_nn hr_le1
    linarith
  have hM_mono : curveMcaBound n' d' 1 1 (n' - e') ≤ curveMcaBound n d 1 1 (n - e) := by
    unfold curveMcaBound
    rw [curveMcaBound_line_denom hn'_pos_nat hen', curveMcaBound_line_denom hn he]
    refine add_le_add_right ?_ _
    have hnum_le : 2 * ((d' : ℝ) / n') * (1 : ℕ) * ((1 * n' - (n' - e') + 1 : ℕ) : ℝ) +
        2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ) ≤
        2 * ((d : ℝ) / n) * (1 : ℕ) * ((1 * n - (n - e) + 1 : ℕ) : ℝ) +
        2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ) := by
      have he'eq : 1 * n' - (n' - e') + 1 = e' + 1 := by omega
      have heeq : 1 * n - (n - e) + 1 = e + 1 := by omega
      rw [he'eq, heeq]
      have he'_le : ((e' + 1 : ℕ) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hmul : ((d' : ℝ) / n') * ((e' + 1 : ℕ) : ℝ) ≤ ((d : ℝ) / n) * ((e + 1 : ℕ) : ℝ) :=
        mul_le_mul hδ_mono he'_le (Nat.cast_nonneg _) (by positivity)
      push_cast at hmul ⊢
      linarith
    have hnum_nn : 0 ≤ 2 * ((d' : ℝ) / n') * (1 : ℕ) * ((1 * n' - (n' - e') + 1 : ℕ) : ℝ) +
        2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ) := by positivity
    calc (2 * ((d' : ℝ) / n') * (1 : ℕ) * ((1 * n' - (n' - e') + 1 : ℕ) : ℝ) +
            2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ)) /
            ((1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n'))
        ≤ (2 * ((d : ℝ) / n) * (1 : ℕ) * ((1 * n - (n - e) + 1 : ℕ) : ℝ) +
            2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ)) /
            ((1 - (e' : ℝ) / n') ^ 3 - (1 - (d' : ℝ) / n')) :=
          div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le hη hη_mono).le
      _ ≤ (2 * ((d : ℝ) / n) * (1 : ℕ) * ((1 * n - (n - e) + 1 : ℕ) : ℝ) +
            2 * ((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 2 : ℝ)) /
            ((1 - (e : ℝ) / n) ^ 3 - (1 - (d : ℝ) / n)) :=
          div_le_div_of_nonneg_left (le_trans hnum_nn hnum_le) hη hη_mono
  have hJ_mono : johnsonListBound n' d' e' ≤ johnsonListBound n d e := by
    unfold johnsonListBound
    calc ((d' : ℝ) / n') / ((1 - (e' : ℝ) / n') ^ 2 - (1 - (d' : ℝ) / n'))
        ≤ ((d : ℝ) / n) / ((1 - (e' : ℝ) / n') ^ 2 - (1 - (d' : ℝ) / n')) :=
          div_le_div_of_nonneg_right hδ_mono (lt_of_lt_of_le hη₂_pos hη₂_mono).le
      _ ≤ ((d : ℝ) / n) / ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) :=
          div_le_div_of_nonneg_left (by positivity) hη₂_pos hη₂_mono
  exact ⟨hn'_pos_nat, hd'_pos_nat, hdn', hen', hη_mono, hM_mono, hJ_mono⟩

/-- Tensor-code extension lemma: if every row of `U` lies in `C₂` (with `d₂ ≤ minDist C₂`) and
strictly more than `n₂ - d₂` columns of `U` lie in `C₁`, then `U ∈ tensorCode C₁ C₂`. -/
theorem mem_tensorCode_of_many_cols_mem {F ι₁ ι₂ : Type*} [Field F]
    [Fintype ι₂] [DecidableEq F]
    {C₁ : Submodule F (ι₁ → F)} {C₂ : Submodule F (ι₂ → F)} {d₂ : ℕ}
    (hmin₂ : (d₂ : ℕ∞) ≤ minDist (C₂ : Set (ι₂ → F)))
    (U : ι₁ → ι₂ → F) (hrows : ∀ i₁, U i₁ ∈ C₂)
    (K : Finset ι₂) (hK : Fintype.card ι₂ - d₂ < K.card)
    (hcols : ∀ k ∈ K, (fun i₁ => U i₁ k) ∈ C₁) :
    U ∈ tensorCode C₁ C₂ := by
  classical
  refine ⟨hrows, fun j => ?_⟩
  let res : C₂ →ₗ[F] ({k // k ∈ K} → F) :=
    { toFun := fun c k => c.val k.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply Subtype.ext
    by_contra hne
    have hd : d₂ ≤ hammingDist c.val 0 :=
      le_hammingDist_zero_of_le_minDist hmin₂ c.property hne
    have hsub : Finset.univ.filter (fun i₂ : ι₂ => c.val i₂ ≠ 0) ⊆ Kᶜ := by
      intro i₂ hi₂
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂ ⊢
      intro hi₂K
      have := congr_fun hc ⟨i₂, hi₂K⟩
      exact hi₂ this
    have hle : hammingDist c.val 0 ≤ Fintype.card ι₂ - K.card := by
      rw [hammingDist]
      calc (Finset.univ.filter (fun i₂ : ι₂ => c.val i₂ ≠ (0 : ι₂ → F) i₂)).card
          ≤ (Kᶜ).card := Finset.card_le_card hsub
        _ = Fintype.card ι₂ - K.card := by rw [Finset.card_compl]
    have hKle : K.card ≤ Fintype.card ι₂ := Finset.card_le_univ K
    omega
  obtain ⟨extMap, hext⟩ := res.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hres_inj)
  have hcol_eq : (fun i₁ => U i₁ j) =
      ∑ k : {k // k ∈ K}, ((extMap (Pi.single k (1 : F))).val j) • (fun i₁ => U i₁ k.val) := by
    ext i₁
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hrec : extMap (res ⟨U i₁, hrows i₁⟩) = ⟨U i₁, hrows i₁⟩ := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hext ⟨U i₁, hrows i₁⟩
    have hval : U i₁ j = (extMap (res ⟨U i₁, hrows i₁⟩)).val j := by rw [hrec]
    rw [hval]
    have hdecomp : res ⟨U i₁, hrows i₁⟩ =
        ∑ k : {k // k ∈ K}, (U i₁ k.val) • Pi.single k (1 : F) := by
      ext k
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hdecomp, map_sum]
    simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hcol_eq]
  exact C₁.sum_mem (fun k _ => C₁.smul_mem _ (hcols k.val k.property))

/-- Fiber-slicing cardinality identity for a `Finset` in a finite product `α × β`. -/
theorem card_prod_eq_sum_slice {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Acc : Finset (α × β)) :
    Acc.card = ∑ a : α, (Finset.univ.filter (fun b : β => (a, b) ∈ Acc)).card := by
  have hbij : Acc.card =
      ((Finset.univ : Finset α).sigma
        (fun a => Finset.univ.filter (fun b : β => (a, b) ∈ Acc))).card := by
    refine Finset.card_bij (fun p _ => ⟨p.fst, p.snd⟩) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, hb'⟩
      exact Prod.ext rfl (eq_of_heq hb')
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h
      exact ⟨(a, b), h, rfl⟩
  rw [hbij, Finset.card_sigma]

end Cslib.Code.LinearCodeIOPP
