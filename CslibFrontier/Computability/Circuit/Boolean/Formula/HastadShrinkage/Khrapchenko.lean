/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extended Khrapchenko / Karchmer–Wigderson Bound for Random Restrictions

This file formalizes random-restriction weights `R_p`, filters, the coordinate-lifting trick for
conditioning on `φ|_ρ = x_i^{d}`, and Håstad's extended Karchmer–Wigderson rectangle bound
[Hastad1998, Lemma 4.1] showing `Pr[L(φ|_ρ) = 1 | Δ] ≤ q √(L(φ) Pr[A | Δ] Pr[B | Δ])`.
-/

@[expose] public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.BitString Finset Function

section RandomRestrictionWeights

/-- Probability weight of a single coordinate value under `R_p`. -/
noncomputable def coordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

@[simp] theorem coordWeight_none (p : ℝ) : coordWeight p none = p := rfl

@[simp] theorem coordWeight_some (p : ℝ) (b : Bool) : coordWeight p (some b) = (1 - p) / 2 := rfl

theorem coordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Option Bool) :
    0 ≤ coordWeight p x := by
  cases x <;> simp [coordWeight] <;> linarith

theorem sum_coordWeight_eq_one (p : ℝ) : ∑ x : Option Bool, coordWeight p x = 1 := by
  rw [Fintype.sum_option]
  simp [coordWeight]
  ring

/-- Probability weight of a restriction `ρ : PartialAssignment (Fin n)` under `R_p`. -/
noncomputable def rpWeight {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) : ℝ :=
  ∏ i : Fin n, coordWeight p (ρ i)

theorem rpWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : PartialAssignment (Fin n)) : 0 ≤ rpWeight p ρ :=
  Finset.prod_nonneg fun i _ => coordWeight_nonneg hp0 hp1 (ρ i)

/-- Product of coordinate weights away from coordinate `i`. -/
noncomputable def restWeight {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) (i : Fin n) : ℝ :=
  ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, coordWeight p (ρ k)

theorem restWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : PartialAssignment (Fin n)) (i : Fin n) : 0 ≤ restWeight p ρ i :=
  Finset.prod_nonneg fun k _ => coordWeight_nonneg hp0 hp1 (ρ k)

theorem rpWeight_eq_coordWeight_mul_restWeight {n : ℕ} (p : ℝ)
    (ρ : PartialAssignment (Fin n)) (i : Fin n) :
    rpWeight p ρ = coordWeight p (ρ i) * restWeight p ρ i := by
  unfold rpWeight restWeight
  exact (Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun k => coordWeight p (ρ k))
    (Finset.mem_univ i)).symm

theorem restWeight_update {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n))
    (i : Fin n) (x : Option Bool) :
    restWeight p (update ρ i x) i = restWeight p ρ i := by
  unfold restWeight
  refine Finset.prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  simp [hki]

theorem rpWeight_update {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n))
    (i : Fin n) (x : Option Bool) :
    rpWeight p (update ρ i x) = coordWeight p x * restWeight p ρ i := by
  rw [rpWeight_eq_coordWeight_mul_restWeight p (update ρ i x) i, update_self, restWeight_update]

theorem sum_rpWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin n) (x : Option Bool) => coordWeight p x)).symm
  simp only [sum_coordWeight_eq_one, Finset.prod_const_one] at h
  exact h

/-- `R_p` probability mass of a finite set of restrictions. -/
noncomputable def rpProb {n : ℕ} (p : ℝ) (S : Finset (PartialAssignment (Fin n))) : ℝ :=
  ∑ ρ ∈ S, rpWeight p ρ

theorem rpProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (PartialAssignment (Fin n))) : 0 ≤ rpProb p S :=
  Finset.sum_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1 ρ

theorem rpProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset (PartialAssignment (Fin n))} (h : S ⊆ T) : rpProb p S ≤ rpProb p T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ρ _ _ => rpWeight_nonneg hp0 hp1 ρ

theorem rpProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (PartialAssignment (Fin n))) : rpProb p S ≤ 1 := by
  calc
    rpProb p S ≤ rpProb p Finset.univ := rpProb_mono hp0 hp1 (Finset.subset_univ S)
    _ = 1 := sum_rpWeight_eq_one p

theorem rpProb_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S T : Finset (PartialAssignment (Fin n))) :
    rpProb p (S ∪ T) ≤ rpProb p S + rpProb p T := by
  classical
  unfold rpProb
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun ρ _ _ =>
      rpWeight_nonneg hp0 hp1 ρ)

theorem rpProb_disjoint_add_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T Δ : Finset (PartialAssignment (Fin n))} (hdisj : Disjoint S T) :
    rpProb p (S ∩ Δ) + rpProb p (T ∩ Δ) ≤ rpProb p Δ := by
  have hdisj' : Disjoint (S ∩ Δ) (T ∩ Δ) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  unfold rpProb
  rw [← Finset.sum_union hdisj']
  exact rpProb_mono hp0 hp1 (Finset.union_subset Finset.inter_subset_right
    Finset.inter_subset_right)

/-- Conditional probability `Pr[E | Δ]` under `R_p`, defined as `0` when `Pr[Δ] = 0`. -/
noncomputable def rpCondProb {n : ℕ} (p : ℝ) (E Δ : Finset (PartialAssignment (Fin n))) : ℝ :=
  if rpProb p Δ = 0 then 0 else rpProb p (E ∩ Δ) / rpProb p Δ

theorem rpCondProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) : 0 ≤ rpCondProb p E Δ := by
  unfold rpCondProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (rpProb_nonneg hp0 hp1 _) (rpProb_nonneg hp0 hp1 _)

theorem rpCondProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) : rpCondProb p E Δ ≤ 1 := by
  unfold rpCondProb
  split_ifs with h0
  · norm_num
  · rw [div_le_one (lt_of_le_of_ne (rpProb_nonneg hp0 hp1 Δ) (Ne.symm h0))]
    exact rpProb_mono hp0 hp1 Finset.inter_subset_right

theorem rpCondProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Finset (PartialAssignment (Fin n))} (h : E₁ ⊆ E₂)
    (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p E₁ Δ ≤ rpCondProb p E₂ Δ := by
  unfold rpCondProb
  split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (rpProb_mono hp0 hp1 (Finset.inter_subset_inter h Finset.Subset.rfl))
      (rpProb_nonneg hp0 hp1 Δ)

theorem rpCondProb_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (E₁ ∪ E₂) Δ ≤ rpCondProb p E₁ Δ + rpCondProb p E₂ Δ := by
  unfold rpCondProb
  split_ifs with h0
  · simp
  · have hu : (E₁ ∪ E₂) ∩ Δ = (E₁ ∩ Δ) ∪ (E₂ ∩ Δ) := Finset.union_inter_distrib_right E₁ E₂ Δ
    rw [hu, ← add_div]
    exact div_le_div_of_nonneg_right (rpProb_union_le hp0 hp1 _ _) (rpProb_nonneg hp0 hp1 Δ)

theorem rpCondProb_disjoint_add_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset (PartialAssignment (Fin n))} (hdisj : Disjoint S T)
    (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p S Δ + rpCondProb p T Δ ≤ 1 := by
  unfold rpCondProb
  split_ifs with h0
  · norm_num
  · rw [← add_div, div_le_one (lt_of_le_of_ne (rpProb_nonneg hp0 hp1 Δ) (Ne.symm h0))]
    exact rpProb_disjoint_add_le hp0 hp1 hdisj

theorem rpCondProb_mul_rpProb {n : ℕ} (p : ℝ)
    (E Δ : Finset (PartialAssignment (Fin n)))
    (h0 : rpProb p Δ = 0 → rpProb p (E ∩ Δ) = 0) :
    rpCondProb p E Δ * rpProb p Δ = rpProb p (E ∩ Δ) := by
  unfold rpCondProb
  split_ifs with h
  · simp [h, h0 h]
  · exact div_mul_cancel₀ _ h

theorem rpProb_inter_eq_zero_of_rpProb_eq_zero {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) (h0 : rpProb p Δ = 0) :
    rpProb p (E ∩ Δ) = 0 :=
  le_antisymm (h0 ▸ rpProb_mono hp0 hp1 Finset.inter_subset_right) (rpProb_nonneg hp0 hp1 _)

/-- Conditioning chain rule: `Pr[E ∩ F | Δ] = Pr[F | Δ] * Pr[E | F ∩ Δ]`. -/
theorem rpCondProb_inter_eq_mul {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E F Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (E ∩ F) Δ = rpCondProb p F Δ * rpCondProb p E (F ∩ Δ) := by
  unfold rpCondProb
  by_cases hΔ : rpProb p Δ = 0
  · simp [hΔ]
  · by_cases hF : rpProb p (F ∩ Δ) = 0
    · have hEF : rpProb p (E ∩ (F ∩ Δ)) = 0 := by
        refine le_antisymm ?_ (rpProb_nonneg hp0 hp1 _)
        calc
          rpProb p (E ∩ (F ∩ Δ)) = rpProb p ((E ∩ F) ∩ Δ) := by rw [Finset.inter_assoc]
          _ ≤ rpProb p (F ∩ Δ) :=
            rpProb_mono hp0 hp1
              (Finset.inter_subset_inter Finset.inter_subset_right Finset.Subset.rfl)
          _ = 0 := hF
      simp [hΔ, hF, hEF]
    · rw [Finset.inter_assoc]
      split_ifs
      field_simp [hΔ, hF]

/-- Håstad's shrinkage parameter `q(p) = 2p / (1 - p)`. -/
noncomputable def qParam (p : ℝ) : ℝ :=
  2 * p / (1 - p)

theorem qParam_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 ≤ qParam p :=
  div_nonneg (by linarith) (by linarith)

theorem rpWeight_eq_qParam_mul_update {n : ℕ} {p : ℝ} (hp1 : p ≠ 1)
    {ρ : PartialAssignment (Fin n)} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    rpWeight p ρ = qParam p * rpWeight p (update ρ i (some b)) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [rpWeight_eq_coordWeight_mul_restWeight p ρ i, hi, coordWeight_none,
    rpWeight_update, coordWeight_some]
  unfold qParam
  field_simp [h1p]

end RandomRestrictionWeights

section CauchySchwarz

/-- Finite Cauchy–Schwarz inequality for non-negative weights via Lagrange's identity. -/
theorem weighted_sq_sum_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * f x) ^ 2 ≤ (∑ x ∈ s, w x) * (∑ x ∈ s, w x * (f x) ^ 2) := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (sq_nonneg _)
  have hid : ∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 =
      2 * ((∑ x ∈ s, w x) * (∑ x ∈ s, w x * (f x) ^ 2) - (∑ x ∈ s, w x * f x) ^ 2) := by
    have hpt : ∀ x y : ι, w x * w y * (f x - f y) ^ 2 =
        w x * (w y * (f y) ^ 2) + (w x * (f x) ^ 2) * w y - 2 * ((w x * f x) * (w y * f y)) :=
      fun x y => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h := weighted_sq_sum_le s (fun _ => 1) f (fun _ _ => zero_le_one)
  simpa using h

end CauchySchwarz

section FiltersAndLifting

variable {n : ℕ}

/-- A set of partial assignments is a *filter* [Hastad1998, Definition 2.1] if whenever `ρ ∈ Δ` and
`σ` fixes every coordinate fixed by `ρ` (`σ.Extends ρ`), then `σ ∈ Δ`. -/
def IsFilter (Δ : Finset (PartialAssignment (Fin n))) : Prop :=
  ∀ ⦃ρ σ : PartialAssignment (Fin n)⦄, ρ ∈ Δ → σ.Extends ρ → σ ∈ Δ

theorem isFilter_univ : IsFilter (Finset.univ : Finset (PartialAssignment (Fin n))) :=
  fun _ _ _ _ => Finset.mem_univ _

theorem isFilter_inter {Δ₁ Δ₂ : Finset (PartialAssignment (Fin n))}
    (h₁ : IsFilter Δ₁) (h₂ : IsFilter Δ₂) : IsFilter (Δ₁ ∩ Δ₂) := by
  intro ρ σ hρ hext
  rcases Finset.mem_inter.mp hρ with ⟨hρ₁, hρ₂⟩
  exact Finset.mem_inter.mpr ⟨h₁ hρ₁ hext, h₂ hρ₂ hext⟩

theorem compatible_of_extends {ρ σ : PartialAssignment (Fin n)} (h : σ.Extends ρ) :
    Compatible ρ σ := by
  intro i b₁ b₂ h₁ h₂
  have h₁' := h i b₁ h₁
  rw [h₁'] at h₂
  exact Option.some.inj h₂

theorem union_of_extends {ρ σ : PartialAssignment (Fin n)} (h : σ.Extends ρ) :
    union ρ σ = σ := by
  funext i
  cases hρ : ρ i with
  | none => simp [union, hρ]
  | some b =>
    have hσ := h i b hρ
    simp [union, hρ, hσ]

theorem update_extends_of_eq_none {ρ : PartialAssignment (Fin n)} {i : Fin n}
    (hi : ρ i = none) (x : Option Bool) : PartialAssignment.Extends (update ρ i x) ρ := by
  intro k b hk
  have hki : k ≠ i := fun h => by subst h; rw [hi] at hk; cases hk
  simp [hki, hk]

theorem update_none_extends {ρ σ : PartialAssignment (Fin n)} (h : σ.Extends ρ) (i : Fin n) :
    PartialAssignment.Extends (update σ i none) (update ρ i none) := by
  intro k b hk
  by_cases hki : k = i
  · subst hki; simp at hk
  · simp only [update_of_ne hki] at hk ⊢
    exact h k b hk

theorem simplifyRestrict_of_extends {ρ σ : PartialAssignment (Fin n)}
    (h : σ.Extends ρ) (φ : DMFormula n) :
    simplifyRestrict σ φ = simplifyRestrict σ (simplifyRestrict ρ φ) := by
  rw [simplifyRestrict_simplifyRestrict (compatible_of_extends h) φ, union_of_extends h]

theorem isFilter_filter_simplifyRestrict_eq_const (φ : DMFormula n) (b : Bool) :
    IsFilter (Finset.univ.filter fun ρ => simplifyRestrict ρ φ = .const b) := by
  intro ρ σ hρ hext
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  rw [simplifyRestrict_of_extends hext φ, hρ, simplifyRestrict_const]

theorem isFilter_filter_leafSize_le (φ : DMFormula n) (k : ℕ) :
    IsFilter (Finset.univ.filter fun ρ => (simplifyRestrict ρ φ).leafSize ≤ k) := by
  intro ρ σ hρ hext
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  rw [simplifyRestrict_of_extends hext φ]
  exact (leafSize_simplifyRestrict_le σ _).trans hρ

/-- Lifting a set of restrictions (fixing `i` to `none`) back to a filter over all restrictions by
unrestricting coordinate `i`. -/
def liftFilter (S : Finset (PartialAssignment (Fin n))) (i : Fin n) :
    Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun σ => update σ i none ∈ S

theorem mem_liftFilter {S : Finset (PartialAssignment (Fin n))} {i : Fin n}
    {σ : PartialAssignment (Fin n)} :
    σ ∈ liftFilter S i ↔ update σ i none ∈ S := by
  simp [liftFilter]

theorem isFilter_liftFilter_eq_lit {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (φ : DMFormula n) (i : Fin n) (neg : Bool) :
    IsFilter (liftFilter (Δ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg) i) := by
  intro σ τ hσ hext
  simp only [mem_liftFilter, Finset.mem_filter] at hσ ⊢
  rcases hσ with ⟨hρΔ, hρlit⟩
  have hext' := update_none_extends hext i
  refine ⟨hΔ hρΔ hext', ?_⟩
  rw [simplifyRestrict_of_extends hext' φ, hρlit]
  simp

theorem eq_none_of_simplifyRestrict_eq_lit {ρ : PartialAssignment (Fin n)} {φ : DMFormula n}
    {i : Fin n} {neg : Bool} (h : simplifyRestrict ρ φ = .lit i neg) : ρ i = none := by
  by_contra hne
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hnotin := not_mem_vars_simplifyRestrict_of_eq_some hb φ
  rw [h] at hnotin
  exact hnotin (by simp)

/-- Conditioning on `S` (all having `ρ i = none`) gives the exact same conditional probability for a
coordinate-`i`-independent event `E` as conditioning on `liftFilter S i` whenever `0 < p`. -/
theorem rpCondProb_eq_liftFilter {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {E S : Finset (PartialAssignment (Fin n))} {i : Fin n}
    (hS : ∀ ρ ∈ S, ρ i = none)
    (hE : ∀ ρ x, update ρ i x ∈ E ↔ ρ ∈ E) :
    rpCondProb p E S = rpCondProb p E (liftFilter S i) := by
  have sum_lift : ∀ T : Finset (PartialAssignment (Fin n)), (∀ ρ ∈ T, ρ i = none) →
      rpProb p T = p * rpProb p (liftFilter T i) := by
    intro T hT
    have hbij : rpProb p (liftFilter T i) =
        ∑ ρ ∈ T, ∑ x : Option Bool, rpWeight p (update ρ i x) := by
      unfold rpProb
      symm
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun px _ => update px.1 i px.2)
        (fun px hpx => by
          rcases Finset.mem_product.mp hpx with ⟨h1, _⟩
          simp only [mem_liftFilter]
          have heq : update (update px.1 i px.2) i none = px.1 := by
            funext k
            by_cases hki : k = i
            · subst hki; simp [hT _ h1]
            · simp [hki]
          rwa [heq])
        (fun px₁ hpx₁ px₂ hpx₂ heq => by
          rcases Finset.mem_product.mp hpx₁ with ⟨h1, _⟩
          rcases Finset.mem_product.mp hpx₂ with ⟨h2, _⟩
          have hx : px₁.2 = px₂.2 := by
            have := congrFun heq i
            simpa using this
          have hp12 : px₁.1 = px₂.1 := by
            funext k
            by_cases hki : k = i
            · subst hki; rw [hT _ h1, hT _ h2]
            · have := congrFun heq k
              simpa [hki] using this
          exact Prod.ext hp12 hx)
        (fun σ hσ => by
          rw [mem_liftFilter] at hσ
          exact ⟨⟨update σ i none, σ i⟩, Finset.mem_product.mpr ⟨hσ, Finset.mem_univ _⟩, by
            funext k; by_cases hki : k = i <;> simp [hki]⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hpt : ∀ ρ ∈ T, ∑ x : Option Bool, rpWeight p (update ρ i x) = restWeight p ρ i := by
      intro ρ _
      simp_rw [rpWeight_update, ← Finset.sum_mul, sum_coordWeight_eq_one, one_mul]
    rw [Finset.sum_congr rfl hpt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [rpWeight_eq_coordWeight_mul_restWeight p ρ i, hT ρ hρ, coordWeight_none]
  have hS_mass := sum_lift S hS
  have hES_sub : ∀ ρ ∈ E ∩ S, ρ i = none := fun ρ hρ => hS ρ (Finset.mem_inter.mp hρ).2
  have hES_mass := sum_lift (E ∩ S) hES_sub
  have hlift_inter : liftFilter (E ∩ S) i = E ∩ liftFilter S i := by
    ext σ
    simp only [mem_liftFilter, Finset.mem_inter]
    rw [hE σ none]
  rw [hlift_inter] at hES_mass
  unfold rpCondProb
  have hp0' : p ≠ 0 := ne_of_gt hp0
  by_cases hL : rpProb p (liftFilter S i) = 0
  · have hS0 : rpProb p S = 0 := by rw [hS_mass, hL, mul_zero]
    have hEL0 : rpProb p (E ∩ liftFilter S i) = 0 :=
      rpProb_inter_eq_zero_of_rpProb_eq_zero hp0.le hp1 E (liftFilter S i) hL
    simp [hL, hS0]
  · have hS0 : rpProb p S ≠ 0 := by rw [hS_mass]; exact mul_ne_zero hp0' hL
    split_ifs <;> first | contradiction | (rw [hES_mass, hS_mass]; field_simp [hp0'])

end FiltersAndLifting

section ExtendedKW

variable {n : ℕ}

/-- Completion of `ρ` that sets every free variable to `true`. -/
def completeTrue (ρ : PartialAssignment (Fin n)) : BitString n :=
  fun i => (ρ i).getD true

theorem completeTrue_eq_fill (ρ : PartialAssignment (Fin n)) :
    completeTrue ρ = ρ.fill (fun _ => true) :=
  rfl

@[simp] theorem completeTrue_update_some (ρ : PartialAssignment (Fin n)) (i : Fin n) (b : Bool) :
    completeTrue (update ρ i (some b)) = update (completeTrue ρ) i b := by
  funext k
  by_cases hki : k = i <;> simp [completeTrue, hki]

theorem eval_completeTrue_eq_of_simplifyRestrict_eq_const {ρ : PartialAssignment (Fin n)}
    {φ : DMFormula n} {b : Bool} (h : simplifyRestrict ρ φ = .const b) :
    φ.eval (completeTrue ρ) = b := by
  have hev := eval_simplifyRestrict ρ φ (fun _ => true)
  rw [h, DMFormula.eval_const, ← completeTrue_eq_fill] at hev
  exact hev.symm

/-- Indexing type of leaves of a De Morgan formula `φ`. -/
@[simp] def DMFormula.Leaf : DMFormula n → Type
  | .const _ => Empty
  | .lit _ _ => Unit
  | .and φ₁ φ₂ => φ₁.Leaf ⊕ φ₂.Leaf
  | .or φ₁ φ₂ => φ₁.Leaf ⊕ φ₂.Leaf

instance DMFormula.instFintypeLeaf : (φ : DMFormula n) → Fintype φ.Leaf
  | .const _ => inferInstanceAs (Fintype Empty)
  | .lit _ _ => inferInstanceAs (Fintype Unit)
  | .and φ₁ φ₂ => @instFintypeSum _ _ (instFintypeLeaf φ₁) (instFintypeLeaf φ₂)
  | .or φ₁ φ₂ => @instFintypeSum _ _ (instFintypeLeaf φ₁) (instFintypeLeaf φ₂)

instance DMFormula.instDecidableEqLeaf : (φ : DMFormula n) → DecidableEq φ.Leaf
  | .const _ => inferInstanceAs (DecidableEq Empty)
  | .lit _ _ => inferInstanceAs (DecidableEq Unit)
  | .and φ₁ φ₂ => @instDecidableEqSum _ _ (instDecidableEqLeaf φ₁) (instDecidableEqLeaf φ₂)
  | .or φ₁ φ₂ => @instDecidableEqSum _ _ (instDecidableEqLeaf φ₁) (instDecidableEqLeaf φ₂)

@[simp] theorem DMFormula.card_leaf (φ : DMFormula n) :
    Fintype.card φ.Leaf = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change Fintype.card (φ₁.Leaf ⊕ φ₂.Leaf) = φ₁.leafSize + φ₂.leafSize
    rw [Fintype.card_sum, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change Fintype.card (φ₁.Leaf ⊕ φ₂.Leaf) = φ₁.leafSize + φ₂.leafSize
    rw [Fintype.card_sum, ih₁, ih₂]

/-- Variable index at leaf `j`. -/
def DMFormula.Leaf.var : {φ : DMFormula n} → φ.Leaf → Fin n
  | .const _, j => Empty.elim j
  | .lit i _, _ => i
  | .and _ _, .inl j₁ => j₁.var
  | .and _ _, .inr j₂ => j₂.var
  | .or _ _, .inl j₁ => j₁.var
  | .or _ _, .inr j₂ => j₂.var

/-- Negation bit at leaf `j` (`false` means `x_i`, `true` means `¬ x_i`). -/
def DMFormula.Leaf.neg : {φ : DMFormula n} → φ.Leaf → Bool
  | .const _, j => Empty.elim j
  | .lit _ neg, _ => neg
  | .and _ _, .inl j₁ => j₁.neg
  | .and _ _, .inr j₂ => j₂.neg
  | .or _ _, .inl j₁ => j₁.neg
  | .or _ _, .inr j₂ => j₂.neg

/-- Left-hand Karchmer–Wigderson rectangle predicate for a 0-input `x` reaching leaf `j`. -/
def inLeft : (φ : DMFormula n) → φ.Leaf → BitString n → Prop
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, x => (x i != neg) = false
  | .and φ₁ _, .inl j₁, x => inLeft φ₁ j₁ x
  | .and φ₁ φ₂, .inr j₂, x => φ₁.eval x = true ∧ inLeft φ₂ j₂ x
  | .or φ₁ φ₂, .inl j₁, x => inLeft φ₁ j₁ x ∧ φ₂.eval x = false
  | .or φ₁ φ₂, .inr j₂, x => φ₁.eval x = false ∧ inLeft φ₂ j₂ x

/-- Right-hand Karchmer–Wigderson rectangle predicate for a 1-input `y` reaching leaf `j`. -/
def inRight : (φ : DMFormula n) → φ.Leaf → BitString n → Prop
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, y => (y i != neg) = true
  | .and φ₁ φ₂, .inl j₁, y => inRight φ₁ j₁ y ∧ φ₂.eval y = true
  | .and φ₁ φ₂, .inr j₂, y => φ₁.eval y = true ∧ inRight φ₂ j₂ y
  | .or φ₁ _, .inl j₁, y => inRight φ₁ j₁ y
  | .or φ₁ φ₂, .inr j₂, y => φ₁.eval y = false ∧ inRight φ₂ j₂ y

instance instDecidableInLeft :
    (φ : DMFormula n) → (j : φ.Leaf) → (x : BitString n) → Decidable (inLeft φ j x)
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, x => inferInstanceAs (Decidable ((x i != neg) = false))
  | .and φ₁ _, .inl j₁, x => instDecidableInLeft φ₁ j₁ x
  | .and _ φ₂, .inr j₂, x =>
    @instDecidableAnd _ _ inferInstance (instDecidableInLeft φ₂ j₂ x)
  | .or φ₁ _, .inl j₁, x =>
    @instDecidableAnd _ _ (instDecidableInLeft φ₁ j₁ x) inferInstance
  | .or _ φ₂, .inr j₂, x =>
    @instDecidableAnd _ _ inferInstance (instDecidableInLeft φ₂ j₂ x)

instance instDecidableInRight :
    (φ : DMFormula n) → (j : φ.Leaf) → (y : BitString n) → Decidable (inRight φ j y)
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, y => inferInstanceAs (Decidable ((y i != neg) = true))
  | .and φ₁ _, .inl j₁, y =>
    @instDecidableAnd _ _ (instDecidableInRight φ₁ j₁ y) inferInstance
  | .and _ φ₂, .inr j₂, y =>
    @instDecidableAnd _ _ inferInstance (instDecidableInRight φ₂ j₂ y)
  | .or φ₁ _, .inl j₁, y => instDecidableInRight φ₁ j₁ y
  | .or _ φ₂, .inr j₂, y =>
    @instDecidableAnd _ _ inferInstance (instDecidableInRight φ₂ j₂ y)

theorem inLeft_sound {φ : DMFormula n} : ∀ {j : φ.Leaf} {x : BitString n},
    inLeft φ j x → φ.eval x = false ∧ (x j.var != j.neg) = false := by
  induction φ with
  | const _ => intro j; exact Empty.elim j
  | lit _ _ => intro _ _ h; exact ⟨h, h⟩
  | and _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ =>
      have ⟨h1, h2⟩ := ih₁ h
      exact ⟨by simp [h1], h2⟩
    | inr _ =>
      have ⟨h1, h2⟩ := ih₂ h.2
      exact ⟨by simp [h.1, h1], h2⟩
  | or _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ =>
      have ⟨h1, h2⟩ := ih₁ h.1
      exact ⟨by simp [h1, h.2], h2⟩
    | inr _ =>
      have ⟨h1, h2⟩ := ih₂ h.2
      exact ⟨by simp [h.1, h1], h2⟩

theorem inRight_sound {φ : DMFormula n} : ∀ {j : φ.Leaf} {y : BitString n},
    inRight φ j y → φ.eval y = true ∧ (y j.var != j.neg) = true := by
  induction φ with
  | const _ => intro j; exact Empty.elim j
  | lit _ _ => intro _ _ h; exact ⟨h, h⟩
  | and _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ =>
      have ⟨h1, h2⟩ := ih₁ h.1
      exact ⟨by simp [h1, h.2], h2⟩
    | inr _ =>
      have ⟨h1, h2⟩ := ih₂ h.2
      exact ⟨by simp [h.1, h1], h2⟩
  | or _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ =>
      have ⟨h1, h2⟩ := ih₁ h
      exact ⟨by simp [h1], h2⟩
    | inr _ =>
      have ⟨h1, h2⟩ := ih₂ h.2
      exact ⟨by simp [h.1, h1], h2⟩

theorem kw_covering : ∀ {φ : DMFormula n}, φ.NoConst → ∀ {x y : BitString n},
    φ.eval x = false → φ.eval y = true → ∃ j : φ.Leaf, inLeft φ j x ∧ inRight φ j y
  | .const _, hnc, _, _, _, _ => hnc.elim
  | .lit _ _, _, x, y, hx, hy => ⟨(), hx, hy⟩
  | .and φ₁ φ₂, hnc, x, y, hx, hy => by
    simp only [DMFormula.eval_and, Bool.and_eq_false_iff, Bool.and_eq_true] at hx hy
    rcases hx with hx₁ | hx₂
    · obtain ⟨j₁, hl, hr⟩ := kw_covering hnc.1 hx₁ hy.1
      exact ⟨.inl j₁, hl, hr, hy.2⟩
    · cases hx₁' : φ₁.eval x with
      | false =>
        obtain ⟨j₁, hl, hr⟩ := kw_covering hnc.1 hx₁' hy.1
        exact ⟨.inl j₁, hl, hr, hy.2⟩
      | true =>
        obtain ⟨j₂, hl, hr⟩ := kw_covering hnc.2 hx₂ hy.2
        exact ⟨.inr j₂, ⟨hx₁', hl⟩, ⟨hy.1, hr⟩⟩
  | .or φ₁ φ₂, hnc, x, y, hx, hy => by
    simp only [DMFormula.eval_or, Bool.or_eq_false_iff, Bool.or_eq_true] at hx hy
    rcases hy with hy₁ | hy₂
    · obtain ⟨j₁, hl, hr⟩ := kw_covering hnc.1 hx.1 hy₁
      exact ⟨.inl j₁, ⟨hl, hx.2⟩, hr⟩
    · cases hy₁' : φ₁.eval y with
      | true =>
        obtain ⟨j₁, hl, hr⟩ := kw_covering hnc.1 hx.1 hy₁'
        exact ⟨.inl j₁, ⟨hl, hx.2⟩, hr⟩
      | false =>
        obtain ⟨j₂, hl, hr⟩ := kw_covering hnc.2 hx.2 hy₂
        exact ⟨.inr j₂, ⟨hx.1, hl⟩, ⟨hy₁', hr⟩⟩

theorem kw_disjoint {φ : DMFormula n} :
    ∀ {j₁ j₂ : φ.Leaf} {x y : BitString n},
      inLeft φ j₁ x → inRight φ j₁ y → inLeft φ j₂ x → inRight φ j₂ y → j₁ = j₂ := by
  induction φ with
  | const _ => intro j₁; exact Empty.elim j₁
  | lit _ _ => intro j₁ j₂; cases j₁; cases j₂; intros; rfl
  | and φ₁ _ ih₁ ih₂ =>
    intro j₁ j₂ _ _ hl1 hr1 hl2 hr2
    cases j₁ with
    | inl _ =>
      cases j₂ with
      | inl _ => exact congrArg Sum.inl (ih₁ hl1 hr1.1 hl2 hr2.1)
      | inr _ =>
        have ⟨hfa, _⟩ := inLeft_sound (φ := φ₁) hl1
        rw [hl2.1] at hfa
        cases hfa
    | inr _ =>
      cases j₂ with
      | inl _ =>
        have ⟨hfa, _⟩ := inLeft_sound (φ := φ₁) hl2
        rw [hl1.1] at hfa
        cases hfa
      | inr _ => exact congrArg Sum.inr (ih₂ hl1.2 hr1.2 hl2.2 hr2.2)
  | or φ₁ _ ih₁ ih₂ =>
    intro j₁ j₂ _ _ hl1 hr1 hl2 hr2
    cases j₁ with
    | inl _ =>
      cases j₂ with
      | inl _ => exact congrArg Sum.inl (ih₁ hl1.1 hr1 hl2.1 hr2)
      | inr _ =>
        have ⟨htr, _⟩ := inRight_sound (φ := φ₁) hr1
        rw [hr2.1] at htr
        cases htr
    | inr _ =>
      cases j₂ with
      | inl _ =>
        have ⟨htr, _⟩ := inRight_sound (φ := φ₁) hr2
        rw [hr1.1] at htr
        cases htr
      | inr _ => exact congrArg Sum.inr (ih₂ hl1.2 hr1.2 hl2.2 hr2.2)

/-- Restrictions in `Δ` simplifying `φ` to `false`. -/
def Aset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun σ => simplifyRestrict σ φ = .const false

/-- Restrictions in `Δ` simplifying `φ` to `true`. -/
def Bset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun τ => simplifyRestrict τ φ = .const true

/-- Restrictions in `Δ` simplifying `φ` to leaf size `1`. -/
def Cset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun ρ => (simplifyRestrict ρ φ).leafSize = 1

/-- Sub-rectangle of `Aset φ Δ` routed to leaf `j`. -/
def Aj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Aset φ Δ).filter fun σ => inLeft φ j (completeTrue σ)

/-- Sub-rectangle of `Bset φ Δ` routed to leaf `j`. -/
def Bj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Bset φ Δ).filter fun τ => inRight φ j (completeTrue τ)

/-- Restrictions in `Cset φ Δ` whose KW witness pair `(ρ|_{x_j=neg}, ρ|_{x_j=!neg})` reaches
leaf `j`. -/
def Cj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Cset φ Δ).filter fun ρ =>
    simplifyRestrict ρ φ = .lit j.var j.neg ∧
    inLeft φ j (completeTrue (update ρ j.var (some j.neg))) ∧
    inRight φ j (completeTrue (update ρ j.var (some (!j.neg))))

theorem Aset_subset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} :
    Aset φ Δ ⊆ Δ := Finset.filter_subset _ _

theorem Bset_subset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} :
    Bset φ Δ ⊆ Δ := Finset.filter_subset _ _

theorem Cset_subset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} :
    Cset φ Δ ⊆ Δ := Finset.filter_subset _ _

theorem Aset_disjoint_Bset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Disjoint (Aset φ Δ) (Bset φ Δ) := by
  rw [Finset.disjoint_left]
  intro ρ hA hB
  simp only [Aset, Bset, Finset.mem_filter] at hA hB
  have h := hA.2.symm.trans hB.2
  cases h

theorem Aj_subset_Aset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} {j : φ.Leaf} :
    Aj φ Δ j ⊆ Aset φ Δ := Finset.filter_subset _ _

theorem Bj_subset_Bset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} {j : φ.Leaf} :
    Bj φ Δ j ⊆ Bset φ Δ := Finset.filter_subset _ _

theorem Cj_subset_Cset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} {j : φ.Leaf} :
    Cj φ Δ j ⊆ Cset φ Δ := Finset.filter_subset _ _

theorem pairwiseDisjoint_Bj_of_mem {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} {σ : PartialAssignment (Fin n)} :
    ((Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j) : Set φ.Leaf).PairwiseDisjoint
      (fun j => Bj φ Δ j) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro τ hτ₁ hτ₂
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Aj, Bj] at hj₁ hj₂ hτ₁ hτ₂
  exact hne (kw_disjoint hj₁.2 hτ₁.2 hj₂.2 hτ₂.2)

/-- Sum of `rpProb p (Bj φ Δ j)` over all leaves `j` reaching `σ ∈ Aset` is at most
`rpProb p (Bset φ Δ) ≤ 1`. -/
theorem sum_rpProb_Bj_le_Bset_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n)))
    (σ : PartialAssignment (Fin n)) :
    ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j), rpProb p (Bj φ Δ j) ≤
      rpProb p (Bset φ Δ) := by
  unfold rpProb
  rw [← Finset.sum_biUnion pairwiseDisjoint_Bj_of_mem]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun τ _ _ => rpWeight_nonneg hp0 hp1 τ)
  intro τ hτ
  rw [Finset.mem_biUnion] at hτ
  rcases hτ with ⟨j, _, hj⟩
  exact Bj_subset_Bset hj

theorem sum_rpProb_Aj_mul_Bj_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    ∑ j : φ.Leaf, rpProb p (Aj φ Δ j) * rpProb p (Bj φ Δ j) ≤
      rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ) := by
  have hswap : ∑ j : φ.Leaf, rpProb p (Aj φ Δ j) * rpProb p (Bj φ Δ j) =
      ∑ σ ∈ Aset φ Δ, rpWeight p σ *
        ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j),
          rpProb p (Bj φ Δ j) := by
    simp_rw [rpProb, Finset.sum_mul]
    calc
      ∑ j : φ.Leaf, ∑ σ ∈ Aj φ Δ j, rpWeight p σ * rpProb p (Bj φ Δ j)
          = ∑ j : φ.Leaf, ∑ σ ∈ Aset φ Δ,
              if σ ∈ Aj φ Δ j then rpWeight p σ * rpProb p (Bj φ Δ j) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by
              ext σ; simp [Aj, Aset]) (fun _ _ => rfl)
      _ = ∑ σ ∈ Aset φ Δ, ∑ j : φ.Leaf,
            if σ ∈ Aj φ Δ j then rpWeight p σ * rpProb p (Bj φ Δ j) else 0 := Finset.sum_comm
      _ = ∑ σ ∈ Aset φ Δ, rpWeight p σ *
            ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j),
              rpProb p (Bj φ Δ j) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
  rw [hswap]
  calc
    ∑ σ ∈ Aset φ Δ, rpWeight p σ *
        ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j),
          rpProb p (Bj φ Δ j)
        ≤ ∑ σ ∈ Aset φ Δ, rpWeight p σ * rpProb p (Bset φ Δ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          exact mul_le_mul_of_nonneg_left
            (sum_rpProb_Bj_le_Bset_of_mem hp0 hp1 φ Δ σ) (rpWeight_nonneg hp0 hp1 σ)
    _ = rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ) := by
          unfold rpProb
          rw [← Finset.sum_mul]

theorem mem_Cset_exists_leaf {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (_hΔ : IsFilter Δ)
    {ρ : PartialAssignment (Fin n)} (hρ : ρ ∈ Cset φ Δ) :
    ∃ j : φ.Leaf, ρ ∈ Cj φ Δ j := by
  have hρΔ : ρ ∈ Δ := Cset_subset hρ
  have hl1 : (simplifyRestrict ρ φ).leafSize = 1 := (Finset.mem_filter.mp hρ).2
  obtain ⟨i, neg, hlit⟩ := (isConstOrNoConst_simplifyRestrict ρ φ).eq_lit_of_leafSize_eq_one hl1
  have hfree : ρ i = none := eq_none_of_simplifyRestrict_eq_lit hlit
  set ρ₀ := update ρ i (some neg)
  set ρ₁ := update ρ i (some (!neg))
  have hext₀ : PartialAssignment.Extends ρ₀ ρ := update_extends_of_eq_none hfree (some neg)
  have hext₁ : PartialAssignment.Extends ρ₁ ρ := update_extends_of_eq_none hfree (some (!neg))
  have hsr₀ : simplifyRestrict ρ₀ φ = .const false := by
    rw [simplifyRestrict_of_extends hext₀ φ, hlit, simplifyRestrict_lit]
    dsimp only [ρ₀]
    rw [update_self]
    cases neg <;> rfl
  have hsr₁ : simplifyRestrict ρ₁ φ = .const true := by
    rw [simplifyRestrict_of_extends hext₁ φ, hlit, simplifyRestrict_lit]
    dsimp only [ρ₁]
    rw [update_self]
    cases neg <;> rfl
  have hev₀ : φ.eval (completeTrue ρ₀) = false :=
    eval_completeTrue_eq_of_simplifyRestrict_eq_const hsr₀
  have hev₁ : φ.eval (completeTrue ρ₁) = true :=
    eval_completeTrue_eq_of_simplifyRestrict_eq_const hsr₁
  obtain ⟨j, hL, hR⟩ := kw_covering hφ hev₀ hev₁
  have ⟨_, hjL⟩ := inLeft_sound hL
  have ⟨_, hjR⟩ := inRight_sound hR
  have hji : j.var = i := by
    by_contra hne
    have hagree : completeTrue ρ₀ j.var = completeTrue ρ₁ j.var := by
      simp [ρ₀, ρ₁, completeTrue, hne]
    rw [hagree] at hjL
    rw [hjL] at hjR
    cases hjR
  have hjneg : j.neg = neg := by
    have h0 : completeTrue ρ₀ j.var = neg := by simp [ρ₀, hji, completeTrue]
    rw [h0] at hjL
    cases neg <;> cases hjn : j.neg <;> simp_all
  refine ⟨j, Finset.mem_filter.mpr ⟨hρ, ?_⟩⟩
  refine ⟨by rw [hji, hjneg]; exact hlit, ?_, ?_⟩
  · rw [hji, hjneg]; exact hL
  · rw [hji, hjneg]; exact hR

theorem rpProb_Cset_le_sum_Cj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpProb p (Cset φ Δ) ≤ ∑ j : φ.Leaf, rpProb p (Cj φ Δ j) := by
  unfold rpProb
  calc
    ∑ ρ ∈ Cset φ Δ, rpWeight p ρ
        ≤ ∑ ρ ∈ (Finset.univ : Finset φ.Leaf).biUnion (fun j => Cj φ Δ j), rpWeight p ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => by
            obtain ⟨j, hj⟩ := mem_Cset_exists_leaf hφ hΔ hρ
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
            (fun ρ _ _ => rpWeight_nonneg hp0 hp1 ρ)
    _ ≤ ∑ j : φ.Leaf, ∑ ρ ∈ Cj φ Δ j, rpWeight p ρ := by
          have hgen : ∀ s : Finset φ.Leaf,
              ∑ ρ ∈ s.biUnion (fun j => Cj φ Δ j), rpWeight p ρ ≤
                ∑ j ∈ s, ∑ ρ ∈ Cj φ Δ j, rpWeight p ρ := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert hj]
              have hle : ∑ ρ ∈ Cj φ Δ j ∪ s.biUnion (fun k => Cj φ Δ k), rpWeight p ρ ≤
                  (∑ ρ ∈ Cj φ Δ j, rpWeight p ρ) +
                    ∑ ρ ∈ s.biUnion (fun k => Cj φ Δ k), rpWeight p ρ :=
                rpProb_union_le hp0 hp1 _ _
              linarith
          exact hgen Finset.univ

theorem rpProb_Cj_le_qParam_mul_Aj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) (j : φ.Leaf) :
    rpProb p (Cj φ Δ j) ≤ qParam p * rpProb p (Aj φ Δ j) := by
  have hp1_ne : p ≠ 1 := ne_of_lt hp1
  let f : PartialAssignment (Fin n) → PartialAssignment (Fin n) :=
    fun ρ => update ρ j.var (some j.neg)
  have hsub : (Cj φ Δ j).image f ⊆ Aj φ Δ j := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨ρ, hρ, rfl⟩
    rcases Finset.mem_filter.mp hρ with ⟨hC, hlit, hL, _⟩
    have hfree : ρ j.var = none := eq_none_of_simplifyRestrict_eq_lit hlit
    have hext := update_extends_of_eq_none hfree (some j.neg)
    have hsr : simplifyRestrict (f ρ) φ = .const false := by
      rw [simplifyRestrict_of_extends hext φ, hlit, simplifyRestrict_lit, update_self]
      cases j.neg <;> rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hΔ (Cset_subset hC) hext, hsr⟩, hL⟩
  have hinj : Set.InjOn f ↑(Cj φ Δ j) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    have h1 := eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp hρ₁).2.1
    have h2 := eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp hρ₂).2.1
    funext k
    by_cases hk : k = j.var
    · subst hk; rw [h1, h2]
    · have := congrFun heq k
      simpa [f, hk] using this
  unfold rpProb
  calc
    ∑ ρ ∈ Cj φ Δ j, rpWeight p ρ
        = ∑ ρ ∈ Cj φ Δ j, qParam p * rpWeight p (f ρ) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hfree := eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp hρ).2.1
          exact rpWeight_eq_qParam_mul_update hp1_ne hfree j.neg
    _ = qParam p * ∑ ρ ∈ Cj φ Δ j, rpWeight p (f ρ) := (Finset.mul_sum _ _ _).symm
    _ = qParam p * ∑ σ ∈ (Cj φ Δ j).image f, rpWeight p σ := by
          rw [Finset.sum_image hinj]
    _ ≤ qParam p * ∑ σ ∈ Aj φ Δ j, rpWeight p σ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun σ _ _ => rpWeight_nonneg hp0 hp1.le σ)
            (qParam_nonneg hp0 hp1)

theorem rpProb_Cj_le_qParam_mul_Bj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) (j : φ.Leaf) :
    rpProb p (Cj φ Δ j) ≤ qParam p * rpProb p (Bj φ Δ j) := by
  have hp1_ne : p ≠ 1 := ne_of_lt hp1
  let f : PartialAssignment (Fin n) → PartialAssignment (Fin n) :=
    fun ρ => update ρ j.var (some (!j.neg))
  have hsub : (Cj φ Δ j).image f ⊆ Bj φ Δ j := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨ρ, hρ, rfl⟩
    rcases Finset.mem_filter.mp hρ with ⟨hC, hlit, _, hR⟩
    have hfree : ρ j.var = none := eq_none_of_simplifyRestrict_eq_lit hlit
    have hext := update_extends_of_eq_none hfree (some (!j.neg))
    have hsr : simplifyRestrict (f ρ) φ = .const true := by
      rw [simplifyRestrict_of_extends hext φ, hlit, simplifyRestrict_lit, update_self]
      cases j.neg <;> rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hΔ (Cset_subset hC) hext, hsr⟩, hR⟩
  have hinj : Set.InjOn f ↑(Cj φ Δ j) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    have h1 := eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp hρ₁).2.1
    have h2 := eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp hρ₂).2.1
    funext k
    by_cases hk : k = j.var
    · subst hk; rw [h1, h2]
    · have := congrFun heq k
      simpa [f, hk] using this
  unfold rpProb
  calc
    ∑ ρ ∈ Cj φ Δ j, rpWeight p ρ
        = ∑ ρ ∈ Cj φ Δ j, qParam p * rpWeight p (f ρ) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hfree := eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp hρ).2.1
          exact rpWeight_eq_qParam_mul_update hp1_ne hfree (!j.neg)
    _ = qParam p * ∑ ρ ∈ Cj φ Δ j, rpWeight p (f ρ) := (Finset.mul_sum _ _ _).symm
    _ = qParam p * ∑ σ ∈ (Cj φ Δ j).image f, rpWeight p σ := by
          rw [Finset.sum_image hinj]
    _ ≤ qParam p * ∑ σ ∈ Bj φ Δ j, rpWeight p σ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun σ _ _ => rpWeight_nonneg hp0 hp1.le σ)
            (qParam_nonneg hp0 hp1)

/-- **Håstad (1998) Lemma 4.1:** Extended Khrapchenko / Karchmer–Wigderson bound for `Pr[L(φ|_ρ) =
1 | Δ]`. -/
theorem rpCondProb_leafSize_eq_one_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpCondProb p (Cset φ Δ) Δ ≤
      qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpCondProb p (Aset φ Δ) Δ *
        rpCondProb p (Bset φ Δ) Δ) := by
  have hq : 0 ≤ qParam p := qParam_nonneg hp0 hp1
  by_cases hΔ0 : rpProb p Δ = 0
  · simp [rpCondProb, hΔ0]
  · have hD : 0 < rpProb p Δ := lt_of_le_of_ne (rpProb_nonneg hp0 hp1.le Δ) (Ne.symm hΔ0)
    have hCsum : rpProb p (Cset φ Δ) ≤ ∑ j : φ.Leaf, rpProb p (Cj φ Δ j) :=
      rpProb_Cset_le_sum_Cj hp0 hp1.le hφ hΔ
    have hcs : (∑ j : φ.Leaf, rpProb p (Cj φ Δ j)) ^ 2 ≤
        (φ.leafSize : ℝ) * ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset φ.Leaf)
        (fun j => rpProb p (Cj φ Δ j))
      simpa using h
    have hsq_le : ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 ≤
        (qParam p) ^ 2 * (rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
      calc
        ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2
            ≤ ∑ j : φ.Leaf, (qParam p * rpProb p (Aj φ Δ j)) *
                (qParam p * rpProb p (Bj φ Δ j)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [sq]
              exact mul_le_mul (rpProb_Cj_le_qParam_mul_Aj hp0 hp1 hΔ j)
                (rpProb_Cj_le_qParam_mul_Bj hp0 hp1 hΔ j)
                (rpProb_nonneg hp0 hp1.le _) (mul_nonneg hq (rpProb_nonneg hp0 hp1.le _))
        _ = (qParam p) ^ 2 * ∑ j : φ.Leaf, rpProb p (Aj φ Δ j) * rpProb p (Bj φ Δ j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (qParam p) ^ 2 * (rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
              exact mul_le_mul_of_nonneg_left (sum_rpProb_Aj_mul_Bj_le hp0 hp1.le φ Δ)
                (sq_nonneg _)
    have hprob_sq : (rpProb p (Cset φ Δ)) ^ 2 ≤
        (qParam p) ^ 2 * ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
      calc
        (rpProb p (Cset φ Δ)) ^ 2
            ≤ (∑ j : φ.Leaf, rpProb p (Cj φ Δ j)) ^ 2 :=
              pow_le_pow_left₀ (rpProb_nonneg hp0 hp1.le _) hCsum 2
        _ ≤ (φ.leafSize : ℝ) * ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 := hcs
        _ ≤ (φ.leafSize : ℝ) *
              ((qParam p) ^ 2 * (rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ))) :=
              mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
        _ = (qParam p) ^ 2 * ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
              ring
    have hprob : rpProb p (Cset φ Δ) ≤
        qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
      calc
        rpProb p (Cset φ Δ) = Real.sqrt ((rpProb p (Cset φ Δ)) ^ 2) :=
          (Real.sqrt_sq (rpProb_nonneg hp0 hp1.le _)).symm
        _ ≤ Real.sqrt ((qParam p) ^ 2 *
              ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ))) :=
          Real.sqrt_le_sqrt hprob_sq
        _ = Real.sqrt ((qParam p) ^ 2) *
              Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) :=
          Real.sqrt_mul (sq_nonneg _) _
        _ = qParam p *
              Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
          rw [Real.sqrt_sq hq]
    have hCinter : Cset φ Δ ∩ Δ = Cset φ Δ := Finset.inter_eq_left.mpr Cset_subset
    have hAinter : Aset φ Δ ∩ Δ = Aset φ Δ := Finset.inter_eq_left.mpr Aset_subset
    have hBinter : Bset φ Δ ∩ Δ = Bset φ Δ := Finset.inter_eq_left.mpr Bset_subset
    unfold rpCondProb
    split_ifs
    rw [hCinter, hAinter, hBinter, div_le_iff₀ hD]
    have hD_sqrt : Real.sqrt ((φ.leafSize : ℝ) * (rpProb p (Aset φ Δ) / rpProb p Δ) *
        (rpProb p (Bset φ Δ) / rpProb p Δ)) * rpProb p Δ =
        Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
      have hrw : (φ.leafSize : ℝ) * (rpProb p (Aset φ Δ) / rpProb p Δ) *
          (rpProb p (Bset φ Δ) / rpProb p Δ) =
          ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) / (rpProb p Δ) ^ 2 := by
        ring
      rw [hrw, Real.sqrt_div (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (rpProb_nonneg hp0 hp1.le _)) (rpProb_nonneg hp0 hp1.le _)),
        Real.sqrt_sq hD.le, div_mul_cancel₀ _ hΔ0]
    calc
      rpProb p (Cset φ Δ)
          ≤ qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) :=
            by simpa only [mul_assoc] using hprob
      _ = qParam p * (Real.sqrt ((φ.leafSize : ℝ) * (rpProb p (Aset φ Δ) / rpProb p Δ) *
            (rpProb p (Bset φ Δ) / rpProb p Δ)) * rpProb p Δ) := by
            rw [hD_sqrt]
      _ = qParam p * Real.sqrt ((φ.leafSize : ℝ) * (rpProb p (Aset φ Δ) / rpProb p Δ) *
            (rpProb p (Bset φ Δ) / rpProb p Δ)) * rpProb p Δ := by
            ring

theorem rpCondProb_leafSize_eq_one_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} (hφ : φ.NoConst)
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpCondProb p (Cset φ Δ) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
  have h1 := rpCondProb_leafSize_eq_one_le hp0 hp1 hφ hΔ
  have hsum : rpCondProb p (Aset φ Δ) Δ + rpCondProb p (Bset φ Δ) Δ ≤ 1 :=
    rpCondProb_disjoint_add_le_one hp0 hp1.le (Aset_disjoint_Bset φ Δ) Δ
  have ha0 : 0 ≤ rpCondProb p (Aset φ Δ) Δ := rpCondProb_nonneg hp0 hp1.le _ _
  have hb0 : 0 ≤ rpCondProb p (Bset φ Δ) Δ := rpCondProb_nonneg hp0 hp1.le _ _
  have hab : rpCondProb p (Aset φ Δ) Δ * rpCondProb p (Bset φ Δ) Δ ≤ 1 / 4 := by
    nlinarith [ha0, hb0, sq_nonneg (rpCondProb p (Aset φ Δ) Δ - rpCondProb p (Bset φ Δ) Δ),
      sq_nonneg (1 - (rpCondProb p (Aset φ Δ) Δ + rpCondProb p (Bset φ Δ) Δ))]
  have hsq : (φ.leafSize : ℝ) * rpCondProb p (Aset φ Δ) Δ * rpCondProb p (Bset φ Δ) Δ ≤
      (φ.leafSize : ℝ) / 4 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) φ.leafSize]
  calc
    rpCondProb p (Cset φ Δ) Δ
        ≤ qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpCondProb p (Aset φ Δ) Δ *
            rpCondProb p (Bset φ Δ) Δ) := h1
    _ ≤ qParam p * Real.sqrt ((φ.leafSize : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (qParam_nonneg hp0 hp1)
    _ = qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        ring

end ExtendedKW

end Cslib.Circuits.Formula.Hastad
