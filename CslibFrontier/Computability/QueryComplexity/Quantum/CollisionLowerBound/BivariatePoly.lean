/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.IndPoly
public import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.OrbitAvg
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree

/-!
# Bivariate Polynomiality of Orbit Averages on Canonical Two-Block Functions

Constructs the bivariate polynomial `twoBlockMonoPoly` encoding the permutation-orbit average of
indicator products evaluated at canonical two-block functions `twoBlockFun n m r₁ r₂ hmn`, and
proves `exists_bivariate_poly_isIndPoly`: for every `d`-degree indicator-polynomial map `P`,
`orbitAvg (twoBlockFun n m r₁ r₂ hmn) P` is represented by a bivariate polynomial in `(m, r₁)` of
total degree at most `d`.

## Main results

* `Cslib.Quantum.exists_bivariate_poly_isIndPoly`: bivariate polynomial representation of
  `orbitAvg (twoBlockFun n m r₁ r₂ hmn) P` of total degree at most `d` for `IsIndPolyMap d P`.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators

private theorem descFactorial_mul_prod_eq {ι : Type*} (B : Finset ι) (c : ι → ℕ)
    (hc : ∀ i ∈ B, 1 ≤ c i) (m r : ℕ) (hr : 0 < r) (hd : r ∣ m) :
    ((m / r).descFactorial B.card : ℝ) * ∏ i ∈ B, (r.descFactorial (c i) : ℝ) =
      (∏ j ∈ range B.card, ((m : ℝ) - (j : ℝ) * (r : ℝ))) *
        ∏ i ∈ B, ∏ t ∈ Ico 1 (c i), ((r : ℝ) - (t : ℝ)) := by
  have hmr : ((m / r : ℕ) : ℝ) * (r : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hfactor : ∀ i ∈ B, (r.descFactorial (c i) : ℝ) =
      (r : ℝ) * ∏ t ∈ Ico 1 (c i), ((r : ℝ) - (t : ℝ)) := by
    intro i hi
    have hci : 1 ≤ c i := hc i hi
    have hnat : r.descFactorial (c i) = r * ∏ t ∈ Ico 1 (c i), (r - t) := by
      rw [Nat.descFactorial_eq_prod_range]
      have hsplit : range (c i) = insert 0 (Ico 1 (c i)) := by
        ext t
        simp only [mem_range, mem_insert, mem_Ico]
        omega
      rw [hsplit, prod_insert (by simp), Nat.sub_zero]
    rw [hnat, Nat.cast_mul, Nat.cast_prod]
    by_cases hle : c i ≤ r
    · congr 1
      refine prod_congr rfl fun t ht => Nat.cast_sub (le_trans (mem_Ico.1 ht).2.le hle)
    · have hmem : r ∈ Ico 1 (c i) := mem_Ico.2 ⟨hr, by omega⟩
      rw [Finset.prod_eq_zero hmem (by simp), Finset.prod_eq_zero hmem (by simp)]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc]
  congr 1
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hpow : (r : ℝ) ^ B.card = ∏ _j ∈ range B.card, (r : ℝ) := by
    rw [Finset.prod_const, card_range]
  rw [hpow, ← Finset.prod_mul_distrib]
  by_cases hle : B.card ≤ m / r
  · refine prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (le_trans (mem_range.1 hj).le hle), sub_mul, hmr]
  · have hmem : m / r ∈ range B.card := mem_range.2 (by omega)
    rw [Finset.prod_eq_zero hmem (by simp), Finset.prod_eq_zero hmem (by rw [hmr, sub_self])]

private noncomputable def twoBlockMonoPoly (n k b r₂ : ℕ) (c : Fin b → ℕ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ))) *
    ∑ B₁ : Finset (Fin b),
      ((∏ j ∈ range B₁.card,
          (MvPolynomial.X 0 - MvPolynomial.C (j : ℝ) * MvPolynomial.X 1)) *
        (∏ i ∈ B₁, ∏ t ∈ Ico 1 (c i), (MvPolynomial.X 1 - MvPolynomial.C (t : ℝ)))) *
      ((∏ j ∈ range B₁ᶜ.card,
          (MvPolynomial.C (n : ℝ) - MvPolynomial.X 0 -
            MvPolynomial.C ((j * r₂ : ℕ) : ℝ))) *
        MvPolynomial.C (∏ i ∈ B₁ᶜ, ∏ t ∈ Ico 1 (c i), ((r₂ : ℝ) - (t : ℝ))))

private theorem totalDegree_twoBlockMonoPoly_le {n k b r₂ : ℕ} {c : Fin b → ℕ}
    (hc : ∀ i, 1 ≤ c i) (hsum : ∑ i : Fin b, c i = k) :
    (twoBlockMonoPoly n k b r₂ c).totalDegree ≤ k := by
  total_degree [twoBlockMonoPoly]
  rename_i B₁ _
  simp only [card_range, Nat.card_Ico]
  have hsumB₁ : B₁.card + ∑ i ∈ B₁, (c i - 1) = ∑ i ∈ B₁, c i := by
    rw [show B₁.card = ∑ _i ∈ B₁, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.add_sub_cancel' (hc i)
  have hsumB₂ : B₁ᶜ.card ≤ ∑ i ∈ B₁ᶜ, c i := by
    rw [show B₁ᶜ.card = ∑ _i ∈ B₁ᶜ, 1 by simp]
    exact Finset.sum_le_sum fun i _ => hc i
  have htot : ∑ i ∈ B₁, c i + ∑ i ∈ B₁ᶜ, c i = k := by
    rw [Finset.sum_add_sum_compl, hsum]
  omega

private def joinBlockEmbed {n b a₁ a₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n) (B₁ : Finset (Fin b))
    (e₁ : {i : Fin b // i ∈ B₁} ↪ Fin a₁) (e₂ : {i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂) :
    Fin b ↪ Fin n where
  toFun i :=
    if hi : i ∈ B₁ then
      ⟨(e₁ ⟨i, hi⟩ : ℕ),
        lt_of_lt_of_le (e₁ ⟨i, hi⟩).isLt (le_trans (Nat.le_add_right a₁ a₂) ha₁₂)⟩
    else
      ⟨a₁ + (e₂ ⟨i, mem_compl.2 hi⟩ : ℕ),
        lt_of_lt_of_le (Nat.add_lt_add_left (e₂ ⟨i, mem_compl.2 hi⟩).isLt a₁) ha₁₂⟩
  inj' i₁ i₂ h := by
    by_cases h1 : i₁ ∈ B₁ <;> by_cases h2 : i₂ ∈ B₁
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at h
      exact Subtype.ext_iff.1 (e₁.injective (Fin.ext h))
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at h
      have := (e₁ ⟨i₁, h1⟩).isLt
      omega
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at h
      have := (e₁ ⟨i₂, h2⟩).isLt
      omega
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at h
      have heq : (e₂ ⟨i₁, mem_compl.2 h1⟩ : ℕ) = (e₂ ⟨i₂, mem_compl.2 h2⟩ : ℕ) := by omega
      exact Subtype.ext_iff.1 (e₂.injective (Fin.ext heq))

private theorem joinBlockEmbed_val_of_mem {n b a₁ a₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n)
    (B₁ : Finset (Fin b)) (e₁ : {i : Fin b // i ∈ B₁} ↪ Fin a₁)
    (e₂ : {i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂) {i : Fin b} (hi : i ∈ B₁) :
    (joinBlockEmbed ha₁₂ B₁ e₁ e₂ i : ℕ) = (e₁ ⟨i, hi⟩ : ℕ) := by
  change ((if h : i ∈ B₁ then
      ⟨(e₁ ⟨i, h⟩ : ℕ), lt_of_lt_of_le (e₁ ⟨i, h⟩).isLt (le_trans (Nat.le_add_right a₁ a₂) ha₁₂)⟩
    else ⟨a₁ + (e₂ ⟨i, mem_compl.2 h⟩ : ℕ),
      lt_of_lt_of_le (Nat.add_lt_add_left (e₂ ⟨i, mem_compl.2 h⟩).isLt a₁) ha₁₂⟩ : Fin n) : ℕ) = _
  simp [hi]

private theorem joinBlockEmbed_val_of_not_mem {n b a₁ a₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n)
    (B₁ : Finset (Fin b)) (e₁ : {i : Fin b // i ∈ B₁} ↪ Fin a₁)
    (e₂ : {i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂) {i : Fin b} (hi : i ∉ B₁) :
    (joinBlockEmbed ha₁₂ B₁ e₁ e₂ i : ℕ) = a₁ + (e₂ ⟨i, mem_compl.2 hi⟩ : ℕ) := by
  change ((if h : i ∈ B₁ then
      ⟨(e₁ ⟨i, h⟩ : ℕ), lt_of_lt_of_le (e₁ ⟨i, h⟩).isLt (le_trans (Nat.le_add_right a₁ a₂) ha₁₂)⟩
    else ⟨a₁ + (e₂ ⟨i, mem_compl.2 h⟩ : ℕ),
      lt_of_lt_of_le (Nat.add_lt_add_left (e₂ ⟨i, mem_compl.2 h⟩).isLt a₁) ha₁₂⟩ : Fin n) : ℕ) = _
  simp [hi]

private theorem splitBlock_lt_of_mem {n b a₁ : ℕ} {B₁ : Finset (Fin b)} {g : Fin b ↪ Fin n}
    (hpart : (Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁) = B₁)
    {i : Fin b} (hi : i ∈ B₁) : (g i : ℕ) < a₁ := by
  rw [← hpart] at hi
  exact (mem_filter.1 hi).2

private theorem splitBlock_ge_of_not_lt {n b a₁ : ℕ} {B₁ : Finset (Fin b)} {g : Fin b ↪ Fin n}
    (hpart : (Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁) = B₁)
    {i : Fin b} (hi : i ∉ B₁) : a₁ ≤ (g i : ℕ) := by
  refine Nat.le_of_not_lt fun hlt => hi ?_
  rw [← hpart]
  exact mem_filter.2 ⟨mem_univ _, hlt⟩

private def splitBlockEmbedFst {n b a₁ : ℕ} {B₁ : Finset (Fin b)} {g : Fin b ↪ Fin n}
    (hpart : (Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁) = B₁) :
    {i : Fin b // i ∈ B₁} ↪ Fin a₁ where
  toFun p := ⟨(g p.val : ℕ), splitBlock_lt_of_mem hpart p.property⟩
  inj' p₁ p₂ h := by
    have hval : (g p₁.val : ℕ) = (g p₂.val : ℕ) := by simpa using congrArg Fin.val h
    exact Subtype.ext (g.injective (Fin.ext hval))

private def splitBlockEmbedSnd {n b a₁ a₂ : ℕ} {B₁ : Finset (Fin b)} {g : Fin b ↪ Fin n}
    (hgood : ∀ i : Fin b, (g i : ℕ) < a₁ + a₂)
    (hpart : (Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁) = B₁) :
    {i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂ where
  toFun p :=
    ⟨(g p.val : ℕ) - a₁,
      Nat.sub_lt_left_of_lt_add
        (splitBlock_ge_of_not_lt hpart (mem_compl.1 p.property)) (hgood p.val)⟩
  inj' p₁ p₂ h := by
    have heq : (g p₁.val : ℕ) - a₁ = (g p₂.val : ℕ) - a₁ := congrArg Fin.val h
    have hge₁ := splitBlock_ge_of_not_lt hpart (mem_compl.1 p₁.property)
    have hge₂ := splitBlock_ge_of_not_lt hpart (mem_compl.1 p₂.property)
    have hval : (g p₁.val : ℕ) = (g p₂.val : ℕ) := by omega
    exact Subtype.ext (g.injective (Fin.ext hval))

private theorem joinBlockEmbed_mem_filter {n b a₁ a₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n)
    (B₁ : Finset (Fin b)) (e₁ : {i : Fin b // i ∈ B₁} ↪ Fin a₁)
    (e₂ : {i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂) :
    joinBlockEmbed ha₁₂ B₁ e₁ e₂ ∈
      (Finset.univ.filter fun g : Fin b ↪ Fin n => ∀ i : Fin b, (g i : ℕ) < a₁ + a₂).filter
        (fun g => (Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁) = B₁) := by
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, ?_⟩
  · by_cases hi : i ∈ B₁
    · rw [joinBlockEmbed_val_of_mem ha₁₂ B₁ e₁ e₂ hi]
      exact lt_of_lt_of_le (e₁ ⟨i, hi⟩).isLt (Nat.le_add_right _ _)
    · rw [joinBlockEmbed_val_of_not_mem ha₁₂ B₁ e₁ e₂ hi]
      exact Nat.add_lt_add_left (e₂ ⟨i, mem_compl.2 hi⟩).isLt a₁
  · ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ B₁
    · rw [joinBlockEmbed_val_of_mem ha₁₂ B₁ e₁ e₂ hi]
      exact iff_of_true (e₁ ⟨i, hi⟩).isLt hi
    · rw [joinBlockEmbed_val_of_not_mem ha₁₂ B₁ e₁ e₂ hi]
      exact iff_of_false (Nat.not_lt.2 (Nat.le_add_right a₁ _)) hi

private theorem joinBlockEmbed_splitBlockEmbed {n b a₁ a₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n)
    (B₁ : Finset (Fin b)) (g : Fin b ↪ Fin n)
    (hgood : ∀ i : Fin b, (g i : ℕ) < a₁ + a₂)
    (hpart : (Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁) = B₁) :
    joinBlockEmbed ha₁₂ B₁ (splitBlockEmbedFst hpart) (splitBlockEmbedSnd hgood hpart) = g := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  by_cases hi : i ∈ B₁
  · exact joinBlockEmbed_val_of_mem ha₁₂ B₁ _ _ hi
  · rw [joinBlockEmbed_val_of_not_mem ha₁₂ B₁ _ _ hi]
    have hge := splitBlock_ge_of_not_lt hpart hi
    change a₁ + ((g i : ℕ) - a₁) = (g i : ℕ)
    omega

private theorem splitBlockEmbed_joinBlockEmbed {n b a₁ a₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n)
    (B₁ : Finset (Fin b)) (e₁ : {i : Fin b // i ∈ B₁} ↪ Fin a₁)
    (e₂ : {i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂)
    (hgood : ∀ i : Fin b, (joinBlockEmbed ha₁₂ B₁ e₁ e₂ i : ℕ) < a₁ + a₂)
    (hpart : (Finset.univ.filter fun i : Fin b =>
      (joinBlockEmbed ha₁₂ B₁ e₁ e₂ i : ℕ) < a₁) = B₁) :
    (splitBlockEmbedFst hpart, splitBlockEmbedSnd hgood hpart) = (e₁, e₂) := by
  apply Prod.ext
  · exact Function.Embedding.ext fun ⟨i, hi⟩ =>
      Fin.ext (joinBlockEmbed_val_of_mem ha₁₂ B₁ e₁ e₂ hi)
  · apply Function.Embedding.ext
    intro ⟨i, hi⟩
    apply Fin.ext
    change (joinBlockEmbed ha₁₂ B₁ e₁ e₂ i : ℕ) - a₁ = (e₂ ⟨i, hi⟩ : ℕ)
    rw [joinBlockEmbed_val_of_not_mem ha₁₂ B₁ e₁ e₂ (mem_compl.1 hi), Nat.add_sub_cancel_left]

private def splitBlockEmbedEquiv {n b a₁ a₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n) (B₁ : Finset (Fin b)) :
    {g : Fin b ↪ Fin n //
      g ∈ (Finset.univ.filter fun g : Fin b ↪ Fin n => ∀ i : Fin b, (g i : ℕ) < a₁ + a₂).filter
        (fun g => (Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁) = B₁)} ≃
      ({i : Fin b // i ∈ B₁} ↪ Fin a₁) × ({i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂) where
  toFun x :=
    (splitBlockEmbedFst (mem_filter.1 x.property).2,
      splitBlockEmbedSnd (mem_filter.1 (mem_filter.1 x.property).1).2
        (mem_filter.1 x.property).2)
  invFun p := ⟨joinBlockEmbed ha₁₂ B₁ p.1 p.2, joinBlockEmbed_mem_filter ha₁₂ B₁ p.1 p.2⟩
  left_inv := fun ⟨g, hg⟩ => Subtype.ext (joinBlockEmbed_splitBlockEmbed ha₁₂ B₁ g
    (mem_filter.1 (mem_filter.1 hg).1).2 (mem_filter.1 hg).2)
  right_inv := fun ⟨e₁, e₂⟩ => splitBlockEmbed_joinBlockEmbed ha₁₂ B₁ e₁ e₂ _ _

private theorem sum_embed_twoBlock_eq {n b a₁ a₂ r₁ r₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n)
    (c : Fin b → ℕ) :
    (∑ g : Fin b ↪ Fin n, ∏ i : Fin b,
        (if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
         else if (g i : ℕ) < a₁ + a₂ then (r₂.descFactorial (c i) : ℝ) else 0)) =
      ∑ B₁ : Finset (Fin b),
        (((a₁.descFactorial B₁.card : ℝ) * ∏ i ∈ B₁, (r₁.descFactorial (c i) : ℝ)) *
          ((a₂.descFactorial B₁ᶜ.card : ℝ) * ∏ i ∈ B₁ᶜ, (r₂.descFactorial (c i) : ℝ))) := by
  classical
  let goodG : Finset (Fin b ↪ Fin n) :=
    Finset.univ.filter fun g : Fin b ↪ Fin n => ∀ i : Fin b, (g i : ℕ) < a₁ + a₂
  have hdrop : (∑ g : Fin b ↪ Fin n, ∏ i : Fin b,
        (if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
         else if (g i : ℕ) < a₁ + a₂ then (r₂.descFactorial (c i) : ℝ) else 0)) =
      ∑ g ∈ goodG, ∏ i : Fin b,
        (if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
         else (r₂.descFactorial (c i) : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ goodG)]
    · refine sum_congr rfl fun g hg => prod_congr rfl fun i _ => ?_
      have hlt : (g i : ℕ) < a₁ + a₂ := (mem_filter.1 hg).2 i
      by_cases h1 : (g i : ℕ) < a₁
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left hlt]
    · intro g _ hnot
      obtain ⟨i, hi⟩ : ∃ i : Fin b, ¬ ((g i : ℕ) < a₁ + a₂) := by simpa [goodG] using hnot
      refine Finset.prod_eq_zero (mem_univ i) ?_
      have h1 : ¬ ((g i : ℕ) < a₁) := fun h => hi (lt_of_lt_of_le h (Nat.le_add_right _ _))
      rw [ite_eq_right h1, ite_eq_right hi]
  rw [hdrop]
  let part (g : Fin b ↪ Fin n) : Finset (Fin b) :=
    Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset (Fin b))))
    (g := part) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun B₁ _ => ?_
  have hconst : ∀ g ∈ goodG.filter (fun g => part g = B₁),
      (∏ i : Fin b, if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
        else (r₂.descFactorial (c i) : ℝ)) =
      (∏ i ∈ B₁, (r₁.descFactorial (c i) : ℝ)) * (∏ i ∈ B₁ᶜ, (r₂.descFactorial (c i) : ℝ)) := by
    intro g hg
    have hB : part g = B₁ := (mem_filter.1 hg).2
    rw [← Finset.prod_mul_prod_compl B₁]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      rw [← hB] at hi
      simp [(mem_filter.1 hi).2]
    · refine prod_congr rfl fun i hi => ?_
      rw [mem_compl, ← hB, mem_filter] at hi
      have hnot : ¬ ((g i : ℕ) < a₁) := fun h => hi ⟨mem_univ _, h⟩
      simp [hnot]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (goodG.filter (fun g => part g = B₁)).card =
      a₁.descFactorial B₁.card * a₂.descFactorial B₁ᶜ.card := by
    rw [← Fintype.card_coe, Fintype.card_congr (splitBlockEmbedEquiv ha₁₂ B₁), Fintype.card_prod,
      Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe]
  rw [hcnt, Nat.cast_mul]
  ring

private theorem eval_twoBlockMonoPoly {n k b m r₁ r₂ : ℕ} (hk : k ≤ n) (hb : b ≤ n)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hmn : m ≤ n) (hd₁ : r₁ ∣ m) (hd₂ : r₂ ∣ (n - m))
    (x : Fin k ↪ Fin n) (v : Fin b ↪ Fin n) (idx : Fin k → Fin b)
    (hsurj : Function.Surjective idx) :
    MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)]
      (twoBlockMonoPoly n k b r₂ (fun i => (Finset.univ.filter fun j => idx j = i).card)) =
    orbitAvg (twoBlockFun n m r₁ r₂ hmn)
      (fun f => ∏ j : Fin k, if f (x j) = v (idx j) then (1 : ℝ) else 0) := by
  classical
  set c : Fin b → ℕ := fun i => (Finset.univ.filter fun j : Fin k => idx j = i).card
  have hc : ∀ i : Fin b, 1 ≤ c i := fun i => by
    obtain ⟨j, rfl⟩ := hsurj i
    exact Finset.card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  set a₁ := m / r₁
  set a₂ := (n - m) / r₂
  have ha₁₂ : a₁ + a₂ ≤ n := by
    have h1 : a₁ ≤ m := Nat.div_le_self m r₁
    have h2 : a₂ ≤ n - m := Nat.div_le_self (n - m) r₂
    omega
  rw [orbitAvg_indicator_embedding hk hb x v idx (twoBlockFun n m r₁ r₂ hmn)]
  have heval_poly : MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] (twoBlockMonoPoly n k b r₂ c) =
      (1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ))) *
        ∑ B₁ : Finset (Fin b),
          (((a₁.descFactorial B₁.card : ℝ) * ∏ i ∈ B₁, (r₁.descFactorial (c i) : ℝ)) *
            ((a₂.descFactorial B₁ᶜ.card : ℝ) * ∏ i ∈ B₁ᶜ, (r₂.descFactorial (c i) : ℝ))) := by
    unfold twoBlockMonoPoly
    simp only [map_mul, MvPolynomial.eval_C, map_sum, map_prod, map_sub, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    refine sum_congr rfl fun B₁ _ => ?_
    rw [descFactorial_mul_prod_eq B₁ c (fun i _ => hc i) m r₁ hr₁ hd₁,
      descFactorial_mul_prod_eq B₁ᶜ c (fun i _ => hc i) (n - m) r₂ hr₂ hd₂]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub hmn, Nat.cast_mul]
  rw [heval_poly, ← sum_embed_twoBlock_eq ha₁₂ c]
  congr 1
  refine sum_congr rfl fun g _ => prod_congr rfl fun i _ => ?_
  rw [card_fiber_twoBlockFun hr₁ hr₂ hmn hd₁ hd₂]
  split_ifs
  · rfl
  · rfl
  · have hci := hc i
    have hzero : (0 : ℕ).descFactorial (c i) = 0 := by
      cases h : c i with
      | zero => omega
      | succ _ => simp [Nat.descFactorial_succ]
    change (0 : ℝ) = ((0 : ℕ).descFactorial (c i) : ℝ)
    simp [hzero]

private theorem exists_bivariate_poly_compat {n d r₂ : ℕ} (hdn : d ≤ n) (hr₂ : 0 < r₂)
    (xs ys : Fin d → Fin n) (hcompat : ∀ j₁ j₂ : Fin d, xs j₁ = xs j₂ → ys j₁ = ys j₂) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ d ∧
      ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → r₂ ∣ (n - m) →
        MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] q =
          orbitAvg (twoBlockFun n m r₁ r₂ hmn)
            (fun f => ∏ j : Fin d, if f (xs j) = ys j then (1 : ℝ) else 0) := by
  classical
  let imX : Finset (Fin n) := Finset.univ.image xs
  let k : ℕ := imX.card
  have hk_le : k ≤ d := Finset.card_image_le.trans (by simp)
  have hkn : k ≤ n := hk_le.trans hdn
  let eX : Fin k ≃ {z : Fin n // z ∈ imX} := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let x : Fin k ↪ Fin n := ⟨fun j => (eX j).val, fun _ _ h => eX.injective (Subtype.ext h)⟩
  have hexJ : ∀ j : Fin k, ∃ j₀ : Fin d, xs j₀ = x j := fun j => by
    obtain ⟨j₀, -, hj₀⟩ := mem_image.1 (eX j).property
    exact ⟨j₀, hj₀⟩
  choose preX hpreX using hexJ
  let y' : Fin k → Fin n := fun j => ys (preX j)
  let imY : Finset (Fin n) := Finset.univ.image y'
  let b : ℕ := imY.card
  have hbn : b ≤ n := (Finset.card_image_le.trans (by simp)).trans hkn
  let eY : Fin b ≃ {z : Fin n // z ∈ imY} := (Fintype.equivFinOfCardEq (by simp [b])).symm
  let v : Fin b ↪ Fin n := ⟨fun i => (eY i).val, fun _ _ h => eY.injective (Subtype.ext h)⟩
  let idx : Fin k → Fin b := fun j => eY.symm ⟨y' j, mem_image_of_mem y' (mem_univ j)⟩
  have hidx_eq : ∀ j : Fin k, v (idx j) = y' j := fun j => by
    change (eY (eY.symm ⟨y' j, mem_image_of_mem y' (mem_univ j)⟩)).val = y' j
    rw [Equiv.apply_symm_apply]
  have hsurj : Function.Surjective idx := fun i => by
    obtain ⟨j, -, hj⟩ := mem_image.1 (eY i).property
    refine ⟨j, eY.injective (Subtype.ext ?_)⟩
    simp [idx, hj]
  have hind_eq : ∀ f : Fin n → Fin n,
      (∏ j : Fin d, if f (xs j) = ys j then (1 : ℝ) else 0) =
      (∏ j : Fin k, if f (x j) = v (idx j) then (1 : ℝ) else 0) := by
    intro f
    have hiff : (∀ j : Fin d, f (xs j) = ys j) ↔ (∀ j : Fin k, f (x j) = v (idx j)) := by
      refine ⟨fun h j => ?_, fun h j₀ => ?_⟩
      · rw [hidx_eq j, ← hpreX j]
        exact h (preX j)
      · let j : Fin k := eX.symm ⟨xs j₀, mem_image_of_mem xs (mem_univ j₀)⟩
        have hxj : x j = xs j₀ := congrArg Subtype.val (eX.apply_symm_apply _)
        have hj := h j
        rw [hxj, hidx_eq j] at hj
        exact hj.trans (hcompat (preX j) j₀ ((hpreX j).trans hxj))
    by_cases h : ∀ j : Fin d, f (xs j) = ys j
    · rw [Finset.prod_eq_one fun j _ => by simp [h j],
        Finset.prod_eq_one fun j _ => by simp [hiff.1 h j]]
    · have h' : ¬ ∀ j : Fin k, f (x j) = v (idx j) := fun h1 => h (hiff.2 h1)
      push Not at h h'
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨j₂, hj₂⟩ := h'
      rw [Finset.prod_eq_zero (mem_univ j₁) (by simp [hj₁]),
        Finset.prod_eq_zero (mem_univ j₂) (by simp [hj₂])]
  let c : Fin b → ℕ := fun i => (Finset.univ.filter fun j : Fin k => idx j = i).card
  have hc : ∀ i, 1 ≤ c i := fun i =>
    let ⟨j, hj⟩ := hsurj i
    Finset.card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  have hsumc : ∑ i : Fin b, c i = k := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin b))) (f := idx) (fun _ _ => mem_univ _)
    simpa [c] using h1.symm
  refine ⟨twoBlockMonoPoly n k b r₂ c,
    (totalDegree_twoBlockMonoPoly_le hc hsumc).trans hk_le,
    fun m r₁ hr₁ hmn hd₁ hd₂ => ?_⟩
  rw [eval_twoBlockMonoPoly hkn hbn hr₁ hr₂ hmn hd₁ hd₂ x v idx hsurj]
  exact congrArg (orbitAvg _) (funext fun f => (hind_eq f).symm)

private theorem exists_bivariate_poly_monomial {n d r₂ : ℕ} (hdn : d ≤ n) (hr₂ : 0 < r₂)
    (u : (Fin d → Fin n) × (Fin d → Fin n)) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ d ∧
      ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → r₂ ∣ (n - m) →
        MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] q =
          orbitAvg (twoBlockFun n m r₁ r₂ hmn)
            (fun f => ∏ j : Fin d, if f (u.1 j) = u.2 j then (1 : ℝ) else 0) := by
  rcases u with ⟨xs, ys⟩
  by_cases hcompat : ∀ j₁ j₂ : Fin d, xs j₁ = xs j₂ → ys j₁ = ys j₂
  · exact exists_bivariate_poly_compat hdn hr₂ xs ys hcompat
  · push Not at hcompat
    obtain ⟨j₁, j₂, hx, hy⟩ := hcompat
    refine ⟨0, by simp, fun m r₁ _ hmn _ _ => ?_⟩
    have hzero : ∀ f : Fin n → Fin n,
        (∏ j : Fin d, if f (xs j) = ys j then (1 : ℝ) else 0) = 0 := by
      intro f
      by_cases h1 : f (xs j₁) = ys j₁
      · have h2 : f (xs j₂) ≠ ys j₂ := by
          rw [← hx, h1]
          exact hy
        exact Finset.prod_eq_zero (mem_univ j₂) (by simp [h2])
      · exact Finset.prod_eq_zero (mem_univ j₁) (by simp [h1])
    simp only [map_zero, orbitAvg, hzero, Finset.sum_const_zero, mul_zero]

/-- For every `d`-degree indicator-polynomial functional `P : (Fin n → Fin n) → ℝ` with `d ≤ n`
and fixed second-block fiber size `r₂ > 0`, there is a bivariate polynomial `Q` of total degree
at most `d` matching `orbitAvg (twoBlockFun n m r₁ r₂ hmn) P` at `(m, r₁)` whenever `r₁ ∣ m` and
`r₂ ∣ (n - m)`. -/
theorem exists_bivariate_poly_isIndPoly {n d r₂ : ℕ}
    {P : (Fin n → Fin n) → ℝ} (hP_poly : IsIndPolyMap d P) (hdn : d ≤ n) (hr₂ : 0 < r₂) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ d ∧
      ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → r₂ ∣ (n - m) →
        MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] Q =
          orbitAvg (twoBlockFun n m r₁ r₂ hmn) P := by
  classical
  obtain ⟨coeff, hP⟩ := hP_poly
  choose q hq_deg hq_eval using fun u => exists_bivariate_poly_monomial hdn hr₂ u
  refine ⟨∑ u, MvPolynomial.C (coeff u) * q u, ?_, fun m r₁ hr₁ hmn hd₁ hd₂ => ?_⟩
  · total_degree
  · simp only [map_sum, map_mul, MvPolynomial.eval_C]
    have hq_ev : ∀ u, MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] (q u) =
        orbitAvg (twoBlockFun n m r₁ r₂ hmn)
          (fun f => ∏ j : Fin d, if f (u.1 j) = u.2 j then (1 : ℝ) else 0) :=
      fun u => hq_eval u m r₁ hr₁ hmn hd₁ hd₂
    sum_ring [hq_ev, orbitAvg, hP]

end Cslib.Quantum
