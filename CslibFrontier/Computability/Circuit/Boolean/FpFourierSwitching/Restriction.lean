/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-ary partial assignments and restriction counting over `𝔽_p^n`

This module defines `p`-ary restrictions `FpRestrict p n = Fin n → Option (ZMod p)`, exact
counting of restrictions leaving `ℓ` coordinates free (`card_withFreeExt`, `card_withFree`),
two-stage double counting (`sum_card_filter_withFreeExt`, `card_filter_withFree_step`), and the
bridge to `Finset.piecewise` restrictions (`sum_card_filter_outside`), generalizing the Boolean
partial-assignment layer of [Hastad1986] and [LinialMansourNisan1993] to alphabet `ZMod p`.

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.FpRestrict`: partial assignment on `(ZMod p)^n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.freeCoords`: free coordinates `{i | ρ i = none}`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fill`: apply a restriction to a full input.
* `Cslib.Circuits.Boolean.FpFourierSwitching.outside`: fix coordinates outside `J` to `z`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.withFreeExt`: extensions of `ρ₀` with `ℓ` free vars.
* `Cslib.Circuits.Boolean.FpFourierSwitching.withFree`: restrictions with `ℓ` free variables.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.card_withFreeExt`: exact count
  `C(#(freeCoords ρ₀), ℓ) * p ^ (#(freeCoords ρ₀) - ℓ)`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.card_filter_withFree_step`: two-stage union bound
  for composing random restrictions over `𝔽_p`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.sum_card_filter_outside`: exact `p^ℓ`-to-`1` bridge
  between `(J, z)` restrictions and `withFree p n ℓ`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.choose_sub_mul_pow_le`: exact binomial ratio bound
  for the switching lemma.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset

variable {p n : ℕ}

/-- A `p`-ary partial assignment (restriction) on `n` coordinates over `ZMod p`. -/
abbrev FpRestrict (p n : ℕ) := Fin n → Option (ZMod p)

/-- The set of coordinates left free (`none`) by a restriction `ρ`. -/
@[expose] def freeCoords (ρ : FpRestrict p n) : Finset (Fin n) :=
  univ.filter fun i => ρ i = none

/-- Fill the free coordinates of `ρ` using `x : Fin n → ZMod p`. -/
@[expose] def fill (ρ : FpRestrict p n) (x : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => (ρ i).getD (x i)

/-- Fix every coordinate outside `J` to `z i`, leaving coordinates in `J` free. -/
@[expose] def outside (J : Finset (Fin n)) (z : Fin n → ZMod p) : FpRestrict p n :=
  fun i => if i ∈ J then none else some (z i)

/-- `θ` extends `ρ` if every coordinate fixed by `ρ` keeps the same value in `θ`. -/
@[expose] def Extends (θ ρ : FpRestrict p n) : Prop :=
  ∀ i a, ρ i = some a → θ i = some a

instance (θ ρ : FpRestrict p n) : Decidable (Extends θ ρ) := by
  unfold Extends
  infer_instance

/-- All extensions of `ρ₀` leaving exactly `ℓ` coordinates free. -/
@[expose] def withFreeExt [NeZero p] (ρ₀ : FpRestrict p n) (ℓ : ℕ) : Finset (FpRestrict p n) :=
  univ.filter fun ρ => Extends ρ ρ₀ ∧ #(freeCoords ρ) = ℓ

/-- All restrictions of `Fin n → ZMod p` leaving exactly `ℓ` coordinates free. -/
@[expose] def withFree (p n ℓ : ℕ) [NeZero p] : Finset (FpRestrict p n) :=
  univ.filter fun ρ : FpRestrict p n => #(freeCoords ρ) = ℓ

theorem fill_outside (J : Finset (Fin n)) (z x : Fin n → ZMod p) :
    fill (outside J z) x = J.piecewise x z := by
  ext i
  by_cases hi : i ∈ J <;> simp [fill, outside, hi]

theorem freeCoords_outside (J : Finset (Fin n)) (z : Fin n → ZMod p) :
    freeCoords (outside J z) = J := by
  ext i
  by_cases hi : i ∈ J <;> simp [freeCoords, outside, hi]

theorem Extends.refl (ρ : FpRestrict p n) : Extends ρ ρ := fun _ _ h => h

theorem Extends.trans {ρ₁ ρ₂ ρ₃ : FpRestrict p n} (h₁ : Extends ρ₁ ρ₂) (h₂ : Extends ρ₂ ρ₃) :
    Extends ρ₁ ρ₃ := fun i a h => h₁ i a (h₂ i a h)

theorem Extends.freeCoords_subset {θ ρ : FpRestrict p n} (h : Extends θ ρ) :
    freeCoords θ ⊆ freeCoords ρ := by
  intro i hi
  simp only [freeCoords, mem_filter, mem_univ, true_and] at hi ⊢
  cases hρ : ρ i with
  | none => rfl
  | some a =>
    have hθ := h i a hρ
    rw [hi] at hθ
    cases hθ

theorem Extends.fill_eq {θ ρ : FpRestrict p n} (h : Extends θ ρ) (x : Fin n → ZMod p) :
    fill ρ (fill θ x) = fill θ x := by
  ext i
  cases hρ : ρ i with
  | none => simp [fill, hρ]
  | some a => simp [fill, hρ, h i a hρ]

theorem Extends.eq_of_freeCoords_eq {θ ρ : FpRestrict p n} (h : Extends θ ρ)
    (hf : freeCoords θ = freeCoords ρ) : θ = ρ := by
  funext i
  cases hρ : ρ i with
  | none =>
    have hi : i ∈ freeCoords θ := hf ▸ mem_filter.2 ⟨mem_univ i, hρ⟩
    exact (mem_filter.1 hi).2
  | some a => exact h i a hρ

theorem mem_withFreeExt_iff [NeZero p] {ρ₀ ρ : FpRestrict p n} {ℓ : ℕ} :
    ρ ∈ withFreeExt ρ₀ ℓ ↔ Extends ρ ρ₀ ∧ #(freeCoords ρ) = ℓ := by
  simp [withFreeExt]

theorem withFree_eq_withFreeExt (p n ℓ : ℕ) [NeZero p] :
    withFree p n ℓ = withFreeExt (fun _ : Fin n => (none : Option (ZMod p))) ℓ := by
  ext ρ
  simp [withFree, withFreeExt, Extends]

private lemma card_extends_freeCoords_eq [NeZero p] (ρ₀ : FpRestrict p n) {J : Finset (Fin n)}
    (hJ : J ⊆ freeCoords ρ₀) :
    #(univ.filter fun ρ : FpRestrict p n => Extends ρ ρ₀ ∧ freeCoords ρ = J) =
      p ^ (#(freeCoords ρ₀) - #J) := by
  let optSet (i : Fin n) : Finset (Option (ZMod p)) :=
    if i ∈ J then {none}
    else if i ∈ freeCoords ρ₀ then (univ : Finset (ZMod p)).image some
    else {ρ₀ i}
  have hcard : #(univ.filter fun ρ : FpRestrict p n => Extends ρ ρ₀ ∧ freeCoords ρ = J) =
      ∏ i : Fin n, #(optSet i) := by
    rw [← Fintype.card_piFinset]
    congr 1
    ext ρ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, optSet]
    refine ⟨fun ⟨hE, hfc⟩ i => ?_, fun h => ⟨fun i a ha => ?_, ?_⟩⟩
    · by_cases hiJ : i ∈ J
      · have hi : ρ i = none := by
          have hmem : i ∈ freeCoords ρ := hfc ▸ hiJ
          exact (mem_filter.1 hmem).2
        simp [hiJ, hi]
      · by_cases hi0 : i ∈ freeCoords ρ₀
        · have hne : ρ i ≠ none := fun h0 => hiJ (hfc ▸ mem_filter.2 ⟨mem_univ i, h0⟩)
          rcases Option.ne_none_iff_exists'.1 hne with ⟨a, ha⟩
          simp [hiJ, hi0, ha]
        · have hne : ρ₀ i ≠ none := fun h0 => hi0 (mem_filter.2 ⟨mem_univ i, h0⟩)
          rcases Option.ne_none_iff_exists'.1 hne with ⟨a, ha⟩
          simp [hiJ, hi0, ha, hE i a ha]
    · have hi0 : i ∉ freeCoords ρ₀ := by simp [freeCoords, ha]
      have hiJ : i ∉ J := fun h' => hi0 (hJ h')
      have hi := h i
      simp only [hiJ, ite_false, hi0, mem_singleton] at hi
      exact hi.trans ha
    · ext i
      have hi := h i
      simp only [freeCoords, mem_filter, mem_univ, true_and]
      by_cases hiJ : i ∈ J
      · simp only [hiJ, ite_true, mem_singleton, iff_true] at hi ⊢
        exact hi
      · by_cases hi0 : i ∈ freeCoords ρ₀
        · simp only [hiJ, ite_false, hi0, ite_true, mem_image, mem_univ, true_and,
            iff_false] at hi ⊢
          rcases hi with ⟨a, ha⟩
          rw [← ha]; simp
        · simp only [hiJ, ite_false, hi0, mem_singleton, iff_false] at hi ⊢
          rw [hi]
          intro h0
          exact hi0 (mem_filter.2 ⟨mem_univ i, h0⟩)
  rw [hcard]
  have hval (i : Fin n) : #(optSet i) = if i ∈ freeCoords ρ₀ \ J then p else 1 := by
    simp only [optSet, mem_sdiff]
    by_cases hiJ : i ∈ J
    · simp [hiJ]
    · by_cases hi0 : i ∈ freeCoords ρ₀
      · simp [hiJ, hi0, card_image_of_injective _ (Option.some_injective (ZMod p)), ZMod.card]
      · simp [hiJ, hi0]
  simp_rw [hval]
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter,
    card_sdiff_of_subset hJ]

/-- Exact count of extensions of `ρ₀` leaving `ℓ` coordinates free. -/
theorem card_withFreeExt [NeZero p] (ρ₀ : FpRestrict p n) (ℓ : ℕ) :
    #(withFreeExt ρ₀ ℓ) = (#(freeCoords ρ₀)).choose ℓ * p ^ (#(freeCoords ρ₀) - ℓ) := by
  have hpart : #(withFreeExt ρ₀ ℓ) =
      ∑ J ∈ (freeCoords ρ₀).powersetCard ℓ,
        #(univ.filter fun ρ : FpRestrict p n => Extends ρ ρ₀ ∧ freeCoords ρ = J) := by
    rw [← card_biUnion]
    · congr 1
      ext ρ
      simp only [withFreeExt, mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard]
      exact ⟨fun ⟨hE, hc⟩ => ⟨freeCoords ρ, ⟨hE.freeCoords_subset, hc⟩, hE, rfl⟩,
        fun ⟨J, ⟨_, hc⟩, hE, hJ⟩ => ⟨hE, hJ ▸ hc⟩⟩
    · intro J _ K _ hJK
      exact disjoint_left.2 fun ρ hJ hK =>
        hJK ((mem_filter.1 hJ).2.2.symm.trans (mem_filter.1 hK).2.2)
  rw [hpart, sum_congr rfl fun J hJ => by
    rw [card_extends_freeCoords_eq ρ₀ (mem_powersetCard.1 hJ).1, (mem_powersetCard.1 hJ).2],
    sum_const, card_powersetCard, smul_eq_mul]

/-- Exact count of restrictions in `withFree p n ℓ`. -/
theorem card_withFree (p n ℓ : ℕ) [NeZero p] :
    #(withFree p n ℓ) = n.choose ℓ * p ^ (n - ℓ) := by
  rw [withFree_eq_withFreeExt, card_withFreeExt]
  have hfc : freeCoords (fun _ : Fin n => (none : Option (ZMod p))) = univ := by
    ext i; simp [freeCoords]
  rw [hfc, card_univ, Fintype.card_fin]

private lemma card_withFree_extended_by [NeZero p] {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₂ ≤ ℓ₁)
    {ρ₂ : FpRestrict p n} (hc2 : #(freeCoords ρ₂) = ℓ₂) :
    #((withFree p n ℓ₁).filter fun ρ₁ => Extends ρ₂ ρ₁) = (n - ℓ₂).choose (ℓ₁ - ℓ₂) := by
  let unfix (S : Finset (Fin n)) : FpRestrict p n := fun i => if i ∈ S then none else ρ₂ i
  have hbij : #((withFree p n ℓ₁).filter fun ρ₁ => Extends ρ₂ ρ₁) =
      #((univ \ freeCoords ρ₂).powersetCard (ℓ₁ - ℓ₂)) := by
    refine card_bij (fun ρ₁ _ => freeCoords ρ₁ \ freeCoords ρ₂) ?_ ?_ ?_
    · intro ρ₁ hρ₁
      have h1 := mem_filter.1 hρ₁
      have hfc1 : #(freeCoords ρ₁) = ℓ₁ := (mem_filter.1 h1.1).2
      have hsub : freeCoords ρ₂ ⊆ freeCoords ρ₁ := h1.2.freeCoords_subset
      refine mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), ?_⟩
      rw [card_sdiff_of_subset hsub, hfc1, hc2]
    · intro ρ₁ h₁ ρ₁' h₁' heq
      have h1 := (mem_filter.1 h₁).2
      have h1' := (mem_filter.1 h₁').2
      have hfc : freeCoords ρ₁ = freeCoords ρ₁' := by
        rw [← sdiff_union_of_subset h1.freeCoords_subset,
          ← sdiff_union_of_subset h1'.freeCoords_subset, heq]
      funext i
      by_cases hi : i ∈ freeCoords ρ₁
      · have hi' : i ∈ freeCoords ρ₁' := hfc ▸ hi
        rw [(mem_filter.1 hi).2, (mem_filter.1 hi').2]
      · have hne : ρ₁ i ≠ none := fun h0 => hi (mem_filter.2 ⟨mem_univ i, h0⟩)
        have hne' : ρ₁' i ≠ none := fun h0 => hi (hfc ▸ mem_filter.2 ⟨mem_univ i, h0⟩)
        rcases Option.ne_none_iff_exists'.1 hne with ⟨a, ha⟩
        rcases Option.ne_none_iff_exists'.1 hne' with ⟨b, hb⟩
        have h2a := h1 i a ha
        have h2b := h1' i b hb
        rw [ha, hb, ← h2a, h2b]
    · intro S hS
      have hS' := mem_powersetCard.1 hS
      have hdisj : Disjoint S (freeCoords ρ₂) := disjoint_sdiff_self_left.mono_left hS'.1
      have hfc : freeCoords (unfix S) = S ∪ freeCoords ρ₂ := by
        ext i; by_cases hi : i ∈ S <;> simp [freeCoords, unfix, hi]
      refine ⟨unfix S, ?_, by rw [hfc, union_sdiff_cancel_right hdisj]⟩
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, fun i a ha => ?_⟩
      · rw [hfc, card_union_of_disjoint hdisj, hS'.2, hc2]; omega
      · by_cases hi : i ∈ S
        · simp [unfix, hi] at ha
        · simpa [unfix, hi] using ha
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin, hc2]

/-- Double counting of two-stage restrictions over `𝔽_p`: each `ρ₂ ∈ withFree p n ℓ₂` extends
exactly `(n - ℓ₂).choose (ℓ₁ - ℓ₂)` restrictions in `withFree p n ℓ₁`. -/
theorem sum_card_filter_withFreeExt [NeZero p] {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₂ ≤ ℓ₁)
    (P : FpRestrict p n → Prop) [DecidablePred P] :
    ∑ ρ₁ ∈ withFree p n ℓ₁, #((withFreeExt ρ₁ ℓ₂).filter P) =
      (n - ℓ₂).choose (ℓ₁ - ℓ₂) * #((withFree p n ℓ₂).filter P) := by
  have hL : ∑ ρ₁ ∈ withFree p n ℓ₁, #((withFreeExt ρ₁ ℓ₂).filter P) =
      ∑ ρ₁ ∈ withFree p n ℓ₁, ∑ ρ₂ ∈ (withFree p n ℓ₂).filter P,
        if Extends ρ₂ ρ₁ then 1 else 0 := by
    refine sum_congr rfl fun ρ₁ _ => ?_
    rw [← sum_filter, card_eq_sum_ones]
    refine sum_congr ?_ fun _ _ => rfl
    ext ρ₂
    simp only [mem_filter, withFreeExt, withFree, mem_univ, true_and]
    tauto
  rw [hL, sum_comm]
  have hR : ∑ ρ₂ ∈ (withFree p n ℓ₂).filter P,
        ∑ ρ₁ ∈ withFree p n ℓ₁, (if Extends ρ₂ ρ₁ then 1 else 0) =
      ∑ ρ₂ ∈ (withFree p n ℓ₂).filter P, (n - ℓ₂).choose (ℓ₁ - ℓ₂) := by
    refine sum_congr rfl fun ρ₂ hρ₂ => ?_
    rw [← sum_filter, ← card_eq_sum_ones]
    exact card_withFree_extended_by hℓ (mem_filter.1 (mem_filter.1 hρ₂).1).2
  rw [hR, sum_const, smul_eq_mul, mul_comm]

/-- **Two-stage union bound over `𝔽_p` restrictions**: if at most a `G₁ / M` fraction of
`withFree p n ℓ₁` lies in `B₁`, and every `ρ₁ ∉ B₁` has at most a `G₂ / M` fraction of extensions
in `withFreeExt ρ₁ ℓ₂` satisfying `P`, then at most a `(G₁ + G₂) / M` fraction of `withFree p n ℓ₂`
satisfies `P`. -/
theorem card_filter_withFree_step [NeZero p] {ℓ₁ ℓ₂ M G₁ G₂ : ℕ}
    (hℓ : ℓ₂ ≤ ℓ₁) (hℓ₁ : ℓ₁ ≤ n)
    (B₁ : Finset (FpRestrict p n)) (hB₁ : B₁ ⊆ withFree p n ℓ₁)
    (P : FpRestrict p n → Prop) [DecidablePred P]
    (h1 : M * #B₁ ≤ G₁ * #(withFree p n ℓ₁))
    (h2 : ∀ ρ₁ ∈ withFree p n ℓ₁, ρ₁ ∉ B₁ →
      M * #((withFreeExt ρ₁ ℓ₂).filter P) ≤ G₂ * #(withFreeExt ρ₁ ℓ₂)) :
    M * #((withFree p n ℓ₂).filter P) ≤ (G₁ + G₂) * #(withFree p n ℓ₂) := by
  have hpos : 0 < (n - ℓ₂).choose (ℓ₁ - ℓ₂) := Nat.choose_pos (by omega)
  let C := ℓ₁.choose ℓ₂ * p ^ (ℓ₁ - ℓ₂)
  have hC (ρ₁ : FpRestrict p n) (hρ₁ : ρ₁ ∈ withFree p n ℓ₁) : #(withFreeExt ρ₁ ℓ₂) = C := by
    rw [card_withFreeExt, (mem_filter.1 hρ₁).2]
  have htot : #(withFree p n ℓ₁) * C = (n - ℓ₂).choose (ℓ₁ - ℓ₂) * #(withFree p n ℓ₂) := by
    have h := sum_card_filter_withFreeExt (p := p) (n := n) hℓ (fun _ => True)
    simp only [filter_true] at h
    rw [← h, sum_congr rfl hC, sum_const, smul_eq_mul]
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hsum := sum_card_filter_withFreeExt (p := p) (n := n) hℓ P
  have hbound : (n - ℓ₂).choose (ℓ₁ - ℓ₂) * (M * #((withFree p n ℓ₂).filter P)) ≤
      (G₁ + G₂) * (#(withFree p n ℓ₁) * C) := by
    calc (n - ℓ₂).choose (ℓ₁ - ℓ₂) * (M * #((withFree p n ℓ₂).filter P))
        = M * ((n - ℓ₂).choose (ℓ₁ - ℓ₂) * #((withFree p n ℓ₂).filter P)) := by ring
      _ = ∑ ρ₁ ∈ withFree p n ℓ₁, M * #((withFreeExt ρ₁ ℓ₂).filter P) := by
            rw [← hsum, mul_sum]
      _ = (∑ ρ₁ ∈ B₁, M * #((withFreeExt ρ₁ ℓ₂).filter P)) +
          (∑ ρ₁ ∈ withFree p n ℓ₁ \ B₁, M * #((withFreeExt ρ₁ ℓ₂).filter P)) := by
            rw [add_comm, sum_sdiff hB₁]
      _ ≤ (∑ ρ₁ ∈ B₁, M * C) + (∑ ρ₁ ∈ withFree p n ℓ₁ \ B₁, G₂ * C) := by
            refine add_le_add ?_ ?_
            · refine sum_le_sum fun ρ₁ hρ₁ => ?_
              rw [← hC ρ₁ (hB₁ hρ₁)]
              exact Nat.mul_le_mul_left M (card_filter_le _ _)
            · refine sum_le_sum fun ρ₁ hρ₁ => ?_
              have hmem := mem_sdiff.1 hρ₁
              rw [← hC ρ₁ hmem.1]
              exact h2 ρ₁ hmem.1 hmem.2
      _ ≤ M * #B₁ * C + G₂ * #(withFree p n ℓ₁) * C := by
            rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]
            have hle : #(withFree p n ℓ₁ \ B₁) ≤ #(withFree p n ℓ₁) := card_le_card sdiff_subset
            have hR : #(withFree p n ℓ₁ \ B₁) * (G₂ * C) ≤ G₂ * #(withFree p n ℓ₁) * C := by
              calc #(withFree p n ℓ₁ \ B₁) * (G₂ * C)
                  ≤ #(withFree p n ℓ₁) * (G₂ * C) := Nat.mul_le_mul_right _ hle
                _ = G₂ * #(withFree p n ℓ₁) * C := by ring
            have hL : #B₁ * (M * C) = M * #B₁ * C := by ring
            omega
      _ ≤ G₁ * #(withFree p n ℓ₁) * C + G₂ * #(withFree p n ℓ₁) * C :=
            Nat.add_le_add_right (Nat.mul_le_mul_right C h1) _
      _ = (G₁ + G₂) * (#(withFree p n ℓ₁) * C) := by ring
  calc (n - ℓ₂).choose (ℓ₁ - ℓ₂) * (M * #((withFree p n ℓ₂).filter P))
      ≤ (G₁ + G₂) * (#(withFree p n ℓ₁) * C) := hbound
    _ = (n - ℓ₂).choose (ℓ₁ - ℓ₂) * ((G₁ + G₂) * #(withFree p n ℓ₂)) := by rw [htot]; ring

private lemma card_outside_eq [NeZero p] (ρ : FpRestrict p n) :
    #(univ.filter fun z : Fin n → ZMod p => outside (freeCoords ρ) z = ρ) =
      p ^ #(freeCoords ρ) := by
  let valSet (i : Fin n) : Finset (ZMod p) :=
    match ρ i with
    | none => univ
    | some a => {a}
  have hcard : #(univ.filter fun z : Fin n → ZMod p => outside (freeCoords ρ) z = ρ) =
      ∏ i : Fin n, #(valSet i) := by
    rw [← Fintype.card_piFinset]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, valSet, funext_iff]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · have hi := h i
      cases hρi : ρ i with
      | none => simp
      | some a =>
        have hni : i ∉ freeCoords ρ := by simp [freeCoords, hρi]
        simp only [outside, hni, ite_false, hρi, Option.some.injEq] at hi
        simp [hi]
    · have hi := h i
      cases hρi : ρ i with
      | none =>
        have hni : i ∈ freeCoords ρ := mem_filter.2 ⟨mem_univ i, hρi⟩
        simp [outside, hni]
      | some a =>
        have hni : i ∉ freeCoords ρ := by simp [freeCoords, hρi]
        simp only [hρi, mem_singleton] at hi
        simp [outside, hni, hi]
  rw [hcard]
  have hval (i : Fin n) : #(valSet i) = if i ∈ freeCoords ρ then p else 1 := by
    simp only [valSet, freeCoords, mem_filter, mem_univ, true_and]
    cases ρ i <;> simp [ZMod.card]
  simp_rw [hval]
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- Exact `p^ℓ`-to-`1` bridge between `(J, z)` restrictions and `withFree p n ℓ`. -/
theorem sum_card_filter_outside [NeZero p] (ℓ : ℕ) (P : FpRestrict p n → Prop) [DecidablePred P] :
    ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
      #(univ.filter fun z : Fin n → ZMod p => P (outside J z)) =
      p ^ ℓ * #((withFree p n ℓ).filter P) := by
  have hL : ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        #(univ.filter fun z : Fin n → ZMod p => P (outside J z)) =
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        ∑ ρ ∈ (withFree p n ℓ).filter P,
          #(univ.filter fun z : Fin n → ZMod p => outside J z = ρ) := by
    refine sum_congr rfl fun J hJ => ?_
    have hcJ : #J = ℓ := (mem_powersetCard.1 hJ).2
    rw [← card_biUnion]
    · congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, withFree]
      exact ⟨fun hz => ⟨outside J z, ⟨by rw [freeCoords_outside, hcJ], hz⟩, rfl⟩,
        fun ⟨ρ, ⟨_, hρ⟩, heq⟩ => heq ▸ hρ⟩
    · intro ρ₁ _ ρ₂ _ hne
      exact disjoint_left.2 fun z h1 h2 =>
        hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  rw [hL, sum_comm]
  have hfiber (ρ : FpRestrict p n) (hρ : ρ ∈ (withFree p n ℓ).filter P) :
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        #(univ.filter fun z : Fin n → ZMod p => outside J z = ρ) = p ^ ℓ := by
    have hcρ : #(freeCoords ρ) = ℓ := (mem_filter.1 (mem_filter.1 hρ).1).2
    have hmem : freeCoords ρ ∈ (univ : Finset (Fin n)).powersetCard ℓ :=
      mem_powersetCard.2 ⟨subset_univ _, hcρ⟩
    rw [sum_eq_single_of_mem (freeCoords ρ) hmem]
    · rw [card_outside_eq, hcρ]
    · intro J _ hne
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z _ heq
      exact hne (by rw [← heq, freeCoords_outside])
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]

/-- Exact binomial ratio inequality: `C(m, ℓ - s) * (m - ℓ + 1)^s ≤ C(m, ℓ) * ℓ^s` for
`s ≤ ℓ ≤ m`. -/
theorem choose_sub_mul_pow_le {m ℓ s : ℕ} (hs : s ≤ ℓ) (hℓ : ℓ ≤ m) :
    m.choose (ℓ - s) * (m - ℓ + 1) ^ s ≤ m.choose ℓ * ℓ ^ s := by
  induction s generalizing ℓ with
  | zero => simp
  | succ s ih =>
    have hstep := ih (by omega : s ≤ ℓ - 1) (by omega : ℓ - 1 ≤ m)
    have hsub : ℓ - (s + 1) = ℓ - 1 - s := by omega
    have hrec : m.choose (ℓ - 1) * (m - (ℓ - 1)) = m.choose ℓ * ℓ := by
      have h := Nat.add_one_mul_choose_eq m (ℓ - 1)
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      rw [hℓ1] at h
      have h' := Nat.choose_succ_right_eq m (ℓ - 1)
      rw [hℓ1] at h'
      linarith
    calc m.choose (ℓ - (s + 1)) * (m - ℓ + 1) ^ (s + 1)
        = (m.choose (ℓ - 1 - s) * (m - ℓ + 1) ^ s) * (m - ℓ + 1) := by rw [hsub, pow_succ]; ring
      _ ≤ (m.choose (ℓ - 1 - s) * (m - (ℓ - 1) + 1) ^ s) * (m - (ℓ - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) s)) (by omega)
      _ ≤ (m.choose (ℓ - 1) * (ℓ - 1) ^ s) * (m - (ℓ - 1)) := Nat.mul_le_mul_right _ hstep
      _ = (m.choose (ℓ - 1) * (m - (ℓ - 1))) * (ℓ - 1) ^ s := by ring
      _ = m.choose ℓ * ℓ * (ℓ - 1) ^ s := by rw [hrec]
      _ ≤ m.choose ℓ * ℓ * ℓ ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ℓ 1) s)
      _ = m.choose ℓ * ℓ ^ (s + 1) := by rw [pow_succ]; ring

end Cslib.Circuits.Boolean.FpFourierSwitching
