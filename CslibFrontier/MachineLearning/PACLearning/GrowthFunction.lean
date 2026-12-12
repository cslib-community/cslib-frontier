/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.MachineLearning.PACLearning.VCDimension
import Mathlib.Data.Fintype.EquivFin

/-! # The growth function and Sauer's lemma

For a binary concept class `C` and points `x₀, …, x_{m-1}` of the domain, the *restriction* of `C`
to `x` is the set of labelings `(c x₀, …, c x_{m-1})` realized by concepts `c ∈ C`
[ShalevShwartzBenDavid2014, Definition 6.2]. The *growth function* `growthFunction C m` is the
largest number of such labelings over all choices of `m` points
[ShalevShwartzBenDavid2014, Definition 6.9]. Points are given as a sequence `Fin m → α`, so
repetitions are allowed; repeated points never add labelings, so for a domain with at least `m`
points this is the maximum over `m`-element subsets used by Shalev-Shwartz and Ben-David.

*Sauer's lemma* bounds the growth function of a class all of whose shattered sets have at most
`d` points by `∑_{i ≤ d} (m choose i)`, hence by `(e m / d) ^ d` for `d ≤ m` and by `(m + 1) ^ d`
[ShalevShwartzBenDavid2014, Lemma 6.10]. The combinatorial core is the Sauer–Shelah lemma for
finite set families in Mathlib (`Finset.card_le_card_shatterer`), applied to the supports of the
realized labelings.

The main bounds take the hypothesis "every shattered finite set has at most `d` points" rather
than a bound on `vcDim`, since `vcDim` is only meaningful under `HasFiniteVCDim`; the `vcDim` forms
follow (`growthFunction_le_sum_choose_vcDim`).

## Main definitions

- `restriction C x`: the labelings of the points `x : Fin m → α` realized by concepts of `C`.
- `growthFunction C m`: the maximum number of labelings of `m` points realized by `C`.
- `lossClass C`: the class of misclassification indicators of the concepts of `C`.

## Main results

- `growthFunction_le_two_pow`, `growthFunction_le_card`, `growthFunction_mono`: elementary bounds.
- `growthFunction_eq_two_pow_of_setShatters`: the growth function is maximal at the size of a
  shattered set.
- `growthFunction_le_sum_choose`: **Sauer's lemma**.
- `growthFunction_le_add_one_pow`, `growthFunction_le_exp_one_mul_div_pow`: polynomial forms.
- `growthFunction_le_exp_mul_pow`: the form `exp (m / T) * T ^ d`, used for sample sizes.
- `growthFunction_le_sum_choose_vcDim`: Sauer's lemma in terms of `vcDim`.
- `mem_lossClass`: membership in the loss class.
- `growthFunction_lossClass_le`: the loss class has at most the growth function of `C`.
- `card_le_of_setShatters_lossClass`: the loss class shatters no larger finite sets than `C`.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open Set
open scoped Finset

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*}

/-- The *restriction* of a binary concept class `C` to the points `x : Fin m → α`: the set of
labelings `i ↦ c (x i)` realized by concepts `c ∈ C` [ShalevShwartzBenDavid2014, Definition 6.2].
-/
def restriction (C : ConceptClass α Bool) {m : ℕ} (x : Fin m → α) : Set (Fin m → Bool) :=
  (fun c i => c (x i)) '' C

/-- The *growth function* of a binary concept class `C`: the largest number of labelings of `m`
points realized by concepts of `C` [ShalevShwartzBenDavid2014, Definition 6.9]. -/
noncomputable def growthFunction (C : ConceptClass α Bool) (m : ℕ) : ℕ :=
  ⨆ x : Fin m → α, (restriction C x).ncard

theorem mem_restriction {C : ConceptClass α Bool} {m : ℕ} {x : Fin m → α} {v : Fin m → Bool} :
    v ∈ restriction C x ↔ ∃ c ∈ C, ∀ i, c (x i) = v i := by
  simp only [restriction, Set.mem_image, funext_iff]

theorem restriction_mono {C C' : ConceptClass α Bool} (h : C ⊆ C') {m : ℕ} (x : Fin m → α) :
    restriction C x ⊆ restriction C' x :=
  Set.image_mono h

theorem ncard_restriction_le_two_pow (C : ConceptClass α Bool) {m : ℕ} (x : Fin m → α) :
    (restriction C x).ncard ≤ 2 ^ m := by
  calc (restriction C x).ncard ≤ (Set.univ : Set (Fin m → Bool)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = 2 ^ m := by simp [Set.ncard_univ]

theorem bddAbove_range_ncard_restriction (C : ConceptClass α Bool) (m : ℕ) :
    BddAbove (Set.range fun x : Fin m → α => (restriction C x).ncard) :=
  ⟨2 ^ m, by rintro _ ⟨x, rfl⟩; exact ncard_restriction_le_two_pow C x⟩

theorem ncard_restriction_le_growthFunction (C : ConceptClass α Bool) {m : ℕ}
    (x : Fin m → α) : (restriction C x).ncard ≤ growthFunction C m :=
  le_ciSup (bddAbove_range_ncard_restriction C m) x

theorem growthFunction_le {C : ConceptClass α Bool} {m n : ℕ}
    (h : ∀ x : Fin m → α, (restriction C x).ncard ≤ n) : growthFunction C m ≤ n := by
  rcases isEmpty_or_nonempty (Fin m → α) with hx | hx
  · simp [growthFunction]
  · exact ciSup_le h

theorem growthFunction_le_two_pow (C : ConceptClass α Bool) (m : ℕ) :
    growthFunction C m ≤ 2 ^ m :=
  growthFunction_le (ncard_restriction_le_two_pow C)

theorem growthFunction_mono {C C' : ConceptClass α Bool} (h : C ⊆ C') (m : ℕ) :
    growthFunction C m ≤ growthFunction C' m :=
  growthFunction_le fun x => (Set.ncard_le_ncard (restriction_mono h x) (Set.toFinite _)).trans
    (ncard_restriction_le_growthFunction C' x)

/-- A finite class realizes at most `|H|` labelings of any points. -/
theorem growthFunction_le_card (H : Finset (α → Bool)) (m : ℕ) :
    growthFunction (H : Set (α → Bool)) m ≤ H.card :=
  growthFunction_le fun _ =>
    (Set.ncard_image_le H.finite_toSet).trans (Set.ncard_coe_finset H).le

/-- If `C` shatters a finite set `W`, then the growth function attains its maximum `2 ^ |W|` at
`|W|`. -/
theorem growthFunction_eq_two_pow_of_setShatters {C : ConceptClass α Bool} {W : Finset α}
    (hW : SetShatters C ↑W) : growthFunction C W.card = 2 ^ W.card := by
  classical
  refine le_antisymm (growthFunction_le_two_pow C _) ?_
  set x : Fin W.card → α := fun i => (W.equivFin.symm i : α)
  have hx : Function.Injective x := fun i j h => W.equivFin.symm.injective (Subtype.ext h)
  have hxW : ∀ i, x i ∈ (W : Set α) := fun i => Finset.mem_coe.2 (W.equivFin.symm i).property
  have huniv : restriction C x = Set.univ := by
    refine Set.eq_univ_of_forall fun v => ?_
    obtain ⟨c, hc, hcW⟩ := hW ((Finset.univ.filter fun i => v i = true).image x : Set α)
      (by rw [Finset.coe_image]; exact Set.image_subset_iff.2 fun i _ => hxW i)
    refine mem_restriction.2 ⟨c, hc, fun i => ?_⟩
    have hmem : x i ∈ c ⁻¹' {true} ∩ ↑W ↔
        x i ∈ ((Finset.univ.filter fun i => v i = true).image x : Set α) := by
      rw [hcW]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq,
      hx.eq_iff, exists_eq_right] at hmem
    have := hxW i
    cases hv : v i <;> cases hci : c (x i) <;> simp_all
  calc 2 ^ W.card = (Set.univ : Set (Fin W.card → Bool)).ncard := by simp [Set.ncard_univ]
    _ = (restriction C x).ncard := by rw [huniv]
    _ ≤ growthFunction C W.card := ncard_restriction_le_growthFunction C x

/-- **Sauer's lemma** for one choice of points: if every finite set shattered by `C` has at most
`d` points, then `C` realizes at most `∑_{i ≤ d} (m choose i)` labelings of any `m` points
[ShalevShwartzBenDavid2014, Lemma 6.10]. -/
theorem ncard_restriction_le_sum_choose {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} (x : Fin m → α) :
    (restriction C x).ncard ≤ ∑ i ∈ Finset.range (d + 1), m.choose i := by
  classical
  -- Encode each realized labeling by its support, a subset of `Fin m`.
  set P : Finset (Fin m → Bool) := (restriction C x).toFinite.toFinset with hP
  set supp : (Fin m → Bool) → Finset (Fin m) := fun v => Finset.univ.filter fun i => v i = true
  have hsupp : Function.Injective supp := by
    intro v w hvw
    funext i
    have := congrArg (i ∈ ·) hvw
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    cases hv : v i <;> cases hw : w i <;> simp_all
  set 𝒜 : Finset (Finset (Fin m)) := P.image supp
  have hcard : (restriction C x).ncard = #𝒜 := by
    rw [Finset.card_image_of_injective _ hsupp, hP, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  -- A set of indices shattered by `𝒜` is mapped injectively by `x` to a set shattered by `C`.
  have hsh : ∀ s ∈ 𝒜.shatterer, #s ≤ d := fun s hs => by
    refine SetShatters.card_le_of_comp hC (φ := x) (W := s) fun T hT => ?_
    obtain ⟨u, hu, hsu⟩ := Finset.mem_shatterer.1 hs (Finset.filter_subset (· ∈ T) s)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    rw [hP, Set.Finite.mem_toFinset, mem_restriction] at hv
    obtain ⟨c, hc, hcv⟩ := hv
    refine ⟨c ∘ x, ⟨c, hc, rfl⟩, Set.ext fun i => ?_⟩
    have hi := Finset.ext_iff.1 hsu i
    simp only [Finset.mem_inter, Finset.mem_filter, supp, Finset.mem_univ, true_and, hcv,
      Function.comp_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_coe] at hi ⊢
    exact ⟨fun ⟨hci, his⟩ => (hi.1 ⟨his, hci⟩).2,
      fun hiT => ⟨(hi.2 ⟨hT hiT, hiT⟩).2, hT hiT⟩⟩
  have hsub : 𝒜.shatterer ⊆ (Finset.univ : Finset (Finset (Fin m))).filter fun s => #s ≤ d :=
    fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsh s hs⟩
  -- Mathlib's Sauer–Shelah lemma: a family has at most as many members as shattered sets.
  calc (restriction C x).ncard = #𝒜 := hcard
    _ ≤ #𝒜.shatterer := Finset.card_le_card_shatterer 𝒜
    _ ≤ #((Finset.univ : Finset (Finset (Fin m))).filter fun s => #s ≤ d) :=
        Finset.card_le_card hsub
    _ = ∑ i ∈ Finset.range (d + 1), m.choose i := by
        rw [Finset.card_filter_card_le_eq_sum_choose, Fintype.card_fin]

/-- **Sauer's lemma** [ShalevShwartzBenDavid2014, Lemma 6.10]: if every finite set shattered by
`C` has at most `d` points, then `growthFunction C m ≤ ∑_{i ≤ d} (m choose i)`. -/
theorem growthFunction_le_sum_choose {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) (m : ℕ) :
    growthFunction C m ≤ ∑ i ∈ Finset.range (d + 1), m.choose i :=
  growthFunction_le (ncard_restriction_le_sum_choose hC)

/-- Polynomial form of Sauer's lemma: `growthFunction C m ≤ (m + 1) ^ d`. -/
theorem growthFunction_le_add_one_pow {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) (m : ℕ) :
    growthFunction C m ≤ (m + 1) ^ d :=
  (growthFunction_le_sum_choose hC m).trans (Cslib.sum_range_choose_le_add_one_pow m d)

/-- Sauer's lemma in the form `growthFunction C m ≤ (e m / d) ^ d` for `d ≤ m`
[ShalevShwartzBenDavid2014, Lemma 6.10, which states it for `m > d + 1`]. At `d = 0` both sides
are at most one. -/
theorem growthFunction_le_exp_one_mul_div_pow {C : ConceptClass α Bool} {d m : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) (hdm : d ≤ m) :
    (growthFunction C m : ℝ) ≤ (Real.exp 1 * m / d) ^ d := by
  calc (growthFunction C m : ℝ) ≤ ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) := by
        exact_mod_cast growthFunction_le_sum_choose hC m
    _ ≤ (Real.exp 1 * m / d) ^ d := Cslib.sum_choose_le_exp_one_mul_div_pow hdm

/-- Sauer's lemma in the form `growthFunction C m ≤ exp (m / T) * T ^ d` for every real `T ≥ 1`.
Unlike `growthFunction_le_exp_one_mul_div_pow`, it needs no relation between `d` and `m`; sample
size bounds choose `T` to trade the exponential factor against the polynomial one. -/
theorem growthFunction_le_exp_mul_pow {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) (m : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (growthFunction C m : ℝ) ≤ Real.exp (m / T) * T ^ d := by
  calc (growthFunction C m : ℝ) ≤ ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) := by
        exact_mod_cast growthFunction_le_sum_choose hC m
    _ ≤ Real.exp (m / T) * T ^ d := Cslib.sum_choose_le_exp_mul_pow m d T hT

/-- Sauer's lemma in terms of the VC dimension, for a class of finite VC dimension. -/
theorem growthFunction_le_sum_choose_vcDim {C : ConceptClass α Bool} (hC : HasFiniteVCDim C)
    (m : ℕ) : growthFunction C m ≤ ∑ i ∈ Finset.range (vcDim C + 1), m.choose i :=
  growthFunction_le_sum_choose (fun _ hW => hW.card_le_vcDim hC) m

/-! ### The loss class -/

section LossClass

variable {β : Type*}

/-- The *loss class* of a concept class `C` with decidable label equality: for each `h ∈ C`, the
indicator of the labeled examples `(x, y)` that `h` misclassifies. -/
def lossClass [DecidableEq β] (C : ConceptClass α β) : ConceptClass (α × β) Bool :=
  (fun h p => decide (h p.1 ≠ p.2)) '' C

theorem mem_lossClass [DecidableEq β] {C : ConceptClass α β} {f : α × β → Bool} :
    f ∈ lossClass C ↔ ∃ h ∈ C, (fun p : α × β => decide (h p.1 ≠ p.2)) = f := by
  rw [lossClass, Set.mem_image]

/-- Passing to the loss class does not increase the growth function: the misclassification
pattern on labeled points is determined by the labeling of their domain points. -/
theorem growthFunction_lossClass_le (C : ConceptClass α Bool) (m : ℕ) :
    growthFunction (lossClass C) m ≤ growthFunction C m := by
  refine growthFunction_le fun x => ?_
  have hsub : restriction (lossClass C) x ⊆
      (fun v i => decide (v i ≠ (x i).2)) '' restriction C (fun i => (x i).1) := by
    intro w hw
    obtain ⟨_, ⟨h, hh, rfl⟩, hw⟩ := mem_restriction.1 hw
    exact ⟨fun i => h (x i).1, mem_restriction.2 ⟨h, hh, fun _ => rfl⟩, funext hw⟩
  calc (restriction (lossClass C) x).ncard
      ≤ ((fun v i => decide (v i ≠ (x i).2)) '' restriction C (fun i => (x i).1)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (restriction C (fun i => (x i).1)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ growthFunction C m := ncard_restriction_le_growthFunction C _

/-- The loss class shatters no larger finite sets than `C`: two labeled points of a set shattered
by `lossClass C` have distinct domain points, and their domain points are shattered by `C`. -/
theorem card_le_of_setShatters_lossClass {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) (W : Finset (α × Bool))
    (hW : SetShatters (lossClass C) ↑W) : W.card ≤ d := by
  classical
  -- Two points of `W` with the same domain point would have to be misclassified together.
  have hinj : Set.InjOn Prod.fst (W : Set (α × Bool)) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq (rfl : x = x')
    by_contra hne
    have hyy : y ≠ y' := fun h => hne (by rw [h])
    obtain ⟨f, hf, hfW⟩ := hW {(x, y), (x, y')}
      (Set.insert_subset_iff.2 ⟨hp, Set.singleton_subset_iff.2 hq⟩)
    obtain ⟨h, -, rfl⟩ := mem_lossClass.1 hf
    have h1 : (x, y) ∈ ({(x, y), (x, y')} : Set (α × Bool)) := Set.mem_insert _ _
    have h2 : (x, y') ∈ ({(x, y), (x, y')} : Set (α × Bool)) := Set.mem_insert_of_mem _ rfl
    rw [← hfW] at h1 h2
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_true_eq] at h1 h2
    have ha : h x ≠ y := h1.1
    have hb : h x ≠ y' := h2.1
    cases hx : h x <;> cases y <;> cases y' <;> simp_all
  -- The domain points of `W` are shattered by `C`.
  have hsh : SetShatters C ↑(W.image Prod.fst) := by
    intro U hU
    obtain ⟨f, hf, hfW⟩ := hW {p | p ∈ W ∧ decide (p.1 ∈ U) ≠ p.2} fun p hp => hp.1
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    have hlab : ∀ p ∈ W, h p.1 = decide (p.1 ∈ U) := by
      rintro ⟨a, y⟩ hp
      have key : h a ≠ y ↔ decide (a ∈ U) ≠ y := by
        have := congrArg ((a, y) ∈ ·) hfW
        simp only [eq_iff_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          decide_eq_true_eq, Finset.mem_coe, Set.mem_ofPred_eq] at this
        simpa [hp] using this
      revert key
      cases h a <;> cases y <;> cases decide (a ∈ U) <;> simp
    refine ⟨h, hh, ?_⟩
    ext a
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hha, p, hp, rfl⟩
      rwa [hlab p hp, decide_eq_true_eq] at hha
    · intro ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hU ha))
      exact ⟨by rw [hlab p hp, decide_eq_true_eq]; exact ha, p, hp, rfl⟩
  calc W.card = (W.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ d := hC _ hsh

end LossClass

end Cslib.MachineLearning.PACLearning
