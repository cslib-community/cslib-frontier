/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.BitString.Support.Equiv

/-!
# Multilinear monomial sparsity, restriction, and AND-matrix rank

Every function `g : (ι → Bool) → R` on the Boolean cube over a commutative ring `R` has a unique
multilinear polynomial representation `g(x) = ∑_{S ⊆ ι} α_S x_S`, where the coefficient
`α_S = monomialCoeff g S` is the subset Möbius transform `subsetMobius` of `T ↦ g(1_T)`
(`CslibFrontier.Foundations.BooleanAnalysis.Mobius`).

This module develops the monomial-basis invariants used in Sam McGuire's dimension-free log-rank
and lifting theorems for AND-functions [McGuire2026] (see also [KnopLovettMcGuireYuan2021a],
[KnopLovettMcGuireYuan2021b]):

* **Monomial support and sparsity**: `nonemptyMonomialSupport g` is the family
  `𝓜(g) = {S ⊆ ι : S ≠ ∅, α_S ≠ 0}` of non-constant nonzero monomial supports, and
  `monomialSparsity g = |𝓜(g)|` is the sparsity `spar(g)`. The real `ℓ₁`-norm
  `monomialL1Norm g = ∑_S |α_S|` sums the magnitudes of all monomial coefficients.
* **Induced-subfamily evaluation** ([McGuire2026], Claim 1): for `𝓜[X] = {S ∈ 𝓜 : S ⊆ X}`,
  `g(1_X) = g(0) + ∑_{S ∈ 𝓜(g)[X]} α_S` (`apply_indicator_eq_const_add_sum_induced`), so
  `𝓜(g)[X] = 𝓜(g)[Y]` implies `g(1_X) = g(1_Y)` (`eq_of_inducedFamily_nonemptyMonomialSupport_eq`).
* **One-restriction** (`restrictOnes Z g`): setting coordinates in `Z` to `1` sends each monomial
  `x_S` to `x_{S \ Z}`, so `𝓜(g_Z) ⊆ {S \ Z : S ∈ 𝓜(g)}`, every support in `𝓜(g_Z)` is disjoint
  from `Z`, and neither sparsity nor the monomial `ℓ₁`-norm increases
  (`monomialSparsity_restrictOnes_le`, `monomialL1Norm_restrictOnes_le`).
* **Exact AND-matrix rank identity** ([KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1):
  factoring `M_{x, y} = g(x ∧ y)` through the invertible subset-zeta / Möbius matrices yields
  `rank(M) = |{S : α_S ≠ 0}| = spar(g) + 1[g(0) ≠ 0]` over any field (`rank_andMatrix_eq`).

## Main definitions

* `Cslib.BitString.monomialCoeff`: the multilinear monomial coefficient `α_S`.
* `Cslib.BitString.monomialSupport`: `{S : α_S ≠ 0}`.
* `Cslib.BitString.nonemptyMonomialSupport`: `𝓜(g) = {S ≠ ∅ : α_S ≠ 0}`.
* `Cslib.BitString.monomialSparsity`: `spar(g) = |𝓜(g)|`.
* `Cslib.BitString.monomialL1Norm`: `‖g‖₁ = ∑_S |α_S|`.
* `Cslib.BitString.inducedFamily`: `𝓜[X] = {S ∈ 𝓜 : S ⊆ X}`.
* `Cslib.BitString.restrictOnes`: setting coordinates in `Z` to `true`, `g_Z(x) = g(x ∨ 1_Z)`.

## Main results

* `Cslib.BitString.eq_sum_monomialCoeff_mul_monomial`, `Cslib.BitString.monomialCoeff_eq_of_eq_sum`:
  existence and uniqueness of the multilinear monomial expansion.
* `Cslib.BitString.apply_indicator_eq_const_add_sum_induced`,
  `Cslib.BitString.eq_of_inducedFamily_nonemptyMonomialSupport_eq`: [McGuire2026], Claim 1.
* `Cslib.BitString.monomialSparsity_eq_zero_iff`: `spar(g) = 0` iff `g` is constant.
* `Cslib.BitString.card_monomialSupport_eq`: `|{S : α_S ≠ 0}| = spar(g) + 1[g(0) ≠ 0]`.
* `Cslib.BitString.card_monomialSupport_le_sum_choose_of_mem_lowDegree`,
  `Cslib.BitString.monomialSparsity_le_pow_of_mem_lowDegree`: degree upper bounds on sparsity.
* `Cslib.BitString.card_monomialSupport_mul_monomial_le`,
  `Cslib.BitString.monomialL1Norm_mul_monomial_le`: multiplying by a monomial does not increase
  support size or `ℓ₁`-norm.
* `Cslib.BitString.monomialCoeff_restrictOnes`,
  `Cslib.BitString.nonemptyMonomialSupport_restrictOnes_subset_image`,
  `Cslib.BitString.monomialSparsity_restrictOnes_le`,
  `Cslib.BitString.monomialL1Norm_restrictOnes_le`: monomial behavior under `restrictOnes`.
* `Cslib.BitString.rank_andMatrix_eq`: over any field, the rank of the AND-lifted matrix
  `(x, y) ↦ g(x ∧ y)` equals `|{S : α_S ≠ 0}|`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Guest column: Models of computation between decision
  trees and communication*][KnopLovettMcGuireYuan2021a]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators Matrix

section Definitions

variable {ι M α : Type*}

/-- The multilinear monomial coefficient `α_S` of `g : (ι → Bool) → M` at `S : Finset ι`, defined
as the subset Möbius transform of `T ↦ g(1_T)`. -/
@[expose] def monomialCoeff [AddCommGroup M] [DecidableEq ι] (g : (ι → Bool) → M)
    (S : Finset ι) : M :=
  subsetMobius (fun T => g fun i => decide (i ∈ T)) S

/-- All monomial supports `S : Finset ι` with nonzero multilinear coefficient `α_S ≠ 0`. -/
@[expose] noncomputable def monomialSupport [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → M) : Finset (Finset ι) :=
  open Classical in Finset.univ.filter fun S => monomialCoeff g S ≠ 0

/-- The family `𝓜(g) = {S ⊆ ι : S ≠ ∅, α_S ≠ 0}` of nonempty supports of nonzero monomials of
`g` ([McGuire2026], Section 2.1). -/
@[expose] noncomputable def nonemptyMonomialSupport [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → M) : Finset (Finset ι) :=
  open Classical in Finset.univ.filter fun S => S.Nonempty ∧ monomialCoeff g S ≠ 0

/-- The monomial sparsity `spar(g) = |{S ⊆ ι : S ≠ ∅, α_S ≠ 0}|` of `g` ([McGuire2026],
Section 1). Constant functions have sparsity `0`. -/
@[expose] noncomputable def monomialSparsity [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → M) : ℕ :=
  #(nonemptyMonomialSupport g)

/-- The monomial `ℓ₁`-norm `‖g‖₁ = ∑_{S ⊆ ι} |α_S|` of a real function `g` on the cube
([McGuire2026], Section 1). -/
@[expose] noncomputable def monomialL1Norm [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, |monomialCoeff g S|

/-- The subfamily `𝓜[X] = {S ∈ 𝓜 : S ⊆ X}` of sets in `𝓜` contained in `X` ([McGuire2026],
Section 3). -/
@[expose] def inducedFamily [DecidableEq ι] (𝓜 : Finset (Finset ι)) (X : Finset ι) :
    Finset (Finset ι) :=
  𝓜.filter (· ⊆ X)

/-- Restrict `g` by fixing all coordinates in `Z` to `true`: `restrictOnes Z g x = g(x ∨ 1_Z)`.
On set indicators this corresponds to `X ↦ g(X ∪ Z)` ([McGuire2026], Section 2.1). -/
@[expose] def restrictOnes [DecidableEq ι] (Z : Finset ι) (g : (ι → Bool) → α)
    (x : ι → Bool) : α :=
  g fun i => x i || decide (i ∈ Z)

end Definitions

section BasicProperties

variable {ι M R : Type*} [DecidableEq ι]

@[simp]
theorem mem_inducedFamily {𝓜 : Finset (Finset ι)} {X S : Finset ι} :
    S ∈ inducedFamily 𝓜 X ↔ S ∈ 𝓜 ∧ S ⊆ X := by
  simp [inducedFamily]

theorem inducedFamily_subset (𝓜 : Finset (Finset ι)) (X : Finset ι) :
    inducedFamily 𝓜 X ⊆ 𝓜 :=
  filter_subset _ _

theorem inducedFamily_mono {𝓜 : Finset (Finset ι)} {X Y : Finset ι} (hXY : X ⊆ Y) :
    inducedFamily 𝓜 X ⊆ inducedFamily 𝓜 Y := by
  intro S hS
  rw [mem_inducedFamily] at hS ⊢
  exact ⟨hS.1, hS.2.trans hXY⟩

@[simp]
theorem restrictOnes_empty {α : Type*} (g : (ι → Bool) → α) :
    restrictOnes (∅ : Finset ι) g = g := by
  funext x
  simp [restrictOnes]

theorem restrictOnes_restrictOnes {α : Type*} (Z₁ Z₂ : Finset ι) (g : (ι → Bool) → α) :
    restrictOnes Z₂ (restrictOnes Z₁ g) = restrictOnes (Z₁ ∪ Z₂) g := by
  funext x
  simp only [restrictOnes]
  congr 1
  funext i
  by_cases h1 : i ∈ Z₁ <;> by_cases h2 : i ∈ Z₂ <;> simp [h1, h2]

theorem restrictOnes_apply_indicator {α : Type*} (Z X : Finset ι) (g : (ι → Bool) → α) :
    restrictOnes Z g (fun i => decide (i ∈ X)) = g (fun i => decide (i ∈ X ∪ Z)) := by
  simp only [restrictOnes]
  congr 1
  funext i
  by_cases hX : i ∈ X <;> by_cases hZ : i ∈ Z <;> simp [hX, hZ]

theorem restrictOnes_comp {α β : Type*} (Z : Finset ι) (h : α → β) (g : (ι → Bool) → α) :
    restrictOnes Z (fun x => h (g x)) = fun x => h (restrictOnes Z g x) :=
  rfl

section AddCommGroup

variable [AddCommGroup M]

@[simp]
theorem monomialCoeff_empty (g : (ι → Bool) → M) :
    monomialCoeff g ∅ = g (fun _ => false) := by
  simp [monomialCoeff, subsetMobius]

theorem monomialCoeff_add (g h : (ι → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => g x + h x) S = monomialCoeff g S + monomialCoeff h S :=
  subsetMobius_add _ _ S

theorem monomialCoeff_sub (g h : (ι → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => g x - h x) S = monomialCoeff g S - monomialCoeff h S :=
  subsetMobius_sub _ _ S

theorem monomialCoeff_neg (g : (ι → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => -g x) S = -monomialCoeff g S := by
  have h := monomialCoeff_sub (fun _ => (0 : M)) g S
  simp only [zero_sub] at h
  have h0 : monomialCoeff (fun _ : ι → Bool => (0 : M)) S = 0 := by
    simp [monomialCoeff, subsetMobius]
  rw [h, h0, zero_sub]

theorem monomialCoeff_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => ∑ k ∈ s, g k x) S = ∑ k ∈ s, monomialCoeff (g k) S :=
  subsetMobius_sum s _ S

theorem monomialCoeff_const (c : M) (S : Finset ι) :
    monomialCoeff (fun _ : ι → Bool => c) S = if S = ∅ then c else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [ite_eq_right hS, monomialCoeff, subsetMobius]
    have hpow : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) = 0 := by
      have hbij : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) = ∑ U ∈ S.powerset, (-1 : ℤ) ^ #U :=
        sum_nbij' (S \ ·) (S \ ·)
          (fun _ hT => mem_powerset.mpr sdiff_subset)
          (fun _ hU => mem_powerset.mpr sdiff_subset)
          (fun _ hT => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT))
          (fun _ hU => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU))
          (fun _ hT => by rw [card_sdiff_of_subset (mem_powerset.mp hT)])
      rw [hbij, sum_powerset_neg_one_pow_card, ite_eq_right hS]
    rw [← sum_smul, hpow, zero_smul]

theorem monomialCoeff_const_add (c : M) (g : (ι → Bool) → M) {S : Finset ι} (hS : S.Nonempty) :
    monomialCoeff (fun x => c + g x) S = monomialCoeff g S := by
  rw [monomialCoeff_add, monomialCoeff_const, ite_eq_right hS.ne_empty, zero_add]

theorem monomialCoeff_const_sub (c : M) (g : (ι → Bool) → M) {S : Finset ι} (hS : S.Nonempty) :
    monomialCoeff (fun x => c - g x) S = -monomialCoeff g S := by
  rw [monomialCoeff_sub, monomialCoeff_const, ite_eq_right hS.ne_empty, zero_sub]

/-- Renaming coordinates along an equivalence `e : ι ≃ κ` maps monomial coefficients via
`Finset.map e.toEmbedding`. -/
theorem monomialCoeff_comp_equiv {κ : Type*} [DecidableEq κ] (e : ι ≃ κ)
    (g : (κ → Bool) → M) (S : Finset ι) :
    monomialCoeff (fun x => g (x ∘ e.symm)) S = monomialCoeff g (S.map e.toEmbedding) := by
  simp only [monomialCoeff, subsetMobius]
  refine Finset.sum_nbij' (fun T => T.map e.toEmbedding) (fun U => U.map e.symm.toEmbedding)
    (fun T hT => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hT)))
    (fun U hU => mem_powerset.mpr fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      have hj' := mem_powerset.mp hU hj
      obtain ⟨k, hk, hkj⟩ := mem_map.mp hj'
      have : e.symm j = k := by simp [← hkj]
      simpa [this] using hk)
    (fun T _ => by rw [Finset.map_map]; simp)
    (fun U _ => by rw [Finset.map_map]; simp)
    (fun T _ => ?_)
  simp only [card_map]
  congr 2
  funext j
  simp only [Function.comp_apply, mem_map, Equiv.coe_toEmbedding, decide_eq_decide]
  exact ⟨fun h => ⟨e.symm j, h, e.apply_symm_apply j⟩,
    fun ⟨i, hi, hij⟩ => by simpa [← hij] using hi⟩

variable [Fintype ι]

@[simp]
theorem mem_monomialSupport {g : (ι → Bool) → M} {S : Finset ι} :
    S ∈ monomialSupport g ↔ monomialCoeff g S ≠ 0 := by
  classical
  simp [monomialSupport]

@[simp]
theorem mem_nonemptyMonomialSupport {g : (ι → Bool) → M} {S : Finset ι} :
    S ∈ nonemptyMonomialSupport g ↔ S.Nonempty ∧ monomialCoeff g S ≠ 0 := by
  classical
  simp [nonemptyMonomialSupport]

theorem nonemptyMonomialSupport_eq_erase_empty (g : (ι → Bool) → M) :
    nonemptyMonomialSupport g = (monomialSupport g).erase ∅ := by
  ext S
  simp only [mem_nonemptyMonomialSupport, mem_erase, mem_monomialSupport,
    ne_empty_iff_nonempty]

theorem card_monomialSupport_eq (g : (ι → Bool) → M) [Decidable (g (fun _ => false) ≠ 0)] :
    #(monomialSupport g) =
      monomialSparsity g + if g (fun _ => false) ≠ 0 then 1 else 0 := by
  rw [monomialSparsity, nonemptyMonomialSupport_eq_erase_empty]
  by_cases h0 : g (fun _ => false) ≠ 0
  · have hmem : (∅ : Finset ι) ∈ monomialSupport g := by simpa using h0
    rw [ite_eq_left h0, card_erase_of_mem hmem]
    have hpos : 0 < #(monomialSupport g) := card_pos.mpr ⟨∅, hmem⟩
    omega
  · have hnot : (∅ : Finset ι) ∉ monomialSupport g := by simpa using h0
    rw [ite_eq_right h0, add_zero, erase_eq_of_notMem hnot]

theorem monomialSparsity_le_card_monomialSupport (g : (ι → Bool) → M) :
    monomialSparsity g ≤ #(monomialSupport g) := by
  classical
  rw [card_monomialSupport_eq]
  omega

/-- **[McGuire2026], Claim 1**: evaluating `g` at the indicator `1_X` adds to `g(0)` the sum of
the nonzero non-constant monomial coefficients supported inside `X`. -/
theorem apply_indicator_eq_const_add_sum_induced (g : (ι → Bool) → M) (X : Finset ι) :
    g (fun i => decide (i ∈ X)) =
      g (fun _ => false) +
        ∑ S ∈ inducedFamily (nonemptyMonomialSupport g) X, monomialCoeff g S := by
  have hinv := sum_powerset_subsetMobius (fun T => g fun i => decide (i ∈ T)) X
  have hsplit : ∑ S ∈ X.powerset, monomialCoeff g S =
      monomialCoeff g ∅ + ∑ S ∈ X.powerset.erase ∅, monomialCoeff g S :=
    (add_sum_erase X.powerset (monomialCoeff g) (empty_mem_powerset X)).symm
  rw [← hinv]
  change ∑ S ∈ X.powerset, monomialCoeff g S = _
  rw [hsplit, monomialCoeff_empty]
  congr 1
  symm
  refine sum_subset ?_ ?_
  · intro S hS
    rw [mem_inducedFamily, mem_nonemptyMonomialSupport] at hS
    exact mem_erase.mpr ⟨hS.1.1.ne_empty, mem_powerset.mpr hS.2⟩
  · intro S hS hnot
    rw [mem_erase, mem_powerset] at hS
    by_contra hne
    exact hnot (mem_inducedFamily.mpr
      ⟨mem_nonemptyMonomialSupport.mpr ⟨ne_empty_iff_nonempty.mp hS.1, hne⟩, hS.2⟩)

/-- **[McGuire2026], Claim 1 (equality consequence)**: if `X` and `Y` induce the same subfamily of
non-constant monomial supports of `g`, then `g(1_X) = g(1_Y)`. -/
theorem eq_of_inducedFamily_nonemptyMonomialSupport_eq {g : (ι → Bool) → M} {X Y : Finset ι}
    (h : inducedFamily (nonemptyMonomialSupport g) X =
      inducedFamily (nonemptyMonomialSupport g) Y) :
    g (fun i => decide (i ∈ X)) = g (fun i => decide (i ∈ Y)) := by
  rw [apply_indicator_eq_const_add_sum_induced g X,
    apply_indicator_eq_const_add_sum_induced g Y, h]

theorem nonemptyMonomialSupport_eq_empty_iff (g : (ι → Bool) → M) :
    nonemptyMonomialSupport g = ∅ ↔ ∀ x y : ι → Bool, g x = g y := by
  constructor
  · intro hempty x y
    have hX := apply_indicator_eq_const_add_sum_induced g (supportEquiv x)
    have hY := apply_indicator_eq_const_add_sum_induced g (supportEquiv y)
    have hx : (fun i => decide (i ∈ supportEquiv x)) = x := supportEquiv.left_inv x
    have hy : (fun i => decide (i ∈ supportEquiv y)) = y := supportEquiv.left_inv y
    rw [hx, hempty, inducedFamily, filter_empty, sum_empty, add_zero] at hX
    rw [hy, hempty, inducedFamily, filter_empty, sum_empty, add_zero] at hY
    exact hX.trans hY.symm
  · intro hconst
    rw [eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_nonemptyMonomialSupport] at hS
    have hg : g = fun _ => g (fun _ => false) := funext fun x => hconst x _
    rw [hg, monomialCoeff_const, ite_eq_right hS.1.ne_empty] at hS
    exact hS.2 rfl

/-- `spar(g) = 0` if and only if `g` is constant. -/
theorem monomialSparsity_eq_zero_iff (g : (ι → Bool) → M) :
    monomialSparsity g = 0 ↔ ∀ x y : ι → Bool, g x = g y := by
  rw [monomialSparsity, card_eq_zero, nonemptyMonomialSupport_eq_empty_iff]

theorem nonemptyMonomialSupport_const_sub (c : M) (g : (ι → Bool) → M) :
    nonemptyMonomialSupport (fun x => c - g x) = nonemptyMonomialSupport g := by
  ext S
  simp only [mem_nonemptyMonomialSupport]
  constructor <;> rintro ⟨hS, hne⟩
  · rw [monomialCoeff_const_sub c g hS, neg_ne_zero] at hne
    exact ⟨hS, hne⟩
  · rw [monomialCoeff_const_sub c g hS, neg_ne_zero]
    exact ⟨hS, hne⟩

theorem monomialSparsity_const_sub (c : M) (g : (ι → Bool) → M) :
    monomialSparsity (fun x => c - g x) = monomialSparsity g := by
  rw [monomialSparsity, nonemptyMonomialSupport_const_sub, monomialSparsity]

theorem card_monomialSupport_add_le (g h : (ι → Bool) → M) :
    #(monomialSupport fun x => g x + h x) ≤ #(monomialSupport g) + #(monomialSupport h) := by
  have hsub : monomialSupport (fun x => g x + h x) ⊆ monomialSupport g ∪ monomialSupport h := by
    intro S hS
    rw [mem_monomialSupport, monomialCoeff_add] at hS
    rw [mem_union, mem_monomialSupport, mem_monomialSupport]
    by_contra hnot
    push Not at hnot
    exact hS (by rw [hnot.1, hnot.2, add_zero])
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem card_monomialSupport_sub_le (g h : (ι → Bool) → M) :
    #(monomialSupport fun x => g x - h x) ≤ #(monomialSupport g) + #(monomialSupport h) := by
  have hsub : monomialSupport (fun x => g x - h x) ⊆ monomialSupport g ∪ monomialSupport h := by
    intro S hS
    rw [mem_monomialSupport, monomialCoeff_sub] at hS
    rw [mem_union, mem_monomialSupport, mem_monomialSupport]
    by_contra hnot
    push Not at hnot
    exact hS (by rw [hnot.1, hnot.2, sub_zero])
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem card_monomialSupport_const_le (c : M) :
    #(monomialSupport fun _ : ι → Bool => c) ≤ 1 := by
  have hsub : monomialSupport (fun _ : ι → Bool => c) ⊆ {∅} := by
    intro S hS
    rw [mem_monomialSupport, monomialCoeff_const] at hS
    rw [mem_singleton]
    by_contra hne
    exact hS (ite_eq_right hne)
  exact (card_le_card hsub).trans_eq (card_singleton ∅)

theorem monomialSparsity_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : (κ → Bool) → M) :
    monomialSparsity (fun x => g (x ∘ e.symm)) = monomialSparsity g := by
  classical
  unfold monomialSparsity
  refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [mem_nonemptyMonomialSupport] at hS ⊢
    exact ⟨hS.1.map, by rw [← monomialCoeff_comp_equiv e g S]; exact hS.2⟩
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro T hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_nonemptyMonomialSupport] at hT ⊢
      refine ⟨hT.1.map, ?_⟩
      rw [monomialCoeff_comp_equiv e g, Finset.map_map]
      simpa using hT.2
    · rw [Finset.map_map]
      simp

end AddCommGroup

section CommRing

variable [CommRing R]

theorem monomialCoeff_const_mul (c : R) (g : (ι → Bool) → R) (S : Finset ι) :
    monomialCoeff (fun x => c * g x) S = c * monomialCoeff g S :=
  subsetMobius_const_mul c _ S

theorem monomialCoeff_monomial (U S : Finset ι) :
    monomialCoeff (monomial R U) S = if U = S then 1 else 0 :=
  subsetMobius_monomial U S

/-- Evaluating `monomial R S` after setting coordinates in `Z` to `1` yields
`monomial R (S \ Z)`. -/
theorem monomial_restrictOnes (Z S : Finset ι) (x : ι → Bool) :
    restrictOnes Z (monomial R S) x = monomial R (S \ Z) x := by
  simp only [restrictOnes, monomial_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    apply h2
    intro i hi
    obtain ⟨hiS, hiZ⟩ := mem_sdiff.mp hi
    have := h1 i hiS
    simpa [hiZ] using this
  · exfalso
    apply h1
    intro i hi
    by_cases hiZ : i ∈ Z
    · simp [hiZ]
    · simp [h2 i (mem_sdiff.mpr ⟨hi, hiZ⟩)]
  · rfl

variable [Fintype ι]

/-- Multilinear monomial expansion: `g x = ∑ S, monomialCoeff g S * monomial R S x`. -/
theorem eq_sum_monomialCoeff_mul_monomial (g : (ι → Bool) → R) (x : ι → Bool) :
    g x = ∑ S : Finset ι, monomialCoeff g S * monomial R S x := by
  have h := congrFun (eq_sum_subsetMobius_smul_monomial g) x
  simpa [monomialCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Uniqueness of multilinear monomial coefficients: any expansion `g x = ∑ S, c S * x_S`
satisfies `c S = monomialCoeff g S`. -/
theorem monomialCoeff_eq_of_eq_sum {g : (ι → Bool) → R} {c : Finset ι → R}
    (h : ∀ x, g x = ∑ S : Finset ι, c S * monomial R S x) (T : Finset ι) :
    monomialCoeff g T = c T := by
  have hg : g = fun x => ∑ S : Finset ι, c S * monomial R S x := funext h
  rw [hg, monomialCoeff_sum]
  rw [sum_eq_single T]
  · rw [monomialCoeff_const_mul, monomialCoeff_monomial, ite_eq_left rfl, mul_one]
  · intro S _ hST
    rw [monomialCoeff_const_mul, monomialCoeff_monomial, ite_eq_right hST, mul_zero]
  · intro hT
    exact absurd (mem_univ T) hT

theorem monomialSparsity_bitVal_not (f : (ι → Bool) → Bool) :
    monomialSparsity (fun x => bitVal R (!f x)) = monomialSparsity (fun x => bitVal R (f x)) := by
  have h : (fun x => bitVal R (!f x)) = fun x => (1 : R) - bitVal R (f x) :=
    funext fun x => bitVal_not (R := R) (f x)
  rw [h, monomialSparsity_const_sub]

/-- A function of degree at most `D` has at most `∑_{k ≤ D} C(|ι|, k)` nonzero monomials. -/
theorem card_monomialSupport_le_sum_choose_of_mem_lowDegree {D : ℕ} {g : (ι → Bool) → R}
    (hg : g ∈ lowDegree R ι D) :
    #(monomialSupport g) ≤ ∑ k ∈ range (D + 1), (Fintype.card ι).choose k := by
  have hsub : monomialSupport g ⊆ univ.filter fun S : Finset ι => #S ≤ D := by
    intro S hS
    rw [mem_monomialSupport] at hS
    rw [mem_filter]
    refine ⟨mem_univ S, ?_⟩
    by_contra hlt
    exact hS (subsetMobius_eq_zero_of_mem_lowDegree hg (Nat.lt_of_not_ge hlt))
  exact (card_le_card hsub).trans_eq (Finset.card_filter_card_le_eq_sum_choose D)

/-- A function of degree at most `D` has monomial sparsity at most `(|ι| + 1) ^ D`. -/
theorem monomialSparsity_le_pow_of_mem_lowDegree {D : ℕ} {g : (ι → Bool) → R}
    (hg : g ∈ lowDegree R ι D) :
    monomialSparsity g ≤ (Fintype.card ι + 1) ^ D := by
  have hsub : nonemptyMonomialSupport g ⊆ univ.filter fun S : Finset ι => #S ≤ D := by
    intro S hS
    rw [mem_nonemptyMonomialSupport] at hS
    rw [mem_filter]
    refine ⟨mem_univ S, ?_⟩
    by_contra hlt
    exact hS.2 (subsetMobius_eq_zero_of_mem_lowDegree hg (Nat.lt_of_not_ge hlt))
  exact (card_le_card hsub).trans (card_filter_card_le_le_pow D)

/-- Multiplying `g` by the monomial `x_U` shifts each coefficient `α_S` onto `S ∪ U`. -/
theorem monomialCoeff_mul_monomial (U : Finset ι) (g : (ι → Bool) → R) (T : Finset ι) :
    monomialCoeff (fun x => monomial R U x * g x) T =
      ∑ S ∈ univ.filter (fun S : Finset ι => S ∪ U = T), monomialCoeff g S := by
  refine monomialCoeff_eq_of_eq_sum
    (c := fun T => ∑ S ∈ univ.filter (fun S : Finset ι => S ∪ U = T), monomialCoeff g S)
    (fun x => ?_) T
  calc monomial R U x * g x
      = monomial R U x * ∑ S : Finset ι, monomialCoeff g S * monomial R S x := by
        rw [← eq_sum_monomialCoeff_mul_monomial g x]
    _ = ∑ S : Finset ι, monomialCoeff g S * monomial R (S ∪ U) x := by
        rw [mul_sum]
        refine sum_congr rfl fun S _ => ?_
        have hmul := congrFun (monomial_mul (R := R) S U) x
        simp only [Pi.mul_apply] at hmul
        rw [← hmul]
        ring
    _ = ∑ T : Finset ι, (∑ S ∈ univ.filter (fun S : Finset ι => S ∪ U = T), monomialCoeff g S) *
          monomial R T x := by
        simp_rw [sum_mul]
        rw [← sum_fiberwise_of_maps_to (g := fun S : Finset ι => S ∪ U)
          (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun T _ => sum_congr rfl fun S hS => ?_
        rw [(mem_filter.mp hS).2]

theorem card_monomialSupport_mul_monomial_le (U : Finset ι) (g : (ι → Bool) → R) :
    #(monomialSupport fun x => monomial R U x * g x) ≤ #(monomialSupport g) := by
  have hsub : monomialSupport (fun x => monomial R U x * g x) ⊆
      (monomialSupport g).image (· ∪ U) := by
    intro T hT
    rw [mem_monomialSupport, monomialCoeff_mul_monomial] at hT
    obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero hT
    rw [mem_filter] at hS
    exact mem_image.mpr ⟨S, mem_monomialSupport.mpr hne, hS.2⟩
  exact (card_le_card hsub).trans card_image_le

/-- Multiplying two functions multiplies their monomial support sizes at most: every nonzero
monomial of `g * h` is `S ∪ T` for nonzero monomials `S` of `g` and `T` of `h`. -/
theorem card_monomialSupport_mul_le (g h : (ι → Bool) → R) :
    #(monomialSupport fun x => g x * h x) ≤ #(monomialSupport g) * #(monomialSupport h) := by
  have hexp : ∀ x, g x * h x =
      ∑ p ∈ monomialSupport g ×ˢ monomialSupport h,
        (monomialCoeff g p.1 * monomialCoeff h p.2) * monomial R (p.1 ∪ p.2) x := by
    intro x
    have hg : g x = ∑ S ∈ monomialSupport g, monomialCoeff g S * monomial R S x := by
      rw [eq_sum_monomialCoeff_mul_monomial g x]
      exact (sum_subset (subset_univ _) fun S _ hS => by
        simp [not_not.mp (mt mem_monomialSupport.mpr hS)]).symm
    have hh : h x = ∑ T ∈ monomialSupport h, monomialCoeff h T * monomial R T x := by
      rw [eq_sum_monomialCoeff_mul_monomial h x]
      exact (sum_subset (subset_univ _) fun T _ hT => by
        simp [not_not.mp (mt mem_monomialSupport.mpr hT)]).symm
    rw [hg, hh, sum_mul_sum, Finset.sum_product]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
    have hmul := congrFun (monomial_mul (R := R) S T) x
    simp only [Pi.mul_apply] at hmul
    rw [← hmul]
    ring
  have hsub : monomialSupport (fun x => g x * h x) ⊆
      (monomialSupport g ×ˢ monomialSupport h).image (fun p => p.1 ∪ p.2) := by
    intro U hU
    rw [mem_monomialSupport] at hU
    have hcoeff : monomialCoeff (fun x => g x * h x) U =
        ∑ p ∈ monomialSupport g ×ˢ monomialSupport h,
          (monomialCoeff g p.1 * monomialCoeff h p.2) *
            if p.1 ∪ p.2 = U then 1 else 0 := by
      rw [show (fun x => g x * h x) = _ from funext hexp, monomialCoeff_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [monomialCoeff_const_mul, monomialCoeff_monomial]
    rw [hcoeff] at hU
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero hU
    have hpU : p.1 ∪ p.2 = U := by
      by_contra hnot
      exact hne (by rw [ite_eq_right hnot, mul_zero])
    exact mem_image.mpr ⟨p, hp, hpU⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_product _ _))

/-- A finite product of functions has monomial support size at most the product of their support
sizes. -/
theorem card_monomialSupport_prod_le {κ : Type*} (s : Finset κ)
    (g : κ → (ι → Bool) → R) :
    #(monomialSupport fun x => ∏ j ∈ s, g j x) ≤ ∏ j ∈ s, #(monomialSupport (g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [prod_empty] using card_monomialSupport_const_le (ι := ι) (1 : R)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (card_monomialSupport_mul_le (g a) (fun x => ∏ j ∈ s, g j x)).trans
      (Nat.mul_le_mul_left _ ih)

/-- Composition bound for monomial support size: composing `f : (κ → Bool) → R` with Boolean
functions `g : κ → (ι → Bool) → Bool` yields support size at most
`∑ T ∈ monomialSupport f, ∏ j ∈ T, #(monomialSupport (bitVal R ∘ g j))`. -/
theorem card_monomialSupport_comp_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : (κ → Bool) → R) (g : κ → (ι → Bool) → Bool) :
    #(monomialSupport fun x => f (fun j => g j x)) ≤
      ∑ T ∈ monomialSupport f, ∏ j ∈ T, #(monomialSupport fun x => bitVal R (g j x)) := by
  have hexp : (fun x => f (fun j => g j x)) =
      fun x => ∑ T ∈ monomialSupport f,
        monomialCoeff f T * ∏ j ∈ T, bitVal R (g j x) := by
    funext x
    rw [eq_sum_monomialCoeff_mul_monomial f (fun j => g j x)]
    exact (sum_subset (subset_univ _) fun T _ hT => by
      simp [not_not.mp (mt mem_monomialSupport.mpr hT)]).symm
  rw [hexp]
  induction (monomialSupport f) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have h0 : monomialSupport (fun _ : ι → Bool => (0 : R)) = ∅ := by
      ext S
      simp [monomialCoeff_const]
    simp [h0]
  | @insert T s hT ih =>
    simp only [sum_insert hT]
    refine (card_monomialSupport_add_le _ _).trans (Nat.add_le_add ?_ ih)
    have hsmul : #(monomialSupport fun x => monomialCoeff f T * ∏ j ∈ T, bitVal R (g j x)) ≤
        #(monomialSupport fun x => ∏ j ∈ T, bitVal R (g j x)) := by
      refine card_le_card fun S hS => ?_
      rw [mem_monomialSupport, monomialCoeff_const_mul] at hS
      exact mem_monomialSupport.mpr (right_ne_zero_of_mul hS)
    exact hsmul.trans (card_monomialSupport_prod_le T fun j x => bitVal R (g j x))

/-- Pulling a function back along an embedding `e : κ ↪ ι` maps its monomial support into the
image under `Finset.map e`. -/
theorem monomialSupport_comp_embedding_subset {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ↪ ι) (g : (κ → Bool) → R) :
    monomialSupport (fun x : ι → Bool => g (x ∘ e)) ⊆
      (monomialSupport g).image (fun S => S.map e) := by
  intro U hU
  rw [mem_monomialSupport] at hU
  have hexp : ∀ x : ι → Bool,
      g (x ∘ e) = ∑ S ∈ monomialSupport g, monomialCoeff g S * monomial R (S.map e) x := by
    intro x
    rw [eq_sum_monomialCoeff_mul_monomial g (x ∘ e),
      ← sum_subset (s₁ := monomialSupport g) (subset_univ _) fun S _ hS => by
        rw [mem_monomialSupport, not_not] at hS
        simp [hS]]
    refine sum_congr rfl fun S _ => ?_
    congr 1
    simp [monomial, Finset.prod_map]
  have hcoeff : monomialCoeff (fun x : ι → Bool => g (x ∘ e)) U =
      ∑ S ∈ monomialSupport g, monomialCoeff g S * if S.map e = U then 1 else 0 := by
    rw [show (fun x : ι → Bool => g (x ∘ e)) = _ from funext hexp, monomialCoeff_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [monomialCoeff_const_mul, monomialCoeff_monomial]
  rw [hcoeff] at hU
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero hU
  have hSU : S.map e = U := by
    by_contra hnot
    exact hne (by rw [ite_eq_right hnot, mul_zero])
  exact mem_image.mpr ⟨S, hS, hSU⟩

/-- Pulling a function back along an embedding `e : κ ↪ ι` does not increase its monomial support
size. -/
theorem card_monomialSupport_comp_embedding_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ↪ ι) (g : (κ → Bool) → R) :
    #(monomialSupport fun x : ι → Bool => g (x ∘ e)) ≤ #(monomialSupport g) :=
  (card_le_card (monomialSupport_comp_embedding_subset e g)).trans card_image_le

/-- Setting coordinates in `Z` to `1` sends each monomial `x_S` to `x_{S \ Z}`: the coefficient
of `T` in `g_Z` is `∑_{S : S \ Z = T} α_S` when `T` is disjoint from `Z`, and `0` otherwise. -/
theorem monomialCoeff_restrictOnes (Z : Finset ι) (g : (ι → Bool) → R) (T : Finset ι) :
    monomialCoeff (restrictOnes Z g) T =
      if Disjoint T Z then
        ∑ S ∈ univ.filter (fun S : Finset ι => S \ Z = T), monomialCoeff g S
      else 0 := by
  refine monomialCoeff_eq_of_eq_sum
    (c := fun T => if Disjoint T Z then
      ∑ S ∈ univ.filter (fun S : Finset ι => S \ Z = T), monomialCoeff g S else 0)
    (fun x => ?_) T
  calc restrictOnes Z g x
      = ∑ S : Finset ι, monomialCoeff g S * monomial R (S \ Z) x := by
        rw [restrictOnes, eq_sum_monomialCoeff_mul_monomial g]
        refine sum_congr rfl fun S _ => ?_
        rw [← monomial_restrictOnes Z S x, restrictOnes]
    _ = ∑ T : Finset ι,
          (if Disjoint T Z then
            ∑ S ∈ univ.filter (fun S : Finset ι => S \ Z = T), monomialCoeff g S
          else 0) * monomial R T x := by
        rw [← sum_fiberwise_of_maps_to (g := fun S : Finset ι => S \ Z)
          (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : Disjoint T Z
        · rw [ite_eq_left hT, sum_mul]
          exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
        · rw [ite_eq_right hT, zero_mul]
          refine sum_eq_zero fun S hS => ?_
          exfalso
          exact hT ((mem_filter.mp hS).2 ▸ sdiff_disjoint)

/-- Every monomial support of `restrictOnes Z g` is disjoint from `Z`. -/
theorem disjoint_of_mem_nonemptyMonomialSupport_restrictOnes {Z : Finset ι} {g : (ι → Bool) → R}
    {T : Finset ι} (hT : T ∈ nonemptyMonomialSupport (restrictOnes Z g)) :
    Disjoint T Z := by
  rw [mem_nonemptyMonomialSupport, monomialCoeff_restrictOnes] at hT
  by_contra hnot
  exact hT.2 (ite_eq_right hnot)

/-- Every non-constant monomial support of `restrictOnes Z g` arises as `S \ Z` for some
non-constant monomial support `S` of `g` ([McGuire2026], Section 4). -/
theorem nonemptyMonomialSupport_restrictOnes_subset_image (Z : Finset ι) (g : (ι → Bool) → R) :
    nonemptyMonomialSupport (restrictOnes Z g) ⊆
      (nonemptyMonomialSupport g).image (· \ Z) := by
  intro T hT
  have hdisj := disjoint_of_mem_nonemptyMonomialSupport_restrictOnes hT
  rw [mem_nonemptyMonomialSupport, monomialCoeff_restrictOnes, ite_eq_left hdisj] at hT
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero hT.2
  rw [mem_filter] at hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hT.1
    rw [← hS.2] at hi
    exact ⟨i, (mem_sdiff.mp hi).1⟩
  exact mem_image.mpr ⟨S, mem_nonemptyMonomialSupport.mpr ⟨hSne, hne⟩, hS.2⟩

/-- Restricting coordinates to `1` does not increase monomial sparsity
([McGuire2026], Section 4). -/
theorem monomialSparsity_restrictOnes_le (Z : Finset ι) (g : (ι → Bool) → R) :
    monomialSparsity (restrictOnes Z g) ≤ monomialSparsity g :=
  (card_le_card (nonemptyMonomialSupport_restrictOnes_subset_image Z g)).trans card_image_le

end CommRing

section L1Norm

variable [Fintype ι]

theorem monomialL1Norm_nonneg (g : (ι → Bool) → ℝ) : 0 ≤ monomialL1Norm g :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem monomialL1Norm_const (c : ℝ) : monomialL1Norm (fun _ : ι → Bool => c) = |c| := by
  rw [monomialL1Norm, sum_eq_single ∅]
  · simp
  · intro S _ hS; simp [monomialCoeff_const, hS]
  · intro h; exact absurd (mem_univ ∅) h

theorem monomialL1Norm_add_le (g h : (ι → Bool) → ℝ) :
    monomialL1Norm (fun x => g x + h x) ≤ monomialL1Norm g + monomialL1Norm h := by
  simp only [monomialL1Norm, monomialCoeff_add, ← sum_add_distrib]
  exact sum_le_sum fun S _ => abs_add_le _ _

theorem monomialL1Norm_sub_le (g h : (ι → Bool) → ℝ) :
    monomialL1Norm (fun x => g x - h x) ≤ monomialL1Norm g + monomialL1Norm h := by
  simp only [monomialL1Norm, monomialCoeff_sub, ← sum_add_distrib]
  exact sum_le_sum fun S _ => abs_sub _ _

theorem monomialL1Norm_mul_monomial_le (U : Finset ι) (g : (ι → Bool) → ℝ) :
    monomialL1Norm (fun x => monomial ℝ U x * g x) ≤ monomialL1Norm g := by
  calc monomialL1Norm (fun x => monomial ℝ U x * g x)
      = ∑ T : Finset ι,
          |∑ S ∈ univ.filter (fun S : Finset ι => S ∪ U = T), monomialCoeff g S| := by
        simp only [monomialL1Norm, monomialCoeff_mul_monomial]
    _ ≤ ∑ T : Finset ι,
          ∑ S ∈ univ.filter (fun S : Finset ι => S ∪ U = T), |monomialCoeff g S| :=
        sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = monomialL1Norm g :=
        sum_fiberwise_of_maps_to (g := fun S : Finset ι => S ∪ U) (fun _ _ => mem_univ _) _

theorem monomialL1Norm_restrictOnes_le (Z : Finset ι) (g : (ι → Bool) → ℝ) :
    monomialL1Norm (restrictOnes Z g) ≤ monomialL1Norm g := by
  calc monomialL1Norm (restrictOnes Z g)
      = ∑ T : Finset ι,
          |if Disjoint T Z then
            ∑ S ∈ univ.filter (fun S : Finset ι => S \ Z = T), monomialCoeff g S
          else 0| := by
        simp only [monomialL1Norm, monomialCoeff_restrictOnes]
    _ ≤ ∑ T : Finset ι,
          ∑ S ∈ univ.filter (fun S : Finset ι => S \ Z = T), |monomialCoeff g S| := by
        refine sum_le_sum fun T _ => ?_
        split_ifs
        · exact abs_sum_le_sum_abs _ _
        · rw [abs_zero]
          exact sum_nonneg fun _ _ => abs_nonneg _
    _ = monomialL1Norm g :=
        sum_fiberwise_of_maps_to (g := fun S : Finset ι => S \ Z) (fun _ _ => mem_univ _) _

theorem monomialL1Norm_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : (κ → Bool) → ℝ) :
    monomialL1Norm (fun x => g (x ∘ e.symm)) = monomialL1Norm g := by
  unfold monomialL1Norm
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun S => ?_
  rw [monomialCoeff_comp_equiv e g S, Equiv.finsetCongr_apply]

end L1Norm

section AndRank

variable {F : Type*} [Field F] [Fintype ι]

/-- **Exact AND-matrix rank identity** ([KnopLovettMcGuireYuan2021b]; [McGuire2026], Section 1):
over any field `F`, the matrix `M_{x, y} = g (x ∧ y)` factors as `Z * diag(α) * Zᵀ`, where the
subset-zeta matrix `Z_{x, S} = x_S` is inverted by the subset-Möbius matrix. Hence
`rank M = |{S : α_S ≠ 0}|`. -/
theorem rank_andMatrix_eq (g : (ι → Bool) → F) :
    (Matrix.of fun x y : ι → Bool => g (fun i => x i && y i)).rank = #(monomialSupport g) := by
  classical
  let Z : Matrix (ι → Bool) (Finset ι) F := Matrix.of fun x S => monomial F S x
  let D : Matrix (Finset ι) (Finset ι) F := Matrix.diagonal (monomialCoeff g)
  let M : Matrix (Finset ι) (ι → Bool) F := Matrix.of fun S x =>
    if supportEquiv x ⊆ S then ((-1 : ℤ) ^ (#S - #(supportEquiv x)) : F) else 0
  have hMZ : M * Z = 1 := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, M, Z]
    have hsum : ∑ x : ι → Bool,
        (if supportEquiv x ⊆ S then ((-1 : ℤ) ^ (#S - #(supportEquiv x)) : F) else 0) *
          monomial F T x =
        ∑ U ∈ S.powerset, (-1 : ℤ) ^ (#S - #U) • monomial F T (fun i => decide (i ∈ U)) := by
      rw [Fintype.sum_equiv supportEquiv _ (fun U : Finset ι =>
        (if U ⊆ S then ((-1 : ℤ) ^ (#S - #U) : F) else 0) *
          monomial F T (fun i => decide (i ∈ U))) (fun x => by
            congr 2
            exact (supportEquiv.left_inv x).symm)]
      rw [← sum_filter_add_sum_filter_not univ (fun U : Finset ι => U ⊆ S)]
      have hzero : ∑ U ∈ univ.filter (fun U : Finset ι => ¬ U ⊆ S),
          (if U ⊆ S then ((-1 : ℤ) ^ (#S - #U) : F) else 0) *
            monomial F T (fun i => decide (i ∈ U)) = 0 :=
        sum_eq_zero fun U hU => by rw [ite_eq_right (mem_filter.mp hU).2, zero_mul]
      rw [hzero, add_zero]
      have hfilt : univ.filter (fun U : Finset ι => U ⊆ S) = S.powerset := by
        ext U; simp
      rw [hfilt]
      refine sum_congr rfl fun U hU => ?_
      rw [ite_eq_left (mem_powerset.mp hU), zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hsum]
    change subsetMobius (fun U => monomial F T fun i => decide (i ∈ U)) S = _
    rw [subsetMobius_monomial]
    exact if_congr eq_comm rfl rfl
  have hZM : Zᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, hMZ, Matrix.transpose_one]
  have hmat : Matrix.of (fun x y : ι → Bool => g (fun i => x i && y i)) = Z * D * Zᵀ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Z, D]
    rw [eq_sum_monomialCoeff_mul_monomial g (fun i => x i && y i)]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_eq_single S (fun S' _ hne => by rw [ite_eq_right hne, mul_zero])
      (fun h => absurd (mem_univ S) h), ite_eq_left rfl]
    have hprod : monomial F S (fun i => x i && y i) = monomial F S x * monomial F S y := by
      simp only [monomial_apply, Bool.and_eq_true, forall_and]
      split_ifs <;> simp_all
    rw [hprod]
    ring
  have hD : M * Matrix.of (fun x y : ι → Bool => g (fun i => x i && y i)) * Mᵀ = D := by
    rw [hmat, Matrix.mul_assoc M (Z * D * Zᵀ) Mᵀ, Matrix.mul_assoc (Z * D) Zᵀ Mᵀ, hZM,
      Matrix.mul_one, ← Matrix.mul_assoc M Z D, hMZ, Matrix.one_mul]
  have hle₁ : (Matrix.of fun x y : ι → Bool => g (fun i => x i && y i)).rank ≤ D.rank := by
    rw [hmat]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle₂ : D.rank ≤ (Matrix.of fun x y : ι → Bool => g (fun i => x i && y i)).rank := by
    rw [← hD]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrD : D.rank = #(monomialSupport g) := by
    rw [Matrix.rank_diagonal, monomialSupport, Fintype.card_subtype]
  exact (le_antisymm hle₁ hle₂).trans hrD

end AndRank

end BasicProperties

end Cslib.BitString
