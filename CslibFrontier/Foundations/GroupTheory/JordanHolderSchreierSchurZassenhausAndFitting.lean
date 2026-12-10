/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.JordanHolder

import Mathlib.Tactic.TypeStar

/-!
# Zassenhaus Butterfly, Schreier–Jordan–Hölder, Schur–Zassenhaus, and Fitting Theory

characterization of `NC¹`, solvable vs. non-solvable group-program separations, and group-theoretic
structure theorems).

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of three classical pillars of finite and infinite group
structure, built directly atop Mathlib's `RelSeries`, `JordanHolderLattice` /
`CompositionSeries.jordan_holder`, `Subgroup.Characteristic`, `Subgroup.IsComplement'`,
`Subgroup.lowerCentralSeries`, and `Sylow`:

1. **H. Zassenhaus's (1934) Butterfly Lemma, O. Schreier's (1928) Subnormal Refinement, and
   C. Jordan (1869) / O. Hölder's (1889) Composition-Series Uniqueness:**
   - Normality and Dedekind intersection laws (`zassenhaus_butterfly_normal_left`,
     `zassenhaus_butterfly_normal_right`, `zassenhaus_butterfly_inf_left`,
     `zassenhaus_butterfly_inf_right`, `zassenhaus_butterfly_normal_inf`), explicit fourth
     isomorphism `zassenhausButterflyEquiv` (deriving normality internally) with evaluation
     formula `zassenhausButterflyEquiv_apply`.
   - `SubnormalChain` backed directly by Mathlib's `RelSeries (subnormalRel G)` with
     `Subgroup.subgroupOf` quotients, Schreier refinement `schreier_subnormal_refinement`, scoped
     `JordanHolderLattice (Subgroup G)` routing `jordan_holder_uniqueness` through Mathlib's
     `CompositionSeries.jordan_holder` + `JordanHolderLattice.Iso.rel` +
     `QuotientGroup.quotientInfEquivProdNormalizerQuotient`, composition existence and order-product
     factorization (`exists_composition_subnormalChain`, `subnormalChain_card_prod`,
     `SubnormalChain.length_eq_zero_iff_subsingleton`,
     `exists_composition_subnormalChain_of_isSimpleGroup`), and the prime-cyclic composition-factor
     characterizations of `Group.IsSolvable` (`isSolvable_iff_forall_composition_prime_cyclic`,
     `isSolvable_iff_exists_composition_prime_cyclic`).
2. **I. Schur (1904) and H. Zassenhaus's (1937) Two-Sided Complement Conjugacy:**
   - Unconditional (no `[Finite G]`) `N`-conjugacy of complements under
     `Nat.Coprime (Nat.card N) N.index` and `Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N)` without
     Feit–Thompson (`schur_zassenhaus_conjugate`).
3. **H. Fitting's (1938) Theorem, `O_p(G)` Sylow Cores, and Solvable Self-Centralizer:**
   - Sharp class-`(c + d)` normal nilpotent join (`fitting_sup_lowerCentralSeries_eq_bot`,
     `fitting_sup_isNilpotent`) via Mathlib's `Subgroup.lowerCentralSeries` and
     `Subgroup.top_subtype_lowerCentralSeries`.
   - Characteristic Fitting subgroup `fittingSubgrp G` (`instCharacteristicFittingSubgrp`,
     `fittingSubgrp_isNilpotent`, `le_fittingSubgrp_iff_isNilpotent`), unconditional characteristic
     Sylow `p`-core `sylowPCore p G` (`instCharacteristicSylowPCore`, `sylowPCore_isPGroup`,
     `sylowPCore_isNilpotent`, `le_sylowPCore_of_normal_isPGroup`,
     `fittingSubgrp_eq_iSup_sylowPCore`, `sylowPCore_inf_eq_bot`, `sylowPCore_commute`), Fitting's
     solvable self-centralizer theorem (`fitting_centralizer_le_of_isSolvable`), and the general
     simple non-solvable sharpness theorem (`fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable`,
     `centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable`).

## Main definitions

* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhausButterflyEquiv`: butterfly `MulEquiv`.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.subnormalRel`,
  `SubnormalChain`, `SubnormalChain.factor`, `SubnormalChain.IsRefinement`,
  `SubnormalChain.IsEquivalent`, `SubnormalChain.IsComposition`: `RelSeries`-backed subnormal and
  composition chains.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fittingSubgrp`, `sylowPCore`.

## Main results

* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.zassenhaus_butterfly_normal_left`,
  `zassenhaus_butterfly_normal_right`, `zassenhaus_butterfly_inf_left`,
  `zassenhaus_butterfly_inf_right`, `zassenhaus_butterfly_normal_inf`,
  `zassenhausButterflyEquiv_apply`, `schreier_subnormal_refinement`, `jordan_holder_uniqueness`,
  `exists_composition_subnormalChain`, `subnormalChain_card_prod`,
  `SubnormalChain.length_eq_zero_iff_subsingleton`,
  `exists_composition_subnormalChain_of_isSimpleGroup`,
  `isSolvable_iff_forall_composition_prime_cyclic`,
  `isSolvable_iff_exists_composition_prime_cyclic`.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.schur_zassenhaus_conjugate`.
* `Cslib.GroupTheory.JordanHolderAndSchurZassenhaus.fitting_sup_lowerCentralSeries_eq_bot`,
  `fitting_sup_isNilpotent`, `fittingSubgrp_isNilpotent`, `le_fittingSubgrp_iff_isNilpotent`,
  `sylowPCore_isPGroup`, `sylowPCore_isNilpotent`, `le_sylowPCore_of_normal_isPGroup`,
  `fittingSubgrp_eq_iSup_sylowPCore`, `sylowPCore_inf_eq_bot`, `sylowPCore_commute`,
  `fitting_centralizer_le_of_isSolvable`,
  `fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable`,
  `centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.JordanHolderAndSchurZassenhaus

open scoped BigOperators Pointwise

universe u

/-! ### 1. Zassenhaus (1934) butterfly lemma, Schreier (1928) refinement, & Jordan–Hölder -/

private theorem conj_mem_of_subgroupOf_normal {G : Type u} [Group G] {A₀ A : Subgroup G}
    [hAN : (A₀.subgroupOf A).Normal] (hA : A₀ ≤ A) {x a : G} (hx : x ∈ A) (ha : a ∈ A₀) :
    x * a * x⁻¹ ∈ A₀ := by
  have hmem : (⟨a, hA ha⟩ : A) ∈ A₀.subgroupOf A := ha
  exact hAN.conj_mem ⟨a, hA ha⟩ hmem ⟨x, hx⟩

private theorem le_normalizer_of_subgroupOf_normal {G : Type u} [Group G] {A₀ A B : Subgroup G}
    [hAN : (A₀.subgroupOf A).Normal] (hA : A₀ ≤ A) (hBA : B ≤ A) :
    B ≤ Subgroup.normalizer (A₀ : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro a
  constructor
  · intro ha
    exact conj_mem_of_subgroupOf_normal hA (hBA hx) ha
  · intro ha
    have hconj := conj_mem_of_subgroupOf_normal hA (A.inv_mem (hBA hx)) ha
    have hEq : x⁻¹ * (x * a * x⁻¹) * (x⁻¹)⁻¹ = a := by group
    rwa [hEq] at hconj

private theorem mem_sup_iff_exists_mul {G : Type u} [Group G] {N H : Subgroup G}
    (hLE : H ≤ Subgroup.normalizer (N : Set G)) (g : G) :
    g ∈ N ⊔ H ↔ ∃ a ∈ N, ∃ x ∈ H, g = a * x := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left N H hLE, Set.mem_mul]
  exact ⟨fun ⟨a, ha, x, hx, hEq⟩ => ⟨a, ha, x, hx, hEq.symm⟩,
    fun ⟨a, ha, x, hx, hEq⟩ => ⟨a, ha, x, hx, hEq.symm⟩⟩

/-- **Zassenhaus Butterfly Lemma (left normality)**: if `A₀ ⊴ A` and `B₀ ⊴ B`, then
`A₀ ⊔ (A ⊓ B₀)` is normal in `A₀ ⊔ (A ⊓ B)`. -/
theorem zassenhaus_butterfly_normal_left {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    ((A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))).Normal := by
  have hp := mem_sup_iff_exists_mul
    (le_normalizer_of_subgroupOf_normal hA (inf_le_left : A ⊓ B ≤ A))
  have hp0 := mem_sup_iff_exists_mul
    (le_normalizer_of_subgroupOf_normal hA (inf_le_left : A ⊓ B₀ ≤ A))
  constructor
  rintro ⟨u, hu⟩ hu0 ⟨g, hg⟩
  change g * u * g⁻¹ ∈ A₀ ⊔ (A ⊓ B₀)
  obtain ⟨a, ha, x, hx, rfl⟩ := (hp g).mp hg
  obtain ⟨a', ha', y, hy, rfl⟩ := (hp0 u).mp hu0
  have hx_a' : x * a' * x⁻¹ ∈ A₀ := conj_mem_of_subgroupOf_normal hA hx.left ha'
  have hx_y : x * y * x⁻¹ ∈ A ⊓ B₀ :=
    ⟨A.mul_mem (A.mul_mem hx.left hy.left) (A.inv_mem hx.left),
      conj_mem_of_subgroupOf_normal hB hx.right hy.right⟩
  have hstep1 : x * (a' * y) * x⁻¹ ∈ A₀ ⊔ (A ⊓ B₀) := by
    have : x * (a' * y) * x⁻¹ = (x * a' * x⁻¹) * (x * y * x⁻¹) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hx_a') (Subgroup.mem_sup_right hx_y)
  obtain ⟨a'', ha'', y', hy', hstep1_eq⟩ := (hp0 _).mp hstep1
  have hy'_a : y' * a⁻¹ * y'⁻¹ ∈ A₀ := conj_mem_of_subgroupOf_normal hA hy'.left (A₀.inv_mem ha)
  have hfinal : a * x * (a' * y) * (a * x)⁻¹ = (a * a'' * (y' * a⁻¹ * y'⁻¹)) * y' := by
    have : a * x * (a' * y) * (a * x)⁻¹ = a * (x * (a' * y) * x⁻¹) * a⁻¹ := by group
    rw [this, hstep1_eq]
    group
  rw [hfinal]
  exact Subgroup.mul_mem _
    (Subgroup.mem_sup_left (A₀.mul_mem (A₀.mul_mem ha ha'') hy'_a))
    (Subgroup.mem_sup_right hy')

/-- **Zassenhaus Butterfly Lemma (right normality)**: if `A₀ ⊴ A` and `B₀ ⊴ B`, then
`B₀ ⊔ (A₀ ⊓ B)` is normal in `B₀ ⊔ (A ⊓ B)`. -/
theorem zassenhaus_butterfly_normal_right {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    ((B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))).Normal := by
  rw [inf_comm A₀ B, inf_comm A B]
  exact zassenhaus_butterfly_normal_left B₀ B A₀ A hB hA

/-- **Zassenhaus Butterfly Lemma (left Dedekind intersection)**:
`(A ⊓ B) ⊓ (A₀ ⊔ (A ⊓ B₀)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀)`. -/
theorem zassenhaus_butterfly_inf_left {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    (A ⊓ B) ⊓ (A₀ ⊔ (A ⊓ B₀)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀) := by
  have hp0 := mem_sup_iff_exists_mul
    (le_normalizer_of_subgroupOf_normal hA (inf_le_left : A ⊓ B₀ ≤ A))
  apply le_antisymm
  · intro z ⟨hzAB, hzSup⟩
    obtain ⟨a, ha, y, hy, rfl⟩ := (hp0 z).mp hzSup
    have haB : a ∈ B := by
      have h1 : a * y * y⁻¹ ∈ B := B.mul_mem hzAB.right (B.inv_mem (hB hy.right))
      simpa [mul_assoc] using h1
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨ha, haB⟩) (Subgroup.mem_sup_right hy)
  · refine sup_le ?_ ?_
    · exact le_inf (inf_le_inf_right B hA) (le_trans inf_le_left le_sup_left)
    · exact le_inf (inf_le_inf_left A hB) le_sup_right

/-- **Zassenhaus Butterfly Lemma (right Dedekind intersection)**:
`(A ⊓ B) ⊓ (B₀ ⊔ (A₀ ⊓ B)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀)`. -/
theorem zassenhaus_butterfly_inf_right {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hBN : (B₀.subgroupOf B).Normal]
    (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    (A ⊓ B) ⊓ (B₀ ⊔ (A₀ ⊓ B)) = (A₀ ⊓ B) ⊔ (A ⊓ B₀) := by
  rw [inf_comm A B, inf_comm A₀ B, sup_comm (B ⊓ A₀), inf_comm A B₀]
  exact zassenhaus_butterfly_inf_left B₀ B A₀ A hB hA

private theorem butterfly_hom_surj_and_ker {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
    let φ : ↥(A ⊓ B) →* ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B)) :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
    Function.Surjective φ ∧ φ.ker = ((A₀ ⊓ B) ⊔ (A ⊓ B₀)).subgroupOf (A ⊓ B) := by
  have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  intro φ
  have hprod := mem_sup_iff_exists_mul
    (le_normalizer_of_subgroupOf_normal hA (inf_le_left : A ⊓ B ≤ A))
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨a, ha, x, hx, rfl⟩ := (hprod g).mp hg
    refine ⟨⟨x, hx⟩, ?_⟩
    change (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) =
      QuotientGroup.mk ⟨a * x, hg⟩
    rw [QuotientGroup.eq]
    change x⁻¹ * (a * x) ∈ A₀ ⊔ (A ⊓ B₀)
    have hconj := conj_mem_of_subgroupOf_normal hA (A.inv_mem hx.left) ha
    rw [inv_inv, mul_assoc] at hconj
    exact Subgroup.mem_sup_left hconj
  · ext ⟨x, hx⟩
    change (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) = 1 ↔
      x ∈ (A₀ ⊓ B) ⊔ (A ⊓ B₀)
    rw [QuotientGroup.eq_one_iff]
    change x ∈ A₀ ⊔ (A ⊓ B₀) ↔ x ∈ (A₀ ⊓ B) ⊔ (A ⊓ B₀)
    rw [← zassenhaus_butterfly_inf_left A₀ A B₀ B hA hB]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.right⟩

/-- **Zassenhaus Butterfly Lemma (middle normality)**:
`(A₀ ⊓ B) ⊔ (A ⊓ B₀)` is normal in `A ⊓ B`. -/
theorem zassenhaus_butterfly_normal_inf {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    (((A₀ ⊓ B) ⊔ (A ⊓ B₀)).subgroupOf (A ⊓ B)).Normal := by
  have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  rw [← (butterfly_hom_surj_and_ker A₀ A B₀ B hA hB).right]
  exact MonoidHom.normal_ker _

/-- **Zassenhaus Butterfly Isomorphism**: explicit `MulEquiv` between
`(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀))` and `(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B))`, deriving both
quotient normality instances internally. -/
noncomputable def zassenhausButterflyEquiv {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
    letI := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
    (↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) ≃*
      (↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))) := by
  letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  letI := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
  let φL : ↥(A ⊓ B) →* ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B)) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  let φR : ↥(A ⊓ B) →* ↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B)) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  have hφL := butterfly_hom_surj_and_ker A₀ A B₀ B hA hB
  have hker_eq : φL.ker = φR.ker := by
    rw [hφL.right]
    ext ⟨x, hx⟩
    change x ∈ (A₀ ⊓ B) ⊔ (A ⊓ B₀) ↔
      (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))) = 1
    rw [QuotientGroup.eq_one_iff]
    change x ∈ (A₀ ⊓ B) ⊔ (A ⊓ B₀) ↔ x ∈ B₀ ⊔ (A₀ ⊓ B)
    rw [← zassenhaus_butterfly_inf_right A₀ A B₀ B hA hB]
    exact ⟨fun h => h.right, fun h => ⟨hx, h⟩⟩
  have hsurjR : Function.Surjective φR := by
    intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have hprodR := mem_sup_iff_exists_mul
      (le_normalizer_of_subgroupOf_normal hB (inf_le_right : A ⊓ B ≤ B))
    obtain ⟨b, hb, x, hx, rfl⟩ := (hprodR g).mp hg
    refine ⟨⟨x, hx⟩, ?_⟩
    change (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))) =
      QuotientGroup.mk ⟨b * x, hg⟩
    rw [QuotientGroup.eq]
    change x⁻¹ * (b * x) ∈ B₀ ⊔ (A₀ ⊓ B)
    have hconj := conj_mem_of_subgroupOf_normal hB (B.inv_mem hx.right) hb
    rw [inv_inv, mul_assoc] at hconj
    exact Subgroup.mem_sup_left hconj
  exact (QuotientGroup.quotientKerEquivOfSurjective φL hφL.left).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective φR hsurjR))

/-- Explicit evaluation formula for `zassenhausButterflyEquiv`: sends `[a * x]` to `[b * x]` for
any `a ∈ A₀`, `b ∈ B₀`, and `x ∈ A ⊓ B`. -/
theorem zassenhausButterflyEquiv_apply {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    {a b x : G} (ha : a ∈ A₀) (hb : b ∈ B₀) (hx : x ∈ A ⊓ B) :
    letI := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
    letI := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
    zassenhausButterflyEquiv A₀ A B₀ B hA hB
        (QuotientGroup.mk
          ⟨a * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hx)⟩) =
      QuotientGroup.mk
        ⟨b * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hx)⟩ := by
  have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  have := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
  have heqL : (QuotientGroup.mk
        ⟨a * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hx)⟩ :
        ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) =
      QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ := by
    rw [QuotientGroup.eq]
    change (a * x)⁻¹ * x ∈ A₀ ⊔ (A ⊓ B₀)
    have hconj := conj_mem_of_subgroupOf_normal hA (A.inv_mem hx.left) (A₀.inv_mem ha)
    have : (a * x)⁻¹ * x = x⁻¹ * a⁻¹ * x := by group
    rw [inv_inv] at hconj
    exact this ▸ Subgroup.mem_sup_left hconj
  have heqR : (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))) =
      QuotientGroup.mk
        ⟨b * x, Subgroup.mul_mem _ (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hx)⟩ := by
    rw [QuotientGroup.eq]
    change x⁻¹ * (b * x) ∈ B₀ ⊔ (A₀ ⊓ B)
    have hconj := conj_mem_of_subgroupOf_normal hB (B.inv_mem hx.right) hb
    rw [inv_inv, mul_assoc] at hconj
    exact Subgroup.mem_sup_left hconj
  rw [heqL, ← heqR]
  unfold zassenhausButterflyEquiv
  simp only [MulEquiv.trans_apply]
  have hφL := butterfly_hom_surj_and_ker A₀ A B₀ B hA hB
  let φL : ↥(A ⊓ B) →* ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B)) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective φL hφL.left).symm
      (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩) =
      QuotientGroup.mk ⟨x, hx⟩ := by
    apply (QuotientGroup.quotientKerEquivOfSurjective φL hφL.left).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [h1]
  rfl

/-- Step relation for subnormal series of subgroups: `H ≤ K` and `H.subgroupOf K` is normal
in `K`. -/
@[expose] def subnormalRel (G : Type u) [Group G] : SetRel (Subgroup G) (Subgroup G) :=
  {p | p.1 ≤ p.2 ∧ (p.1.subgroupOf p.2).Normal}

/-- A finite subnormal series `⊥ = G_0 ⊴ G_1 ⊴ ⋯ ⊴ G_n = ⊤` in a group `G`, backed directly by
Mathlib's `RelSeries`. -/
structure SubnormalChain (G : Type u) [Group G] where
  /-- Underlying Mathlib `RelSeries` for `subnormalRel G`. -/
  series : RelSeries (subnormalRel G)
  /-- The chain starts at `⊥`. -/
  head_eq_bot : series.head = ⊥
  /-- The chain ends at `⊤`. -/
  last_eq_top : series.last = ⊤

/-- Normality instance for each consecutive step of a `SubnormalChain`. -/
instance instNormalSubnormalChainStep {G : Type u} [Group G] (S : SubnormalChain G)
    (i : Fin S.series.length) :
    ((S.series i.castSucc).subgroupOf (S.series i.succ)).Normal :=
  (S.series.step i).2

/-- The `i`-th factor group `G_{i+1} ⧸ G_i.subgroupOf G_{i+1}` of a subnormal chain. -/
abbrev SubnormalChain.factor {G : Type u} [Group G] (S : SubnormalChain G)
    (i : Fin S.series.length) : Type u :=
  S.series i.succ ⧸ (S.series i.castSucc).subgroupOf (S.series i.succ)

/-- `R` refines `S` when `S.series` embeds order-preservingly into `R.series`. -/
@[expose] def SubnormalChain.IsRefinement {G : Type u} [Group G]
    (S R : SubnormalChain G) : Prop :=
  ∃ f : Fin (S.series.length + 1) → Fin (R.series.length + 1),
    StrictMono f ∧ ∀ k : Fin (S.series.length + 1), R.series (f k) = S.series k

/-- Two subnormal chains are equivalent when there is a bijection matching their factor groups up
to `MulEquiv`. -/
@[expose] def SubnormalChain.IsEquivalent {G : Type u} [Group G]
    (S T : SubnormalChain G) : Prop :=
  ∃ σ : Fin S.series.length ≃ Fin T.series.length,
    ∀ i : Fin S.series.length, Nonempty (S.factor i ≃* T.factor (σ i))

/-- A subnormal chain is a composition series when every factor group is simple. -/
@[expose] def SubnormalChain.IsComposition {G : Type u} [Group G]
    (S : SubnormalChain G) : Prop :=
  ∀ i : Fin S.series.length, IsSimpleGroup (S.factor i)

/-- **O. Schreier's (1928) Subnormal Refinement Theorem** over arbitrary groups: any two finite
subnormal chains admit equivalent refinements. -/
theorem schreier_subnormal_refinement {G : Type u} [Group G]
    (S T : SubnormalChain G) :
    ∃ S' T' : SubnormalChain G,
      S.IsRefinement S' ∧ T.IsRefinement T' ∧ S'.IsEquivalent T' := by
  have href0 : ∀ {X Y : SubnormalChain G}, X.series.length = 0 → X.IsRefinement Y :=
    fun {X Y} hX0 => ⟨fun _ => 0, fun a b hab => by omega, fun k => by
      have hk0 : k = 0 := Fin.ext (by omega)
      rw [hk0]
      exact Y.head_eq_bot.trans X.head_eq_bot.symm⟩
  by_cases hm0 : S.series.length = 0
  · exact ⟨T, T, href0 hm0, ⟨id, strictMono_id, fun _ => rfl⟩,
      ⟨Equiv.refl _, fun _ => ⟨MulEquiv.refl _⟩⟩⟩
  · by_cases hn0 : T.series.length = 0
    · exact ⟨S, S, ⟨id, strictMono_id, fun _ => rfl⟩, href0 hn0,
        ⟨Equiv.refl _, fun _ => ⟨MulEquiv.refl _⟩⟩⟩
    · set m := S.series.length
      set n := T.series.length
      have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hdiv_lt : ∀ {a b k : ℕ}, k < a * b → k / b < a := fun {a b _} hk =>
        Nat.div_lt_of_lt_mul (mul_comm a b ▸ hk)
      let buildRefineSub : ∀ (X Y : SubnormalChain G), 1 ≤ Y.series.length →
          Fin (X.series.length * Y.series.length + 1) → Subgroup G :=
        fun X Y hY k =>
          if hk : k.val < X.series.length * Y.series.length then
            X.series ⟨k.val / Y.series.length, Nat.lt_succ_of_lt (hdiv_lt hk)⟩ ⊔
            (X.series ⟨k.val / Y.series.length + 1, Nat.succ_lt_succ (hdiv_lt hk)⟩ ⊓
              Y.series ⟨k.val % Y.series.length, Nat.lt_succ_of_lt (Nat.mod_lt k.val hY)⟩)
          else ⊤
      have hbuildRefine_succ : ∀ (X Y : SubnormalChain G) (hY : 1 ≤ Y.series.length)
          (k : Fin (X.series.length * Y.series.length)),
          buildRefineSub X Y hY k.succ =
            X.series ⟨k.val / Y.series.length, Nat.lt_succ_of_lt (hdiv_lt k.isLt)⟩ ⊔
            (X.series ⟨k.val / Y.series.length + 1, Nat.succ_lt_succ (hdiv_lt k.isLt)⟩ ⊓
              Y.series ⟨k.val % Y.series.length + 1, Nat.succ_lt_succ (Nat.mod_lt k.val hY)⟩) := by
        intro X Y hY k
        set i := k.val / Y.series.length
        set j := k.val % Y.series.length
        have hi : i < X.series.length := hdiv_lt k.isLt
        have hj : j < Y.series.length := Nat.mod_lt k.val hY
        have hdiv : i * Y.series.length + j = k.val := by
          rw [mul_comm]
          exact Nat.div_add_mod k.val Y.series.length
        by_cases hlt : j + 1 < Y.series.length
        · have hk1 : k.val + 1 < X.series.length * Y.series.length := by
            have hmul_le : (i + 1) * Y.series.length ≤ X.series.length * Y.series.length :=
              Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at hmul_le
            omega
          simp only [buildRefineSub, Fin.val_succ, hk1, ↓reduceDIte]
          have hq : (k.val + 1) / Y.series.length = i := by
            rw [← hdiv, add_assoc, mul_comm i Y.series.length, Nat.mul_add_div hY,
              Nat.div_eq_of_lt hlt, add_zero]
          have hr : (k.val + 1) % Y.series.length = j + 1 := by
            rw [← hdiv, add_assoc, Nat.add_mod, Nat.mul_mod_left, zero_add,
              Nat.mod_mod, Nat.mod_eq_of_lt hlt]
          simp only [hq, hr]
          rfl
        · have hj_eq : j + 1 = Y.series.length := by omega
          have hYtop : Y.series ⟨j + 1, by omega⟩ = ⊤ :=
            (congrArg Y.series (Fin.ext hj_eq)).trans Y.last_eq_top
          have hrhs : X.series ⟨i, Nat.lt_succ_of_lt hi⟩ ⊔
              (X.series ⟨i + 1, Nat.succ_lt_succ hi⟩ ⊓ Y.series ⟨j + 1, by omega⟩) =
              X.series ⟨i + 1, Nat.succ_lt_succ hi⟩ := by
            rw [hYtop, inf_top_eq]
            exact sup_eq_right.mpr (X.series.step ⟨i, hi⟩).1
          rw [hrhs]
          have hk1_eq : k.val + 1 = (i + 1) * Y.series.length := by
            rw [Nat.add_mul, one_mul]
            omega
          by_cases hk1 : k.val + 1 < X.series.length * Y.series.length
          · simp only [buildRefineSub, Fin.val_succ, hk1, ↓reduceDIte]
            have hq : (k.val + 1) / Y.series.length = i + 1 := by
              rw [hk1_eq, Nat.mul_div_cancel _ hY]
            have hr : (k.val + 1) % Y.series.length = 0 := by
              rw [hk1_eq, Nat.mul_mod_left]
            have hYbot : Y.series ⟨(k.val + 1) % Y.series.length, by omega⟩ = ⊥ :=
              (congrArg Y.series (Fin.ext hr)).trans Y.head_eq_bot
            simp only [hq, hYbot, inf_bot_eq, sup_bot_eq]
          · simp only [buildRefineSub, Fin.val_succ, hk1, ↓reduceDIte]
            have hi1 : i + 1 = X.series.length :=
              le_antisymm hi (Nat.le_of_mul_le_mul_right (by omega) hY)
            exact ((congrArg X.series (Fin.ext hi1)).trans X.last_eq_top).symm
      let buildRefine : ∀ (X Y : SubnormalChain G),
          1 ≤ X.series.length → 1 ≤ Y.series.length → SubnormalChain G :=
        fun X Y hX hY =>
        { series :=
            { length := X.series.length * Y.series.length
              toFun := buildRefineSub X Y hY
              step := fun k => by
                set i := k.val / Y.series.length
                set j := k.val % Y.series.length
                have hi : i < X.series.length := hdiv_lt k.isLt
                have hj : j < Y.series.length := Nat.mod_lt k.val hY
                have hcast : buildRefineSub X Y hY k.castSucc =
                    X.series ⟨i, Nat.lt_succ_of_lt hi⟩ ⊔
                      (X.series ⟨i + 1, Nat.succ_lt_succ hi⟩ ⊓
                        Y.series ⟨j, Nat.lt_succ_of_lt hj⟩) := by
                  simp only [buildRefineSub, Fin.val_castSucc, k.isLt, ↓reduceDIte, i, j]
                change buildRefineSub X Y hY k.castSucc ≤ buildRefineSub X Y hY k.succ ∧
                  ((buildRefineSub X Y hY k.castSucc).subgroupOf
                    (buildRefineSub X Y hY k.succ)).Normal
                rw [hcast, hbuildRefine_succ X Y hY k]
                have : ((X.series ⟨i, Nat.lt_succ_of_lt hi⟩).subgroupOf
                    (X.series ⟨i + 1, Nat.succ_lt_succ hi⟩)).Normal := (X.series.step ⟨i, hi⟩).2
                have : ((Y.series ⟨j, Nat.lt_succ_of_lt hj⟩).subgroupOf
                    (Y.series ⟨j + 1, Nat.succ_lt_succ hj⟩)).Normal := (Y.series.step ⟨j, hj⟩).2
                exact ⟨sup_le_sup_left (inf_le_inf_left _ (Y.series.step ⟨j, hj⟩).1) _,
                  zassenhaus_butterfly_normal_left _ _ _ _
                    (X.series.step ⟨i, hi⟩).1 (Y.series.step ⟨j, hj⟩).1⟩ }
          head_eq_bot := by
            have h0 : 0 < X.series.length * Y.series.length := Nat.mul_pos hX hY
            change buildRefineSub X Y hY 0 = ⊥
            simp only [buildRefineSub, Fin.val_zero, h0, ↓reduceDIte, Nat.zero_div, Nat.zero_mod]
            have hX0 : X.series ⟨0, by omega⟩ = ⊥ := X.head_eq_bot
            have hY0 : Y.series ⟨0, by omega⟩ = ⊥ := Y.head_eq_bot
            rw [hY0, inf_bot_eq, sup_bot_eq, hX0]
          last_eq_top := by
            change buildRefineSub X Y hY (Fin.last _) = ⊤
            simp only [buildRefineSub, Fin.val_last, lt_irrefl, ↓reduceDIte] }
      let S' := buildRefine S T hm hn
      let T' := buildRefine T S hn hm
      have hRef : ∀ (X Y : SubnormalChain G) (hX : 1 ≤ X.series.length) (hY : 1 ≤ Y.series.length),
          X.IsRefinement (buildRefine X Y hX hY) := fun X Y _ hY => by
        refine ⟨fun r => ⟨r.val * Y.series.length, Nat.lt_succ_of_le
            (Nat.mul_le_mul_right Y.series.length (Nat.le_of_lt_succ r.isLt))⟩,
          fun _ _ hab => Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right hab hY), fun r => ?_⟩
        by_cases hr : r.val < X.series.length
        · have hmul : r.val * Y.series.length < X.series.length * Y.series.length :=
            Nat.mul_lt_mul_of_pos_right hr hY
          change buildRefineSub X Y hY ⟨r.val * Y.series.length, _⟩ = X.series r
          simp only [buildRefineSub, hmul, ↓reduceDIte, Nat.mul_div_cancel _ hY,
            Nat.mul_mod_left]
          have hY0 : Y.series ⟨0, by omega⟩ = ⊥ := Y.head_eq_bot
          rw [hY0, inf_bot_eq, sup_bot_eq]
        · have hr_eq : r.val = X.series.length := by omega
          have hmul : ¬ r.val * Y.series.length < X.series.length * Y.series.length := by
            rw [hr_eq]
            exact lt_irrefl _
          change buildRefineSub X Y hY ⟨r.val * Y.series.length, _⟩ = X.series r
          simp only [buildRefineSub, hmul, ↓reduceDIte]
          exact ((congrArg X.series (Fin.ext hr_eq)).trans X.last_eq_top).symm
      have hEquiv : S'.IsEquivalent T' := by
        let σ : Fin S'.series.length ≃ Fin T'.series.length :=
          finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv)
        refine ⟨σ, fun k => ?_⟩
        set i := k.val / n
        set j := k.val % n
        have hi : i < m := hdiv_lt k.isLt
        have hj : j < n := Nat.mod_lt k.val hn
        have hσ_val : (σ k).val = j * m + i := by
          change i + m * j = j * m + i
          rw [add_comm, mul_comm]
        have hσ_div : (σ k).val / m = j := by
          rw [hσ_val, mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]
        have hσ_mod : (σ k).val % m = i := by
          rw [hσ_val, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
        let A₀ := S.series ⟨i, Nat.lt_succ_of_lt hi⟩
        let A := S.series ⟨i + 1, Nat.succ_lt_succ hi⟩
        let B₀ := T.series ⟨j, Nat.lt_succ_of_lt hj⟩
        let B := T.series ⟨j + 1, Nat.succ_lt_succ hj⟩
        have hA : A₀ ≤ A := (S.series.step ⟨i, hi⟩).1
        have hB : B₀ ≤ B := (T.series.step ⟨j, hj⟩).1
        have : (A₀.subgroupOf A).Normal := (S.series.step ⟨i, hi⟩).2
        have : (B₀.subgroupOf B).Normal := (T.series.step ⟨j, hj⟩).2
        have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
        have := zassenhaus_butterfly_normal_right A₀ A B₀ B hA hB
        have hklt : k.val < S.series.length * T.series.length := k.isLt
        have hσlt : (σ k).val < T.series.length * S.series.length := (σ k).isLt
        have hS0 : S'.series k.castSucc = A₀ ⊔ (A ⊓ B₀) := by
          change buildRefineSub S T hn k.castSucc = _
          simp only [buildRefineSub, Fin.val_castSucc, hklt, ↓reduceDIte, A₀, A, B₀, i, j, n]
        have hS1 : S'.series k.succ = A₀ ⊔ (A ⊓ B) := hbuildRefine_succ S T hn k
        have hT0 : T'.series (σ k).castSucc = B₀ ⊔ (A₀ ⊓ B) := by
          change buildRefineSub T S hm (σ k).castSucc = _
          simp only [buildRefineSub, Fin.val_castSucc, hσlt, ↓reduceDIte, hσ_div, hσ_mod,
            B₀, B, A₀, m]
          rw [inf_comm B A₀]
        have hT1 : T'.series (σ k).succ = B₀ ⊔ (A ⊓ B) := by
          change buildRefineSub T S hm (σ k).succ = _
          rw [hbuildRefine_succ T S hm (σ k)]
          simp only [hσ_div, hσ_mod, B₀, B, A, m]
          rw [inf_comm B A]
        have := (S'.series.step k).2
        have := (T'.series.step (σ k)).2
        exact ⟨(QuotientGroup.equivQuotientSubgroupOfOfEq hS0 hS1).trans
          ((zassenhausButterflyEquiv A₀ A B₀ B hA hB).trans
            (QuotientGroup.equivQuotientSubgroupOfOfEq hT0.symm hT1.symm))⟩
      exact ⟨S', T', hRef S T hm hn, hRef T S hn hm, hEquiv⟩

/-! ### Scoped `JordanHolderLattice (Subgroup G)` routing Jordan–Hölder through Mathlib -/

private theorem secondIso_inf_sup {G : Type u} [Group G] (H₁ H₂ : Subgroup G)
    [hN2 : (H₂.subgroupOf (H₁ ⊔ H₂)).Normal] :
    ∃ (_ : ((H₁ ⊓ H₂).subgroupOf H₁).Normal),
      Nonempty ((H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) ≃*
        ((H₁ ⊔ H₂ : Subgroup G) ⧸ H₂.subgroupOf (H₁ ⊔ H₂))) := by
  have hLE : H₁ ≤ Subgroup.normalizer (H₂ : Set G) :=
    le_normalizer_of_subgroupOf_normal le_sup_right le_sup_left
  have := Subgroup.normal_subgroupOf_of_le_normalizer hLE
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hLE
  have hsubEq : (H₁ ⊓ H₂).subgroupOf H₁ = H₂.subgroupOf H₁ := by
    ext ⟨x, hx⟩
    simp [Subgroup.mem_subgroupOf]
  have hNinf : ((H₁ ⊓ H₂).subgroupOf H₁).Normal := hsubEq ▸ inferInstance
  exact ⟨hNinf, ⟨(QuotientGroup.quotientMulEquivOfEq hsubEq).trans
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient H₁ H₂ hLE)⟩⟩

/-- Scoped `JordanHolderLattice (Subgroup G)` instance with `IsMaximal H K` meaning `H` is a
maximal normal subgroup of `K` (i.e., `H ≤ K`, `(H.subgroupOf K).Normal`, and
`IsSimpleGroup (K ⧸ H.subgroupOf K)`). Scoped to avoid a `[CommGroup]` diamond with Mathlib's
`IsWeakLowerModularLattice` instance. -/
scoped instance instJordanHolderLatticeSubgroup (G : Type u) [Group G] :
    JordanHolderLattice (Subgroup G) where
  IsMaximal H K :=
    H ≤ K ∧ ∃ (_ : (H.subgroupOf K).Normal), IsSimpleGroup (K ⧸ H.subgroupOf K)
  lt_of_isMaximal := fun {H K} ⟨hHK, hN, hSimp⟩ => by
    refine lt_of_le_of_ne hHK fun hEq => ?_
    subst hEq
    have hsub : Subsingleton (H ⧸ H.subgroupOf H) :=
      Subgroup.subgroupOf_self H ▸ QuotientGroup.subsingleton_quotient_top
    exact not_subsingleton (H ⧸ H.subgroupOf H) hsub
  sup_eq_of_isMaximal := fun {H₁ H₂ K} ⟨h1K, hN1, hS1⟩ ⟨h2K, hN2, hS2⟩ hne => by
    have hbot_le : ∀ {A B : Subgroup G} [(A.subgroupOf K).Normal], B ≤ K →
        (B.subgroupOf K).map (QuotientGroup.mk' (A.subgroupOf K)) = ⊥ → B ≤ A :=
      fun {A B} _ hBK hbot x hxB => by
        have hq : QuotientGroup.mk' (A.subgroupOf K) ⟨x, hBK hxB⟩ ∈
            (B.subgroupOf K).map (QuotientGroup.mk' (A.subgroupOf K)) := ⟨⟨x, hBK hxB⟩, hxB, rfl⟩
        rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
        exact hq
    have htop_le : ∀ {A B : Subgroup G} [(A.subgroupOf K).Normal],
        (B.subgroupOf K).map (QuotientGroup.mk' (A.subgroupOf K)) = ⊤ → K ≤ A ⊔ B :=
      fun {A B} _ htop x hxK => by
        obtain ⟨⟨y, hyK⟩, hyB, hEq⟩ :=
          htop ▸ Subgroup.mem_top (QuotientGroup.mk' (A.subgroupOf K) ⟨x, hxK⟩)
        have hdiff : y⁻¹ * x ∈ A := (QuotientGroup.eq (s := A.subgroupOf K)).mp hEq
        have hx : x = y * (y⁻¹ * x) := by group
        rw [hx]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hyB) (Subgroup.mem_sup_left hdiff)
    apply le_antisymm (sup_le h1K h2K)
    have := hN2.map _ (QuotientGroup.mk'_surjective (H₁.subgroupOf K))
    rcases hS1.eq_bot_or_eq_top_of_normal
        ((H₂.subgroupOf K).map (QuotientGroup.mk' (H₁.subgroupOf K))) with hbot | htop
    · exfalso
      have h2le1 : H₂ ≤ H₁ := hbot_le h2K hbot
      have := hN1.map _ (QuotientGroup.mk'_surjective (H₂.subgroupOf K))
      rcases hS2.eq_bot_or_eq_top_of_normal
          ((H₁.subgroupOf K).map (QuotientGroup.mk' (H₂.subgroupOf K))) with hbot' | htop'
      · exact hne (le_antisymm (hbot_le h1K hbot') h2le1)
      · have h1eqK : H₁ = K := le_antisymm h1K ((htop_le htop').trans (sup_le h2le1 le_rfl))
        have hsub : Subsingleton (K ⧸ H₁.subgroupOf K) := by
          rw [h1eqK, Subgroup.subgroupOf_self]
          exact QuotientGroup.subsingleton_quotient_top
        exact not_subsingleton (K ⧸ H₁.subgroupOf K) hsub
    · exact htop_le htop
  isMaximal_inf_left_of_isMaximal_sup := fun {H₁ H₂} _ ⟨_, hN2, hS2⟩ => by
    obtain ⟨hNinf, ⟨e⟩⟩ := secondIso_inf_sup H₁ H₂
    exact ⟨inf_le_left, hNinf, e.isSimpleGroup⟩

private theorem jordanHolderIso_implies_mulEquiv {G : Type u} [Group G]
    {p q : Subgroup G × Subgroup G}
    (hp : (p.1.subgroupOf p.2).Normal) (hq : (q.1.subgroupOf q.2).Normal)
    (hiso : JordanHolderLattice.Iso p q) :
    Nonempty (p.2 ⧸ p.1.subgroupOf p.2 ≃* q.2 ⧸ q.1.subgroupOf q.2) := by
  let R : Subgroup G × Subgroup G → Subgroup G × Subgroup G → Prop := fun a b =>
    (∃ (_ : (a.1.subgroupOf a.2).Normal) (_ : (b.1.subgroupOf b.2).Normal),
      Nonempty (a.2 ⧸ a.1.subgroupOf a.2 ≃* b.2 ⧸ b.1.subgroupOf b.2)) ∨ a = b
  have hR : R p q := JordanHolderLattice.Iso.rel R
    (fun {_} => Or.inr rfl)
    (fun {a b} h => by
      rcases h with ⟨ha, hb, ⟨e⟩⟩ | rfl
      · exact Or.inl ⟨hb, ha, ⟨e.symm⟩⟩
      · exact Or.inr rfl)
    (fun {a b c} hab hbc => by
      rcases hab with ⟨ha, hb1, ⟨e1⟩⟩ | rfl
      · rcases hbc with ⟨hb2, hc, ⟨e2⟩⟩ | rfl
        · cases Subsingleton.elim hb1 hb2
          exact Or.inl ⟨ha, hc, ⟨e1.trans e2⟩⟩
        · exact Or.inl ⟨ha, hb1, ⟨e1⟩⟩
      · exact hbc)
    (fun {x y} hmax => by
      rcases hmax with ⟨_, hNx, _⟩
      have hNx' : (x.subgroupOf (y ⊔ x)).Normal := sup_comm y x ▸ hNx
      obtain ⟨hNyx, ⟨e1⟩⟩ := secondIso_inf_sup y x
      have hNxy : ((x ⊓ y).subgroupOf y).Normal := inf_comm x y ▸ hNyx
      let e0 : (y ⧸ (x ⊓ y).subgroupOf y) ≃* (y ⧸ (y ⊓ x).subgroupOf y) :=
        QuotientGroup.equivQuotientSubgroupOfOfEq (inf_comm x y) rfl
      let e2 : ((y ⊔ x : Subgroup G) ⧸ x.subgroupOf (y ⊔ x)) ≃*
          ((x ⊔ y : Subgroup G) ⧸ x.subgroupOf (x ⊔ y)) :=
        QuotientGroup.equivQuotientSubgroupOfOfEq rfl (sup_comm y x)
      exact Or.inl ⟨hNx, hNxy, ⟨((e0.trans e1).trans e2).symm⟩⟩)
    hiso
  rcases hR with ⟨hp', hq', ⟨e⟩⟩ | heq
  · cases Subsingleton.elim hp hp'
    cases Subsingleton.elim hq hq'
    exact ⟨e⟩
  · cases heq
    exact ⟨MulEquiv.refl _⟩

/-- **C. Jordan (1869) and O. Hölder's (1889) Theorem** over arbitrary (finite or infinite)
groups, routed through Mathlib's `CompositionSeries.jordan_holder`: any two composition series of
`G` are equivalent. -/
theorem jordan_holder_uniqueness {G : Type u} [Group G]
    (S T : SubnormalChain G) (hS : S.IsComposition) (hT : T.IsComposition) :
    S.IsEquivalent T := by
  let s₁ : CompositionSeries (Subgroup G) :=
    { length := S.series.length
      toFun := S.series
      step := fun i => ⟨(S.series.step i).1, (S.series.step i).2, hS i⟩ }
  let s₂ : CompositionSeries (Subgroup G) :=
    { length := T.series.length
      toFun := T.series
      step := fun i => ⟨(T.series.step i).1, (T.series.step i).2, hT i⟩ }
  have hEq : s₁.Equivalent s₂ :=
    CompositionSeries.jordan_holder s₁ s₂
      (S.head_eq_bot.trans T.head_eq_bot.symm)
      (S.last_eq_top.trans T.last_eq_top.symm)
  obtain ⟨σ, hσ⟩ := hEq
  exact ⟨σ, fun i =>
    jordanHolderIso_implies_mulEquiv (S.series.step i).2 (T.series.step (σ i)).2 (hσ i)⟩

/-- Product of composition/subnormal factor orders equals `Nat.card G` (without `[Finite G]`). -/
theorem subnormalChain_card_prod {G : Type u} [Group G] (S : SubnormalChain G) :
    ∏ i : Fin S.series.length, Nat.card (S.factor i) = Nat.card G := by
  have hprefix : ∀ k : ℕ, (hk : k ≤ S.series.length) →
      ∏ i : Fin k, Nat.card (S.factor ⟨i.val, by omega⟩) =
        Nat.card (S.series ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have h0 : S.series ⟨0, by omega⟩ = ⊥ := S.head_eq_bot
      rw [h0]
      exact (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩).symm
    | succ k ih =>
      intro hk
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      let i : Fin S.series.length := ⟨k, by omega⟩
      have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup
        ((S.series i.castSucc).subgroupOf (S.series i.succ))
      have hsub : Nat.card ((S.series i.castSucc).subgroupOf (S.series i.succ)) =
          Nat.card (S.series i.castSucc) :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (S.series.step i).1).toEquiv
      rw [hsub, mul_comm] at hcard
      exact hcard.symm
  have h := hprefix S.series.length le_rfl
  have hlast : S.series ⟨S.series.length, Nat.lt_succ_self _⟩ = ⊤ := S.last_eq_top
  rw [hlast] at h
  have htop : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [htop] at h
  exact h

/-- A composition series has length `0` iff `G` is a subsingleton (without `[Finite G]`). -/
theorem SubnormalChain.length_eq_zero_iff_subsingleton {G : Type u} [Group G]
    {S : SubnormalChain G} (hS : S.IsComposition) :
    S.series.length = 0 ↔ Subsingleton G := by
  constructor
  · intro h0
    have hbt : (⊥ : Subgroup G) = ⊤ := by
      rw [← S.head_eq_bot, ← S.last_eq_top]
      exact congrArg S.series (Fin.ext h0.symm)
    refine ⟨fun a b => ?_⟩
    have ha : a = 1 := Subgroup.mem_bot.mp (hbt ▸ Subgroup.mem_top a)
    have hb : b = 1 := Subgroup.mem_bot.mp (hbt ▸ Subgroup.mem_top b)
    exact ha.trans hb.symm
  · intro hsub
    by_contra hne
    have hi : 0 < S.series.length := Nat.pos_of_ne_zero hne
    have := (hS ⟨0, hi⟩).toNontrivial
    have hsubF : Subsingleton (S.factor ⟨0, hi⟩) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨⟨x, _⟩, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨⟨y, _⟩, rfl⟩ := QuotientGroup.mk_surjective b
      exact congrArg QuotientGroup.mk (Subtype.ext (Subsingleton.elim x y))
    exact not_subsingleton (S.factor ⟨0, hi⟩) hsubF

/-- Every simple group admits a length-`1` composition series whose sole factor is isomorphic to
`G` (without `[Finite G]`). -/
theorem exists_composition_subnormalChain_of_isSimpleGroup (G : Type u) [Group G]
    [hG : IsSimpleGroup G] :
    ∃ S : SubnormalChain G, S.IsComposition ∧ S.series.length = 1 ∧
      ∀ i : Fin S.series.length, Nonempty (S.factor i ≃* G) := by
  let S : SubnormalChain G :=
    { series :=
        { length := 1
          toFun := fun k => if k.val = 0 then ⊥ else ⊤
          step := fun i => by
            fin_cases i
            exact ⟨bot_le, Subgroup.normal_bot.comap (⊤ : Subgroup G).subtype⟩ }
      head_eq_bot := rfl
      last_eq_top := rfl }
  have hker : (⊤ : Subgroup G).subtype.ker = (⊥ : Subgroup G).subgroupOf ⊤ := by
    ext ⟨x, _⟩
    simp
  have : ((⊥ : Subgroup G).subgroupOf ⊤).Normal :=
    Subgroup.normal_bot.comap (⊤ : Subgroup G).subtype
  let e : (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (⊤ : Subgroup G).subtype
        fun x => ⟨⟨x, trivial⟩, rfl⟩)
  refine ⟨S, fun i => ?_, rfl, fun i => ?_⟩
  · fin_cases i
    exact e.isSimpleGroup
  · fin_cases i
    exact ⟨e⟩

private theorem card_lt_of_ne_top {G : Type u} [Group G] [Finite G]
    {K : Subgroup G} (hne : K ≠ ⊤) : Nat.card K < Nat.card G := by
  have hnt : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hne
  have h1 : 1 < Nat.card (G ⧸ K) := Finite.one_lt_card
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hpos : 0 < Nat.card K := Nat.card_pos
  nlinarith

/-- Existence of a composition series in every finite group `G`. -/
theorem exists_composition_subnormalChain (G : Type u) [Group G] [Finite G] :
    ∃ S : SubnormalChain G, S.IsComposition := by
  classical
  have hex : ∀ m : ℕ, ∀ (H : Type u) [Group H] [Finite H], Nat.card H = m →
      ∃ S : SubnormalChain H, S.IsComposition := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro H _ _ hcard
      by_cases hsub : Subsingleton H
      · refine ⟨{
          series := RelSeries.singleton (subnormalRel H) ⊥
          head_eq_bot := rfl
          last_eq_top := Subsingleton.elim ⊥ ⊤ }, fun i => Fin.elim0 i⟩
      · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
        have hfin_sub : Finite (Subgroup H) :=
          Finite.of_injective (fun K : Subgroup H => (K : Set H)) SetLike.coe_injective
        let _ : Fintype (Subgroup H) := Fintype.ofFinite (Subgroup H)
        let properNorm : Finset (Subgroup H) :=
          Finset.univ.filter fun N : Subgroup H => N.Normal ∧ N ≠ ⊤
        have hpn_ne : properNorm.Nonempty :=
          ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.normal_bot, bot_ne_top⟩⟩
        obtain ⟨N, hN_mem, hN_max⟩ :=
          Finset.exists_max_image properNorm (fun K => Nat.card K) hpn_ne
        have hN_norm : N.Normal := (Finset.mem_filter.mp hN_mem).right.left
        have hN_ne_top : N ≠ ⊤ := (Finset.mem_filter.mp hN_mem).right.right
        have hN_lt : Nat.card N < m := hcard ▸ card_lt_of_ne_top hN_ne_top
        have hQ_simple : IsSimpleGroup (H ⧸ N) := by
          have : Nontrivial (H ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN_ne_top
          refine ⟨fun K hK => ?_⟩
          let M : Subgroup H := K.comap (QuotientGroup.mk' N)
          have hNM : N ≤ M := fun x hx => by
            change QuotientGroup.mk' N x ∈ K
            rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
            exact K.one_mem
          by_cases hMtop : M = ⊤
          · right
            ext q
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
            exact ⟨fun _ => trivial, fun _ => show x ∈ M from hMtop ▸ Subgroup.mem_top x⟩
          · left
            have hMN : M = N := (Subgroup.eq_of_le_of_card_ge hNM
              (hN_max M (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hK.comap (QuotientGroup.mk' N), hMtop⟩))).symm
            ext q
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
            change QuotientGroup.mk' N x ∈ K ↔ QuotientGroup.mk' N x = 1
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact ⟨fun h => hMN ▸ (show x ∈ M from h), fun h => hNM h⟩
        obtain ⟨SN, hSN_comp⟩ := ih (Nat.card N) hN_lt N rfl
        let f : Fin (SN.series.length + 2) → Subgroup H := fun k =>
          if hk : k.val ≤ SN.series.length then
            (SN.series ⟨k.val, Nat.lt_succ_of_le hk⟩).map N.subtype
          else ⊤
        have hf_le : ∀ {k : Fin (SN.series.length + 2)} (hk : k.val ≤ SN.series.length),
            f k = (SN.series ⟨k.val, Nat.lt_succ_of_le hk⟩).map N.subtype :=
          fun hk => dite_eq_left hk
        have hf_last_prev : f ⟨SN.series.length, by omega⟩ = N := by
          rw [hf_le le_rfl]
          have hlast : SN.series ⟨SN.series.length, Nat.lt_succ_self _⟩ = ⊤ := SN.last_eq_top
          rw [hlast, Subgroup.map_top, Subgroup.range_subtype]
        have hf_top : f (Fin.last _) = ⊤ := dite_eq_right (Nat.not_succ_le_self _)
        let S : SubnormalChain H :=
          { series :=
              { length := SN.series.length + 1
                toFun := f
                step := fun i => by
                  by_cases hi : i.val + 1 ≤ SN.series.length
                  · let i' : Fin SN.series.length := ⟨i.val, by omega⟩
                    have hi0 : i.castSucc.val ≤ SN.series.length := by
                      rw [Fin.val_castSucc]
                      omega
                    rw [hf_le hi0, hf_le hi]
                    refine ⟨Subgroup.map_mono (SN.series.step i').1, ⟨?_⟩⟩
                    rintro ⟨_, a, ha, rfl⟩ hx0 ⟨_, b, hb, rfl⟩
                    obtain ⟨a', ha', ha'eq⟩ := hx0
                    have ha0 : a ∈ SN.series i'.castSucc := (Subtype.ext ha'eq) ▸ ha'
                    exact ⟨b * a * b⁻¹, (SN.series.step i').2.conj_mem ⟨a, ha⟩ ha0 ⟨b, hb⟩, by simp⟩
                  · have hi_eq : i.val = SN.series.length := by omega
                    have h0 : f i.castSucc = N :=
                      (congrArg f (Fin.ext hi_eq)).trans hf_last_prev
                    have h1 : f i.succ = ⊤ :=
                      (congrArg f (Fin.ext (by simp [hi_eq]))).trans hf_top
                    change f i.castSucc ≤ f i.succ ∧ ((f i.castSucc).subgroupOf (f i.succ)).Normal
                    rw [h0, h1]
                    exact ⟨le_top, hN_norm.comap (⊤ : Subgroup H).subtype⟩ }
            head_eq_bot := by
              change f 0 = ⊥
              rw [hf_le (Nat.zero_le _)]
              change (SN.series ⟨0, Nat.zero_lt_succ _⟩).map N.subtype = ⊥
              have h0 : SN.series ⟨0, Nat.zero_lt_succ _⟩ = ⊥ := SN.head_eq_bot
              rw [h0, Subgroup.map_bot]
            last_eq_top := hf_top }
        refine ⟨S, fun i => ?_⟩
        have := (S.series.step i).2
        by_cases hi : i.val + 1 ≤ SN.series.length
        · let i' : Fin SN.series.length := ⟨i.val, by omega⟩
          have hi0 : i.castSucc.val ≤ SN.series.length := by
            rw [Fin.val_castSucc]
            omega
          have hS0 : S.series i.castSucc = (SN.series i'.castSucc).map N.subtype := hf_le hi0
          have hS1 : S.series i.succ = (SN.series i'.succ).map N.subtype := hf_le hi
          let e₁ : SN.series i'.succ ≃* S.series i.succ :=
            (Subgroup.equivMapOfInjective (SN.series i'.succ) N.subtype Subtype.coe_injective).trans
              (MulEquiv.subgroupCongr hS1.symm)
          have hmap : ((SN.series i'.castSucc).subgroupOf (SN.series i'.succ)).map e₁.toMonoidHom =
              (S.series i.castSucc).subgroupOf (S.series i.succ) := by
            ext ⟨x, hx⟩
            rw [Subgroup.mem_map, Subgroup.mem_subgroupOf, hS0]
            constructor
            · rintro ⟨⟨a, ha⟩, ha0, hEq⟩
              exact ⟨a, ha0, congrArg Subtype.val hEq⟩
            · rintro ⟨a, ha0, rfl⟩
              exact ⟨⟨a, (SN.series.step i').1 ha0⟩, ha0, Subtype.ext rfl⟩
          have : IsSimpleGroup (SN.factor i') := hSN_comp i'
          exact (QuotientGroup.congr _ _ e₁ hmap).symm.isSimpleGroup
        · have hi_lt : i.val < SN.series.length + 1 := i.isLt
          have hi_eq : i.val = SN.series.length := by omega
          have hS0 : S.series i.castSucc = N := (congrArg f (Fin.ext hi_eq)).trans hf_last_prev
          have hS1 : S.series i.succ = ⊤ := (congrArg f (Fin.ext (by simp [hi_eq]))).trans hf_top
          let e₁ : H ≃* S.series i.succ :=
            Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hS1.symm)
          have hmap : N.map e₁.toMonoidHom =
              (S.series i.castSucc).subgroupOf (S.series i.succ) := by
            ext ⟨x, hx⟩
            rw [Subgroup.mem_map, Subgroup.mem_subgroupOf, hS0]
            exact ⟨fun ⟨y, hy, hEq⟩ => (congrArg Subtype.val hEq) ▸ hy,
              fun hxN => ⟨x, hxN, Subtype.ext rfl⟩⟩
          exact (QuotientGroup.congr _ _ e₁ hmap).symm.isSimpleGroup
  exact hex (Nat.card G) G rfl

private theorem isCyclic_and_prime_card_of_isSimple_isSolvable {Q : Type u} [Group Q]
    [hQ : IsSimpleGroup Q] (hsolv : Group.IsSolvable Q) :
    IsCyclic Q ∧ (Nat.card Q).Prime := by
  have : IsMulCommutative Q := ⟨⟨hQ.comm_iff_isSolvable.mpr hsolv⟩⟩
  have hp : (Nat.card Q).Prime := Group.is_simple_iff_prime_card.mp hQ
  have : Fact (Nat.card Q).Prime := ⟨hp⟩
  exact ⟨isCyclic_of_prime_card rfl, hp⟩

private theorem isSolvable_of_composition_prime_cyclic {G : Type u} [Group G]
    (S : SubnormalChain G)
    (hcyc : ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime) :
    Group.IsSolvable G := by
  have hprefix : ∀ k : ℕ, (hk : k ≤ S.series.length) →
      Group.IsSolvable (S.series ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : S.series ⟨0, by omega⟩ = ⊥ := S.head_eq_bot
      rw [h0]
      exact Group.isSolvable_of_comm fun a b => Subsingleton.elim _ _
    | succ k ih =>
      intro hk
      let i : Fin S.series.length := ⟨k, by omega⟩
      have : Group.IsSolvable (S.series i.castSucc) := ih (by omega)
      have hsolvN : Group.IsSolvable ((S.series i.castSucc).subgroupOf (S.series i.succ)) :=
        Group.isSolvable_of_isSolvable_injective
          (f := (Subgroup.subgroupOfEquivOfLe (S.series.step i).1).toMonoidHom)
          (Subgroup.subgroupOfEquivOfLe (S.series.step i).1).injective
      have : IsCyclic (S.factor i) := (hcyc i).left
      have hsolvQ : Group.IsSolvable (S.factor i) :=
        Group.isSolvable_of_comm fun a b => by
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S.factor i)
          obtain ⟨n, rfl⟩ := hg a
          obtain ⟨m, rfl⟩ := hg b
          rw [← zpow_add, add_comm, zpow_add]
      exact @Group.isSolvable_of_subgroup_quotient _ _
        ((S.series i.castSucc).subgroupOf (S.series i.succ)) (S.series.step i).2 hsolvN hsolvQ
  have htopS : Group.IsSolvable (⊤ : Subgroup G) := by
    have := hprefix S.series.length le_rfl
    have hlast : S.series ⟨S.series.length, Nat.lt_succ_self _⟩ = ⊤ := S.last_eq_top
    rwa [hlast] at this
  exact Group.isSolvable_of_surjective
    (f := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom)
    Subgroup.topEquiv.surjective

/-- **Solvability via composition factors (universal form)**: a finite group `G` is solvable iff
every composition series has exclusively prime-order cyclic composition factors. -/
theorem isSolvable_iff_forall_composition_prime_cyclic (G : Type u) [Group G] [Finite G] :
    Group.IsSolvable G ↔
      ∀ S : SubnormalChain G, S.IsComposition →
        ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime := by
  constructor
  · intro _ S hS i
    have : IsSimpleGroup (S.factor i) := hS i
    exact isCyclic_and_prime_card_of_isSimple_isSolvable inferInstance
  · intro hall
    obtain ⟨S₀, hS₀⟩ := exists_composition_subnormalChain G
    exact isSolvable_of_composition_prime_cyclic S₀ (hall S₀ hS₀)

/-- **Solvability via composition factors (existential form)**: a finite group `G` is solvable iff
it admits a composition series with exclusively prime-order cyclic composition factors. -/
theorem isSolvable_iff_exists_composition_prime_cyclic (G : Type u) [Group G] [Finite G] :
    Group.IsSolvable G ↔
      ∃ S : SubnormalChain G, S.IsComposition ∧
        ∀ i : Fin S.series.length, IsCyclic (S.factor i) ∧ (Nat.card (S.factor i)).Prime := by
  constructor
  · intro hsolv
    obtain ⟨S₀, hS₀⟩ := exists_composition_subnormalChain G
    exact ⟨S₀, hS₀, (isSolvable_iff_forall_composition_prime_cyclic G).mp hsolv S₀ hS₀⟩
  · rintro ⟨S, _, hcyc⟩
    exact isSolvable_of_composition_prime_cyclic S hcyc

/-! ### 2. Schur (1904) — Zassenhaus (1937) two-sided complement conjugacy -/

private theorem isComplement'_of_normal_of_disjoint_sup {G : Type u} [Group G]
    (N H : Subgroup G) [N.Normal] (hdisj : N ⊓ H = ⊥) (hsup : N ⊔ H = ⊤) :
    N.IsComplement' H := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hdisj) ?_
  rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top]

private theorem isComplement'_mul_exists {G : Type u} [Group G]
    {N H : Subgroup G} (hcomp : N.IsComplement' H) (g : G) :
    ∃ a ∈ N, ∃ h ∈ H, g = a * h := by
  obtain ⟨⟨⟨a, ha⟩, ⟨h, hh⟩⟩, hmul⟩ := hcomp.2 g
  exact ⟨a, ha, h, hh, hmul.symm⟩

private theorem isComplement'_map_conj {G : Type u} [Group G]
    {N H : Subgroup G} [hN : N.Normal] (hcomp : N.IsComplement' H) (g : G) :
    N.IsComplement' (H.map (MulAut.conj g).toMonoidHom) := by
  have hNconj : N.map (MulAut.conj g).toMonoidHom = N := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hN.conj_mem y hy g
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, by group⟩
      have hconj := hN.conj_mem x hx g⁻¹
      simpa only [inv_inv] using hconj
  refine isComplement'_of_normal_of_disjoint_sup N _ ?_ ?_
  · apply le_antisymm ?_ bot_le
    rintro x ⟨hxN, y, hyH, rfl⟩
    have hxN' : g * y * g⁻¹ ∈ N := hxN
    have hyN : y ∈ N := by
      have : y = g⁻¹ * (g * y * g⁻¹) * g := by group
      rw [this]
      have hconj := hN.conj_mem _ hxN' g⁻¹
      simpa only [inv_inv] using hconj
    have hy1 : y = 1 := Subgroup.mem_bot.mp ((disjoint_iff.mp hcomp.disjoint) ▸ ⟨hyN, hyH⟩)
    rw [Subgroup.mem_bot]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hy1, mul_one, mul_inv_cancel]
  · rw [← hNconj, ← Subgroup.map_sup, hcomp.sup_eq_top]
    exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective

private theorem conj_by_mem_of_conj_complement {G : Type u} [Group G]
    {N H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) {g : G}
    (hconj : H₂ = H₁.map (MulAut.conj g).toMonoidHom) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  obtain ⟨a, ha, h, hh, rfl⟩ := isComplement'_mul_exists h₁ g
  refine ⟨a, ha, ?_⟩
  rw [hconj]
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨h * y * h⁻¹, H₁.mul_mem (H₁.mul_mem hh hy) (H₁.inv_mem hh), by group⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨h⁻¹ * y * h, H₁.mul_mem (H₁.mul_mem (H₁.inv_mem hh) hy) hh, by group⟩

private theorem schur_zassenhaus_abelian_conj {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [hN : N.Normal] (hab : ∀ x y : N, x * y = y * x)
    (hcop : Nat.Coprime (Nat.card N) N.index)
    {H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) (h₂ : N.IsComplement' H₂) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hab }
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let e₁ : G ⧸ N ≃* H₁ := h₁.symm.QuotientMulEquiv
  let e₂ : G ⧸ N ≃* H₂ := h₂.symm.QuotientMulEquiv
  let t₁ : G ⧸ N →* G := H₁.subtype.comp e₁.toMonoidHom
  let t₂ : G ⧸ N →* G := H₂.subtype.comp e₂.toMonoidHom
  have ht₁_mk : ∀ q : G ⧸ N, QuotientGroup.mk (t₁ q) = q := fun q => e₁.symm_apply_apply q
  have ht₂_mk : ∀ q : G ⧸ N, QuotientGroup.mk (t₂ q) = q := fun q => e₂.symm_apply_apply q
  have hz_mem : ∀ q : G ⧸ N, t₂ q * (t₁ q)⁻¹ ∈ N := fun q => by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk (t₂ q) : G ⧸ N) * (QuotientGroup.mk (t₁ q) : G ⧸ N)⁻¹ = 1
    rw [ht₂_mk, ht₁_mk, mul_inv_cancel]
  let z : G ⧸ N → N := fun q => ⟨t₂ q * (t₁ q)⁻¹, hz_mem q⟩
  let φ : G ⧸ N → N →* N := fun p =>
    { toFun := fun x => ⟨t₁ p * x.val * (t₁ p)⁻¹, hN.conj_mem x.val x.property (t₁ p)⟩
      map_one' := Subtype.ext (by simp only [OneMemClass.coe_one, mul_one, mul_inv_cancel])
      map_mul' := fun x y => Subtype.ext (by
        simp only [MulMemClass.coe_mul]
        group) }
  have hcocycle : ∀ p q : G ⧸ N, z (p * q) = z p * φ p (z q) := fun p q => by
    apply Subtype.ext
    change t₂ (p * q) * (t₁ (p * q))⁻¹ =
      (t₂ p * (t₁ p)⁻¹) * (t₁ p * (t₂ q * (t₁ q)⁻¹) * (t₁ p)⁻¹)
    rw [map_mul t₂, map_mul t₁]
    group
  let w : N := ∏ q : G ⧸ N, z q
  have hw_eq : ∀ p : G ⧸ N, z p ^ N.index * φ p w = w := fun p => by
    have hidx : N.index = Fintype.card (G ⧸ N) := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    rw [hidx, ← Finset.card_univ, ← Finset.prod_const, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ q : G ⧸ N, z p * φ p (z q)
        = ∏ q : G ⧸ N, z (p * q) := Finset.prod_congr rfl fun q _ => (hcocycle p q).symm
      _ = ∏ q : G ⧸ N, z q := Fintype.prod_equiv (Equiv.mulLeft p) _ _ fun _ => rfl
  let a : N := (powCoprime hcop).symm w
  have ha_pow : a ^ N.index = w := (powCoprime hcop).apply_symm_apply w
  have hz_coboundary : ∀ p : G ⧸ N, z p = a * (φ p a)⁻¹ := fun p => by
    apply (powCoprime hcop).injective
    change z p ^ N.index = (a * (φ p a)⁻¹) ^ N.index
    have hw_inv : z p ^ N.index = w * (φ p w)⁻¹ := eq_mul_inv_of_mul_eq (hw_eq p)
    rw [hw_inv, ← ha_pow, map_pow, mul_pow, inv_pow]
  have ht_conj : ∀ p : G ⧸ N, t₂ p = a.val * t₁ p * a.val⁻¹ := fun p => by
    have h := congrArg Subtype.val (hz_coboundary p)
    change t₂ p * (t₁ p)⁻¹ = a.val * (t₁ p * a.val * (t₁ p)⁻¹)⁻¹ at h
    calc t₂ p = (t₂ p * (t₁ p)⁻¹) * t₁ p := by group
      _ = (a.val * (t₁ p * a.val * (t₁ p)⁻¹)⁻¹) * t₁ p := by rw [h]
      _ = a.val * t₁ p * a.val⁻¹ := by group
  refine ⟨a.val, a.property, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    refine ⟨t₁ (e₂.symm ⟨x, hx⟩), (e₁ _).property, ?_⟩
    rw [← ht_conj]
    exact congrArg Subtype.val (e₂.apply_symm_apply ⟨x, hx⟩)
  · rintro ⟨y, hy, rfl⟩
    have hy_eq : t₁ (e₁.symm ⟨y, hy⟩) = y := congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
    rw [← hy_eq, ← ht_conj]
    exact (e₂ _).property

private theorem le_sup_of_map_mk'_le {G : Type u} [Group G] {N' A B : Subgroup G} [N'.Normal]
    (hmap : A.map (QuotientGroup.mk' N') ≤ B.map (QuotientGroup.mk' N')) :
    A ≤ N' ⊔ B := by
  intro h hh
  obtain ⟨b, hb, hEq⟩ := hmap ⟨h, hh, rfl⟩
  have hdiff : h * b⁻¹ ∈ N' := by
    have h1 : QuotientGroup.mk' N' (h * b⁻¹) = 1 := by
      rw [map_mul, map_inv, hEq, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h1
  have : h = (h * b⁻¹) * b := by group
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hdiff) (Subgroup.mem_sup_right hb)

private theorem schur_zassenhaus_conjugate_finite {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hsolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    {H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) (h₂ : N.IsComplement' H₂) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  have hcard_quot_lt : ∀ {H : Type u} [Group H] [Finite H] (A : Subgroup H) [A.Normal],
      A ≠ ⊥ → Nat.card (H ⧸ A) < Nat.card H := fun {H} _ _ A _ hne => by
    have hnt : Nontrivial A := by
      by_contra hsub
      have hss : Subsingleton A := not_nontrivial_iff_subsingleton.mp hsub
      exact hne (le_antisymm
        (fun x hx => Subgroup.mem_bot.mpr
          (congrArg (Subtype.val : A → H) (Subsingleton.elim ⟨x, hx⟩ (1 : A))))
        bot_le)
    have h1 : 1 < Nat.card A := Finite.one_lt_card
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    have hpos : 0 < Nat.card (H ⧸ A) := Nat.card_pos
    nlinarith
  have hsolv_map : ∀ {A B : Type u} [Group A] [Group B] {S : Subgroup A} [Group.IsSolvable S]
      (f : A →* B), Group.IsSolvable (S.map f) := fun {A B} _ _ S _ f =>
    Group.isSolvable_of_surjective
      (f := (f.comp S.subtype).codRestrict (S.map f) fun ⟨a, ha⟩ => ⟨a, ha, rfl⟩)
      fun ⟨_, a, ha, hEq⟩ => ⟨⟨a, ha⟩, Subtype.ext hEq⟩
  have hmain : ∀ m : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = m →
      ∀ (N : Subgroup G) [N.Normal], Nat.Coprime (Nat.card N) N.index →
      (Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N)) →
      ∀ {H₁ H₂ : Subgroup G}, N.IsComplement' H₁ → N.IsComplement' H₂ →
      ∃ g : G, H₂ = H₁.map (MulAut.conj g).toMonoidHom := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G _ _ hcardG N hN hcop hsolv H₁ H₂ h₁ h₂
      rcases hsolv with hsolvN | hsolvQ
      · -- Branch 1: `N` is solvable.
        by_cases hNbot : N = ⊥
        · subst hNbot
          have hH1 : H₁ = ⊤ := Subgroup.isComplement'_bot_left.mp h₁
          have hH2 : H₂ = ⊤ := Subgroup.isComplement'_bot_left.mp h₂
          exact ⟨1, by rw [hH1, hH2, Subgroup.map_top_of_surjective _ (MulAut.conj 1).surjective]⟩
        · let N' : Subgroup G := ⁅N, N⁆
          have hN'_le : N' ≤ N := Subgroup.commutator_le_self N
          have hN'_norm : N'.Normal := Subgroup.commutator_normal N N
          have hN'_ne : N' ≠ N := by
            have htop_ne : (⊤ : Subgroup N) ≠ ⊥ := fun h => hNbot <| le_antisymm
              (fun x hx => by
                have h1 : (⟨x, hx⟩ : N) = 1 :=
                  Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top (⟨x, hx⟩ : N))
                exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)) bot_le
            have hlt : ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ < ⊤ :=
              Group.IsSolvable.commutator_lt_of_ne_bot htop_ne
            intro heq
            apply hlt.ne
            apply Subgroup.map_subtype_inj.mp
            rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
            exact heq
          by_cases hN'_bot : N' = ⊥
          · have hab : ∀ x y : N, x * y = y * x := fun x y => by
              have hcomm : x.val * y.val * x.val⁻¹ * y.val⁻¹ ∈ N' :=
                Subgroup.commutator_mem_commutator x.property y.property
              rw [hN'_bot, Subgroup.mem_bot] at hcomm
              exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp hcomm)
            obtain ⟨a, _, ha_conj⟩ := schur_zassenhaus_abelian_conj N hab hcop h₁ h₂
            exact ⟨a, ha_conj⟩
          · -- Proper nontrivial `⊥ < N' < N`: descend to `G ⧸ N'`, then restrict to `N' ⊔ H₂`.
            let π := QuotientGroup.mk' N'
            have hsurjπ : Function.Surjective π := QuotientGroup.mk'_surjective N'
            have hcardQ_lt : Nat.card (G ⧸ N') < m := hcardG ▸ hcard_quot_lt N' hN'_bot
            let Nbar : Subgroup (G ⧸ N') := N.map π
            have hNbar_norm : Nbar.Normal := hN.map π hsurjπ
            have hcomp_bar : ∀ {H : Subgroup G}, N.IsComplement' H →
                Nbar.IsComplement' (H.map π) := fun {H} hH => by
              refine isComplement'_of_normal_of_disjoint_sup Nbar (H.map π) ?_ ?_
              · apply le_antisymm ?_ bot_le
                rintro q ⟨⟨a, ha, rfl⟩, ⟨h, hh, hEq⟩⟩
                have hdiff : a⁻¹ * h ∈ N' := (QuotientGroup.eq_one_iff _).mp
                  (by rw [← QuotientGroup.mk'_apply, map_mul, map_inv, hEq, inv_mul_cancel])
                have hhN : h ∈ N := by
                  have : h = a * (a⁻¹ * h) := by group
                  rw [this]
                  exact N.mul_mem ha (hN'_le hdiff)
                have hh1 : h = 1 :=
                  Subgroup.mem_bot.mp ((disjoint_iff.mp hH.disjoint) ▸ ⟨hhN, hh⟩)
                rw [Subgroup.mem_bot, ← hEq, hh1, map_one]
              · rw [← Subgroup.map_sup, hH.sup_eq_top]
                exact Subgroup.map_top_of_surjective π hsurjπ
            have h1bar : Nbar.IsComplement' (H₁.map π) := hcomp_bar h₁
            have h2bar : Nbar.IsComplement' (H₂.map π) := hcomp_bar h₂
            have hcop_bar : Nat.Coprime (Nat.card Nbar) Nbar.index := by
              have hidx : Nbar.index ∣ N.index := by
                rw [h1bar.symm.index_eq_card, h₁.symm.index_eq_card]
                exact Subgroup.card_map_dvd H₁ π
              exact (hcop.coprime_dvd_left (Subgroup.card_map_dvd N π)).coprime_dvd_right hidx
            obtain ⟨gbar, hgbar⟩ := ih (Nat.card (G ⧸ N')) hcardQ_lt (G ⧸ N') rfl
              Nbar hcop_bar (Or.inl (hsolv_map π)) h1bar h2bar
            obtain ⟨g, rfl⟩ := hsurjπ gbar
            let H₁' := H₁.map (MulAut.conj g).toMonoidHom
            have h1' : N.IsComplement' H₁' := isComplement'_map_conj h₁ g
            have hbar_eq : H₂.map π = H₁'.map π := by
              rw [hgbar]
              ext q
              simp only [H₁', Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
              constructor
              · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
                exact ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, by simp only [map_mul, map_inv]⟩
              · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
                exact ⟨π h, ⟨h, hh, rfl⟩, by simp only [map_mul, map_inv]⟩
            let K : Subgroup G := N' ⊔ H₂
            have hH1'_le_K : H₁' ≤ K := le_sup_of_map_mk'_le (le_of_eq hbar_eq.symm)
            have hK_ne_top : K ≠ ⊤ := fun hKtop => hN'_ne <| le_antisymm hN'_le fun a ha => by
              have hKprod : N'.IsComplement' H₂ :=
                isComplement'_of_normal_of_disjoint_sup N' H₂
                  (le_antisymm
                    ((inf_le_inf_right H₂ hN'_le).trans (le_of_eq (disjoint_iff.mp h₂.disjoint)))
                    bot_le) hKtop
              obtain ⟨a', ha', h, hh, hEq⟩ := isComplement'_mul_exists hKprod a
              have hhN : h ∈ N := eq_inv_mul_of_mul_eq hEq.symm ▸
                N.mul_mem (N.inv_mem (hN'_le ha')) ha
              have hh1 : h = 1 := Subgroup.mem_bot.mp ((disjoint_iff.mp h₂.disjoint) ▸ ⟨hhN, hh⟩)
              rwa [hEq, hh1, mul_one]
            have hcardK_lt : Nat.card K < m := hcardG ▸ card_lt_of_ne_top hK_ne_top
            let N'_K : Subgroup K := N'.subgroupOf K
            let H₁'_K : Subgroup K := H₁'.subgroupOf K
            let H₂_K : Subgroup K := H₂.subgroupOf K
            have hN'_K_norm : N'_K.Normal := hN'_norm.comap K.subtype
            have hcomp_K : ∀ {H : Subgroup G}, N.IsComplement' H → H ≤ K → N' ⊔ H = K →
                N'_K.IsComplement' (H.subgroupOf K) := fun {H} hH hHK hKeq => by
              refine isComplement'_of_normal_of_disjoint_sup N'_K (H.subgroupOf K) ?_ ?_
              · apply le_antisymm ?_ bot_le
                rintro ⟨x, _⟩ ⟨hxN', hxH⟩
                exact Subgroup.mem_bot.mpr (Subtype.ext
                  (Subgroup.mem_bot.mp ((disjoint_iff.mp hH.disjoint) ▸ ⟨hN'_le hxN', hxH⟩)))
              · apply Subgroup.map_subtype_inj.mp
                rw [Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype]
                change (N'.comap K.subtype).map K.subtype ⊔ (H.comap K.subtype).map K.subtype = K
                rw [Subgroup.map_comap_eq, Subgroup.map_comap_eq, Subgroup.range_subtype,
                  inf_eq_right.mpr (le_sup_left : N' ≤ K), inf_eq_right.mpr hHK, hKeq]
            have h2K : N'_K.IsComplement' H₂_K := hcomp_K h₂ le_sup_right rfl
            have h1'K : N'_K.IsComplement' H₁'_K := hcomp_K h1' hH1'_le_K
              (le_antisymm (sup_le le_sup_left hH1'_le_K)
                (sup_le le_sup_left (le_sup_of_map_mk'_le (le_of_eq hbar_eq))))
            have hcopK : Nat.Coprime (Nat.card N'_K) N'_K.index := by
              have hcardN'K : Nat.card N'_K ∣ Nat.card N := by
                rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : N' ≤ K)).toEquiv,
                  ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN'_le).toEquiv]
                exact Subgroup.card_subgroup_dvd_card (N'.subgroupOf N)
              have hidxK : N'_K.index = N.index := by
                rw [h2K.symm.index_eq_card, h₂.symm.index_eq_card]
                exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : H₂ ≤ K)).toEquiv
              rw [hidxK]
              exact hcop.coprime_dvd_left hcardN'K
            have hsolvK : Group.IsSolvable N'_K :=
              Group.isSolvable_of_isSolvable_injective
                (f := (Subgroup.inclusion hN'_le).comp
                  (Subgroup.subgroupOfEquivOfLe (le_sup_left : N' ≤ K)).toMonoidHom)
                ((Subgroup.inclusion_injective hN'_le).comp
                  (Subgroup.subgroupOfEquivOfLe _).injective)
            obtain ⟨k, hk⟩ := ih (Nat.card K) hcardK_lt K rfl N'_K hcopK (Or.inl hsolvK) h1'K h2K
            refine ⟨k.val * g, ?_⟩
            ext x
            simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            constructor
            · intro hx2
              have hx2K : (⟨x, Subgroup.mem_sup_right hx2⟩ : K) ∈ H₂_K := hx2
              rw [hk] at hx2K
              obtain ⟨⟨_, _⟩, ⟨z, hz1, rfl⟩, hyEq⟩ := hx2K
              refine ⟨z, hz1, ?_⟩
              have hval : k.val * (g * z * g⁻¹) * k.val⁻¹ = x := congrArg Subtype.val hyEq
              rw [← hval]
              group
            · rintro ⟨z, hz1, rfl⟩
              have hgz : g * z * g⁻¹ ∈ H₁' := ⟨z, hz1, rfl⟩
              have hconjK : (MulAut.conj k ⟨g * z * g⁻¹, hH1'_le_K hgz⟩ : K) ∈ H₂_K :=
                hk.symm ▸ ⟨⟨g * z * g⁻¹, hH1'_le_K hgz⟩, hgz, rfl⟩
              have hEq : (MulAut.conj k ⟨g * z * g⁻¹, hH1'_le_K hgz⟩ : K).val =
                  k.val * g * z * (k.val * g)⁻¹ := by
                change k.val * (g * z * g⁻¹) * k.val⁻¹ = _
                group
              exact hEq ▸ hconjK
      · -- Branch 2: `G ⧸ N` is solvable.
        by_cases hsubQ : Subsingleton (G ⧸ N)
        · have hNtop : N = ⊤ := QuotientGroup.subgroup_eq_top_of_subsingleton N hsubQ
          subst hNtop
          rw [Subgroup.isComplement'_top_left.mp h₁, Subgroup.isComplement'_top_left.mp h₂]
          exact ⟨1, by rw [Subgroup.map_bot]⟩
        · have hntQ : Nontrivial (G ⧸ N) := not_subsingleton_iff_nontrivial.mp hsubQ
          by_cases hsimpQ : IsSimpleGroup (G ⧸ N)
          · -- `G ⧸ N` is simple & solvable, so prime order `p`; `H₁, H₂` are Sylow `p`-subgroups.
            have hp : (Nat.card (G ⧸ N)).Prime :=
              (isCyclic_and_prime_card_of_isSimple_isSolvable hsolvQ).2
            let p := N.index
            have hp' : p.Prime := by
              change N.index.Prime
              rwa [Subgroup.index_eq_card]
            have : Fact p.Prime := ⟨hp'⟩
            have hcard1 : Nat.card H₁ = p := h₁.symm.index_eq_card.symm
            have hcard2 : Nat.card H₂ = p := h₂.symm.index_eq_card.symm
            obtain ⟨P₁, hH₁P₁⟩ := (IsPGroup.of_card (hcard1.trans (pow_one p).symm)).exists_le_sylow
            obtain ⟨P₂, hH₂P₂⟩ := (IsPGroup.of_card (hcard2.trans (pow_one p).symm)).exists_le_sylow
            have hSylow_eq : ∀ (H : Subgroup G) (P : Sylow p G), H ≤ P.toSubgroup →
                Nat.card H = p → P.toSubgroup = H := fun H P hHP hcardH => by
              obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
              have hdvdG : p ^ k ∣ Nat.card N * p := by
                rw [← hk, N.card_mul_index]
                exact Subgroup.card_subgroup_dvd_card P.toSubgroup
              have hle_p : Nat.card P.toSubgroup ≤ p :=
                hk ▸ Nat.le_of_dvd hp'.pos ((hcop.pow_right k).symm.dvd_of_dvd_mul_left hdvdG)
              exact (Subgroup.eq_of_le_of_card_ge hHP (hle_p.trans_eq hcardH.symm)).symm
            obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P₂
            refine ⟨g, ?_⟩
            have hsub_eq : (g • P₁).toSubgroup = P₂.toSubgroup := congrArg Sylow.toSubgroup hg
            rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def,
              hSylow_eq H₁ P₁ hH₁P₁ hcard1, hSylow_eq H₂ P₂ hH₂P₂ hcard2] at hsub_eq
            exact hsub_eq.symm
          · -- Composite solvable `G ⧸ N`: pick proper nontrivial normal `R ⊴ G ⧸ N`.
            have hexR : ∃ R : Subgroup (G ⧸ N), R.Normal ∧ R ≠ ⊥ ∧ R ≠ ⊤ := by
              by_contra hnone
              push Not at hnone
              exact hsimpQ ⟨fun R hR => or_iff_not_imp_left.mpr (hnone R hR)⟩
            obtain ⟨R, hR_norm, hR_ne_bot, hR_ne_top⟩ := hexR
            let πN := QuotientGroup.mk' N
            have hsurjN : Function.Surjective πN := QuotientGroup.mk'_surjective N
            let K : Subgroup G := R.comap πN
            have hK_norm : K.Normal := hR_norm.comap πN
            have hNK : N ≤ K := fun x hx => by
              change πN x ∈ R
              rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
              exact R.one_mem
            have hK_ne_top : K ≠ ⊤ := fun htop => hR_ne_top <| le_antisymm le_top fun q _ => by
              obtain ⟨g, rfl⟩ := hsurjN q
              exact show g ∈ K from htop ▸ Subgroup.mem_top g
            have hcardK_lt : Nat.card K < m := hcardG ▸ card_lt_of_ne_top hK_ne_top
            let N_K : Subgroup K := N.subgroupOf K
            let L₁_K : Subgroup K := H₁.subgroupOf K
            have hNK_norm : N_K.Normal := hN.comap K.subtype
            have hcompK : ∀ {H : Subgroup G}, N.IsComplement' H →
                N_K.IsComplement' (H.subgroupOf K) := fun {H} hH => by
              refine isComplement'_of_normal_of_disjoint_sup N_K _ ?_ ?_
              · apply le_antisymm ?_ bot_le
                rintro ⟨x, _⟩ ⟨hxN, hxH⟩
                exact Subgroup.mem_bot.mpr
                  (Subtype.ext (Subgroup.mem_bot.mp ((disjoint_iff.mp hH.disjoint) ▸ ⟨hxN, hxH⟩)))
              · apply le_antisymm le_top
                rintro ⟨x, hxK⟩ _
                obtain ⟨a, ha, h, hh, hEq⟩ := isComplement'_mul_exists hH x
                have hhK : h ∈ K := eq_inv_mul_of_mul_eq hEq.symm ▸
                  K.mul_mem (K.inv_mem (hNK ha)) hxK
                have hprod : (⟨x, hxK⟩ : K) = ⟨a, hNK ha⟩ * ⟨h, hhK⟩ := Subtype.ext hEq
                rw [hprod]
                exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hh)
            have hL1K := hcompK h₁
            have hL2K := hcompK h₂
            have hcop_NK : Nat.Coprime (Nat.card N_K) N_K.index := by
              have hcardNK : Nat.card N_K = Nat.card N :=
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv
              have hidxNK : N_K.index ∣ N.index := by
                rw [hL1K.symm.index_eq_card, h₁.symm.index_eq_card]
                exact Subgroup.card_comap_dvd_of_injective H₁ K.subtype Subtype.coe_injective
              rw [hcardNK]
              exact hcop.coprime_dvd_right hidxNK
            have hsolv_NK : Group.IsSolvable (K ⧸ N_K) := by
              have hsolvH1 : Group.IsSolvable H₁ := Group.isSolvable_of_isSolvable_injective
                (f := h₁.symm.QuotientMulEquiv.symm.toMonoidHom)
                h₁.symm.QuotientMulEquiv.symm.injective
              have hsolvL1 : Group.IsSolvable L₁_K := Group.isSolvable_of_isSolvable_injective
                (f := (K.subtype.comp L₁_K.subtype).codRestrict H₁ fun ⟨⟨_, _⟩, hx⟩ => hx)
                fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : H₁ → G) h))
              exact Group.isSolvable_of_surjective
                (f := hL1K.symm.QuotientMulEquiv.symm.toMonoidHom)
                hL1K.symm.QuotientMulEquiv.symm.surjective
            obtain ⟨x, hx⟩ := ih (Nat.card K) hcardK_lt K rfl N_K hcop_NK (Or.inr hsolv_NK)
              hL1K hL2K
            let H₁' := H₁.map (MulAut.conj x.val).toMonoidHom
            have h1' : N.IsComplement' H₁' := isComplement'_map_conj h₁ x.val
            let L : Subgroup G := H₂ ⊓ K
            have hL_eq : H₁' ⊓ K = L := by
              ext z
              constructor
              · rintro ⟨⟨w, hw1, rfl⟩, hzK⟩
                have hwK : w ∈ K := by
                  have h1 : x.val⁻¹ * (x.val * w * x.val⁻¹) * x.val = w := by group
                  rw [← h1]
                  exact K.mul_mem (K.mul_mem (K.inv_mem x.property) hzK) x.property
                have hconjK : (MulAut.conj x ⟨w, hwK⟩ : K) ∈ H₂.subgroupOf K :=
                  hx.symm ▸ ⟨⟨w, hwK⟩, hw1, rfl⟩
                exact ⟨hconjK, hzK⟩
              · rintro ⟨hz2, hzK⟩
                have hzL2 : (⟨z, hzK⟩ : K) ∈ H₂.subgroupOf K := hz2
                rw [hx] at hzL2
                obtain ⟨⟨w, _⟩, hw1, hwEq⟩ := hzL2
                exact ⟨⟨w, hw1, congrArg Subtype.val hwEq⟩, hzK⟩
            have hL_ne_bot : L ≠ ⊥ := fun hLbot => hR_ne_bot <| le_antisymm (fun q hqR => by
              obtain ⟨g, rfl⟩ := hsurjN q
              obtain ⟨a, ha, h, hh, hEq⟩ := isComplement'_mul_exists h₂ g
              have hhK : h ∈ K := eq_inv_mul_of_mul_eq hEq.symm ▸
                K.mul_mem (K.inv_mem (hNK ha)) hqR
              have hh1 : h = 1 := Subgroup.mem_bot.mp (hLbot ▸ ⟨hh, hhK⟩)
              rw [hEq, hh1, mul_one, Subgroup.mem_bot, QuotientGroup.mk'_apply,
                QuotientGroup.eq_one_iff]
              exact ha) bot_le
            let M : Subgroup G := Subgroup.normalizer (L : Set G)
            have hL_le_M : L ≤ M := Subgroup.le_normalizer
            have hH_le_M : ∀ H : Subgroup G, H ⊓ K = L → H ≤ M := fun H hHK h hh => by
              rw [Subgroup.mem_normalizer_iff]
              intro z
              simp only [← hHK, Subgroup.mem_inf]
              constructor
              · rintro ⟨hzH, hzK⟩
                exact ⟨H.mul_mem (H.mul_mem hh hzH) (H.inv_mem hh), hK_norm.conj_mem z hzK h⟩
              · rintro ⟨hzH, hzK⟩
                have h2conj : h⁻¹ * (h * z * h⁻¹) * h = z := by group
                refine ⟨h2conj ▸ H.mul_mem (H.mul_mem (H.inv_mem hh) hzH) hh, ?_⟩
                simpa only [inv_inv, h2conj] using hK_norm.conj_mem _ hzK h⁻¹
            have hH2_le_M : H₂ ≤ M := hH_le_M H₂ rfl
            have hH1'_le_M : H₁' ≤ M := hH_le_M H₁' hL_eq
            let L_M : Subgroup M := L.subgroupOf M
            have hLM_norm : L_M.Normal := Subgroup.normal_subgroupOf_of_le_normalizer le_rfl
            let πL := QuotientGroup.mk' L_M
            have hsurjL : Function.Surjective πL := QuotientGroup.mk'_surjective L_M
            have hcardMbar_lt : Nat.card (M ⧸ L_M) < m := by
              rw [← hcardG]
              have hLM_ne : L_M ≠ ⊥ := fun hbot => hL_ne_bot <| le_antisymm (fun z hz => by
                have h1 : (⟨z, hL_le_M hz⟩ : M) = 1 :=
                  Subgroup.mem_bot.mp (hbot ▸ (show (⟨z, hL_le_M hz⟩ : M) ∈ L_M from hz))
                exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)) bot_le
              exact lt_of_lt_of_le (hcard_quot_lt L_M hLM_ne)
                (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card M))
            let N_M : Subgroup M := N.subgroupOf M
            have hNM_norm : N_M.Normal := hN.comap M.subtype
            let Nbar : Subgroup (M ⧸ L_M) := N_M.map πL
            have hNbar_norm : Nbar.Normal := hNM_norm.map πL hsurjL
            let H₁'' : Subgroup (M ⧸ L_M) := (H₁'.subgroupOf M).map πL
            let H₂'' : Subgroup (M ⧸ L_M) := (H₂.subgroupOf M).map πL
            have hcomp_Mbar : ∀ {H : Subgroup G}, N.IsComplement' H → H ≤ M → L ≤ H →
                Nbar.IsComplement' ((H.subgroupOf M).map πL) := fun {H} hH hHM hLH => by
              refine isComplement'_of_normal_of_disjoint_sup Nbar _ ?_ ?_
              · apply le_antisymm ?_ bot_le
                rintro q ⟨⟨⟨a, haM⟩, haN, rfl⟩, ⟨⟨h, hhM⟩, hhH, hEq⟩⟩
                have hdiff : a⁻¹ * h ∈ L :=
                  (QuotientGroup.eq_one_iff (N := L_M) (⟨a, haM⟩⁻¹ * ⟨h, hhM⟩)).mp (by
                    change πL (⟨a, haM⟩⁻¹ * ⟨h, hhM⟩) = 1
                    rw [map_mul, map_inv, hEq, inv_mul_cancel])
                have haH : a ∈ H := by
                  have : a = h * (a⁻¹ * h)⁻¹ := by group
                  rw [this]
                  exact H.mul_mem hhH (H.inv_mem (hLH hdiff))
                have hMk : (⟨a, haM⟩ : M) = 1 := Subtype.ext
                  (Subgroup.mem_bot.mp ((disjoint_iff.mp hH.disjoint) ▸ ⟨haN, haH⟩))
                rw [Subgroup.mem_bot, hMk, map_one]
              · apply le_antisymm le_top
                intro q _
                obtain ⟨⟨g, hgM⟩, rfl⟩ := hsurjL q
                obtain ⟨a, ha, h, hh, hEq⟩ := isComplement'_mul_exists hH g
                have haM : a ∈ M := eq_mul_inv_of_mul_eq hEq.symm ▸
                  M.mul_mem hgM (M.inv_mem (hHM hh))
                have hg_prod : (⟨g, hgM⟩ : M) = ⟨a, haM⟩ * ⟨h, hHM hh⟩ := Subtype.ext hEq
                rw [hg_prod, map_mul]
                exact Subgroup.mul_mem _
                  (Subgroup.mem_sup_left ⟨⟨a, haM⟩, ha, rfl⟩)
                  (Subgroup.mem_sup_right ⟨⟨h, hHM hh⟩, hh, rfl⟩)
            have h1'' : Nbar.IsComplement' H₁'' :=
              hcomp_Mbar h1' hH1'_le_M (hL_eq ▸ inf_le_left)
            have h2'' : Nbar.IsComplement' H₂'' := hcomp_Mbar h₂ hH2_le_M inf_le_left
            have hcop_Mbar : Nat.Coprime (Nat.card Nbar) Nbar.index := by
              have hd1 : Nat.card Nbar ∣ Nat.card N :=
                (Subgroup.card_map_dvd N_M πL).trans
                  (Subgroup.card_comap_dvd_of_injective N M.subtype Subtype.coe_injective)
              have hd2 : Nbar.index ∣ N.index := by
                rw [h2''.symm.index_eq_card, h₂.symm.index_eq_card]
                exact (Subgroup.card_map_dvd (H₂.subgroupOf M) πL).trans
                  (Subgroup.card_comap_dvd_of_injective H₂ M.subtype Subtype.coe_injective)
              exact (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
            have hsolv_Mbar : Group.IsSolvable ((M ⧸ L_M) ⧸ Nbar) := by
              have hsolvH2 : Group.IsSolvable H₂ := Group.isSolvable_of_isSolvable_injective
                (f := h₂.symm.QuotientMulEquiv.symm.toMonoidHom)
                h₂.symm.QuotientMulEquiv.symm.injective
              have hsolvH2M : Group.IsSolvable (H₂.subgroupOf M) :=
                Group.isSolvable_of_isSolvable_injective
                  (f := (Subgroup.subgroupOfEquivOfLe hH2_le_M).toMonoidHom)
                  (Subgroup.subgroupOfEquivOfLe hH2_le_M).injective
              have : Group.IsSolvable H₂'' := hsolv_map πL
              exact Group.isSolvable_of_surjective
                (f := h2''.symm.QuotientMulEquiv.symm.toMonoidHom)
                h2''.symm.QuotientMulEquiv.symm.surjective
            obtain ⟨ybar, hybar⟩ := ih (Nat.card (M ⧸ L_M)) hcardMbar_lt (M ⧸ L_M) rfl
              Nbar hcop_Mbar (Or.inr hsolv_Mbar) h1'' h2''
            obtain ⟨y, rfl⟩ := hsurjL ybar
            refine ⟨y.val * x.val, ?_⟩
            have hle : H₁.map (MulAut.conj (y.val * x.val)).toMonoidHom ≤ H₂ := by
              rintro _ ⟨h, hh1, rfl⟩
              have hxH : x.val * h * x.val⁻¹ ∈ H₁' := ⟨h, hh1, rfl⟩
              let u : M := ⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩
              have hq2 : MulAut.conj (πL y) (πL u) ∈ H₂'' :=
                hybar.symm ▸ ⟨πL u, ⟨u, hxH, rfl⟩, rfl⟩
              obtain ⟨⟨h₂, hh₂M⟩, hh₂, hEq⟩ := hq2
              have hdiff : (y.val * u.val * y.val⁻¹) * h₂⁻¹ ∈ L :=
                (QuotientGroup.eq_one_iff (N := L_M) (y * u * y⁻¹ * ⟨h₂, hh₂M⟩⁻¹)).mp (by
                  rw [← QuotientGroup.mk'_apply, map_mul, map_mul, map_mul, map_inv, map_inv]
                  exact mul_inv_eq_one.mpr hEq.symm)
              have hrew : (MulAut.conj (y.val * x.val)).toMonoidHom h =
                  ((y.val * u.val * y.val⁻¹) * h₂⁻¹) * h₂ := by
                change y.val * x.val * h * (y.val * x.val)⁻¹ = _
                dsimp only [u]
                group
              exact hrew ▸ H₂.mul_mem hdiff.left hh₂
            have hcard_eq : Nat.card (H₁.map (MulAut.conj (y.val * x.val)).toMonoidHom) =
                Nat.card H₂ := by
              let φc := MulAut.conj (y.val * x.val)
              rw [← Nat.card_congr (Subgroup.equivMapOfInjective H₁ φc.toMonoidHom
                φc.injective).toEquiv, ← h₁.symm.index_eq_card, ← h₂.symm.index_eq_card]
            exact (Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge).symm
  obtain ⟨g, hg⟩ := hmain (Nat.card G) G rfl N hcop hsolv h₁ h₂
  exact conj_by_mem_of_conj_complement h₁ hg

/-- **Schur–Zassenhaus Two-Sided Conjugacy Theorem** (unconditional in finiteness): if `N ⊴ G`
satisfies `Nat.Coprime (Nat.card N) N.index` and either `N` or `G ⧸ N` is solvable, then any two
complements of `N` are conjugate by an element of `N`. -/
theorem schur_zassenhaus_conjugate {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hcop : Nat.Coprime (Nat.card N) N.index)
    (hsolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    {H₁ H₂ : Subgroup G} (h₁ : N.IsComplement' H₁) (h₂ : N.IsComplement' H₂) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  by_cases hfin : Finite G
  · exact schur_zassenhaus_conjugate_finite N hcop hsolv h₁ h₂
  · have hinf : Infinite G := not_finite_iff_infinite.mp hfin
    have hmul : Nat.card N * N.index = 0 := by
      rw [N.card_mul_index, Nat.card_eq_zero_of_infinite]
    rcases mul_eq_zero.mp hmul with hN0 | hidx0
    · rw [hN0, Nat.coprime_zero_left] at hcop
      have hNtop : N = ⊤ := Subgroup.index_eq_one.mp hcop
      subst hNtop
      rw [Subgroup.isComplement'_top_left.mp h₁, Subgroup.isComplement'_top_left.mp h₂]
      exact ⟨1, Subgroup.one_mem _, by rw [Subgroup.map_bot]⟩
    · rw [hidx0, Nat.coprime_zero_right] at hcop
      have hsub : Subsingleton N := (Nat.card_eq_one_iff_unique.mp hcop).left
      have hNbot : N = ⊥ := le_antisymm
        (fun x hx => Subgroup.mem_bot.mpr
          (congrArg (Subtype.val : N → G) (Subsingleton.elim ⟨x, hx⟩ (1 : N))))
        bot_le
      subst hNbot
      rw [Subgroup.isComplement'_bot_left.mp h₁, Subgroup.isComplement'_bot_left.mp h₂]
      exact ⟨1, Subgroup.one_mem _,
        (Subgroup.map_top_of_surjective _ (MulAut.conj 1).surjective).symm⟩

/-! ### 3. Fitting's (1938) theorem, `fittingSubgrp G`, `O_p(G)` cores, & self-centralizer -/

private theorem commutator_le_of_iSup_left {G : Type u} [Group G] {ι : Type*}
    {A : ι → Subgroup G} {B C : Subgroup G} [hC : C.Normal]
    (h : ∀ i, ⁅A i, B⁆ ≤ C) : ⁅⨆ i, A i, B⁆ ≤ C := by
  rw [Subgroup.commutator_le]
  let S : Subgroup G :=
    { carrier := {a | ∀ b ∈ B, a * b * a⁻¹ * b⁻¹ ∈ C}
      one_mem' := fun b _ => by
        rw [one_mul, inv_one, mul_one, mul_inv_cancel]
        exact C.one_mem
      mul_mem' := fun {x y} hx hy b hb => by
        have hEq : (x * y) * b * (x * y)⁻¹ * b⁻¹ =
            (x * (y * b * y⁻¹ * b⁻¹) * x⁻¹) * (x * b * x⁻¹ * b⁻¹) := by group
        rw [hEq]
        exact C.mul_mem (hC.conj_mem _ (hy b hb) x) (hx b hb)
      inv_mem' := fun {x} hx b hb => by
        have hEq : x⁻¹ * b * x⁻¹⁻¹ * b⁻¹ = x⁻¹ * (x * b * x⁻¹ * b⁻¹)⁻¹ * x := by group
        rw [hEq]
        have hconj := hC.conj_mem _ (C.inv_mem (hx b hb)) x⁻¹
        simpa only [inv_inv] using hconj }
  have hle : ⨆ i, A i ≤ S := iSup_le fun i a ha b hb =>
    h i (Subgroup.commutator_mem_commutator ha hb)
  intro a ha b hb
  exact hle ha b hb

/-- **H. Fitting's (1938) Theorem (sharp class bound)** over arbitrary groups: if normal subgroups
`H, K ⊴ G` have nilpotency classes at most `c` and `d`, then `H ⊔ K` has nilpotency class at most
`c + d`. -/
theorem fitting_sup_lowerCentralSeries_eq_bot {G : Type u} [Group G]
    (H K : Subgroup G) [hH : H.Normal] [hK : K.Normal] {c d : ℕ}
    (hc : Subgroup.lowerCentralSeries (⊤ : Subgroup H) c = ⊥)
    (hd : Subgroup.lowerCentralSeries (⊤ : Subgroup K) d = ⊥) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup ↥(H ⊔ K)) (c + d) = ⊥ := by
  let Γ : Subgroup G → ℕ → Subgroup G := fun A n =>
    match n with
    | 0 => ⊤
    | n + 1 => A.lowerCentralSeries n
  have hΓ_norm : ∀ (A : Subgroup G) [A.Normal] (n : ℕ), (Γ A n).Normal := by
    intro A hA n
    match n with
    | 0 => exact Subgroup.normal_top
    | n + 1 =>
      induction n with
      | zero => exact hA
      | succ n ih => exact Subgroup.commutator_normal (A.lowerCentralSeries n) A
  have hΓ_comm_le : ∀ (A : Subgroup G) [A.Normal] (n : ℕ), ⁅Γ A n, A⁆ ≤ Γ A (n + 1) := by
    intro A hA n
    match n with
    | 0 =>
      rw [Subgroup.commutator_le]
      intro g _ a ha
      exact A.mul_mem (hA.conj_mem a ha g) (A.inv_mem ha)
    | n + 1 => exact le_rfl
  have hΓ_anti : ∀ (A : Subgroup G) [A.Normal], Antitone (Γ A) := fun A _ =>
    antitone_nat_of_succ_le fun n => match n with
      | 0 => le_top
      | n + 1 => A.lowerCentralSeries_antitone (Nat.le_succ n)
  let M : ℕ → Subgroup G := fun n =>
    ⨆ p : {q : ℕ × ℕ // q.fst + q.snd = n + 1}, Γ H p.val.fst ⊓ Γ K p.val.snd
  have hM_norm : ∀ n : ℕ, (M n).Normal := fun n =>
    @Subgroup.iSup_normal _ _ _ _ fun p => by
      have := hΓ_norm H p.val.fst
      have := hΓ_norm K p.val.snd
      exact Subgroup.normal_inf_normal _ _
  have hM_step : ∀ n : ℕ, ⁅M n, H ⊔ K⁆ ≤ M (n + 1) := fun n => by
    have := hM_norm n
    have := hM_norm (n + 1)
    rw [Subgroup.commutator_sup_left]
    refine sup_le (commutator_le_of_iSup_left fun p => ?_) (commutator_le_of_iSup_left fun p => ?_)
    · have := hΓ_norm K p.val.snd
      exact (le_inf ((Subgroup.commutator_mono inf_le_left le_rfl).trans (hΓ_comm_le H p.val.fst))
        ((Subgroup.commutator_mono inf_le_right le_rfl).trans
          (Subgroup.commutator_le_left (Γ K p.val.snd) H))).trans
        (le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = n + 2} =>
          Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(p.val.fst + 1, p.val.snd), by omega⟩)
    · have := hΓ_norm H p.val.fst
      exact (le_inf ((Subgroup.commutator_mono inf_le_left le_rfl).trans
          (Subgroup.commutator_le_left (Γ H p.val.fst) K))
        ((Subgroup.commutator_mono inf_le_right le_rfl).trans (hΓ_comm_le K p.val.snd))).trans
        (le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = n + 2} =>
          Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(p.val.fst, p.val.snd + 1), by omega⟩)
  have hbound : ∀ n : ℕ, (H ⊔ K).lowerCentralSeries n ≤ M n := by
    intro n
    induction n with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      refine sup_le ?_ ?_
      · exact (inf_top_eq H).symm ▸ le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = 1} =>
          Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(1, 0), rfl⟩
      · exact (top_inf_eq K).symm ▸ le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = 1} =>
          Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(0, 1), rfl⟩
    | succ n ihn =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact (Subgroup.commutator_mono ihn le_rfl).trans (hM_step n)
  have hMcd : M (c + d) = ⊥ := le_antisymm (iSup_le fun p => by
    have hsum : p.val.fst + p.val.snd = c + d + 1 := p.property
    by_cases hci : c + 1 ≤ p.val.fst
    · exact (inf_le_left.trans (hΓ_anti H hci)).trans (le_of_eq (by
        change H.lowerCentralSeries c = ⊥
        rw [← Subgroup.top_subtype_lowerCentralSeries, hc, Subgroup.map_bot]))
    · exact (inf_le_right.trans (hΓ_anti K (show d + 1 ≤ p.val.snd by omega))).trans (le_of_eq (by
        change K.lowerCentralSeries d = ⊥
        rw [← Subgroup.top_subtype_lowerCentralSeries, hd, Subgroup.map_bot]))) bot_le
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.top_subtype_lowerCentralSeries, Subgroup.map_bot]
  exact le_antisymm ((hbound (c + d)).trans (le_of_eq hMcd)) bot_le

/-- **H. Fitting's (1938) Theorem**: the join `H ⊔ K` of two normal nilpotent subgroups is
nilpotent. -/
theorem fitting_sup_isNilpotent {G : Type u} [Group G]
    (H K : Subgroup G) [H.Normal] [K.Normal]
    (hHnilp : Group.IsNilpotent H) (hKnilp : Group.IsNilpotent K) :
    Group.IsNilpotent ↥(H ⊔ K) := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hHnilp
  obtain ⟨d, hd⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hKnilp
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨c + d, fitting_sup_lowerCentralSeries_eq_bot H K hc hd⟩

/-- The **Fitting subgroup** `F(G)`: join of all normal nilpotent subgroups of `G`. -/
@[expose] def fittingSubgrp (G : Type u) [Group G] : Subgroup G :=
  ⨆ H : {K : Subgroup G // K.Normal ∧ Group.IsNilpotent K}, H.val

/-- `fittingSubgrp G` is characteristic (and hence normal via `Subgroup.normal_of_characteristic`)
in every group `G`. -/
instance instCharacteristicFittingSubgrp (G : Type u) [Group G] :
    (fittingSubgrp G).Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun φ => ?_
  have hle : ∀ ψ : MulAut G, (fittingSubgrp G).map ψ.toMonoidHom ≤ fittingSubgrp G := fun ψ => by
    rw [fittingSubgrp, Subgroup.map_iSup]
    refine iSup_le fun H => ?_
    have hnorm : (H.val.map ψ.toMonoidHom).Normal :=
      H.property.left.map ψ.toMonoidHom ψ.surjective
    have hnilp : Group.IsNilpotent (H.val.map ψ.toMonoidHom) := by
      have := H.property.right
      exact Group.nilpotent_of_mulEquiv
        (Subgroup.equivMapOfInjective H.val ψ.toMonoidHom ψ.injective)
    exact le_iSup (fun K : {L : Subgroup G // L.Normal ∧ Group.IsNilpotent L} => K.val)
      ⟨H.val.map ψ.toMonoidHom, hnorm, hnilp⟩
  exact le_antisymm (hle φ) fun x hx => ⟨φ.symm x, hle φ.symm ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩

/-- In every finite group `G`, `fittingSubgrp G` is nilpotent. -/
theorem fittingSubgrp_isNilpotent (G : Type u) [Group G] [Finite G] :
    Group.IsNilpotent (fittingSubgrp G) := by
  classical
  have hfin_sub : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) :=
    Finset.univ.filter fun K : Subgroup G => K.Normal ∧ Group.IsNilpotent K
  have hsup_prop : ∀ T : Finset (Subgroup G), (∀ K ∈ T, K.Normal ∧ Group.IsNilpotent K) →
      (T.sup (id : Subgroup G → Subgroup G)).Normal ∧
        Group.IsNilpotent ↥(T.sup (id : Subgroup G → Subgroup G)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sup_empty]
      exact ⟨Subgroup.normal_bot, Group.isNilpotent_of_subsingleton⟩
    | @insert A T hAT ih =>
      intro hall
      rw [Finset.sup_insert]
      have hA := hall A (Finset.mem_insert_self A T)
      have hT := ih fun K hK => hall K (Finset.mem_insert_of_mem hK)
      have := hA.left
      have := hT.left
      exact ⟨Subgroup.sup_normal A _,
        fitting_sup_isNilpotent A (T.sup (id : Subgroup G → Subgroup G)) hA.right hT.right⟩
  have hSeq : S.sup (id : Subgroup G → Subgroup G) = fittingSubgrp G := le_antisymm
    (Finset.sup_le fun K hK => le_iSup
      (fun L : {M : Subgroup G // M.Normal ∧ Group.IsNilpotent M} => L.val)
      ⟨K, (Finset.mem_filter.mp hK).right⟩)
    (iSup_le fun H => Finset.le_sup (f := (id : Subgroup G → Subgroup G))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.property⟩))
  rw [← hSeq]
  exact (hsup_prop S fun K hK => (Finset.mem_filter.mp hK).right).right

/-- In every finite group `G`, a normal subgroup is nilpotent iff it is contained in
`fittingSubgrp G`. -/
theorem le_fittingSubgrp_iff_isNilpotent {G : Type u} [Group G] [Finite G]
    {H : Subgroup G} (hH : H.Normal) :
    Group.IsNilpotent H ↔ H ≤ fittingSubgrp G := by
  have : Group.IsNilpotent (fittingSubgrp G) := fittingSubgrp_isNilpotent G
  refine ⟨fun hHnilp =>
      le_iSup (fun L : {M : Subgroup G // M.Normal ∧ Group.IsNilpotent M} => L.val) ⟨H, hH, hHnilp⟩,
    fun hle => Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)⟩

/-- The Sylow `p`-core `O_p(G)`: intersection of all Sylow `p`-subgroups of `G`. -/
@[expose] def sylowPCore (p : ℕ) (G : Type u) [Group G] : Subgroup G :=
  ⨅ P : Sylow p G, P.toSubgroup

/-- `sylowPCore p G` is characteristic (and hence normal via `Subgroup.normal_of_characteristic`)
unconditionally in `p` and `G`. -/
instance instCharacteristicSylowPCore (p : ℕ) (G : Type u) [Group G] :
    (sylowPCore p G).Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun φ => ?_
  have hle : ∀ ψ : MulAut G, (sylowPCore p G).map ψ.toMonoidHom ≤ sylowPCore p G := fun ψ => by
    rintro _ ⟨y, hy, rfl⟩
    refine Subgroup.mem_iInf.mpr fun P => ?_
    have hyP := Subgroup.mem_iInf.mp hy (ψ.symm • P)
    rw [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hyP
    obtain ⟨z, hzP, hzEq⟩ := hyP
    have hzEq' : ψ.symm z = y := hzEq
    exact (by rw [← hzEq', ψ.apply_symm_apply] : ψ y = z).symm ▸ hzP
  exact le_antisymm (hle φ) fun x hx => ⟨φ.symm x, hle φ.symm ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩

/-- `sylowPCore p G` is a `p`-group unconditionally in `p` and `G`. -/
theorem sylowPCore_isPGroup (p : ℕ) (G : Type u) [Group G] :
    IsPGroup p (sylowPCore p G) :=
  let ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  P.isPGroup.to_le (iInf_le _ P)

/-- For prime `p` and finite `G`, `sylowPCore p G` is nilpotent. -/
theorem sylowPCore_isNilpotent (p : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    Group.IsNilpotent (sylowPCore p G) :=
  (sylowPCore_isPGroup p G).isNilpotent

/-- In a finite group `G`, `sylowPCore p G` is the unique largest normal `p`-subgroup of `G`. -/
theorem le_sylowPCore_of_normal_isPGroup {p : ℕ} {G : Type u} [Group G] [Finite G] [Fact p.Prime]
    {K : Subgroup G} (hK : K.Normal) (hKpg : IsPGroup p K) :
    K ≤ sylowPCore p G := by
  refine le_iInf fun P => ?_
  obtain ⟨Q, hKQ⟩ := hKpg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
  have hQP : Q.toSubgroup.map (MulAut.conj g).toMonoidHom = P.toSubgroup := by
    have hsub := congrArg Sylow.toSubgroup hg
    rwa [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hsub
  intro x hxK
  have hx' : g⁻¹ * x * g ∈ K := by
    simpa only [inv_inv] using hK.conj_mem x hxK g⁻¹
  have hmem : MulAut.conj g (g⁻¹ * x * g) ∈ P.toSubgroup := hQP ▸ ⟨g⁻¹ * x * g, hKQ hx', rfl⟩
  have hEq : MulAut.conj g (g⁻¹ * x * g) = x := by
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group
  rwa [hEq] at hmem

/-- In every finite group `G`, the Fitting subgroup decomposes as the join of its Sylow `p`-cores:
`fittingSubgrp G = ⨆ p, sylowPCore p G`. -/
theorem fittingSubgrp_eq_iSup_sylowPCore (G : Type u) [Group G] [Finite G] :
    fittingSubgrp G = ⨆ p : {q : ℕ // q.Prime}, sylowPCore p.val G := by
  let U : Subgroup G := ⨆ p : {q : ℕ // q.Prime}, sylowPCore p.val G
  have hU_le_F : U ≤ fittingSubgrp G := iSup_le fun p => by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact (le_fittingSubgrp_iff_isNilpotent inferInstance).mp (sylowPCore_isNilpotent p.val G)
  have hF_le_U : fittingSubgrp G ≤ U := by
    let F := fittingSubgrp G
    have : Group.IsNilpotent F := fittingSubgrp_isNilpotent G
    let U_F : Subgroup F := U.subgroupOf F
    by_contra hnot
    have hUF_ne_top : U_F ≠ ⊤ := fun htop =>
      hnot fun x hxF => show (⟨x, hxF⟩ : F) ∈ U_F from htop.symm ▸ Subgroup.mem_top _
    have hntQ : Nontrivial (F ⧸ U_F) := QuotientGroup.nontrivial_iff.mpr hUF_ne_top
    have h1Q : 1 < Nat.card (F ⧸ U_F) := Finite.one_lt_card
    let p := (Nat.card (F ⧸ U_F)).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨Q⟩ := (Sylow.nonempty : Nonempty (Sylow p F))
    have hQ_norm_F : Q.toSubgroup.Normal := inferInstance
    have hQ_norm_G : (Q.toSubgroup.map F.subtype).Normal := by
      constructor
      rintro _ ⟨a, haQ, rfl⟩ g
      have hF_norm : F.Normal := inferInstance
      let φ : MulAut F :=
        { toFun := fun x => ⟨g * x.val * g⁻¹, hF_norm.conj_mem x.val x.property g⟩
          invFun := fun x => ⟨g⁻¹ * x.val * g, by
            simpa only [inv_inv] using hF_norm.conj_mem x.val x.property g⁻¹⟩
          left_inv := fun x => Subtype.ext (by
            change g⁻¹ * (g * x.val * g⁻¹) * g = x.val
            group)
          right_inv := fun x => Subtype.ext (by
            change g * (g⁻¹ * x.val * g) * g⁻¹ = x.val
            group)
          map_mul' := fun x y => Subtype.ext (by
            change g * (x.val * y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹)
            group) }
      obtain ⟨b, hb⟩ := MulAction.exists_smul_eq F Q (φ • Q)
      have hQ_eq : (φ • Q).toSubgroup = Q.toSubgroup := by
        have h1 := congrArg Sylow.toSubgroup hb.symm
        rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h1
        rw [h1]
        ext y
        refine ⟨fun ⟨z, hz, hEq⟩ => hEq ▸ hQ_norm_F.conj_mem z hz b, fun hy =>
          ⟨b⁻¹ * y * b, by
            have hconj := hQ_norm_F.conj_mem y hy b⁻¹
            rw [inv_inv] at hconj
            exact hconj, by
            change b * (b⁻¹ * y * b) * b⁻¹ = y
            group⟩⟩
      have hmem : φ a ∈ Q.toSubgroup := by
        rw [← hQ_eq, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
        exact ⟨a, haQ, rfl⟩
      exact ⟨φ a, hmem, rfl⟩
    have hQ_le_core : Q.toSubgroup.map F.subtype ≤ sylowPCore p G :=
      le_sylowPCore_of_normal_isPGroup hQ_norm_G (Q.isPGroup.map F.subtype)
    have hQ_le_UF : Q.toSubgroup ≤ U_F := fun a haQ =>
      (le_iSup (fun q : {r : ℕ // r.Prime} => sylowPCore q.val G) ⟨p, hp⟩)
        (hQ_le_core ⟨a, haQ, rfl⟩)
    have hdvd_idx : U_F.index ∣ Q.toSubgroup.index := Subgroup.index_dvd_of_le hQ_le_UF
    rw [Subgroup.index_eq_card] at hdvd_idx
    exact Q.not_dvd_index ((Nat.minFac_dvd _).trans hdvd_idx)
  exact le_antisymm hF_le_U hU_le_F

/-- Distinct prime Sylow cores intersect trivially: `O_p(G) ⊓ O_q(G) = ⊥`. -/
theorem sylowPCore_inf_eq_bot {G : Type u} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    sylowPCore p G ⊓ sylowPCore q G = ⊥ :=
  disjoint_iff.mp ((sylowPCore_isPGroup p G).disjoint_of_coprime (sylowPCore_isPGroup q G)
    ((Nat.coprime_primes hp hq).mpr hpq))

/-- Distinct prime Sylow cores commute elementwise. -/
theorem sylowPCore_commute {G : Type u} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x y : G} (hx : x ∈ sylowPCore p G) (hy : y ∈ sylowPCore q G) :
    x * y = y * x := by
  have hbot : ⁅sylowPCore p G, sylowPCore q G⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_of_disjoint (disjoint_iff.mpr (sylowPCore_inf_eq_bot hp hq hpq))
  exact (Subgroup.mem_centralizer_iff.mp
    ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot) hx) y hy).symm

/-- **Fitting's Self-Centralizer Theorem**: in every finite solvable group `G`,
`C_G(F(G)) ≤ F(G)`. -/
theorem fitting_centralizer_le_of_isSolvable (G : Type u) [Group G] [Finite G]
    [hsolv : Group.IsSolvable G] :
    Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G := by
  classical
  let F := fittingSubgrp G
  let C := Subgroup.centralizer (F : Set G)
  have hC_norm : C.Normal := Subgroup.normal_centralizer
  by_contra hnot
  let D : ℕ → Subgroup G := fun k => (Subgroup.derivedSeries C k).map C.subtype
  have hD_zero : D 0 = C := by
    change (⊤ : Subgroup C).map C.subtype = C
    rw [Subgroup.map_top, Subgroup.range_subtype]
  have hD_succ : ∀ k : ℕ, D (k + 1) = ⁅D k, D k⁆ := fun k => Subgroup.map_commutator _ _ C.subtype
  have hD_norm : ∀ k : ℕ, (D k).Normal := by
    intro k
    induction k with
    | zero => exact hD_zero ▸ hC_norm
    | succ k _ => exact hD_succ k ▸ Subgroup.commutator_normal (D k) (D k)
  have hex_le : ∃ k : ℕ, D k ≤ F := by
    obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable C)
    refine ⟨n, ?_⟩
    change (Subgroup.derivedSeries C n).map C.subtype ≤ F
    rw [hn, Subgroup.map_bot]
    exact bot_le
  let m := Nat.find hex_le
  have hm_le : D m ≤ F := Nat.find_spec hex_le
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, hD_zero] at hm_le
    exact hnot hm_le
  let A := D (m - 1)
  have hA_comm_le : ⁅A, A⁆ ≤ F := by
    rw [← hD_succ (m - 1), show m - 1 + 1 = m by omega]
    exact hm_le
  have hA_lcs2 : Subgroup.lowerCentralSeries (⊤ : Subgroup A) 2 = ⊥ := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.top_subtype_lowerCentralSeries, Subgroup.map_bot]
    change ⁅⁅A, A⁆, A⁆ = ⊥
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact hA_comm_le.trans fun u hu a ha =>
      (Subgroup.mem_centralizer_iff.mp (Subgroup.map_subtype_le _ ha) u hu).symm
  have hA_nilp : Group.IsNilpotent A :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, hA_lcs2⟩
  exact Nat.find_min hex_le (by omega)
    ((le_fittingSubgrp_iff_isNilpotent (hD_norm (m - 1))).mp hA_nilp)

/-- **Sharpness of solvability in Fitting's theorem**: every non-solvable simple group `G`
(finite or infinite) has trivial Fitting subgroup `fittingSubgrp G = ⊥`. -/
theorem fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable (G : Type u) [Group G]
    [hG : IsSimpleGroup G] (hnsolv : ¬ Group.IsSolvable G) :
    fittingSubgrp G = ⊥ := by
  apply le_antisymm ?_ bot_le
  refine iSup_le fun H => ?_
  have : H.val.Normal := H.property.1
  rcases hG.eq_bot_or_eq_top_of_normal H.val with hbot | htop
  · exact le_of_eq hbot
  · exfalso
    have : Group.IsNilpotent (⊤ : Subgroup G) := htop ▸ H.property.2
    have : Group.IsNilpotent G := Group.isNilpotent_top.mp this
    exact hnsolv inferInstance

/-- In every non-solvable simple group `G`, the Fitting self-centralizer inclusion fails:
`¬ (Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G)`. -/
theorem centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable (G : Type u) [Group G]
    [hG : IsSimpleGroup G] (hnsolv : ¬ Group.IsSolvable G) :
    ¬ (Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G) := by
  rw [fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable G hnsolv]
  intro hle
  obtain ⟨a, b, hab⟩ := hG.toNontrivial
  have hmem : ∀ c : G, c ∈ Subgroup.centralizer ((⊥ : Subgroup G) : Set G) := fun c x hx => by
    rw [Subgroup.mem_bot.mp hx, one_mul, mul_one]
  exact hab ((Subgroup.mem_bot.mp (hle (hmem a))).trans (Subgroup.mem_bot.mp (hle (hmem b))).symm)

end Cslib.GroupTheory.JordanHolderAndSchurZassenhaus
