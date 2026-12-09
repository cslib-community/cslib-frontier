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

/-- **Zassenhaus Butterfly Lemma (middle normality)**:
`(A₀ ⊓ B) ⊔ (A ⊓ B₀)` is normal in `A ⊓ B`. -/
theorem zassenhaus_butterfly_normal_inf {G : Type u} [Group G]
    (A₀ A B₀ B : Subgroup G) [hAN : (A₀.subgroupOf A).Normal]
    [hBN : (B₀.subgroupOf B).Normal] (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    (((A₀ ⊓ B) ⊔ (A ⊓ B₀)).subgroupOf (A ⊓ B)).Normal := by
  have := zassenhaus_butterfly_normal_left A₀ A B₀ B hA hB
  have hker : ((A₀ ⊓ B) ⊔ (A ⊓ B₀)).subgroupOf (A ⊓ B) =
      ((QuotientGroup.mk' ((A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B)))).comp
        (Subgroup.inclusion (le_sup_right : A ⊓ B ≤ A₀ ⊔ (A ⊓ B)))).ker := by
    ext ⟨x, hx⟩
    change x ∈ (A₀ ⊓ B) ⊔ (A ⊓ B₀) ↔
      (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) = 1
    rw [QuotientGroup.eq_one_iff]
    change x ∈ (A₀ ⊓ B) ⊔ (A ⊓ B₀) ↔ x ∈ A₀ ⊔ (A ⊓ B₀)
    rw [← zassenhaus_butterfly_inf_left A₀ A B₀ B hA hB]
    exact ⟨fun h => h.right, fun h => ⟨hx, h⟩⟩
  rw [hker]
  exact MonoidHom.normal_ker _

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
    ext ⟨x, hx⟩
    change (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(A₀ ⊔ (A ⊓ B)) ⧸ (A₀ ⊔ (A ⊓ B₀)).subgroupOf (A₀ ⊔ (A ⊓ B))) = 1 ↔
      (QuotientGroup.mk ⟨x, Subgroup.mem_sup_right hx⟩ :
        ↥(B₀ ⊔ (A ⊓ B)) ⧸ (B₀ ⊔ (A₀ ⊓ B)).subgroupOf (B₀ ⊔ (A ⊓ B))) = 1
    rw [QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
    change x ∈ A₀ ⊔ (A ⊓ B₀) ↔ x ∈ B₀ ⊔ (A₀ ⊓ B)
    have h1 : x ∈ A₀ ⊔ (A ⊓ B₀) ↔ x ∈ (A ⊓ B) ⊓ (A₀ ⊔ (A ⊓ B₀)) :=
      ⟨fun h => ⟨hx, h⟩, fun h => h.right⟩
    have h2 : x ∈ B₀ ⊔ (A₀ ⊓ B) ↔ x ∈ (A ⊓ B) ⊓ (B₀ ⊔ (A₀ ⊓ B)) :=
      ⟨fun h => ⟨hx, h⟩, fun h => h.right⟩
    rw [h1, h2, zassenhaus_butterfly_inf_left A₀ A B₀ B hA hB,
      zassenhaus_butterfly_inf_right A₀ A B₀ B hA hB]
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
    have : (a * x)⁻¹ * x = x⁻¹ * a⁻¹ * x := by group
    rw [this]
    have hconj := conj_mem_of_subgroupOf_normal hA (A.inv_mem hx.left) (A₀.inv_mem ha)
    rw [inv_inv] at hconj
    exact Subgroup.mem_sup_left hconj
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
  by_cases hm0 : S.series.length = 0
  · refine ⟨T, T, ?_, ⟨id, strictMono_id, fun _ => rfl⟩,
      ⟨Equiv.refl _, fun _ => ⟨MulEquiv.refl _⟩⟩⟩
    refine ⟨fun _ => 0, fun a b hab => by omega, fun k => ?_⟩
    have hk0 : k = 0 := Fin.ext (by omega)
    rw [hk0]
    exact T.head_eq_bot.trans S.head_eq_bot.symm
  · by_cases hn0 : T.series.length = 0
    · refine ⟨S, S, ⟨id, strictMono_id, fun _ => rfl⟩, ?_,
        ⟨Equiv.refl _, fun _ => ⟨MulEquiv.refl _⟩⟩⟩
      refine ⟨fun _ => 0, fun a b hab => by omega, fun k => ?_⟩
      have hk0 : k = 0 := Fin.ext (by omega)
      rw [hk0]
      exact S.head_eq_bot.trans T.head_eq_bot.symm
    · set m := S.series.length
      set n := T.series.length
      have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      let buildRefineSub : ∀ (X Y : SubnormalChain G), 1 ≤ Y.series.length →
          Fin (X.series.length * Y.series.length + 1) → Subgroup G :=
        fun X Y hY k =>
          if hk : k.val < X.series.length * Y.series.length then
            X.series ⟨k.val / Y.series.length, by
              have : k.val / Y.series.length < X.series.length :=
                Nat.div_lt_of_lt_mul (mul_comm X.series.length Y.series.length ▸ hk)
              omega⟩ ⊔
            (X.series ⟨k.val / Y.series.length + 1, by
              have : k.val / Y.series.length < X.series.length :=
                Nat.div_lt_of_lt_mul (mul_comm X.series.length Y.series.length ▸ hk)
              omega⟩ ⊓
              Y.series ⟨k.val % Y.series.length, by have := Nat.mod_lt k.val hY; omega⟩)
          else ⊤
      have hbuildRefine_succ : ∀ (X Y : SubnormalChain G) (hY : 1 ≤ Y.series.length)
          (k : Fin (X.series.length * Y.series.length)),
          buildRefineSub X Y hY k.succ =
            X.series ⟨k.val / Y.series.length, by
              have : k.val / Y.series.length < X.series.length :=
                Nat.div_lt_of_lt_mul (mul_comm X.series.length Y.series.length ▸ k.isLt)
              omega⟩ ⊔
            (X.series ⟨k.val / Y.series.length + 1, by
              have : k.val / Y.series.length < X.series.length :=
                Nat.div_lt_of_lt_mul (mul_comm X.series.length Y.series.length ▸ k.isLt)
              omega⟩ ⊓
              Y.series ⟨k.val % Y.series.length + 1, by have := Nat.mod_lt k.val hY; omega⟩) := by
        intro X Y hY k
        set i := k.val / Y.series.length
        set j := k.val % Y.series.length
        have hi : i < X.series.length :=
          Nat.div_lt_of_lt_mul (mul_comm X.series.length Y.series.length ▸ k.isLt)
        have hj : j < Y.series.length := Nat.mod_lt k.val hY
        have hdiv : i * Y.series.length + j = k.val := by
          rw [mul_comm]; exact Nat.div_add_mod k.val Y.series.length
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
          have hYtop : Y.series ⟨j + 1, by omega⟩ = ⊤ := by
            have : (⟨j + 1, by omega⟩ : Fin (Y.series.length + 1)) = Fin.last _ :=
              Fin.ext hj_eq
            rw [this]
            exact Y.last_eq_top
          have hrhs : X.series ⟨i, by omega⟩ ⊔
              (X.series ⟨i + 1, by omega⟩ ⊓ Y.series ⟨j + 1, by omega⟩) =
              X.series ⟨i + 1, by omega⟩ := by
            rw [hYtop, inf_top_eq]
            exact sup_eq_right.mpr (X.series.step ⟨i, hi⟩).1
          rw [hrhs]
          by_cases hk1 : k.val + 1 < X.series.length * Y.series.length
          · simp only [buildRefineSub, Fin.val_succ, hk1, ↓reduceDIte]
            have hk1_eq : k.val + 1 = (i + 1) * Y.series.length := by
              rw [Nat.add_mul, one_mul]; omega
            have hq : (k.val + 1) / Y.series.length = i + 1 := by
              rw [hk1_eq, Nat.mul_div_cancel _ hY]
            have hr : (k.val + 1) % Y.series.length = 0 := by
              rw [hk1_eq, Nat.mul_mod_left]
            have hYbot : Y.series ⟨(k.val + 1) % Y.series.length, by omega⟩ = ⊥ := by
              have : (⟨(k.val + 1) % Y.series.length, by omega⟩ : Fin (Y.series.length + 1)) = 0 :=
                Fin.ext hr
              rw [this]
              exact Y.head_eq_bot
            simp only [hq, hYbot, inf_bot_eq, sup_bot_eq]
          · simp only [buildRefineSub, Fin.val_succ, hk1, ↓reduceDIte]
            have hk1_eq : k.val + 1 = (i + 1) * Y.series.length := by
              rw [Nat.add_mul, one_mul]; omega
            have hi1 : i + 1 = X.series.length := by
              have hge : X.series.length * Y.series.length ≤ (i + 1) * Y.series.length := by omega
              have hle : i + 1 ≤ X.series.length := hi
              have hge' : X.series.length ≤ i + 1 := Nat.le_of_mul_le_mul_right hge hY
              omega
            have : (⟨i + 1, by omega⟩ : Fin (X.series.length + 1)) = Fin.last _ := Fin.ext hi1
            rw [this]
            exact X.last_eq_top.symm
      let buildRefine : ∀ (X Y : SubnormalChain G),
          1 ≤ X.series.length → 1 ≤ Y.series.length → SubnormalChain G :=
        fun X Y hX hY =>
        { series :=
            { length := X.series.length * Y.series.length
              toFun := buildRefineSub X Y hY
              step := fun k => by
                set i := k.val / Y.series.length
                set j := k.val % Y.series.length
                have hi : i < X.series.length :=
                  Nat.div_lt_of_lt_mul (mul_comm X.series.length Y.series.length ▸ k.isLt)
                have hj : j < Y.series.length := Nat.mod_lt k.val hY
                have hcast : buildRefineSub X Y hY k.castSucc =
                    X.series ⟨i, by omega⟩ ⊔
                      (X.series ⟨i + 1, by omega⟩ ⊓ Y.series ⟨j, by omega⟩) := by
                  simp only [buildRefineSub, Fin.val_castSucc, k.isLt, ↓reduceDIte, i, j]
                change buildRefineSub X Y hY k.castSucc ≤ buildRefineSub X Y hY k.succ ∧
                  ((buildRefineSub X Y hY k.castSucc).subgroupOf
                    (buildRefineSub X Y hY k.succ)).Normal
                rw [hcast, hbuildRefine_succ X Y hY k]
                let i0 : Fin (X.series.length + 1) := ⟨i, by omega⟩
                let i1 : Fin (X.series.length + 1) := ⟨i + 1, by omega⟩
                let j0 : Fin (Y.series.length + 1) := ⟨j, by omega⟩
                let j1 : Fin (Y.series.length + 1) := ⟨j + 1, by omega⟩
                have : ((X.series i0).subgroupOf (X.series i1)).Normal := (X.series.step ⟨i, hi⟩).2
                have : ((Y.series j0).subgroupOf (Y.series j1)).Normal := (Y.series.step ⟨j, hj⟩).2
                exact ⟨sup_le_sup_left (inf_le_inf_left _ (Y.series.step ⟨j, hj⟩).1) _,
                  zassenhaus_butterfly_normal_left (X.series i0) (X.series i1) (Y.series j0)
                    (Y.series j1) (X.series.step ⟨i, hi⟩).1 (Y.series.step ⟨j, hj⟩).1⟩ }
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
          X.IsRefinement (buildRefine X Y hX hY) := by
        intro X Y hX hY
        refine ⟨fun r => ⟨r.val * Y.series.length, by
          change r.val * Y.series.length < X.series.length * Y.series.length + 1
          exact Nat.lt_succ_of_le
            (Nat.mul_le_mul_right Y.series.length (Nat.le_of_lt_succ r.isLt))⟩, ?_, fun r => ?_⟩
        · intro a b hab; exact Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right hab hY)
        · by_cases hr : r.val < X.series.length
          · have hmul : r.val * Y.series.length < X.series.length * Y.series.length :=
              Nat.mul_lt_mul_of_pos_right hr hY
            change buildRefineSub X Y hY ⟨r.val * Y.series.length, _⟩ = X.series r
            simp only [buildRefineSub, hmul, ↓reduceDIte, Nat.mul_div_cancel _ hY,
              Nat.mul_mod_left]
            have hY0 : Y.series ⟨0, by omega⟩ = ⊥ := Y.head_eq_bot
            rw [hY0, inf_bot_eq, sup_bot_eq]
          · have hr_eq : r.val = X.series.length := by omega
            have hmul : ¬ r.val * Y.series.length < X.series.length * Y.series.length := by
              rw [hr_eq]; exact lt_irrefl _
            change buildRefineSub X Y hY ⟨r.val * Y.series.length, _⟩ = X.series r
            simp only [buildRefineSub, hmul, ↓reduceDIte]
            have : r = Fin.last _ := Fin.ext hr_eq
            rw [this]
            exact X.last_eq_top.symm
      have hEquiv : S'.IsEquivalent T' := by
        let σ : Fin S'.series.length ≃ Fin T'.series.length :=
          { toFun := fun k =>
              ⟨(k.val % n) * m + k.val / n, by
                have hi : k.val / n < m := Nat.div_lt_of_lt_mul (mul_comm m n ▸ k.isLt)
                have hj : k.val % n < n := Nat.mod_lt k.val hn
                change (k.val % n) * m + k.val / n < n * m
                have hle : (k.val % n + 1) * m ≤ n * m := Nat.mul_le_mul_right m hj
                rw [Nat.add_mul, one_mul] at hle
                omega⟩
            invFun := fun l =>
              ⟨(l.val % m) * n + l.val / m, by
                have hj : l.val / m < n := Nat.div_lt_of_lt_mul (mul_comm n m ▸ l.isLt)
                have hi : l.val % m < m := Nat.mod_lt l.val hm
                change (l.val % m) * n + l.val / m < m * n
                have hle : (l.val % m + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
                rw [Nat.add_mul, one_mul] at hle
                omega⟩
            left_inv := fun k => by
              apply Fin.ext
              have hi : k.val / n < m := Nat.div_lt_of_lt_mul (mul_comm m n ▸ k.isLt)
              dsimp only
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi,
                mul_comm (k.val % n) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero,
                mul_comm (k.val / n) n, Nat.div_add_mod]
            right_inv := fun l => by
              apply Fin.ext
              have hj : l.val / m < n := Nat.div_lt_of_lt_mul (mul_comm n m ▸ l.isLt)
              dsimp only
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj,
                mul_comm (l.val % m) n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero,
                mul_comm (l.val / m) m, Nat.div_add_mod] }
        refine ⟨σ, fun k => ?_⟩
        set i := k.val / n
        set j := k.val % n
        have hi : i < m := Nat.div_lt_of_lt_mul (mul_comm m n ▸ k.isLt)
        have hj : j < n := Nat.mod_lt k.val hn
        have hσ_val : (σ k).val = j * S.series.length + i := rfl
        have hσ_div : (σ k).val / m = j := by
          rw [hσ_val, mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]
        have hσ_mod : (σ k).val % m = i := by
          rw [hσ_val, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
        let A₀ := S.series ⟨i, by omega⟩
        let A := S.series ⟨i + 1, by omega⟩
        let B₀ := T.series ⟨j, by omega⟩
        let B := T.series ⟨j + 1, by omega⟩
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
    have hsub : Subsingleton (H ⧸ H.subgroupOf H) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective b
      rw [QuotientGroup.eq]
      exact H.mul_mem (H.inv_mem hx) hy
    exact not_subsingleton (H ⧸ H.subgroupOf H) hsub
  sup_eq_of_isMaximal := fun {H₁ H₂ K} ⟨h1K, hN1, hS1⟩ ⟨h2K, hN2, hS2⟩ hne => by
    apply le_antisymm (sup_le h1K h2K)
    let Q := (H₂.subgroupOf K).map (QuotientGroup.mk' (H₁.subgroupOf K))
    have hQnorm : Q.Normal := hN2.map _ (QuotientGroup.mk'_surjective _)
    rcases hS1.eq_bot_or_eq_top_of_normal Q with hbot | htop
    · exfalso
      have h2le1 : H₂ ≤ H₁ := fun x hx2 => by
        have hq : QuotientGroup.mk' (H₁.subgroupOf K) ⟨x, h2K hx2⟩ ∈ Q :=
          ⟨⟨x, h2K hx2⟩, hx2, rfl⟩
        rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
        exact hq
      let Q' := (H₁.subgroupOf K).map (QuotientGroup.mk' (H₂.subgroupOf K))
      have hQ'norm : Q'.Normal := hN1.map _ (QuotientGroup.mk'_surjective _)
      rcases hS2.eq_bot_or_eq_top_of_normal Q' with hbot' | htop'
      · have h1le2 : H₁ ≤ H₂ := fun x hx1 => by
          have hq : QuotientGroup.mk' (H₂.subgroupOf K) ⟨x, h1K hx1⟩ ∈ Q' :=
            ⟨⟨x, h1K hx1⟩, hx1, rfl⟩
          rw [hbot', Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
          exact hq
        exact hne (le_antisymm h1le2 h2le1)
      · have h1eqK : H₁ = K := by
          apply le_antisymm h1K
          intro x hxK
          have hq : QuotientGroup.mk' (H₂.subgroupOf K) ⟨x, hxK⟩ ∈ Q' := htop' ▸ Subgroup.mem_top _
          obtain ⟨⟨y, hyK⟩, hy1, hEq⟩ := hq
          have hdiff : y⁻¹ * x ∈ H₂ := (QuotientGroup.eq (s := H₂.subgroupOf K)).mp hEq
          have hx : x = y * (y⁻¹ * x) := by group
          rw [hx]
          exact H₁.mul_mem hy1 (h2le1 hdiff)
        have hsub : Subsingleton (K ⧸ H₁.subgroupOf K) := by
          refine ⟨fun a b => ?_⟩
          obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective b
          rw [QuotientGroup.eq]
          change x⁻¹ * y ∈ H₁
          rw [h1eqK]
          exact K.mul_mem (K.inv_mem hx) hy
        exact not_subsingleton (K ⧸ H₁.subgroupOf K) hsub
    · intro x hxK
      have hq : QuotientGroup.mk' (H₁.subgroupOf K) ⟨x, hxK⟩ ∈ Q := htop ▸ Subgroup.mem_top _
      obtain ⟨⟨y, hyK⟩, hy2, hEq⟩ := hq
      have hdiff : y⁻¹ * x ∈ H₁ := (QuotientGroup.eq (s := H₁.subgroupOf K)).mp hEq
      have hx : x = y * (y⁻¹ * x) := by group
      rw [hx]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hy2) (Subgroup.mem_sup_left hdiff)
  isMaximal_inf_left_of_isMaximal_sup := fun {H₁ H₂} _ ⟨_, hN2, hS2⟩ => by
    have hLE : H₁ ≤ Subgroup.normalizer (H₂ : Set G) :=
      le_normalizer_of_subgroupOf_normal le_sup_right le_sup_left
    have := Subgroup.normal_subgroupOf_of_le_normalizer hLE
    have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hLE
    have hsubEq : (H₁ ⊓ H₂).subgroupOf H₁ = H₂.subgroupOf H₁ := by
      ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf]
    have hNinf : ((H₁ ⊓ H₂).subgroupOf H₁).Normal := by
      rw [hsubEq]; infer_instance
    refine ⟨inf_le_left, hNinf, ?_⟩
    let e : (H₁ ⧸ (H₁ ⊓ H₂).subgroupOf H₁) ≃*
        ((H₁ ⊔ H₂ : Subgroup G) ⧸ H₂.subgroupOf (H₁ ⊔ H₂)) :=
      (QuotientGroup.quotientMulEquivOfEq hsubEq).trans
        (QuotientGroup.quotientInfEquivProdNormalizerQuotient H₁ H₂ hLE)
    exact e.isSimpleGroup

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
      have hLE : y ≤ Subgroup.normalizer (x : Set G) :=
        le_normalizer_of_subgroupOf_normal le_sup_left le_sup_right
      have := Subgroup.normal_subgroupOf_of_le_normalizer hLE
      have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hLE
      have hsubEq : (x ⊓ y).subgroupOf y = x.subgroupOf y := by
        ext ⟨g, hg⟩; simp [Subgroup.mem_subgroupOf]
      have hNxy : ((x ⊓ y).subgroupOf y).Normal := by rw [hsubEq]; infer_instance
      let e1 : (y ⧸ (x ⊓ y).subgroupOf y) ≃* ((y ⊔ x : Subgroup G) ⧸ x.subgroupOf (y ⊔ x)) :=
        (QuotientGroup.quotientMulEquivOfEq hsubEq).trans
          (QuotientGroup.quotientInfEquivProdNormalizerQuotient y x hLE)
      let e2 : ((y ⊔ x : Subgroup G) ⧸ x.subgroupOf (y ⊔ x)) ≃*
          ((x ⊔ y : Subgroup G) ⧸ x.subgroupOf (x ⊔ y)) :=
        QuotientGroup.equivQuotientSubgroupOfOfEq rfl (sup_comm y x)
      exact Or.inl ⟨hNx, hNxy, ⟨(e1.trans e2).symm⟩⟩)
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
      change S.series 0 = S.series (Fin.last S.series.length)
      congr 1
      exact Fin.ext h0.symm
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
      congr 1; exact Subtype.ext (Subsingleton.elim x y)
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
  have hspec : ∀ (C : SubnormalChain G), C.series.length = 1 →
      (∀ i : Fin C.series.length, C.series i.castSucc = ⊥ ∧ C.series i.succ = ⊤) →
      C.IsComposition ∧ C.series.length = 1 ∧
        ∀ i : Fin C.series.length, Nonempty (C.factor i ≃* G) := by
    intro C hlen1 hsteps
    have he : ∀ i : Fin C.series.length, Nonempty (C.factor i ≃* G) := fun i => by
      obtain ⟨hC0, hC1⟩ := hsteps i
      let φ : C.series i.succ →* G := (C.series i.succ).subtype
      have hsurj : Function.Surjective φ := fun x => ⟨⟨x, hC1.symm ▸ Subgroup.mem_top x⟩, rfl⟩
      have hker : φ.ker = (C.series i.castSucc).subgroupOf (C.series i.succ) := by
        ext ⟨x, _⟩
        simp only [φ, MonoidHom.mem_ker, Subgroup.coe_subtype, Subgroup.mem_subgroupOf, hC0,
          Subgroup.mem_bot]
      exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩
    exact ⟨fun i => (he i).elim fun e => e.isSimpleGroup, hlen1, he⟩
  refine ⟨S, hspec S rfl fun i => ?_⟩
  have hi0 : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
  constructor
  · change (if i.val = 0 then (⊥ : Subgroup G) else ⊤) = ⊥
    simp only [hi0, ↓reduceIte]
  · change (if i.val + 1 = 0 then (⊥ : Subgroup G) else ⊤) = ⊤
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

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
        have hN_lt : Nat.card N < m := by
          rw [← hcard]
          have hntQ : Nontrivial (H ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN_ne_top
          have h1Q : 1 < Nat.card (H ⧸ N) := Finite.one_lt_card
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          have hpos : 0 < Nat.card N := Nat.card_pos
          nlinarith
        have hQ_simple : IsSimpleGroup (H ⧸ N) := by
          have : Nontrivial (H ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN_ne_top
          refine ⟨fun K hK => ?_⟩
          let M : Subgroup H := K.comap (QuotientGroup.mk' N)
          have hM_norm : M.Normal := hK.comap (QuotientGroup.mk' N)
          have hNM : N ≤ M := fun x hx => by
            change QuotientGroup.mk' N x ∈ K
            rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
            exact K.one_mem
          by_cases hMtop : M = ⊤
          · right
            ext q
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
            have hxM : x ∈ M := hMtop ▸ Subgroup.mem_top x
            exact ⟨fun _ => trivial, fun _ => hxM⟩
          · left
            have hM_mem : M ∈ properNorm :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_norm, hMtop⟩
            have hcard_le : Nat.card M ≤ Nat.card N := hN_max M hM_mem
            have hMN : M = N := (Subgroup.eq_of_le_of_card_ge hNM hcard_le).symm
            ext q
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
            change QuotientGroup.mk' N x ∈ K ↔ QuotientGroup.mk' N x = 1
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact ⟨fun h => hMN ▸ (show x ∈ M from h), fun h => hNM h⟩
        obtain ⟨SN, hSN_comp⟩ := ih (Nat.card N) hN_lt N rfl
        let S : SubnormalChain H :=
          { series :=
              { length := SN.series.length + 1
                toFun := fun k =>
                  if hk : k.val ≤ SN.series.length then
                    (SN.series ⟨k.val, by omega⟩).map N.subtype
                  else ⊤
                step := fun i => by
                  by_cases hi : i.val + 1 ≤ SN.series.length
                  · have hi0 : i.val ≤ SN.series.length := by omega
                    have hn_step := (SN.series.step ⟨i.val, by omega⟩).2
                    refine ⟨?_, ?_⟩
                    · simp only [Fin.val_castSucc, Fin.val_succ, hi, hi0, ↓reduceDIte]
                      exact Subgroup.map_mono (SN.series.step ⟨i.val, by omega⟩).1
                    · constructor
                      rintro ⟨x, hx⟩ hx0 ⟨g, hg⟩
                      simp only [Fin.val_castSucc, Fin.val_succ, hi, hi0, ↓reduceDIte] at hx hg ⊢
                      simp only [Subgroup.mem_subgroupOf, Fin.val_castSucc, hi0,
                        ↓reduceDIte] at hx0 ⊢
                      obtain ⟨a, ha, rfl⟩ := hx
                      obtain ⟨b, hb, rfl⟩ := hg
                      have ha0 : a ∈ SN.series ⟨i.val, by omega⟩ := by
                        obtain ⟨a', ha', ha'eq⟩ := hx0
                        exact (Subtype.ext ha'eq) ▸ ha'
                      have hconj := hn_step.conj_mem ⟨a, ha⟩ ha0 ⟨b, hb⟩
                      exact ⟨b * a * b⁻¹, hconj, by simp⟩
                  · have hi_eq : i.val = SN.series.length := by omega
                    have hi0 : i.val ≤ SN.series.length := by omega
                    have hS0 : (if hk : i.castSucc.val ≤ SN.series.length then
                        (SN.series ⟨i.castSucc.val, by omega⟩).map N.subtype else ⊤) = N := by
                      simp only [Fin.val_castSucc, hi0, ↓reduceDIte]
                      have : (⟨i.val, by omega⟩ : Fin (SN.series.length + 1)) = Fin.last _ :=
                        Fin.ext hi_eq
                      have hlast : SN.series (Fin.last _) = ⊤ := SN.last_eq_top
                      rw [this, hlast, Subgroup.map_top, Subgroup.range_subtype]
                    have hS1 : (if hk : i.succ.val ≤ SN.series.length then
                        (SN.series ⟨i.succ.val, by omega⟩).map N.subtype else ⊤) = ⊤ := by
                      simp only [Fin.val_succ, hi, ↓reduceDIte]
                    change _ ≤ _ ∧ _
                    rw [hS0, hS1]
                    exact ⟨le_top, hN_norm.comap (⊤ : Subgroup H).subtype⟩ }
            head_eq_bot := by
              change (if _ : (0 : ℕ) ≤ SN.series.length then
                (SN.series ⟨0, by omega⟩).map N.subtype else ⊤) = ⊥
              simp only [Nat.zero_le, ↓reduceDIte]
              have h0 : SN.series ⟨0, by omega⟩ = ⊥ := SN.head_eq_bot
              rw [h0, Subgroup.map_bot]
            last_eq_top := by
              change (if _ : SN.series.length + 1 ≤ SN.series.length then _ else ⊤) = ⊤
              simp only [Nat.not_succ_le_self, ↓reduceDIte] }
        refine ⟨S, fun i => ?_⟩
        have := (S.series.step i).2
        by_cases hi : i.val + 1 ≤ SN.series.length
        · let i' : Fin SN.series.length := ⟨i.val, by omega⟩
          have hS0 : S.series i.castSucc = (SN.series i'.castSucc).map N.subtype := by
            change (if _ : i.castSucc.val ≤ SN.series.length then _ else ⊤) = _
            simp only [Fin.val_castSucc, show i.val ≤ SN.series.length by omega, ↓reduceDIte, i']
            rfl
          have hS1 : S.series i.succ = (SN.series i'.succ).map N.subtype := by
            change (if _ : i.succ.val ≤ SN.series.length then _ else ⊤) = _
            simp only [Fin.val_succ, hi, ↓reduceDIte, i']; rfl
          let φ : SN.series i'.succ →* S.factor i :=
            (QuotientGroup.mk' _).comp
              { toFun := fun ⟨a, ha⟩ => ⟨a.val, hS1.symm ▸ ⟨a, ha, rfl⟩⟩
                map_one' := rfl
                map_mul' := fun _ _ => rfl }
          have hsurj : Function.Surjective φ := by
            intro q
            obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
            rw [hS1] at hx
            obtain ⟨a, ha, rfl⟩ := hx
            exact ⟨⟨a, ha⟩, rfl⟩
          have hker : φ.ker = (SN.series i'.castSucc).subgroupOf (SN.series i'.succ) := by
            ext ⟨a, ha⟩
            change (QuotientGroup.mk (⟨a.val, hS1.symm ▸ ⟨a, ha, rfl⟩⟩ : S.series i.succ) :
                S.factor i) = 1 ↔ a ∈ SN.series i'.castSucc
            rw [QuotientGroup.eq_one_iff]
            change a.val ∈ S.series i.castSucc ↔ a ∈ SN.series i'.castSucc
            rw [hS0]
            exact ⟨fun ⟨a', ha', heq⟩ => (Subtype.ext heq) ▸ ha', fun h => ⟨a, h, rfl⟩⟩
          let e : SN.factor i' ≃* S.factor i :=
            (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
          have : IsSimpleGroup (SN.factor i') := hSN_comp i'
          exact e.symm.isSimpleGroup
        · have hi_lt : i.val < SN.series.length + 1 := i.isLt
          have hi_eq : i.val = SN.series.length := by omega
          have hS0 : S.series i.castSucc = N := by
            change (if _ : i.castSucc.val ≤ SN.series.length then _ else ⊤) = N
            simp only [Fin.val_castSucc, show i.val ≤ SN.series.length by omega, ↓reduceDIte]
            have : (⟨i.val, by omega⟩ : Fin (SN.series.length + 1)) = Fin.last _ := Fin.ext hi_eq
            have hlast : SN.series (Fin.last _) = ⊤ := SN.last_eq_top
            rw [this, hlast, Subgroup.map_top, Subgroup.range_subtype]
          have hS1 : S.series i.succ = ⊤ := by
            change (if _ : i.succ.val ≤ SN.series.length then _ else ⊤) = ⊤
            simp only [Fin.val_succ, hi, ↓reduceDIte]
          let φ : H →* S.factor i :=
            (QuotientGroup.mk' _).comp
              { toFun := fun x => ⟨x, hS1.symm ▸ Subgroup.mem_top x⟩
                map_one' := rfl
                map_mul' := fun _ _ => rfl }
          have hsurj : Function.Surjective φ := fun q => by
            obtain ⟨⟨x, _⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
            exact ⟨x, rfl⟩
          have hker : φ.ker = N := by
            ext x
            change (QuotientGroup.mk (⟨x, hS1.symm ▸ Subgroup.mem_top x⟩ : S.series i.succ) :
                S.factor i) = 1 ↔ x ∈ N
            rw [QuotientGroup.eq_one_iff]
            change x ∈ S.series i.castSucc ↔ x ∈ N
            rw [hS0]
          let e : (H ⧸ N) ≃* S.factor i :=
            (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
          exact e.symm.isSimpleGroup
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
  · intro hsolv S hS i
    have : Group.IsSolvable (S.series i.succ) :=
      Group.isSolvable_of_isSolvable_injective (S.series i.succ).subtype_injective
    have : Group.IsSolvable (S.factor i) :=
      Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective _)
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
    · rintro ⟨y, hy, rfl⟩; exact hN.conj_mem y hy g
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
  · rw [← hNconj, ← Subgroup.map_sup, hcomp.sup_eq_top, Subgroup.map_top]
    ext x
    simp only [MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, Subgroup.mem_top, iff_true]
    exact ⟨(MulAut.conj g).symm x, (MulAut.conj g).apply_symm_apply x⟩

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
      map_mul' := fun x y => Subtype.ext (by simp only [MulMemClass.coe_mul]; group) }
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
    let q : G ⧸ N := e₂.symm ⟨x, hx⟩
    have hx_eq : t₂ q = x := by
      change (e₂ (e₂.symm ⟨x, hx⟩)).val = x
      rw [e₂.apply_symm_apply]
    refine ⟨t₁ q, (e₁ q).property, ?_⟩
    rw [← ht_conj q, hx_eq]
  · rintro ⟨y, hy, rfl⟩
    let q : G ⧸ N := e₁.symm ⟨y, hy⟩
    have hy_eq : t₁ q = y := by
      change (e₁ (e₁.symm ⟨y, hy⟩)).val = y
      rw [e₁.apply_symm_apply]
    rw [← hy_eq, ← ht_conj q]
    exact (e₂ q).property

private theorem card_lt_of_ne_top {G : Type u} [Group G] [Finite G]
    {K : Subgroup G} (hne : K ≠ ⊤) : Nat.card K < Nat.card G := by
  have hnt : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr hne
  have h1 : 1 < Nat.card (G ⧸ K) := Finite.one_lt_card
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hpos : 0 < Nat.card K := Nat.card_pos
  nlinarith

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
        · refine ⟨1, ?_⟩
          have hH1 : H₁ = ⊤ := by have := h₁.sup_eq_top; rwa [hNbot, bot_sup_eq] at this
          have hH2 : H₂ = ⊤ := by have := h₂.sup_eq_top; rwa [hNbot, bot_sup_eq] at this
          rw [hH1, hH2]
          ext x
          simp only [Subgroup.mem_top, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply, one_mul, inv_one, mul_one, true_and, exists_eq]
        · let N' : Subgroup G := ⁅N, N⁆
          have hN'_le : N' ≤ N := Subgroup.commutator_le.mpr fun x hx y hy =>
            N.mul_mem (N.mul_mem (N.mul_mem hx hy) (N.inv_mem hx)) (N.inv_mem hy)
          have hN'_norm : N'.Normal := Subgroup.commutator_normal N N
          have hN'_ne : N' ≠ N := by
            have htop_ne : (⊤ : Subgroup N) ≠ ⊥ := fun h => hNbot <| by
              apply le_antisymm ?_ bot_le
              intro x hx
              have h1 : (⟨x, hx⟩ : N) = 1 :=
                Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top (⟨x, hx⟩ : N))
              exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)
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
              apply Subtype.ext
              change x.val * y.val = y.val * x.val
              calc x.val * y.val = (x.val * y.val * x.val⁻¹ * y.val⁻¹) * (y.val * x.val) := by
                    group
                _ = 1 * (y.val * x.val) := by rw [hcomm]
                _ = y.val * x.val := one_mul _
            obtain ⟨a, _, ha_conj⟩ := schur_zassenhaus_abelian_conj N hab hcop h₁ h₂
            exact ⟨a, ha_conj⟩
          · -- Proper nontrivial `⊥ < N' < N`: descend to `G ⧸ N'`, then restrict to `N' ⊔ H₂`.
            let π := QuotientGroup.mk' N'
            have hsurjπ : Function.Surjective π := QuotientGroup.mk'_surjective N'
            have hcardQ_lt : Nat.card (G ⧸ N') < m := by
              rw [← hcardG]
              have hnt : Nontrivial N' := by
                by_contra hsub
                have hss : Subsingleton N' := not_nontrivial_iff_subsingleton.mp hsub
                apply hN'_bot
                apply le_antisymm ?_ bot_le
                intro x hx
                exact Subgroup.mem_bot.mpr
                  (congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (1 : N')))
              have h1N' : 1 < Nat.card N' := Finite.one_lt_card
              have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N'
              have hposQ : 0 < Nat.card (G ⧸ N') := Nat.card_pos
              nlinarith
            let Nbar : Subgroup (G ⧸ N') := N.map π
            have hNbar_norm : Nbar.Normal := hN.map π hsurjπ
            have hcomp_bar : ∀ {H : Subgroup G}, N.IsComplement' H →
                Nbar.IsComplement' (H.map π) := fun {H} hH => by
              refine isComplement'_of_normal_of_disjoint_sup Nbar (H.map π) ?_ ?_
              · apply le_antisymm ?_ bot_le
                rintro q ⟨⟨a, ha, rfl⟩, ⟨h, hh, hEq⟩⟩
                have hdiff : a⁻¹ * h ∈ N' := by
                  have h1 : π (a⁻¹ * h) = 1 := by rw [map_mul, map_inv, hEq, inv_mul_cancel]
                  exact (QuotientGroup.eq_one_iff _).mp h1
                have hhN : h ∈ N := by
                  have : h = a * (a⁻¹ * h) := by group
                  rw [this]
                  exact N.mul_mem ha (hN'_le hdiff)
                have hh1 : h = 1 :=
                  Subgroup.mem_bot.mp ((disjoint_iff.mp hH.disjoint) ▸ ⟨hhN, hh⟩)
                rw [Subgroup.mem_bot, ← hEq, hh1, map_one]
              · rw [← Subgroup.map_sup, hH.sup_eq_top, Subgroup.map_top]
                ext q
                simp only [MonoidHom.mem_range, Subgroup.mem_top, iff_true]
                exact hsurjπ q
            have h1bar : Nbar.IsComplement' (H₁.map π) := hcomp_bar h₁
            have h2bar : Nbar.IsComplement' (H₂.map π) := hcomp_bar h₂
            have hcop_bar : Nat.Coprime (Nat.card Nbar) Nbar.index := by
              have hcardN : Nat.card Nbar ∣ Nat.card N := Subgroup.card_map_dvd N π
              have hidx : Nbar.index ∣ N.index := by
                rw [h1bar.symm.index_eq_card, h₁.symm.index_eq_card]
                exact Subgroup.card_map_dvd H₁ π
              exact (hcop.coprime_dvd_left hcardN).coprime_dvd_right hidx
            have hsolv_bar : Group.IsSolvable Nbar := by
              let φN : N →* Nbar := (π.comp N.subtype).codRestrict Nbar fun ⟨a, ha⟩ => ⟨a, ha, rfl⟩
              have hsurjN : Function.Surjective φN := by
                rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
              exact Group.isSolvable_of_surjective hsurjN
            obtain ⟨gbar, hgbar⟩ := ih (Nat.card (G ⧸ N')) hcardQ_lt (G ⧸ N') rfl
              Nbar hcop_bar (Or.inl hsolv_bar) h1bar h2bar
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
            have hK_ne_top : K ≠ ⊤ := by
              intro hKtop
              apply hN'_ne
              apply le_antisymm hN'_le
              intro a ha
              have hKprod : N'.IsComplement' H₂ :=
                isComplement'_of_normal_of_disjoint_sup N' H₂
                  (le_antisymm
                    ((inf_le_inf_right H₂ hN'_le).trans (le_of_eq (disjoint_iff.mp h₂.disjoint)))
                    bot_le)
                  hKtop
              obtain ⟨a', ha', h, hh, hEq⟩ := isComplement'_mul_exists hKprod a
              have hhN : h ∈ N := by
                have : h = a'⁻¹ * a := by
                  calc h = a'⁻¹ * (a' * h) := by group
                    _ = a'⁻¹ * a := by rw [← hEq]
                rw [this]
                exact N.mul_mem (N.inv_mem (hN'_le ha')) ha
              have hh1 : h = 1 :=
                Subgroup.mem_bot.mp ((disjoint_iff.mp h₂.disjoint) ▸ ⟨hhN, hh⟩)
              rw [hEq, hh1, mul_one]
              exact ha'
            have hcardK_lt : Nat.card K < m := hcardG ▸ card_lt_of_ne_top hK_ne_top
            let N'_K : Subgroup K := N'.subgroupOf K
            let H₁'_K : Subgroup K := H₁'.subgroupOf K
            let H₂_K : Subgroup K := H₂.subgroupOf K
            have hN'_K_norm : N'_K.Normal := hN'_norm.comap K.subtype
            have h2K : N'_K.IsComplement' H₂_K := by
              refine isComplement'_of_normal_of_disjoint_sup N'_K H₂_K ?_ ?_
              · apply le_antisymm ?_ bot_le
                rintro ⟨x, _⟩ ⟨hxN', hxH2⟩
                have hx1 : x = 1 :=
                  Subgroup.mem_bot.mp ((disjoint_iff.mp h₂.disjoint) ▸ ⟨hN'_le hxN', hxH2⟩)
                exact Subgroup.mem_bot.mpr (Subtype.ext hx1)
              · apply le_antisymm le_top
                rintro ⟨x, hxK⟩ _
                have hmap_eq : (N'_K ⊔ H₂_K).map K.subtype = K := by
                  change ((N'.comap K.subtype) ⊔ (H₂.comap K.subtype)).map K.subtype = K
                  rw [Subgroup.map_sup, Subgroup.map_comap_eq, Subgroup.map_comap_eq,
                    Subgroup.range_subtype, inf_eq_right.mpr (le_sup_left : N' ≤ K),
                    inf_eq_right.mpr (le_sup_right : H₂ ≤ K)]
                rw [← hmap_eq] at hxK
                obtain ⟨⟨z, hzK⟩, hy, hyx⟩ := hxK
                have hEq : (⟨z, hzK⟩ : K) = ⟨x, hxK⟩ := Subtype.ext hyx
                exact hEq ▸ hy
            have h1'K : N'_K.IsComplement' H₁'_K := by
              refine isComplement'_of_normal_of_disjoint_sup N'_K H₁'_K ?_ ?_
              · apply le_antisymm ?_ bot_le
                rintro ⟨x, _⟩ ⟨hxN', hxH1'⟩
                have hx1 : x = 1 :=
                  Subgroup.mem_bot.mp ((disjoint_iff.mp h1'.disjoint) ▸ ⟨hN'_le hxN', hxH1'⟩)
                exact Subgroup.mem_bot.mpr (Subtype.ext hx1)
              · apply le_antisymm le_top
                rintro ⟨x, hxK⟩ _
                have hH2_le : H₂ ≤ N' ⊔ H₁' := le_sup_of_map_mk'_le (le_of_eq hbar_eq)
                have hKeq : N' ⊔ H₁' = K :=
                  le_antisymm (sup_le le_sup_left hH1'_le_K) (sup_le le_sup_left hH2_le)
                have hmap_eq : (N'_K ⊔ H₁'_K).map K.subtype = K := by
                  change ((N'.comap K.subtype) ⊔ (H₁'.comap K.subtype)).map K.subtype = K
                  rw [Subgroup.map_sup, Subgroup.map_comap_eq, Subgroup.map_comap_eq,
                    Subgroup.range_subtype, inf_eq_right.mpr (le_sup_left : N' ≤ K),
                    inf_eq_right.mpr hH1'_le_K, hKeq]
                rw [← hmap_eq] at hxK
                obtain ⟨⟨z, hzK⟩, hy, hyx⟩ := hxK
                have hEq : (⟨z, hzK⟩ : K) = ⟨x, hxK⟩ := Subtype.ext hyx
                exact hEq ▸ hy
            have hcopK : Nat.Coprime (Nat.card N'_K) N'_K.index := by
              have hcardN'K : Nat.card N'_K ∣ Nat.card N := by
                have hsub1 : Nat.card N'_K = Nat.card N' :=
                  Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : N' ≤ K)).toEquiv
                rw [hsub1]
                have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (N'.subgroupOf N)
                have hsub2 : Nat.card (N'.subgroupOf N) = Nat.card N' :=
                  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN'_le).toEquiv
                rw [hsub2] at hmul
                exact ⟨Nat.card (N ⧸ N'.subgroupOf N), by rw [mul_comm]; exact hmul⟩
              have hidxK : N'_K.index = N.index := by
                rw [h2K.symm.index_eq_card, h₂.symm.index_eq_card]
                exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : H₂ ≤ K)).toEquiv
              rw [hidxK]
              exact hcop.coprime_dvd_left hcardN'K
            have hsolvK : Group.IsSolvable N'_K := by
              let f : N'_K →* N :=
                { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hN'_le hx⟩
                  map_one' := rfl
                  map_mul' := fun _ _ => rfl }
              exact Group.isSolvable_of_isSolvable_injective (f := f) fun a b h =>
                Subtype.ext (Subtype.ext (congrArg (Subtype.val : N → G) h))
            obtain ⟨k, hk⟩ := ih (Nat.card K) hcardK_lt K rfl N'_K hcopK (Or.inl hsolvK) h1'K h2K
            refine ⟨k.val * g, ?_⟩
            ext x
            simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            constructor
            · intro hx2
              have hx2K : (⟨x, Subgroup.mem_sup_right hx2⟩ : K) ∈ H₂_K := hx2
              rw [hk] at hx2K
              obtain ⟨⟨y, hyK⟩, hy1', hyEq⟩ := hx2K
              obtain ⟨z, hz1, rfl⟩ := hy1'
              refine ⟨z, hz1, ?_⟩
              have hval := congrArg Subtype.val hyEq
              change k.val * (g * z * g⁻¹) * k.val⁻¹ = x at hval
              calc k.val * g * z * (k.val * g)⁻¹ = k.val * (g * z * g⁻¹) * k.val⁻¹ := by group
                _ = x := hval
            · rintro ⟨z, hz1, rfl⟩
              have hgz : g * z * g⁻¹ ∈ H₁' := ⟨z, hz1, rfl⟩
              have hgzK : (⟨g * z * g⁻¹, hH1'_le_K hgz⟩ : K) ∈ H₁'_K := hgz
              have hconjK : (MulAut.conj k ⟨g * z * g⁻¹, hH1'_le_K hgz⟩ : K) ∈ H₂_K := by
                rw [hk]
                exact ⟨⟨g * z * g⁻¹, hH1'_le_K hgz⟩, hgzK, rfl⟩
              have hEq : (MulAut.conj k ⟨g * z * g⁻¹, hH1'_le_K hgz⟩ : K).val =
                  k.val * g * z * (k.val * g)⁻¹ := by
                change k.val * (g * z * g⁻¹) * k.val⁻¹ = k.val * g * z * (k.val * g)⁻¹
                group
              change (MulAut.conj k ⟨g * z * g⁻¹, hH1'_le_K hgz⟩ : K).val ∈ H₂ at hconjK
              rwa [hEq] at hconjK
      · -- Branch 2: `G ⧸ N` is solvable.
        by_cases hsubQ : Subsingleton (G ⧸ N)
        · refine ⟨1, ?_⟩
          have hNtop : N = ⊤ := by
            apply le_antisymm le_top
            intro g _
            have h1 : (QuotientGroup.mk g : G ⧸ N) = 1 := Subsingleton.elim _ _
            exact (QuotientGroup.eq_one_iff g).mp h1
          have hH1 : H₁ = ⊥ := by
            have := disjoint_iff.mp h₁.disjoint; rwa [hNtop, top_inf_eq] at this
          have hH2 : H₂ = ⊥ := by
            have := disjoint_iff.mp h₂.disjoint; rwa [hNtop, top_inf_eq] at this
          rw [hH1, hH2, Subgroup.map_bot]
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
            have hP1 : IsPGroup p H₁ := IsPGroup.of_card (by rw [hcard1, pow_one])
            have hP2 : IsPGroup p H₂ := IsPGroup.of_card (by rw [hcard2, pow_one])
            obtain ⟨P₁, hH₁P₁⟩ := hP1.exists_le_sylow
            obtain ⟨P₂, hH₂P₂⟩ := hP2.exists_le_sylow
            have hcardG_eq : Nat.card G = Nat.card N * p := by
              have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
              rw [← Subgroup.index_eq_card, mul_comm] at hmul
              exact hmul
            have hSylow_eq : ∀ (H : Subgroup G) (P : Sylow p G), H ≤ P.toSubgroup →
                Nat.card H = p → P.toSubgroup = H := fun H P hHP hcardH => by
              obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
              have hdvdG : Nat.card P.toSubgroup ∣ Nat.card G :=
                Subgroup.card_subgroup_dvd_card P.toSubgroup
              rw [hcardG_eq, hk] at hdvdG
              have hcop_pk : Nat.Coprime (Nat.card N) (p ^ k) := hcop.pow_right k
              have hdvd_p : p ^ k ∣ p := hcop_pk.symm.dvd_of_dvd_mul_left hdvdG
              have hle_p : Nat.card P.toSubgroup ≤ p := by
                rw [hk]
                exact Nat.le_of_dvd hp'.pos hdvd_p
              exact (Subgroup.eq_of_le_of_card_ge hHP (by omega)).symm
            have hP1_eq : P₁.toSubgroup = H₁ := hSylow_eq H₁ P₁ hH₁P₁ hcard1
            have hP2_eq : P₂.toSubgroup = H₂ := hSylow_eq H₂ P₂ hH₂P₂ hcard2
            obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P₂
            refine ⟨g, ?_⟩
            have hsub_eq : (g • P₁).toSubgroup = P₂.toSubgroup := congrArg Sylow.toSubgroup hg
            rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def, hP1_eq, hP2_eq] at hsub_eq
            exact hsub_eq.symm
          · -- Composite solvable `G ⧸ N`: pick proper nontrivial normal `R ⊴ G ⧸ N`.
            have hexR : ∃ R : Subgroup (G ⧸ N), R.Normal ∧ R ≠ ⊥ ∧ R ≠ ⊤ := by
              by_contra hnone
              push Not at hnone
              apply hsimpQ
              refine ⟨fun R hR => ?_⟩
              by_cases hbot : R = ⊥
              · exact Or.inl hbot
              · exact Or.inr (hnone R hR hbot)
            obtain ⟨R, hR_norm, hR_ne_bot, hR_ne_top⟩ := hexR
            let πN := QuotientGroup.mk' N
            have hsurjN : Function.Surjective πN := QuotientGroup.mk'_surjective N
            let K : Subgroup G := R.comap πN
            have hK_norm : K.Normal := hR_norm.comap πN
            have hNK : N ≤ K := fun x hx => by
              change πN x ∈ R
              rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
              exact R.one_mem
            have hK_ne_top : K ≠ ⊤ := fun htop => by
              apply hR_ne_top
              apply le_antisymm le_top
              intro q _
              obtain ⟨g, rfl⟩ := hsurjN q
              have hgK : g ∈ K := htop ▸ Subgroup.mem_top g
              exact hgK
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
                have hhK : h ∈ K := by
                  have : h = a⁻¹ * x := by
                    calc h = a⁻¹ * (a * h) := by group
                      _ = a⁻¹ * x := by rw [← hEq]
                  rw [this]
                  exact K.mul_mem (K.inv_mem (hNK ha)) hxK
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
              let e := hL1K.symm.QuotientMulEquiv.symm
              let eQ := h₁.symm.QuotientMulEquiv.symm
              have hsolvH1 : Group.IsSolvable H₁ :=
                Group.isSolvable_of_isSolvable_injective (f := eQ.toMonoidHom) eQ.injective
              have hsolvL1 : Group.IsSolvable L₁_K := by
                let f : L₁_K →* H₁ :=
                  { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
                    map_one' := rfl
                    map_mul' := fun _ _ => rfl }
                exact Group.isSolvable_of_isSolvable_injective (f := f) fun a b h =>
                  Subtype.ext (Subtype.ext (congrArg (Subtype.val : H₁ → G) h))
              exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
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
                have hconjK : (MulAut.conj x ⟨w, hwK⟩ : K) ∈ H₂.subgroupOf K := by
                  rw [hx]; exact ⟨⟨w, hwK⟩, hw1, rfl⟩
                exact ⟨hconjK, hzK⟩
              · rintro ⟨hz2, hzK⟩
                have hzL2 : (⟨z, hzK⟩ : K) ∈ H₂.subgroupOf K := hz2
                rw [hx] at hzL2
                obtain ⟨⟨w, hwK⟩, hw1, hwEq⟩ := hzL2
                have hval : x.val * w * x.val⁻¹ = z := congrArg Subtype.val hwEq
                exact ⟨⟨w, hw1, hval⟩, hzK⟩
            have hL_ne_bot : L ≠ ⊥ := by
              intro hLbot
              apply hR_ne_bot
              apply le_antisymm ?_ bot_le
              intro q hqR
              obtain ⟨g, rfl⟩ := hsurjN q
              have hgK : g ∈ K := hqR
              obtain ⟨a, ha, h, hh, hEq⟩ := isComplement'_mul_exists h₂ g
              have hhK : h ∈ K := by
                have : h = a⁻¹ * g := by
                  calc h = a⁻¹ * (a * h) := by group
                    _ = a⁻¹ * g := by rw [← hEq]
                rw [this]
                exact K.mul_mem (K.inv_mem (hNK ha)) hgK
              have hh1 : h = 1 := Subgroup.mem_bot.mp (hLbot ▸ ⟨hh, hhK⟩)
              rw [hEq, hh1, mul_one, Subgroup.mem_bot, QuotientGroup.mk'_apply,
                QuotientGroup.eq_one_iff]
              exact ha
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
                have hconj := hK_norm.conj_mem _ hzK h⁻¹
                have h2conj : h⁻¹ * (h * z * h⁻¹) * h = z := by group
                refine ⟨?_, ?_⟩
                · rw [← h2conj]; exact H.mul_mem (H.mul_mem (H.inv_mem hh) hzH) hh
                · simpa only [inv_inv, h2conj] using hconj
            have hH2_le_M : H₂ ≤ M := hH_le_M H₂ rfl
            have hH1'_le_M : H₁' ≤ M := hH_le_M H₁' hL_eq
            let L_M : Subgroup M := L.subgroupOf M
            have hLM_norm : L_M.Normal := Subgroup.normal_subgroupOf_of_le_normalizer le_rfl
            let πL := QuotientGroup.mk' L_M
            have hsurjL : Function.Surjective πL := QuotientGroup.mk'_surjective L_M
            have hcardMbar_lt : Nat.card (M ⧸ L_M) < m := by
              rw [← hcardG]
              have hntL : Nontrivial L_M := by
                by_contra hsub
                have hss : Subsingleton L_M := not_nontrivial_iff_subsingleton.mp hsub
                apply hL_ne_bot
                apply le_antisymm ?_ bot_le
                intro z hz
                exact Subgroup.mem_bot.mpr
                  (congrArg (fun a : L_M => a.val.val)
                    (Subsingleton.elim ⟨⟨z, hL_le_M hz⟩, hz⟩ (1 : L_M)))
              have h1L : 1 < Nat.card L_M := Finite.one_lt_card
              have hmulM := Subgroup.card_eq_card_quotient_mul_card_subgroup L_M
              have hmulG := Subgroup.card_eq_card_quotient_mul_card_subgroup M
              have hposMbar : 0 < Nat.card (M ⧸ L_M) := Nat.card_pos
              have hposGM : 0 < Nat.card (G ⧸ M) := Nat.card_pos
              nlinarith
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
                have hdiffM : (⟨a, haM⟩ : M)⁻¹ * ⟨h, hhM⟩ ∈ L_M := by
                  have h1 : πL ((⟨a, haM⟩ : M)⁻¹ * ⟨h, hhM⟩) = 1 := by
                    rw [map_mul, map_inv, hEq, inv_mul_cancel]
                  exact (QuotientGroup.eq_one_iff (N := L_M) _).mp h1
                have hdiff : a⁻¹ * h ∈ L := hdiffM
                have haH : a ∈ H := by
                  have : a = h * (a⁻¹ * h)⁻¹ := by group
                  rw [this]
                  exact H.mul_mem hhH (H.inv_mem (hLH hdiff))
                have ha1 : a = 1 :=
                  Subgroup.mem_bot.mp ((disjoint_iff.mp hH.disjoint) ▸ ⟨haN, haH⟩)
                have hMk : (⟨a, haM⟩ : M) = 1 := Subtype.ext ha1
                rw [Subgroup.mem_bot, hMk, map_one]
              · apply le_antisymm le_top
                intro q _
                obtain ⟨⟨g, hgM⟩, rfl⟩ := hsurjL q
                obtain ⟨a, ha, h, hh, hEq⟩ := isComplement'_mul_exists hH g
                have haM : a ∈ M := by
                  have : a = g * h⁻¹ := by
                    calc a = (a * h) * h⁻¹ := by group
                      _ = g * h⁻¹ := by rw [← hEq]
                  rw [this]
                  exact M.mul_mem hgM (M.inv_mem (hHM hh))
                have hg_prod : (⟨g, hgM⟩ : M) = ⟨a, haM⟩ * ⟨h, hHM hh⟩ := Subtype.ext hEq
                rw [hg_prod, map_mul]
                exact Subgroup.mul_mem _
                  (Subgroup.mem_sup_left ⟨⟨a, haM⟩, ha, rfl⟩)
                  (Subgroup.mem_sup_right ⟨⟨h, hHM hh⟩, hh, rfl⟩)
            have hL_le_H1' : L ≤ H₁' := by rw [← hL_eq]; exact inf_le_left
            have h1'' : Nbar.IsComplement' H₁'' := hcomp_Mbar h1' hH1'_le_M hL_le_H1'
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
              let e := h2''.symm.QuotientMulEquiv.symm
              let eQ := h₂.symm.QuotientMulEquiv.symm
              have hsolvH2 : Group.IsSolvable H₂ :=
                Group.isSolvable_of_isSolvable_injective (f := eQ.toMonoidHom) eQ.injective
              have hsolvH2M : Group.IsSolvable (H₂.subgroupOf M) :=
                Group.isSolvable_of_isSolvable_injective
                  (f := (Subgroup.subgroupOfEquivOfLe hH2_le_M).toMonoidHom)
                  (Subgroup.subgroupOfEquivOfLe hH2_le_M).injective
              have hsolvH2'' : Group.IsSolvable H₂'' := by
                let φH : H₂.subgroupOf M →* H₂'' :=
                  (πL.comp (H₂.subgroupOf M).subtype).codRestrict H₂'' fun ⟨m, hm⟩ => ⟨m, hm, rfl⟩
                have hsurjH : Function.Surjective φH := by
                  rintro ⟨_, m, hm, rfl⟩; exact ⟨⟨m, hm⟩, rfl⟩
                exact Group.isSolvable_of_surjective hsurjH
              exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
            obtain ⟨ybar, hybar⟩ := ih (Nat.card (M ⧸ L_M)) hcardMbar_lt (M ⧸ L_M) rfl
              Nbar hcop_Mbar (Or.inr hsolv_Mbar) h1'' h2''
            obtain ⟨y, rfl⟩ := hsurjL ybar
            refine ⟨y.val * x.val, ?_⟩
            have hle : H₁.map (MulAut.conj (y.val * x.val)).toMonoidHom ≤ H₂ := by
              rintro _ ⟨h, hh1, rfl⟩
              have hxH : x.val * h * x.val⁻¹ ∈ H₁' := ⟨h, hh1, rfl⟩
              have hq1 : πL ⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩ ∈ H₁'' :=
                ⟨⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩, hxH, rfl⟩
              have hq2 : MulAut.conj (πL y) (πL ⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩) ∈ H₂'' := by
                rw [hybar]
                exact ⟨πL ⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩, hq1, rfl⟩
              obtain ⟨⟨h₂, hh₂M⟩, hh₂, hEq⟩ := hq2
              have hprod_eq : πL (y * ⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩ * y⁻¹) =
                  πL ⟨h₂, hh₂M⟩ := by
                rw [map_mul, map_mul, map_inv]
                exact hEq.symm
              have hdiffM : (y * ⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩ * y⁻¹) *
                  ⟨h₂, hh₂M⟩⁻¹ ∈ L_M := by
                have h1 : πL ((y * ⟨x.val * h * x.val⁻¹, hH1'_le_M hxH⟩ * y⁻¹) *
                    ⟨h₂, hh₂M⟩⁻¹) = 1 := by
                  rw [map_mul, map_inv, hprod_eq, mul_inv_cancel]
                exact (QuotientGroup.eq_one_iff (N := L_M) _).mp h1
              have hdiff : (y.val * (x.val * h * x.val⁻¹) * y.val⁻¹) * h₂⁻¹ ∈ L := hdiffM
              have hrew : (MulAut.conj (y.val * x.val)).toMonoidHom h =
                  ((y.val * (x.val * h * x.val⁻¹) * y.val⁻¹) * h₂⁻¹) * h₂ := by
                change y.val * x.val * h * (y.val * x.val)⁻¹ = _
                group
              rw [hrew]
              exact H₂.mul_mem hdiff.left hh₂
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
      have hH1 : H₁ = ⊥ := by
        have := disjoint_iff.mp h₁.disjoint; rwa [hNtop, top_inf_eq] at this
      have hH2 : H₂ = ⊥ := by
        have := disjoint_iff.mp h₂.disjoint; rwa [hNtop, top_inf_eq] at this
      exact ⟨1, N.one_mem, by rw [hH1, hH2, Subgroup.map_bot]⟩
    · rw [hidx0, Nat.coprime_zero_right] at hcop
      have hsub : Subsingleton N := (Nat.card_eq_one_iff_unique.mp hcop).left
      have hNbot : N = ⊥ := by
        apply le_antisymm ?_ bot_le
        intro x hx
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (1 : N)))
      have hH1 : H₁ = ⊤ := by have := h₁.sup_eq_top; rwa [hNbot, bot_sup_eq] at this
      have hH2 : H₂ = ⊤ := by have := h₂.sup_eq_top; rwa [hNbot, bot_sup_eq] at this
      refine ⟨1, N.one_mem, ?_⟩
      rw [hH1, hH2]
      ext x
      simp only [Subgroup.mem_top, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, one_mul, inv_one, mul_one, true_and, exists_eq]

/-! ### 3. Fitting's (1938) theorem, `fittingSubgrp G`, `O_p(G)` cores, & self-centralizer -/

private theorem commutator_le_of_sup_right {G : Type u} [Group G] {A B₁ B₂ C : Subgroup G}
    [hC : C.Normal] (h1 : ⁅A, B₁⁆ ≤ C) (h2 : ⁅A, B₂⁆ ≤ C) :
    ⁅A, B₁ ⊔ B₂⁆ ≤ C := by
  rw [Subgroup.commutator_le]
  intro a ha
  let S : Subgroup G :=
    { carrier := {b | a * b * a⁻¹ * b⁻¹ ∈ C}
      one_mem' := by
        change a * 1 * a⁻¹ * 1⁻¹ ∈ C
        simp only [mul_one, inv_one, mul_inv_cancel, C.one_mem]
      mul_mem' := by
        intro x y hx hy
        have hEq : a * (x * y) * a⁻¹ * (x * y)⁻¹ =
            (a * x * a⁻¹ * x⁻¹) * (x * (a * y * a⁻¹ * y⁻¹) * x⁻¹) := by group
        change a * (x * y) * a⁻¹ * (x * y)⁻¹ ∈ C
        rw [hEq]
        exact C.mul_mem hx (hC.conj_mem _ hy x)
      inv_mem' := by
        intro x hx
        have hEq : a * x⁻¹ * a⁻¹ * x⁻¹⁻¹ = x⁻¹ * (a * x * a⁻¹ * x⁻¹)⁻¹ * x := by group
        change a * x⁻¹ * a⁻¹ * x⁻¹⁻¹ ∈ C
        rw [hEq]
        have hconj := hC.conj_mem _ (C.inv_mem hx) x⁻¹
        simpa only [inv_inv] using hconj }
  have hB1 : B₁ ≤ S := fun b hb => h1 (Subgroup.commutator_mem_commutator ha hb)
  have hB2 : B₂ ≤ S := fun b hb => h2 (Subgroup.commutator_mem_commutator ha hb)
  intro b hb
  exact (sup_le hB1 hB2) hb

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
    induction n with
    | zero => exact Subgroup.normal_top
    | succ n _ =>
      induction n with
      | zero => exact hA
      | succ n ih => exact Subgroup.commutator_normal (A.lowerCentralSeries n) A
  have hΓ_comm_le : ∀ (A : Subgroup G) [A.Normal] (n : ℕ), ⁅Γ A n, A⁆ ≤ Γ A (n + 1) := by
    intro A hA n
    match n with
    | 0 =>
      rw [Subgroup.commutator_le]
      intro g _ a ha
      change g * a * g⁻¹ * a⁻¹ ∈ A
      exact A.mul_mem (hA.conj_mem a ha g) (A.inv_mem ha)
    | n + 1 => exact le_rfl
  have hΓ_anti : ∀ (A : Subgroup G) [A.Normal], Antitone (Γ A) := by
    intro A hA
    refine antitone_nat_of_succ_le fun n => ?_
    match n with
    | 0 => exact le_top
    | n + 1 => exact A.lowerCentralSeries_antitone (Nat.le_succ n)
  let M : ℕ → Subgroup G := fun n =>
    ⨆ p : {q : ℕ × ℕ // q.fst + q.snd = n + 1}, Γ H p.val.fst ⊓ Γ K p.val.snd
  have hM_norm : ∀ n : ℕ, (M n).Normal := fun n =>
    @Subgroup.iSup_normal _ _ _ _ fun p => by
      have := hΓ_norm H p.val.fst
      have := hΓ_norm K p.val.snd
      exact Subgroup.normal_inf_normal _ _
  have hM_step : ∀ n : ℕ, ⁅M n, H ⊔ K⁆ ≤ M (n + 1) := fun n => by
    have := hM_norm (n + 1)
    apply commutator_le_of_sup_right
    · apply commutator_le_of_iSup_left
      intro p
      have hle1 : ⁅Γ H p.val.fst ⊓ Γ K p.val.snd, H⁆ ≤ Γ H (p.val.fst + 1) :=
        (Subgroup.commutator_mono inf_le_left le_rfl).trans (hΓ_comm_le H p.val.fst)
      have hle2 : ⁅Γ H p.val.fst ⊓ Γ K p.val.snd, H⁆ ≤ Γ K p.val.snd := by
        have := hΓ_norm K p.val.snd
        exact (Subgroup.commutator_mono inf_le_right le_rfl).trans
          (Subgroup.commutator_le_left (Γ K p.val.snd) H)
      exact (le_inf hle1 hle2).trans (le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = n + 2} =>
        Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(p.val.fst + 1, p.val.snd), by have := p.property; omega⟩)
    · apply commutator_le_of_iSup_left
      intro p
      have hle1 : ⁅Γ H p.val.fst ⊓ Γ K p.val.snd, K⁆ ≤ Γ H p.val.fst := by
        have := hΓ_norm H p.val.fst
        exact (Subgroup.commutator_mono inf_le_left le_rfl).trans
          (Subgroup.commutator_le_left (Γ H p.val.fst) K)
      have hle2 : ⁅Γ H p.val.fst ⊓ Γ K p.val.snd, K⁆ ≤ Γ K (p.val.snd + 1) :=
        (Subgroup.commutator_mono inf_le_right le_rfl).trans (hΓ_comm_le K p.val.snd)
      exact (le_inf hle1 hle2).trans (le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = n + 2} =>
        Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(p.val.fst, p.val.snd + 1), by have := p.property; omega⟩)
  have hbound : ∀ n : ℕ, (H ⊔ K).lowerCentralSeries n ≤ M n := by
    intro n
    induction n with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      apply sup_le
      · have h10 : H = Γ H 1 ⊓ Γ K 0 := (inf_top_eq H).symm
        rw [h10]
        exact le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = 1} =>
          Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(1, 0), rfl⟩
      · have h01 : K = Γ H 0 ⊓ Γ K 1 := (top_inf_eq K).symm
        rw [h01]
        exact le_iSup (fun q : {r : ℕ × ℕ // r.fst + r.snd = 1} =>
          Γ H q.val.fst ⊓ Γ K q.val.snd) ⟨(0, 1), rfl⟩
    | succ n ihn =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact (Subgroup.commutator_mono ihn le_rfl).trans (hM_step n)
  have hMcd : M (c + d) = ⊥ := by
    apply le_antisymm ?_ bot_le
    refine iSup_le fun p => ?_
    have hsum : p.val.fst + p.val.snd = c + d + 1 := p.property
    by_cases hci : c + 1 ≤ p.val.fst
    · calc Γ H p.val.fst ⊓ Γ K p.val.snd
          ≤ Γ H p.val.fst := inf_le_left
        _ ≤ Γ H (c + 1) := hΓ_anti H hci
        _ = ⊥ := by
          change H.lowerCentralSeries c = ⊥
          rw [← Subgroup.top_subtype_lowerCentralSeries, hc, Subgroup.map_bot]
    · have hdj : d + 1 ≤ p.val.snd := by omega
      calc Γ H p.val.fst ⊓ Γ K p.val.snd
          ≤ Γ K p.val.snd := inf_le_right
        _ ≤ Γ K (d + 1) := hΓ_anti K hdj
        _ = ⊥ := by
          change K.lowerCentralSeries d = ⊥
          rw [← Subgroup.top_subtype_lowerCentralSeries, hd, Subgroup.map_bot]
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
  apply le_antisymm (hle φ)
  intro x hx
  have hmem : φ.symm x ∈ fittingSubgrp G := hle φ.symm ⟨x, hx, rfl⟩
  exact ⟨φ.symm x, hmem, φ.apply_symm_apply x⟩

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
      simp only [Finset.sup_empty]
      refine ⟨Subgroup.normal_bot, ?_⟩
      exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr
        ⟨0, Subsingleton.elim (⊤ : Subgroup (⊥ : Subgroup G)) ⊥⟩
    | @insert A T hAT ih =>
      intro hall
      rw [Finset.sup_insert]
      have hA := hall A (Finset.mem_insert_self A T)
      have hT := ih fun K hK => hall K (Finset.mem_insert_of_mem hK)
      have := hA.left
      have := hT.left
      exact ⟨Subgroup.sup_normal A _,
        fitting_sup_isNilpotent A (T.sup (id : Subgroup G → Subgroup G)) hA.right hT.right⟩
  have hSeq : S.sup (id : Subgroup G → Subgroup G) = fittingSubgrp G := by
    apply le_antisymm
    · refine Finset.sup_le fun K hK => ?_
      have hKp := (Finset.mem_filter.mp hK).right
      exact le_iSup (fun L : {M : Subgroup G // M.Normal ∧ Group.IsNilpotent M} => L.val)
        ⟨K, hKp⟩
    · refine iSup_le fun H => ?_
      have hmem : H.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.property⟩
      exact Finset.le_sup (f := (id : Subgroup G → Subgroup G)) hmem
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
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, sylowPCore, Subgroup.mem_iInf]
  constructor
  · rintro ⟨y, hy, rfl⟩ P
    have hyP := hy (φ.symm • P)
    rw [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hyP
    obtain ⟨z, hzP, hzEq⟩ := hyP
    have hzEq' : φ.symm z = y := hzEq
    have hzx : φ y = z := by rw [← hzEq', φ.apply_symm_apply]
    exact hzx.symm ▸ hzP
  · intro hx
    refine ⟨φ.symm x, fun P => ?_, φ.apply_symm_apply x⟩
    have hxP := hx (φ • P)
    rw [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hxP
    obtain ⟨z, hzP, hzEq⟩ := hxP
    have hzEq' : φ z = x := hzEq
    have hzx : φ.symm x = z := by rw [← hzEq', φ.symm_apply_apply]
    exact hzx.symm ▸ hzP

/-- `sylowPCore p G` is a `p`-group unconditionally in `p` and `G`. -/
theorem sylowPCore_isPGroup (p : ℕ) (G : Type u) [Group G] :
    IsPGroup p (sylowPCore p G) := by
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  have hle : sylowPCore p G ≤ P.toSubgroup := iInf_le _ P
  intro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hle hx⟩
  exact ⟨k, Subtype.ext (congrArg (Subtype.val : P.toSubgroup → G) hk)⟩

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
    have hconj := hK.conj_mem x hxK g⁻¹
    simpa only [inv_inv] using hconj
  have hmem : MulAut.conj g (g⁻¹ * x * g) ∈ Q.toSubgroup.map (MulAut.conj g).toMonoidHom :=
    ⟨g⁻¹ * x * g, hKQ hx', rfl⟩
  rw [hQP] at hmem
  have hEq : MulAut.conj g (g⁻¹ * x * g) = x := by
    change g * (g⁻¹ * x * g) * g⁻¹ = x; group
  rwa [hEq] at hmem

/-- In every finite group `G`, the Fitting subgroup decomposes as the join of its Sylow `p`-cores:
`fittingSubgrp G = ⨆ p, sylowPCore p G`. -/
theorem fittingSubgrp_eq_iSup_sylowPCore (G : Type u) [Group G] [Finite G] :
    fittingSubgrp G = ⨆ p : {q : ℕ // q.Prime}, sylowPCore p.val G := by
  let U : Subgroup G := ⨆ p : {q : ℕ // q.Prime}, sylowPCore p.val G
  have hU_le_F : U ≤ fittingSubgrp G := by
    refine iSup_le fun p => ?_
    have : Fact p.val.Prime := ⟨p.property⟩
    exact (le_fittingSubgrp_iff_isNilpotent inferInstance).mp (sylowPCore_isNilpotent p.val G)
  have hF_le_U : fittingSubgrp G ≤ U := by
    let F := fittingSubgrp G
    have : Group.IsNilpotent F := fittingSubgrp_isNilpotent G
    let U_F : Subgroup F := U.subgroupOf F
    by_contra hnot
    have hUF_ne_top : U_F ≠ ⊤ := fun htop => hnot fun x hxF => by
      have hmem : (⟨x, hxF⟩ : F) ∈ U_F := htop.symm ▸ Subgroup.mem_top (⟨x, hxF⟩ : F)
      exact hmem
    have hntQ : Nontrivial (F ⧸ U_F) := QuotientGroup.nontrivial_iff.mpr hUF_ne_top
    have h1Q : 1 < Nat.card (F ⧸ U_F) := Finite.one_lt_card
    let p := (Nat.card (F ⧸ U_F)).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ Nat.card (F ⧸ U_F) := Nat.minFac_dvd _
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
            have hconj := hF_norm.conj_mem x.val x.property g⁻¹
            simpa only [inv_inv] using hconj⟩
          left_inv := fun x => Subtype.ext (by change g⁻¹ * (g * x.val * g⁻¹) * g = x.val; group)
          right_inv := fun x => Subtype.ext (by change g * (g⁻¹ * x.val * g) * g⁻¹ = x.val; group)
          map_mul' := fun x y => Subtype.ext (by
            change g * (x.val * y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹); group) }
      obtain ⟨b, hb⟩ := MulAction.exists_smul_eq F Q (φ • Q)
      have hQ_eq : (φ • Q).toSubgroup = Q.toSubgroup := by
        have h1 := congrArg Sylow.toSubgroup hb.symm
        rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h1
        rw [h1]
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          change b * z * b⁻¹ ∈ Q.toSubgroup
          exact hQ_norm_F.conj_mem z hz b
        · intro hy
          refine ⟨b⁻¹ * y * b, ?_, ?_⟩
          · have hconj := hQ_norm_F.conj_mem y hy b⁻¹
            rw [inv_inv] at hconj
            exact hconj
          · change b * (b⁻¹ * y * b) * b⁻¹ = y; group
      have hmem : φ a ∈ (φ • Q).toSubgroup := by
        rw [Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
        exact ⟨a, haQ, rfl⟩
      rw [hQ_eq] at hmem
      exact ⟨φ a, hmem, rfl⟩
    have hQ_pg : IsPGroup p (Q.toSubgroup.map F.subtype) := by
      rintro ⟨_, a, haQ, rfl⟩
      obtain ⟨k, hk⟩ := Q.isPGroup ⟨a, haQ⟩
      exact ⟨k, Subtype.ext (congrArg (fun z : Q.toSubgroup => z.val.val) hk)⟩
    have hQ_le_core : Q.toSubgroup.map F.subtype ≤ sylowPCore p G :=
      le_sylowPCore_of_normal_isPGroup hQ_norm_G hQ_pg
    have hQ_le_UF : Q.toSubgroup ≤ U_F := fun a haQ =>
      (le_iSup (fun q : {r : ℕ // r.Prime} => sylowPCore q.val G) ⟨p, hp⟩)
        (hQ_le_core ⟨a, haQ, rfl⟩)
    have hdvd_idx : U_F.index ∣ Q.toSubgroup.index := Subgroup.index_dvd_of_le hQ_le_UF
    rw [Subgroup.index_eq_card] at hdvd_idx
    exact Q.not_dvd_index (hp_dvd.trans hdvd_idx)
  exact le_antisymm hF_le_U hU_le_F

/-- Distinct prime Sylow cores intersect trivially: `O_p(G) ⊓ O_q(G) = ⊥`. -/
theorem sylowPCore_inf_eq_bot {G : Type u} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    sylowPCore p G ⊓ sylowPCore q G = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let K := sylowPCore p G ⊓ sylowPCore q G
  have hKp : IsPGroup p K := fun ⟨x, hx⟩ => by
    obtain ⟨k, hk⟩ := sylowPCore_isPGroup p G ⟨x, hx.left⟩
    exact ⟨k, Subtype.ext (congrArg (Subtype.val : sylowPCore p G → G) hk)⟩
  have hKq : IsPGroup q K := fun ⟨x, hx⟩ => by
    obtain ⟨k, hk⟩ := sylowPCore_isPGroup q G ⟨x, hx.right⟩
    exact ⟨k, Subtype.ext (congrArg (Subtype.val : sylowPCore q G → G) hk)⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hKp
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hKq
  have hcop_pq : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  have hcard1 : Nat.card K = 1 := by
    have heq : p ^ a = q ^ b := ha.symm.trans hb
    rw [← heq, Nat.coprime_self] at hcop_pq
    rw [ha, hcop_pq]
  have hsub : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hcard1).left
  apply le_antisymm ?_ bot_le
  intro x hx
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (1 : K)))

/-- Distinct prime Sylow cores commute elementwise. -/
theorem sylowPCore_commute {G : Type u} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x y : G} (hx : x ∈ sylowPCore p G) (hy : y ∈ sylowPCore q G) :
    x * y = y * x := by
  have hNp : (sylowPCore p G).Normal := inferInstance
  have hNq : (sylowPCore q G).Normal := inferInstance
  have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ sylowPCore p G ⊓ sylowPCore q G := by
    refine ⟨?_, ?_⟩
    · have hconj := hNp.conj_mem x⁻¹ ((sylowPCore p G).inv_mem hx) y
      have : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
      rw [this]
      exact (sylowPCore p G).mul_mem hx hconj
    · have hconj := hNq.conj_mem y hy x
      exact (sylowPCore q G).mul_mem hconj ((sylowPCore q G).inv_mem hy)
  rw [sylowPCore_inf_eq_bot hp hq hpq, Subgroup.mem_bot] at hcomm_mem
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = 1 * (y * x) := by rw [hcomm_mem]
    _ = y * x := one_mul _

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
  have hD_succ : ∀ k : ℕ, D (k + 1) = ⁅D k, D k⁆ := fun k => by
    change ⁅Subgroup.derivedSeries C k, Subgroup.derivedSeries C k⁆.map C.subtype = ⁅D k, D k⁆
    exact Subgroup.map_commutator _ _ C.subtype
  have hD_le_C : ∀ k : ℕ, D k ≤ C := fun k => Subgroup.map_subtype_le _
  have hD_norm : ∀ k : ℕ, (D k).Normal := by
    intro k
    induction k with
    | zero => rw [hD_zero]; exact hC_norm
    | succ k _ => rw [hD_succ]; exact Subgroup.commutator_normal (D k) (D k)
  have hC_solv : Group.IsSolvable C := Group.isSolvable_of_isSolvable_injective C.subtype_injective
  have hex_le : ∃ k : ℕ, D k ≤ F := by
    obtain ⟨n, hn⟩ := hC_solv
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
  have hA_not_le : ¬ A ≤ F := Nat.find_min hex_le (by omega)
  have hA_comm_le : ⁅A, A⁆ ≤ F := by
    have : m - 1 + 1 = m := by omega
    rw [← hD_succ (m - 1), this]
    exact hm_le
  have hA_le_C : A ≤ C := hD_le_C (m - 1)
  have hA_norm : A.Normal := hD_norm (m - 1)
  have hA_lcs2 : Subgroup.lowerCentralSeries (⊤ : Subgroup A) 2 = ⊥ := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.top_subtype_lowerCentralSeries, Subgroup.map_bot]
    change ⁅⁅A, A⁆, A⁆ = ⊥
    apply le_antisymm ?_ bot_le
    rw [Subgroup.commutator_le]
    intro u hu a ha
    have huF : u ∈ F := hA_comm_le hu
    have haC : a ∈ C := hA_le_C ha
    have hcomm : u * a = a * u := Subgroup.mem_centralizer_iff.mp haC u huF
    rw [Subgroup.mem_bot]
    calc u * a * u⁻¹ * a⁻¹ = (a * u) * u⁻¹ * a⁻¹ := by rw [hcomm]
      _ = 1 := by group
  have hA_nilp : Group.IsNilpotent A :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, hA_lcs2⟩
  exact hA_not_le ((le_fittingSubgrp_iff_isNilpotent hA_norm).mp hA_nilp)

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
    have : Group.IsNilpotent H.val := H.property.2
    have : Group.IsNilpotent (⊤ : Subgroup G) := htop ▸ inferInstance
    have : Group.IsNilpotent G :=
      Group.nilpotent_of_mulEquiv (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)
    exact hnsolv inferInstance

/-- In every non-solvable simple group `G`, the Fitting self-centralizer inclusion fails:
`¬ (Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G)`. -/
theorem centralizer_fittingSubgrp_not_le_of_isSimpleGroup_not_isSolvable (G : Type u) [Group G]
    [hG : IsSimpleGroup G] (hnsolv : ¬ Group.IsSolvable G) :
    ¬ (Subgroup.centralizer (fittingSubgrp G : Set G) ≤ fittingSubgrp G) := by
  rw [fittingSubgrp_eq_bot_of_isSimpleGroup_not_isSolvable G hnsolv]
  intro hle
  obtain ⟨a, b, hab⟩ := hG.toNontrivial
  have ha_c : a ∈ Subgroup.centralizer ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Subgroup.mem_bot.mp hx, one_mul, mul_one]
  have hb_c : b ∈ Subgroup.centralizer ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Subgroup.mem_bot.mp hx, one_mul, mul_one]
  exact hab ((Subgroup.mem_bot.mp (hle ha_c)).trans (Subgroup.mem_bot.mp (hle hb_c)).symm)

end Cslib.GroupTheory.JordanHolderAndSchurZassenhaus
