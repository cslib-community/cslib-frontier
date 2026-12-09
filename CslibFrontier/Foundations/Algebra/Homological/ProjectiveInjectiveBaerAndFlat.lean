/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.ULift
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Ring

/-!
# Projective Modules, Baer's Criterion, Eckmann–Schopf Coinduction, and Equational Flatness

Computable, purely module-theoretic formalization of projective, injective, and flat module theory
built directly on Mathlib's `Module.Projective`, `Module.Baer` / `Module.Injective`, `Module.Flat`,
and `nonZeroDivisors R` (zero `Real`, zero `Complex`, zero `CategoryTheory`):

1. **Projective modules (4-way equivalence, `Hom` exactness, and local freeness):**
   `Module.Projective R P` proved equivalent to splitting of every surjection onto `P`, being a
   direct summand of a free `R`-module `ι →₀ R`, admitting a dual projective basis, and exactness
   of `Hom_R(P, ·)`, plus freeness of every finitely generated projective module over any local
   commutative ring (`fg_projMod_localRing_free`, contrasted with the non-free projective ideal
   `span {3}` in `ZMod 6`).
2. **Injective modules, R. Baer's (1940) criterion, PID divisibility, and enough injectives:**
   `Module.Baer R E` characterized via extension along injective linear maps (`Module.Baer` ↔
   extension in `Type (max u v)`, implying universal extension across all universes,
   `Module.Injective R E`, and product closure), exactness of contravariant `Hom_R(·, E)`,
   two-way equivalence `Module.Baer R E ↔ IsDivisibleMod R E` over every principal ideal domain
   (instantiated on `ℚ` and `RatModInt = ℚ ⧸ ℤ` versus non-injective `ℤ`), and enough injectives
   over every commutative ring `R` via B. Eckmann and A. Schopf's (1953) coinduction embedding
   `embedIntoInjMod R M` into a product of copies of `CoindInt R RatModInt`.
3. **Bourbaki (1961) / V. E. Govorov (1965) / D. Lazard (1969) equational flatness:**
   two-way equivalence between syzygy-matrix flatness `IsEquatFlatMod R F` and Mathlib's
   `Module.Flat R F`, projective implies flat, directed-union and localization flatness, and PID
   equivalence `flat ↔ torsion-free` (instantiated on flat non-projective `ℚ` and non-flat
   `ZMod 2` over `ℤ`).

## References

* R. Baer, *Abelian groups that are direct summands of every containing abelian group*,
  *Bull. Amer. Math. Soc.* 46 (1940), 800–806
* B. Eckmann and A. Schopf, *Über injektive Moduln*, *Arch. Math.* 4 (1953), 75–78
* I. Kaplansky, *Projective modules*, *Ann. of Math.* 68 (1958), 372–377
* N. Bourbaki, *Algèbre Commutative*, Chap. I (1961)
* V. E. Govorov, *On flat modules*, *Siberian Math. J.* 6 (1965)
* D. Lazard, *Autour de la platitude*, *Bull. Soc. Math. France* 97 (1969), 81–128
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat

open scoped BigOperators Pointwise TensorProduct

universe u v w₁ w₂

/-! ### 1. Projective modules: 4-way equivalence, `Hom` exactness, and local freeness -/

section ProjectivePrivate

private theorem projMod_summand_of_split {R : Type u} {P : Type v} [CommRing R]
    [AddCommGroup P] [Module R P]
    (hsplit : ∀ ⦃M : Type (max u v)⦄ [AddCommGroup M] [Module R M] (π : M →ₗ[R] P),
      Function.Surjective π → ∃ s : P →ₗ[R] M, π.comp s = LinearMap.id) :
    ∃ (ι : Type (max u v)) (Q : Type (max u v)) (_ : AddCommGroup Q) (_ : Module R Q),
      Nonempty ((P × Q) ≃ₗ[R] (ι →₀ R)) := by
  let ι : Type (max u v) := ULift.{u} P
  let π : (ι →₀ R) →ₗ[R] P := Finsupp.linearCombination R (fun x : ι => x.down)
  have hπ : Function.Surjective π := fun p =>
    ⟨Finsupp.single (ULift.up p) 1, by simp only [π, Finsupp.linearCombination_single, one_smul]⟩
  obtain ⟨s, hs⟩ := hsplit π hπ
  have hπs : ∀ p : P, π (s p) = p := fun p => by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hs p
  refine ⟨ι, LinearMap.ker π, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { toFun := fun pq => s pq.fst + pq.snd.val
      map_add' := fun pq₁ pq₂ => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
      map_smul' := fun r pq => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, RingHom.id_apply,
          smul_add]
      invFun := fun z =>
        (π z, ⟨z - s (π z), by rw [LinearMap.mem_ker, map_sub, hπs, sub_self]⟩)
      left_inv := fun pq => by
        have hq : π pq.snd.val = 0 := LinearMap.mem_ker.mp pq.snd.property
        apply Prod.ext
        · simp only [map_add, hπs, hq, add_zero]
        · exact Subtype.ext (by simp only [map_add, hπs, hq, add_zero, add_sub_cancel_left])
      right_inv := fun z => by simp only [add_sub_cancel] }

private theorem projMod_dualBasis_of_summand {R : Type u} {P : Type v} [CommRing R]
    [AddCommGroup P] [Module R P]
    (hsumm : ∃ (ι : Type (max u v)) (Q : Type (max u v)) (_ : AddCommGroup Q) (_ : Module R Q),
      Nonempty ((P × Q) ≃ₗ[R] (ι →₀ R))) :
    ∃ (ι : Type (max u v)) (e : ι → P) (φ : ι → (P →ₗ[R] R)) (supp : P → Finset ι),
      ∀ p : P, (∀ i : ι, φ i p ≠ 0 → i ∈ supp p) ∧ p = ∑ i ∈ supp p, (φ i p) • e i := by
  obtain ⟨ι, Q, _, _, ⟨eIso⟩⟩ := hsumm
  let s : P →ₗ[R] (ι →₀ R) := eIso.toLinearMap.comp (LinearMap.inl R P Q)
  let e : ι → P := fun i => (eIso.symm (Finsupp.single i 1)).fst
  let φ : ι → (P →ₗ[R] R) := fun i =>
    { toFun := fun p => s p i
      map_add' := fun p₁ p₂ => by simp only [map_add, Finsupp.coe_add, Pi.add_apply]
      map_smul' := fun r p => by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  refine ⟨ι, e, φ, fun p => (s p).support, fun p =>
    ⟨fun i hi => Finsupp.mem_support_iff.mpr hi, ?_⟩⟩
  have hsum : s p = ∑ i ∈ (s p).support, (s p i) • Finsupp.single i (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single (s p)]
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  let proj : (ι →₀ R) →ₗ[R] P := (LinearMap.fst R P Q).comp eIso.symm.toLinearMap
  have hproj : proj (s p) = p := by
    change (eIso.symm (eIso (p, (0 : Q)))).fst = p
    rw [LinearEquiv.symm_apply_apply]
  conv_lhs => rw [← hproj, hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

private theorem projMod_of_dualBasis {R : Type u} {P : Type v} [CommRing R]
    [AddCommGroup P] [Module R P] {ι : Type*}
    (e : ι → P) (φ : ι → (P →ₗ[R] R)) (supp : P → Finset ι)
    (hdb : ∀ p : P, (∀ i : ι, φ i p ≠ 0 → i ∈ supp p) ∧ p = ∑ i ∈ supp p, (φ i p) • e i) :
    Module.Projective R P := by
  classical
  have hsum_eq : ∀ (p : P) (S : Finset ι), (∀ i : ι, φ i p ≠ 0 → i ∈ S) →
      ∑ i ∈ supp p, (φ i p) • Finsupp.single (e i) (1 : R) =
        ∑ i ∈ S, (φ i p) • Finsupp.single (e i) (1 : R) := by
    intro p S hS
    have h1 : ∑ i ∈ supp p, (φ i p) • Finsupp.single (e i) (1 : R) =
        ∑ i ∈ supp p ∪ S, (φ i p) • Finsupp.single (e i) (1 : R) :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by
        have h0 : φ i p = 0 := by by_contra hne; exact hi ((hdb p).left i hne)
        rw [h0, zero_smul]
    have h2 : ∑ i ∈ S, (φ i p) • Finsupp.single (e i) (1 : R) =
        ∑ i ∈ supp p ∪ S, (φ i p) • Finsupp.single (e i) (1 : R) :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi => by
        have h0 : φ i p = 0 := by by_contra hne; exact hi (hS i hne)
        rw [h0, zero_smul]
    exact h1.trans h2.symm
  let s : P →ₗ[R] (P →₀ R) :=
    { toFun := fun p => ∑ i ∈ supp p, (φ i p) • Finsupp.single (e i) (1 : R)
      map_add' := fun p₁ p₂ => by
        let S : Finset ι := supp p₁ ∪ supp p₂ ∪ supp (p₁ + p₂)
        rw [hsum_eq (p₁ + p₂) S (fun i hi => Finset.mem_union_right _ ((hdb _).left i hi)),
          hsum_eq p₁ S (fun i hi =>
            Finset.mem_union_left _ (Finset.mem_union_left _ ((hdb _).left i hi))),
          hsum_eq p₂ S (fun i hi =>
            Finset.mem_union_left _ (Finset.mem_union_right _ ((hdb _).left i hi))),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [map_add, add_smul]
      map_smul' := fun r p => by
        let S : Finset ι := supp p ∪ supp (r • p)
        rw [hsum_eq (r • p) S (fun i hi => Finset.mem_union_right _ ((hdb _).left i hi)),
          hsum_eq p S (fun i hi => Finset.mem_union_left _ ((hdb _).left i hi)),
          RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_smul] }
  refine ⟨⟨s, fun p => ?_⟩⟩
  simp only [s, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finsupp.linearCombination_single,
    id_eq, one_smul]
  exact (hdb p).right.symm

private theorem localRing_minimal_ker_le_maximal {R : Type u} {P : Type v} [CommRing R]
    [IsLocalRing R] [AddCommGroup P] [Module R P] {d : ℕ} (b : Fin d → P)
    (hb : Submodule.span R (Set.range b) = ⊤)
    (hmin : ∀ d' : ℕ, d' < d → ¬ ∃ b' : Fin d' → P, Submodule.span R (Set.range b') = ⊤)
    (w : Fin d → R) (hw : ∑ j : Fin d, w j • b j = 0) (j : Fin d) :
    w j ∈ IsLocalRing.maximalIdeal R := by
  by_contra hnot
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnot
  cases d with
  | zero => exact Fin.elim0 j
  | succ d' =>
    let b' : Fin d' → P := fun i => b (j.succAbove i)
    have hspan_le : Submodule.span R (Set.range b') = ⊤ := by
      rw [eq_top_iff, ← hb, Submodule.span_le]
      rintro p ⟨k, rfl⟩
      by_cases hkj : k = j
      · subst hkj
        rw [Fin.sum_univ_succAbove _ k] at hw
        have hwk : w k • b k = -(∑ i : Fin d', w (k.succAbove i) • b' i) :=
          eq_neg_of_add_eq_zero_left hw
        have hbk : b k = ∑ i : Fin d', (-((u⁻¹ : Rˣ) : R) * w (k.succAbove i)) • b' i := by
          calc
            b k = ((u⁻¹ : Rˣ) : R) • (((u : Rˣ) : R) • b k) := by
              rw [← mul_smul, Units.inv_mul, one_smul]
            _ = ((u⁻¹ : Rˣ) : R) • (w k • b k) := by rw [hu]
            _ = ((u⁻¹ : Rˣ) : R) • -(∑ i : Fin d', w (k.succAbove i) • b' i) := by rw [hwk]
            _ = ∑ i : Fin d', (-((u⁻¹ : Rˣ) : R) * w (k.succAbove i)) • b' i := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [neg_mul, neg_smul, mul_smul]
        rw [hbk]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
        exact Submodule.subset_span ⟨i, rfl⟩
    exact hmin d' (Nat.lt_succ_self d') ⟨b', hspan_le⟩

private theorem fg_projMod_localRing_free_of_minimal {R : Type u} {P : Type v} [CommRing R]
    [IsLocalRing R] [AddCommGroup P] [Module R P] [Module.Projective R P] {d : ℕ} (b : Fin d → P)
    (hb : Submodule.span R (Set.range b) = ⊤)
    (hmin : ∀ d' : ℕ, d' < d → ¬ ∃ b' : Fin d' → P, Submodule.span R (Set.range b') = ⊤) :
    Nonempty (Module.Basis (Fin d) R P) ∧ Nonempty (P ≃ₗ[R] (Fin d → R)) := by
  classical
  let π : (Fin d → R) →ₗ[R] P :=
    { toFun := fun v => ∑ j : Fin d, v j • b j
      map_add' := fun v w => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hπe : ∀ j : Fin d, π (Pi.single j 1) = b j := fun j => by
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, one_smul]
    · intro i _ hij; rw [Pi.single_eq_of_ne hij, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hπ_surj : Function.Surjective π := fun p => by
    have hrange : LinearMap.range π = ⊤ := by
      rw [eq_top_iff, ← hb, Submodule.span_le]
      rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, hπe j⟩
    have hp : p ∈ LinearMap.range π := hrange ▸ Submodule.mem_top
    exact hp
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hπs : ∀ p : P, π (s p) = p := fun p => by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hs p
  let K : Submodule R (Fin d → R) := LinearMap.ker π
  let gen : Fin d → (Fin d → R) := fun j => Pi.single j 1 - s (b j)
  have hgen_mem : ∀ j : Fin d, gen j ∈ K := fun j => by
    rw [LinearMap.mem_ker, map_sub, hπs, hπe, sub_self]
  have hrep : ∀ w : Fin d → R, w ∈ K → w = ∑ j : Fin d, w j • gen j := fun w hw => by
    have hdecomp : w = ∑ j : Fin d, w j • Pi.single j (1 : R) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hji), smul_eq_mul, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsw : ∑ j : Fin d, w j • s (b j) = 0 := by
      have h1 : ∑ j : Fin d, w j • s (b j) = s (∑ j : Fin d, w j • b j) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul s (w j) (b j)).symm
      rw [h1]
      change s (π w) = 0
      rw [LinearMap.mem_ker.mp hw, map_zero]
    calc
      w = (∑ j : Fin d, w j • Pi.single j (1 : R)) - ∑ j : Fin d, w j • s (b j) := by
        rw [← hdecomp, hsw, sub_zero]
      _ = ∑ j : Fin d, w j • gen j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => (smul_sub (w j) (Pi.single j 1) (s (b j))).symm
  have hK_fg : K.FG := ⟨Finset.univ.image gen, le_antisymm
    (by simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Submodule.span_le]
        rintro _ ⟨j, rfl⟩; exact hgen_mem j)
    (fun w hw => hrep w hw ▸ Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem gen (Finset.mem_univ j))))⟩
  have hK_le : K ≤ IsLocalRing.maximalIdeal R • K := fun w hw =>
    hrep w hw ▸ Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul
        (localRing_minimal_ker_le_maximal b hb hmin w (LinearMap.mem_ker.mp hw) j) (hgen_mem j)
  obtain ⟨r, hr1, hrK⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (IsLocalRing.maximalIdeal R) K hK_fg hK_le
  have hrunit : IsUnit r := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hrm
    have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      simpa only [sub_sub_cancel] using (IsLocalRing.maximalIdeal R).sub_mem hrm hr1
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  obtain ⟨u, hu⟩ := hrunit
  have hπ_inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    calc
      w = ((u⁻¹ : Rˣ) : R) • (((u : Rˣ) : R) • w) := by rw [← mul_smul, Units.inv_mul, one_smul]
      _ = ((u⁻¹ : Rˣ) : R) • (r • w) := by rw [hu]
      _ = 0 := by rw [hrK w hw, smul_zero]
  let eEquiv : (Fin d → R) ≃ₗ[R] P := { π, Equiv.ofBijective π ⟨hπ_inj, hπ_surj⟩ with }
  exact ⟨⟨Module.Basis.ofEquivFun eEquiv.symm⟩, ⟨eEquiv.symm⟩⟩

end ProjectivePrivate

/-- **Four-Way Characterization of Projective Modules (`iff`, Including Dual Projective Basis):**
over any commutative ring `R`, `Module.Projective R P` implies lifting across all universes and is
equivalent to splitting of every surjection onto `P`, being a direct summand of a free module
`ι →₀ R`, and admitting a dual projective basis. -/
theorem projMod_four_way_iff (R : Type u) (P : Type v) [CommRing R] [AddCommGroup P]
    [Module R P] :
    (Module.Projective R P →
      ∀ ⦃M : Type w₁⦄ ⦃N : Type w₂⦄ [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        (π : M →ₗ[R] N) (f : P →ₗ[R] N), Function.Surjective π → ∃ g : P →ₗ[R] M, π.comp g = f) ∧
    (Module.Projective R P ↔
      ∀ ⦃M : Type (max u v)⦄ [AddCommGroup M] [Module R M] (π : M →ₗ[R] P),
        Function.Surjective π → ∃ s : P →ₗ[R] M, π.comp s = LinearMap.id) ∧
    (Module.Projective R P ↔
      ∃ (ι : Type (max u v)) (Q : Type (max u v)) (_ : AddCommGroup Q) (_ : Module R Q),
        Nonempty ((P × Q) ≃ₗ[R] (ι →₀ R))) ∧
    (Module.Projective R P ↔
      ∃ (ι : Type (max u v)) (e : ι → P) (φ : ι → (P →ₗ[R] R)) (supp : P → Finset ι),
        ∀ p : P, (∀ i : ι, φ i p ≠ 0 → i ∈ supp p) ∧ p = ∑ i ∈ supp p, (φ i p) • e i) := by
  have h1 : Module.Projective R P →
      ∀ ⦃M : Type (max u v)⦄ [AddCommGroup M] [Module R M] (π : M →ₗ[R] P),
        Function.Surjective π → ∃ s : P →ₗ[R] M, π.comp s = LinearMap.id :=
    fun _ _ _ _ π hπ => Module.projective_lifting_property π LinearMap.id hπ
  have h4 : (∃ (ι : Type (max u v)) (e : ι → P) (φ : ι → (P →ₗ[R] R)) (supp : P → Finset ι),
        ∀ p : P, (∀ i : ι, φ i p ≠ 0 → i ∈ supp p) ∧ p = ∑ i ∈ supp p, (φ i p) • e i) →
      Module.Projective R P := fun ⟨_, e, φ, supp, hdb⟩ => projMod_of_dualBasis e φ supp hdb
  exact ⟨fun _ _ _ _ _ _ _ π f hπ => Module.projective_lifting_property π f hπ,
    ⟨h1, fun hs => h4 (projMod_dualBasis_of_summand (projMod_summand_of_split hs))⟩,
    ⟨fun hP => projMod_summand_of_split (h1 hP), fun hs => h4 (projMod_dualBasis_of_summand hs)⟩,
    ⟨fun hP => projMod_dualBasis_of_summand (projMod_summand_of_split (h1 hP)), h4⟩⟩

/-- **Two-Way Exactness of Covariant `Hom_R(P, ·)` (`iff`):** `Module.Projective R P` holds iff
applying `P →ₗ[R] ·` preserves short exactness of every short exact sequence `0 → A → B → C → 0`. -/
theorem projMod_iff_covariant_hom_exact (R : Type u) (P : Type v) [CommRing R] [AddCommGroup P]
    [Module R P] :
    Module.Projective R P ↔
      ∀ ⦃A B C : Type (max u v)⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        [AddCommGroup C] [Module R C] (i : A →ₗ[R] B) (q : B →ₗ[R] C),
        Function.Injective i → LinearMap.range i = LinearMap.ker q → Function.Surjective q →
        Function.Injective (fun h : P →ₗ[R] A => i.comp h) ∧
          Set.range (fun h : P →ₗ[R] A => i.comp h) = {g : P →ₗ[R] B | q.comp g = 0} ∧
          Function.Surjective (fun g : P →ₗ[R] B => q.comp g) := by
  constructor
  · intro hP A B C _ _ _ _ _ _ i q hi hex hq
    refine ⟨fun h₁ h₂ hc => LinearMap.ext fun p => hi (LinearMap.congr_fun hc p), ?_,
      fun f => Module.projective_lifting_property q f hq⟩
    ext g
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, rfl⟩
      exact LinearMap.ext fun p => by
        have hmem : i (h p) ∈ LinearMap.ker q := hex ▸ ⟨h p, rfl⟩
        exact LinearMap.mem_ker.mp hmem
    · intro hqg
      have hexp : ∀ p : P, ∃ a : A, i a = g p := fun p => by
        have hker : g p ∈ LinearMap.ker q := LinearMap.mem_ker.mpr (LinearMap.congr_fun hqg p)
        rw [← hex] at hker; exact hker
      let h : P →ₗ[R] A :=
        { toFun := fun p => Classical.choose (hexp p)
          map_add' := fun p₁ p₂ => hi <| by
            calc
              i (Classical.choose (hexp (p₁ + p₂))) = g (p₁ + p₂) :=
                Classical.choose_spec (hexp (p₁ + p₂))
              _ = g p₁ + g p₂ := map_add g p₁ p₂
              _ = i (Classical.choose (hexp p₁)) + i (Classical.choose (hexp p₂)) := by
                rw [Classical.choose_spec (hexp p₁), Classical.choose_spec (hexp p₂)]
              _ = i (Classical.choose (hexp p₁) + Classical.choose (hexp p₂)) :=
                (map_add i _ _).symm
          map_smul' := fun r p => hi <| by
            calc
              i (Classical.choose (hexp (r • p))) = g (r • p) :=
                Classical.choose_spec (hexp (r • p))
              _ = r • g p := map_smul g r p
              _ = r • i (Classical.choose (hexp p)) := by rw [Classical.choose_spec (hexp p)]
              _ = i ((RingHom.id R) r • Classical.choose (hexp p)) := (map_smul i r _).symm }
      exact ⟨h, LinearMap.ext fun p => Classical.choose_spec (hexp p)⟩
  · intro hexact
    rw [(projMod_four_way_iff.{u, v, 0, 0} R P).right.left]
    intro M _ _ π hπ
    let e : ULift.{u} P ≃ₗ[R] P := ULift.moduleEquiv
    let π' : M →ₗ[R] ULift.{u} P := e.symm.toLinearMap.comp π
    have hsurj := (hexact (LinearMap.ker π').subtype π' Subtype.val_injective
      (Submodule.range_subtype _) (e.symm.surjective.comp hπ)).right.right
    obtain ⟨s, hs⟩ := hsurj e.symm.toLinearMap
    refine ⟨s, LinearMap.ext fun p => e.symm.injective ?_⟩
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, π'] using
      LinearMap.congr_fun hs p

/-- **Freeness of Finitely Generated Projective Modules over Local Commutative Rings:** every
finitely generated projective module `P` over a local commutative ring `R` admits a finite free
`R`-basis `Module.Basis (Fin d) R P` and linear isomorphism `P ≃ₗ[R] (Fin d → R)`. -/
theorem fg_projMod_localRing_free {R : Type u} {P : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ∃ d : ℕ, Nonempty (Module.Basis (Fin d) R P) ∧ Nonempty (P ≃ₗ[R] (Fin d → R)) := by
  classical
  have hex : ∃ d : ℕ, ∃ b : Fin d → P, Submodule.span R (Set.range b) = ⊤ := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := P)
    let e := S.equivFin
    refine ⟨S.card, fun j => (e.symm j).val, ?_⟩
    have hr : Set.range (fun j : Fin S.card => (e.symm j).val) = (S : Set P) := by
      ext p
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (e.symm j).property,
        fun hp => ⟨e ⟨p, hp⟩, by simp only [Equiv.symm_apply_apply]⟩⟩
    rw [hr, hS]
  let d₀ := Nat.find hex
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  exact ⟨d₀, fg_projMod_localRing_free_of_minimal b hb (fun d' hd' => Nat.find_min hex hd')⟩

/-- **Non-Local Sharpness (`ZMod 6`):** the idempotent ideal `Ideal.span {(3 : ZMod 6)}` is
projective over `ZMod 6`, yet admits no free `ZMod 6`-basis `Fin d → ZMod 6`. -/
theorem zmod6_idempotentIdeal_projMod_not_free :
    Module.Projective (ZMod 6) (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))) ∧
      ¬ ∃ d : ℕ,
        Nonempty (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) ≃ₗ[ZMod 6] (Fin d → ZMod 6)) := by
  let I : Ideal (ZMod 6) := Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))
  have hmem : ∀ x : ZMod 6, x ∈ I ↔ x = 0 ∨ x = 3 := fun x => by
    rw [Ideal.mem_span_singleton]
    refine ⟨fun ⟨r, hr⟩ => by subst hr; fin_cases r <;> decide, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hidem : ∀ x : I, x.val * 3 = x.val := fun x => by
    rcases (hmem x.val).mp x.property with h0 | h3
    · rw [h0]; decide
    · rw [h3]; decide
  have hproj : Module.Projective (ZMod 6) I := by
    rw [(projMod_four_way_iff.{0, 0, 0, 0} (ZMod 6) I).right.right.right]
    refine ⟨Unit, fun _ => ⟨3, Ideal.subset_span rfl⟩, fun _ => I.subtype,
      fun _ => {()}, fun x => ?_⟩
    refine ⟨fun i _ => Finset.mem_singleton.mpr (Subsingleton.elim i ()), ?_⟩
    rw [Finset.sum_singleton]
    exact Subtype.ext (by
      simpa only [Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul] using (hidem x).symm)
  refine ⟨hproj, ?_⟩
  rintro ⟨d, ⟨e⟩⟩
  let bEquiv : Bool ≃ I :=
    { toFun := fun b => if b then ⟨3, Ideal.subset_span rfl⟩ else ⟨0, I.zero_mem⟩
      invFun := fun x => decide (x.val = 3)
      left_inv := fun b => by cases b <;> decide
      right_inv := fun x => by
        rcases (hmem x.val).mp x.property with h0 | h3
        · exact Subtype.ext (by simp only [h0]; decide)
        · exact Subtype.ext (by simp only [h3]; decide) }
  have hcard : Fintype.card Bool = Fintype.card (Fin d → ZMod 6) :=
    Fintype.card_congr (bEquiv.trans e.toEquiv)
  simp only [Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  cases d with
  | zero => simp only [pow_zero] at hcard; omega
  | succ d' =>
    have hpow : 1 ≤ 6 ^ d' := Nat.one_le_pow d' 6 (by omega)
    rw [pow_succ] at hcard; omega

/-! ### 2. R. Baer's (1940) injective criterion, PID divisibility, and enough injectives -/

section InjectivePrivate

private theorem mem_nzd_mul_left_eq_zero {R : Type u} [CommRing R] {r x : R}
    (hr : r ∈ nonZeroDivisors R) (h : r * x = 0) : x = 0 :=
  mem_nonZeroDivisors_iff_right.mp hr x (mul_comm r x ▸ h)

private theorem baer_pi_of_forall {R : Type u} [CommRing R] {J : Type w₁} (D : J → Type v)
    [∀ j : J, AddCommGroup (D j)] [∀ j : J, Module R (D j)]
    (hD : ∀ j : J, Module.Baer R (D j)) : Module.Baer R (∀ j : J, D j) := by
  intro I f
  have hex : ∀ j : J, ∃ g : R →ₗ[R] D j, ∀ (x : R) (mem : x ∈ I), g x = f ⟨x, mem⟩ j := fun j =>
    hD j I ((LinearMap.proj j).comp f)
  refine ⟨LinearMap.pi fun j => Classical.choose (hex j), fun x hx => funext fun j => ?_⟩
  exact Classical.choose_spec (hex j) x hx

end InjectivePrivate

/-- **R. Baer's (1940) Ideal-Extension Criterion (`iff`) and Universe-Polymorphic Extension:**
over any commutative ring `R`, `Module.Baer R E` is equivalent to extension along every injective
`R`-linear map in `Type (max u v)`, implies universal extension across all universes, implies
`Module.Injective R E`, and closes under arbitrary products. -/
theorem baer_injective_criterion_iff (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E]
    [Module R E] :
    (Module.Baer R E ↔
      ∀ ⦃A B : Type (max u v)⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        (i : A →ₗ[R] B) (f : A →ₗ[R] E), Function.Injective i → ∃ g : B →ₗ[R] E, g.comp i = f) ∧
    (Module.Baer R E →
      ∀ ⦃A : Type w₁⦄ ⦃B : Type w₂⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        (i : A →ₗ[R] B) (f : A →ₗ[R] E), Function.Injective i → ∃ g : B →ₗ[R] E, g.comp i = f) ∧
    (Module.Baer R E → Module.Injective R E) ∧
    (∀ {J : Type w₁} (D : J → Type v) [∀ j : J, AddCommGroup (D j)] [∀ j : J, Module R (D j)],
      (∀ j : J, Module.Baer R (D j)) → Module.Baer R (∀ j : J, D j)) := by
  refine ⟨⟨fun hB _ _ _ _ _ _ i f hi => hB.extension_property i hi f, fun hExt I f => ?_⟩,
    fun hB _ _ _ _ _ _ i f hi => hB.extension_property i hi f,
    Module.Baer.injective,
    fun D _ _ hD => baer_pi_of_forall D hD⟩
  let eI : ULift.{v} I ≃ₗ[R] I := ULift.moduleEquiv
  let eR : ULift.{v} R ≃ₗ[R] R := ULift.moduleEquiv
  have hi : Function.Injective (eR.symm.toLinearMap.comp (I.subtype.comp eI.toLinearMap)) :=
    eR.symm.injective.comp (Subtype.val_injective.comp eI.injective)
  obtain ⟨g', hg'⟩ := hExt _ (f.comp eI.toLinearMap) hi
  refine ⟨g'.comp eR.symm.toLinearMap, fun x hx => ?_⟩
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ULift.moduleEquiv_apply,
    Submodule.coe_subtype, eI, eR] using LinearMap.congr_fun hg' (ULift.up ⟨x, hx⟩)

/-- **Two-Way Exactness of Contravariant `Hom_R(·, E)` (`iff`):** `Module.Baer R E` holds iff
applying `· →ₗ[R] E` turns every short exact sequence `0 → A → B → C → 0` into a short exact
sequence `0 → (C →ₗ[R] E) → (B →ₗ[R] E) → (A →ₗ[R] E) → 0`. -/
theorem injMod_iff_contravariant_hom_exact (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E]
    [Module R E] :
    Module.Baer R E ↔
      ∀ ⦃A B C : Type (max u v)⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        [AddCommGroup C] [Module R C] (i : A →ₗ[R] B) (q : B →ₗ[R] C),
        Function.Injective i → LinearMap.range i = LinearMap.ker q → Function.Surjective q →
        Function.Injective (fun h : C →ₗ[R] E => h.comp q) ∧
          Set.range (fun h : C →ₗ[R] E => h.comp q) = {g : B →ₗ[R] E | g.comp i = 0} ∧
          Function.Surjective (fun g : B →ₗ[R] E => g.comp i) := by
  constructor
  · intro hE A B C _ _ _ _ _ _ i q hi hex hq
    refine ⟨fun h₁ h₂ hc => LinearMap.ext fun c => by
      obtain ⟨b, rfl⟩ := hq c; exact LinearMap.congr_fun hc b,
      ?_, fun f => hE.extension_property i hi f⟩
    ext g
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, rfl⟩
      exact LinearMap.ext fun a => by
        have hmem : i a ∈ LinearMap.ker q := hex ▸ ⟨a, rfl⟩
        simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp hmem, map_zero,
          LinearMap.zero_apply]
    · intro hgi
      have hker : ∀ b₁ b₂ : B, q b₁ = q b₂ → g b₁ = g b₂ := fun b₁ b₂ hqeq => by
        have hsub : b₁ - b₂ ∈ LinearMap.ker q := by
          rw [LinearMap.mem_ker, map_sub, hqeq, sub_self]
        rw [← hex] at hsub
        obtain ⟨a, ha⟩ := hsub
        have hg0 : g (b₁ - b₂) = 0 := by rw [← ha]; exact LinearMap.congr_fun hgi a
        rw [map_sub, sub_eq_zero] at hg0
        exact hg0
      let h : C →ₗ[R] E :=
        { toFun := fun c => g (Classical.choose (hq c))
          map_add' := fun c₁ c₂ => by
            rw [← map_add]
            exact hker _ _ (by
              rw [Classical.choose_spec (hq _), map_add, Classical.choose_spec (hq _),
                Classical.choose_spec (hq _)])
          map_smul' := fun r c => by
            rw [RingHom.id_apply, ← map_smul]
            exact hker _ _ (by
              rw [Classical.choose_spec (hq _), map_smul, Classical.choose_spec (hq _)]) }
      exact ⟨h, LinearMap.ext fun b => hker _ _ (Classical.choose_spec (hq (q b)))⟩
  · intro hexact
    rw [(baer_injective_criterion_iff.{u, v, 0, 0} R E).left]
    intro A B _ _ _ _ i f hi
    exact (hexact i (Submodule.mkQ (LinearMap.range i)) hi
      (Submodule.ker_mkQ (LinearMap.range i)).symm (Submodule.mkQ_surjective _)).right.right f

/-- Divisible module predicate: multiplication by every `r ∈ nonZeroDivisors R` is surjective. -/
@[expose] def IsDivisibleMod (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E]
    [Module R E] : Prop :=
  ∀ r : R, r ∈ nonZeroDivisors R → ∀ e : E, ∃ x : E, r • x = e

/-- **Two-Way PID Divisibility Criterion for Injective Modules (`iff`):** every Baer-injective
module over any commutative ring is divisible, and over every principal ideal domain
`Module.Baer R E` holds iff `IsDivisibleMod R E`. -/
theorem pid_injMod_iff_divisibleMod (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E]
    [Module R E] :
    (Module.Baer R E → IsDivisibleMod R E) ∧
      ∀ [IsDomain R] [IsPrincipalIdealRing R], Module.Baer R E ↔ IsDivisibleMod R E := by
  have hfwd : Module.Baer R E → IsDivisibleMod R E := fun hE r hr e => by
    let I : Ideal R := Ideal.span ({r} : Set R)
    have hex : ∀ x : I, ∃ s : R, s * r = x.val := fun x => Ideal.mem_span_singleton'.mp x.property
    have huniq : ∀ s₁ s₂ : R, s₁ * r = s₂ * r → s₁ = s₂ := fun s₁ s₂ heq =>
      sub_eq_zero.mp (mem_nzd_mul_left_eq_zero hr
        (by rw [mul_sub, mul_comm r s₁, mul_comm r s₂, heq, sub_self]))
    let f : I →ₗ[R] E :=
      { toFun := fun x => Classical.choose (hex x) • e
        map_add' := fun x y => by
          have hs := huniq (Classical.choose (hex (x + y)))
            (Classical.choose (hex x) + Classical.choose (hex y)) (by
              rw [add_mul, Classical.choose_spec (hex x), Classical.choose_spec (hex y),
                Classical.choose_spec (hex (x + y))]; rfl)
          rw [hs, add_smul]
        map_smul' := fun c x => by
          have hs := huniq (Classical.choose (hex (c • x))) (c * Classical.choose (hex x)) (by
            rw [mul_assoc, Classical.choose_spec (hex x), Classical.choose_spec (hex (c • x))]; rfl)
          rw [hs, mul_smul, RingHom.id_apply] }
    obtain ⟨g, hg⟩ := hE I f
    refine ⟨g 1, ?_⟩
    have hgr : r • g 1 = g r := by rw [← map_smul, smul_eq_mul, mul_one]
    have hfr : f ⟨r, Ideal.subset_span rfl⟩ = e := by
      change Classical.choose (hex ⟨r, Ideal.subset_span rfl⟩) • e = e
      have hs := huniq (Classical.choose (hex ⟨r, Ideal.subset_span rfl⟩)) 1
        (by rw [one_mul]; exact Classical.choose_spec (hex _))
      rw [hs, one_smul]
    exact hgr.trans ((hg r (Ideal.subset_span rfl)).trans hfr)
  refine ⟨hfwd, fun {_ _} => ⟨hfwd, fun hDiv I f => ?_⟩⟩
  let d : R := Submodule.IsPrincipal.generator I
  by_cases hd0 : d = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : (⟨x, hx⟩ : I) = 0 := Subtype.ext <| by
      obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
      have hgen0 : Submodule.IsPrincipal.generator I = 0 := hd0
      rw [hgen0, smul_zero] at hs; exact hs
    rw [hx0, map_zero, LinearMap.zero_apply]
  · obtain ⟨e₀, he₀⟩ := hDiv d (mem_nonZeroDivisors_of_ne_zero hd0)
      (f ⟨d, Submodule.IsPrincipal.generator_mem I⟩)
    refine ⟨LinearMap.toSpanSingleton R E e₀, fun x hx => ?_⟩
    obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
    have hx_eq : (⟨x, hx⟩ : I) = s • ⟨d, Submodule.IsPrincipal.generator_mem I⟩ := Subtype.ext hs
    rw [hx_eq, map_smul, hs, smul_eq_mul, LinearMap.toSpanSingleton_apply, mul_smul, he₀]

/-- Computable Prüfer–divisible quotient `ℤ`-module `ℚ ⧸ ℤ = ℚ ⧸ Submodule.span ℤ {1}`. -/
abbrev RatModInt : Type :=
  ℚ ⧸ Submodule.span ℤ ({(1 : ℚ)} : Set ℚ)

section RatModIntPrivate

private theorem mem_span_int_iff (q : ℚ) :
    q ∈ Submodule.span ℤ ({(1 : ℚ)} : Set ℚ) ↔ ∃ k : ℤ, (k : ℚ) = q := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by simpa only [zsmul_eq_mul, mul_one] using hk⟩,
    fun ⟨k, hk⟩ => ⟨k, by simpa only [zsmul_eq_mul, mul_one] using hk⟩⟩

private theorem ratModInt_half_ne_zero : (Submodule.Quotient.mk (2⁻¹ : ℚ) : RatModInt) ≠ 0 := by
  intro h0
  rw [Submodule.Quotient.mk_eq_zero, mem_span_int_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have h2z : 2 * k = 1 := Int.cast_injective (α := ℚ) <| by
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_one, hk, mul_inv_cancel₀ (by norm_num)]
  omega

private theorem ratModInt_divisible_and_baer :
    IsDivisibleMod ℤ ℚ ∧ Module.Baer ℤ ℚ ∧
      IsDivisibleMod ℤ RatModInt ∧ Module.Baer ℤ RatModInt := by
  have hRatDiv : IsDivisibleMod ℤ ℚ := fun r hr q => by
    have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hr)
    exact ⟨(r : ℚ)⁻¹ * q, by rw [zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrq, one_mul]⟩
  have hModDiv : IsDivisibleMod ℤ RatModInt := fun r hr e => by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    obtain ⟨x, hx⟩ := hRatDiv r hr q
    exact ⟨Submodule.Quotient.mk x, by rw [← Submodule.Quotient.mk_smul, hx]⟩
  exact ⟨hRatDiv, (pid_injMod_iff_divisibleMod ℤ ℚ).right.mpr hRatDiv,
    hModDiv, (pid_injMod_iff_divisibleMod ℤ RatModInt).right.mpr hModDiv⟩

private theorem ratModInt_sep_cyclic_free {A : Type v} [AddCommGroup A] (a : A)
    (hfree : ∀ n : ℤ, n • a = 0 → n = 0) :
    ∃ ψ : Submodule.span ℤ ({a} : Set A) →ₗ[ℤ] RatModInt, ψ ⟨a, Submodule.subset_span rfl⟩ ≠ 0 := by
  let S := Submodule.span ℤ ({a} : Set A)
  have hmemS : ∀ x : S, ∃ n : ℤ, n • a = x.val := fun x =>
    Submodule.mem_span_singleton.mp x.property
  have huniq : ∀ n₁ n₂ : ℤ, n₁ • a = n₂ • a → n₁ = n₂ := fun n₁ n₂ heq =>
    sub_eq_zero.mp (hfree _ (by rw [sub_smul, heq, sub_self]))
  let ψ : S →ₗ[ℤ] RatModInt :=
    { toFun := fun x => Submodule.Quotient.mk (((Classical.choose (hmemS x) : ℤ) : ℚ) * 2⁻¹)
      map_add' := fun x y => by
        have hEq := huniq (Classical.choose (hmemS (x + y)))
          (Classical.choose (hmemS x) + Classical.choose (hmemS y)) (by
            rw [add_smul, Classical.choose_spec (hmemS x), Classical.choose_spec (hmemS y),
              Classical.choose_spec (hmemS (x + y))]; rfl)
        rw [hEq, Int.cast_add, add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun c x => by
        have hEq := huniq (Classical.choose (hmemS (c • x))) (c * Classical.choose (hmemS x)) (by
          rw [mul_smul, Classical.choose_spec (hmemS x),
            Classical.choose_spec (hmemS (c • x))]; rfl)
        rw [hEq, Int.cast_mul, mul_assoc, RingHom.id_apply, ← zsmul_eq_mul,
          Submodule.Quotient.mk_smul] }
  refine ⟨ψ, ?_⟩
  have h1 : Classical.choose (hmemS ⟨a, Submodule.subset_span rfl⟩) = 1 :=
    huniq _ 1 (by rw [one_smul]; exact Classical.choose_spec (hmemS _))
  change (Submodule.Quotient.mk
    (((Classical.choose (hmemS ⟨a, Submodule.subset_span rfl⟩) : ℤ) : ℚ) * 2⁻¹) : RatModInt) ≠ 0
  rw [h1, Int.cast_one, one_mul]
  exact ratModInt_half_ne_zero

private theorem ratModInt_sep_cyclic_torsion {A : Type v} [AddCommGroup A] (a : A) (ha : a ≠ 0)
    (htor : ∃ n₀ : ℤ, n₀ • a = 0 ∧ n₀ ≠ 0) :
    ∃ ψ : Submodule.span ℤ ({a} : Set A) →ₗ[ℤ] RatModInt, ψ ⟨a, Submodule.subset_span rfl⟩ ≠ 0 := by
  classical
  obtain ⟨n₀, hn₀_eq, hn₀_ne⟩ := htor
  have hexPos : ∃ m : ℕ, 0 < m ∧ (m : ℤ) • a = 0 := by
    refine ⟨n₀.natAbs, Int.natAbs_pos.mpr hn₀_ne, ?_⟩
    rcases Int.natAbs_eq n₀ with h | h
    · rw [← h, hn₀_eq]
    · rw [show (n₀.natAbs : ℤ) = -n₀ by omega, neg_smul, hn₀_eq, neg_zero]
  let m : ℕ := Nat.find hexPos
  have hm_spec : 0 < m ∧ (m : ℤ) • a = 0 := Nat.find_spec hexPos
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    exact ha (by simpa only [hm1, Nat.cast_one, one_smul] using hm_spec.right)
  have hdvd_iff : ∀ n : ℤ, n • a = 0 → (m : ℤ) ∣ n := fun n hn => by
    have hmod_nonneg : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (Int.natCast_ne_zero.mpr (by omega))
    have hmod_lt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
    have hmod_eq : (n % (m : ℤ)) • a = 0 := by
      have hmul : ((m : ℤ) * (n / (m : ℤ))) • a = 0 := by
        rw [mul_comm, mul_smul, hm_spec.right, smul_zero]
      have hadd : ((m : ℤ) * (n / (m : ℤ))) • a + (n % (m : ℤ)) • a = 0 := by
        rw [← add_smul, Int.mul_ediv_add_emod, hn]
      rw [hmul, zero_add] at hadd; exact hadd
    refine Int.dvd_of_emod_eq_zero (by_contra fun hne => ?_)
    exact Nat.find_min hexPos (show (n % (m : ℤ)).toNat < m by omega)
      ⟨by omega, by rw [Int.toNat_of_nonneg hmod_nonneg, hmod_eq]⟩
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwd : ∀ n₁ n₂ : ℤ, n₁ • a = n₂ • a →
      (Submodule.Quotient.mk ((n₁ : ℚ) * (m : ℚ)⁻¹) : RatModInt) =
        Submodule.Quotient.mk ((n₂ : ℚ) * (m : ℚ)⁻¹) := fun n₁ n₂ heq => by
    obtain ⟨k, hk⟩ := hdvd_iff (n₁ - n₂) (by rw [sub_smul, heq, sub_self])
    rw [Submodule.Quotient.eq, mem_span_int_iff]
    refine ⟨k, ?_⟩
    have hk' : ((n₁ : ℚ) - (n₂ : ℚ)) = (m : ℚ) * (k : ℚ) := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
        congrArg (Int.cast (R := ℚ)) hk
    rw [← sub_mul, hk', mul_comm (m : ℚ) (k : ℚ), mul_assoc, mul_inv_cancel₀ hmq, mul_one]
  let S := Submodule.span ℤ ({a} : Set A)
  have hmemS : ∀ x : S, ∃ n : ℤ, n • a = x.val := fun x =>
    Submodule.mem_span_singleton.mp x.property
  let ψ : S →ₗ[ℤ] RatModInt :=
    { toFun := fun x => Submodule.Quotient.mk (((Classical.choose (hmemS x) : ℤ) : ℚ) * (m : ℚ)⁻¹)
      map_add' := fun x y => by
        have hEq := hwd (Classical.choose (hmemS (x + y)))
          (Classical.choose (hmemS x) + Classical.choose (hmemS y)) (by
            rw [add_smul, Classical.choose_spec (hmemS x), Classical.choose_spec (hmemS y),
              Classical.choose_spec (hmemS (x + y))]; rfl)
        rw [hEq, Int.cast_add, add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun c x => by
        have hEq := hwd (Classical.choose (hmemS (c • x))) (c * Classical.choose (hmemS x)) (by
          rw [mul_smul, Classical.choose_spec (hmemS x),
            Classical.choose_spec (hmemS (c • x))]; rfl)
        rw [hEq, Int.cast_mul, mul_assoc, RingHom.id_apply, ← zsmul_eq_mul,
          Submodule.Quotient.mk_smul] }
  refine ⟨ψ, ?_⟩
  have h1 := hwd (Classical.choose (hmemS ⟨a, Submodule.subset_span rfl⟩)) 1
    (by rw [one_smul]; exact Classical.choose_spec (hmemS _))
  change (Submodule.Quotient.mk
    (((Classical.choose (hmemS ⟨a, Submodule.subset_span rfl⟩) : ℤ) : ℚ) * (m : ℚ)⁻¹) :
      RatModInt) ≠ 0
  rw [h1, Int.cast_one, one_mul]
  intro h0
  rw [Submodule.Quotient.mk_eq_zero, mem_span_int_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hmkz : k * (m : ℤ) = 1 := Int.cast_injective (α := ℚ) <| by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_one, hk, inv_mul_cancel₀ hmq]
  have habs : k.natAbs * m = 1 := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] using congrArg Int.natAbs hmkz
  have hle : m ≤ 1 := Nat.le_of_dvd (by omega) ⟨k.natAbs, by rw [mul_comm]; exact habs.symm⟩
  omega

end RatModIntPrivate

/-- **Injectivity of `ℚ` and `RatModInt = ℚ ⧸ ℤ`, Cogeneration, and Non-Injectivity of `ℤ`:**
`ℚ` and `RatModInt` are divisible and Baer-injective `ℤ`-modules, `RatModInt` separates every
nonzero element of every abelian group, and `ℤ` is neither divisible nor Baer-injective over `ℤ`. -/
theorem rat_and_ratModInt_injMod_and_int_not_injMod :
    IsDivisibleMod ℤ ℚ ∧
      Module.Baer ℤ ℚ ∧
      IsDivisibleMod ℤ RatModInt ∧
      Module.Baer ℤ RatModInt ∧
      Nontrivial RatModInt ∧
      (∀ {A : Type v} [AddCommGroup A] (a : A), a ≠ 0 → ∃ φ : A →ₗ[ℤ] RatModInt, φ a ≠ 0) ∧
      ¬ IsDivisibleMod ℤ ℤ ∧
      ¬ Module.Baer ℤ ℤ := by
  obtain ⟨hRatDiv, hRatInj, hModDiv, hModInj⟩ := ratModInt_divisible_and_baer
  have hCogen : ∀ {A : Type v} [AddCommGroup A] (a : A), a ≠ 0 →
      ∃ φ : A →ₗ[ℤ] RatModInt, φ a ≠ 0 := by
    intro A _ a ha
    let S := Submodule.span ℤ ({a} : Set A)
    have hpsi : ∃ ψ : S →ₗ[ℤ] RatModInt, ψ ⟨a, Submodule.subset_span rfl⟩ ≠ 0 := by
      by_cases hfree : ∀ n : ℤ, n • a = 0 → n = 0
      · exact ratModInt_sep_cyclic_free a hfree
      · push Not at hfree; exact ratModInt_sep_cyclic_torsion a ha hfree
    obtain ⟨ψ, hψ⟩ := hpsi
    obtain ⟨φ, hφ⟩ := hModInj.extension_property S.subtype Subtype.val_injective ψ
    exact ⟨φ, (LinearMap.congr_fun hφ ⟨a, Submodule.subset_span rfl⟩).symm ▸ hψ⟩
  have hIntNotDiv : ¬ IsDivisibleMod ℤ ℤ := fun hDiv => by
    obtain ⟨x, hx⟩ := hDiv 2 (mem_nonZeroDivisors_of_ne_zero (by decide)) 1
    rw [smul_eq_mul] at hx; omega
  exact ⟨hRatDiv, hRatInj, hModDiv, hModInj,
    ⟨⟨Submodule.Quotient.mk (2⁻¹ : ℚ), 0, ratModInt_half_ne_zero⟩⟩,
    hCogen, hIntNotDiv, fun hInj => hIntNotDiv ((pid_injMod_iff_divisibleMod ℤ ℤ).left hInj)⟩

/-- Computable coinduced `R`-module `Hom_ℤ(R, D)` of additive group homomorphisms `R →ₗ[ℤ] D`
(packaged as a distinct structure to avoid a `Module R` diamond with `LinearMap.module`). -/
@[ext]
structure CoindInt (R : Type u) [CommRing R] (D : Type v) [AddCommGroup D] :
    Type (max u v) where
  /-- Underlying additive homomorphism `R →ₗ[ℤ] D`. -/
  toLinearMap : R →ₗ[ℤ] D

/-- Function application coercion `CoindInt R D → R → D`. -/
instance instCoeFunCoindInt (R : Type u) [CommRing R] (D : Type v) [AddCommGroup D] :
    CoeFun (CoindInt R D) (fun _ => R → D) :=
  ⟨fun φ s => φ.toLinearMap s⟩

/-- Computable pointwise additive commutative group structure on `CoindInt R D`. -/
instance instAddCommGroupCoindInt (R : Type u) [CommRing R] (D : Type v) [AddCommGroup D] :
    AddCommGroup (CoindInt R D) where
  add φ ψ := ⟨φ.toLinearMap + ψ.toLinearMap⟩
  zero := ⟨0⟩
  neg φ := ⟨-φ.toLinearMap⟩
  sub φ ψ := ⟨φ.toLinearMap - ψ.toLinearMap⟩
  nsmul n φ := ⟨n • φ.toLinearMap⟩
  zsmul n φ := ⟨n • φ.toLinearMap⟩
  add_assoc _ _ _ := CoindInt.ext (add_assoc _ _ _)
  zero_add _ := CoindInt.ext (zero_add _)
  add_zero _ := CoindInt.ext (add_zero _)
  nsmul_zero _ := CoindInt.ext (zero_smul ℕ _)
  nsmul_succ _ _ := CoindInt.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := CoindInt.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := CoindInt.ext (zero_zsmul _)
  zsmul_succ' _ _ := CoindInt.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := CoindInt.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := CoindInt.ext (neg_add_cancel _)
  add_comm _ _ := CoindInt.ext (add_comm _ _)

/-- Computable `R`-module structure `(r • φ) s := φ (s * r)` on `CoindInt R D = Hom_ℤ(R, D)`. -/
instance instModuleCoindInt (R : Type u) [CommRing R] (D : Type v) [AddCommGroup D] :
    Module R (CoindInt R D) where
  smul r φ :=
    ⟨{ toFun := fun s => φ.toLinearMap (s * r)
       map_add' := fun s₁ s₂ => by rw [add_mul, map_add]
       map_smul' := fun n s => by rw [smul_mul_assoc, map_zsmul, RingHom.id_apply] }⟩
  one_smul φ := CoindInt.ext (LinearMap.ext fun s => by
    change φ.toLinearMap (s * 1) = φ.toLinearMap s; rw [mul_one])
  mul_smul r₁ r₂ φ := CoindInt.ext (LinearMap.ext fun s => by
    change φ.toLinearMap (s * (r₁ * r₂)) = φ.toLinearMap ((s * r₁) * r₂); rw [mul_assoc])
  smul_zero _ := CoindInt.ext (LinearMap.ext fun _ => rfl)
  smul_add _ _ _ := CoindInt.ext (LinearMap.ext fun _ => rfl)
  add_smul r₁ r₂ φ := CoindInt.ext (LinearMap.ext fun s => by
    change φ.toLinearMap (s * (r₁ + r₂)) = φ.toLinearMap (s * r₁) + φ.toLinearMap (s * r₂)
    rw [mul_add, map_add])
  zero_smul φ := CoindInt.ext (LinearMap.ext fun s => by
    change φ.toLinearMap (s * 0) = 0; rw [mul_zero, map_zero])

/-- Computable canonical `R`-linear embedding `M →ₗ[R] ((M →ₗ[ℤ] RatModInt) → CoindInt R RatModInt)`
sending `m` to `fun φ => (s ↦ φ (s • m))`. -/
def embedIntoInjMod (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    M →ₗ[R] ((M →ₗ[ℤ] RatModInt) → CoindInt R RatModInt) where
  toFun m φ :=
    ⟨{ toFun := fun s => φ (s • m)
       map_add' := fun s₁ s₂ => by rw [add_smul, map_add]
       map_smul' := fun n s => by rw [smul_assoc, map_zsmul, RingHom.id_apply] }⟩
  map_add' m₁ m₂ := funext fun φ => CoindInt.ext <| LinearMap.ext fun s => by
    change φ (s • (m₁ + m₂)) = φ (s • m₁) + φ (s • m₂); rw [smul_add, map_add]
  map_smul' r m := funext fun φ => CoindInt.ext <| LinearMap.ext fun s => by
    change φ (s • (r • m)) = φ ((s * r) • m); rw [mul_smul]

private theorem baer_coindInt_of_baer {R : Type u} [CommRing R] (D : Type w₁)
    [AddCommGroup D] (hD : Module.Baer ℤ D) : Module.Baer R (CoindInt R D) := by
  intro I f
  let f₀ : I →ₗ[ℤ] D :=
    { toFun := fun a => f a 1
      map_add' := fun a₁ a₂ => by rw [map_add]; rfl
      map_smul' := fun n a => by
        have h1 : f (n • a) = (n : R) • f a := by rw [← map_smul, Int.cast_smul_eq_zsmul]
        rw [h1, RingHom.id_apply]
        change (f a).toLinearMap (1 * (n : R)) = n • (f a).toLinearMap 1
        rw [one_mul, ← zsmul_one, map_zsmul] }
  obtain ⟨h, hh⟩ := hD.extension_property (I.subtype.restrictScalars ℤ) Subtype.val_injective f₀
  let g : R →ₗ[R] CoindInt R D :=
    { toFun := fun b =>
        ⟨{ toFun := fun s => h (s * b)
           map_add' := fun s₁ s₂ => by rw [add_mul, map_add]
           map_smul' := fun n s => by rw [smul_mul_assoc, map_zsmul, RingHom.id_apply] }⟩
      map_add' := fun b₁ b₂ => CoindInt.ext <| LinearMap.ext fun s => by
        change h (s * (b₁ + b₂)) = h (s * b₁) + h (s * b₂); rw [mul_add, map_add]
      map_smul' := fun r b => CoindInt.ext <| LinearMap.ext fun s => by
        change h (s * (r * b)) = h ((s * r) * b); rw [mul_assoc] }
  refine ⟨g, fun x hx => CoindInt.ext <| LinearMap.ext fun s => ?_⟩
  change h (s * x) = (f ⟨x, hx⟩).toLinearMap s
  have hha : h (s * x) = f (s • ⟨x, hx⟩) 1 := LinearMap.congr_fun hh (s • ⟨x, hx⟩)
  rw [hha, map_smul]
  change (f ⟨x, hx⟩).toLinearMap (1 * s) = (f ⟨x, hx⟩).toLinearMap s
  rw [one_mul]

/-- **B. Eckmann–A. Schopf / Coinduction Enough-Injectives Theorem (All `CommRing R`):**
`CoindInt R D` is Baer-injective over `R` whenever `D` is Baer-injective over `ℤ`; consequently
`embedIntoInjMod R M` is an injective `R`-linear embedding of every `R`-module `M` into a
Baer-injective `R`-module. -/
theorem enough_injectives_via_coindInt (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M]
    [Module R M] :
    (∀ (D : Type w₁) [AddCommGroup D] (φ ψ : CoindInt R D) (r s : R),
      (0 : CoindInt R D) s = 0 ∧
      (φ + ψ) s = φ s + ψ s ∧
      (-φ) s = -φ s ∧
      (r • φ) s = φ (s * r)) ∧
    (∀ (m : M) (φ : M →ₗ[ℤ] RatModInt) (s : R), embedIntoInjMod R M m φ s = φ (s • m)) ∧
    (∀ (D : Type w₁) [AddCommGroup D], Module.Baer ℤ D → Module.Baer R (CoindInt R D)) ∧
    Module.Baer R ((M →ₗ[ℤ] RatModInt) → CoindInt R RatModInt) ∧
    Function.Injective (embedIntoInjMod R M) ∧
    (∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module R E) (ι : M →ₗ[R] E),
      Module.Baer R E ∧ Function.Injective ι) := by
  have hCoindRatMod : Module.Baer R (CoindInt R RatModInt) :=
    baer_coindInt_of_baer RatModInt ratModInt_divisible_and_baer.right.right.right
  have hProdInj : Module.Baer R ((M →ₗ[ℤ] RatModInt) → CoindInt R RatModInt) :=
    baer_pi_of_forall (fun _ : M →ₗ[ℤ] RatModInt => CoindInt R RatModInt) (fun _ => hCoindRatMod)
  have hInj : Function.Injective (embedIntoInjMod R M) := fun m₁ m₂ heq => by
    by_contra hne
    obtain ⟨φ, hφ⟩ :=
      rat_and_ratModInt_injMod_and_int_not_injMod.{v}.right.right.right.right.right.left
      (m₁ - m₂) (sub_ne_zero.mpr hne)
    have h0 : embedIntoInjMod R M (m₁ - m₂) = 0 := by rw [map_sub, heq, sub_self]
    have h1 : embedIntoInjMod R M (m₁ - m₂) φ 1 = 0 := by rw [h0]; rfl
    change φ ((1 : R) • (m₁ - m₂)) = 0 at h1
    rw [one_smul] at h1
    exact hφ h1
  exact ⟨fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl,
    fun D _ hD => baer_coindInt_of_baer D hD, hProdInj, hInj,
    ⟨(M →ₗ[ℤ] RatModInt) → CoindInt R RatModInt, inferInstance, inferInstance,
      embedIntoInjMod R M, hProdInj, hInj⟩⟩

/-! ### 3. Bourbaki / Govorov–Lazard equational flatness (`iff`) and PID torsion-freeness -/

/-- Bourbaki / Govorov (1965) / Lazard (1969) equational flatness via syzygy matrices. -/
@[expose] def IsEquatFlatMod (R : Type u) (F : Type v) [CommRing R] [AddCommGroup F]
    [Module R F] : Prop :=
  ∀ {m : ℕ} (r : Fin m → R) (x : Fin m → F),
    ∑ i : Fin m, r i • x i = 0 →
    ∃ (k : ℕ) (A : Matrix (Fin m) (Fin k) R) (y : Fin k → F),
      (∀ i : Fin m, x i = ∑ j : Fin k, A i j • y j) ∧
      ∀ j : Fin k, ∑ i : Fin m, r i * A i j = 0

/-- Regular-element torsion-freeness: `r • x = 0 → x = 0` for every `r ∈ nonZeroDivisors R`. -/
@[expose] def IsTorsionFreeMod (R : Type u) (F : Type v) [CommRing R] [AddCommGroup F]
    [Module R F] : Prop :=
  ∀ (r : R) (x : F), r ∈ nonZeroDivisors R → r • x = 0 → x = 0

section FlatPrivate

private theorem exists_fin_sum_tmul {R : Type u} {M : Type w₁} {N : Type w₂} [CommRing R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (z : M ⊗[R] N) :
    ∃ (k : ℕ) (u : Fin k → M) (y : Fin k → N), z = ∑ j : Fin k, u j ⊗ₜ[R] y j := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro m n; exact ⟨1, fun _ => m, fun _ => n, by simp only [Fin.sum_univ_one]⟩
  · rintro z₁ z₂ ⟨k₁, u₁, y₁, rfl⟩ ⟨k₂, u₂, y₂, rfl⟩
    refine ⟨k₁ + k₂, Fin.append u₁ u₂, Fin.append y₁ y₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [Fin.append_left, Fin.append_left]
    · exact Finset.sum_congr rfl fun j _ => by rw [Fin.append_right, Fin.append_right]

private theorem tensor_ker_of_surj {R : Type u} {F : Type v} {M : Type w₁} {N : Type w₂}
    [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (π : M →ₗ[R] N) (hπ : Function.Surjective π) :
    LinearMap.ker (TensorProduct.map π (LinearMap.id : F →ₗ[R] F)) =
      LinearMap.range (TensorProduct.map (LinearMap.ker π).subtype (LinearMap.id : F →ₗ[R] F)) := by
  let K := LinearMap.ker π
  let φ : M ⊗[R] F →ₗ[R] N ⊗[R] F := TensorProduct.map π LinearMap.id
  let S := LinearMap.range (TensorProduct.map K.subtype (LinearMap.id : F →ₗ[R] F))
  apply le_antisymm
  · let Q := (M ⊗[R] F) ⧸ S
    have hwd : ∀ (u₁ u₂ : M) (y : F), π u₁ = π u₂ →
        (Submodule.Quotient.mk (u₁ ⊗ₜ[R] y) : Q) = Submodule.Quotient.mk (u₂ ⊗ₜ[R] y) := by
      intro u₁ u₂ y heq
      rw [Submodule.Quotient.eq, ← TensorProduct.sub_tmul]
      exact ⟨(⟨u₁ - u₂, by rw [LinearMap.mem_ker, map_sub, heq, sub_self]⟩ : K) ⊗ₜ[R] y,
        by simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply]⟩
    let bil : N →ₗ[R] F →ₗ[R] Q :=
      { toFun := fun n =>
          { toFun := fun y => Submodule.Quotient.mk (Classical.choose (hπ n) ⊗ₜ[R] y)
            map_add' := fun y₁ y₂ => by rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]
            map_smul' := fun r y => by
              rw [TensorProduct.tmul_smul, RingHom.id_apply, Submodule.Quotient.mk_smul] }
        map_add' := fun n₁ n₂ => LinearMap.ext fun y => by
          change (Submodule.Quotient.mk (Classical.choose (hπ (n₁ + n₂)) ⊗ₜ[R] y) : Q) =
            Submodule.Quotient.mk (Classical.choose (hπ n₁) ⊗ₜ[R] y) +
              Submodule.Quotient.mk (Classical.choose (hπ n₂) ⊗ₜ[R] y)
          rw [← Submodule.Quotient.mk_add, ← TensorProduct.add_tmul]
          exact hwd _ _ y (by
            rw [map_add, Classical.choose_spec (hπ n₁), Classical.choose_spec (hπ n₂),
              Classical.choose_spec (hπ (n₁ + n₂))])
        map_smul' := fun r n => LinearMap.ext fun y => by
          change (Submodule.Quotient.mk (Classical.choose (hπ (r • n)) ⊗ₜ[R] y) : Q) =
            r • Submodule.Quotient.mk (Classical.choose (hπ n) ⊗ₜ[R] y)
          rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']
          exact hwd _ _ y (by
            rw [map_smul, Classical.choose_spec (hπ n), Classical.choose_spec (hπ (r • n))]) }
    let ψ : N ⊗[R] F →ₗ[R] Q := TensorProduct.lift bil
    have hcomp : ψ.comp φ = Submodule.mkQ S := TensorProduct.ext' fun u y => by
      simp only [LinearMap.comp_apply, φ, TensorProduct.map_tmul, LinearMap.id_apply, ψ,
        TensorProduct.lift.tmul]
      exact hwd _ u y (Classical.choose_spec (hπ (π u)))
    intro t ht
    have h0 : Submodule.mkQ S t = 0 := by
      rw [← hcomp, LinearMap.comp_apply, LinearMap.mem_ker.mp ht, map_zero]
    exact (Submodule.Quotient.mk_eq_zero S).mp h0
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    refine TensorProduct.inductionOn z ?_ ?_
    · intro k y
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        LinearMap.mem_ker.mp k.property, TensorProduct.zero_tmul]
    · intro _ _ h1 h2; rw [map_add, map_add, h1, h2, add_zero]

private theorem isEquatFlatMod_of_flat {R : Type u} {F : Type v} [CommRing R]
    [AddCommGroup F] [Module R F] [Module.Flat R F] : IsEquatFlatMod R F := by
  intro m r x hrx
  let I : Ideal R := Ideal.span (Set.range r)
  have hsubInj : Function.Injective (TensorProduct.map I.subtype (LinearMap.id : F →ₗ[R] F)) :=
    Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
  let t : I ⊗[R] F := ∑ i : Fin m, (⟨r i, Ideal.subset_span ⟨i, rfl⟩⟩ : I) ⊗ₜ[R] x i
  have ht0 : t = 0 := hsubInj <| (TensorProduct.lid R F).injective <| by
    rw [map_zero, map_zero, map_sum, map_sum]
    convert hrx using 1
    exact Finset.sum_congr rfl fun i _ => by
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        TensorProduct.lid_tmul]
  let π : (Fin m → R) →ₗ[R] I :=
    { toFun := fun v =>
        ⟨∑ i : Fin m, v i * r i,
          Submodule.sum_mem I fun i _ => I.mul_mem_left (v i) (Ideal.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun v w => Subtype.ext (by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Submodule.coe_add])
      map_smul' := fun c v => Subtype.ext (by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
          Finset.mul_sum, mul_assoc]) }
  have hπe : ∀ i : Fin m, π (Pi.single i 1) = ⟨r i, Ideal.subset_span ⟨i, rfl⟩⟩ := fun i =>
    Subtype.ext <| by
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_mul]
      · intro j _ hji; rw [Pi.single_eq_of_ne hji, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hπ : Function.Surjective π := fun ⟨a, ha⟩ => by
    have hspan : I ≤ LinearMap.range (I.subtype.comp π) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, congrArg Subtype.val (hπe i)⟩
    obtain ⟨v, hv⟩ := hspan ha
    exact ⟨v, Subtype.ext hv⟩
  let u : (Fin m → R) ⊗[R] F := ∑ i : Fin m, (Pi.single i (1 : R) : Fin m → R) ⊗ₜ[R] x i
  have huKer : u ∈ LinearMap.ker (TensorProduct.map π (LinearMap.id : F →ₗ[R] F)) := by
    rw [LinearMap.mem_ker, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans ht0
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hπe i]
  rw [tensor_ker_of_surj π hπ] at huKer
  obtain ⟨z, hz⟩ := huKer
  obtain ⟨k, s, y, rfl⟩ := exists_fin_sum_tmul z
  refine ⟨k, fun i j => (s j).val i, y, fun i => ?_, fun j => ?_⟩
  · let evalI : (Fin m → R) ⊗[R] F →ₗ[R] F :=
      (TensorProduct.lid R F).toLinearMap.comp (TensorProduct.map (LinearMap.proj i) LinearMap.id)
    have hL : evalI u = x i := by
      simp only [u, map_sum, evalI, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.map_tmul, LinearMap.proj_apply, LinearMap.id_apply, TensorProduct.lid_tmul]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_smul]
      · intro l _ hli; rw [Pi.single_eq_of_ne (Ne.symm hli), zero_smul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hR : evalI (TensorProduct.map (LinearMap.ker π).subtype (LinearMap.id : F →ₗ[R] F)
        (∑ j : Fin k, s j ⊗ₜ[R] y j)) = ∑ j : Fin k, (s j).val i • y j := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply, evalI,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply,
          TensorProduct.lid_tmul]
    rw [← hL, ← hz, hR]
  · have hval := congrArg Subtype.val (LinearMap.mem_ker.mp (s j).property)
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero] at hval
    exact (Finset.sum_congr rfl fun i _ => mul_comm (r i) ((s j).val i)).trans hval

private theorem isEquatFlatMod_multiRow {R : Type u} {F : Type v} [CommRing R]
    [AddCommGroup F] [Module R F] (hFlat : IsEquatFlatMod R F) :
    ∀ {q m : ℕ} (Rmat : Matrix (Fin q) (Fin m) R) (x : Fin m → F),
      (∀ r : Fin q, ∑ i : Fin m, Rmat r i • x i = 0) →
      ∃ (k : ℕ) (A : Matrix (Fin m) (Fin k) R) (y : Fin k → F),
        (∀ i : Fin m, x i = ∑ j : Fin k, A i j • y j) ∧
        ∀ (r : Fin q) (j : Fin k), ∑ i : Fin m, Rmat r i * A i j = 0 := by
  intro q
  induction q with
  | zero =>
    intro m _ x _
    refine ⟨m, 1, x, fun i => ?_, fun r => Fin.elim0 r⟩
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, one_smul]
    · intro j _ hji; simp only [Matrix.one_apply_ne (Ne.symm hji), zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | succ q ih =>
    intro m Rmat x hrel
    let Rinit : Matrix (Fin q) (Fin m) R := fun r i => Rmat r.castSucc i
    obtain ⟨k₁, A₁, y₁, hy₁, hR₁⟩ := ih Rinit x (fun r => hrel r.castSucc)
    let rLast : Fin k₁ → R := fun p => ∑ i : Fin m, Rmat (Fin.last q) i * A₁ i p
    have hlast : ∑ p : Fin k₁, rLast p • y₁ p = 0 := by
      calc
        ∑ p, rLast p • y₁ p
            = ∑ p, ∑ i, (Rmat (Fin.last q) i * A₁ i p) • y₁ p :=
          Finset.sum_congr rfl fun p _ => by simp only [rLast, Finset.sum_smul]
        _ = ∑ i, ∑ p, Rmat (Fin.last q) i • (A₁ i p • y₁ p) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
        _ = ∑ i, Rmat (Fin.last q) i • x i :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, ← hy₁ i]
        _ = 0 := hrel (Fin.last q)
    obtain ⟨k₂, A₂, y₂, hy₂, hR₂⟩ := hFlat rLast y₁ hlast
    refine ⟨k₂, A₁ * A₂, y₂, fun i => ?_, fun r j => ?_⟩
    · calc
        x i = ∑ p, A₁ i p • y₁ p := hy₁ i
        _ = ∑ p, ∑ j, (A₁ i p * A₂ p j) • y₂ j := Finset.sum_congr rfl fun p _ => by
          rw [hy₂ p, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_smul _ _ _).symm
        _ = ∑ j, (A₁ * A₂) i j • y₂ j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply, Finset.sum_smul]
    · refine Fin.lastCases ?_ (fun r' => ?_) r
      · calc
          ∑ i, Rmat (Fin.last q) i * (A₁ * A₂) i j
              = ∑ i, ∑ p, Rmat (Fin.last q) i * (A₁ i p * A₂ p j) :=
            Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply, Finset.mul_sum]
          _ = ∑ p, rLast p * A₂ p j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => by simp only [rLast, Finset.sum_mul, mul_assoc]
          _ = 0 := hR₂ j
      · calc
          ∑ i, Rmat r'.castSucc i * (A₁ * A₂) i j
              = ∑ i, ∑ p, Rmat r'.castSucc i * (A₁ i p * A₂ p j) :=
            Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply, Finset.mul_sum]
          _ = ∑ p, (∑ i, Rinit r' i * A₁ i p) * A₂ p j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => by simp only [Rinit, Finset.sum_mul, mul_assoc]
          _ = 0 := Finset.sum_eq_zero fun p _ => by rw [hR₁ r' p, zero_mul]

private theorem tensor_eq_zero_finsupp_coords {R : Type u} {F : Type v} {B : Type w₂} [CommRing R]
    [AddCommGroup F] [Module R F] [AddCommGroup B] [Module R B]
    {m : ℕ} (b : Fin m → B) (x : Fin m → F) (hz : ∑ t : Fin m, b t ⊗ₜ[R] x t = 0) :
    ∃ (n : ℕ) (s : Fin n → LinearMap.ker (Finsupp.linearCombination R (Sum.elim b (id : B → B))))
      (w : Fin n → F),
      (∀ t : Fin m, x t = ∑ p : Fin n, (s p).val (Sum.inl t) • w p) ∧
      (∀ c : B, ∑ p : Fin n, (s p).val (Sum.inr c) • w p = 0) := by
  classical
  let π : ((Fin m ⊕ B) →₀ R) →ₗ[R] B := Finsupp.linearCombination R (Sum.elim b id)
  have hπ : Function.Surjective π := fun c =>
    ⟨Finsupp.single (Sum.inr c) 1, by
      simp only [π, Finsupp.linearCombination_single, Sum.elim_inr, id_eq, one_smul]⟩
  let u : ((Fin m ⊕ B) →₀ R) ⊗[R] F :=
    ∑ t : Fin m, (Finsupp.single (Sum.inl t) (1 : R) : (Fin m ⊕ B) →₀ R) ⊗ₜ[R] x t
  have huKer : u ∈ LinearMap.ker (TensorProduct.map π (LinearMap.id : F →ₗ[R] F)) := by
    rw [LinearMap.mem_ker, map_sum]
    refine (Finset.sum_congr rfl fun t _ => ?_).trans hz
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    simp only [π, Finsupp.linearCombination_single, Sum.elim_inl, one_smul]
  rw [tensor_ker_of_surj π hπ] at huKer
  obtain ⟨z, hzEq⟩ := huKer
  obtain ⟨n, s, w, rfl⟩ := exists_fin_sum_tmul z
  have heval : ∀ a : Fin m ⊕ B,
      (∑ t : Fin m, (Finsupp.single (Sum.inl t) (1 : R) : (Fin m ⊕ B) →₀ R) a • x t) =
        ∑ p : Fin n, (s p).val a • w p := fun a => by
    let evalA : ((Fin m ⊕ B) →₀ R) ⊗[R] F →ₗ[R] F :=
      (TensorProduct.lid R F).toLinearMap.comp
        (TensorProduct.map (Finsupp.lapply a) LinearMap.id)
    have hL : evalA u =
        ∑ t : Fin m, (Finsupp.single (Sum.inl t) (1 : R) : (Fin m ⊕ B) →₀ R) a • x t := by
      simp only [u, map_sum, evalA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.map_tmul, Finsupp.lapply_apply, LinearMap.id_apply, TensorProduct.lid_tmul]
    have hR : evalA (TensorProduct.map (LinearMap.ker π).subtype (LinearMap.id : F →ₗ[R] F)
        (∑ p : Fin n, s p ⊗ₜ[R] w p)) = ∑ p : Fin n, (s p).val a • w p := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply, evalA,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
          TensorProduct.lid_tmul]
    rw [← hL, ← hzEq, hR]
  refine ⟨n, s, w, fun t => ?_, fun c => ?_⟩
  · have h := heval (Sum.inl t)
    rw [Finset.sum_eq_single t] at h
    · simpa only [Finsupp.single_eq_same, one_smul] using h
    · intro l _ hlt
      rw [Finsupp.single_eq_of_ne (fun he => hlt (Sum.inl.inj he.symm)), zero_smul]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · exact (heval (Sum.inr c)).symm.trans (Finset.sum_eq_zero fun t _ => by
      rw [Finsupp.single_eq_of_ne Sum.inl_ne_inr.symm, zero_smul])

private theorem tensor_eq_zero_imp_factor {R : Type u} {F : Type v} {B : Type w₂} [CommRing R]
    [AddCommGroup F] [Module R F] [AddCommGroup B] [Module R B]
    (hFlat : IsEquatFlatMod R F) {m : ℕ} (b : Fin m → B) (x : Fin m → F)
    (hz : ∑ t : Fin m, b t ⊗ₜ[R] x t = 0) :
    ∃ (k : ℕ) (A : Matrix (Fin m) (Fin k) R) (y : Fin k → F),
      (∀ t : Fin m, x t = ∑ j : Fin k, A t j • y j) ∧
      ∀ j : Fin k, ∑ t : Fin m, A t j • b t = 0 := by
  classical
  let π : ((Fin m ⊕ B) →₀ R) →ₗ[R] B := Finsupp.linearCombination R (Sum.elim b id)
  obtain ⟨n, s, w, hx_eq, hinr_eq⟩ := tensor_eq_zero_finsupp_coords b x hz
  let Sall : Finset (Fin m ⊕ B) :=
    (Finset.univ.biUnion fun p : Fin n => (s p).val.support).filter (fun z => z.isRight = true)
  let eS := Sall.equivFin
  let Rmat : Matrix (Fin Sall.card) (Fin n) R := fun r p => (s p).val (eS.symm r).val
  have hRrel : ∀ r : Fin Sall.card, ∑ p : Fin n, Rmat r p • w p = 0 := fun r => by
    have hright : (eS.symm r).val.isRight = true :=
      (Finset.mem_filter.mp (eS.symm r).property).right
    cases hval : (eS.symm r).val with
    | inl t => rw [hval] at hright; exact (Bool.false_ne_true hright).elim
    | inr c => simpa only [Rmat, hval] using hinr_eq c
  obtain ⟨k, C, y, hy, hRC⟩ := isEquatFlatMod_multiRow hFlat Rmat w hRrel
  have hCinr : ∀ (c : B) (j : Fin k), ∑ p : Fin n, (s p).val (Sum.inr c) * C p j = 0 :=
    fun c j => by
    by_cases hmem : (Sum.inr c : Fin m ⊕ B) ∈ Sall
    · let r := eS ⟨Sum.inr c, hmem⟩
      simpa only [Rmat, r, Equiv.symm_apply_apply] using hRC r j
    · refine Finset.sum_eq_zero fun p _ => ?_
      have h0 : (s p).val (Sum.inr c) = 0 := by
        by_contra hne
        exact hmem (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finsupp.mem_support_iff.mpr hne⟩, rfl⟩)
      rw [h0, zero_mul]
  let A : Matrix (Fin m) (Fin k) R := fun t j => ∑ p : Fin n, (s p).val (Sum.inl t) * C p j
  refine ⟨k, A, y, fun t => ?_, fun j => ?_⟩
  · calc
      x t = ∑ p, (s p).val (Sum.inl t) • w p := hx_eq t
      _ = ∑ p, ∑ j, ((s p).val (Sum.inl t) * C p j) • y j := Finset.sum_congr rfl fun p _ => by
        rw [hy p, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_smul _ _ _).symm
      _ = ∑ j, A t j • y j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by simp only [A, Finset.sum_smul]
  · let vj : (Fin m ⊕ B) →₀ R := ∑ p : Fin n, C p j • (s p).val
    have hvj_ker : π vj = 0 := by
      simp only [vj, map_sum, map_smul]
      exact Finset.sum_eq_zero fun p _ => by rw [LinearMap.mem_ker.mp (s p).property, smul_zero]
    have hvj_eq : vj = ∑ t : Fin m, Finsupp.single (Sum.inl t) (A t j) := by
      ext z
      change (Finsupp.applyAddHom z) vj =
        (Finsupp.applyAddHom z) (∑ t : Fin m, Finsupp.single (Sum.inl t) (A t j))
      rw [map_sum, map_sum]
      simp only [Finsupp.applyAddHom_apply]
      cases z with
      | inl t =>
        rw [Finset.sum_eq_single t]
        · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, A]
          exact Finset.sum_congr rfl fun p _ => mul_comm (C p j) ((s p).val (Sum.inl t))
        · intro l _ hlt; exact Finsupp.single_eq_of_ne (fun he => hlt (Sum.inl.inj he.symm))
        · intro ht; exact absurd (Finset.mem_univ t) ht
      | inr c =>
        rw [Finset.sum_eq_zero fun t _ => Finsupp.single_eq_of_ne Sum.inl_ne_inr.symm]
        exact (Finset.sum_congr rfl fun p _ => by
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]).trans (hCinr c j)
    have hπvj : π vj = ∑ t : Fin m, A t j • b t := by
      rw [hvj_eq, map_sum]
      exact Finset.sum_congr rfl fun t _ => by
        simp only [π, Finsupp.linearCombination_single, Sum.elim_inl]
    exact hπvj.symm.trans hvj_ker

private theorem tensorMap_inj_of_isEquatFlatMod {R : Type u} {F : Type v} [CommRing R]
    [AddCommGroup F] [Module R F] (hFlat : IsEquatFlatMod R F) :
    ∀ ⦃A : Type w₁⦄ ⦃B : Type w₂⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (i : A →ₗ[R] B), Function.Injective i →
      Function.Injective (TensorProduct.map i (LinearMap.id : F →ₗ[R] F)) := by
  intro A B _ _ _ _ i hi
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  obtain ⟨m, a, x, rfl⟩ := exists_fin_sum_tmul z
  have hzb : ∑ t : Fin m, i (a t) ⊗ₜ[R] x t = 0 := by
    have hker := LinearMap.mem_ker.mp hz
    rw [map_sum] at hker
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using hker
  obtain ⟨k, M, y, hy, hMb⟩ := tensor_eq_zero_imp_factor hFlat (fun t => i (a t)) x hzb
  have hMa : ∀ j : Fin k, ∑ t : Fin m, M t j • a t = 0 := fun j => hi <| by
    rw [map_sum, map_zero]; simpa only [map_smul] using hMb j
  calc
    ∑ t, a t ⊗ₜ[R] x t = ∑ t, ∑ j, (M t j • a t) ⊗ₜ[R] y j := Finset.sum_congr rfl fun t _ => by
      rw [hy t, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = ∑ j, (∑ t, M t j • a t) ⊗ₜ[R] y j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (TensorProduct.sum_tmul _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hMa j, TensorProduct.zero_tmul]

private theorem flat_of_isEquatFlatMod {R : Type u} {F : Type v} [CommRing R]
    [AddCommGroup F] [Module R F] (hFlat : IsEquatFlatMod R F) : Module.Flat R F := by
  refine ⟨fun P _ _ _ N _ => ?_⟩
  let _ : AddCommGroup P := Module.addCommMonoidToAddCommGroup R
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  exact tensorMap_inj_of_isEquatFlatMod hFlat N.subtype Subtype.val_injective

private theorem isEquatFlatMod_of_directedUnion {R : Type u} {M : Type v} {ι : Type w₁}
    [CommRing R] [AddCommGroup M] [Module R M] [hι : Nonempty ι] (N : ι → Submodule R M)
    (hdir : ∀ α β : ι, ∃ γ : ι, N α ≤ N γ ∧ N β ≤ N γ) (htop : (⨆ α : ι, N α) = ⊤)
    (hflat : ∀ α : ι, IsEquatFlatMod R (N α)) : IsEquatFlatMod R M := by
  have hexOne : ∀ x : M, ∃ α : ι, x ∈ N α := by
    let U : Submodule R M :=
      { carrier := {x : M | ∃ α : ι, x ∈ N α}
        zero_mem' := let ⟨α⟩ := hι; ⟨α, (N α).zero_mem⟩
        add_mem' := by
          rintro _ _ ⟨α, hx⟩ ⟨β, hy⟩
          obtain ⟨γ, hα, hβ⟩ := hdir α β
          exact ⟨γ, (N γ).add_mem (hα hx) (hβ hy)⟩
        smul_mem' := by
          rintro r _ ⟨α, hx⟩
          exact ⟨α, (N α).smul_mem r hx⟩ }
    have hle : (⨆ α : ι, N α) ≤ U := iSup_le fun α _ hx => ⟨α, hx⟩
    rw [htop] at hle
    exact fun _ => hle Submodule.mem_top
  have hexFin : ∀ {m : ℕ} (x : Fin m → M), ∃ α : ι, ∀ i : Fin m, x i ∈ N α := by
    intro m; induction m with
    | zero => intro _; obtain ⟨α⟩ := hι; exact ⟨α, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro x
      obtain ⟨α₁, hα₁⟩ := hexOne (x 0)
      obtain ⟨α₂, hα₂⟩ := ih (Fin.tail x)
      obtain ⟨γ, h1, h2⟩ := hdir α₁ α₂
      exact ⟨γ, fun i => Fin.cases (h1 hα₁) (fun j => h2 (hα₂ j)) i⟩
  intro m r x hrx
  obtain ⟨α, hα⟩ := hexFin x
  let x' : Fin m → N α := fun i => ⟨x i, hα i⟩
  have hrx' : ∑ i : Fin m, r i • x' i = 0 := Subtype.ext <| by
    simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using hrx
  obtain ⟨k, A, y, hy, hAr⟩ := hflat α r x' hrx'
  exact ⟨k, A, fun j => (y j).val,
    fun i => by
      simpa only [x', Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (hy i),
    hAr⟩

private theorem isEquatFlatMod_of_isLocalization (R : Type u) [CommRing R] (S : Submonoid R)
    (L : Type v) [CommRing L] [Algebra R L] [IsLocalization S L] : IsEquatFlatMod R L := by
  intro m r x hrx
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite S x
  let a : Fin m → R := fun i => Classical.choose (hs i)
  have ha : ∀ i, algebraMap R L (a i) = (s : R) • x i := fun i => Classical.choose_spec (hs i)
  have hmap0 : algebraMap R L (∑ i : Fin m, r i * a i) = 0 := by
    rw [map_sum]
    calc
      ∑ i, algebraMap R L (r i * a i) = ∑ i, r i • ((s : R) • x i) :=
        Finset.sum_congr rfl fun i _ => by rw [map_mul, ha i, Algebra.smul_def, Algebra.smul_def]
      _ = (s : R) • ∑ i, r i • x i := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      _ = 0 := by rw [hrx, smul_zero]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff S L _).mp hmap0
  refine ⟨1, fun i _ => (t : R) * a i, fun _ => IsLocalization.mk' L (1 : R) (t * s),
    fun i => ?_, fun _ => ?_⟩
  · rw [Fin.sum_univ_one, ← (IsLocalization.map_units L (t * s)).mul_right_inj]
    symm
    calc
      algebraMap R L ((t * s : S) : R) * (((t : R) * a i) • IsLocalization.mk' L (1 : R) (t * s))
          = algebraMap R L ((t : R) * a i) *
              (IsLocalization.mk' L (1 : R) (t * s) * algebraMap R L ((t * s : S) : R)) := by
        rw [Algebra.smul_def]; ring
      _ = algebraMap R L (t : R) * algebraMap R L (a i) := by
        rw [IsLocalization.mk'_spec, map_one, mul_one, map_mul]
      _ = algebraMap R L ((t * s : S) : R) * x i := by
        rw [ha i, Algebra.smul_def, Submonoid.coe_mul, map_mul, mul_assoc]
  · calc
      ∑ i, r i * ((t : R) * a i) = (t : R) * ∑ i, r i * a i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := ht

private def finConsLinearEquiv (R : Type u) [CommRing R] (r : ℕ) :
    (R × (Fin r → R)) ≃ₗ[R] (Fin (r + 1) → R) where
  toFun p := Fin.cons p.fst p.snd
  map_add' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_smul' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  invFun f := (f 0, Fin.tail f)
  left_inv _ := Prod.ext rfl (funext fun _ => rfl)
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem pid_split_principal_coord {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (p₀ : M →ₗ[R] R) (hg0 : Submodule.IsPrincipal.generator (LinearMap.range p₀) ≠ 0) :
    Nonempty (M ≃ₗ[R] (R × LinearMap.ker p₀)) := by
  let I := LinearMap.range p₀
  let g := Submodule.IsPrincipal.generator I
  obtain ⟨m₀, hm₀⟩ := Submodule.IsPrincipal.generator_mem I
  have hdiv : ∀ v : M, ∃ c : R, p₀ v = c * g := fun v => by
    obtain ⟨c, hc⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp ⟨v, rfl⟩
    exact ⟨c, by simpa only [smul_eq_mul] using hc⟩
  have huniq : ∀ c₁ c₂ : R, c₁ * g = c₂ * g → c₁ = c₂ := fun _ _ h => mul_right_cancel₀ hg0 h
  let coeff : M →ₗ[R] R :=
    { toFun := fun v => Classical.choose (hdiv v)
      map_add' := fun v₁ v₂ => huniq _ _ (by
        rw [add_mul, ← Classical.choose_spec (hdiv v₁), ← Classical.choose_spec (hdiv v₂),
          ← map_add, ← Classical.choose_spec (hdiv (v₁ + v₂))])
      map_smul' := fun s v => huniq _ _ (by
        rw [RingHom.id_apply, smul_eq_mul, mul_assoc, ← Classical.choose_spec (hdiv v),
          ← smul_eq_mul s (p₀ v), ← map_smul, ← Classical.choose_spec (hdiv (s • v))]) }
  have hspec : ∀ v, p₀ v = coeff v * g := fun v => Classical.choose_spec (hdiv v)
  have hm0 : coeff m₀ = 1 := huniq _ _ (by rw [← hspec, hm₀, one_mul])
  have hK : ∀ v : LinearMap.ker p₀, coeff v.val = 0 := fun v =>
    huniq _ _ (by rw [← hspec, LinearMap.mem_ker.mp v.property, zero_mul])
  exact ⟨{
    toFun := fun v =>
      (coeff v, ⟨v - coeff v • m₀, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hm₀, smul_eq_mul, hspec v, sub_self]⟩)
    map_add' := fun v₁ v₂ => Prod.ext (map_add coeff v₁ v₂) (Subtype.ext <| by
      change v₁ + v₂ - coeff (v₁ + v₂) • m₀ = (v₁ - coeff v₁ • m₀) + (v₂ - coeff v₂ • m₀)
      rw [map_add, add_smul]; abel)
    map_smul' := fun s v => Prod.ext (map_smul coeff s v) (Subtype.ext <| by
      change s • v - coeff (s • v) • m₀ = s • (v - coeff v • m₀)
      rw [map_smul, smul_eq_mul, smul_sub, mul_smul])
    invFun := fun p => p.fst • m₀ + p.snd.val
    left_inv := fun _ => by simp only [add_sub_cancel]
    right_inv := fun _ => Prod.ext
      (by simp only [map_add, map_smul, smul_eq_mul, hm0, mul_one, hK, add_zero])
      (Subtype.ext <| by
        simp only [map_add, map_smul, smul_eq_mul, hm0, mul_one, hK, add_zero,
          add_sub_cancel_left]) }⟩

private theorem pid_submodule_fin_free {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∀ (d : ℕ) (M : Submodule R (Fin d → R)), ∃ r : ℕ, Nonempty (M ≃ₗ[R] (Fin r → R)) := by
  intro d; induction d with
  | zero =>
    intro M
    refine ⟨0, ⟨?_⟩⟩
    exact
      { toFun := fun _ => Fin.elim0
        map_add' := fun _ _ => funext fun i => Fin.elim0 i
        map_smul' := fun _ _ => funext fun i => Fin.elim0 i
        invFun := fun _ => 0
        left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
        right_inv := fun _ => funext fun i => Fin.elim0 i }
  | succ d ih =>
    intro M
    let p₀ : M →ₗ[R] R :=
      { toFun := fun v => v.val 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let K := LinearMap.ker p₀
    let tailMap : K →ₗ[R] (Fin d → R) :=
      { toFun := fun v => Fin.tail v.val.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htailInj : Function.Injective tailMap := fun v₁ v₂ heq =>
      Subtype.ext <| Subtype.ext <| funext fun i =>
        Fin.cases ((LinearMap.mem_ker.mp v₁.property).trans (LinearMap.mem_ker.mp v₂.property).symm)
          (fun j => congrFun heq j) i
    let eK : K ≃ₗ[R] LinearMap.range tailMap := LinearEquiv.ofBijective tailMap.rangeRestrict
      ⟨fun _ _ h => htailInj (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict _⟩
    obtain ⟨r, ⟨eK'⟩⟩ := ih (LinearMap.range tailMap)
    let eKFin : K ≃ₗ[R] (Fin r → R) := eK.trans eK'
    by_cases hg0 : Submodule.IsPrincipal.generator (LinearMap.range p₀) = 0
    · have hKtop : ∀ v : M, v ∈ K := fun v => by
        rw [LinearMap.mem_ker]
        obtain ⟨s, hs⟩ :=
          (Submodule.IsPrincipal.mem_iff_eq_smul_generator (LinearMap.range p₀)).mp ⟨v, rfl⟩
        rw [hg0, smul_zero] at hs; exact hs
      let eMK : M ≃ₗ[R] K :=
        { toFun := fun v => ⟨v, hKtop v⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact ⟨r, ⟨eMK.trans eKFin⟩⟩
    · obtain ⟨eProd⟩ := pid_split_principal_coord p₀ hg0
      exact ⟨r + 1, ⟨(eProd.trans (LinearEquiv.prodCongr (LinearEquiv.refl R R) eKFin)).trans
        (finConsLinearEquiv R r)⟩⟩

private theorem max_linIndep_span_denom {R : Type u} {N : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup N] [Module R N] {n : ℕ} (b : Fin n → N)
    (hb_span : Submodule.span R (Set.range b) = ⊤) :
    ∃ (T : Finset (Fin n)) (c : R),
      (∀ f : T → R, (∑ i : T, f i • b i.val = 0) → ∀ i : T, f i = 0) ∧
      c ≠ 0 ∧ ∀ x : N, c • x ∈ Submodule.span R (Set.range fun i : T => b i.val) := by
  classical
  let P : Finset (Fin n) → Prop := fun T =>
    ∀ f : T → R, (∑ i : T, f i • b i.val = 0) → ∀ i : T, f i = 0
  let good := Finset.univ.filter P
  have hgood_ne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ _ i => (Finset.notMem_empty i.val i.property).elim⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ := good.exists_max_image Finset.card hgood_ne
  have hPT : P T := (Finset.mem_filter.mp hTmem).right
  let W := Submodule.span R (Set.range fun i : T => b i.val)
  have hck : ∀ k : Fin n, ∃ c : R, c ≠ 0 ∧ c • b k ∈ W := fun k => by
    by_cases hkT : k ∈ T
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨⟨k, hkT⟩, rfl⟩⟩
    · have hnotP : ¬ P (insert k T) := fun hP_ins => by
        have hle := hTmax (insert k T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_ins⟩)
        rw [Finset.card_insert_of_notMem hkT] at hle; omega
      dsimp only [P] at hnotP; push Not at hnotP
      obtain ⟨f, hfsum, i₀, hi₀⟩ := hnotP
      have hsplit : f ⟨k, Finset.mem_insert_self k T⟩ • b k +
          ∑ i : T, f ⟨i.val, Finset.mem_insert_of_mem i.property⟩ • b i.val = 0 := by
        have h1 : (∑ i : ↥(insert k T), f i • b i.val) =
            ∑ x ∈ insert k T, (if h : x ∈ insert k T then f ⟨x, h⟩ • b x else 0) := by
          rw [← Finset.sum_coe_sort (insert k T)]
          exact Finset.sum_congr rfl fun (x : ↥(insert k T)) _ => by
            simp only [x.property, dite_true]
        rw [h1, Finset.sum_insert hkT] at hfsum
        simp only [Finset.mem_insert_self, dite_true] at hfsum
        rw [← hfsum]; congr 1; rw [← Finset.sum_coe_sort T]
        exact Finset.sum_congr rfl fun (i : ↥T) _ => by
          simp only [Finset.mem_insert_of_mem i.property, dite_true]
      have hfk_ne : f ⟨k, Finset.mem_insert_self k T⟩ ≠ 0 := fun hfk0 => by
        rw [hfk0, zero_smul, zero_add] at hsplit
        have hall0 := hPT (fun i : T => f ⟨i.val, Finset.mem_insert_of_mem i.property⟩) hsplit
        rcases Finset.mem_insert.mp i₀.property with heq | hmemT
        · exact hi₀ ((Subtype.ext heq : i₀ = ⟨k, Finset.mem_insert_self k T⟩) ▸ hfk0)
        · exact hi₀ (hall0 ⟨i₀.val, hmemT⟩)
      refine ⟨f ⟨k, Finset.mem_insert_self k T⟩, hfk_ne, ?_⟩
      have heq : f ⟨k, Finset.mem_insert_self k T⟩ • b k =
          ∑ i : T, (-f ⟨i.val, Finset.mem_insert_of_mem i.property⟩) • b i.val := by
        rw [eq_neg_of_add_eq_zero_left hsplit, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => (neg_smul _ _).symm
      rw [heq]
      exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let c : R := ∏ k : Fin n, Classical.choose (hck k)
  refine ⟨T, c, hPT, Finset.prod_ne_zero_iff.mpr fun k _ => (Classical.choose_spec (hck k)).left,
    fun x => ?_⟩
  have hle : Submodule.span R (Set.range b) ≤ W.comap (LinearMap.lsmul R N c) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => Classical.choose (hck j)) (Finset.mem_univ k)
    change c • b k ∈ W
    dsimp only [c]
    rw [hq, mul_comm, mul_smul]
    exact W.smul_mem q (Classical.choose_spec (hck k)).right
  exact hle (hb_span ▸ Submodule.mem_top)

private theorem pid_fg_torsionFree_free {R : Type u} {N : Type v} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup N] [Module R N]
    (hfg : (⊤ : Submodule R N).FG) (htf : IsTorsionFreeMod R N) :
    ∃ r : ℕ, Nonempty (N ≃ₗ[R] (Fin r → R)) := by
  classical
  obtain ⟨Sgen, hSgen⟩ := hfg
  let eGen := Sgen.equivFin
  let b : Fin Sgen.card → N := fun i => (eGen.symm i).val
  have hb_span : Submodule.span R (Set.range b) = ⊤ := by
    have hr : Set.range b = (Sgen : Set N) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe, b]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (eGen.symm i).property,
        fun hx => ⟨eGen ⟨x, hx⟩, by simp only [Equiv.symm_apply_apply]⟩⟩
    rw [hr, hSgen]
  obtain ⟨T, c, hPT, hc_ne, hc_mem⟩ := max_linIndep_span_denom b hb_span
  let W := Submodule.span R (Set.range fun i : T => b i.val)
  let eT := T.equivFin
  let spanMap : (Fin T.card → R) →ₗ[R] W :=
    { toFun := fun v => ⟨∑ j, v j • b (eT.symm j).val,
        Submodule.sum_mem W fun j _ => W.smul_mem (v j) (Submodule.subset_span ⟨eT.symm j, rfl⟩)⟩
      map_add' := fun _ _ => Subtype.ext (by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add])
      map_smul' := fun _ _ => Subtype.ext (by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
          Finset.smul_sum, mul_smul]) }
  have hspanBij : Function.Bijective spanMap := by
    constructor
    · intro v₁ v₂ heq
      have hdiff : ∑ j, (v₁ j - v₂ j) • b (eT.symm j).val = 0 := by
        have hval := congrArg Subtype.val heq
        simp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk] at hval
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hval
        simpa only [sub_smul] using hval
      have hT0 : ∑ i : T, (v₁ (eT i) - v₂ (eT i)) • b i.val = 0 := by
        have hcomp := Equiv.sum_comp eT.symm (fun i : T => (v₁ (eT i) - v₂ (eT i)) • b i.val)
        simp only [Equiv.apply_symm_apply] at hcomp
        exact hcomp.symm.trans hdiff
      have hall := hPT (fun i : T => v₁ (eT i) - v₂ (eT i)) hT0
      ext j
      exact sub_eq_zero.mp (by simpa only [Equiv.apply_symm_apply] using hall (eT.symm j))
    · rintro ⟨w, hw⟩
      have hle : W ≤ LinearMap.range (W.subtype.comp spanMap) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single (eT i) 1, ?_⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, spanMap, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [Finset.sum_eq_single (eT i)]
        · simp only [Pi.single_eq_same, one_smul, Equiv.symm_apply_apply]
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, zero_smul]
        · intro hi; exact absurd (Finset.mem_univ (eT i)) hi
      obtain ⟨v, hv⟩ := hle hw; exact ⟨v, Subtype.ext hv⟩
  let eW : W ≃ₗ[R] (Fin T.card → R) := (LinearEquiv.ofBijective spanMap hspanBij).symm
  let cMul : N →ₗ[R] W :=
    { toFun := fun x => ⟨c • x, hc_mem x⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun r x => Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul]; exact smul_comm c r x) }
  let ι : N →ₗ[R] (Fin T.card → R) := eW.toLinearMap.comp cMul
  have hιInj : Function.Injective ι := fun x₁ x₂ heq => by
    have hsub : ι (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
    have hw0 : cMul (x₁ - x₂) = 0 := eW.injective (by
      simpa only [ι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_zero] using hsub)
    exact sub_eq_zero.mp
      (htf c (x₁ - x₂) (mem_nonZeroDivisors_of_ne_zero hc_ne) (congrArg Subtype.val hw0))
  let eNR : N ≃ₗ[R] LinearMap.range ι := LinearEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h => hιInj (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict _⟩
  obtain ⟨r, ⟨eRFin⟩⟩ := pid_submodule_fin_free T.card (LinearMap.range ι)
  exact ⟨r, ⟨eNR.trans eRFin⟩⟩

private theorem isTorsionFreeMod_of_isEquatFlatMod {R : Type u} {F : Type v} [CommRing R]
    [AddCommGroup F] [Module R F] (hFlat : IsEquatFlatMod R F) : IsTorsionFreeMod R F := by
  intro r x hr hrx
  obtain ⟨k, A, y, hy, hAr⟩ := hFlat (fun _ : Fin 1 => r) (fun _ : Fin 1 => x)
    (by simpa only [Fin.sum_univ_one] using hrx)
  rw [hy 0]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : r * A 0 j = 0 := by simpa only [Fin.sum_univ_one] using hAr j
  rw [mem_nzd_mul_left_eq_zero hr h0, zero_smul]

private theorem isEquatFlatMod_of_pid_torsionFree {R : Type u} {F : Type v} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup F] [Module R F]
    (htf : IsTorsionFreeMod R F) : IsEquatFlatMod R F := by
  classical
  let idx := {N : Submodule R F // N.FG}
  have hne : Nonempty idx := ⟨⟨⊥, Submodule.fg_bot⟩⟩
  refine @isEquatFlatMod_of_directedUnion R F idx _ _ _ hne (fun N : idx => N.val)
    (fun α β => ⟨⟨α.val ⊔ β.val, α.property.sup β.property⟩, le_sup_left, le_sup_right⟩)
    (by
      rw [eq_top_iff]; intro x _
      exact Submodule.mem_iSup_of_mem
        ⟨Submodule.span R ({x} : Set F), ⟨{x}, by simp only [Finset.coe_singleton]⟩⟩
        (Submodule.subset_span rfl))
    (fun α => ?_)
  have : Module.Finite R α.val := Module.Finite.iff_fg.mpr α.property
  have hfg_top : (⊤ : Submodule R α.val).FG := Module.Finite.fg_top
  have htfα : IsTorsionFreeMod R α.val := fun r y hr hry =>
    Subtype.ext (htf r y.val hr (congrArg Subtype.val hry))
  obtain ⟨r, ⟨e⟩⟩ := pid_fg_torsionFree_free hfg_top htfα
  have : Module.Projective R α.val := Module.Projective.of_equiv e.symm
  exact @isEquatFlatMod_of_flat R α.val _ _ _ inferInstance

private theorem not_projective_int_rat : ¬ Module.Projective ℤ ℚ := by
  intro hQ
  obtain ⟨ι, e, φ, supp, hdb⟩ := (projMod_four_way_iff.{0, 0, 0, 0} ℤ ℚ).right.right.right.mp hQ
  have hex : ∃ i ∈ supp 1, φ i 1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact one_ne_zero
      ((hdb 1).right.trans (Finset.sum_eq_zero fun i hi => by rw [hall i hi, zero_smul]))
  obtain ⟨i, _, hi⟩ := hex
  let n : ℤ := φ i 1
  let k : ℤ := (n.natAbs + 1 : ℕ)
  have hk0 : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by dsimp only [k]; omega)
  have hmul : k * φ i (k : ℚ)⁻¹ = n := by
    rw [← smul_eq_mul, ← map_smul, zsmul_eq_mul, mul_inv_cancel₀ hk0]
  have habs : (n.natAbs + 1) * (φ i (k : ℚ)⁻¹).natAbs = n.natAbs := by
    simpa only [Int.natAbs_mul, k, Int.natAbs_natCast] using congrArg Int.natAbs hmul
  have hn_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hi
  have hq_pos : 0 < (φ i (k : ℚ)⁻¹).natAbs := by
    by_contra h0; have hq0 : (φ i (k : ℚ)⁻¹).natAbs = 0 := by omega
    rw [hq0, mul_zero] at habs; omega
  have hge := Nat.le_mul_of_pos_right (n.natAbs + 1) hq_pos
  omega

end FlatPrivate

/-- **Bourbaki / Govorov–Lazard Equational Flatness Criterion (`iff` `Module.Flat`):** over every
commutative ring `R`, `IsEquatFlatMod R F` holds iff `Module.Flat R F`, and implies injection
preservation of `- ⊗[R] F` across all universes. -/
theorem equatFlatMod_iff_flat (R : Type u) (F : Type v) [CommRing R] [AddCommGroup F]
    [Module R F] :
    (IsEquatFlatMod R F ↔ Module.Flat R F) ∧
    (IsEquatFlatMod R F →
      ∀ ⦃A : Type w₁⦄ ⦃B : Type w₂⦄ [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        (i : A →ₗ[R] B), Function.Injective i →
        Function.Injective (TensorProduct.map i (LinearMap.id : F →ₗ[R] F))) :=
  ⟨⟨flat_of_isEquatFlatMod, fun _ => isEquatFlatMod_of_flat⟩, tensorMap_inj_of_isEquatFlatMod⟩

/-- **Projective Implies Flat, Directed-Union Flatness, Localization Flatness, and Two-Way PID
`Flat ↔ Torsion-Free` Theorem.** -/
theorem flatMod_projective_directedUnion_localization_and_pid :
    (∀ {R : Type u} {P : Type v} [CommRing R] [AddCommGroup P] [Module R P],
      Module.Projective R P → IsEquatFlatMod R P ∧ Module.Flat R P) ∧
    (∀ {R : Type u} {M : Type v} {ι : Type w₁} [CommRing R] [AddCommGroup M] [Module R M]
        [Nonempty ι] (N : ι → Submodule R M),
      (∀ α β : ι, ∃ γ : ι, N α ≤ N γ ∧ N β ≤ N γ) →
      (⨆ α : ι, N α) = ⊤ →
      (∀ α : ι, IsEquatFlatMod R (N α)) →
      IsEquatFlatMod R M ∧ Module.Flat R M) ∧
    (∀ (R : Type u) [CommRing R] (S : Submonoid R) (L : Type v) [CommRing L] [Algebra R L]
        [IsLocalization S L],
      IsEquatFlatMod R L ∧ Module.Flat R L) ∧
    (∀ {R : Type u} {F : Type v} [CommRing R] [AddCommGroup F] [Module R F],
      IsEquatFlatMod R F → IsTorsionFreeMod R F) ∧
    (∀ {R : Type u} {F : Type v} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
        [AddCommGroup F] [Module R F],
      (IsEquatFlatMod R F ↔ IsTorsionFreeMod R F) ∧
        (Module.Flat R F ↔ IsTorsionFreeMod R F)) ∧
    IsEquatFlatMod ℤ ℚ ∧
    ¬ Module.Projective ℤ ℚ ∧
    ¬ IsEquatFlatMod ℤ (ZMod 2) := by
  have hRatFlat : IsEquatFlatMod ℤ ℚ := isEquatFlatMod_of_pid_torsionFree fun r q hr hrq => by
    have hrq' : (r : ℚ) * q = 0 := by simpa only [zsmul_eq_mul] using hrq
    exact (mul_eq_zero.mp hrq').resolve_left (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hr))
  have hZMod2NotFlat : ¬ IsEquatFlatMod ℤ (ZMod 2) := fun hF =>
    absurd (isTorsionFreeMod_of_isEquatFlatMod hF 2 (1 : ZMod 2)
      (mem_nonZeroDivisors_of_ne_zero (by decide)) (by decide)) (by decide)
  refine ⟨fun hP => ⟨@isEquatFlatMod_of_flat _ _ _ _ _ inferInstance, inferInstance⟩,
    fun N hdir htop hflat =>
      have h : IsEquatFlatMod _ _ := isEquatFlatMod_of_directedUnion N hdir htop hflat
      ⟨h, flat_of_isEquatFlatMod h⟩,
    fun R _ S L _ _ _ =>
      have h : IsEquatFlatMod R L := isEquatFlatMod_of_isLocalization R S L
      ⟨h, flat_of_isEquatFlatMod h⟩,
    isTorsionFreeMod_of_isEquatFlatMod,
    fun {_ _ _ _ _ _ _} =>
      let heq := ⟨isTorsionFreeMod_of_isEquatFlatMod, isEquatFlatMod_of_pid_torsionFree⟩
      ⟨heq, (equatFlatMod_iff_flat.{u, v, 0, 0} _ _).left.symm.trans heq⟩,
    hRatFlat, not_projective_int_rat, hZMod2NotFlat⟩

end Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat
