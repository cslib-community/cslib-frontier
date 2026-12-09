/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Homological.ProjectiveInjectiveBaerAndFlat
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Checked Witnesses and Axiom Guards for `ProjectiveInjectiveBaerAndFlat`

Exercises every public theorem and definition in
`Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat`:

1. Projective 4-way characterization (`projMod_four_way_iff`), covariant `Hom` exactness
   (`projMod_iff_covariant_hom_exact`) on `0 → ℤ → ℤ → ZMod 2 → 0`, local-ring freeness
   (`fg_projMod_localRing_free`) over `ℚ`, and non-free projective sharpness
   (`zmod6_idempotentIdeal_projMod_not_free`) for `span {3} ≤ ZMod 6`.
2. Baer's injective criterion (`baer_injective_criterion_iff`), contravariant `Hom` exactness
   (`injMod_iff_contravariant_hom_exact`), PID divisibility (`pid_injMod_iff_divisibleMod`),
   injectivity and cogeneration of `ℚ` and `RatModInt = ℚ ⧸ ℤ` vs non-injective `ℤ`
   (`rat_and_ratModInt_injMod_and_int_not_injMod`), and Eckmann–Schopf coinduction enough
   injectives (`enough_injectives_via_coindInt`) on `ZMod 6` over `ℤ` and `span {3}` over `ZMod 6`.
3. Bourbaki–Govorov–Lazard equational flatness (`equatFlatMod_iff_flat`) and projective,
   directed-union, localization (`Localization.Away (Polynomial.X : Polynomial ℚ)`), and PID
   `flat ↔ torsion-free` consequences (`flatMod_projective_directedUnion_localization_and_pid`).
4. Standard-axiom `#guard_msgs` verification for all `20` public declarations, plus top-level
   `assert_not_exists Real` and `assert_not_exists Complex`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Algebra.Homological.ProjectiveInjectiveBaerAndFlat

open Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat
open scoped BigOperators Pointwise TensorProduct

/-! ### 1. Projective modules, covariant `Hom` exactness, local freeness, and `ZMod 6` sharpness -/

/-- The `ℚ`-module `ℚ × ℚ` is projective, splits surjections, and is a free direct summand. -/
example :
    Module.Projective ℚ (ℚ × ℚ) ∧
    (∃ (ι : Type) (Q : Type) (_ : AddCommGroup Q) (_ : Module ℚ Q),
      Nonempty (((ℚ × ℚ) × Q) ≃ₗ[ℚ] (ι →₀ ℚ))) := by
  have hP : Module.Projective ℚ (ℚ × ℚ) := by
    rw [(projMod_four_way_iff.{0, 0, 0, 0} ℚ (ℚ × ℚ)).right.right.right]
    refine ⟨Fin 2, ![((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))],
      ![LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ], fun _ => Finset.univ, fun p => ?_⟩
    refine ⟨fun i _ => Finset.mem_univ i, ?_⟩
    rw [Fin.sum_univ_two]
    ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨hP, (projMod_four_way_iff.{0, 0, 0, 0} ℚ (ℚ × ℚ)).right.right.left.mp hP⟩

/-- Covariant `Hom_ℤ(ℤ, ·)` preserves exactness of `0 → ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2 → 0`. -/
example :
    let i : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
    let q : ℤ →ₗ[ℤ] ZMod 2 :=
      { toFun := fun n => (n : ZMod 2)
        map_add' := fun _ _ => Int.cast_add _ _
        map_smul' := fun c x => by
          simp only [smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul] }
    Function.Injective (fun h : ℤ →ₗ[ℤ] ℤ => i.comp h) ∧
      Set.range (fun h : ℤ →ₗ[ℤ] ℤ => i.comp h) = {g : ℤ →ₗ[ℤ] ℤ | q.comp g = 0} ∧
      Function.Surjective (fun g : ℤ →ₗ[ℤ] ℤ => q.comp g) := by
  dsimp only
  let i : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  let q : ℤ →ₗ[ℤ] ZMod 2 :=
    { toFun := fun n => (n : ZMod 2)
      map_add' := fun _ _ => Int.cast_add _ _
      map_smul' := fun c x => by
        simp only [smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul] }
  have hi : Function.Injective i := fun a b h => by change (2 : ℤ) * a = 2 * b at h; omega
  have hex : LinearMap.range i = LinearMap.ker q := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, i, q, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  have hq : Function.Surjective q := fun z => ⟨z.val, by
    change ((z.val : ℤ) : ZMod 2) = z
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  exact (projMod_iff_covariant_hom_exact ℤ ℤ).mp inferInstance i q hi hex hq

/-- Local-ring freeness instantiated on `ℚ × ℚ` over the local ring `ℚ`. -/
example :
    ∃ d : ℕ, Nonempty (Module.Basis (Fin d) ℚ (ℚ × ℚ)) ∧
      Nonempty ((ℚ × ℚ) ≃ₗ[ℚ] (Fin d → ℚ)) := by
  have : Module.Finite ℚ (ℚ × ℚ) := by
    refine ⟨⟨{((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))}, ?_⟩⟩
    rw [eq_top_iff]
    intro p _
    have hp : p = p.fst • ((1 : ℚ), (0 : ℚ)) + p.snd • ((0 : ℚ), (1 : ℚ)) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
    rw [hp]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, true_or]
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, or_true]
  exact @fg_projMod_localRing_free ℚ (ℚ × ℚ) _ _ _ _ this inferInstance

/-- Non-local sharpness: `Ideal.span {(3 : ZMod 6)}` is proper, nontrivial, projective, and
non-free over `ZMod 6`. -/
example :
    (3 : ZMod 6) ∈ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) ∧
      (1 : ZMod 6) ∉ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) ∧
      Module.Projective (ZMod 6) (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))) ∧
      ¬ ∃ d : ℕ,
        Nonempty (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) ≃ₗ[ZMod 6] (Fin d → ZMod 6)) := by
  refine ⟨Ideal.subset_span rfl, ?_, zmod6_idempotentIdeal_projMod_not_free.left,
    zmod6_idempotentIdeal_projMod_not_free.right⟩
  intro h1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1
  fin_cases r <;> revert hr <;> decide

/-! ### 2. Baer's criterion, contravariant `Hom`, PID divisibility, and enough injectives -/

/-- Baer extension on `ℚ`, product closure `Module.Baer ℤ (Fin 2 → ℚ)`, and contravariant `Hom`
surjectivity on `0 → ℤ --(×2)--> ℤ --(mod 2)--> ZMod 2 → 0`. -/
example :
    Module.Baer ℤ (Fin 2 → ℚ) ∧
    Module.Injective ℤ ℚ ∧
    (∃ g : ℤ →ₗ[ℤ] ℚ, ∀ (x : ℤ) (_ : x ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)),
      g x = ((x : ℚ) * 2⁻¹)) ∧
    (let i : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
     Function.Surjective (fun g : ℤ →ₗ[ℤ] ℚ => g.comp i)) := by
  have hQ : Module.Baer ℤ ℚ := rat_and_ratModInt_injMod_and_int_not_injMod.{0}.right.left
  refine ⟨(baer_injective_criterion_iff.{0, 0, 0, 0} ℤ ℚ).right.right.right (fun _ : Fin 2 => ℚ)
      (fun _ => hQ),
    (baer_injective_criterion_iff.{0, 0, 0, 0} ℤ ℚ).right.right.left hQ, ?_, ?_⟩
  · let f : Ideal.span ({(2 : ℤ)} : Set ℤ) →ₗ[ℤ] ℚ :=
      { toFun := fun x => (x.val : ℚ) * 2⁻¹
        map_add' := fun x y => by simp only [Submodule.coe_add, Int.cast_add, add_mul]
        map_smul' := fun c x => by
          simp only [SetLike.val_smul, smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul,
            mul_assoc] }
    exact hQ _ f
  · dsimp only
    let i : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
    let q : ℤ →ₗ[ℤ] ZMod 2 :=
      { toFun := fun n => (n : ZMod 2)
        map_add' := fun _ _ => Int.cast_add _ _
        map_smul' := fun c x => by
          simp only [smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul] }
    have hi : Function.Injective i := fun a b h => by change (2 : ℤ) * a = 2 * b at h; omega
    have hex : LinearMap.range i = LinearMap.ker q := by
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker, i, q, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
    have hq : Function.Surjective q := fun z => ⟨z.val, by
      change ((z.val : ℤ) : ZMod 2) = z
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    exact ((injMod_iff_contravariant_hom_exact ℤ ℚ).mp hQ i q hi hex hq).right.right

/-- PID divisibility, `RatModInt` cogeneration separating `(1 : ZMod 6) ≠ 0`, and non-injectivity
of `ℤ`. -/
example :
    (Module.Baer ℤ RatModInt ↔ IsDivisibleMod ℤ RatModInt) ∧
      Nontrivial RatModInt ∧
      (∃ φ : ZMod 6 →ₗ[ℤ] RatModInt, φ 1 ≠ 0) ∧
      ¬ Module.Baer ℤ ℤ := by
  have h := rat_and_ratModInt_injMod_and_int_not_injMod.{0}
  exact ⟨(pid_injMod_iff_divisibleMod ℤ RatModInt).right,
    h.right.right.right.right.left,
    h.right.right.right.right.right.left (1 : ZMod 6) (by decide),
    h.right.right.right.right.right.right.right⟩

/-- Coinduction enough injectives instantiated on `ZMod 6` over `ℤ` and `span {3}` over `ZMod 6`. -/
example :
    Module.Baer (ZMod 6) (CoindInt (ZMod 6) RatModInt) ∧
      Function.Injective (embedIntoInjMod ℤ (ZMod 6)) ∧
      Function.Injective (embedIntoInjMod (ZMod 6) (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)))) ∧
      (∀ (φ : ZMod 6 →ₗ[ℤ] RatModInt) (s : ℤ),
        embedIntoInjMod ℤ (ZMod 6) 1 φ s = φ (s • (1 : ZMod 6))) := by
  have h1 := enough_injectives_via_coindInt.{0, 0, 0} (ZMod 6)
    (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)))
  have h2 := enough_injectives_via_coindInt.{0, 0, 0} ℤ (ZMod 6)
  have hRatModInj : Module.Baer ℤ RatModInt :=
    rat_and_ratModInt_injMod_and_int_not_injMod.{0}.right.right.right.left
  exact ⟨h1.right.right.left RatModInt hRatModInj,
    h2.right.right.right.right.left,
    h1.right.right.right.right.left,
    fun φ s => h2.right.left 1 φ s⟩

/-! ### 3. Bourbaki–Govorov–Lazard equational flatness, localization, and PID flatness -/

/-- Equational and `Module.Flat` flatness on `ℚ`, `Localization.Away (Polynomial.X : Polynomial ℚ)`,
and `span {3} ≤ ZMod 6`, contrasted with non-projective `ℚ` and non-flat `ZMod 2`. -/
example :
    IsEquatFlatMod ℤ ℚ ∧
      Module.Flat ℤ ℚ ∧
      IsEquatFlatMod (Polynomial ℚ) (Localization.Away (Polynomial.X : Polynomial ℚ)) ∧
      Module.Flat (Polynomial ℚ) (Localization.Away (Polynomial.X : Polynomial ℚ)) ∧
      IsEquatFlatMod (ZMod 6) (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))) ∧
      ¬ Module.Projective ℤ ℚ ∧
      ¬ Module.Flat ℤ (ZMod 2) := by
  have hF := flatMod_projective_directedUnion_localization_and_pid.{0, 0, 0}
  have hQeq : IsEquatFlatMod ℤ ℚ := hF.right.right.right.right.right.left
  have hQtens : Module.Flat ℤ ℚ := (equatFlatMod_iff_flat.{0, 0, 0, 0} ℤ ℚ).left.mp hQeq
  have hLoc := hF.right.right.left (Polynomial ℚ)
    (Submonoid.powers (Polynomial.X : Polynomial ℚ))
    (Localization.Away (Polynomial.X : Polynomial ℚ))
  have hProjFlat := hF.left zmod6_idempotentIdeal_projMod_not_free.left
  have hZ2not : ¬ Module.Flat ℤ (ZMod 2) := fun ht =>
    hF.right.right.right.right.right.right.right
      ((equatFlatMod_iff_flat.{0, 0, 0, 0} ℤ (ZMod 2)).left.mpr ht)
  exact ⟨hQeq, hQtens, hLoc.left, hLoc.right, hProjFlat.left,
    hF.right.right.right.right.right.right.left, hZ2not⟩

/-- Concrete injection preservation of `- ⊗[ℤ] ℚ` along multiplication by `2` on `ℤ`. -/
example :
    Function.Injective (TensorProduct.map ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (LinearMap.id : ℚ →ₗ[ℤ] ℚ)) := by
  have hQeq : IsEquatFlatMod ℤ ℚ :=
    flatMod_projective_directedUnion_localization_and_pid.{0, 0, 0}
      |>.right.right.right.right.right.left
  have h2 : Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := fun a b h => by
    change (2 : ℤ) * a = 2 * b at h; omega
  exact (equatFlatMod_iff_flat.{0, 0, 0, 0} ℤ ℚ).right hQeq _ h2

/-! ### 4. Standard-axiom guards for all `20` public declarations -/

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.projMod_four_way_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projMod_four_way_iff

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.projMod_iff_covariant_hom_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projMod_iff_covariant_hom_exact

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.fg_projMod_localRing_free' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fg_projMod_localRing_free

/--
info:
'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.zmod6_idempotentIdeal_projMod_not_free'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zmod6_idempotentIdeal_projMod_not_free

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.baer_injective_criterion_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baer_injective_criterion_iff

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.injMod_iff_contravariant_hom_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms injMod_iff_contravariant_hom_exact

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.IsDivisibleMod' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsDivisibleMod

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.pid_injMod_iff_divisibleMod' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pid_injMod_iff_divisibleMod

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.RatModInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RatModInt

/--
info:
'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.rat_and_ratModInt_injMod_and_int_not_injMod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_and_ratModInt_injMod_and_int_not_injMod

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.CoindInt' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms CoindInt

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.instCoeFunCoindInt' depends on
axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms instCoeFunCoindInt

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.instAddCommGroupCoindInt' depends
on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instAddCommGroupCoindInt

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.instModuleCoindInt' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instModuleCoindInt

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.embedIntoInjMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms embedIntoInjMod

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.enough_injectives_via_coindInt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms enough_injectives_via_coindInt

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.IsEquatFlatMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEquatFlatMod

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.IsTorsionFreeMod' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsTorsionFreeMod

/--
info: 'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.equatFlatMod_iff_flat' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms equatFlatMod_iff_flat

/--
info:
'Cslib.Algebra.Homological.ProjectiveInjectiveBaerAndFlat.flatMod_projective_directedUnion_localization_and_pid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flatMod_projective_directedUnion_localization_and_pid

end CslibFrontierTests.Foundations.Algebra.Homological.ProjectiveInjectiveBaerAndFlat
