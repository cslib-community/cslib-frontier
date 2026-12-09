/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-!
# Tests for `SylowWielandtGroupCohomologyAndSchreierExtensions`

Strict-module client tests (plain `import`, zero public declarations, `assert_not_exists Real`,
`assert_not_exists Complex`, zero `native_decide`) providing concrete binder-free witnesses for all
61 public declarations (28 definitions/structures/instances and 33 standalone theorems), plus
`#print axioms` guards on all 61/61 public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.GroupTheory.SylowCohomologyTests

open Cslib.GroupTheory.SylowAndGroupCohomology
open scoped BigOperators

/-! ### 1. Wielandt binomials, computable Sylow bridge on `S_3`, & Burnside `pq` / `p²q` -/

/-- Concrete witnesses for `maxPrimePowExp_eq_factorization`, `wielandt_choose_prime_pow_not_dvd`,
and `wielandt_choose_prime_pow_not_dvd_prime`. -/
example :
    maxPrimePowExp 2 24 = (24 : ℕ).factorization 2 ∧
      maxPrimePowExp 2 0 = (0 : ℕ).factorization 2 ∧
      ¬ 2 ∣ Nat.choose (2 ^ 3 * 3) (2 ^ 3) ∧
      ¬ 2 ^ (1 + 1) ∣ Nat.choose (2 ^ 2 * (2 ^ 1 * 3)) (2 ^ 2) :=
  ⟨maxPrimePowExp_eq_factorization (p := 2) (n := 24) (by decide),
    maxPrimePowExp_eq_factorization (p := 2) (n := 0) (by decide),
    wielandt_choose_prime_pow_not_dvd_prime (p := 2) (a := 3) (m := 3) (by decide) (by decide),
    wielandt_choose_prime_pow_not_dvd (p := 2) (k := 2) (e := 1) (m := 3) (by decide) (by decide)⟩

/-- Concrete witnesses for `sylowFinsets`, `sylowCount`, `mem_sylowFinsets_iff_exists_sylow`,
`sylowCount_eq_card_sylow`, and `sylowCount_eq_one_iff_normal` on `S_3 = Equiv.Perm (Fin 3)`. -/
example :
    (∀ S : Finset (Equiv.Perm (Fin 3)),
      S ∈ sylowFinsets (Equiv.Perm (Fin 3)) 2 ↔
        ∃ P : Sylow 2 (Equiv.Perm (Fin 3)), (S : Set (Equiv.Perm (Fin 3))) = (P : Set _)) ∧
      sylowCount (Equiv.Perm (Fin 3)) 2 = Nat.card (Sylow 2 (Equiv.Perm (Fin 3))) ∧
      sylowCount (Equiv.Perm (Fin 3)) 3 = Nat.card (Sylow 3 (Equiv.Perm (Fin 3))) ∧
      ∃ P3 : Sylow 3 (Equiv.Perm (Fin 3)),
        (sylowCount (Equiv.Perm (Fin 3)) 3 = 1 ↔ (P3 : Subgroup (Equiv.Perm (Fin 3))).Normal) ∧
        (P3 : Subgroup (Equiv.Perm (Fin 3))).Normal := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P3⟩ := Sylow.nonempty (p := 3) (G := Equiv.Perm (Fin 3))
  have hcard6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hP3_card : Nat.card P3 = 3 := by
    have h := P3.card_eq_multiplicity
    rw [hcard6, ← maxPrimePowExp_eq_factorization (by decide : Nat.Prime 3)] at h
    have hexp : maxPrimePowExp 3 6 = 1 := by
      have h1 := maxPrimePowExp_eq_factorization (p := 3) (n := 6) (by decide)
      have hfac : (6 : ℕ).factorization 3 = 1 := by
        rw [show (6 : ℕ) = 3 ^ 1 * 2 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide)]
      exact h1.trans hfac
    rw [hexp, pow_one] at h
    exact h
  have hP3_idx : (P3 : Subgroup (Equiv.Perm (Fin 3))).index = 2 := by
    have hmul := Subgroup.card_mul_index (P3 : Subgroup (Equiv.Perm (Fin 3)))
    rw [hP3_card, hcard6] at hmul
    omega
  have hn3_dvd : Nat.card (Sylow 3 (Equiv.Perm (Fin 3))) ∣ 2 := hP3_idx ▸ P3.card_dvd_index
  have hn3_mod : Nat.card (Sylow 3 (Equiv.Perm (Fin 3))) % 3 = 1 := by
    have h := card_sylow_modEq_one 3 (Equiv.Perm (Fin 3))
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 3)] at h
  have hn3_eq1 : sylowCount (Equiv.Perm (Fin 3)) 3 = 1 := by
    rw [sylowCount_eq_card_sylow]
    have hle : Nat.card (Sylow 3 (Equiv.Perm (Fin 3))) ≤ 2 := Nat.le_of_dvd (by decide) hn3_dvd
    omega
  have hiff3 := sylowCount_eq_one_iff_normal P3
  exact ⟨fun _ => mem_sylowFinsets_iff_exists_sylow,
    sylowCount_eq_card_sylow (Equiv.Perm (Fin 3)) 2,
    sylowCount_eq_card_sylow (Equiv.Perm (Fin 3)) 3,
    ⟨P3, hiff3, hiff3.mp hn3_eq1⟩⟩

/-- Concrete Burnside–Sylow `pq` cyclicity on orders `15, 33, 35` and `pq`/`p²q` normal-Sylow +
non-simplicity on `S_3` (`6 = 2 * 3`) and `Multiplicative (ZMod 12)` (`12 = 2 ^ 2 * 3`). -/
example :
    IsCyclic (Multiplicative (ZMod 15)) ∧
      IsCyclic (Multiplicative (ZMod 33)) ∧
      IsCyclic (Multiplicative (ZMod 35)) ∧
      (∃ r, (r = 2 ∨ r = 3) ∧ ∃ P : Sylow r (Equiv.Perm (Fin 3)),
        (P : Subgroup (Equiv.Perm (Fin 3))).Normal ∧
        (P : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊥ ∧
        (P : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊤) ∧
      ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) ∧
      (∃ r, (r = 2 ∨ r = 3) ∧ ∃ P : Sylow r (Multiplicative (ZMod 12)),
        (P : Subgroup (Multiplicative (ZMod 12))).Normal ∧
        (P : Subgroup (Multiplicative (ZMod 12))) ≠ ⊥ ∧
        (P : Subgroup (Multiplicative (ZMod 12))) ≠ ⊤) ∧
      ¬ IsSimpleGroup (Multiplicative (ZMod 12)) := by
  have h15 : Nat.card (Multiplicative (ZMod 15)) = 3 * 5 := by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 15
  have h33 : Nat.card (Multiplicative (ZMod 33)) = 3 * 11 := by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 33
  have h35 : Nat.card (Multiplicative (ZMod 35)) = 5 * 7 := by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 35
  have h12 : Nat.card (Multiplicative (ZMod 12)) = 2 ^ 2 * 3 := by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 12
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact ⟨isCyclic_of_card_eq_prime_mul_prime _ (by decide) (by decide) (by decide) (by decide) h15,
    isCyclic_of_card_eq_prime_mul_prime _ (by decide) (by decide) (by decide) (by decide) h33,
    isCyclic_of_card_eq_prime_mul_prime _ (by decide) (by decide) (by decide) (by decide) h35,
    exists_normal_sylow_of_card_pq_or_p2q _ (by decide) (by decide) (by decide) (Or.inl h6),
    not_isSimpleGroup_of_card_pq_or_p2q _ (by decide) (by decide) (by decide) (Or.inl h6),
    exists_normal_sylow_of_card_pq_or_p2q _ (by decide) (by decide) (by decide) (Or.inr h12),
    not_isSimpleGroup_of_card_pq_or_p2q _ (by decide) (by decide) (by decide) (Or.inr h12)⟩

/-! ### 2. `H^0`, `H^1`, & Noether Theorem 90 (nontrivial Frobenius on `GF(4)`, `char 2 ∣ |G|`) -/

private structure GF4 : Type where
  re : ZMod 2
  im : ZMod 2
  deriving DecidableEq

private instance : Fintype GF4 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2)
    ⟨fun p => ⟨p.fst, p.snd⟩, fun x => (x.re, x.im), fun _ => rfl, fun _ => rfl⟩

private instance : Zero GF4 := ⟨⟨0, 0⟩⟩
private instance : One GF4 := ⟨⟨1, 0⟩⟩
private instance : Add GF4 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg GF4 := ⟨fun x => x⟩
private instance : Sub GF4 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Mul GF4 :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
private instance : Inv GF4 := ⟨fun x => ⟨x.re + x.im, x.im⟩⟩

private instance : Field GF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  npow := npowRec
  zpow := zpowRec
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

private def gf4Frob : GF4 ≃+* GF4 where
  toFun x := ⟨x.re + x.im, x.im⟩
  invFun x := ⟨x.re + x.im, x.im⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

private def gf4Action : Multiplicative (ZMod 2) →* (GF4 ≃+* GF4) where
  toFun g := if Multiplicative.toAdd g = 0 then RingEquiv.refl GF4 else gf4Frob
  map_one' := rfl
  map_mul' := by
    intro g h
    ext x
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then RingEquiv.refl GF4
        else gf4Frob) x =
      (if Multiplicative.toAdd g = 0 then RingEquiv.refl GF4 else gf4Frob)
        ((if Multiplicative.toAdd h = 0 then RingEquiv.refl GF4 else gf4Frob) x)
    generalize Multiplicative.toAdd g = a
    generalize Multiplicative.toAdd h = b
    fin_cases a <;> fin_cases b <;> revert x <;> decide

/-- Concrete witnesses for `CrossedHom1.map_one`, `isCohomologous1_equivalence`,
`noether_H1_units_vanishes`, `exists_trace_eq_one_of_injective_ringAut`, and
`noether_H1_additive_vanishes` on the nontrivial order-`2` Frobenius action `gf4Action`
(`char GF4 = 2 ∣ |ZMod 2|`). -/
example :
    let ρ0 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2) := 1
    Equivalence (IsCohomologous1 ρ0) ∧
      (∀ d : CrossedHom1 ρ0, d.toFun 1 = 0) ∧
      H1Vanishes (fieldUnitsAction gf4Action) ∧
      (∃ θ : GF4, (∑ g : Multiplicative (ZMod 2), gf4Action g θ) = 1) ∧
      H1Vanishes (fieldAddAction gf4Action) := by
  have hinj : Function.Injective gf4Action := by
    intro g h heq
    have hval : (if Multiplicative.toAdd g = 0 then RingEquiv.refl GF4 else gf4Frob) ⟨0, 1⟩ =
        (if Multiplicative.toAdd h = 0 then RingEquiv.refl GF4 else gf4Frob) ⟨0, 1⟩ :=
      congrArg (fun e => e ⟨0, 1⟩) heq
    apply Multiplicative.toAdd.injective
    generalize Multiplicative.toAdd g = a at hval ⊢
    generalize Multiplicative.toAdd h = b at hval ⊢
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.isValue, Fin.zero_eta, gf4Frob] at hval; exact absurd hval (by decide)
    · simp only [Fin.isValue, Fin.zero_eta, gf4Frob] at hval; exact absurd hval (by decide)
    · rfl
  exact ⟨isCohomologous1_equivalence _, fun d => d.map_one,
    noether_H1_units_vanishes gf4Action hinj,
    exists_trace_eq_one_of_injective_ringAut gf4Action hinj,
    noether_H1_additive_vanishes gf4Action hinj⟩

/-! ### 3. `H^2`, Schreier Classification, Maschke–Schur, Cyclic `H^2`, & Schur `D_8` / `Q_8` -/

/-- Concrete witnesses for `isCohomologous2_equivalence`, `schreierInl_injective`,
`schreierProj_surjective`, `ker_schreierProj_eq_range_schreierInl`, `schreierExt_conj_inl`,
`schreierExt_iso_iff_isCohomologous2`, `exists_schreierExt_iso_of_extension` (on `DihedralGroup 4`),
and `isCohomologous2_zero_iff_exists_section`. -/
example :
    let ρ0 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2) := 1
    Equivalence (IsCohomologous2 ρ0) ∧
      Function.Injective (schreierInl ρ0 schurCocycleD8) ∧
      Function.Surjective (schreierProj ρ0 schurCocycleD8) ∧
      (schreierProj ρ0 schurCocycleD8).ker = (schreierInl ρ0 schurCocycleD8).range ∧
      ((⟨0, Multiplicative.ofAdd (1, 0)⟩ : SchreierExt ρ0 schurCocycleD8) * ⟨1, 1⟩ *
          (⟨0, Multiplicative.ofAdd (1, 0)⟩ : SchreierExt ρ0 schurCocycleD8)⁻¹ = ⟨1, 1⟩) ∧
      (¬ ∃ φ : SchreierExt ρ0 schurCocycleD8 ≃* SchreierExt ρ0 schurCocycleQ8,
        (∀ a : Multiplicative (ZMod 2), φ (schreierInl ρ0 schurCocycleD8 a) =
            schreierInl ρ0 schurCocycleQ8 a) ∧
          ∀ x, schreierProj ρ0 schurCocycleQ8 (φ x) = schreierProj ρ0 schurCocycleD8 x) ∧
      (¬ ∃ s : Multiplicative (ZMod 2 × ZMod 2) →* SchreierExt ρ0 schurCocycleD8,
        ∀ g, schreierProj ρ0 schurCocycleD8 (s g) = g) ∧
      (∃ (f : TwoCocycle ρ0) (φ : SchreierExt ρ0 f ≃* DihedralGroup 4),
        (∀ a : Multiplicative (ZMod 2),
          φ (schreierInl ρ0 f a) = schurExtD8MulEquiv (schreierInl ρ0 schurCocycleD8 a)) ∧
        ∀ x : SchreierExt ρ0 f,
          schreierProj ρ0 schurCocycleD8 (schurExtD8MulEquiv.symm (φ x)) =
            schreierProj ρ0 f x) := by
  let ρ0 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2) := 1
  let ιD8 : Multiplicative (ZMod 2) →* DihedralGroup 4 :=
    schurExtD8MulEquiv.toMonoidHom.comp (schreierInl ρ0 schurCocycleD8)
  let πD8 : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) :=
    (schreierProj ρ0 schurCocycleD8).comp schurExtD8MulEquiv.symm.toMonoidHom
  have hι_inj : Function.Injective ιD8 :=
    schurExtD8MulEquiv.injective.comp (schreierInl_injective ρ0 schurCocycleD8)
  have hπ_surj : Function.Surjective πD8 :=
    (schreierProj_surjective ρ0 schurCocycleD8).comp schurExtD8MulEquiv.symm.surjective
  have hker : πD8.ker = ιD8.range := by
    ext y
    simp only [πD8, ιD8, MonoidHom.mem_ker, MonoidHom.mem_range, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    constructor
    · intro hy
      have hmem : schurExtD8MulEquiv.symm y ∈ (schreierProj ρ0 schurCocycleD8).ker := hy
      rw [ker_schreierProj_eq_range_schreierInl] at hmem
      rcases hmem with ⟨a, ha⟩
      exact ⟨a, by rw [ha, MulEquiv.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      rw [MulEquiv.symm_apply_apply]; rfl
  have hact : ∀ (e : DihedralGroup 4) (a : ZMod 2),
      e * ιD8 (Multiplicative.ofAdd a) * e⁻¹ =
        ιD8 (Multiplicative.ofAdd (ρ0 (πD8 e) a)) := by
    intro e a
    change e * schurExtD8MulEquiv ⟨a, 1⟩ * e⁻¹ = schurExtD8MulEquiv ⟨a, 1⟩
    revert e a; decide
  refine ⟨isCohomologous2_equivalence ρ0,
    schreierInl_injective ρ0 schurCocycleD8,
    schreierProj_surjective ρ0 schurCocycleD8,
    ker_schreierProj_eq_range_schreierInl ρ0 schurCocycleD8,
    schreierExt_conj_inl ρ0 schurCocycleD8 (Multiplicative.ofAdd (1, 0)) 1,
    fun h => not_isCohomologous2_schurCocycleD8_schurCocycleQ8
      ((schreierExt_iso_iff_isCohomologous2 ρ0 schurCocycleD8 schurCocycleQ8).mp h),
    fun h => not_isCoboundary2_schurCocycleD8 (by
      have h0 := (isCohomologous2_zero_iff_exists_section ρ0 schurCocycleD8).mpr h
      rwa [IsCohomologous2, sub_zero] at h0),
    exists_schreierExt_iso_of_extension ρ0 ιD8 πD8 hι_inj hπ_surj hker hact⟩

/-- Concrete Maschke–Schur annihilation and coprime splitting on `ZMod 2` acting on `ZMod 3`. -/
example :
    let ρcop : Multiplicative (ZMod 2) →* AddMonoid.End (ZMod 3) := 1
    (∀ d : CrossedHom1 ρcop, IsCoboundary1 ρcop (Fintype.card (Multiplicative (ZMod 2)) • d)) ∧
      (∀ f : TwoCocycle ρcop, IsCoboundary2 ρcop (Fintype.card (Multiplicative (ZMod 2)) • f)) ∧
      H1Vanishes ρcop ∧ H2Vanishes ρcop ∧
      (∀ f : TwoCocycle ρcop, ∃ s : Multiplicative (ZMod 2) →* SchreierExt ρcop f,
        ∀ g : Multiplicative (ZMod 2), schreierProj ρcop f (s g) = g) := by
  let ρcop : Multiplicative (ZMod 2) →* AddMonoid.End (ZMod 3) := 1
  have hcop23 : Nat.Coprime (Fintype.card (Multiplicative (ZMod 2))) (Fintype.card (ZMod 3)) := by
    rw [ZMod.card 3, show Fintype.card (Multiplicative (ZMod 2)) = 2 from ZMod.card 2]; decide
  exact ⟨fun d => isCoboundary1_card_smul ρcop d,
    fun f => isCoboundary2_card_smul ρcop f,
    h1Vanishes_of_coprime_card ρcop hcop23,
    h2Vanishes_of_coprime_card ρcop hcop23,
    fun f => exists_section_schreierExt_of_coprime_card ρcop hcop23 f⟩

/-- Concrete cyclic `H^2(ZMod 2, ZMod 2) ≃ ZMod 2` via `exists_isCohomologous2_cyclicStdCocycle`
and `isCoboundary2_cyclicStdCocycle_iff`. -/
example :
    let ρ : Multiplicative (ZMod 2) →* AddMonoid.End (ZMod 2) := 1
    have h0 : (0 : ZMod 2) ∈ gmodInvariants ρ := fun _ => rfl
    have h1 : (1 : ZMod 2) ∈ gmodInvariants ρ := fun _ => rfl
    (cyclicStdCocycle ρ 1 h1).toFun (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 1 ∧
      IsCoboundary2 ρ (cyclicStdCocycle ρ 0 h0) ∧
      ¬ IsCoboundary2 ρ (cyclicStdCocycle ρ 1 h1) ∧
      (∀ f : TwoCocycle ρ,
        ∃ ha : (∑ k ∈ Finset.range 2,
          f.toFun (Multiplicative.ofAdd (k : ZMod 2)) (Multiplicative.ofAdd 1)) ∈
            gmodInvariants ρ,
          IsCohomologous2 ρ f (cyclicStdCocycle ρ _ ha)) := by
  let ρ : Multiplicative (ZMod 2) →* AddMonoid.End (ZMod 2) := 1
  have h0 : (0 : ZMod 2) ∈ gmodInvariants ρ := fun _ => rfl
  have h1 : (1 : ZMod 2) ∈ gmodInvariants ρ := fun _ => rfl
  refine ⟨by decide,
    (isCoboundary2_cyclicStdCocycle_iff ρ 0 h0).mpr ⟨0, by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl⟩,
    fun h => ?_,
    fun f => exists_isCohomologous2_cyclicStdCocycle ρ f⟩
  rcases (isCoboundary2_cyclicStdCocycle_iff ρ 1 h1).mp h with ⟨b, hb⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hb
  change (1 : ZMod 2) = b + b at hb
  have hz : b + b = (0 : ZMod 2) := by fin_cases b <;> decide
  rw [hz] at hb
  exact one_ne_zero hb

/-- Concrete witnesses for Schur's `D_8` and `Q_8` cocycles and their computable `MulEquiv`s to
Mathlib's `DihedralGroup 4` and `QuaternionGroup 2`. -/
example :
    ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
        schurCocycleD8 ∧
      ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
        schurCocycleQ8 ∧
      ¬ IsCohomologous2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
        schurCocycleD8 schurCocycleQ8 ∧
      schurExtD8MulEquiv ⟨0, Multiplicative.ofAdd (1, 1)⟩ = DihedralGroup.r 1 ∧
      schurExtQ8MulEquiv ⟨0, Multiplicative.ofAdd (1, 0)⟩ = QuaternionGroup.a 1 ∧
      ¬ Nonempty
        (SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
            schurCocycleD8 ≃*
         SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
            schurCocycleQ8) :=
  ⟨not_isCoboundary2_schurCocycleD8, not_isCoboundary2_schurCocycleQ8,
    not_isCohomologous2_schurCocycleD8_schurCocycleQ8, rfl, rfl,
    not_nonempty_mulEquiv_schurExtD8_schurExtQ8⟩

/-! ### 4. Exhaustive `#print axioms` guards on all 61/61 public declarations -/

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.maxPrimePowExp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maxPrimePowExp

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.maxPrimePowExp_eq_factorization'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maxPrimePowExp_eq_factorization

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.wielandt_choose_prime_pow_not_dvd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wielandt_choose_prime_pow_not_dvd

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.wielandt_choose_prime_pow_not_dvd_prime'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wielandt_choose_prime_pow_not_dvd_prime

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.IsSubgrpCarrierFinset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsSubgrpCarrierFinset

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.instDecidableIsSubgrpCarrierFinset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableIsSubgrpCarrierFinset

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.sylowFinsets'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sylowFinsets

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.sylowCount'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sylowCount

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.mem_sylowFinsets_iff_exists_sylow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_sylowFinsets_iff_exists_sylow

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.sylowCount_eq_card_sylow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sylowCount_eq_card_sylow

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.sylowCount_eq_one_iff_normal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sylowCount_eq_one_iff_normal

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.isCyclic_of_card_eq_prime_mul_prime'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCyclic_of_card_eq_prime_mul_prime

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.exists_normal_sylow_of_card_pq_or_p2q'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_sylow_of_card_pq_or_p2q

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.not_isSimpleGroup_of_card_pq_or_p2q'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isSimpleGroup_of_card_pq_or_p2q

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.gmodInvariants'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gmodInvariants

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.CrossedHom1'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CrossedHom1

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.instAddCommGroupCrossedHom1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instAddCommGroupCrossedHom1

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.principalDeriv1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalDeriv1

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.IsCoboundary1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsCoboundary1

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.IsCohomologous1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsCohomologous1

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.H1Vanishes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms H1Vanishes

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.CrossedHom1.map_one'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CrossedHom1.map_one

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous1_equivalence'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCohomologous1_equivalence

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.fieldUnitsAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldUnitsAction

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.fieldAddAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldAddAction

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.noether_H1_units_vanishes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noether_H1_units_vanishes

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.exists_trace_eq_one_of_injective_ringAut'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_trace_eq_one_of_injective_ringAut

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.noether_H1_additive_vanishes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noether_H1_additive_vanishes

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.TwoCocycle'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoCocycle

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.instAddCommGroupTwoCocycle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instAddCommGroupTwoCocycle

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.coboundary2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coboundary2

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.IsCoboundary2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsCoboundary2

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.IsCohomologous2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsCohomologous2

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.H2Vanishes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms H2Vanishes

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous2_equivalence'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCohomologous2_equivalence

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.SchreierExt'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SchreierExt

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.instGroupSchreierExt'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instGroupSchreierExt

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.instFintypeSchreierExt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instFintypeSchreierExt

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schreierInl'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schreierInl

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schreierProj'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schreierProj

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schreierInl_injective'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schreierInl_injective

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schreierProj_surjective'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schreierProj_surjective

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.ker_schreierProj_eq_range_schreierInl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ker_schreierProj_eq_range_schreierInl

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schreierExt_conj_inl'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schreierExt_conj_inl

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schreierExt_iso_iff_isCohomologous2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schreierExt_iso_iff_isCohomologous2

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.exists_schreierExt_iso_of_extension'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_schreierExt_iso_of_extension

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous2_zero_iff_exists_section'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCohomologous2_zero_iff_exists_section

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary1_card_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCoboundary1_card_smul

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary2_card_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCoboundary2_card_smul

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.h1Vanishes_of_coprime_card'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h1Vanishes_of_coprime_card

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.h2Vanishes_of_coprime_card'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h2Vanishes_of_coprime_card

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.exists_section_schreierExt_of_coprime_card'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_section_schreierExt_of_coprime_card

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.cyclicStdCocycle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cyclicStdCocycle

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.exists_isCohomologous2_cyclicStdCocycle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_isCohomologous2_cyclicStdCocycle

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary2_cyclicStdCocycle_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCoboundary2_cyclicStdCocycle_iff

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schurCocycleD8'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schurCocycleD8

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schurCocycleQ8'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schurCocycleQ8

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.not_isCoboundary2_schurCocycleD8'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isCoboundary2_schurCocycleD8

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.not_isCoboundary2_schurCocycleQ8'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isCoboundary2_schurCocycleQ8

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.not_isCohomologous2_schurCocycleD8_schurCocycleQ8'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isCohomologous2_schurCocycleD8_schurCocycleQ8

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schurExtD8MulEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schurExtD8MulEquiv

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.schurExtQ8MulEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schurExtQ8MulEquiv

/-- info: 'Cslib.GroupTheory.SylowAndGroupCohomology.not_nonempty_mulEquiv_schurExtD8_schurExtQ8'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_nonempty_mulEquiv_schurExtD8_schurExtQ8

end CslibFrontierTests.Foundations.GroupTheory.SylowCohomologyTests
