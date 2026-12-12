/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Dickson Symplectic Classification and Flat Walsh Spectrum of `RM(2, n)`

This module proves Dickson's normal-form theorem for quadratic Boolean functions over `𝔽₂` with
complete uniqueness of the invariant triple `(h, ε, c)`, and deduces the exact flat-on-support
Walsh–Hadamard spectrum of every codeword in `RM(2, n)`.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.existsUnique_dicksonNormalForm`: every Boolean function `f`
  with `boolAlgDeg f ≤ 2` is affinely equivalent to `dicksonNormalForm n h ε c` for a unique
  admissible triple `(h, ε, c)`.
* `Cslib.BooleanAnalysis.DicksonBent.quadratic_boolWalshSum_spectrum`: for `boolAlgDeg f ≤ 2` and
  `2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n`, `boolWalshSum f α ≠ 0` holds precisely
  on the affine `2 * h`-subspace `{α | ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α}` of
  cardinality `2 ^ (2 * h)`, where `boolWalshSum f α ^ 2 = 2 ^ (2 * n - 2 * h)`; in particular,
  `IsBent f ↔ polarRadical f hf = ⊥`.

## Implementation notes

* `exists_dicksonNormalForm` proceeds by strong induction on `n`: when the polar form vanishes, `f`
  is affine (`h = 0`); otherwise a hyperbolic pair `(u, v)` with `quadPolarForm f u v = 1` splits
  off a symplectic plane and reduces the problem to its codimension-`2` orthogonal complement
  `LinearMap.ker φ`.
* Uniqueness (`existsUnique_dicksonNormalForm`) recovers `h` from `finrank (polarRadical f hf)`,
  `ε` from constancy of `f` on `polarRadical f hf`, and `c` from `boolHammingWeight f` (or `f 0`
  when `n = 0`).
* `quadratic_boolWalshSum_spectrum` first evaluates the support, cardinality, and flat squared
  magnitude on `dicksonNormalForm`, then transports them to `f` via `dualLinearEquiv`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Existence and uniqueness of Dickson normal form -/

private theorem exists_dicksonNormalForm (n : ℕ) :
    ∀ f : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 →
      ∃ t : ℕ × Bool × ZMod 2,
        ValidDicksonTriple n t.fst t.snd.fst t.snd.snd ∧
        IsAffineEquiv f (dicksonNormalForm n t.fst t.snd.fst t.snd.snd) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf
    by_cases hzero : ∀ u v : Fin n → ZMod 2, quadPolarForm f u v = 0
    · -- Case 1: The polar form vanishes identically, so `f u + f 0` is linear.
      let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun u => f u + f 0
          map_add' := fun u v => by
            have h0 := hzero u v
            unfold quadPolarForm at h0
            apply CharTwo.add_eq_zero.mp
            calc f (u + v) + f 0 + (f u + f 0 + (f v + f 0))
                = (f (u + v) + f u + f v + f 0) + (f 0 + f 0) := by ring
              _ = 0 := by rw [h0, CharTwo.add_self_eq_zero, add_zero]
          map_smul' := fun c u => by
            rcases ZMod.eq_zero_or_one c with rfl | rfl
            · simp [CharTwo.add_self_eq_zero]
            · simp }
      by_cases hℓ : ∀ u, ℓ u = 0
      · -- Subcase 1a: `f` is constant (`h = 0, ε = false, c = f 0`).
        refine ⟨(0, false, f 0), ⟨by simp, by simp⟩, LinearEquiv.refl _ _, 0, fun x => ?_⟩
        simpa [dicksonNormalForm] using CharTwo.add_eq_zero.mp (hℓ x)
      · -- Subcase 1b: `ℓ` is a nonzero linear functional, so change basis to `⟨u₀⟩ ⊕ ker ℓ`.
        push Not at hℓ
        obtain ⟨u₀, hu₀⟩ := hℓ
        have hu₀1 : ℓ u₀ = 1 := ZMod.eq_one_of_ne_zero hu₀
        have hn : 1 ≤ n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          have hu0_zero : u₀ = 0 := funext fun i => i.elim0
          rw [hu0_zero, map_zero] at hu₀1
          exact zero_ne_one hu₀1
        have hsurj : Function.Surjective ℓ := fun y => by
          rcases ZMod.eq_zero_or_one y with rfl | rfl
          · exact ⟨0, map_zero ℓ⟩
          · exact ⟨u₀, hu₀1⟩
        have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ℓ) = n - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
          have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.mpr hsurj
          rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
            Fintype.card_fin] at hrn
          omega
        let eK : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker ℓ :=
          LinearEquiv.ofFinrankEq _ _ (by
            rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hker_dim])
        let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
          { toFun := fun y => y ⟨0, by omega⟩ • u₀ +
              (eK fun j : Fin (n - 1) => y ⟨j.val + 1, by omega⟩).val
            map_add' := fun y₁ y₂ => by
              simp only [Pi.add_apply, add_smul]
              have hadd : (fun j : Fin (n - 1) => y₁ ⟨j.val + 1, by omega⟩ +
                  y₂ ⟨j.val + 1, by omega⟩) =
                  (fun j : Fin (n - 1) => y₁ ⟨j.val + 1, by omega⟩) +
                  (fun j : Fin (n - 1) => y₂ ⟨j.val + 1, by omega⟩) := rfl
              rw [hadd, map_add, Submodule.coe_add]
              abel
            map_smul' := fun c y => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              have hsm : (fun j : Fin (n - 1) => c * y ⟨j.val + 1, by omega⟩) =
                  c • (fun j : Fin (n - 1) => y ⟨j.val + 1, by omega⟩) := rfl
              rw [hsm, map_smul, SetLike.val_smul, smul_add, smul_smul] }
        have hMinj : Function.Injective M := by
          rw [injective_iff_map_eq_zero]
          intro y hy
          have hℓy : ℓ (M y) = 0 := by rw [hy, map_zero]
          have hy0 : y ⟨0, by omega⟩ = 0 := by
            simpa [M, hu₀1, LinearMap.mem_ker.mp (eK _).property] using hℓy
          have htail : (fun j : Fin (n - 1) => y ⟨j.val + 1, by omega⟩) = 0 := by
            apply eK.injective
            apply Subtype.ext
            simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hy0, zero_smul, zero_add] at hy
            rw [map_zero, Submodule.coe_zero]
            exact hy
          exact fin_fun_ext_shift (by omega : 1 ≤ n)
            (fun i hi => by
              have hi0 : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
              rw [hi0, hy0]
              rfl)
            htail
        let Meq : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
          LinearEquiv.ofBijective M (Finite.injective_iff_bijective.mp hMinj)
        refine ⟨(0, true, 0), ⟨by simpa using hn, fun _ => rfl⟩,
          Meq.symm, f 0 • Pi.single ⟨0, by omega⟩ 1, fun x => ?_⟩
        let y := Meq.symm x
        have hxy : M y = x := Meq.apply_symm_apply x
        have hfx : f x = y ⟨0, by omega⟩ + f 0 := by
          have h1 : ℓ x = y ⟨0, by omega⟩ := by
            rw [← hxy]
            simp [M, hu₀1, LinearMap.mem_ker.mp (eK _).property]
          apply CharTwo.add_eq_zero.mp
          calc f x + (y ⟨0, by omega⟩ + f 0) = (f x + f 0) + y ⟨0, by omega⟩ := by ring
            _ = ℓ x + y ⟨0, by omega⟩ := rfl
            _ = 0 := by rw [h1, CharTwo.add_self_eq_zero]
        rw [hfx]
        have h0lt : 0 < n := by omega
        simp [dicksonNormalForm, h0lt, y]
    · -- Case 2: Nonzero polar form; pick a hyperbolic pair `(u, v)` and split off `⟨u, v⟩ ⊕ W`.
      push Not at hzero
      obtain ⟨u, v, huv_ne⟩ := hzero
      have huv : quadPolarForm f u v = 1 := ZMod.eq_one_of_ne_zero huv_ne
      let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun w => (quadPolarForm f w v, quadPolarForm f w u)
          map_add' := fun _ _ => by ext <;> simp [quadPolarForm_add_left hf]
          map_smul' := fun _ _ => by ext <;> simp [quadPolarForm_smul_left] }
      have hφu : φ u = (1, 0) := by simp [φ, huv, quadPolarForm_self]
      have hφv : φ v = (0, 1) := by simp [φ, quadPolarForm_self, quadPolarForm_symm f v u, huv]
      have hsurj : Function.Surjective φ := by
        rintro ⟨a, b⟩
        refine ⟨a • u + b • v, ?_⟩
        rw [map_add, map_smul, map_smul, hφu, hφv]
        ext <;> simp
      have hWdim : Module.finrank (ZMod 2) (LinearMap.ker φ) + 2 = n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
        rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
        omega
      have hn2 : 2 ≤ n := by omega
      let eW : (Fin (n - 2) → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker φ :=
        LinearEquiv.ofFinrankEq _ _ (by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          omega)
      let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
        { toFun := fun y => y ⟨0, by omega⟩ • u + y ⟨1, by omega⟩ • v +
            (eW fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩).val
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, add_smul]
            have hadd : (fun j : Fin (n - 2) => y₁ ⟨j.val + 2, by omega⟩ +
                y₂ ⟨j.val + 2, by omega⟩) =
                (fun j : Fin (n - 2) => y₁ ⟨j.val + 2, by omega⟩) +
                (fun j : Fin (n - 2) => y₂ ⟨j.val + 2, by omega⟩) := rfl
            rw [hadd, map_add, Submodule.coe_add]
            abel
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hsm : (fun j : Fin (n - 2) => c * y ⟨j.val + 2, by omega⟩) =
                c • (fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩) := rfl
            rw [hsm, map_smul, SetLike.val_smul, smul_add, smul_add, smul_smul, smul_smul] }
      have hMinj : Function.Injective M := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        have hφy : φ (M y) = 0 := by rw [hy, map_zero]
        have hkerw : φ (eW fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩).val = 0 :=
          LinearMap.mem_ker.mp (eW _).property
        simp only [M, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hφu, hφv, hkerw,
          add_zero] at hφy
        have hy0 : y ⟨0, by omega⟩ = 0 := by simpa using congrArg Prod.fst hφy
        have hy1 : y ⟨1, by omega⟩ = 0 := by simpa using congrArg Prod.snd hφy
        have htail : (fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩) = 0 := by
          apply eW.injective
          apply Subtype.ext
          simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hy0, hy1, zero_smul, zero_add] at hy
          rw [map_zero, Submodule.coe_zero]
          exact hy
        exact fin_fun_ext_shift (by omega : 2 ≤ n)
          (fun i hi => by
            by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi_eq, hy0]
              rfl
            · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext (show i.val = 1 by omega)
              rw [hi_eq, hy1]
              rfl)
          htail
      let Meq : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
        LinearEquiv.ofBijective M (Finite.injective_iff_bijective.mp hMinj)
      -- Apply the induction hypothesis to the shifted restriction `g` on the orthogonal complement.
      let α : ZMod 2 := f u + f 0
      let β : ZMod 2 := f v + f 0
      let g : (Fin (n - 2) → ZMod 2) → ZMod 2 := fun z => f (eW z).val + α * β
      have hg_deg : boolAlgDeg g ≤ 2 := by
        let iW : (Fin (n - 2) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
          (LinearMap.ker φ).subtype.comp eW.toLinearMap
        have h1 : boolAlgDeg (fun z => f (iW z + 0)) ≤ 2 :=
          (boolAlgDeg_affine_le f iW 0).trans hf
        have h2 : g = (fun z => f (iW z + 0)) + (fun _ => α * β) := by
          ext z
          simp [g, iW]
        rw [h2]
        exact (boolAlgDeg_add_le _ _).trans
          (max_le h1 (by
            rw [boolAlgDeg_const]
            exact Nat.zero_le 2))
      obtain ⟨⟨h', ε, c⟩, hv', L', b', hgb⟩ := ih (n - 2) (by omega) g hg_deg
      have hv_new : ValidDicksonTriple n (h' + 1) ε c := by
        refine ⟨?_, hv'.const_zero_of_linear⟩
        have hle := hv'.rank_le
        cases ε <;> simp at hle ⊢ <;> omega
      -- Lift the `(n - 2)`-dimensional linear equivalence `L'` to act on the tail coordinates.
      let mkP (E : (Fin (n - 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 2) → ZMod 2))
          (y : Fin n → ZMod 2) (i : Fin n) : ZMod 2 :=
        if hi0 : i.val = 0 then y ⟨0, by omega⟩
        else if hi1 : i.val = 1 then y ⟨1, by omega⟩
        else E (fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩) ⟨i.val - 2, by omega⟩
      have hmkP_inv : ∀ (E : (Fin (n - 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 2) → ZMod 2))
          (y : Fin n → ZMod 2), mkP E.symm (mkP E y) = y := fun E y => by
        ext i
        by_cases hi0 : i.val = 0
        · simp only [mkP, hi0, ↓reduceDIte]
          exact congrArg y (Fin.ext hi0).symm
        · by_cases hi1 : i.val = 1
          · have h10 : ¬ ((1 : ℕ) = 0) := by omega
            simp only [mkP, hi1, h10, ↓reduceDIte]
            exact congrArg y (Fin.ext hi1).symm
          · simp only [mkP, hi0, hi1, ↓reduceDIte]
            have htail : (fun j : Fin (n - 2) => mkP E y ⟨j.val + 2, by omega⟩) =
                E (fun k : Fin (n - 2) => y ⟨k.val + 2, by omega⟩) := by
              ext j
              have h0 : ¬ (j.val + 2 = 0) := by omega
              have h1 : ¬ (j.val + 2 = 1) := by omega
              simp only [mkP, h0, h1, ↓reduceDIte]
              exact congrArg (E (fun k : Fin (n - 2) => y ⟨k.val + 2, by omega⟩))
                (Fin.ext (show j.val + 2 - 2 = j.val by omega))
            rw [htail, E.symm_apply_apply]
            exact congrArg y (Fin.ext (show i.val - 2 + 2 = i.val by omega))
      let P : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
        { toFun := mkP L'
          invFun := mkP L'.symm
          map_add' := fun y₁ y₂ => by
            ext i
            by_cases hi0 : i.val = 0
            · simp [mkP, hi0]
            · by_cases hi1 : i.val = 1
              · simp [mkP, hi1]
              · simp only [mkP, hi0, hi1, ↓reduceDIte, Pi.add_apply]
                have hadd : (fun j : Fin (n - 2) => y₁ ⟨j.val + 2, by omega⟩ +
                    y₂ ⟨j.val + 2, by omega⟩) =
                    (fun j : Fin (n - 2) => y₁ ⟨j.val + 2, by omega⟩) +
                    (fun j : Fin (n - 2) => y₂ ⟨j.val + 2, by omega⟩) := rfl
                rw [hadd, map_add, Pi.add_apply]
          map_smul' := fun r y => by
            ext i
            by_cases hi0 : i.val = 0
            · simp [mkP, hi0]
            · by_cases hi1 : i.val = 1
              · simp [mkP, hi1]
              · simp only [mkP, hi0, hi1, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                have hsm : (fun j : Fin (n - 2) => r * y ⟨j.val + 2, by omega⟩) =
                    r • (fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩) := rfl
                rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]
          left_inv := hmkP_inv L'
          right_inv := hmkP_inv L'.symm }
      let b_new : Fin n → ZMod 2 := fun i =>
        if hi0 : i.val = 0 then β
        else if hi1 : i.val = 1 then α
        else b' ⟨i.val - 2, by omega⟩
      refine ⟨(h' + 1, ε, c), hv_new, Meq.symm.trans P, b_new, fun x => ?_⟩
      -- Verify that `f x` splits as `(a + β) * (b + α) + g z` and matches `dicksonNormalForm`.
      let y := Meq.symm x
      let a := y ⟨0, by omega⟩
      let b := y ⟨1, by omega⟩
      let z : Fin (n - 2) → ZMod 2 := fun j => y ⟨j.val + 2, by omega⟩
      let w := (eW z).val
      have hxy : a • u + b • v + w = x := Meq.apply_symm_apply x
      have hwu : quadPolarForm f w u = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp (eW z).property)
      have hwv : quadPolarForm f w v = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp (eW z).property)
      have hpol_w : quadPolarForm f (a • u + b • v) w = 0 := by
        rw [quadPolarForm_add_left hf, quadPolarForm_smul_left, quadPolarForm_smul_left,
          quadPolarForm_symm f u w, quadPolarForm_symm f v w, hwu, hwv, mul_zero, mul_zero,
          add_zero]
      have hfx1 : f x = f (a • u + b • v) + f w + f 0 := by
        rw [← hxy]
        unfold quadPolarForm at hpol_w
        apply CharTwo.add_eq_zero.mp
        simpa [add_assoc] using hpol_w
      have hfab : f (a • u + b • v) = a * b + a * α + b * β + f 0 := by
        have hp : quadPolarForm f (a • u) (b • v) = a * b := by
          rw [quadPolarForm_smul_left, quadPolarForm_symm, quadPolarForm_smul_left,
            quadPolarForm_symm f v u, huv, mul_one]
        have hfa : f (a • u) = a * α + f 0 := by
          rcases ZMod.eq_zero_or_one a with ha | ha
          · simp [ha]
          · simp [ha, α, CharTwo.add_cancel_right]
        have hfb : f (b • v) = b * β + f 0 := by
          rcases ZMod.eq_zero_or_one b with hb | hb
          · simp [hb]
          · simp [hb, β, CharTwo.add_cancel_right]
        unfold quadPolarForm at hp
        rw [hfa, hfb] at hp
        have hp' : f (a • u + b • v) + a * α + b * β + f 0 = a * b := by
          calc f (a • u + b • v) + a * α + b * β + f 0
              = f (a • u + b • v) + a * α + b * β + f 0 + (f 0 + f 0) := by
                rw [CharTwo.add_self_eq_zero, add_zero]
            _ = f (a • u + b • v) + (a * α + f 0) + (b * β + f 0) + f 0 := by ring
            _ = a * b := hp
        apply CharTwo.add_eq_zero.mp
        calc f (a • u + b • v) + (a * b + a * α + b * β + f 0)
            = (f (a • u + b • v) + a * α + b * β + f 0) + a * b := by ring
          _ = 0 := by rw [hp', CharTwo.add_self_eq_zero]
      have hfx : f x = (a + β) * (b + α) + g z := by
        rw [hfx1, hfab]
        dsimp only [g, w]
        calc a * b + a * α + b * β + f 0 + f (eW z).val + f 0
            = a * b + a * α + b * β + (f 0 + f 0) + f (eW z).val := by ring
          _ = a * b + a * α + b * β + (α * β + α * β) + f (eW z).val := by
              rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
          _ = (a + β) * (b + α) + (f (eW z).val + α * β) := by ring
      rw [hfx, hgb z]
      let Y : Fin n → ZMod 2 := P y + b_new
      have hY0 : Y ⟨0, by omega⟩ = a + β := by simp [Y, P, mkP, b_new, a]
      have hY1 : Y ⟨1, by omega⟩ = b + α := by simp [Y, P, mkP, b_new, b]
      have hYtail : ∀ j : Fin (n - 2), Y ⟨j.val + 2, by omega⟩ = (L' z + b') j := fun j => by
        have h1 : ¬ (j.val + 2 = 1) := by omega
        simp [Y, P, mkP, b_new, h1, z]
      change (a + β) * (b + α) + dicksonNormalForm (n - 2) h' ε c (L' z + b') =
        dicksonNormalForm n (h' + 1) ε c Y
      unfold dicksonNormalForm
      rw [Finset.sum_range_succ']
      have h01 : 2 * 0 + 1 < n := by omega
      simp only [mul_zero, zero_add, h01, ↓reduceDIte, hY0, hY1]
      have hsum_shift :
          (∑ i ∈ range h', if hi : 2 * (i + 1) + 1 < n then
            Y ⟨2 * (i + 1), Nat.lt_trans (Nat.lt_succ_self (2 * (i + 1))) hi⟩ *
              Y ⟨2 * (i + 1) + 1, hi⟩
          else 0) =
          ∑ i ∈ range h', if hi : 2 * i + 1 < n - 2 then
            (L' z + b') ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
              (L' z + b') ⟨2 * i + 1, hi⟩
          else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : 2 * i + 1 < n - 2
        · have hi' : 2 * (i + 1) + 1 < n := by omega
          simp only [hi, hi', ↓reduceDIte]
          have hA : (⟨2 * (i + 1), Nat.lt_trans (Nat.lt_succ_self (2 * (i + 1))) hi'⟩ : Fin n) =
              ⟨(⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ : Fin (n - 2)).val + 2,
                by omega⟩ := Fin.ext (show 2 * (i + 1) = 2 * i + 2 by omega)
          have hB : (⟨2 * (i + 1) + 1, hi'⟩ : Fin n) =
              ⟨(⟨2 * i + 1, hi⟩ : Fin (n - 2)).val + 2, by omega⟩ :=
            Fin.ext (show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega)
          rw [hA, hB, hYtail, hYtail]
        · have hi' : ¬ (2 * (i + 1) + 1 < n) := by omega
          simp [hi, hi']
      have hlin_shift :
          (if ε then if hε : 2 * (h' + 1) < n then Y ⟨2 * (h' + 1), hε⟩ else 0 else 0) =
          (if ε then if hε : 2 * h' < n - 2 then (L' z + b') ⟨2 * h', hε⟩ else 0 else 0) := by
        cases ε
        · rfl
        · by_cases hε : 2 * h' < n - 2
          · have hε' : 2 * (h' + 1) < n := by omega
            simp only [↓reduceIte, hε, hε', ↓reduceDIte]
            have hA : (⟨2 * (h' + 1), hε'⟩ : Fin n) =
                ⟨(⟨2 * h', hε⟩ : Fin (n - 2)).val + 2, by omega⟩ :=
              Fin.ext (show 2 * (h' + 1) = 2 * h' + 2 by omega)
            rw [hA, hYtail]
          · have hε' : ¬ (2 * (h' + 1) < n) := by omega
            simp [hε, hε']
      rw [hsum_shift, hlin_shift]
      ring

/-- **Dickson's symplectic classification with complete uniqueness (`∃!`):** every Boolean function
`f` with `boolAlgDeg f ≤ 2` is affinely equivalent to `dicksonNormalForm n h ε c` for a unique
admissible triple `(h, ε, c)`. -/
theorem existsUnique_dicksonNormalForm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (hf : boolAlgDeg f ≤ 2) :
    ∃! t : ℕ × Bool × ZMod 2,
      let (h, ε, c) := t
      ValidDicksonTriple n h ε c ∧ IsAffineEquiv f (dicksonNormalForm n h ε c) := by
  obtain ⟨t, ht_valid, ht_eq⟩ := exists_dicksonNormalForm n f hf
  refine ⟨t, ⟨ht_valid, ht_eq⟩, ?_⟩
  rintro ⟨h₂, ε₂, c₂⟩ ⟨hv₂, heq₂⟩
  rcases t with ⟨h₁, ε₁, c₁⟩
  obtain ⟨hrank₁, hconst₁, hwt₁⟩ := dickson_invariants_and_weight hf ht_valid ht_eq
  obtain ⟨hrank₂, hconst₂, hwt₂⟩ := dickson_invariants_and_weight hf hv₂ heq₂
  have hh : h₂ = h₁ := by omega
  subst hh
  have hε : ε₂ = ε₁ := by
    cases h1 : ε₁ <;> cases h2 : ε₂
    · rfl
    · exfalso
      have hfalse := hconst₂.mpr (hconst₁.mp h1)
      rw [h2] at hfalse
      exact Bool.noConfusion hfalse
    · exfalso
      have hfalse := hconst₁.mpr (hconst₂.mp h2)
      rw [h1] at hfalse
      exact Bool.noConfusion hfalse
    · rfl
  subst hε
  have hc : c₂ = c₁ := by
    cases hε : ε₂
    · by_cases hn : 1 ≤ n
      · have hw₁ := hwt₁ hn
        have hw₂ := hwt₂ hn
        rw [hε] at hw₁ hw₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hw₁ hw₂
        have hpos : 0 < 2 ^ (n - 1 - h₂) := Nat.pow_pos (by omega)
        have hle : 2 ^ (n - 1 - h₂) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rcases ZMod.eq_zero_or_one c₁ with rfl | rfl <;>
          rcases ZMod.eq_zero_or_one c₂ with rfl | rfl
        · rfl
        · exfalso
          simp only [↓reduceIte, one_ne_zero] at hw₁ hw₂
          omega
        · exfalso
          simp only [↓reduceIte, one_ne_zero] at hw₁ hw₂
          omega
        · rfl
      · have hn0 : n = 0 := by omega
        subst hn0
        have hh0 : h₂ = 0 := by
          have := ht_valid.two_mul_le
          omega
        subst hh0
        obtain ⟨_, _, hfg₁⟩ := ht_eq
        obtain ⟨_, _, hfg₂⟩ := heq₂
        have h1 : f 0 = c₁ := by simpa [dicksonNormalForm, hε] using hfg₁ 0
        have h2 : f 0 = c₂ := by simpa [dicksonNormalForm, hε] using hfg₂ 0
        exact h2.symm.trans h1
    · exact (hv₂.const_zero_of_linear hε).trans (ht_valid.const_zero_of_linear hε).symm
  simp [hc]

/-! ### Exact flat-on-support Walsh spectrum of `RM(2, n)` -/

/-- **Exact flat-on-support Walsh spectrum of `RM(2, n)`:** for `boolAlgDeg f ≤ 2` and
`2 * h + finrank (polarRadical f hf) = n`, `boolWalshSum f α ≠ 0` holds precisely on the affine
`2 * h`-subspace `{α | ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α}` of cardinality
`2 ^ (2 * h)`, where `boolWalshSum f α ^ 2 = 2 ^ (2 * n - 2 * h)`. In particular, `f` is bent
iff `polarRadical f hf = ⊥`. -/
theorem quadratic_boolWalshSum_spectrum {n h : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hrank : 2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n) :
    (∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 ↔ ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α) ∧
    (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f α ≠ 0).card = 2 ^ (2 * h) ∧
    (∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 → boolWalshSum f α ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h)) ∧
    (IsBent f ↔ polarRadical f hf = ⊥) := by
  -- Step 1: Reduce `f` to an affinely equivalent canonical Dickson form `g`.
  obtain ⟨⟨h', ε, c⟩, hv, heq⟩ := exists_dicksonNormalForm n f hf
  dsimp only at hv heq
  obtain ⟨hrank', _, _⟩ := dickson_invariants_and_weight hf hv heq
  have hh_eq : h' = h := by omega
  subst h'
  have hh : 2 * h ≤ n := by omega
  let g := dicksonNormalForm n h ε c
  have hg : boolAlgDeg g ≤ 2 := boolAlgDeg_dicksonNormalForm_le n h ε c
  obtain ⟨L, b, hfg⟩ := heq
  -- Step 2: Characterize the Walsh support, cardinality, and magnitude of the normal form `g`.
  have hg_supp : ∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 ↔
        ∀ k : Fin (n - 2 * h),
          β ⟨2 * h + k.val, by omega⟩ = if ε = true ∧ k.val = 0 then 1 else 0 := fun β => by
    rw [boolWalshSum_dicksonNormalForm hv β]
    constructor
    · intro hne
      by_contra hnot
      rw [ite_eq_right hnot] at hne
      exact hne rfl
    · intro hall
      rw [ite_eq_left hall]
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by decide))) ?_
      · rcases ZMod.eq_zero_or_one c with rfl | rfl <;> decide
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          rcases ZMod.eq_zero_or_one (β ⟨2 * i.val, by omega⟩ * β ⟨2 * i.val + 1, by omega⟩)
            with h' | h' <;> rw [h'] <;> decide
  have hg_rad_val : ∀ v ∈ polarRadical g hg,
      g v + g 0 = if ε then if hε : 2 * h < n then v ⟨2 * h, hε⟩ else 0 else 0 := fun v hv' => by
    have hv0 := (mem_polarRadical_dicksonNormalForm hh v).mp hv'
    dsimp only [g, dicksonNormalForm]
    have hsumv : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩
      else 0) = 0 := Finset.sum_eq_zero fun i hi => by
        have hi_lt : i < h := mem_range.mp hi
        have hi1 : 2 * i + 1 < n := by omega
        simp only [hi1, ↓reduceDIte]
        rw [hv0 ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩
          (Nat.mul_lt_mul_of_pos_left hi_lt (by decide)), zero_mul]
    have hsum0 : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        (0 : Fin n → ZMod 2) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
          (0 : Fin n → ZMod 2) ⟨2 * i + 1, hi⟩
      else 0) = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
    have hlin0 : (if ε then if hε : 2 * h < n then (0 : Fin n → ZMod 2) ⟨2 * h, hε⟩
      else 0 else 0) = 0 := by split_ifs <;> rfl
    rw [hsumv, hsum0, hlin0, zero_add, zero_add, zero_add, CharTwo.add_cancel_right]
  have hg_nz : ∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 ↔ ∀ v ∈ polarRadical g hg, g v + g 0 = dotProduct v β := fun β => by
    rw [hg_supp β]
    constructor
    · intro hall v hv'
      have hv0 := (mem_polarRadical_dicksonNormalForm hh v).mp hv'
      have hdot : dotProduct v β =
          ∑ k : Fin (n - 2 * h), v ⟨2 * h + k.val, by omega⟩ * β ⟨2 * h + k.val, by omega⟩ := by
        unfold dotProduct
        rw [fin_sum_split hh]
        have hfirst : (∑ j : Fin (2 * h), v ⟨j.val, by omega⟩ * β ⟨j.val, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hv0 ⟨j.val, by omega⟩ j.isLt, zero_mul]
        rw [hfirst, zero_add]
      rw [hdot, hg_rad_val v hv']
      simp_rw [hall]
      exact dickson_linear_term_eq_sum hv hh v
    · intro hall k
      let v : Fin n → ZMod 2 := Pi.single ⟨2 * h + k.val, by omega⟩ 1
      have hv' : v ∈ polarRadical g hg := by
        rw [mem_polarRadical_dicksonNormalForm hh]
        intro j hj
        simp only [v, Pi.single_apply]
        rw [ite_eq_right]
        intro heq'
        have := congrArg Fin.val heq'
        dsimp at this
        omega
      have hgv := hall v hv'
      have hdotv : dotProduct v β = β ⟨2 * h + k.val, by omega⟩ := by
        simp [v, dotProduct, Pi.single_apply]
      have hgv_lhs : g v + g 0 = if ε = true ∧ k.val = 0 then 1 else 0 := by
        rw [hg_rad_val v hv']
        cases ε
        · simp
        · have h2h : 2 * h < n := hv.two_mul_lt
          simp only [↓reduceIte, h2h, ↓reduceDIte, true_and, v, Pi.single_apply]
          have hiff : (⟨2 * h, h2h⟩ : Fin n) = ⟨2 * h + k.val, by omega⟩ ↔ k.val = 0 := by
            simp only [Fin.ext_iff]
            omega
          exact if_congr hiff rfl rfl
      rw [hdotv, hgv_lhs] at hgv
      exact hgv.symm
  have hg_sq : ∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 → boolWalshSum g β ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h) := fun β hne => by
    have hall := (hg_supp β).mp hne
    rw [boolWalshSum_dicksonNormalForm hv β, ite_eq_left hall,
      mul_pow, mul_pow, zmod2Sign_sq, one_mul, ← Finset.prod_pow]
    have hprod1 : (∏ i : Fin h, zmod2Sign
        (β ⟨2 * i.val, by omega⟩ * β ⟨2 * i.val + 1, by omega⟩) ^ 2) = 1 :=
      Finset.prod_eq_one fun i _ => zmod2Sign_sq _
    rw [hprod1, mul_one, ← pow_mul]
    congr 1
    omega
  have hg_card :
      (univ.filter fun β : Fin n → ZMod 2 => boolWalshSum g β ≠ 0).card = 2 ^ (2 * h) := by
    have hbij : (univ.filter fun β : Fin n → ZMod 2 => boolWalshSum g β ≠ 0).card =
        (univ : Finset (Fin (2 * h) → ZMod 2)).card := by
      refine Finset.card_bij (fun β _ j => β ⟨j.val, by omega⟩) ?_ ?_ ?_
      · intro _ _
        exact mem_univ _
      · intro β₁ hβ₁ β₂ hβ₂ heq'
        have h1 := (hg_supp β₁).mp (mem_filter.mp hβ₁).2
        have h2 := (hg_supp β₂).mp (mem_filter.mp hβ₂).2
        ext j
        by_cases hj : j.val < 2 * h
        · exact congrFun heq' ⟨j.val, hj⟩
        · have hj' : (⟨2 * h + (j.val - 2 * h), by omega⟩ : Fin n) = j :=
            Fin.ext (show 2 * h + (j.val - 2 * h) = j.val by omega)
          rw [← hj', h1 ⟨j.val - 2 * h, by omega⟩, h2 ⟨j.val - 2 * h, by omega⟩]
      · intro a _
        let β : Fin n → ZMod 2 := fun j =>
          if hj : j.val < 2 * h then a ⟨j.val, hj⟩
          else if ε = true ∧ j.val = 2 * h then 1 else 0
        refine ⟨β, mem_filter.mpr ⟨mem_univ _, (hg_supp β).mpr fun k => ?_⟩,
          funext fun j => by simp [β, j.isLt]⟩
        have hnot : ¬ (2 * h + k.val < 2 * h) := by omega
        simp only [β, hnot, ↓reduceDIte]
        exact if_congr (and_congr_right fun _ => by omega) rfl rfl
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  -- Step 3: Transport the Walsh support, cardinality, magnitude, and bentness back to `f`.
  have hwf_eq : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α =
        zmod2Sign (dotProduct b ((dualLinearEquiv L).symm α)) *
          boolWalshSum g ((dualLinearEquiv L).symm α) := fun α => by
    simpa using boolWalshSum_affine L b hfg ((dualLinearEquiv L).symm α)
  have hf_nz : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 ↔ ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α := fun α => by
    let β := (dualLinearEquiv L).symm α
    have hα : dualLinearEquiv L β = α := (dualLinearEquiv L).apply_symm_apply α
    have hsign_ne : zmod2Sign (dotProduct b β) ≠ 0 := by
      rcases ZMod.eq_zero_or_one (dotProduct b β) with h' | h' <;> rw [h'] <;> decide
    rw [hwf_eq α, mul_ne_zero_iff, and_iff_right hsign_ne, hg_nz β]
    constructor
    · intro hall u hu
      have hLu : L u ∈ polarRadical g hg := (mem_polarRadical_of_affine hf hg L b hfg u).mp hu
      rw [radical_val_eq_of_affine hf hg L b hfg hu, hall (L u) hLu, ← hα]
      exact (dotProduct_dualLinearMap L.toLinearMap u β).symm
    · intro hall v hv'
      let u := L.symm v
      have hu : u ∈ polarRadical f hf := by
        rw [mem_polarRadical_of_affine hf hg L b hfg]
        simpa [u] using hv'
      have hval := radical_val_eq_of_affine hf hg L b hfg hu
      have hLu : L u = v := L.apply_symm_apply v
      rw [hLu] at hval
      rw [← hval, hall u hu, ← hα]
      change dotProduct u (dualLinearMap L.toLinearMap β) = dotProduct v β
      rw [dotProduct_dualLinearMap L.toLinearMap u β]
      exact congrArg (· ⬝ᵥ β) hLu
  have hf_card :
      (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f α ≠ 0).card = 2 ^ (2 * h) := by
    rw [← hg_card]
    refine Finset.card_bij (fun α _ => (dualLinearEquiv L).symm α) ?_ ?_ ?_
    · intro α hα
      rw [mem_filter] at hα ⊢
      refine ⟨mem_univ _, fun h0 => ?_⟩
      have hw := hwf_eq α
      rw [h0, mul_zero] at hw
      exact hα.2 hw
    · intro α₁ _ α₂ _ h
      exact (dualLinearEquiv L).symm.injective h
    · intro β hβ
      refine ⟨dualLinearEquiv L β, ?_, (dualLinearEquiv L).symm_apply_apply β⟩
      rw [mem_filter] at hβ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [boolWalshSum_affine L b hfg β]
      refine mul_ne_zero ?_ hβ.2
      rcases ZMod.eq_zero_or_one (dotProduct b β) with h' | h' <;> rw [h'] <;> decide
  have hf_sq : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 → boolWalshSum f α ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h) := fun α hne => by
    have hw := hwf_eq α
    have hβne : boolWalshSum g ((dualLinearEquiv L).symm α) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw
      exact hne hw
    rw [hw, mul_pow, zmod2Sign_sq, one_mul]
    exact hg_sq _ hβne
  refine ⟨hf_nz, hf_card, hf_sq, ?_⟩
  constructor
  · intro hbent
    have hall : ∀ α : Fin n → ZMod 2, boolWalshSum f α ≠ 0 := fun α h0 => by
      have hsq := hbent α
      rw [h0, zero_pow (by decide)] at hsq
      exact (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) hsq.symm
    have hfilt : (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f α ≠ 0) = univ := by
      ext α
      simp [hall α]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hf_card
    have h2hn : 2 * h = n := Nat.pow_right_injective (by omega : 1 < 2) hf_card.symm
    have hfr0 : Module.finrank (ZMod 2) (polarRadical f hf) = 0 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Submodule.finrank_eq_zero.mp hfr0
  · intro hbot
    have hfr0 : Module.finrank (ZMod 2) (polarRadical f hf) = 0 := by
      rw [hbot]
      exact finrank_bot _ _
    have h2hn : 2 * h = n := by omega
    intro α
    have hne : boolWalshSum f α ≠ 0 := by
      rw [hf_nz α]
      intro u hu
      rw [hbot, Submodule.mem_bot] at hu
      subst hu
      simp [CharTwo.add_self_eq_zero]
    have hsq := hf_sq α hne
    have hexp : 2 * n - 2 * h = n := by omega
    rw [hexp] at hsq
    exact hsq

end

end Cslib.BooleanAnalysis.DicksonBent
