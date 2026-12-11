/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.AlternatingForms
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Symplectic Frame Double Counting and Sloane–Berlekamp Divisibility

This module establishes the symplectic frame double-counting identity for alternating bilinear
forms of rank `2 * h` on `𝔽₂ⁿ` and deduces the exact integer divisibility underlying the
Sloane–Berlekamp `RM(2, n)` weight enumerator.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.sloaneBerlekamp_den_dvd_num`: for `2 * h ≤ n`,
  `(∏ j ∈ range h, (4 ^ (j + 1) - 1)) ∣ (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1))`.

## Implementation notes

* `IsSympFrameOf` is defined using the involution `swapBit` pairing `2 * i ↔ 2 * i + 1`, so both
  frame-extension recursion (`card_sympFrames_of_alt`) and the standard symplectic pullback
  (`card_altBilin_of_frame`) share one uniform pairing relation.
* `card_altBilin_of_frame` chooses a linear complement `W₀` of `span(v)` and bijects admissible
  forms with `(n - 2 * h) × (2 * h)` matrices over `𝔽₂` via the induced projection `πL` onto
  `span(v)` along `altRad hB`.
* Double counting pairs `(B, v)` where `v` is a symplectic `2 * h`-frame for `B` yields
  `sloaneBerlekamp_double_count_factor`, and oddness of `∏ j ∈ range h, (4 ^ (j + 1) - 1)` strips
  the power-of-`2` factor to give exact integer divisibility.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Bit-pair involution and symplectic frame definition -/

private def swapBit (k : ℕ) : ℕ :=
  if k % 2 = 0 then k + 1 else k - 1

private theorem swapBit_lt {h k : ℕ} (hk : k < 2 * h) : swapBit k < 2 * h := by
  unfold swapBit
  split_ifs <;> omega

private theorem swapBit_swapBit (k : ℕ) : swapBit (swapBit k) = k := by
  unfold swapBit
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    simp [h, h1]
  · have h1 : (k - 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

private theorem swapBit_injective : Function.Injective swapBit :=
  Function.Involutive.injective swapBit_swapBit

private def altRad {n : ℕ} {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2}
    (hB : IsAltSymBilin B) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | ∀ v, B u v = 0}
  zero_mem' v := isAltSymBilin_zero_left hB v
  add_mem' {u₁ u₂} hu₁ hu₂ v := by rw [isAltSymBilin_add_left hB, hu₁ v, hu₂ v, add_zero]
  smul_mem' c {u} hu v := by rw [isAltSymBilin_smul_left hB, hu v, mul_zero]

private def IsSympFrameOf {n h : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (v : Fin (2 * h) → (Fin n → ZMod 2)) : Prop :=
  ∀ i j : Fin (2 * h), B (v i) (v j) = if j.val = swapBit i.val then 1 else 0

private instance instDecidableIsSympFrameOf {n h : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (v : Fin (2 * h) → (Fin n → ZMod 2)) : Decidable (IsSympFrameOf B v) :=
  inferInstanceAs (Decidable (∀ i j : Fin (2 * h),
    B (v i) (v j) = if j.val = swapBit i.val then 1 else 0))

/-! ### Counting symplectic frames of a fixed alternating form -/

private theorem card_sympFrames_of_alt {n h : ℕ} (hh : 2 * h ≤ n) :
    ∀ (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2), IsAltSymBilin B →
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) →
      (univ.filter fun v : Fin (2 * h) → (Fin n → ZMod 2) => IsSympFrameOf B v).card =
        ∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction h generalizing n with
  | zero =>
    intro B _ _
    rw [Finset.filter_true_of_mem fun _ _ i => i.elim0, Finset.card_univ, Fintype.card_pi]
    simp
  | succ h ih =>
    classical
    intro B hB hrad
    -- Step 1: Count choices for the first non-radical vector `e₀` and its dual partner `d₀`.
    have hchoice_e0 : (univ.filter fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0).card =
        2 ^ n - 2 ^ (n - 2 * (h + 1)) := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n → ZMod 2))) (fun u => ∀ w, B u w = 0)
      have hcompl : (univ.filter fun u : Fin n → ZMod 2 => ¬ ∀ w, B u w = 0) =
          univ.filter fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0 := by
        ext u
        simp
      rw [hcompl, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, hrad] at hsum
      omega
    have hfiber_e0 : ∀ e₀ : Fin n → ZMod 2, (∃ w, B e₀ w ≠ 0) →
        (univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1).card = 2 ^ (n - 1) := by
      rintro e₀ ⟨w₀, hw₀⟩
      have hw₀1 : B e₀ w₀ = 1 := ZMod.eq_one_of_ne_zero hw₀
      let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun w => B e₀ w
          map_add' := fun w₁ w₂ => hB.add_right e₀ w₁ w₂
          map_smul' := fun c w => isAltSymBilin_smul_right hB c e₀ w }
      have hsurj : Function.Surjective ℓ := fun y => by
        rcases ZMod.eq_zero_or_one y with rfl | rfl
        · exact ⟨0, map_zero ℓ⟩
        · exact ⟨w₀, hw₀1⟩
      have hker : Module.finrank (ZMod 2) (LinearMap.ker ℓ) = n - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
        omega
      have hbij : (univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1).card =
          (univ.filter fun u : Fin n → ZMod 2 => u ∈ LinearMap.ker ℓ).card := by
        refine Finset.card_bij (fun d₀ _ => d₀ + w₀) ?_ ?_ ?_
        · intro d₀ hd₀
          rw [mem_filter] at hd₀ ⊢
          refine ⟨mem_univ _, ?_⟩
          change B e₀ (d₀ + w₀) = 0
          rw [hB.add_right, hd₀.2, hw₀1, CharTwo.add_self_eq_zero]
        · intro d₁ _ d₂ _ h'
          exact add_right_cancel h'
        · intro u hu
          refine ⟨u + w₀, ?_, funext fun i => CharTwo.add_cancel_right (u i) (w₀ i)⟩
          rw [mem_filter] at hu ⊢
          refine ⟨mem_univ _, ?_⟩
          have hu0 : B e₀ u = 0 := hu.2
          rw [hB.add_right, hu0, hw₀1, zero_add]
      rw [hbij, card_submodule_eq_pow_finrank, hker]
    -- Step 2: For a fixed hyperbolic pair `(e₀, d₀)`, count orthogonal tail `2 * h`-frames by IH.
    have htail_count : ∀ (e₀ d₀ : Fin n → ZMod 2), B e₀ d₀ = 1 →
        (univ.filter fun v' : Fin (2 * h) → (Fin n → ZMod 2) =>
          IsSympFrameOf B v' ∧ (∀ k, B e₀ (v' k) = 0 ∧ B d₀ (v' k) = 0)).card =
        ∏ j ∈ range h,
          (2 ^ ((n - 2) - 2 * j) - 2 ^ ((n - 2) - 2 * h)) * 2 ^ ((n - 2) - 2 * j - 1) := by
      intro e₀ d₀ hed
      let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun w => (B w d₀, B w e₀)
          map_add' := fun _ _ => by ext <;> simp [isAltSymBilin_add_left hB]
          map_smul' := fun _ _ => by ext <;> simp [isAltSymBilin_smul_left hB] }
      have hφe : φ e₀ = (1, 0) := by simp [φ, hed, hB.self_zero]
      have hφd : φ d₀ = (0, 1) := by simp [φ, hB.self_zero, hB.symm d₀ e₀, hed]
      have hsurj : Function.Surjective φ := by
        rintro ⟨a, b⟩
        refine ⟨a • e₀ + b • d₀, ?_⟩
        rw [map_add, map_smul, map_smul, hφe, hφd]
        ext <;> simp
      have hWdim : Module.finrank (ZMod 2) (LinearMap.ker φ) = n - 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
        omega
      let eW : (Fin (n - 2) → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker φ :=
        LinearEquiv.ofFinrankEq _ _ (by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hWdim])
      let BW : (Fin (n - 2) → ZMod 2) → (Fin (n - 2) → ZMod 2) → ZMod 2 :=
        fun x y => B (eW x).val (eW y).val
      have hBW : IsAltSymBilin BW :=
        ⟨fun _ _ _ => by simp [BW, hB.add_right],
         fun _ _ => hB.symm _ _,
         fun _ => hB.self_zero _⟩
      have hBW_rad : (univ.filter fun x : Fin (n - 2) → ZMod 2 => ∀ y, BW x y = 0).card =
          2 ^ ((n - 2) - 2 * h) := by
        have hexp : (n - 2) - 2 * h = n - 2 * (h + 1) := by omega
        rw [hexp, ← hrad]
        refine Finset.card_bij (fun x _ => (eW x).val) ?_ ?_ ?_
        · intro x hx
          have hx' := (mem_filter.mp hx).2
          rw [mem_filter]
          refine ⟨mem_univ _, fun w => ?_⟩
          let w' : Fin n → ZMod 2 := w + B w d₀ • e₀ + B w e₀ • d₀
          have hw' : w' ∈ LinearMap.ker φ := by
            rw [LinearMap.mem_ker]
            ext
            · simp [φ, w', isAltSymBilin_add_left hB, isAltSymBilin_smul_left hB,
                hed, hB.self_zero, CharTwo.add_self_eq_zero]
            · simp [φ, w', isAltSymBilin_add_left hB, isAltSymBilin_smul_left hB,
                hB.self_zero, hB.symm d₀ e₀, hed, CharTwo.add_self_eq_zero]
          have hx_e0 : B (eW x).val e₀ = 0 :=
            congrArg Prod.snd (LinearMap.mem_ker.mp (eW x).property)
          have hx_d0 : B (eW x).val d₀ = 0 :=
            congrArg Prod.fst (LinearMap.mem_ker.mp (eW x).property)
          have hxw' : B (eW x).val w' = 0 := by
            have := hx' (eW.symm ⟨w', hw'⟩)
            dsimp only [BW] at this
            rwa [eW.apply_symm_apply] at this
          dsimp only [w'] at hxw'
          rw [hB.add_right, hB.add_right, isAltSymBilin_smul_right hB,
            isAltSymBilin_smul_right hB, hx_e0, hx_d0, mul_zero, mul_zero,
            add_zero, add_zero] at hxw'
          exact hxw'
        · intro x₁ _ x₂ _ h'
          exact eW.injective (Subtype.ext h')
        · intro u hu
          have hu0 := (mem_filter.mp hu).2
          have huW : u ∈ LinearMap.ker φ := by
            rw [LinearMap.mem_ker]
            ext <;> simp [φ, hu0]
          exact ⟨eW.symm ⟨u, huW⟩, mem_filter.mpr ⟨mem_univ _, fun y => by simp [BW, hu0]⟩, by simp⟩
      have hIH := ih (by omega : 2 * h ≤ n - 2) BW hBW hBW_rad
      rw [← hIH]
      symm
      refine Finset.card_bij (fun (u : Fin (2 * h) → Fin (n - 2) → ZMod 2) _ k => (eW (u k)).val)
        ?_ ?_ ?_
      · intro u hu
        have hu' := (mem_filter.mp hu).2
        rw [mem_filter]
        refine ⟨mem_univ _, fun i j => hu' i j, fun k => ?_⟩
        have hker := LinearMap.mem_ker.mp (eW (u k)).property
        exact ⟨(hB.symm _ _).trans (congrArg Prod.snd hker),
          (hB.symm _ _).trans (congrArg Prod.fst hker)⟩
      · intro u₁ _ u₂ _ h'
        ext k i
        have hk : (eW (u₁ k)).val = (eW (u₂ k)).val := congrFun h' k
        exact congrFun (eW.injective (Subtype.ext hk)) i
      · intro v' hv'
        rcases (mem_filter.mp hv').2 with ⟨hfr, horth⟩
        have hmem : ∀ k, v' k ∈ LinearMap.ker φ := fun k => by
          rw [LinearMap.mem_ker]
          ext
          · simp [φ, hB.symm (v' k) d₀, (horth k).2]
          · simp [φ, hB.symm (v' k) e₀, (horth k).1]
        exact ⟨fun k => eW.symm ⟨v' k, hmem k⟩,
          mem_filter.mpr ⟨mem_univ _, fun i j => by simp [BW, hfr i j]⟩,
          funext fun _ => by simp⟩
    -- Step 3: Biject `2 * (h + 1)`-frames with triples `((e₀, d₀), v')` and multiply counts.
    let S_all := univ.filter fun v : Fin (2 * (h + 1)) → (Fin n → ZMod 2) => IsSympFrameOf B v
    let S_pair := (univ.filter fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0).sigma
      fun e₀ => univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1
    have hS_pair_card : S_pair.card = (2 ^ n - 2 ^ (n - 2 * (h + 1))) * 2 ^ (n - 1) := by
      rw [Finset.card_sigma]
      have hconst : ∑ e₀ ∈ univ.filter (fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0),
          (univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1).card =
          ∑ _e₀ ∈ univ.filter (fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0), 2 ^ (n - 1) :=
        sum_congr rfl fun e₀ he₀ => hfiber_e0 e₀ (mem_filter.mp he₀).2
      rw [hconst, Finset.sum_const, smul_eq_mul, hchoice_e0]
    let S_triple := S_pair.sigma fun p =>
      univ.filter fun v' : Fin (2 * h) → (Fin n → ZMod 2) =>
        IsSympFrameOf B v' ∧ (∀ k, B p.fst (v' k) = 0 ∧ B p.snd (v' k) = 0)
    have hswap_add2 : ∀ k : ℕ, swapBit (k + 2) = swapBit k + 2 := fun k => by
      unfold swapBit
      simp only [Nat.add_mod_right]
      split_ifs <;> omega
    have hswap_ge2 : ∀ k : ℕ, 2 ≤ k → 2 ≤ swapBit k := fun k hk => by
      have hk2 : k = (k - 2) + 2 := by omega
      rw [hk2, hswap_add2]
      exact Nat.le_add_left 2 _
    have hbij_triple : S_all.card = S_triple.card := by
      refine Finset.card_bij
        (fun v _ => ⟨⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩,
          fun k : Fin (2 * h) => v ⟨k.val + 2, by omega⟩⟩) ?_ ?_ ?_
      · intro v hv
        have hfr := (mem_filter.mp hv).2
        have h01 : B (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = 1 := by
          simpa [swapBit] using hfr ⟨0, by omega⟩ ⟨1, by omega⟩
        rw [Finset.mem_sigma, Finset.mem_sigma, mem_filter, mem_filter, mem_filter]
        refine ⟨⟨⟨mem_univ _, ⟨v ⟨1, by omega⟩, h01.symm ▸ one_ne_zero⟩⟩,
          ⟨mem_univ _, h01⟩⟩, ⟨mem_univ _, ?_, ?_⟩⟩
        · intro i j
          have hij := hfr ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
          rw [hij]
          refine if_congr ?_ rfl rfl
          dsimp only
          rw [hswap_add2]
          exact Nat.add_right_cancel_iff
        · intro k
          have h0k := hfr ⟨0, by omega⟩ ⟨k.val + 2, by omega⟩
          have h1k := hfr ⟨1, by omega⟩ ⟨k.val + 2, by omega⟩
          have hne1 : k.val + 2 ≠ swapBit 0 := by simp [swapBit]
          have hne0 : k.val + 2 ≠ swapBit 1 := by simp [swapBit]
          exact ⟨by simpa [hne1] using h0k, by simpa [hne0] using h1k⟩
      · intro v₁ _ v₂ _ h'
        have hp : (⟨v₁ ⟨0, by omega⟩, v₁ ⟨1, by omega⟩⟩ :
            Sigma fun _ : Fin n → ZMod 2 => Fin n → ZMod 2) =
            ⟨v₂ ⟨0, by omega⟩, v₂ ⟨1, by omega⟩⟩ := congrArg Sigma.fst h'
        have h0 : v₁ ⟨0, by omega⟩ = v₂ ⟨0, by omega⟩ := congrArg Sigma.fst hp
        have h1 : v₁ ⟨1, by omega⟩ = v₂ ⟨1, by omega⟩ := congrArg Sigma.snd hp
        have htail : (fun k : Fin (2 * h) => v₁ ⟨k.val + 2, by omega⟩) =
            (fun k : Fin (2 * h) => v₂ ⟨k.val + 2, by omega⟩) :=
          eq_of_heq (Sigma.ext_iff.mp h').2
        exact fin_fun_ext_shift (by omega : 2 ≤ 2 * (h + 1))
          (fun i hi => by
            by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi_eq, h0]
            · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (show i.val = 1 by omega)
              rw [hi1, h1])
          htail
      · rintro ⟨⟨e₀, d₀⟩, v'⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_sigma, mem_filter, mem_filter, mem_filter] at hmem
        rcases hmem with ⟨⟨_, ⟨_, hed⟩⟩, ⟨_, hfr', horth⟩⟩
        let v : Fin (2 * (h + 1)) → (Fin n → ZMod 2) := fun i =>
          if hi0 : i.val = 0 then e₀
          else if hi1 : i.val = 1 then d₀
          else v' ⟨i.val - 2, by omega⟩
        have hv0 : ∀ i : Fin (2 * (h + 1)), i.val = 0 → v i = e₀ := fun i hi => by
          dsimp only [v]
          simp only [hi, ↓reduceDIte]
        have hv1 : ∀ i : Fin (2 * (h + 1)), i.val = 1 → v i = d₀ := fun i hi => by
          dsimp only [v]
          rw [dite_eq_right (by omega : ¬ i.val = 0), dite_eq_left hi]
        have hvt : ∀ (i : Fin (2 * (h + 1))) (h0 : i.val ≠ 0) (h1 : i.val ≠ 1),
            v i = v' ⟨i.val - 2, by omega⟩ := fun i h0 h1 => by
          dsimp only [v]
          simp only [h0, h1, ↓reduceDIte]
        refine ⟨v, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, fun i j => ?_⟩
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · rw [hv0 i hi0, hv0 j hj0, hB.self_zero, ite_eq_right]
            simp [hi0, hj0, swapBit]
          · by_cases hj1 : j.val = 1
            · rw [hv0 i hi0, hv1 j hj1, hed, ite_eq_left]
              simp [hi0, hj1, swapBit]
            · rw [hv0 i hi0, hvt j hj0 hj1, (horth _).1, ite_eq_right]
              simp [hi0, swapBit, hj1]
          · by_cases hi1 : i.val = 1
            · rw [hv1 i hi1, hv0 j hj0, hB.symm d₀ e₀, hed, ite_eq_left]
              simp [hi1, hj0, swapBit]
            · rw [hvt i hi0 hi1, hv0 j hj0, hB.symm _ e₀, (horth _).1, ite_eq_right]
              rw [hj0]
              exact (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hswap_ge2 i.val (by omega))).ne
          · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
            · rw [hv1 i hi1, hv1 j hj1, hB.self_zero, ite_eq_right]
              simp [hi1, hj1, swapBit]
            · rw [hv1 i hi1, hvt j hj0 hj1, (horth _).2, ite_eq_right]
              simp [hi1, swapBit, hj0]
            · rw [hvt i hi0 hi1, hv1 j hj1, hB.symm _ d₀, (horth _).2, ite_eq_right]
              rw [hj1]
              exact (Nat.lt_of_lt_of_le (by decide : 1 < 2) (hswap_ge2 i.val (by omega))).ne
            · rw [hvt i hi0 hi1, hvt j hj0 hj1, hfr' ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩]
              refine if_congr ?_ rfl rfl
              have hi2 : i.val = (i.val - 2) + 2 := by omega
              have hj2 : j.val = (j.val - 2) + 2 := by omega
              conv_rhs => rw [hi2, hj2, hswap_add2]
              exact Nat.add_right_cancel_iff.symm
        · apply Sigma.ext
          · apply Sigma.ext
            · exact hv0 ⟨0, by omega⟩ rfl
            · exact heq_of_eq (hv1 ⟨1, by omega⟩ rfl)
          · refine heq_of_eq ?_
            ext k j
            change v ⟨k.val + 2, by omega⟩ j = v' k j
            rw [hvt ⟨k.val + 2, by omega⟩ (Nat.succ_ne_zero _)
              (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero _))]
            exact congrFun (congrArg v' (Fin.ext (show k.val + 2 - 2 = k.val by omega))) j
    change S_all.card = _
    rw [hbij_triple, Finset.card_sigma]
    have hconst : ∑ p ∈ S_pair,
        (univ.filter fun v' : Fin (2 * h) → (Fin n → ZMod 2) =>
          IsSympFrameOf B v' ∧ (∀ k, B p.fst (v' k) = 0 ∧ B p.snd (v' k) = 0)).card =
        ∑ _p ∈ S_pair, ∏ j ∈ range h,
          (2 ^ ((n - 2) - 2 * j) - 2 ^ ((n - 2) - 2 * h)) * 2 ^ ((n - 2) - 2 * j - 1) :=
      sum_congr rfl fun p hp => htail_count p.fst p.snd (mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    rw [hconst, Finset.sum_const, smul_eq_mul, hS_pair_card, Finset.prod_range_succ']
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : (n - 2) - 2 * j = n - 2 * (j + 1) := by omega
    have h2 : (n - 2) - 2 * h = n - 2 * (h + 1) := by omega
    rw [h1, h2]

/-! ### Counting linearly independent tuples and alternating forms over a fixed frame -/

private theorem card_linearIndependent_tuples (n m : ℕ) (hm : m ≤ n)
    [DecidablePred fun v : Fin m → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) v] :
    (univ.filter fun v : Fin m → (Fin n → ZMod 2) =>
      LinearIndependent (ZMod 2) v).card =
      ∏ i ∈ range m, (2 ^ n - 2 ^ i) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hconv : ∀ (k : ℕ) (hk : k ≤ n),
      (univ.filter fun v : Fin k → (Fin n → ZMod 2) =>
        LinearIndependent (ZMod 2) v).card =
        ∏ i ∈ range k, (2 ^ n - 2 ^ i) := fun k => by
    induction k with
    | zero =>
      intro _
      have huniq : (univ.filter fun v : Fin 0 → (Fin n → ZMod 2) =>
          LinearIndependent (ZMod 2) v) = univ := by
        ext v
        simp only [mem_filter, mem_univ, true_and, iff_true]
        exact linearIndependent_empty_type
      rw [huniq, Finset.card_univ, Fintype.card_pi]
      simp
    | succ k ih =>
      intro hk
      let S_prev := univ.filter fun u : Fin k → (Fin n → ZMod 2) =>
        LinearIndependent (ZMod 2) u
      let S_ext := S_prev.sigma fun u =>
        univ.filter fun w : Fin n → ZMod 2 => w ∉ Submodule.span (ZMod 2) (Set.range u)
      -- Biject `(k + 1)`-tuples with `(k`-tuple, vector outside its span`)`.
      have hbij : (univ.filter fun v : Fin (k + 1) → (Fin n → ZMod 2) =>
          LinearIndependent (ZMod 2) v).card = S_ext.card := by
        refine Finset.card_bij
          (fun v _ => ⟨fun i : Fin k => v i.castSucc, v (Fin.last k)⟩) ?_ ?_ ?_
        · intro v hv
          have hli := (mem_filter.mp hv).2
          rw [Finset.mem_sigma, mem_filter, mem_filter]
          refine ⟨⟨mem_univ _, hli.comp Fin.castSucc (Fin.castSucc_injective k)⟩, ⟨mem_univ _, ?_⟩⟩
          intro hmem
          have hnot := hli.notMem_span_image (s := Set.range Fin.castSucc)
            (fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi)
          have himg : v '' Set.range Fin.castSucc = Set.range (fun i : Fin k => v i.castSucc) :=
            (Set.range_comp v Fin.castSucc).symm
          rw [himg] at hnot
          exact hnot hmem
        · intro v₁ _ v₂ _ h'
          have hinit : (fun i : Fin k => v₁ i.castSucc) = (fun i : Fin k => v₂ i.castSucc) :=
            congrArg Sigma.fst h'
          have hlast : v₁ (Fin.last k) = v₂ (Fin.last k) := eq_of_heq (Sigma.ext_iff.mp h').2
          ext i j
          refine Fin.lastCases ?_ ?_ i
          · exact congrFun hlast j
          · intro r
            exact congrFun (congrFun hinit r) j
        · rintro ⟨u, w⟩ hmem
          rw [Finset.mem_sigma, mem_filter, mem_filter] at hmem
          rcases hmem with ⟨⟨_, hli_u⟩, ⟨_, hw⟩⟩
          let v : Fin (k + 1) → (Fin n → ZMod 2) := Fin.snoc u w
          refine ⟨v, ?_, ?_⟩
          · rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            rw [Fintype.linearIndependent_iff]
            intro g hg
            rw [Fin.sum_univ_castSucc] at hg
            have hgw : g (Fin.last k) = 0 := by
              by_contra hne
              have h1 : g (Fin.last k) = 1 := ZMod.eq_one_of_ne_zero hne
              rw [h1, one_smul] at hg
              have hw_eq : w = ∑ i : Fin k, g i.castSucc • u i := by
                ext j
                have hj := congrFun hg j
                simp only [Pi.add_apply, Pi.zero_apply, v, Fin.snoc_castSucc, Fin.snoc_last] at hj
                exact (CharTwo.add_eq_zero.mp hj).symm
              apply hw
              dsimp only
              rw [hw_eq]
              exact Submodule.sum_mem (Submodule.span (ZMod 2) (Set.range u)) fun (i : Fin k) _ =>
                Submodule.smul_mem _ (g i.castSucc)
                  (Submodule.subset_span (Set.mem_range_self i))
            have hsum0 : ∑ i : Fin k, g i.castSucc • u i = 0 := by
              simpa [v, hgw] using hg
            have hinit := (Fintype.linearIndependent_iff.mp hli_u) (fun i => g i.castSucc) hsum0
            intro i
            refine Fin.lastCases hgw hinit i
          · apply Sigma.ext
            · ext i j
              simp [v]
            · exact heq_of_eq (by simp [v])
      rw [hbij, Finset.card_sigma]
      have hconst : ∑ u ∈ S_prev,
          (univ.filter fun w : Fin n → ZMod 2 =>
            w ∉ Submodule.span (ZMod 2) (Set.range u)).card =
          ∑ _u ∈ S_prev, (2 ^ n - 2 ^ k) := by
        refine sum_congr rfl fun u hu => ?_
        have hli := (mem_filter.mp hu).2
        have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range u)) = k := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        have hcard_span := card_submodule_eq_pow_finrank (Submodule.span (ZMod 2) (Set.range u))
        rw [hdim] at hcard_span
        have hdisj : Disjoint
            (univ.filter fun w : Fin n → ZMod 2 => w ∈ Submodule.span (ZMod 2) (Set.range u))
            (univ.filter fun w : Fin n → ZMod 2 => w ∉ Submodule.span (ZMod 2) (Set.range u)) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hunion :
            (univ.filter fun w : Fin n → ZMod 2 => w ∈ Submodule.span (ZMod 2) (Set.range u)) ∪
            (univ.filter fun w : Fin n → ZMod 2 => w ∉ Submodule.span (ZMod 2) (Set.range u)) =
            univ := by
          ext w
          simp [em]
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, hcard_span] at hsum
        omega
      rw [hconst, Finset.sum_const, smul_eq_mul, ih (by omega), Finset.prod_range_succ]
  convert hconv m hm

private theorem linearIndependent_of_isSympFrameOf {n h : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {v : Fin (2 * h) → (Fin n → ZMod 2)} (hfr : IsSympFrameOf B v) :
    LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h0 : B (∑ i : Fin (2 * h), g i • v i) (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) = 0 := by
    rw [hg, isAltSymBilin_zero_left hB]
  rw [isAltSymBilin_sum_left hB, Finset.sum_eq_single k] at h0
  · rw [isAltSymBilin_smul_left hB, hfr k ⟨swapBit k.val, swapBit_lt k.isLt⟩] at h0
    simpa using h0
  · intro i _ hik
    rw [isAltSymBilin_smul_left hB, hfr i ⟨swapBit k.val, swapBit_lt k.isLt⟩]
    have hne : swapBit k.val ≠ swapBit i.val := fun heq => by
      apply hik
      have := congrArg swapBit heq
      rw [swapBit_swapBit, swapBit_swapBit] at this
      exact (Fin.ext this).symm
    simp [hne]
  · intro hnot
    exact absurd (mem_univ k) hnot

private def stdSymp {h : ℕ} (a b : Fin (2 * h) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin (2 * h), a i * b ⟨swapBit i.val, swapBit_lt i.isLt⟩

private theorem stdSymp_isAltSymBilin (h : ℕ) : IsAltSymBilin (@stdSymp h) := by
  refine ⟨fun a b₁ b₂ => ?_, fun a b => ?_, fun a => ?_⟩
  · unfold stdSymp
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · unfold stdSymp
    refine Finset.sum_nbij (fun i : Fin (2 * h) => ⟨swapBit i.val, swapBit_lt i.isLt⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h' => Fin.ext (swapBit_injective (congrArg Fin.val h')))
      (fun j _ => ⟨⟨swapBit j.val, swapBit_lt j.isLt⟩, Finset.mem_coe.mpr (mem_univ _),
        Fin.ext (swapBit_swapBit j.val)⟩)
      fun i _ => ?_
    have heq : (⟨swapBit (swapBit i.val), swapBit_lt (swapBit_lt i.isLt)⟩ : Fin (2 * h)) = i :=
      Fin.ext (swapBit_swapBit i.val)
    rw [heq, mul_comm]
  · unfold stdSymp
    rw [fin_sum_two_mul h (fun i => a i * a ⟨swapBit i.val, swapBit_lt i.isLt⟩)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs0 : (⟨swapBit (2 * i.val), swapBit_lt (by omega)⟩ : Fin (2 * h)) =
        ⟨2 * i.val + 1, by omega⟩ :=
      Fin.ext (by
        unfold swapBit
        dsimp
        rw [ite_eq_left (by omega : (2 * i.val) % 2 = 0)])
    have hs1 : (⟨swapBit (2 * i.val + 1), swapBit_lt (by omega)⟩ : Fin (2 * h)) =
        ⟨2 * i.val, by omega⟩ :=
      Fin.ext (by
        unfold swapBit
        dsimp
        rw [ite_eq_right (by omega : ¬ (2 * i.val + 1) % 2 = 0)])
    rw [hs0, hs1, mul_comm (a ⟨2 * i.val + 1, by omega⟩), CharTwo.add_self_eq_zero]

private theorem card_altBilin_of_frame {n h : ℕ} (hh : 2 * h ≤ n)
    (v : Fin (2 * h) → (Fin n → ZMod 2)) (hli : LinearIndependent (ZMod 2) v) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) ∧
      IsSympFrameOf B v).card = 2 ^ (2 * h * (n - 2 * h)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Decompose `𝔽₂ⁿ ≃ span(v) ⊕ W₀` via a linear complement `W₀`.
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  obtain ⟨W₀, hcompl⟩ := Submodule.exists_isCompl U
  have hUdim : Module.finrank (ZMod 2) U = 2 * h := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hWdim : Module.finrank (ZMod 2) W₀ = n - 2 * h := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hUdim] at hsum
    omega
  let eW : (Fin (n - 2 * h) → ZMod 2) ≃ₗ[ZMod 2] W₀ :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hWdim])
  let M : ((Fin (2 * h) → ZMod 2) × (Fin (n - 2 * h) → ZMod 2)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun p => (∑ i : Fin (2 * h), p.fst i • v i) + (eW p.snd).val
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          map_add, Submodule.coe_add]
        abel
      map_smul' := fun c p => by
        simp [smul_add, Finset.smul_sum, smul_smul] }
  have hMinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, r⟩ h0
    have hsumU : (∑ i : Fin (2 * h), a i • v i) ∈ U :=
      Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (Submodule.subset_span ⟨i, rfl⟩)
    have hEq : (∑ i : Fin (2 * h), a i • v i) = (eW r).val := by
      ext j
      have hj := congrFun h0 j
      simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply] at hj
      exact CharTwo.add_eq_zero.mp hj
    have hmem : (eW r).val ∈ U ⊓ W₀ := ⟨hEq ▸ hsumU, (eW r).property⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hr : r = 0 := eW.injective ((Subtype.ext hmem).trans (map_zero eW).symm)
    rw [hmem] at hEq
    have ha : a = 0 := funext ((Fintype.linearIndependent_iff.mp hli) a hEq)
    exact Prod.ext ha hr
  have hMbij : Function.Bijective M := by
    have hsum : 2 * h + (n - 2 * h) = n := by omega
    have hcard : Fintype.card ((Fin (2 * h) → ZMod 2) × (Fin (n - 2 * h) → ZMod 2)) =
        Fintype.card (Fin n → ZMod 2) := by
      simp [Fintype.card_prod, Fintype.card_pi, ← pow_add, hsum]
    exact (Fintype.bijective_iff_injective_and_card M).mpr ⟨hMinj, hcard⟩
  let Meq : ((Fin (2 * h) → ZMod 2) × (Fin (n - 2 * h) → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofBijective M hMbij
  have hMeq_v : ∀ k : Fin (2 * h), Meq (Pi.single k 1, 0) = v k := fun k => by
    change (∑ i : Fin (2 * h), (Pi.single (M := fun _ => ZMod 2) k 1 i) • v i) + (eW 0).val = v k
    rw [map_zero, Submodule.coe_zero, add_zero, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · intro hnot
      exact absurd (mem_univ k) hnot
  have hMeq_w : ∀ r : Fin (n - 2 * h) → ZMod 2, Meq (0, r) = (eW r).val := fun r => by
    change (∑ i : Fin (2 * h), (0 : ZMod 2) • v i) + (eW r).val = (eW r).val
    simp
  -- Step 2: Biject admissible alternating forms with `(n - 2 * h) × (2 * h)` matrices `T`.
  have hbij : (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) ∧
      IsSympFrameOf B v).card =
      (univ : Finset (Fin (n - 2 * h) → Fin (2 * h) → ZMod 2)).card := by
    symm
    let mkB (T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2)
        (x y : Fin n → ZMod 2) : ZMod 2 :=
      let π : (Fin n → ZMod 2) → (Fin (2 * h) → ZMod 2) := fun z k =>
        (Meq.symm z).fst k + ∑ j : Fin (n - 2 * h), (Meq.symm z).snd j * T j k
      stdSymp (π x) (π y)
    have hstd_single : ∀ (a : Fin (2 * h) → ZMod 2) (k : Fin (2 * h)),
        stdSymp a (Pi.single ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1) = a k := fun a k => by
      unfold stdSymp
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        have hne : (⟨swapBit l.val, swapBit_lt l.isLt⟩ : Fin (2 * h)) ≠
            ⟨swapBit k.val, swapBit_lt k.isLt⟩ :=
          fun h' => hlk (Fin.ext (swapBit_injective (congrArg Fin.val h')))
        simp [hne]
      · intro hnot
        exact absurd (mem_univ k) hnot
    refine Finset.card_bij (fun T _ => mkB T) ?_ ?_ ?_
    · -- Well-definedness: `mkB T` is alternating with radical size `2 ^ (n - 2 * h)` and frame `v`.
      intro T _
      let πL : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (2 * h) → ZMod 2) :=
        { toFun := fun z k => (Meq.symm z).fst k +
            ∑ j : Fin (n - 2 * h), (Meq.symm z).snd j * T j k
          map_add' := fun z₁ z₂ => by
            ext k
            simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
              Finset.sum_add_distrib]
            ring
          map_smul' := fun c z => by
            ext k
            simp [Finset.mul_sum, mul_add, mul_assoc] }
      have hπv : ∀ k : Fin (2 * h), πL (v k) = Pi.single k 1 := fun k => by
        ext l
        have hsym : Meq.symm (v k) = (Pi.single k 1, 0) := by
          rw [← hMeq_v k, Meq.symm_apply_apply]
        simp [πL, hsym]
      have hB_alt : IsAltSymBilin (mkB T) :=
        ⟨fun x y₁ y₂ => by
           change stdSymp (πL x) (πL (y₁ + y₂)) = stdSymp (πL x) (πL y₁) + stdSymp (πL x) (πL y₂)
           rw [map_add, (stdSymp_isAltSymBilin h).add_right],
         fun _ _ => (stdSymp_isAltSymBilin h).symm _ _,
         fun _ => (stdSymp_isAltSymBilin h).self_zero _⟩
      have hfr : IsSympFrameOf (mkB T) v := fun i j => by
        change stdSymp (πL (v i)) (πL (v j)) = _
        rw [hπv i, hπv j]
        unfold stdSymp
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, one_mul, Pi.single_apply]
          exact if_congr (Fin.ext_iff.trans eq_comm) rfl rfl
        · intro l _ hli
          simp [Pi.single_apply, hli]
        · intro hnot
          exact absurd (mem_univ i) hnot
      have hker_eq : (univ.filter fun u : Fin n → ZMod 2 => ∀ w, mkB T u w = 0) =
          univ.filter fun u : Fin n → ZMod 2 => u ∈ LinearMap.ker πL := by
        ext u
        simp only [mem_filter, mem_univ, true_and]
        rw [LinearMap.mem_ker]
        constructor
        · intro hall
          ext k
          have h0 := hall (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
          change stdSymp (πL u) (πL (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)) = 0 at h0
          rw [hπv, hstd_single] at h0
          exact h0
        · intro hu w
          change stdSymp (πL u) (πL w) = 0
          rw [hu]
          exact isAltSymBilin_zero_left (stdSymp_isAltSymBilin h) _
      have hsurj : Function.Surjective πL := fun a => by
        refine ⟨∑ k : Fin (2 * h), a k • v k, ?_⟩
        rw [map_sum]
        ext l
        simp only [Finset.sum_apply, map_smul, hπv, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        simp
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker πL) = n - 2 * h := by
        have hrn := LinearMap.finrank_range_add_finrank_ker πL
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hrn
        omega
      rw [mem_filter]
      refine ⟨mem_univ _, hB_alt, ?_, hfr⟩
      rw [hker_eq, card_submodule_eq_pow_finrank, hker_dim]
    · -- Injectivity: evaluate `mkB T` on `(eW (Pi.single j 1), v (swapBit k))` to recover `T j k`.
      intro T₁ _ T₂ _ hEq
      ext j k
      let r : Fin (n - 2 * h) → ZMod 2 := Pi.single j 1
      have h1 := congrFun (congrFun hEq (eW r).val) (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
      have hsym_w : Meq.symm (eW r).val = (0, r) := by
        rw [← hMeq_w r, Meq.symm_apply_apply]
      have hsym_v : Meq.symm (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) =
          (Pi.single ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1, 0) := by
        rw [← hMeq_v, Meq.symm_apply_apply]
      have heval : ∀ T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2,
          mkB T (eW r).val (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) = T j k := fun T => by
        dsimp only [mkB]
        rw [hsym_w, hsym_v]
        have harg2 : (fun l : Fin (2 * h) =>
            ((Pi.single (M := fun _ => ZMod 2) ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1,
              (0 : Fin (n - 2 * h) → ZMod 2)).fst l +
              ∑ i : Fin (n - 2 * h), (0 : Fin (n - 2 * h) → ZMod 2) i * T i l)) =
            Pi.single ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1 := by
          ext l
          simp
        rw [harg2, hstd_single]
        simp [r, Pi.single_apply]
      rwa [heval T₁, heval T₂] at h1
    · -- Surjectivity: `U ⊕ altRad hB = ⊤`, so `B` factors through the projection along
      -- `altRad hB`.
      intro B hBmem
      rcases (mem_filter.mp hBmem).2 with ⟨hB, hrad, hfr⟩
      let T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2 := fun j k =>
        B (eW (Pi.single j 1)).val (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
      refine ⟨T, mem_univ _, ?_⟩
      have hB_span_swap : ∀ (c : Fin (2 * h) → ZMod 2) (k : Fin (2 * h)),
          B (∑ i : Fin (2 * h), c i • v i) (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) = c k := by
        intro c k
        rw [isAltSymBilin_sum_left hB, Finset.sum_eq_single k]
        · rw [isAltSymBilin_smul_left hB, hfr]
          simp
        · intro l _ hlk
          rw [isAltSymBilin_smul_left hB, hfr]
          have hne : swapBit k.val ≠ swapBit l.val :=
            fun h' => hlk (Fin.ext (swapBit_injective h')).symm
          simp [hne]
        · intro hnot
          exact absurd (mem_univ k) hnot
      have hrad_dim : Module.finrank (ZMod 2) (altRad hB) = n - 2 * h := by
        have hcard := card_submodule_eq_pow_finrank (altRad hB)
        have heq : (univ.filter fun u : Fin n → ZMod 2 => u ∈ altRad hB) =
            univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0 := by
          ext u
          simp [altRad]
        rw [heq, hrad] at hcard
        exact Nat.pow_right_injective (by omega : 1 < 2) hcard.symm
      have hdisj_rad : Disjoint U (altRad hB) := by
        rw [Submodule.disjoint_def]
        intro u huU huR
        rw [Submodule.mem_span_range_iff_exists_fun] at huU
        obtain ⟨c, rfl⟩ := huU
        have hc0 : ∀ k : Fin (2 * h), c k = 0 := fun k => by
          rw [← hB_span_swap c k]
          exact huR (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
        simp [hc0]
      have hsup_rad : U ⊔ altRad hB = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (altRad hB)
        rw [disjoint_iff.mp hdisj_rad, finrank_bot, add_zero, hUdim, hrad_dim] at hadd
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        omega
      have hproj_rad : ∀ j : Fin (n - 2 * h),
          (eW (Pi.single j 1)).val + ∑ k : Fin (2 * h), T j k • v k ∈ altRad hB := fun j => by
        have hmem : (eW (Pi.single j 1)).val ∈ U ⊔ altRad hB := by
          rw [hsup_rad]
          trivial
        obtain ⟨u, huU, r, hrR, hur⟩ := Submodule.mem_sup.mp hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at huU
        obtain ⟨c, rfl⟩ := huU
        have hc : ∀ k : Fin (2 * h), c k = T j k := fun k => by
          have h0 : B (eW (Pi.single j 1)).val (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) =
              B (∑ i : Fin (2 * h), c i • v i) (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) := by
            rw [← hur, isAltSymBilin_add_left hB, hrR _, add_zero]
          rw [hB_span_swap] at h0
          exact h0.symm
        have hsum_eq : (eW (Pi.single j 1)).val + ∑ k : Fin (2 * h), T j k • v k = r := by
          simp_rw [← hc]
          rw [← hur]
          ext i
          simp only [Pi.add_apply]
          rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
        rw [hsum_eq]
        exact hrR
      have hdecomp_rad : ∀ z : Fin n → ZMod 2,
          z + ∑ k : Fin (2 * h),
            ((Meq.symm z).fst k + ∑ j : Fin (n - 2 * h), (Meq.symm z).snd j * T j k) • v k ∈
            altRad hB := fun z => by
        let a := (Meq.symm z).fst
        let r := (Meq.symm z).snd
        have hz : z = (∑ k : Fin (2 * h), a k • v k) + (eW r).val :=
          (Meq.apply_symm_apply z).symm
        have hr_exp : (eW r).val = ∑ j : Fin (n - 2 * h), r j • (eW (Pi.single j 1)).val := by
          have hr1 : r = ∑ j : Fin (n - 2 * h), r j • Pi.single j (1 : ZMod 2) := by
            ext l
            simp [Pi.single_apply]
          conv_lhs => rw [hr1, map_sum, Submodule.coe_sum]
          exact sum_congr rfl fun j _ => by simp
        have hdiff : z + ∑ k : Fin (2 * h),
            (a k + ∑ j : Fin (n - 2 * h), r j * T j k) • v k =
            ∑ j : Fin (n - 2 * h), r j •
              ((eW (Pi.single j 1)).val + ∑ k : Fin (2 * h), T j k • v k) := by
          rw [hz, hr_exp]
          ext i
          have hlin : (∑ k : Fin (2 * h), a k * v k i) +
              (∑ j : Fin (n - 2 * h), r j * (eW (Pi.single j 1)).val i) +
              ∑ k : Fin (2 * h), (a k + ∑ j : Fin (n - 2 * h), r j * T j k) * v k i =
              ((∑ k : Fin (2 * h), a k * v k i) + ∑ k : Fin (2 * h), a k * v k i) +
              ∑ j : Fin (n - 2 * h), r j *
                ((eW (Pi.single j 1)).val i + ∑ k : Fin (2 * h), T j k * v k i) := by
            sum_ring
          simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            CharTwo.add_self_eq_zero, zero_add] using hlin
        rw [hdiff]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hproj_rad j)
      ext x y
      let px : Fin (2 * h) → ZMod 2 := fun k =>
        (Meq.symm x).fst k + ∑ j : Fin (n - 2 * h), (Meq.symm x).snd j * T j k
      let py : Fin (2 * h) → ZMod 2 := fun k =>
        (Meq.symm y).fst k + ∑ j : Fin (n - 2 * h), (Meq.symm y).snd j * T j k
      have hrx := hdecomp_rad x
      have hry := hdecomp_rad y
      have hBx : B x y = B (∑ k : Fin (2 * h), px k • v k) (∑ l : Fin (2 * h), py l • v l) := by
        have h1 : B (x + ∑ k : Fin (2 * h), px k • v k) y = 0 := hrx y
        rw [isAltSymBilin_add_left hB] at h1
        have h2 : B x y = B (∑ k : Fin (2 * h), px k • v k) y := CharTwo.add_eq_zero.mp h1
        have h3 : B (∑ k : Fin (2 * h), px k • v k) (y + ∑ l : Fin (2 * h), py l • v l) = 0 := by
          rw [hB.symm]
          exact hry _
        rw [hB.add_right] at h3
        rw [h2]
        exact CharTwo.add_eq_zero.mp h3
      rw [hBx, isAltSymBilin_sum_left hB]
      change stdSymp px py = _
      unfold stdSymp
      refine sum_congr rfl fun k _ => ?_
      rw [isAltSymBilin_sum_right hB, Finset.sum_eq_single ⟨swapBit k.val, swapBit_lt k.isLt⟩]
      · rw [isAltSymBilin_smul_left hB, isAltSymBilin_smul_right hB, hfr]
        simp
      · intro l _ hlk
        rw [isAltSymBilin_smul_left hB, isAltSymBilin_smul_right hB, hfr]
        have hne : l.val ≠ swapBit k.val := fun h' => hlk (Fin.ext h')
        simp [hne]
      · intro hnot
        exact absurd (mem_univ _) hnot
  rw [hbij]
  simp [Fintype.card_pi, ← pow_mul, mul_comm (2 * h)]

/-! ### Double counting and Sloane–Berlekamp integer divisibility -/

private theorem card_altBilin_mul_frames {n h : ℕ} (hh : 2 * h ≤ n) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
      (∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1)) =
    (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) * 2 ^ (2 * h * (n - 2 * h)) := by
  classical
  set AB := univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
    IsAltSymBilin B ∧
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)
  set LI := univ.filter fun v : Fin (2 * h) → (Fin n → ZMod 2) =>
    LinearIndependent (ZMod 2) v
  set S1 := AB.sigma fun B =>
    univ.filter fun v : Fin (2 * h) → (Fin n → ZMod 2) => IsSympFrameOf B v
  set S2 := LI.sigma fun v => AB.filter fun B => IsSympFrameOf B v
  have h1 : S1.card = AB.card *
      ∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) := by
    rw [Finset.card_sigma]
    have hconst : ∑ B ∈ AB,
        (univ.filter fun v : Fin (2 * h) → (Fin n → ZMod 2) => IsSympFrameOf B v).card =
        ∑ _B ∈ AB, ∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) :=
      sum_congr rfl fun B hB =>
        card_sympFrames_of_alt hh B (mem_filter.mp hB).2.1 (mem_filter.mp hB).2.2
    rw [hconst, Finset.sum_const, smul_eq_mul]
  have h2 : S2.card = (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) * 2 ^ (2 * h * (n - 2 * h)) := by
    rw [Finset.card_sigma]
    have hconst : ∑ v ∈ LI, (AB.filter fun B => IsSympFrameOf B v).card =
        ∑ _v ∈ LI, 2 ^ (2 * h * (n - 2 * h)) := by
      refine sum_congr rfl fun v hv => ?_
      have heq : AB.filter (fun B => IsSympFrameOf B v) =
          univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
            IsAltSymBilin B ∧
            (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) ∧
            IsSympFrameOf B v := by
        ext B
        simp only [AB, mem_filter, mem_univ, true_and, and_assoc]
      rw [heq]
      exact card_altBilin_of_frame hh v (mem_filter.mp hv).2
    rw [hconst, Finset.sum_const, smul_eq_mul, card_linearIndependent_tuples n (2 * h) hh]
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun p _ => ⟨p.snd, p.fst⟩) ?_ ?_ ?_
    · rintro ⟨B, v⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      have hBmem := hp'.1
      have hB := (mem_filter.mp hBmem).2.1
      have hfr := (mem_filter.mp hp'.2).2
      rw [Finset.mem_sigma]
      exact ⟨mem_filter.mpr ⟨mem_univ _, linearIndependent_of_isSympFrameOf hB hfr⟩,
        mem_filter.mpr ⟨hBmem, hfr⟩⟩
    · rintro ⟨B₁, v₁⟩ _ ⟨B₂, v₂⟩ _ h'
      have hv : v₁ = v₂ := congrArg Sigma.fst h'
      have hB : B₁ = B₂ := eq_of_heq (Sigma.ext_iff.mp h').2
      exact Sigma.ext hB (heq_of_eq hv)
    · rintro ⟨v, B⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      have hBfr := mem_filter.mp hp'.2
      exact ⟨⟨B, v⟩, Finset.mem_sigma.mpr ⟨hBfr.1, mem_filter.mpr ⟨mem_univ _, hBfr.2⟩⟩, rfl⟩
  rw [← h1, ← h2, hbij]

theorem sloaneBerlekamp_double_count_factor {n h : ℕ} (hh : 2 * h ≤ n) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
      (∏ j ∈ range h, (4 ^ (j + 1) - 1)) =
    2 ^ (h * (h - 1)) * (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) := by
  have hmain := card_altBilin_mul_frames hh
  -- Pull powers of `2` out of both products in `card_altBilin_mul_frames`.
  have hG : (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) =
      2 ^ (h * (2 * h - 1)) * ∏ i ∈ range (2 * h), (2 ^ (n - i) - 1) := by
    have hterm : ∀ i ∈ range (2 * h), 2 ^ n - 2 ^ i = 2 ^ i * (2 ^ (n - i) - 1) := fun i hi => by
      have hilt : i < 2 * h := mem_range.mp hi
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finset.sum_range_id (2 * h), mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have hF : (∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1)) =
      2 ^ (h * (2 * n - 3 * h)) * ∏ j ∈ range h, (4 ^ (j + 1) - 1) := by
    have hterm : ∀ j ∈ range h,
        (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) =
          2 ^ ((n - 2 * h) + (n - 2 * j - 1)) * (4 ^ (h - j) - 1) := fun j hj => by
      have hjlt : j < h := mem_range.mp hj
      have h4 : 4 ^ (h - j) = 2 ^ (2 * (h - j)) := by
        calc 4 ^ (h - j) = (2 ^ 2) ^ (h - j) := rfl
          _ = 2 ^ (2 * (h - j)) := (pow_mul 2 2 (h - j)).symm
      rw [h4, pow_add]
      have hsub : 2 ^ (n - 2 * j) - 2 ^ (n - 2 * h) =
          2 ^ (n - 2 * h) * (2 ^ (2 * (h - j)) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
        congr 2
        omega
      rw [hsub]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1
      clear hmain hG hterm
      induction h with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ]
        have hshift : (∑ j ∈ range k, ((n - 2 * k) + (n - 2 * j - 1))) =
            (∑ j ∈ range k, ((n - 2 * (k + 1)) + (n - 2 * j - 1))) + 2 * k := by
          have h2k : 2 * k = ∑ _j ∈ range k, 2 := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
          rw [h2k, ← Finset.sum_add_distrib]
          refine sum_congr rfl fun j hj => ?_
          have := mem_range.mp hj
          omega
        have hih := ihk (by omega)
        have hlin : (k + 1) * (2 * n - 3 * (k + 1)) + 2 * k =
            k * (2 * n - 3 * k) + ((n - 2 * (k + 1)) + (n - 2 * k - 1)) := by
          zify [show 3 * (k + 1) ≤ 2 * n by omega, show 3 * k ≤ 2 * n by omega,
            show 2 * (k + 1) ≤ n by omega, show 2 * k ≤ n by omega,
            show 1 ≤ n - 2 * k by omega]
          ring
        omega
    · rw [← Finset.prod_range_reflect (fun j => 4 ^ (j + 1) - 1) h]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt := mem_range.mp hj
      congr 2
      omega
  rw [hG, hF] at hmain
  -- Cancel the common power `2 ^ (h * (2 * n - 3 * h))`.
  have hexp_eq : h * (2 * n - 3 * h) + h * (h - 1) =
      h * (2 * h - 1) + 2 * h * (n - 2 * h) := by
    cases h with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      zify [show 3 * (k + 1) ≤ 2 * n by omega, show 2 * (k + 1) ≤ n by omega,
        show 1 ≤ 2 * (k + 1) by omega]
      ring
  have hcancel : 2 ^ (h * (2 * n - 3 * h)) *
      ((univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
        IsAltSymBilin B ∧
        (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
        ∏ j ∈ range h, (4 ^ (j + 1) - 1)) =
      2 ^ (h * (2 * n - 3 * h)) *
      (2 ^ (h * (h - 1)) * ∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) := by
    calc _ = (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
          IsAltSymBilin B ∧
          (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
          (2 ^ (h * (2 * n - 3 * h)) * ∏ j ∈ range h, (4 ^ (j + 1) - 1)) := by ring
      _ = 2 ^ (h * (2 * h - 1)) * (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) *
          2 ^ (2 * h * (n - 2 * h)) := hmain
      _ = (2 ^ (h * (2 * h - 1)) * 2 ^ (2 * h * (n - 2 * h))) *
          ∏ i ∈ range (2 * h), (2 ^ (n - i) - 1) := by ring
      _ = 2 ^ (h * (2 * n - 3 * h) + h * (h - 1)) *
          ∏ i ∈ range (2 * h), (2 ^ (n - i) - 1) := by rw [← pow_add, hexp_eq]
      _ = _ := by
          rw [pow_add]
          ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hcancel

private theorem odd_prod_four_pow_sub_one (h : ℕ) :
    Odd (∏ j ∈ range h, (4 ^ (j + 1) - 1)) := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine Odd.mul ih ?_
    have h4 : 4 ^ (k + 1) = 2 * (2 * 4 ^ k) := by
      rw [pow_succ]
      ring
    refine ⟨2 * 4 ^ k - 1, ?_⟩
    have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    omega

/-- Exact integer divisibility underlying the Sloane–Berlekamp `RM(2, n)` weight enumerator. -/
theorem sloaneBerlekamp_den_dvd_num {n h : ℕ} (hh : 2 * h ≤ n) :
    (∏ j ∈ range h, (4 ^ (j + 1) - 1)) ∣ (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) := by
  have hfac := sloaneBerlekamp_double_count_factor hh
  have hdvd : (∏ j ∈ range h, (4 ^ (j + 1) - 1)) ∣
      2 ^ (h * (h - 1)) * (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) :=
    ⟨_, hfac.symm.trans (mul_comm _ _)⟩
  have hcop : Nat.Coprime (∏ j ∈ range h, (4 ^ (j + 1) - 1)) (2 ^ (h * (h - 1))) := by
    refine Nat.Coprime.pow_right _ ?_
    have hnot_even : ¬ Even (∏ j ∈ range h, (4 ^ (j + 1) - 1)) :=
      Nat.not_even_iff_odd.mpr (odd_prod_four_pow_sub_one h)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      hnot_even (even_iff_two_dvd.mpr h2)).symm
  exact hcop.dvd_of_dvd_mul_left hdvd

end

end Cslib.BooleanAnalysis.DicksonBent
