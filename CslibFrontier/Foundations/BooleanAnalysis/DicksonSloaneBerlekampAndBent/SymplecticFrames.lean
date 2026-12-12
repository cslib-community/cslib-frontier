/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.CharP.Two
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

private theorem swapBit_add_two (k : ℕ) : swapBit (k + 2) = swapBit k + 2 := by
  unfold swapBit
  simp only [Nat.add_mod_right]
  split_ifs <;> omega

private theorem swapBit_ge_two {k : ℕ} (hk : 2 ≤ k) : 2 ≤ swapBit k := by
  rw [show k = (k - 2) + 2 by omega, swapBit_add_two]
  exact Nat.le_add_left 2 _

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
      let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun w => B e₀ w
          map_add' := fun w₁ w₂ => hB.add_right e₀ w₁ w₂
          map_smul' := fun c w => isAltSymBilin_smul_right hB c e₀ w }
      have hsurj : Function.Surjective ℓ := fun y => by
        rcases ZMod.eq_zero_or_one y with rfl | rfl
        · exact ⟨0, map_zero ℓ⟩
        · exact ⟨w₀, ZMod.eq_one_of_ne_zero hw₀⟩
      have hcard := (LinearMap.card_filter_eq_card_ker ℓ (hsurj 1)).trans
        (LinearMap.card_ker_eq_pow_sub_finrank ℓ)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Module.finrank_self, ZMod.card] at hcard
      exact hcard
    -- Step 2: For a fixed hyperbolic pair `(e₀, d₀)`, count orthogonal tail `2 * h`-frames by IH.
    have htail_count : ∀ (e₀ d₀ : Fin n → ZMod 2), B e₀ d₀ = 1 →
        (univ.filter fun v' : Fin (2 * h) → (Fin n → ZMod 2) =>
          IsSympFrameOf B v' ∧ (∀ k, B e₀ (v' k) = 0 ∧ B d₀ (v' k) = 0)).card =
        ∏ j ∈ range h,
          (2 ^ ((n - 2) - 2 * j) - 2 ^ ((n - 2) - 2 * h)) * 2 ^ ((n - 2) - 2 * j - 1) := by
      intro e₀ d₀ hed
      let eW := sympOrthoEquiv hB hed
      let K := sympSplitEquiv hB hed
      let BW (x y : Fin (n - 2) → ZMod 2) : ZMod 2 := B (eW x).val (eW y).val
      have hBW : IsAltSymBilin BW :=
        ⟨fun _ _ _ => by simp [BW, hB.add_right], fun _ _ => hB.symm _ _, fun _ => hB.self_zero _⟩
      have hBW_rad : (univ.filter fun x : Fin (n - 2) → ZMod 2 => ∀ y, BW x y = 0).card =
          2 ^ ((n - 2) - 2 * h) := by
        rw [show (n - 2) - 2 * h = n - 2 * (h + 1) by omega, ← hrad]
        refine Finset.card_bij (fun x _ => (eW x).val) ?_
          (fun _ _ _ _ h' => eW.injective (Subtype.ext h')) ?_
        · intro x hx
          refine mem_filter.mpr ⟨mem_univ _, fun w => ?_⟩
          have hw := sympSplitEquiv_decomp hB hed w
          have horth := sympOrthoEquiv_orth hB hed x
          rw [← hw, hB.add_right, hB.add_right, isAltSymBilin_smul_right hB,
            isAltSymBilin_smul_right hB, horth.1, horth.2]
          change _ + _ + BW x (K.symm w).snd = 0
          rw [(mem_filter.mp hx).2 (K.symm w).snd]
          simp
        · intro u hu
          have hu0 := (mem_filter.mp hu).2
          have huW : u ∈ LinearMap.ker (sympPairMap hB e₀ d₀) :=
            (mem_ker_sympPairMap_iff hB).mpr ⟨hu0 e₀, hu0 d₀⟩
          exact ⟨eW.symm ⟨u, huW⟩, mem_filter.mpr ⟨mem_univ _, fun y => by simp [BW, hu0]⟩, by simp⟩
      rw [← ih (by omega : 2 * h ≤ n - 2) BW hBW hBW_rad]
      symm
      refine Finset.card_bij (fun (u : Fin (2 * h) → Fin (n - 2) → ZMod 2) _ k => (eW (u k)).val)
        (fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2, fun k => by
          have horth := sympOrthoEquiv_orth hB hed (u k)
          exact ⟨(hB.symm _ _).trans horth.1, (hB.symm _ _).trans horth.2⟩⟩)
        (fun _ _ _ _ h' => funext fun k => eW.injective (Subtype.ext (congrFun h' k))) ?_
      intro v' hv'
      rcases (mem_filter.mp hv').2 with ⟨hfr, horth⟩
      have hmem : ∀ k, v' k ∈ LinearMap.ker (sympPairMap hB e₀ d₀) := fun k =>
        (mem_ker_sympPairMap_iff hB).mpr
          ⟨(hB.symm _ _).trans (horth k).1, (hB.symm _ _).trans (horth k).2⟩
      exact ⟨fun k => eW.symm ⟨v' k, hmem k⟩,
        mem_filter.mpr ⟨mem_univ _, fun i j => by simp [BW, hfr i j]⟩, funext fun _ => by simp⟩
    -- Step 3: Biject `2 * (h + 1)`-frames with triples `((e₀, d₀), v')` and multiply counts.
    let S_pair := (univ.filter fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0).sigma
      fun e₀ => univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1
    let S_triple := S_pair.sigma fun p =>
      univ.filter fun v' : Fin (2 * h) → (Fin n → ZMod 2) =>
        IsSympFrameOf B v' ∧ (∀ k, B p.fst (v' k) = 0 ∧ B p.snd (v' k) = 0)
    have hbij_triple :
        (univ.filter fun v : Fin (2 * (h + 1)) → (Fin n → ZMod 2) => IsSympFrameOf B v).card =
          S_triple.card := by
      refine Finset.card_bij
        (fun v _ => ⟨⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩,
          fun k : Fin (2 * h) => v ⟨k.val + 2, by omega⟩⟩) ?_ ?_ ?_
      · intro v hv
        have hfr := (mem_filter.mp hv).2
        have h01 : B (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = 1 := by
          simpa [swapBit] using hfr ⟨0, by omega⟩ ⟨1, by omega⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, v ⟨1, by omega⟩, h01.symm ▸ one_ne_zero⟩,
            mem_filter.mpr ⟨mem_univ _, h01⟩⟩,
          mem_filter.mpr ⟨mem_univ _, fun i j => ?_, fun k => ?_⟩⟩
        · simpa [swapBit_add_two] using hfr ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
        · exact ⟨by simpa [swapBit] using hfr ⟨0, by omega⟩ ⟨k.val + 2, by omega⟩,
            by simpa [swapBit] using hfr ⟨1, by omega⟩ ⟨k.val + 2, by omega⟩⟩
      · intro v₁ _ v₂ _ h'
        have hp := congrArg Sigma.fst h'
        exact fin_fun_ext_shift (by omega : 2 ≤ 2 * (h + 1))
          (fun i hi => by
            by_cases hi0 : i.val = 0
            · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
              exact congrArg Sigma.fst hp
            · rw [show i = ⟨1, by omega⟩ from Fin.ext (show i.val = 1 by omega)]
              exact congrArg Sigma.snd hp)
          (eq_of_heq (Sigma.ext_iff.mp h').2)
      · rintro ⟨⟨e₀, d₀⟩, v'⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_sigma, mem_filter, mem_filter, mem_filter] at hmem
        rcases hmem with ⟨⟨_, ⟨_, hed⟩⟩, ⟨_, hfr', horth⟩⟩
        let v : Fin (2 * (h + 1)) → (Fin n → ZMod 2) := fun i =>
          if hi : i.val < 2 then if i.val = 0 then e₀ else d₀ else v' ⟨i.val - 2, by omega⟩
        refine ⟨v, mem_filter.mpr ⟨mem_univ _, fun i j => ?_⟩, ?_⟩
        · by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
          · simp only [v, hi, hj, ↓reduceDIte]
            have hi' : i.val = 0 ∨ i.val = 1 := by omega
            have hj' : j.val = 0 ∨ j.val = 1 := by omega
            rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
            · simp [hi', hj', swapBit, hB.self_zero]
            · simp [hi', hj', swapBit, hed]
            · simp [hi', hj', swapBit, hB.symm d₀ e₀, hed]
            · simp [hi', hj', swapBit, hB.self_zero]
          · simp only [v, hi, hj, ↓reduceDIte]
            have hlt : swapBit i.val < 2 := by
              unfold swapBit
              split_ifs <;> omega
            rw [ite_eq_right (by omega : j.val ≠ swapBit i.val)]
            split_ifs
            · exact (horth _).1
            · exact (horth _).2
          · simp only [v, hi, hj, ↓reduceDIte]
            have hge := swapBit_ge_two (by omega : 2 ≤ i.val)
            rw [ite_eq_right (by omega : j.val ≠ swapBit i.val), hB.symm]
            split_ifs
            · exact (horth _).1
            · exact (horth _).2
          · simp only [v, hi, hj, ↓reduceDIte]
            rw [hfr' ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩]
            refine if_congr ?_ rfl rfl
            have := swapBit_add_two (i.val - 2)
            rw [show i.val - 2 + 2 = i.val by omega] at this
            change j.val - 2 = swapBit (i.val - 2) ↔ j.val = swapBit i.val
            omega
        · have hv0 : v ⟨0, by omega⟩ = e₀ := by
            dsimp only [v]
            simp
          have hv1 : v ⟨1, by omega⟩ = d₀ := by
            dsimp only [v]
            rw [dite_eq_left (by omega : 1 < 2), ite_eq_right (by omega : ¬ (1 = 0))]
          refine Sigma.ext (Sigma.ext hv0 (heq_of_eq hv1)) (heq_of_eq ?_)
          ext k j
          simp [v]
    have hsum_tail :
        (∑ p ∈ S_pair, (univ.filter fun v' : Fin (2 * h) → (Fin n → ZMod 2) =>
          IsSympFrameOf B v' ∧ (∀ k, B p.fst (v' k) = 0 ∧ B p.snd (v' k) = 0)).card) =
        ∑ _p ∈ S_pair, ∏ j ∈ range h,
          (2 ^ ((n - 2) - 2 * j) - 2 ^ ((n - 2) - 2 * h)) * 2 ^ ((n - 2) - 2 * j - 1) :=
      Finset.sum_congr rfl fun p hp =>
        htail_count p.fst p.snd (mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hsum_pair :
        (∑ e₀ ∈ univ.filter (fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0),
          (univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1).card) =
        ∑ _e₀ ∈ univ.filter (fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0), 2 ^ (n - 1) :=
      Finset.sum_congr rfl fun e₀ he₀ => hfiber_e0 e₀ (mem_filter.mp he₀).2
    rw [hbij_triple, Finset.card_sigma, hsum_tail, Finset.sum_const, smul_eq_mul,
      Finset.card_sigma, hsum_pair, Finset.sum_const, smul_eq_mul, hchoice_e0,
      Finset.prod_range_succ', mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by
      rw [show (n - 2) - 2 * j = n - 2 * (j + 1) by omega,
        show (n - 2) - 2 * h = n - 2 * (h + 1) by omega]

/-! ### Counting linearly independent tuples and alternating forms over a fixed frame -/

private theorem card_linearIndependent_tuples (n m : ℕ) (hm : m ≤ n)
    [DecidablePred fun v : Fin m → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) v] :
    (univ.filter fun v : Fin m → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) v).card =
      ∏ i ∈ range m, (2 ^ n - 2 ^ i) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices hmain : ∀ k ≤ n,
      (univ.filter fun v : Fin k → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) v).card =
        ∏ i ∈ range k, (2 ^ n - 2 ^ i) by
    convert hmain m hm
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.filter_true_of_mem fun _ _ => linearIndependent_empty_type,
      Finset.card_univ, Fintype.card_unique]
    rfl
  | succ k ih =>
    intro hk
    let S_prev := univ.filter fun u : Fin k → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) u
    let S_ext := S_prev.sigma fun u =>
      univ.filter fun w : Fin n → ZMod 2 => w ∉ Submodule.span (ZMod 2) (Set.range u)
    have hbij : (univ.filter fun v : Fin (k + 1) → (Fin n → ZMod 2) =>
        LinearIndependent (ZMod 2) v).card = S_ext.card := by
      refine Finset.card_bij
        (fun v _ => ⟨fun i : Fin k => v i.castSucc, v (Fin.last k)⟩) ?_ ?_ ?_
      · intro v hv
        have hli := (mem_filter.mp hv).2
        refine Finset.mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hli.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
            mem_filter.mpr ⟨mem_univ _, fun hmem => ?_⟩⟩
        have hnot := hli.notMem_span_image (s := Set.range Fin.castSucc)
          (fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi)
        rw [← Set.range_comp] at hnot
        exact hnot hmem
      · intro v₁ _ v₂ _ h'
        have hinit := congrArg Sigma.fst h'
        have hlast := eq_of_heq (Sigma.ext_iff.mp h').2
        ext i j
        refine Fin.lastCases (congrFun hlast j) (fun r => congrFun (congrFun hinit r) j) i
      · rintro ⟨u, w⟩ hmem
        rw [Finset.mem_sigma, mem_filter, mem_filter] at hmem
        rcases hmem with ⟨⟨_, hli_u⟩, ⟨_, hw⟩⟩
        dsimp only at hli_u hw
        refine ⟨Fin.snoc u w, mem_filter.mpr ⟨mem_univ _, ?_⟩,
          Sigma.ext (funext fun i => by simp) (heq_of_eq (by simp))⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        have hgw : g (Fin.last k) = 0 := by
          by_contra hne
          rw [ZMod.eq_one_of_ne_zero hne, one_smul] at hg
          have hw_eq : w = ∑ i : Fin k, g i.castSucc • u i := funext fun j =>
            (CharTwo.add_eq_zero.mp (by
              simpa [Fin.snoc_castSucc, Fin.snoc_last] using congrFun hg j)).symm
          exact hw (hw_eq ▸ Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
        have hinit := (Fintype.linearIndependent_iff.mp hli_u) (fun i => g i.castSucc)
          (by simpa [hgw] using hg)
        exact fun i => Fin.lastCases hgw hinit i
    rw [hbij, Finset.card_sigma]
    have hconst : ∀ u ∈ S_prev,
        (univ.filter fun w : Fin n → ZMod 2 => w ∉ Submodule.span (ZMod 2) (Set.range u)).card =
          2 ^ n - 2 ^ k := fun u hu => by
      have hcard := card_submodule_eq_pow_finrank (Submodule.span (ZMod 2) (Set.range u))
      rw [finrank_span_eq_card (mem_filter.mp hu).2, Fintype.card_fin] at hcard
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n → ZMod 2))) (· ∈ Submodule.span (ZMod 2) (Set.range u))
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, hcard] at hsum
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ih (by omega),
      Finset.prod_range_succ]

private theorem isSympFrameOf_eval_span_swap {n h : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {v : Fin (2 * h) → (Fin n → ZMod 2)} (hfr : IsSympFrameOf B v)
    (c : Fin (2 * h) → ZMod 2) (k : Fin (2 * h)) :
    B (∑ i : Fin (2 * h), c i • v i) (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) = c k := by
  rw [isAltSymBilin_sum_left hB, Finset.sum_eq_single k]
  · rw [isAltSymBilin_smul_left hB, hfr]
    simp
  · intro l _ hlk
    rw [isAltSymBilin_smul_left hB, hfr]
    have hne : swapBit k.val ≠ swapBit l.val := fun h' =>
      hlk (Fin.ext (swapBit_injective h')).symm
    simp [hne]
  · intro hnot
    exact absurd (mem_univ k) hnot

private theorem linearIndependent_of_isSympFrameOf {n h : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {v : Fin (2 * h) → (Fin n → ZMod 2)} (hfr : IsSympFrameOf B v) :
    LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  rw [← isSympFrameOf_eval_span_swap hB hfr g k, hg, isAltSymBilin_zero_left hB]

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
    LinearEquiv.ofFinrankEq _ _
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hWdim])
  let Meq := directSumSplitEquiv v W₀ eW hli hcompl.disjoint
  -- Step 2: Biject admissible alternating forms with `(n - 2 * h) × (2 * h)` matrices `T`.
  let mkProj (T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2) :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (2 * h) → ZMod 2) :=
    { toFun := fun z k => (Meq.symm z).fst k + ∑ j : Fin (n - 2 * h), (Meq.symm z).snd j * T j k
      map_add' := fun _ _ => funext fun _ => by
        simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun _ _ => funext fun _ => by simp [Finset.mul_sum, mul_add, mul_assoc] }
  let mkB (T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2) (x y : Fin n → ZMod 2) : ZMod 2 :=
    stdSymp (mkProj T x) (mkProj T y)
  have hπv : ∀ T (k : Fin (2 * h)), mkProj T (v k) = Pi.single k 1 := fun T k => by
    ext l
    have hsym : Meq.symm (v k) = (Pi.single k 1, 0) := by
      rw [← directSumSplitEquiv_single_zero v W₀ eW hli hcompl.disjoint k, Meq.symm_apply_apply]
    simp [mkProj, hsym]
  have hπw : ∀ T (j : Fin (n - 2 * h)), mkProj T (eW (Pi.single j 1)).val = T j := fun T j => by
    ext k
    have hsym : Meq.symm (eW (Pi.single j 1)).val = (0, Pi.single j 1) := by
      rw [← directSumSplitEquiv_zero_snd v W₀ eW hli hcompl.disjoint, Meq.symm_apply_apply]
    simp [mkProj, hsym, Pi.single_apply]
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
  have hbij : (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) ∧
      IsSympFrameOf B v).card =
      (univ : Finset (Fin (n - 2 * h) → Fin (2 * h) → ZMod 2)).card := by
    symm
    refine Finset.card_bij (fun T _ => mkB T) ?_ ?_ ?_
    · intro T _
      have hB_alt : IsAltSymBilin (mkB T) :=
        ⟨fun _ _ _ => by simp only [mkB, map_add, (stdSymp_isAltSymBilin h).add_right],
         fun _ _ => (stdSymp_isAltSymBilin h).symm _ _,
         fun _ => (stdSymp_isAltSymBilin h).self_zero _⟩
      have hfr : IsSympFrameOf (mkB T) v := fun i j => by
        simp only [mkB, hπv]
        unfold stdSymp
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, one_mul, Pi.single_apply]
          exact if_congr (Fin.ext_iff.trans eq_comm) rfl rfl
        · intro l _ hli'
          simp [Pi.single_apply, hli']
        · intro hnot
          exact absurd (mem_univ i) hnot
      have hker_eq : (univ.filter fun u : Fin n → ZMod 2 => ∀ w, mkB T u w = 0) =
          univ.filter fun u : Fin n → ZMod 2 => u ∈ LinearMap.ker (mkProj T) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, LinearMap.mem_ker]
        refine ⟨fun hall => funext fun k => by
            simpa [mkB, hπv, hstd_single] using hall (v ⟨swapBit k.val, swapBit_lt k.isLt⟩),
          fun hu w => by simp [mkB, hu, isAltSymBilin_zero_left (stdSymp_isAltSymBilin h)]⟩
      have hsurj : Function.Surjective (mkProj T) := fun a =>
        ⟨Meq (a, 0), funext fun k => by simp [mkProj, Meq.symm_apply_apply]⟩
      refine mem_filter.mpr ⟨mem_univ _, hB_alt, ?_, hfr⟩
      rw [hker_eq, ← Fintype.card_subtype, LinearMap.card_ker_eq_pow_sub_finrank (mkProj T),
        LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    · intro T₁ _ T₂ _ hEq
      ext j k
      have h1 := congrFun (congrFun hEq (eW (Pi.single j 1)).val)
        (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
      simpa [mkB, hπw, hπv, hstd_single] using h1
    · intro B hBmem
      rcases (mem_filter.mp hBmem).2 with ⟨hB, hrad, hfr⟩
      let T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2 := fun j k =>
        B (eW (Pi.single j 1)).val (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
      have hrad_dim : Module.finrank (ZMod 2) (altRad hB) = n - 2 * h :=
        finrank_eq_of_card_submodule (altRad hB) (by simpa [altRad] using hrad)
      have hdisj_rad : Disjoint U (altRad hB) := by
        rw [Submodule.disjoint_def]
        intro u huU huR
        rw [Submodule.mem_span_range_iff_exists_fun] at huU
        obtain ⟨c, rfl⟩ := huU
        simp [fun k => (isSympFrameOf_eval_span_swap hB hfr c k).symm.trans (huR _)]
      have hsup_rad : U ⊔ altRad hB = ⊤ := Submodule.eq_top_of_finrank_eq <| by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (altRad hB)
        rw [disjoint_iff.mp hdisj_rad, finrank_bot, add_zero, hUdim, hrad_dim] at hadd
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        omega
      have hB_eq_proj : ∀ (z : Fin n → ZMod 2) (k : Fin (2 * h)),
          B z (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) = mkProj T z k := fun z k => by
        let a := (Meq.symm z).fst
        let r := (Meq.symm z).snd
        have hr_exp : (eW r).val = ∑ j : Fin (n - 2 * h), r j • (eW (Pi.single j 1)).val := by
          have hr1 : r = ∑ j : Fin (n - 2 * h), r j • Pi.single j (1 : ZMod 2) :=
            funext fun l => by simp [Pi.single_apply]
          conv_lhs => rw [hr1, map_sum, Submodule.coe_sum]
          exact sum_congr rfl fun j _ => by simp
        have hz : z = (∑ i : Fin (2 * h), a i • v i) + (eW r).val :=
          (Meq.apply_symm_apply z).symm.trans
            (directSumSplitEquiv_apply v W₀ eW hli hcompl.disjoint _)
        conv_lhs =>
          rw [hz, isAltSymBilin_add_left hB, isSympFrameOf_eval_span_swap hB hfr, hr_exp,
            isAltSymBilin_sum_left hB]
        exact congrArg (a k + ·) (sum_congr rfl fun j _ => isAltSymBilin_smul_left hB ..)
      have hdecomp : ∀ z : Fin n → ZMod 2,
          z + ∑ k : Fin (2 * h), mkProj T z k • v k ∈ altRad hB := fun z => by
        obtain ⟨u, huU, r, hrR, hur⟩ :=
          Submodule.mem_sup.mp (hsup_rad.symm ▸ trivial : z ∈ U ⊔ altRad hB)
        rw [Submodule.mem_span_range_iff_exists_fun] at huU
        obtain ⟨c, rfl⟩ := huU
        have hc : ∀ k, c k = mkProj T z k := fun k => by
          rw [← hB_eq_proj, ← hur, isAltSymBilin_add_left hB, hrR _, add_zero,
            isSympFrameOf_eval_span_swap hB hfr]
        have hsum_eq : z + ∑ k : Fin (2 * h), mkProj T z k • v k = r := by
          simp_rw [← hc]
          rw [← hur]
          ext i
          simp only [Pi.add_apply]
          rw [add_comm ((∑ k : Fin (2 * h), c k • v k) i), add_assoc, CharTwo.add_self_eq_zero,
            add_zero]
        exact hsum_eq ▸ hrR
      refine ⟨T, mem_univ _, funext fun x => funext fun y => ?_⟩
      have hBx : B x y =
          B (∑ k : Fin (2 * h), mkProj T x k • v k) (∑ l : Fin (2 * h), mkProj T y l • v l) := by
        have h1 : B x y = B (∑ k : Fin (2 * h), mkProj T x k • v k) y :=
          CharTwo.add_eq_zero.mp ((isAltSymBilin_add_left hB ..).symm.trans (hdecomp x y))
        rw [h1]
        exact CharTwo.add_eq_zero.mp ((hB.add_right ..).symm.trans
          ((hB.symm _ _).trans (hdecomp y _)))
      rw [hBx, isAltSymBilin_sum_left hB]
      refine sum_congr rfl fun k _ => ?_
      rw [isAltSymBilin_smul_left hB, hB.symm]
      let k' : Fin (2 * h) := ⟨swapBit k.val, swapBit_lt k.isLt⟩
      have hkk' : v k = v ⟨swapBit k'.val, swapBit_lt k'.isLt⟩ :=
        congrArg v (Fin.ext (swapBit_swapBit k.val).symm)
      rw [hkk', isSympFrameOf_eval_span_swap hB hfr]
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
    have hLI : LI.card = ∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i) :=
      card_linearIndependent_tuples n (2 * h) hh
    rw [hconst, Finset.sum_const, smul_eq_mul, hLI]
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
