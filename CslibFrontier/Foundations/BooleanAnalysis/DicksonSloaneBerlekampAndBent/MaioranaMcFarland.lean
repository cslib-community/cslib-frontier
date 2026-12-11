/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.BentDuality
public import Mathlib.Data.Nat.Factorial.Basic

-- Accesses private `ZMod 2`, Walsh, and ANF helpers from `Basic`.
import all CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.AlternatingForms
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maiorana–McFarland Bent Family, Degree Attainment, and Quadratic Separation

This module formalizes the Maiorana–McFarland construction `f(x, y) = x ⬝ᵥ π(y) + g(y)` on `2 * k`
bits (`maioranaMcFarland`), proves bentness, explicit coordinate-swapped duality, and injectivity
of `(π, g) ↦ maioranaMcFarland π g`, constructs bent functions attaining every Rothaus-admissible
degree `d ∈ [2, k]`, and proves that Maiorana–McFarland bent functions strictly outnumber all
quadratic bent functions for every `k ≥ 3`.

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.maioranaMcFarland`

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.isBent_and_dual_maioranaMcFarland`
* `Cslib.BooleanAnalysis.DicksonBent.maioranaMcFarland_injective`
* `Cslib.BooleanAnalysis.DicksonBent.exists_isBent_boolAlgDeg_eq`
* `Cslib.BooleanAnalysis.DicksonBent.card_quadratic_bent_lt_card_isBent`

## Implementation notes

* Coordinate splitting into the left and right `k`-bit halves is encapsulated by `splitHalvesEquiv`
  and `dotProduct_splitHalves`, reducing the Walsh sum of `maioranaMcFarland π g` to a single
  character orthogonality collapse in the `x` variable.
* Degree attainment (`exists_isBent_boolAlgDeg_eq`) takes `π = Equiv.refl _` and the single
  degree-`d` monomial `monomialOnFirst k d` in `y`, whose ANF coefficients are computed explicitly
  by `boolAnfCoeff_unique`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Maiorana–McFarland construction and duality -/

/-- **Maiorana–McFarland bent construction (1973):** `f(x, y) = x ⬝ᵥ π(y) + g(y)` on `2 * k`
bits. -/
@[expose] def maioranaMcFarland {k : ℕ} (π : Equiv.Perm (Fin k → ZMod 2))
    (g : (Fin k → ZMod 2) → ZMod 2) (z : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  dotProduct (fun i : Fin k => z ⟨i.val, by omega⟩)
      (π (fun i : Fin k => z ⟨k + i.val, by omega⟩)) +
    g (fun i : Fin k => z ⟨k + i.val, by omega⟩)

private def splitHalvesEquiv (k : ℕ) :
    (Fin (2 * k) → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin k → ZMod 2) where
  toFun z := (fun i => z ⟨i.val, by omega⟩, fun i => z ⟨k + i.val, by omega⟩)
  invFun xy i :=
    if hi : i.val < k then xy.fst ⟨i.val, hi⟩ else xy.snd ⟨i.val - k, by omega⟩
  left_inv z := by
    ext i
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      exact congrArg z (Fin.ext (show k + (i.val - k) = i.val by omega))
  right_inv xy := by
    rcases xy with ⟨x, y⟩
    apply Prod.ext
    · ext i
      simp [i.isLt]
    · ext i
      have hnot : ¬ (k + i.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg y (Fin.ext (show k + i.val - k = i.val by omega))

private theorem dotProduct_splitHalves {k : ℕ} (z w : Fin (2 * k) → ZMod 2) :
    dotProduct z w =
      dotProduct (splitHalvesEquiv k z).fst (splitHalvesEquiv k w).fst +
      dotProduct (splitHalvesEquiv k z).snd (splitHalvesEquiv k w).snd := by
  unfold dotProduct splitHalvesEquiv
  dsimp only [Equiv.coe_fn_mk]
  rw [fin_sum_split (by omega : k ≤ 2 * k)]
  congr 1
  have hk_sub : k = 2 * k - k := by omega
  rw [← Equiv.sum_comp (finCongr hk_sub)]
  rfl

/-- Every `maioranaMcFarland π g` is bent with explicit coordinate-swapped dual. -/
theorem isBent_and_dual_maioranaMcFarland {k : ℕ} (π : Equiv.Perm (Fin k → ZMod 2))
    (g : (Fin k → ZMod 2) → ZMod 2) :
    IsBent (maioranaMcFarland π g) ∧
    ∀ z : Fin (2 * k) → ZMod 2,
      bentDual (maioranaMcFarland π g) z =
        maioranaMcFarland π.symm (g ∘ π.symm)
          (fun i : Fin (2 * k) =>
            if h : i.val < k then z ⟨k + i.val, by omega⟩ else z ⟨i.val - k, by omega⟩) := by
  -- Step 1: Evaluate `boolWalshSum (maioranaMcFarland π g) z` by collapsing the `x` sum.
  have hwalsh : ∀ z : Fin (2 * k) → ZMod 2,
      boolWalshSum (maioranaMcFarland π g) z =
        (2 : ℤ) ^ k * zmod2Sign
          (dotProduct (fun i : Fin k => z ⟨k + i.val, by omega⟩)
            (π.symm (fun i : Fin k => z ⟨i.val, by omega⟩)) +
          g (π.symm (fun i : Fin k => z ⟨i.val, by omega⟩))) := fun z => by
    let α : Fin k → ZMod 2 := (splitHalvesEquiv k z).fst
    let β : Fin k → ZMod 2 := (splitHalvesEquiv k z).snd
    rw [boolWalshSum_eq_sum_sign, ← Equiv.sum_comp (splitHalvesEquiv k).symm,
      Fintype.sum_prod_type]
    have hterm : ∀ (x y : Fin k → ZMod 2),
        zmod2Sign (maioranaMcFarland π g ((splitHalvesEquiv k).symm (x, y)) +
          dotProduct ((splitHalvesEquiv k).symm (x, y)) z) =
        zmod2Sign (g y + dotProduct y β) * zmod2Sign (dotProduct x (π y + α)) := fun x y => by
      rw [dotProduct_splitHalves, (splitHalvesEquiv k).apply_symm_apply]
      have hmf : maioranaMcFarland π g ((splitHalvesEquiv k).symm (x, y)) =
          dotProduct x (π y) + g y := by
        unfold maioranaMcFarland
        have h1 : (fun i : Fin k => (splitHalvesEquiv k).symm (x, y) ⟨i.val, by omega⟩) = x :=
          congrArg Prod.fst ((splitHalvesEquiv k).apply_symm_apply (x, y))
        have h2 : (fun i : Fin k => (splitHalvesEquiv k).symm (x, y) ⟨k + i.val, by omega⟩) = y :=
          congrArg Prod.snd ((splitHalvesEquiv k).apply_symm_apply (x, y))
        rw [h1, h2]
      rw [hmf, ← zmod2Sign_add, dotProduct_add]
      congr 1
      change dotProduct x (π y) + g y + (dotProduct x α + dotProduct y β) =
        g y + dotProduct y β + (dotProduct x (π y) + dotProduct x α)
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin k → ZMod 2,
        (∑ x : Fin k → ZMod 2, zmod2Sign (g y + dotProduct y β) *
          zmod2Sign (dotProduct x (π y + α))) =
        if y = π.symm α then (2 : ℤ) ^ k * zmod2Sign (g y + dotProduct y β) else 0 := fun y => by
      rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
      by_cases hy : y = π.symm α
      · subst hy
        have h0 : π (π.symm α) + α = 0 := by
          rw [π.apply_symm_apply]
          exact zmod2_vec_add_self α
        rw [ite_eq_left h0, ite_eq_left rfl, mul_comm]
      · have hne : π y + α ≠ 0 := fun h0 => by
          apply hy
          have hπα : π y = α := funext fun i => zmod2_eq_of_add_eq_zero (congrFun h0 i)
          exact π.eq_symm_apply.mpr hπα
        rw [ite_eq_right hne, ite_eq_right hy, mul_zero]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    rw [dotProduct_comm _ β, add_comm (g _)]
    rfl
  -- Step 2: Deduce bentness and match the dual with the coordinate-swapped formula.
  constructor
  · intro z
    rw [hwalsh z, mul_pow, zmod2Sign_sq, mul_one, ← pow_mul, mul_comm k 2]
  · intro z
    unfold bentDual
    rw [hwalsh z]
    have hswap1 : (fun i : Fin k =>
        (fun j : Fin (2 * k) =>
          if h : j.val < k then z ⟨k + j.val, by omega⟩ else z ⟨j.val - k, by omega⟩)
          ⟨i.val, by omega⟩) =
        fun i : Fin k => z ⟨k + i.val, by omega⟩ := by
      ext i
      simp [i.isLt]
    have hswap2 : (fun i : Fin k =>
        (fun j : Fin (2 * k) =>
          if h : j.val < k then z ⟨k + j.val, by omega⟩ else z ⟨j.val - k, by omega⟩)
          ⟨k + i.val, by omega⟩) =
        fun i : Fin k => z ⟨i.val, by omega⟩ := by
      ext i
      have hnot : ¬ (k + i.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg z (Fin.ext (show k + i.val - k = i.val by omega))
    unfold maioranaMcFarland
    rw [hswap1, hswap2]
    dsimp only [Function.comp_apply]
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    rcases zmod2_eq_zero_or_one
      (dotProduct (fun i : Fin k => z ⟨k + i.val, by omega⟩)
          (π.symm (fun i : Fin k => z ⟨i.val, by omega⟩)) +
        g (π.symm (fun i : Fin k => z ⟨i.val, by omega⟩))) with h0 | h1
    · rw [h0, zmod2Sign_zero, mul_one, ite_eq_right]
      linarith only [h2pos]
    · rw [h1, zmod2Sign_one, mul_neg_one, ite_eq_left rfl]

/-- The Maiorana–McFarland parameterization `(π, g) ↦ maioranaMcFarland π g` is injective. -/
theorem maioranaMcFarland_injective (k : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin k → ZMod 2) × ((Fin k → ZMod 2) → ZMod 2) =>
      maioranaMcFarland p.fst p.snd) := by
  rintro ⟨π₁, g₁⟩ ⟨π₂, g₂⟩ heq
  have hg : g₁ = g₂ := by
    ext y
    have h0 := congrFun heq ((splitHalvesEquiv k).symm (0, y))
    have h1 : ∀ (π : Equiv.Perm (Fin k → ZMod 2)) (g : (Fin k → ZMod 2) → ZMod 2),
        maioranaMcFarland π g ((splitHalvesEquiv k).symm (0, y)) = g y := fun π g => by
      unfold maioranaMcFarland
      have ha : (fun i : Fin k => (splitHalvesEquiv k).symm (0, y) ⟨i.val, by omega⟩) = 0 :=
        congrArg Prod.fst ((splitHalvesEquiv k).apply_symm_apply (0, y))
      have hb : (fun i : Fin k => (splitHalvesEquiv k).symm (0, y) ⟨k + i.val, by omega⟩) = y :=
        congrArg Prod.snd ((splitHalvesEquiv k).apply_symm_apply (0, y))
      rw [ha, hb, zero_dotProduct, zero_add]
    simpa [h1] using h0
  subst hg
  have hπ : π₁ = π₂ := by
    ext y i
    have hi := congrFun heq ((splitHalvesEquiv k).symm (Pi.single i 1, y))
    have h1 : ∀ (π : Equiv.Perm (Fin k → ZMod 2)),
        maioranaMcFarland π g₁ ((splitHalvesEquiv k).symm (Pi.single i 1, y)) =
          π y i + g₁ y := fun π => by
      unfold maioranaMcFarland
      have ha : (fun j : Fin k => (splitHalvesEquiv k).symm (Pi.single i 1, y) ⟨j.val, by omega⟩) =
          Pi.single i 1 :=
        congrArg Prod.fst ((splitHalvesEquiv k).apply_symm_apply (Pi.single i 1, y))
      have hb : (fun j : Fin k => (splitHalvesEquiv k).symm (Pi.single i 1, y)
          ⟨k + j.val, by omega⟩) = y :=
        congrArg Prod.snd ((splitHalvesEquiv k).apply_symm_apply (Pi.single i 1, y))
      rw [ha, hb]
      simp [dotProduct, Pi.single_apply]
    dsimp only at hi
    rw [h1 π₁, h1 π₂] at hi
    simpa [zmod2_add_cancel_right] using congrArg (· + g₁ y) hi
  exact Prod.ext hπ rfl

/-! ### Exact degree attainment and asymptotic separation from quadratic bent functions -/

private def monomialOnFirst (k d : ℕ) (y : Fin k → ZMod 2) : ZMod 2 :=
  ∏ i ∈ univ.filter (fun i : Fin k => i.val < d), y i

/-- Every degree `d` with `2 ≤ d ≤ k` is attained by a bent function (and its dual). -/
theorem exists_isBent_boolAlgDeg_eq {k d : ℕ} (hd2 : 2 ≤ d) (hdk : d ≤ k) :
    ∃ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      IsBent f ∧ boolAlgDeg f = d ∧ boolAlgDeg (bentDual f) = d := by
  set f := maioranaMcFarland (Equiv.refl (Fin k → ZMod 2)) (monomialOnFirst k d)
  have hmf := isBent_and_dual_maioranaMcFarland (Equiv.refl (Fin k → ZMod 2)) (monomialOnFirst k d)
  set Dset : Finset (Fin (2 * k)) :=
    (univ.filter fun i : Fin k => i.val < d).image fun i => ⟨k + i.val, by omega⟩
  have hD_card : Dset.card = d := by
    rw [Finset.card_image_of_injective]
    · have hbij : (univ.filter fun i : Fin k => i.val < d).card = (range d).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact mem_range.mpr (mem_filter.mp hi).2
        · intro _ _ _ _ h'
          exact Fin.ext h'
        · intro m hm
          have hmlt := mem_range.mp hm
          exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hmlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    · exact fun _ _ h' => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h'))
  let Pset (i : Fin k) : Finset (Fin (2 * k)) := {⟨i.val, by omega⟩, ⟨k + i.val, by omega⟩}
  have hP_ne_D : ∀ i : Fin k, Pset i ≠ Dset := fun i hEq => by
    have hmem : (⟨i.val, by omega⟩ : Fin (2 * k)) ∈ Dset := hEq ▸ mem_insert_self _ _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have : k + j.val = i.val := congrArg Fin.val hj
    omega
  -- Express `f` explicitly in its ANF monomial basis to determine `boolAlgDeg f = d`.
  let c : Finset (Fin (2 * k)) → ZMod 2 := fun S =>
    (if S = Dset then 1 else 0) + ∑ i : Fin k, if S = Pset i then 1 else 0
  have hf_anf : ∀ z : Fin (2 * k) → ZMod 2,
      f z = ∑ S : Finset (Fin (2 * k)), c S * ∏ j ∈ S, z j := fun z => by
    have hD_prod : ∏ j ∈ Dset, z j =
        monomialOnFirst k d (fun i : Fin k => z ⟨k + i.val, by omega⟩) := by
      dsimp only [Dset, monomialOnFirst]
      exact Finset.prod_image fun _ _ _ _ h' => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h'))
    have hP_prod : ∀ i : Fin k, ∏ j ∈ Pset i, z j =
        z ⟨i.val, by omega⟩ * z ⟨k + i.val, by omega⟩ := fun i =>
      Finset.prod_pair (Fin.ne_of_val_ne (show i.val ≠ k + i.val by omega))
    have hsum_c : (∑ S : Finset (Fin (2 * k)), c S * ∏ j ∈ S, z j) =
        (∏ j ∈ Dset, z j) + ∑ i : Fin k, ∏ j ∈ Pset i, z j := by
      simp_rw [c, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => by simp
    rw [hsum_c, hD_prod]
    simp_rw [hP_prod]
    unfold f maioranaMcFarland dotProduct
    simp only [Equiv.refl_apply]
    rw [add_comm]
  have hdeg_f : boolAlgDeg f = d := by
    have hle : boolAlgDeg f ≤ d := by
      refine boolAlgDeg_le_of_sum_monomials f c ?_ hf_anf
      intro S hS
      have hneD : S ≠ Dset := fun h => Nat.not_lt.mpr (h ▸ hD_card.le) hS
      have hneP : ∀ i : Fin k, S ≠ Pset i := fun i h =>
        Nat.not_lt.mpr (((congrArg Finset.card h).trans_le Finset.card_le_two).trans hd2) hS
      simp [c, hneD, hneP]
    have hge : d ≤ boolAlgDeg f := by
      have hcoeffD : boolAnfCoeff f Dset = 1 := by
        rw [boolAnfCoeff_unique f c hf_anf Dset]
        have hne : ∀ i : Fin k, Dset ≠ Pset i := fun i h => hP_ne_D i h.symm
        simp [c, hne]
      have hmem : Dset ∈ univ.filter fun S : Finset (Fin (2 * k)) => boolAnfCoeff f S ≠ 0 :=
        mem_filter.mpr ⟨mem_univ _, hcoeffD.symm ▸ one_ne_zero⟩
      rw [← hD_card]
      exact Finset.le_sup (f := Finset.card) hmem
    exact le_antisymm hle hge
  -- Since `π = Equiv.refl _`, `bentDual f` is affinely equivalent to `f` via half-swapping.
  have hdual_aff : IsAffineEquiv (bentDual f) f := by
    let swapFn (z : Fin (2 * k) → ZMod 2) (i : Fin (2 * k)) : ZMod 2 :=
      if hi : i.val < k then z ⟨k + i.val, by omega⟩ else z ⟨i.val - k, by omega⟩
    have hswap_inv : ∀ z : Fin (2 * k) → ZMod 2, swapFn (swapFn z) = z := fun z => by
      ext i
      by_cases hi : i.val < k
      · have hnot : ¬ (k + i.val < k) := by omega
        simp only [swapFn, hi, hnot, ↓reduceDIte]
        exact congrArg z (Fin.ext (show k + i.val - k = i.val by omega))
      · have hlt : i.val - k < k := by omega
        simp only [swapFn, hi, hlt, ↓reduceDIte]
        exact congrArg z (Fin.ext (show k + (i.val - k) = i.val by omega))
    let swapL : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) :=
      { toFun := swapFn
        invFun := swapFn
        map_add' := fun _ _ => funext fun i => by by_cases hi : i.val < k <;> simp [swapFn, hi]
        map_smul' := fun _ _ => funext fun i => by by_cases hi : i.val < k <;> simp [swapFn, hi]
        left_inv := hswap_inv
        right_inv := hswap_inv }
    refine ⟨swapL, 0, fun z => ?_⟩
    simpa [swapL, swapFn, f] using hmf.2 z
  exact ⟨f, hmf.1, hdeg_f, (boolAlgDeg_eq_of_isAffineEquiv hdual_aff).trans hdeg_f⟩

private theorem pow_le_factorial_two_mul (m : ℕ) : m ^ m ≤ (2 * m).factorial := by
  have haux : ∀ t : ℕ, m ^ t ≤ (m + t).factorial := fun t => by
    induction t with
    | zero =>
      simp only [pow_zero, add_zero]
      exact Nat.factorial_pos m
    | succ t ih =>
      have hm1 : m + (t + 1) = (m + t) + 1 := by omega
      rw [pow_succ, hm1, Nat.factorial_succ, mul_comm (m + t + 1)]
      exact Nat.mul_le_mul ih (by omega)
  simpa [two_mul] using haux m

private theorem two_mul_sq_lt_mul_two_pow {k : ℕ} (hk : 4 ≤ k) :
    2 * k ^ 2 + k + 1 < (k + 1) * 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hpow]
    have h2ge : 8 ≤ 2 ^ (k - 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : 2 * k ^ 2 + 14 ≥ 3 * k := by
      have hk2 : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk
      rw [sq]
      omega
    have hmul : (k + 1 + 1) * (2 * 2 ^ (k - 1)) =
        2 * ((k + 1) * 2 ^ (k - 1)) + 2 * 2 ^ (k - 1) := by ring
    have hlhs : 2 * (k + 1) ^ 2 + (k + 1) + 1 = 2 * k ^ 2 + 5 * k + 4 := by ring
    omega

/-- For every `k ≥ 3`, the Maiorana–McFarland family strictly outnumbers all quadratic bent
functions on `2 * k` bits. -/
theorem card_quadratic_bent_lt_card_isBent {k : ℕ} (hk : 3 ≤ k) :
    (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ IsBent f).card <
    (2 ^ k).factorial * 2 ^ (2 ^ k) ∧
    (2 ^ k).factorial * 2 ^ (2 ^ k) ≤
      (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 => IsBent f).card := by
  constructor
  · have hle_rm2 : (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ IsBent f).card ≤
        2 ^ (2 * k ^ 2 + k + 1) := by
      have hsub : (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
          boolAlgDeg f ≤ 2 ∧ IsBent f).card ≤
          (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).card :=
        Finset.card_le_card fun f hf =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩
      rw [card_boolAlgDeg_le_two (2 * k)] at hsub
      have hch : (2 * k).choose 2 = k * (2 * k - 1) := by
        have h := Nat.choose_succ_right_eq (2 * k) 1
        simp only [Nat.choose_one_right] at h
        have h2 : (2 * k).choose 2 * 2 = k * (2 * k - 1) * 2 := by
          calc (2 * k).choose 2 * 2 = 2 * k * (2 * k - 1) := h
            _ = k * (2 * k - 1) * 2 := by ring
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) h2
      have hexp : 1 + 2 * k + (2 * k).choose 2 = 2 * k ^ 2 + k + 1 := by
        rw [hch]
        have h2k : 1 ≤ 2 * k := by omega
        zify [h2k]
        ring
      rwa [hexp] at hsub
    refine lt_of_le_of_lt hle_rm2 ?_
    by_cases hk3 : k = 3
    · subst hk3
      norm_num [Nat.factorial]
    · have hk4 : 4 ≤ k := by omega
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hfact : 2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial := by
        rw [h2k, pow_mul]
        exact pow_le_factorial_two_mul (2 ^ (k - 1))
      have hprod : 2 ^ ((k + 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial * 2 ^ (2 ^ k) := by
        have hk1 : 1 ≤ k := by omega
        have hexp : (k + 1) * 2 ^ (k - 1) = (k - 1) * 2 ^ (k - 1) + 2 ^ k := by
          rw [h2k]
          zify [hk1]
          ring
        rw [hexp, pow_add]
        exact Nat.mul_le_mul_right _ hfact
      exact lt_of_lt_of_le
        (Nat.pow_lt_pow_right (by omega : 1 < 2) (two_mul_sq_lt_mul_two_pow hk4)) hprod
  · let Φ : Equiv.Perm (Fin k → ZMod 2) × ((Fin k → ZMod 2) → ZMod 2) →
        ((Fin (2 * k) → ZMod 2) → ZMod 2) :=
      fun p => maioranaMcFarland p.fst p.snd
    have himg : (univ.image Φ) ⊆
        univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 => IsBent f := by
      intro f hf
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
      exact mem_filter.mpr ⟨mem_univ _, (isBent_and_dual_maioranaMcFarland p.fst p.snd).1⟩
    have hcard_img : (univ.image Φ).card = (2 ^ k).factorial * 2 ^ (2 ^ k) := by
      rw [Finset.card_image_of_injective _ (maioranaMcFarland_injective k), Finset.card_univ,
        Fintype.card_prod, Fintype.card_perm, Fintype.card_pi, Fintype.card_pi]
      simp [Fintype.card_pi]
    rw [← hcard_img]
    exact Finset.card_le_card himg

end

end Cslib.BooleanAnalysis.DicksonBent
