/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, ANF Möbius Inversion, Walsh Transform, and Polar Form

This module establishes the shared zero-`Real` algebraic foundations for quadratic Boolean functions
(`RM(2, n)`), bent functions, and first-order Reed–Muller covering radii:

* Boolean Möbius (algebraic normal form, ANF) coefficients `boolAnfCoeff` and exact algebraic
  degree `boolAlgDeg`;
* Hamming weight `boolHammingWeight` and unnormalized integer Walsh–Hadamard transform
  `boolWalshSum`;
* affine equivalence `IsAffineEquiv`, bentness `IsBent` (with computable `Decidable` instance),
  the quadratic polar form `quadPolarForm`, and its symplectic radical `polarRadical`;
* admissible Dickson triples `ValidDicksonTriple` and canonical normal forms `dicksonNormalForm`.

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.boolAnfCoeff`
* `Cslib.BooleanAnalysis.DicksonBent.boolAlgDeg`
* `Cslib.BooleanAnalysis.DicksonBent.boolHammingWeight`
* `Cslib.BooleanAnalysis.DicksonBent.boolWalshSum`
* `Cslib.BooleanAnalysis.DicksonBent.IsAffineEquiv`
* `Cslib.BooleanAnalysis.DicksonBent.IsBent`
* `Cslib.BooleanAnalysis.DicksonBent.quadPolarForm`
* `Cslib.BooleanAnalysis.DicksonBent.polarRadical`
* `Cslib.BooleanAnalysis.DicksonBent.ValidDicksonTriple`
* `Cslib.BooleanAnalysis.DicksonBent.dicksonNormalForm`

## Implementation notes

* All Walsh–Hadamard quantities are kept in `ℤ` (via the signed indicator `zmod2Sign`) rather than
  `ℝ`, preserving `assert_not_exists Real` and computable decidability of `IsBent`.
* `ValidDicksonTriple` is modeled as a `Prop`-valued `structure` with named fields `rank_le` and
  `const_zero_of_linear`, avoiding positional projection chains in downstream proofs.
* Shared `ZMod 2`, Walsh, ANF, and polar-form lemmas used across sibling modules in
  `DicksonSloaneBerlekampAndBent/` are public, while single-file helpers stay `private`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Algebraic normal form degree, Hamming weight, Walsh transform, and affine equivalence -/

/-- Boolean Möbius (ANF) coefficient `∑_{x ⊆ S} f(x) ∈ ZMod 2` of `f` at monomial `S`. -/
@[expose] def boolAnfCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) : ZMod 2 :=
  ∑ x ∈ univ.filter (fun x : Fin n → ZMod 2 => ∀ i : Fin n, x i ≠ 0 → i ∈ S), f x

/-- Exact algebraic (multilinear `𝔽₂`) degree `max {#S | boolAnfCoeff f S ≠ 0}` (`0` for
constants). -/
@[expose] def boolAlgDeg {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  (univ.filter fun S : Finset (Fin n) => boolAnfCoeff f S ≠ 0).sup Finset.card

/-- Hamming weight `#{x : Fin n → ZMod 2 | f x ≠ 0}` of a Boolean function `f`. -/
@[expose] def boolHammingWeight {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  (univ.filter fun x : Fin n → ZMod 2 => f x ≠ 0).card

/-- Unnormalized integer Walsh–Hadamard sum `∑ x, (-1) ^ (f x + x ⬝ᵥ α)`. -/
@[expose] def boolWalshSum {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, if f x + dotProduct x α = 0 then (1 : ℤ) else -1

/-- Affine equivalence of Boolean functions under `GL_n(𝔽₂) ⋉ 𝔽₂ⁿ`. -/
@[expose] def IsAffineEquiv {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2),
    ∀ x : Fin n → ZMod 2, f x = g (L x + b)

/-- A Boolean function on `n` bits is bent if `(boolWalshSum f α) ^ 2 = 2 ^ n` for every `α`. -/
@[expose] def IsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 = (2 : ℤ) ^ n

instance instDecidableIsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Decidable (IsBent f) :=
  inferInstanceAs (Decidable (∀ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 = (2 : ℤ) ^ n))

/-- Polar symmetric difference `f(u + v) + f(u) + f(v) + f(0)`; alternating `𝔽₂`-bilinear when
`boolAlgDeg f ≤ 2`. -/
@[expose] def quadPolarForm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) : ZMod 2 :=
  f (u + v) + f u + f v + f 0

/-! ### `ZMod 2` sign algebra and Walsh–Hadamard identities -/

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, zmod2_add_self, zero_add]

private theorem zmod2_add_cancel_right (a b : ZMod 2) : a + b + b = a := by
  rw [add_assoc, zmod2_add_self, add_zero]

private theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h' := congrArg (· + b) h
  simpa [zmod2_add_cancel_right] using h'

private theorem zmod2_vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i => zmod2_add_self (x i)

private theorem card_univ_fin_zmod2 (n : ℕ) :
    (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
  simp [Fintype.card_pi]

/-- Signed integer indicator `(-1) ^ a` (`1` for `0`, `-1` for `1`) of `a : ZMod 2`. -/
@[expose] def zmod2Sign (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

theorem zmod2Sign_one : zmod2Sign 1 = -1 := rfl

theorem zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod2Sign_sq (a : ZMod 2) : zmod2Sign a ^ 2 = 1 := by
  fin_cases a <;> rfl

theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, g i) = ∏ i ∈ s, zmod2Sign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Sign_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

private theorem two_pow_eq_two_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m = 2 * 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ k => simp [pow_succ, mul_comm]

private theorem two_pow_int_eq_two_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
  exact_mod_cast two_pow_eq_two_mul_pred hm

theorem even_of_sq_eq_two_pow {m n : ℕ} (h : m ^ 2 = 2 ^ n) : Even n := by
  have hf := congrArg (fun k : ℕ => k.factorization 2) h
  have hfac : (2 ^ n).factorization 2 = n := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfac] at hf
  exact ⟨m.factorization 2, by omega⟩

theorem boolWalshSum_eq_sum_sign {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) :
    boolWalshSum f α = ∑ x : Fin n → ZMod 2, zmod2Sign (f x + dotProduct x α) := rfl

theorem boolWalshSum_zero_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolWalshSum f 0 = (2 : ℤ) ^ n - 2 * (boolHammingWeight f : ℤ) := by
  have hsum : boolWalshSum f 0 =
      ∑ x : Fin n → ZMod 2, ((1 : ℤ) - 2 * if f x ≠ 0 then 1 else 0) := by
    rw [boolWalshSum]
    refine sum_congr rfl fun x _ => ?_
    simp only [dotProduct_zero, add_zero]
    by_cases hx : f x = 0 <;> simp [hx]
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_boole,
    card_univ_fin_zmod2, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem boolHammingWeight_eq_sub_iff_walsh_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (f : (Fin n → ZMod 2) → ZMod 2) :
    boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (d - 1) ↔
      boolWalshSum f 0 = (2 : ℤ) ^ d := by
  have hw := boolWalshSum_zero_eq f
  have h2n := two_pow_int_eq_two_mul_pred hn
  have h2d := two_pow_int_eq_two_mul_pred hd
  have hle : 2 ^ (d - 1) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · intro hwt
    rw [hw, hwt, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h2n, h2d]
    ring
  · intro hws
    zify [hle]
    linarith only [hw, hws, h2n, h2d]

theorem boolHammingWeight_eq_add_iff_walsh_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (d - 1) ↔
      boolWalshSum f 0 = -((2 : ℤ) ^ d) := by
  have hw := boolWalshSum_zero_eq f
  have h2n := two_pow_int_eq_two_mul_pred hn
  have h2d := two_pow_int_eq_two_mul_pred hd
  constructor
  · intro hwt
    rw [hw, hwt, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h2n, h2d]
    ring
  · intro hws
    zify
    linarith only [hw, hws, h2n, h2d]

theorem fin_sum_split {n : ℕ} {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : m ≤ n)
    (g : Fin n → α) :
    (∑ j : Fin n, g j) =
      (∑ j : Fin m, g ⟨j.val, by omega⟩) +
      (∑ k : Fin (n - m), g ⟨m + k.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hm)), Fin.sum_univ_add]
  rfl

theorem fin_sum_two_mul {α : Type*} [AddCommMonoid α] (h : ℕ)
    (g : Fin (2 * h) → α) :
    (∑ j : Fin (2 * h), g j) =
      ∑ i : Fin h, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Equiv.sum_comp (finCongr (Nat.mul_succ 2 h).symm),
      Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_castSucc]
    exact congrArg (· + _) (ih fun j => g ⟨j.val, by omega⟩)

theorem fin_fun_ext_shift {n : ℕ} {α : Type*} {k : ℕ} (hk : k ≤ n) {f g : Fin n → α}
    (hhead : ∀ i : Fin n, i.val < k → f i = g i)
    (htail : (fun j : Fin (n - k) => f ⟨j.val + k, by omega⟩) =
      (fun j : Fin (n - k) => g ⟨j.val + k, by omega⟩)) : f = g := by
  ext i
  by_cases hi : i.val < k
  · exact hhead i hi
  · have hidx : (⟨i.val - k + k, by omega⟩ : Fin n) = i :=
      Fin.ext (show i.val - k + k = i.val by omega)
    simpa [hidx] using congrFun htail ⟨i.val - k, by omega⟩

theorem sum_zmod2Sign_dotProduct {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct x v)) = if v = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [zmod2Sign_zero, Fintype.card_pi]
  · rw [ite_eq_right hv]
    -- Pick a nonzero coordinate of `v`; shifting by its basis vector negates every summand.
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hvi : v i = 1 := (zmod2_eq_zero_or_one (v i)).resolve_left hi
    let e : Fin n → ZMod 2 := fun j => if j = i then 1 else 0
    have hev : dotProduct e v = 1 := by simp [dotProduct, e, hvi]
    have hneg : ∀ x : Fin n → ZMod 2,
        zmod2Sign (dotProduct (x + e) v) = -zmod2Sign (dotProduct x v) := fun x => by
      rw [add_dotProduct, hev, zmod2Sign_add, zmod2Sign_one, mul_neg_one]
    have hshift : (∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct (x + e) v)) =
        ∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct x v) :=
      Equiv.sum_comp (Equiv.addRight e) fun x => zmod2Sign (dotProduct x v)
    simp_rw [hneg, Finset.sum_neg_distrib] at hshift
    linarith only [hshift]

theorem sum_boolWalshSum_sq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2) = (2 : ℤ) ^ (2 * n) := by
  -- Expand each squared Walsh coefficient into a double sum and swap the character sum inside.
  have h1 : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ^ 2 =
        ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          zmod2Sign (f x + f y) * zmod2Sign (dotProduct (x + y) α) := fun α => by
    sum_ring [boolWalshSum_eq_sum_sign, add_dotProduct, zmod2Sign_add]
  simp_rw [h1]
  rw [Finset.sum_comm]
  -- Orthogonality of linear characters collapses the inner sum to `2 ^ n` on the diagonal `y = x`.
  have h2 : ∀ x : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          zmod2Sign (f x + f y) * zmod2Sign (dotProduct (x + y) α)) = (2 : ℤ) ^ n := fun x => by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin n → ZMod 2,
        (∑ α : Fin n → ZMod 2, zmod2Sign (f x + f y) * zmod2Sign (dotProduct (x + y) α)) =
          if y = x then (2 : ℤ) ^ n else 0 := fun y => by
      rw [← Finset.mul_sum]
      have hcomm : (∑ α : Fin n → ZMod 2, zmod2Sign (dotProduct (x + y) α)) =
          ∑ α : Fin n → ZMod 2, zmod2Sign (dotProduct α (x + y)) :=
        sum_congr rfl fun α _ => by rw [dotProduct_comm]
      rw [hcomm, sum_zmod2Sign_dotProduct]
      by_cases hyx : y = x
      · subst y
        rw [ite_eq_left (zmod2_vec_add_self x), ite_eq_left rfl, zmod2_add_self,
          zmod2Sign_zero, one_mul]
      · have hxne : x + y ≠ 0 := fun h =>
          hyx (funext fun i => (zmod2_eq_of_add_eq_zero (congrFun h i)).symm)
        rw [ite_eq_right hxne, ite_eq_right hyx, mul_zero]
    simp_rw [hinner]
    simp
  simp_rw [h2]
  rw [Finset.sum_const, card_univ_fin_zmod2, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_add, two_mul]

theorem walsh_inversion {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α * zmod2Sign (dotProduct x α)) =
      (2 : ℤ) ^ n * zmod2Sign (f x) := by
  have h1 : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α * zmod2Sign (dotProduct x α) =
        ∑ y : Fin n → ZMod 2, zmod2Sign (f y) * zmod2Sign (dotProduct α (y + x)) := fun α => by
    sum_ring [boolWalshSum_eq_sum_sign, dotProduct_comm α, add_dotProduct, zmod2Sign_add]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, zmod2Sign (f y) * zmod2Sign (dotProduct α (y + x))) =
        if y = x then (2 : ℤ) ^ n * zmod2Sign (f x) else 0 := fun y => by
    rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
    by_cases hyx : y = x
    · subst y
      rw [ite_eq_left (zmod2_vec_add_self x), ite_eq_left rfl, mul_comm]
    · have hne : y + x ≠ 0 := fun h =>
        hyx (funext fun i => zmod2_eq_of_add_eq_zero (congrFun h i))
      rw [ite_eq_right hne, ite_eq_right hyx, mul_zero]
  simp_rw [h2]
  simp

/-! ### ANF Möbius inversion and algebraic degree bounds -/

/-- Support `{i | x i ≠ 0}` of a binary vector `x : Fin n → ZMod 2`. -/
@[expose] def vecSupp {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

/-- Indicator vector in `Fin n → ZMod 2` of a coordinate subset `S : Finset (Fin n)`. -/
@[expose] def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

theorem vecSupp_indVec {n : ℕ} (S : Finset (Fin n)) :
    vecSupp (indVec S) = S := by
  ext i
  simp [vecSupp, indVec]

private theorem indVec_vecSupp {n : ℕ} (x : Fin n → ZMod 2) :
    indVec (vecSupp x) = x := by
  ext i
  simp only [indVec, vecSupp, mem_filter, mem_univ, true_and]
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]

private def vecSuppEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun := vecSupp
  invFun := indVec
  left_inv := indVec_vecSupp
  right_inv := vecSupp_indVec

theorem vecSupp_injective {n : ℕ} : Function.Injective (@vecSupp n) :=
  (vecSuppEquiv n).injective

theorem prod_eq_ite_subset {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    (∏ i ∈ S, x i) = if S ⊆ vecSupp x then (1 : ZMod 2) else 0 := by
  by_cases hS : S ⊆ vecSupp x
  · rw [ite_eq_left hS]
    refine Finset.prod_eq_one fun i hi => ?_
    exact (zmod2_eq_zero_or_one (x i)).resolve_left (mem_filter.mp (hS hi)).2
  · rw [ite_eq_right hS]
    obtain ⟨i, hiS, hni⟩ := Finset.not_subset.mp hS
    have hxi : x i = 0 := by
      simp only [vecSupp, mem_filter, mem_univ, true_and, not_not] at hni
      exact hni
    exact Finset.prod_eq_zero hiS hxi

private theorem boolAnfCoeff_eq_sum_powerset {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) :
    boolAnfCoeff f S = ∑ T ∈ S.powerset, f (indVec T) := by
  unfold boolAnfCoeff
  refine Finset.sum_nbij vecSupp ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_powerset]
    intro i hi
    exact (mem_filter.mp hx).2 i (mem_filter.mp hi).2
  · intro x _ y _ h
    exact vecSupp_injective h
  · intro T hT
    refine ⟨indVec T, ?_, vecSupp_indVec T⟩
    rw [Finset.mem_coe, mem_filter]
    refine ⟨mem_univ _, fun i hi => ?_⟩
    have hiT : i ∈ T := by
      by_contra h
      exact hi (by simp [indVec, h])
    exact (mem_powerset.mp (Finset.mem_coe.mp hT)) hiT
  · intro x _
    rw [indVec_vecSupp]

private theorem sum_one_between_zmod2 {n : ℕ} (A B : Finset (Fin n)) :
    (∑ _S ∈ univ.filter (fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B), (1 : ZMod 2)) =
      if A = B then 1 else 0 := by
  by_cases hAB : A = B
  · subst hAB
    have hsing : univ.filter (fun T : Finset (Fin n) => A ⊆ T ∧ T ⊆ A) = {A} := by
      ext T
      simp [Finset.Subset.antisymm_iff, and_comm]
    rw [ite_eq_left rfl, hsing, Finset.sum_singleton]
  · rw [ite_eq_right hAB]
    by_cases hsub : A ⊆ B
    · -- Intervals `[A, B]` biject with `(B \ A).powerset`, giving even cardinality `2 ^ |B \ A|`.
      have hbij : (univ.filter (fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B)).card =
          (B \ A).powerset.card := by
        refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
        · intro S hS
          rw [mem_powerset]
          exact Finset.sdiff_subset_sdiff (mem_filter.mp hS).2.2 Subset.rfl
        · intro S₁ hS₁ S₂ hS₂ h
          rw [← Finset.union_sdiff_of_subset (mem_filter.mp hS₁).2.1,
            ← Finset.union_sdiff_of_subset (mem_filter.mp hS₂).2.1, h]
        · intro T hT
          have hTB : T ⊆ B \ A := mem_powerset.mp hT
          refine ⟨A ∪ T, ?_, ?_⟩
          · rw [mem_filter]
            exact ⟨mem_univ _, Finset.subset_union_left,
              Finset.union_subset hsub (hTB.trans Finset.sdiff_subset)⟩
          · ext i
            simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨h1 | h2, hna⟩
              · exact absurd h1 hna
              · exact h2
            · intro hiT
              exact ⟨Or.inr hiT, (mem_sdiff.mp (hTB hiT)).2⟩
      have hne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr fun h => hAB (Subset.antisymm hsub h)
      have hpos : 0 < (B \ A).card := Finset.card_pos.mpr hne
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hbij, Finset.card_powerset,
        Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_pow (Nat.ne_of_gt hpos)]
    · have hemp : univ.filter (fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S _ h
        exact hsub (h.1.trans h.2)
      rw [hemp, Finset.sum_empty]

theorem anf_expansion {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    f x = ∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i := by
  -- Restrict the sum to subsets of `vecSupp x`, expand `boolAnfCoeff`, and swap sums.
  have h1 : (∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i) =
      ∑ S ∈ (vecSupp x).powerset, ∑ T ∈ S.powerset, f (indVec T) := by
    simp_rw [prod_eq_ite_subset, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      boolAnfCoeff_eq_sum_powerset]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp [mem_powerset]
  rw [h1]
  have h2 : (∑ S ∈ (vecSupp x).powerset, ∑ T ∈ S.powerset, f (indVec T)) =
      ∑ T ∈ (vecSupp x).powerset,
        f (indVec T) *
          ∑ _S ∈ univ.filter (fun S : Finset (Fin n) => T ⊆ S ∧ S ⊆ vecSupp x), (1 : ZMod 2) := by
    have hsplit : ∀ S ∈ (vecSupp x).powerset,
        (∑ T ∈ S.powerset, f (indVec T)) =
          ∑ T ∈ (vecSupp x).powerset, if T ⊆ S then f (indVec T) else 0 := fun S hS => by
      rw [← Finset.sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨h.trans (mem_powerset.mp hS), h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => (mul_one _).symm
    ext S
    simp [mem_powerset, and_comm]
  rw [h2]
  simp_rw [sum_one_between_zmod2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [indVec_vecSupp]

theorem boolAnfCoeff_unique {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : Finset (Fin n) → ZMod 2)
    (hf : ∀ x : Fin n → ZMod 2, f x = ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i)
    (S : Finset (Fin n)) :
    boolAnfCoeff f S = c S := by
  rw [boolAnfCoeff_eq_sum_powerset]
  simp_rw [hf, prod_eq_ite_subset, vecSupp_indVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  have hterm : ∀ U : Finset (Fin n),
      (∑ T ∈ S.powerset, if U ⊆ T then c U else 0) = if U = S then c U else 0 := fun U => by
    rw [← Finset.sum_filter]
    have hfilt : S.powerset.filter (fun T => U ⊆ T) =
        univ.filter (fun T : Finset (Fin n) => U ⊆ T ∧ T ⊆ S) := by
      ext T
      simp [mem_powerset, and_comm]
    rw [hfilt]
    have hsum : (∑ _T ∈ univ.filter (fun T : Finset (Fin n) => U ⊆ T ∧ T ⊆ S), c U) =
        c U * ∑ _T ∈ univ.filter (fun T : Finset (Fin n) => U ⊆ T ∧ T ⊆ S), (1 : ZMod 2) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => (mul_one _).symm
    rw [hsum, sum_one_between_zmod2]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

private theorem boolAnfCoeff_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) :
    boolAnfCoeff (f + g) S = boolAnfCoeff f S + boolAnfCoeff g S := by
  simp [boolAnfCoeff, Finset.sum_add_distrib]

theorem boolAlgDeg_le_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (d : ℕ) :
    boolAlgDeg f ≤ d ↔ ∀ S : Finset (Fin n), d < S.card → boolAnfCoeff f S = 0 := by
  unfold boolAlgDeg
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hS
    by_contra hne
    have hle := h S (mem_filter.mpr ⟨mem_univ _, hne⟩)
    omega
  · intro h S hS
    have hne := (mem_filter.mp hS).2
    by_contra hgt
    exact hne (h S (by omega))

theorem boolAlgDeg_le_of_sum_monomials {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : Finset (Fin n) → ZMod 2)
    (hc : ∀ S : Finset (Fin n), d < S.card → c S = 0)
    (hf : ∀ x : Fin n → ZMod 2, f x = ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i) :
    boolAlgDeg f ≤ d := by
  rw [boolAlgDeg_le_iff]
  intro S hS
  rw [boolAnfCoeff_unique f c hf S]
  exact hc S hS

theorem boolAlgDeg_add_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (f + g) ≤ max (boolAlgDeg f) (boolAlgDeg g) := by
  rw [boolAlgDeg_le_iff]
  intro S hS
  rw [boolAnfCoeff_add,
    (boolAlgDeg_le_iff f _).mp (le_max_left _ _) S hS,
    (boolAlgDeg_le_iff g _).mp (le_max_right _ _) S hS, add_zero]

private theorem boolAnfCoeff_monomial {n : ℕ} (T S : Finset (Fin n)) :
    boolAnfCoeff (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) S = if S = T then 1 else 0 :=
  boolAnfCoeff_unique (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i)
    (fun U => if U = T then 1 else 0) (fun x => by simp) S

private theorem boolAlgDeg_monomial {n : ℕ} (T : Finset (Fin n)) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) = T.card := by
  unfold boolAlgDeg
  have hfilt : (univ.filter fun S : Finset (Fin n) =>
      boolAnfCoeff (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) S ≠ 0) = {T} := by
    ext S
    simp [boolAnfCoeff_monomial]
  rw [hfilt, Finset.sup_singleton]

theorem boolAlgDeg_coord_le_one {n : ℕ} (i : Fin n) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => x i) ≤ 1 := by
  have h : (fun x : Fin n → ZMod 2 => x i) = fun x => ∏ j ∈ ({i} : Finset (Fin n)), x j :=
    funext fun x => (Finset.prod_singleton _ _).symm
  rw [h, boolAlgDeg_monomial]
  simp

theorem boolAlgDeg_const {n : ℕ} (c : ZMod 2) :
    boolAlgDeg (fun _ : Fin n → ZMod 2 => c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine boolAlgDeg_le_of_sum_monomials _ (fun S => if S = ∅ then c else 0) ?_ ?_
  · intro S hS
    rw [ite_eq_right]
    rintro rfl
    simp at hS
  · intro x
    simp

theorem boolAlgDeg_mul_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (fun x => f x * g x) ≤ boolAlgDeg f + boolAlgDeg g := by
  -- Product of two monomials over `𝔽₂` is the monomial on the union of their variable sets.
  have hprod : ∀ (S T : Finset (Fin n)) (x : Fin n → ZMod 2),
      (∏ i ∈ S, x i) * (∏ i ∈ T, x i) = ∏ i ∈ S ∪ T, x i := fun S T x => by
    simp_rw [prod_eq_ite_subset]
    by_cases hS : S ⊆ vecSupp x <;> by_cases hT : T ⊆ vecSupp x
    · rw [ite_eq_left hS, ite_eq_left hT, one_mul, ite_eq_left (Finset.union_subset hS hT)]
    · rw [ite_eq_left hS, ite_eq_right hT, mul_zero,
        ite_eq_right (fun h => hT (Finset.subset_union_right.trans h))]
    · rw [ite_eq_right hS, zero_mul,
        ite_eq_right (fun h => hS (Finset.subset_union_left.trans h))]
    · rw [ite_eq_right hS, zero_mul,
        ite_eq_right (fun h => hS (Finset.subset_union_left.trans h))]
  let c : Finset (Fin n) → ZMod 2 := fun U =>
    ∑ p ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter (fun p => p.fst ∪ p.snd = U),
      boolAnfCoeff f p.fst * boolAnfCoeff g p.snd
  refine boolAlgDeg_le_of_sum_monomials _ c ?_ ?_
  · intro U hU
    refine Finset.sum_eq_zero fun p hp => ?_
    have hcard : U.card ≤ p.fst.card + p.snd.card := by
      rw [← (mem_filter.mp hp).2]
      exact Finset.card_union_le p.fst p.snd
    by_cases h1 : boolAlgDeg f < p.fst.card
    · rw [(boolAlgDeg_le_iff f _).mp le_rfl p.fst h1, zero_mul]
    · have h2 : boolAlgDeg g < p.snd.card := by omega
      rw [(boolAlgDeg_le_iff g _).mp le_rfl p.snd h2, mul_zero]
  · intro x
    calc f x * g x
        = (∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i) *
            (∑ T : Finset (Fin n), boolAnfCoeff g T * ∏ i ∈ T, x i) := by
          rw [← anf_expansion f x, ← anf_expansion g x]
      _ = ∑ p : Finset (Fin n) × Finset (Fin n),
            (boolAnfCoeff f p.fst * boolAnfCoeff g p.snd) * ∏ i ∈ p.fst ∪ p.snd, x i := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine sum_congr rfl fun p _ => ?_
          rw [← hprod p.fst p.snd x]
          ring
      _ = ∑ U : Finset (Fin n),
            ∑ p ∈ univ.filter (fun p : Finset (Fin n) × Finset (Fin n) => p.fst ∪ p.snd = U),
              (boolAnfCoeff f p.fst * boolAnfCoeff g p.snd) * ∏ i ∈ U, x i := by
          rw [← Finset.sum_fiberwise (univ : Finset (Finset (Fin n) × Finset (Fin n)))
            (fun p => p.fst ∪ p.snd)]
          refine sum_congr rfl fun U _ => sum_congr rfl fun p hp => ?_
          rw [(mem_filter.mp hp).2]
      _ = ∑ U : Finset (Fin n), c U * ∏ i ∈ U, x i := by
          refine sum_congr rfl fun U _ => ?_
          rw [Finset.sum_mul]

theorem boolAlgDeg_affine_le {n m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    boolAlgDeg (fun x => f (L x + b)) ≤ boolAlgDeg f := by
  -- Step 1: Each affine coordinate `x ↦ L x j + b j` has algebraic degree at most `1`.
  have hcoord : ∀ j : Fin m, boolAlgDeg (fun x : Fin n → ZMod 2 => L x j + b j) ≤ 1 := fun j => by
    let a : Fin n → ZMod 2 := fun i => L (Pi.single i 1) j
    have hlin : ∀ x : Fin n → ZMod 2,
        L x j + b j = b j + ∑ i : Fin n, a i * x i := fun x => by
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, a]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun i _ => mul_comm _ _
    refine boolAlgDeg_le_of_sum_monomials _
      (fun S => if S = ∅ then b j else ∑ i : Fin n, if S = {i} then a i else 0) ?_ ?_
    · intro S hS
      have hne : S ≠ ∅ := by
        rintro rfl
        simp at hS
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]
      rintro rfl
      simp at hS
    · intro x
      rw [hlin x]
      have hsplit : (∑ S : Finset (Fin n),
          (if S = ∅ then b j else ∑ i : Fin n, if S = {i} then a i else 0) * ∏ k ∈ S, x k) =
          b j + ∑ S : Finset (Fin n),
            (∑ i : Fin n, if S = {i} then a i else 0) * ∏ k ∈ S, x k := by
        have h0 : (∑ S : Finset (Fin n),
            (if S = ∅ then b j else (0 : ZMod 2)) * ∏ k ∈ S, x k) = b j := by simp
        rw [← h0, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun S _ => ?_
        by_cases hS : S = ∅
        · subst hS
          have hsing : ∀ i : Fin n, (∅ : Finset (Fin n)) ≠ {i} := fun i h =>
            (Finset.singleton_nonempty i).ne_empty h.symm
          simp [hsing]
        · simp [hS]
      rw [hsplit]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp
  -- Step 2: Pull back each monomial of degree `|S|` and sum over monomials of degree `≤ deg f`.
  have hprod : ∀ S : Finset (Fin m),
      boolAlgDeg (fun x : Fin n → ZMod 2 => ∏ j ∈ S, (L x + b) j) ≤ S.card := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [boolAlgDeg_const]
    | @insert j S hj ih =>
      simp_rw [Finset.prod_insert hj]
      calc boolAlgDeg (fun x => (L x + b) j * ∏ k ∈ S, (L x + b) k)
          ≤ boolAlgDeg (fun x => (L x + b) j) + boolAlgDeg (fun x => ∏ k ∈ S, (L x + b) k) :=
            boolAlgDeg_mul_le _ _
        _ ≤ 1 + S.card := Nat.add_le_add (hcoord j) ih
        _ = (insert j S).card := by rw [Finset.card_insert_of_notMem hj, add_comm]
  have hsum : ∀ (𝒜 : Finset (Finset (Fin m))),
      (∀ S ∈ 𝒜, S.card ≤ boolAlgDeg f) →
      boolAlgDeg (fun x : Fin n → ZMod 2 =>
        ∑ S ∈ 𝒜, boolAnfCoeff f S * ∏ j ∈ S, (L x + b) j) ≤ boolAlgDeg f := fun 𝒜 h𝒜 => by
    induction 𝒜 using Finset.induction_on with
    | empty => simp [boolAlgDeg_const]
    | @insert S 𝒜 hS ih =>
      have hterm : boolAlgDeg (fun x : Fin n → ZMod 2 =>
          boolAnfCoeff f S * ∏ j ∈ S, (L x + b) j) ≤ boolAlgDeg f := by
        calc boolAlgDeg (fun x => boolAnfCoeff f S * ∏ j ∈ S, (L x + b) j)
            ≤ boolAlgDeg (fun _ : Fin n → ZMod 2 => boolAnfCoeff f S) +
                boolAlgDeg (fun x => ∏ j ∈ S, (L x + b) j) := boolAlgDeg_mul_le _ _
          _ ≤ 0 + S.card := Nat.add_le_add (le_of_eq (boolAlgDeg_const _)) (hprod S)
          _ ≤ boolAlgDeg f := by simpa using h𝒜 S (mem_insert_self S 𝒜)
      have hrest : boolAlgDeg (fun x => ∑ T ∈ 𝒜, boolAnfCoeff f T * ∏ j ∈ T, (L x + b) j) ≤
          boolAlgDeg f := ih fun T hT => h𝒜 T (mem_insert_of_mem hT)
      have heq : (fun x : Fin n → ZMod 2 =>
          ∑ T ∈ insert S 𝒜, boolAnfCoeff f T * ∏ j ∈ T, (L x + b) j) =
          (fun x => boolAnfCoeff f S * ∏ j ∈ S, (L x + b) j) +
          (fun x => ∑ T ∈ 𝒜, boolAnfCoeff f T * ∏ j ∈ T, (L x + b) j) :=
        funext fun _ => Finset.sum_insert hS
      rw [heq]
      exact (boolAlgDeg_add_le _ _).trans (max_le hterm hrest)
  have hf_eq : (fun x : Fin n → ZMod 2 => f (L x + b)) =
      fun x => ∑ S ∈ univ.filter (fun S : Finset (Fin m) => S.card ≤ boolAlgDeg f),
        boolAnfCoeff f S * ∏ j ∈ S, (L x + b) j := by
    ext x
    rw [anf_expansion f (L x + b)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
    simp only [mem_filter, mem_univ, true_and, not_le] at hS
    rw [(boolAlgDeg_le_iff f _).mp le_rfl S hS, zero_mul]
  rw [hf_eq]
  exact hsum _ fun S hS => (mem_filter.mp hS).2

theorem boolAlgDeg_eq_of_isAffineEquiv {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (h : IsAffineEquiv f g) : boolAlgDeg f = boolAlgDeg g := by
  obtain ⟨L, b, hfg⟩ := h
  have h1 : boolAlgDeg f ≤ boolAlgDeg g := by
    rw [funext hfg]
    exact boolAlgDeg_affine_le g L.toLinearMap b
  have h2 : boolAlgDeg g ≤ boolAlgDeg f := by
    have hg : g = fun y => f (L.symm y + L.symm b) := by
      ext y
      rw [hfg]
      congr 1
      rw [map_add, L.apply_symm_apply, L.apply_symm_apply, add_assoc, zmod2_vec_add_self, add_zero]
    rw [hg]
    exact boolAlgDeg_affine_le f L.symm.toLinearMap (L.symm b)
  exact le_antisymm h1 h2

/-! ### Polar form bilinearity, radical submodule, and Dickson normal form -/

private theorem quadPolarForm_monomial_card_le_two {n : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ 2) :
    (∀ u v₁ v₂ : Fin n → ZMod 2,
      quadPolarForm (fun x => ∏ i ∈ S, x i) u (v₁ + v₂) =
        quadPolarForm (fun x => ∏ i ∈ S, x i) u v₁ +
        quadPolarForm (fun x => ∏ i ∈ S, x i) u v₂) ∧
    (∀ u : Fin n → ZMod 2, quadPolarForm (fun x => ∏ i ∈ S, x i) u u = 0) := by
  have hle : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hle with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    constructor <;> intros <;> simp [quadPolarForm, zmod2_add_self]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    constructor
    · intro u v₁ v₂
      simp only [quadPolarForm, Finset.prod_singleton, Pi.add_apply, Pi.zero_apply, add_zero]
      have h : ∀ x y : ZMod 2, x + y + x + y = 0 := fun x y => by
        fin_cases x <;> fin_cases y <;> rfl
      simp [h]
    · intro u
      simp only [quadPolarForm, Finset.prod_singleton, Pi.add_apply, Pi.zero_apply, add_zero]
      have h : ∀ x : ZMod 2, x + x + x + x = 0 := fun x => by
        fin_cases x <;> rfl
      exact h (u a)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hform : ∀ u v : Fin n → ZMod 2,
        quadPolarForm (fun x => ∏ i ∈ ({a, b} : Finset (Fin n)), x i) u v =
          u a * v b + u b * v a := fun u v => by
      simp only [quadPolarForm, Finset.prod_pair hab, Pi.add_apply, Pi.zero_apply, mul_zero,
        add_zero]
      have h : ∀ x₁ x₂ y₁ y₂ : ZMod 2,
          (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ = x₁ * y₂ + x₂ * y₁ := fun x₁ x₂ y₁ y₂ => by
        fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
      exact h (u a) (u b) (v a) (v b)
    constructor
    · intro u v₁ v₂
      simp only [hform, Pi.add_apply]
      ring
    · intro u
      rw [hform, mul_comm (u b) (u a), zmod2_add_self]

theorem quadPolarForm_add_right {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (u v₁ v₂ : Fin n → ZMod 2) :
    quadPolarForm f u (v₁ + v₂) = quadPolarForm f u v₁ + quadPolarForm f u v₂ := by
  have hexp : ∀ x : Fin n → ZMod 2,
      f x = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
        boolAnfCoeff f S * ∏ i ∈ S, x i := fun x => by
    rw [anf_expansion f x]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
    simp only [mem_filter, mem_univ, true_and, not_le] at hS
    rw [(boolAlgDeg_le_iff f 2).mp hf S hS, zero_mul]
  have hpol : ∀ x y : Fin n → ZMod 2,
      quadPolarForm f x y =
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
          boolAnfCoeff f S * quadPolarForm (fun z => ∏ i ∈ S, z i) x y := fun x y => by
    sum_ring [quadPolarForm, hexp]
  rw [hpol u (v₁ + v₂), hpol u v₁, hpol u v₂, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [(quadPolarForm_monomial_card_le_two (mem_filter.mp hS).2).1 u v₁ v₂, mul_add]

theorem quadPolarForm_symm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) :
    quadPolarForm f u v = quadPolarForm f v u := by
  unfold quadPolarForm
  rw [add_comm u v]
  ring

theorem quadPolarForm_add_left {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (u₁ u₂ v : Fin n → ZMod 2) :
    quadPolarForm f (u₁ + u₂) v = quadPolarForm f u₁ v + quadPolarForm f u₂ v := by
  rw [quadPolarForm_symm, quadPolarForm_add_right hf v u₁ u₂,
    quadPolarForm_symm f v u₁, quadPolarForm_symm f v u₂]

theorem quadPolarForm_self {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u : Fin n → ZMod 2) :
    quadPolarForm f u u = 0 := by
  unfold quadPolarForm
  rw [zmod2_vec_add_self u]
  calc f 0 + f u + f u + f 0 = (f 0 + f 0) + (f u + f u) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

private theorem quadPolarForm_zero_left {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (v : Fin n → ZMod 2) :
    quadPolarForm f 0 v = 0 := by
  unfold quadPolarForm
  rw [zero_add]
  calc f v + f 0 + f v + f 0 = (f v + f v) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

theorem quadPolarForm_smul_left {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : ZMod 2) (u v : Fin n → ZMod 2) :
    quadPolarForm f (c • u) v = c * quadPolarForm f u v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [quadPolarForm_zero_left]
  · simp

/-- The symplectic radical `{u | ∀ v, quadPolarForm f u v = 0}` of a quadratic Boolean function
`f`. -/
@[expose] def polarRadical {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (hf : boolAlgDeg f ≤ 2) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | ∀ v : Fin n → ZMod 2, quadPolarForm f u v = 0}
  zero_mem' v := by exact quadPolarForm_zero_left f v
  add_mem' {u₁ u₂} hu₁ hu₂ v := by
    rw [quadPolarForm_add_left hf u₁ u₂ v, hu₁ v, hu₂ v, add_zero]
  smul_mem' c {u} hu v := by
    rw [quadPolarForm_smul_left f c u v, hu v, mul_zero]

/-- Admissible Dickson invariant triples `(h, ε, c)`: `2 * h + ε.toNat ≤ n` and
`ε = true → c = 0`. -/
structure ValidDicksonTriple (n h : ℕ) (ε : Bool) (c : ZMod 2) : Prop where
  /-- The symplectic pairs and optional trailing linear coordinate fit inside `n` bits. -/
  rank_le : 2 * h + (if ε then 1 else 0) ≤ n
  /-- When the trailing linear term is present (`ε = true`), the constant term is normalized to
  `0`. -/
  const_zero_of_linear : ε = true → c = 0

theorem ValidDicksonTriple.two_mul_le {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hv : ValidDicksonTriple n h ε c) : 2 * h ≤ n := by
  have := hv.rank_le
  cases ε <;> simp at this <;> omega

theorem ValidDicksonTriple.two_mul_lt {n h : ℕ} {c : ZMod 2}
    (hv : ValidDicksonTriple n h true c) : 2 * h < n := by
  have := hv.rank_le
  simp at this
  omega

/-- Canonical Dickson normal form `∑_{i < h} x_{2i} x_{2i+1} + ε · x_{2h} + c` on `𝔽₂ⁿ`. -/
@[expose] def dicksonNormalForm (n h : ℕ) (ε : Bool) (c : ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  (∑ i ∈ range h,
    if hi : 2 * i + 1 < n then
      x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
    else 0) +
    (if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0) + c

end

end Cslib.BooleanAnalysis.DicksonBent
