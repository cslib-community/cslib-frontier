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
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dickson Uniqueness, Sloane–Berlekamp `RM(2, n)`, Bent Classification, and `RM(1, n)` Radius

This module develops the pure-algebraic, zero-`Real` theory of quadratic Boolean functions
(`RM(2, n)`), bent functions, and the covering radius of first-order binary Reed–Muller codes
`RM(1, n)`:

1. **Dickson's symplectic classification with complete uniqueness and flat Walsh spectrum:**
   Every Boolean function `f : (Fin n → ZMod 2) → ZMod 2` of algebraic degree at most `2` is
   affinely equivalent under `GL_n(𝔽₂) ⋉ 𝔽₂ⁿ` to `dicksonNormalForm n h ε c` for a unique
   admissible triple `(h, ε, c)`, determined canonically by the polar-radical rank identity
   `2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n`, radical constancy
   `ε = false ↔ ∀ u ∈ polarRadical f hf, f u = f 0`, exact Hamming weight, and a flat-on-support
   Walsh plateau of size `2 ^ (2 * h)` with squared value `2 ^ (2 * n - 2 * h)`.
2. **Sloane–Berlekamp exact weight enumerator of `RM(2, n)`:** Proves exact integer divisibility
   for `sloaneBerlekampCount n h`, the exact counts of `RM(2, n)` codewords of weights
   `2 ^ (n - 1) ∓ 2 ^ (n - 1 - h)` and `2 ^ (n - 1)`, the complete weight-spectrum
   characterization, and the exact count of quadratic bent functions on `2 * k` variables.
3. **Rothaus degree ceiling, dual bent involution, Hou dual-degree law, and Maiorana–McFarland
   separation:** Establishes `∃ f, IsBent f ↔ Even n`, the involutive dual `bentDual f`,
   Rothaus's sharp bound `2 ≤ boolAlgDeg f ≤ k` for `2 ≤ k`, Hou's dual-degree inequality
   `(d - 1) * boolAlgDeg (bentDual f) ≤ (d - 2) * k + d`, and the injective Maiorana–McFarland
   family attaining every degree `d ∈ [2, k]` and strictly outnumbering all quadratic bent
   functions for all `k ≥ 3`.
4. **Exact covering radius of `RM(1, n)` and Berlekamp–Welch `n = 5` theorem:** Proves
   `rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1)` with attainment iff `IsBent f`,
   the odd-variable Parseval pincer and exact quadratic covering radius `2 ^ (2 * k) - 2 ^ k`,
   and the exact values `rm1CoveringRadius 1 = 0`, `rm1CoveringRadius 3 = 2`, and
   `rm1CoveringRadius 5 = 12`.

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
* `Cslib.BooleanAnalysis.DicksonBent.sloaneBerlekampCount`
* `Cslib.BooleanAnalysis.DicksonBent.bentDual`
* `Cslib.BooleanAnalysis.DicksonBent.maioranaMcFarland`
* `Cslib.BooleanAnalysis.DicksonBent.rm1Dist`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius`

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.existsUnique_dicksonNormalForm`
* `Cslib.BooleanAnalysis.DicksonBent.dickson_invariants_and_weight`
* `Cslib.BooleanAnalysis.DicksonBent.quadratic_boolWalshSum_spectrum`
* `Cslib.BooleanAnalysis.DicksonBent.sloaneBerlekamp_den_dvd_num`
* `Cslib.BooleanAnalysis.DicksonBent.card_rm2_weight_sloaneBerlekamp`
* `Cslib.BooleanAnalysis.DicksonBent.card_rm2_weight_balanced`
* `Cslib.BooleanAnalysis.DicksonBent.exists_quadratic_weight_iff`
* `Cslib.BooleanAnalysis.DicksonBent.card_quadratic_bent`
* `Cslib.BooleanAnalysis.DicksonBent.exists_isBent_iff_even`
* `Cslib.BooleanAnalysis.DicksonBent.isBent_bentDual_and_involutive`
* `Cslib.BooleanAnalysis.DicksonBent.boolAlgDeg_le_of_isBent`
* `Cslib.BooleanAnalysis.DicksonBent.mul_boolAlgDeg_bentDual_le`
* `Cslib.BooleanAnalysis.DicksonBent.boolAlgDeg_bentDual_extremes_iff`
* `Cslib.BooleanAnalysis.DicksonBent.isBent_and_dual_maioranaMcFarland`
* `Cslib.BooleanAnalysis.DicksonBent.maioranaMcFarland_injective`
* `Cslib.BooleanAnalysis.DicksonBent.exists_isBent_boolAlgDeg_eq`
* `Cslib.BooleanAnalysis.DicksonBent.card_quadratic_bent_lt_card_isBent`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_even_and_iff_isBent`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_odd_pincer`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_one_three_five`

## References

* L. E. Dickson, *Linear Groups: With an Exposition of the Galois Field Theory*, Teubner, 1901.
* N. J. A. Sloane and E. R. Berlekamp, *Weight enumerator for second-order Reed–Muller codes*,
  IEEE Trans. Inform. Theory 16 (1970), 745–751.
* O. S. Rothaus, *On "bent" functions*, J. Combin. Theory Ser. A 20 (1976), 300–305.
* R. L. McFarland, *A family of difference sets in non-cyclic groups*, J. Combin. Theory Ser. A 15
  (1973), 1–10.
* X.-D. Hou, *Cubic bent functions*, Discrete Math. 189 (1998), 149–161.
* E. R. Berlekamp and L. R. Welch, *Weight distributions of the cosets of the `(32, 6)`
  Reed–Muller code*, IEEE Trans. Inform. Theory 18 (1972), 203–207.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, Chapters 14–15.
-/

assert_not_exists Real

public section

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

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

/-! ### Dickson symplectic uniqueness & all-character Walsh spectrum of `RM(2, n)` -/

/-- Polar symmetric difference `f(u + v) + f(u) + f(v) + f(0)`; alternating `𝔽₂`-bilinear when
`boolAlgDeg f ≤ 2`. -/
@[expose] def quadPolarForm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) : ZMod 2 :=
  f (u + v) + f u + f v + f 0

/-! #### Private Section 1: `ZMod 2` algebra, ANF Möbius inversion, Walsh basics, and polar form -/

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

private def zmod2Sign (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

private theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

private theorem zmod2Sign_one : zmod2Sign 1 = -1 := rfl

private theorem zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2Sign_sq (a : ZMod 2) : zmod2Sign a ^ 2 = 1 := by
  fin_cases a <;> rfl

private theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, g i) = ∏ i ∈ s, zmod2Sign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Sign_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

private theorem boolWalshSum_eq_sum_sign {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) :
    boolWalshSum f α = ∑ x : Fin n → ZMod 2, zmod2Sign (f x + dotProduct x α) := rfl

private theorem boolWalshSum_zero_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolWalshSum f 0 = (2 : ℤ) ^ n - 2 * (boolHammingWeight f : ℤ) := by
  have hcard : (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have hsum : boolWalshSum f 0 =
      ∑ x : Fin n → ZMod 2, ((1 : ℤ) - 2 * if f x ≠ 0 then 1 else 0) := by
    rw [boolWalshSum]
    refine sum_congr rfl fun x _ => ?_
    simp only [dotProduct_zero, add_zero]
    by_cases hx : f x = 0 <;> simp [hx]
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_boole,
    hcard, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rfl

private theorem two_pow_eq_two_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m = 2 * 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ k => simp [pow_succ, mul_comm]

private theorem two_pow_int_eq_two_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
  exact_mod_cast two_pow_eq_two_mul_pred hm

private theorem boolHammingWeight_eq_sub_iff_walsh_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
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

private theorem boolHammingWeight_eq_add_iff_walsh_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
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

private theorem fin_sum_split {α : Type*} [AddCommMonoid α] {n m : ℕ} (hm : m ≤ n)
    (g : Fin n → α) :
    (∑ j : Fin n, g j) =
      (∑ j : Fin m, g ⟨j.val, by omega⟩) +
      (∑ k : Fin (n - m), g ⟨m + k.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (show m + (n - m) = n by omega)), Fin.sum_univ_add]
  rfl

private theorem fin_sum_two_mul {α : Type*} [AddCommMonoid α] (h : ℕ)
    (g : Fin (2 * h) → α) :
    (∑ j : Fin (2 * h), g j) =
      ∑ i : Fin h, (g ⟨2 * i.val, by omega⟩ + g ⟨2 * i.val + 1, by omega⟩) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Equiv.sum_comp (finCongr (show 2 * h + 2 = 2 * (h + 1) by omega)),
      Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_castSucc]
    exact congrArg (· + _) (ih fun j => g ⟨j.val, by omega⟩)

private theorem fin_fun_ext_shift {α : Type*} {n k : ℕ} (hk : k ≤ n) {f g : Fin n → α}
    (hhead : ∀ i : Fin n, i.val < k → f i = g i)
    (htail : (fun j : Fin (n - k) => f ⟨j.val + k, by omega⟩) =
      (fun j : Fin (n - k) => g ⟨j.val + k, by omega⟩)) : f = g := by
  ext i
  by_cases hi : i.val < k
  · exact hhead i hi
  · simpa [show (⟨i.val - k + k, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] using
      congrFun htail ⟨i.val - k, by omega⟩

private theorem sum_zmod2Sign_dotProduct {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct x v)) = if v = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [zmod2Sign_zero, Fintype.card_pi]
  · rw [ite_eq_right hv]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hvi : v i = 1 := (zmod2_eq_zero_or_one (v i)).resolve_left hi
    let e : Fin n → ZMod 2 := fun j => if j = i then 1 else 0
    have hev : dotProduct e v = 1 := by
      simp [dotProduct, e, hvi]
    have hneg : ∀ x : Fin n → ZMod 2,
        zmod2Sign (dotProduct (x + e) v) = -zmod2Sign (dotProduct x v) := by
      intro x
      rw [add_dotProduct, hev, zmod2Sign_add, zmod2Sign_one, mul_neg_one]
    have hshift : (∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct (x + e) v)) =
        ∑ x : Fin n → ZMod 2, zmod2Sign (dotProduct x v) :=
      Equiv.sum_comp (Equiv.addRight e) fun x => zmod2Sign (dotProduct x v)
    simp_rw [hneg, Finset.sum_neg_distrib] at hshift
    linarith only [hshift]

private theorem sum_boolWalshSum_sq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2) = (2 : ℤ) ^ (2 * n) := by
  have h1 : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ^ 2 =
        ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          zmod2Sign (f x + f y) * zmod2Sign (dotProduct (x + y) α) := by
    intro α
    rw [sq, boolWalshSum_eq_sum_sign, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← zmod2Sign_add, ← zmod2Sign_add, add_dotProduct]
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          zmod2Sign (f x + f y) * zmod2Sign (dotProduct (x + y) α)) = (2 : ℤ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin n → ZMod 2,
        (∑ α : Fin n → ZMod 2, zmod2Sign (f x + f y) * zmod2Sign (dotProduct (x + y) α)) =
          if y = x then (2 : ℤ) ^ n else 0 := by
      intro y
      rw [← Finset.mul_sum]
      have hcomm : (∑ α : Fin n → ZMod 2, zmod2Sign (dotProduct (x + y) α)) =
          ∑ α : Fin n → ZMod 2, zmod2Sign (dotProduct α (x + y)) :=
        sum_congr rfl fun α _ => by rw [dotProduct_comm]
      rw [hcomm, sum_zmod2Sign_dotProduct]
      by_cases hyx : y = x
      · subst y
        have hx0 : x + x = 0 := funext fun i => zmod2_add_self (x i)
        rw [ite_eq_left hx0, ite_eq_left rfl, zmod2_add_self, zmod2Sign_zero, one_mul]
      · have hxne : x + y ≠ 0 := by
          intro h
          apply hyx
          ext i
          have hi : x i + y i = 0 := congrFun h i
          have h1 := congrArg (x i + ·) hi
          simpa [zmod2_add_cancel_left] using h1
        rw [ite_eq_right hxne, ite_eq_right hyx, mul_zero]
    simp_rw [hinner]
    simp
  simp_rw [h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    ZMod.card, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, two_mul]

private theorem walsh_inversion {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α * zmod2Sign (dotProduct x α)) =
      (2 : ℤ) ^ n * zmod2Sign (f x) := by
  have h1 : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α * zmod2Sign (dotProduct x α) =
        ∑ y : Fin n → ZMod 2, zmod2Sign (f y) * zmod2Sign (dotProduct α (y + x)) := by
    intro α
    rw [boolWalshSum_eq_sum_sign, Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← zmod2Sign_add, ← zmod2Sign_add, dotProduct_add, dotProduct_comm α y,
      dotProduct_comm α x]
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, zmod2Sign (f y) * zmod2Sign (dotProduct α (y + x))) =
        if y = x then (2 : ℤ) ^ n * zmod2Sign (f x) else 0 := by
    intro y
    rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
    by_cases hyx : y = x
    · subst y
      have hx0 : x + x = 0 := funext fun i => zmod2_add_self (x i)
      rw [ite_eq_left hx0, ite_eq_left rfl, mul_comm]
    · have hne : y + x ≠ 0 := by
        intro h
        apply hyx
        ext i
        have hi : y i + x i = 0 := congrFun h i
        have h' := congrArg (· + x i) hi
        simpa [zmod2_add_cancel_right] using h'
      rw [ite_eq_right hne, ite_eq_right hyx, mul_zero]
  simp_rw [h2]
  simp

private def vecSupp {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

private def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private theorem vecSupp_indVec {n : ℕ} (S : Finset (Fin n)) :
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

private theorem prod_eq_ite_subset {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    (∏ i ∈ S, x i) = if S ⊆ vecSupp x then (1 : ZMod 2) else 0 := by
  by_cases hS : S ⊆ vecSupp x
  · rw [ite_eq_left hS]
    refine Finset.prod_eq_one fun i hi => ?_
    have hxi : x i ≠ 0 := (mem_filter.mp (hS hi)).2
    exact (zmod2_eq_zero_or_one (x i)).resolve_left hxi
  · rw [ite_eq_right hS]
    rw [Finset.not_subset] at hS
    obtain ⟨i, hiS, hni⟩ := hS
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
    exact (vecSuppEquiv n).injective h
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
    · have hcard : (univ.filter (fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B)).card =
          2 ^ (B \ A).card := by
        have hbij : (univ.filter (fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B)).card =
            (B \ A).powerset.card := by
          refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
          · intro S hS
            rw [mem_powerset]
            exact Finset.sdiff_subset_sdiff (mem_filter.mp hS).2.2 Subset.rfl
          · intro S₁ hS₁ S₂ hS₂ h
            have h1 := (mem_filter.mp hS₁).2.1
            have h2 := (mem_filter.mp hS₂).2.1
            rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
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
        rw [hbij, Finset.card_powerset]
      have hne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr fun h => hAB (Subset.antisymm hsub h)
      have hpos : 0 < (B \ A).card := Finset.card_pos.mpr hne
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_pow (Nat.ne_of_gt hpos)]
    · have hemp : univ.filter (fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S _ h
        exact hsub (h.1.trans h.2)
      rw [hemp, Finset.sum_empty]

private theorem anf_expansion {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    f x = ∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i := by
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
          ∑ S ∈ univ.filter (fun S : Finset (Fin n) => T ⊆ S ∧ S ⊆ vecSupp x), (1 : ZMod 2) := by
    have hsplit : ∀ S ∈ (vecSupp x).powerset,
        (∑ T ∈ S.powerset, f (indVec T)) =
          ∑ T ∈ (vecSupp x).powerset, if T ⊆ S then f (indVec T) else 0 := by
      intro S hS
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

private theorem boolAnfCoeff_unique {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : Finset (Fin n) → ZMod 2)
    (hf : ∀ x : Fin n → ZMod 2, f x = ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i)
    (S : Finset (Fin n)) :
    boolAnfCoeff f S = c S := by
  rw [boolAnfCoeff_eq_sum_powerset]
  simp_rw [hf, prod_eq_ite_subset, vecSupp_indVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  have hterm : ∀ U : Finset (Fin n),
      (∑ T ∈ S.powerset, if U ⊆ T then c U else 0) = if U = S then c U else 0 := by
    intro U
    rw [← Finset.sum_filter]
    have hfilt : S.powerset.filter (fun T => U ⊆ T) =
        univ.filter (fun T : Finset (Fin n) => U ⊆ T ∧ T ⊆ S) := by
      ext T
      simp [mem_powerset, and_comm]
    rw [hfilt]
    have hsum : (∑ T ∈ univ.filter (fun T : Finset (Fin n) => U ⊆ T ∧ T ⊆ S), c U) =
        c U * ∑ T ∈ univ.filter (fun T : Finset (Fin n) => U ⊆ T ∧ T ⊆ S), (1 : ZMod 2) := by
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

private theorem boolAlgDeg_le_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (d : ℕ) :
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

private theorem boolAlgDeg_le_of_sum_monomials {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (c : Finset (Fin n) → ZMod 2)
    (hc : ∀ S : Finset (Fin n), d < S.card → c S = 0)
    (hf : ∀ x : Fin n → ZMod 2, f x = ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i) :
    boolAlgDeg f ≤ d := by
  rw [boolAlgDeg_le_iff]
  intro S hS
  rw [boolAnfCoeff_unique f c hf S]
  exact hc S hS

private theorem boolAlgDeg_add_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (f + g) ≤ max (boolAlgDeg f) (boolAlgDeg g) := by
  rw [boolAlgDeg_le_iff]
  intro S hS
  rw [boolAnfCoeff_add]
  have hf : boolAnfCoeff f S = 0 :=
    (boolAlgDeg_le_iff f _).mp (le_max_left _ _) S hS
  have hg : boolAnfCoeff g S = 0 :=
    (boolAlgDeg_le_iff g _).mp (le_max_right _ _) S hS
  rw [hf, hg, add_zero]

private theorem boolAnfCoeff_monomial {n : ℕ} (T S : Finset (Fin n)) :
    boolAnfCoeff (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) S = if S = T then 1 else 0 := by
  have h := boolAnfCoeff_unique (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i)
    (fun U => if U = T then 1 else 0) (fun x => by simp) S
  exact h

private theorem boolAlgDeg_monomial {n : ℕ} (T : Finset (Fin n)) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) = T.card := by
  unfold boolAlgDeg
  have hfilt : (univ.filter fun S : Finset (Fin n) =>
      boolAnfCoeff (fun x : Fin n → ZMod 2 => ∏ i ∈ T, x i) S ≠ 0) = {T} := by
    ext S
    simp [boolAnfCoeff_monomial]
  rw [hfilt, Finset.sup_singleton]

private theorem boolAlgDeg_const {n : ℕ} (c : ZMod 2) :
    boolAlgDeg (fun _ : Fin n → ZMod 2 => c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine boolAlgDeg_le_of_sum_monomials _ (fun S => if S = ∅ then c else 0) ?_ ?_
  · intro S hS
    rw [ite_eq_right]
    intro h
    subst h
    simp at hS
  · intro x
    simp

private theorem boolAlgDeg_mul_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (fun x => f x * g x) ≤ boolAlgDeg f + boolAlgDeg g := by
  have hprod : ∀ (S T : Finset (Fin n)) (x : Fin n → ZMod 2),
      (∏ i ∈ S, x i) * (∏ i ∈ T, x i) = ∏ i ∈ S ∪ T, x i := by
    intro S T x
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
    have hpeq : p.fst ∪ p.snd = U := (mem_filter.mp hp).2
    have hcard : U.card ≤ p.fst.card + p.snd.card := by
      rw [← hpeq]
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

private theorem boolAlgDeg_affine_le {n m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    boolAlgDeg (fun x => f (L x + b)) ≤ boolAlgDeg f := by
  have hcoord : ∀ j : Fin m, boolAlgDeg (fun x : Fin n → ZMod 2 => L x j + b j) ≤ 1 := by
    intro j
    let a : Fin n → ZMod 2 := fun i => L (Pi.single i 1) j
    have hlin : ∀ x : Fin n → ZMod 2,
        L x j + b j = b j + ∑ i : Fin n, a i * x i := by
      intro x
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
        intro h; subst h; simp at hS
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]
      intro h; subst h; simp at hS
    · intro x
      rw [hlin x]
      have hsplit : (∑ S : Finset (Fin n),
          (if S = ∅ then b j else ∑ i : Fin n, if S = {i} then a i else 0) * ∏ k ∈ S, x k) =
          b j + ∑ S : Finset (Fin n),
            (∑ i : Fin n, if S = {i} then a i else 0) * ∏ k ∈ S, x k := by
        have h0 : (∑ S : Finset (Fin n),
            (if S = ∅ then b j else (0 : ZMod 2)) * ∏ k ∈ S, x k) = b j := by
          simp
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
  have hprod : ∀ S : Finset (Fin m),
      boolAlgDeg (fun x : Fin n → ZMod 2 => ∏ j ∈ S, (L x + b) j) ≤ S.card := by
    intro S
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
        ∑ S ∈ 𝒜, boolAnfCoeff f S * ∏ j ∈ S, (L x + b) j) ≤ boolAlgDeg f := by
    intro 𝒜 h𝒜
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
          (fun x => ∑ T ∈ 𝒜, boolAnfCoeff f T * ∏ j ∈ T, (L x + b) j) := by
        ext x
        exact Finset.sum_insert hS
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

private theorem boolAlgDeg_eq_of_isAffineEquiv {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (h : IsAffineEquiv f g) : boolAlgDeg f = boolAlgDeg g := by
  obtain ⟨L, b, hfg⟩ := h
  have h1 : boolAlgDeg f ≤ boolAlgDeg g := by
    have : f = fun x => g (L x + b) := funext hfg
    rw [this]
    exact boolAlgDeg_affine_le g L.toLinearMap b
  have h2 : boolAlgDeg g ≤ boolAlgDeg f := by
    have : g = fun y => f (L.symm y + L.symm b) := by
      ext y
      rw [hfg]
      congr 1
      rw [map_add, L.apply_symm_apply, L.apply_symm_apply, add_assoc]
      have : b + b = 0 := funext fun i => zmod2_add_self (b i)
      rw [this, add_zero]
    rw [this]
    exact boolAlgDeg_affine_le f L.symm.toLinearMap (L.symm b)
  exact le_antisymm h1 h2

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
          u a * v b + u b * v a := by
      intro u v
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

private theorem quadPolarForm_add_right {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (u v₁ v₂ : Fin n → ZMod 2) :
    quadPolarForm f u (v₁ + v₂) = quadPolarForm f u v₁ + quadPolarForm f u v₂ := by
  have hexp : ∀ x : Fin n → ZMod 2,
      f x = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
        boolAnfCoeff f S * ∏ i ∈ S, x i := by
    intro x
    rw [anf_expansion f x]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
    simp only [mem_filter, mem_univ, true_and, not_le] at hS
    rw [(boolAlgDeg_le_iff f 2).mp hf S hS, zero_mul]
  have hpol : ∀ x y : Fin n → ZMod 2,
      quadPolarForm f x y =
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
          boolAnfCoeff f S * quadPolarForm (fun z => ∏ i ∈ S, z i) x y := by
    intro x y
    unfold quadPolarForm
    rw [hexp (x + y), hexp x, hexp y, hexp 0]
    simp only [← Finset.sum_add_distrib]
    refine sum_congr rfl fun S _ => by ring
  rw [hpol u (v₁ + v₂), hpol u v₁, hpol u v₂, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [(quadPolarForm_monomial_card_le_two (mem_filter.mp hS).2).1 u v₁ v₂, mul_add]

private theorem quadPolarForm_symm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) :
    quadPolarForm f u v = quadPolarForm f v u := by
  unfold quadPolarForm
  rw [add_comm u v]
  ring

private theorem quadPolarForm_add_left {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (u₁ u₂ v : Fin n → ZMod 2) :
    quadPolarForm f (u₁ + u₂) v = quadPolarForm f u₁ v + quadPolarForm f u₂ v := by
  rw [quadPolarForm_symm, quadPolarForm_add_right hf v u₁ u₂,
    quadPolarForm_symm f v u₁, quadPolarForm_symm f v u₂]

private theorem quadPolarForm_self {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u : Fin n → ZMod 2) :
    quadPolarForm f u u = 0 := by
  unfold quadPolarForm
  have hu : u + u = 0 := funext fun i => zmod2_add_self (u i)
  rw [hu]
  have h1 : f 0 + f u + f u + f 0 = (f 0 + f 0) + (f u + f u) := by ring
  rw [h1, zmod2_add_self, zmod2_add_self, add_zero]

private theorem quadPolarForm_zero_left {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (v : Fin n → ZMod 2) :
    quadPolarForm f 0 v = 0 := by
  unfold quadPolarForm
  rw [zero_add]
  have h1 : f v + f 0 + f v + f 0 = (f v + f v) + (f 0 + f 0) := by ring
  rw [h1, zmod2_add_self, zmod2_add_self, add_zero]

private theorem quadPolarForm_smul_left {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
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
@[expose] def ValidDicksonTriple (n h : ℕ) (ε : Bool) (c : ZMod 2) : Prop :=
  2 * h + (if ε then 1 else 0) ≤ n ∧ (ε = true → c = 0)

/-- Canonical Dickson normal form `∑_{i < h} x_{2i} x_{2i+1} + ε · x_{2h} + c` on `𝔽₂ⁿ`. -/
@[expose] def dicksonNormalForm (n h : ℕ) (ε : Bool) (c : ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  (∑ i ∈ range h,
    if hi : 2 * i + 1 < n then
      x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
    else 0) +
    (if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0) + c

/-! #### Private Section 2: Dickson normal form, canonical invariants, and Walsh spectrum -/

private theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h' := congrArg (· + b) h
  simpa [zmod2_add_cancel_right] using h'

private theorem boolHammingWeight_eq_of_isAffineEquiv {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (h : IsAffineEquiv f g) : boolHammingWeight f = boolHammingWeight g := by
  obtain ⟨L, b, hfg⟩ := h
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := L.toEquiv.trans (Equiv.addRight b)
  unfold boolHammingWeight
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by simpa [e, hfg x] using hx.2⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_filter] at hy ⊢
    refine ⟨mem_univ _, ?_⟩
    have := hfg (e.symm y)
    have he : L (e.symm y) + b = y := e.apply_symm_apply y
    rw [he] at this
    rw [this]
    exact hy.2

private theorem quadPolarForm_affine {n m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (u v : Fin n → ZMod 2) (s : Fin m → ZMod 2) :
    quadPolarForm (fun x => f (L x + s)) u v = quadPolarForm f (L u) (L v) := by
  have hlin := quadPolarForm_add_left hf (L u) (L v) s
  unfold quadPolarForm at hlin ⊢
  dsimp only
  rw [map_add, map_zero, zero_add]
  have h1 : f (L u + L v + s) + f (L u + s) + f (L v + s) + f s +
      (f (L u + L v) + f (L u) + f (L v) + f 0) + (f s + f s) + (f 0 + f 0) =
      (f (L u + L v + s) + f (L u + L v) + f s + f 0) +
      ((f (L u + s) + f (L u) + f s + f 0) + (f (L v + s) + f (L v) + f s + f 0)) := by ring
  have hzero : f (L u + L v + s) + f (L u + s) + f (L v + s) + f s +
      (f (L u + L v) + f (L u) + f (L v) + f 0) = 0 := by
    have h2 : f (L u + L v + s) + f (L u + s) + f (L v + s) + f s +
        (f (L u + L v) + f (L u) + f (L v) + f 0) + (f s + f s) + (f 0 + f 0) = 0 := by
      rw [h1, hlin, zmod2_add_self]
    rwa [zmod2_add_self, zmod2_add_self, add_zero, add_zero] at h2
  exact zmod2_eq_of_add_eq_zero hzero

private theorem mem_polarRadical_of_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hg : boolAlgDeg g ≤ 2)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2)
    (hfg : ∀ x, f x = g (L x + b)) (u : Fin n → ZMod 2) :
    u ∈ polarRadical f hf ↔ L u ∈ polarRadical g hg := by
  have hpol : ∀ x y, quadPolarForm f x y = quadPolarForm g (L x) (L y) := by
    intro x y
    have hf_eq : f = fun z => g (L.toLinearMap z + b) := funext hfg
    rw [hf_eq]
    exact quadPolarForm_affine hg L.toLinearMap x y b
  constructor
  · intro hu w
    have h := hu (L.symm w)
    rw [hpol, L.apply_symm_apply] at h
    exact h
  · intro hLu v
    rw [hpol]
    exact hLu (L v)

private theorem finrank_polarRadical_eq_of_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hg : boolAlgDeg g ≤ 2) (h : IsAffineEquiv f g) :
    Module.finrank (ZMod 2) (polarRadical f hf) =
      Module.finrank (ZMod 2) (polarRadical g hg) := by
  obtain ⟨L, b, hfg⟩ := h
  let e : polarRadical f hf ≃ₗ[ZMod 2] polarRadical g hg :=
    { toFun := fun u => ⟨L u.val, (mem_polarRadical_of_affine hf hg L b hfg u.val).mp u.property⟩
      invFun := fun v => ⟨L.symm v.val, by
        rw [mem_polarRadical_of_affine hf hg L b hfg, L.apply_symm_apply]
        exact v.property⟩
      map_add' := fun u₁ u₂ => by ext i; simp
      map_smul' := fun c u => by ext i; simp
      left_inv := fun u => by ext i; simp
      right_inv := fun v => by ext i; simp }
  exact e.finrank_eq

private theorem radical_val_eq_of_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolAlgDeg f ≤ 2) (hg : boolAlgDeg g ≤ 2)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2)
    (hfg : ∀ x, f x = g (L x + b)) {u : Fin n → ZMod 2} (hu : u ∈ polarRadical f hf) :
    f u + f 0 = g (L u) + g 0 := by
  have hLu : L u ∈ polarRadical g hg :=
    (mem_polarRadical_of_affine hf hg L b hfg u).mp hu
  have h0 : quadPolarForm g (L u) b = 0 := hLu b
  unfold quadPolarForm at h0
  rw [hfg u, hfg 0, map_zero, zero_add]
  apply zmod2_eq_of_add_eq_zero
  calc g (L u + b) + g b + (g (L u) + g 0)
      = g (L u + b) + g (L u) + g b + g 0 := by ring
    _ = 0 := h0

private def dualLinearMap {n : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun β i := dotProduct (L (Pi.single i 1)) β
  map_add' β₁ β₂ := by ext i; simp [dotProduct_add]
  map_smul' c β := by ext i; simp [dotProduct_smul]

private theorem dotProduct_dualLinearMap {n : ℕ}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (x β : Fin n → ZMod 2) :
    dotProduct x (dualLinearMap L β) = dotProduct (L x) β := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum, sum_dotProduct]
  unfold dotProduct dualLinearMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private def dualLinearEquiv {n : ℕ} (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := dualLinearMap L.toLinearMap
  invFun := dualLinearMap L.symm.toLinearMap
  map_add' := (dualLinearMap L.toLinearMap).map_add'
  map_smul' := (dualLinearMap L.toLinearMap).map_smul'
  left_inv β := by
    ext i
    have hl : dotProduct (Pi.single i (1 : ZMod 2))
        (dualLinearMap L.symm.toLinearMap (dualLinearMap L.toLinearMap β)) =
        (dualLinearMap L.symm.toLinearMap (dualLinearMap L.toLinearMap β)) i := by
      simp [dotProduct, Pi.single_apply]
    have hr : dotProduct (Pi.single i (1 : ZMod 2)) β = β i := by
      simp [dotProduct, Pi.single_apply]
    rw [← hl, dotProduct_dualLinearMap L.symm.toLinearMap,
      dotProduct_dualLinearMap L.toLinearMap]
    simp [L.apply_symm_apply, hr]
  right_inv β := by
    ext i
    have hl : dotProduct (Pi.single i (1 : ZMod 2))
        (dualLinearMap L.toLinearMap (dualLinearMap L.symm.toLinearMap β)) =
        (dualLinearMap L.toLinearMap (dualLinearMap L.symm.toLinearMap β)) i := by
      simp [dotProduct, Pi.single_apply]
    have hr : dotProduct (Pi.single i (1 : ZMod 2)) β = β i := by
      simp [dotProduct, Pi.single_apply]
    rw [← hl, dotProduct_dualLinearMap L.toLinearMap,
      dotProduct_dualLinearMap L.symm.toLinearMap]
    simp [L.symm_apply_apply, hr]

private theorem boolWalshSum_affine {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2)
    (hfg : ∀ x, f x = g (L x + b)) (β : Fin n → ZMod 2) :
    boolWalshSum f (dualLinearEquiv L β) = zmod2Sign (dotProduct b β) * boolWalshSum g β := by
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := L.toEquiv.trans (Equiv.addRight b)
  rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
  rw [← Equiv.sum_comp e fun y => zmod2Sign (dotProduct b β) * zmod2Sign (g y + dotProduct y β)]
  refine sum_congr rfl fun x _ => ?_
  have hdot : dotProduct x (dualLinearEquiv L β) = dotProduct (L x) β :=
    dotProduct_dualLinearMap L.toLinearMap x β
  rw [hfg x, hdot, ← zmod2Sign_add]
  congr 1
  change g (L x + b) + dotProduct (L x) β = dotProduct b β + (g (L x + b) + dotProduct (L x + b) β)
  rw [add_dotProduct]
  have hbb : dotProduct b β + dotProduct b β = 0 := zmod2_add_self _
  calc g (L x + b) + dotProduct (L x) β
      = g (L x + b) + dotProduct (L x) β + (dotProduct b β + dotProduct b β) := by
          rw [hbb, add_zero]
    _ = dotProduct b β + (g (L x + b) + (dotProduct (L x) β + dotProduct b β)) := by ring

private theorem boolAlgDeg_coord_le_one {n : ℕ} (i : Fin n) :
    boolAlgDeg (fun x : Fin n → ZMod 2 => x i) ≤ 1 := by
  have h : (fun x : Fin n → ZMod 2 => x i) = fun x => ∏ j ∈ ({i} : Finset (Fin n)), x j := by
    ext x; simp
  rw [h, boolAlgDeg_monomial]
  simp

private theorem boolAlgDeg_dicksonNormalForm_le (n h : ℕ) (ε : Bool) (c : ZMod 2) :
    boolAlgDeg (dicksonNormalForm n h ε c) ≤ 2 := by
  have hsum : ∀ m : ℕ,
      boolAlgDeg (fun x : Fin n → ZMod 2 =>
        ∑ i ∈ range m,
          if hi : 2 * i + 1 < n then
            x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
          else 0) ≤ 2 := by
    intro m
    induction m with
    | zero => simp [boolAlgDeg_const]
    | succ m ih =>
      have heq : (fun x : Fin n → ZMod 2 =>
          ∑ i ∈ range (m + 1),
            if hi : 2 * i + 1 < n then
              x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
            else 0) =
          (fun x => ∑ i ∈ range m,
            if hi : 2 * i + 1 < n then
              x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
            else 0) +
          (fun x => if hi : 2 * m + 1 < n then
            x ⟨2 * m, Nat.lt_trans (Nat.lt_succ_self (2 * m)) hi⟩ * x ⟨2 * m + 1, hi⟩
          else 0) := by
        ext x
        exact Finset.sum_range_succ _ m
      rw [heq]
      refine (boolAlgDeg_add_le _ _).trans (max_le ih ?_)
      by_cases hi : 2 * m + 1 < n
      · simp only [hi, ↓reduceDIte]
        exact (boolAlgDeg_mul_le _ _).trans
          (Nat.add_le_add (boolAlgDeg_coord_le_one _) (boolAlgDeg_coord_le_one _))
      · simp only [hi, ↓reduceDIte]
        rw [boolAlgDeg_const]
        exact Nat.zero_le 2
  have hlin : boolAlgDeg (fun x : Fin n → ZMod 2 =>
      if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0) ≤ 2 := by
    by_cases hεb : ε = true
    · subst hεb
      by_cases hε : 2 * h < n
      · simp only [↓reduceIte, hε, ↓reduceDIte]
        exact (boolAlgDeg_coord_le_one _).trans (by omega)
      · simp only [↓reduceIte, hε, ↓reduceDIte]
        rw [boolAlgDeg_const]
        exact Nat.zero_le 2
    · have hf : ε = false := Bool.eq_false_iff.mpr hεb
      subst hf
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [boolAlgDeg_const]
      exact Nat.zero_le 2
  have hdef : dicksonNormalForm n h ε c =
      ((fun x => ∑ i ∈ range h,
        if hi : 2 * i + 1 < n then
          x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
        else 0) +
      (fun x => if ε then (if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0) else 0)) +
      (fun _ => c) := rfl
  rw [hdef]
  exact (boolAlgDeg_add_le _ _).trans
    (max_le ((boolAlgDeg_add_le _ _).trans (max_le (hsum h) hlin))
      (by rw [boolAlgDeg_const]; exact Nat.zero_le 2))

private theorem quadPolarForm_dicksonNormalForm {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (u v : Fin n → ZMod 2) :
    quadPolarForm (dicksonNormalForm n h ε c) u v =
      ∑ i ∈ range h,
        if hi : 2 * i + 1 < n then
          u ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩ +
          u ⟨2 * i + 1, hi⟩ * v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩
        else 0 := by
  unfold quadPolarForm dicksonNormalForm
  have hlin0 : ∀ a b : ZMod 2, (a + b) + a + b + 0 = 0 := fun a b => by
    fin_cases a <;> fin_cases b <;> rfl
  have hpair : ∀ x₁ x₂ y₁ y₂ : ZMod 2,
      (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ + 0 = x₁ * y₂ + x₂ * y₁ :=
    fun x₁ x₂ y₁ y₂ => by
      fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
  have hc4 : c + c + c + c = 0 := by fin_cases c <;> rfl
  have hterm : (if ε then if hε : 2 * h < n then (u + v) ⟨2 * h, hε⟩ else 0 else 0) +
      (if ε then if hε : 2 * h < n then u ⟨2 * h, hε⟩ else 0 else 0) +
      (if ε then if hε : 2 * h < n then v ⟨2 * h, hε⟩ else 0 else 0) +
      (if ε then if hε : 2 * h < n then (0 : Fin n → ZMod 2) ⟨2 * h, hε⟩ else 0 else 0) = 0 := by
    cases ε
    · simp
    · by_cases hε : 2 * h < n
      · simp only [↓reduceIte, hε, ↓reduceDIte, Pi.add_apply, Pi.zero_apply]
        exact hlin0 _ _
      · simp [hε]
  have hsum4 :
      (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        (u + v) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * (u + v) ⟨2 * i + 1, hi⟩
      else 0) +
      (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        u ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * u ⟨2 * i + 1, hi⟩
      else 0) +
      (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩
      else 0) +
      (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        (0 : Fin n → ZMod 2) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
          (0 : Fin n → ZMod 2) ⟨2 * i + 1, hi⟩
      else 0) =
      ∑ i ∈ range h, if hi : 2 * i + 1 < n then
        u ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩ +
        u ⟨2 * i + 1, hi⟩ * v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩
      else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 2 * i + 1 < n
    · simp only [hi, ↓reduceDIte, Pi.add_apply, Pi.zero_apply, mul_zero]
      exact hpair _ _ _ _
    · simp [hi]
  calc _ =
      ((∑ i ∈ range h, if hi : 2 * i + 1 < n then
        (u + v) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * (u + v) ⟨2 * i + 1, hi⟩
      else 0) +
      (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        u ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * u ⟨2 * i + 1, hi⟩
      else 0) +
      (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩
      else 0) +
      (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        (0 : Fin n → ZMod 2) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
          (0 : Fin n → ZMod 2) ⟨2 * i + 1, hi⟩
      else 0)) +
      ((if ε then if hε : 2 * h < n then (u + v) ⟨2 * h, hε⟩ else 0 else 0) +
      (if ε then if hε : 2 * h < n then u ⟨2 * h, hε⟩ else 0 else 0) +
      (if ε then if hε : 2 * h < n then v ⟨2 * h, hε⟩ else 0 else 0) +
      (if ε then if hε : 2 * h < n then (0 : Fin n → ZMod 2) ⟨2 * h, hε⟩ else 0 else 0)) +
      (c + c + c + c) := by ring
    _ = _ := by rw [hsum4, hterm, hc4, add_zero, add_zero]

private theorem mem_polarRadical_dicksonNormalForm {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hh : 2 * h ≤ n) (u : Fin n → ZMod 2) :
    u ∈ polarRadical (dicksonNormalForm n h ε c) (boolAlgDeg_dicksonNormalForm_le n h ε c) ↔
      ∀ j : Fin n, j.val < 2 * h → u j = 0 := by
  constructor
  · intro hu j hj
    let q : ℕ := j.val / 2
    have hq : q < h := by omega
    have hq1 : 2 * q + 1 < n := by omega
    by_cases hev : j.val % 2 = 0
    · have hj_eq : j = ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ := by
        ext; dsimp [q]; omega
      have h0 := hu (Pi.single ⟨2 * q + 1, hq1⟩ 1)
      rw [quadPolarForm_dicksonNormalForm, Finset.sum_eq_single q] at h0
      · simp only [hq1, ↓reduceDIte, Pi.single_apply] at h0
        have hne : (⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ : Fin n) ≠
            ⟨2 * q + 1, hq1⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp only [↓reduceIte, mul_one, hne, mul_zero, add_zero] at h0
        rw [hj_eq]; exact h0
      · intro i hi hne
        have hi1 : 2 * i + 1 < n := by have := mem_range.mp hi; omega
        simp only [hi1, ↓reduceDIte, Pi.single_apply]
        have h1 : (⟨2 * i + 1, hi1⟩ : Fin n) ≠ ⟨2 * q + 1, hq1⟩ := by
          intro heq; apply hne; have := congrArg Fin.val heq; dsimp at this; omega
        have h2 : (⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ : Fin n) ≠
            ⟨2 * q + 1, hq1⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp [h1, h2]
      · intro hnot; exact absurd (mem_range.mpr hq) hnot
    · have hj_eq : j = ⟨2 * q + 1, hq1⟩ := by ext; dsimp [q]; omega
      have h0 := hu (Pi.single ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ 1)
      rw [quadPolarForm_dicksonNormalForm, Finset.sum_eq_single q] at h0
      · simp only [hq1, ↓reduceDIte, Pi.single_apply] at h0
        have hne : (⟨2 * q + 1, hq1⟩ : Fin n) ≠
            ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_add] at h0
        rw [hj_eq]; exact h0
      · intro i hi hne
        have hi1 : 2 * i + 1 < n := by have := mem_range.mp hi; omega
        simp only [hi1, ↓reduceDIte, Pi.single_apply]
        have h1 : (⟨2 * i + 1, hi1⟩ : Fin n) ≠
            ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        have h2 : (⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ : Fin n) ≠
            ⟨2 * q, Nat.lt_trans (Nat.lt_succ_self (2 * q)) hq1⟩ := by
          intro heq; apply hne; have := congrArg Fin.val heq; dsimp at this; omega
        simp [h1, h2]
      · intro hnot; exact absurd (mem_range.mpr hq) hnot
  · intro hu v
    rw [quadPolarForm_dicksonNormalForm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < h := mem_range.mp hi
    have hi1 : 2 * i + 1 < n := by omega
    simp only [hi1, ↓reduceDIte]
    rw [hu ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ (by dsimp; omega),
      hu ⟨2 * i + 1, hi1⟩ (by dsimp; omega)]
    simp

private theorem finrank_polarRadical_dicksonNormalForm {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hh : 2 * h ≤ n) :
    2 * h + Module.finrank (ZMod 2)
        (polarRadical (dicksonNormalForm n h ε c) (boolAlgDeg_dicksonNormalForm_le n h ε c)) =
      n := by
  let e : polarRadical (dicksonNormalForm n h ε c)
      (boolAlgDeg_dicksonNormalForm_le n h ε c) ≃ₗ[ZMod 2]
      (Fin (n - 2 * h) → ZMod 2) :=
    { toFun := fun u k => u.val ⟨2 * h + k.val, by omega⟩
      invFun := fun r => ⟨fun j => if hj : 2 * h ≤ j.val then r ⟨j.val - 2 * h, by omega⟩ else 0,
        (mem_polarRadical_dicksonNormalForm hh _).mpr fun j hj => by
          have hnot : ¬ (2 * h ≤ j.val) := by omega
          simp [hnot]⟩
      map_add' := fun u₁ u₂ => by ext k; rfl
      map_smul' := fun a u => by ext k; rfl
      left_inv := fun u => by
        ext j
        by_cases hj : 2 * h ≤ j.val
        · simp only [hj, ↓reduceDIte]
          exact congrArg u.val (Fin.ext (by dsimp; omega))
        · simp only [hj, ↓reduceDIte]
          exact ((mem_polarRadical_dicksonNormalForm hh u.val).mp u.property j (by omega)).symm
      right_inv := fun r => by
        ext k
        have hk : 2 * h ≤ 2 * h + k.val := by omega
        simp only [hk, ↓reduceDIte]
        exact congrArg r (Fin.ext (by dsimp; omega)) }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

private theorem radical_const_dicksonNormalForm {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hv : ValidDicksonTriple n h ε c) :
    (ε = false ↔
      ∀ u ∈ polarRadical (dicksonNormalForm n h ε c) (boolAlgDeg_dicksonNormalForm_le n h ε c),
        dicksonNormalForm n h ε c u = dicksonNormalForm n h ε c 0) := by
  have hh : 2 * h ≤ n := by
    have := hv.1; cases ε <;> simp at this <;> omega
  constructor
  · intro hε u hu
    subst hε
    have hu0 := (mem_polarRadical_dicksonNormalForm hh u).mp hu
    unfold dicksonNormalForm
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi_lt : i < h := mem_range.mp hi
    by_cases hi1 : 2 * i + 1 < n
    · simp only [hi1, ↓reduceDIte, Pi.zero_apply, mul_zero]
      rw [hu0 ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ (by dsimp; omega), zero_mul]
    · simp [hi1]
  · intro hall
    cases hε : ε
    · rfl
    · exfalso
      have h2h : 2 * h < n := by
        have := hv.1; rw [hε] at this; simp at this; omega
      let u : Fin n → ZMod 2 := Pi.single ⟨2 * h, h2h⟩ 1
      have hu : u ∈ polarRadical (dicksonNormalForm n h ε c)
          (boolAlgDeg_dicksonNormalForm_le n h ε c) := by
        rw [mem_polarRadical_dicksonNormalForm hh]
        intro j hj
        simp only [u, Pi.single_apply]
        rw [ite_eq_right]
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      have heq := hall u hu
      unfold dicksonNormalForm at heq
      have hsumu : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
          u ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * u ⟨2 * i + 1, hi⟩
        else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < h := mem_range.mp hi
        have hi1 : 2 * i + 1 < n := by omega
        simp only [hi1, ↓reduceDIte, u, Pi.single_apply]
        have hne : (⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩ : Fin n) ≠ ⟨2 * h, h2h⟩ :=
          fun h' => by have := congrArg Fin.val h'; dsimp at this; omega
        simp [hne]
      have hsum0 : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
          (0 : Fin n → ZMod 2) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
            (0 : Fin n → ZMod 2) ⟨2 * i + 1, hi⟩
        else 0) = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
      rw [hsumu, hsum0, hε] at heq
      simp only [zero_add, ↓reduceIte, h2h, ↓reduceDIte, u, Pi.single_eq_same, Pi.zero_apply] at heq
      have h10 : (1 : ZMod 2) = 0 := by
        have := congrArg (· + c) heq
        simp only [zmod2_add_cancel_right, zmod2_add_self] at this
        exact this
      exact one_ne_zero h10

private def splitDicksonEquiv {n h : ℕ} (hh : 2 * h ≤ n) :
    (Fin n → ZMod 2) ≃ (Fin h → ZMod 2 × ZMod 2) × (Fin (n - 2 * h) → ZMod 2) where
  toFun x :=
    (fun i => (x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩),
     fun k => x ⟨2 * h + k.val, by omega⟩)
  invFun pr j :=
    if hj : j.val < 2 * h then
      if j.val % 2 = 0 then (pr.fst ⟨j.val / 2, by omega⟩).fst
      else (pr.fst ⟨j.val / 2, by omega⟩).snd
    else
      pr.snd ⟨j.val - 2 * h, by omega⟩
  left_inv x := by
    ext j
    by_cases hj : j.val < 2 * h
    · simp only [hj, ↓reduceDIte]
      by_cases hev : j.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · simp only [hev, ↓reduceIte]
        exact congrArg x (Fin.ext (by dsimp; omega))
    · simp only [hj, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv pr := by
    rcases pr with ⟨p, r⟩
    apply Prod.ext
    · ext i
      · have hlt : 2 * i.val < 2 * h := by omega
        have hev : (2 * i.val) % 2 = 0 := by omega
        simp only [hlt, ↓reduceDIte, hev, ↓reduceIte]
        exact congrArg (fun k => (p k).fst) (Fin.ext (by dsimp; omega))
      · have hlt : 2 * i.val + 1 < 2 * h := by omega
        have hodd : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
        simp only [hlt, ↓reduceDIte, hodd, ↓reduceIte]
        exact congrArg (fun k => (p k).snd) (Fin.ext (by dsimp; omega))
    · ext k
      have hnot : ¬ (2 * h + k.val < 2 * h) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg r (Fin.ext (by dsimp; omega))

private theorem sum_zmod2Sign_pair (a b : ZMod 2) :
    (∑ u : ZMod 2 × ZMod 2, zmod2Sign (u.fst * u.snd + u.fst * a + u.snd * b)) =
      2 * zmod2Sign (a * b) := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem sum_zmod2Sign_bit (t : ZMod 2) :
    (∑ r : ZMod 2, zmod2Sign (r * t)) = if t = 0 then 2 else 0 := by
  fin_cases t <;> rfl

private theorem dickson_linear_term_eq_sum {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hv : ValidDicksonTriple n h ε c) (hh : 2 * h ≤ n) (x : Fin n → ZMod 2) :
    (if ε then if hε : 2 * h < n then x ⟨2 * h, hε⟩ else 0 else 0) =
      ∑ k : Fin (n - 2 * h),
        x ⟨2 * h + k.val, by omega⟩ * (if ε = true ∧ k.val = 0 then 1 else 0) := by
  cases hεb : ε
  · simp
  · have h2h : 2 * h < n := by have := hv.1; rw [hεb] at this; simp at this; omega
    simp only [↓reduceIte, h2h, ↓reduceDIte, true_and]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 2 * h))]
    · simp
    · intro k _ hne
      have hkv : k.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      simp [hkv]
    · intro hnot; exact absurd (mem_univ _) hnot

private theorem boolWalshSum_dicksonNormalForm {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hv : ValidDicksonTriple n h ε c) (α : Fin n → ZMod 2) :
    boolWalshSum (dicksonNormalForm n h ε c) α =
      if ∀ k : Fin (n - 2 * h),
          α ⟨2 * h + k.val, by have := hv.1; cases ε <;> simp at this <;> omega⟩ =
            if ε = true ∧ k.val = 0 then 1 else 0 then
        zmod2Sign c * (2 : ℤ) ^ (n - h) *
          ∏ i : Fin h, zmod2Sign
            (α ⟨2 * i.val, by have := hv.1; cases ε <;> simp at this <;> omega⟩ *
             α ⟨2 * i.val + 1, by have := hv.1; cases ε <;> simp at this <;> omega⟩)
      else 0 := by
  have hh : 2 * h ≤ n := by
    have := hv.1; cases ε <;> simp at this <;> omega
  let e := splitDicksonEquiv hh
  let gP (i : Fin h) (u : ZMod 2 × ZMod 2) : ℤ :=
    zmod2Sign (u.fst * u.snd + u.fst * α ⟨2 * i.val, by omega⟩ +
      u.snd * α ⟨2 * i.val + 1, by omega⟩)
  let gR (k : Fin (n - 2 * h)) (r : ZMod 2) : ℤ :=
    zmod2Sign (r * (α ⟨2 * h + k.val, by omega⟩ + if ε = true ∧ k.val = 0 then 1 else 0))
  have hval : ∀ x : Fin n → ZMod 2,
      zmod2Sign (dicksonNormalForm n h ε c x + dotProduct x α) =
        zmod2Sign c * (∏ i : Fin h, gP i ((e x).fst i)) *
          (∏ k : Fin (n - 2 * h), gR k ((e x).snd k)) := by
    intro x
    have hdot : dotProduct x α =
        (∑ i : Fin h,
          (x ⟨2 * i.val, by omega⟩ * α ⟨2 * i.val, by omega⟩ +
           x ⟨2 * i.val + 1, by omega⟩ * α ⟨2 * i.val + 1, by omega⟩)) +
        (∑ k : Fin (n - 2 * h), x ⟨2 * h + k.val, by omega⟩ * α ⟨2 * h + k.val, by omega⟩) := by
      unfold dotProduct
      rw [fin_sum_split hh, fin_sum_two_mul h (fun j => x ⟨j.val, by omega⟩ * α ⟨j.val, by omega⟩)]
    have hqsum : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        x ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * x ⟨2 * i + 1, hi⟩
      else 0) = ∑ i : Fin h, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [dite_eq_left (by omega : 2 * i.val + 1 < n)]
    have hlin := dickson_linear_term_eq_sum hv hh x
    have harg : dicksonNormalForm n h ε c x + dotProduct x α =
        c +
        (∑ i : Fin h,
          (x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ +
           x ⟨2 * i.val, by omega⟩ * α ⟨2 * i.val, by omega⟩ +
           x ⟨2 * i.val + 1, by omega⟩ * α ⟨2 * i.val + 1, by omega⟩)) +
        (∑ k : Fin (n - 2 * h),
          x ⟨2 * h + k.val, by omega⟩ *
            (α ⟨2 * h + k.val, by omega⟩ + if ε = true ∧ k.val = 0 then 1 else 0)) := by
      unfold dicksonNormalForm
      rw [hqsum, hlin, hdot]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    rw [harg, zmod2Sign_add, zmod2Sign_add, zmod2Sign_sum, zmod2Sign_sum]
    rfl
  rw [boolWalshSum_eq_sum_sign]
  simp_rw [hval]
  rw [Equiv.sum_comp e (fun pr => zmod2Sign c * (∏ i : Fin h, gP i (pr.fst i)) *
    (∏ k : Fin (n - 2 * h), gR k (pr.snd k))), Fintype.sum_prod_type]
  have hfactor :
      (∑ p : Fin h → ZMod 2 × ZMod 2, ∑ r : Fin (n - 2 * h) → ZMod 2,
        zmod2Sign c * (∏ i : Fin h, gP i (p i)) * (∏ k : Fin (n - 2 * h), gR k (r k))) =
      zmod2Sign c * (∏ i : Fin h, ∑ u : ZMod 2 × ZMod 2, gP i u) *
        (∏ k : Fin (n - 2 * h), ∑ r : ZMod 2, gR k r) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Fintype.prod_sum]
  rw [hfactor]
  have hgP : ∀ i : Fin h, (∑ u : ZMod 2 × ZMod 2, gP i u) =
      2 * zmod2Sign (α ⟨2 * i.val, by omega⟩ * α ⟨2 * i.val + 1, by omega⟩) :=
    fun i => sum_zmod2Sign_pair _ _
  have hgR : ∀ k : Fin (n - 2 * h), (∑ r : ZMod 2, gR k r) =
      if α ⟨2 * h + k.val, by omega⟩ + (if ε = true ∧ k.val = 0 then 1 else 0) = 0 then (2 : ℤ)
      else 0 :=
    fun k => sum_zmod2Sign_bit _
  simp_rw [hgP, hgR]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hall : ∀ k : Fin (n - 2 * h),
      α ⟨2 * h + k.val, by omega⟩ = if ε = true ∧ k.val = 0 then 1 else 0
  · rw [ite_eq_left hall]
    have htail : (∏ k : Fin (n - 2 * h),
        if α ⟨2 * h + k.val, by omega⟩ + (if ε = true ∧ k.val = 0 then 1 else 0) = 0 then (2 : ℤ)
        else 0) = (2 : ℤ) ^ (n - 2 * h) := by
      have hterm : ∀ k : Fin (n - 2 * h),
          (if α ⟨2 * h + k.val, by omega⟩ + (if ε = true ∧ k.val = 0 then 1 else 0) = 0 then
            (2 : ℤ) else 0) = 2 := fun k => by rw [hall k, zmod2_add_self, ite_eq_left rfl]
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [htail, show (2 : ℤ) ^ (n - h) = (2 : ℤ) ^ h * (2 : ℤ) ^ (n - 2 * h) by
      rw [← pow_add, show h + (n - 2 * h) = n - h by omega]]
    ring
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hzero : (∏ j : Fin (n - 2 * h),
        if α ⟨2 * h + j.val, by omega⟩ + (if ε = true ∧ j.val = 0 then 1 else 0) = 0 then (2 : ℤ)
        else 0) = 0 := by
      refine Finset.prod_eq_zero (mem_univ k) ?_
      rw [ite_eq_right]
      intro hadd
      exact hk (zmod2_eq_of_add_eq_zero hadd)
    rw [hzero, mul_zero]

private theorem dicksonNormalForm_weight {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hv : ValidDicksonTriple n h ε c) (hn : 1 ≤ n) :
    boolHammingWeight (dicksonNormalForm n h ε c) =
      if ε then 2 ^ (n - 1)
      else if c = 0 then 2 ^ (n - 1) - 2 ^ (n - 1 - h)
      else 2 ^ (n - 1) + 2 ^ (n - 1 - h) := by
  have hh : 2 * h ≤ n := by have := hv.1; cases ε <;> simp at this <;> omega
  cases hε : ε
  · subst hε
    have hval := boolWalshSum_dicksonNormalForm hv 0
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, Pi.zero_apply, implies_true, mul_zero,
      zmod2Sign_zero, Finset.prod_const_one, mul_one] at hval
    have hsub_eq : n - 1 - h = (n - h) - 1 := by omega
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zmod2Sign_zero, one_mul, ↓reduceIte] at hval ⊢
      rw [hsub_eq]
      exact (boolHammingWeight_eq_sub_iff_walsh_zero hn (by omega : 1 ≤ n - h)
        (by omega) _).mpr hval
    · simp only [zmod2Sign_one, neg_one_mul, one_ne_zero, ↓reduceIte] at hval ⊢
      rw [hsub_eq]
      exact (boolHammingWeight_eq_add_iff_walsh_zero hn (by omega : 1 ≤ n - h) _).mpr hval
  · subst hε
    have h2h : 2 * h < n := by have := hv.1; simp at this; omega
    have hval := boolWalshSum_dicksonNormalForm hv 0
    have hw := boolWalshSum_zero_eq (dicksonNormalForm n h true c)
    have h2n := two_pow_int_eq_two_mul_pred hn
    have hnot : ¬ ∀ k : Fin (n - 2 * h),
        (0 : Fin n → ZMod 2) ⟨2 * h + k.val, by omega⟩ =
          if true = true ∧ k.val = 0 then 1 else 0 := by
      intro hall
      have h0 := hall ⟨0, by omega⟩
      simp at h0
    rw [ite_eq_right hnot] at hval
    simp only [↓reduceIte]
    zify
    linarith only [hw, hval, h2n]

/-- Canonical invariants and exact Hamming weight of a quadratic Boolean function `f` affinely
equivalent to `dicksonNormalForm n h ε c`. -/
theorem dickson_invariants_and_weight {n h : ℕ} {ε : Bool} {c : ZMod 2}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ 2)
    (hv : ValidDicksonTriple n h ε c) (heq : IsAffineEquiv f (dicksonNormalForm n h ε c)) :
    2 * h + Module.finrank (ZMod 2) (polarRadical f hf) = n ∧
    (ε = false ↔ ∀ u ∈ polarRadical f hf, f u = f 0) ∧
    (1 ≤ n → boolHammingWeight f =
      if ε then 2 ^ (n - 1)
      else if c = 0 then 2 ^ (n - 1) - 2 ^ (n - 1 - h)
      else 2 ^ (n - 1) + 2 ^ (n - 1 - h)) := by
  have hh : 2 * h ≤ n := by have := hv.1; cases ε <;> simp at this <;> omega
  have hg : boolAlgDeg (dicksonNormalForm n h ε c) ≤ 2 := boolAlgDeg_dicksonNormalForm_le n h ε c
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_polarRadical_eq_of_affine hf hg heq]
    exact finrank_polarRadical_dicksonNormalForm hh
  · rw [radical_const_dicksonNormalForm hv]
    obtain ⟨L, b, hfg⟩ := heq
    constructor
    · intro hall u hu
      have hval := radical_val_eq_of_affine hf hg L b hfg hu
      have hLu : L u ∈ polarRadical (dicksonNormalForm n h ε c) hg :=
        (mem_polarRadical_of_affine hf hg L b hfg u).mp hu
      rw [hall (L u) hLu, zmod2_add_self] at hval
      exact zmod2_eq_of_add_eq_zero hval
    · intro hall v hv'
      let u := L.symm v
      have hu : u ∈ polarRadical f hf := by
        rw [mem_polarRadical_of_affine hf hg L b hfg]
        simpa [u] using hv'
      have hval := radical_val_eq_of_affine hf hg L b hfg hu
      rw [hall u hu, zmod2_add_self] at hval
      have hv_eq : L u = v := L.apply_symm_apply v
      rw [hv_eq] at hval
      exact zmod2_eq_of_add_eq_zero hval.symm
  · intro hn
    rw [boolHammingWeight_eq_of_isAffineEquiv heq]
    exact dicksonNormalForm_weight hv hn

private theorem exists_dicksonNormalForm (n : ℕ) :
    ∀ f : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 →
      ∃ t : ℕ × Bool × ZMod 2,
        ValidDicksonTriple n t.fst t.snd.fst t.snd.snd ∧
        IsAffineEquiv f (dicksonNormalForm n t.fst t.snd.fst t.snd.snd) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf
    by_cases hzero : ∀ u v : Fin n → ZMod 2, quadPolarForm f u v = 0
    · let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun u => f u + f 0
          map_add' := fun u v => by
            have h0 := hzero u v
            unfold quadPolarForm at h0
            apply zmod2_eq_of_add_eq_zero
            calc f (u + v) + f 0 + (f u + f 0 + (f v + f 0))
                = (f (u + v) + f u + f v + f 0) + (f 0 + f 0) := by ring
              _ = 0 := by rw [h0, zmod2_add_self, add_zero]
          map_smul' := fun c u => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp [zmod2_add_self]
            · simp }
      by_cases hℓ : ∀ u, ℓ u = 0
      · refine ⟨(0, false, f 0), ⟨by simp, by simp⟩, LinearEquiv.refl _ _, 0, fun x => ?_⟩
        simp only [LinearEquiv.refl_apply, add_zero, dicksonNormalForm, range_zero, sum_empty,
          Bool.false_eq_true, ↓reduceIte, zero_add]
        exact zmod2_eq_of_add_eq_zero (hℓ x)
      · push Not at hℓ
        obtain ⟨u₀, hu₀⟩ := hℓ
        have hu₀1 : ℓ u₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hu₀
        have hn : 1 ≤ n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          have hu0_zero : u₀ = 0 := funext fun i => i.elim0
          rw [hu0_zero, map_zero] at hu₀1
          exact zero_ne_one hu₀1
        have hsurj : Function.Surjective ℓ := by
          intro y
          rcases zmod2_eq_zero_or_one y with rfl | rfl
          · exact ⟨0, map_zero ℓ⟩
          · exact ⟨u₀, hu₀1⟩
        have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ℓ) = n - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
          have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.mpr hsurj
          rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
            Fintype.card_fin] at hrn
          omega
        let eK : (Fin (n - 1) → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker ℓ :=
          LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
            hker_dim])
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
            simp only [M, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
              hu₀1, mul_one, LinearMap.mem_ker.mp (eK _).property, add_zero] at hℓy
            exact hℓy
          have htail : (fun j : Fin (n - 1) => y ⟨j.val + 1, by omega⟩) = 0 := by
            apply eK.injective
            apply Subtype.ext
            simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hy0, zero_smul, zero_add] at hy
            rw [map_zero, Submodule.coe_zero]
            exact hy
          exact fin_fun_ext_shift (by omega : 1 ≤ n)
            (fun i hi => by
              have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi0, hy0]; rfl)
            htail
        let Meq : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
          LinearEquiv.ofBijective M (Finite.injective_iff_bijective.mp hMinj)
        refine ⟨(0, true, 0), ⟨by simp; omega, fun _ => rfl⟩,
          Meq.symm, f 0 • Pi.single ⟨0, by omega⟩ 1, fun x => ?_⟩
        let y := Meq.symm x
        have hxy : M y = x := Meq.apply_symm_apply x
        have hfx : f x = y ⟨0, by omega⟩ + f 0 := by
          have h1 : ℓ x = y ⟨0, by omega⟩ := by
            rw [← hxy]
            simp [M, hu₀1, LinearMap.mem_ker.mp (eK _).property]
          apply zmod2_eq_of_add_eq_zero
          calc f x + (y ⟨0, by omega⟩ + f 0) = (f x + f 0) + y ⟨0, by omega⟩ := by ring
            _ = ℓ x + y ⟨0, by omega⟩ := rfl
            _ = 0 := by rw [h1, zmod2_add_self]
        rw [hfx]
        unfold dicksonNormalForm
        have h0lt : 0 < n := by omega
        simp only [range_zero, sum_empty, zero_add, ↓reduceIte, mul_zero, h0lt, ↓reduceDIte,
          add_zero, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, y]
    · push Not at hzero
      obtain ⟨u, v, huv_ne⟩ := hzero
      have huv : quadPolarForm f u v = 1 := (zmod2_eq_zero_or_one _).resolve_left huv_ne
      let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun w => (quadPolarForm f w v, quadPolarForm f w u)
          map_add' := fun w₁ w₂ => by
            ext <;> simp [quadPolarForm_add_left hf]
          map_smul' := fun c w => by
            ext <;> simp [quadPolarForm_smul_left] }
      have hφu : φ u = (1, 0) := by
        simp [φ, huv, quadPolarForm_self]
      have hφv : φ v = (0, 1) := by
        simp [φ, quadPolarForm_self, quadPolarForm_symm f v u, huv]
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
        have hy0 : y ⟨0, by omega⟩ = 0 := by
          have := congrArg Prod.fst hφy; simpa using this
        have hy1 : y ⟨1, by omega⟩ = 0 := by
          have := congrArg Prod.snd hφy; simpa using this
        have htail : (fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩) = 0 := by
          apply eW.injective
          apply Subtype.ext
          simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hy0, hy1, zero_smul, zero_add] at hy
          rw [map_zero, Submodule.coe_zero]
          exact hy
        exact fin_fun_ext_shift (by omega : 2 ≤ n)
          (fun i hi => by
            by_cases hi0 : i.val = 0
            · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hy0]; rfl
            · rw [show i = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega), hy1]; rfl)
          htail
      let Meq : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
        LinearEquiv.ofBijective M (Finite.injective_iff_bijective.mp hMinj)
      let α : ZMod 2 := f u + f 0
      let β : ZMod 2 := f v + f 0
      let g : (Fin (n - 2) → ZMod 2) → ZMod 2 := fun z => f (eW z).val + α * β
      have hg_deg : boolAlgDeg g ≤ 2 := by
        let iW : (Fin (n - 2) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
          (LinearMap.ker φ).subtype.comp eW.toLinearMap
        have h1 : boolAlgDeg (fun z => f (iW z + 0)) ≤ 2 :=
          (boolAlgDeg_affine_le f iW 0).trans hf
        have h2 : g = (fun z => f (iW z + 0)) + (fun _ => α * β) := by
          ext z; simp [g, iW]
        rw [h2]
        exact (boolAlgDeg_add_le _ _).trans
          (max_le h1 (by rw [boolAlgDeg_const]; exact Nat.zero_le 2))
      obtain ⟨⟨h', ε, c⟩, hv', L', b', hgb⟩ := ih (n - 2) (by omega) g hg_deg
      have hv_new : ValidDicksonTriple n (h' + 1) ε c := by
        refine ⟨?_, hv'.2⟩
        have := hv'.1
        cases ε <;> simp at this ⊢ <;> omega
      let mkP (E : (Fin (n - 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 2) → ZMod 2))
          (y : Fin n → ZMod 2) (i : Fin n) : ZMod 2 :=
        if hi0 : i.val = 0 then y ⟨0, by omega⟩
        else if hi1 : i.val = 1 then y ⟨1, by omega⟩
        else E (fun j : Fin (n - 2) => y ⟨j.val + 2, by omega⟩) ⟨i.val - 2, by omega⟩
      have hmkP_inv : ∀ (E : (Fin (n - 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - 2) → ZMod 2))
          (y : Fin n → ZMod 2), mkP E.symm (mkP E y) = y := by
        intro E y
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
                (Fin.ext (by dsimp; omega))
            rw [htail, E.symm_apply_apply]
            exact congrArg y (Fin.ext (by dsimp; omega))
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
        apply zmod2_eq_of_add_eq_zero
        simpa [add_assoc] using hpol_w
      have hfab : f (a • u + b • v) = a * b + a * α + b * β + f 0 := by
        have hp : quadPolarForm f (a • u) (b • v) = a * b := by
          rw [quadPolarForm_smul_left, quadPolarForm_symm, quadPolarForm_smul_left,
            quadPolarForm_symm f v u, huv, mul_one]
        have hfa : f (a • u) = a * α + f 0 := by
          rcases zmod2_eq_zero_or_one a with ha | ha
          · simp [ha]
          · simp [ha, α, zmod2_add_cancel_right]
        have hfb : f (b • v) = b * β + f 0 := by
          rcases zmod2_eq_zero_or_one b with hb | hb
          · simp [hb]
          · simp [hb, β, zmod2_add_cancel_right]
        unfold quadPolarForm at hp
        rw [hfa, hfb] at hp
        have hp' : f (a • u + b • v) + a * α + b * β + f 0 = a * b := by
          calc f (a • u + b • v) + a * α + b * β + f 0
              = f (a • u + b • v) + a * α + b * β + f 0 + (f 0 + f 0) := by
                rw [zmod2_add_self, add_zero]
            _ = f (a • u + b • v) + (a * α + f 0) + (b * β + f 0) + f 0 := by ring
            _ = a * b := hp
        apply zmod2_eq_of_add_eq_zero
        calc f (a • u + b • v) + (a * b + a * α + b * β + f 0)
            = (f (a • u + b • v) + a * α + b * β + f 0) + a * b := by ring
          _ = 0 := by rw [hp', zmod2_add_self]
      have hfx : f x = (a + β) * (b + α) + g z := by
        rw [hfx1, hfab]
        dsimp only [g, w]
        have h00 : f 0 + f 0 = 0 := zmod2_add_self _
        have hab' : α * β + α * β = 0 := zmod2_add_self _
        calc a * b + a * α + b * β + f 0 + f (eW z).val + f 0
            = a * b + a * α + b * β + (f 0 + f 0) + f (eW z).val := by ring
          _ = a * b + a * α + b * β + (α * β + α * β) + f (eW z).val := by
              rw [h00, hab']
          _ = (a + β) * (b + α) + (f (eW z).val + α * β) := by ring
      rw [hfx, hgb z]
      let Y : Fin n → ZMod 2 := P y + b_new
      have hY0 : Y ⟨0, by omega⟩ = a + β := by simp [Y, P, mkP, b_new, a]
      have hY1 : Y ⟨1, by omega⟩ = b + α := by simp [Y, P, mkP, b_new, b]
      have hYtail : ∀ j : Fin (n - 2), Y ⟨j.val + 2, by omega⟩ = (L' z + b') j := by
        intro j
        have h0 : ¬ (j.val + 2 = 0) := by omega
        have h1 : ¬ (j.val + 2 = 1) := by omega
        simp only [Y, P, mkP, b_new, Pi.add_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, h0, h1, ↓reduceDIte]
        have heq : (⟨j.val + 2 - 2, by omega⟩ : Fin (n - 2)) = j := Fin.ext (by dsimp; omega)
        rw [heq]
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
                by omega⟩ := Fin.ext (by dsimp; omega)
          have hB : (⟨2 * (i + 1) + 1, hi'⟩ : Fin n) =
              ⟨(⟨2 * i + 1, hi⟩ : Fin (n - 2)).val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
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
                ⟨(⟨2 * h', hε⟩ : Fin (n - 2)).val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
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
  have hinv₁ := dickson_invariants_and_weight hf ht_valid ht_eq
  have hinv₂ := dickson_invariants_and_weight hf hv₂ heq₂
  have hh : h₂ = h₁ := by omega
  subst hh
  have hε : ε₂ = ε₁ := by
    cases h1 : ε₁ <;> cases h2 : ε₂
    · rfl
    · exfalso
      have hfalse := (hinv₁.2.1.mp h1)
      have := hinv₂.2.1.mpr hfalse
      rw [h2] at this; exact Bool.noConfusion this
    · exfalso
      have hfalse := (hinv₂.2.1.mp h2)
      have := hinv₁.2.1.mpr hfalse
      rw [h1] at this; exact Bool.noConfusion this
    · rfl
  subst hε
  have hc : c₂ = c₁ := by
    cases hε : ε₂
    · by_cases hn : 1 ≤ n
      · have hw₁ := hinv₁.2.2 hn
        have hw₂ := hinv₂.2.2 hn
        rw [hε] at hw₁ hw₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hw₁ hw₂
        have hpos : 0 < 2 ^ (n - 1 - h₂) := Nat.pow_pos (by omega)
        have hle : 2 ^ (n - 1 - h₂) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
        · rfl
        · exfalso; simp only [↓reduceIte, one_ne_zero] at hw₁ hw₂; omega
        · exfalso; simp only [↓reduceIte, one_ne_zero] at hw₁ hw₂; omega
        · rfl
      · have hn0 : n = 0 := by omega
        subst hn0
        have hh0 : h₂ = 0 := by have := ht_valid.1; rw [hε] at this; simp at this; omega
        subst hh0
        obtain ⟨L₁, b₁, hfg₁⟩ := ht_eq
        obtain ⟨L₂, b₂, hfg₂⟩ := heq₂
        have h1 := hfg₁ 0
        have h2 := hfg₂ 0
        simp only [dicksonNormalForm, range_zero, sum_empty, hε, Bool.false_eq_true, ↓reduceIte,
          zero_add] at h1 h2
        exact h2.symm.trans h1
    · have hc2 : c₂ = 0 := hv₂.2 hε
      have hc1 : c₁ = 0 := ht_valid.2 hε
      exact hc2.trans hc1.symm
  simp [hc]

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
  obtain ⟨⟨h', ε, c⟩, hv, heq⟩ := exists_dicksonNormalForm n f hf
  dsimp only at hv heq
  have hinv := dickson_invariants_and_weight hf hv heq
  have hh_eq : h' = h := by omega
  subst h'
  have hh : 2 * h ≤ n := by omega
  let g := dicksonNormalForm n h ε c
  have hg : boolAlgDeg g ≤ 2 := boolAlgDeg_dicksonNormalForm_le n h ε c
  obtain ⟨L, b, hfg⟩ := heq
  have hg_supp : ∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 ↔
        ∀ k : Fin (n - 2 * h),
          β ⟨2 * h + k.val, by omega⟩ = if ε = true ∧ k.val = 0 then 1 else 0 := by
    intro β
    rw [boolWalshSum_dicksonNormalForm hv β]
    constructor
    · intro hne
      by_contra hnot
      rw [ite_eq_right hnot] at hne
      exact hne rfl
    · intro hall
      rw [ite_eq_left hall]
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by decide))) ?_
      · rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          rcases zmod2_eq_zero_or_one (β ⟨2 * i.val, by omega⟩ * β ⟨2 * i.val + 1, by omega⟩)
            with h' | h' <;> rw [h'] <;> decide
  have hg_rad_val : ∀ v ∈ polarRadical g hg,
      g v + g 0 = if ε then if hε : 2 * h < n then v ⟨2 * h, hε⟩ else 0 else 0 := by
    intro v hv'
    have hv0 := (mem_polarRadical_dicksonNormalForm hh v).mp hv'
    dsimp only [g, dicksonNormalForm]
    have hsumv : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        v ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ * v ⟨2 * i + 1, hi⟩
      else 0) = 0 := Finset.sum_eq_zero fun i hi => by
        have hi1 : 2 * i + 1 < n := by have := mem_range.mp hi; omega
        simp only [hi1, ↓reduceDIte]
        rw [hv0 ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi1⟩
          (by have := mem_range.mp hi; dsimp; omega), zero_mul]
    have hsum0 : (∑ i ∈ range h, if hi : 2 * i + 1 < n then
        (0 : Fin n → ZMod 2) ⟨2 * i, Nat.lt_trans (Nat.lt_succ_self (2 * i)) hi⟩ *
          (0 : Fin n → ZMod 2) ⟨2 * i + 1, hi⟩
      else 0) = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
    have hlin0 : (if ε then if hε : 2 * h < n then (0 : Fin n → ZMod 2) ⟨2 * h, hε⟩
      else 0 else 0) = 0 := by split_ifs <;> rfl
    rw [hsumv, hsum0, hlin0, zero_add, zero_add, zero_add, zmod2_add_cancel_right]
  have hg_nz : ∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 ↔ ∀ v ∈ polarRadical g hg, g v + g 0 = dotProduct v β := by
    intro β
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
        intro heq'; have := congrArg Fin.val heq'; dsimp at this; omega
      have hgv := hall v hv'
      have hdotv : dotProduct v β = β ⟨2 * h + k.val, by omega⟩ := by
        simp [v, dotProduct, Pi.single_apply]
      have hgv_lhs : g v + g 0 = if ε = true ∧ k.val = 0 then 1 else 0 := by
        rw [hg_rad_val v hv']
        cases hε : ε
        · simp
        · have h2h : 2 * h < n := by have := hv.1; rw [hε] at this; simp at this; omega
          simp only [↓reduceIte, h2h, ↓reduceDIte, true_and, v, Pi.single_apply]
          have hiff : (⟨2 * h, h2h⟩ : Fin n) = ⟨2 * h + k.val, by omega⟩ ↔ k.val = 0 := by
            simp only [Fin.ext_iff]; omega
          exact if_congr hiff rfl rfl
      rw [hdotv, hgv_lhs] at hgv
      exact hgv.symm
  have hg_sq : ∀ β : Fin n → ZMod 2,
      boolWalshSum g β ≠ 0 → boolWalshSum g β ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h) := by
    intro β hne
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
      · intro _ _; exact mem_univ _
      · intro β₁ hβ₁ β₂ hβ₂ heq'
        have h1 := (hg_supp β₁).mp (mem_filter.mp hβ₁).2
        have h2 := (hg_supp β₂).mp (mem_filter.mp hβ₂).2
        ext j
        by_cases hj : j.val < 2 * h
        · exact congrFun heq' ⟨j.val, hj⟩
        · have hj' : (⟨2 * h + (j.val - 2 * h), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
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
    rw [hbij]
    simp [Fintype.card_pi, Fintype.card_fin]
  have hwf_eq : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α =
        zmod2Sign (dotProduct b ((dualLinearEquiv L).symm α)) *
          boolWalshSum g ((dualLinearEquiv L).symm α) := fun α => by
    simpa using boolWalshSum_affine L b hfg ((dualLinearEquiv L).symm α)
  have hf_nz : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 ↔ ∀ u ∈ polarRadical f hf, f u + f 0 = dotProduct u α := by
    intro α
    let β := (dualLinearEquiv L).symm α
    have hα : dualLinearEquiv L β = α := (dualLinearEquiv L).apply_symm_apply α
    have hsign_ne : zmod2Sign (dotProduct b β) ≠ 0 := by
      rcases zmod2_eq_zero_or_one (dotProduct b β) with h' | h' <;> rw [h'] <;> decide
    rw [hwf_eq α, mul_ne_zero_iff, and_iff_right hsign_ne, hg_nz β]
    constructor
    · intro hall u hu
      have hLu : L u ∈ polarRadical g hg := (mem_polarRadical_of_affine hf hg L b hfg u).mp hu
      rw [radical_val_eq_of_affine hf hg L b hfg hu, hall (L u) hLu, ← hα]
      exact (dotProduct_dualLinearMap L.toLinearMap u β).symm
    · intro hall v hv'
      let u := L.symm v
      have hu : u ∈ polarRadical f hf := by
        rw [mem_polarRadical_of_affine hf hg L b hfg]; simpa [u] using hv'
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
      rcases zmod2_eq_zero_or_one (dotProduct b β) with h' | h' <;> rw [h'] <;> decide
  have hf_sq : ∀ α : Fin n → ZMod 2,
      boolWalshSum f α ≠ 0 → boolWalshSum f α ^ 2 = (2 : ℤ) ^ (2 * n - 2 * h) := by
    intro α hne
    have hw := hwf_eq α
    have hβne : boolWalshSum g ((dualLinearEquiv L).symm α) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw; exact hne hw
    rw [hw, mul_pow, zmod2Sign_sq, one_mul]
    exact hg_sq _ hβne
  refine ⟨hf_nz, hf_card, hf_sq, ?_⟩
  constructor
  · intro hbent
    have hall : ∀ α : Fin n → ZMod 2, boolWalshSum f α ≠ 0 := by
      intro α h0
      have hsq := hbent α
      rw [h0, zero_pow (by decide)] at hsq
      exact (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) hsq.symm
    have hfilt : (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f α ≠ 0) = univ := by
      ext α; simp [hall α]
    rw [hfilt, Finset.card_univ, Fintype.card_pi] at hf_card
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hf_card
    have h2hn : 2 * h = n := Nat.pow_right_injective (by omega : 1 < 2) hf_card.symm
    have hfr0 : Module.finrank (ZMod 2) (polarRadical f hf) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hfr0
  · intro hbot
    have hfr0 : Module.finrank (ZMod 2) (polarRadical f hf) = 0 := by
      rw [hbot]; exact finrank_bot _ _
    have h2hn : 2 * h = n := by omega
    intro α
    have hne : boolWalshSum f α ≠ 0 := by
      rw [hf_nz α]
      intro u hu
      rw [hbot, Submodule.mem_bot] at hu
      subst hu
      simp [zmod2_add_self]
    have hsq := hf_sq α hne
    have hexp : 2 * n - 2 * h = n := by omega
    rw [hexp] at hsq
    exact hsq

/-! ### Sloane–Berlekamp (1970) exact weight enumerator of `RM(2, n)` -/

/-! #### Private Section 3: Alternating forms, symplectic frame double counting, and `RM(2, n)` -/

private theorem card_boolAlgDeg_le_two (n : ℕ) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).card =
      2 ^ (1 + n + n.choose 2) := by
  let S2 : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) => S.card ≤ 2
  have hS2_card : S2.card = 1 + n + n.choose 2 := by
    have hsplit : S2 = (univ.powersetCard 0 ∪ univ.powersetCard 1) ∪ univ.powersetCard 2 := by
      ext S
      simp only [S2, mem_filter, mem_univ, true_and, mem_union, mem_powersetCard,
        Finset.subset_univ]
      omega
    have hd01 : Disjoint (univ.powersetCard 0 : Finset (Finset (Fin n))) (univ.powersetCard 1) := by
      rw [Finset.disjoint_left]
      intro S h0 h1
      have c0 := (mem_powersetCard.mp h0).2
      have c1 := (mem_powersetCard.mp h1).2
      omega
    have hd012 : Disjoint ((univ.powersetCard 0 : Finset (Finset (Fin n))) ∪ univ.powersetCard 1)
        (univ.powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro S h01 h2
      have c2 := (mem_powersetCard.mp h2).2
      rcases mem_union.mp h01 with h0 | h1
      · have c0 := (mem_powersetCard.mp h0).2; omega
      · have c1 := (mem_powersetCard.mp h1).2; omega
    rw [hsplit, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    simp
  have hbij : (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).card =
      (univ : Finset (S2 → ZMod 2)).card := by
    refine Finset.card_bij (fun f _ (S : S2) => boolAnfCoeff f S.val) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      have hd₁ : boolAlgDeg f₁ ≤ 2 := (mem_filter.mp hf₁).2
      have hd₂ : boolAlgDeg f₂ ≤ 2 := (mem_filter.mp hf₂).2
      ext x
      rw [anf_expansion f₁ x, anf_expansion f₂ x]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : S.card ≤ 2
      · have hmem : S ∈ S2 := mem_filter.mpr ⟨mem_univ _, hS⟩
        have hc := congrFun heq ⟨S, hmem⟩
        rw [hc]
      · rw [(boolAlgDeg_le_iff f₁ 2).mp hd₁ S (by omega),
          (boolAlgDeg_le_iff f₂ 2).mp hd₂ S (by omega)]
    · intro c _
      let f : (Fin n → ZMod 2) → ZMod 2 :=
        fun x => ∑ S : Finset (Fin n),
          (if hS : S ∈ S2 then c ⟨S, hS⟩ else 0) * ∏ i ∈ S, x i
      refine ⟨f, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        refine boolAlgDeg_le_of_sum_monomials f (fun S => if hS : S ∈ S2 then c ⟨S, hS⟩ else 0)
          ?_ (fun _ => rfl)
        intro S hS
        have hnot : S ∉ S2 := by
          simp only [S2, mem_filter, mem_univ, true_and, not_le]
          exact hS
        simp [hnot]
      · ext ⟨S, hS⟩
        rw [boolAnfCoeff_unique f (fun T => if hT : T ∈ S2 then c ⟨T, hT⟩ else 0) (fun _ => rfl) S]
        simp [hS]
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS2_card]

private def IsAltSymBilin {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Prop :=
  (∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂) ∧
  (∀ u v, B u v = B v u) ∧
  (∀ u, B u u = 0)

private instance instDecidableIsAltSymBilin {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Decidable (IsAltSymBilin B) :=
  inferInstanceAs (Decidable
    ((∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂) ∧
     (∀ u v, B u v = B v u) ∧
     (∀ u, B u u = 0)))

private theorem isAltSymBilin_add_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u₁ u₂ v : Fin n → ZMod 2) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by
  rw [hB.2.1, hB.1, hB.2.1 v u₁, hB.2.1 v u₂]

private theorem isAltSymBilin_zero_right {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u : Fin n → ZMod 2) : B u 0 = 0 := by
  have h := hB.1 u 0 0
  rw [add_zero] at h
  have h' := congrArg (· + B u 0) h
  simp only [zmod2_add_self, zero_add] at h'
  exact h'.symm

private theorem isAltSymBilin_zero_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (v : Fin n → ZMod 2) : B 0 v = 0 := by
  rw [hB.2.1]; exact isAltSymBilin_zero_right hB v

private theorem isAltSymBilin_smul_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (c : ZMod 2) (u v : Fin n → ZMod 2) : B (c • u) v = c * B u v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [isAltSymBilin_zero_left hB]
  · simp

private theorem isAltSymBilin_smul_right {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (c : ZMod 2) (u v : Fin n → ZMod 2) : B u (c • v) = c * B u v := by
  rw [hB.2.1, isAltSymBilin_smul_left hB, hB.2.1]

private theorem isAltSymBilin_sum_left {n : ℕ} {ι : Type*}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (s : Finset ι) (g : ι → Fin n → ZMod 2) (v : Fin n → ZMod 2) :
    B (∑ i ∈ s, g i) v = ∑ i ∈ s, B (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isAltSymBilin_zero_left hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, isAltSymBilin_add_left hB, ih]

private theorem isAltSymBilin_sum_right {n : ℕ} {ι : Type*}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u : Fin n → ZMod 2) (s : Finset ι) (g : ι → Fin n → ZMod 2) :
    B u (∑ i ∈ s, g i) = ∑ i ∈ s, B u (g i) := by
  rw [hB.2.1, isAltSymBilin_sum_left hB]
  exact sum_congr rfl fun i _ => hB.2.1 _ _

private def altRad {n : ℕ} {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2}
    (hB : IsAltSymBilin B) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | ∀ v, B u v = 0}
  zero_mem' v := isAltSymBilin_zero_left hB v
  add_mem' {u₁ u₂} hu₁ hu₂ v := by rw [isAltSymBilin_add_left hB, hu₁ v, hu₂ v, add_zero]
  smul_mem' c {u} hu v := by rw [isAltSymBilin_smul_left hB, hu v, mul_zero]

private theorem card_submodule_eq_pow_finrank {n : ℕ}
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ S)] :
    (univ.filter fun u : Fin n → ZMod 2 => u ∈ S).card =
      2 ^ Module.finrank (ZMod 2) S := by
  let e : S ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) S) → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have h1 : (univ.filter fun u : Fin n → ZMod 2 => u ∈ S).card = Fintype.card S := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e.toEquiv, Fintype.card_pi]
  simp [Fintype.card_fin]

private def quadOfAlt {n : ℕ} (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
    B (Pi.single i 1) (Pi.single j 1) * (x i * x j)

private theorem boolAlgDeg_quadOfAlt_le {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (quadOfAlt B) ≤ 2 := by
  have hinner : ∀ (s : Finset (Fin n)) (i : Fin n),
      boolAlgDeg (fun x : Fin n → ZMod 2 =>
        ∑ j ∈ s, B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) ≤ 2 := by
    intro s i
    induction s using Finset.induction_on with
    | empty => simp [boolAlgDeg_const]
    | @insert j s hj ih =>
      have heq : (fun x : Fin n → ZMod 2 =>
          ∑ k ∈ insert j s, B (Pi.single i 1) (Pi.single k 1) * (x i * x k)) =
          (fun x => B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) +
          (fun x => ∑ k ∈ s, B (Pi.single i 1) (Pi.single k 1) * (x i * x k)) := by
        ext x; exact Finset.sum_insert hj
      rw [heq]
      refine (boolAlgDeg_add_le _ _).trans (max_le ?_ ih)
      calc boolAlgDeg (fun x => B (Pi.single i 1) (Pi.single j 1) * (x i * x j))
          ≤ boolAlgDeg (fun _ : Fin n → ZMod 2 => B (Pi.single i 1) (Pi.single j 1)) +
              boolAlgDeg (fun x => x i * x j) := boolAlgDeg_mul_le _ _
        _ ≤ 0 + (1 + 1) := Nat.add_le_add (le_of_eq (boolAlgDeg_const _))
            ((boolAlgDeg_mul_le _ _).trans
              (Nat.add_le_add (boolAlgDeg_coord_le_one i) (boolAlgDeg_coord_le_one j)))
        _ = 2 := rfl
  have houter : ∀ s : Finset (Fin n),
      boolAlgDeg (fun x : Fin n → ZMod 2 =>
        ∑ i ∈ s, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
          B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) ≤ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [boolAlgDeg_const]
    | @insert i s hi ih =>
      have heq : (fun x : Fin n → ZMod 2 =>
          ∑ a ∈ insert i s, ∑ j ∈ univ.filter (fun j : Fin n => a < j),
            B (Pi.single a 1) (Pi.single j 1) * (x a * x j)) =
          (fun x => ∑ j ∈ univ.filter (fun j : Fin n => i < j),
            B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) +
          (fun x => ∑ a ∈ s, ∑ j ∈ univ.filter (fun j : Fin n => a < j),
            B (Pi.single a 1) (Pi.single j 1) * (x a * x j)) := by
        ext x; exact Finset.sum_insert hi
      rw [heq]
      exact (boolAlgDeg_add_le _ _).trans (max_le (hinner _ i) ih)
  exact houter univ

private theorem quadPolarForm_quadOfAlt {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B) :
    quadPolarForm (quadOfAlt B) = B := by
  ext u v
  have hpair : ∀ x₁ x₂ y₁ y₂ : ZMod 2,
      (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ = x₁ * y₂ + y₁ * x₂ :=
    fun x₁ x₂ y₁ y₂ => by
      fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
  have hpol : quadPolarForm (quadOfAlt B) u v =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j + v i * u j) := by
    unfold quadPolarForm quadOfAlt
    simp only [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    rw [← mul_add, ← mul_add]
    congr 1
    exact hpair (u i) (u j) (v i) (v j)
  rw [hpol]
  have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ZMod 2) := by
    ext k; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ZMod 2) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hu, hv, isAltSymBilin_sum_left hB]
  have hBexp : (∑ i : Fin n, B (u i • Pi.single i 1) (∑ j : Fin n, v j • Pi.single j 1)) =
      ∑ i : Fin n, ∑ j : Fin n, B (Pi.single i 1) (Pi.single j 1) * (u i * v j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [isAltSymBilin_sum_right hB]
    refine sum_congr rfl fun j _ => ?_
    rw [isAltSymBilin_smul_left hB, isAltSymBilin_smul_right hB]
    ring
  rw [hBexp]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) =
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) +
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hdisj : Disjoint (univ.filter fun j : Fin n => i < j)
        (univ.filter fun j : Fin n => j < i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hnot
    have hij : i = j := le_antisymm hnot.2 hnot.1
    subst hij
    rw [hB.2.2, zero_mul]
  rw [hsplit]
  have hswap : (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (v i * u j) := by
    have h1 : ∀ f : Fin n → Fin n → ZMod 2,
        (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i), f i j) =
        ∑ j : Fin n, ∑ i ∈ univ.filter (fun i : Fin n => j < i), f i j := by
      intro f
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hB.2.1 (Pi.single j 1) (Pi.single i 1), mul_comm (u j) (v i)]
  rw [hswap, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => by ring

private theorem card_fiber_weight_of_alt {n h : ℕ} (hh1 : 1 ≤ h) (hhn : 2 * h ≤ n)
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) (hB : IsAltSymBilin B)
    (hrad : (univ.filter fun u : Fin n → ZMod 2 => ∀ v, B u v = 0).card = 2 ^ (n - 2 * h)) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
      boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h)).card = 2 ^ (2 * h) ∧
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
      boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)).card = 2 ^ (2 * h) := by
  let f₀ := quadOfAlt B
  have hf₀ : boolAlgDeg f₀ ≤ 2 := boolAlgDeg_quadOfAlt_le B
  have hpol₀ : quadPolarForm f₀ = B := quadPolarForm_quadOfAlt hB
  have hfr : Module.finrank (ZMod 2) (polarRadical f₀ hf₀) = n - 2 * h := by
    classical
    have hcard := card_submodule_eq_pow_finrank (polarRadical f₀ hf₀)
    have heq : (univ.filter fun u : Fin n → ZMod 2 => u ∈ polarRadical f₀ hf₀) =
        univ.filter fun u : Fin n → ZMod 2 => ∀ v, B u v = 0 := by
      ext u
      simp only [mem_filter, mem_univ, true_and]
      change (∀ v, quadPolarForm f₀ u v = 0) ↔ ∀ v, B u v = 0
      rw [hpol₀]
    rw [heq, hrad] at hcard
    exact Nat.pow_right_injective (by omega : 1 < 2) hcard.symm
  have hrank : 2 * h + Module.finrank (ZMod 2) (polarRadical f₀ hf₀) = n := by omega
  have hspec := quadratic_boolWalshSum_spectrum hf₀ hrank
  have hS_card : (univ.filter fun α : Fin n → ZMod 2 => boolWalshSum f₀ α ≠ 0).card =
      2 ^ (2 * h) := hspec.2.1
  have hval_pm : ∀ α : Fin n → ZMod 2, boolWalshSum f₀ α ≠ 0 →
      boolWalshSum f₀ α = (2 : ℤ) ^ (n - h) ∨ boolWalshSum f₀ α = -((2 : ℤ) ^ (n - h)) := by
    intro α hne
    have hsq := hspec.2.2.1 α hne
    have hexp : (2 : ℤ) ^ (2 * n - 2 * h) = ((2 : ℤ) ^ (n - h)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [hexp] at hsq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hwt_iff : ∀ f : (Fin n → ZMod 2) → ZMod 2,
      (boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ↔
        boolWalshSum f 0 = (2 : ℤ) ^ (n - h)) ∧
      (boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h) ↔
        boolWalshSum f 0 = -((2 : ℤ) ^ (n - h))) := by
    intro f
    rw [show n - 1 - h = (n - h) - 1 by omega]
    exact ⟨boolHammingWeight_eq_sub_iff_walsh_zero (by omega) (by omega) (by omega) f,
      boolHammingWeight_eq_add_iff_walsh_zero (by omega) (by omega) f⟩
  have hfib_iff : ∀ f : (Fin n → ZMod 2) → ZMod 2,
      (boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B) ↔
        ∃ (α : Fin n → ZMod 2) (c : ZMod 2), ∀ x, f x = f₀ x + dotProduct x α + c := by
    intro f
    constructor
    · rintro ⟨hf, hpol⟩
      let g : (Fin n → ZMod 2) → ZMod 2 := fun x => f x + f₀ x
      have hg0 : ∀ u v, quadPolarForm g u v = 0 := by
        intro u v
        have heq : quadPolarForm f u v = quadPolarForm f₀ u v := by rw [hpol, hpol₀]
        unfold quadPolarForm at heq ⊢
        dsimp only [g]
        calc (f (u + v) + f₀ (u + v)) + (f u + f₀ u) + (f v + f₀ v) + (f 0 + f₀ 0)
            = (f (u + v) + f u + f v + f 0) + (f₀ (u + v) + f₀ u + f₀ v + f₀ 0) := by ring
          _ = 0 := by rw [heq, zmod2_add_self]
      let α : Fin n → ZMod 2 := fun i => g (Pi.single i 1) + g 0
      let c : ZMod 2 := g 0
      have hlin : ∀ u v, g (u + v) + g 0 = (g u + g 0) + (g v + g 0) := by
        intro u v
        have h := hg0 u v
        unfold quadPolarForm at h
        apply zmod2_eq_of_add_eq_zero
        calc g (u + v) + g 0 + ((g u + g 0) + (g v + g 0))
            = (g (u + v) + g u + g v + g 0) + (g 0 + g 0) := by ring
          _ = 0 := by rw [h, zmod2_add_self, add_zero]
      have hg_eq : ∀ x, g x + g 0 = dotProduct x α := by
        intro x
        have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
          ext k; simp [Pi.single_apply]
        have hsum_g : ∀ s : Finset (Fin n),
            g (∑ i ∈ s, x i • Pi.single i (1 : ZMod 2)) + g 0 =
              ∑ i ∈ s, x i * α i := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [zmod2_add_self]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, hlin, ih]
            congr 1
            rcases zmod2_eq_zero_or_one (x i) with h0 | h1
            · simp [h0, zmod2_add_self]
            · simp [h1, α]
        conv_lhs => rw [hx]
        exact hsum_g univ
      refine ⟨α, c, fun x => ?_⟩
      have hx := hg_eq x
      dsimp only [g, c] at hx ⊢
      apply zmod2_eq_of_add_eq_zero
      calc f x + (f₀ x + dotProduct x α + (f 0 + f₀ 0))
          = (f x + f₀ x + (f 0 + f₀ 0)) + dotProduct x α := by ring
        _ = 0 := by rw [hx, zmod2_add_self]
    · rintro ⟨α, c, hfeq⟩
      have hlin_deg : boolAlgDeg (fun x : Fin n → ZMod 2 => dotProduct x α) ≤ 1 := by
        have hsum : ∀ s : Finset (Fin n),
            boolAlgDeg (fun x : Fin n → ZMod 2 => ∑ i ∈ s, x i * α i) ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [boolAlgDeg_const]
          | @insert i s hi ih =>
            have heq : (fun x : Fin n → ZMod 2 => ∑ j ∈ insert i s, x j * α j) =
                (fun x => x i * α i) + (fun x => ∑ j ∈ s, x j * α j) := by
              ext x; exact Finset.sum_insert hi
            rw [heq]
            refine (boolAlgDeg_add_le _ _).trans (max_le ?_ ih)
            calc boolAlgDeg (fun x => x i * α i)
                ≤ boolAlgDeg (fun x => x i) + boolAlgDeg (fun _ : Fin n → ZMod 2 => α i) :=
                  boolAlgDeg_mul_le _ _
              _ ≤ 1 + 0 := Nat.add_le_add (boolAlgDeg_coord_le_one i)
                  (le_of_eq (boolAlgDeg_const _))
              _ = 1 := rfl
        exact hsum univ
      have hfun : f = (f₀ + (fun x => dotProduct x α)) + (fun _ => c) := funext hfeq
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact (boolAlgDeg_add_le _ _).trans
          (max_le ((boolAlgDeg_add_le _ _).trans (max_le hf₀ (hlin_deg.trans (by omega))))
            (by rw [boolAlgDeg_const]; exact Nat.zero_le 2))
      · ext u v
        rw [← hpol₀]
        unfold quadPolarForm
        rw [hfeq (u + v), hfeq u, hfeq v, hfeq 0, add_dotProduct, zero_dotProduct]
        have h1 : ∀ a b c₀ : ZMod 2,
            (a + b + c₀) + (a + c₀) + (b + c₀) + (0 + c₀) = 0 := fun a b c₀ => by
          fin_cases a <;> fin_cases b <;> fin_cases c₀ <;> rfl
        have hz := h1 (dotProduct u α) (dotProduct v α) c
        calc (f₀ (u + v) + (dotProduct u α + dotProduct v α) + c) +
              (f₀ u + dotProduct u α + c) + (f₀ v + dotProduct v α + c) + (f₀ 0 + 0 + c)
            = (f₀ (u + v) + f₀ u + f₀ v + f₀ 0) +
              ((dotProduct u α + dotProduct v α + c) + (dotProduct u α + c) +
                (dotProduct v α + c) + (0 + c)) := by ring
          _ = f₀ (u + v) + f₀ u + f₀ v + f₀ 0 := by rw [hz, add_zero]
  have hwalsh_shift : ∀ (α : Fin n → ZMod 2) (c : ZMod 2),
      boolWalshSum (fun x => f₀ x + dotProduct x α + c) 0 =
        zmod2Sign c * boolWalshSum f₀ α := by
    intro α c
    rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [dotProduct_zero, add_zero]
    rw [← zmod2Sign_add, add_comm c]
  have hbij_sign : ∀ s : ℤ, s = 1 ∨ s = -1 →
      (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
        boolWalshSum f 0 = s * (2 : ℤ) ^ (n - h)).card = 2 ^ (2 * h) := by
    intro s hs
    rw [← hS_card]
    symm
    refine Finset.card_bij
      (fun α _ x => f₀ x + dotProduct x α +
        if boolWalshSum f₀ α = s * (2 : ℤ) ^ (n - h) then 0 else 1) ?_ ?_ ?_
    · intro α hα
      have hne : boolWalshSum f₀ α ≠ 0 := (mem_filter.mp hα).2
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · exact ((hfib_iff _).mpr ⟨α, _, fun _ => rfl⟩).1
      · exact ((hfib_iff _).mpr ⟨α, _, fun _ => rfl⟩).2
      · rw [hwalsh_shift]
        rcases hval_pm α hne with hpos | hneg <;> rcases hs with rfl | rfl
        · simp [hpos, zmod2Sign_zero]
        · have hne' : (2 : ℤ) ^ (n - h) ≠ -((2 : ℤ) ^ (n - h)) := by
            have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (n - h) := by positivity
            linarith only [hpos2]
          simp [hpos, hne', zmod2Sign_one]
        · have hne' : -((2 : ℤ) ^ (n - h)) ≠ (2 : ℤ) ^ (n - h) := by
            have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (n - h) := by positivity
            linarith only [hpos2]
          simp [hneg, hne', zmod2Sign_one]
        · simp [hneg, zmod2Sign_zero]
    · intro α₁ _ α₂ _ heq
      have h0 := congrFun heq 0
      simp only [zero_dotProduct, add_zero] at h0
      have hc_eq : (if boolWalshSum f₀ α₁ = s * (2 : ℤ) ^ (n - h) then (0 : ZMod 2) else 1) =
          if boolWalshSum f₀ α₂ = s * (2 : ℤ) ^ (n - h) then 0 else 1 := by
        have := congrArg (f₀ 0 + ·) h0
        simpa [zmod2_add_cancel_left] using this
      ext i
      have hi := congrFun heq (Pi.single i 1)
      rw [hc_eq] at hi
      have h1 := congrArg (· + if boolWalshSum f₀ α₂ = s * (2 : ℤ) ^ (n - h) then 0 else 1) hi
      simp only [zmod2_add_cancel_right] at h1
      have h2 := congrArg (f₀ (Pi.single i 1) + ·) h1
      simp only [zmod2_add_cancel_left] at h2
      simpa [dotProduct, Pi.single_apply] using h2
    · intro f hf
      rcases (mem_filter.mp hf).2 with ⟨hdeg, hpol, hws⟩
      obtain ⟨α, c, hfeq⟩ := (hfib_iff f).mp ⟨hdeg, hpol⟩
      have hfun : f = fun x => f₀ x + dotProduct x α + c := funext hfeq
      rw [hfun, hwalsh_shift] at hws
      have hne : boolWalshSum f₀ α ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hws
        have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
        exact mul_ne_zero hsne (pow_ne_zero _ (by decide)) hws.symm
      refine ⟨α, mem_filter.mpr ⟨mem_univ _, hne⟩, ?_⟩
      ext x
      rw [hfeq x]
      congr 1
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (n - h) := by positivity
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zmod2Sign_zero, one_mul] at hws
        simp [hws]
      · rw [zmod2Sign_one, neg_one_mul] at hws
        have hne' : boolWalshSum f₀ α ≠ s * (2 : ℤ) ^ (n - h) := by
          rcases hs with rfl | rfl <;> linarith only [hws, h2pos]
        simp [hne']
  constructor
  · have h1 := hbij_sign 1 (Or.inl rfl)
    simp only [one_mul] at h1
    rw [← h1]
    congr 1; ext f; simp [hwt_iff f]
  · have h2 := hbij_sign (-1) (Or.inr rfl)
    simp only [neg_one_mul] at h2
    rw [← h2]
    congr 1; ext f; simp [hwt_iff f]

private def swapBit (k : ℕ) : ℕ :=
  if k % 2 = 0 then k + 1 else k - 1

private theorem swapBit_lt {h : ℕ} {k : ℕ} (hk : k < 2 * h) : swapBit k < 2 * h := by
  unfold swapBit; split_ifs <;> omega

private theorem swapBit_swapBit (k : ℕ) : swapBit (swapBit k) = k := by
  unfold swapBit
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    simp [h, h1]
  · have h1 : (k - 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

private def IsSympFrameOf {n h : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (v : Fin (2 * h) → (Fin n → ZMod 2)) : Prop :=
  ∀ i j : Fin (2 * h), B (v i) (v j) = if j.val = swapBit i.val then 1 else 0

private instance instDecidableIsSympFrameOf {n h : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (v : Fin (2 * h) → (Fin n → ZMod 2)) : Decidable (IsSympFrameOf B v) :=
  inferInstanceAs (Decidable (∀ i j : Fin (2 * h),
    B (v i) (v j) = if j.val = swapBit i.val then 1 else 0))

private theorem card_sympFrames_of_alt {n h : ℕ} (hh : 2 * h ≤ n) :
    ∀ (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2), IsAltSymBilin B →
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) →
      (univ.filter fun v : Fin (2 * h) → (Fin n → ZMod 2) => IsSympFrameOf B v).card =
        ∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) := by
  induction h generalizing n with
  | zero =>
    intro B _ _
    have huniq : (univ.filter fun v : Fin (2 * 0) → (Fin n → ZMod 2) => IsSympFrameOf B v) =
        univ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, iff_true]
      intro i; exact i.elim0
    rw [huniq, Finset.card_univ, Fintype.card_pi]
    simp
  | succ h ih =>
    classical
    intro B hB hrad
    have hrad_card : (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card =
        2 ^ (n - 2 * (h + 1)) := hrad
    have hchoice_e0 : (univ.filter fun e₀ : Fin n → ZMod 2 => ∃ w, B e₀ w ≠ 0).card =
        2 ^ n - 2 ^ (n - 2 * (h + 1)) := by
      have htot : (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
        simp [Fintype.card_pi, Fintype.card_fin]
      have hdisj : Disjoint (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0)
          (univ.filter fun u : Fin n → ZMod 2 => ∃ w, B u w ≠ 0) := by
        rw [Finset.disjoint_left]
        rintro u h1 h2
        obtain ⟨w, hw⟩ := (mem_filter.mp h2).2
        exact hw ((mem_filter.mp h1).2 w)
      have hunion : (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0) ∪
          (univ.filter fun u : Fin n → ZMod 2 => ∃ w, B u w ≠ 0) = univ := by
        ext u
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_cases hall : ∀ w, B u w = 0
        · exact Or.inl hall
        · push Not at hall; exact Or.inr hall
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, htot, hrad_card] at hsum
      omega
    have hfiber_e0 : ∀ e₀ : Fin n → ZMod 2, (∃ w, B e₀ w ≠ 0) →
        (univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1).card = 2 ^ (n - 1) := by
      intro e₀ ⟨w₀, hw₀⟩
      have hw₀1 : B e₀ w₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hw₀
      let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun w => B e₀ w
          map_add' := fun w₁ w₂ => hB.1 e₀ w₁ w₂
          map_smul' := fun c w => isAltSymBilin_smul_right hB c e₀ w }
      have hsurj : Function.Surjective ℓ := by
        intro y
        rcases zmod2_eq_zero_or_one y with rfl | rfl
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
          rw [hB.1, hd₀.2, hw₀1, zmod2_add_self]
        · intro d₁ _ d₂ _ h'
          have := congrArg (· + w₀) h'
          simpa [zmod2_add_cancel_right] using this
        · intro u hu
          refine ⟨u + w₀, ?_, by ext i; exact zmod2_add_cancel_right (u i) (w₀ i)⟩
          rw [mem_filter] at hu ⊢
          refine ⟨mem_univ _, ?_⟩
          have hu0 : B e₀ u = 0 := hu.2
          rw [hB.1, hu0, hw₀1, zero_add]
      rw [hbij, card_submodule_eq_pow_finrank, hker]
    have htail_count : ∀ (e₀ d₀ : Fin n → ZMod 2), B e₀ d₀ = 1 →
        (univ.filter fun v' : Fin (2 * h) → (Fin n → ZMod 2) =>
          IsSympFrameOf B v' ∧ (∀ k, B e₀ (v' k) = 0 ∧ B d₀ (v' k) = 0)).card =
        ∏ j ∈ range h,
          (2 ^ ((n - 2) - 2 * j) - 2 ^ ((n - 2) - 2 * h)) * 2 ^ ((n - 2) - 2 * j - 1) := by
      intro e₀ d₀ hed
      let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun w => (B w d₀, B w e₀)
          map_add' := fun w₁ w₂ => by ext <;> simp [isAltSymBilin_add_left hB]
          map_smul' := fun c w => by ext <;> simp [isAltSymBilin_smul_left hB] }
      have hφe : φ e₀ = (1, 0) := by simp [φ, hed, hB.2.2]
      have hφd : φ d₀ = (0, 1) := by simp [φ, hB.2.2, hB.2.1 d₀ e₀, hed]
      have hsurj : Function.Surjective φ := by
        rintro ⟨a, b⟩
        refine ⟨a • e₀ + b • d₀, ?_⟩
        rw [map_add, map_smul, map_smul, hφe, hφd]; ext <;> simp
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
        ⟨fun x y₁ y₂ => by simp [BW, hB.1],
         fun x y => hB.2.1 _ _,
         fun x => hB.2.2 _⟩
      have hBW_rad : (univ.filter fun x : Fin (n - 2) → ZMod 2 => ∀ y, BW x y = 0).card =
          2 ^ ((n - 2) - 2 * h) := by
        have hexp : (n - 2) - 2 * h = n - 2 * (h + 1) := by omega
        rw [hexp, ← hrad_card]
        refine Finset.card_bij (fun x _ => (eW x).val) ?_ ?_ ?_
        · intro x hx
          have hx' := (mem_filter.mp hx).2
          rw [mem_filter]
          refine ⟨mem_univ _, fun w => ?_⟩
          let w' : Fin n → ZMod 2 := w + B w d₀ • e₀ + B w e₀ • d₀
          have hw' : w' ∈ LinearMap.ker φ := by
            rw [LinearMap.mem_ker]
            ext
            · simp only [φ, w', LinearMap.coe_mk, AddHom.coe_mk, isAltSymBilin_add_left hB,
                isAltSymBilin_smul_left hB, hed, hB.2.2, mul_one, mul_zero, add_zero,
                zmod2_add_self, Prod.fst_zero]
            · simp only [φ, w', LinearMap.coe_mk, AddHom.coe_mk, isAltSymBilin_add_left hB,
                isAltSymBilin_smul_left hB, hB.2.2, hB.2.1 d₀ e₀, hed, mul_zero, mul_one,
                add_zero, zmod2_add_self, Prod.snd_zero]
          have hx_e0 : B (eW x).val e₀ = 0 :=
            congrArg Prod.snd (LinearMap.mem_ker.mp (eW x).property)
          have hx_d0 : B (eW x).val d₀ = 0 :=
            congrArg Prod.fst (LinearMap.mem_ker.mp (eW x).property)
          have hxw' : B (eW x).val w' = 0 := by
            have := hx' (eW.symm ⟨w', hw'⟩)
            dsimp only [BW] at this
            rwa [eW.apply_symm_apply] at this
          dsimp only [w'] at hxw'
          rw [hB.1, hB.1, isAltSymBilin_smul_right hB, isAltSymBilin_smul_right hB,
            hx_e0, hx_d0, mul_zero, mul_zero, add_zero, add_zero] at hxw'
          exact hxw'
        · intro x₁ _ x₂ _ h'
          exact eW.injective (Subtype.ext h')
        · intro u hu
          have hu0 := (mem_filter.mp hu).2
          have huW : u ∈ LinearMap.ker φ := by
            rw [LinearMap.mem_ker]; ext <;> simp [φ, hu0]
          refine ⟨eW.symm ⟨u, huW⟩, ?_, by simp⟩
          rw [mem_filter]
          refine ⟨mem_univ _, fun y => ?_⟩
          simp [BW, hu0]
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
        exact ⟨by rw [hB.2.1]; exact congrArg Prod.snd hker,
               by rw [hB.2.1]; exact congrArg Prod.fst hker⟩
      · intro u₁ _ u₂ _ h'
        ext k i
        have hk : (eW (u₁ k)).val = (eW (u₂ k)).val := congrFun h' k
        exact congrFun (eW.injective (Subtype.ext hk)) i
      · intro v' hv'
        rcases (mem_filter.mp hv').2 with ⟨hfr, horth⟩
        have hmem : ∀ k, v' k ∈ LinearMap.ker φ := by
          intro k
          rw [LinearMap.mem_ker]
          ext
          · simp [φ, hB.2.1 (v' k) d₀, (horth k).2]
          · simp [φ, hB.2.1 (v' k) e₀, (horth k).1]
        refine ⟨fun k => eW.symm ⟨v' k, hmem k⟩, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, fun i j => ?_⟩
          simp [BW, hfr i j]
        · ext k i
          simp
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
      unfold swapBit; simp only [Nat.add_mod_right]; split_ifs <;> omega
    have hswap_ge2 : ∀ k : ℕ, 2 ≤ k → 2 ≤ swapBit k := fun k hk => by
      rw [show k = (k - 2) + 2 by omega, hswap_add2]; exact Nat.le_add_left 2 _
    have hbij_triple : S_all.card = S_triple.card := by
      refine Finset.card_bij
        (fun v _ => ⟨⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩⟩,
          fun k : Fin (2 * h) => v ⟨k.val + 2, by omega⟩⟩) ?_ ?_ ?_
      · intro v hv
        have hfr := (mem_filter.mp hv).2
        have h01 : B (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = 1 := by
          have := hfr ⟨0, by omega⟩ ⟨1, by omega⟩
          simpa [swapBit] using this
        rw [Finset.mem_sigma, Finset.mem_sigma, mem_filter, mem_filter, mem_filter]
        refine ⟨⟨⟨mem_univ _, ⟨v ⟨1, by omega⟩, by rw [h01]; exact one_ne_zero⟩⟩,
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
          have hne1 : k.val + 2 ≠ swapBit 0 := by unfold swapBit; simp
          have hne0 : k.val + 2 ≠ swapBit 1 := by unfold swapBit; simp
          exact ⟨by simpa [hne1] using h0k, by simpa [hne0] using h1k⟩
      · intro v₁ _ v₂ _ h'
        have hp : (⟨v₁ ⟨0, by omega⟩, v₁ ⟨1, by omega⟩⟩ :
            Sigma fun _ : Fin n → ZMod 2 => Fin n → ZMod 2) =
            ⟨v₂ ⟨0, by omega⟩, v₂ ⟨1, by omega⟩⟩ := congrArg Sigma.fst h'
        have h0 : v₁ ⟨0, by omega⟩ = v₂ ⟨0, by omega⟩ := congrArg Sigma.fst hp
        have h1 : v₁ ⟨1, by omega⟩ = v₂ ⟨1, by omega⟩ := by
          have := congrArg Sigma.snd hp; exact this
        have htail : (fun k : Fin (2 * h) => v₁ ⟨k.val + 2, by omega⟩) =
            (fun k : Fin (2 * h) => v₂ ⟨k.val + 2, by omega⟩) := by
          exact eq_of_heq (Sigma.ext_iff.mp h').2
        exact fin_fun_ext_shift (by omega : 2 ≤ 2 * (h + 1))
          (fun i hi => by
            by_cases hi0 : i.val = 0
            · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, h0]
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
          dsimp only [v]; simp only [hi, ↓reduceDIte]
        have hv1 : ∀ i : Fin (2 * (h + 1)), i.val = 1 → v i = d₀ := fun i hi => by
          dsimp only [v]
          rw [dite_eq_right (by omega : ¬ i.val = 0), dite_eq_left hi]
        have hvt : ∀ (i : Fin (2 * (h + 1))) (h0 : i.val ≠ 0) (h1 : i.val ≠ 1),
            v i = v' ⟨i.val - 2, by omega⟩ := fun i h0 h1 => by
          dsimp only [v]; simp only [h0, h1, ↓reduceDIte]
        refine ⟨v, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, fun i j => ?_⟩
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · rw [hv0 i hi0, hv0 j hj0, hB.2.2, ite_eq_right]
            rw [hi0, hj0]; unfold swapBit; decide
          · by_cases hj1 : j.val = 1
            · rw [hv0 i hi0, hv1 j hj1, hed, ite_eq_left]
              rw [hi0, hj1]; unfold swapBit; decide
            · rw [hv0 i hi0, hvt j hj0 hj1, (horth _).1, ite_eq_right]
              rw [hi0]; unfold swapBit; simp; omega
          · by_cases hi1 : i.val = 1
            · rw [hv1 i hi1, hv0 j hj0, hB.2.1 d₀ e₀, hed, ite_eq_left]
              rw [hi1, hj0]; unfold swapBit; decide
            · rw [hvt i hi0 hi1, hv0 j hj0, hB.2.1 _ e₀, (horth _).1, ite_eq_right]
              rw [hj0]
              exact (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hswap_ge2 i.val (by omega))).ne
          · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
            · rw [hv1 i hi1, hv1 j hj1, hB.2.2, ite_eq_right]
              rw [hi1, hj1]; unfold swapBit; decide
            · rw [hv1 i hi1, hvt j hj0 hj1, (horth _).2, ite_eq_right]
              rw [hi1]; unfold swapBit; simp [hj0]
            · rw [hvt i hi0 hi1, hv1 j hj1, hB.2.1 _ d₀, (horth _).2, ite_eq_right]
              rw [hj1]
              exact (Nat.lt_of_lt_of_le (by decide : 1 < 2) (hswap_ge2 i.val (by omega))).ne
            · rw [hvt i hi0 hi1, hvt j hj0 hj1, hfr' ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩]
              refine if_congr ?_ rfl rfl
              conv_rhs => rw [show i.val = (i.val - 2) + 2 by omega,
                show j.val = (j.val - 2) + 2 by omega, hswap_add2]
              exact Nat.add_right_cancel_iff.symm
        · apply Sigma.ext
          · apply Sigma.ext
            · exact hv0 ⟨0, by omega⟩ rfl
            · exact heq_of_eq (hv1 ⟨1, by omega⟩ rfl)
          · refine heq_of_eq ?_
            ext k j
            change v ⟨k.val + 2, by omega⟩ j = v' k j
            rw [hvt ⟨k.val + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            exact congrFun (congrArg v' (Fin.ext (by dsimp; omega))) j
    rw [show (univ.filter fun v : Fin (2 * (h + 1)) → (Fin n → ZMod 2) => IsSympFrameOf B v).card =
        S_all.card from rfl, hbij_triple, Finset.card_sigma]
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

private theorem card_linearIndependent_tuples (n m : ℕ) (hm : m ≤ n)
    [DecidablePred fun v : Fin m → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) v] :
    (univ.filter fun v : Fin m → (Fin n → ZMod 2) =>
      LinearIndependent (ZMod 2) v).card =
      ∏ i ∈ range m, (2 ^ n - 2 ^ i) := by
  classical
  have hconv : ∀ (k : ℕ) (hk : k ≤ n),
      (univ.filter fun v : Fin k → (Fin n → ZMod 2) =>
        LinearIndependent (ZMod 2) v).card =
        ∏ i ∈ range k, (2 ^ n - 2 ^ i) := by
    intro k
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
            (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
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
          · intro r; exact congrFun (congrFun hinit r) j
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
              have h1 : g (Fin.last k) = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
              rw [h1, one_smul] at hg
              have hw_eq : w = ∑ i : Fin k, g i.castSucc • u i := by
                ext j
                have hj := congrFun hg j
                simp only [Pi.add_apply, Pi.zero_apply, v, Fin.snoc_castSucc, Fin.snoc_last] at hj
                exact (zmod2_eq_of_add_eq_zero hj).symm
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
            · ext i j; simp [v]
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
        have htot : (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
          simp [Fintype.card_pi, Fintype.card_fin]
        have hdisj : Disjoint
            (univ.filter fun w : Fin n → ZMod 2 => w ∈ Submodule.span (ZMod 2) (Set.range u))
            (univ.filter fun w : Fin n → ZMod 2 => w ∉ Submodule.span (ZMod 2) (Set.range u)) := by
          rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hunion :
            (univ.filter fun w : Fin n → ZMod 2 => w ∈ Submodule.span (ZMod 2) (Set.range u)) ∪
            (univ.filter fun w : Fin n → ZMod 2 => w ∉ Submodule.span (ZMod 2) (Set.range u)) =
            univ := by
          ext w; simp [em]
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, htot, hcard_span] at hsum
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
  rw [isAltSymBilin_sum_left hB] at h0
  rw [Finset.sum_eq_single k] at h0
  · rw [isAltSymBilin_smul_left hB, hfr k ⟨swapBit k.val, swapBit_lt k.isLt⟩] at h0
    simpa using h0
  · intro i _ hik
    rw [isAltSymBilin_smul_left hB, hfr i ⟨swapBit k.val, swapBit_lt k.isLt⟩]
    have hne : swapBit k.val ≠ swapBit i.val := by
      intro heq
      apply hik
      have := congrArg swapBit heq
      rw [swapBit_swapBit, swapBit_swapBit] at this
      exact (Fin.ext this).symm
    simp [hne]
  · intro hnot; exact absurd (mem_univ k) hnot

private def stdSymp {h : ℕ} (a b : Fin (2 * h) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin (2 * h), a i * b ⟨swapBit i.val, swapBit_lt i.isLt⟩

private theorem swapBit_injective : Function.Injective swapBit :=
  Function.Involutive.injective swapBit_swapBit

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
      Fin.ext (by unfold swapBit; dsimp; rw [ite_eq_left (by omega : (2 * i.val) % 2 = 0)])
    have hs1 : (⟨swapBit (2 * i.val + 1), swapBit_lt (by omega)⟩ : Fin (2 * h)) =
        ⟨2 * i.val, by omega⟩ :=
      Fin.ext (by unfold swapBit; dsimp; rw [ite_eq_right (by omega : ¬ (2 * i.val + 1) % 2 = 0)])
    rw [hs0, hs1, mul_comm (a ⟨2 * i.val + 1, by omega⟩), zmod2_add_self]

private theorem card_altBilin_of_frame {n h : ℕ} (hh : 2 * h ≤ n)
    (v : Fin (2 * h) → (Fin n → ZMod 2)) (hli : LinearIndependent (ZMod 2) v) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) ∧
      IsSympFrameOf B v).card = 2 ^ (2 * h * (n - 2 * h)) := by
  classical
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
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          map_smul, SetLike.val_smul, smul_add, Finset.smul_sum, smul_smul] }
  have hMinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, r⟩ h0
    have hsumU : (∑ i : Fin (2 * h), a i • v i) ∈ U :=
      Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (Submodule.subset_span ⟨i, rfl⟩)
    have hEq : (∑ i : Fin (2 * h), a i • v i) = (eW r).val := by
      ext j
      have hj := congrFun h0 j
      simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply] at hj
      exact zmod2_eq_of_add_eq_zero hj
    have hmem : (eW r).val ∈ U ⊓ W₀ := ⟨hEq ▸ hsumU, (eW r).property⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hr : r = 0 := eW.injective ((Subtype.ext hmem).trans (map_zero eW).symm)
    rw [hmem] at hEq
    have ha : a = 0 := funext ((Fintype.linearIndependent_iff.mp hli) a hEq)
    exact Prod.ext ha hr
  have hMbij : Function.Bijective M := by
    have hcard : Fintype.card ((Fin (2 * h) → ZMod 2) × (Fin (n - 2 * h) → ZMod 2)) =
        Fintype.card (Fin n → ZMod 2) := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_add]
      congr 1; omega
    exact (Fintype.bijective_iff_injective_and_card M).mpr ⟨hMinj, hcard⟩
  let Meq : ((Fin (2 * h) → ZMod 2) × (Fin (n - 2 * h) → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofBijective M hMbij
  have hMeq_v : ∀ k : Fin (2 * h), Meq (Pi.single k 1, 0) = v k := by
    intro k
    change (∑ i : Fin (2 * h), (Pi.single (M := fun _ => ZMod 2) k 1 i) • v i) + (eW 0).val = v k
    rw [map_zero, Submodule.coe_zero, add_zero, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hnot; exact absurd (mem_univ k) hnot
  have hMeq_w : ∀ r : Fin (n - 2 * h) → ZMod 2, Meq (0, r) = (eW r).val := by
    intro r
    change (∑ i : Fin (2 * h), (0 : ZMod 2) • v i) + (eW r).val = (eW r).val
    simp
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
        stdSymp a (Pi.single ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1) = a k := by
      intro a k
      unfold stdSymp
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        have hne : (⟨swapBit l.val, swapBit_lt l.isLt⟩ : Fin (2 * h)) ≠
            ⟨swapBit k.val, swapBit_lt k.isLt⟩ :=
          fun h' => hlk (Fin.ext (swapBit_injective (congrArg Fin.val h')))
        simp [hne]
      · intro hnot; exact absurd (mem_univ k) hnot
    refine Finset.card_bij (fun T _ => mkB T) ?_ ?_ ?_
    · intro T _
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
            simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, Finset.mul_sum, mul_add, mul_assoc] }
      have hπv : ∀ k : Fin (2 * h), πL (v k) = Pi.single k 1 := by
        intro k
        ext l
        have hsym : Meq.symm (v k) = (Pi.single k 1, 0) := by
          rw [← hMeq_v k, Meq.symm_apply_apply]
        simp [πL, hsym]
      have hB_alt : IsAltSymBilin (mkB T) :=
        ⟨fun x y₁ y₂ => by
           change stdSymp (πL x) (πL (y₁ + y₂)) = stdSymp (πL x) (πL y₁) + stdSymp (πL x) (πL y₂)
           rw [map_add, (stdSymp_isAltSymBilin h).1],
         fun x y => (stdSymp_isAltSymBilin h).2.1 _ _,
         fun x => (stdSymp_isAltSymBilin h).2.2 _⟩
      have hfr : IsSympFrameOf (mkB T) v := by
        intro i j
        change stdSymp (πL (v i)) (πL (v j)) = _
        rw [hπv i, hπv j]
        unfold stdSymp
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, one_mul, Pi.single_apply]
          exact if_congr (by simp only [Fin.ext_iff]; exact eq_comm) rfl rfl
        · intro l _ hli; simp [Pi.single_apply, hli]
        · intro hnot; exact absurd (mem_univ i) hnot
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
          rw [hu]; exact isAltSymBilin_zero_left (stdSymp_isAltSymBilin h) _
      have hsurj : Function.Surjective πL := by
        intro a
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
    · intro T₁ _ T₂ _ hEq
      ext j k
      let r : Fin (n - 2 * h) → ZMod 2 := Pi.single j 1
      have h1 := congrFun (congrFun hEq (eW r).val) (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
      have hsym_w : Meq.symm (eW r).val = (0, r) := by
        rw [← hMeq_w r, Meq.symm_apply_apply]
      have hsym_v : Meq.symm (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) =
          (Pi.single ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1, 0) := by
        rw [← hMeq_v, Meq.symm_apply_apply]
      have heval : ∀ T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2,
          mkB T (eW r).val (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) = T j k := by
        intro T
        dsimp only [mkB]
        rw [hsym_w, hsym_v]
        have harg2 : (fun l : Fin (2 * h) =>
            ((Pi.single (M := fun _ => ZMod 2) ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1,
              (0 : Fin (n - 2 * h) → ZMod 2)).fst l +
              ∑ i : Fin (n - 2 * h), (0 : Fin (n - 2 * h) → ZMod 2) i * T i l)) =
            Pi.single ⟨swapBit k.val, swapBit_lt k.isLt⟩ 1 := by
          ext l; simp
        rw [harg2, hstd_single]
        simp [r, Pi.single_apply]
      rwa [heval T₁, heval T₂] at h1
    · intro B hBmem
      rcases (mem_filter.mp hBmem).2 with ⟨hB, hrad, hfr⟩
      let T : Fin (n - 2 * h) → Fin (2 * h) → ZMod 2 := fun j k =>
        B (eW (Pi.single j 1)).val (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
      refine ⟨T, mem_univ _, ?_⟩
      have hB_span_swap : ∀ (c : Fin (2 * h) → ZMod 2) (k : Fin (2 * h)),
          B (∑ i : Fin (2 * h), c i • v i) (v ⟨swapBit k.val, swapBit_lt k.isLt⟩) = c k := by
        intro c k
        rw [isAltSymBilin_sum_left hB, Finset.sum_eq_single k]
        · rw [isAltSymBilin_smul_left hB, hfr]; simp
        · intro l _ hlk
          rw [isAltSymBilin_smul_left hB, hfr]
          have hne : swapBit k.val ≠ swapBit l.val :=
            fun h' => hlk (Fin.ext (swapBit_injective h')).symm
          simp [hne]
        · intro hnot; exact absurd (mem_univ k) hnot
      have hrad_dim : Module.finrank (ZMod 2) (altRad hB) = n - 2 * h := by
        have hcard := card_submodule_eq_pow_finrank (altRad hB)
        have heq : (univ.filter fun u : Fin n → ZMod 2 => u ∈ altRad hB) =
            univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0 := by
          ext u; simp [altRad]
        rw [heq, hrad] at hcard
        exact Nat.pow_right_injective (by omega : 1 < 2) hcard.symm
      have hdisj_rad : Disjoint U (altRad hB) := by
        rw [Submodule.disjoint_def]
        intro u huU huR
        rw [Submodule.mem_span_range_iff_exists_fun] at huU
        obtain ⟨c, rfl⟩ := huU
        have hc0 : ∀ k : Fin (2 * h), c k = 0 := fun k => by
          rw [← hB_span_swap c k]; exact huR (v ⟨swapBit k.val, swapBit_lt k.isLt⟩)
        simp [hc0]
      have hsup_rad : U ⊔ altRad hB = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (altRad hB)
        rw [disjoint_iff.mp hdisj_rad, finrank_bot, add_zero, hUdim, hrad_dim] at hadd
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        omega
      have hproj_rad : ∀ j : Fin (n - 2 * h),
          (eW (Pi.single j 1)).val + ∑ k : Fin (2 * h), T j k • v k ∈ altRad hB := by
        intro j
        have hmem : (eW (Pi.single j 1)).val ∈ U ⊔ altRad hB := by rw [hsup_rad]; trivial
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
          rw [add_comm ((∑ k : Fin (2 * h), c k • v k) i), add_assoc, zmod2_add_self, add_zero]
        rw [hsum_eq]
        exact hrR
      have hdecomp_rad : ∀ z : Fin n → ZMod 2,
          z + ∑ k : Fin (2 * h),
            ((Meq.symm z).fst k + ∑ j : Fin (n - 2 * h), (Meq.symm z).snd j * T j k) • v k ∈
            altRad hB := by
        intro z
        let a := (Meq.symm z).fst
        let r := (Meq.symm z).snd
        have hz : z = (∑ k : Fin (2 * h), a k • v k) + (eW r).val :=
          (Meq.apply_symm_apply z).symm
        have hr_exp : (eW r).val = ∑ j : Fin (n - 2 * h), r j • (eW (Pi.single j 1)).val := by
          have hr1 : r = ∑ j : Fin (n - 2 * h), r j • Pi.single j (1 : ZMod 2) := by
            ext l; simp [Pi.single_apply]
          conv_lhs => rw [hr1, map_sum, Submodule.coe_sum]
          exact sum_congr rfl fun j _ => by simp
        have hdiff : z + ∑ k : Fin (2 * h),
            (a k + ∑ j : Fin (n - 2 * h), r j * T j k) • v k =
            ∑ j : Fin (n - 2 * h), r j •
              ((eW (Pi.single j 1)).val + ∑ k : Fin (2 * h), T j k • v k) := by
          rw [hz, hr_exp]
          ext i
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_smul,
            Finset.sum_add_distrib, mul_add]
          have hswap_sum : (∑ k : Fin (2 * h), (∑ j : Fin (n - 2 * h), r j * T j k) * v k i) =
              ∑ j : Fin (n - 2 * h), ∑ k : Fin (2 * h), r j * (T j k * v k i) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          have hself : (∑ k : Fin (2 * h), a k * v k i) + (∑ k : Fin (2 * h), a k * v k i) = 0 :=
            zmod2_add_self _
          calc (∑ k, a k * v k i) + (∑ j, r j * (eW (Pi.single j 1)).val i) +
                ((∑ k, a k * v k i) + ∑ k, (∑ j, r j * T j k) * v k i)
              = ((∑ k, a k * v k i) + (∑ k, a k * v k i)) +
                ((∑ j, r j * (eW (Pi.single j 1)).val i) +
                  ∑ j, ∑ k, r j * (T j k * v k i)) := by rw [← hswap_sum]; ring
            _ = (∑ j, r j * (eW (Pi.single j 1)).val i) +
                ∑ j, r j * ∑ k, T j k * v k i := by
                rw [hself, zero_add]
                congr 1
                exact sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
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
        have h2 : B x y = B (∑ k : Fin (2 * h), px k • v k) y := zmod2_eq_of_add_eq_zero h1
        have h3 : B (∑ k : Fin (2 * h), px k • v k) (y + ∑ l : Fin (2 * h), py l • v l) = 0 := by
          rw [hB.2.1]; exact hry _
        rw [hB.1] at h3
        rw [h2]
        exact zmod2_eq_of_add_eq_zero h3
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
      · intro hnot; exact absurd (mem_univ _) hnot
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm (2 * h)]

private theorem card_altBilin_mul_frames {n h : ℕ} (hh : 2 * h ≤ n) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
      (∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1)) =
    (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) * 2 ^ (2 * h * (n - 2 * h)) := by
  classical
  let AB := univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
    IsAltSymBilin B ∧
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)
  let LI := univ.filter fun v : Fin (2 * h) → (Fin n → ZMod 2) =>
    LinearIndependent (ZMod 2) v
  let S1 := AB.sigma fun B =>
    univ.filter fun v : Fin (2 * h) → (Fin n → ZMod 2) => IsSympFrameOf B v
  let S2 := LI.sigma fun v => AB.filter fun B => IsSympFrameOf B v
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
        ext B; simp only [AB, mem_filter, mem_univ, true_and, and_assoc]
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

private theorem sloaneBerlekamp_double_count_factor {n h : ℕ} (hh : 2 * h ≤ n) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
      (∏ j ∈ range h, (4 ^ (j + 1) - 1)) =
    2 ^ (h * (h - 1)) * (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) := by
  have hmain := card_altBilin_mul_frames hh
  have hG : (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) =
      2 ^ (h * (2 * h - 1)) * ∏ i ∈ range (2 * h), (2 ^ (n - i) - 1) := by
    have hterm : ∀ i ∈ range (2 * h), 2 ^ n - 2 ^ i = 2 ^ i * (2 ^ (n - i) - 1) := by
      intro i hi
      have hilt : i < 2 * h := mem_range.mp hi
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum := Finset.sum_range_id (2 * h)
    rw [hsum]
    have hmul : 2 * h * (2 * h - 1) / 2 = h * (2 * h - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    exact hmul
  have hF : (∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1)) =
      2 ^ (h * (2 * n - 3 * h)) * ∏ j ∈ range h, (4 ^ (j + 1) - 1) := by
    have hterm : ∀ j ∈ range h,
        (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) =
          2 ^ ((n - 2 * h) + (n - 2 * j - 1)) * (4 ^ (h - j) - 1) := by
      intro j hj
      have hjlt : j < h := mem_range.mp hj
      have h4 : 4 ^ (h - j) = 2 ^ (2 * (h - j)) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
      rw [h4, pow_add]
      have hsub : 2 ^ (n - 2 * j) - 2 ^ (n - 2 * h) =
          2 ^ (n - 2 * h) * (2 ^ (2 * (h - j)) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
        congr 2; omega
      rw [hsub]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1
      have hsum_j : ∑ j ∈ range h, ((n - 2 * h) + (n - 2 * j - 1)) = h * (2 * n - 3 * h) := by
        clear hmain hG hterm
        induction h with
        | zero => simp
        | succ k ihk =>
          have hsplit : ∑ j ∈ range (k + 1), ((n - 2 * (k + 1)) + (n - 2 * j - 1)) =
              (∑ j ∈ range k, ((n - 2 * (k + 1)) + (n - 2 * j - 1))) +
              ((n - 2 * (k + 1)) + (n - 2 * k - 1)) := Finset.sum_range_succ _ k
          rw [hsplit]
          have hshift : (∑ j ∈ range k, ((n - 2 * k) + (n - 2 * j - 1))) =
              (∑ j ∈ range k, ((n - 2 * (k + 1)) + (n - 2 * j - 1))) + 2 * k := by
            have h2k : 2 * k = ∑ _j ∈ range k, 2 := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
            rw [h2k, ← Finset.sum_add_distrib]
            refine sum_congr rfl fun j hj => ?_
            have := mem_range.mp hj; omega
          have hih := ihk (by omega)
          have hlin : (k + 1) * (2 * n - 3 * (k + 1)) + 2 * k =
              k * (2 * n - 3 * k) + ((n - 2 * (k + 1)) + (n - 2 * k - 1)) := by
            zify [show 3 * (k + 1) ≤ 2 * n by omega, show 3 * k ≤ 2 * n by omega,
              show 2 * (k + 1) ≤ n by omega, show 2 * k ≤ n by omega,
              show 1 ≤ n - 2 * k by omega]
            ring
          omega
      exact hsum_j
    · rw [← Finset.prod_range_reflect (fun j => 4 ^ (j + 1) - 1) h]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt := mem_range.mp hj
      congr 2; omega
  rw [hG, hF] at hmain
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
      _ = _ := by rw [pow_add]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2)) hcancel

private theorem odd_prod_four_pow_sub_one (h : ℕ) :
    Odd (∏ j ∈ range h, (4 ^ (j + 1) - 1)) := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine Odd.mul ih ?_
    have h4 : 4 ^ (k + 1) = 2 * (2 * 4 ^ k) := by rw [pow_succ]; ring
    refine ⟨2 * 4 ^ k - 1, ?_⟩
    have hpos : 1 ≤ 2 * 4 ^ k := by
      have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega); omega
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

/-- The Sloane–Berlekamp count of codewords in `RM(2, n)` of weight `2 ^ (n - 1) - 2 ^ (n - 1 - h)`
(and equally of weight `2 ^ (n - 1) + 2 ^ (n - 1 - h)`). -/
@[expose] def sloaneBerlekampCount (n h : ℕ) : ℕ :=
  2 ^ (h * (h + 1)) * ((∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) /
    (∏ j ∈ range h, (4 ^ (j + 1) - 1)))

private theorem prod_four_pow_sub_one_pos (h : ℕ) :
    0 < ∏ j ∈ range h, (4 ^ (j + 1) - 1) :=
  Finset.prod_pos fun j _ =>
    Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < 4) (Nat.succ_ne_zero j))

private theorem card_altBilin_eq {n h : ℕ} (hh : 2 * h ≤ n) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card =
      2 ^ (h * (h - 1)) * ((∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) /
        (∏ j ∈ range h, (4 ^ (j + 1) - 1))) := by
  have hfac := sloaneBerlekamp_double_count_factor hh
  have hdvd := sloaneBerlekamp_den_dvd_num hh
  apply Nat.eq_of_mul_eq_mul_right (prod_four_pow_sub_one_pos h)
  rw [hfac, mul_assoc, Nat.div_mul_cancel hdvd]

private theorem halfRank_of_weight_eq {n h : ℕ} (hh1 : 1 ≤ h) (hhn : 2 * h ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ 2)
    (hwt : boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨
      boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) :
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, quadPolarForm f u w = 0).card =
      2 ^ (n - 2 * h) := by
  obtain ⟨⟨h', ε, c⟩, hv, heq⟩ := exists_dicksonNormalForm n f hf
  dsimp only at hv heq
  have hinv := dickson_invariants_and_weight hf hv heq
  have hn : 1 ≤ n := by omega
  have hwf := hinv.2.2 hn
  have h2pos : 0 < 2 ^ (n - 1 - h) := Nat.pow_pos (by omega)
  have hle : 2 ^ (n - 1 - h) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hε : ε = false := by
    cases hε' : ε
    · rfl
    · exfalso
      rw [hε'] at hwf
      simp only [↓reduceIte] at hwf
      rcases hwt with h1 | h2 <;> omega
  subst hε
  simp only [Bool.false_eq_true, ↓reduceIte] at hwf
  have hh'_le : 2 * h' ≤ n := by omega
  have hle' : 2 ^ (n - 1 - h') ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2pos' : 0 < 2 ^ (n - 1 - h') := Nat.pow_pos (by omega)
  have hpow_eq : 2 ^ (n - 1 - h') = 2 ^ (n - 1 - h) := by
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte] at hwf
      rcases hwt with h1 | h2 <;> omega
    · simp only [hc, ↓reduceIte] at hwf
      rcases hwt with h1 | h2 <;> omega
  have hexp_eq : n - 1 - h' = n - 1 - h := Nat.pow_right_injective (by omega : 1 < 2) hpow_eq
  have hh'_eq : h' = h := by omega
  subst h'
  have hfr : Module.finrank (ZMod 2) (polarRadical f hf) = n - 2 * h := by omega
  classical
  have hcard := card_submodule_eq_pow_finrank (polarRadical f hf)
  have heq_f : (univ.filter fun u : Fin n → ZMod 2 => u ∈ polarRadical f hf) =
      univ.filter fun u : Fin n → ZMod 2 => ∀ w, quadPolarForm f u w = 0 := by
    ext u; simp [polarRadical]
  rw [heq_f, hfr] at hcard
  exact hcard

/-- **Sloane–Berlekamp theorem (1970):** exact closed-form counts for every non-balanced,
non-constant weight of the second-order binary Reed–Muller code `RM(2, n)`. -/
theorem card_rm2_weight_sloaneBerlekamp {n h : ℕ} (hh1 : 1 ≤ h) (hhn : 2 * h ≤ n) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h)).card =
      sloaneBerlekampCount n h ∧
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)).card =
      sloaneBerlekampCount n h := by
  let AB := univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
    IsAltSymBilin B ∧
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)
  have hAB_card := card_altBilin_eq hhn
  have hexp_mul : 2 ^ (2 * h) * 2 ^ (h * (h - 1)) = 2 ^ (h * (h + 1)) := by
    rw [← pow_add]
    congr 1
    zify [hh1]
    ring
  have hcount : ∀ (w : ℕ),
      (w = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨ w = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) →
      (∀ B ∈ AB, (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧ boolHammingWeight f = w).card = 2 ^ (2 * h)) →
      (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w).card = sloaneBerlekampCount n h := by
    intro w hw hfib
    have hpart : (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w).card =
        ∑ B ∈ AB, (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
          boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧ boolHammingWeight f = w).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ => ⟨quadPolarForm f, f⟩) ?_ ?_ ?_
      · intro f hf
        rcases (mem_filter.mp hf).2 with ⟨hdeg, hwt⟩
        rw [Finset.mem_sigma]
        refine ⟨mem_filter.mpr ⟨mem_univ _, ⟨quadPolarForm_add_right hdeg, quadPolarForm_symm f,
            quadPolarForm_self f⟩, halfRank_of_weight_eq hh1 hhn hdeg
              (hw.imp (fun h' => hwt.trans h') (fun h' => hwt.trans h'))⟩,
          mem_filter.mpr ⟨mem_univ _, hdeg, rfl, hwt⟩⟩
      · intro f₁ _ f₂ _ h'
        exact eq_of_heq (Sigma.ext_iff.mp h').2
      · rintro ⟨B, f⟩ hp
        have hp' := Finset.mem_sigma.mp hp
        rcases (mem_filter.mp hp'.2).2 with ⟨hdeg, hpol, hwt⟩
        exact ⟨f, mem_filter.mpr ⟨mem_univ _, hdeg, hwt⟩, Sigma.ext hpol HEq.rfl⟩
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hAB_card]
    unfold sloaneBerlekampCount
    rw [← hexp_mul]
    ring
  refine ⟨hcount _ (Or.inl rfl) fun B hB =>
      (card_fiber_weight_of_alt hh1 hhn B (mem_filter.mp hB).2.1 (mem_filter.mp hB).2.2).1,
    hcount _ (Or.inr rfl) fun B hB =>
      (card_fiber_weight_of_alt hh1 hhn B (mem_filter.mp hB).2.1 (mem_filter.mp hB).2.2).2⟩

private theorem boolHammingWeight_mem_quadratic_spectrum {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ 2) :
    boolHammingWeight f = 0 ∨ boolHammingWeight f = 2 ^ (n - 1) ∨
    boolHammingWeight f = 2 ^ n ∨
    ∃ h : ℕ, 1 ≤ h ∧ 2 * h ≤ n ∧
      (boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨
       boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) := by
  obtain ⟨⟨h, ε, c⟩, hv, heq⟩ := exists_dicksonNormalForm n f hf
  dsimp only at hv heq
  have hwf := (dickson_invariants_and_weight hf hv heq).2.2 hn
  cases hε : ε
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hwf
    have h2h : 2 * h ≤ n := by have := hv.1; rw [hε] at this; simp at this; omega
    by_cases hh0 : h = 0
    · subst hh0
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · left; simpa using hwf
      · right; right; left
        have h2n := two_pow_eq_two_mul_pred hn
        simpa [two_mul] using hwf.trans (by omega : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n)
    · right; right; right
      refine ⟨h, by omega, h2h, ?_⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · left; simpa using hwf
      · right; simpa using hwf
  · right; left; simpa [hε] using hwf

/-- Exact count of balanced (`weight = 2 ^ (n - 1)`) codewords in `RM(2, n)` (`1 ≤ n`). -/
theorem card_rm2_weight_balanced {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (n - 1)).card =
      2 ^ (1 + n + n.choose 2) - 2 -
        2 * ∑ h ∈ (range (n / 2)).map ⟨Nat.succ, Nat.succ_injective⟩,
          sloaneBerlekampCount n h := by
  let RM2 := univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2
  let W (w : ℕ) := RM2.filter fun f => boolHammingWeight f = w
  let Hset := (range (n / 2)).map ⟨Nat.succ, Nat.succ_injective⟩
  have hW_eq : ∀ w, W w = univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w := by
    intro w; ext f; simp [W, RM2]
  have hW0 : (W 0).card = 1 := by
    have hsing : W 0 = {fun _ => 0} := by
      ext f
      simp only [W, RM2, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, h0⟩
        ext x
        by_contra hne
        have hpos : 0 < boolHammingWeight f := Finset.card_pos.mpr
          ⟨x, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
        omega
      · rintro rfl
        exact ⟨by rw [boolAlgDeg_const]; exact Nat.zero_le 2, by simp [boolHammingWeight]⟩
    rw [hsing, Finset.card_singleton]
  have hWn : (W (2 ^ n)).card = 1 := by
    have hsing : W (2 ^ n) = {fun _ => 1} := by
      ext f
      simp only [W, RM2, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, hfull⟩
        have htot : (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
          simp [Fintype.card_pi, Fintype.card_fin]
        have hall : (univ.filter fun x : Fin n → ZMod 2 => f x ≠ 0) = univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [htot]; exact hfull.ge)
        ext x
        have hxmem : x ∈ univ.filter fun x : Fin n → ZMod 2 => f x ≠ 0 := by
          rw [hall]; exact mem_univ x
        have hne : f x ≠ 0 := (mem_filter.mp hxmem).2
        exact (zmod2_eq_zero_or_one (f x)).resolve_left hne
      · rintro rfl
        exact ⟨by rw [boolAlgDeg_const]; exact Nat.zero_le 2,
          by simp [boolHammingWeight, Fintype.card_pi, Fintype.card_fin]⟩
    rw [hsing, Finset.card_singleton]
  have hweights_sub : ∀ f ∈ RM2,
      boolHammingWeight f = 0 ∨ boolHammingWeight f = 2 ^ n ∨
      boolHammingWeight f = 2 ^ (n - 1) ∨
      ∃ h ∈ Hset, boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨
        boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h) := by
    intro f hf
    rcases boolHammingWeight_mem_quadratic_spectrum hn (mem_filter.mp hf).2 with
      h0 | hmid | hn' | ⟨h, hh1, h2h, hpm⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inl hmid))
    · exact Or.inr (Or.inl hn')
    · exact Or.inr (Or.inr (Or.inr ⟨h, Finset.mem_map.mpr
        ⟨h - 1, mem_range.mpr (by omega), by dsimp; omega⟩, hpm⟩))
  let Bset : Finset ℕ :=
    ({0, 2 ^ n, 2 ^ (n - 1)} ∪
      Hset.image (fun h => 2 ^ (n - 1) - 2 ^ (n - 1 - h))) ∪
      Hset.image (fun h => 2 ^ (n - 1) + 2 ^ (n - 1 - h))
  have htot : RM2.card = ∑ w ∈ Bset, (W w).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext f
      simp only [Finset.mem_biUnion, W, mem_filter]
      constructor
      · intro hf
        refine ⟨boolHammingWeight f, ?_, hf, rfl⟩
        rcases hweights_sub f hf with h0 | hn' | hmid | ⟨h, hh, hlo | hhi⟩
        · exact mem_union_left _ (mem_union_left _ (by simp only [mem_insert, h0, true_or]))
        · exact mem_union_left _ (mem_union_left _
            (by simp only [mem_insert, mem_singleton, hn', true_or, or_true]))
        · exact mem_union_left _ (mem_union_left _
            (by simp only [mem_insert, mem_singleton, hmid, or_true]))
        · exact mem_union_left _ (mem_union_right _ (Finset.mem_image.mpr ⟨h, hh, hlo.symm⟩))
        · exact mem_union_right _ (Finset.mem_image.mpr ⟨h, hh, hhi.symm⟩)
      · rintro ⟨_, _, hf, _⟩; exact hf
    · intro w₁ _ w₂ _ hne
      change Disjoint (W w₁) (W w₂)
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      exact hne ((mem_filter.mp hf₁).2.symm.trans (mem_filter.mp hf₂).2)
  have hH_mem : ∀ h ∈ Hset, 1 ≤ h ∧ 2 * h ≤ n := by
    intro h hh
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hh
    have hklt := mem_range.mp hk
    dsimp; omega
  have h2pow_gt : ∀ h ∈ Hset, 0 < 2 ^ (n - 1 - h) ∧ 2 ^ (n - 1 - h) < 2 ^ (n - 1) := by
    intro h hh
    obtain ⟨h1, h2⟩ := hH_mem h hh
    exact ⟨Nat.pow_pos (by omega), Nat.pow_lt_pow_right (by omega) (by omega)⟩
  have hdisj_lo_hi : Disjoint
      (Hset.image fun h => 2 ^ (n - 1) - 2 ^ (n - 1 - h))
      (Hset.image fun h => 2 ^ (n - 1) + 2 ^ (n - 1 - h)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨h₂, hh₂, hEq⟩ := Finset.mem_image.mp h2
    have g1 := (h2pow_gt h₁ hh₁).1
    have g2 := (h2pow_gt h₂ hh₂).1
    have l1 := (h2pow_gt h₁ hh₁).2
    omega
  have h2n := two_pow_eq_two_mul_pred hn
  have hdisj_base : ∀ g : ℕ → ℕ,
      (∀ h ∈ Hset, g h ≠ 0 ∧ g h ≠ 2 ^ n ∧ g h ≠ 2 ^ (n - 1)) →
      Disjoint ({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ) (Hset.image g) := by
    intro g hg
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp h2
    rcases hg h hh with ⟨h0, hfull, hmid⟩
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with h' | h' | h'
    · exact h0 h'
    · exact hfull h'
    · exact hmid h'
  have hdisj_base_lo : Disjoint ({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ)
      (Hset.image fun h => 2 ^ (n - 1) - 2 ^ (n - 1 - h)) :=
    hdisj_base _ fun h hh => by have g := h2pow_gt h hh; refine ⟨by omega, by omega, by omega⟩
  have hdisj_base_hi : Disjoint ({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ)
      (Hset.image fun h => 2 ^ (n - 1) + 2 ^ (n - 1 - h)) :=
    hdisj_base _ fun h hh => by have g := h2pow_gt h hh; refine ⟨by omega, by omega, by omega⟩
  have hdisj_left_hi : Disjoint
      (({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ) ∪
        Hset.image fun h => 2 ^ (n - 1) - 2 ^ (n - 1 - h))
      (Hset.image fun h => 2 ^ (n - 1) + 2 ^ (n - 1 - h)) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_base_hi, hdisj_lo_hi⟩
  have hsum_lo : ∑ w ∈ Hset.image (fun h => 2 ^ (n - 1) - 2 ^ (n - 1 - h)), (W w).card =
      ∑ h ∈ Hset, sloaneBerlekampCount n h := by
    rw [Finset.sum_image]
    · refine sum_congr rfl fun h hh => ?_
      rw [hW_eq]
      exact (card_rm2_weight_sloaneBerlekamp (hH_mem h hh).1 (hH_mem h hh).2).1
    · intro h₁ hh₁ h₂ hh₂ heq
      dsimp only at heq
      have l1 := (h2pow_gt h₁ hh₁).2
      have l2 := (h2pow_gt h₂ hh₂).2
      have hpow : 2 ^ (n - 1 - h₁) = 2 ^ (n - 1 - h₂) := by omega
      have hexp := Nat.pow_right_injective (by omega : 1 < 2) hpow
      have b1 := (hH_mem h₁ hh₁).2
      have b2 := (hH_mem h₂ hh₂).2
      omega
  have hsum_hi : ∑ w ∈ Hset.image (fun h => 2 ^ (n - 1) + 2 ^ (n - 1 - h)), (W w).card =
      ∑ h ∈ Hset, sloaneBerlekampCount n h := by
    rw [Finset.sum_image]
    · refine sum_congr rfl fun h hh => ?_
      rw [hW_eq]
      exact (card_rm2_weight_sloaneBerlekamp (hH_mem h hh).1 (hH_mem h hh).2).2
    · intro h₁ hh₁ h₂ hh₂ heq
      dsimp only at heq
      have hpow : 2 ^ (n - 1 - h₁) = 2 ^ (n - 1 - h₂) := by omega
      have hexp := Nat.pow_right_injective (by omega : 1 < 2) hpow
      have b1 := (hH_mem h₁ hh₁).2
      have b2 := (hH_mem h₂ hh₂).2
      omega
  have hsum_base : ∑ w ∈ ({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ), (W w).card =
      2 + (W (2 ^ (n - 1))).card := by
    have h0n : (0 : ℕ) ≠ 2 ^ n := (Nat.pow_pos (by omega : 0 < 2)).ne
    have h0m : (0 : ℕ) ≠ 2 ^ (n - 1) := (Nat.pow_pos (by omega : 0 < 2)).ne
    have hnm : (2 : ℕ) ^ n ≠ 2 ^ (n - 1) :=
      (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : n - 1 < n)).ne'
    rw [Finset.sum_insert (by simp [h0n, h0m]), Finset.sum_insert (by simp [hnm]),
      Finset.sum_singleton, hW0, hWn]
    omega
  rw [Finset.sum_union hdisj_left_hi, Finset.sum_union hdisj_base_lo, hsum_base,
    hsum_lo, hsum_hi] at htot
  have hRM2 : RM2.card = 2 ^ (1 + n + n.choose 2) := card_boolAlgDeg_le_two n
  rw [hRM2] at htot
  rw [← hW_eq]
  dsimp only [Hset] at htot
  omega

/-- Complete weight-spectrum characterization of `RM(2, n)` (`1 ≤ n`). -/
theorem exists_quadratic_weight_iff {n w : ℕ} (hn : 1 ≤ n) :
    (∃ f : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w) ↔
      w = 0 ∨ w = 2 ^ (n - 1) ∨ w = 2 ^ n ∨
      ∃ h : ℕ, 1 ≤ h ∧ 2 * h ≤ n ∧
        (w = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨ w = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact boolHammingWeight_mem_quadratic_spectrum hn hf
  · rintro (rfl | rfl | rfl | ⟨h, hh1, hhn, rfl | rfl⟩)
    · refine ⟨dicksonNormalForm n 0 false 0, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := 0) (ε := false) (c := 0)
        ⟨by simp, by simp⟩ hn
    · refine ⟨dicksonNormalForm n 0 true 0, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := 0) (ε := true) (c := 0)
        ⟨by simp; omega, fun _ => rfl⟩ hn
    · refine ⟨dicksonNormalForm n 0 false 1, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
        have := two_pow_eq_two_mul_pred hn; omega
      simpa [h2n] using dicksonNormalForm_weight (n := n) (h := 0) (ε := false) (c := 1)
        ⟨by simp, by simp⟩ hn
    · refine ⟨dicksonNormalForm n h false 0, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := h) (ε := false) (c := 0)
        ⟨by simp; omega, by simp⟩ hn
    · refine ⟨dicksonNormalForm n h false 1, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := h) (ε := false) (c := 1)
        ⟨by simp; omega, by simp⟩ hn

/-- Exact count of quadratic bent functions on `2 * k` bits (`1 ≤ k`). -/
theorem card_quadratic_bent {k : ℕ} (hk : 1 ≤ k) :
    (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ IsBent f).card =
      2 ^ (k ^ 2 + k + 1) * ∏ j ∈ range k, (2 ^ (2 * j + 1) - 1) := by
  have h2k : 1 ≤ 2 * k := by omega
  let Wlo := univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
    boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - k)
  let Whi := univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
    boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - k)
  have hpart : (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ IsBent f) = Wlo ∪ Whi := by
    ext f
    simp only [Wlo, Whi, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hf, hbent⟩
      obtain ⟨⟨h, ε, c⟩, hv, heq⟩ := exists_dicksonNormalForm (2 * k) f hf
      dsimp only at hv heq
      have hinv := dickson_invariants_and_weight hf hv heq
      have hspec := quadratic_boolWalshSum_spectrum hf hinv.1
      have hbot : polarRadical f hf = ⊥ := hspec.2.2.2.mp hbent
      rw [hbot, finrank_bot, add_zero] at hinv
      have hhk : h = k := by omega
      subst hhk
      have hε : ε = false := by
        cases hε' : ε
        · rfl
        · exfalso; have := hv.1; rw [hε'] at this; simp at this
      have hwf := hinv.2.2 h2k
      rw [hε] at hwf
      simp only [Bool.false_eq_true, ↓reduceIte] at hwf
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · left; exact ⟨hf, by simpa using hwf⟩
      · right; exact ⟨hf, by simpa using hwf⟩
    · intro hmem
      have hpair : boolAlgDeg f ≤ 2 ∧
          (boolHammingWeight f = 2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - k) ∨
            boolHammingWeight f = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - k)) := by
        rcases hmem with ⟨hf, hwt⟩ | ⟨hf, hwt⟩
        · exact ⟨hf, Or.inl hwt⟩
        · exact ⟨hf, Or.inr hwt⟩
      obtain ⟨hf, hwt_or⟩ := hpair
      refine ⟨hf, ?_⟩
      classical
      have hrad := halfRank_of_weight_eq hk (le_refl (2 * k)) hf hwt_or
      have hcard := card_submodule_eq_pow_finrank (polarRadical f hf)
      have heq_f : (univ.filter fun u : Fin (2 * k) → ZMod 2 => u ∈ polarRadical f hf) =
          univ.filter fun u : Fin (2 * k) → ZMod 2 => ∀ w, quadPolarForm f u w = 0 := by
        ext u; simp [polarRadical]
      rw [heq_f, hrad, Nat.sub_self, pow_zero] at hcard
      have hfr0 : Module.finrank (ZMod 2) (polarRadical f hf) = 0 :=
        Nat.pow_right_injective (by omega : 1 < 2) (by simpa using hcard.symm)
      have hrank : 2 * k + Module.finrank (ZMod 2) (polarRadical f hf) = 2 * k := by omega
      exact (quadratic_boolWalshSum_spectrum hf hrank).2.2.2.mpr
        (Submodule.finrank_eq_zero.mp hfr0)
  have hdisj : Disjoint Wlo Whi := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    have e1 := (mem_filter.mp h1).2.2
    have e2 := (mem_filter.mp h2).2.2
    have hpos : 0 < 2 ^ (2 * k - 1 - k) := Nat.pow_pos (by omega)
    have hle : 2 ^ (2 * k - 1 - k) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    (card_rm2_weight_sloaneBerlekamp hk (le_refl (2 * k))).1,
    (card_rm2_weight_sloaneBerlekamp hk (le_refl (2 * k))).2]
  unfold sloaneBerlekampCount
  have hnum_split : (∏ i ∈ range (2 * k), (2 ^ (2 * k - i) - 1)) =
      (∏ j ∈ range k, (4 ^ (j + 1) - 1)) * (∏ j ∈ range k, (2 ^ (2 * j + 1) - 1)) := by
    have hrev : (∏ i ∈ range (2 * k), (2 ^ (2 * k - i) - 1)) =
        ∏ i ∈ range (2 * k), (2 ^ (i + 1) - 1) := by
      rw [← Finset.prod_range_reflect (fun i => 2 ^ (i + 1) - 1) (2 * k)]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hilt := mem_range.mp hi
      congr 2; omega
    rw [hrev]
    clear hrev hk h2k Wlo Whi hpart hdisj
    induction k with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
      have h4 : 4 ^ (m + 1) = 2 ^ (2 * m + 1 + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
        exact congrArg (2 ^ ·) (by omega)
      rw [h4]
      ring
  rw [hnum_split, Nat.mul_div_cancel_left _ (prod_four_pow_sub_one_pos k)]
  have hexp : k ^ 2 + k + 1 = k * (k + 1) + 1 := by ring
  rw [hexp, pow_succ]
  ring

/-! ### Rothaus (1976), dual bent involution, Hou (1998), and Maiorana–McFarland (1973) -/

/-! #### Private Section 4: Bent duality, binary McEliece, Rothaus–Hou, and Maiorana–McFarland -/

private theorem even_of_sq_eq_two_pow {m n : ℕ} (h : m ^ 2 = 2 ^ n) : Even n := by
  have hfac := congrArg (fun a : ℕ => a.factorization 2) h
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two, mul_one] at hfac
  exact ⟨m.factorization 2, by omega⟩

/-- A bent function on `n` bits exists if and only if `n` is even. -/
theorem exists_isBent_iff_even (n : ℕ) :
    (∃ f : (Fin n → ZMod 2) → ZMod 2, IsBent f) ↔ Even n := by
  constructor
  · rintro ⟨f, hf⟩
    have h0 := hf 0
    have hnat : (boolWalshSum f 0).natAbs ^ 2 = 2 ^ n := by
      have h1 : ((boolWalshSum f 0).natAbs : ℤ) ^ 2 = (2 : ℤ) ^ n := by
        simpa [sq_abs] using h0
      exact_mod_cast h1
    exact even_of_sq_eq_two_pow hnat
  · rintro ⟨k, rfl⟩
    have h2k : k + k = 2 * k := by omega
    rw [h2k]
    refine ⟨dicksonNormalForm (2 * k) k false 0, ?_⟩
    have hdeg := boolAlgDeg_dicksonNormalForm_le (2 * k) k false 0
    have hrank := finrank_polarRadical_dicksonNormalForm (n := 2 * k) (h := k) (ε := false)
      (c := 0) (le_refl (2 * k))
    have hfr0 : Module.finrank (ZMod 2)
        (polarRadical (dicksonNormalForm (2 * k) k false 0) hdeg) = 0 := by omega
    exact (quadratic_boolWalshSum_spectrum hdeg hrank).2.2.2.mpr
      (Submodule.finrank_eq_zero.mp hfr0)

/-- The dual Boolean function `f̃(α) = [boolWalshSum f α = -2 ^ k]` on `2 * k` bits. -/
@[expose] def bentDual {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2)
    (α : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  if boolWalshSum f α = -((2 : ℤ) ^ k) then 1 else 0

/-- Dual bent involution and exact bent Hamming weight. -/
theorem isBent_bentDual_and_involutive {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    (∀ α : Fin (2 * k) → ZMod 2,
      boolWalshSum f α = if bentDual f α = 0 then (2 : ℤ) ^ k else -((2 : ℤ) ^ k)) ∧
    IsBent (bentDual f) ∧
    bentDual (bentDual f) = f ∧
    (1 ≤ k → boolHammingWeight f =
      if bentDual f 0 = 0 then 2 ^ (2 * k - 1) - 2 ^ (k - 1)
      else 2 ^ (2 * k - 1) + 2 ^ (k - 1)) := by
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hsign : ∀ α : Fin (2 * k) → ZMod 2,
      boolWalshSum f α = if bentDual f α = 0 then (2 : ℤ) ^ k else -((2 : ℤ) ^ k) := by
    intro α
    have hsq : boolWalshSum f α ^ 2 = ((2 : ℤ) ^ k) ^ 2 := by
      rw [hf α, ← pow_mul, mul_comm k 2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · simp only [bentDual, hpos, ite_eq_right (by linarith : (2 : ℤ) ^ k ≠ -((2 : ℤ) ^ k)),
        ↓reduceIte]
    · simp [bentDual, hneg]
  have hwalsh_dual : ∀ x : Fin (2 * k) → ZMod 2,
      boolWalshSum (bentDual f) x = (2 : ℤ) ^ k * zmod2Sign (f x) := by
    intro x
    have hinv := walsh_inversion f x
    have hterm : ∀ α : Fin (2 * k) → ZMod 2,
        boolWalshSum f α * zmod2Sign (dotProduct x α) =
          (2 : ℤ) ^ k * zmod2Sign (bentDual f α + dotProduct α x) := by
      intro α
      rw [hsign α, zmod2Sign_add, dotProduct_comm α x]
      unfold zmod2Sign
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum] at hinv
    have h2k_eq : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by
      rw [← pow_add, two_mul]
    rw [h2k_eq, mul_assoc] at hinv
    exact mul_left_cancel₀ (ne_of_gt h2k_pos) hinv
  have hdual_bent : IsBent (bentDual f) := by
    intro x
    rw [hwalsh_dual x, mul_pow, zmod2Sign_sq, mul_one, ← pow_mul, mul_comm k 2]
  have hinvol : bentDual (bentDual f) = f := by
    ext x
    change (if boolWalshSum (bentDual f) x = -((2 : ℤ) ^ k) then (1 : ZMod 2) else 0) = f x
    rw [hwalsh_dual x]
    rcases zmod2_eq_zero_or_one (f x) with h0 | h1
    · rw [h0, zmod2Sign_zero, mul_one, ite_eq_right]
      linarith only [h2k_pos]
    · rw [h1, zmod2Sign_one, mul_neg_one, ite_eq_left rfl]
  refine ⟨hsign, hdual_bent, hinvol, fun hk => ?_⟩
  have h0 := hsign 0
  by_cases hd0 : bentDual f 0 = 0
  · simp only [hd0, ↓reduceIte] at h0 ⊢
    exact (boolHammingWeight_eq_sub_iff_walsh_zero (by omega) hk (by omega) f).mpr h0
  · simp only [hd0, ↓reduceIte] at h0 ⊢
    exact (boolHammingWeight_eq_add_iff_walsh_zero (by omega) hk f).mpr h0

private theorem factorization_two_factorial_add_digits_sum (m : ℕ) :
    (Nat.factorial m).factorization 2 + (Nat.digits 2 m).sum = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · let q := m / 2
      let r := m % 2
      have hq_lt : q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      have hdig : (Nat.digits 2 m).sum = r + (Nat.digits 2 q).sum := by
        rw [Nat.digits_def' (by omega : 1 < 2) (Nat.pos_of_ne_zero hm)]
        simp [q, r]
      have hfact_prod : ∀ k : ℕ, Nat.factorial k = ∏ i ∈ range k, (i + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ t iht => rw [Nat.factorial_succ, Finset.prod_range_succ, iht, mul_comm]
      have hfact_split : (Nat.factorial m).factorization 2 =
          q + (Nat.factorial q).factorization 2 := by
        have hpart : (∏ i ∈ range m, (i + 1)) =
            (∏ i ∈ (range m).filter (fun i => (i + 1) % 2 = 0), (i + 1)) *
            (∏ i ∈ (range m).filter (fun i => ¬ (i + 1) % 2 = 0), (i + 1)) :=
          (Finset.prod_filter_mul_prod_filter_not (range m) (fun i => (i + 1) % 2 = 0) _).symm
        have heven_prod : (∏ i ∈ (range m).filter (fun i => (i + 1) % 2 = 0), (i + 1)) =
            2 ^ q * Nat.factorial q := by
          have hbij : (∏ i ∈ (range m).filter (fun i => (i + 1) % 2 = 0), (i + 1)) =
              ∏ j ∈ range q, (2 * (j + 1)) := by
            symm
            refine Finset.prod_nbij (fun j => 2 * j + 1) ?_ ?_ ?_ ?_
            · intro j hj
              have hjlt := mem_range.mp hj
              rw [mem_filter, mem_range]
              exact ⟨by omega, by omega⟩
            · intro j₁ _ j₂ _ h'; dsimp only at h'; omega
            · intro i hi
              have h1 := mem_range.mp (mem_filter.mp (Finset.mem_coe.mp hi)).1
              have h2 := (mem_filter.mp (Finset.mem_coe.mp hi)).2
              exact ⟨(i - 1) / 2, Finset.mem_coe.mpr (mem_range.mpr (by omega)), by dsimp; omega⟩
            · intro j _; omega
          rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hfact_prod q]
        have hodd_prod : ¬ (2 ∣ ∏ i ∈ (range m).filter (fun i => ¬ (i + 1) % 2 = 0), (i + 1)) := by
          have hgen : ∀ s : Finset ℕ, (∀ i ∈ s, ¬ (i + 1) % 2 = 0) →
              ¬ (2 ∣ ∏ i ∈ s, (i + 1)) := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => decide
            | @insert a s ha ihs =>
              rw [Finset.prod_insert ha]
              intro hdvd
              rcases (Nat.prime_two.dvd_mul.mp hdvd) with h1 | h2
              · have := hs a (mem_insert_self a s); omega
              · exact ihs (fun i hi => hs i (mem_insert_of_mem hi)) h2
          exact hgen _ fun i hi => (mem_filter.mp hi).2
        have hodd_ne : (∏ i ∈ (range m).filter (fun i => ¬ (i + 1) % 2 = 0), (i + 1)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i
        have hfact_ne : Nat.factorial q ≠ 0 := Nat.factorial_ne_zero q
        have h2q_ne : 2 ^ q ≠ 0 := pow_ne_zero q (by omega)
        rw [hfact_prod m, hpart, heven_prod,
          Nat.factorization_mul (mul_ne_zero h2q_ne hfact_ne) hodd_ne,
          Nat.factorization_mul h2q_ne hfact_ne]
        simp only [Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hodd_prod, add_zero,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      have hih := ih q hq_lt
      rw [hfact_split, hdig]
      omega

private theorem digits_sum_pos_of_pos {a : ℕ} (ha : 0 < a) : 1 ≤ (Nat.digits 2 a).sum := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [Nat.digits_def' (by omega : 1 < 2) ha]
    simp only [List.sum_cons]
    by_cases hmod : a % 2 = 0
    · have hq : 0 < a / 2 := by omega
      have hlt : a / 2 < a := Nat.div_lt_self ha (by omega)
      have := ih (a / 2) hlt hq
      omega
    · omega

private theorem digits_sum_two_pow (M : ℕ) : (Nat.digits 2 (2 ^ M)).sum = 1 := by
  induction M with
  | zero => decide
  | succ M ih =>
    rw [Nat.digits_def' (by omega : 1 < 2) (Nat.pow_pos (by omega : 0 < 2))]
    have hmod : 2 ^ (M + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hdiv : 2 ^ (M + 1) / 2 = 2 ^ M := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
    rw [hmod, hdiv, List.sum_cons, zero_add, ih]

private theorem two_pow_dvd_multinomial_two_pow {ι : Type*}
    (𝒜 : Finset ι) (k : ι → ℕ) (M : ℕ) (hsum : ∑ S ∈ 𝒜, k S = 2 ^ M) :
    2 ^ ((𝒜.filter fun S => 0 < k S).card - 1) ∣ Nat.multinomial 𝒜 k := by
  classical
  have hspec := Nat.multinomial_spec 𝒜 k
  rw [hsum] at hspec
  have hmul_ne : Nat.multinomial 𝒜 k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hspec
    exact Nat.factorial_ne_zero (2 ^ M) hspec.symm
  have hprod_ne : (∏ S ∈ 𝒜, Nat.factorial (k S)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun S _ => Nat.factorial_ne_zero (k S)
  have hprod_fac : (∏ S ∈ 𝒜, Nat.factorial (k S)).factorization 2 =
      ∑ S ∈ 𝒜, (Nat.factorial (k S)).factorization 2 := by
    clear hsum hspec hmul_ne hprod_ne
    induction 𝒜 using Finset.induction_on with
    | empty => simp
    | @insert a s ha ihs =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Nat.factorization_mul (Nat.factorial_ne_zero (k a))
          (Finset.prod_ne_zero_iff.mpr fun S _ => Nat.factorial_ne_zero (k S))]
      simp [ihs]
  have hval := congrArg (fun a : ℕ => a.factorization 2) hspec
  rw [Nat.factorization_mul hprod_ne hmul_ne] at hval
  simp only [Finsupp.coe_add, Pi.add_apply, hprod_fac] at hval
  have hleg_rhs := factorization_two_factorial_add_digits_sum (2 ^ M)
  rw [digits_sum_two_pow M] at hleg_rhs
  have hleg_sum : (∑ S ∈ 𝒜, (Nat.factorial (k S)).factorization 2) +
      (∑ S ∈ 𝒜, (Nat.digits 2 (k S)).sum) = 2 ^ M := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ S ∈ 𝒜,
        (Nat.factorial (k S)).factorization 2 + (Nat.digits 2 (k S)).sum = k S :=
      fun S _ => factorization_two_factorial_add_digits_sum (k S)
    rw [Finset.sum_congr rfl hterm, hsum]
  have hdig_ge : (𝒜.filter fun S => 0 < k S).card ≤ ∑ S ∈ 𝒜, (Nat.digits 2 (k S)).sum := by
    calc (𝒜.filter fun S => 0 < k S).card
        = ∑ _S ∈ 𝒜.filter (fun S => 0 < k S), 1 := by simp
      _ ≤ ∑ S ∈ 𝒜.filter (fun S => 0 < k S), (Nat.digits 2 (k S)).sum :=
          Finset.sum_le_sum fun S hS => digits_sum_pos_of_pos (mem_filter.mp hS).2
      _ ≤ ∑ S ∈ 𝒜, (Nat.digits 2 (k S)).sum :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hval_ge : (𝒜.filter fun S => 0 < k S).card - 1 ≤
      (Nat.multinomial 𝒜 k).factorization 2 := by omega
  exact (Nat.pow_dvd_pow 2 hval_ge).trans (Nat.ordProj_dvd (Nat.multinomial 𝒜 k) 2)

private theorem two_pow_dvd_odd_pow_two_pow_sub_one (m : ℤ) (r : ℕ) :
    (2 : ℤ) ^ (r + 1) ∣ (2 * m + 1) ^ (2 ^ r) - 1 := by
  induction r with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, add_sub_cancel_right]
    exact dvd_mul_right 2 m
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    have hsq : (2 * m + 1) ^ (2 ^ (r + 1)) - 1 =
        ((2 * m + 1) ^ (2 ^ r) - 1) * ((2 * m + 1) ^ (2 ^ r) + 1) := by
      rw [pow_succ, pow_mul]; ring
    rw [hsq, hq]
    have hval : (2 * m + 1) ^ (2 ^ r) = 2 ^ (r + 1) * q + 1 := by linarith only [hq]
    rw [hval]
    refine ⟨q * (2 ^ r * q + 1), ?_⟩
    have hpow : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by rw [pow_succ]; ring
    have hpow2 : (2 : ℤ) ^ (r + 1 + 1) = 2 * (2 : ℤ) ^ (r + 1) := by rw [pow_succ]; ring
    rw [hpow2]
    calc (2 : ℤ) ^ (r + 1) * q * (2 ^ (r + 1) * q + 1 + 1)
        = (2 : ℤ) ^ (r + 1) * q * (2 * (2 ^ r * q + 1)) := by rw [hpow]; ring
      _ = 2 * (2 : ℤ) ^ (r + 1) * (q * (2 ^ r * q + 1)) := by ring

private theorem two_pow_dvd_boolHammingWeight {n d : ℕ} (hd : 1 ≤ d)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ d) :
    2 ^ ((n + d - 1) / d - 1) ∣ boolHammingWeight f := by
  let M := (n + d - 1) / d
  by_cases hM : M ≤ 1
  · have h0 : M - 1 = 0 := by omega
    change 2 ^ (M - 1) ∣ boolHammingWeight f
    rw [h0, pow_zero]
    exact one_dvd _
  have hM2 : 2 ≤ M := by omega
  let 𝒜 : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) => boolAnfCoeff f S ≠ 0
  have h𝒜_deg : ∀ S ∈ 𝒜, S.card ≤ d := by
    intro S hS
    have hne := (mem_filter.mp hS).2
    by_contra hgt
    exact hne ((boolAlgDeg_le_iff f d).mp hf S (by omega))
  let F : (Fin n → ZMod 2) → ℤ := fun x => ∑ S ∈ 𝒜, if S ⊆ vecSupp x then (1 : ℤ) else 0
  have hF_mod : ∀ x : Fin n → ZMod 2,
      (2 : ℤ) ^ (M - 1) ∣ F x ^ (2 ^ M) - if f x ≠ 0 then (1 : ℤ) else 0 := by
    intro x
    have hcast : ((F x : ℤ) : ZMod 2) = f x := by
      rw [anf_expansion f x]
      dsimp only [F]
      rw [Int.cast_sum]
      have hsub : (∑ S : Finset (Fin n), boolAnfCoeff f S * ∏ i ∈ S, x i) =
          ∑ S ∈ 𝒜, boolAnfCoeff f S * ∏ i ∈ S, x i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
        simp only [𝒜, mem_filter, mem_univ, true_and, not_not] at hS
        rw [hS, zero_mul]
      rw [hsub]
      refine sum_congr rfl fun S hS => ?_
      have hc1 : boolAnfCoeff f S = 1 :=
        (zmod2_eq_zero_or_one _).resolve_left (mem_filter.mp hS).2
      rw [hc1, one_mul, prod_eq_ite_subset]
      split_ifs <;> simp
    by_cases hfx : f x = 0
    · rw [ite_eq_right (not_not.mpr hfx), sub_zero]
      have hdvd2 : (2 : ℤ) ∣ F x := by
        rw [hfx] at hcast
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (F x) 2).mp hcast
      obtain ⟨m, hm⟩ := hdvd2
      rw [hm, mul_pow]
      have hle : M - 1 ≤ 2 ^ M := by
        have := Nat.lt_two_pow_self (n := M); omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hle) _
    · rw [ite_eq_left hfx]
      have hfx1 : f x = 1 := (zmod2_eq_zero_or_one _).resolve_left hfx
      rw [hfx1] at hcast
      have hdvd2 : (2 : ℤ) ∣ F x - 1 := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd (F x - 1) 2).mp ?_
        rw [Int.cast_sub, Int.cast_one, hcast, sub_self]
      obtain ⟨m, hm⟩ := hdvd2
      have hF_eq : F x = 2 * m + 1 := by linarith only [hm]
      rw [hF_eq]
      exact (pow_dvd_pow (2 : ℤ) (by omega : M - 1 ≤ M + 1)).trans
        (two_pow_dvd_odd_pow_two_pow_sub_one m M)
  have hsum_cong : (2 : ℤ) ^ (M - 1) ∣
      (∑ x : Fin n → ZMod 2, F x ^ (2 ^ M)) - (boolHammingWeight f : ℤ) := by
    have hwt : (boolHammingWeight f : ℤ) =
        ∑ x : Fin n → ZMod 2, if f x ≠ 0 then (1 : ℤ) else 0 := by
      rw [boolHammingWeight, Finset.card_filter, Nat.cast_sum]
      exact sum_congr rfl fun x _ => by split_ifs <;> rfl
    rw [hwt, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun x _ => hF_mod x
  have hsum_dvd : (2 : ℤ) ^ (M - 1) ∣ ∑ x : Fin n → ZMod 2, F x ^ (2 ^ M) := by
    have hexp : ∀ x : Fin n → ZMod 2,
        F x ^ (2 ^ M) =
          ∑ k ∈ 𝒜.piAntidiag (2 ^ M),
            (Nat.multinomial 𝒜 k : ℤ) *
              ∏ S ∈ 𝒜, (if S ⊆ vecSupp x then (1 : ℤ) else 0) ^ (k S) := by
      intro x
      dsimp only [F]
      rw [Finset.sum_pow_eq_sum_piAntidiag]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.dvd_sum fun k hk => ?_
    rw [← Finset.mul_sum]
    have hk_sum : ∑ S ∈ 𝒜, k S = 2 ^ M := (Finset.mem_piAntidiag.mp hk).1
    let 𝒜_pos := 𝒜.filter fun S => 0 < k S
    let T : Finset (Fin n) := 𝒜_pos.biUnion id
    have hprod_eq : ∀ x : Fin n → ZMod 2,
        (∏ S ∈ 𝒜, (if S ⊆ vecSupp x then (1 : ℤ) else 0) ^ (k S)) =
          if T ⊆ vecSupp x then (1 : ℤ) else 0 := by
      intro x
      by_cases hT : T ⊆ vecSupp x
      · rw [ite_eq_left hT]
        refine Finset.prod_eq_one fun S hS => ?_
        by_cases hkS : 0 < k S
        · have hST : S ⊆ T := Finset.subset_biUnion_of_mem id (mem_filter.mpr ⟨hS, hkS⟩)
          rw [ite_eq_left (hST.trans hT), one_pow]
        · have hk0 : k S = 0 := by omega
          rw [hk0, pow_zero]
      · rw [ite_eq_right hT]
        rw [Finset.not_subset] at hT
        obtain ⟨i, hiT, hni⟩ := hT
        obtain ⟨S, hSpos, hiS⟩ := Finset.mem_biUnion.mp hiT
        have hS := (mem_filter.mp hSpos).1
        have hkS : 0 < k S := (mem_filter.mp hSpos).2
        refine Finset.prod_eq_zero hS ?_
        have hnsub : ¬ S ⊆ vecSupp x := fun hsub => hni (hsub hiS)
        rw [ite_eq_right hnsub, zero_pow (Nat.ne_of_gt hkS)]
    simp_rw [hprod_eq]
    have hsum_T : (∑ x : Fin n → ZMod 2, if T ⊆ vecSupp x then (1 : ℤ) else 0) =
        (2 : ℤ) ^ (n - T.card) := by
      rw [Finset.sum_boole]
      have hcard_T : (univ.filter fun x : Fin n → ZMod 2 => T ⊆ vecSupp x).card =
          2 ^ (n - T.card) := by
        have hbij : (univ.filter fun x : Fin n → ZMod 2 => T ⊆ vecSupp x).card =
            (univ \ T).powerset.card := by
          refine Finset.card_bij (fun x _ => vecSupp x \ T) ?_ ?_ ?_
          · intro x _; rw [mem_powerset]
            exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
          · intro x₁ hx₁ x₂ hx₂ h'
            have h1 := (mem_filter.mp hx₁).2
            have h2 := (mem_filter.mp hx₂).2
            apply (vecSuppEquiv n).injective
            change vecSupp x₁ = vecSupp x₂
            rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h']
          · intro U hU
            have hUT : U ⊆ univ \ T := mem_powerset.mp hU
            refine ⟨indVec (T ∪ U), ?_, ?_⟩
            · rw [mem_filter]
              exact ⟨mem_univ _, by rw [vecSupp_indVec]; exact Finset.subset_union_left⟩
            · rw [vecSupp_indVec]
              ext i
              simp only [mem_sdiff, mem_union]
              constructor
              · rintro ⟨h1 | h2, hnt⟩
                · exact absurd h1 hnt
                · exact h2
              · intro hiU
                exact ⟨Or.inr hiU, (mem_sdiff.mp (hUT hiU)).2⟩
        rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ T),
          Finset.card_univ, Fintype.card_fin]
      rw [hcard_T, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum_T]
    have hdvd_mult : (2 : ℤ) ^ (𝒜_pos.card - 1) ∣ (Nat.multinomial 𝒜 k : ℤ) := by
      exact_mod_cast two_pow_dvd_multinomial_two_pow 𝒜 k M hk_sum
    have h𝒜_pos_ne : 1 ≤ 𝒜_pos.card := by
      by_contra h0
      have hemp : 𝒜_pos = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall0 : ∀ S ∈ 𝒜, k S = 0 := by
        intro S hS
        by_contra hne
        have hmem : S ∈ 𝒜_pos := mem_filter.mpr ⟨hS, Nat.pos_of_ne_zero hne⟩
        rw [hemp] at hmem; exact Finset.notMem_empty S hmem
      have hsum0 : ∑ S ∈ 𝒜, k S = 0 := Finset.sum_eq_zero hall0
      rw [hsum0] at hk_sum
      exact (Nat.pow_pos (by omega : 0 < 2)).ne hk_sum
    have hT_le : T.card ≤ 𝒜_pos.card * d := by
      calc T.card ≤ ∑ S ∈ 𝒜_pos, S.card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ 𝒜_pos, d := Finset.sum_le_sum fun S hS => h𝒜_deg S (mem_filter.mp hS).1
        _ = 𝒜_pos.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hT_le_n : T.card ≤ n := by
      calc T.card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ T
        _ = n := Fintype.card_fin n
    have hexp_ge : M - 1 ≤ (𝒜_pos.card - 1) + (n - T.card) := by
      by_contra hlt
      have hle_m : 𝒜_pos.card + (n - T.card) ≤ M - 1 := by omega
      have h1 : n ≤ (M - 1) * d := by
        calc n = T.card + (n - T.card) := by omega
          _ ≤ 𝒜_pos.card * d + (n - T.card) * d :=
              Nat.add_le_add hT_le (Nat.le_mul_of_pos_right _ (by omega))
          _ = (𝒜_pos.card + (n - T.card)) * d := (Nat.add_mul _ _ _).symm
          _ ≤ (M - 1) * d := Nat.mul_le_mul_right d hle_m
      have h2 : n + d - 1 < M * d := by
        have hmul : (M - 1) * d + d = M * d := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))]
        omega
      have hdiv_lt : (n + d - 1) / d < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      exact Nat.lt_irrefl M hdiv_lt
    have hmul_dvd : (2 : ℤ) ^ ((𝒜_pos.card - 1) + (n - T.card)) ∣
        (Nat.multinomial 𝒜 k : ℤ) * (2 : ℤ) ^ (n - T.card) := by
      rw [pow_add]
      exact mul_dvd_mul hdvd_mult dvd_rfl
    exact (pow_dvd_pow (2 : ℤ) hexp_ge).trans hmul_dvd
  have hwt_dvd_int : (2 : ℤ) ^ (M - 1) ∣ (boolHammingWeight f : ℤ) := by
    have hsub := dvd_sub hsum_dvd hsum_cong
    simpa using hsub
  exact_mod_cast hwt_dvd_int

private theorem bent_subset_walsh_identity {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBent f) (S : Finset (Fin (2 * k))) :
    (2 : ℤ) ^ (k + 1) *
        ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
          (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) +
      (2 : ℤ) ^ (2 * k) =
    (2 : ℤ) ^ (k + S.card) +
      (2 : ℤ) ^ (S.card + 1) *
        ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
          (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
  let subS : Finset (Fin (2 * k) → ZMod 2) :=
    univ.filter fun α : Fin (2 * k) → ZMod 2 => ∀ i, α i ≠ 0 → i ∈ S
  have hsubS_card : subS.card = 2 ^ S.card := by
    have hbij : subS.card = S.powerset.card := by
      refine Finset.card_bij (fun α _ => vecSupp α) ?_ ?_ ?_
      · intro α hα; rw [mem_powerset]
        intro i hi; exact (mem_filter.mp hα).2 i (mem_filter.mp hi).2
      · intro α₁ _ α₂ _ h'; exact (vecSuppEquiv (2 * k)).injective h'
      · intro T hT
        refine ⟨indVec T, ?_, vecSupp_indVec T⟩
        rw [mem_filter]
        refine ⟨mem_univ _, fun i hi => (mem_powerset.mp hT) ?_⟩
        by_contra hni; exact hi (by simp [indVec, hni])
    rw [hbij, Finset.card_powerset]
  have hway1 : (∑ α ∈ subS, boolWalshSum f α) =
      (2 : ℤ) ^ (k + S.card) - (2 : ℤ) ^ (k + 1) *
        ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
          (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) := by
    have hsign := (isBent_bentDual_and_involutive hf).1
    have hterm : ∀ α ∈ subS, boolWalshSum f α =
        (2 : ℤ) ^ k * (1 - 2 * if bentDual f α ≠ 0 then (1 : ℤ) else 0) := by
      intro α _
      rw [hsign α]
      by_cases hd : bentDual f α = 0 <;> simp [hd]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.sum_boole, hsubS_card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have hfilt_eq : subS.filter (fun α => bentDual f α ≠ 0) =
        univ.filter fun α : Fin (2 * k) → ZMod 2 =>
          (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0 := by
      ext α; simp [subS]
    rw [hfilt_eq, mul_sub, ← pow_add, ← mul_assoc, ← pow_succ]
  have hway2 : (∑ α ∈ subS, boolWalshSum f α) =
      (2 : ℤ) ^ (2 * k) - (2 : ℤ) ^ (S.card + 1) *
        ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
          (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
    have hexp : ∀ α ∈ subS, boolWalshSum f α =
        ∑ x : Fin (2 * k) → ZMod 2, zmod2Sign (f x) * zmod2Sign (dotProduct x α) := by
      intro α _
      rw [boolWalshSum_eq_sum_sign]
      exact sum_congr rfl fun x _ => zmod2Sign_add _ _
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hinner : ∀ x : Fin (2 * k) → ZMod 2,
        (∑ α ∈ subS, zmod2Sign (f x) * zmod2Sign (dotProduct x α)) =
          if ∀ i ∈ S, x i = 0 then (2 : ℤ) ^ S.card * zmod2Sign (f x) else 0 := by
      intro x
      rw [← Finset.mul_sum]
      by_cases hx0 : ∀ i ∈ S, x i = 0
      · rw [ite_eq_left hx0]
        have hdot0 : ∀ α ∈ subS, zmod2Sign (dotProduct x α) = 1 := by
          intro α hα
          have hd0 : dotProduct x α = 0 := by
            unfold dotProduct
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hiS : i ∈ S
            · rw [hx0 i hiS, zero_mul]
            · have hα0 : α i = 0 := by
                by_contra hne; exact hiS ((mem_filter.mp hα).2 i hne)
              rw [hα0, mul_zero]
          rw [hd0, zmod2Sign_zero]
        rw [Finset.sum_congr rfl hdot0, Finset.sum_const, hsubS_card, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat, mul_comm]
      · rw [ite_eq_right hx0]
        push Not at hx0
        obtain ⟨i, hiS, hxi⟩ := hx0
        have hxi1 : x i = 1 := (zmod2_eq_zero_or_one (x i)).resolve_left hxi
        let e : Fin (2 * k) → ZMod 2 := Pi.single i 1
        have he_sub : ∀ α ∈ subS, α + e ∈ subS := by
          intro α hα
          rw [mem_filter]
          refine ⟨mem_univ _, fun j hj => ?_⟩
          by_cases hji : j = i
          · exact hji ▸ hiS
          · have hαj : α j ≠ 0 := by simpa [e, Pi.single_apply, hji] using hj
            exact (mem_filter.mp hα).2 j hαj
        have hshift : (∑ α ∈ subS, zmod2Sign (dotProduct x (α + e))) =
            ∑ α ∈ subS, zmod2Sign (dotProduct x α) := by
          refine Finset.sum_nbij (fun α => α + e) (fun α hα => he_sub α hα) ?_ ?_ (fun _ _ => rfl)
          · intro α₁ _ α₂ _ h'
            ext j
            have hj := congrFun h' j
            have := congrArg (· + e j) hj
            simpa [zmod2_add_cancel_right] using this
          · intro β hβ
            refine ⟨β + e, Finset.mem_coe.mpr (he_sub β (Finset.mem_coe.mp hβ)), ?_⟩
            ext j; exact zmod2_add_cancel_right (β j) (e j)
        have hneg : ∀ α ∈ subS,
            zmod2Sign (dotProduct x (α + e)) = -zmod2Sign (dotProduct x α) := by
          intro α _
          have hxe : dotProduct x e = 1 := by simp [e, dotProduct, Pi.single_apply, hxi1]
          rw [dotProduct_add, hxe, zmod2Sign_add, zmod2Sign_one, mul_neg_one]
        rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hshift
        have hsum0 : (∑ α ∈ subS, zmod2Sign (dotProduct x α)) = 0 := by linarith only [hshift]
        rw [hsum0, mul_zero]
    simp_rw [hinner, ← Finset.sum_filter, ← Finset.mul_sum]
    let Zset : Finset (Fin (2 * k) → ZMod 2) :=
      univ.filter fun x : Fin (2 * k) → ZMod 2 => ∀ i ∈ S, x i = 0
    have hZ_card : Zset.card = 2 ^ (2 * k - S.card) := by
      have hbij : Zset.card = (univ \ S).powerset.card := by
        refine Finset.card_bij (fun x _ => vecSupp x) ?_ ?_ ?_
        · intro x hx; rw [mem_powerset]
          intro i hi
          rw [mem_sdiff]
          refine ⟨mem_univ _, fun hiS => (mem_filter.mp hi).2 ((mem_filter.mp hx).2 i hiS)⟩
        · intro x₁ _ x₂ _ h'; exact (vecSuppEquiv (2 * k)).injective h'
        · intro T hT
          refine ⟨indVec T, ?_, vecSupp_indVec T⟩
          rw [mem_filter]
          refine ⟨mem_univ _, fun i hiS => ?_⟩
          have hni : i ∉ T := fun hiT => (mem_sdiff.mp (mem_powerset.mp hT hiT)).2 hiS
          simp [indVec, hni]
      rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    have hterm2 : ∀ x ∈ Zset,
        zmod2Sign (f x) = (1 : ℤ) - 2 * if f x ≠ 0 then (1 : ℤ) else 0 := by
      intro x _
      unfold zmod2Sign
      by_cases hfx : f x = 0 <;> simp [hfx]
    have hZ_eq : (∑ x ∈ Zset, zmod2Sign (f x)) =
        (2 : ℤ) ^ (2 * k - S.card) - 2 *
          ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
            (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
      have hfiltZ : Zset.filter (fun x => f x ≠ 0) =
          univ.filter fun x : Fin (2 * k) → ZMod 2 =>
            (∀ i ∈ S, x i = 0) ∧ f x ≠ 0 := by
        ext x; simp [Zset]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_boole, hZ_card, hfiltZ, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
    change (2 : ℤ) ^ S.card * (∑ x ∈ Zset, zmod2Sign (f x)) = _
    rw [hZ_eq, mul_sub, ← pow_add, Nat.add_sub_of_le (Finset.card_le_univ S |>.trans_eq
      (Fintype.card_fin (2 * k))), ← mul_assoc, ← pow_succ]
  linarith only [hway1, hway2]

private theorem boolAnfCoeff_eq_zero_of_two_dvd_wt_sub {n : ℕ}
    (g : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n))
    (hdvd : (2 : ℤ) ∣
      ((univ.filter fun α : Fin n → ZMod 2 => (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0).card : ℤ)) :
    boolAnfCoeff g S = 0 := by
  have hcast : ((univ.filter fun α : Fin n → ZMod 2 =>
      (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0).card : ZMod 2) = boolAnfCoeff g S := by
    unfold boolAnfCoeff
    have hfilt : (univ.filter fun α : Fin n → ZMod 2 =>
        (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0) =
        (univ.filter fun α : Fin n → ZMod 2 => ∀ i, α i ≠ 0 → i ∈ S).filter
          fun α => g α ≠ 0 := by
      ext α; simp
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun α _ => ?_
    rcases zmod2_eq_zero_or_one (g α) with h' | h' <;> simp [h']
  rw [← hcast]
  have hcast_int : (((univ.filter fun α : Fin n → ZMod 2 =>
      (∀ i, α i ≠ 0 → i ∈ S) ∧ g α ≠ 0).card : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
  simpa using hcast_int

private theorem boolAnfCoeff_bentDual_eq_zero_of_dvd {k : ℕ}
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) (S : Finset (Fin (2 * k)))
    (hk2 : k + 2 ≤ 2 * k) (hSk : k + 2 ≤ k + S.card)
    (h3 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (S.card + 1) *
      ((univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ)) :
    boolAnfCoeff (bentDual f) S = 0 := by
  apply boolAnfCoeff_eq_zero_of_two_dvd_wt_sub
  have hid := bent_subset_walsh_identity hf S
  have h1 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (2 * k) := pow_dvd_pow 2 hk2
  have h2 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + S.card) := pow_dvd_pow 2 hSk
  have hterm : (2 : ℤ) ^ (k + 1) *
      ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
        (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) =
      (2 : ℤ) ^ (k + S.card) +
      (2 : ℤ) ^ (S.card + 1) *
        ((univ.filter fun x : Fin (2 * k) → ZMod 2 =>
          (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) -
      (2 : ℤ) ^ (2 * k) := by linarith only [hid]
  have hdvd : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (k + 1) *
      ((univ.filter fun α : Fin (2 * k) → ZMod 2 =>
        (∀ i, α i ≠ 0 → i ∈ S) ∧ bentDual f α ≠ 0).card : ℤ) := by
    rw [hterm]
    exact dvd_sub (dvd_add h2 h3) h1
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero (k + 1) (by decide : (2 : ℤ) ≠ 0))).mp hdvd

private theorem boolAlgDeg_bentDual_le_half {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) :
    boolAlgDeg (bentDual f) ≤ k := by
  rw [boolAlgDeg_le_iff]
  intro S hS
  exact boolAnfCoeff_bentDual_eq_zero_of_dvd hf S (by omega) (by omega)
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)

private theorem two_le_boolAlgDeg_of_isBent {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) :
    2 ≤ boolAlgDeg f := by
  by_contra hlt
  have hdeg1 : boolAlgDeg f ≤ 1 := by omega
  let α : Fin (2 * k) → ZMod 2 := fun i => boolAnfCoeff f {i}
  let c : ZMod 2 := boolAnfCoeff f ∅
  have hf_aff : ∀ x : Fin (2 * k) → ZMod 2, f x = dotProduct x α + c := by
    intro x
    rw [anf_expansion f x]
    have hsub : (∑ S : Finset (Fin (2 * k)), boolAnfCoeff f S * ∏ i ∈ S, x i) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin (2 * k)) => S.card ≤ 1),
          boolAnfCoeff f S * ∏ i ∈ S, x i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
      simp only [mem_filter, mem_univ, true_and, not_le] at hS
      rw [(boolAlgDeg_le_iff f 1).mp hdeg1 S hS, zero_mul]
    rw [hsub]
    have hsplit : (univ.filter fun S : Finset (Fin (2 * k)) => S.card ≤ 1) =
        insert ∅ (univ.image fun i : Fin (2 * k) => ({i} : Finset (Fin (2 * k)))) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_insert, Finset.mem_image]
      constructor
      · intro hle
        have h01 : S.card = 0 ∨ S.card = 1 := by omega
        rcases h01 with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact Or.inr ⟨i, hi.symm⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [Finset.sum_image (fun i _ j _ h' => Finset.singleton_injective h')]
    simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, c, α, dotProduct]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hwα : boolWalshSum f α = zmod2Sign c * (2 : ℤ) ^ (2 * k) := by
    rw [boolWalshSum_eq_sum_sign]
    have hterm : ∀ x : Fin (2 * k) → ZMod 2,
        zmod2Sign (f x + dotProduct x α) = zmod2Sign c := by
      intro x
      rw [hf_aff x]
      congr 1
      calc dotProduct x α + c + dotProduct x α = c + (dotProduct x α + dotProduct x α) := by ring
        _ = c := by rw [zmod2_add_self, add_zero]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hsq := hf α
  rw [hwα, mul_pow, zmod2Sign_sq, one_mul, ← pow_mul] at hsq
  have hpow_lt : (2 : ℤ) ^ (2 * k) < (2 : ℤ) ^ (2 * k * 2) :=
    pow_lt_pow_right₀ (by omega : (1 : ℤ) < 2) (by omega)
  linarith only [hsq, hpow_lt]

/-- **Rothaus's theorem (1976):** every bent function on `2 * k` bits with `2 ≤ k` has algebraic
degree `2 ≤ boolAlgDeg f ≤ k`. -/
theorem boolAlgDeg_le_of_isBent {k : ℕ} (hk : 2 ≤ k) {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    2 ≤ boolAlgDeg f ∧ boolAlgDeg f ≤ k := by
  refine ⟨two_le_boolAlgDeg_of_isBent (by omega) hf, ?_⟩
  have hinv := isBent_bentDual_and_involutive hf
  have hle := boolAlgDeg_bentDual_le_half hk hinv.2.1
  rwa [hinv.2.2.1] at hle

/-- **Hou's dual-degree inequality (1998):** for bent `f` on `2 * k` bits (`2 ≤ k`) with
`boolAlgDeg f ≤ d` (`2 ≤ d`), `(d - 1) * boolAlgDeg (bentDual f) ≤ (d - 2) * k + d`. -/
theorem mul_boolAlgDeg_bentDual_le {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) (hdeg : boolAlgDeg f ≤ d) :
    (d - 1) * boolAlgDeg (bentDual f) ≤ (d - 2) * k + d := by
  by_contra hgt
  have hdeg_pos : 0 < boolAlgDeg (bentDual f) := by
    by_contra h0
    have hz : boolAlgDeg (bentDual f) = 0 := by omega
    rw [hz, mul_zero] at hgt
    exact hgt (Nat.zero_le _)
  have hne_filt : (univ.filter fun S : Finset (Fin (2 * k)) =>
      boolAnfCoeff (bentDual f) S ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : boolAlgDeg (bentDual f) = 0 := by unfold boolAlgDeg; rw [hemp]; rfl
    omega
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup _ hne_filt Finset.card
  have hScard_eq : S.card = boolAlgDeg (bentDual f) := hScard.symm
  have hS_ne : boolAnfCoeff (bentDual f) S ≠ 0 := (mem_filter.mp hSmem).2
  have hS_le_k : S.card ≤ k := by
    rw [hScard_eq]; exact boolAlgDeg_bentDual_le_half hk hf
  have hS_ge_3 : 3 ≤ S.card := by
    by_contra hlt3
    have h1 : (d - 1) * S.card ≤ 2 * (d - 1) := by
      calc (d - 1) * S.card ≤ (d - 1) * 2 := Nat.mul_le_mul_left (d - 1) (by omega)
        _ = 2 * (d - 1) := mul_comm _ _
    have h2 : 2 * (d - 1) ≤ (d - 2) * k + d := by
      have hdk : (d - 2) * 2 ≤ (d - 2) * k := Nat.mul_le_mul_left (d - 2) hk
      omega
    rw [← hScard_eq] at hgt
    omega
  have hmul_lt : (k - S.card + 1) * d < 2 * k - S.card := by
    rw [← hScard_eq] at hgt
    have hgt' : (d - 2) * k + d < (d - 1) * S.card := by omega
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega, hS_le_k,
      show S.card ≤ 2 * k by omega] at hgt' ⊢
    nlinarith only [hgt']
  have hdiv_ge : k - S.card + 1 ≤ ((2 * k - S.card) + d - 1) / d - 1 := by
    have hle : (k - S.card + 2) * d ≤ (2 * k - S.card) + d - 1 := by
      have : (k - S.card + 2) * d = (k - S.card + 1) * d + d := by ring
      omega
    have hdiv : k - S.card + 2 ≤ ((2 * k - S.card) + d - 1) / d :=
      (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hle
    omega
  let comp : Finset (Fin (2 * k)) := univ \ S
  have hcomp_card : comp.card = 2 * k - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let eComp : Fin (2 * k - S.card) ≃ comp :=
    (comp.equivFinOfCardEq hcomp_card).symm
  let ι : (Fin (2 * k - S.card) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) :=
    { toFun := fun y i => if hi : i ∈ comp then y (eComp.symm ⟨i, hi⟩) else 0
      map_add' := fun y₁ y₂ => by ext i; by_cases hi : i ∈ comp <;> simp [hi]
      map_smul' := fun c y => by ext i; by_cases hi : i ∈ comp <;> simp [hi] }
  let fRest : (Fin (2 * k - S.card) → ZMod 2) → ZMod 2 := fun y => f (ι y + 0)
  have hfRest_deg : boolAlgDeg fRest ≤ d := (boolAlgDeg_affine_le f ι 0).trans hdeg
  have hwt_eq : boolHammingWeight fRest =
      (univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card := by
    unfold boolHammingWeight
    refine Finset.card_bij (fun y _ => ι y) ?_ ?_ ?_
    · intro y hy
      have hne : f (ι y) ≠ 0 := by simpa [fRest] using (mem_filter.mp hy).2
      rw [mem_filter]
      refine ⟨mem_univ _, fun i hiS => ?_, hne⟩
      have hnc : i ∉ comp := by simp [comp, hiS]
      simp [ι, hnc]
    · intro y₁ _ y₂ _ h'
      ext j
      have hj := congrFun h' (eComp j).val
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, (eComp j).property, ↓reduceDIte,
        eComp.symm_apply_apply] at hj
      exact hj
    · intro x hx
      rcases (mem_filter.mp hx).2 with ⟨hx0, hne⟩
      have hι : ι (fun j => x (eComp j).val) = x := by
        ext i
        by_cases hic : i ∈ comp
        · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hic, ↓reduceDIte]
          exact congrArg x (congrArg Subtype.val (eComp.apply_symm_apply ⟨i, hic⟩))
        · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hic, ↓reduceDIte]
          have hiS : i ∈ S := by
            by_contra hns; exact hic (mem_sdiff.mpr ⟨mem_univ _, hns⟩)
          exact (hx0 i hiS).symm
      exact ⟨fun j => x (eComp j).val, mem_filter.mpr ⟨mem_univ _, by simpa [fRest, hι] using hne⟩,
        hι⟩
  have hdvd_mc := two_pow_dvd_boolHammingWeight (by omega : 1 ≤ d) hfRest_deg
  rw [hwt_eq] at hdvd_mc
  have hdvd_rest : (2 : ℤ) ^ (k - S.card + 1) ∣
      ((univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
    exact_mod_cast (Nat.pow_dvd_pow 2 hdiv_ge).trans hdvd_mc
  have h3 : (2 : ℤ) ^ (k + 2) ∣ (2 : ℤ) ^ (S.card + 1) *
      ((univ.filter fun x : Fin (2 * k) → ZMod 2 => (∀ i ∈ S, x i = 0) ∧ f x ≠ 0).card : ℤ) := by
    rw [show k + 2 = (S.card + 1) + (k - S.card + 1) by omega, pow_add]
    exact mul_dvd_mul dvd_rfl hdvd_rest
  exact hS_ne (boolAnfCoeff_bentDual_eq_zero_of_dvd hf S (by omega) (by omega) h3)

/-- Extreme bent degrees (`2` and `k`) are preserved by `bentDual` for all `2 ≤ k`. -/
theorem boolAlgDeg_bentDual_extremes_iff {k : ℕ} (hk : 2 ≤ k)
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsBent f) :
    (boolAlgDeg f = 2 ↔ boolAlgDeg (bentDual f) = 2) ∧
    (boolAlgDeg f = k ↔ boolAlgDeg (bentDual f) = k) := by
  have hinv := isBent_bentDual_and_involutive hf
  have hdual_bent : IsBent (bentDual f) := hinv.2.1
  have hinvol : bentDual (bentDual f) = f := hinv.2.2.1
  have hdeg_f := boolAlgDeg_le_of_isBent hk hf
  have hdeg_d := boolAlgDeg_le_of_isBent hk hdual_bent
  constructor
  · constructor
    · intro h2
      have hle := mul_boolAlgDeg_bentDual_le hk (le_refl 2) hf h2.le
      omega
    · intro h2
      have hle := mul_boolAlgDeg_bentDual_le hk (le_refl 2) hdual_bent h2.le
      rw [hinvol] at hle
      omega
  · have hlt_imp : ∀ g : (Fin (2 * k) → ZMod 2) → ZMod 2,
        IsBent g → boolAlgDeg g < k → boolAlgDeg (bentDual g) < k := by
      intro g hg hlt
      have hge2 := (boolAlgDeg_le_of_isBent hk hg).1
      have hk3 : 3 ≤ k := by omega
      have hhou := mul_boolAlgDeg_bentDual_le hk (by omega : 2 ≤ k - 1) hg
        (by omega : boolAlgDeg g ≤ k - 1)
      have hstrict : (k - 1 - 2) * k + (k - 1) < (k - 1 - 1) * k := by
        have hstep : (k - 1 - 1) * k = (k - 1 - 2) * k + k := by
          rw [show k - 1 - 1 = (k - 1 - 2) + 1 by omega, add_mul, one_mul]
        omega
      have hmul_lt : (k - 1 - 1) * boolAlgDeg (bentDual g) < (k - 1 - 1) * k :=
        lt_of_le_of_lt hhou hstrict
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    constructor
    · intro heq
      by_contra hne
      have hlt : boolAlgDeg (bentDual f) < k := by omega
      have := hlt_imp (bentDual f) hdual_bent hlt
      rw [hinvol] at this
      omega
    · intro heq
      by_contra hne
      have hlt : boolAlgDeg f < k := by omega
      have := hlt_imp f hf hlt
      omega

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
      exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv xy := by
    rcases xy with ⟨x, y⟩
    apply Prod.ext
    · ext i; simp [i.isLt]
    · ext i
      have hnot : ¬ (k + i.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg y (Fin.ext (by dsimp; omega))

private theorem dotProduct_splitHalves {k : ℕ} (z w : Fin (2 * k) → ZMod 2) :
    dotProduct z w =
      dotProduct (splitHalvesEquiv k z).fst (splitHalvesEquiv k w).fst +
      dotProduct (splitHalvesEquiv k z).snd (splitHalvesEquiv k w).snd := by
  unfold dotProduct splitHalvesEquiv
  dsimp only [Equiv.coe_fn_mk]
  rw [fin_sum_split (by omega : k ≤ 2 * k)]
  congr 1
  rw [← Equiv.sum_comp (finCongr (show k = 2 * k - k by omega))]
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
  have hwalsh : ∀ z : Fin (2 * k) → ZMod 2,
      boolWalshSum (maioranaMcFarland π g) z =
        (2 : ℤ) ^ k * zmod2Sign
          (dotProduct (fun i : Fin k => z ⟨k + i.val, by omega⟩)
            (π.symm (fun i : Fin k => z ⟨i.val, by omega⟩)) +
          g (π.symm (fun i : Fin k => z ⟨i.val, by omega⟩))) := by
    intro z
    let α : Fin k → ZMod 2 := (splitHalvesEquiv k z).fst
    let β : Fin k → ZMod 2 := (splitHalvesEquiv k z).snd
    rw [boolWalshSum_eq_sum_sign, ← Equiv.sum_comp (splitHalvesEquiv k).symm]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (x y : Fin k → ZMod 2),
        zmod2Sign (maioranaMcFarland π g ((splitHalvesEquiv k).symm (x, y)) +
          dotProduct ((splitHalvesEquiv k).symm (x, y)) z) =
        zmod2Sign (g y + dotProduct y β) * zmod2Sign (dotProduct x (π y + α)) := by
      intro x y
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
        if y = π.symm α then (2 : ℤ) ^ k * zmod2Sign (g y + dotProduct y β) else 0 := by
      intro y
      rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
      by_cases hy : y = π.symm α
      · subst hy
        have h0 : π (π.symm α) + α = 0 := by
          rw [π.apply_symm_apply]; exact funext fun i => zmod2_add_self (α i)
        rw [ite_eq_left h0, ite_eq_left rfl, mul_comm]
      · have hne : π y + α ≠ 0 := by
          intro h0
          apply hy
          have hπα : π y = α := funext fun i => zmod2_eq_of_add_eq_zero (congrFun h0 i)
          exact (π.eq_symm_apply.mpr hπα)
        rw [ite_eq_right hne, ite_eq_right hy, mul_zero]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    rw [dotProduct_comm _ β, add_comm (g _)]
    rfl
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
      ext i; simp [i.isLt]
    have hswap2 : (fun i : Fin k =>
        (fun j : Fin (2 * k) =>
          if h : j.val < k then z ⟨k + j.val, by omega⟩ else z ⟨j.val - k, by omega⟩)
          ⟨k + i.val, by omega⟩) =
        fun i : Fin k => z ⟨i.val, by omega⟩ := by
      ext i
      have hnot : ¬ (k + i.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg z (Fin.ext (by dsimp; omega))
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
        maioranaMcFarland π g ((splitHalvesEquiv k).symm (0, y)) = g y := by
      intro π g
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
          π y i + g₁ y := by
      intro π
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
    have h' := congrArg (· + g₁ y) hi
    simpa [zmod2_add_cancel_right] using h'
  exact Prod.ext hπ rfl

/-- Every degree `d` with `2 ≤ d ≤ k` is attained by a bent function (and its dual). -/
theorem exists_isBent_boolAlgDeg_eq {k d : ℕ} (hd2 : 2 ≤ d) (hdk : d ≤ k) :
    ∃ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      IsBent f ∧ boolAlgDeg f = d ∧ boolAlgDeg (bentDual f) = d := by
  let g : (Fin k → ZMod 2) → ZMod 2 := fun y =>
    ∏ i ∈ univ.filter (fun i : Fin k => i.val < d), y i
  let f := maioranaMcFarland (Equiv.refl (Fin k → ZMod 2)) g
  have hmf := isBent_and_dual_maioranaMcFarland (Equiv.refl (Fin k → ZMod 2)) g
  let Dset : Finset (Fin (2 * k)) :=
    (univ.filter fun i : Fin k => i.val < d).image fun i => ⟨k + i.val, by omega⟩
  have hD_card : Dset.card = d := by
    rw [Finset.card_image_of_injective]
    · have hbij : (univ.filter fun i : Fin k => i.val < d).card = (range d).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h'; exact Fin.ext h'
        · intro m hm
          have hmlt := mem_range.mp hm
          exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hmlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    · intro i₁ i₂ h'
      have := congrArg Fin.val h'; dsimp at this; exact Fin.ext (by omega)
  let Pset (i : Fin k) : Finset (Fin (2 * k)) := {⟨i.val, by omega⟩, ⟨k + i.val, by omega⟩}
  have hP_ne_D : ∀ i : Fin k, Pset i ≠ Dset := by
    intro i hEq
    have hmem : (⟨i.val, by omega⟩ : Fin (2 * k)) ∈ Dset := hEq ▸ mem_insert_self _ _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have := congrArg Fin.val hj
    dsimp at this
    omega
  let c : Finset (Fin (2 * k)) → ZMod 2 := fun S =>
    (if S = Dset then 1 else 0) + ∑ i : Fin k, if S = Pset i then 1 else 0
  have hf_anf : ∀ z : Fin (2 * k) → ZMod 2,
      f z = ∑ S : Finset (Fin (2 * k)), c S * ∏ j ∈ S, z j := by
    intro z
    have hD_prod : ∏ j ∈ Dset, z j = g (fun i : Fin k => z ⟨k + i.val, by omega⟩) := by
      dsimp only [Dset, g]
      rw [Finset.prod_image]
      intro i₁ _ i₂ _ h'; have := congrArg Fin.val h'; dsimp at this; exact Fin.ext (by omega)
    have hP_prod : ∀ i : Fin k, ∏ j ∈ Pset i, z j =
        z ⟨i.val, by omega⟩ * z ⟨k + i.val, by omega⟩ := by
      intro i
      have hne : (⟨i.val, by omega⟩ : Fin (2 * k)) ≠ ⟨k + i.val, by omega⟩ := by
        intro h'; have := congrArg Fin.val h'; dsimp at this; omega
      exact Finset.prod_pair hne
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
      have hneD : S ≠ Dset := fun h => by rw [h, hD_card] at hS; omega
      have hneP : ∀ i : Fin k, S ≠ Pset i := by
        intro i h
        have hcard : (Pset i).card ≤ 2 := Finset.card_le_two
        rw [h] at hS; omega
      simp [c, hneD, hneP]
    have hge : d ≤ boolAlgDeg f := by
      have hcoeffD : boolAnfCoeff f Dset = 1 := by
        rw [boolAnfCoeff_unique f c hf_anf Dset]
        have hne : ∀ i : Fin k, Dset ≠ Pset i := fun i h => hP_ne_D i h.symm
        simp [c, hne]
      have hmem : Dset ∈ univ.filter fun S : Finset (Fin (2 * k)) => boolAnfCoeff f S ≠ 0 := by
        rw [mem_filter]; exact ⟨mem_univ _, by rw [hcoeffD]; exact one_ne_zero⟩
      rw [← hD_card]
      exact Finset.le_sup (f := Finset.card) hmem
    exact le_antisymm hle hge
  have hdual_aff : IsAffineEquiv (bentDual f) f := by
    let swapL : (Fin (2 * k) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) :=
      { toFun := fun z i =>
          if hi : i.val < k then z ⟨k + i.val, by omega⟩ else z ⟨i.val - k, by omega⟩
        invFun := fun z i =>
          if hi : i.val < k then z ⟨k + i.val, by omega⟩ else z ⟨i.val - k, by omega⟩
        map_add' := fun z₁ z₂ => by ext i; by_cases hi : i.val < k <;> simp [hi]
        map_smul' := fun r z => by ext i; by_cases hi : i.val < k <;> simp [hi]
        left_inv := fun z => by
          ext i
          by_cases hi : i.val < k
          · have hnot : ¬ (k + i.val < k) := by omega
            simp only [hi, hnot, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
          · have hlt : i.val - k < k := by omega
            simp only [hi, hlt, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
        right_inv := fun z => by
          ext i
          by_cases hi : i.val < k
          · have hnot : ¬ (k + i.val < k) := by omega
            simp only [hi, hnot, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
          · have hlt : i.val - k < k := by omega
            simp only [hi, hlt, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega)) }
    refine ⟨swapL, 0, fun z => ?_⟩
    simpa [swapL, f] using hmf.2 z
  exact ⟨f, hmf.1, hdeg_f, (boolAlgDeg_eq_of_isAffineEquiv hdual_aff).trans hdeg_f⟩

private theorem pow_le_factorial_two_mul (m : ℕ) : m ^ m ≤ (2 * m).factorial := by
  have haux : ∀ t : ℕ, m ^ t ≤ (m + t).factorial := by
    intro t
    induction t with
    | zero => simp only [pow_zero, add_zero]; exact Nat.factorial_pos m
    | succ t ih =>
      rw [pow_succ, show m + (t + 1) = (m + t) + 1 by omega, Nat.factorial_succ,
        mul_comm (m + t + 1)]
      exact Nat.mul_le_mul ih (by omega)
  simpa [two_mul] using haux m

private theorem two_mul_sq_lt_mul_two_pow {k : ℕ} (hk : 4 ≤ k) :
    2 * k ^ 2 + k + 1 < (k + 1) * 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ]; ring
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
        zify [show 1 ≤ 2 * k by omega]
        ring
      rwa [hexp] at hsub
    refine lt_of_le_of_lt hle_rm2 ?_
    by_cases hk3 : k = 3
    · subst hk3; norm_num [Nat.factorial]
    · have hk4 : 4 ≤ k := by omega
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hfact : 2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial := by
        rw [h2k, pow_mul]
        exact pow_le_factorial_two_mul (2 ^ (k - 1))
      have hprod : 2 ^ ((k + 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial * 2 ^ (2 ^ k) := by
        have hexp : (k + 1) * 2 ^ (k - 1) = (k - 1) * 2 ^ (k - 1) + 2 ^ k := by
          rw [h2k]; zify [show 1 ≤ k by omega]; ring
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
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi]
    rw [← hcard_img]
    exact Finset.card_le_card himg

/-! ### Exact covering radius of `RM(1, n)` & Berlekamp–Welch (1972) `n = 5` theorem -/

/-- Distance (nonlinearity) `min_{α, c} #{x | f x ≠ x ⬝ᵥ α + c}` of `f` to `RM(1, n)`. -/
@[expose] def rm1Dist {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  univ.inf' univ_nonempty fun p : (Fin n → ZMod 2) × ZMod 2 =>
    (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card

/-- Covering radius `max_f rm1Dist f` of the first-order binary Reed–Muller code `RM(1, n)`. -/
@[expose] def rm1CoveringRadius (n : ℕ) : ℕ :=
  univ.sup (@rm1Dist n)

/-! #### Private Section 5: `RM(1, n)` covering radius and Berlekamp–Welch `n = 5` -/

private theorem rm1Dist_pair_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) (c : ZMod 2) :
    (2 : ℤ) * ((univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x α + c).card : ℤ) =
      (2 : ℤ) ^ n - zmod2Sign c * boolWalshSum f α := by
  have h1 : boolWalshSum (fun x => f x + dotProduct x α + c) 0 =
      zmod2Sign c * boolWalshSum f α := by
    rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [dotProduct_zero, add_zero]
    rw [← zmod2Sign_add, add_comm c]
  have h2 := boolWalshSum_zero_eq (fun x => f x + dotProduct x α + c)
  rw [h1] at h2
  have hwt : boolHammingWeight (fun x => f x + dotProduct x α + c) =
      (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x α + c).card := by
    unfold boolHammingWeight
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    constructor
    · intro hne heq
      apply hne
      rw [heq]
      calc dotProduct x α + c + dotProduct x α + c
          = (dotProduct x α + dotProduct x α) + (c + c) := by ring
        _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
    · intro hne h0
      apply hne
      apply zmod2_eq_of_add_eq_zero
      rwa [← add_assoc]
  rw [hwt] at h2
  linarith only [h2]

private theorem two_mul_rm1Dist_add_sup_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    2 * rm1Dist f + univ.sup (fun α : Fin n → ZMod 2 => (boolWalshSum f α).natAbs) = 2 ^ n := by
  have hbound : ∀ (α : Fin n → ZMod 2),
      2 * rm1Dist f + (boolWalshSum f α).natAbs ≤ 2 ^ n := by
    intro α
    have h0 := rm1Dist_pair_walsh f α 0
    have h1 := rm1Dist_pair_walsh f α 1
    simp only [zmod2Sign_zero, one_mul, zmod2Sign_one, neg_one_mul, sub_neg_eq_add] at h0 h1
    have hle0 : rm1Dist f ≤ (univ.filter fun x : Fin n → ZMod 2 =>
        f x ≠ dotProduct x α + 0).card :=
      Finset.inf'_le (f := fun p : (Fin n → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
        (mem_univ (α, 0))
    have hle1 : rm1Dist f ≤ (univ.filter fun x : Fin n → ZMod 2 =>
        f x ≠ dotProduct x α + 1).card :=
      Finset.inf'_le (f := fun p : (Fin n → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
        (mem_univ (α, 1))
    have habs : ((boolWalshSum f α).natAbs : ℤ) = |boolWalshSum f α| := Int.natCast_natAbs _
    have hle_int : (2 : ℤ) * (rm1Dist f : ℤ) + ((boolWalshSum f α).natAbs : ℤ) ≤ (2 : ℤ) ^ n := by
      rw [habs]
      rcases abs_cases (boolWalshSum f α) with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha]; have hle0' : (rm1Dist f : ℤ) ≤ _ := Nat.cast_le.mpr hle0
        linarith only [h0, hle0']
      · rw [ha]; have hle1' : (rm1Dist f : ℤ) ≤ _ := Nat.cast_le.mpr hle1
        linarith only [h1, hle1']
    exact_mod_cast hle_int
  have hsup_le : 2 * rm1Dist f + univ.sup (fun α : Fin n → ZMod 2 => (boolWalshSum f α).natAbs) ≤
      2 ^ n := by
    obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n → ZMod 2)) univ_nonempty
      (fun α => (boolWalshSum f α).natAbs)
    rw [hα]
    exact hbound α
  have hge : 2 ^ n ≤ 2 * rm1Dist f +
      univ.sup (fun α : Fin n → ZMod 2 => (boolWalshSum f α).natAbs) := by
    obtain ⟨⟨α, c⟩, _, hp⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun p : (Fin n → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
    have hrel := rm1Dist_pair_walsh f α c
    have hdist : rm1Dist f = (univ.filter fun x : Fin n → ZMod 2 =>
        f x ≠ dotProduct x α + c).card := hp
    rw [← hdist] at hrel
    have hsup_ge : (boolWalshSum f α).natAbs ≤
        univ.sup (fun β : Fin n → ZMod 2 => (boolWalshSum f β).natAbs) :=
      Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
    have hge_int : (2 : ℤ) ^ n ≤ (2 : ℤ) * (rm1Dist f : ℤ) + ((boolWalshSum f α).natAbs : ℤ) := by
      have habs : ((boolWalshSum f α).natAbs : ℤ) = |boolWalshSum f α| := Int.natCast_natAbs _
      rw [habs]
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zmod2Sign_zero, one_mul] at hrel
        have hle := le_abs_self (boolWalshSum f α); linarith only [hrel, hle]
      · rw [zmod2Sign_one, neg_one_mul] at hrel
        have hle := neg_le_abs (boolWalshSum f α); linarith only [hrel, hle]
    have hge_nat : 2 ^ n ≤ 2 * rm1Dist f + (boolWalshSum f α).natAbs := by exact_mod_cast hge_int
    omega
  exact le_antisymm hsup_le hge

private theorem exists_walsh_sq_ge {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ α : Fin n → ZMod 2, (2 : ℤ) ^ n ≤ boolWalshSum f α ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hsum : (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2) <
      ∑ _α : Fin n → ZMod 2, (2 : ℤ) ^ n :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun α _ => hlt α
  rw [sum_boolWalshSum_sq f, Finset.sum_const, Finset.card_univ, Fintype.card_pi] at hsum
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hsum
  rw [← pow_add, two_mul] at hsum
  exact lt_irrefl _ hsum

private theorem pow_le_natAbs_of_two_mul_pow_le_sq {z : ℤ} {m : ℕ}
    (h : (2 : ℤ) ^ (2 * m) ≤ z ^ 2) : 2 ^ m ≤ z.natAbs := by
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
  have h1 : ((2 ^ m : ℕ) : ℤ) ^ 2 ≤ (z.natAbs : ℤ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2, Int.natAbs_sq]
    exact h
  exact_mod_cast h1

private theorem natAbs_eq_two_pow_of_sq_eq {z : ℤ} {m : ℕ}
    (h : z ^ 2 = (2 : ℤ) ^ (2 * m)) : z.natAbs = 2 ^ m := by
  refine Nat.pow_left_injective (by decide : 2 ≠ 0) ?_
  have h1 : (z.natAbs : ℤ) ^ 2 = ((2 ^ m : ℕ) : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, h, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2]
  exact_mod_cast h1

/-- **Exact covering radius of `RM(1, 2k)` (`1 ≤ k`, Rothaus 1976):**
`rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1)`, attained by `f` iff `IsBent f`. -/
theorem rm1CoveringRadius_even_and_iff_isBent {k : ℕ} (hk : 1 ≤ k) :
    rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∧
    ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ↔ IsBent f := by
  have h2_2k := two_pow_eq_two_mul_pred (by omega : 1 ≤ 2 * k)
  have h2_k := two_pow_eq_two_mul_pred hk
  have hle_pow : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdist_le : ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
    intro f
    obtain ⟨α, hα⟩ := exists_walsh_sq_ge f
    have habs_ge : 2 ^ k ≤ (boolWalshSum f α).natAbs := pow_le_natAbs_of_two_mul_pow_le_sq hα
    have hsup_ge : 2 ^ k ≤ univ.sup (fun β : Fin (2 * k) → ZMod 2 => (boolWalshSum f β).natAbs) :=
      habs_ge.trans (Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α))
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    omega
  have hiff : ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ↔ IsBent f := by
    intro f
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    constructor
    · intro hdist
      have hsup_eq : univ.sup (fun α : Fin (2 * k) → ZMod 2 => (boolWalshSum f α).natAbs) =
          2 ^ k := by omega
      have hle_all : ∀ α : Fin (2 * k) → ZMod 2, boolWalshSum f α ^ 2 ≤ (2 : ℤ) ^ (2 * k) := by
        intro α
        have h1 : (boolWalshSum f α).natAbs ≤ 2 ^ k := by
          rw [← hsup_eq]
          exact Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
        have h2 : ((boolWalshSum f α).natAbs : ℤ) ^ 2 ≤ ((2 : ℤ) ^ k) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left h1 2
        rw [Int.natAbs_sq, ← pow_mul, mul_comm k 2] at h2
        exact h2
      intro α
      by_contra hne
      have hlt : boolWalshSum f α ^ 2 < (2 : ℤ) ^ (2 * k) := lt_of_le_of_ne (hle_all α) hne
      have hsum : (∑ β : Fin (2 * k) → ZMod 2, boolWalshSum f β ^ 2) <
          ∑ _β : Fin (2 * k) → ZMod 2, (2 : ℤ) ^ (2 * k) :=
        Finset.sum_lt_sum (fun β _ => hle_all β) ⟨α, mem_univ α, hlt⟩
      rw [sum_boolWalshSum_sq f, Finset.sum_const, Finset.card_univ, Fintype.card_pi] at hsum
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at hsum
      rw [← pow_add, two_mul] at hsum
      exact lt_irrefl _ hsum
    · intro hbent
      have hsup_eq : univ.sup (fun α : Fin (2 * k) → ZMod 2 => (boolWalshSum f α).natAbs) =
          2 ^ k := by
        refine le_antisymm ?_ ?_
        · rw [Finset.sup_le_iff]
          intro α _
          exact (natAbs_eq_two_pow_of_sq_eq (hbent α)).le
        · rw [← natAbs_eq_two_pow_of_sq_eq (hbent 0)]
          exact Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ 0)
      omega
  refine ⟨?_, hiff⟩
  unfold rm1CoveringRadius
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro f _
    exact hdist_le f
  · obtain ⟨f₀, hf₀⟩ := (exists_isBent_iff_even (2 * k)).mpr ⟨k, two_mul k⟩
    rw [← (hiff f₀).mpr hf₀]
    exact Finset.le_sup (f := @rm1Dist (2 * k)) (mem_univ f₀)

/-- **Odd-variable `RM(1, 2k + 1)` covering-radius pincer and exact quadratic covering radius**
(`1 ≤ k`). -/
theorem rm1CoveringRadius_odd_pincer {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) - 2 ^ k ≤ rm1CoveringRadius (2 * k + 1) ∧
    2 ^ (2 * k - 1) + 1 ≤ (2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1)) ^ 2 ∧
    (univ.filter fun f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2).sup rm1Dist = 2 ^ (2 * k) - 2 ^ k := by
  have h2_2k1 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ]; ring
  have h2_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hle_pow : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  let f₀ := dicksonNormalForm (2 * k + 1) k false 0
  have hf₀_deg : boolAlgDeg f₀ ≤ 2 := boolAlgDeg_dicksonNormalForm_le _ _ _ _
  have hf₀_rank : 2 * k + Module.finrank (ZMod 2) (polarRadical f₀ hf₀_deg) = 2 * k + 1 :=
    finrank_polarRadical_dicksonNormalForm (by omega)
  have hf₀_spec := quadratic_boolWalshSum_spectrum hf₀_deg hf₀_rank
  have hf₀_dist : rm1Dist f₀ = 2 ^ (2 * k) - 2 ^ k := by
    have hrel := two_mul_rm1Dist_add_sup_walsh f₀
    have habs_eq : ∀ α : Fin (2 * k + 1) → ZMod 2, boolWalshSum f₀ α ≠ 0 →
        (boolWalshSum f₀ α).natAbs = 2 ^ (k + 1) := fun α h0 =>
      natAbs_eq_two_pow_of_sq_eq (by rw [hf₀_spec.2.2.1 α h0]; congr 1; omega)
    have hsup_eq : univ.sup (fun α : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f₀ α).natAbs) =
        2 ^ (k + 1) := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup_le_iff]
        intro α _
        by_cases h0 : boolWalshSum f₀ α = 0
        · simp [h0]
        · exact (habs_eq α h0).le
      · have hne_card : 0 < (univ.filter fun α : Fin (2 * k + 1) → ZMod 2 =>
            boolWalshSum f₀ α ≠ 0).card := by
          rw [hf₀_spec.2.1]; exact Nat.pow_pos (by omega)
        obtain ⟨α, hα⟩ := Finset.card_pos.mp hne_card
        rw [← habs_eq α (mem_filter.mp hα).2]
        exact Finset.le_sup (f := fun β => (boolWalshSum f₀ β).natAbs) (mem_univ α)
    omega
  have hlower : 2 ^ (2 * k) - 2 ^ k ≤ rm1CoveringRadius (2 * k + 1) := by
    rw [← hf₀_dist]
    exact Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_univ f₀)
  have hquad_le : ∀ f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2,
      boolAlgDeg f ≤ 2 → rm1Dist f ≤ 2 ^ (2 * k) - 2 ^ k := by
    intro f hf
    obtain ⟨⟨h, ε, c⟩, hv, heq⟩ := exists_dicksonNormalForm (2 * k + 1) f hf
    dsimp only at hv heq
    have hinv := dickson_invariants_and_weight hf hv heq
    have hhk : h ≤ k := by omega
    have hspec := quadratic_boolWalshSum_spectrum hf hinv.1
    have hne_card : 0 < (univ.filter fun α : Fin (2 * k + 1) → ZMod 2 =>
        boolWalshSum f α ≠ 0).card := by
      rw [hspec.2.1]; exact Nat.pow_pos (by omega)
    obtain ⟨α, hα⟩ := Finset.card_pos.mp hne_card
    have hsq := hspec.2.2.1 α (mem_filter.mp hα).2
    have habs_ge : 2 ^ (k + 1) ≤ (boolWalshSum f α).natAbs :=
      pow_le_natAbs_of_two_mul_pow_le_sq
        (by rw [hsq]; exact pow_le_pow_right₀ (by omega) (by omega))
    have hsup_ge : 2 ^ (k + 1) ≤
        univ.sup (fun β : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f β).natAbs) :=
      habs_ge.trans (Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α))
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    omega
  have hquad_sup : (univ.filter fun f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2).sup rm1Dist = 2 ^ (2 * k) - 2 ^ k := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro f hf
      exact hquad_le f (mem_filter.mp hf).2
    · rw [← hf₀_dist]
      exact Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_filter.mpr ⟨mem_univ _, hf₀_deg⟩)
  have hupper : 2 ^ (2 * k - 1) + 1 ≤ (2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1)) ^ 2 := by
    obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
      (univ : Finset ((Fin (2 * k + 1) → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist (2 * k + 1))
    have hr : rm1CoveringRadius (2 * k + 1) = rm1Dist f := hf_eq
    rw [hr]
    obtain ⟨α, hα⟩ := exists_walsh_sq_ge f
    have hnat_ge : 2 ^ (2 * k + 1) ≤ (boolWalshSum f α).natAbs ^ 2 := by
      have h1 : (2 : ℤ) ^ (2 * k + 1) ≤ ((boolWalshSum f α).natAbs : ℤ) ^ 2 := by
        rwa [Int.natAbs_sq]
      exact_mod_cast h1
    have hne_sq : (boolWalshSum f α).natAbs ^ 2 ≠ 2 ^ (2 * k + 1) := by
      intro heq
      have heven := even_of_sq_eq_two_pow heq
      obtain ⟨t, ht⟩ := heven
      omega
    have hstrict : 2 ^ (2 * k + 1) < (boolWalshSum f α).natAbs ^ 2 :=
      lt_of_le_of_ne hnat_ge hne_sq.symm
    have heven_w : 2 ∣ (boolWalshSum f α).natAbs := by
      have hpair := rm1Dist_pair_walsh f α 0
      simp only [zmod2Sign_zero, one_mul] at hpair
      have h2dvd : (2 : ℤ) ∣ boolWalshSum f α := by
        have h2pow : (2 : ℤ) ^ (2 * k + 1) = 2 * (2 : ℤ) ^ (2 * k) := by rw [pow_succ]; ring
        refine ⟨(2 : ℤ) ^ (2 * k) -
          ((univ.filter fun x : Fin (2 * k + 1) → ZMod 2 => f x ≠ dotProduct x α + 0).card : ℤ),
          ?_⟩
        linarith only [hpair, h2pow]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2dvd)
    obtain ⟨m, hm⟩ := heven_w
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    have hsup_ge : 2 * m ≤
        univ.sup (fun β : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f β).natAbs) := by
      rw [← hm]
      exact Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
    have hm_le : m ≤ 2 ^ (2 * k) - rm1Dist f := by omega
    have hm_sq : 2 ^ (2 * k - 1) + 1 ≤ m ^ 2 := by
      rw [hm] at hstrict
      have h4 : 2 ^ (2 * k + 1) = 4 * 2 ^ (2 * k - 1) := by
        have : 2 * k + 1 = (2 * k - 1) + 2 := by omega
        rw [this, pow_add]; ring
      rw [h4] at hstrict
      have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    exact hm_sq.trans (Nat.pow_le_pow_left hm_le 2)
  exact ⟨hlower, hupper, hquad_sup⟩

private theorem even_card_of_fpf_involution {α : Type*}
    (s : Finset α) (g : α → α)
    (hmem : ∀ x ∈ s, g x ∈ s) (hinv : ∀ x ∈ s, g (g x) = x) (hfpf : ∀ x ∈ s, g x ≠ x) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hemp : s = ∅
    · subst hemp; rw [← hn]; simp
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      have hgx : g x ∈ s := hmem x hx
      have hne : g x ≠ x := hfpf x hx
      let s' := (s.erase x).erase (g x)
      have hcard : s.card = s'.card + 2 := by
        have h1 : g x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hgx⟩
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        have h3 := Finset.card_erase_add_one hx
        omega
      have hs'_mem : ∀ y ∈ s', g y ∈ s' := by
        intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        have hgy_s : g y ∈ s := hmem y hy2.2
        have hgy_ne_x : g y ≠ x := by
          intro hEq
          have := congrArg g hEq
          rw [hinv y hy2.2] at this
          exact hy1.1 this
        have hgy_ne_gx : g y ≠ g x := by
          intro hEq
          have := congrArg g hEq
          rw [hinv y hy2.2, hinv x hx] at this
          exact hy2.1 this
        exact Finset.mem_erase.mpr ⟨hgy_ne_gx, Finset.mem_erase.mpr ⟨hgy_ne_x, hgy_s⟩⟩
      have hsub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hev := ih s'.card (by omega) s' hs'_mem
        (fun y hy => hinv y (hsub hy)) (fun y hy => hfpf y (hsub hy)) rfl
      rw [← hn, hcard]
      exact hev.add ⟨1, rfl⟩

private theorem titsworth_fourth_moment {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4) =
      (2 : ℤ) ^ n * ∑ u : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, zmod2Sign (f x + f (x + u))) ^ 2 := by
  let Δ (u : Fin n → ZMod 2) : ℤ := ∑ x : Fin n → ZMod 2, zmod2Sign (f x + f (x + u))
  have hwiener : ∀ u : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α)) =
        (2 : ℤ) ^ n * Δ u := by
    intro u
    have h1 : ∀ α : Fin n → ZMod 2,
        boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α) =
          ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y + u)) := by
      intro α
      rw [sq, boolWalshSum_eq_sum_sign, Finset.sum_mul, Finset.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [← zmod2Sign_add, ← zmod2Sign_add, ← zmod2Sign_add, dotProduct_add, dotProduct_add,
        dotProduct_comm α x, dotProduct_comm α y, dotProduct_comm α u]
      congr 1; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : Fin n → ZMod 2,
        (∑ α : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y + u))) =
          (2 : ℤ) ^ n * zmod2Sign (f x + f (x + u)) := by
      intro x
      rw [Finset.sum_comm]
      have hinner : ∀ y : Fin n → ZMod 2,
          (∑ α : Fin n → ZMod 2, zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (x + y + u))) =
            if y = x + u then (2 : ℤ) ^ n * zmod2Sign (f x + f (x + u)) else 0 := by
        intro y
        rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
        by_cases hy : y = x + u
        · subst hy
          have h0 : x + (x + u) + u = 0 := by
            ext i; simp only [Pi.add_apply, Pi.zero_apply]
            calc x i + (x i + u i) + u i = (x i + x i) + (u i + u i) := by ring
              _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
          rw [ite_eq_left h0, ite_eq_left rfl, mul_comm]
        · have hne : x + y + u ≠ 0 := by
            intro h0
            apply hy
            ext i
            have hi := congrFun h0 i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            apply zmod2_eq_of_add_eq_zero
            calc y i + (x i + u i) = x i + y i + u i := by ring
              _ = 0 := hi
          rw [ite_eq_right hne, ite_eq_right hy, mul_zero]
      simp_rw [hinner]
      simp
    simp_rw [h2, ← Finset.mul_sum]
    rfl
  have hparseval : (∑ u : Fin n → ZMod 2, ((2 : ℤ) ^ n * Δ u) ^ 2) =
      (2 : ℤ) ^ n * ∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4 := by
    simp_rw [← hwiener]
    have hsq : ∀ u : Fin n → ZMod 2,
        (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α)) ^ 2 =
          ∑ α : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
            boolWalshSum f α ^ 2 * boolWalshSum f β ^ 2 * zmod2Sign (dotProduct u (α + β)) := by
      intro u
      rw [sq, Finset.sum_mul]
      refine sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun β _ => ?_
      rw [dotProduct_add, zmod2Sign_add]
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have houter : ∀ α : Fin n → ZMod 2,
        (∑ u : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
            boolWalshSum f α ^ 2 * boolWalshSum f β ^ 2 * zmod2Sign (dotProduct u (α + β))) =
          (2 : ℤ) ^ n * boolWalshSum f α ^ 4 := by
      intro α
      rw [Finset.sum_comm]
      have hinner : ∀ β : Fin n → ZMod 2,
          (∑ u : Fin n → ZMod 2,
              boolWalshSum f α ^ 2 * boolWalshSum f β ^ 2 * zmod2Sign (dotProduct u (α + β))) =
            if β = α then (2 : ℤ) ^ n * boolWalshSum f α ^ 4 else 0 := by
        intro β
        rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
        by_cases hβα : β = α
        · subst β
          have h0 : α + α = 0 := funext fun i => zmod2_add_self (α i)
          rw [ite_eq_left h0, ite_eq_left rfl]; ring
        · have hne : α + β ≠ 0 := by
            intro h0; apply hβα; ext i
            exact (zmod2_eq_of_add_eq_zero (congrFun h0 i)).symm
          rw [ite_eq_right hne, ite_eq_right hβα, mul_zero]
      simp_rw [hinner]
      simp
    simp_rw [houter, ← Finset.mul_sum]
  have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hmul : (2 : ℤ) ^ n * (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4) =
      (2 : ℤ) ^ n * ((2 : ℤ) ^ n * ∑ u : Fin n → ZMod 2, Δ u ^ 2) := by
    rw [← hparseval]
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  exact mul_left_cancel₀ (ne_of_gt h2n_pos) hmul

/-- **Exact odd covering radii for `n = 1, 3, 5` (including Berlekamp–Welch 1972 at `n = 5`).** -/
theorem rm1CoveringRadius_one_three_five :
    rm1CoveringRadius 1 = 0 ∧ rm1CoveringRadius 3 = 2 ∧ rm1CoveringRadius 5 = 12 := by
  have hr1 : rm1CoveringRadius 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold rm1CoveringRadius
    rw [Finset.sup_le_iff]
    intro f _
    let α : Fin 1 → ZMod 2 := fun _ => f (fun _ => 1) + f 0
    let c : ZMod 2 := f 0
    have hle : rm1Dist f ≤ (univ.filter fun x : Fin 1 → ZMod 2 =>
        f x ≠ dotProduct x α + c).card :=
      Finset.inf'_le (f := fun p : (Fin 1 → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
        (mem_univ (α, c))
    have hemp : (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x α + c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [not_not]
      rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx1
      · have hx : x = 0 := by ext i; fin_cases i; exact hx0
        subst hx; simp [c]
      · have hx : x = fun _ => 1 := by ext i; fin_cases i; exact hx1
        subst hx
        simp [dotProduct, α, c, zmod2_add_cancel_right]
    rw [hemp, Finset.card_empty] at hle
    exact hle
  have hodd_le : ∀ (k m : ℕ), 1 ≤ k → m < 2 ^ (2 * k) →
      (2 ^ (2 * k) - (m + 1)) ^ 2 < 2 ^ (2 * k - 1) + 1 →
      rm1CoveringRadius (2 * k + 1) ≤ m := by
    intro k m hk hm hsq_lt
    have hp := (rm1CoveringRadius_odd_pincer hk).2.1
    have hle_half : rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) := by
      unfold rm1CoveringRadius
      rw [Finset.sup_le_iff]
      intro f _
      have hrel := two_mul_rm1Dist_add_sup_walsh f
      have h2 := two_pow_eq_two_mul_pred (show 1 ≤ 2 * k + 1 by omega)
      omega
    by_contra hgt
    have hsub : 2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) - (m + 1) := by omega
    have hsq := Nat.pow_le_pow_left hsub 2
    omega
  have hr3 : rm1CoveringRadius 3 = 2 := by
    have hlo : 2 ≤ rm1CoveringRadius 3 := by
      simpa only [show 2 * 1 + 1 = 3 by omega, show 2 ^ (2 * 1) - 2 ^ 1 = 2 by decide] using
        (rm1CoveringRadius_odd_pincer (k := 1) (le_refl 1)).1
    have hhi : rm1CoveringRadius 3 ≤ 2 := by
      simpa only [show 2 * 1 + 1 = 3 by omega] using
        hodd_le 1 2 (le_refl 1) (by decide) (by decide)
    omega
  have hr5 : rm1CoveringRadius 5 = 12 := by
    have hlo : 12 ≤ rm1CoveringRadius 5 := by
      simpa only [show 2 * 2 + 1 = 5 by omega, show 2 ^ (2 * 2) - 2 ^ 2 = 12 by decide] using
        (rm1CoveringRadius_odd_pincer (k := 2) (by omega)).1
    have hle13 : rm1CoveringRadius 5 ≤ 13 := by
      simpa only [show 2 * 2 + 1 = 5 by omega] using
        hodd_le 2 13 (by omega) (by decide) (by decide)
    by_contra hne
    have hr13 : rm1CoveringRadius 5 = 13 := by omega
    obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
      (univ : Finset ((Fin 5 → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist 5)
    have hdist13 : rm1Dist f = 13 := hf_eq.symm.trans hr13
    have hw_le6 : ∀ α : Fin 5 → ZMod 2, (boolWalshSum f α).natAbs ≤ 6 := by
      intro α
      have hrel := two_mul_rm1Dist_add_sup_walsh f
      have hle := Finset.le_sup (f := fun β : Fin 5 → ZMod 2 => (boolWalshSum f β).natAbs)
        (mem_univ α)
      omega
    have hw_mod4 : ∀ α : Fin 5 → ZMod 2, (4 : ℤ) ∣ boolWalshSum f α - boolWalshSum f 0 := by
      intro α
      have hpt : ∀ x : Fin 5 → ZMod 2,
          zmod2Sign (f x + dotProduct x α) - zmod2Sign (f x) - zmod2Sign (dotProduct x α) + 1 =
            4 * if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0 := by
        intro x
        rcases zmod2_eq_zero_or_one (f x) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (dotProduct x α) with h2 | h2 <;>
          simp [h1, h2, zmod2Sign, zmod2_add_self]
      have hsum_pt := Finset.sum_congr rfl (fun x (_ : x ∈ univ) => hpt x)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
      have hcard32 : (∑ _x : Fin 5 → ZMod 2, (1 : ℤ)) = 32 := by
        simp [Fintype.card_pi, Fintype.card_fin]
      have hdot_sum : (∑ x : Fin 5 → ZMod 2, zmod2Sign (dotProduct x α)) =
          if α = 0 then (32 : ℤ) else 0 := by
        simpa using sum_zmod2Sign_dotProduct α
      have hf0 : (∑ x : Fin 5 → ZMod 2, zmod2Sign (f x)) = boolWalshSum f 0 := by
        rw [boolWalshSum_eq_sum_sign]
        exact sum_congr rfl fun x _ => by simp
      rw [← boolWalshSum_eq_sum_sign, hf0, hdot_sum, hcard32] at hsum_pt
      have h4_dot : (4 : ℤ) ∣ (if α = 0 then (32 : ℤ) else 0) - 32 := by
        by_cases hα : α = 0 <;> simp [hα]
      have hdiff : boolWalshSum f α - boolWalshSum f 0 =
          4 * (∑ x : Fin 5 → ZMod 2, if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0) +
          ((if α = 0 then (32 : ℤ) else 0) - 32) := by linarith only [hsum_pt]
      rw [hdiff]
      exact dvd_add (dvd_mul_right 4 _) h4_dot
    have hparseval : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) = 1024 := by
      simpa using sum_boolWalshSum_sq f
    by_cases hev : Even (boolHammingWeight f)
    · obtain ⟨m, hm⟩ := hev
      have h4w0 : (4 : ℤ) ∣ boolWalshSum f 0 := by
        rw [boolWalshSum_zero_eq, hm]
        refine ⟨8 - (m : ℤ), ?_⟩
        push_cast; ring
      have hsq_le16 : ∀ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2 ≤ 16 := by
        intro α
        have h4α : (4 : ℤ) ∣ boolWalshSum f α := by
          have := dvd_add (hw_mod4 α) h4w0
          simpa using this
        obtain ⟨q, hq⟩ := h4α
        have hle6z : |boolWalshSum f α| ≤ 6 := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hw_le6 α
        rw [hq] at hle6z ⊢
        have hq_le : |q| ≤ 1 := by
          have h4q : 4 * |q| ≤ 6 := by simpa [abs_mul] using hle6z
          omega
        have hq_sq : q ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith only [hq_le, abs_nonneg q]
        rw [mul_pow]
        linarith only [hq_sq]
      have hsum_le : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) ≤
          ∑ _α : Fin 5 → ZMod 2, (16 : ℤ) := Finset.sum_le_sum fun α _ => hsq_le16 α
      have h512 : (∑ _α : Fin 5 → ZMod 2, (16 : ℤ)) = 512 := by
        simp [Fintype.card_pi, Fintype.card_fin]
      linarith only [hparseval, hsum_le, h512]
    · have hodd : Odd (boolHammingWeight f) := Nat.not_even_iff_odd.mp hev
      obtain ⟨m, hm⟩ := hodd
      have hsq_val : ∀ α : Fin 5 → ZMod 2,
          boolWalshSum f α ^ 2 = 4 ∨ boolWalshSum f α ^ 2 = 36 := by
        intro α
        have hmod : (4 : ℤ) ∣ boolWalshSum f α - 2 := by
          have h0 : (4 : ℤ) ∣ boolWalshSum f 0 - 2 := by
            rw [boolWalshSum_zero_eq, hm]
            refine ⟨7 - (m : ℤ), ?_⟩
            push_cast; ring
          have := dvd_add (hw_mod4 α) h0
          simpa [sub_eq_add_neg, add_assoc] using this
        obtain ⟨q, hq⟩ := hmod
        have hval : boolWalshSum f α = 4 * q + 2 := by linarith only [hq]
        have hle6z : |boolWalshSum f α| ≤ 6 := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hw_le6 α
        rw [hval] at hle6z ⊢
        have hq_range : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by
          rcases abs_cases (4 * q + 2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rcases hq_range with rfl | rfl | rfl | rfl <;> norm_num
      let A := univ.filter fun α : Fin 5 → ZMod 2 => boolWalshSum f α ^ 2 = 36
      have hsum_two : ∀ (g : (Fin 5 → ZMod 2) → ℤ) (a b : ℤ),
          (∀ α ∈ A, g α = a) → (∀ α ∈ Aᶜ, g α = b) →
          (∑ α : Fin 5 → ZMod 2, g α) = a * (A.card : ℤ) + b * (32 - (A.card : ℤ)) := by
        intro g a b ha hb
        rw [← Finset.sum_add_sum_compl A g, Finset.sum_congr rfl ha, Finset.sum_congr rfl hb,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ a,
          mul_comm _ b, Finset.card_compl]
        have hcard32 : Fintype.card (Fin 5 → ZMod 2) = 32 := by simp [Fintype.card_pi]
        have hAle : A.card ≤ 32 := hcard32 ▸ Finset.card_le_univ A
        rw [hcard32, Nat.cast_sub hAle, Nat.cast_ofNat]
      have hsum2 : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) =
          36 * (A.card : ℤ) + 4 * (32 - (A.card : ℤ)) :=
        hsum_two _ 36 4 (fun α hα => (mem_filter.mp hα).2)
          (fun α hα => (hsq_val α).resolve_right (by simpa [A] using hα))
      have hA28 : (A.card : ℤ) = 28 := by linarith only [hparseval, hsum2]
      have hsum4 : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4) = 36352 := by
        have h4 := hsum_two (fun α => boolWalshSum f α ^ 4) 1296 16
          (fun α hα => by
            have h36 := (mem_filter.mp hα).2
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h36]; norm_num)
          (fun α hα => by
            have h4' := (hsq_val α).resolve_right (by simpa [A] using hα)
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h4']; norm_num)
        rw [h4, hA28]; norm_num
      have htits := titsworth_fourth_moment f
      let Δ (u : Fin 5 → ZMod 2) : ℤ := ∑ x : Fin 5 → ZMod 2, zmod2Sign (f x + f (x + u))
      have hΔ0 : Δ 0 ^ 2 = 1024 := by
        have h0 : Δ 0 = 32 := by
          dsimp only [Δ]
          have ht : ∀ x : Fin 5 → ZMod 2, zmod2Sign (f x + f (x + 0)) = 1 := fun x => by
            rw [add_zero, zmod2_add_self, zmod2Sign_zero]
          simp_rw [ht]
          simp [Fintype.card_pi, Fintype.card_fin]
        rw [h0]; norm_num
      have hΔ_nz : ∀ u : Fin 5 → ZMod 2, u ≠ 0 → 16 ≤ Δ u ^ 2 := by
        intro u hu
        have hpt : ∀ x : Fin 5 → ZMod 2,
            zmod2Sign (f x + f (x + u)) =
              1 - 2 * (if f x ≠ 0 then (1 : ℤ) else 0) -
                2 * (if f (x + u) ≠ 0 then (1 : ℤ) else 0) +
                4 * (if f x ≠ 0 ∧ f (x + u) ≠ 0 then (1 : ℤ) else 0) := by
          intro x
          rcases zmod2_eq_zero_or_one (f x) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (f (x + u)) with h2 | h2 <;>
            simp [h1, h2, zmod2Sign, zmod2_add_self]
        have hΔ_eq : Δ u = 32 - 4 * (boolHammingWeight f : ℤ) +
            4 * ((univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card : ℤ) := by
          dsimp only [Δ]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hcard32 : (∑ _x : Fin 5 → ZMod 2, (1 : ℤ)) = 32 := by
            simp [Fintype.card_pi, Fintype.card_fin]
          have hwt1 : (∑ x : Fin 5 → ZMod 2, if f x ≠ 0 then (1 : ℤ) else 0) =
              (boolHammingWeight f : ℤ) := by
            rw [boolHammingWeight, Finset.card_filter, Nat.cast_sum]
            exact sum_congr rfl fun x _ => by split_ifs <;> rfl
          have hwt2 : (∑ x : Fin 5 → ZMod 2, if f (x + u) ≠ 0 then (1 : ℤ) else 0) =
              (boolHammingWeight f : ℤ) :=
            (Equiv.sum_comp (Equiv.addRight u)
              (fun x => if f x ≠ 0 then (1 : ℤ) else 0)).trans hwt1
          have hboth : (∑ x : Fin 5 → ZMod 2, if f x ≠ 0 ∧ f (x + u) ≠ 0 then (1 : ℤ) else 0) =
              ((univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card : ℤ) := by
            simp [Finset.sum_boole]
          rw [hcard32, hwt1, hwt2, hboth]
          ring
        have hpair_even :
            Even (univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card := by
          refine even_card_of_fpf_involution _ (fun x => x + u) ?_ ?_ ?_
          · intro x hx
            rcases (mem_filter.mp hx).2 with ⟨h1, h2⟩
            rw [mem_filter]
            have hxx : x + u + u = x := funext fun i => zmod2_add_cancel_right (x i) (u i)
            exact ⟨mem_univ _, h2, by rw [hxx]; exact h1⟩
          · intro x _; exact funext fun i => zmod2_add_cancel_right (x i) (u i)
          · intro x _ hEq
            apply hu
            ext i
            have hi := congrFun hEq i
            have := congrArg (x i + ·) hi
            simpa [zmod2_add_cancel_left, zmod2_add_self] using this
        obtain ⟨r, hr⟩ := hpair_even
        rw [hm, hr] at hΔ_eq
        have hfactor : Δ u = 4 * (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) := by
          rw [hΔ_eq]; push_cast; ring
        have hs_ne : 8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ) ≠ 0 := by omega
        have hs_sq : 1 ≤ (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) ^ 2 := by
          have hpos : 0 < (8 - (2 * (m : ℤ) + 1) + 2 * (r : ℤ)) ^ 2 := sq_pos_of_ne_zero hs_ne
          omega
        rw [hfactor, mul_pow]
        linarith only [hs_sq]
      have hsum_Δ : (1520 : ℤ) ≤ ∑ u : Fin 5 → ZMod 2, Δ u ^ 2 := by
        have hsplit : (∑ u : Fin 5 → ZMod 2, Δ u ^ 2) =
            Δ 0 ^ 2 + ∑ u ∈ univ.erase (0 : Fin 5 → ZMod 2), Δ u ^ 2 :=
          (Finset.add_sum_erase univ (fun u => Δ u ^ 2) (mem_univ 0)).symm
        rw [hsplit, hΔ0]
        have hrest : (496 : ℤ) ≤ ∑ u ∈ univ.erase (0 : Fin 5 → ZMod 2), Δ u ^ 2 := by
          calc (496 : ℤ) = ∑ _u ∈ univ.erase (0 : Fin 5 → ZMod 2), (16 : ℤ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ,
                  Fintype.card_pi]
                simp [Fintype.card_fin]
            _ ≤ ∑ u ∈ univ.erase (0 : Fin 5 → ZMod 2), Δ u ^ 2 :=
                Finset.sum_le_sum fun u hu => hΔ_nz u (Finset.mem_erase.mp hu).1
        linarith only [hrest]
      have hge48640 : (48640 : ℤ) ≤ ∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4 := by
        rw [htits]
        change (48640 : ℤ) ≤ (2 : ℤ) ^ 5 * ∑ u : Fin 5 → ZMod 2, Δ u ^ 2
        linarith only [hsum_Δ]
      linarith only [hsum4, hge48640]
  exact ⟨hr1, hr3, hr5⟩

end Cslib.BooleanAnalysis.DicksonBent
