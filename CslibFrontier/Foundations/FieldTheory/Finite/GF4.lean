/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The explicit four-element finite field `GF4`

This module defines the explicit computable four-element finite field
`Cslib.GF4 = 𝔽₂[ω] / (ω² + ω + 1) = {0, 1, ω, ω²}` without group-theory or proof-complexity
dependencies.

It provides:
- `DecidableEq`, `Repr`, `Fintype`, `Field`, `CharP GF4 2`, `Algebra (ZMod 2) GF4`,
  `equivFin4 : GF4 ≃ Fin 4`, and `card_eq_four : Fintype.card GF4 = 4`.
- Characteristic-2 and cyclic-group identities (`add_self`, `neg_eq_self`, `omega_sq`,
  `omega_sq_add_omega_add_one`, `omega_cube`, `omega_add_omegaSq`, `pow_four`,
  `mul_self_add_self_mem_primeSubfield`).
- The Frobenius ring automorphism `frob : GF4 ≃+* GF4` (`x ↦ x²`), `trace` (`x + frob x`),
  and `norm` (`x * frob x`).
- `𝔽₂`-basis coordinates `re`, `im`, `ofCoords` in the standard basis `(1, ω)` packaged as
  `linearEquivZMod2 : GF4 ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)`.
- The prime-subfield embedding `ofZMod2 : ZMod 2 →+* GF4`, character power
  `omegaPow : ZMod 3 → GF4`, universal characteristic-2 embedding `liftHom`, universal
  isomorphism `ringEquivOfCardEq` to any 4-element field (including `Cslib.BinaryField 2` and
  `GaloisField 2 2`), and existence of a primitive cube root of unity in every finite field
  with `3 ∣ |F| - 1` or cardinality `2 ^ (2 * r)` (`exists_omega_of_three_dvd_card_sub_one`,
  `exists_omega_of_card_eq_two_pow_even`).

## Main definitions

* `Cslib.GF4`: the explicit 4-element finite field `{0, 1, ω, ω²}`.
* `Cslib.GF4.equivFin4`: canonical equivalence `GF4 ≃ Fin 4`.
* `Cslib.GF4.ofZMod2`: canonical ring embedding `ZMod 2 →+* GF4`.
* `Cslib.GF4.frob`: the Frobenius ring automorphism `x ↦ x²` on `GF4`.
* `Cslib.GF4.re`, `Cslib.GF4.im`, `Cslib.GF4.ofCoords`, `Cslib.GF4.linearEquivZMod2`:
  `𝔽₂`-basis coordinates in `(1, ω)` and the `ZMod 2`-linear equivalence
  `GF4 ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)`.
* `Cslib.GF4.trace`, `Cslib.GF4.norm`: the field trace `x + frob x` and norm `x * frob x`.
* `Cslib.GF4.omegaPow`: character power `a ↦ ω ^ a : ZMod 3 → GF4`.
* `Cslib.GF4.liftHom`: universal ring homomorphism `GF4 →+* K` into any characteristic-2
  commutative ring with a root of `ω² + ω + 1 = 0`.
* `Cslib.GF4.ringEquivOfCardEq`: universal ring isomorphism `GF4 ≃+* F` to any 4-element field.

## Main results

* `Cslib.GF4.card_eq_four`: `Fintype.card GF4 = 4`.
* `Cslib.GF4.omega_sq_add_omega_add_one`, `Cslib.GF4.omega_cube`, `Cslib.GF4.pow_four`:
  defining equation and Frobenius/cyclic identities.
* `Cslib.GF4.frob_involutive`, `Cslib.GF4.frob_eq_self_iff`, `Cslib.GF4.trace_eq_ofZMod2_im`,
  `Cslib.GF4.norm_eq_one_iff`, `Cslib.GF4.mul_self_add_self_mem_primeSubfield`:
  Frobenius, trace, norm, and prime-subfield characterizations.
* `Cslib.GF4.sum_omegaPow_mul`: character orthogonality over `ZMod 3`.
* `Cslib.GF4.ringEquivOfCardEq_omega_sq_add_omega_add_one`: image of `ω` under `ringEquivOfCardEq`.
* `Cslib.GF4.exists_omega_of_three_dvd_card_sub_one`,
  `Cslib.GF4.exists_omega_of_card_eq_two_pow_even`: every finite field with `3 ∣ |F| - 1`
  (in particular `|F| = 2 ^ (2 * r)`, `r ≥ 1`) contains a root of `ω ^ 2 + ω + 1 = 0`.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*, Chapters 1 and 2][LidlNiederreiter1997]
-/

public section

namespace Cslib

/-- The explicit 4-element finite field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)`. -/
inductive GF4 : Type
  | zero
  | one
  | omega
  | omegaSq
  deriving DecidableEq, Repr

namespace GF4

/-- Canonical equivalence `GF4 ≃ Fin 4`. -/
@[expose] def equivFin4 : GF4 ≃ Fin 4 where
  toFun
    | zero => 0
    | one => 1
    | omega => 2
    | omegaSq => 3
  invFun
    | ⟨0, _⟩ => zero
    | ⟨1, _⟩ => one
    | ⟨2, _⟩ => omega
    | ⟨3, _⟩ => omegaSq
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype GF4 := Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- `GF4` has cardinality `4`. -/
theorem card_eq_four : Fintype.card GF4 = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Addition in `GF4` (componentwise XOR). -/
@[expose] def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, omega => omegaSq
  | one, omegaSq => omega
  | omega, one => omegaSq
  | omega, omega => zero
  | omega, omegaSq => one
  | omegaSq, one => omega
  | omegaSq, omega => one
  | omegaSq, omegaSq => zero

/-- Multiplication in `GF4` (`ω² = ω + 1`, `ω³ = 1`). -/
@[expose] def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omegaSq
  | omega, omegaSq => one
  | omegaSq, omega => one
  | omegaSq, omegaSq => omega

/-- Multiplicative inverse in `GF4` (`0⁻¹ = 0`, `1⁻¹ = 1`, `ω⁻¹ = ω²`, `(ω²)⁻¹ = ω`). -/
@[expose] def inv : GF4 → GF4
  | zero => zero
  | one => one
  | omega => omegaSq
  | omegaSq => omega

instance : Zero GF4 := ⟨zero⟩
instance : One GF4 := ⟨one⟩
instance : Add GF4 := ⟨add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Inv GF4 := ⟨inv⟩

instance : Field GF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

instance : CharP GF4 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : ∀ k : ℕ, (k : GF4) = if k % 2 = 0 then 0 else 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [hk, h1]
      · have h0 : (k + 1) % 2 = 0 := by omega
        simp only [hk, h0, ↓reduceIte]
        decide
  rw [hcast n]
  split_ifs with h
  · exact iff_of_true rfl (Nat.dvd_of_mod_eq_zero h)
  · exact iff_of_false (by decide) fun hd => h (Nat.mod_eq_zero_of_dvd hd)

/-- `GF4` has characteristic 2 (`x + x = 0`). -/
@[simp] theorem add_self (x : GF4) : x + x = 0 := by
  cases x <;> rfl

/-- Negation is the identity in `GF4`. -/
@[simp] theorem neg_eq_self (x : GF4) : -x = x := rfl

/-- `ω² = omegaSq` in `GF4`. -/
@[simp] theorem omega_sq : omega ^ 2 = omegaSq := by decide

/-- Defining polynomial relation `ω² + ω + 1 = 0` in `GF4`. -/
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by decide

/-- `ω³ = 1` in `GF4`. -/
@[simp] theorem omega_cube : omega ^ 3 = 1 := by decide

/-- `ω + ω² = 1` in `GF4`. -/
@[simp] theorem omega_add_omegaSq : omega + omegaSq = 1 := by decide

/-- Every element of `GF4` satisfies `x ^ 4 = x`. -/
theorem pow_four (x : GF4) : x ^ 4 = x := by
  cases x <;> decide

/-- Canonical ring embedding `ZMod 2 →+* GF4`. -/
@[expose] def ofZMod2 : ZMod 2 →+* GF4 where
  toFun b := if b = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by decide
  map_zero' := by decide
  map_add' := by decide

/-- `ofZMod2 0 = 0`. -/
@[simp] theorem ofZMod2_zero : ofZMod2 0 = 0 := by decide

/-- `ofZMod2 1 = 1`. -/
@[simp] theorem ofZMod2_one : ofZMod2 1 = 1 := by decide

/-- `ofZMod2` is injective. -/
theorem ofZMod2_injective : Function.Injective ofZMod2 := by
  decide

instance : Algebra (ZMod 2) GF4 := ofZMod2.toAlgebra

/-- The Frobenius ring automorphism `x ↦ x * x` of `GF4`, fixing `0, 1` and swapping
`omega ↔ omegaSq`. -/
@[expose] def frob : GF4 ≃+* GF4 where
  toFun x := x * x
  invFun x := x * x
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

/-- `frob x = x ^ 2`. -/
theorem frob_apply (x : GF4) : frob x = x ^ 2 := by
  cases x <;> decide

/-- `frob` is an involution on `GF4`. -/
theorem frob_involutive : Function.Involutive frob := fun x => by
  cases x <;> rfl

/-- Applying `frob` twice is the identity. -/
@[simp] theorem frob_frob (x : GF4) : frob (frob x) = x :=
  frob_involutive x

/-- The fixed points of `frob` are precisely the prime subfield `{0, 1}`. -/
theorem frob_eq_self_iff (x : GF4) : frob x = x ↔ x = 0 ∨ x = 1 := by
  cases x <;> decide

/-- Constant (`1`) coordinate of an element of `GF4` in the `𝔽₂`-basis `(1, ω)`. -/
@[expose] def re : GF4 → ZMod 2
  | zero => 0
  | one => 1
  | omega => 0
  | omegaSq => 1

/-- Linear (`ω`) coordinate of an element of `GF4` in the `𝔽₂`-basis `(1, ω)`. -/
@[expose] def im : GF4 → ZMod 2
  | zero => 0
  | one => 0
  | omega => 1
  | omegaSq => 1

/-- Reconstruct an element of `GF4` from its `(1, ω)` coordinates in `ZMod 2 × ZMod 2`. -/
@[expose] def ofCoords (p : ZMod 2 × ZMod 2) : GF4 :=
  if p.1 = 0 then (if p.2 = 0 then zero else omega)
  else (if p.2 = 0 then one else omegaSq)

/-- `re` recovers the first coordinate of `ofCoords`. -/
@[simp] theorem re_ofCoords (p : ZMod 2 × ZMod 2) : re (ofCoords p) = p.1 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- `im` recovers the second coordinate of `ofCoords`. -/
@[simp] theorem im_ofCoords (p : ZMod 2 × ZMod 2) : im (ofCoords p) = p.2 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- `ofCoords (re x, im x) = x`. -/
@[simp] theorem ofCoords_re_im (x : GF4) : ofCoords (re x, im x) = x := by
  cases x <;> decide

/-- Basis expansion `x = ofZMod2 (re x) + omega * ofZMod2 (im x)`. -/
theorem eq_re_add_omega_im (x : GF4) : x = ofZMod2 (re x) + omega * ofZMod2 (im x) := by
  cases x <;> decide

/-- `re` is additive. -/
theorem re_add (x y : GF4) : re (x + y) = re x + re y := by
  cases x <;> cases y <;> decide

/-- `im` is additive. -/
theorem im_add (x y : GF4) : im (x + y) = im x + im y := by
  cases x <;> cases y <;> decide

/-- `re` coordinate of a product in `GF4`. -/
theorem re_mul (x y : GF4) : re (x * y) = re x * re y + im x * im y := by
  cases x <;> cases y <;> decide

/-- `im` coordinate of a product in `GF4`. -/
theorem im_mul (x y : GF4) : im (x * y) = re x * im y + im x * re y + im x * im y := by
  cases x <;> cases y <;> decide

/-- `re (ofZMod2 a) = a`. -/
@[simp] theorem re_ofZMod2 (a : ZMod 2) : re (ofZMod2 a) = a := by
  revert a
  decide

/-- `im (ofZMod2 a) = 0`. -/
@[simp] theorem im_ofZMod2 (a : ZMod 2) : im (ofZMod2 a) = 0 := by
  revert a
  decide

/-- `ZMod 2`-linear equivalence `GF4 ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)` in the basis `(1, ω)`. -/
def linearEquivZMod2 : GF4 ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun x := (re x, im x)
  invFun := ofCoords
  left_inv := ofCoords_re_im
  right_inv p := Prod.ext (re_ofCoords p) (im_ofCoords p)
  map_add' x y := Prod.ext (re_add x y) (im_add x y)
  map_smul' c x := by
    fin_cases c <;> cases x <;> decide

/-- `linearEquivZMod2` sends `x` to `(re x, im x)`. -/
@[simp] theorem linearEquivZMod2_apply (x : GF4) : linearEquivZMod2 x = (re x, im x) := by
  rfl

/-- The inverse of `linearEquivZMod2` is `ofCoords`. -/
@[simp] theorem linearEquivZMod2_symm_apply (p : ZMod 2 × ZMod 2) :
    linearEquivZMod2.symm p = ofCoords p := by
  rfl

/-- Field trace `Tr_{𝔽₄/𝔽₂}(x) = x + frob x`. -/
@[expose] def trace (x : GF4) : GF4 := x + frob x

/-- Field norm `N_{𝔽₄/𝔽₂}(x) = x * frob x`. -/
@[expose] def norm (x : GF4) : GF4 := x * frob x

/-- The field trace `x + frob x` equals `ofZMod2 (im x)`. -/
theorem trace_eq_ofZMod2_im (x : GF4) : trace x = ofZMod2 (im x) := by
  cases x <;> decide

/-- The field trace is additive. -/
theorem trace_add (x y : GF4) : trace (x + y) = trace x + trace y := by
  cases x <;> cases y <;> rfl

/-- The field norm is multiplicative. -/
theorem norm_mul (x y : GF4) : norm (x * y) = norm x * norm y := by
  cases x <;> cases y <;> rfl

/-- The field norm equals `1` if and only if `x ≠ 0`. -/
theorem norm_eq_one_iff (x : GF4) : norm x = 1 ↔ x ≠ 0 := by
  cases x <;> decide

/-- Every element of `GF4` satisfies `x * x + x ∈ 𝔽₂` (the image of `ofZMod2`). -/
theorem mul_self_add_self_mem_primeSubfield (x : GF4) :
    x * x + x ∈ Set.range ofZMod2 := by
  refine ⟨im x, ?_⟩
  rw [← trace_eq_ofZMod2_im, trace, add_comm]
  rfl

/-- Character power `a ↦ ω ^ a : ZMod 3 → GF4`. -/
@[expose] def omegaPow (a : ZMod 3) : GF4 :=
  match a.val with
  | 0 => 1
  | 1 => omega
  | _ => omegaSq

/-- `omegaPow 0 = 1`. -/
@[simp] theorem omegaPow_zero : omegaPow 0 = 1 := rfl

/-- `omegaPow 1 = omega`. -/
@[simp] theorem omegaPow_one : omegaPow 1 = omega := rfl

/-- `omegaPow 2 = omegaSq`. -/
@[simp] theorem omegaPow_two : omegaPow 2 = omegaSq := rfl

/-- `omegaPow` converts addition in `ZMod 3` to multiplication in `GF4`. -/
@[simp] theorem omegaPow_add (a b : ZMod 3) : omegaPow (a + b) = omegaPow a * omegaPow b := by
  revert a b
  decide

/-- `omegaPow (-a) = (omegaPow a)⁻¹`. -/
@[simp] theorem omegaPow_neg (a : ZMod 3) : omegaPow (-a) = (omegaPow a)⁻¹ := by
  revert a
  decide

/-- Every value of `omegaPow` is nonzero. -/
theorem omegaPow_ne_zero (a : ZMod 3) : omegaPow a ≠ 0 := by
  revert a
  decide

/-- Character orthogonality for `omegaPow` over `ZMod 3`. -/
theorem sum_omegaPow_mul (a : ZMod 3) :
    ∑ r : ZMod 3, omegaPow (r * a) = if a = 0 then 1 else 0 := by
  revert a
  decide

/-- Universal ring homomorphism `GF4 →+* K` into any characteristic-2 commutative ring `K`
with a root `ω` of `ω ^ 2 + ω + 1 = 0`. -/
@[expose] def liftHom {K : Type*} [CommRing K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    GF4 →+* K where
  toFun a := (if a.re = 1 then 1 else 0) + (if a.im = 1 then ω else 0)
  map_one' := by
    change (if (1 : ZMod 2) = 1 then (1 : K) else 0) + (if (0 : ZMod 2) = 1 then ω else 0) = 1
    simp
  map_zero' := by
    change (if (0 : ZMod 2) = 1 then (1 : K) else 0) + (if (0 : ZMod 2) = 1 then ω else 0) = 0
    simp
  map_add' a b := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hval : ∀ x : GF4,
        (if x.re = 1 then (1 : K) else 0) + (if x.im = 1 then ω else 0) =
          match x with | zero => 0 | one => 1 | omega => ω | omegaSq => 1 + ω := fun x => by
      cases x <;> simp [re, im]
    change _ = _ + _
    cases a <;> cases b <;>
      simp only [show ∀ x y : GF4, x + y = add x y from fun _ _ => rfl, add, hval] <;>
      ring_nf <;> simp [h2]
  map_mul' a b := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have h3 : (3 : K) = 1 := by linear_combination h2
    have hω2 : ω ^ 2 = 1 + ω := by linear_combination hω - (1 + ω) * h2
    have hval : ∀ x : GF4,
        (if x.re = 1 then (1 : K) else 0) + (if x.im = 1 then ω else 0) =
          match x with | zero => 0 | one => 1 | omega => ω | omegaSq => 1 + ω := fun x => by
      cases x <;> simp [re, im]
    change _ = _ * _
    cases a <;> cases b <;>
      simp only [show ∀ x y : GF4, x * y = mul x y from fun _ _ => rfl, mul, hval] <;>
      ring_nf <;> simp only [hω2] <;> ring_nf <;> simp [h2, h3]

/-- `liftHom ω hω` sends `GF4.omega` to `ω`. -/
@[simp] theorem liftHom_omega {K : Type*} [CommRing K] [CharP K 2] (ω : K)
    (hω : ω ^ 2 + ω + 1 = 0) : liftHom ω hω omega = ω := by
  simp [liftHom, re, im]

/-- Universal ring isomorphism `GF4 ≃+* F` to any finite field `F` of cardinality `4`
(including `Cslib.BinaryField 2` and `GaloisField 2 2`). -/
noncomputable def ringEquivOfCardEq {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 4) : GF4 ≃+* F :=
  FiniteField.ringEquivOfCardEq (card_eq_four.trans hF.symm)

/-- `ringEquivOfCardEq` maps `GF4.omega` to a root of `x ^ 2 + x + 1 = 0`. -/
theorem ringEquivOfCardEq_omega_sq_add_omega_add_one {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 4) :
    (ringEquivOfCardEq hF omega) ^ 2 + ringEquivOfCardEq hF omega + 1 = 0 := by
  have h := congrArg (ringEquivOfCardEq hF) omega_sq_add_omega_add_one
  rw [map_add, map_add, map_pow, map_one, map_zero] at h
  exact h

/-- Every finite field `F` whose multiplicative group order `|F| - 1` is divisible by `3`
contains a root of `ω ^ 2 + ω + 1 = 0`. -/
theorem exists_omega_of_three_dvd_card_sub_one {F : Type*} [Field F] [Fintype F]
    (hdvd : 3 ∣ Fintype.card F - 1) : ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card Fˣ := by
    rwa [Fintype.card_units]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have hu_ne : (u : F) ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    omega
  have hu3 : (u : F) ^ 3 = 1 := by
    have h1 : u ^ 3 = 1 := by
      rw [← hu]
      exact pow_orderOf_eq_one u
    exact Units.val_pow_eq_pow_val u 3 ▸ congrArg Units.val h1
  refine ⟨u, ?_⟩
  have hfac : ((u : F) - 1) * ((u : F) ^ 2 + u + 1) = 0 := by
    linear_combination hu3
  exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hu_ne)

/-- Every finite field `F` of cardinality `2 ^ (2 * r)` contains a root of
`ω ^ 2 + ω + 1 = 0`. -/
theorem exists_omega_of_card_eq_two_pow_even {F : Type*} [Field F] [Fintype F]
    (r : ℕ) (hF : Fintype.card F = 2 ^ (2 * r)) :
    ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
  apply exists_omega_of_three_dvd_card_sub_one
  rw [hF]
  have hmod : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := fun k => by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hge : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
  have hm := hmod r
  omega

end GF4

end Cslib
