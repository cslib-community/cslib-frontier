/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.Perm.FiveCycle
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The explicit field `GF4` and the isomorphism `SL₂(𝔽₄) ≃* A₅`

This module constructs the 4-element field `GF4 = 𝔽₂[ω] / (ω² + ω + 1)` with decidable equality
and finite enumeration, constructs the exact group isomorphism
`SL₂(𝔽₄) ≃* A₅` (`sl2GF4EquivAlternatingGroup`) via the projective linear action on the 5 lines
of `ℙ¹(𝔽₄)`, and transports it to any 4-element finite field via Mathlib's
`FiniteField.ringEquivOfCardEq` (`exists_sl2EquivAlternatingGroup`).

It also establishes algebraic gadgets in `SL₂(𝔽₄)` for width-2 Barrington-style constructions:

1. **Explicit order-5 extraction element (`sigmaSL2`):** `![![0, 1], ![1, ω]] ∈ SL₂(𝔽₄)` maps to
   a `5`-cycle in `A₅`, with `trace = ω` (versus `0` for `I₂`) and `(0, 1)`-entry `1` (versus `0`
   for `I₂`).
2. **Symplectic transvection normal form (`sympTransvectionSL`,
   `exists_eq_mul_two_sympTransvections`):** Every element of `SL₂(𝔽₄)` is a product of two
   symplectic transvections `I + c • u uᵀ J` (each a rank-`≤ 1` nilpotent perturbation of `I₂`).
3. **Sylow-2 `V₄`–`V₄` length-6 involution AND gadget (`exists_involutionT0_and_gadget`):** Six
   involutions `u₁, u₂, u₃, v₁, v₂, v₃ ∈ SL₂(𝔽₄)` satisfying `u₁ u₂ u₃ = 1`, `v₁ v₂ v₃ = 1`, and
   `u₁ v₁ u₂ v₂ u₃ v₃ = T₀` (an involution of order 2), enabling zero-overhead XOR with factor-6
   AND for iterated matrix multiplication over `𝔽₂`.

## Main definitions

* `Cslib.GF4`: the explicit 4-element finite field `{0, 1, ω, ω²}`.
* `Cslib.GF4.SL2`: abbreviation for `Matrix.SpecialLinearGroup (Fin 2) GF4`.
* `Cslib.GF4.p1Rep`: representatives of the 5 projective lines of `ℙ¹(𝔽₄)`.
* `Cslib.GF4.sl2GF4EquivAlternatingGroup`: the explicit group isomorphism
  `SL₂(𝔽₄) ≃* alternatingGroup (Fin 5)`.
* `Cslib.GF4.sigmaSL2`: explicit order-5 element `![![0, 1], ![1, ω]]` of `SL₂(𝔽₄)`.
* `Cslib.GF4.sympTransvection`, `Cslib.GF4.sympTransvectionSL`: symplectic transvections
  `I + c • u uᵀ J`.
* `Cslib.GF4.involutionT0`: canonical order-2 transvection `![![1, 1], ![0, 1]]` of `SL₂(𝔽₄)`.

## Main results

* `Cslib.GF4.exists_sl2EquivAlternatingGroup`: for any 4-element field `F`,
  `SL₂(F) ≃* alternatingGroup (Fin 5)`.
* `Cslib.GF4.isFiveCycle_sigmaSL2`: `sigmaSL2` corresponds to a `5`-cycle in `A₅`.
* `Cslib.GF4.exists_eq_mul_two_sympTransvections`: every element of `SL₂(𝔽₄)` is a product of two
  symplectic transvections.
* `Cslib.GF4.exists_involutionT0_and_gadget`: length-6 `V₄`–`V₄` conjugate-involution AND gadget
  for `involutionT0`.
-/

public section

namespace Cslib

open Equiv Equiv.Perm Matrix Finset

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

/-- `GF4` has characteristic 2 (`x + x = 0`). -/
theorem add_self (x : GF4) : x + x = 0 := by
  cases x <;> rfl

/-- Embedding `ZMod 2 →+* GF4`. -/
@[expose] def ofZMod2 : ZMod 2 →+* GF4 where
  toFun b := if b = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by decide
  map_zero' := by decide
  map_add' := by decide

/-- Abbreviation for `SL₂(GF4)`. -/
abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) GF4

theorem card_SL2 : Fintype.card SL2 = 60 := by
  let e : SL2 ≃ { t : GF4 × GF4 × GF4 × GF4 //
      match t with | (a, b, c, d) => a * d - b * c = 1 } :=
    { toFun := fun M => ⟨(M.val 0 0, M.val 0 1, M.val 1 0, M.val 1 1), by
        simpa only [Matrix.det_fin_two] using M.property⟩
      invFun := fun ⟨(a, b, c, d), h⟩ => ⟨!![a, b; c, d], by
        simpa [Matrix.det_fin_two] using h⟩
      left_inv := fun M => Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      right_inv := fun ⟨(a, b, c, d), _⟩ => Subtype.ext rfl }
  rw [Fintype.card_congr e]
  decide

/-- Canonical representatives of the 5 lines of `ℙ¹(𝔽₄)`:
`[1:0], [0:1], [1:1], [ω:1], [ω²:1]`. -/
@[expose] def p1Rep : Fin 5 → Fin 2 → GF4
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, 1]
  | ⟨3, _⟩ => ![omega, 1]
  | ⟨4, _⟩ => ![omegaSq, 1]

/-- Project a nonzero vector in `GF4²` to its projective line in `Fin 5`. -/
private def projLine (v : Fin 2 → GF4) : Fin 5 :=
  if v 1 = 0 then 0
  else
    match v 0 * (v 1)⁻¹ with
    | zero => 1
    | one => 2
    | omega => 3
    | omegaSq => 4

private theorem projLine_p1Rep (i : Fin 5) : projLine (p1Rep i) = i := by
  fin_cases i <;> decide

private theorem projLine_smul {c : GF4} (hc : c ≠ 0) (v : Fin 2 → GF4) :
    projLine (c • v) = projLine v := by
  unfold projLine
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hv1 : v 1 = 0
  · simp [hv1]
  · have hcv : c * v 1 ≠ 0 := mul_ne_zero hc hv1
    rw [ite_eq_right hcv, ite_eq_right hv1]
    have hdiv : c * v 0 * (c * v 1)⁻¹ = v 0 * (v 1)⁻¹ := by
      rw [mul_inv, mul_comm c⁻¹, ← mul_assoc, mul_comm (c * v 0), ← mul_assoc]
      have : (v 1)⁻¹ * c * v 0 * c⁻¹ = v 0 * (v 1)⁻¹ * (c * c⁻¹) := by ring
      rw [this, mul_inv_cancel₀ hc, mul_one]
    rw [hdiv]

private theorem exists_smul_p1Rep (v : Fin 2 → GF4) (hv : v ≠ 0) :
    ∃ c : GF4, c ≠ 0 ∧ v = c • p1Rep (projLine v) := by
  unfold projLine
  by_cases hv1 : v 1 = 0
  · rw [ite_eq_left hv1]
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨v 0, hv0, funext fun i => ?_⟩
    fin_cases i <;> simp [p1Rep, hv1]
  · rw [ite_eq_right hv1]
    refine ⟨v 1, hv1, ?_⟩
    have hmul : v 1 * (v 0 * (v 1)⁻¹) = v 0 := by
      calc v 1 * (v 0 * (v 1)⁻¹) = v 0 * (v 1 * (v 1)⁻¹) := by ring
        _ = v 0 := by rw [mul_inv_cancel₀ hv1, mul_one]
    have h0 : zero = (0 : GF4) := rfl
    have h1 : one = (1 : GF4) := rfl
    cases hq : v 0 * (v 1)⁻¹ <;> rw [hq] at hmul <;>
      (funext i; fin_cases i <;> simp [p1Rep, ← hmul, h0, h1])

private theorem mulVec_p1Rep_ne_zero (A : SL2) (i : Fin 5) : A.val *ᵥ p1Rep i ≠ 0 := by
  intro h
  have h1 : (A⁻¹).val *ᵥ (A.val *ᵥ p1Rep i) = 0 := by rw [h, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec] at h1
  have hinv : (A⁻¹).val * A.val = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel A)
    exact this
  rw [hinv, Matrix.one_mulVec] at h1
  have hne : p1Rep i ≠ 0 := by
    fin_cases i <;> intro hz <;> first
      | exact absurd (congrFun hz 0) (by decide)
      | exact absurd (congrFun hz 1) (by decide)
  exact hne h1

/-- Action of `A ∈ SL₂(𝔽₄)` on the 5 projective lines `ℙ¹(𝔽₄)`. -/
private def actP1Fun (A : SL2) (i : Fin 5) : Fin 5 :=
  projLine (A.val *ᵥ p1Rep i)

private theorem actP1Fun_one (i : Fin 5) : actP1Fun 1 i = i := by
  unfold actP1Fun
  change projLine ((1 : Matrix (Fin 2) (Fin 2) GF4) *ᵥ p1Rep i) = i
  rw [Matrix.one_mulVec, projLine_p1Rep]

private theorem actP1Fun_mul (A B : SL2) (i : Fin 5) :
    actP1Fun (A * B) i = actP1Fun A (actP1Fun B i) := by
  unfold actP1Fun
  change projLine ((A.val * B.val) *ᵥ p1Rep i) =
      projLine (A.val *ᵥ p1Rep (projLine (B.val *ᵥ p1Rep i)))
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨c, hc, hBv⟩ := exists_smul_p1Rep (B.val *ᵥ p1Rep i) (mulVec_p1Rep_ne_zero B i)
  conv_lhs => rw [hBv]
  rw [Matrix.mulVec_smul, projLine_smul hc]

/-- Group homomorphism `SL₂(𝔽₄) →* Perm (Fin 5)` induced by left action on `ℙ¹(𝔽₄)`. -/
private def actP1Perm : SL2 →* Perm (Fin 5) where
  toFun A :=
    { toFun := actP1Fun A
      invFun := actP1Fun A⁻¹
      left_inv := fun i => by rw [← actP1Fun_mul, inv_mul_cancel, actP1Fun_one]
      right_inv := fun i => by rw [← actP1Fun_mul, mul_inv_cancel, actP1Fun_one] }
  map_one' := Perm.ext actP1Fun_one
  map_mul' A B := Perm.ext (actP1Fun_mul A B)

private theorem actP1Perm_injective : Function.Injective actP1Perm := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have h0 : actP1Fun A 0 = 0 := congrFun (congrArg DFunLike.coe hA) 0
  have h1 : actP1Fun A 1 = 1 := congrFun (congrArg DFunLike.coe hA) 1
  have h2 : actP1Fun A 2 = 2 := congrFun (congrArg DFunLike.coe hA) 2
  have hproj : ∀ (v : Fin 2 → GF4) (q : GF4),
      projLine v = (match q with | zero => 1 | one => 2 | omega => 3 | omegaSq => 4) →
      v 0 = q * v 1 := by
    intro v q h
    unfold projLine at h
    by_cases hv1 : v 1 = 0
    · rw [ite_eq_left hv1] at h
      cases q <;> exact absurd h (by decide)
    · rw [ite_eq_right hv1] at h
      have hq : v 0 * (v 1)⁻¹ = q := by
        generalize v 0 * (v 1)⁻¹ = r at h ⊢
        revert r q h
        decide
      calc v 0 = v 0 * (v 1)⁻¹ * v 1 := by rw [mul_assoc, inv_mul_cancel₀ hv1, mul_one]
        _ = q * v 1 := by rw [hq]
  have hA10 : A.val 1 0 = 0 := by
    unfold actP1Fun projLine at h0
    have hm : (A.val *ᵥ p1Rep 0) 1 = A.val 1 0 := by
      simp [p1Rep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm] at h0
    by_contra hne
    rw [ite_eq_right hne] at h0
    cases hq : (A.val *ᵥ p1Rep 0) 0 *
        (A.val 1 0)⁻¹ <;> rw [hq] at h0 <;> exact absurd h0 (by decide)
  have hA01 : A.val 0 1 = 0 := by
    have h := hproj (A.val *ᵥ p1Rep 1) zero h1
    simpa [p1Rep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, show zero = (0 : GF4) from rfl]
      using h
  have hA00_eq : A.val 0 0 = A.val 1 1 := by
    have h := hproj (A.val *ᵥ p1Rep 2) one h2
    simpa [p1Rep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA01, hA10,
      show one = (1 : GF4) from rfl] using h
  have hdet : A.val 0 0 * A.val 0 0 = 1 := by
    have hd := A.property
    rw [Matrix.det_fin_two, hA10, hA01, mul_zero, sub_zero, ← hA00_eq] at hd
    exact hd
  have hdiag : A.val 0 0 = 1 := by
    cases h : A.val 0 0 <;> rw [h] at hdet <;> first | rfl | exact absurd hdet (by decide)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA10, hA01, ← hA00_eq, hdiag]

/-- Symplectic transvection matrix `I + c • u * (u 1, u 0)` over `GF4`. -/
@[expose] def sympTransvection (u : Fin 2 → GF4) (c : GF4) : Matrix (Fin 2) (Fin 2) GF4 :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) + c * u i * (if j = 0 then u 1 else u 0)

theorem det_sympTransvection (u : Fin 2 → GF4) (c : GF4) :
    (sympTransvection u c).det = 1 := by
  unfold sympTransvection
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.zero_ne_one, one_ne_zero]
  have hsub : ∀ x y : GF4, x - y = x + y := fun _ _ => rfl
  rw [hsub]
  have : (1 + c * u 0 * u 1) * (1 + c * u 1 * u 0) +
      (0 + c * u 0 * u 0) * (0 + c * u 1 * u 1) =
      1 + (c * u 0 * u 1 + c * u 0 * u 1) +
        (c * c * u 0 * u 0 * u 1 * u 1 + c * c * u 0 * u 0 * u 1 * u 1) := by ring
  rw [this, GF4.add_self, GF4.add_self, add_zero, add_zero]

/-- Symplectic transvection as an element of `SL₂(𝔽₄)`. -/
@[expose] def sympTransvectionSL (u : Fin 2 → GF4) (c : GF4) : SL2 :=
  ⟨sympTransvection u c, det_sympTransvection u c⟩

/-- The perturbation `sympTransvection u c - 1` is nilpotent (`D * D = 0`). -/
theorem sympTransvection_sub_one_sq (u : Fin 2 → GF4) (c : GF4) :
    (sympTransvection u c - 1) * (sympTransvection u c - 1) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, sympTransvection,
    Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two, add_sub_cancel_left, ↓reduceIte,
    one_ne_zero]
  have heq :
      c * u i * u 1 * (c * u 0 * (if j = 0 then u 1 else u 0)) =
      c * u i * u 0 * (c * u 1 * (if j = 0 then u 1 else u 0)) := by ring
  rw [heq]
  exact GF4.add_self _

/-- Every symplectic transvection squares to `1` in `SL₂(𝔽₄)`. -/
theorem sympTransvectionSL_mul_self (u : Fin 2 → GF4) (c : GF4) :
    sympTransvectionSL u c * sympTransvectionSL u c = 1 := by
  apply Subtype.ext
  have hsq := sympTransvection_sub_one_sq u c
  have hchar : ∀ M : Matrix (Fin 2) (Fin 2) GF4, M + M = 0 := fun M => by
    ext i j; exact GF4.add_self (M i j)
  have h1 : (sympTransvection u c - 1) * (sympTransvection u c - 1) =
      sympTransvection u c * sympTransvection u c - 1 := by
    calc (sympTransvection u c - 1) * (sympTransvection u c - 1)
        = sympTransvection u c * sympTransvection u c -
            (sympTransvection u c + sympTransvection u c) + 1 := by noncomm_ring
      _ = sympTransvection u c * sympTransvection u c + 1 := by rw [hchar, sub_zero]
      _ = sympTransvection u c * sympTransvection u c - 1 := rfl
  rw [h1] at hsq
  exact sub_eq_zero.mp hsq

private theorem exists_sympTransvection_of_trace_zero (M : SL2)
    (htr : M.val 0 0 + M.val 1 1 = 0) :
    ∃ (i : Fin 5) (c : GF4), M = sympTransvectionSL (p1Rep i) c := by
  have hdet := M.property
  rw [Matrix.det_fin_two] at hdet
  have hM : M.val = !![M.val 0 0, M.val 0 1; M.val 1 0, M.val 1 1] := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  have hcheck : ∀ a b c d : GF4, a * d - b * c = 1 → a + d = 0 →
      ∃ (i : Fin 5) (k : GF4),
        !![a, b; c, d] = sympTransvection (p1Rep i) k := by
    decide
  obtain ⟨i, k, hik⟩ := hcheck (M.val 0 0) (M.val 0 1) (M.val 1 0) (M.val 1 1) hdet htr
  exact ⟨i, k, Subtype.ext (hM.trans hik)⟩

/-- **Symplectic transvection generation (length ≤ 2):** every element of `SL₂(𝔽₄)` is a product
of two symplectic transvections along lines of `ℙ¹(𝔽₄)`. -/
theorem exists_eq_mul_two_sympTransvections (A : SL2) :
    ∃ (i₁ i₂ : Fin 5) (c₁ c₂ : GF4),
      A = sympTransvectionSL (p1Rep i₁) c₁ * sympTransvectionSL (p1Rep i₂) c₂ := by
  have hstep : ∃ (i₁ : Fin 5) (c₁ : GF4),
      (sympTransvectionSL (p1Rep i₁) c₁ * A).val 0 0 +
        (sympTransvectionSL (p1Rep i₁) c₁ * A).val 1 1 = 0 := by
    have htr (u : Fin 2 → GF4) (c : GF4) :
        (sympTransvectionSL u c * A).val 0 0 + (sympTransvectionSL u c * A).val 1 1 =
        (A.val 0 0 + A.val 1 1) +
          c * (u 0 * u 1 * (A.val 0 0 + A.val 1 1) + u 0 * u 0 * A.val 1 0 +
              u 1 * u 1 * A.val 0 1) := by
      change (sympTransvection u c * A.val) 0 0 + (sympTransvection u c * A.val) 1 1 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, sympTransvection, Matrix.of_apply,
        ↓reduceIte, Fin.zero_ne_one, one_ne_zero]
      ring
    by_cases h10 : A.val 1 0 = 0
    · by_cases h01 : A.val 0 1 = 0
      · refine ⟨2, 1, ?_⟩
        rw [htr]
        simp only [p1Rep, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h01, mul_one, one_mul,
          mul_zero, add_zero]
        exact GF4.add_self _
      · refine ⟨1, (A.val 0 0 + A.val 1 1) * (A.val 0 1)⁻¹, ?_⟩
        rw [htr]
        simp only [p1Rep, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
        rw [mul_assoc, inv_mul_cancel₀ h01, mul_one]
        exact GF4.add_self _
    · refine ⟨0, (A.val 0 0 + A.val 1 1) * (A.val 1 0)⁻¹, ?_⟩
      rw [htr]
      simp only [p1Rep, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, one_mul,
        zero_add, add_zero]
      rw [mul_assoc, inv_mul_cancel₀ h10, mul_one]
      exact GF4.add_self _
  obtain ⟨i₁, c₁, htr⟩ := hstep
  obtain ⟨i₂, c₂, hM⟩ := exists_sympTransvection_of_trace_zero _ htr
  refine ⟨i₁, i₂, c₁, c₂, ?_⟩
  calc A = (sympTransvectionSL (p1Rep i₁) c₁ * sympTransvectionSL (p1Rep i₁) c₁) * A := by
        rw [sympTransvectionSL_mul_self, one_mul]
    _ = sympTransvectionSL (p1Rep i₁) c₁ * (sympTransvectionSL (p1Rep i₁) c₁ * A) :=
        mul_assoc _ _ _
    _ = sympTransvectionSL (p1Rep i₁) c₁ * sympTransvectionSL (p1Rep i₂) c₂ := by rw [hM]

private theorem actP1Perm_sympTransvection_mem_alternatingGroup (i : Fin 5) (c : GF4) :
    actP1Perm (sympTransvectionSL (p1Rep i) c) ∈ alternatingGroup (Fin 5) := by
  have hT0 : actP1Perm (sympTransvectionSL (p1Rep 0) 1) ∈ alternatingGroup (Fin 5) := by
    have heq : actP1Perm (sympTransvectionSL (p1Rep 0) 1) =
        Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4 := by
      refine Perm.ext fun k => ?_
      change actP1Fun (sympTransvectionSL (p1Rep 0) 1) k = _
      fin_cases k <;> decide
    rw [heq]
    exact Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 2, by decide, rfl⟩ ⟨3, 4, by decide, rfl⟩
  by_cases hc : c = 0
  · subst hc
    have h1 : sympTransvectionSL (p1Rep i) 0 = 1 := by
      apply Subtype.ext
      ext r s
      simp [sympTransvectionSL, sympTransvection, Matrix.one_apply]
    rw [h1, map_one]
    exact one_mem _
  · let gMat : Fin 5 → GF4 → Matrix (Fin 2) (Fin 2) GF4 := fun j k =>
      let s : GF4 := k * k
      let v : Fin 2 → GF4 := if j = 0 then ![0, 1] else ![1, 0]
      !![s * p1Rep j 0, s⁻¹ * v 0; s * p1Rep j 1, s⁻¹ * v 1]
    have hgdet : ∀ j : Fin 5, ∀ k : GF4, k ≠ 0 → (gMat j k).det = 1 := by
      intro j k hk
      fin_cases j <;> cases k <;> first | exact absurd rfl hk | decide
    let g : SL2 := ⟨gMat i c, hgdet i c hc⟩
    have hconj : sympTransvectionSL (p1Rep i) c = g * sympTransvectionSL (p1Rep 0) 1 * g⁻¹ := by
      apply eq_mul_inv_of_mul_eq
      apply Subtype.ext
      have hmul : ∀ j : Fin 5, ∀ k : GF4, k ≠ 0 →
          sympTransvection (p1Rep j) k * gMat j k = gMat j k * sympTransvection (p1Rep 0) 1 := by
        intro j k hk
        fin_cases j <;> cases k <;> first | exact absurd rfl hk | decide
      exact hmul i c hc
    rw [hconj, map_mul, map_mul, map_inv, Perm.mem_alternatingGroup]
    rw [map_mul, map_mul, map_inv, Perm.mem_alternatingGroup.mp hT0, mul_one, mul_inv_cancel]

private theorem actP1Perm_mem_alternatingGroup (A : SL2) :
    actP1Perm A ∈ alternatingGroup (Fin 5) := by
  obtain ⟨i₁, i₂, c₁, c₂, rfl⟩ := exists_eq_mul_two_sympTransvections A
  rw [map_mul]
  exact mul_mem (actP1Perm_sympTransvection_mem_alternatingGroup i₁ c₁)
    (actP1Perm_sympTransvection_mem_alternatingGroup i₂ c₂)

/-- **The exact group isomorphism `SL₂(𝔽₄) ≃* A₅`** via the projective linear action on
`ℙ¹(𝔽₄)`. -/
noncomputable def sl2GF4EquivAlternatingGroup : SL2 ≃* alternatingGroup (Fin 5) :=
  MulEquiv.ofBijective
    (actP1Perm.codRestrict (alternatingGroup (Fin 5)) actP1Perm_mem_alternatingGroup)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun A B h => actP1Perm_injective (congrArg Subtype.val h),
        by
          have hA5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
            rw [card_alternatingGroup, Fintype.card_fin]
            rfl
          rw [card_SL2, hA5]⟩)

/-- For any finite field `F` of cardinality 4, `SL₂(F) ≃* A₅`. -/
theorem exists_sl2EquivAlternatingGroup (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 4) :
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) F ≃* alternatingGroup (Fin 5)) :=
  let e := FiniteField.ringEquivOfCardEq (hF.trans card_eq_four.symm)
  ⟨(Matrix.SpecialLinearGroup.mapEquiv (Fin 2) e).trans sl2GF4EquivAlternatingGroup⟩

/-- Explicit order-5 matrix `![![0, 1], ![1, ω]] ∈ SL₂(𝔽₄)` with `trace = ω` and `(0, 1)`-entry
`1`. -/
@[expose] def sigmaSL2 : SL2 :=
  ⟨!![0, 1; 1, omega], by decide⟩

theorem trace_sigmaSL2 : sigmaSL2.val.trace = omega := by decide

@[simp] theorem sigmaSL2_apply_01 : sigmaSL2.val 0 1 = 1 := rfl

theorem isFiveCycle_sigmaSL2 :
    IsFiveCycle
      ((sl2GF4EquivAlternatingGroup sigmaSL2 : alternatingGroup (Fin 5)) : Perm (Fin 5)) := by
  have hperm : ((sl2GF4EquivAlternatingGroup sigmaSL2 : alternatingGroup (Fin 5)) : Perm (Fin 5)) =
      ([0, 1, 4, 2, 3] : List (Fin 5)).formPerm := by
    refine Perm.ext fun i => ?_
    change actP1Fun sigmaSL2 i = _
    fin_cases i <;> decide
  rw [hperm]
  exact isFiveCycle_formPerm (by decide) rfl

/-- Canonical order-2 transvection `![![1, 1], ![0, 1]] ∈ SL₂(𝔽₄)` (`(0, 1)`-entry is `1`). -/
@[expose] def involutionT0 : SL2 :=
  ⟨!![1, 1; 0, 1], by decide⟩

theorem involutionT0_mul_self : involutionT0 * involutionT0 = 1 := by decide

theorem involutionT0_ne_one : involutionT0 ≠ 1 := by decide

@[simp] theorem involutionT0_apply_01 : involutionT0.val 0 1 = 1 := rfl

/-- **Length-6 Sylow-2 `V₄`–`V₄` involution AND gadget:** there exist six conjugates of
`involutionT0` in `SL₂(𝔽₄)` such that `u₁ u₂ u₃ = 1`, `v₁ v₂ v₃ = 1`, and
`u₁ v₁ u₂ v₂ u₃ v₃ = involutionT0`. -/
theorem exists_involutionT0_and_gadget :
    ∃ (gu₁ gu₂ gu₃ gv₁ gv₂ gv₃ : SL2),
      let u₁ := gu₁ * involutionT0 * gu₁⁻¹
      let u₂ := gu₂ * involutionT0 * gu₂⁻¹
      let u₃ := gu₃ * involutionT0 * gu₃⁻¹
      let v₁ := gv₁ * involutionT0 * gv₁⁻¹
      let v₂ := gv₂ * involutionT0 * gv₂⁻¹
      let v₃ := gv₃ * involutionT0 * gv₃⁻¹
      u₁ * u₂ * u₃ = 1 ∧ v₁ * v₂ * v₃ = 1 ∧
        u₁ * v₁ * u₂ * v₂ * u₃ * v₃ = involutionT0 := by
  refine ⟨⟨!![omegaSq, 0; 1, omega], by decide⟩,
    ⟨!![omega, 0; omegaSq, omegaSq], by decide⟩,
    ⟨!![1, 0; omega, 1], by decide⟩,
    ⟨!![omega, 0; omega, omegaSq], by decide⟩,
    ⟨!![omegaSq, 0; omegaSq, omega], by decide⟩,
    ⟨!![1, 0; 1, 1], by decide⟩, ?_⟩
  refine ⟨by decide, by decide, by decide⟩

end GF4

end Cslib
