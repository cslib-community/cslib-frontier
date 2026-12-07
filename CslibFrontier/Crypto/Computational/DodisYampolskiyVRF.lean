/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Probability.PMF.Uniform

/-!
# Dodis–Yampolskiy Pairing-Based Verifiable Random Function (`VRF`)

This module formalizes an asymmetric-pairing (`(G₁, G₂, GT)`) generalization of the
pairing-based Verifiable Random Function of Dodis and Yampolskiy (PKC 2005; originally presented
over a symmetric pairing `G₁ = G₂`). It works over additive `ZMod q`-modules `G₁`, `G₂`, and `GT`
connected by a bilinear pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`, using additive group
notation (`α • g` for textbook `g ^ α` and `pair π (pk + x • g₂)` for `e(π, pk · g₂ ^ x)`).

## Construction

Given `P : Params q G₁ G₂ GT` with generators `g₁ : G₁`, `g₂ : G₂`, target generator
`target := P.pair P.g₁ P.g₂`, and secret key `s : ZMod q`:

* **Public key (`Params.pk`):** `s • P.g₂`.
* **Evaluation (`Params.eval`) & proof (`Params.proof`):** for `s + x ≠ 0`, `eval s x = (s + x)⁻¹ •
  P.target` and `proof s x = (s + x)⁻¹ • P.g₁`; `Params.evalWithProof` returns `none` when
  `s + x = 0`.
* **Verification (`Params.verify`):** checks `P.pair π (pk + x • P.g₂) = P.target` and
  `P.pair π P.g₂ = y`, equipped with a computable `Decidable` instance when `GT` has `DecidableEq`.

## Scope

* **Algebraic correctness, uniqueness & `PMF` uniformity:** We prove completeness
  (`verify_eval_proof`), uniqueness across all inputs `x : ZMod q` (including `x = -s`) for every
  honest-form public key `P.pk s = s • P.g₂` (covering all `pk : G₂` when `P.g₂` generates `G₂`)
  under left non-degeneracy and `P.target ≠ 0` (`verify_unique`, `verify_iff_evalWithProof`), the
  exact `q`-SDH / `q`-DBDHI algebraic witness relations (`sdh_witness_of_verify`,
  `dbdhi_witness_of_verify`), injectivity (`eval_injective`), and exact uniformity of
  `P.eval s x` over `P.nonzeroTargetSpan` (`⟨P.target⟩ \ {0}` when `q` is prime and
  `P.target ≠ 0`, and `GT \ {0}` when `Fintype.card GT = q`) under uniform valid `x` or uniform
  valid `s` (`map_eval_validInputs`, `map_eval_validSecrets`).
* **Companion modules:** The asymmetric `q`-DBDHI assumption (`PairingGroupFamily.QDBDHI`) is
  defined in `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI`, shifted linear
  polynomial arithmetic (`shiftedLinearPoly`) lives in
  `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.ShiftedPoly` (using
  `CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly`), and the word-level algorithms
  algorithms (`dyWordKeyGen`, `dyWordEvalWithProof`, `dyWordVerify`) together with the security
  reduction without post-challenge oracle queries
  (`PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure`) are
  formalized in `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security`.
* **Out of scope:** Post-challenge evaluation oracle queries (`VRFAdversary.guess` receives no
  oracle; unlike [DodisYampolskiy2005], Definition 1(3)) and a reduction using a fixed base `g₀` in
  `pk` rather than a fresh randomized base `δ • g₀` are not formalized.
* **Reference:** [Y. Dodis and A. Yampolskiy, *A Verifiable Random Function with Short Proofs and
  Keys*][DodisYampolskiy2005], PKC 2005, pp. 416–431.

## Main definitions

* `Cslib.Crypto.DodisYampolskiyVRF.Params`, `Cslib.Crypto.DodisYampolskiyVRF.VRFOut`: pairing VRF
  parameters and paired evaluation/proof output records.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.target`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.LeftNondegenerate`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.pk`, `Cslib.Crypto.DodisYampolskiyVRF.Params.eval`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.proof`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.evalWithProof`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.verify`: VRF key, evaluation, proof, and
  verification interface.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.nonzeroTargetSpan`,
  `Cslib.Crypto.DodisYampolskiyVRF.validInputs`: the `(ZMod q)ˣ`-orbit
  `{u • P.target | u ∈ (ZMod q)ˣ}` (equal to `⟨P.target⟩ \ {0}` when `q` is prime and
  `P.target ≠ 0`) and admissible input set `{x | s + x ≠ 0}`.

## Main results

* `Cslib.Crypto.DodisYampolskiyVRF.Params.verify_eval_proof`:
  exact completeness whenever `s + x ≠ 0`.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.not_verify_of_add_eq_zero`:
  impossibility of verification at the forbidden input `x = -s` whenever `P.target ≠ 0`.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.dbdhi_witness_of_verify`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.sdh_witness_of_verify`:
  exact `q`-DBDHI and `q`-SDH equations implied by verification.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.verify_unique`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.verify_iff_evalWithProof`:
  output and proof uniqueness across all `x : ZMod q` for every honest-form public key
  `P.pk s = s • P.g₂` under left non-degeneracy and `P.target ≠ 0`.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.eval_injective`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.map_eval_validInputs`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.map_eval_validSecrets`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.nonzeroTargetSpan_eq_erase_zero`:
  injectivity and exact `PMF` uniformity over `⟨P.target⟩ \ {0}` (and `GT \ {0}` for
  prime-order `GT`) whenever `q` is prime and `P.target ≠ 0`.
-/

public section

namespace Cslib.Crypto.DodisYampolskiyVRF

open Cslib.Probability

/-! ### Parameters, outputs, and core VRF operations -/

/-- Pairing-group parameters for the Dodis–Yampolskiy VRF over `ZMod q`-modules `G₁`, `G₂`,
and `GT`. -/
structure Params (q : ℕ) (G₁ G₂ GT : Type*) [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup GT] [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT] where
  /-- Bilinear pairing `G₁ × G₂ → GT` over `ZMod q`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT
  /-- Base generator in the first source group `G₁`. -/
  g₁ : G₁
  /-- Base generator in the second source group `G₂`. -/
  g₂ : G₂

/-- Output record `(value, proof)` produced by `Params.evalWithProof`. -/
@[ext]
structure VRFOut (GT G₁ : Type*) where
  /-- Evaluated VRF value in the target group `GT`. -/
  value : GT
  /-- Short VRF proof in the first source group `G₁`. -/
  proof : G₁

instance {GT G₁ : Type*} [DecidableEq GT] [DecidableEq G₁] : DecidableEq (VRFOut GT G₁) :=
  fun o₁ o₂ => decidable_of_iff (o₁.value = o₂.value ∧ o₁.proof = o₂.proof) VRFOut.ext_iff.symm

namespace Params

section Operations

variable {q : ℕ} {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT] (P : Params q G₁ G₂ GT)

/-- Target generator `z = pair g₁ g₂` in `GT`. -/
@[expose] def target : GT :=
  P.pair P.g₁ P.g₂

/-- Left non-degeneracy with respect to `g₂`: only `0 : G₁` pairs to `0` with `P.g₂`. -/
@[expose] def LeftNondegenerate : Prop :=
  ∀ a : G₁, P.pair a P.g₂ = 0 → a = 0

/-- Public verification key `pk = s • g₂` associated with secret key `s : ZMod q`. -/
@[expose] def pk (s : ZMod q) : G₂ :=
  s • P.g₂

/-- VRF output `(s + x)⁻¹ • target` at input `x` (intended for `s + x ≠ 0`). -/
@[expose] def eval (s x : ZMod q) : GT :=
  (s + x)⁻¹ • P.target

/-- VRF proof `(s + x)⁻¹ • g₁` at input `x` (intended for `s + x ≠ 0`). -/
@[expose] def proof (s x : ZMod q) : G₁ :=
  (s + x)⁻¹ • P.g₁

/-- Total VRF evaluation with proof, returning `none` at the forbidden point `s + x = 0`. -/
@[expose] def evalWithProof (s x : ZMod q) : Option (VRFOut GT G₁) :=
  if s + x = 0 then none else some { value := P.eval s x, proof := P.proof s x }

/-- Verification predicate for `(y, π)` at input `x` against public key `pk`:
`pair π (pk + x • g₂) = target` and `pair π g₂ = y`. -/
@[expose] def verify (pk : G₂) (x : ZMod q) (y : GT) (π : G₁) : Prop :=
  P.pair π (pk + x • P.g₂) = P.target ∧ P.pair π P.g₂ = y

/-- Computable decidability for `Params.verify` when `GT` has decidable equality. -/
instance [DecidableEq GT] (pk : G₂) (x : ZMod q) (y : GT) (π : G₁) :
    Decidable (P.verify pk x y π) :=
  inferInstanceAs (Decidable (P.pair π (pk + x • P.g₂) = P.target ∧ P.pair π P.g₂ = y))

/-- Total `evalWithProof` returns `some out` if and only if `s + x ≠ 0` and `out` holds
`(eval s x, proof s x)`. -/
theorem evalWithProof_eq_some_iff (s x : ZMod q) (out : VRFOut GT G₁) :
    P.evalWithProof s x = some out ↔
      s + x ≠ 0 ∧ out = { value := P.eval s x, proof := P.proof s x } := by
  simp only [evalWithProof]
  split_ifs with hzero
  · simp [hzero]
  · simp [hzero, eq_comm]

end Operations

/-! ### Algebraic properties, completeness, witness equations, and uniqueness -/

section Algebra

variable {q : ℕ} {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT] (P : Params q G₁ G₂ GT)

/-- Any valid verification tuple `(y, π)` satisfies the `q`-DBDHI relation `(s + x) • y = target`.
Requires no primality or non-degeneracy hypothesis. -/
theorem dbdhi_witness_of_verify {s x : ZMod q} {y : GT} {π : G₁}
    (hv : P.verify (P.pk s) x y π) :
    (s + x) • y = P.target := by
  rcases hv with ⟨hpair, hy⟩
  calc (s + x) • y
      = (s + x) • P.pair π P.g₂ := by rw [hy]
    _ = P.pair π ((s + x) • P.g₂) := by rw [map_smul]
    _ = P.pair π (P.pk s + x • P.g₂) := by rw [pk, add_smul]
    _ = P.target := hpair

/-- Under left non-degeneracy, any valid verification tuple `(y, π)` satisfies the `q`-SDH
relation `(s + x) • π = g₁`. -/
theorem sdh_witness_of_verify (hnd : P.LeftNondegenerate) {s x : ZMod q} {y : GT} {π : G₁}
    (hv : P.verify (P.pk s) x y π) :
    (s + x) • π = P.g₁ := by
  rcases hv with ⟨hpair, _⟩
  have hzero : P.pair ((s + x) • π - P.g₁) P.g₂ = 0 := by
    rw [map_sub, LinearMap.sub_apply, LinearMap.map_smul, LinearMap.smul_apply,
      ← LinearMap.map_smul (P.pair π), add_smul, ← pk, hpair, target, sub_self]
  exact sub_eq_zero.mp (hnd ((s + x) • π - P.g₁) hzero)

/-- Whenever `P.target ≠ 0`, no `(y, π)` verifies at the forbidden point `s + x = 0`. -/
theorem not_verify_of_add_eq_zero (hz : P.target ≠ 0) {s x : ZMod q} {y : GT} {π : G₁}
    (hadd : s + x = 0) :
    ¬ P.verify (P.pk s) x y π := by
  intro hv
  have hdb := P.dbdhi_witness_of_verify hv
  rw [hadd, zero_smul] at hdb
  exact hz hdb.symm

section PrimeField

variable [Fact q.Prime]

/-- Exact VRF completeness: whenever `s + x ≠ 0`, `(eval s x, proof s x)` passes `verify`. -/
theorem verify_eval_proof {s x : ZMod q} (hadd : s + x ≠ 0) :
    P.verify (P.pk s) x (P.eval s x) (P.proof s x) := by
  refine ⟨?_, ?_⟩
  · rw [proof, pk, ← add_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply,
      smul_smul, mul_inv_cancel₀ hadd, one_smul, target]
  · rw [proof, eval, LinearMap.map_smul, LinearMap.smul_apply, target]

/-- Under left non-degeneracy, any valid `(y, π)` at an admissible input `s + x ≠ 0` must equal
`(eval s x, proof s x)`. -/
private theorem verify_eq_eval_proof (hnd : P.LeftNondegenerate) {s x : ZMod q} (hadd : s + x ≠ 0)
    {y : GT} {π : G₁} (hv : P.verify (P.pk s) x y π) :
    y = P.eval s x ∧ π = P.proof s x := by
  have hsdh := P.sdh_witness_of_verify hnd hv
  have hpi : π = P.proof s x := by
    calc π
        = ((s + x)⁻¹ * (s + x)) • π := by rw [inv_mul_cancel₀ hadd, one_smul]
      _ = (s + x)⁻¹ • ((s + x) • π) := by rw [mul_smul]
      _ = P.proof s x := by rw [hsdh, proof]
  refine ⟨?_, hpi⟩
  rw [← hv.right, hpi, proof, eval, LinearMap.map_smul, LinearMap.smul_apply, target]

/-- **VRF uniqueness** across all inputs `x : ZMod q` (including `x = -s`): under left
non-degeneracy and `P.target ≠ 0`, any two verifying pairs `(y₁, π₁)` and `(y₂, π₂)` for the
same honest-form `(pk s, x)` are equal. -/
theorem verify_unique (hnd : P.LeftNondegenerate) (hz : P.target ≠ 0) (s x : ZMod q)
    {y₁ y₂ : GT} {π₁ π₂ : G₁} (hv₁ : P.verify (P.pk s) x y₁ π₁)
    (hv₂ : P.verify (P.pk s) x y₂ π₂) :
    y₁ = y₂ ∧ π₁ = π₂ := by
  by_cases hadd : s + x = 0
  · exact False.elim (P.not_verify_of_add_eq_zero hz hadd hv₁)
  · obtain ⟨rfl, rfl⟩ := P.verify_eq_eval_proof hnd hadd hv₁
    obtain ⟨rfl, rfl⟩ := P.verify_eq_eval_proof hnd hadd hv₂
    exact ⟨rfl, rfl⟩

/-- Under left non-degeneracy and `P.target ≠ 0`, `verify (pk s) x y π` holds if and only if
`evalWithProof s x = some { value := y, proof := π }`. -/
theorem verify_iff_evalWithProof (hnd : P.LeftNondegenerate) (hz : P.target ≠ 0)
    (s x : ZMod q) (y : GT) (π : G₁) :
    P.verify (P.pk s) x y π ↔ P.evalWithProof s x = some { value := y, proof := π } := by
  constructor
  · intro hv
    by_cases hadd : s + x = 0
    · exact False.elim (P.not_verify_of_add_eq_zero hz hadd hv)
    · obtain ⟨hy, hpi⟩ := P.verify_eq_eval_proof hnd hadd hv
      rw [P.evalWithProof_eq_some_iff]
      exact ⟨hadd, by rw [hy, hpi]⟩
  · intro heval
    obtain ⟨hadd, hEq⟩ := (P.evalWithProof_eq_some_iff s x { value := y, proof := π }).mp heval
    cases hEq
    exact P.verify_eval_proof hadd

/-- Injectivity of `P.eval s` on `ZMod q` whenever `P.target ≠ 0`. -/
theorem eval_injective (hz : P.target ≠ 0) (s : ZMod q) : Function.Injective (P.eval s) := by
  intro x₁ x₂ heq
  exact add_left_cancel (inv_injective (smul_left_injective (ZMod q) hz heq))

end PrimeField

end Algebra

end Params

/-! ### Exact `PMF` uniformity over the nonzero target subgroup `⟨z⟩ \ {0}` -/

section Uniformity

section AdmissibleSets

variable {q : ℕ} [NeZero q]

/-- Admissible VRF inputs `{x : ZMod q | s + x ≠ 0}` for a fixed secret key `s : ZMod q`. -/
@[expose] def validInputs (s : ZMod q) : Finset (ZMod q) :=
  (Finset.univ : Finset (ZMod q)).filter fun x => s + x ≠ 0

namespace Params

variable {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT] (P : Params q G₁ G₂ GT)

/-- The `(ZMod q)ˣ`-orbit `{u • P.target | u ∈ (ZMod q)ˣ}` in `GT`, which equals
`⟨P.target⟩ \ {0}` when `q` is prime (`[Fact q.Prime]`) and `P.target ≠ 0`, and `{0}` when
`P.target = 0`. -/
@[expose] def nonzeroTargetSpan [DecidableEq GT] : Finset GT :=
  (Finset.univ : Finset (ZMod q)ˣ).image fun u => u • P.target

/-- `P.nonzeroTargetSpan` is always nonempty (`P.target ∈ P.nonzeroTargetSpan`). -/
theorem nonzeroTargetSpan_nonempty [DecidableEq GT] : P.nonzeroTargetSpan.Nonempty :=
  ⟨(1 : (ZMod q)ˣ) • P.target, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

end Params

end AdmissibleSets

variable {q : ℕ} [Fact q.Prime]

/-- Admissible input set `{x | s + x ≠ 0}` is always nonempty (`1 - s ∈ validInputs s`). -/
theorem validInputs_nonempty (s : ZMod q) : (validInputs s).Nonempty :=
  ⟨1 - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

private def validInputsEquivUnits (s : ZMod q) : validInputs s ≃ (ZMod q)ˣ where
  toFun x := (Units.mk0 (s + x.val) (Finset.mem_filter.mp x.property).right)⁻¹
  invFun u :=
    ⟨u⁻¹.val - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : s + (u⁻¹.val - s) = u⁻¹.val := add_sub_cancel s u⁻¹.val
      rw [this]
      exact Units.ne_zero u⁻¹⟩⟩
  left_inv x := Subtype.ext (by
    dsimp only
    rw [inv_inv, Units.val_mk0, add_sub_cancel_left])
  right_inv u := Units.ext (by
    dsimp only
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, add_sub_cancel,
      ← Units.val_inv_eq_inv_val, inv_inv])

private theorem eval_inv_add_uniform {GT : Type*} [AddCommGroup GT] [Module (ZMod q) GT]
    [DecidableEq GT] {z : GT} (hz : z ≠ 0) (s : ZMod q) :
    ((PMF.uniformOfFinset (validInputs s) (validInputs_nonempty s)).map
        fun x => (s + x)⁻¹ • z) =
      PMF.uniformOfFinset ((Finset.univ : Finset (ZMod q)ˣ).image fun u => u • z)
        ⟨(1 : (ZMod q)ˣ) • z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
  let S : Finset GT := (Finset.univ : Finset (ZMod q)ˣ).image fun u => u • z
  let f : (ZMod q)ˣ → S := fun u => ⟨u • z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hfbij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ h => Units.ext (smul_left_injective (ZMod q) hz (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨u, rfl⟩
  let e : validInputs s ≃ S := (validInputsEquivUnits s).trans (Equiv.ofBijective f hfbij)
  have : Nonempty (validInputs s) := Finset.nonempty_coe_sort.mpr (validInputs_nonempty s)
  have : Nonempty S := ⟨⟨(1 : (ZMod q)ˣ) • z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  have hcomp :
      ((fun x => (s + x)⁻¹ • z) ∘ (Subtype.val : validInputs s → ZMod q)) = Subtype.val ∘ e := by
    funext ⟨x, _⟩
    simp only [Function.comp_def, e, Equiv.trans_apply, validInputsEquivUnits, Equiv.coe_fn_mk,
      Equiv.ofBijective_apply, f, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [← PMF.uniformOfFintype_finset_map_val (validInputs s),
    ← PMF.uniformOfFintype_finset_map_val S, PMF.map_comp, hcomp, ← PMF.map_comp,
    PMF.uniformOfFintype_map_equiv e]

namespace Params

variable {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT] (P : Params q G₁ G₂ GT)

/-- **Exact VRF output uniformity (over inputs):** for any secret key `s : ZMod q`, whenever
`P.target ≠ 0`, sampling `x` uniformly over `{x | s + x ≠ 0}` yields the exact uniform
distribution on `P.nonzeroTargetSpan` (`⟨P.target⟩ \ {0}`). -/
theorem map_eval_validInputs [DecidableEq GT] (hz : P.target ≠ 0) (s : ZMod q) :
    ((PMF.uniformOfFinset (validInputs s) (validInputs_nonempty s)).map (P.eval s)) =
      PMF.uniformOfFinset P.nonzeroTargetSpan P.nonzeroTargetSpan_nonempty :=
  eval_inv_add_uniform hz s

/-- **Exact VRF output uniformity (over secret keys):** for any fixed input `x : ZMod q`, whenever
`P.target ≠ 0`, sampling `s` uniformly over `{s | x + s ≠ 0}` yields the exact uniform
distribution on `P.nonzeroTargetSpan` (`⟨P.target⟩ \ {0}`). -/
theorem map_eval_validSecrets [DecidableEq GT] (hz : P.target ≠ 0) (x : ZMod q) :
    ((PMF.uniformOfFinset (validInputs x) (validInputs_nonempty x)).map
        fun s => P.eval s x) =
      PMF.uniformOfFinset P.nonzeroTargetSpan P.nonzeroTargetSpan_nonempty := by
  have hcomm : (fun s : ZMod q => P.eval s x) = P.eval x := by
    funext s
    simp only [eval, add_comm]
  rw [hcomm]
  exact P.map_eval_validInputs hz x

/-- Whenever `GT` is finite of prime order `q` and `P.target ≠ 0`, `P.nonzeroTargetSpan` equals all
nonzero elements `GT \ {0}` (`Finset.univ.erase 0`). -/
theorem nonzeroTargetSpan_eq_erase_zero [Fintype GT] [DecidableEq GT]
    (hq : Fintype.card GT = q) (hz : P.target ≠ 0) :
    P.nonzeroTargetSpan = (Finset.univ : Finset GT).erase 0 := by
  ext y
  simp only [nonzeroTargetSpan, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
    and_true]
  exact ZMod.exists_units_smul_eq_iff_ne_zero hq hz

end Params

end Uniformity

end Cslib.Crypto.DodisYampolskiyVRF
