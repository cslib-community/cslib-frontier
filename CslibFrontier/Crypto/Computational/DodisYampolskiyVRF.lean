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
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset

/-!
# Dodis–Yampolskiy Pairing-Based Verifiable Random Function (`VRF`)

This module formalizes the pairing-based Verifiable Random Function of Dodis and Yampolskiy
(PKC 2005) over additive `ZMod q`-modules `G₁`, `G₂`, and `GT` connected by a bilinear pairing
`pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`, using additive group notation (`α • g` for textbook
`g ^ α` and `pair π (pk + x • g₂)` for `e(π, pk · g₂ ^ x)`).

## Construction

Given `P : Params G₁ G₂ GT` with generators `g₁ : G₁`, `g₂ : G₂`, target generator
`target := P.pair P.g₁ P.g₂`, and secret key `s : ZMod q`:

* **Public key (`Params.pk`):** `s • P.g₂`.
* **Evaluation (`Params.eval`) & proof (`Params.proof`):** for `s + x ≠ 0`, `eval s x = (s + x)⁻¹ •
  P.target` and `proof s x = (s + x)⁻¹ • P.g₁`; `Params.evalWithProof` returns `none` when
  `s + x = 0`.
* **Verification (`Params.verify` / `Params.verifyBool`):** checks
  `P.pair π (pk + x • P.g₂) = P.target` and `P.pair π P.g₂ = y`.

## Scope

* **Algebraic correctness, uniqueness & `PMF` uniformity:** We prove completeness
  (`verify_eval_proof`), unconditional uniqueness across all inputs `x : ZMod q` including `x = -s`
  under left non-degeneracy and `P.target ≠ 0` (`verify_unique`, `verify_iff_evalWithProof`), the
  exact `q`-SDH / `q`-DBDHI algebraic witness relations (`sdh_witness_of_verify`,
  `dbdhi_witness_of_verify`), injectivity on valid inputs (`eval_injOn_validInputs`), and exact
  uniformity of `P.eval s x` over `⟨P.target⟩ \ {0}` (and `GT \ {0}` when `Fintype.card GT = q`)
  under uniform valid `x` or uniform valid `s` (`map_eval_validInputs`, `map_eval_validSecrets`).
* **Out of scope:** Computational pseudorandomness under the `q`-Decisional Bilinear
  Diffie–Hellman Inversion (`q`-DBDHI) assumption and word-level PPT pairing machines are not
  formalized here.
* **Reference:** Y. Dodis and A. Yampolskiy, *A Verifiable Random Function with Short Proofs and
  Keys*, Public Key Cryptography (PKC 2005).

## Main definitions

* `Cslib.Crypto.DodisYampolskiyVRF.Params`, `Cslib.Crypto.DodisYampolskiyVRF.VRFOut`: pairing VRF
  parameters and paired evaluation/proof output records.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.target`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.LeftNondegenerate`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.pk`, `Cslib.Crypto.DodisYampolskiyVRF.Params.eval`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.proof`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.evalWithProof`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.verify`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.verifyBool`: VRF key, evaluation, proof, and
  verification interface.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.nonzeroTargetSpan`,
  `Cslib.Crypto.DodisYampolskiyVRF.validInputs`: nonzero target cyclic subgroup `⟨z⟩ \ {0}` and
  admissible input set `{x | s + x ≠ 0}`.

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
  unconditional output and proof uniqueness for all `x : ZMod q` under left non-degeneracy
  and `P.target ≠ 0`.
* `Cslib.Crypto.DodisYampolskiyVRF.Params.eval_injOn_validInputs`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.map_eval_validInputs`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.map_eval_validSecrets`,
  `Cslib.Crypto.DodisYampolskiyVRF.Params.nonzeroTargetSpan_eq_erase_zero`:
  injectivity on admissible inputs and exact `PMF` uniformity over `⟨z⟩ \ {0}` (and `GT \ {0}`
  for prime-order `GT`).
-/

public section

namespace Cslib.Crypto.DodisYampolskiyVRF

open Cslib.Probability
open scoped ENNReal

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
  fun o₁ o₂ => decidable_of_iff (o₁.value = o₂.value ∧ o₁.proof = o₂.proof) (by
    constructor
    · rintro ⟨h₁, h₂⟩
      exact VRFOut.ext h₁ h₂
    · intro h
      subst h
      exact ⟨rfl, rfl⟩)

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
@[expose] def evalWithProof [DecidableEq (ZMod q)] (s x : ZMod q) : Option (VRFOut GT G₁) :=
  if s + x = 0 then none else some { value := P.eval s x, proof := P.proof s x }

/-- Verification predicate for `(y, π)` at input `x` against public key `pk`:
`pair π (pk + x • g₂) = target` and `pair π g₂ = y`. -/
@[expose] def verify (pk : G₂) (x : ZMod q) (y : GT) (π : G₁) : Prop :=
  P.pair π (pk + x • P.g₂) = P.target ∧ P.pair π P.g₂ = y

/-- Computable Boolean verifier matching `Params.verify`. -/
@[expose] def verifyBool [DecidableEq GT] (pk : G₂) (x : ZMod q) (y : GT) (π : G₁) : Bool :=
  decide (P.pair π (pk + x • P.g₂) = P.target) && decide (P.pair π P.g₂ = y)

/-- `Params.verifyBool` returns `true` if and only if `Params.verify` holds. -/
theorem verifyBool_eq_true_iff [DecidableEq GT] (pk : G₂) (x : ZMod q) (y : GT) (π : G₁) :
    P.verifyBool pk x y π = true ↔ P.verify pk x y π := by
  simp only [verifyBool, verify, Bool.and_eq_true, decide_eq_true_eq]

/-- Total `evalWithProof` returns `some out` if and only if `s + x ≠ 0` and `out` holds
`(eval s x, proof s x)`. -/
theorem evalWithProof_eq_some_iff [DecidableEq (ZMod q)] (s x : ZMod q) (out : VRFOut GT G₁) :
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
theorem verify_eq_eval_proof (hnd : P.LeftNondegenerate) {s x : ZMod q} (hadd : s + x ≠ 0)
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

/-- **Unconditional VRF uniqueness** across all inputs `x : ZMod q` (including `x = -s`): under
left non-degeneracy and `P.target ≠ 0`, any two verifying pairs `(y₁, π₁)` and `(y₂, π₂)` for the
same `(pk s, x)` are equal. -/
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
theorem verify_iff_evalWithProof [DecidableEq (ZMod q)] (hnd : P.LeftNondegenerate)
    (hz : P.target ≠ 0) (s x : ZMod q) (y : GT) (π : G₁) :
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
    have hy : y = P.eval s x := congrArg VRFOut.value hEq
    have hpi : π = P.proof s x := congrArg VRFOut.proof hEq
    rw [hy, hpi]
    exact P.verify_eval_proof hadd

/-- Injectivity of `P.eval s` on admissible inputs `{x : ZMod q | s + x ≠ 0}` whenever
`P.target ≠ 0`. -/
theorem eval_injOn_validInputs (hz : P.target ≠ 0) (s : ZMod q) {x₁ x₂ : ZMod q}
    (_hx₁ : s + x₁ ≠ 0) (_hx₂ : s + x₂ ≠ 0) (heq : P.eval s x₁ = P.eval s x₂) :
    x₁ = x₂ := by
  have hsub : ((s + x₁)⁻¹ - (s + x₂)⁻¹) • P.target = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr heq
  have hinv : (s + x₁)⁻¹ = (s + x₂)⁻¹ := by
    by_contra hne
    have hcoeff : (s + x₁)⁻¹ - (s + x₂)⁻¹ ≠ 0 := sub_ne_zero.mpr hne
    have h0 : P.target = 0 := by
      simpa only [inv_smul_smul₀ hcoeff, smul_zero] using
        congrArg (((s + x₁)⁻¹ - (s + x₂)⁻¹)⁻¹ • ·) hsub
    exact hz h0
  have hsum : s + x₁ = s + x₂ := inv_injective hinv
  exact add_left_cancel hsum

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

/-- The nonzero elements `⟨target⟩ \ {0}` of the cyclic subgroup generated by `P.target`. -/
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
    [DecidableEq GT] (z : GT) (s : ZMod q) :
    ((PMF.uniformOfFinset (validInputs s) (validInputs_nonempty s)).map
        fun x => (s + x)⁻¹ • z) =
      PMF.uniformOfFinset ((Finset.univ : Finset (ZMod q)ˣ).image fun u => u • z)
        ⟨(1 : (ZMod q)ˣ) • z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
  let S : Finset GT := (Finset.univ : Finset (ZMod q)ˣ).image fun u => u • z
  have hS : S.Nonempty := ⟨(1 : (ZMod q)ˣ) • z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let e : validInputs s ≃ (ZMod q)ˣ := validInputsEquivUnits s
  have : Nonempty (validInputs s) := Finset.nonempty_coe_sort.mpr (validInputs_nonempty s)
  have hmap1 :
      (PMF.uniformOfFinset (validInputs s) (validInputs_nonempty s)).map
          (fun x => (s + x)⁻¹ • z) =
        ((PMF.uniformOfFintype (validInputs s)).map Subtype.val).map
          (fun x => (s + x)⁻¹ • z) := by
    rw [PMF.uniformOfFintype_finset_map_val]
  have hcomp :
      ((fun x => (s + x)⁻¹ • z) ∘ (Subtype.val : validInputs s → ZMod q)) =
        (fun u : (ZMod q)ˣ => u • z) ∘ e := by
    funext ⟨x, hx⟩
    simp only [Function.comp_def, e, validInputsEquivUnits, Equiv.coe_fn_mk, Units.smul_def,
      Units.val_inv_eq_inv_val, Units.val_mk0]
  have hunits :
      ((PMF.uniformOfFintype (ZMod q)ˣ).map fun u => u • z) =
        PMF.uniformOfFinset S hS := by
    by_cases hz : z = 0
    · subst hz
      ext y
      simp only [smul_zero, PMF.map_apply]
      have hS0 : S = {0} := by
        ext w
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, smul_zero,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, hw⟩ => hw.symm, fun hw => ⟨1, hw.symm⟩⟩
      simp only [PMF.uniformOfFinset_apply, hS0, Finset.mem_singleton, Finset.card_singleton,
        Nat.cast_one, inv_one]
      by_cases hy : y = 0
      · subst hy
        simp only [↓reduceIte]
        exact (PMF.uniformOfFintype (ZMod q)ˣ).tsum_coe
      · simp only [ite_eq_right hy, tsum_zero]
    · have hginj : Function.Injective (fun u : (ZMod q)ˣ => u • z) := by
        intro u₁ u₂ heq
        have hsub : ((u₁ : ZMod q) - (u₂ : ZMod q)) • z = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr heq
        by_contra hne
        have hdiff : (u₁ : ZMod q) - (u₂ : ZMod q) ≠ 0 :=
          sub_ne_zero.mpr fun h => hne (Units.ext h)
        have hmul := congrArg (fun v : GT => ((u₁ : ZMod q) - (u₂ : ZMod q))⁻¹ • v) hsub
        rw [inv_smul_smul₀ hdiff, smul_zero] at hmul
        exact hz hmul
      refine PMF.pmf_eq_uniformOfFinset_of_ite_const hS
        (c := ((PMF.uniformOfFintype (ZMod q)ˣ).map fun u => u • z)
          ((1 : (ZMod q)ˣ) • z)) fun y => ?_
      split_ifs with hyS
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hyS
        obtain ⟨u, rfl⟩ := hyS
        simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
        rw [tsum_eq_single u (fun v hv => ite_eq_right (hginj.ne hv).symm),
          tsum_eq_single 1 (fun v hv => ite_eq_right (hginj.ne hv).symm)]
        simp only [↓reduceIte]
      · simp only [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun u => ?_
        have hne : y ≠ u • z := fun heq =>
          hyS (by rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact ite_eq_right hne
  calc ((PMF.uniformOfFinset (validInputs s) (validInputs_nonempty s)).map
          fun x => (s + x)⁻¹ • z)
      = ((PMF.uniformOfFintype (validInputs s)).map Subtype.val).map
          (fun x => (s + x)⁻¹ • z) := hmap1
    _ = (PMF.uniformOfFintype (validInputs s)).map
          ((fun u : (ZMod q)ˣ => u • z) ∘ e) := by
          rw [PMF.map_comp, hcomp]
    _ = ((PMF.uniformOfFintype (validInputs s)).map e).map fun u : (ZMod q)ˣ => u • z := by
          rw [← PMF.map_comp]
    _ = (PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ => u • z := by
          rw [PMF.uniformOfFintype_map_equiv e]
    _ = PMF.uniformOfFinset S hS := hunits

namespace Params

variable {G₁ G₂ GT : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT] (P : Params q G₁ G₂ GT)

/-- **Exact VRF output uniformity (over inputs):** for any secret key `s : ZMod q`, sampling `x`
uniformly over `{x | s + x ≠ 0}` yields the exact uniform distribution on `⟨P.target⟩ \ {0}`
(`P.nonzeroTargetSpan`). -/
theorem map_eval_validInputs [DecidableEq GT] (s : ZMod q) :
    ((PMF.uniformOfFinset (validInputs s) (validInputs_nonempty s)).map (P.eval s)) =
      PMF.uniformOfFinset P.nonzeroTargetSpan P.nonzeroTargetSpan_nonempty :=
  eval_inv_add_uniform P.target s

/-- **Exact VRF output uniformity (over secret keys):** for any fixed input `x : ZMod q`, sampling
`s` uniformly over `{s | x + s ≠ 0}` yields the exact uniform distribution on `⟨P.target⟩ \ {0}`. -/
theorem map_eval_validSecrets [DecidableEq GT] (x : ZMod q) :
    ((PMF.uniformOfFinset (validInputs x) (validInputs_nonempty x)).map
        fun s => P.eval s x) =
      PMF.uniformOfFinset P.nonzeroTargetSpan P.nonzeroTargetSpan_nonempty := by
  have hcomm : (fun s : ZMod q => P.eval s x) = P.eval x := by
    funext s
    simp only [eval, add_comm]
  rw [hcomm]
  exact P.map_eval_validInputs x

/-- Whenever `GT` is finite of prime order `q` and `P.target ≠ 0`, `P.nonzeroTargetSpan` equals all
nonzero elements `GT \ {0}` (`Finset.univ.erase 0`). -/
theorem nonzeroTargetSpan_eq_erase_zero [Fintype GT] [DecidableEq GT]
    (hq : Fintype.card GT = q) (hz : P.target ≠ 0) :
    P.nonzeroTargetSpan = (Finset.univ : Finset GT).erase 0 := by
  let f : ZMod q → GT := fun c => c • P.target
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    dsimp only [f] at heq
    have hsub : (c₁ - c₂) • P.target = 0 := by rw [sub_smul, heq, sub_self]
    by_contra hne
    have hc : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    exact hz (by
      have hmul := congrArg (fun v : GT => (c₁ - c₂)⁻¹ • v) hsub
      rwa [inv_smul_smul₀ hc, smul_zero] at hmul)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [ZMod.card, hq]⟩
  ext y
  simp only [nonzeroTargetSpan, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun h0 => hz ?_, trivial⟩
    have hmul := congrArg (fun v : GT => u⁻¹ • v) h0
    rwa [inv_smul_smul, smul_zero] at hmul
  · rintro ⟨hy0, -⟩
    obtain ⟨c, rfl⟩ := hbij.surjective y
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hy0 (zero_smul _ _)
    exact ⟨Units.mk0 c hc0, rfl⟩

end Params

end Uniformity

end Cslib.Crypto.DodisYampolskiyVRF
