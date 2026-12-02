/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Independence
public import CslibFrontier.Probability.Uniform
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic All-or-Nothing Transforms

This module formalizes unconditional linear all-or-nothing transforms (AONTs) introduced by Rivest
(FSE 1997) and characterized combinatorially and linearly by Stinson (Designs, Codes and
Cryptography, 2001).

Two complementary models over a commutative ring or field `F` are developed:

1. **Randomized linear `(k, r)`-AONT:** an invertible `(k + r) × (k + r)` matrix `M` maps `k`
   message blocks `m : Fin k → F` and `r` auxiliary randomness blocks `rVec : Fin r → F` to
   `transform M m rVec = M *ᵥ Fin.append m rVec`. Full output access inverts bijectively via
   `invertWith` (for an explicit inverse matrix) or `invert` (via `M⁻¹`). For any observed output
   index set `O : Finset (Fin (k + r))`, whenever the randomness submatrix
   `M.submatrix Subtype.val (Fin.natAdd k)` has surjective `mulVec`—in particular when `O` is
   covered by `r` rows whose `r × r` randomness submatrix has unit determinant—the observed output
   distribution `observedDist M O m` under uniform `rVec` equals `PMF.uniformOfFintype (O → F)`,
   independent of `m` (`observedDist_eq_uniform`,
   `observedDist_eq_uniform_of_exists_unit_submatrix`).
2. **Unkeyed linear `1`-AONT (Stinson criterion):** for an invertible `s × s` matrix `M` over a
   finite field `F` applied to uniform input `x : Fin s → F`, input coordinate `x i` is uniform
   and statistically independent of the `s - 1` outputs `puncture j₀ (M *ᵥ x)` omitting coordinate
   `j₀` (expressed via `Cslib.Probability.PMF.IndepUniform` from
   `CslibFrontier/Probability/PMF/Independence.lean`) if and only if `M⁻¹ i j₀ ≠ 0`
   (`indepUniform_puncture_coord_iff`). When `M⁻¹ i j₀ = 0`, `recoverCoord` deterministically
   recovers `x i` from the `s - 1` remaining outputs (`recoverCoord_puncture_eq`). Thus `M` is a
   linear `1`-AONT (`IsLinearOneAONT M`) if and only if every entry of `M⁻¹` is nonzero
   (`isLinearOneAONT_iff`).

Two explicit matrix families instantiate these theorems:

* **Stinson `(J - I)` family (`stinsonMatrix`):** for `0 < s` and `(s : F) - 1 ≠ 0`, `J - I` is
  invertible with explicit inverse `stinsonInv F s = ((s : F) - 1)⁻¹ • J - I`, and satisfies
  `IsLinearOneAONT (stinsonMatrix F s)` if and only if `(s : F) - 2 ≠ 0`
  (`isLinearOneAONT_stinsonMatrix_iff`). When `(s : F) - 2 = 0` (for example `s = 2`, or `s = 5`
  over `ZMod 3`), the diagonal entries of the inverse vanish and omitting output `j₀` leaks `x j₀`.
  For `s = 0`, `IsLinearOneAONT (stinsonMatrix F 0)` holds vacuously over every field since `Fin 0`
  is empty.
* **Reversed-Vandermonde `(k, r)`-AONT (`revVandermonde`):** reusing `Matrix.vandermonde` and
  `Matrix.det_vandermonde_ne_zero_iff` with reversed columns, any injective sequence of evaluation
  points `α : Fin (k + r) → F` (requiring only `|F| ≥ k + r`, allowing `0` as an evaluation point)
  yields an invertible matrix (`isUnit_det_revVandermonde`) whose observed distribution on every
  subset `O` with `O.card ≤ r` is exactly `PMF.uniformOfFintype (O → F)`
  (`revVandermonde_observedDist_eq_uniform`).

## Scope

This module treats unconditional information-theoretic linear AONTs over algebraic rings and
fields; computational AONTs (such as Rivest's OAEP/package transform backed by a block cipher or
random oracle), adaptive corruption models, nonlinear `t`-AONTs beyond `t = 1` without explicit
randomness blocks, and strict-PPT bitstring encodings are out of scope. For monotone-span-program
linear secret sharing over general access structures, see
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`. Uniform pushforward
lemmas are reused from `CslibFrontier/Probability/Uniform.lean`.

## Main definitions

* `Cslib.Crypto.Primitives.AllOrNothing.Input`: named bundle of `k` message blocks and `r`
  randomness blocks.
* `Cslib.Crypto.Primitives.AllOrNothing.transform`: linear `(k, r)`-AONT encoder
  `M *ᵥ Fin.append m rVec`.
* `Cslib.Crypto.Primitives.AllOrNothing.invertWith`: computable decoder using an explicit inverse
  matrix `MInv`.
* `Cslib.Crypto.Primitives.AllOrNothing.invert`: canonical decoder using `M⁻¹`.
* `Cslib.Crypto.Primitives.AllOrNothing.observedDist`: output distribution on a subset `O` under
  uniform randomness `rVec : Fin r → F`.
* `Cslib.Crypto.Primitives.AllOrNothing.puncture`: output vector omitting a single coordinate `j₀`.
* `Cslib.Crypto.Primitives.AllOrNothing.recoverCoord`: deterministic linear coordinate extractor
  from the `s - 1` outputs omitting `j₀`.
* `Cslib.Crypto.Primitives.AllOrNothing.IsLinearOneAONT`: semantic `1`-AONT secrecy predicate via
  `Cslib.Probability.PMF.IndepUniform`.
* `Cslib.Crypto.Primitives.AllOrNothing.stinsonMatrix`: the `s × s` matrix `J - I`.
* `Cslib.Crypto.Primitives.AllOrNothing.stinsonInv`: explicit inverse `((s : F) - 1)⁻¹ • J - I`.
* `Cslib.Crypto.Primitives.AllOrNothing.revVandermonde`: column-reversed Vandermonde matrix built
  from `Matrix.vandermonde`.

## Main results

* `Cslib.Crypto.Primitives.AllOrNothing.invertWith_transform`,
  `Cslib.Crypto.Primitives.AllOrNothing.transform_invertWith`: round-trip correctness for an
  explicit inverse matrix.
* `Cslib.Crypto.Primitives.AllOrNothing.invert_transform`,
  `Cslib.Crypto.Primitives.AllOrNothing.transform_bijective`: invertibility and bijectivity when
  `IsUnit M.det`.
* `Cslib.Crypto.Primitives.AllOrNothing.observedDist_eq_uniform`,
  `Cslib.Crypto.Primitives.AllOrNothing.observedDist_eq_uniform_of_exists_unit_submatrix`:
  exact uniformity (and message independence) of observed output blocks.
* `Cslib.Crypto.Primitives.AllOrNothing.recoverCoord_puncture_eq`: deterministic leakage of `x i`
  when `MInv i j₀ = 0`.
* `Cslib.Crypto.Primitives.AllOrNothing.map_puncture_coord_eq_uniform`: joint uniformity of
  `(puncture j₀ (M *ᵥ x), x i)` when `M⁻¹ i j₀ ≠ 0`.
* `Cslib.Crypto.Primitives.AllOrNothing.indepUniform_puncture_coord_iff`,
  `Cslib.Crypto.Primitives.AllOrNothing.isLinearOneAONT_iff`: Stinson's exact nonzero-inverse
  characterization of linear `1`-AONTs.
* `Cslib.Crypto.Primitives.AllOrNothing.stinsonInv_mul_stinsonMatrix`,
  `Cslib.Crypto.Primitives.AllOrNothing.stinsonMatrix_mul_stinsonInv`,
  `Cslib.Crypto.Primitives.AllOrNothing.isUnit_det_stinsonMatrix`,
  `Cslib.Crypto.Primitives.AllOrNothing.stinsonMatrix_inv_eq`,
  `Cslib.Crypto.Primitives.AllOrNothing.isLinearOneAONT_stinsonMatrix_iff`: invertibility and exact
  `1`-AONT characterization of the Stinson `(J - I)` family.
* `Cslib.Crypto.Primitives.AllOrNothing.isUnit_det_revVandermonde`,
  `Cslib.Crypto.Primitives.AllOrNothing.revVandermonde_observedDist_eq_uniform`: invertibility and
  exact `r`-block secrecy of the reversed-Vandermonde `(k, r)`-AONT family.

## References

* Ronald L. Rivest, *All-or-Nothing Encryption and the Package Transform*, FSE 1997.
* Douglas R. Stinson, *Something About All or Nothing (Transforms)*, Designs, Codes and
  Cryptography, 2001.
-/

public section

namespace Cslib.Crypto.Primitives.AllOrNothing

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators Matrix

/-- Message and auxiliary randomness blocks passed to a linear `(k, r)`-AONT over `F`. -/
@[ext]
structure Input (F : Type*) (k r : ℕ) where
  /-- The `k` message blocks. -/
  msg : Fin k → F
  /-- The `r` auxiliary randomness blocks. -/
  rand : Fin r → F

/-- Decidable equality on `Input F k r` inherited from decidable equality on `F`. -/
instance instDecidableEqInput {F : Type*} [DecidableEq F] {k r : ℕ} :
    DecidableEq (Input F k r)
  | ⟨m₁, r₁⟩, ⟨m₂, r₂⟩ =>
    if hm : m₁ = m₂ then
      if hr : r₁ = r₂ then
        isTrue (by subst hm; subst hr; rfl)
      else
        isFalse (fun h => hr (congrArg Input.rand h))
    else
      isFalse (fun h => hm (congrArg Input.msg h))

section RandomizedLinear

/-- Encode message `m` and randomness `rVec` with a `(k + r) × (k + r)` linear matrix `M`. -/
@[expose] def transform {F : Type*} [Semiring F] {k r : ℕ}
    (M : Matrix (Fin (k + r)) (Fin (k + r)) F) (m : Fin k → F) (rVec : Fin r → F) :
    Fin (k + r) → F :=
  M *ᵥ Fin.append m rVec

/-- Computable decoder splitting `MInv *ᵥ y` into message and randomness blocks. -/
@[expose] def invertWith {F : Type*} [Semiring F] {k r : ℕ}
    (MInv : Matrix (Fin (k + r)) (Fin (k + r)) F) (y : Fin (k + r) → F) : Input F k r where
  msg i := (MInv *ᵥ y) (Fin.castAdd r i)
  rand j := (MInv *ᵥ y) (Fin.natAdd k j)

/-- Canonical decoder splitting `M⁻¹ *ᵥ y` into message and randomness blocks. -/
@[expose] noncomputable def invert {F : Type*} [CommRing F] {k r : ℕ}
    (M : Matrix (Fin (k + r)) (Fin (k + r)) F) (y : Fin (k + r) → F) : Input F k r :=
  invertWith M⁻¹ y

/-- Applying `invertWith MInv` after `transform M` recovers `⟨m, rVec⟩` whenever `MInv * M = 1`. -/
theorem invertWith_transform {F : Type*} [Semiring F] {k r : ℕ}
    {M MInv : Matrix (Fin (k + r)) (Fin (k + r)) F} (hinv : MInv * M = 1)
    (m : Fin k → F) (rVec : Fin r → F) :
    invertWith MInv (transform M m rVec) = ⟨m, rVec⟩ := by
  ext i <;>
    simp only [invertWith, transform, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Fin.append_left, Fin.append_right]

/-- Applying `transform M` after `invertWith MInv` recovers `y` whenever `M * MInv = 1`. -/
theorem transform_invertWith {F : Type*} [Semiring F] {k r : ℕ}
    {M MInv : Matrix (Fin (k + r)) (Fin (k + r)) F} (hinv : M * MInv = 1)
    (y : Fin (k + r) → F) :
    transform M (invertWith MInv y).msg (invertWith MInv y).rand = y := by
  have happ : Fin.append (invertWith MInv y).msg (invertWith MInv y).rand = MInv *ᵥ y := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.append_left, invertWith]
    · simp only [Fin.append_right, invertWith]
  rw [transform, happ, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Applying `invert M` after `transform M` recovers `⟨m, rVec⟩` whenever `IsUnit M.det`. -/
theorem invert_transform {F : Type*} [CommRing F] {k r : ℕ}
    {M : Matrix (Fin (k + r)) (Fin (k + r)) F} (hdet : IsUnit M.det)
    (m : Fin k → F) (rVec : Fin r → F) :
    invert M (transform M m rVec) = ⟨m, rVec⟩ :=
  invertWith_transform (Matrix.nonsing_inv_mul M hdet) m rVec

/-- Whenever `IsUnit M.det`, the `(k, r)`-AONT encoder is a bijection
`Input F k r → (Fin (k + r) → F)`. -/
theorem transform_bijective {F : Type*} [CommRing F] {k r : ℕ}
    {M : Matrix (Fin (k + r)) (Fin (k + r)) F} (hdet : IsUnit M.det) :
    Function.Bijective (fun inp : Input F k r => transform M inp.msg inp.rand) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨invert M, fun ⟨m, rVec⟩ => invert_transform hdet m rVec,
      fun y => transform_invertWith (Matrix.mul_nonsing_inv M hdet) y⟩

/-- Distribution of the output blocks indexed by `O` when `rVec : Fin r → F` is sampled uniformly
for a fixed message `m : Fin k → F`. -/
@[expose] noncomputable def observedDist {F : Type*} [Semiring F] [Fintype F] {k r : ℕ}
    (M : Matrix (Fin (k + r)) (Fin (k + r)) F) (O : Finset (Fin (k + r))) (m : Fin k → F) :
    PMF (O → F) :=
  (PMF.uniformOfFintype (Fin r → F)).map (fun rVec i => transform M m rVec i.val)

private theorem transform_eq_msg_add_rand {F : Type*} [Semiring F] {k r : ℕ}
    (M : Matrix (Fin (k + r)) (Fin (k + r)) F) (m : Fin k → F) (rVec : Fin r → F)
    (i : Fin (k + r)) :
    transform M m rVec i =
      (M.submatrix id (Fin.castAdd r) *ᵥ m) i + (M.submatrix id (Fin.natAdd k) *ᵥ rVec) i := by
  simp only [transform, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- If the randomness submatrix `M.submatrix Subtype.val (Fin.natAdd k)` has surjective `mulVec`,
then for every message `m` the observed output distribution on `O` is exact
`PMF.uniformOfFintype (O → F)` (hence independent of `m`). -/
theorem observedDist_eq_uniform {F : Type*} [CommRing F] [Fintype F] {k r : ℕ}
    {M : Matrix (Fin (k + r)) (Fin (k + r)) F} {O : Finset (Fin (k + r))}
    (hsurj : Function.Surjective (M.submatrix (fun i : O => i.val) (Fin.natAdd k)).mulVec)
    (m : Fin k → F) :
    observedDist M O m = PMF.uniformOfFintype (O → F) := by
  have hcomp : (fun rVec (i : O) => transform M m rVec i.val) =
      (fun v => (fun i : O => (M.submatrix id (Fin.castAdd r) *ᵥ m) i.val) + v) ∘
        (M.submatrix (fun i : O => i.val) (Fin.natAdd k)).mulVecLin.toAddMonoidHom := by
    funext rVec i
    exact transform_eq_msg_add_rand M m rVec i.val
  rw [observedDist, hcomp, ← PMF.map_comp,
    uniformOfFintype_map_addHom _ hsurj, uniformOfFintype_map_add_left]

/-- If `O` is covered by `r` output rows `f : Fin r → Fin (k + r)` whose `r × r` randomness
submatrix has unit determinant, then `observedDist M O m` is exact `PMF.uniformOfFintype (O → F)`
for every message `m`. -/
theorem observedDist_eq_uniform_of_exists_unit_submatrix {F : Type*} [CommRing F]
    [Fintype F] {k r : ℕ} {M : Matrix (Fin (k + r)) (Fin (k + r)) F} {O : Finset (Fin (k + r))}
    (f : Fin r → Fin (k + r)) (hcover : ∀ i ∈ O, ∃ b, f b = i)
    (hdet : IsUnit (M.submatrix f (Fin.natAdd k)).det) (m : Fin k → F) :
    observedDist M O m = PMF.uniformOfFintype (O → F) := by
  classical
  refine observedDist_eq_uniform (fun v => ?_) m
  refine ⟨(M.submatrix f (Fin.natAdd k))⁻¹ *ᵥ
      (fun b => if h : f b ∈ O then v ⟨f b, h⟩ else 0), ?_⟩
  funext ⟨i, hi⟩
  obtain ⟨b, rfl⟩ := hcover i hi
  have hmul : (M.submatrix f (Fin.natAdd k) *ᵥ
      ((M.submatrix f (Fin.natAdd k))⁻¹ *ᵥ
        (fun c => if h : f c ∈ O then v ⟨f c, h⟩ else 0))) b = v ⟨f b, hi⟩ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    simp only [hi, ↓reduceDIte]
  exact hmul

end RandomizedLinear

section LinearOneAONT

/-- Output vector `y : Fin s → F` with coordinate `j₀` removed. -/
@[expose] def puncture {F : Type*} {s : ℕ} (j₀ : Fin s) (y : Fin s → F) :
    {j : Fin s // j ≠ j₀} → F :=
  fun j => y j.val

/-- Deterministic linear extractor for input coordinate `i` from the `s - 1` outputs omitting
`j₀`, using row `i` of `MInv`. -/
@[expose] def recoverCoord {F : Type*} [Semiring F] {s : ℕ}
    (MInv : Matrix (Fin s) (Fin s) F) (i j₀ : Fin s) (v : {j : Fin s // j ≠ j₀} → F) : F :=
  ∑ j : {j : Fin s // j ≠ j₀}, MInv i j.val * v j

/-- Semantic linear `1`-AONT secrecy: under a uniform input `x : Fin s → F`, every single input
coordinate `x i` is uniform and statistically independent of the `s - 1` outputs omitting any
single coordinate `j₀`. -/
@[expose] def IsLinearOneAONT {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) F) : Prop :=
  ∀ i j₀ : Fin s,
    IndepUniform (PMF.uniformOfFintype (Fin s → F)) (fun x => puncture j₀ (M *ᵥ x)) (fun x => x i)

private theorem mulVec_apply_eq_recoverCoord_add {F : Type*} [Semiring F] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) F) (i j₀ : Fin s) (y : Fin s → F) :
    (A *ᵥ y) i = recoverCoord A i j₀ (puncture j₀ y) + A i j₀ * y j₀ := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase j₀)
    (fun j => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
    (fun j => A i j * y j)

/-- Deterministic leakage converse: if `MInv * M = 1` and `MInv i j₀ = 0`, then `recoverCoord`
recovers `x i` exactly from the `s - 1` outputs omitting `j₀` for every input `x`. -/
theorem recoverCoord_puncture_eq {F : Type*} [Semiring F] {s : ℕ}
    {M MInv : Matrix (Fin s) (Fin s) F} (hinv : MInv * M = 1) {i j₀ : Fin s}
    (hzero : MInv i j₀ = 0) (x : Fin s → F) :
    recoverCoord MInv i j₀ (puncture j₀ (M *ᵥ x)) = x i := by
  have h := mulVec_apply_eq_recoverCoord_add MInv i j₀ (M *ᵥ x)
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, hzero, zero_mul, add_zero] at h
  exact h.symm

private noncomputable def punctureCoordEquiv {F : Type*} [Field F] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) F} (hdet : IsUnit M.det) {i j₀ : Fin s}
    (hinv : M⁻¹ i j₀ ≠ 0) :
    (Fin s → F) ≃ ({j : Fin s // j ≠ j₀} → F) × F where
  toFun x := (puncture j₀ (M *ᵥ x), x i)
  invFun
    | (v, a) =>
      M⁻¹ *ᵥ fun j => if h : j = j₀ then (M⁻¹ i j₀)⁻¹ * (a - recoverCoord M⁻¹ i j₀ v) else v ⟨j, h⟩
  left_inv x := by
    have hcoord := mulVec_apply_eq_recoverCoord_add M⁻¹ i j₀ (M *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at hcoord
    have hy : (fun j => if h : j = j₀ then
        (M⁻¹ i j₀)⁻¹ * (x i - recoverCoord M⁻¹ i j₀ (puncture j₀ (M *ᵥ x)))
        else puncture j₀ (M *ᵥ x) ⟨j, h⟩) = M *ᵥ x := by
      funext j
      by_cases h : j = j₀
      · subst h
        simp only [↓reduceDIte]
        rw [hcoord, add_sub_cancel_left, inv_mul_cancel_left₀ hinv]
      · simp only [h, ↓reduceDIte, puncture]
    dsimp only
    rw [hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  right_inv
    | (v, a) => by
      dsimp only
      apply Prod.ext
      · funext ⟨j, hj⟩
        dsimp only [puncture]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
        simp only [hj, ↓reduceDIte]
      · dsimp only
        rw [mulVec_apply_eq_recoverCoord_add M⁻¹ i j₀]
        have hp : puncture j₀ (fun j => if h : j = j₀ then
            (M⁻¹ i j₀)⁻¹ * (a - recoverCoord M⁻¹ i j₀ v) else v ⟨j, h⟩) = v := by
          funext ⟨j, hj⟩
          simp only [puncture, hj, ↓reduceDIte]
        rw [hp]
        simp only [↓reduceDIte]
        rw [mul_inv_cancel_left₀ hinv, add_sub_cancel]

private noncomputable def mulVecEquiv {F : Type*} [CommRing F] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) F} (hdet : IsUnit M.det) : (Fin s → F) ≃ (Fin s → F) where
  toFun x := M *ᵥ x
  invFun y := M⁻¹ *ᵥ y
  left_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

/-- When `IsUnit M.det` and `M⁻¹ i j₀ ≠ 0`, the joint law of `(puncture j₀ (M *ᵥ x), x i)` under
uniform `x : Fin s → F` is exact `PMF.uniformOfFintype`. -/
theorem map_puncture_coord_eq_uniform {F : Type*} [Field F] [Fintype F] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) F} (hdet : IsUnit M.det) {i j₀ : Fin s}
    (hinv : M⁻¹ i j₀ ≠ 0) :
    (PMF.uniformOfFintype (Fin s → F)).map (fun x => (puncture j₀ (M *ᵥ x), x i)) =
      PMF.uniformOfFintype (({j : Fin s // j ≠ j₀} → F) × F) :=
  uniformOfFintype_map_equiv (punctureCoordEquiv hdet hinv)

/-- **Stinson's coordinate `1`-AONT criterion**: for an invertible `s × s` matrix `M` over a finite
field `F`, input coordinate `x i` is uniform and independent of the `s - 1` outputs omitting `j₀`
if and only if `M⁻¹ i j₀ ≠ 0`. -/
theorem indepUniform_puncture_coord_iff {F : Type*} [Field F] [Fintype F] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) F} (hdet : IsUnit M.det) (i j₀ : Fin s) :
    IndepUniform (PMF.uniformOfFintype (Fin s → F))
      (fun x => puncture j₀ (M *ᵥ x)) (fun x => x i) ↔ M⁻¹ i j₀ ≠ 0 := by
  constructor
  · intro hind hzero
    have hev := congrArg (fun p => p (0, (1 : F))) hind.map_pair_eq
    have hlhs : (PMF.uniformOfFintype (Fin s → F)).map
        (fun x => (puncture j₀ (M *ᵥ x), x i)) (0, (1 : F)) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : (0, (1 : F)) = (puncture j₀ (M *ᵥ x), x i)
      · obtain ⟨hp, hxi⟩ := Prod.mk.inj hx
        have hrec := recoverCoord_puncture_eq (Matrix.nonsing_inv_mul M hdet) hzero x
        simp only [← hp, recoverCoord, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hrec
        exact absurd (hrec.trans hxi.symm) zero_ne_one
      · simp only [hx, ↓reduceIte]
    have hmem : ((0 : {j : Fin s // j ≠ j₀} → F), (1 : F)) ∈
        (((PMF.uniformOfFintype (Fin s → F)).map (fun x => puncture j₀ (M *ᵥ x))).bind
          (fun v => (PMF.uniformOfFintype F).map (v, ·))).support := by
      rw [PMF.mem_support_bind_iff]
      refine ⟨0, ?_, ?_⟩
      · rw [PMF.mem_support_map_iff]
        exact ⟨0, PMF.mem_support_uniformOfFintype 0, by funext j; simp [puncture]⟩
      · rw [PMF.mem_support_map_iff]
        exact ⟨1, PMF.mem_support_uniformOfFintype 1, rfl⟩
    exact hmem (hev.symm.trans hlhs)
  · intro hinv
    refine ⟨?_⟩
    have hmarg : (PMF.uniformOfFintype (Fin s → F)).map (fun x => puncture j₀ (M *ᵥ x)) =
        PMF.uniformOfFintype ({j : Fin s // j ≠ j₀} → F) := by
      have hcomp : (fun x => puncture j₀ (M *ᵥ x)) =
          (fun y : Fin s → F => y ∘ Subtype.val) ∘ mulVecEquiv hdet := rfl
      rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv (mulVecEquiv hdet),
        uniformOfFintype_map_comp Subtype.val_injective]
    rw [map_puncture_coord_eq_uniform hdet hinv, hmarg, uniformOfFintype_prod]

/-- **Stinson's linear `1`-AONT theorem**: an invertible `s × s` matrix `M` over a finite field `F`
is a linear `1`-AONT if and only if every entry of `M⁻¹` is nonzero. -/
theorem isLinearOneAONT_iff {F : Type*} [Field F] [Fintype F] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) F} (hdet : IsUnit M.det) :
    IsLinearOneAONT M ↔ ∀ i j₀ : Fin s, M⁻¹ i j₀ ≠ 0 := by
  simp only [IsLinearOneAONT, indepUniform_puncture_coord_iff hdet]

end LinearOneAONT

section StinsonFamily

/-- Stinson's `s × s` matrix `J - I`, with `0` on the diagonal and `1` off the diagonal. -/
@[expose] def stinsonMatrix (F : Type*) [Ring F] (s : ℕ) : Matrix (Fin s) (Fin s) F :=
  Matrix.of (fun _ _ => (1 : F)) - 1

/-- Explicit inverse `((s : F) - 1)⁻¹ • J - I` of `stinsonMatrix F s` when `(s : F) - 1 ≠ 0`. -/
@[expose] def stinsonInv (F : Type*) [Field F] (s : ℕ) : Matrix (Fin s) (Fin s) F :=
  ((s : F) - 1)⁻¹ • Matrix.of (fun _ _ => (1 : F)) - 1

private theorem allOnes_mul_allOnes (F : Type*) [Semiring F] (s : ℕ) :
    Matrix.of (fun _ _ : Fin s => (1 : F)) * Matrix.of (fun _ _ : Fin s => (1 : F)) =
      (s : F) • Matrix.of (fun _ _ : Fin s => (1 : F)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]

/-- Left inverse identity `stinsonInv F s * stinsonMatrix F s = 1` whenever `(s : F) - 1 ≠ 0`. -/
theorem stinsonInv_mul_stinsonMatrix {F : Type*} [Field F] {s : ℕ} (hs1 : (s : F) - 1 ≠ 0) :
    stinsonInv F s * stinsonMatrix F s = 1 := by
  rw [stinsonInv, stinsonMatrix, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, allOnes_mul_allOnes,
    smul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hcoeff : ((s : F) - 1)⁻¹ * (s : F) - ((s : F) - 1)⁻¹ - 1 = 0 := by
    calc ((s : F) - 1)⁻¹ * (s : F) - ((s : F) - 1)⁻¹ - 1
        = ((s : F) - 1)⁻¹ * ((s : F) - 1) - 1 := by ring
      _ = 1 - 1 := by rw [inv_mul_cancel₀ hs1]
      _ = 0 := sub_self 1
  calc ((s : F) - 1)⁻¹ * (s : F) - ((s : F) - 1)⁻¹ - (1 - (1 : Matrix (Fin s) (Fin s) F) i j)
      = (((s : F) - 1)⁻¹ * (s : F) - ((s : F) - 1)⁻¹ - 1) +
          (1 : Matrix (Fin s) (Fin s) F) i j := by ring
    _ = (1 : Matrix (Fin s) (Fin s) F) i j := by rw [hcoeff, zero_add]

/-- Right inverse identity `stinsonMatrix F s * stinsonInv F s = 1` whenever `(s : F) - 1 ≠ 0`. -/
theorem stinsonMatrix_mul_stinsonInv {F : Type*} [Field F] {s : ℕ} (hs1 : (s : F) - 1 ≠ 0) :
    stinsonMatrix F s * stinsonInv F s = 1 := by
  have hcomm : stinsonMatrix F s * stinsonInv F s = stinsonInv F s * stinsonMatrix F s := by
    simp only [stinsonMatrix, stinsonInv, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  exact hcomm.trans (stinsonInv_mul_stinsonMatrix hs1)

/-- `stinsonMatrix F s` is invertible whenever `(s : F) - 1 ≠ 0`. -/
theorem isUnit_det_stinsonMatrix {F : Type*} [Field F] {s : ℕ} (hs1 : (s : F) - 1 ≠ 0) :
    IsUnit (stinsonMatrix F s).det :=
  Matrix.isUnit_det_of_left_inverse (stinsonInv_mul_stinsonMatrix hs1)

/-- The matrix inverse `(stinsonMatrix F s)⁻¹` equals `stinsonInv F s` when `(s : F) - 1 ≠ 0`. -/
theorem stinsonMatrix_inv_eq {F : Type*} [Field F] {s : ℕ} (hs1 : (s : F) - 1 ≠ 0) :
    (stinsonMatrix F s)⁻¹ = stinsonInv F s :=
  Matrix.inv_eq_right_inv (stinsonMatrix_mul_stinsonInv hs1)

/-- Exact `1`-AONT characterization for Stinson's `(J - I)` family: for `0 < s` and
`(s : F) - 1 ≠ 0`, `stinsonMatrix F s` is a linear `1`-AONT if and only if `(s : F) - 2 ≠ 0`. -/
theorem isLinearOneAONT_stinsonMatrix_iff {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (hs : 0 < s) (hs1 : (s : F) - 1 ≠ 0) :
    IsLinearOneAONT (stinsonMatrix F s) ↔ (s : F) - 2 ≠ 0 := by
  have hdiag : ((s : F) - 1)⁻¹ - 1 ≠ 0 ↔ (s : F) - 2 ≠ 0 := by
    have hmul : ((s : F) - 1) * (((s : F) - 1)⁻¹ - 1) = -((s : F) - 2) := by
      rw [mul_sub, mul_inv_cancel₀ hs1, mul_one]
      ring
    constructor
    · intro h h2
      have hz := mul_ne_zero hs1 h
      rw [hmul, h2, neg_zero] at hz
      exact hz rfl
    · intro h2 h
      rw [h, mul_zero] at hmul
      exact h2 (neg_eq_zero.mp hmul.symm)
  rw [isLinearOneAONT_iff (isUnit_det_stinsonMatrix hs1), stinsonMatrix_inv_eq hs1]
  constructor
  · intro hall
    have h0 := hall ⟨0, hs⟩ ⟨0, hs⟩
    simp only [stinsonInv, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_one, Matrix.one_apply_eq] at h0
    exact hdiag.mp h0
  · intro h2 i j
    by_cases hij : i = j
    · subst hij
      simpa only [stinsonInv, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one, Matrix.one_apply_eq] using hdiag.mpr h2
    · simpa only [stinsonInv, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one, Matrix.one_apply_ne hij, sub_zero] using inv_ne_zero hs1

end StinsonFamily

section VandermondeFamily

/-- Column-reversed Vandermonde matrix with entry `(i, j) ↦ (α i) ^ (Fin.rev j).val`, placing the
lowest-degree powers `r - 1, …, 0` in the last `r` columns of a `(k + r) × (k + r)` matrix. -/
@[expose] def revVandermonde {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) :
    Matrix (Fin n) (Fin n) F :=
  (Matrix.vandermonde α).submatrix id Fin.rev

/-- `revVandermonde α` is invertible over any field whenever the evaluation points `α` are
pairwise distinct. -/
theorem isUnit_det_revVandermonde {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) : IsUnit (revVandermonde α).det := by
  have hsub : revVandermonde α = (Matrix.vandermonde α).submatrix id Fin.revPerm := rfl
  rw [hsub, Matrix.det_permute', isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  exact ((Equiv.Perm.sign Fin.revPerm).map (Int.castRingHom F).toMonoidHom).isUnit.ne_zero

private theorem revVandermonde_submatrix_natAdd {F : Type*} [CommRing F] {k r : ℕ}
    (α : Fin (k + r) → F) (f : Fin r → Fin (k + r)) :
    (revVandermonde α).submatrix f (Fin.natAdd k) = revVandermonde (α ∘ f) := by
  ext a b
  simp only [revVandermonde, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply,
    Function.comp_apply]
  congr 1
  simp only [Fin.val_rev, Fin.val_natAdd]
  omega

/-- **Reversed-Vandermonde `(k, r)`-AONT secrecy**: for pairwise distinct evaluation points
`α : Fin (k + r) → F` over a finite field `F` (requiring only `|F| ≥ k + r`), observing any subset
`O` of at most `r` output blocks yields the exact uniform distribution
`PMF.uniformOfFintype (O → F)`, independent of the message `m : Fin k → F`. -/
theorem revVandermonde_observedDist_eq_uniform {F : Type*} [Field F] [Fintype F] {k r : ℕ}
    {α : Fin (k + r) → F} (hα : Function.Injective α) {O : Finset (Fin (k + r))}
    (hcard : O.card ≤ r) (m : Fin k → F) :
    observedDist (revVandermonde α) O m = PMF.uniformOfFintype (O → F) := by
  have hle : r ≤ Fintype.card (Fin (k + r)) := by
    simp only [Fintype.card_fin]
    exact Nat.le_add_left r k
  obtain ⟨O', hsub, hO'card⟩ := Finset.exists_superset_card_eq hcard hle
  have heq : Fintype.card (Fin r) = Fintype.card O' := by
    rw [Fintype.card_fin, Fintype.card_coe, hO'card]
  have e : Fin r ≃ O' := Fintype.equivOfCardEq heq
  have hf_inj : Function.Injective (fun b : Fin r => (e b).val) :=
    Subtype.val_injective.comp e.injective
  have hdet : IsUnit ((revVandermonde α).submatrix (fun b : Fin r => (e b).val)
      (Fin.natAdd k)).det := by
    rw [revVandermonde_submatrix_natAdd]
    exact isUnit_det_revVandermonde (hα.comp hf_inj)
  refine observedDist_eq_uniform_of_exists_unit_submatrix (fun b : Fin r => (e b).val)
    (fun i hi => ⟨e.symm ⟨i, hsub hi⟩, ?_⟩) hdet m
  simp only [Equiv.apply_symm_apply]

end VandermondeFamily

end Cslib.Crypto.Primitives.AllOrNothing
