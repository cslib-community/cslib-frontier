/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingEPR
import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingLinearity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.Quantum.PauliTwirl

/-! # Two-player linearity game and Pauli-braiding boundary checks

* Completeness for 2-bit linear functions and coinciding-query regression (`constTrue` wins `2/3`).
* Sorted-order and identical-visible-query checks for `symmetricLinearityGame`.
* Projective visible-pair strategy whose averaged point measurement is a non-projective POVM.
* Mixed Z-tie strategy showing strict inequality `< 4 * prob` for decoded observables.
* Width-one computational state `|00⟩`: EPR leakage `1/2`, X disagreement `1`, Z disagreement `0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearityGame

open Cslib Cslib.PCP Cslib.Quantum Finset Matrix
open scoped BigOperators Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

-- Completeness for two-bit linear functions, coinciding queries at `a = b = 0`, and
-- `symmetricLinearityGame` sorting / role-swap / identical-query acceptance boundaries.
example : ∀ s a b : Fin 2 → Bool, ∀ k : Fin 3,
    s ⬝ᵥ linearityQuery k a b = linearityCheck k (s ⬝ᵥ a, s ⬝ᵥ b) := by
  decide

example :
    let G := linearityGame (Fin 1)
    G.query (0, 0, 0) = G.query (1, 0, 0) ∧
      G.query (0, 0, 0) = G.query (2, 0, 0) ∧
      G.accepts (0, 0, 0) true (true, true) ∧
      G.accepts (1, 0, 0) true (true, true) ∧
      ¬ G.accepts (2, 0, 0) true (true, true) := by
  decide

example :
    let G := symmetricLinearityGame 2
    let high : Fin 2 → Bool := fun i => decide (i = 0)
    let low : Fin 2 → Bool := fun i => decide (i = 1)
    let dummy : Fin 2 → Bool := fun _ => false
    let seed : SymmetricLinearitySeed 2 :=
      { swapRoles := false, check := 0, first := high, second := low, dummy := dummy }
    let swapped := { seed with swapRoles := true }
    G.query seed = ((low, high), (dummy, high)) ∧
      G.query swapped = ((dummy, high), (low, high)) ∧
      G.accepts seed (false, true) (true, true) ∧
      G.accepts swapped (true, true) (false, true) ∧
      ¬ G.accepts seed (false, true) (true, false) := by
  decide

example :
    let G := symmetricLinearityGame 1
    let zero : Fin 1 → Bool := fun _ => false
    G.query ⟨false, 0, zero, zero, zero⟩ = G.query ⟨false, 2, zero, zero, zero⟩ ∧
      G.accepts ⟨false, 0, zero, zero, zero⟩ (true, true) (true, true) ∧
      ¬ G.accepts ⟨false, 2, zero, zero, zero⟩ (true, true) (true, true) := by
  decide

private noncomputable def constTrue (φ : AlgState (Matrix (Fin 1) (Fin 1) ℂ)) :
    CommutingStrategy (Fin 1 → Bool) ((Fin 1 → Bool) × (Fin 1 → Bool)) Bool (Bool × Bool)
      (Matrix (Fin 1) (Fin 1) ℂ) where
  state := φ
  alice _ := Measurement.const true
  bob _ := Measurement.const (true, true)
  commute _ _ a b := by
    simp only [Measurement.const]
    split_ifs <;> simp [Commute, SemiconjBy]

/-- The constant all-true strategy wins the seeded linearity game with probability `2/3`. -/
example (φ : AlgState (Matrix (Fin 1) (Fin 1) ℂ)) :
    (linearityGame (Fin 1)).commutingWinProb (constTrue φ) = 2 / 3 := by
  rw [commutingWinProb_linearityGame]
  simp only [CommutingStrategy.linearityTestProb, CommutingStrategy.prob, constTrue,
    Measurement.const, Fintype.sum_bool, Fintype.sum_prod_type, linearityCheck]
  simp [Fintype.expect_eq_sum_div_card, φ.map_one]
  norm_cast

private abbrev String₁ := Fin 1 → Bool

private def dummyAnswer (q : String₁ × String₁) : Bool × Bool :=
  let bit := decide (q.1 ≠ q.2)
  (bit, bit)

private noncomputable def dummyDependent (φ : AlgState (Matrix (Fin 1) (Fin 1) ℂ)) :
    CommutingStrategy (String₁ × String₁) (String₁ × String₁)
      (Bool × Bool) (Bool × Bool) (Matrix (Fin 1) (Fin 1) ℂ) where
  state := φ
  alice q := Measurement.const (dummyAnswer q)
  bob q := Measurement.const (dummyAnswer q)
  commute _ _ a b := by
    simp only [Measurement.const]
    split_ifs <;> simp [Commute, SemiconjBy]

/-- Projective visible-pair measurements can average to a non-projective point POVM. -/
example (φ : AlgState (Matrix (Fin 1) (Fin 1) ℂ)) :
    let S := dummyDependent φ
    (∀ q, (S.alice q).IsProjective ∧ (S.bob q).IsProjective) ∧
      ¬ (S.asymmetricLinearity.alice 0).IsProjective := by
  intro S
  refine ⟨fun q => ⟨Measurement.isProjective_const _, Measurement.isProjective_const _⟩, ?_⟩
  have hobs : (S.asymmetricLinearity.alice 0).observable = 0 := by
    rw [CommutingStrategy.observable_asymmetricLinearity]
    simp only [Cslib.BitString.lexSwap_zero_left, Bool.cond_false, id_eq]
    let O (d : String₁) := ((S.alice (0, d)).map Prod.fst).observable
    change (𝔼 d, O d) = 0
    have he := Fintype.expect_equiv (Equiv.funUnique (Fin 1) Bool) O
      (fun b => O (fun _ => b)) (fun d => congrArg O (funext fun i =>
        congrArg d (Subsingleton.elim i default)))
    have hfalse : dummyAnswer (0, fun _ => false) = (false, false) := by decide
    have htrue : dummyAnswer (0, fun _ => true) = (true, true) := by decide
    rw [he, Finset.expect, Fintype.sum_bool]
    simp [O, S, dummyDependent, hfalse, htrue, Measurement.observable, Measurement.map_effect,
      Measurement.const]
  intro h
  have hsquare := Measurement.observable_mul_self h
  rw [hobs, zero_mul] at hsquare
  exact zero_ne_one hsquare

private abbrev BraidingAnswer := (Bool × Bool) ⊕ Bool

private noncomputable def mixedTie : Measurement BraidingAnswer (Matrix (Fin 1) (Fin 1) ℂ) :=
  Measurement.average fun b : Bool => Measurement.const (.inl (false, b))

/-- On a mixed Z-tie measurement, the decoded-observable squared distance is strictly below
`4` times the mismatch probability. -/
example (φ : AlgState (Matrix (Fin 1) (Fin 1) ℂ)) :
    let f : BraidingAnswer → Bool := Sum.elim Prod.fst fun _ => false
    let g : BraidingAnswer → Bool := Sum.elim Prod.snd fun _ => false
    φ.norm ((mixedTie.map f).observable - (mixedTie.map g).observable) ^ 2 <
      4 * (mixedTie.map (fun a => f a ^^ g a)).prob φ true := by
  intro f g
  have ht : ({x ∈ ({true, false} : Finset Bool) | x = true}).card = 1 := by decide
  have hf : ({x ∈ ({true, false} : Finset Bool) | x = false}).card = 1 := by decide
  have hfirst : (mixedTie.map f).observable = 1 := by
    simp only [Measurement.observable, Measurement.map_effect, sum_filter]
    norm_num [mixedTie, Measurement.average, Measurement.const, f, Finset.expect,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, ht, hf,
      ← NNRat.cast_smul_eq_nnqsmul ℂ, Algebra.smul_def]
    rw [← map_add, show (1 : ℂ) / 2 + 1 / 2 = 1 by norm_num, map_one]
  have hsecond : (mixedTie.map g).observable = 0 := by
    simp only [Measurement.observable, Measurement.map_effect, sum_filter]
    norm_num [mixedTie, Measurement.average, Measurement.const, g, Finset.expect,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, ht, hf,
      ← NNRat.cast_smul_eq_nnqsmul ℂ, Algebra.smul_def]
  have hprob : (mixedTie.map (fun a => f a ^^ g a)).prob φ true = 1 / 2 := by
    simp only [Measurement.prob, Measurement.map_effect, sum_filter]
    norm_num [mixedTie, Measurement.average, Measurement.const, f, g, Finset.expect,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, AlgState.map_one, ht,
      ← NNRat.cast_smul_eq_nnqsmul ℂ]
  rw [hfirst, hsecond, hprob, sub_zero, φ.norm_sq]
  norm_num [φ.map_one]

/-- On the width-one computational state `|00⟩`, the EPR leakage is `1/2`, paired X disagreement is
`1`, and paired Z disagreement is `0`. -/
example :
    let p : (Fin 1 → Bool) × (Fin 1 → Bool) := (0, 0)
    let φ := AlgState.vector (ket p) (norm_ket p)
    (φ.norm (pureState (maxEntangled (Fin 1 → Bool)) - 1) ^ 2 = 1 / 2) ∧
    ((𝔼 x, φ.norm (kroneckerOne (pauliXPow x) - oneKronecker (pauliXPow x)) ^ 2) = 1) ∧
    ((𝔼 z, φ.norm (kroneckerOne (pauliZPow z) - oneKronecker (pauliZPow z)) ^ 2) = 0) := by
  intro p φ
  have hentry (M : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool))
      ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ) : φ M = M p p := by
    have hk : (ket p).ofLp = Pi.single p (1 : ℂ) := by ext q; simp [Pi.single_apply]
    change AlgState.vector (ket p) (norm_ket p) M = M p p
    rw [AlgState.vector_apply, hk, Pi.star_single, star_one, single_dotProduct,
      one_mul, mulVec_single_one]
    rfl
  have hpair (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (hM : IsSelfAdjoint M)
      (hM2 : M * M = 1) :
      φ.norm (kroneckerOne M - oneKronecker M) ^ 2 = 2 - 2 * (M 0 0 * M 0 0).re := by
    rw [φ.norm_sub_sq_eq_of_mul_self
      (hM.map kroneckerOne) (hM.map oneKronecker)
      (by rw [← map_mul, hM2, map_one]) (by rw [← map_mul, hM2, map_one]),
      kroneckerOne_apply, oneKronecker_apply, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, hentry]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sub_eprProjector_sq_eq, map_sub, φ.map_one, Complex.sub_re, Complex.one_re, hentry]
    change 1 - (pureState (maxEntangled (Fin 1 → Bool)) ((0, 0)) ((0, 0))).re = _
    simp only [pureState_apply, maxEntangled_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, pow_one, Nat.cast_ofNat, ite_true, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.ofReal_re]
    norm_num
  · have hx (x : Fin 1 → Bool) :
        φ.norm (kroneckerOne (pauliXPow x) - oneKronecker (pauliXPow x)) ^ 2 =
          if x = 0 then 0 else (2 : ℝ) := by
      rw [hpair _ (pauliXPow_isHermitian x).isSelfAdjoint (pauliXPow_mul_self x),
        pauliXPow_apply, zero_add]
      by_cases h : x = 0 <;> simp [h, eq_comm]
    simp only [hx]
    erw [Fintype.expect_unique_bool (fun x : Fin 1 → Bool => if x = 0 then 0 else (2 : ℝ))]
    have hz : (fun _ : Fin 1 => false) = 0 := rfl
    have ho : (fun _ : Fin 1 => true) ≠ 0 := fun h => Bool.false_ne_true (congrFun h 0).symm
    norm_num [hz, ho]
  · have hz (z : Fin 1 → Bool) :
        φ.norm (kroneckerOne (pauliZPow z) - oneKronecker (pauliZPow z)) ^ 2 = 0 := by
      rw [hpair _ (pauliZPow_isHermitian z).isSelfAdjoint (pauliZPow_mul_self z)]
      norm_num [pauliZPow_apply, dotProduct_zero, BitString.signVal,
        show (0 : Bool) = false from rfl]
    simp only [hz, Fintype.expect_const]

end CslibFrontierTests.LinearityGame
