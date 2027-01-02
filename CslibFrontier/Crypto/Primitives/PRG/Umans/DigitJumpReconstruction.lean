/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.Umans.InterleavedStep
public import Mathlib.Data.Nat.ModEq

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Umans digit-jump reconstruction for `q`-ary PRG unpredictability (Sections 6.3-6.4)

Intermediate reconstruction infrastructure for Umans's optimal-seed PRG pipeline, formalizing the
base-`q` digit-jumping reconstruction circuit and `q^d`-ary list-unpredictability reduction of
[Umans2003, Sections 6.3-6.4, pp. 21-23]. Composing `isQaryPRG_umansQaryPRGBits_of_addEquiv` with
`CslibFrontier.Crypto.Primitives.PRG.Umans.QaryToBinary` and
`CslibFrontier.Crypto.Primitives.PRG.Umans.PolyTimeEval` to obtain the final binary PRG theorem
remains a downstream step.

## Main definitions

* `Cslib.Crypto.PRG.Umans.jumpDigit`, `Cslib.Crypto.PRG.Umans.jumpIndex`,
  `Cslib.Crypto.PRG.Umans.stageLevel`: base-`q` digit-jump exponent recurrence modulo `q ^ d - 1`
  and Frobenius stage levels.
* `Cslib.Crypto.PRG.Umans.tableTupleBits`: fixed-width encoding of unrolled `(C₁, C₂)` polynomial
  tuple tables.
* `Cslib.Crypto.PRG.Umans.DigitAdvice`, `Cslib.Crypto.PRG.Umans.encDigitAdvice`,
  `Cslib.Crypto.PRG.Umans.extractDigitsWord`: executable polynomial-time Stage 0 base-`q` digit
  extraction.
* `Cslib.Crypto.PRG.Umans.JumpAdvice`, `Cslib.Crypto.PRG.Umans.encJumpAdvice`,
  `Cslib.Crypto.PRG.Umans.jumpSelectWord`: executable polynomial-time jump selection and cyclic
  Frobenius coordinate rotation.

## Main results

* `Cslib.Crypto.PRG.Umans.exists_pow_alpha_eq_of_ne_zero`,
  `Cslib.Crypto.PRG.Umans.jumpIndex_d_modEq`, `Cslib.Crypto.PRG.Umans.jumpIndex_step_modEq`,
  `Cslib.Crypto.PRG.Umans.shiftCurvePoly_mul_q_pow_sub_one`: discrete-log, digit-jump congruence,
  and Frobenius polynomial rotation identities.
* `Cslib.Crypto.PRG.Umans.exists_unrollSteps_circuit`,
  `Cslib.Crypto.PRG.Umans.exists_extractDigits_circuit`,
  `Cslib.Crypto.PRG.Umans.exists_oneStage_circuit`,
  `Cslib.Crypto.PRG.Umans.exists_digitJump_stages_circuit`,
  `Cslib.Crypto.PRG.Umans.bit0_final_window_eq`: compiled unrolling, digit-extraction, stage-jump,
  and zero-gate final bit-0 extraction circuits.
* `Cslib.Crypto.PRG.Umans.exists_reconstruction_circuit`,
  `Cslib.Crypto.PRG.Umans.isQaryPRG_umansQaryPRGBits`,
  `Cslib.Crypto.PRG.Umans.complexity_addEquiv_le`,
  `Cslib.Crypto.PRG.Umans.isQaryPRG_umansQaryPRGBits_of_addEquiv`: full `d`-stage reconstruction
  circuit and `q^d`-ary list-unpredictability (`IsQaryPRG`) for coordinate and arbitrary
  `𝔽₂`-linear encodings (a step of [Umans2003, Sections 6.3-6.4, Theorem 14]).

## References

* [C. Umans, *Pseudo-random generators for all hardnesses*][Umans2003], Sections 6.3-6.4 and
  Theorem 14 (pp. 21-23) in author preprint `U02-final.ps`.
* Reuses `CslibFrontier.Crypto.Primitives.PRG.Umans.{ReferenceCurves,InterleavedStep}`,
  `CslibFrontier.Computability.Circuit.Boolean.Synthesis`,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue`,
  and `CslibFrontier.Tactic.PolyTime` (Samuel Schlesinger),
  `CslibFrontier.Foundations.Data.BitString.Binary` (Samuel Schlesinger, Renfei Zhou), and
  `CslibFrontier.Foundations.Data.List.Lookup` and `CslibFrontier.Tactic.EncLen`
  (Christian Reitwiessner, Samuel Schlesinger) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Crypto.PRG.Umans

open Finset Polynomial Cslib.BitString Cslib.BinaryField Cslib.FieldOps
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.FieldTheory.Finite
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-! ### 1. Discrete logarithm and base-`q` digit-jump recurrence -/

section DigitJumpArithmetic

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

/-- Every nonzero element of `E` is a power `T.alpha ^ c0` with `c0 < (h ^ c) ^ d - 1`. -/
theorem exists_pow_alpha_eq_of_ne_zero (T : SubfieldTower E h c d) {y : E} (hy : y ≠ 0) :
    ∃ c0 < (h ^ c) ^ d - 1, T.alpha ^ c0 = y := by
  classical
  let uα : Eˣ := Units.mk0 T.alpha T.alpha_ne_zero
  have hord : orderOf uα = (h ^ c) ^ d - 1 := by
    rw [← orderOf_units, Units.val_mk0, T.orderOf_alpha]
  let f : Fin ((h ^ c) ^ d - 1) → Eˣ := fun k => uα ^ k.val
  have hinj : Function.Injective f := fun k₁ k₂ h12 => Fin.ext <| by
    have hmod := pow_eq_pow_iff_modEq.mp h12
    rwa [hord, Nat.ModEq, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
  obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_units, T.card_E]⟩).2 (Units.mk0 y hy)
  exact ⟨k.val, k.isLt, by simpa [f, uα] using congrArg Units.val hk⟩

/-- Base-`q` digit `s` of `target`: `(target / q ^ s) % q`. -/
@[expose] def jumpDigit (q target s : ℕ) : ℕ := (target / q ^ s) % q

/-- Every base-`q` digit is strictly less than `q` when `0 < q`. -/
theorem jumpDigit_lt {q : ℕ} (hq : 0 < q) (target s : ℕ) : jumpDigit q target s < q :=
  Nat.mod_lt _ hq

/-- Umans's base-`q` digit-jump exponent recurrence modulo `q ^ d - 1`. -/
@[expose] def jumpIndex (q d target : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => ((jumpIndex q d target s + jumpDigit q target s) * q ^ (d - 1)) % (q ^ d - 1)

@[simp, scoped grind =]
theorem jumpIndex_zero (q d target : ℕ) : jumpIndex q d target 0 = 0 := rfl

@[simp, scoped grind =]
theorem jumpIndex_succ (q d target s : ℕ) :
    jumpIndex q d target (s + 1) =
      ((jumpIndex q d target s + jumpDigit q target s) * q ^ (d - 1)) % (q ^ d - 1) := rfl

/-- Frobenius stage level `ℓ_s = (d - s % d) % d` at stage `s : ℕ`. -/
@[expose] def stageLevel (d : ℕ) (hd : 0 < d) (s : ℕ) : Fin d := ⟨(d - s % d) % d, Nat.mod_lt _ hd⟩

@[simp, scoped grind =]
theorem stageLevel_zero (d : ℕ) (hd : 0 < d) : stageLevel d hd 0 = ⟨0, hd⟩ :=
  Fin.ext (by simp [stageLevel])

@[simp, scoped grind =]
theorem stageLevel_self (d : ℕ) (hd : 0 < d) : stageLevel d hd d = ⟨0, hd⟩ :=
  Fin.ext (by simp [stageLevel])

/-- Advancing the stage by `1` decrements the Frobenius level modulo `d`. -/
theorem stageLevel_succ (d : ℕ) (hd : 0 < d) (s : ℕ) :
    (⟨((stageLevel d hd s).val + d - 1) % d, Nat.mod_lt _ hd⟩ : Fin d) =
      stageLevel d hd (s + 1) := by
  ext
  simp only [stageLevel]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
  · simp
  · have hlt : s % d < d := Nat.mod_lt s hd
    rw [Nat.add_mod s 1 d, Nat.mod_eq_of_lt hd2]
    by_cases hs0 : s % d = 0
    · rw [hs0, zero_add, Nat.mod_eq_of_lt hd2, Nat.sub_zero, Nat.mod_self, zero_add]
    · rw [Nat.mod_eq_of_lt (by omega : d - s % d < d)]
      by_cases hlast : s % d + 1 < d
      · rw [Nat.mod_eq_of_lt hlast, show d - s % d + d - 1 = d + (d - (s % d + 1)) by omega,
          Nat.add_mod_left]
      · rw [show s % d + 1 = d by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
          show d - s % d + d - 1 = d by omega, Nat.mod_self]

private theorem pow_modEq_one_of_pos {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    q ^ d ≡ 1 [MOD q ^ d - 1] := by
  have hge : 2 ≤ q ^ d :=
    (Nat.pow_le_pow_left hq d).trans' ((Nat.pow_le_pow_right (by decide) hd).trans' (by decide))
  rw [Nat.ModEq, Nat.mod_eq_sub_mod (by omega : q ^ d - 1 ≤ q ^ d),
    show q ^ d - (q ^ d - 1) = 1 by omega]

/-- Base-`q` jump invariant: `jumpIndex q d target s * q ^ s ≡ target % q ^ s [MOD q ^ d - 1]`. -/
theorem jumpIndex_mod_invariant {q d target : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    ∀ s ≤ d, jumpIndex q d target s * q ^ s ≡ target % q ^ s [MOD q ^ d - 1]
  | 0, _ => by simp [Nat.ModEq, Nat.mod_one]
  | s + 1, hs => by
    have ih := jumpIndex_mod_invariant (target := target) hq hd s (by omega)
    have hqpow : q ^ (d - 1) * q = q ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    have h1 : jumpIndex q d target (s + 1) * q ^ (s + 1) ≡
        (jumpIndex q d target s + jumpDigit q target s) * q ^ d * q ^ s [MOD q ^ d - 1] := by
      simpa only [jumpIndex_succ, pow_succ', mul_assoc, ← mul_assoc (q ^ (d - 1)) q, hqpow] using
        (Nat.mod_modEq ((jumpIndex q d target s + jumpDigit q target s) * q ^ (d - 1))
          (q ^ d - 1)).mul_right (q ^ (s + 1))
    have h2 : (jumpIndex q d target s + jumpDigit q target s) * q ^ d * q ^ s ≡
        jumpIndex q d target s * q ^ s + jumpDigit q target s * q ^ s [MOD q ^ d - 1] := by
      rw [← add_mul]
      simpa only [mul_one] using ((pow_modEq_one_of_pos hq hd).mul_left
        (jumpIndex q d target s + jumpDigit q target s)).mul_right (q ^ s)
    have hmod_eq : target % q ^ s + jumpDigit q target s * q ^ s = target % q ^ (s + 1) := by
      rw [jumpDigit, pow_succ, Nat.mod_mul, mul_comm (q ^ s)]
    exact h1.trans (h2.trans (hmod_eq ▸ ih.add_right _))

/-- After `d` stages, `jumpIndex q d target d ≡ target [MOD q ^ d - 1]` for `target < q ^ d - 1`. -/
theorem jumpIndex_d_modEq {q d target : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (ht : target < q ^ d - 1) :
    jumpIndex q d target d ≡ target [MOD q ^ d - 1] := by
  have h := jumpIndex_mod_invariant (target := target) hq hd d le_rfl
  rw [Nat.mod_eq_of_lt (by omega : target < q ^ d)] at h
  exact (show jumpIndex q d target d ≡ jumpIndex q d target d * q ^ d [MOD q ^ d - 1] by
    simpa only [mul_one] using (pow_modEq_one_of_pos hq hd).symm.mul_left _).trans h

/-- One-step jump congruence linking stage `s` table index to stage `s + 1`. -/
theorem jumpIndex_step_modEq {q d target s k : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    (jumpIndex q d target s + jumpDigit q target s + (k + 1) * q) * q ^ (d - 1) ≡
      jumpIndex q d target (s + 1) + (k + 1) [MOD q ^ d - 1] := by
  have hqpow : q * q ^ (d - 1) = q ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [add_mul, mul_assoc, hqpow]
  exact (Nat.mod_modEq _ (q ^ d - 1)).symm.add
    (by simpa only [mul_one] using (pow_modEq_one_of_pos hq hd).mul_left (k + 1))

end DigitJumpArithmetic

/-! ### 2. Exact Frobenius rotation polynomial identity on `shiftCurvePoly` -/

section FrobeniusRotation

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

/-- Powers of `T.alpha` depend only on the exponent modulo `(h ^ c) ^ d - 1`. -/
theorem alpha_pow_modEq (T : SubfieldTower E h c d) {i₁ i₂ : ℕ}
    (hmod : i₁ ≡ i₂ [MOD (h ^ c) ^ d - 1]) : T.alpha ^ i₁ = T.alpha ^ i₂ := by
  rw [← pow_mod_orderOf T.alpha i₁, ← pow_mod_orderOf T.alpha i₂, T.orderOf_alpha]
  exact congrArg (T.alpha ^ ·) hmod

/-- `shiftCurvePoly` depends on the shift exponent `i` only modulo `(h ^ c) ^ d - 1`. -/
theorem shiftCurvePoly_modEq (T : SubfieldTower E h c d) {n r : ℕ} (x : Fin n → Bool)
    (C : Fin r → E) {i₁ i₂ : ℕ} (hmod : i₁ ≡ i₂ [MOD (h ^ c) ^ d - 1]) (ℓ j : Fin d) :
    shiftCurvePoly T x C i₁ ℓ j = shiftCurvePoly T x C i₂ ℓ j := by
  rw [← shiftCurvePoly_mod_order T x C i₁ ℓ j, ← shiftCurvePoly_mod_order T x C i₂ ℓ j, hmod]

/-- Composing `T.sigmaInvPow j` with `T.sigma ^ (d - 1)` advances index `j` by `+1 mod d`. -/
theorem sigmaInvPow_sigma_pow_pred (T : SubfieldTower E h c d) (j : Fin d) (y : E) :
    T.sigmaInvPow j ((T.sigma ^ (d - 1)) y) =
      T.sigmaInvPow ⟨(j.val + 1) % d, Nat.mod_lt _ T.d_pos⟩ y := by
  rw [T.sigmaInvPow_apply, T.sigma_pow_apply, ← pow_mul, ← pow_add, ← T.sigma_pow_apply,
    T.sigma_pow_mod_d, T.sigmaInvPow_apply, ← T.sigma_pow_apply]
  congr 2
  dsimp only
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt T.d_pos) with hd1 | hd2
  · subst hd1
    simp
  · have hj : j.val < d := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0, Nat.sub_zero, Nat.mod_self, add_zero, zero_add, Nat.mod_eq_of_lt hd2]
    · rw [Nat.mod_eq_of_lt (by omega : d - j.val < d)]
      by_cases hlast : j.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlast, show d - 1 + (d - j.val) = d + (d - (j.val + 1)) by omega,
          Nat.add_mod_left]
      · rw [show j.val + 1 = d by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
          show d - 1 + (d - j.val) = d by omega, Nat.mod_self]

/-- **Frobenius rotation identity**: multiplying shift `u` by `q ^ (d - 1)` and shifting level `ℓ`
by `-1 mod d` rotates coordinate `j` to `(j + 1) % d` over `T.Kq[X]`. -/
theorem shiftCurvePoly_mul_q_pow_sub_one (T : SubfieldTower E h c d) {n r : ℕ} (x : Fin n → Bool)
    (C : Fin r → E) (u : ℕ) (ℓ j : Fin d) :
    shiftCurvePoly T x C (u * (h ^ c) ^ (d - 1))
        ⟨(ℓ.val + d - 1) % d, Nat.mod_lt _ T.d_pos⟩ j =
      shiftCurvePoly T x C u ℓ ⟨(j.val + 1) % d, Nat.mod_lt _ T.d_pos⟩ := by
  classical
  have hcomp (i : ℕ) (ℓ₀ j₀ : Fin d) : shiftCurvePoly T x C i ℓ₀ j₀ =
      MvPolynomial.aeval (fun k : Fin d => ∑ t : Fin r, Polynomial.C
        (T.coord (T.sigmaInvPow j₀ (T.alpha ^ i * (T.sigma ^ ℓ₀.val) (C t))) k) *
        Polynomial.X ^ t.val) (umansLDE T x) := by
    rw [shiftCurvePoly_eq, umansAugLDETuple_eq]
    change (MvPolynomial.aeval (shiftCurveCoordPoly T C i ℓ₀)).comp (MvPolynomial.aeval fun k =>
      ∑ l : Fin d, MvPolynomial.C (T.coord (T.sigmaInvPow j₀ (T.coord.symm (Pi.single l 1))) k) *
        MvPolynomial.X l) (umansLDE T x) = _
    rw [MvPolynomial.comp_aeval]
    refine congrArg (fun f => MvPolynomial.aeval f (umansLDE T x)) (funext fun k => ?_)
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq, shiftCurveCoordPoly_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
    congr 2
    set v : E := T.alpha ^ i * (T.sigma ^ ℓ₀.val) (C t)
    have hv : T.coord.symm (∑ l : Fin d, T.coord v l • Pi.single l (1 : T.Kq)) = v :=
      (congrArg T.coord.symm (funext fun _ => by simp [Finset.sum_apply, Pi.single_apply])).trans
        (T.coord.symm_apply_apply v)
    conv_rhs => rw [← hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hcomp, hcomp]
  refine congrArg (fun f => MvPolynomial.aeval f (umansLDE T x)) (funext fun k =>
    Finset.sum_congr rfl fun t _ => ?_)
  rw [show T.alpha ^ (u * (h ^ c) ^ (d - 1)) * (T.sigma ^ ((ℓ.val + d - 1) % d)) (C t) =
      (T.sigma ^ (d - 1)) (T.alpha ^ u * (T.sigma ^ ℓ.val) (C t)) by
    rw [map_mul, T.sigma_pow_apply (d - 1) (T.alpha ^ u), ← pow_mul T.alpha u, ← AlgEquiv.mul_apply,
      ← pow_add, show d - 1 + ℓ.val = ℓ.val + d - 1 from Nat.add_sub_assoc T.d_pos ℓ.val ▸
        Nat.add_comm (d - 1) ℓ.val, T.sigma_pow_mod_d (ℓ.val + d - 1)], sigmaInvPow_sigma_pow_pred]

end FrobeniusRotation

/-! ### 3. Table unrolling and polytime digit-extraction / jump-selection circuits -/

section UnrollingAndJumpCircuits

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

/-- Fixed-width encoding of `L_tab` consecutive shifted `(C₁, C₂)` polynomial-tuple pairs. -/
@[expose] noncomputable def tableTupleBits (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) {n r' : ℕ} (x : Fin n → Bool)
    (C1 C2 : Fin ((d + 1) * r') → E) (i : ℕ) (ℓ : Fin d) (L_tab : ℕ) :
    BitString (L_tab * (d * ((d + 1) * r' * d * h * tail.length) +
      d * ((d + 1) * r' * d * h * tail.length))) :=
  blocksEquiv.symm fun t : Fin L_tab =>
    Fin.append
      (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C1 (i + 1 + t.val) ℓ))
      (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C2 (i + 1 + t.val) ℓ))

/-- Block `t` of `tableTupleBits` is the shifted polynomial-tuple pair at shift `i + 1 + t`. -/
@[simp, scoped grind =]
theorem block_tableTupleBits (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) {n r' : ℕ} (x : Fin n → Bool)
    (C1 C2 : Fin ((d + 1) * r') → E) (i : ℕ) (ℓ : Fin d) (L_tab : ℕ) (t : Fin L_tab) :
    block (tableTupleBits T eKq x C1 C2 i ℓ L_tab) t =
      Fin.append
        (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C1 (i + 1 + t.val) ℓ))
        (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C2 (i + 1 + t.val) ℓ)) := by
  simp [tableTupleBits]

private theorem pos_of_q_eq_two_pow {q w : ℕ} (hq : 1 < q) (h : q = 2 ^ w) : 0 < w :=
  Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at h
    omega

/-- Iterating `Step` `K` times produces `tableTupleBits` of length `m - 1 + K` in `≤ K * sStep`. -/
theorem exists_unrollSteps_circuit (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) {n m r' sStep : ℕ} (x : Fin n → Bool) (hm : 1 ≤ m)
    (C1 C2 : Fin ((d + 1) * r') → E) (ℓ : Fin d)
    (Step : BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length)) +
        (m - 1) * (d * ((d + 1) * r' * d * h * tail.length))) →
        BitString (d * ((d + 1) * r' * d * h * tail.length) +
        d * ((d + 1) * r' * d * h * tail.length)))
    (hStep_size : complexity interpretation Step ≤ sStep)
    (hStep_spec : ∀ i : ℕ,
      Step (Fin.append (windowTupleBits T eKq (m := m) x C1 i ℓ)
        (windowTupleBits T eKq (m := m) x C2 i ℓ)) =
      Fin.append
        (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C1 (i + m) ℓ))
        (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C2 (i + m) ℓ))) :
    ∀ K : ℕ, ∃ U : BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length)) +
        (m - 1) * (d * ((d + 1) * r' * d * h * tail.length))) →
        BitString ((m - 1 + K) * (d * ((d + 1) * r' * d * h * tail.length) +
          d * ((d + 1) * r' * d * h * tail.length))),
      complexity interpretation U ≤ K * sStep ∧
      ∀ i : ℕ, U (Fin.append (windowTupleBits T eKq (m := m) x C1 i ℓ)
        (windowTupleBits T eKq (m := m) x C2 i ℓ)) =
        tableTupleBits T eKq x C1 C2 i ℓ (m - 1 + K) := by
  let tupW := d * ((d + 1) * r' * d * h * tail.length)
  let pairW := tupW + tupW
  intro K
  induction K with
  | zero =>
    let wire0 (p : Fin ((m - 1 + 0) * pairW)) : Fin ((m - 1) * tupW + (m - 1) * tupW) :=
      Fin.addCases (fun a => Fin.castAdd _ (finProdFinEquiv (Fin.cast (Nat.add_zero _)
          (finProdFinEquiv.symm p).1, a)))
        (fun b => Fin.natAdd _ (finProdFinEquiv (Fin.cast (Nat.add_zero _)
          (finProdFinEquiv.symm p).1, b))) (finProdFinEquiv.symm p).2
    refine ⟨(· ∘ wire0), (complexity_wiring wire0).trans_le (Nat.zero_le _),
      fun i => funext fun p => by
        obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective p
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
        · dsimp only [Function.comp_apply, wire0, tupW, pairW]
          simp only [tableTupleBits, windowTupleBits, blocksEquiv_symm_apply,
            Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
            Fin.append_right, Fin.val_cast, Nat.add_right_comm]⟩
  | succ K ih =>
    obtain ⟨U, hU_size, hU_spec⟩ := ih
    let lastWin : Fin ((m - 1) * tupW + (m - 1) * tupW) → Fin ((m - 1 + K) * pairW) :=
      Fin.addCases (fun p => finProdFinEquiv (⟨K + (finProdFinEquiv.symm p).1.val, by omega⟩,
        Fin.castAdd tupW (finProdFinEquiv.symm p).2))
        (fun p => finProdFinEquiv (⟨K + (finProdFinEquiv.symm p).1.val, by omega⟩,
        Fin.natAdd tupW (finProdFinEquiv.symm p).2))
    let outWire : Fin ((m - 1 + (K + 1)) * pairW) → Fin ((m - 1 + K) * pairW + pairW) :=
      Fin.cast (by rw [← Nat.add_assoc, Nat.succ_mul])
    let extStep tab := (Fin.append tab (Step (tab ∘ lastWin))) ∘ outWire
    refine ⟨extStep ∘ U, (complexity_comp_le U extStep).trans <| (Nat.add_le_add hU_size <|
      (complexity_comp_le _ (· ∘ outWire)).trans <| (Nat.add_le_add ((complexity_append_le
        (· ∘ id) _).trans <| (Nat.add_le_add (complexity_wiring _).le <| (complexity_comp_le
        (· ∘ lastWin) Step).trans <| (Nat.add_le_add_right (complexity_wiring _).le _).trans <|
        (zero_add _).trans_le hStep_size).trans_eq (zero_add _)) (complexity_wiring _).le).trans_eq
        (add_zero _)).trans_eq (Nat.succ_mul K sStep).symm, fun i => funext fun p => ?_⟩
    have hlast : tableTupleBits T eKq x C1 C2 i ℓ (m - 1 + K) ∘ lastWin =
        Fin.append (windowTupleBits T eKq (m := m) x C1 (i + K) ℓ)
          (windowTupleBits T eKq (m := m) x C2 (i + K) ℓ) := funext fun q => by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) q <;>
      · obtain ⟨⟨k, b⟩, rfl⟩ := finProdFinEquiv.surjective ‹_›
        simp only [Function.comp_apply, lastWin, tupW, pairW, Fin.addCases_left, Fin.addCases_right,
          Equiv.symm_apply_apply, Fin.append_left, Fin.append_right, tableTupleBits,
          windowTupleBits, blocksEquiv_symm_apply, show i + 1 + (K + k.val) = i + K + k.val + 1
            by omega]
    obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    change (extStep (U _)) _ = block (tableTupleBits T eKq x C1 C2 i ℓ (m - 1 + (K + 1))) t j
    simp only [extStep, Function.comp_apply, hU_spec i, hlast, hStep_spec (i + K),
      block_tableTupleBits]
    by_cases ht : t.val < m - 1 + K
    · have hlt : (finProdFinEquiv (t, j)).val < (m - 1 + K) * pairW :=
        (finProdFinEquiv_apply_val (t, j)).trans_lt <| (Nat.add_lt_add_right j.isLt _).trans_le <|
          (Nat.add_comm pairW _ ▸ (Nat.mul_succ pairW t.val).symm).trans_le <|
            (Nat.mul_le_mul_left pairW ht).trans_eq (Nat.mul_comm _ _)
      rw [show outWire (finProdFinEquiv (t, j)) = Fin.castAdd pairW ⟨_, hlt⟩ from Fin.ext rfl,
        Fin.append_left, show (⟨_, hlt⟩ : Fin ((m - 1 + K) * pairW)) =
          finProdFinEquiv (⟨t.val, ht⟩, j) from Fin.ext (by simp [finProdFinEquiv_apply_val])]
      exact block_tableTupleBits T eKq x C1 C2 i ℓ (m - 1 + K) ⟨t.val, ht⟩ ▸ rfl
    · rw [show outWire (finProdFinEquiv (t, j)) = Fin.natAdd ((m - 1 + K) * pairW) j from
          Fin.ext (by simp [outWire, finProdFinEquiv_apply_val,
            Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp ht) t.isLt, Nat.add_comm, Nat.mul_comm]),
        Fin.append_right, show i + 1 + t.val = i + K + m by omega]

/-- Advice record for Stage 0 base-`q` digit extraction. -/
structure DigitAdvice where
  /-- Extension degree `d`. -/ dVal : ℕ
  /-- Binary bit-width `wq` with `q = 2 ^ wq`. -/ wqVal : ℕ
  /-- Intermediate field order `q = h ^ c`. -/ qVal : ℕ
  /-- Multiplicative group order `N = q ^ d - 1`. -/ orderVal : ℕ
  /-- Subfield index multiplier `T.r`. -/ rVal : ℕ
  /-- Discrete-log offset `(-c0 - 1) mod N`. -/ offsetVal : ℕ
  /-- Precomputed powers `[q ^ 0, ..., q ^ (d - 1)]`. -/ qPows : List ℕ

/-- Framed encoding of `DigitAdvice`. -/
enc_structure encDigitAdvice : DigitAdvice where
  dVal : encUnary,
  wqVal : encUnary,
  qVal : encNat,
  orderVal : encNat,
  rVal : encNat,
  offsetVal : encNat,
  qPows : (encList encNat)

/-- Polytime base-`q` digit extraction for `(rVal * lsbValue uBits + offsetVal) % orderVal`. -/
@[expose] def extractDigitsWord (a : DigitAdvice) (uBits : List Bool) : List Bool :=
  let idx := BitString.lsbValue uBits
  let target := (a.rVal * idx + a.offsetVal) % a.orderVal
  ((List.range a.dVal).map fun s =>
    let digit := (target / a.qPows.getD s 1) % a.qVal
    (List.range a.wqVal).map fun bit => digit.bits.getD bit false).flatten

/-- `extractDigitsWord` runs in deterministic polynomial time. -/
theorem extractDigitsWord_polyTime :
    ComputableInPolyTime (fun p : DigitAdvice × List Bool => extractDigitsWord p.1 p.2)
      (encProd encDigitAdvice encBits) encBits := by
  unfold extractDigitsWord
  refine bitsFlatten (listTabulate (by polytime) ?_)
  have hdig : ComputableInPolyTime (fun q : (DigitAdvice × List Bool) × ℕ =>
      ((q.1.1.rVal * BitString.lsbValue q.1.2 + q.1.1.offsetVal) % q.1.1.orderVal /
        q.1.1.qPows.getD q.2 1) % q.1.1.qVal)
      (encProd (encProd encDigitAdvice encBits) encUnary) encNat :=
    binary_mod' (binary_div' (binary_mod' (binary_add' (binary_mul' (by polytime) (by polytime))
      (by polytime)) (by polytime)) (by polytime)) (by polytime)
  exact (bits_encList_polyTime encBool).2.comp
    (listTabulate (by polytime) (bitsGetDWithInput (natBits.comp (hdig.comp (fst _ _)))
      (snd _ _) false))

/-- Advice record `(m - 1, q, d, D * wq, wq)` (all unary) for one jump-and-rotate stage. -/
structure JumpAdvice where
  /-- Window width `m - 1`. -/ mSub1 : ℕ
  /-- Intermediate field order `q = h ^ c`. -/ qVal : ℕ
  /-- Extension degree `d`. -/ dVal : ℕ
  /-- Bit-width `D * wq` of one univariate polynomial. -/ polyW : ℕ
  /-- Bit-width `wq` of one base-`q` digit. -/ wqVal : ℕ

/-- Framed encoding of `JumpAdvice`. -/
enc_structure encJumpAdvice : JumpAdvice where
  mSub1 : encUnary,
  qVal : encUnary,
  dVal : encUnary,
  polyW : encUnary,
  wqVal : encUnary

/-- Executable polytime jump-and-rotate transition selecting entries `z + (k + 1) * q - 1` and
rotating each `d`-tuple by `+1 mod d`. -/
@[expose] def jumpSelectWord (a : JumpAdvice) (inBits : List Bool) : List Bool :=
  let digitBits := inBits.take a.wqVal
  let tableBits := inBits.drop a.wqVal
  let z := min a.qVal (BitString.lsbValue digitBits)
  let tupW := a.dVal * a.polyW
  let pairW := tupW + tupW
  let rotHalf (halfBits : List Bool) : List Bool :=
    ((List.range a.dVal).map fun j =>
      BitString.listBlock a.polyW halfBits ((j + 1) % a.dVal)).flatten
  let c1 := ((List.range a.mSub1).map fun k =>
    rotHalf ((BitString.listBlock pairW tableBits (z + (k + 1) * a.qVal - 1)).take tupW)).flatten
  let c2 := ((List.range a.mSub1).map fun k =>
    rotHalf ((BitString.listBlock pairW tableBits (z + (k + 1) * a.qVal - 1)).drop tupW)).flatten
  c1 ++ c2

/-- `jumpSelectWord` runs in deterministic polynomial time. -/
theorem jumpSelectWord_polyTime :
    ComputableInPolyTime (fun p : JumpAdvice × List Bool => jumpSelectWord p.1 p.2)
      (encProd encJumpAdvice encBits) encBits := by
  unfold jumpSelectWord
  exact bitsAppend
    (bitsFlatten (listTabulate (by polytime) (bitsFlatten
      (listTabulate (by polytime) (by polytime [BitString.listBlock])))))
    (bitsFlatten (listTabulate (by polytime) (bitsFlatten
      (listTabulate (by polytime) (by polytime [BitString.listBlock])))))

private theorem lsbValue_ofFn_testBit {w m : ℕ} (hm : m < 2 ^ w) :
    BitString.lsbValue (List.ofFn fun bit : Fin w => m.testBit bit.val) = m :=
  Nat.eq_of_testBit_eq fun i => by
    rw [BitString.testBit_lsbValue]
    by_cases hi : i < w
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    · rw [List.getD_eq_default _ _ (by simp [Nat.le_of_not_lt hi])]
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Exact specification of `extractDigitsWord` on `List.ofFn u`. -/
theorem extractDigitsWord_spec (T : SubfieldTower E h c d) {wq ell : ℕ} (c0 : ℕ)
    (u : BitString ell) :
    let N := (h ^ c) ^ d - 1
    let off := (N - (c0 + 1) % N) % N
    let a : DigitAdvice :=
      ⟨d, wq, h ^ c, N, T.r, off, (List.range d).map fun s => (h ^ c) ^ s⟩
    let target := (T.r * (BitString.equivFin ell u : ℕ) + off) % N
    extractDigitsWord a (List.ofFn u) =
      List.ofFn (blocksEquiv.symm fun s : Fin d =>
        fun bit : Fin wq => (jumpDigit (h ^ c) target s.val).testBit bit.val) := by
  intro N off a target
  rw [extractDigitsWord, BitString.ofFn_blocksEquiv_symm]
  refine congrArg List.flatten <| List.ext_getElem (by simp [a]) fun s hs _ => ?_
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, BitString.lsbValue_ofFn, a] at hs ⊢
  refine List.ext_getElem (by simp) fun bit hbit _ => ?_
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    List.getElem_ofFn] at hbit ⊢
  rw [List.getD_eq_getElem (l := a.qPows) _ (by simp [a, hs]), List.getElem_map, List.getElem_range,
    ← BitString.testBit_lsbValue _ bit, BitString.lsbValue_bits]
  rfl

/-- Exact specification of `jumpSelectWord` mapping stage `s` to the rotated stage `s + 1`. -/
theorem jumpSelectWord_spec (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) (hcard : h ^ c = 2 ^ tail.length)
    {n m r' : ℕ} (x : Fin n → Bool) (C1 C2 : Fin ((d + 1) * r') → E)
    (target s : ℕ) :
    let D := (d + 1) * r' * d * h
    let a : JumpAdvice := ⟨m - 1, h ^ c, d, D * tail.length, tail.length⟩
    let zBits : BitString tail.length :=
      fun bit => (jumpDigit (h ^ c) target s).testBit bit.val
    let tab := tableTupleBits T eKq x C1 C2 (jumpIndex (h ^ c) d target s)
      (stageLevel d T.d_pos s) (m * h ^ c - 1)
    jumpSelectWord a (List.ofFn (Fin.append zBits tab)) =
      List.ofFn (Fin.append
        (windowTupleBits T eKq (m := m) x C1 (jumpIndex (h ^ c) d target (s + 1))
          (stageLevel d T.d_pos (s + 1)))
        (windowTupleBits T eKq (m := m) x C2 (jumpIndex (h ^ c) d target (s + 1))
          (stageLevel d T.d_pos (s + 1)))) := by
  intro D a zBits tab
  have hz_lt := jumpDigit_lt (lt_trans Nat.zero_lt_one T.one_lt_q) target s
  have hz_val : min (h ^ c) (BitString.lsbValue (List.ofFn zBits)) = jumpDigit (h ^ c) target s :=
    (congrArg (min _) (lsbValue_ofFn_testBit (hcard ▸ hz_lt))).trans (min_eq_right hz_lt.le)
  have hhalf (pick : List Bool → List Bool) (C : Fin ((d + 1) * r') → E)
      (hpick : ∀ u : Fin (m * h ^ c - 1), pick (List.ofFn (block tab u)) = List.ofFn
        (polyTupleBits eKq D (shiftCurvePoly T x C (jumpIndex (h ^ c) d target s + 1 + u.val)
          (stageLevel d T.d_pos s)))) :
      ((List.range (m - 1)).map fun k => ((List.range d).map fun j => BitString.listBlock
        (D * tail.length) (pick (BitString.listBlock (d * (D * tail.length) + d * (D * tail.length))
          (List.ofFn tab) (jumpDigit (h ^ c) target s + (k + 1) * h ^ c - 1)))
        ((j + 1) % d)).flatten).flatten =
      List.ofFn (windowTupleBits T eKq (m := m) x C (jumpIndex (h ^ c) d target (s + 1))
        (stageLevel d T.d_pos (s + 1))) := by
    rw [← blocksEquiv_symm_block (windowTupleBits T eKq (m := m) x C _ _),
      BitString.ofFn_blocksEquiv_symm]
    refine congrArg List.flatten <| List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, block_windowTupleBits] at hk ⊢
    rw [← blocksEquiv_symm_block (polyTupleBits eKq D _), BitString.ofFn_blocksEquiv_symm]
    refine congrArg List.flatten <| List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, block_polyTupleBits] at hj ⊢
    have hidx_pos : 1 ≤ (k + 1) * h ^ c :=
      Nat.mul_pos (Nat.succ_pos k) (lt_trans Nat.zero_lt_one T.one_lt_q)
    have hidx_lt : jumpDigit (h ^ c) target s + (k + 1) * h ^ c - 1 < m * h ^ c - 1 := by
      have : (k + 1) * h ^ c + h ^ c ≤ m * h ^ c :=
        (Nat.succ_mul (k + 1) (h ^ c)).symm ▸ Nat.mul_le_mul_right (h ^ c) (by omega : k + 2 ≤ m)
      omega
    let idxF : Fin (m * h ^ c - 1) := ⟨jumpDigit (h ^ c) target s + (k + 1) * h ^ c - 1, hidx_lt⟩
    rw [show jumpDigit (h ^ c) target s + (k + 1) * h ^ c - 1 = idxF.val from rfl,
      BitString.listBlock_ofFn, hpick idxF,
      show (j + 1) % d = (⟨(j + 1) % d, Nat.mod_lt _ T.d_pos⟩ : Fin d).val from rfl,
      BitString.listBlock_ofFn, block_polyTupleBits]
    congr 2
    rw [show jumpIndex (h ^ c) d target s + 1 + idxF.val =
        jumpIndex (h ^ c) d target s + jumpDigit (h ^ c) target s + (k + 1) * h ^ c by
          dsimp only [idxF]
          omega,
      ← shiftCurvePoly_mul_q_pow_sub_one T x C _ (stageLevel d T.d_pos s) ⟨j, hj⟩,
      stageLevel_succ d T.d_pos s]
    have hstep := jumpIndex_step_modEq (q := h ^ c) (d := d) (target := target) (s := s) (k := k)
      T.one_lt_q T.d_pos
    exact shiftCurvePoly_modEq T x C (by simpa only [add_assoc] using hstep) _ _
  rw [List.ofFn_fin_append, jumpSelectWord]
  dsimp only
  rw [List.take_left' (by simp [a]), List.drop_left' (by simp [a])]
  simp only [a, hz_val, List.ofFn_fin_append]
  rw [hhalf (List.take (d * (D * tail.length))) C1 fun u => by
      rw [block_tableTupleBits, List.ofFn_fin_append, List.take_left' (by simp [D])],
    hhalf (List.drop (d * (D * tail.length))) C2 fun u => by
      rw [block_tableTupleBits, List.ofFn_fin_append, List.drop_left' (by simp [D])]]

private theorem length_encDigitAdvice_le (T : SubfieldTower E h c d) {wq : ℕ}
    (hcard : h ^ c = 2 ^ wq) (c0 : ℕ) :
    let N := (h ^ c) ^ d - 1
    let off := (N - (c0 + 1) % N) % N
    let a : DigitAdvice := ⟨d, wq, h ^ c, N, T.r, off, (List.range d).map fun s => (h ^ c) ^ s⟩
    (encDigitAdvice a).length ≤ 30 * (d + h ^ c + 1) ^ 3 := by
  intro N off a
  have hwq_le : wq ≤ h ^ c := hcard ▸ Nat.lt_two_pow_self.le
  have hqd_eq : (h ^ c) ^ d = 2 ^ (d * wq) := by rw [hcard, ← pow_mul, Nat.mul_comm]
  have hsz_lt (v : ℕ) (hv : v < (h ^ c) ^ d) : (encNat v).length ≤ d * wq :=
    encNat_apply v ▸ Nat.size_eq_bits_len v ▸ Nat.size_le.mpr (hqd_eq ▸ hv)
  have hN_lt : N < (h ^ c) ^ d := Nat.sub_lt (lt_trans Nat.zero_lt_one T.one_lt_card_E) Nat.one_pos
  have _ : (encNat (h ^ c)).length ≤ wq + 1 := encNat_apply _ ▸ Nat.size_eq_bits_len _ ▸
    Nat.size_le.mpr (hcard ▸ Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self wq))
  have _ := hsz_lt N hN_lt
  have _ := hsz_lt T.r (lt_of_le_of_lt (T.r_eq ▸ Nat.div_le_self _ _) hN_lt)
  have _ := hsz_lt off (lt_of_lt_of_le (Nat.mod_lt _ (Nat.sub_pos_of_lt T.one_lt_card_E))
    (Nat.sub_le _ _))
  set M := d + h ^ c + 1
  have hdw : d * wq ≤ M ^ 2 :=
    (Nat.mul_le_mul (by omega : d ≤ M) (by omega : wq ≤ M)).trans_eq (by ring)
  have h12 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have _ : (encList encNat a.qPows).length ≤ 3 * M ^ 3 :=
    (length_encList_le encNat a.qPows (b := d * wq) fun v hv => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
      exact hsz_lt _ (Nat.pow_lt_pow_right T.one_lt_q (List.mem_range.mp hs))).trans <|
      (Nat.mul_le_mul (by simpa [a] using (by omega : d ≤ M))
        (by omega : 2 * (d * wq) + 1 ≤ 3 * M ^ 2)).trans_eq (by ring)
  have _ : M ≤ M ^ 3 := Nat.le_self_pow (by decide) M
  have _ : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsc : a.dVal = d ∧ a.wqVal = wq ∧ a.qVal = h ^ c ∧ a.orderVal = N ∧ a.rVal = T.r ∧
      a.offsetVal = off := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  enc_len [encDigitAdvice_apply, encDigitAdviceFields, hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1,
    hsc.2.2.2.2.1, hsc.2.2.2.2.2]

/-- **Stage 0 digit-extraction circuit**: maps `u : BitString ell` to base-`q` digits of
`(T.r * equivFin u + off) % N` in size `≤ C_dig * (d + h ^ c + ell + 1) ^ deg_dig`. -/
theorem exists_extractDigits_circuit :
    ∃ C_dig deg_dig : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) {wq ell : ℕ} (_ : h ^ c = 2 ^ wq) (c0 : ℕ),
      ∃ D_circ : BitString ell → BitString (d * wq),
        complexity interpretation D_circ ≤ C_dig * (d + h ^ c + ell + 1) ^ deg_dig ∧
        ∀ u : BitString ell,
          let N := (h ^ c) ^ d - 1
          let target := (T.r * (BitString.equivFin ell u : ℕ) + (N - (c0 + 1) % N) % N) % N
          D_circ u = blocksEquiv.symm fun s : Fin d =>
            fun bit : Fin wq => (jumpDigit (h ^ c) target s.val).testBit bit.val := by
  obtain ⟨CD, degD, hCD⟩ := exists_poly_complexity_of_computableInPolyTime_advice
    extractDigitsWord_polyTime
  refine ⟨CD * 35 ^ degD, 3 * degD, ?_⟩
  intro E _ _ h c d T wq ell hcard c0
  let N := (h ^ c) ^ d - 1
  let aD : DigitAdvice := ⟨d, wq, h ^ c, N, T.r, (N - (c0 + 1) % N) % N,
    (List.range d).map fun s => (h ^ c) ^ s⟩
  refine ⟨fun u k => (extractDigitsWord aD (List.ofFn u)).getD k.val false, ?_, fun u =>
    funext fun k => by
      dsimp only [aD, N]
      rw [extractDigitsWord_spec T c0 u, List.getD_ofFn]⟩
  set M := d + h ^ c + ell + 1
  have hwq_le : wq ≤ h ^ c := hcard ▸ Nat.lt_two_pow_self.le
  have hadv : (encDigitAdvice aD).length + ell + d * wq + 1 ≤ 35 * M ^ 3 := by
    have _ : (encDigitAdvice aD).length ≤ 30 * (d + h ^ c + 1) ^ 3 :=
      length_encDigitAdvice_le T hcard c0
    have _ : (d + h ^ c + 1) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have _ : d * wq ≤ M ^ 2 :=
      (Nat.mul_le_mul (by omega : d ≤ M) (by omega : wq ≤ M)).trans_eq (by ring)
    have _ : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega : 1 ≤ M) (by decide)
    have _ : M ≤ M ^ 3 := Nat.le_self_pow (by decide) M
    omega
  exact (hCD aD ell (d * wq)).trans ((Nat.mul_le_mul_left CD
    (Nat.pow_le_pow_left hadv degD)).trans_eq (by rw [Nat.mul_pow, ← pow_mul, mul_assoc]))

private theorem gf2BitEquiv_one_zero {tail : List Bool} (hwq : 0 < tail.length) :
    gf2BitEquiv tail 1 ⟨0, hwq⟩ = true := by
  have h1 : gf2ToField tail [1] = 1 := by
    rw [gf2ToField, Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      cases b with
      | zero => exact absurd rfl hb
      | succ _ => simp
    · exact fun h => absurd (Finset.mem_range.mpr hwq) h
  have h0 := congrArg (fun l : List Bool => l.getD 0 false)
    (h1 ▸ gf2BitsOfElem_eq_ofFn_gf2BitEquiv tail [1])
  rw [List.getD_eq_getElem _ _ ((length_gf2BitsOfElem _ _).symm ▸ hwq),
    List.getD_eq_getElem _ _ (by simp [hwq])] at h0
  simpa [gf2BitsOfElem] using h0.symm

/-- **Final bit-0 extraction**: bit `0` of the final stage window equals `x (equivFin ell u)`
directly with zero extra Boolean gates. -/
theorem bit0_final_window_eq (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) (hcard : h ^ c = 2 ^ tail.length)
    {ell m r' c0 : ℕ} (x : Fin (2 ^ ell) → Bool) (hell : 2 ^ ell < h ^ d) (hm : 2 ≤ m)
    (hr' : 1 ≤ r') (C1 : Fin ((d + 1) * r') → E) (hc0_eq : T.alpha ^ c0 = curveEval T C1 0)
    (u : BitString ell) :
    let N := (h ^ c) ^ d - 1
    let off := (N - (c0 + 1) % N) % N
    let target := (T.r * (BitString.equivFin ell u : ℕ) + off) % N
    let D := (d + 1) * r' * d * h
    have hwinW_pos : 0 < (m - 1) * (d * (D * tail.length)) :=
      Nat.mul_pos (by omega) (Nat.mul_pos T.d_pos (Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) hr') T.d_pos)
          (lt_trans Nat.zero_lt_one T.one_lt_h))
        (Nat.pos_of_ne_zero fun h0 => by
          have := T.one_lt_q
          rw [h0, pow_zero] at hcard
          omega)))
    windowTupleBits T eKq (m := m) x C1 (jumpIndex (h ^ c) d target d) (stageLevel d T.d_pos d)
      ⟨0, hwinW_pos⟩ = x (BitString.equivFin ell u) := by
  intro N off target D hwinW_pos
  have hwq_pos : 0 < tail.length := pos_of_q_eq_two_pow T.one_lt_q hcard
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) hr') T.d_pos)
    (lt_trans Nat.zero_lt_one T.one_lt_h)
  have hN_pos : 0 < N := Nat.sub_pos_of_lt T.one_lt_card_E
  have h0_eq : (⟨0, hwinW_pos⟩ : Fin ((m - 1) * (d * (D * tail.length)))) =
      finProdFinEquiv (⟨0, by omega⟩, finProdFinEquiv (⟨0, T.d_pos⟩,
        finProdFinEquiv (⟨0, hD_pos⟩, ⟨0, hwq_pos⟩))) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  rw [h0_eq, stageLevel_self]
  change block (block (block (windowTupleBits T eKq (m := m) x C1 _ _) ⟨0, by omega⟩) ⟨0, T.d_pos⟩)
    ⟨0, hD_pos⟩ ⟨0, hwq_pos⟩ = _
  rw [block_windowTupleBits, block_polyTupleBits, block_polyBits, add_zero,
    Polynomial.coeff_zero_eq_eval_zero, eval_shiftCurvePoly, pow_zero, AlgEquiv.one_apply,
    ← hc0_eq, ← pow_add]
  have hmod : jumpIndex (h ^ c) d target d + 1 + c0 ≡
      T.r * (BitString.equivFin ell u : ℕ) [MOD N] := by
    have h1 := (jumpIndex_d_modEq (q := h ^ c) (d := d) (target := target) T.one_lt_q T.d_pos
      (Nat.mod_lt _ hN_pos)).trans (Nat.mod_modEq _ N)
    have h3 : off + (c0 + 1) ≡ 0 [MOD N] :=
      ((Nat.mod_modEq _ N).add (Nat.mod_modEq _ N).symm).trans <| by
        rw [Nat.sub_add_cancel (Nat.mod_lt _ hN_pos).le]
        exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    exact ((show jumpIndex (h ^ c) d target d + 1 + c0 = jumpIndex (h ^ c) d target d + (c0 + 1)
      by omega) ▸ h1.add_right _).trans <|
      (show T.r * (BitString.equivFin ell u : ℕ) + off + (c0 + 1) =
        T.r * (BitString.equivFin ell u : ℕ) + (off + (c0 + 1)) by omega) ▸ h3.add_left _
  rw [alpha_pow_modEq T hmod, umansAugLDEVal_embed_zero T hell x (BitString.equivFin ell u)]
  cases x (BitString.equivFin ell u)
  · change gf2BitEquiv tail (eKq 0) ⟨0, hwq_pos⟩ = false
    rw [map_zero, map_zero]
    rfl
  · simpa using gf2BitEquiv_one_zero hwq_pos

end UnrollingAndJumpCircuits

/-! ### 4. Full reconstruction circuit and Umans Theorem 14 -/

section ReconstructionTheorem

private theorem jump_arg_bound {m q d D wq : ℕ} (hwq : wq ≤ q) :
    let aJ : JumpAdvice := ⟨m - 1, q, d, D * wq, wq⟩
    let tupW := d * (D * wq)
    let winW := (m - 1) * tupW
    (encJumpAdvice aJ).length + (wq + (m * q - 1) * (tupW + tupW)) + (winW + winW) + 1 ≤
      30 * (m + q + d + D + 1) ^ 5 := by
  intro aJ tupW winW
  set M := m + q + d + D + 1
  have h5 (a b c e f : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (he : e ≤ M) (hf : f ≤ M) :
      a * (b * (c * (e * f))) ≤ M ^ 5 :=
    (Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc (Nat.mul_le_mul he hf)))).trans_eq
      (by ring)
  have _ : (m * q - 1) * (d * (D * wq) + d * (D * wq)) ≤ 2 * M ^ 5 :=
    (Nat.mul_le_mul (Nat.sub_le _ _) (by omega : _ ≤ 2 * (d * (D * wq)))).trans <|
      (show m * q * (2 * (d * (D * wq))) = 2 * (m * (q * (d * (D * wq)))) by ring) ▸
        Nat.mul_le_mul_left 2 (h5 m q d D wq (by omega) (by omega) (by omega) (by omega) (by omega))
  have _ : (m - 1) * (d * (D * wq)) ≤ M ^ 5 := by
    simpa [one_mul] using h5 1 (m - 1) d D wq (by omega) (by omega) (by omega) (by omega) (by omega)
  have _ : D * wq ≤ M ^ 5 := by
    simpa [one_mul] using h5 1 1 1 D wq (by omega) (by omega) (by omega) (by omega) (by omega)
  have _ : M ≤ M ^ 5 := Nat.le_self_pow (by decide) M
  enc_len [encJumpAdvice_apply, encJumpAdviceFields, aJ, winW, tupW]

/-- One compiled base-`q` jump stage unrolling `Step` for `m * q - m` steps and rotating via
`jumpSelectWord`. -/
theorem exists_oneStage_circuit :
    ∃ C_jmp deg_jmp : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) {tail : List Bool} (eKq : T.Kq ≃+* GF2Field tail)
      (_ : h ^ c = 2 ^ tail.length) {n m r' sStep : ℕ} (x : Fin n → Bool) (_ : 1 ≤ m)
      (C1 C2 : Fin ((d + 1) * r') → E) (s : Fin d)
      (Step : BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length)) +
          (m - 1) * (d * ((d + 1) * r' * d * h * tail.length))) →
          BitString (d * ((d + 1) * r' * d * h * tail.length) +
          d * ((d + 1) * r' * d * h * tail.length)))
      (_ : complexity interpretation Step ≤ sStep)
      (_ : ∀ i : ℕ,
        Step (Fin.append (windowTupleBits T eKq (m := m) x C1 i (stageLevel d T.d_pos s.val))
          (windowTupleBits T eKq (m := m) x C2 i (stageLevel d T.d_pos s.val))) =
        Fin.append
          (polyTupleBits eKq ((d + 1) * r' * d * h)
            (shiftCurvePoly T x C1 (i + m) (stageLevel d T.d_pos s.val)))
          (polyTupleBits eKq ((d + 1) * r' * d * h)
            (shiftCurvePoly T x C2 (i + m) (stageLevel d T.d_pos s.val)))),
      let tupW := d * ((d + 1) * r' * d * h * tail.length)
      let winW := (m - 1) * tupW
      ∃ Stage : BitString (d * tail.length + (winW + winW)) →
          BitString (d * tail.length + (winW + winW)),
        complexity interpretation Stage ≤ (m * h ^ c - m) * sStep +
          C_jmp * (m + h ^ c + d + (d + 1) * r' * d * h + 1) ^ deg_jmp ∧
        ∀ (target : ℕ),
          let allDigs : BitString (d * tail.length) :=
            blocksEquiv.symm fun u : Fin d =>
              fun bit : Fin tail.length => (jumpDigit (h ^ c) target u.val).testBit bit.val
          Stage (Fin.append allDigs (Fin.append
              (windowTupleBits T eKq (m := m) x C1 (jumpIndex (h ^ c) d target s.val)
                (stageLevel d T.d_pos s.val))
              (windowTupleBits T eKq (m := m) x C2 (jumpIndex (h ^ c) d target s.val)
                (stageLevel d T.d_pos s.val)))) =
            Fin.append allDigs (Fin.append
              (windowTupleBits T eKq (m := m) x C1 (jumpIndex (h ^ c) d target (s.val + 1))
                (stageLevel d T.d_pos (s.val + 1)))
              (windowTupleBits T eKq (m := m) x C2 (jumpIndex (h ^ c) d target (s.val + 1))
                (stageLevel d T.d_pos (s.val + 1)))) := by
  obtain ⟨CJ, degJ, hCJ⟩ := exists_poly_complexity_of_computableInPolyTime_advice
    jumpSelectWord_polyTime
  refine ⟨CJ * 30 ^ degJ, 5 * degJ, ?_⟩
  intro E _ _ h c d T tail eKq hcard n m r' sStep x hm C1 C2 s Step hStep_size hStep_spec
  let D := (d + 1) * r' * d * h
  let tupW := d * (D * tail.length)
  let winW := (m - 1) * tupW
  let K := m * h ^ c - m
  have hKeq : m - 1 + K = m * h ^ c - 1 :=
    (Nat.le_mul_of_pos_right m (lt_trans Nat.zero_lt_one T.one_lt_q)) |> fun _ => by omega
  obtain ⟨U, hU_size, hU_spec⟩ := exists_unrollSteps_circuit T eKq x hm C1 C2
    (stageLevel d T.d_pos s.val) Step hStep_size hStep_spec K
  let aJ : JumpAdvice := ⟨m - 1, h ^ c, d, D * tail.length, tail.length⟩
  let jmpInW := tail.length + (m * h ^ c - 1) * (tupW + tupW)
  let jumpCirc (y : BitString jmpInW) (k : Fin (winW + winW)) :=
    (jumpSelectWord aJ (List.ofFn y)).getD k.val false
  let selJmpIn (y : BitString (d * tail.length + (m - 1 + K) * (tupW + tupW))) :
      BitString jmpInW :=
    Fin.append (block (fstBits y) s) (sndBits y ∘ Fin.cast (by rw [hKeq]))
  let applyJmp y := Fin.append (fstBits y) (jumpCirc (selJmpIn y))
  have hsel_zero : complexity interpretation selJmpIn = 0 :=
    (congrArg (complexity interpretation) (funext fun y => funext fun k =>
      Fin.addCases (fun _ => by
        simp only [selJmpIn, Function.comp_apply, Fin.addCases_left, Fin.append_left, block_apply,
          fstBits_apply]) (fun _ => by
        simp only [selJmpIn, Function.comp_apply, Fin.addCases_right, Fin.append_right,
          sndBits_apply]) k :
      selJmpIn = fun y => y ∘ Fin.addCases (fun a => Fin.castAdd _ (finProdFinEquiv (s, a)))
        (fun b => Fin.natAdd _ (Fin.cast (by rw [hKeq]) b)))).trans (complexity_wiring _)
  have happly_size : complexity interpretation applyJmp ≤
      CJ * 30 ^ degJ * (m + h ^ c + d + D + 1) ^ (5 * degJ) :=
    ((complexity_append_le _ _).trans <| (Nat.add_le_add (complexity_wiring (Fin.castAdd _)).le
      ((complexity_comp_le selJmpIn jumpCirc).trans (by rw [hsel_zero, zero_add]))).trans_eq
      (zero_add _)).trans <| (hCJ aJ jmpInW (winW + winW)).trans <| (Nat.mul_le_mul_left CJ
      (Nat.pow_le_pow_left (jump_arg_bound (m := m) (q := h ^ c) (d := d) (D := D)
        (wq := tail.length) (hcard ▸ Nat.lt_two_pow_self.le)) degJ)).trans_eq
      (by rw [Nat.mul_pow, ← pow_mul, mul_assoc])
  refine ⟨applyJmp ∘ fun y => Fin.append (fstBits y) (U (sndBits y)),
    (complexity_comp_le _ applyJmp).trans
      (Nat.add_le_add ((complexity_append_snd_le U).trans hU_size) happly_size), fun target => ?_⟩
  simp only [Function.comp_apply, applyJmp, fstBits_append, sndBits_append, hU_spec]
  refine congrArg (Fin.append _) <| funext fun k => ?_
  have htab_cast : tableTupleBits T eKq x C1 C2 (jumpIndex (h ^ c) d target s.val)
      (stageLevel d T.d_pos s.val) (m - 1 + K) ∘ Fin.cast (by rw [hKeq]) =
      tableTupleBits T eKq x C1 C2 (jumpIndex (h ^ c) d target s.val)
        (stageLevel d T.d_pos s.val) (m * h ^ c - 1) := funext fun p => by
    obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp [show Fin.cast (by rw [hKeq]) (finProdFinEquiv (t, j)) =
      finProdFinEquiv (Fin.cast hKeq.symm t, j) from Fin.ext (by simp [finProdFinEquiv_apply_val]),
      tableTupleBits]
  simp only [jumpCirc, selJmpIn, fstBits_append, sndBits_append, block_blocksEquiv_symm, htab_cast]
  rw [jumpSelectWord_spec T eKq hcard x C1 C2 target s.val, List.getD_ofFn]

private theorem compose_d_stages {α : Type*} {d wq winW sStage : ℕ}
    (stageFn : Fin d → BitString (d * wq + (winW + winW)) → BitString (d * wq + (winW + winW)))
    (hsize : ∀ s : Fin d, complexity interpretation (stageFn s) ≤ sStage)
    (digs : α → BitString (d * wq))
    (inv : ∀ s : ℕ, s ≤ d → α → BitString (winW + winW))
    (hstep : ∀ (s : Fin d) (t : α),
      stageFn s (Fin.append (digs t) (inv s.val s.isLt.le t)) =
        Fin.append (digs t) (inv (s.val + 1) s.isLt t)) :
    ∀ k (hk : k ≤ d),
      ∃ F : BitString (d * wq + (winW + winW)) → BitString (d * wq + (winW + winW)),
        complexity interpretation F ≤ k * sStage ∧
        ∀ t : α, F (Fin.append (digs t) (inv 0 (Nat.zero_le d) t)) =
          Fin.append (digs t) (inv k hk t)
  | 0, _ => ⟨id, (complexity_wiring id).trans_le (Nat.zero_le _), fun _ => rfl⟩
  | k + 1, hk => by
    obtain ⟨F, hF_size, hF_spec⟩ := compose_d_stages stageFn hsize digs inv hstep k (by omega)
    let sF : Fin d := ⟨k, hk⟩
    exact ⟨stageFn sF ∘ F, (complexity_comp_le F (stageFn sF)).trans
      ((Nat.add_le_add hF_size (hsize sF)).trans_eq (Nat.succ_mul k sStage).symm),
      fun t => (congrArg (stageFn sF) (hF_spec t)).trans (hstep sF t)⟩

/-- Compiled `d`-stage digit-jump circuit mapping `(allDigs, W_0)` to `(allDigs, W_d)`. -/
theorem exists_digitJump_stages_circuit :
    ∃ C_st deg_st : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
      {tail : List Bool} [Fact (Irreducible (polyOfBits (tail ++ [true])))]
      (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
      (_ : h ^ c = 2 ^ tail.length)
      {n m L w r' : ℕ} {ρ : ℝ} (x : Fin n → Bool) (hm : 2 ≤ m)
      (g : BitString ((m - 1) * (d * tail.length)) → BitString (L * (d * tail.length)))
      (_ : complexity interpretation g ≤ w) (_ : 0 < ρ) (_ : 1 ≤ r')
      (_ : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
      (R : GoodReferenceCurves T (coordEnc encKq) x (by omega : 1 ≤ m) g ρ r'),
      let tupW := d * ((d + 1) * r' * d * h * tail.length)
      let winW := (m - 1) * tupW
      ∃ Comp : BitString (d * tail.length + (winW + winW)) →
          BitString (d * tail.length + (winW + winW)),
        complexity interpretation Comp ≤ 2 * d * m * (h ^ c) ^ 2 * w +
          C_st * (m + h ^ c + d + (d + 1) * r' * d * h + L + r' + 1) ^ deg_st ∧
        ∀ target : ℕ,
          let allDigs : BitString (d * tail.length) :=
            blocksEquiv.symm fun u : Fin d =>
              fun bit : Fin tail.length => (jumpDigit (h ^ c) target u.val).testBit bit.val
          Comp (Fin.append allDigs (Fin.append
              (windowTupleBits T eKq (m := m) x R.C1 0 (stageLevel d T.d_pos 0))
              (windowTupleBits T eKq (m := m) x R.C2 0 (stageLevel d T.d_pos 0)))) =
            Fin.append allDigs (Fin.append
              (windowTupleBits T eKq (m := m) x R.C1 (jumpIndex (h ^ c) d target d)
                (stageLevel d T.d_pos d))
              (windowTupleBits T eKq (m := m) x R.C2 (jumpIndex (h ^ c) d target d)
                (stageLevel d T.d_pos d))) := by
  obtain ⟨C_step, deg_step, hStepAll⟩ := exists_interleavedStep_circuit
  obtain ⟨C_jmp, deg_jmp, hJmpAll⟩ := exists_oneStage_circuit
  set degM := max deg_step deg_jmp
  refine ⟨C_step + C_jmp, degM + 3, ?_⟩
  intro E _ _ h c d T _ _ tail _ eKq encKq hcard n m L w r' ρ x hm g hg hρ hr' h8 R
  let D := (d + 1) * r' * d * h
  set M := m + h ^ c + d + D + L + r' + 1
  set sStage := (m * h ^ c - m) * (2 * h ^ c * w + C_step * M ^ deg_step) +
    C_jmp * (m + h ^ c + d + D + 1) ^ deg_jmp
  let digs (target : ℕ) : BitString (d * tail.length) := blocksEquiv.symm fun u : Fin d =>
    fun bit : Fin tail.length => (jumpDigit (h ^ c) target u.val).testBit bit.val
  let inv (s : ℕ) (_ : s ≤ d) (target : ℕ) := Fin.append
    (windowTupleBits T eKq (m := m) x R.C1 (jumpIndex (h ^ c) d target s) (stageLevel d T.d_pos s))
    (windowTupleBits T eKq (m := m) x R.C2 (jumpIndex (h ^ c) d target s) (stageLevel d T.d_pos s))
  have hStageEx : ∀ s : Fin d, ∃ Stage, complexity interpretation Stage ≤ sStage ∧
      ∀ target, Stage (Fin.append (digs target) (inv s.val s.isLt.le target)) =
        Fin.append (digs target) (inv (s.val + 1) s.isLt target) := fun s => by
    obtain ⟨Step, hStep_sz, hStep_sp⟩ :=
      hStepAll T eKq encKq hcard x hm g hg hρ hr' h8 R (stageLevel d T.d_pos s.val)
    exact hJmpAll T eKq hcard x (by omega) R.C1 R.C2 s Step hStep_sz hStep_sp
  choose stageFn hstage_sz hstage_sp using hStageEx
  obtain ⟨Comp, hComp_sz, hComp_sp⟩ :=
    compose_d_stages stageFn hstage_sz digs inv hstage_sp d le_rfl
  refine ⟨Comp, hComp_sz.trans ?_, hComp_sp⟩
  have hM1 : 1 ≤ M := by omega
  have hst_p : d * ((m * h ^ c - m) * (C_step * M ^ deg_step)) ≤ C_step * M ^ (degM + 3) :=
    (Nat.mul_le_mul_left d (Nat.mul_le_mul ((Nat.sub_le _ _).trans <|
      (Nat.mul_le_mul (by omega : m ≤ M) (by omega : h ^ c ≤ M)).trans_eq (pow_two M).symm)
      (Nat.mul_le_mul_left C_step
        (Nat.pow_le_pow_right hM1 (le_max_left deg_step deg_jmp))))).trans <|
      (show d * (M ^ 2 * (C_step * M ^ degM)) = C_step * (d * M ^ (degM + 2)) by ring) ▸
        Nat.mul_le_mul_left C_step ((Nat.mul_le_mul_right _ (by omega : d ≤ M)).trans_eq (by ring))
  have hjmp_p : d * (C_jmp * (m + h ^ c + d + D + 1) ^ deg_jmp) ≤ C_jmp * M ^ (degM + 3) :=
    (Nat.mul_le_mul_left d (Nat.mul_le_mul_left C_jmp
      ((Nat.pow_le_pow_left (by omega : m + h ^ c + d + D + 1 ≤ M) deg_jmp).trans
        (Nat.pow_le_pow_right hM1 (le_max_right deg_step deg_jmp))))).trans <|
      (show d * (C_jmp * M ^ degM) = C_jmp * (d * M ^ degM) by ring) ▸
        Nat.mul_le_mul_left C_jmp (((Nat.mul_le_mul_right _ (by omega : d ≤ M)).trans_eq
          (pow_succ' M degM).symm).trans (Nat.pow_le_pow_right hM1 (by omega)))
  exact (show d * sStage = d * ((m * h ^ c - m) * (2 * h ^ c * w)) +
      d * ((m * h ^ c - m) * (C_step * M ^ deg_step)) +
      d * (C_jmp * (m + h ^ c + d + D + 1) ^ deg_jmp) by
        dsimp only [sStage]
        ring).trans_le <|
    (Nat.add_le_add (Nat.add_le_add
      ((Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
        (show d * (m * h ^ c * (2 * h ^ c * w)) = 2 * d * m * (h ^ c) ^ 2 * w by ring)) hst_p)
      hjmp_p).trans_eq (by ring)

private theorem complexity_const_bitString_le {n m : ℕ} (v : BitString m) :
    complexity interpretation (fun _ : BitString n => v) ≤ m :=
  (complexity_pi_le (I := interpretation) (fun j (_ : BitString n) => v j)).trans <|
    (Finset.sum_le_sum fun j _ =>
      (Synthesis.of_forall_eq_const (s := inputs n) (v j) fun _ => rfl).complexity_le).trans_eq
      (by simp)

/-- Digit-jump reconstruction circuit (a step of [Umans2003, Sections 6.3-6.4, pp. 21-23]):
a size-`≤ w` list-predictor for `umansQaryPRGBits` yields a circuit computing `x` in size
`≤ 2 * d * m * q ^ 2 * w + C_rec * M ^ deg_rec`. -/
theorem exists_reconstruction_circuit :
    ∃ C_rec deg_rec : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
      {tail : List Bool} [Fact (Irreducible (polyOfBits (tail ++ [true])))]
      (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
      (_ : h ^ c = 2 ^ tail.length)
      {ell m L w r' : ℕ} {ρ : ℝ} (x : Fin (2 ^ ell) → Bool)
      (_ : 2 ^ ell < h ^ d) (hm : 2 ≤ m)
      (g : BitString ((m - 1) * (d * tail.length)) → BitString (L * (d * tail.length)))
      (_ : complexity interpretation g ≤ w)
      (_ : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ))
      (_ : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
      (_ : (1 : ℝ) / ((h ^ c : ℝ) ^ d) +
        4 * (d : ℝ) * ((h ^ c : ℝ) ^ d) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) +
        8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) *
          ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' < 1)
      (_ : ρ ≤ qaryPredictProb (umansQaryPRGBits T (coordEnc encKq) x m)
        ⟨m - 1, Nat.sub_lt (by omega : 0 < m) Nat.one_pos⟩ g),
      complexity interpretation (single fun u : BitString ell => x (BitString.equivFin ell u)) ≤
        2 * d * m * (h ^ c) ^ 2 * w +
          C_rec * (m + h ^ c + d + (d + 1) * r' * d * h + L + r' + ell + 1) ^ deg_rec := by
  obtain ⟨C_dig, deg_dig, hDigAll⟩ := exists_extractDigits_circuit
  obtain ⟨C_st, deg_st, hStAll⟩ := exists_digitJump_stages_circuit
  set degM := max (max deg_dig deg_st) 4
  refine ⟨C_dig + C_st + 2, degM, ?_⟩
  intro E _ _ h c d T _ _ tail _ eKq encKq hcard ell m L w r' ρ x hell hm g hg
    h12 h8 hunion hprob
  have hr' : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 => by
    subst hr0
    simp only [mul_zero, zero_mul, Nat.cast_zero, Nat.zero_div, pow_zero, mul_one] at h12 hunion
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr T.one_lt_h.le
    have hρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left h12 (by positivity)
    have h4 : (1 : ℝ) ≤ (d : ℝ) * (h ^ c : ℝ) ^ d :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr T.d_pos) (one_le_pow₀ (one_le_pow₀ hh1))
    linarith [show (0 : ℝ) ≤ 1 / ((h ^ c : ℝ) ^ d) by positivity,
      show (0 : ℝ) ≤ 8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) by positivity]
  have hρ : 0 < ρ := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.mul_pos d.succ_pos hr'))) h12) (by positivity)
  obtain ⟨R⟩ := exists_goodReferenceCurves T (coordEnc encKq) x (by omega) g hprob h12 h8 hunion
  obtain ⟨c0, -, hc0_eq⟩ := exists_pow_alpha_eq_of_ne_zero T R.C1_zero_ne_zero
  let D := (d + 1) * r' * d * h
  let winW := (m - 1) * (d * (D * tail.length))
  have hwinW_pos : 0 < winW := Nat.mul_pos (by omega) (Nat.mul_pos T.d_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) hr') T.d_pos)
      (lt_trans Nat.zero_lt_one T.one_lt_h)) (pos_of_q_eq_two_pow T.one_lt_q hcard)))
  obtain ⟨D_circ, hD_sz, hD_sp⟩ := hDigAll T (ell := ell) hcard c0
  obtain ⟨Comp, hComp_sz, hComp_sp⟩ := hStAll T eKq encKq hcard x hm g hg hρ hr' h8 R
  let initW : BitString (winW + winW) := Fin.append
    (windowTupleBits T eKq (m := m) x R.C1 0 (stageLevel d T.d_pos 0))
    (windowTupleBits T eKq (m := m) x R.C2 0 (stageLevel d T.d_pos 0))
  let p0 : Fin (d * tail.length + (winW + winW)) :=
    Fin.natAdd (d * tail.length) (Fin.castAdd winW ⟨0, hwinW_pos⟩)
  rw [show single (fun u : BitString ell => x (BitString.equivFin ell u)) =
      (fun y => y ∘ fun _ => p0) ∘ Comp ∘ fun u => Fin.append (D_circ u) initW from
    funext fun u => funext fun b => by
      obtain rfl : b = 0 := Subsingleton.elim _ _
      simp only [Function.comp_apply, single, hD_sp u, initW, hComp_sp, p0, Fin.append_right]
      rw [Fin.append_left]
      exact (bit0_final_window_eq T eKq hcard x hell hm hr' R.C1 hc0_eq u).symm]
  set M := m + h ^ c + d + D + L + r' + ell + 1
  have hM1 : 1 ≤ M := by omega
  have hwq_le : tail.length ≤ h ^ c := hcard ▸ Nat.lt_two_pow_self.le
  have hdig_b : complexity interpretation D_circ ≤ C_dig * M ^ degM :=
    hD_sz.trans <| Nat.mul_le_mul_left C_dig ((Nat.pow_le_pow_left (by omega : _ ≤ M) _).trans
      (Nat.pow_le_pow_right hM1 ((le_max_left _ _).trans (le_max_left _ _))))
  have hinit_b : winW + winW ≤ 2 * M ^ degM :=
    (two_mul winW).symm ▸ Nat.mul_le_mul_left 2 (((Nat.mul_le_mul (by omega : m - 1 ≤ M)
      (Nat.mul_le_mul (by omega : d ≤ M) (Nat.mul_le_mul (by omega : D ≤ M)
        (by omega : tail.length ≤ M)))).trans_eq (by ring)).trans
      (Nat.pow_le_pow_right hM1 (le_max_right _ _)))
  have hst_b : complexity interpretation Comp ≤ 2 * d * m * (h ^ c) ^ 2 * w + C_st * M ^ degM :=
    hComp_sz.trans <| Nat.add_le_add_left (Nat.mul_le_mul_left C_st
      ((Nat.pow_le_pow_left (by omega : _ ≤ M) _).trans
        (Nat.pow_le_pow_right hM1 ((le_max_right _ _).trans (le_max_left _ _))))) _
  refine (complexity_comp_le _ (fun y => y ∘ fun _ : Fin 1 => p0)).trans <|
    (Nat.add_le_add_left (complexity_wiring _).le _).trans <| (add_zero _).trans_le <|
      (complexity_comp_le _ Comp).trans <| ((Nat.add_le_add ((complexity_append_le _ _).trans <|
        Nat.add_le_add hdig_b ((complexity_const_bitString_le initW).trans hinit_b)) hst_b).trans_eq
        (by ring))

/-- Coordinate-encoded `q^d`-ary list-unpredictability (a step of [Umans2003, Sections 6.3-6.4,
Theorem 14, pp. 21-23]): truth tables harder than `2 * d * m * q ^ 2 * w + C_rec * M ^ deg_rec`
make `umansQaryPRGBits` a `(ρ, L, w)`-`q`-ary PRG (prior to binary conversion in `QaryToBinary`). -/
theorem isQaryPRG_umansQaryPRGBits :
    ∃ C_rec deg_rec : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) {wq : ℕ} (encKq : T.Kq ≃ BitString wq)
      {ell m L w r' : ℕ} {ρ : ℝ} (x : Fin (2 ^ ell) → Bool)
      (_ : 2 ^ ell < h ^ d) (_ : 2 ≤ m)
      (_ : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ))
      (_ : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
      (_ : (1 : ℝ) / ((h ^ c : ℝ) ^ d) +
        4 * (d : ℝ) * ((h ^ c : ℝ) ^ d) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) +
        8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) *
          ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' < 1)
      (_ : 2 * d * m * (h ^ c) ^ 2 * w +
        C_rec * (m + h ^ c + d + (d + 1) * r' * d * h + L + r' + ell + 1) ^ deg_rec <
        complexity interpretation (single fun u : BitString ell => x (BitString.equivFin ell u))),
      IsQaryPRG (umansQaryPRGBits T (coordEnc encKq) x m) ρ L w := by
  obtain ⟨C_rec, deg_rec, hRec⟩ := exists_reconstruction_circuit
  refine ⟨C_rec, deg_rec, ?_⟩
  intro E _ _ h c d T wq encKq ell m L w r' ρ x hell hm h12 h8 hunion hhard
  let _ : Fintype T.Kq := Fintype.ofFinite T.Kq
  classical
  have hcard : h ^ c = 2 ^ wq := by
    rw [← T.card_Kq, Nat.card_congr encKq, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  obtain ⟨tail, htail_len, htail_irr⟩ :=
    exists_binaryModulusTail (pos_of_q_eq_two_pow T.one_lt_q hcard)
  have : Fact (Irreducible (polyOfBits (tail ++ [true]))) := ⟨htail_irr⟩
  subst htail_len
  obtain ⟨eKq⟩ := exists_ringEquiv_gf2Field T (tail := tail) hcard
  rw [isQaryPRG_umansQaryPRGBits_iff_last T (coordEnc encKq) x (by omega)]
  intro g hg
  by_contra hgt
  push Not at hgt
  exact absurd (hRec T eKq encKq hcard x hell hm g hg h12 h8 hunion hgt.le)
    (not_le_of_gt hhard)

/-- Every `𝔽₂`-linear bijection `e : BitString k ≃+ BitString k` has size `≤ k * (4 * k + 1)`. -/
theorem complexity_addEquiv_le {k : ℕ} (e : BitString k ≃+ BitString k) :
    complexity interpretation e ≤ k * (4 * k + 1) := by
  classical
  have hlin (j : Fin k) (x : BitString k) :
      e x j = ∑ i ∈ Finset.univ.filter (fun i : Fin k => e (Pi.single i true) j = true), x i := by
    have hx : x = ∑ i : Fin k, if x i then Pi.single i true else 0 := funext fun i' => by
      rw [Finset.sum_apply, Finset.sum_eq_single i'
        (fun i _ hi => by cases x i <;> simp [Pi.single_eq_of_ne (Ne.symm hi)])
        (fun h => absurd (Finset.mem_univ i') h)]
      cases x i'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp
    conv_lhs => rw [hx, map_sum, Finset.sum_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hxi : x i <;> cases hei : e (Pi.single i true) j <;> simp [hei] <;> rfl
  have hbit (j : Fin k) : complexity interpretation (single fun x : BitString k => e x j) ≤
      4 * k + 1 := by
    let S := Finset.univ.filter (fun i : Fin k => e (Pi.single i true) j = true)
    have hsyn := Synthesis.sum (s := inputs k) S (fun i (x : BitString k) => x i) (fun _ => 0)
      (fun i _ => Synthesis.of_mem (Set.mem_range_self i))
    rw [show (fun x : BitString k => ∑ i ∈ S, x i) = fun x => e x j from
      funext fun x => (hlin j x).symm] at hsyn
    refine hsyn.complexity_le.trans ?_
    have hcard : S.card ≤ k := (Finset.card_filter_le _ _).trans_eq (by simp)
    simp only [zero_add, Finset.sum_const, smul_eq_mul]
    omega
  exact (complexity_pi_le (I := interpretation) (fun j (x : BitString k) => e x j)).trans <|
    (Finset.sum_le_sum fun j _ => hbit j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

private theorem addEquiv_size_bound {C0 deg0 m q d D L r' ell wq w : ℕ} (hwq : wq ≤ q) :
    let M := m + q + d + D + L + r' + ell + 1
    let Δ := (m - 1 + L) * (d * wq * (4 * (d * wq) + 1))
    2 * d * m * q ^ 2 * (w + Δ) + C0 * M ^ deg0 ≤
      2 * d * m * q ^ 2 * w + (C0 + 20) * M ^ max deg0 9 := by
  intro M Δ
  have hM1 : 1 ≤ M := by omega
  have hdw : d * wq ≤ M ^ 2 :=
    (Nat.mul_le_mul (by omega : d ≤ M) (by omega : wq ≤ M)).trans_eq (pow_two M).symm
  have h12 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM1
  have hΔ : Δ ≤ 5 * M ^ 5 :=
    (Nat.mul_le_mul (by omega : m - 1 + L ≤ M) <|
      (Nat.mul_le_mul hdw (by omega : 4 * (d * wq) + 1 ≤ 5 * M ^ 2)).trans_eq
        (by rw [← mul_assoc, mul_comm (M ^ 2) 5, mul_assoc, ← pow_add])).trans_eq
      (by rw [← mul_assoc, mul_comm M 5, mul_assoc, ← pow_succ'])
  have hdmq : d * m * q ^ 2 ≤ M ^ 4 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega : d ≤ M) (by omega : m ≤ M))
      (Nat.pow_le_pow_left (by omega : q ≤ M) 2)).trans_eq (by rw [← pow_two, ← pow_add])
  have h2Δ : 2 * d * m * q ^ 2 * Δ ≤ 20 * M ^ 9 := by
    calc 2 * d * m * q ^ 2 * Δ = 2 * (d * m * q ^ 2 * Δ) := by simp only [mul_assoc]
      _ ≤ 2 * (M ^ 4 * (5 * M ^ 5)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hdmq hΔ)
      _ = 10 * (M ^ 4 * M ^ 5) := by
        rw [mul_left_comm (M ^ 4) 5, ← mul_assoc]
        rfl
      _ = 10 * M ^ 9 := by rw [← pow_add]
      _ ≤ 20 * M ^ 9 := Nat.mul_le_mul_right _ (by decide)
  rw [Nat.mul_add]
  exact (Nat.add_le_add (Nat.add_le_add_left (h2Δ.trans (Nat.mul_le_mul_left 20
      (Nat.pow_le_pow_right hM1 (le_max_right _ _)))) _)
    (Nat.mul_le_mul_left C0 (Nat.pow_le_pow_right hM1 (le_max_left _ _)))).trans_eq
    (by rw [add_assoc, ← Nat.add_mul, Nat.add_comm 20 C0])

/-- `q^d`-ary list-unpredictability for arbitrary `𝔽₂`-linear encodings
(`(Fin d → T.Kq) ≃+ BitString _`, a step of [Umans2003, Sections 6.3-6.4, Theorem 14]):
transports `isQaryPRG_umansQaryPRGBits` up to universal polynomial constants. -/
theorem isQaryPRG_umansQaryPRGBits_of_addEquiv :
    ∃ C_rec deg_rec : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) {wq : ℕ} (enc : (Fin d → T.Kq) ≃+ BitString (d * wq))
      {ell m L w r' : ℕ} {ρ : ℝ} (x : Fin (2 ^ ell) → Bool)
      (_ : 2 ^ ell < h ^ d) (_ : 2 ≤ m)
      (_ : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ))
      (_ : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
      (_ : (1 : ℝ) / ((h ^ c : ℝ) ^ d) +
        4 * (d : ℝ) * ((h ^ c : ℝ) ^ d) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) +
        8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) *
          ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' < 1)
      (_ : 2 * d * m * (h ^ c) ^ 2 * w +
        C_rec * (m + h ^ c + d + (d + 1) * r' * d * h + L + r' + ell + 1) ^ deg_rec <
        complexity interpretation (single fun u : BitString ell => x (BitString.equivFin ell u))),
      IsQaryPRG (umansQaryPRGBits T enc.toEquiv x m) ρ L w := by
  obtain ⟨C0, deg0, hBase⟩ := isQaryPRG_umansQaryPRGBits
  refine ⟨C0 + 20, max deg0 9, ?_⟩
  intro E _ _ h c d T wq enc ell m L w r' ρ x hell hm h12 h8 hunion hhard
  let _ : Fintype T.Kq := Fintype.ofFinite T.Kq
  classical
  have hcard : h ^ c = 2 ^ wq := Nat.pow_left_injective T.d_pos.ne' <| by
    have h1 := Nat.card_congr enc.toEquiv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      T.card_Kq, mul_comm, pow_mul] at h1
    exact h1
  obtain ⟨tail, htail_len, htail_irr⟩ :=
    exists_binaryModulusTail (pos_of_q_eq_two_pow T.one_lt_q hcard)
  have : Fact (Irreducible (polyOfBits (tail ++ [true]))) := ⟨htail_irr⟩
  subst htail_len
  obtain ⟨eKq⟩ := exists_ringEquiv_gf2Field T (tail := tail) hcard
  let encKq0 : T.Kq ≃+ BitString tail.length := eKq.toAddEquiv.trans (gf2BitEquiv tail)
  let enc0 : (Fin d → T.Kq) ≃+ BitString (d * tail.length) :=
    { toEquiv := coordEnc encKq0.toEquiv
      map_add' := fun u v => funext fun p => by
        obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective p
        simp [coordEnc, map_add] }
  let φ := enc0.symm.trans enc
  let Δ := (m - 1 + L) * (d * tail.length * (4 * (d * tail.length) + 1))
  have hprg0 := hBase T encKq0.toEquiv x hell hm h12 h8 hunion
    (lt_of_le_of_lt (addEquiv_size_bound (C0 := C0) (deg0 := deg0) (m := m) (q := h ^ c)
      (d := d) (D := (d + 1) * r' * d * h) (L := L) (r' := r') (ell := ell) (wq := tail.length)
      (w := w) (hcard ▸ Nat.lt_two_pow_self.le)) hhard)
  rw [isQaryPRG_umansQaryPRGBits_iff_last T enc.toEquiv x (by omega)]
  intro g hg
  let mapIn (u : BitString ((m - 1) * (d * tail.length))) :=
    blocksEquiv.symm fun k : Fin (m - 1) => φ (block u k)
  let mapOut (u : BitString (L * (d * tail.length))) :=
    blocksEquiv.symm fun k : Fin L => φ.symm (block u k)
  let g' := mapOut ∘ g ∘ mapIn
  have hg'_sz : complexity interpretation g' ≤ w + Δ :=
    ((complexity_comp_le _ _).trans (Nat.add_le_add_right (complexity_comp_le _ _) _)).trans <|
      (Nat.add_le_add (Nat.add_le_add ((complexity_mapBlocks_le (m - 1) φ).trans
        (Nat.mul_le_mul_left _ (complexity_addEquiv_le φ))) hg)
        ((complexity_mapBlocks_le L φ.symm).trans
          (Nat.mul_le_mul_left _ (complexity_addEquiv_le φ.symm)))).trans_eq (by ring)
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hprob_eq : qaryPredictProb (umansQaryPRGBits T enc.toEquiv x m) iLast g =
      qaryPredictProb (umansQaryPRGBits T (coordEnc encKq0.toEquiv) x m) iLast g' := by
    rw [qaryPredictProb_eq, qaryPredictProb_eq]
    refine congrArg (fun s : Finset _ => (#s : ℝ) / _) (Finset.ext fun z => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g', Function.comp_apply, mapOut,
      block_blocksEquiv_symm]
    rw [show mapIn (qaryPrefix (umansQaryPRGBits T (coordEnc encKq0.toEquiv) x m) iLast z) =
        qaryPrefix (umansQaryPRGBits T enc.toEquiv x m) iLast z from
      blocksEquiv.injective <| funext fun k => by
        simp [mapIn, φ, enc0, block_qaryPrefix, umansQaryPRGBits_apply]]
    exact exists_congr fun ℓ =>
      ⟨fun h => by simpa [φ, enc0, umansQaryPRGBits_apply] using congrArg φ.symm h,
       fun h => by simpa [φ, enc0, umansQaryPRGBits_apply] using congrArg φ h⟩
  rw [hprob_eq]
  exact (isQaryPRG_umansQaryPRGBits_iff_last T (coordEnc encKq0.toEquiv) x (by omega)).mp
    hprg0 g' hg'_sz

end ReconstructionTheorem

/-! ### 5. Concrete non-vacuity witness -/

private example :
    jumpIndex 4 3 45 3 ≡ 45 [MOD 4 ^ 3 - 1] ∧
    stageLevel 3 (by decide) 3 = ⟨0, by decide⟩ ∧
    (jumpDigit 4 45 0, jumpDigit 4 45 1, jumpDigit 4 45 2) = (1, 3, 2) :=
  ⟨jumpIndex_d_modEq (by decide) (by decide) (by decide), stageLevel_self 3 (by decide), by decide⟩

end Cslib.Crypto.PRG.Umans
