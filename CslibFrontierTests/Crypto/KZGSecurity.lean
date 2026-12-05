/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.KZG
public import CslibFrontierTests.Crypto.KZG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import Mathlib.NumberTheory.Bertrand

/-!
# Tests and Non-Vacuity Witnesses for Computational KZG Security

Covers word-level KZG algorithms, algebraic bridges, non-vacuity refutations, and axiom guards for
`CslibFrontier.Crypto.Computational.KZG`:

1. **Concrete `ZMod 11` word-level checks:** setup agreement, single- and multi-point opening and
   verification, and additive/scalar homomorphisms.
2. **Non-vacuity refutations:** `not_tSDH_const` (`TSDH` fails on constant group parameters),
   `not_evalBindingSecure_brokenSRS` (`EvalBindingSecure` fails with probability `1` at
   `g1Tau = 0`), and `not_evalBindingSecure_const` (`EvalBindingSecure` fails for `kzgHonestSetup`
   on fixed `d`).
3. **Positive & asymptotic consistency checks:** trivial same-value adversary achieves `0` win
   probability (`succProbability_evalBindingGame_trivialSameVal`), conditional Bertrand-prime
   instantiation of `evalBindingSecure_of_tSDH`, and `#print axioms` hygiene guards.
-/

public section

namespace CslibFrontierTests.Crypto.KZGSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Crypto.Protocols.KZG
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open CslibFrontierTests.Crypto.KZG CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM Polynomial
open scoped ENNReal NNReal

section ConcreteZMod11

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

example :
    kzgSetupWord testPairing d11 3 7 =
      ⟨([1, 7, 5, 2] : List ℕ).map Nat.bits, Nat.bits 7,
        ([1, 7, 5, 2] : List ℕ).map Nat.bits⟩ := by
  rw [show (7 : ℕ) = (7 : ZMod 11).val by decide, kzgSetupWord_eq_toWord]
  simp only [kzgSRSToWord, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
    primeFields, self, smul_eq_mul, mul_one, ZMod.natCast_zmod_val, KZGSRSWord.mk.injEq]
  exact ⟨by decide, by decide, by decide⟩

example :
    kzgSetupWord testPairing d11 3 (7 : ZMod 11).val =
      kzgSRSToWord (KZGSRS.setup testPairing d11 3 7) :=
  kzgSetupWord_eq_toWord testPairing d11 3 7

example :
    let srsW := kzgSetupWord testPairing d11 3 7
    let coeffs := [2, 3, 1]
    let comm := kzgCommitWord testPairing d11 srsW coeffs
    let op := kzgOpenSingleWord testPairing d11 srsW coeffs 4
    kzgVerifySingleWord testPairing d11 srsW comm 4 op.value op.proof = true :=
  kzgVerifySingleWord_openSingleWord testPairing d11 3 7 (by simp) 4

example :
    let q := testPairing.G₀.order d11
    let srsW := kzgSetupWord testPairing d11 3 7
    let coeffs := [2, 3, 1]
    let pts := [2, 4, 6]
    let comm := kzgCommitWord testPairing d11 srsW coeffs
    let ptsYs := pts.map fun z => (z, Polynomial.evalCoeffListMod q z coeffs)
    let pi := kzgOpenMultiWord testPairing d11 srsW pts coeffs
    kzgVerifyMultiWord testPairing d11 srsW comm ptsYs pi = true := by
  refine kzgVerifyMultiWord_openMultiWord testPairing d11 3 7 (by simp) ?_ (by simp)
  decide

example :
    let srsW := kzgSetupWord testPairing d11 3 7
    kzgVerifyMultiWord testPairing d11 srsW (testPairing.G₀.encode d11 (3 : ZMod 11)) [(4, 5)]
        (testPairing.G₀.encode d11 (3 : ZMod 11)) =
      kzgVerifySingleWord testPairing d11 srsW (testPairing.G₀.encode d11 (3 : ZMod 11)) 4 5
        (testPairing.G₀.encode d11 (3 : ZMod 11)) := by
  rw [show (7 : ℕ) = (7 : ZMod 11).val by decide]
  simpa using kzgVerifyMultiWord_singleton testPairing d11 3 (by norm_num) 7 3 4 5 3

end ConcreteZMod11

section NonVacuity

private def tsdhGuessOneAdversary (P : PairingGroupFamily) : P.TSDHAdversary :=
  fun _ d _ _ => pure ⟨0, P.G₀.generator d⟩

private theorem tsdhGuessOneAdversary_isPPT (P : PairingGroupFamily) :
    (tsdhGuessOneAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => TSDHOutput.encode x.groupParameters <$>
      tsdhGuessOneAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput => pure ⟨0, P.G₀.encode x.groupParameters
        (P.G₀.generator x.groupParameters)⟩ := by
    funext x
    simp [tsdhGuessOneAdversary, TSDHOutput.encode]
  rw [TSDHAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have hw := P.G₀.computableInPolyTime_encode_generator hd
  exact ((encTSDHOutputWord_mk_polyTime (.const 0) hw).of_enc_eq fun _ => rfl).isPPTOn

/-- `PairingGroupFamily.TSDH` fails for every constant group setup `fun _ => PMF.pure d` because
guessing `τ = 1` wins with constant nonzero probability `1 / P.G₀.order d`. -/
theorem not_tSDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.TSDH (fun _ => PMF.pure d) (fun _ => deg) := by
  intro hTSDH
  have hneg := hTSDH (tsdhGuessOneAdversary P) (tsdhGuessOneAdversary_isPPT P)
  have hbound (n : ℕ) :
      ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) ≤
        (P.tsdhGame (fun _ => PMF.pure d) (fun _ => deg)
          (tsdhGuessOneAdversary P) n).succProbability := by
    have happly : (1 : ℝ≥0∞) / (Fintype.card (ZMod (P.G₀.order d)) : ℝ≥0∞) ≤
        (P.tsdhGame (fun _ => PMF.pure d) (fun _ => deg) (tsdhGuessOneAdversary P) n) true := by
      simp only [tsdhGame, tsdhGuessOneAdversary, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply,
        PMF.uniformOfFintype_apply]
      refine le_trans ?_ (le_tsum _ (1 : ZMod (P.G₀.order d)))
      simp [KZGSRS.setup, P.pair_generator, one_div]
    have hcard : Fintype.card (ZMod (P.G₀.order d)) = P.G₀.order d := by
      have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
      exact ZMod.card (P.G₀.order d)
    rw [hcard] at happly
    have hnn := ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) happly
    change ((1 / (P.G₀.order d : ℝ≥0∞)).toNNReal : ℝ≥0) ≤ _ at hnn
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_natCast] at hnn
    exact hnn
  have hnot : ¬ Negligible fun _ : ℕ => ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) :=
    not_negligible_const
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
  exact hnot (by negligible using hbound)

private def brokenEquivAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ d _ _ => pure ⟨0, 1, 0, 0, 1, P.G₀.generator d⟩

private theorem brokenEquivAdversary_isPPT (P : PairingGroupFamily) :
    (brokenEquivAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => EvalEquivocation.encode x.groupParameters <$>
      brokenEquivAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput =>
        pure ⟨P.G₀.encode x.groupParameters 0, 1, 0, P.G₀.encode x.groupParameters 0,
          1, P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)⟩ := by
    funext x
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order x.groupParameters).one_lt⟩
    simp only [brokenEquivAdversary, map_pure, EvalEquivocation.encode, ZMod.val_zero, ZMod.val_one]
  rw [EvalBindingAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have h0 := P.G₀.computableInPolyTime_encode_zero hd
  have hg0 := P.G₀.computableInPolyTime_encode_generator hd
  exact ((encEvalEquivocationWord_mk_polyTime h0 (.const 1) (.const 0) h0 (.const 1) hg0).of_enc_eq
    fun _ => rfl).isPPTOn

/-- `PairingGroupFamily.EvalBindingSecure` fails with probability `1` on a degenerate SRS whose
trapdoor `G₁` point is `0` (`KZGSRS.setup P d deg 0`). -/
theorem not_evalBindingSecure_brokenSRS (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.EvalBindingSecure fun _ => PMF.pure ⟨d, deg, KZGSRS.setup P d deg 0⟩ := by
  intro hSec
  have hneg := hSec (brokenEquivAdversary P) (brokenEquivAdversary_isPPT P)
  have hne : (0 : ZMod (P.G₀.order d)) ≠ 1 := by
    have : Fact (1 < P.G₀.order d) := ⟨(P.G₀.prime_order d).one_lt⟩
    exact zero_ne_one
  have hv1 : kzgVerifySingle (KZGSRS.setup P d deg 0) 0 1 0 0 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp [KZGSRS.setup]
  have hv2 : kzgVerifySingle (KZGSRS.setup P d deg 0) 0 1 1 (P.G₀.generator d) = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, zero_smul, zero_sub, one_smul]
    calc P.pair d (-P.G₀.generator d) (P.G₁.generator d)
        = P.pair d ((-1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((1 : ZMod (P.G₀.order d)) • P.G₁.generator d) := by
          rw [neg_one_smul, one_smul]
      _ = ((-1 : ZMod (P.G₀.order d)) * 1) • P.GT.generator d :=
          P.pair_smul_generator_smul_generator _ _
      _ = ((1 : ZMod (P.G₀.order d)) * -1) • P.GT.generator d := by ring_nf
      _ = P.pair d ((1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((-1 : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
          (P.pair_smul_generator_smul_generator _ _).symm
      _ = P.pair d (P.G₀.generator d) (-P.G₁.generator d) := by rw [one_smul, neg_one_smul]
  have hsucc (n : ℕ) :
      (P.evalBindingGame (fun _ => PMF.pure ⟨d, deg, KZGSRS.setup P d deg 0⟩)
        (brokenEquivAdversary P) n).succProbability = 1 := by
    simp [evalBindingGame, brokenEquivAdversary, Game.succProbability, hv1, hv2]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

private def honestGuessOneAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ d _ _ => pure ⟨0, 0, 0, 0, 1, (-1 : ZMod (P.G₀.order d)) • P.G₀.generator d⟩

private theorem honestGuessOneAdversary_isPPT (P : PairingGroupFamily) :
    (honestGuessOneAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => EvalEquivocation.encode x.groupParameters <$>
      honestGuessOneAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput =>
        pure ⟨P.G₀.encode x.groupParameters 0, 0, 0, P.G₀.encode x.groupParameters 0,
          1, P.G₀.encode x.groupParameters (-P.G₀.generator x.groupParameters)⟩ := by
    funext x
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order x.groupParameters).one_lt⟩
    simp only [honestGuessOneAdversary, map_pure, EvalEquivocation.encode, ZMod.val_zero,
      ZMod.val_one, neg_one_smul]
  rw [EvalBindingAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have h0 := P.G₀.computableInPolyTime_encode_zero hd
  have hnegG0 := P.G₀.computableInPolyTime_encode_neg hd
    (P.G₀.computableInPolyTime_encode_generator hd)
  exact ((encEvalEquivocationWord_mk_polyTime h0 (.const 0) (.const 0) h0 (.const 1)
    hnegG0).of_enc_eq fun _ => rfl).isPPTOn

/-- `PairingGroupFamily.EvalBindingSecure` fails for `kzgHonestSetup` on any constant group `d`
since guessing `τ = 1` succeeds with probability `≥ 1 / P.G₀.order d - 1 / 2 ^ n`. -/
theorem not_evalBindingSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.EvalBindingSecure (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg)) := by
  intro hSec
  have hneg := hSec (honestGuessOneAdversary P) (honestGuessOneAdversary_isPPT P)
  have hne : (0 : ZMod (P.G₀.order d)) ≠ 1 := by
    have : Fact (1 < P.G₀.order d) := ⟨(P.G₀.prime_order d).one_lt⟩
    exact zero_ne_one
  have hv1 : kzgVerifySingle (KZGSRS.setup P d deg 1) 0 0 0 0 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp [KZGSRS.setup]
  have hv2 : kzgVerifySingle (KZGSRS.setup P d deg 1) 0 0 1
      ((-1 : ZMod (P.G₀.order d)) • P.G₀.generator d) = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp [KZGSRS.setup]
  have hideal (n : ℕ) :
      ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) ≤
        (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg))
          (honestGuessOneAdversary P) n).succProbability + (1 / 2 ^ n : ℝ≥0) := by
    have hadv := P.evalBindingGame_honest_ideal_advantage_le (fun _ => PMF.pure d) (fun _ => deg)
      (honestGuessOneAdversary P) n
    have htri :
        (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d) (fun _ => deg))
          (honestGuessOneAdversary P) n).succProbability ≤
        (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg))
          (honestGuessOneAdversary P) n).succProbability + (1 / 2 ^ n : ℝ≥0) := by
      have h1 :
          (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d) (fun _ => deg))
            (honestGuessOneAdversary P) n).succProbability ≤
          (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg))
            (honestGuessOneAdversary P) n).succProbability +
          Game.advantage
            (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg))
              (honestGuessOneAdversary P) n)
            (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d) (fun _ => deg))
              (honestGuessOneAdversary P) n) := by
        have htri0 := Game.advantage_triangle
          (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d) (fun _ => deg))
            (honestGuessOneAdversary P) n)
          (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg))
            (honestGuessOneAdversary P) n)
          (PMF.pure false)
        rw [Game.advantage_pure_false, Game.advantage_pure_false,
          Game.advantage_comm (P.evalBindingGame (P.kzgIdealSetup _ _) _ _), add_comm] at htri0
        exact htri0
      exact h1.trans (add_le_add le_rfl hadv)
    have hlow : (1 : ℝ≥0∞) / (Fintype.card (ZMod (P.G₀.order d)) : ℝ≥0∞) ≤
        (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d) (fun _ => deg))
          (honestGuessOneAdversary P) n) true := by
      simp only [evalBindingGame, kzgIdealSetup, honestGuessOneAdversary, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.bind_map, Function.comp_def, PMF.pure_bind,
        PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply]
      have hv2' : kzgVerifySingle (KZGSRS.setup P d deg 1) 0 0 1 (-P.G₀.generator d) = true := by
        simpa only [neg_one_smul] using hv2
      refine le_trans ?_ (le_tsum _ (1 : ZMod (P.G₀.order d)))
      simp [hne, hv1, hv2', one_div]
    have hcard : Fintype.card (ZMod (P.G₀.order d)) = P.G₀.order d := by
      have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
      exact ZMod.card (P.G₀.order d)
    rw [hcard] at hlow
    have hnn := ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) hlow
    change ((1 / (P.G₀.order d : ℝ≥0∞)).toNNReal : ℝ≥0) ≤ _ at hnn
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_natCast] at hnn
    exact hnn.trans htri
  have hnot : ¬ Negligible fun _ : ℕ => ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) :=
    not_negligible_const
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
  exact hnot (by negligible using hideal)

end NonVacuity

section PositiveAndAxioms

/-- Trivial same-value adversary used to witness zero advantage in
`succProbability_evalBindingGame_trivialSameVal`. -/
@[expose] def trivialSameValAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ _ _ _ => pure ⟨0, 0, 0, 0, 0, 0⟩

private theorem trivialSameValAdversary_isPPT (P : PairingGroupFamily) :
    (trivialSameValAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => EvalEquivocation.encode x.groupParameters <$>
      trivialSameValAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput => pure ⟨P.G₀.encode x.groupParameters 0, 0, 0,
        P.G₀.encode x.groupParameters 0, 0, P.G₀.encode x.groupParameters 0⟩ := by
    funext x
    simp [trivialSameValAdversary, EvalEquivocation.encode]
  rw [EvalBindingAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have h0 := P.G₀.computableInPolyTime_encode_zero hd
  exact ((encEvalEquivocationWord_mk_polyTime h0 (.const 0) (.const 0) h0 (.const 0) h0).of_enc_eq
    fun _ => rfl).isPPTOn

theorem succProbability_evalBindingGame_trivialSameVal (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) (n : ℕ) :
    (P.evalBindingGame srsSetup (trivialSameValAdversary P) n).succProbability = 0 := by
  simp [evalBindingGame, trivialSameValAdversary, Game.succProbability]

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : testPairing.G₀.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

example (hTSDH : testPairing.TSDH (fun n => PMF.pure (bertrandPrime n)) fun n => n + 1) :
    testPairing.EvalBindingSecure
      (testPairing.kzgHonestSetup (fun n => PMF.pure (bertrandPrime n)) fun n => n + 1) :=
  evalBindingSecure_of_tSDH hTSDH

/-- info: 'Cslib.Crypto.PairingGroupFamily.kzgVerifySingleWord_openSingleWord' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.kzgVerifySingleWord_openSingleWord

/-- info: 'Cslib.Crypto.PairingGroupFamily.kzgVerifyMultiWord_openMultiWord' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.kzgVerifyMultiWord_openMultiWord

/-- info: 'Cslib.Crypto.PairingGroupFamily.evalBindingSecure_of_tSDH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.evalBindingSecure_of_tSDH

/-- info: 'CslibFrontierTests.Crypto.KZGSecurity.not_tSDH_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_tSDH_const

/-- info: 'CslibFrontierTests.Crypto.KZGSecurity.not_evalBindingSecure_const' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_evalBindingSecure_const

end PositiveAndAxioms

end CslibFrontierTests.Crypto.KZGSecurity
