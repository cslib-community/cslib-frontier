/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
import CslibFrontier.Crypto.Computational.BonehBoyenSig.Security
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF

/-!
# Tests and nonvacuity witness for Weak Boneh–Boyen `WeakCMA` security

Tests word-level Weak Boneh–Boyen signing, pairing verification, strict-PPT reduction
instantiation, nonvacuity of `Cslib.Crypto.BonehBoyenSig.QSDHHard`, and clean standard axioms.
-/

namespace CslibFrontierTests.Crypto.BonehBoyenSigSecurity

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word-level completeness, algebraic extraction, and positive instantiation -/

-- Word-level completeness specialized to any decodable pairing family and parameter descriptor `d`.
example (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P.toPairingGroupFamily} {sk : SecretKey P.toPairingGroupFamily}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).support)
    (m : ℕ) (hm : (sk.xNat + m : ZMod (P.G₀.order d)) ≠ 0) :
    weakVerifyWord P pk m (weakSignWord P.toPairingGroupFamily sk m) = true :=
  weakVerifyWord_weakSignWord P n d hkeys m hm

-- Uniqueness / extraction from any accepted word-level signature.
example (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (α : (ZMod (P.G₀.order d))ˣ)
    (x : ZMod (P.G₀.order d)) (m : ℕ) (σWord : List Bool)
    (hver : weakVerifyWord P
      ⟨d, P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ m σWord = true) :
    x + (m : ZMod (P.G₀.order d)) ≠ 0 ∧
      σWord = P.G₀.encode d (((x + (m : ZMod (P.G₀.order d)))⁻¹ *
        (α : ZMod (P.G₀.order d))) • P.G₀.generator d) :=
  eq_encode_inv_of_weakVerifyWord P d α x m σWord hver

-- Concrete `ZMod 7` verification boundary test via `weakVerify` and `weakSignVal`.
example :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    weakVerify (LinearMap.mul (ZMod 7) (ZMod 7)) (3 : ZMod 7) (1 : ZMod 7) (2 : ZMod 7) (1 : ZMod 7)
      (weakSignVal (3 : ZMod 7) (2 : ZMod 7) (1 : ZMod 7)) :=
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  weakVerify_weakSignVal (LinearMap.mul (ZMod 7) (ZMod 7)) 3 1 (x := (2 : ZMod 7))
    (m := (1 : ZMod 7)) (by decide +revert)

-- Positive security instantiation: `QSDHHard` implies `WeakCMA` for polynomially sized setups.
example (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    WeakCMA P setup :=
  hqsdh.weakCma P setup hsetup

example (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (deg : ℕ → ℕ) (hdeg : PolynomiallyBounded deg)
    (A : WeakForger P.toPairingGroupFamily) (hA : A.IsPPT)
    (hbound : ∀ n, ∀ d ∈ (setup n).support,
      ∀ res ∈ (ProbComp.eval (A.commit n d)).support, res.1.length ≤ deg n) :
    Negligible fun n => Game.succProbability (weakCmaGame P setup A n) :=
  hqsdh.weakCma_bounded P setup deg hdeg A hA hbound

/-! ### Nonvacuity of `BonehBoyenSig.QSDHHard` -/

/-- Constant guessing adversary for `q`-SDH: outputs `c = 0` and `g₀`. This succeeds whenever
the secret exponent satisfies `x = 1`, i.e. with probability `1 / q`. -/
private def guessGen (P : PairingGroupFamily) : QSDHAdversary P :=
  fun _ inp => pure (0, P.G₀.encode inp.desc (P.G₀.generator inp.desc))

private theorem guessGen_isPPT (P : PairingGroupFamily) : (guessGen P).IsPPT := by
  have hraw : ComputableInPolyTime (fun x : QSDHInput P => (x.desc, (x.powers, x.uWord)))
      (encQSDHInput P) (encProd P.G₀.encDesc (encProd (encList encBits) encBits)) :=
    ComputableInPolyTime.of_eq
      (encIn := encQSDHInput P) (encOut := encProd P.G₀.encDesc (encProd (encList encBits) encBits))
      fun _ => rfl
  have hid := ComputableInPolyTime.id' (encIn := encProd encUnary (encQSDHInput P))
  have hd : ComputableInPolyTime (fun p : ℕ × QSDHInput P => p.2.desc)
      (encProd encUnary (encQSDHInput P)) P.G₀.encDesc :=
    (hraw.comp hid.snd').fst'
  have h0 : ComputableInPolyTime (fun _ : ℕ × QSDHInput P => (0 : ℕ))
      (encProd encUnary (encQSDHInput P)) encNat :=
    ComputableInPolyTime.const 0
  have hg₀ : ComputableInPolyTime
      (fun p : ℕ × QSDHInput P => P.G₀.encode p.2.desc (P.G₀.generator p.2.desc))
      (encProd encUnary (encQSDHInput P)) encBits :=
    P.G₀.computableInPolyTime_encode_generator hd
  exact (h0.prod hg₀).isPPTOn

private theorem succProbability_qsdhGame_guessGen (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (qsdhGame P deg (fun _ => PMF.pure d) (guessGen P) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
  simp only [qsdhGame, qsdhExperiment, guessGen, ProbComp.eval_pure, pmf_norm, PMF.pure_bind]
  have heq : ∀ x : ZMod (P.G₀.order d),
      (x + ((0 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 ∧
        P.G₀.encode d (P.G₀.generator d) =
          P.G₀.encode d ((x + ((0 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)) ↔
      x = 1 := by
    intro x
    constructor
    · rintro ⟨hx0, henc⟩
      have hg := P.G₀.encode_injective d henc
      have h1 : (1 : ZMod (P.G₀.order d)) • P.G₀.generator d =
          (x + 0)⁻¹ • P.G₀.generator d := by
        simpa only [one_smul, Nat.cast_zero] using hg
      have hsc := P.G₀.smul_generator_injective d h1
      have hx0' : x ≠ 0 := by simpa only [Nat.cast_zero, add_zero] using hx0
      have hmul := congrArg (· * x) hsc
      simpa only [one_mul, add_zero, inv_mul_cancel₀ hx0'] using hmul
    · rintro rfl
      rw [Nat.cast_zero, add_zero, inv_one, one_smul]
      exact ⟨one_ne_zero, rfl⟩
  simp only [heq]
  rw [Game.succProbability, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply,
    ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **`QSDHHard` fails for every fixed pairing group**, since `guessGen` succeeds with constant
probability `1 / q`. -/
theorem not_qsdhHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ QSDHHard P (fun _ => PMF.pure d) := by
  intro hQSDH
  have hneg := hQSDH (fun _ => 0) (PolynomiallyBounded.const 0) (guessGen P) (guessGen_isPPT P)
  simp only [succProbability_qsdhGame_guessGen] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) hneg

/-! ### Axiom checks -/

/-- info: 'Cslib.Crypto.BonehBoyenSig.computableInPolyTime_weakSignWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.computableInPolyTime_weakSignWord

/-- info: 'Cslib.Crypto.BonehBoyenSig.computableInPolyTime_weakVerifyWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.computableInPolyTime_weakVerifyWord

/-- info: 'Cslib.Crypto.BonehBoyenSig.isPPTOn_weakKeyGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.isPPTOn_weakKeyGen

/-- info: 'Cslib.Crypto.BonehBoyenSig.weakVerifyWord_weakSignWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.weakVerifyWord_weakSignWord

/-- info: 'Cslib.Crypto.BonehBoyenSig.eq_encode_inv_of_weakVerifyWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.eq_encode_inv_of_weakVerifyWord

/-- info: 'Cslib.Crypto.BonehBoyenSig.isPPT_qsdhAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.isPPT_qsdhAdversary

/-- info: 'Cslib.Crypto.BonehBoyenSig.succProbability_weakCmaGame_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.succProbability_weakCmaGame_le

/-- info: 'Cslib.Crypto.BonehBoyenSig.QSDHHard.weakCma_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.QSDHHard.weakCma_bounded

/-- info: 'Cslib.Crypto.BonehBoyenSig.QSDHHard.weakCma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.BonehBoyenSig.QSDHHard.weakCma

/-- info: 'CslibFrontierTests.Crypto.BonehBoyenSigSecurity.not_qsdhHard_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CslibFrontierTests.Crypto.BonehBoyenSigSecurity.not_qsdhHard_const

end CslibFrontierTests.Crypto.BonehBoyenSigSecurity
