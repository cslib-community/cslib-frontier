/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.MillerRabin.Concrete
public import CslibFrontier.Crypto.Computational.RSAAttacks.Concrete
public import CslibFrontier.Crypto.Computational.RSAHalfPredicate.Concrete
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Concrete

/-!
# Concrete tests for RSA predicates, unit inversion, plain RSA attacks, and Miller–Rabin

Exercises all four concrete RSA and primality modules on finite parameters (`N = 15 = 3 * 5`,
`m = 9`, `m = 15`, prime `7`) with zero `False` or refutable premises:
* `CslibFrontier/Crypto/Computational/RSAHalfPredicate/Concrete.lean`: exact
  `rsaLSBGame`/`rsaHalfGame` equality, `e = 1` inverter half oracle (`halfOracleOfInverter`),
  and `< 1 / 2` / `< 1` refutations;
* `CslibFrontier/Crypto/Computational/RSAUnitInversion/Concrete.lean`: exact `7 / 15` non-unit
  fraction sharpness via `rsaNonUnitOnlyInverter` and converse transfer
  `rsaInversion_succWithin_of_nonUnitFrac_le`;
* `CslibFrontier/Crypto/Computational/RSAAttacks/Concrete.lean`: small-message
  (`M = 2, e = 3, 2 ^ 3 ≤ 15`), common-modulus (`e₁ = 3, e₂ = 5`), and known-totient factoring
  and RSA inversion refutations;
* `CslibFrontier/Crypto/Computational/MillerRabin/Concrete.lean`: `(4 ^ t)⁻¹` soundness, exact
  `1 / 16` tightness at `n = 9, t = 2`, `4 / 225` strong-liar lower bound at `n = 15, t = 2`, and
  `0` false-negative error.
-/

public section

namespace Cslib.Crypto.Tests

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Concrete test RSA parameters (`N = 15 = 5 * 3, e = d = 1`). -/
def rsa15e1 : RSADesc where
  p := 5
  q := 3
  e := 1
  d := 1
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete test RSA parameters (`N = 15 = 5 * 3, e = d = 3`). -/
def rsa15e3 : RSADesc where
  p := 5
  q := 3
  e := 3
  d := 3
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Constant generator returning `rsa15e1`. -/
noncomputable def gen15e1 : RSAGen := fun _ => PMF.pure rsa15e1

/-- Constant generator returning `rsa15e3`. -/
noncomputable def gen15e3 : RSAGen := fun _ => PMF.pure rsa15e3

/-! ### RSAHalfPredicate checks -/

private def idInverter : RSAInverter := fun _ _ y => pure y

private theorem isPPT_idInverter : idInverter.IsPPT := by
  have hval : ComputableInPolyTime (fun x : RSAInput => (x.challenge : ℕ))
      encRSAInput encNat :=
    RSAInput.computableInPolyTime_challenge_val ComputableInPolyTime.id'
  refine hval.isPPTOn.congr fun x => ?_
  simp only [idInverter, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
    Function.comp_def]

private theorem eval_idInverter_15 (desc : RSADesc) (h : desc ∈ (gen15e1 0).support)
    (x : Fin desc.modulus) :
    ProbComp.eval (idInverter 0 desc.publicKey (desc.publicKey.eval x)) = PMF.pure x := by
  have hd : desc = rsa15e1 := by simpa [gen15e1] using h
  subst hd
  have hev : rsa15e1.publicKey.eval x = x := by
    ext
    rw [RSAPublicKey.val_eval, rsaEval]
    simp only [RSADesc.publicKey, rsa15e1, pow_one]
    exact Nat.mod_eq_of_lt x.isLt
  simp [idInverter, hev]

theorem halfPredicate_id_refutes_half_guessing :
    ¬ Game.IndistinguishableWithin (rsaHalfGame gen15e1)
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun (_ : ℕ) (_ : Unit) H => H.IsPPT) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_rsaHalf_indistinguishableWithin_of_inverter 0 () idInverter (eval_idInverter_15)
    (isPPT_halfOracleOfInverter isPPT_idInverter) (by norm_num)

theorem halfPredicate_id_refutes_lsb_guessing :
    ¬ Game.IndistinguishableWithin (rsaLSBGame gen15e1)
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun (_ : ℕ) (_ : Unit) L => L.IsPPT) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro hlsb
  have hhalf := rsaHalf_guessing_indistinguishableWithin_of_lsb (fun _ r => r)
    (fun n desc h => by
      have hd : desc = rsa15e1 := by simpa [gen15e1] using h
      subst hd
      decide)
    hlsb
    (fun _ _ _ hH => isPPT_halfToLSBPredictor hH)
  exact halfPredicate_id_refutes_half_guessing hhalf

theorem halfPredicate_id_refutes_rsaInversion :
    ¬ Game.SuccWithin (rsaInversionGame gen15e1)
      (fun (_ : ℕ) (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hodd : ∀ desc ∈ (gen15e1 0).support, Odd desc.modulus := by
    intro desc h
    have hd : desc = rsa15e1 := by simpa [gen15e1] using h
    subst hd
    decide
  have hcorr : ∀ desc ∈ (gen15e1 0).support, ∀ w : Fin desc.modulus,
      ProbComp.eval (halfOracleOfInverter idInverter 0 desc.publicKey (desc.publicKey.eval w)) =
        PMF.pure (decide (desc.modulus < 2 * w)) := by
    intro desc h w
    simp [halfOracleOfInverter, eval_idInverter_15 desc h w]
  exact not_rsaInversion_succWithin_of_alwaysCorrect_halfPredictor 0 ()
    (halfOracleOfInverter idInverter) hodd hcorr
    (isPPT_lsbInverter_halfToLSBPredictor (isPPT_halfOracleOfInverter isPPT_idInverter))
    (by norm_num)

/-! ### RSAUnitInversion checks -/

theorem unitInversion_nonUnitFrac_15 :
    ((rsa15e3.modulus - rsa15e3.modulus.totient : ℕ) : ℝ≥0) / rsa15e3.modulus = 7 / 15 := by
  have hm : rsa15e3.modulus = 15 := by decide
  have ht : rsa15e3.modulus.totient = 8 := by decide
  rw [ht, hm]
  norm_num

theorem unitInversion_nonUnitOnly_zero_on_units :
    Game.succProbability (rsaUnitInversionGame gen15e3 rsaNonUnitOnlyInverter 0) = 0 :=
  succProbability_rsaUnitInversionGame_rsaNonUnitOnlyInverter gen15e3 0

theorem unitInversion_nonUnitOnly_refutes_below_7_15 :
    ¬ Game.SuccWithin (rsaInversionGame gen15e3)
      (fun (_ : ℕ) (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 3 : ℝ≥0)) :=
  not_rsaInversion_succWithin_lt_nonUnitFrac 0 () (7 / 15)
    (fun desc h => by
      have hd : desc = rsa15e3 := by simpa [gen15e3] using h
      subst hd
      exact unitInversion_nonUnitFrac_15.ge)
    isPPT_rsaNonUnitOnlyInverter (by norm_num)

theorem unitInversion_converse_lifts_unit_bound :
    Game.SuccWithin (rsaInversionGame gen15e3)
      (fun (_ : ℕ) (_ : Unit) A => A = rsaNonUnitOnlyInverter) (fun _ _ => (7 / 15 : ℝ≥0)) := by
  have hunit : Game.SuccWithin (rsaUnitInversionGame gen15e3)
      (fun (_ : ℕ) (_ : Unit) A => A = rsaNonUnitOnlyInverter) (fun _ _ => 0) := by
    intro n _ A hA
    subst hA
    exact (succProbability_rsaUnitInversionGame_rsaNonUnitOnlyInverter gen15e3 n).le
  simpa only [zero_add] using rsaInversion_succWithin_of_nonUnitFrac_le
    (δ := fun _ _ => (7 / 15 : ℝ≥0)) hunit fun _ _ desc h => by
      have hd : desc = rsa15e3 := by simpa [gen15e3] using h
      subst hd
      exact unitInversion_nonUnitFrac_15.le

/-! ### RSAAttacks checks -/

theorem rsaAttacks_smallMsg_refutes :
    ¬ Game.SuccWithin (smallMsgRsaInversionGame gen15e3 (fun _ => 2))
      (fun (_ : ℕ) (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_smallMsgRsaInversion_succWithin_lt 0 () 3
    (fun desc h => by
      have hd : desc = rsa15e3 := by simpa [gen15e3] using h
      subst hd
      refine ⟨rfl, by decide, by decide⟩)
    (isPPT_smallMsgRootInverter 3) (by norm_num)

theorem rsaAttacks_commonModulus_refutes :
    ¬ Game.SuccWithin (commonModulusGame fun _ => PMF.pure (rsa15e3, 5))
      (fun (_ : ℕ) (_ : Unit) A => IsPPTOn (encProd encUnary
          (encProd encRSAPublicKey (encProd encNat (encProd encNat encNat)))) encNat
        (fun x => A x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_commonModulus_succWithin_lt 0 ()
    (fun p hp => by
      have hp' : p = (rsa15e3, 5) := by simpa using hp
      subst hp'
      decide)
    isPPTOn_commonModulusAttacker (by norm_num)

theorem rsaAttacks_knownTotient_factoring_refutes :
    ¬ Game.SuccWithin (knownTotientFactoringGame gen15e3)
      (fun (_ : ℕ) (_ : Unit) A =>
        IsPPTOn (encProd encUnary (encProd encNat encNat)) (encProd encNat encNat)
          (fun x => A x.1 x.2.1 x.2.2))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_knownTotientFactoring_succWithin_lt 0 () isPPTOn_knownTotientFactorer (by norm_num)

theorem rsaAttacks_knownTotient_rsaInversion_refutes :
    ¬ Game.SuccWithin (knownTotientRsaInversionGame gen15e3)
      (fun (_ : ℕ) (_ : Unit) A => IsPPTOn (encProd encUnary (encProd encRSAPublicKey
          (encProd encNat encNat))) encNat
        (fun x => A x.1 x.2.1 x.2.2.1 x.2.2.2))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_knownTotientRsaInversion_succWithin_lt 0 () isPPTOn_knownTotientRsaInverter (by norm_num)

/-! ### MillerRabin checks -/

theorem millerRabin_soundness_2_rounds :
    Game.SuccWithin (millerRabinFoolGame fun _ => 2)
      (fun (_ : ℕ) (_ : Unit) A => IsPPTOn encUnary encNat A) (fun _ _ => (1 / 16 : ℝ≥0)) := by
  simpa only [show ((4 ^ 2 : ℝ≥0)⁻¹) = (1 / 16 : ℝ≥0) by norm_num] using
    millerRabinFool_succWithin_quarter_pow (fun _ => 2)
      (fun (_ : ℕ) (_ : Unit) A => IsPPTOn encUnary encNat A)

theorem millerRabin_tightness_nine :
    ¬ Game.SuccWithin (millerRabinFoolGame fun _ => 2)
      (fun (_ : ℕ) (_ : Unit) A => IsPPTOn encUnary encNat A) (fun _ _ => (1 / 32 : ℝ≥0)) :=
  not_millerRabinFool_succWithin_lt_quarter_pow 0 ()
    (isPPTOn_constCandidate 9) (by norm_num)

theorem millerRabin_liar_lower_15 :
    ¬ Game.SuccWithin (millerRabinFoolGame fun _ => 2)
      (fun (_ : ℕ) (_ : Unit) A => IsPPTOn encUnary encNat A) (fun _ _ => (1 / 100 : ℝ≥0)) :=
  not_millerRabinFool_succWithin_lt_odd_liar 0 () 15
    (by decide) (by decide) (by decide) (isPPTOn_constCandidate 15) (by norm_num)

theorem millerRabin_prime_zero_fn :
    Game.succProbability (millerRabinFalseNegativeGame (fun _ => 2) (constCandidate 7) 0) = 0 :=
  succProbability_millerRabinFalseNegativeGame_eq_zero _ _ _

end Cslib.Crypto.Tests
