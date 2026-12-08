/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.KeyDerivation.Concrete
import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform

/-!
# Checked tests for concrete key derivation and generalized RO query bounds

Standalone private regression suite (`0` `public import`s, `0` exported user declarations)
exercising plain-KDF conditional transfer steps on `ZMod 3`, constant-derivation KDF refutation
(`1 / 4 < 1 / 2`), Leftover Hash Lemma extraction without `Finite Side` (`1 / 2 ^ 129`),
unconditional singleton guessing bounds, and generalized `WordRODistinguisher.exists_queryBound`
on an input-reading oracle-PPT distinguisher.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteKdfRo

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

private noncomputable def zmod3PairLaw : PMF (ZMod 3 × ZMod 3) := do
  let x ← PMF.uniformOfFintype (ZMod 3)
  let y ← PMF.uniformOfFintype (ZMod 3)
  return (x, y)

private theorem realOutput_zmod3_eq (D : ZMod 3 → ZMod 3 → PMF Bool) :
    KeyDerivation.realOutput zmod3PairLaw Prod.fst (fun p => p.1 + p.2) D =
      KeyDerivation.idealOutput zmod3PairLaw Prod.fst (PMF.uniformOfFintype (ZMod 3)) D := by
  simp only [KeyDerivation.realOutput, KeyDerivation.idealOutput, zmod3PairLaw, pmf_norm,
    PMF.bind_const]
  exact congrArg _ (funext fun x => PMF.uniformOfFintype_bind_add_left x fun z => D x z)

example (encX encZ : ZMod 3 ↪ List Bool) :
    Game.IndistinguishableWithin
      (fun W n => distinguishingGame
        (KeyDerivation.realEnsemble encX encZ (fun _ => zmod3PairLaw) Prod.fst
          (fun p => p.1 + p.2) n) (W n))
      (fun W n => distinguishingGame
        (KeyDerivation.idealEnsemble encX encZ (fun _ => zmod3PairLaw) Prod.fst
          (fun _ => PMF.uniformOfFintype (ZMod 3)) n) (W n))
      (fun (_ : ℕ) (_ : Unit) (_ : ℕ → List Bool → ProbComp Bool) => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (KeyDerivation.realGame (fun _ => zmod3PairLaw)
        ((fun x : ZMod 3 => decide (x = 0)) ∘ Prod.fst) (fun p => p.1 + p.2))
      (KeyDerivation.idealGame (fun _ => zmod3PairLaw)
        ((fun x : ZMod 3 => decide (x = 0)) ∘ Prod.fst)
        (fun _ => PMF.uniformOfFintype (ZMod 3)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hconc : Game.IndistinguishableWithin
      (KeyDerivation.realGame (fun _ => zmod3PairLaw) Prod.fst (fun p => p.1 + p.2))
      (KeyDerivation.idealGame (fun _ => zmod3PairLaw) Prod.fst
        (fun _ => PMF.uniformOfFintype (ZMod 3)))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun _ _ D _ => by
      simp [KeyDerivation.realGame, KeyDerivation.idealGame, realOutput_zmod3_eq]
  exact
    ⟨KeyDerivation.indistinguishableWithin_realEnsemble_of_reduction (mapRes := fun _ _ => ())
        hconc (fun _ _ _ _ => trivial),
     KeyDerivation.indistinguishableWithin_comp_info_of_reduction (mapRes := fun _ _ => ())
        hconc (fun _ _ _ _ => trivial)⟩

example :
    ¬ Game.IndistinguishableWithin
        (KeyDerivation.realGame (fun _ => PMF.pure ()) id (fun _ => false))
        (KeyDerivation.idealGame (fun _ => PMF.pure ()) id (fun _ => PMF.uniformOfFintype Bool))
        (fun (_ : ℕ) (_ : Unit) (_ : KeyDerivation.Distinguisher Unit Bool) => True)
        (fun _ _ => 1 / 4) := by
  intro h
  have hle := h 0 () (fun _ _ z => pure z) trivial
  have h1 : KeyDerivation.realGame (fun _ => PMF.pure ()) id (fun _ => false)
      (fun _ _ z => pure z) 0 = PMF.pure false := by
    simp [KeyDerivation.realGame, KeyDerivation.realOutput]
  have h2 : KeyDerivation.idealGame (fun _ => PMF.pure ()) (id : Unit → Unit)
      (fun _ => PMF.uniformOfFintype Bool) (fun _ _ z => pure z) 0 = PMF.uniformOfFintype Bool := by
    simp [KeyDerivation.idealGame, KeyDerivation.idealOutput]
  rw [h1, h2] at hle
  have hadv : Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) = 1 / 2 := by
    apply NNReal.eq
    rw [Game.coe_guessingAdvantage]
    simp
  rw [hadv] at hle
  exact absurd (NNReal.coe_le_coe.mpr hle) (by norm_num)

example {Side Input Seed : Type} [Fintype Input] [Finite Seed]
    (side : ℕ → PMF Side) (source : ℕ → Side → PMF Input) (seed : ℕ → PMF Seed)
    (hash : Seed → Input → BitString 128) (hhash : ∀ n, IsTwoUniversal (seed n) hash)
    (hsource : ∀ n, ∀ info ∈ (side n).support, PMF.IsSource (source n info) 384 0) :
    Game.IndistinguishableWithin
      (KeyDerivation.realGame (fun n => KeyDerivation.extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun ((_, x), s) => hash s x))
      (KeyDerivation.idealGame (fun n => KeyDerivation.extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun _ => PMF.uniformOfFintype (BitString 128)))
      (fun (_ : ℕ) (_ : Unit) (_ : KeyDerivation.Distinguisher (Side × Seed) (BitString 128)) =>
        True)
      (fun _ _ => 1 / 2 ^ 129) := by
  have hk : ∀ _ : ℕ, Real.logb 2 (Fintype.card (BitString 128)) +
      2 * Real.logb 2 (((1 : ℝ≥0) / 2 ^ 128 : ℝ≥0) : ℝ)⁻¹ ≤ 384 := by
    intro _
    have hcard : (Fintype.card (BitString 128) : ℝ) = (2 : ℝ) ^ (128 : ℕ) := by
      dsimp only [BitString]
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hinv : (((1 : ℝ≥0) / 2 ^ 128 : ℝ≥0) : ℝ)⁻¹ = (2 : ℝ) ^ (128 : ℕ) := by
      rw [one_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, inv_inv]
    rw [hcard, hinv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  refine (KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le side source seed hash hhash
    (fun _ => 384) (fun _ => 0) (fun _ => 1 / 2 ^ 128) (fun _ => by positivity) hsource hk).mono
    fun _ _ => by
      rw [zero_add, div_div, ← pow_succ]

example (A : KeyDerivation.GuessFamilyAdversary (fun _ => BitString 64)
    (fun _ => BitString (64 + 128))) :
    Game.succProbability (KeyDerivation.guessOutput (PMF.uniformOfFintype (BitString (64 + 128)))
      (Fin.take 64 (Nat.le_add_right 64 128)) (A 0)) ≤ 1 / 2 ^ 128 :=
  KeyDerivation.succWithin_guessOutput_bitString_take (fun _ => 64) (fun _ => 128) 0 () A trivial

example (A : KeyDerivation.GuessFamilyAdversary (fun _ => Unit) (fun _ => ZMod 11)) :
    Game.succProbability (KeyDerivation.guessOutput (PMF.uniformOfFintype (ZMod 11))
      (fun _ => ()) (A 0)) ≤ 1 / 11 := by
  simpa using KeyDerivation.succWithin_guessOutput_uniform_const
    (S := fun _ => ZMod 11) (X := fun _ => Unit) (fun _ => ()) 0 () A trivial

example (p : PMF (ZMod 5))
    (A : KeyDerivation.GuessFamilyAdversary (fun _ => ZMod 5) (fun _ => ZMod 5 × ZMod 11)) :
    Game.succProbability (KeyDerivation.guessOutput
      (p.bind fun x => (PMF.uniformOfFintype (ZMod 11)).map (x, ·)) Prod.fst (A 0)) ≤ 1 / 11 := by
  simpa using KeyDerivation.succWithin_guessOutput_prod_fst
    (X := fun _ => ZMod 5) (Y := fun _ => ZMod 11) (fun _ => p) 0 () A trivial

private def roHeadDistinguisher : KeyDerivation.WordRODistinguisher (fun n => BitString n) :=
  fun _ _ key => pure (key.headD false)

example (n : ℕ) (x : BitString n) :
    roHeadDistinguisher n x [false] ≠ roHeadDistinguisher n x [true] := by
  intro h
  have h' := congrArg (fun p => (ProbOracleComp.runWith
    (fun (_ : Unit × List Bool) (_ : Unit) => PMF.pure ([], ())) p ()).map Prod.fst true) h
  simp [roHeadDistinguisher, ProbOracleComp.runWith_pure] at h'

private theorem isPPT_roHeadDistinguisher :
    roHeadDistinguisher.IsPPT (fun n => encBitString n) := by
  change IsOraclePPTOn (Operation := Unit) (KeyDerivation.encWordROInput (fun n => encBitString n))
    encBool (fun p => pure (p.key.headD false))
  have hc : ComputableInPolyTime
      (fun p : KeyDerivation.WordROInput (fun n => BitString n) => p.key.headD false)
      (KeyDerivation.encWordROInput (fun n => encBitString n)) encBool := by
    let toRaw : KeyDerivation.WordROInput (fun n => BitString n) → ℕ × List Bool × List Bool :=
      fun p => (p.secParam, encBitString p.secParam p.sideInfo, p.key)
    have hraw : ComputableInPolyTime toRaw
        (KeyDerivation.encWordROInput (fun n => encBitString n))
        (encProd encUnary (encProd encBits encBits)) :=
      ComputableInPolyTime.of_eq fun p => by
        simp [toRaw, KeyDerivation.encWordROInput_apply, encProd_apply]
    have hkey : ComputableInPolyTime
        (fun p : KeyDerivation.WordROInput (fun n => BitString n) => p.key)
        (KeyDerivation.encWordROInput (fun n => encBitString n)) encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp hraw)
    exact (show ComputableInPolyTime (fun bs : List Bool => bs.headD false) encBits encBool by
      fun_prop).comp hkey
  exact hc.isOraclePPTOn

example :
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n (x : BitString n) (z : List Bool), z.length ≤ n →
        (roHeadDistinguisher n x z).IsQueryBounded (Q n) := by
  obtain ⟨Q, hQcomp, hQbound⟩ := KeyDerivation.WordRODistinguisher.exists_queryBound
    (maxX := fun n => n) (maxT := fun n => n) .id' .id' isPPT_roHeadDistinguisher
  exact ⟨Q, hQcomp, fun n x z hz => hQbound n x z (by simp [encBitString_apply]) hz⟩

end CslibFrontierTests.Crypto.ConcreteKdfRo
