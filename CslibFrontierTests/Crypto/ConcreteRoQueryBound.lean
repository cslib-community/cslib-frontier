/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational

/-!
# Checked tests for word-oracle distinguisher query bounds

Standalone private regression suite (`0` `public import`s, `0` exported user declarations)
exercising `WordRODistinguisher.exists_queryBound` on an input-reading oracle-PPT distinguisher
under arbitrary (possibly non-computable) `PolynomiallyBounded` length caps.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteRoQueryBound

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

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

open Classical in
example (P : ℕ → Prop) :
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n (x : BitString n) (z : List Bool), z.length ≤ (if P n then n else 0) →
        (roHeadDistinguisher n x z).IsQueryBounded (Q n) := by
  have hmaxX : PolynomiallyBounded (fun n => n) := by fun_prop
  have hmaxT : PolynomiallyBounded (fun n => if P n then n else 0) :=
    PolynomiallyBounded.mono_of_le hmaxX fun n => by by_cases h : P n <;> simp [h]
  obtain ⟨Q, hQcomp, hQbound⟩ := KeyDerivation.WordRODistinguisher.exists_queryBound
    hmaxX hmaxT isPPT_roHeadDistinguisher
  exact ⟨Q, hQcomp, fun n x z hz => hQbound n x z (by simp [encBitString_apply]) hz⟩

end CslibFrontierTests.Crypto.ConcreteRoQueryBound
