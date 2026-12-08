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
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.Uniform

/-!
# Checked tests for concrete LHL key derivation and generalized RO query bounds

Standalone private regression suite (`0` `public import`s, `0` exported user declarations)
exercising `KeyDerivation.indistinguishableWithin_extractorKDF` and
`KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le` on a concrete growing
two-universal linear-hash family (`4 * (n + 1) → n + 1` bits via
`BitString.LinearHash.isTwoUniversal_flat` with `Side := fun _ => ℕ`) in the `< 1` regime and
its asymptotic bridge, plus generalized `WordRODistinguisher.exists_queryBound` on an
input-reading oracle-PPT distinguisher.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteKdfRo

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

private noncomputable def lhlSeed (n : ℕ) : PMF (BitString ((n + 1) * (4 * (n + 1)))) :=
  PMF.uniformOfFintype _

private def lhlHash (n : ℕ) (seed : BitString ((n + 1) * (4 * (n + 1))))
    (x : BitString (4 * (n + 1))) : BitString (n + 1) :=
  BitString.LinearHash.hash (BitString.blocksEquiv (m := n + 1) (k := 4 * (n + 1)) seed) x

private noncomputable def lhlSample (n : ℕ) :
    PMF (KeyDerivation.ExtractorSample ℕ (BitString (4 * (n + 1)))
      (BitString ((n + 1) * (4 * (n + 1))))) :=
  KeyDerivation.extractorSample (PMF.pure n)
    (fun _ => PMF.uniformOfFintype (BitString (4 * (n + 1)))) (lhlSeed n)

private theorem isSource_lhlInput (n : ℕ) :
    PMF.IsSource (PMF.uniformOfFintype (BitString (4 * (n + 1)))) (4 * (n + 1) : ℕ) 0 := by
  rw [PMF.isSource_zero_iff, PMF.minEntropy_uniformOfFintype]
  have hcard : (Fintype.card (BitString (4 * (n + 1))) : ℝ) = (2 : ℝ) ^ (4 * (n + 1)) := by
    simp [BitString]
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

example :
    Game.IndistinguishableWithin
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.realOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input) (D n))
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.idealOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1))) (D n))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun n _ => (1 : ℝ≥0) / 2 ^ (n + 2)) ∧
    Game.Indistinguishable
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.realOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input) (D n))
      (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool) n =>
        KeyDerivation.idealOutput (lhlSample n)
          (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1))) (D n))
      (fun _ => True) := by
  have hk : ∀ n : ℕ, Real.logb 2 (Fintype.card (BitString (n + 1))) +
      2 * Real.logb 2 (((1 : ℝ≥0) / 2 ^ (n + 1) : ℝ≥0) : ℝ)⁻¹ ≤ (4 * (n + 1) : ℕ) := by
    intro n
    have hcard : (Fintype.card (BitString (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) := by
      simp [BitString]
    have hinv : (((1 : ℝ≥0) / 2 ^ (n + 1) : ℝ≥0) : ℝ)⁻¹ = (2 : ℝ) ^ (n + 1) := by
      rw [one_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, inv_inv]
    rw [hcard, hinv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast
    linarith
  have hconc :
      Game.IndistinguishableWithin
        (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool)
            n =>
          KeyDerivation.realOutput (lhlSample n)
            (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input) (D n))
        (fun (D : ∀ n, ℕ × BitString ((n + 1) * (4 * (n + 1))) → BitString (n + 1) → PMF Bool)
            n =>
          KeyDerivation.idealOutput (lhlSample n)
            (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1))) (D n))
        (fun (_ : ℕ) (_ : Unit) _ => True)
        (fun n _ => (1 : ℝ≥0) / 2 ^ (n + 2)) :=
    (KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le
      (Side := fun _ => ℕ) (fun n => PMF.pure n)
      (fun n _ => PMF.uniformOfFintype (BitString (4 * (n + 1))))
      lhlSeed lhlHash (fun n => BitString.LinearHash.isTwoUniversal_flat (4 * (n + 1)) (n + 1))
      (fun n => (4 * (n + 1) : ℕ)) (fun _ => 0) (fun n => (1 : ℝ≥0) / 2 ^ (n + 1))
      (fun _ => by positivity) (fun n _ _ => isSource_lhlInput n) hk).mono
      fun n _ => by
        rw [zero_add, div_div, ← pow_succ]
  refine ⟨hconc, hconc.indistinguishable (fun _ => True)
    (fun _ _ => ⟨fun _ => (), trivial, Filter.Eventually.of_forall fun _ => trivial⟩) ?_⟩
  intro _ _
  refine negligible_of_le negligible_one_div_two_pow fun n => ?_
  gcongr
  · exact one_le_two
  · omega

example (n : ℕ) :
    Game.advantage
      (KeyDerivation.realOutput (lhlSample n)
        (fun p => (p.sideInfo, p.seed)) (fun p => lhlHash n p.seed p.input)
        (fun _ z => PMF.pure (z ⟨0, Nat.succ_pos n⟩)))
      (KeyDerivation.idealOutput (lhlSample n)
        (fun p => (p.sideInfo, p.seed)) (PMF.uniformOfFintype (BitString (n + 1)))
        (fun _ z => PMF.pure (z ⟨0, Nat.succ_pos n⟩))) < 1 := by
  have hle := KeyDerivation.indistinguishableWithin_extractorKDF
    (Side := fun _ => ℕ) (fun m => PMF.pure m)
    (fun m _ => PMF.uniformOfFintype (BitString (4 * (m + 1))))
    lhlSeed lhlHash (fun m => BitString.LinearHash.isTwoUniversal_flat (4 * (m + 1)) (m + 1))
    (fun m => (4 * (m + 1) : ℕ)) (fun _ => 0) (fun m _ _ => isSource_lhlInput m)
    n () (fun _ _ z => PMF.pure (z ⟨0, Nat.succ_pos _⟩)) trivial
  refine hle.trans_lt ?_
  dsimp only
  rw [zero_add, ← NNReal.coe_lt_coe]
  have hlt1 : Real.sqrt ((Fintype.card (BitString (n + 1)) : ℝ) * 2 ^ (-(4 * (n + 1) : ℕ) : ℝ)) <
      2 := by
    have hcard : (Fintype.card (BitString (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) := by
      simp [BitString]
    have hle1 : (Fintype.card (BitString (n + 1)) : ℝ) * 2 ^ (-(4 * (n + 1) : ℕ) : ℝ) ≤ 1 := by
      rw [hcard, ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_add two_pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
      push_cast
      linarith
    exact (Real.sqrt_le_one.mpr hle1).trans_lt (by norm_num)
  have hnn : 0 ≤ Real.sqrt ((Fintype.card (BitString (n + 1)) : ℝ) *
      2 ^ (-(4 * (n + 1) : ℕ) : ℝ)) / 2 := by positivity
  rw [Real.coe_toNNReal _ hnn, NNReal.coe_one]
  linarith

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
