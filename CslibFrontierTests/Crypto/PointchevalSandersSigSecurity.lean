/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Word
import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# Pointcheval–Sanders word signatures and EUF-CMA security: checked instances

Checks concrete word-level unit replacement (`unitOrOne`), inner-product accumulation
(`addScaledNat`), invalid and non-canonical message rejection (`isMsgVector` / `decodeMsgVector`),
and constant-group nonvacuity of `PSAssumptionHard` (`not_psAssumptionHard_const`).
-/

set_option linter.privateModule false


namespace CslibFrontierTests.Crypto.PointchevalSandersSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PointchevalSandersSig Turing.MultiTapeTM
open scoped NNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Concrete word-codec and arithmetic checks -/

/-- `unitOrOne` maps `0` to `1` and keeps positive residues modulo `7`. -/
example : (unitOrOne 7 0 : ZMod 7) = 1 ∧ (unitOrOne 7 4 : ZMod 7) = 4 := by
  decide

/-- Word-level exponent accumulation matches the scalar key-exponent `2 + 5 * 3 + 4 * 6 ≡ 6 (mod 7)`
from `PointchevalSandersSig`. -/
example : addScaledNat 7 2 2 [3, 6] [5, 4] = 6 := by decide

/-- `scalarModDecoder 7` accepts canonical residues in `0..6` and rejects out-of-range (`7`) and
non-canonical (`[false]`, whose `ofBits [false] = 0` differs from `encNat 0 = []`) words. -/
example :
    scalarModDecoder 7 (encNat 3) = some (3 : ZMod 7) ∧
    scalarModDecoder 7 (encNat 7) = none ∧
    scalarModDecoder 7 [false] = none := by
  decide

/-- Canonical message-vector codec accepts valid `2`-element vectors modulo `7` and rejects
out-of-range and wrong-length encodings. -/
example :
    isMsgVector 7 2 (encList encNat [3, 6]) = true ∧
    isMsgVector 7 2 (encList encNat [3, 7]) = false ∧
    isMsgVector 7 2 (encList encNat [3]) = false := by
  simp only [isMsgVector, natListDecoder.decode_enc]
  decide

/-- `decodeMsgVector` recovers `![3, 6]` from its `encodeMsgVector` word and returns `none` on
out-of-range words. -/
example :
    (decodeMsgVector 7 2 (encodeMsgVector (q := 7) ![3, 6])).map (fun m => ![m 0, m 1]) =
      some ![3, 6] ∧
    decodeMsgVector 7 2 (encList encNat [3, 7]) = none := by
  refine ⟨?_, ?_⟩
  · rw [decodeMsgVector_encode]
    rfl
  · have his : isMsgVector 7 2 (encList encNat [3, 7]) = false := by
      simp only [isMsgVector, natListDecoder.decode_enc]
      decide
    rw [isMsgVector_eq_isSome_decodeMsgVector, Option.isSome_eq_false_iff] at his
    exact Option.isNone_iff_eq_none.mp his

/-- The EUF-CMA forger input `encProd P.G₀.encDesc encBits (d, pkWord)` is canonically decoded by
`bitsPairDecoder` into `(P.G₀.encDesc d, pkWord)`. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) (pkWord : List Bool) :
    bitsPairDecoder.decode (encProd P.G₀.encDesc encBits (d, pkWord)) =
      some (P.G₀.encDesc d, pkWord) :=
  bitsPairDecoder.decode_enc (P.G₀.encDesc d, pkWord)

/-! ### Nonvacuity of `PSAssumptionHard` -/

private noncomputable def breakZeroPSAdversary (P : PairingGroupFamily) : PSAdversary P :=
  fun _ input =>
    let d := input.1
    pure (encNat 0, encProd encBits encBits (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0))

private theorem isPPT_breakZeroPSAdversary (P : PairingGroupFamily) :
    PSAdversary.IsPPT P (breakZeroPSAdversary P) := by
  have hd : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool × List Bool => x.2.1)
      (encPSInput P) P.G₀.encDesc := by fun_prop
  have hg₀ := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  have hz₀ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hsig := (hg₀.prod hz₀).encoding_comp
  have hzero : ComputableInPolyTime (fun _ : ℕ × P.G₀.Desc × List Bool × List Bool => encNat 0)
      (encPSInput P) encBits :=
    ComputableInPolyTime.const _
  exact (hzero.prod hsig).isOraclePPTOn (Operation := Unit)

/-- `PSAssumptionHard` fails for every fixed pairing group description `d`: outputting `s* = 0`
and `(g₀, 0)` with zero queries succeeds whenever `x = 0`, which happens with probability
`1 / q`. -/
private theorem not_psAssumptionHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ PSAssumptionHard P fun _ => PMF.pure d := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro hPS
  have hneg := hPS (breakZeroPSAdversary P.toPairingGroupFamily)
    (isPPT_breakZeroPSAdversary P.toPairingGroupFamily)
  have hsucc : ∀ n, Game.succProbability
      (psAssumptionGame P (fun _ => PMF.pure d) (breakZeroPSAdversary P.toPairingGroupFamily) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    intro n
    have hdec0 : scalarModDecoder (P.G₀.order d) (encNat 0) = some (0 : ZMod (P.G₀.order d)) := by
      simpa using scalarModDecoder_encNat (0 : ZMod (P.G₀.order d))
    have hsigDec := bitsPairDecoder.decode_enc
      (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)
    have hwin : ∀ x y : ZMod (P.G₀.order d),
        psAssumptionWin P d x y (encNat 0)
          (encProd encBits encBits (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)) [] =
          decide (0 = x) := by
      intro x y
      simp only [psAssumptionWin, hdec0, hsigDec, P.decode₀_encode, List.not_mem_nil,
        not_false_eq_true, true_and, zero_smul, add_zero, map_zero, LinearMap.zero_apply,
        decide_eq_decide]
      constructor
      · rintro ⟨_, hpair⟩
        have hinj : P.pair d (P.G₀.generator d) (x • P.G₁.generator d) = 0 → 0 = x := by
          intro hp
          rw [map_smul, P.pair_generator] at hp
          exact (P.GT.toFamily.smul_generator_injective d (by simpa using hp)).symm
        exact hinj hpair
      · intro hx
        subst hx
        exact ⟨P.G₀.generator_ne_zero d, by simp⟩
    have hmap_pure : ∀ x y : ZMod (P.G₀.order d),
        ((PMF.pure ((encNat 0, encProd encBits encBits
          (P.G₀.encode d (P.G₀.generator d), P.G₀.encode d 0)),
          ([] : List (ZMod (P.G₀.order d))))).map
          (fun out => psAssumptionWin P d x y out.1.1 out.1.2 out.2)) =
          PMF.pure (decide (0 = x)) := by
      intro x y
      rw [← PMF.bind_pure_comp, PMF.pure_bind]
      exact congrArg PMF.pure (hwin x y)
    have hgame : psAssumptionGame P (fun _ => PMF.pure d)
        (breakZeroPSAdversary P.toPairingGroupFamily) n =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          PMF.pure (decide (0 = x)) := by
      simp only [psAssumptionGame, PMF.pure_bind, breakZeroPSAdversary,
        ProbOracleComp.runWith_pure, hmap_pure, PMF.bind_const]
    have hp := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (P.G₀.order d))
    rw [ZMod.card] at hp
    rw [hgame, Game.succProbability, hp, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  simp only [hsucc] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    hneg

end CslibFrontierTests.Crypto.PointchevalSandersSigSecurity
