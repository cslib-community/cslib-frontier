/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.Beaver.Concrete
import CslibFrontier.Crypto.Protocols.MPC.BGW.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Concrete
import CslibFrontier.Crypto.Protocols.MPC.SPDZ.Concrete

/-!
# Concrete-Security Tests for SPDZ, BGW, Beaver, and Replicated 3PC

Exercises numerical parameters, threshold coalitions, dishonest-majority coalitions, composite
rings, and non-vacuity refutations across:

1. `SPDZ.Concrete` (`2 ^ 127 - 1` prime field, `8`-check bound, `4`-fold sacrificing, and `p = 7`
   non-vacuity refutation of bounds `< 13 / 49`, in particular `< 1 / 7` or `0`),
2. `BGW.Concrete` (`m = 5`, `t = 2` Shamir sum and degree reduction over `ZMod 7`),
3. `Beaver.Concrete` (`p = 7`, `m = 4` multiplication/squaring and `< 1 / 2` tampered-opening
   refutation), and
4. `Replicated3PC.Concrete` (`ZMod (2 ^ 32)` composite-ring `1`-privacy and `rss3MulProtocol`
   simulation).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCArithConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. SPDZ concrete 128-bit prime bounds, multi-check, online privacy, and non-vacuity -/

example {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 ^ 127 - 1 ≤ p)
    {Adversary Resource : Type*} {T : ℕ}
    (strategy : Adversary → ∀ (_ : ℕ), SPDZ.SPDZMacAdv p T)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ProbComp.eval (SPDZ.macCheckSoundnessAdvGame p T
        (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift))
      Within (fun _ _ => (2 : ℝ≥0) / (2 ^ 127 - 1)) := by
  intro κ r A hw
  have h := SPDZ.spdzMacCheck_succWithin (p := fun _ => p) (T := fun _ => T)
    strategy Within κ r A hw
  have hdiv : (2 : ℝ≥0) / p ≤ 2 / (2 ^ 127 - 1) := by
    have hpos : (0 : ℝ≥0) < 2 ^ 127 - 1 := by norm_num
    exact div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hp)
  exact h.trans hdiv

example {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 ^ 127 - 1 ≤ p)
    {Adversary Resource : Type*} {T : ℕ}
    (strats : Adversary → ∀ (_ : ℕ), Fin 8 → SPDZ.SPDZMacAdv p T)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ProbComp.eval (SPDZ.spdzMultiCheckGame p T 8 (strats A κ)))
      Within (fun _ _ => (16 : ℝ≥0) / (2 ^ 127 - 1)) := by
  intro κ r A hw
  have h := SPDZ.spdzMultiCheck_succWithin (p := fun _ => p) (T := fun _ => T) (k := fun _ => 8)
    strats Within κ r A hw
  have hmul : (8 : ℝ≥0) * ((2 : ℝ≥0) / p) ≤ 16 / (2 ^ 127 - 1) := by
    rw [mul_div_assoc', show (8 : ℝ≥0) * 2 = 16 by norm_num]
    have hpos : (0 : ℝ≥0) < 2 ^ 127 - 1 := by norm_num
    exact div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hp)
  exact h.trans (by simpa only [Nat.cast_ofNat] using hmul)

example {Adversary Resource : Type*}
    (a b c : Adversary → ∀ (_ : ℕ), ZMod 7)
    (f g h : Adversary → ∀ (_ : ℕ), Fin 4 → ZMod 7)
    (habc : ∀ A κ, a A κ * b A κ ≠ c A κ)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ProbComp.eval (Sacrifice.sacrificeBatchCheckGame 7 4
        (a A κ) (b A κ) (c A κ) (f A κ) (g A κ) (h A κ)))
      Within (fun _ _ => (1 : ℝ≥0) / 2401) := by
  intro κ r A hw
  have hb := SPDZ.sacrificeBatchCheck_succWithin (q := fun _ => 7) (k := fun _ => 4)
    a b c f g h habc Within κ r A hw
  dsimp only at hb
  exact hb.trans_eq (by norm_num)

example :
    ¬ Game.SuccWithin
      (fun (f : Fin 1 → ZMod 7) _ =>
        ProbComp.eval (SPDZ.macCheckSoundnessGame 7 1 f (fun _ => 0)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) :=
  SPDZ.not_spdzMacCheck_succWithin_lt (p := 7) (ε := (1 : ℝ≥0) / 7) (by norm_num)

example {Resource : Type*} {inCount outCount : ℕ}
    (C : Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature (ZMod 7)) inCount outCount)
    (alpha : ZMod 7) (inputs : Fin inCount → SPDZ.AuthShare 7 3)
    (Within : ℕ → Resource →
      (∀ (_ : ℕ), SPDZ.AuthCircuitOnlineView C ({0, 1} : Finset (Fin 3)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (SPDZ.spdzOnlineReal C {0, 1} alpha inputs >>= D κ))
      (fun D κ => ProbComp.eval (SPDZ.spdzOnlineSim C {0, 1}
        (fun i => SPDZ.CorruptAuthShare.ofAuthShare {0, 1} (inputs i))
        (C.eval (Cslib.Circuits.arithInterpretation (ZMod 7))
          (fun i => (inputs i).secret)) >>= D κ))
      Within (fun _ _ => 0) :=
  SPDZ.spdzOnline_indistinguishableWithin (q := fun _ => 7) (fun _ => C) {0, 1} (by decide)
    (fun _ => alpha) (fun _ => inputs) Within

/-! ### 2. BGW concrete `n = 5, t = 2` (`2t < n`) sum and degree-reduction security -/

private def bgwParams5 : Params (ZMod 7) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

example {Resource : Type*} (x : Fin 5 → ZMod 7)
    (Within : ℕ → Resource →
      (∀ (_ : ℕ), ((i : ({0, 2} : Finset (Fin 5))) → PartyView (fun _ => ZMod 7)
        (fun _ => Randomness bgwParams5) (BGW.bgwSumSchedule 5 (ZMod 7)) i) ×
        (Fin 5 → ZMod 7) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (idealJoint (BGW.bgwSumFunctionality 5) {0, 2}
        (BGW.bgwSumSim bgwParams5 {0, 2}) x >>= D κ))
      (fun D κ => ((BGW.bgwSumProtocol bgwParams5).realJoint noOracleWorld {0, 2} x).bind
        fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  BGW.bgwSum_indistinguishableWithin (F := fun _ => ZMod 7) (fun _ => bgwParams5)
    (fun _ => {0, 2}) (fun _ => by decide) (fun _ => x) Within

example {Resource : Type*} (uv : Fin 5 → ZMod 7 × ZMod 7)
    (Within : ℕ → Resource →
      (∀ (_ : ℕ), ((i : ({1, 4} : Finset (Fin 5))) → PartyView (fun _ => ZMod 7 × ZMod 7)
        (fun _ => Randomness bgwParams5)
        (allToAllSchedule 5 (spec := noOracleSpec) (ZMod 7)) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        (((BGW.bgwDegreeReductionProtocol bgwParams5).evalWith noOracleWorld uv).map
          (fun r => ({1, 4} : Finset (Fin 5)).restrict r.1)).bind
          fun v => ProbComp.eval (D κ v))
      (fun D κ =>
        ProbComp.eval (BGW.bgwDegreeReductionViewSim bgwParams5 {1, 4}
          (({1, 4} : Finset (Fin 5)).restrict uv) >>= D κ))
      Within (fun _ _ => 0) :=
  BGW.bgwDegreeReduction_indistinguishableWithin (F := fun _ => ZMod 7) (fun _ => bgwParams5)
    (fun _ => {1, 4}) (fun _ => by decide) (fun _ => uv) Within

/-! ### 3. Beaver dishonest-majority (`m = 4, |I| = 3`) & unauthenticated `< 1 / 2` refutation -/

example {Resource : Type*} (xy : Fin 4 → ZMod 7 × ZMod 7)
    (Within : ℕ → Resource →
      (∀ (_ : ℕ), ((i : ({0, 1, 2} : Finset (Fin 4))) → PartyView (fun _ => ZMod 7 × ZMod 7)
        (fun _ => Unit) (Beaver.beaverMulSchedule 7 4) i) × (Fin 4 → ZMod 7) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (idealJoint (sharedMulFunctionality 4) {0, 1, 2}
        (Beaver.beaverMulSim 7 4 {0, 1, 2}) xy >>= D κ))
      (fun D κ => ((Beaver.beaverMulProtocol 7 4).realJoint (Beaver.beaverTripleWorld 7 4)
        {0, 1, 2} xy).bind fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  Beaver.beaverMul_indistinguishableWithin (p := fun _ => 7) {0, 1, 2} (by decide)
    (fun _ => xy) Within

example {Resource : Type*} (x : Fin 4 → ZMod 7)
    (Within : ℕ → Resource →
      (∀ (_ : ℕ), ((i : ({1, 2, 3} : Finset (Fin 4))) → PartyView (fun _ => ZMod 7)
        (fun _ => Unit) (BeaverSquaring.beaverSquareSchedule 7 4) i) × (Fin 4 → ZMod 7) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (idealJoint (BeaverSquaring.sharedSquareFunctionality 4) {1, 2, 3}
        (BeaverSquaring.beaverSquareSim 7 4 {1, 2, 3}) x >>= D κ))
      (fun D κ => ((BeaverSquaring.beaverSquareProtocol 7 4).realJoint
        (BeaverSquaring.squareTripleWorld 7 4) {1, 2, 3} x).bind fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  Beaver.beaverSquare_indistinguishableWithin (p := fun _ => 7) {1, 2, 3} (by decide)
    (fun _ => x) Within

example (blindGuess : ProbComp (ZMod 7)) :
    ¬ Game.IndistinguishableWithin
      (fun (_ : Unit) _ => Beaver.tamperedOpeningRealBitGame 7)
      (fun _ _ => Beaver.tamperedOpeningIdealBitGame 7 blindGuess)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 4) :=
  Beaver.not_tamperedOpeningBitGame_indistinguishableWithin (by decide) blindGuess (by norm_num)

/-! ### 4. Replicated3PC over composite ring `ZMod (2 ^ 32)` (`t = 1`) -/

example {Resource : Type*} (s : ZMod (2 ^ 32)) (i : Fin 3)
    (Within : ℕ → Resource → (∀ (_ : ℕ), ZMod (2 ^ 32) × ZMod (2 ^ 32) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 s)).map
          (fun x => Replicated3PC.partyHold x i)).bind fun p => ProbComp.eval (D κ p))
      (fun D κ => ProbComp.eval (ProbComp.uniform (ZMod (2 ^ 32) × ZMod (2 ^ 32)) >>= D κ))
      Within (fun _ _ => 0) :=
  Replicated3PC.rss3Share_indistinguishableWithin (R := fun _ => ZMod (2 ^ 32)) (fun _ => s) i
    Within

example {Resource : Type*} (x y : Replicated3PC.RSS3Share (ZMod (2 ^ 32)))
    (Within : ℕ → Resource →
      (∀ (_ : ℕ), ((i : ({0} : Finset (Fin 3))) →
        PartyView (fun _ => Replicated3PC.RSS3MulPartyInput (ZMod (2 ^ 32))) (fun _ => Unit)
          (Replicated3PC.rss3MulSchedule (ZMod (2 ^ 32))) i) ×
        (Fin 3 → ZMod (2 ^ 32) × ZMod (2 ^ 32)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (idealJoint (Replicated3PC.rss3MulFunctionality (ZMod (2 ^ 32)))
        {0} (Replicated3PC.rss3MulSetupSim (ZMod (2 ^ 32)) {0})
        (fun i => ⟨Replicated3PC.partyHold x i, Replicated3PC.partyHold y i⟩) >>= D κ))
      (fun D κ =>
        ((ProbComp.eval (Replicated3PC.rss3ZeroSetup (ZMod (2 ^ 32)) (x, y))).bind
          ((Replicated3PC.rss3MulProtocol (ZMod (2 ^ 32))).realJoint noOracleWorld {0})).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  Replicated3PC.rss3Mul_indistinguishableWithin (R := fun _ => ZMod (2 ^ 32)) {0}
    (fun _ => x) (fun _ => y) Within

end CslibFrontierTests.Crypto.MPCArithConcrete
