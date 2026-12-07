/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Protocols.MPC.Beaver.Concrete
import CslibFrontier.Crypto.Protocols.MPC.BGW.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Concrete
import CslibFrontier.Crypto.Protocols.MPC.SPDZ.Concrete

/-!
# Concrete-Security Tests for SPDZ, BGW, Beaver, and Replicated 3PC

Exercises concrete numerical parameters, `t + 1` threshold breaks, zero-triple/zero-mask breaks,
and exact non-vacuity refutations across:

1. `SPDZ.Concrete` (`2 ^ 127 - 1` prime field, `8`-check bound, and `p = 7` non-vacuity refutation
   of bounds `< 13 / 49`, including `< 1 / 7`, directly on `macCheckSoundnessAdvGame`),
2. `BGW.Concrete` (`m = 5, t = 2` over `ZMod 7`, `|I| = 3 = t + 1` advantage-`1` attacks and
   arbitrary-simulator `< 1 / 2` refutations),
3. `Beaver.Concrete` (`m = 4, p = 7`, `detZeroBeaverTripleWorld` advantage-`1` leak and
   arbitrary-simulator `< 1 / 2` refutation), and
4. `Replicated3PC.Concrete` (`ZMod (2 ^ 32)` composite-ring `2`-of-`3` secret reconstruction and
   `rss3NoMaskSetup` leakage refutation).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCArithConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Nontrivial (ZMod (2 ^ 32)) := ⟨⟨0, 1, by decide⟩⟩

/-! ### 1. SPDZ concrete 128-bit prime bounds, multi-check, and `macCheckSoundnessAdvGame` -/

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

example :
    ¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, SPDZ.SPDZMacAdv 7 3) κ =>
        ProbComp.eval (SPDZ.macCheckSoundnessAdvGame 7 3 (A κ).adv (A κ).err (A κ).deltaShift))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) := by
  let err₀ : Fin 3 → ZMod 7 := ![0, 2, 0]
  have herr₀ : err₀ ≠ 0 := by
    intro h
    have h1 : err₀ 1 = 2 := by simp [err₀]
    rw [congrFun h 1] at h1
    exact absurd h1 (by decide)
  exact SPDZ.not_spdzMacCheck_succWithin_lt (p := fun _ => 7) (T := fun _ => 3)
    (fun A => A) (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) 0 ()
    (fun _ => SPDZ.constSPDZMacAdv err₀) trivial herr₀ rfl (by norm_num)

/-! ### 2. BGW `m = 5, t = 2` (`|I| = 3 = t + 1`) threshold-breakdown tests over `ZMod 7` -/

private def bgwParams5 : Params (ZMod 7) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

private abbrev BGW5SumAdv :=
  ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 5))) →
    PartyView (fun _ => ZMod 7) (fun _ => Randomness bgwParams5)
      (BGW.bgwSumSchedule 5 (ZMod 7)) i) × (Fin 5 → ZMod 7) → ProbComp Bool

example (S : ∀ _ : ℕ, CoalitionSimulator (BGW.bgwSumSchedule 5 (ZMod 7))
    (fun _ => ZMod 7) (fun _ => Randomness bgwParams5) (fun _ => ZMod 7) {0, 1, 2}) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : BGW5SumAdv) κ =>
          ProbComp.eval (idealJoint (BGW.bgwSumFunctionality 5) {0, 1, 2} (S κ)
            (![0, 0, 0, 0, 0] : Fin 5 → ZMod 7) >>= D κ))
        (fun (D : BGW5SumAdv) κ =>
          ((BGW.bgwSumProtocol bgwParams5).realJoint noOracleWorld {0, 1, 2}
            (![0, 0, 0, 0, 0] : Fin 5 → ZMod 7)).bind fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : BGW5SumAdv) κ =>
          ProbComp.eval (idealJoint (BGW.bgwSumFunctionality 5) {0, 1, 2} (S κ)
            (![0, 0, 0, 1, 6] : Fin 5 → ZMod 7) >>= D κ))
        (fun (D : BGW5SumAdv) κ =>
          ((BGW.bgwSumProtocol bgwParams5).realJoint noOracleWorld {0, 1, 2}
            (![0, 0, 0, 1, 6] : Fin 5 → ZMod 7)).bind fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) :=
  BGW.not_bgwSum_indistinguishableWithin_of_authorized (F := fun _ => ZMod 7) (fun _ => bgwParams5)
    (fun _ => {0, 1, 2}) S 3 (fun _ => (![0, 0, 0, 0, 0] : Fin 5 → ZMod 7))
    (fun _ => (![0, 0, 0, 1, 6] : Fin 5 → ZMod 7))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) 0 ()
    (by
      dsimp [authorized, bgwParams5]
      decide)
    (by
      funext ⟨i, hi⟩
      fin_cases hi
      · rfl
      · rfl
      · rfl)
    (by decide) (by decide) trivial (by norm_num)

private abbrev BGW5DegRedAdv :=
  ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 5))) →
    PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Randomness bgwParams5)
      (allToAllSchedule 5 (spec := noOracleSpec) (ZMod 7)) i) → ProbComp Bool

example (S : ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 5))) → ZMod 7 × ZMod 7) →
    ProbComp ((i : ({0, 1, 2} : Finset (Fin 5))) →
      PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Randomness bgwParams5)
        (allToAllSchedule 5 (spec := noOracleSpec) (ZMod 7)) i)) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : BGW5DegRedAdv) κ =>
          (((BGW.bgwDegreeReductionProtocol bgwParams5).evalWith noOracleWorld
            (![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)).map
            (fun r => ({0, 1, 2} : Finset (Fin 5)).restrict r.1)).bind
            fun v => ProbComp.eval (D κ v))
        (fun (D : BGW5DegRedAdv) κ => ProbComp.eval (S κ
          (({0, 1, 2} : Finset (Fin 5)).restrict
            (![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)) >>=
          D κ))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : BGW5DegRedAdv) κ =>
          (((BGW.bgwDegreeReductionProtocol bgwParams5).evalWith noOracleWorld
            (![(0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)).map
            (fun r => ({0, 1, 2} : Finset (Fin 5)).restrict r.1)).bind
            fun v => ProbComp.eval (D κ v))
        (fun (D : BGW5DegRedAdv) κ => ProbComp.eval (S κ
          (({0, 1, 2} : Finset (Fin 5)).restrict
            (![(0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7)) >>=
          D κ))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) :=
  BGW.not_bgwDegreeReduction_indistinguishableWithin_of_authorized (F := fun _ => ZMod 7)
    (fun _ => bgwParams5) (fun _ => {0, 1, 2}) S 3
    (fun _ => (![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7))
    (fun _ => (![(0, 0), (0, 0), (0, 0), (1, 1), (0, 0)] : Fin 5 → ZMod 7 × ZMod 7))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) 0 ()
    (by
      dsimp [authorized, bgwParams5]
      decide)
    (by
      funext ⟨i, hi⟩
      fin_cases hi
      · rfl
      · rfl
      · rfl)
    (by decide) trivial (by norm_num)

/-! ### 3. Beaver (`m = 4, p = 7`) `detZeroBeaverTripleWorld` leakage -/

private abbrev Beaver4Adv :=
  ∀ _ : ℕ, ((i : ({0, 1, 2} : Finset (Fin 4))) →
    PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit)
      (Beaver.beaverMulSchedule 7 4) i) × (Fin 4 → ZMod 7) → ProbComp Bool

example (S : ∀ _ : ℕ, CoalitionSimulator (Beaver.beaverMulSchedule 7 4)
    (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit) (fun _ => ZMod 7) {0, 1, 2}) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : Beaver4Adv) κ =>
          ProbComp.eval (idealJoint (sharedMulFunctionality 4) {0, 1, 2} (S κ)
            (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7) >>= D κ))
        (fun (D : Beaver4Adv) κ =>
          ((Beaver.beaverMulProtocol 7 4).realJoint (Beaver.detZeroBeaverTripleWorld 7 4)
            {0, 1, 2} (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7)).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : Beaver4Adv) κ =>
          ProbComp.eval (idealJoint (sharedMulFunctionality 4) {0, 1, 2} (S κ)
            (![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7) >>= D κ))
        (fun (D : Beaver4Adv) κ =>
          ((Beaver.beaverMulProtocol 7 4).realJoint (Beaver.detZeroBeaverTripleWorld 7 4)
            {0, 1, 2} (![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7)).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) :=
  Beaver.not_beaverMul_detZero_sim_indistinguishableWithin (p := fun _ => 7) {0, 1, 2}
    ⟨0, by decide⟩ 3 S
    (fun _ => (![(0, 0), (0, 0), (0, 0), (0, 0)] : Fin 4 → ZMod 7 × ZMod 7))
    (fun _ => (![(0, 0), (0, 0), (0, 0), (1, 0)] : Fin 4 → ZMod 7 × ZMod 7))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) 0 ()
    (by
      funext ⟨i, hi⟩
      fin_cases hi
      · rfl
      · rfl
      · rfl)
    (by decide) (by decide) trivial (by norm_num)

/-! ### 4. Replicated3PC over `ZMod (2 ^ 32)`: `2`-of-`3` recovery and zero-mask leakage -/

private abbrev RSS3TwoAdv :=
  ∀ _ : ℕ, (ZMod (2 ^ 32) × ZMod (2 ^ 32)) × (ZMod (2 ^ 32) × ZMod (2 ^ 32)) → ProbComp Bool

example :
    ¬ Game.IndistinguishableWithin
      (fun (D : RSS3TwoAdv) κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (0 : ZMod (2 ^ 32)))).map
          fun x => (Replicated3PC.partyHold x 0, Replicated3PC.partyHold x 1)).bind
          fun p => ProbComp.eval (D κ p))
      (fun (D : RSS3TwoAdv) κ =>
        ((ProbComp.eval (ProbComp.sampleAdditiveShares 3 (1 : ZMod (2 ^ 32)))).map
          fun x => (Replicated3PC.partyHold x 0, Replicated3PC.partyHold x 1)).bind
          fun p => ProbComp.eval (D κ p))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  Replicated3PC.not_rss3Share_indistinguishableWithin_of_two (R := fun _ => ZMod (2 ^ 32))
    (fun _ => 0) (fun _ => 1) (i := 0) (j := 1) (by decide)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) 0 () (by decide) trivial
    (by norm_num)

private abbrev RSS3MulAdv :=
  ∀ _ : ℕ, ((i : ({0} : Finset (Fin 3))) →
    PartyView (fun _ => Replicated3PC.RSS3MulPartyInput (ZMod (2 ^ 32))) (fun _ => Unit)
      (Replicated3PC.rss3MulSchedule (ZMod (2 ^ 32))) i) ×
    (Fin 3 → ZMod (2 ^ 32) × ZMod (2 ^ 32)) → ProbComp Bool

example (S : ∀ _ : ℕ, SetupSimulator (Replicated3PC.rss3MulSchedule (ZMod (2 ^ 32)))
    (fun _ => Replicated3PC.RSS3MulHold (ZMod (2 ^ 32)))
    (fun _ => Replicated3PC.RSS3MulPartyInput (ZMod (2 ^ 32)))
    (fun _ => Unit) (fun _ => ZMod (2 ^ 32) × ZMod (2 ^ 32)) {0}) :
    ¬ (Game.IndistinguishableWithin
        (fun (D : RSS3MulAdv) κ =>
          ProbComp.eval (idealJoint (Replicated3PC.rss3MulFunctionality (ZMod (2 ^ 32)))
            {0} (S κ) (fun i => ⟨Replicated3PC.partyHold ![0, 0, 0] i,
              Replicated3PC.partyHold ![-1, 1, 0] i⟩) >>= D κ))
        (fun (D : RSS3MulAdv) κ =>
          ((ProbComp.eval (Replicated3PC.rss3NoMaskSetup (ZMod (2 ^ 32))
              (![0, 0, 0], ![-1, 1, 0]))).bind
            ((Replicated3PC.rss3MulProtocol (ZMod (2 ^ 32))).realJoint noOracleWorld {0})).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) ∧
      Game.IndistinguishableWithin
        (fun (D : RSS3MulAdv) κ =>
          ProbComp.eval (idealJoint (Replicated3PC.rss3MulFunctionality (ZMod (2 ^ 32)))
            {0} (S κ) (fun i => ⟨Replicated3PC.partyHold ![0, 0, 1] i,
              Replicated3PC.partyHold ![-1, 1, 0] i⟩) >>= D κ))
        (fun (D : RSS3MulAdv) κ =>
          ((ProbComp.eval (Replicated3PC.rss3NoMaskSetup (ZMod (2 ^ 32))
              (![0, 0, 1], ![-1, 1, 0]))).bind
            ((Replicated3PC.rss3MulProtocol (ZMod (2 ^ 32))).realJoint
              noOracleWorld {0})).bind
            fun r => ProbComp.eval (D κ r))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3)) :=
  Replicated3PC.not_rss3Mul_noMask_indistinguishableWithin (R := fun _ => ZMod (2 ^ 32)) S
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 3) 0 () trivial (by norm_num)

end CslibFrontierTests.Crypto.MPCArithConcrete
