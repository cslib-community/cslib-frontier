/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchangeConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.privateModule false

/-!
# Tests for concrete UC security, composition, and completeness of the OTP secure channel

Exercises `CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Concrete`, the call
budgets `padSimWith_isBounded` and `padSubProtocols_isBounded` of the construction, and
`fke_closeTo_indistinguishableWithin`:

1. Call budgets at a single security parameter with non-polynomial (`2 ^ κ`) schedules for the
   ciphertext sampler and the subroutine simulators (`padSimWith_isBounded`,
   `padSubProtocols_isBounded`, `padComposeSim_isBounded`).
2. Universe-polymorphic (`Resource := ULift.{1} ℕ`) realization across arbitrary static corruption
   sets (`padHybrid_indistinguishableWithin`, `padHybrid_realizesWithin`).
3. A non-reflexive `< 1` statistical composition with non-polynomial schedules `qπ`, `qKey`, `qCt`,
   `qD`, `qA`: `fke` with a `1 / 4`-biased key sampler is `1 / 4`-close to `fke` with the uniform
   sampler (`fke_closeTo_indistinguishableWithin`), and composes with `fauth` through
   `padCompose_dummy_indistinguishableWithin` and `padCompose_indistinguishableWithin`.
4. Honest-run completeness (`padHonestDeliverEnv`, `padHonestDeliverEnv_withinCalls`,
   `succProbability_padHybrid_honestDeliver_eq_one`).
5. Message-domain mismatch: `advantage_padHybrid_domainMismatch_eq_one` with
   `Game.IndistinguishableWithin.not_of_lt` refutes every error below `1`.

Every check is an `example` and helper fixtures are `private`; the file exports nothing.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcOTPSecureChannel

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

section BudgetChecks

/-- Non-polynomial budgets at a single `κ` (`2 ^ κ` calls, outside `PolyBounded`) for
`padSimWith .xor` and for the subroutine simulators in `padComposeSim_isBounded`, plus the protocol,
simulator, and subroutine call budgets. -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    (padProtocol .xor κ C).IsBounded 2 ∧
      (padSimWith .xor (fun k => BitString.sampleList (2 ^ k)) κ C).IsBounded (2 ^ κ + 6) ∧
      (padSim .xor κ C).IsBounded (κ + 6) ∧
      (padSubProtocols .xor 0 κ C).IsBounded κ ∧
      (padSubProtocols .xor 1 κ C).IsBounded 0 ∧
      ((compSim (padSim .xor)
        (hetMultiHybridSim (fun j : Fin 2 =>
          dummyAdversary 2 (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
            (RoutedNetR (padSubOut j) (padSubBackR j)))))
        κ C).IsBounded (ucCompSimBound (2 ^ κ + 6) (ucMultiSimBound 2 (2 ^ κ))) := by
  have hexp : (BitString.sampleList (2 ^ κ)).IsQueryBounded (2 ^ κ) := by
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) (2 ^ κ)
  have hkey : ∀ k, (PadScheme.xor.keyGen k).IsQueryBounded k := fun k => by
    change (BitString.sampleList k).IsQueryBounded k
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) k
  have hkeyExp : ∀ k, (PadScheme.xor.ctGen k).IsQueryBounded (2 ^ k) := fun k =>
    (hkey k).mono (Nat.lt_two_pow_self (n := k)).le
  have hsub0 := padSubProtocols_isBounded .xor (hkey κ) C 0
  have hsub1 := padSubProtocols_isBounded .xor (hkey κ) C 1
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hsub0 hsub1
  have hS : ∀ j : Fin 2, ((dummyAdversary 2 (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (RoutedNetR (padSubOut j) (padSubBackR j))) κ C).IsBounded (2 ^ κ) := fun j =>
    (dummyAdversary_polyBounded 2 (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (RoutedNetR (padSubOut j) (padSubBackR j)) κ C).mono
      (by simpa only [Polynomial.eval_one] using Nat.one_le_two_pow)
  have hcomp := padComposeSim_isBounded .xor (hkeyExp κ) hS
  exact ⟨by simpa only [Polynomial.eval_ofNat] using padProtocol_polyBounded .xor κ C,
    padSimWith_isBounded .xor (fun k => BitString.sampleList (2 ^ k)) hexp C,
    padSimWith_isBounded .xor PadScheme.xor.ctGen (hkey κ) C,
    hsub0, hsub1, hcomp⟩

end BudgetChecks

section RealizationChecks

/-- Universe-polymorphic (`Resource := ULift.{1} ℕ`) concrete realization checks across all
corruption regimes (`C = ∅`, `C = {0}`, `C = {1}`, `C = {0, 1}`) and query-unbounded environments.
-/
example {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    Game.advantage
        (ucGame (padHybridProtocol .xor) A ⟨C, Z, z⟩ κ)
        (ucGame (fsmt PadScheme.xor.msgDom).toProtocol (compSim (padSim .xor) A) ⟨C, Z, z⟩ κ) =
      0 :=
  le_antisymm
    (padHybrid_indistinguishableWithin .xor A
      (Resource := ULift.{1} ℕ) (Within := fun _ _ _ => True) κ (ULift.up κ) ⟨C, Z, z⟩ trivial)
    bot_le

/-- `RealizesWithin` for `PadScheme.xor` with the explicit simulator overhead `X + 6`. -/
example :
    RealizesWithin (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom)
      (compSimPoly (Polynomial.X + 6)) (fun _ _ _ => 0) :=
  padHybrid_realizesWithin .xor Polynomial.X fun k => by
    rw [Polynomial.eval_X]
    change (BitString.sampleList k).IsQueryBounded k
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) k

end RealizationChecks

section BiasedKeyCompositionChecks

private noncomputable def biasedKeyGen (k : ℕ) : ProbComp (List Bool) := do
  let c ← ProbComp.unifFin 3
  if c = 0 then pure (List.replicate k false) else BitString.sampleList k

private theorem biasedKeyGen_closeTo (k : ℕ) :
    Cslib.Probability.CloseTo (biasedKeyGen k).eval (PadScheme.xor.keyGen k).eval
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
  Cslib.Probability.CloseTo.of_one_sub_mul_le fun w => by
    have hev : (biasedKeyGen k).eval w = ((ProbComp.unifFin 3).eval.bind fun c =>
        (if c = 0 then (pure (List.replicate k false) : ProbComp (List Bool))
         else BitString.sampleList k).eval) w := by simp [biasedKeyGen, ProbComp.eval_bind]
    rw [hev, PMF.bind_apply, tsum_fintype, Fin.sum_univ_four]
    simp only [PadScheme.xor, ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
    have h34 : (1 : ℝ≥0∞) - ((1 / 4 : ℝ≥0) : ℝ≥0∞) =
        (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := by
      rw [show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ by simp [one_div]]
      refine ENNReal.sub_eq_of_eq_add (by simp) ?_
      rw [show (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ =
        (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ by ring, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [h34, add_mul, add_mul]
    simp only [add_assoc]
    exact le_add_of_nonneg_left zero_le

/-- Non-reflexive `< 1` statistical composition with non-polynomial schedules
`qπ := fun k => 2 ^ k + 1` and `qKey = qCt = qD = qA := fun k => 2 ^ k`: substituting a
`1 / 4`-biased key sampler for `fke` and composing with `fauth` via
`fke_closeTo_indistinguishableWithin`, `padCompose_dummy_indistinguishableWithin`, and
`padCompose_indistinguishableWithin`. -/
example (κ qZ : ℕ) (test : UCTest 2 SmtInput (List Bool) PadRealQ PadRealR)
    (hZ : ucWithinCalls κ qZ test) (C : Finset (Fin 2)) :
    let sub : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (padSubBackQ j) (padSubBackR j)
      | 0 => (fke biasedKeyGen PadScheme.xor.keyDom).toProtocol
      | 1 => (fauth PadScheme.xor.ctDom).toProtocol
    let Ssub := fun j : Fin 2 =>
      dummyAdversary 2 (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
        (RoutedNetR (padSubOut j) (padSubBackR j))
    let D := dummyAdversary 2 PadRealQ PadRealR
    ((compSim (compSim (padSim .xor) (hetMultiHybridSim Ssub)) D) κ C).IsBounded
        (ucCompSimBound (ucCompSimBound (2 ^ κ + 6) (ucMultiSimBound 2 (2 ^ κ))) (2 ^ κ)) ∧
      Game.advantage
          (ucDummyGame (composeHetFamily (padProtocol .xor) sub) test κ)
          (ucGame (fsmt PadScheme.xor.msgDom).toProtocol
            (compSim (padSim .xor) (hetMultiHybridSim Ssub)) test κ) < 1 ∧
      Game.advantage
          (ucGame (composeHetFamily (padProtocol .xor) sub) D test κ)
          (ucGame (fsmt PadScheme.xor.msgDom).toProtocol
            (compSim (compSim (padSim .xor) (hetMultiHybridSim Ssub)) D) test κ) < 1 := by
  intro sub Ssub D
  have hkey : ∀ k, (PadScheme.xor.keyGen k).IsQueryBounded k := fun k => by
    change (BitString.sampleList k).IsQueryBounded k
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) k
  have hπ : ∀ j k C', (sub j k C').IsBounded (2 ^ k + 1) := fun j k C' => by
    fin_cases j
    · refine ⟨?_, fun q _ => by cases q <;> exact OracleComp.IsCostBounded.pure _ _⟩
      by_cases hC : C' = ∅
      · simp only [sub, IdealFunctionality.toProtocol, fke, hC, ↓reduceIte]
        have hle : 1 + k ≤ 2 ^ k + 1 := by
          have := Nat.lt_two_pow_self (n := k)
          omega
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.mono ?_ hle)
        exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun c => by
          by_cases hc : c = 0
          · simpa only [ite_eq_left hc] using OracleComp.IsCostBounded.pure _ k
          · simpa only [ite_eq_right hc, PadScheme.xor] using hkey k
      · simp only [sub, IdealFunctionality.toProtocol, fke, hC, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ _
    · exact ⟨OracleComp.IsCostBounded.pure _ _,
        fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ _⟩
  let ε : Fin 2 → ℕ → ℕ → ℝ≥0 | 0, _, _ => 1 / 4 | 1, _, _ => 0
  have hS : ∀ j, (Ssub j).PolyBounded 1 := fun j =>
    dummyAdversary_polyBounded 2 (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (RoutedNetR (padSubOut j) (padSubBackR j))
  have hSExp : ∀ j k C', (Ssub j k C').IsBounded (2 ^ k) := fun j k C' =>
    (hS j k C').mono (by simpa only [Polynomial.eval_one] using Nat.one_le_two_pow)
  have hReal : ∀ j, Game.IndistinguishableWithin (ucDummyGame (sub j))
      (ucGame (padSubProtocols .xor j) (Ssub j)) ucWithinCalls (ε j) := fun j => by
    fin_cases j
    · exact fke_closeTo_indistinguishableWithin biasedKeyGen_closeTo (dummyAdversary 2 _ _)
    · exact fun k _ t _ =>
        le_of_eq (Game.advantage_self (ucDummyGame (fauth PadScheme.xor.ctDom).toProtocol t k))
  have hkeyExp : ∀ k, (PadScheme.xor.keyGen k).IsQueryBounded (2 ^ k) := fun k =>
    (hkey k).mono (Nat.lt_two_pow_self (n := k)).le
  have hDExp : ∀ k C', (D k C').IsBounded (2 ^ k) := fun k C' =>
    (dummyAdversary_polyBounded 2 PadRealQ PadRealR k C').mono
      (by simpa only [Polynomial.eval_one] using Nat.one_le_two_pow)
  have hdummy := padCompose_dummy_indistinguishableWithin .xor hπ hkeyExp hSExp hReal κ qZ test hZ
  have hgen := padCompose_indistinguishableWithin .xor hπ hkeyExp hkeyExp hSExp hReal D hDExp
  have hsum (hop : ℕ) : ∑ j : Fin 2, ε j κ hop < 1 := by
    rw [Fin.sum_univ_two]
    change (1 / 4 : ℝ≥0) + 0 < 1
    norm_num
  exact ⟨hgen.1 κ C, lt_of_le_of_lt hdummy (hsum _),
    lt_of_le_of_lt (hgen.2 κ qZ test hZ) (hsum _)⟩

end BiasedKeyCompositionChecks

section CompletenessChecks

/-- Honest-run completeness check: `padHonestDeliverEnv [true, false]` stays within `6` calls and
delivers `[true, false]` with probability `1` at `κ = 2`. -/
example (z : List Bool) :
    ucWithinCalls 2 6 ⟨∅, padHonestDeliverEnv [true, false], z⟩ ∧
      Game.succProbability
        (ucDummyGame (padHybridProtocol .xor) ⟨∅, padHonestDeliverEnv [true, false], z⟩ 2) = 1 :=
  ⟨padHonestDeliverEnv_withinCalls [true, false] ∅ z 2,
    succProbability_padHybrid_honestDeliver_eq_one .xor 2 [true, false] rfl z⟩

end CompletenessChecks

section BoundaryRefutations

/-- **Domain / length mismatch refutation:** `padHybridProtocol .xor` cannot realize
`fsmt (fun κ m => decide (m.length = κ + 1))` with any error `< 1` at `(κ = 2, qZ = 6)`, against
any simulator `S`. -/
example (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR)
    (ε : ℕ → ℕ → ℝ≥0) (hε : ε 2 6 < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (padHybridProtocol .xor))
      (ucGame (fsmt (fun κ m => decide (m.length = κ + 1))).toProtocol S)
      ucWithinCalls ε :=
  Game.IndistinguishableWithin.not_of_lt 2 6 ⟨∅, padHonestDeliverEnv [true, false], []⟩
    (padHonestDeliverEnv_withinCalls [true, false] ∅ [] 2)
    (by
      rw [advantage_padHybrid_domainMismatch_eq_one .xor
        (fun κ m => decide (m.length = κ + 1)) 2 [true, false] rfl rfl S []]
      exact hε)

end BoundaryRefutations

-- Length-restricted query bound for `isCostBounded_sampleList_bind_liftRight`: off-length tapes
-- make 2 calls, while length-`n` tapes stay within 1 call.
example (n : ℕ) (coinPrice : ℕ → ℕ) (queryPrice : ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinPrice (fun _ => queryPrice))
      (do
        let tape ← ProbOracleComp.sample (BitString.sampleList n)
        OracleComp.liftRight (spec₂ := fun _ : Unit => Unit)
          (if tape.length = n then OracleComp.query ()
          else OracleComp.query () >>= fun _ => OracleComp.query ()))
      (n * coinPrice 1 + 1 * queryPrice) :=
  ProbOracleComp.isCostBounded_sampleList_bind_liftRight n
    (fun tape hlen => by
      simp only [hlen, ↓reduceIte]
      exact OracleComp.IsCostBounded.query ())
    coinPrice queryPrice

end CslibFrontierTests.Crypto.ConcreteUcOTPSecureChannel
