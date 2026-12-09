/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannelConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.privateModule false

/-!
# Tests for concrete UC security, composition, and boundary separations of OTP secure channel

Exercises `CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannelConcrete` across:

1. Pointwise non-polynomial (`2 ^ κ`) and concrete call budgets (`padSimWith_isBounded`,
   `padSubProtocols_isBounded`, `padComposeHopBound`, `padComposeSim_isBounded`).
2. Universe-polymorphic (`{Resource := ULift.{1} ℕ}`) concrete realizations across arbitrary static
   corruption sets `C : Finset (Fin 2)` (`padHybrid_indistinguishableWithin`,
   `padHybrid_realizesWithin`).
3. A genuine non-reflexive `< 1` statistical composition regime with non-polynomial schedules
   `qπ`, `qKey`, `qCt`, `qD`, `qA`: replacing `fke`'s uniform key sampler with a `1 / 4`-biased
   sampler, proving `Probability.CloseTo` at distance `1 / 4`, lifting via
   `fke_closeTo_indistinguishableWithin`, and composing with `fauth` via
   `padCompose_dummy_indistinguishableWithin` and `padCompose_indistinguishableWithin`.
4. Honest-run completeness (`padHonestDeliverEnv`, `padHonestDeliverEnv_withinCalls`,
   `succProbability_padHybrid_honestDeliver_eq_one`).
5. Negative boundary separations via `Game.IndistinguishableWithin.not_of_lt`:
   - real `padHybridProtocol` domain/length mismatch (`< 1`, via library
     `advantage_padHybrid_domainMismatch_eq_one`),
   - unauthenticated malleable channel (`fmall` replacing `fauth`, `< 1`), and
   - fixed-key OTP (`fixedKeyPadHybrid`, `< 3 / 4` at `κ = 2`).

Every check is an `example` and helper fixtures are `private`; the file exports nothing.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcOTPSecureChannel

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

section BudgetChecks

/-- Pointwise non-polynomial budgets (`2 ^ κ` coin flips, outside `PolyBounded`) for
`padSimWith .xor` and `padComposeSim_isBounded`, plus concrete protocol, simulator, and
subroutine call budgets. -/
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
        κ C).IsBounded (ucCompSimBound (2 ^ κ + 6) (2 * 1 + 1)) := by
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
  have hS : ∀ j : Fin 2, (dummyAdversary 2 (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (RoutedNetR (padSubOut j) (padSubBackR j))).PolyBounded 1 := fun j =>
    dummyAdversary_polyBounded 2 (RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (RoutedNetR (padSubOut j) (padSubBackR j))
  have hcomp := padComposeSim_isBounded .xor hkeyExp hS κ C
  simp only [Polynomial.eval_one] at hcomp
  exact ⟨by simpa only [Polynomial.eval_ofNat] using padProtocol_polyBounded .xor κ C,
    padSimWith_isBounded .xor (fun k => BitString.sampleList (2 ^ k)) hexp C,
    padSimWith_isBounded .xor PadScheme.xor.ctGen (hkey κ) C,
    hsub0, hsub1, hcomp⟩

/-- Explicit numeric evaluation of `padComposeHopBound`. -/
example : padComposeHopBound 8 2 3 1 = 1007 := by decide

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

/-- Dummy-adversary and `RealizesWithin` checks at `Resource := ULift.{1} ℕ` for
`PadScheme.xor`. -/
example (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) :
    Game.advantage
        (ucGame (padHybridProtocol .xor) (dummyAdversary 2 _ _) ⟨C, Z, z⟩ κ)
        (ucGame (fsmt PadScheme.xor.msgDom).toProtocol
          (compSim (padSim .xor) (dummyAdversary 2 _ _)) ⟨C, Z, z⟩ κ) = 0 ∧
      RealizesWithin (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom)
        (compSimPoly (Polynomial.X + 6)) (fun _ _ _ => 0) :=
  ⟨le_antisymm
      (padHybrid_indistinguishableWithin .xor (dummyAdversary 2 _ _)
        (Resource := ULift.{1} ℕ) (Within := fun _ _ _ => True) κ (ULift.up 0) ⟨C, Z, z⟩ trivial)
      bot_le,
    padHybrid_realizesWithin .xor Polynomial.X fun k => by
      rw [Polynomial.eval_X]
      change (BitString.sampleList k).IsQueryBounded k
      simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) k⟩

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

/-- Genuine non-reflexive `< 1` statistical composition exercising non-polynomial schedules
`qπ := fun k => 2 ^ k + 1`, `qKey := fun k => 2 ^ k`, `qCt := fun k => 2 ^ k`,
`qD := fun k => 2 ^ k` (in `padCompose_dummy_indistinguishableWithin`), and `qA := fun k => 2 ^ k`:
substituting a `1 / 4`-biased key sampler for `fke` and composing with `fauth` via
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
        (ucCompSimBound (ucCompSimBound (2 ^ κ + 6) (2 * 1 + 1)) (2 ^ κ)) ∧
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
    · exact fke_closeTo_indistinguishableWithin biasedKeyGen_closeTo
    · exact fun k _ t _ =>
        le_of_eq (Game.advantage_self (ucDummyGame (fauth PadScheme.xor.ctDom).toProtocol t k))
  have hkeyExp : ∀ k, (PadScheme.xor.keyGen k).IsQueryBounded (2 ^ k) := fun k =>
    (hkey k).mono (Nat.lt_two_pow_self (n := k)).le
  have hDExp : ∀ k C', (D k C').IsBounded (2 ^ k) := fun k C' =>
    (dummyAdversary_polyBounded 2 PadRealQ PadRealR k C').mono
      (by simpa only [Polynomial.eval_one] using Nat.one_le_two_pow)
  have hdummy := padCompose_dummy_indistinguishableWithin .xor hπ hkeyExp hSExp hReal κ qZ test hZ
  have hgen := padCompose_indistinguishableWithin .xor hπ hkeyExp hkeyExp hS hReal D hDExp
  refine ⟨?_, lt_of_le_of_lt hdummy (by norm_num),
    lt_of_le_of_lt (hgen.2 κ qZ test hZ) (by norm_num)⟩
  simpa only [Polynomial.eval_one] using hgen.1 κ C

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

private theorem one_sub_le_advantage {g₁ g₂ : Game} {c : ℝ≥0}
    (h1 : g₁.succProbability = 1) (h2 : g₂.succProbability ≤ c) :
    1 - c ≤ Game.advantage g₁ g₂ := by
  rw [Game.advantage, h1, NNReal.nnDist_eq]
  exact le_max_of_le_left (tsub_le_tsub_left h2 1)

private theorem idealFunc_empty_handle_backdoor {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (onBack : BackQ → F.State → BackR × F.State)
    (hback : ∀ q s, F.onBackdoor q s = pure (onBack q s)) (κ : ℕ) (b : BackQ) (s : F.State) :
    ((corruptRouter ∅ (F.toProtocol κ ∅)).handle (.inr (.inr b))).run s =
      pure (.inr (onBack b s).1, (onBack b s).2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  change (fun p => (Sum.inr p.1, p.2)) <$> ProbOracleComp.sample (F.onBackdoor b s) = _
  rw [hback b s, ProbOracleComp.sample_pure, map_pure]

private theorem idealFunc_empty_liftNet_inv {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (onBack : BackQ → F.State → BackR × F.State)
    (hback : ∀ q s, F.onBackdoor q s = pure (onBack q s))
    (Inv : F.State → Prop) (hInv : ∀ q s, Inv s → Inv (onBack q s).2)
    (κ : ℕ) {β : Type}
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) β) (s : F.State) (hs : Inv s) :
    ∀ y ∈ (Machine.closeEval
      ((corruptRouter ∅ (F.toProtocol κ ∅)).runFrom (liftNet prog) s)).support,
      Inv y.2 := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure x =>
    intro y hy
    erw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.mem_support_pure_iff] at hy
    subst hy
    exact hs
  | sample_bind k cont ih =>
    intro y hy
    erw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨⟨i, s₁⟩, hi, hcont⟩
    rw [PMF.mem_support_map_iff] at hi
    rcases hi with ⟨i₀, _, hiEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hiEq
    exact ih i₀ s hs y hcont
  | query_bind q cont ih =>
    intro y hy
    erw [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨⟨r, s₁⟩, hq, hcont⟩
    have hs₁ : Inv s₁ := by
      rcases q with ⟨i, x⟩ | b
      · have hstep : ((corruptRouter ∅ (F.toProtocol κ ∅)).handle (.inr (.inl (i, x)))).run s =
            pure (.inl none, s) := by
          rw [corruptRouter_handle_inr_inl_of_notMem _ _ (by simp)]
          rfl
        erw [hstep, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hq
        exact (Prod.mk.inj hq).2 ▸ hs
      · erw [idealFunc_empty_handle_backdoor F onBack hback κ b s, Machine.closeEval_pure,
          PMF.mem_support_pure_iff] at hq
        exact (Prod.mk.inj hq).2 ▸ hInv b s hs
    exact ih r s₁ hs₁ y hcont

private theorem fsmt_empty_adv_preserves_msg (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    (a : AdvQ) (sS : (S κ ∅).State) (f : SmtState) :
    ∀ y ∈ (Machine.closeEval
      (((execMachine (fsmt dom).toProtocol S κ ∅).handle (.inr a)).run (sS, f))).support,
      y.2.2.msg = f.msg ∧ y.2.2.secParam = f.secParam := by
  intro y hy
  erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hy
  rcases hy with ⟨⟨⟨_, _⟩, f'⟩, hf', rfl⟩
  exact idealFunc_empty_liftNet_inv (fsmt dom) SmtState.backdoor (fun _ _ => rfl)
    (fun st => st.msg = f.msg ∧ st.secParam = f.secParam)
    (fun q st hst => by
      cases q with
      | status => exact hst
      | arm => exact hst
      | deliver => cases hlive : st.live <;> simpa [SmtState.backdoor, hlive] using hst)
    κ (((S κ ∅).handle a).run sS) f ⟨rfl, rfl⟩ _ hf'

private theorem fsmt_empty_exec_adv_inv (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    (Inv : Option (List Bool) → Prop)
    (k : AdvR → ProbOracleComp (execSpec 2 SmtInput (List Bool) AdvQ AdvR) Bool)
    (hk : ∀ r sS f, f.secParam = κ → Inv f.msg →
      ∀ y ∈ (Machine.closeEval
        ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom (k r) (sS, f))).support, y.1 = false)
    (a : AdvQ) (sS : (S κ ∅).State) (f : SmtState) (hκ : f.secParam = κ) (hinv : Inv f.msg) :
    ∀ y ∈ (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
      (queryAdv a >>= k) (sS, f))).support, y.1 = false := by
  intro y hy
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨⟨r, sS', f'⟩, hq, hcont⟩
  have hp := fsmt_empty_adv_preserves_msg dom S κ a sS f _ hq
  exact hk r sS' f' (hp.2.trans hκ) (hp.1.symm ▸ hinv) y hcont

private theorem fsmt_empty_exec_sender_inv (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    (Inv : Option (List Bool) → Prop)
    (k : ProbOracleComp (execSpec 2 SmtInput (List Bool) AdvQ AdvR) Bool)
    (hk : ∀ sS f, f.secParam = κ → Inv f.msg →
      ∀ y ∈ (Machine.closeEval
        ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom k (sS, f))).support, y.1 = false)
    (x : SmtInput)
    (hstep : ∀ f : SmtState, f.secParam = κ → Inv f.msg → Inv (SmtState.input dom 0 x f).2.msg)
    (sS : (S κ ∅).State) (f : SmtState) (hκ : f.secParam = κ) (hinv : Inv f.msg) :
    ∀ y ∈ (Machine.closeEval ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom
      (queryParty 0 x >>= fun _ => k) (sS, f))).support, y.1 = false := by
  intro y hy
  erw [Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ _ _ (by simp)] at hy
  change y ∈ (Machine.closeEval
    ((execMachine (fsmt dom).toProtocol S κ ∅).runFrom k
      (sS, (SmtState.input dom 0 x f).2))).support at hy
  have hsec : (SmtState.input dom 0 x f).2.secParam = κ := by
    rcases f with ⟨κf, fm, fa, fl, fr, fd⟩
    dsimp only at hκ
    subst hκ
    cases x with
    | recv => cases fm <;> cases fa <;> rfl
    | send m =>
      cases fm <;> cases fa <;> by_cases hd : dom κf m = true <;> simp [SmtState.input, hd]
  exact hk sS _ hsec (hstep f hκ hinv) y hy

private def mallBackdoorStep (dom : ℕ → List Bool → Bool) (q : AuthBackdoor ⊕ List Bool)
    (s : AuthState) : Option (List Bool) × AuthState :=
  match q with
  | .inl qb => AuthState.backdoor qb s
  | .inr w =>
      if dom s.secParam w then (none, { s with slot := { s.slot with msg := some w } })
      else (none, s)

private noncomputable def padXorVarSub {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) :
    (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j)
      (match j with | 0 => KeBackdoor | 1 => ChQ) (padSubBackR j)
  | 0 => (fke keyGen PadScheme.xor.keyDom).toProtocol
  | 1 => ({ State := AuthState
            init := fun κ _ => pure { secParam := κ }
            onInput := fun i x s => pure (AuthState.input PadScheme.xor.ctDom i x s)
            onBackdoor := fun q s => pure (onBack q s) } :
            IdealFunctionality 2 AuthInput (List Bool) ChQ (Option (List Bool))).toProtocol

private def padXorVarPack {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ)
    (e : KeState) (a : AuthState) :
    (j : Fin 2) → (corruptRouter ∅ (padXorVarSub keyGen onBack j κ ∅)).State
  | 0 => e | 1 => a

private theorem padXorVarPack_update_zero {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ)
    (e e' : KeState) (a : AuthState) :
    Function.update (padXorVarPack keyGen onBack κ e a) 0 e' =
      padXorVarPack keyGen onBack κ e' a :=
  funext fun j => by fin_cases j <;> rfl

private theorem padXorVarPack_update_one {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ)
    (e : KeState) (a a' : AuthState) :
    Function.update (padXorVarPack keyGen onBack κ e a) 1 a' =
      padXorVarPack keyGen onBack κ e a' :=
  funext fun j => by fin_cases j <;> rfl

private def padXorVarState {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ)
    (p : PadState) (a : AuthState) (e : KeState) :
    (corruptRouter ∅
      (composeHetFamily (padProtocol .xor) (padXorVarSub keyGen onBack) κ ∅)).State :=
  (p, padXorVarPack keyGen onBack κ e a)

private theorem padXorVar_init_eval {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ) :
    (corruptRouter ∅ (composeHetFamily (padProtocol .xor)
        (padXorVarSub keyGen onBack) κ ∅)).init.eval =
      (keyGen κ).eval.map fun k =>
        padXorVarState keyGen onBack κ {} { secParam := κ }
          { secParam := κ, external := false, key := some k } := by
  let pack := padXorVarPack keyGen onBack κ
  have hpi :
      ProbComp.eval (OracleComp.pi fun j : Fin 2 => (padXorVarSub keyGen onBack j κ ∅).init) =
      (keyGen κ).eval.map fun k =>
        pack { secParam := κ, external := false, key := some k } { secParam := κ } := by
    let a0 : (padXorVarSub keyGen onBack 1 κ ∅).State := ({ secParam := κ } : AuthState)
    have h0 : ProbComp.eval (padXorVarSub keyGen onBack 0 κ ∅).init =
        (keyGen κ).eval.map fun k =>
          (({ secParam := κ, external := false, key := some k } : KeState) :
            (padXorVarSub keyGen onBack 0 κ ∅).State) := by
      simp [padXorVarSub, IdealFunctionality.toProtocol, fke, ProbComp.eval_map]
    have h1 : ProbComp.eval (padXorVarSub keyGen onBack 1 κ ∅).init = PMF.pure a0 :=
      ProbComp.eval_pure a0
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, Fin.succ_zero_eq_one,
      h0, h1, PMF.pure_bind, PMF.pure_map]
    erw [PMF.bind_map]
    rw [PMF.map]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    exact congrArg PMF.pure (funext fun j => by fin_cases j <;> rfl)
  change ProbComp.eval
    ((OracleComp.pi fun j : Fin 2 => (padXorVarSub keyGen onBack j κ ∅).init) >>= fun sP =>
      (pure ({} : PadState) : ProbComp PadState) >>= fun sA => pure (sA, sP)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hpi]
  erw [PMF.bind_map]
  rfl

private theorem padXorVar_runFrom_ke {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ) {β : Type} (i : Fin 2)
    (k : Option (List Bool) → ProbOracleComp (hetMultiPartySpec 2 2 padSubIn padSubOut) β)
    (e : KeState) (a : AuthState) :
    (hetSessionRouter ∅ fun j => padXorVarSub keyGen onBack j κ ∅).runFrom
        (liftHetMultiParty
          (ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut)
            ⟨0, i, ()⟩ >>= k))
        (padXorVarPack keyGen onBack κ e a) =
      (hetSessionRouter ∅ fun j => padXorVarSub keyGen onBack j κ ∅).runFrom
        (liftHetMultiParty (k (KeState.input i e).1))
        (padXorVarPack keyGen onBack κ (KeState.input i e).2 a) := by
  dsimp only [liftHetMultiParty]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
    Machine.runFrom_query, SSP.parFinDep_handle]
  have hk : ((corruptRouter ∅ (padXorVarSub keyGen onBack 0 κ ∅)).handle (.inl (i, ()))).run e =
      pure (KeState.input i e) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (by simp)]
    rfl
  erw [hk, map_pure, pure_bind]
  rw [padXorVarPack_update_zero]

private theorem padXorVar_handle_inl_of_notMem {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ) (i : Fin 2)
    (x : SmtInput) (p : PadState) (sub : (j : Fin 2) → (padXorVarSub keyGen onBack j κ ∅).State) :
    ((corruptRouter ∅ (composeHetFamily (padProtocol .xor) (padXorVarSub keyGen onBack) κ ∅)).handle
        (.inl (i, x))).run (p, sub) =
      Equiv.prodAssoc _ _ _ <$>
        (hetSessionRouter ∅ fun j => padXorVarSub keyGen onBack j κ ∅).runFrom
          (liftHetMultiParty (((padProtocol .xor κ ∅).handle (.inl (i, x))).run p)) sub := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (by simp)]
  rfl

private theorem padXorProtocol_handle_sender (κ : ℕ) (x : SmtInput) (p : PadState) :
    ((padProtocol .xor κ ∅).handle (.inl (0, x))).run p =
      let p₁ := (p.clean .xor κ).record .xor κ x
      if p₁.pending.isSome && !p₁.sent then
        ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨0, 0, ()⟩ >>=
          fun r =>
            match r, p₁.pending with
            | some k, some m =>
              ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut)
                ⟨1, 0, .send (PadScheme.xor.mask κ k m)⟩ >>= fun _ =>
                pure ((none : Option (List Bool)), { p₁ with sent := true })
            | _, _ => pure ((none : Option (List Bool)), p₁)
      else pure ((none : Option (List Bool)), p₁) := by
  simp only [padProtocol, Finset.notMem_empty, ↓reduceIte]
  rfl

private theorem padXorProtocol_handle_receiver (κ : ℕ) (x : SmtInput) (p : PadState) :
    ((padProtocol .xor κ ∅).handle (.inl (1, x))).run p =
      ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨0, 1, ()⟩ >>=
        fun r =>
          ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨1, 1, .recv⟩ >>=
            fun c => pure (r.bind fun k => c.map (PadScheme.xor.unmask κ k), p.clean .xor κ) := by
  simp only [padProtocol, Finset.notMem_empty, ↓reduceIte]
  rfl

private theorem padXorVar_handle_sender {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ) (x : SmtInput)
    (p : PadState) (a : AuthState) (e : KeState) :
    ((corruptRouter ∅ (composeHetFamily (padProtocol .xor) (padXorVarSub keyGen onBack) κ ∅)).handle
        (.inl (0, x))).run (padXorVarState keyGen onBack κ p a e) =
      pure (none, padXorVarState keyGen onBack κ
        (padRealSender .xor κ x (p, a, e)).1
        (padRealSender .xor κ x (p, a, e)).2.1
        (padRealSender .xor κ x (p, a, e)).2.2) := by
  dsimp only [padXorVarState]
  erw [padXorVar_handle_inl_of_notMem, padXorProtocol_handle_sender]
  simp only [padRealSender]
  split_ifs with hw
  · erw [padXorVar_runFrom_ke]
    cases hkey : (KeState.input 0 e).1 with
    | none => rfl
    | some k =>
      cases hpend : ((p.clean .xor κ).record .xor κ x).pending with
      | none => rfl
      | some m =>
        dsimp only [liftHetMultiParty]
        erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
          Machine.runFrom_query, SSP.parFinDep_handle]
        have ha : ((corruptRouter ∅ (padXorVarSub keyGen onBack 1 κ ∅)).handle
            (.inl (0, .send (PadScheme.xor.mask κ k m)))).run a =
            pure (AuthState.input PadScheme.xor.ctDom 0 (.send (PadScheme.xor.mask κ k m)) a) := by
          rw [corruptRouter_handle_inl_of_notMem _ _ (by simp)]
          rfl
        erw [ha, map_pure]
        dsimp only [Equiv.prodAssoc]
        erw [padXorVarPack_update_one]
        rfl
  · rfl

private theorem padXorVar_handle_net_sub {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ) (j : Fin 2)
    (q : match j with | 0 => KeBackdoor | 1 => ChQ) (p : PadState)
    (s : (i : Fin 2) → (corruptRouter ∅ (padXorVarSub keyGen onBack i κ ∅)).State)
    (r : padSubBackR j) (sj' : (corruptRouter ∅ (padXorVarSub keyGen onBack j κ ∅)).State)
    (hq : ((corruptRouter ∅ (padXorVarSub keyGen onBack j κ ∅)).handle (.inr (.inr q))).run (s j) =
      pure (.inr r, sj')) :
    ((corruptRouter ∅ (composeHetFamily (padProtocol .xor) (padXorVarSub keyGen onBack) κ ∅)).handle
        (.inr (.inr (.sub j (.inr q))))).run (p, s) =
      pure (.inr (.inr ⟨j, .inr r⟩), (p, Function.update s j sj')) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  change _ <$> (Equiv.prodAssoc _ _ _ <$>
    (hetSessionRouter ∅ fun i => padXorVarSub keyGen onBack i κ ∅).runFrom
      ((StateT.lift ((fun r => (Sum.inr ⟨j, r⟩ : PadHetNetR)) <$>
        ProbOracleComp.query (spec := hetSessionSpec 2 padSubIn padSubOut
          (fun i => RoutedNetQ 2 (padSubIn i) (match i with | 0 => KeBackdoor | 1 => ChQ))
          (fun i => RoutedNetR (padSubOut i) (padSubBackR i))) ⟨j, Sum.inr (.inr q)⟩)).run p)
      s) = _
  erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
    SSP.parFinDep_handle, hq, map_pure]
  rfl

private theorem padXorVar_handle_net_ke {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ) (q : KeBackdoor)
    (p : PadState) (a : AuthState) (e : KeState) :
    ((corruptRouter ∅ (composeHetFamily (padProtocol .xor) (padXorVarSub keyGen onBack) κ ∅)).handle
        (.inr (.inr (.sub 0 (.inr q))))).run (padXorVarState keyGen onBack κ p a e) =
      pure (.inr (.inr ⟨0, .inr (KeState.backdoor PadScheme.xor.keyDom q e).1⟩),
        padXorVarState keyGen onBack κ p a (KeState.backdoor PadScheme.xor.keyDom q e).2) := by
  dsimp only [padXorVarState]
  rw [padXorVar_handle_net_sub keyGen onBack κ 0 q p _ _ _ (by
    rw [corruptRouter_handle_inr_inr]
    rfl), padXorVarPack_update_zero]
  rfl

private theorem padXorVar_handle_net_ch {ChQ : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : ChQ → AuthState → Option (List Bool) × AuthState) (κ : ℕ) (q : ChQ)
    (p : PadState) (a : AuthState) (e : KeState) :
    ((corruptRouter ∅ (composeHetFamily (padProtocol .xor) (padXorVarSub keyGen onBack) κ ∅)).handle
        (.inr (.inr (.sub 1 (.inr q))))).run (padXorVarState keyGen onBack κ p a e) =
      pure (.inr (.inr ⟨1, .inr (onBack q a).1⟩),
        padXorVarState keyGen onBack κ p (onBack q a).2 e) := by
  dsimp only [padXorVarState]
  rw [padXorVar_handle_net_sub keyGen onBack κ 1 q p _ _ _ (by
    rw [corruptRouter_handle_inr_inr]
    rfl), padXorVarPack_update_one]
  rfl

private noncomputable abbrev malleablePadHybrid :=
  composeHetFamily (padProtocol .xor)
    (padXorVarSub PadScheme.xor.keyGen (mallBackdoorStep PadScheme.xor.ctDom))

private def padTamperEnv : Environment 2 SmtInput (List Bool)
    (RoutedNetQ 2 SmtInput (HetMultiNetQ 2 Unit fun j =>
      RoutedNetQ 2 (padSubIn j) (match j with | 0 => KeBackdoor | 1 => AuthBackdoor ⊕ List Bool)))
    PadRealR := fun κ _ => do
  let _ ← queryParty (0 : Fin 2) (.send (List.replicate κ false))
  let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
  let _ ← queryParty (0 : Fin 2) .recv
  let r ← queryAdv (.inr (.sub 1 (.inr (.inl .leak))))
  let c := match r with | .inr (.inr ⟨1, .inr (some w)⟩) => w | _ => []
  let _ ← queryAdv (.inr (.sub 1 (.inr (.inr (c.map (! ·))))))
  let _ ← queryAdv (.inr (.sub 1 (.inr (.inl .release))))
  let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
  let out ← queryParty (1 : Fin 2) .recv
  pure (decide (out = some (List.replicate κ true)))

private theorem eval_exec_malleablePadHybrid_tamper :
    (exec malleablePadHybrid (dummyAdversary 2 _ _) ∅ padTamperEnv 2 []).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  erw [padXorVar_init_eval PadScheme.xor.keyGen (mallBackdoorStep PadScheme.xor.ctDom) 2,
    PMF.bind_map, BitString.eval_sampleList]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_).trans (PMF.bind_const _ _)
  have hlen : k.length = 2 := BitString.length_of_mem_support_uniformList hk
  have hrx (p : PadState) (a : AuthState) (e : KeState) :
      ((corruptRouter ∅ (malleablePadHybrid 2 ∅)).handle (.inl (1, .recv))).run
          (padXorVarState PadScheme.xor.keyGen (mallBackdoorStep PadScheme.xor.ctDom) 2 p a e) =
        pure ((padRealReceiver .xor 2 (p, a, e)).1,
          padXorVarState PadScheme.xor.keyGen (mallBackdoorStep PadScheme.xor.ctDom) 2
            (padRealReceiver .xor 2 (p, a, e)).2.1
            (padRealReceiver .xor 2 (p, a, e)).2.2.1
            (padRealReceiver .xor 2 (p, a, e)).2.2.2) := by
    dsimp only [padXorVarState]
    erw [padXorVar_handle_inl_of_notMem, padXorProtocol_handle_receiver]
    erw [padXorVar_runFrom_ke]
    dsimp only [liftHetMultiParty]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
      Machine.runFrom_query, SSP.parFinDep_handle,
      corruptRouter_handle_inl_of_notMem _ _ (by simp), map_pure]
    dsimp only [Equiv.prodAssoc]
    erw [padXorVarPack_update_one]
    rfl
  dsimp only [Function.comp_apply, padTamperEnv]
  erw [Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_sender, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_net_ke, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_sender, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_net_ch, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_net_ch, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_net_ch, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_net_ke, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, hrx, pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rcases k with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩ <;> simp_all [padRealSender, padRealReceiver,
    PadState.clean, PadState.record, PadScheme.xor, KeState.input, KeState.backdoor,
    KeState.setReq, KeState.out, KeState.setOut, AuthState.input, AuthState.backdoor,
    mallBackdoorStep, AuthSlot.submit, AuthSlot.release, AuthSlot.read, Option.filter_some]

private theorem eval_exec_ideal_padTamper_false
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus _ PadRealR) :
    (exec (fsmt PadScheme.xor.msgDom).toProtocol S ∅ padTamperEnv 2 []).eval = PMF.pure false := by
  let Inv : Option (List Bool) → Prop := fun o => o = none ∨ o = some [false, false]
  let extractC : PadRealR → List Bool | .inr (.inr ⟨1, .inr (some w)⟩) => w | _ => []
  have h8 : ∀ sS f, f.secParam = 2 → Inv f.msg →
      ∀ y ∈ (Machine.closeEval ((execMachine (fsmt PadScheme.xor.msgDom).toProtocol S 2 ∅).runFrom
        (do let out ← queryParty (1 : Fin 2) .recv; pure (decide (out = some [true, true])))
        (sS, f))).support, y.1 = false := fun sS f _ hinv y hy => by
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (by simp)] at hy
    change y ∈ (Machine.closeEval
      ((execMachine (fsmt PadScheme.xor.msgDom).toProtocol S 2 ∅).runFrom
        (pure (decide ((SmtState.input PadScheme.xor.msgDom 1 .recv f).1 = some [true, true])))
        (sS, (SmtState.input PadScheme.xor.msgDom 1 .recv f).2))).support at hy
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    simp only [SmtState.input, decide_eq_false_iff_not]
    rcases hinv with h | h <;> split_ifs <;> simp [h]
  have h7 := fsmt_empty_exec_adv_inv PadScheme.xor.msgDom S 2 Inv (fun _ => _) (fun _ => h8)
    (.inr (.sub 0 (.inr (.deliver 1))))
  have h6 := fsmt_empty_exec_adv_inv PadScheme.xor.msgDom S 2 Inv (fun _ => _) (fun _ => h7)
    (.inr (.sub 1 (.inr (.inl .release))))
  have h4 := fsmt_empty_exec_adv_inv PadScheme.xor.msgDom S 2 Inv
    (fun r => queryAdv (.inr (.sub 1 (.inr (.inr ((extractC r).map (! ·)))))) >>= fun _ => _)
    (fun r => fsmt_empty_exec_adv_inv PadScheme.xor.msgDom S 2 Inv (fun _ => _) (fun _ => h6)
      (.inr (.sub 1 (.inr (.inr ((extractC r).map (! ·)))))))
    (.inr (.sub 1 (.inr (.inl .leak))))
  have h3 := fsmt_empty_exec_sender_inv PadScheme.xor.msgDom S 2 Inv _ h4 .recv (fun f _ hinv => by
    simp only [SmtState.input, ↓reduceIte]
    split_ifs <;> exact hinv)
  have h2 := fsmt_empty_exec_adv_inv PadScheme.xor.msgDom S 2 Inv (fun _ => _) (fun _ => h3)
    (.inr (.sub 0 (.inr (.deliver 0))))
  have h1 := fsmt_empty_exec_sender_inv PadScheme.xor.msgDom S 2 Inv _ h2
    (.send [false, false]) (fun f _ hinv => by
      rcases f with ⟨κf, fm, fa, fl, fr, fd⟩
      rcases hinv with rfl | rfl
      · by_cases hd : PadScheme.xor.msgDom κf [false, false] = true <;>
          cases fa <;> simp [Inv, SmtState.input, hd]
      · cases fa <;> simp [Inv, SmtState.input])
  refine Probability.PMF.ext_bool ?_
  have hnot :
      true ∉ (exec (fsmt PadScheme.xor.msgDom).toProtocol S ∅ padTamperEnv 2 []).eval.support :=
    fun ht => by
      rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at ht
      rcases ht with ⟨⟨sS, f₀⟩, hinit, hmem⟩
      have h2' := (mem_support_execMachine_init hinit).2
      change f₀ ∈ (pure ({ secParam := 2 } : SmtState) : ProbComp SmtState).eval.support at h2'
      rw [ProbComp.eval_pure] at h2'
      have hf0 : f₀ = { secParam := 2 } := (PMF.mem_support_pure_iff _ _).mp h2'
      rw [PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨y, hy, hy1⟩
      exact Bool.noConfusion (hy1.symm.trans (h1 sS _ rfl (Or.inl rfl) y (hf0 ▸ hy)))
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot, PMF.pure_apply]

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

/-- **Unauthenticated / malleable channel tampering refutation:** replacing `fauth` with `fmall`
cannot realize `fsmt PadScheme.xor.msgDom` with any error `< 1` at `(κ = 2, qZ = 8)`, against any
simulator `S`. -/
example (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus _ PadRealR)
    (ε : ℕ → ℕ → ℝ≥0) (hε : ε 2 8 < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame malleablePadHybrid)
      (ucGame (fsmt PadScheme.xor.msgDom).toProtocol S)
      ucWithinCalls ε := by
  have hwithin : ucWithinCalls 2 8 ⟨∅, padTamperEnv, []⟩ :=
    ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  refine Game.IndistinguishableWithin.not_of_lt 2 8 ⟨∅, padTamperEnv, []⟩ hwithin ?_
  rw [ucDummyGame, ucGame, ucGame, eval_exec_malleablePadHybrid_tamper,
    eval_exec_ideal_padTamper_false S]
  simpa [Game.advantage, Game.succProbability, PMF.pure_apply] using hε

private noncomputable def fixedKeyPadHybrid (k₀ : ℕ → List Bool) :
    Protocol 2 SmtInput (List Bool) PadHetNetQ PadHetNetR :=
  composeHetFamily (padProtocol .xor) (padXorVarSub (fun κ => pure (k₀ κ)) AuthState.backdoor)

private noncomputable def padFixedKeyLeakEnv (k₀ : ℕ → List Bool) :
    Environment 2 SmtInput (List Bool) PadRealQ PadRealR := fun κ _ => do
  let m ← ProbOracleComp.sample (BitString.sampleList κ)
  let _ ← queryParty (0 : Fin 2) (.send m)
  let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
  let _ ← queryParty (0 : Fin 2) .recv
  let r ← queryAdv (.inr (.sub 1 (.inr .leak)))
  let ct := match r with | .inr (.inr ⟨1, .inr (some w)⟩) => w | _ => []
  pure (decide (ct = List.zipWith Bool.xor (k₀ κ) m))

private theorem idealFunc_empty_liftNet_comm {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (onBack : BackQ → F.State → BackR × F.State)
    (hback : ∀ q s, F.onBackdoor q s = pure (onBack q s))
    (Inv : F.State → Prop) (hInv : ∀ q s, Inv s → Inv (onBack q s).2)
    (g : F.State → F.State)
    (hcomm : ∀ q s, Inv s → onBack q (g s) = ((onBack q s).1, g (onBack q s).2))
    (κ : ℕ) {β : Type}
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) β) (s : F.State) (hs : Inv s) :
    (corruptRouter ∅ (F.toProtocol κ ∅)).runFrom (liftNet prog) (g s) =
      (fun (x, s') => (x, g s')) <$>
        (corruptRouter ∅ (F.toProtocol κ ∅)).runFrom (liftNet prog) s := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure x =>
    erw [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.runFrom_pure,
      map_pure]
  | sample_bind k cont ih =>
    dsimp only [liftNet]
    have hrun (st : F.State) :
        (corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
          (Machine.liftRightProgram (partySpec n In Out)
            (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) st =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= fun i =>
          (corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
            (Machine.liftRightProgram (partySpec n In Out) (cont i)) st := by
      rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
      refine (Machine.runFrom_bind (corruptRouter ∅ (F.toProtocol κ ∅)) _ _ st).trans ?_
      refine (congrArg (· >>= _)
        (Machine.runFrom_sample (corruptRouter ∅ (F.toProtocol κ ∅))
          (ProbComp.unifFin k) st)).trans ?_
      rw [bind_map_left]
    rw [hrun (g s), hrun s, map_bind]
    exact bind_congr fun i => ih i s hs
  | query_bind q cont ih =>
    dsimp only [liftNet]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query]
    rcases q with ⟨i, x⟩ | b
    · have hst (st : F.State) :
          ((corruptRouter ∅ (F.toProtocol κ ∅)).handle (.inr (.inl (i, x)))).run st =
            pure (.inl none, st) := by
        rw [corruptRouter_handle_inr_inl_of_notMem _ _ (by simp)]
        rfl
      erw [hst (g s), hst s, pure_bind, pure_bind]
      exact ih (.inl none) s hs
    · erw [idealFunc_empty_handle_backdoor F onBack hback κ b (g s),
        idealFunc_empty_handle_backdoor F onBack hback κ b s, hcomm b s hs, pure_bind, pure_bind]
      exact ih (.inr (onBack b s).1) (onBack b s).2 (hInv b s hs)

private theorem fsmt_empty_adv_swap_msg (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR) (κ : ℕ)
    (a : AdvQ) (sS : (S κ ∅).State) (f : SmtState) (m m' : List Bool) (hf : f.msg = some m) :
    ((execMachine (fsmt dom).toProtocol S κ ∅).handle (.inr a)).run
        (sS, { f with msg := some m' }) =
      (fun (r, sS', f₁) => (r, sS', { f₁ with msg := some m' })) <$>
        ((execMachine (fsmt dom).toProtocol S κ ∅).handle (.inr a)).run (sS, f) := by
  erw [execMachine_handle_inr, execMachine_handle_inr,
    idealFunc_empty_liftNet_comm (fsmt dom) SmtState.backdoor (fun _ _ => rfl)
      (fun st => st.msg = some m)
      (fun q st hst => by
        cases q with
        | status => exact hst
        | arm => exact hst
        | deliver => cases hlive : st.live <;> simpa [SmtState.backdoor, hlive] using hst)
      (fun st => { st with msg := some m' })
      (fun q st hst => by
        cases q with
        | status => simp only [SmtState.backdoor, hst, Option.isSome_some]; rfl
        | arm => simp only [SmtState.backdoor, hst, Option.isSome_some]; rfl
        | deliver =>
          cases hlive : st.live <;>
            simp only [SmtState.backdoor, hst, hlive, Option.isSome_some, ↓reduceIte,
              Bool.false_eq_true] <;> rfl)
      κ (((S κ ∅).handle a).run sS) f hf,
    Functor.map_map, Functor.map_map]

private theorem bind_uniformList_decide_eq_le {α : Type} [DecidableEq α] (κ : ℕ) (p : PMF α)
    (target : List Bool → α)
    (hinj : ∀ m₁ m₂, m₁.length = κ → m₂.length = κ → target m₁ = target m₂ → m₁ = m₂) :
    ((BitString.uniformList κ).bind fun m => p.map fun r => decide (r = target m)) true ≤
      ((2 ^ κ : ℝ≥0)⁻¹ : ℝ≥0∞) := by
  have hlen0 : ∀ m : List Bool, m.length ≠ κ → BitString.uniformList κ m = 0 := fun m hlen => by
    by_contra hnz
    exact hlen (BitString.length_of_mem_support_uniformList ((PMF.mem_support_iff _ _).mpr hnz))
  simp_rw [PMF.map]
  rw [PMF.bind_comm, PMF.bind_apply]
  have hrow : ∀ r : α,
      ((BitString.uniformList κ).map fun m => decide (r = target m)) true ≤
        ((2 ^ κ : ℝ≥0)⁻¹ : ℝ≥0∞) := fun r => by
    rw [PMF.map_apply]
    by_cases hex : ∃ m₀ : List Bool, m₀.length = κ ∧ r = target m₀
    · rcases hex with ⟨m₀, hm₀, rfl⟩
      rw [tsum_eq_single m₀]
      · simpa [one_div, ENNReal.coe_inv (by positivity : ((2 ^ κ : ℕ) : ℝ≥0) ≠ 0)] using
          BitString.uniformList_apply_le κ m₀
      · intro m hm
        by_cases hlen : m.length = κ
        · simp [show target m₀ ≠ target m from fun heq => hm (hinj m₀ m hm₀ hlen heq).symm]
        · simp [hlen0 m hlen]
    · push Not at hex
      refine (tsum_congr fun m => ?_).le.trans (by rw [tsum_zero]; exact bot_le)
      by_cases hlen : m.length = κ <;> simp [hex, hlen, hlen0]
  calc
    (∑' r : α, p r * ((BitString.uniformList κ).bind fun m =>
        PMF.pure (decide (r = target m))) true)
      ≤ ∑' r : α, p r * ((2 ^ κ : ℝ≥0)⁻¹ : ℝ≥0∞) :=
        tsum_le_tsum fun r => mul_le_mul_right (by simpa [PMF.map] using hrow r) (p r)
    _ = ((2 ^ κ : ℝ≥0)⁻¹ : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem closeEval_runFrom_sampleList {ι : Type} {spec : OracleSpec ι} {β : Type}
    (M : Machine OracleSpec.empty spec) (κ : ℕ)
    (k : List Bool → ProbOracleComp spec β) (s : M.State) :
    (Machine.closeEval
        (M.runFrom (ProbOracleComp.sample (BitString.sampleList κ) >>= k) s)).map Prod.fst =
      (BitString.uniformList κ).bind fun m =>
        (Machine.closeEval (M.runFrom (k m) s)).map Prod.fst := by
  erw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, BitString.eval_sampleList, PMF.map_bind,
    PMF.bind_map]
  rfl

private theorem closeEval_runFrom_bind_pure {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (M : Machine OracleSpec.empty spec) (prog : ProbOracleComp spec α) (f : α → β)
    (s : M.State) :
    (Machine.closeEval (M.runFrom (prog >>= fun r => pure (f r)) s)).map Prod.fst =
      ((Machine.closeEval (M.runFrom prog s)).map Prod.fst).map f := by
  erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
  have hp : ∀ x : α × M.State,
      (Machine.closeEval (M.runFrom (pure (f x.1)) x.2)).map Prod.fst = PMF.pure (f x.1) :=
    fun x => by erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp_rw [hp]
  change (Machine.closeEval (M.runFrom prog s)).map (fun x => f x.1) = _
  rw [PMF.map_comp]
  rfl

private theorem eval_exec_fixedKeyPadHybrid_leak (k₀ : ℕ → List Bool) (κ : ℕ)
    (hk₀ : (k₀ κ).length = κ) :
    (exec (fixedKeyPadHybrid k₀) (dummyAdversary 2 _ _) ∅ (padFixedKeyLeakEnv k₀) κ []).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  erw [padXorVar_init_eval (fun κ => pure (k₀ κ)) AuthState.backdoor κ,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, closeEval_runFrom_sampleList]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_).trans (PMF.bind_const _ _)
  have hmlen : m.length = κ := BitString.length_of_mem_support_uniformList hm
  erw [Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_sender, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_net_ke, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_sender, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, padXorVar_handle_net_ch, pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [padRealSender, PadState.clean, PadState.record, PadScheme.xor, KeState.input,
    KeState.backdoor, KeState.setReq, KeState.out, KeState.setOut, AuthState.input,
    AuthState.backdoor, AuthSlot.submit, Option.filter_some, hk₀, hmlen]

private theorem fsmt_empty_fixedKey_leak_indep (κ : ℕ)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR)
    (sS : (S κ ∅).State) (m : List Bool) :
    let M := execMachine (fsmt PadScheme.xor.msgDom).toProtocol S κ ∅
    let leakProg : ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) PadRealR := do
      let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
      let _ ← queryParty (0 : Fin 2) .recv
      queryAdv (.inr (.sub 1 (.inr .leak)))
    (Machine.closeEval (M.runFrom leakProg (sS, { secParam := κ, msg := some m }))).map Prod.fst =
      (Machine.closeEval (M.runFrom leakProg
        (sS, { secParam := κ, msg := some (List.replicate κ false) }))).map Prod.fst := by
  intro M leakProg
  let m₀ : List Bool := List.replicate κ false
  dsimp only [leakProg]
  erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
    fsmt_empty_adv_swap_msg PadScheme.xor.msgDom S κ _ sS { secParam := κ, msg := some m₀ } m₀ m
      rfl,
    Machine.closeEval_bind, Machine.closeEval_bind, Machine.closeEval_map, PMF.map_bind,
    PMF.map_bind, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, sS₁, f₁⟩ h1 => ?_
  have hf1 : f₁.msg = some m₀ :=
    (fsmt_empty_adv_preserves_msg PadScheme.xor.msgDom S κ _ sS _ _ h1).1
  have hrec : (SmtState.input PadScheme.xor.msgDom 0 .recv { f₁ with msg := some m }).2 =
      { (SmtState.input PadScheme.xor.msgDom 0 .recv f₁).2 with msg := some m } ∧
      (SmtState.input PadScheme.xor.msgDom 0 .recv f₁).2.msg = some m₀ := by
    cases ha : f₁.armed <;> simp [SmtState.input, hf1, ha]
  dsimp only [Function.comp_apply, queryAdv]
  erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ _ _ _ (by simp),
    execMachine_handle_inl_of_notMem _ _ _ _ (by simp), pure_bind, pure_bind,
    Machine.runFrom_query, Machine.runFrom_query]
  dsimp only
  erw [hrec.1, fsmt_empty_adv_swap_msg PadScheme.xor.msgDom S κ _ sS₁ _ m₀ m hrec.2,
    Machine.closeEval_map, PMF.map_comp]
  rfl

private theorem ideal_fixedKey_succProbability_le (k₀ : ℕ → List Bool) (κ : ℕ)
    (hk₀ : (k₀ κ).length = κ)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR) :
    Game.succProbability
      (ucGame (fsmt PadScheme.xor.msgDom).toProtocol S ⟨∅, padFixedKeyLeakEnv k₀, []⟩ κ) ≤
      (2 ^ κ : ℝ≥0)⁻¹ := by
  let M := execMachine (fsmt PadScheme.xor.msgDom).toProtocol S κ ∅
  let leakProg : ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) PadRealR := do
    let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
    let _ ← queryParty (0 : Fin 2) .recv
    queryAdv (.inr (.sub 1 (.inr .leak)))
  let extractCt : PadRealR → List Bool | .inr (.inr ⟨1, .inr (some w)⟩) => w | _ => []
  let idealOut : PMF (List Bool) := (S κ ∅).init.eval.bind fun sS =>
    ((Machine.closeEval (M.runFrom leakProg
      (sS, { secParam := κ, msg := some (List.replicate κ false) }))).map Prod.fst).map extractCt
  have hi : M.init.eval = (S κ ∅).init.eval.map fun sS =>
      ((sS, ({ secParam := κ } : SmtState)) : M.State) := by
    change ((corruptRouter ∅ ((fsmt PadScheme.xor.msgDom).toProtocol κ ∅)).init >>= fun sP =>
      (S κ ∅).init >>= fun sS => pure (sS, sP)).eval = _
    simp only [corruptRouter, IdealFunctionality.toProtocol, fsmt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.map]
    rfl
  have heq : (exec (fsmt PadScheme.xor.msgDom).toProtocol S ∅ (padFixedKeyLeakEnv k₀) κ []).eval =
      (BitString.uniformList κ).bind fun m =>
        idealOut.map fun r => decide (r = List.zipWith Bool.xor (k₀ κ) m) := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    erw [hi, PMF.bind_map]
    have hrun : ∀ sS : (S κ ∅).State,
        (Machine.closeEval (M.runFrom (padFixedKeyLeakEnv k₀ κ []) (sS, { secParam := κ }))).map
          Prod.fst =
        (BitString.uniformList κ).bind fun m =>
          (((Machine.closeEval (M.runFrom leakProg
            (sS, { secParam := κ, msg := some (List.replicate κ false) }))).map Prod.fst).map
              extractCt).map fun r => decide (r = List.zipWith Bool.xor (k₀ κ) m) := by
      intro sS
      dsimp only [padFixedKeyLeakEnv]
      erw [closeEval_runFrom_sampleList]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_
      have hmlen : m.length = κ := BitString.length_of_mem_support_uniformList hm
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        execMachine_handle_inl_of_notMem _ _ _ _ (by simp), pure_bind]
      have hsend : (SmtState.input PadScheme.xor.msgDom 0 (.send m) { secParam := κ }).2 =
          { secParam := κ, msg := some m } := by simp [SmtState.input, PadScheme.xor, hmlen]
      change (Machine.closeEval (M.runFrom
        (leakProg >>= fun r => pure (decide (extractCt r = List.zipWith Bool.xor (k₀ κ) m)))
        (sS, (SmtState.input PadScheme.xor.msgDom 0 (.send m) { secParam := κ }).2))).map
        Prod.fst = _
      rw [hsend]
      erw [closeEval_runFrom_bind_pure M leakProg
        (fun r => decide (extractCt r = List.zipWith Bool.xor (k₀ κ) m))
        (sS, { secParam := κ, msg := some m }),
        fsmt_empty_fixedKey_leak_indep κ S sS m, PMF.map_comp, PMF.map_comp]
      rw [PMF.map_comp]
      rfl
    change ((S κ ∅).init.eval.bind fun sS =>
      (Machine.closeEval (M.runFrom (padFixedKeyLeakEnv k₀ κ []) (sS, { secParam := κ }))).map
        Prod.fst) = _
    simp_rw [hrun, idealOut, PMF.map_bind]
    pmf_swap
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ENNReal.coe_inv (by positivity : (2 ^ κ : ℝ≥0) ≠ 0)]
  change (exec (fsmt PadScheme.xor.msgDom).toProtocol S ∅
      (padFixedKeyLeakEnv k₀) κ []).eval true ≤ _
  rw [heq]
  exact bind_uniformList_decide_eq_le κ idealOut (List.zipWith Bool.xor (k₀ κ))
    fun m₁ m₂ hm₁ hm₂ heq' => by
      rw [← BitString.zipWith_xor_self_left (k₀ κ) m₁ (hk₀.trans hm₁.symm), heq',
        BitString.zipWith_xor_self_left (k₀ κ) m₂ (hk₀.trans hm₂.symm)]

/-- **Fixed-key OTP refutation:** replacing `fke`'s uniform key with a fixed `κ`-bit key `1^κ`
(`fixedKeyPadHybrid`) cannot realize `fsmt PadScheme.xor.msgDom` with any error `< 3 / 4` at
`(κ = 2, qZ = 6)`, against any simulator `S`. -/
example (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus PadRealQ PadRealR)
    (ε : ℕ → ℕ → ℝ≥0) (hε : ε 2 6 < 3 / 4) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (fixedKeyPadHybrid fun κ => List.replicate κ true))
      (ucGame (fsmt PadScheme.xor.msgDom).toProtocol S)
      ucWithinCalls ε := by
  have hwithin :
      ucWithinCalls 2 6 ⟨∅, padFixedKeyLeakEnv (fun κ => List.replicate κ true), []⟩ := by
    have hs : (BitString.sampleList 2).IsQueryBounded 2 := by
      simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) 2
    exact ((Machine.isQueryBounded_sample hs).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hge : 1 - (2 ^ 2 : ℝ≥0)⁻¹ ≤
      Game.advantage
        (ucDummyGame (fixedKeyPadHybrid fun κ => List.replicate κ true)
          ⟨∅, padFixedKeyLeakEnv (fun κ => List.replicate κ true), []⟩ 2)
        (ucGame (fsmt PadScheme.xor.msgDom).toProtocol S
          ⟨∅, padFixedKeyLeakEnv (fun κ => List.replicate κ true), []⟩ 2) :=
    one_sub_le_advantage (by
      rw [ucDummyGame, ucGame, eval_exec_fixedKeyPadHybrid_leak _ 2 List.length_replicate,
        Game.succProbability]
      simp [PMF.pure_apply])
      (ideal_fixedKey_succProbability_le (fun κ => List.replicate κ true) 2 List.length_replicate S)
  have h34 : (3 / 4 : ℝ≥0) ≤ 1 - (2 ^ 2 : ℝ≥0)⁻¹ :=
    le_tsub_iff_right (NNReal.coe_le_coe.mp (by norm_num)) |>.mpr
      (NNReal.coe_le_coe.mp (by norm_num))
  exact Game.IndistinguishableWithin.not_of_lt 2 6
    ⟨∅, padFixedKeyLeakEnv (fun κ => List.replicate κ true), []⟩ hwithin
    (lt_of_lt_of_le hε (le_trans h34 hge))

end BoundaryRefutations

end CslibFrontierTests.Crypto.ConcreteUcOTPSecureChannel
