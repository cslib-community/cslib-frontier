/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete

/-!
# Concrete tests for UC compose-step budgets, closeness transfers, and sharpness

Exercises every concrete query/call budget, port-asymmetric `corruptRouter`, `corruptHybrid`,
`idealNetOracle`, `execMachine`, and `liftNet (queryNetAll _)` closeness transfer, and exact `= 1`
sharpness separation from `CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcComposeStep

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

section Coins

/-- Uniform coin over `{0..7}` returning `true` iff outcome `< 4` (`1 / 2` bias). -/
private def coinHalf : ProbComp Bool := do
  let x ← ProbComp.unifFin 7
  pure (decide (x.val < 4))

/-- Uniform coin over `{0..7}` returning `true` iff outcome `< 5` (`5 / 8` bias). -/
private def coinFiveEighths : ProbComp Bool := do
  let x ← ProbComp.unifFin 7
  pure (decide (x.val < 5))

private theorem closeTo_coinHalf_fiveEighths :
    CloseTo coinHalf.eval coinFiveEighths.eval (1 / 8 : ℝ≥0∞) := by
  intro S
  classical
  have hunif : ∀ p : Fin 8 → Bool,
      ((ProbComp.unifFin 7 >>= fun x => pure (p x)).eval) =
        (PMF.uniformOfFintype (Fin 8)).map p := by
    intro p
    simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure,
      ← PMF.bind_pure_comp, Function.comp_def]
  have hsum : ∀ p : Fin 8 → Bool,
      ((PMF.uniformOfFintype (Fin 8)).map p).toOuterMeasure S =
        ∑ x : Fin 8, if p x ∈ S then (1 / 8 : ℝ≥0∞) else 0 := by
    intro p
    rw [PMF.toOuterMeasure_apply]
    simp_rw [Set.indicator_apply, PMF.map_apply]
    rw [tsum_bool]
    simp_rw [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
    by_cases hT : true ∈ S <;> by_cases hF : false ∈ S
    · simp only [hT, hF, ↓reduceIte, one_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases p i <;> simp [hT, hF]
    · simp only [hT, hF, ↓reduceIte, one_div, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases p i <;> simp [hT, hF]
    · simp only [hT, hF, ↓reduceIte, one_div, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases p i <;> simp [hT, hF]
    · simp only [hT, hF, ↓reduceIte, add_zero, one_div]
      symm
      exact Finset.sum_eq_zero fun i _ => by cases hpi : p i <;> simp [hT, hF]
  have hle : ∀ i : Fin 8,
      (if decide (i.val < 4) ∈ S then (1 / 8 : ℝ≥0∞) else 0) ≤
        (if decide (i.val < 5) ∈ S then (1 / 8 : ℝ≥0∞) else 0) +
          (if i.val = 4 then (1 / 8 : ℝ≥0∞) else 0) := by
    intro i
    fin_cases i <;> dsimp only <;> split_ifs <;> simp_all
  have htail : (∑ x : Fin 8, if x.val = 4 then (1 / 8 : ℝ≥0∞) else 0) = 1 / 8 := by
    simp [Fin.sum_univ_eight]
  rw [show coinHalf = ProbComp.unifFin 7 >>= fun x => pure (decide (x.val < 4)) from rfl,
    show coinFiveEighths = ProbComp.unifFin 7 >>= fun x => pure (decide (x.val < 5)) from rfl,
    hunif, hunif, hsum, hsum]
  calc
    ∑ x : Fin 8, (if decide (x.val < 4) ∈ S then (1 / 8 : ℝ≥0∞) else 0)
      ≤ ∑ x : Fin 8, ((if decide (x.val < 5) ∈ S then (1 / 8 : ℝ≥0∞) else 0) +
          (if x.val = 4 then (1 / 8 : ℝ≥0∞) else 0)) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (∑ x : Fin 8, if decide (x.val < 5) ∈ S then (1 / 8 : ℝ≥0∞) else 0) +
          (1 / 8 : ℝ≥0∞) := by
        rw [Finset.sum_add_distrib, htail]

private theorem closeTo_sample_pure_map {α : Type} (f : Bool → α) :
    CloseTo
      ((Machine.closeEval (do
          let b ← ProbOracleComp.sample coinHalf
          pure (f b, ()))).map (Prod.map _root_.id _root_.id))
      (Machine.closeEval (do
          let b ← ProbOracleComp.sample coinFiveEighths
          pure (f b, ())))
      (1 / 8 : ℝ≥0∞) := by
  simp only [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
    PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
  change CloseTo (coinHalf.eval.bind (PMF.pure ∘ fun b => (f b, ())))
    (coinFiveEighths.eval.bind (PMF.pure ∘ fun b => (f b, ()))) (1 / 8)
  rw [PMF.bind_pure_comp, PMF.bind_pure_comp]
  exact closeTo_coinHalf_fiveEighths.map fun b => (f b, ())

end Coins

section Machines

/-- `2`-party functionality drawing `honestCoin` only on honest party `1`, and `0` coins on party
`0` and backdoors (used to test `i ∈ C` scoping in `isQueryBounded_routedStep`). -/
private def party1CoinFunc (honestCoin : ProbComp Bool) :
    IdealFunctionality 2 Unit Bool Unit Bool where
  State := Unit
  init _ _ := pure ()
  onInput i _ := fun s =>
    if i = 0 then pure (some true, s) else do
      let b ← honestCoin
      pure (some b, s)
  onBackdoor _ := pure true

/-- Biased-coin `2`-party ideal functionality drawing `inCoin` on inputs and `backCoin` on
backdoors. -/
private def coinIdealFunc (inCoin backCoin : ProbComp Bool) :
    IdealFunctionality 2 Unit Bool Unit Bool where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := fun s => do
    let b ← inCoin
    pure (some b, s)
  onBackdoor _ := fun s => do
    let b ← backCoin
    pure (b, s)

/-- Protocol whose corrupted port `0` returns `cBit`, while honest party `1` and net port draw
from `honestCoin`. -/
private def corruptSplitProto (cBit : Bool) (honestCoin : ProbComp Bool) :
    ℕ → Machine OracleSpec.empty (protocolSpec 2 Unit Bool Unit Bool) := fun _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (0, _) => fun s => pure (some cBit, s)
      | .inl (1, _) => fun s => do
        let b ← ProbOracleComp.sample honestCoin
        pure (some b, s)
      | .inr _ => fun s => do
        let b ← ProbOracleComp.sample honestCoin
        pure (b, s) }

/-- Protocol whose honest party `1` returns `hBit`, while corrupted port `0` and net port draw
from `netCoin`. -/
private def honestSplitProto (hBit : Bool) (netCoin : ProbComp Bool) :
    ℕ → Machine OracleSpec.empty (protocolSpec 2 Unit Bool Unit Bool) := fun _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (1, _) => fun s => pure (some hBit, s)
      | .inl (0, _) => fun s => do
        let b ← ProbOracleComp.sample netCoin
        pure (some b, s)
      | .inr _ => fun s => do
        let b ← ProbOracleComp.sample netCoin
        pure (b, s) }

/-- Subroutine making `1` coin draw per query, parameterized by coin distribution. -/
private def coinSubProto (coin : ProbComp Bool) :
    ℕ → Machine OracleSpec.empty (protocolSpec 2 Unit Bool Unit Bool) := fun _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => do
        let b ← ProbOracleComp.sample coin
        pure (some b, s)
      | .inr _ => fun s => do
        let b ← ProbOracleComp.sample coin
        pure (b, s) }

/-- Deterministic `Unit`-state subroutine agreeing with `constSubBool` along `fun _ => true`. -/
private def constSubUnit :
    ℕ → Machine OracleSpec.empty (protocolSpec 2 Unit Bool Unit Bool) := fun _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (some true, s)
      | .inr _ => fun s => pure (false, s) }

/-- Same deterministic behavior as `constSubUnit` with `Bool` state. -/
private def constSubBool :
    ℕ → Machine OracleSpec.empty (protocolSpec 2 Unit Bool Unit Bool) := fun _ =>
  { State := Bool
    init := pure true
    handle
      | .inl _ => fun s => pure (some true, s)
      | .inr _ => fun s => pure (false, s) }

/-- Hybrid wrapper `M` issuing `2` subroutine party calls on each outer party/network call. -/
private def twoCallRelayHybrid :
    ℕ → Machine (partySpec 2 Unit Bool) (protocolSpec 2 Unit Bool Unit Bool) := fun _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (i, _) => fun s => do
        let r₁ ← ProbOracleComp.query (spec := partySpec 2 Unit Bool) (i, ())
        let _ ← ProbOracleComp.query (spec := partySpec 2 Unit Bool) (i, ())
        pure (r₁, s)
      | .inr _ => fun s => do
        let r₁ ← ProbOracleComp.query (spec := partySpec 2 Unit Bool) (0, ())
        let _ ← ProbOracleComp.query (spec := partySpec 2 Unit Bool) (0, ())
        pure (r₁.getD false, s) }

/-- `2`-query adversary querying routed corrupted party `0` twice. -/
private def twoCallSim : ExecAdversary 2 Unit Bool Unit Bool Unit Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle _ := fun s => do
      let q : RoutedNetQ 2 Unit Unit := .inl (0, ())
      let r₁ ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Bool)) q
      let _ ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Bool)) q
      pure (match r₁ with | .inl (some b) => b | _ => false, s) }

end Machines

section BudgetChecks

private theorem coinHalf_isQueryBounded : OracleComp.IsQueryBounded coinHalf 1 := by
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) 7).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Multi-step coin-plus-batching `liftRightProgram` / `liftNet` budget separation:
`liftNet (sample coinHalf >>= fun _ => queryNetAll [(), ()])` takes `3` total calls
(`1` coin draw + `2` network queries via `Machine.isQueryBounded_liftRightProgram`) but only `2`
external queries (`0 + 2` via `Machine.isExtQueryBounded_liftRightProgram`). -/
example :
    OracleComp.IsQueryBounded
      (liftNet (n := 2) (In := Unit) (Out := Bool)
        (ProbOracleComp.sample coinHalf >>= fun _ => queryNetAll (R := Bool) [(), ()])) 3 ∧
    ProbOracleComp.IsQueryBounded
      (liftNet (n := 2) (In := Unit) (Out := Bool)
        (ProbOracleComp.sample coinHalf >>= fun _ => queryNetAll (R := Bool) [(), ()])) 2 := by
  refine ⟨Machine.isQueryBounded_liftRightProgram (partySpec 2 Unit Bool) ?_,
    Machine.isExtQueryBounded_liftRightProgram (partySpec 2 Unit Bool) ?_⟩
  · simpa using ((Machine.isQueryBounded_sample (I := netSpec Unit Bool)
      coinHalf_isQueryBounded).bind fun _ => isQueryBounded_queryNetAll (R := Bool) [(), ()])
  · simpa using (ProbOracleComp.IsQueryBounded.sample (spec := netSpec Unit Bool) coinHalf).bind
      fun _ => (isQueryBounded_queryNetAll (R := Bool) [(), ()]).of_le fun q => by
        cases q <;> simp

private theorem isQueryBounded_twoCallRelayHybrid (κ : ℕ) :
    (twoCallRelayHybrid κ).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _
  · dsimp only [twoCallRelayHybrid, ProbOracleComp.query, StateT.run]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  · dsimp only [twoCallRelayHybrid, ProbOracleComp.query, StateT.run]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_twoCallSim (κ : ℕ) (C : Finset (Fin 2)) :
    (twoCallSim κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun _ _ => ?_⟩
  dsimp only [twoCallSim, ProbOracleComp.query, StateT.run]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr _)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Concrete machine budgets for `IdealFunctionality.routedStep` (ignoring honest party `1 ∉ {0}`
that draws `coinHalf`), `toProtocol`, routed hybrid composition, and `execMachine`:
`(2 + 1) * (1 + 1) + 1 = 7`. -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    ((((party1CoinFunc coinHalf).routedStep ({0} : Finset (Fin 2)) (.inl (1, ()))).run
        ()).IsQueryBounded 0) ∧
    (∀ q, (((coinIdealFunc coinHalf coinHalf).routedStep C q).run ()).IsQueryBounded 1) ∧
    ((coinIdealFunc coinHalf coinHalf).toProtocol κ C).IsBounded 1 ∧
    (corruptRouter C ((hybridWrap (twoCallRelayHybrid κ)).comp (coinSubProto coinHalf κ))).IsBounded
      7 ∧
    (execMachine (coinIdealFunc coinHalf coinHalf).toProtocol twoCallSim κ C).IsBounded 7 := by
  have hSub : (coinSubProto coinHalf κ).IsBounded 1 := by
    refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ => ?_⟩
    rcases q with ⟨_, _⟩ | _
    · dsimp only [coinSubProto, StateT.run]
      exact (Machine.isQueryBounded_sample coinHalf_isQueryBounded).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
    · dsimp only [coinSubProto, StateT.run]
      exact (Machine.isQueryBounded_sample coinHalf_isQueryBounded).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hM := isQueryBounded_twoCallRelayHybrid κ
  have hToProto : ((coinIdealFunc coinHalf coinHalf).toProtocol κ C).IsBounded 1 :=
    isBounded_toProtocol (coinIdealFunc coinHalf coinHalf) κ C (OracleComp.IsCostBounded.pure _ _)
      (fun _ _ s => by
        dsimp only [coinIdealFunc, StateT.run]
        exact coinHalf_isQueryBounded.bind fun _ => OracleComp.IsCostBounded.pure _ 0)
      (fun _ s => by
        dsimp only [coinIdealFunc, StateT.run]
        exact coinHalf_isQueryBounded.bind fun _ => OracleComp.IsCostBounded.pure _ 0)
  have hS := isQueryBounded_twoCallSim κ C
  refine ⟨?_, fun q => ?_, hToProto, ?_, ?_⟩
  · exact isQueryBounded_routedStep (party1CoinFunc coinHalf) {0}
      (fun {i} hi _ _ => by
        have h0 : i = 0 := by fin_cases i <;> simp_all
        subst h0
        simp only [party1CoinFunc, StateT.run, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0) (.inl (1, ())) ()
  · exact isQueryBounded_routedStep (coinIdealFunc coinHalf coinHalf) C
      (fun _ _ s => by
        dsimp only [coinIdealFunc, StateT.run]
        exact coinHalf_isQueryBounded.bind fun _ => OracleComp.IsCostBounded.pure _ 0)
      (fun _ s => by
        dsimp only [coinIdealFunc, StateT.run]
        exact coinHalf_isQueryBounded.bind fun _ => OracleComp.IsCostBounded.pure _ 0)
      q ()
  · exact isBounded_routeCorrupt C ((isBounded_hybridWrap hM).comp hSub)
  · exact (Machine.isBounded_liftRight (partySpec 2 Unit Bool) hS).comp
      (isBounded_routeCorrupt C hToProto)

end BudgetChecks

section ClosenessChecks

/-- Direct step-level closeness for `corruptRouter {0}` ignoring corrupted party `0` and
honest party `1` respectively. -/
example :
    CloseTo
      ((Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
        (corruptSplitProto false coinHalf 0)).handle (.inl (1, ()))).run ())).map
        (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
        (corruptSplitProto true coinFiveEighths 0)).handle (.inl (1, ()))).run ()))
      (1 / 8 : ℝ≥0∞) ∧
    CloseTo
      ((Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
        (honestSplitProto false coinHalf 0)).handle (.inr (.inl (0, ())))).run ())).map
        (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
        (honestSplitProto true coinFiveEighths 0)).handle (.inr (.inl (0, ())))).run ()))
      (1 / 8 : ℝ≥0∞) := by
  refine ⟨closeTo_closeEval_corruptRouter_party ({0} : Finset (Fin 2))
      (corruptSplitProto false coinHalf 0) (corruptSplitProto true coinFiveEighths 0) _root_.id
      (fun {i} hi _ s => ?_) (fun _ s => ?_) (.inl (1, ())) trivial (),
    closeTo_closeEval_corruptRouter_net ({0} : Finset (Fin 2))
      (honestSplitProto false coinHalf 0) (honestSplitProto true coinFiveEighths 0) _root_.id
      (fun {i} hi _ s => ?_) (fun _ s => ?_) (.inl (0, ())) ()⟩
  · have h1 : i = 1 := by fin_cases i <;> simp_all
    subst h1; cases s; exact closeTo_sample_pure_map some
  · cases s; exact closeTo_sample_pure_map _root_.id
  · have h0 : i = 0 := by fin_cases i <;> simp_all
    subst h0; cases s; exact closeTo_sample_pure_map some
  · cases s; exact closeTo_sample_pure_map _root_.id

private def avoidCorrupt0 :
    (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit Unit → Prop
  | .inl _ => True
  | .inr (.inl (i, _)) => i ∉ ({0} : Finset (Fin 2))
  | .inr (.inr _) => True

private theorem ennreal_coe_one_eighth : ((1 / 8 : ℝ≥0) : ℝ≥0∞) = 1 / 8 := by
  rw [one_div, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private theorem ennreal_max_two_one_mul_one_eighth :
    ((max 2 1 : ℕ) : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = 1 / 4 := by
  have h14rhs : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [one_div, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  rw [← ennreal_coe_one_eighth, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, h14rhs]
  exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num)

/-- Port-asymmetric exact (`0`-error) `corruptRouter` game transfers on non-self protocol pairs
differing on ignored ports. -/
example :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp
        (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Bool)) Bool) κ =>
        ((corruptRouter ({0} : Finset (Fin 2))
          (corruptSplitProto false (pure true) κ)).run (D κ)).eval)
      (fun D κ => ((corruptRouter ({0} : Finset (Fin 2))
        (corruptSplitProto true (pure true) κ)).run (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.QueriesSatisfy avoidCorrupt0 (D κ)) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Bool))
        Bool) κ => ((corruptRouter ({0} : Finset (Fin 2))
          (honestSplitProto false (pure true) κ)).run (liftNet (D κ))).eval)
      (fun D κ => ((corruptRouter ({0} : Finset (Fin 2))
        (honestSplitProto true (pure true) κ)).run (liftNet (D κ))).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hNetEq : ∀ κ q s,
      (Machine.closeEval (((honestSplitProto false (pure true) κ).handle (.inr q)).run s)).map
        (Prod.map _root_.id _root_.id) =
      Machine.closeEval (((honestSplitProto true (pure true) κ).handle (.inr q)).run s) := by
    intro _ _ s
    cases s
    simp [honestSplitProto, StateT.run, Machine.closeEval_pure, PMF.pure_map]
  refine ⟨corruptRouter_party_exact_indistinguishableWithin ({0} : Finset (Fin 2))
      (corruptSplitProto false (pure true)) (corruptSplitProto true (pure true))
      (fun _ => _root_.id) (fun _ => PMF.pure_map _ _) (fun _ {i} hi _ s => ?_) (fun _ q s => ?_)
      (fun _ _ _ h => h.mono fun q => by
        rcases q with ⟨_, _⟩ | ⟨⟨_, _⟩ | _⟩ <;> simp [avoidCorrupt0]),
    corruptRouter_net_exact_indistinguishableWithin ({0} : Finset (Fin 2))
      (honestSplitProto false (pure true)) (honestSplitProto true (pure true))
      (fun _ => _root_.id) (fun _ => PMF.pure_map _ _) (fun _ {i} hi _ s => ?_) hNetEq _⟩
  · have h1 : i = 1 := by
      fin_cases i <;> simp_all
    subst h1
    cases s
    simp [corruptSplitProto, StateT.run, Machine.closeEval_pure, PMF.pure_map]
  · cases s
    simp [corruptSplitProto, StateT.run, Machine.closeEval_pure, PMF.pure_map]
  · have h0 : i = 0 := by
      fin_cases i <;> simp_all
    subst h0
    cases s
    simp [honestSplitProto, StateT.run, Machine.closeEval_pure, PMF.pure_map]

/-- Port-asymmetric statistical (`1 / 4 < 1`) `corruptRouter` game transfers on non-self protocol
pairs differing on ignored ports. -/
example :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp
        (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Bool)) Bool) κ =>
        ((corruptRouter ({0} : Finset (Fin 2))
          (corruptSplitProto false coinHalf κ)).run (D κ)).eval)
      (fun D κ => ((corruptRouter ({0} : Finset (Fin 2))
        (corruptSplitProto true coinFiveEighths κ)).run (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 2 ∧
        ProbOracleComp.QueriesSatisfy avoidCorrupt0 (D κ)) (fun _ _ => 1 / 4) ∧
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Bool))
        Bool) κ => ((corruptRouter ({0} : Finset (Fin 2))
          (honestSplitProto false coinHalf κ)).run (liftNet (D κ))).eval)
      (fun D κ => ((corruptRouter ({0} : Finset (Fin 2))
        (honestSplitProto true coinFiveEighths κ)).run (liftNet (D κ))).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 2) (fun _ _ => 1 / 4) := by
  have h14 : (fun (_ : ℕ) (_ : Unit) => (1 / 4 : ℝ≥0)) =
      fun (_ : ℕ) (_ : Unit) => (0 : ℝ≥0) + (2 : ℕ) * (1 / 8 : ℝ≥0) := by
    funext _ _
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h14]
    refine corruptRouter_party_indistinguishableWithin ({0} : Finset (Fin 2))
      (corruptSplitProto false coinHalf) (corruptSplitProto true coinFiveEighths)
      (fun _ => _root_.id) (δ := fun _ => 0) (ε := fun _ => 1 / 8)
      (Within := fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 2 ∧
        ProbOracleComp.QueriesSatisfy avoidCorrupt0 (D κ))
      (fun _ => by erw [PMF.pure_map]; exact CloseTo.refl _)
      (fun _ {i} hi _ s => ?_) (fun _ _ s => ?_) (fun _ _ => 2)
      (fun _ _ _ h => ⟨h.1, h.2.mono fun q => by
        rcases q with ⟨_, _⟩ | ⟨⟨_, _⟩ | _⟩ <;> simp [avoidCorrupt0]⟩)
    · have h1 : i = 1 := by
        fin_cases i <;> simp_all
      subst h1
      cases s
      dsimp only [corruptSplitProto, StateT.run]
      simpa only [ennreal_coe_one_eighth] using closeTo_sample_pure_map some
    · cases s
      dsimp only [corruptSplitProto, StateT.run, id_eq]
      simpa only [ennreal_coe_one_eighth, id_eq] using closeTo_sample_pure_map _root_.id
  · rw [h14]
    refine corruptRouter_net_indistinguishableWithin ({0} : Finset (Fin 2))
      (honestSplitProto false coinHalf) (honestSplitProto true coinFiveEighths) (fun _ => _root_.id)
      (δ := fun _ => 0) (ε := fun _ => 1 / 8)
      (Within := fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 2)
      (fun _ => by erw [PMF.pure_map]; exact CloseTo.refl _)
      (fun _ {i} hi _ s => ?_) (fun _ _ s => ?_) (fun _ _ => 2) (fun _ _ _ h => h)
    · have h0 : i = 0 := by
        fin_cases i <;> simp_all
      subst h0
      cases s
      dsimp only [honestSplitProto, StateT.run]
      simpa only [ennreal_coe_one_eighth] using closeTo_sample_pure_map some
    · cases s
      dsimp only [honestSplitProto, StateT.run, id_eq]
      simpa only [ennreal_coe_one_eighth, id_eq] using closeTo_sample_pure_map _root_.id

/-- `corruptHybrid` closeness and transfers (`max 2 1 * (1 / 8) = 1 / 4`, `0`-error on distinct
isomorphic state types `Unit` vs `Bool`, and `2 * 2 * (1 / 8) = 1 / 2 < 1` game transfer). -/
example :
    CloseTo
      ((Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
        ((hybridWrap (twoCallRelayHybrid 0)).comp (coinSubProto coinHalf 0))).handle
        (.inl (1, ()))).run ((), ()))).map (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
      (Machine.closeEval (((corruptRouter ({0} : Finset (Fin 2))
        ((hybridWrap (twoCallRelayHybrid 0)).comp (coinSubProto coinFiveEighths 0))).handle
        (.inl (1, ()))).run ((), ())))
      (1 / 4 : ℝ≥0∞) ∧
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp
        (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit (Unit ⊕ Unit)) (RoutedNetR Bool (Bool ⊕ Bool)))
        Bool) κ =>
        ((corruptRouter ({0} : Finset (Fin 2))
          ((hybridWrap (twoCallRelayHybrid κ)).comp (constSubUnit κ))).run (D κ)).eval)
      (fun D κ => ((corruptRouter ({0} : Finset (Fin 2))
        ((hybridWrap (twoCallRelayHybrid κ)).comp (constSubBool κ))).run (D κ)).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp
        (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit (Unit ⊕ Unit)) (RoutedNetR Bool (Bool ⊕ Bool)))
        Bool) κ =>
        ((corruptRouter ({0} : Finset (Fin 2))
          ((hybridWrap (twoCallRelayHybrid κ)).comp (coinSubProto coinHalf κ))).run (D κ)).eval)
      (fun D κ => ((corruptRouter ({0} : Finset (Fin 2))
        ((hybridWrap (twoCallRelayHybrid κ)).comp (coinSubProto coinFiveEighths κ))).run
        (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 2) (fun _ _ => 1 / 2) := by
  have hM : ∀ κ q sA,
      ProbOracleComp.IsQueryBounded (((twoCallRelayHybrid κ).handle q).run sA) 2 := by
    intro κ q sA
    exact ((isQueryBounded_twoCallRelayHybrid κ).2 q sA).of_le fun q' => by cases q' <;> simp
  have hSub : ∀ κ q (sP : Unit), CloseTo
      ((Machine.closeEval (((coinSubProto coinHalf κ).handle q).run sP)).map
        (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((coinSubProto coinFiveEighths κ).handle q).run sP)) (1 / 8 : ℝ≥0∞) := by
    intro _ q s; cases s; rcases q with ⟨_, _⟩ | _
    · exact closeTo_sample_pure_map some
    · exact closeTo_sample_pure_map _root_.id
  have h12 : (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ≥0)) =
      fun (_ : ℕ) (_ : Unit) =>
        (0 : ℝ≥0) + (2 : ℕ) * (max (2 : ℕ) 1 * (1 / 8 : ℝ≥0)) := by
    funext _ _; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hstep := closeTo_closeEval_corruptHybrid_sub
      ({0} : Finset (Fin 2)) (twoCallRelayHybrid 0) (coinSubProto coinHalf 0)
      (coinSubProto coinFiveEighths 0) _root_.id (hM 0) (hSub 0) (.inl (1, ())) ((), ())
    exact hstep.mono (le_of_eq ennreal_max_two_one_mul_one_eighth)
  · refine corruptHybrid_sub_exact_indistinguishableWithin ({0} : Finset (Fin 2))
      twoCallRelayHybrid constSubUnit constSubBool (fun _ _ => true)
      (fun _ => by simp [constSubUnit, constSubBool]) (fun _ q s => ?_) _
    rcases q with ⟨_, _⟩ | _ <;>
      simp [constSubUnit, constSubBool, StateT.run, Machine.closeEval_pure, PMF.pure_map,
        Prod.map, id_eq]
  · rw [h12]
    refine corruptHybrid_sub_indistinguishableWithin ({0} : Finset (Fin 2))
      twoCallRelayHybrid (coinSubProto coinHalf) (coinSubProto coinFiveEighths)
      (fun _ => _root_.id) (tM := fun _ => 2) (δ := fun _ => 0) (ε := fun _ => 1 / 8)
      (Within := fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 2)
      hM (fun _ => by erw [PMF.pure_map]; exact CloseTo.refl _)
      (fun κ q s => by
        have h := hSub κ q s
        dsimp only [coinSubProto, id] at h ⊢
        rw [ennreal_coe_one_eighth]
        exact h)
      (fun _ _ => 2) (fun _ _ _ h => h)

private theorem coinIdealFunc_onInput_closeTo (i : Fin 2) (x s : Unit) :
    CloseTo
      ((((coinIdealFunc coinHalf (pure true)).onInput i x).run s).eval.map
        (Prod.map _root_.id _root_.id))
      (((coinIdealFunc coinFiveEighths (pure true)).onInput i x).run s).eval (1 / 8 : ℝ≥0∞) := by
  cases s
  simp only [coinIdealFunc, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
  change CloseTo (coinHalf.eval.bind (PMF.pure ∘ fun b => (some b, ())))
    (coinFiveEighths.eval.bind (PMF.pure ∘ fun b => (some b, ()))) (1 / 8)
  rw [PMF.bind_pure_comp, PMF.bind_pure_comp]
  exact closeTo_coinHalf_fiveEighths.map fun b => (some b, ())

private theorem coinIdealFunc_onBackdoor_zero (b : Unit) (s : Unit) :
    CloseTo
      ((((coinIdealFunc coinHalf (pure true)).onBackdoor b).run s).eval.map
        (Prod.map _root_.id _root_.id))
      (((coinIdealFunc coinFiveEighths (pure true)).onBackdoor b).run s).eval (0 : ℝ≥0∞) := by
  cases s
  simp only [coinIdealFunc, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq]
  exact CloseTo.refl _

/-- `idealNetOracle`, `execMachine`, and `{Resource : Type*}`-general `ucGame` closeness checks
with asymmetric error parameters `εIn = 1 / 8` and `εBack = 0` (`max (1 / 8) 0 = 1 / 8`). -/
example :
    CloseTo
      ((idealNetOracle (coinIdealFunc coinHalf (pure true)) ({0} : Finset (Fin 2)) (.inr ()) ()).map
        (Prod.map _root_.id _root_.id))
      (idealNetOracle (coinIdealFunc coinFiveEighths (pure true)) ({0} : Finset (Fin 2))
        (.inr ()) ())
      (1 / 8 : ℝ≥0∞) ∧
    CloseTo
      ((Machine.closeEval (((execMachine (coinIdealFunc coinHalf (pure true)).toProtocol
        twoCallSim 0 ({0} : Finset (Fin 2))).handle (.inr ())).run ((), ()))).map
        (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
      (Machine.closeEval (((execMachine (coinIdealFunc coinFiveEighths (pure true)).toProtocol
        twoCallSim 0 ({0} : Finset (Fin 2))).handle (.inr ())).run ((), ())))
      (1 / 4 : ℝ≥0∞) ∧
    Game.IndistinguishableWithin
      (ucGame (coinIdealFunc coinHalf (pure true)).toProtocol twoCallSim)
      (ucGame (coinIdealFunc coinFiveEighths (pure true)).toProtocol twoCallSim)
      (fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test)
      (fun _ r => (r.down : ℝ≥0) * (1 / 4 : ℝ≥0)) := by
  have hS : ∀ κ C q sS, ProbOracleComp.IsQueryBounded (((twoCallSim κ C).handle q).run sS) 2 := by
    intro κ C q sS
    exact ((isQueryBounded_twoCallSim κ C).2 q sS).of_le fun q' => by cases q' <;> simp
  have h14' : (fun (_ : ℕ) (r : ULift ℕ) => (r.down : ℝ≥0) * (1 / 4 : ℝ≥0)) =
      fun (_ : ℕ) (r : ULift ℕ) =>
        (0 : ℝ≥0) + (r.down : ℝ≥0) * (max (2 : ℕ) 1 * max (1 / 8 : ℝ≥0) 0) := by
    funext _ _
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := closeTo_idealNetOracle (coinIdealFunc coinHalf (pure true))
      (coinIdealFunc coinFiveEighths (pure true)) ({0} : Finset (Fin 2)) _root_.id
      (fun {i} _ x s => coinIdealFunc_onInput_closeTo i x s)
      coinIdealFunc_onBackdoor_zero (.inr ()) ()
    dsimp only [coinIdealFunc] at h ⊢
    simpa only [max_eq_left zero_le, id_eq] using h
  · have hstep := closeTo_closeEval_execMachine_ideal
      (coinIdealFunc coinHalf (pure true)) (coinIdealFunc coinFiveEighths (pure true))
      twoCallSim 0 ({0} : Finset (Fin 2)) _root_.id (hS 0 ({0} : Finset (Fin 2)))
      coinIdealFunc_onInput_closeTo coinIdealFunc_onBackdoor_zero (.inr ()) ((), ())
    rw [max_eq_left zero_le] at hstep
    exact hstep.mono (le_of_eq ennreal_max_two_one_mul_one_eighth)
  · rw [h14']
    refine execMachine_ideal_indistinguishableWithin (coinIdealFunc coinHalf (pure true))
      (coinIdealFunc coinFiveEighths (pure true)) twoCallSim _root_.id (tS := fun _ => 2)
      (δ := fun _ => 0) (εIn := fun _ => 1 / 8) (εBack := fun _ => 0)
      (Within := fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test)
      hS (fun _ _ => by erw [PMF.pure_map]; exact CloseTo.refl _)
      (fun _ i x s => by
        have h := coinIdealFunc_onInput_closeTo i x s
        dsimp only [coinIdealFunc, id] at h ⊢
        rw [ennreal_coe_one_eighth]
        exact h)
      (fun _ b s => by
        have h := coinIdealFunc_onBackdoor_zero b s
        dsimp only [coinIdealFunc, id] at h ⊢
        simpa only [ENNReal.coe_zero] using h)
      (fun _ r => r.down) (fun _ _ _ h => h.of_le fun q => by cases q <;> simp)

/-- `liftNet (queryNetAll _ >>= fun _ => queryNet _)` `3 / 8` closeness check. -/
example :
    CloseTo
      ((honestSplitProto false coinHalf 0).run
        (liftNet (queryNetAll (R := Bool) [(), ()] >>= fun _ => queryNet (NetR := Bool) ()))).eval
      ((honestSplitProto false coinFiveEighths 0).run
        (liftNet (queryNetAll (R := Bool) [(), ()] >>= fun _ => queryNet (NetR := Bool) ()))).eval
      (3 / 8 : ℝ≥0∞) := by
  have hprog : ProbOracleComp.IsQueryBounded
      (queryNetAll (R := Bool) [(), ()] >>= fun _ => queryNet (NetR := Bool) ()) 3 := by
    have hq2 : ProbOracleComp.IsQueryBounded (queryNetAll (R := Bool) [(), ()]) 2 :=
      (isQueryBounded_queryNetAll (R := Bool) [(), ()]).of_le fun q => by cases q <;> simp
    exact hq2.bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inr ()) :
        ProbOracleComp.IsQueryBounded (queryNet (NetR := Bool) ()) 1)
  have hrun := closeTo_eval_run_liftNet
    (honestSplitProto false coinHalf 0) (honestSplitProto false coinFiveEighths 0) _root_.id
    (by erw [PMF.pure_map]; exact CloseTo.refl _)
    (fun _ s => by cases s; exact closeTo_sample_pure_map _root_.id) hprog
  have h38 : (0 : ℝ≥0∞) + (3 : ℕ) * (1 / 8 : ℝ≥0∞) = 3 / 8 := by
    have h3 : (0 : ℝ≥0∞) + (3 : ℕ) * (1 / 8 : ℝ≥0∞) =
        (((3 : ℝ≥0) * (1 / 8 : ℝ≥0)) : ℝ≥0∞) := by
      have hnum : ((3 : ℕ) : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) := by norm_num
      rw [zero_add, hnum, ← ennreal_coe_one_eighth, ← ENNReal.coe_mul]
    have h38rhs : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_inv (by norm_num),
        ENNReal.coe_ofNat, ENNReal.coe_ofNat]
    rw [h3, h38rhs]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num)
  exact hrun.mono (le_of_eq h38)

end ClosenessChecks

section SharpnessChecks

/-- Minimal batching-query separation (`k = 3`): `0`-error for `≤ 2` queries, while
`batchQueryDist [(), (), ()]` (`3` queries) evaluates to `PMF.pure true` and refutes
`Game.IndistinguishableWithin` at `ε = 1 / 2 < 1` via `Game.IndistinguishableWithin.not_of_lt`. -/
example (C : Finset (Fin 1)) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool) κ =>
        ((zeroNetProto κ C).run (D κ)).eval)
      (fun D κ => ((thresholdNetProto 3 κ C).run (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 2) (fun _ _ => 0) ∧
    Game.advantage ((zeroNetProto 0 C).run (batchQueryDist [(), (), ()])).eval
      ((thresholdNetProto 3 0 C).run (batchQueryDist [(), (), ()])).eval = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool) κ =>
        ((zeroNetProto κ C).run (D κ)).eval)
      (fun D κ => ((thresholdNetProto 3 κ C).run (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 3) (fun _ _ => 1 / 2) := by
  have hne : ([(), (), ()] : List Unit) ≠ [] := by decide
  have hExt : ProbOracleComp.IsQueryBounded (batchQueryDist [(), (), ()]) 3 :=
    (isQueryBounded_batchQueryDist hne).of_le fun q => by cases q <;> simp
  have hAdv : Game.advantage ((zeroNetProto 0 C).run (batchQueryDist [(), (), ()])).eval
      ((thresholdNetProto 3 0 C).run (batchQueryDist [(), (), ()])).eval = 1 :=
    advantage_batchQueryDist_eq_one hne 0 C
  refine ⟨indistinguishableWithin_zero_thresholdNet 3 2 (by decide) C, hAdv, ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt (Resource := Unit) 0 ()
    (fun _ => batchQueryDist [(), (), ()]) hExt (by rw [hAdv]; norm_num)

/-- Routing threshold sharpness (`zeroIdealFunc` vs `partyZeroBitFunc`):
- For `C = {0}` (`0 ∈ C`), `1` query on `liftNet` separates them with `= 1`, refuting `< 1`
  network-port indistinguishability via `Game.IndistinguishableWithin.not_of_lt`.
- For `C = {1}` (`0 ∉ C`), `1` honest-party query `queryParty 0 ()` separates them with `= 1`,
  refuting `< 1` party-port indistinguishability via `Game.IndistinguishableWithin.not_of_lt`. -/
example :
    (¬ Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit))
        Bool) κ => ((corruptRouter ({0} : Finset (Fin 2)) (zeroIdealFunc.toProtocol κ {0})).run
          (liftNet (D κ))).eval)
      (fun D κ => ((corruptRouter ({0} : Finset (Fin 2)) (partyZeroBitFunc.toProtocol κ {0})).run
        (liftNet (D κ))).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 1) (fun _ _ => 1 / 2)) ∧
    (¬ Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit)
        (RoutedNetR Bool Unit)) Bool) κ =>
        ((corruptRouter ({1} : Finset (Fin 2)) (zeroIdealFunc.toProtocol κ {1})).run (D κ)).eval)
      (fun D κ => ((corruptRouter ({1} : Finset (Fin 2))
        (partyZeroBitFunc.toProtocol κ {1})).run (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) 1) (fun _ _ => 1 / 2)) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let dNet : ProbOracleComp (netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) Bool := do
    let r ← queryNet (NetR := RoutedNetR Bool Unit) (Sum.inl ((0 : Fin 2), ()))
    return match r with | .inl (some b) => b | _ => false
  have hNetQ : ProbOracleComp.IsQueryBounded dNet 1 := by
    dsimp only [dNet, queryNet, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  let dParty : ProbOracleComp (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit)
      (RoutedNetR Bool Unit)) Bool :=
    queryParty (0 : Fin 2) () >>= fun r => pure (r.getD false)
  have hPartyQ : ProbOracleComp.IsQueryBounded dParty 1 := by
    dsimp only [dParty, queryParty, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.inr (Sum.inl ((0 : Fin 2), ())))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  refine ⟨?_, ?_⟩
  · have hAdv := advantage_party0_mem_eq_one h0 0
    refine Game.IndistinguishableWithin.not_of_lt (Resource := Unit) 0 () (fun _ => dNet) hNetQ ?_
    change ((1 / 2 : ℝ≥0) : ℝ) < _
    rw [show Game.advantage ((corruptRouter ({0} : Finset (Fin 2))
        (zeroIdealFunc.toProtocol 0 {0})).run (liftNet dNet)).eval
        ((corruptRouter ({0} : Finset (Fin 2))
        (partyZeroBitFunc.toProtocol 0 {0})).run (liftNet dNet)).eval = 1 from hAdv]
    norm_num
  · have hAdv := advantage_party0_notMem_eq_one h1 0
    refine Game.IndistinguishableWithin.not_of_lt (Resource := Unit) 0 () (fun _ => dParty) hPartyQ
      ?_
    change ((1 / 2 : ℝ≥0) : ℝ) < _
    rw [show Game.advantage ((corruptRouter ({1} : Finset (Fin 2))
        (zeroIdealFunc.toProtocol 0 {1})).run dParty).eval
        ((corruptRouter ({1} : Finset (Fin 2))
        (partyZeroBitFunc.toProtocol 0 {1})).run dParty).eval = 1 from hAdv]
    norm_num

end SharpnessChecks

end CslibFrontierTests.Crypto.ConcreteUcComposeStep
