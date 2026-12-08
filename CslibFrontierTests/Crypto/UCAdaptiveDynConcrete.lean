/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Concrete
import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.IID
import Mathlib.Tactic.NormNum

/-!
# Checks for `AdaptiveConcrete`, `DynamicMultiSessionConcrete`, and `SigmaZK.Concrete`

Standalone private test module providing:
1. Direct `Game.IndistinguishableWithin` adaptive UC non-vacuity separation (`probePartyZeroEnv`
   achieving `1 > 1 / 4` at `qZ = 1`), alongside round-trip bridges (`adaptiveEmulatesDummyWithin`,
   `adaptiveEmulatesDummy`, `adaptiveEmulatesWithin`, `adaptiveEmulates`), `compAdaptiveSim`, and
   `composeAdaptive` concrete composition with non-constant `κ`-dependent simulator schedules.
2. Concrete `SigmaZK` instantiation on the **non-surjective** relation
   `schnorr7Rel w x := w • (1, 0) = x` in `ZMod 7 × ZMod 7` (with checked invalid statement
   `(0, 1)` and valid witness `(3, 0)`), using fully explicit `ProbComp.uniform` parallel
   commitment and simulator samplers for `46`-fold repetition achieving
   `(7 : ℝ≥0)⁻¹ ^ 46 ≤ (2 : ℝ≥0)⁻¹ ^ 128`, plus parametric dummy and general-adversary vertical
   composition over any concrete commitment realization `π_com` of `fcomVal 1 (Fin 46 → ZMod 7)`.
3. Concrete dynamic multi-session composition (`SID = ℕ`) via
   `indistinguishableWithin_composeDyn_dummy_of_routerBound` instantiated with single-round
   `schnorr7` `sigmaZKProtocol` (genuine nonzero concrete error `((b + 1 : ℕ) : ℝ≥0) * 7⁻¹`,
   strictly below `1` for `b ≤ 5`).

(Behavioral equivocation and `n = 4, t = 1` threshold tightness separation for Dolev–Strong live in
`CslibFrontierTests/Crypto/UCDolevStrongRealize.lean`.)
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAdaptiveDynConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. Adaptive concrete UC witnesses (`AdaptiveConcrete`) -/

private def trivialIdFunc : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure none
  onBackdoor _ := pure ()

private def trivialIdProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  trivialIdFunc.toAdaptive fun _ _ _ => ()

private def idleErasingHybrid : AdaptiveHybridProtocol 1 Unit Bool Unit Unit Unit Bool Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | Sum.inl _ => pure (none, ())
      | Sum.inr _ => pure ((), ())
  }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private theorem trivialIdProto_adaptiveConcrete_roundTrip :
    (∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)),
        (∀ κ, (S_D.machine κ).IsBounded (κ + 2)) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto)
              (adaptiveDummyAdversary C₀ (Unit ⊕ RoutedNetQ 1 Unit Unit)
                (Unit ⊕ RoutedNetR Bool Unit)))
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S_D)
            AdaptiveEnvWithin (fun _ _ => 0)) ∧
      AdaptiveEmulatesDummy .adaptive trivialIdProto trivialIdProto ∧
      AdaptiveEmulates .adaptive trivialIdProto trivialIdProto := by
  have hDW : AdaptiveEmulatesDummyWithin .adaptive trivialIdProto trivialIdProto 1
      (fun _ _ => 0) :=
    fun C₀ => ⟨adaptiveDummyAdversary C₀ Unit Unit,
      fun κ => by simpa using adaptiveDummyAdversary_polyBounded C₀ Unit Unit κ,
      fun _ _ _ _ _ => by simp [adaptiveAdvantage]⟩
  have hHybridB : ∀ κ, (idleErasingHybrid.machine κ).IsBounded 0 := fun _ =>
    ⟨.pure _ _, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  have hDummy : ∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)),
        (∀ κ, (S_D.machine κ).IsBounded (κ + 2)) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto)
              (adaptiveDummyAdversary C₀ _ _))
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S_D)
            AdaptiveEnvWithin (fun _ _ => 0) := fun C₀ => by
    obtain ⟨S_D, hSD, hIndD⟩ := adaptiveEmulatesDummyWithin_to_game hDW C₀
    have hSD' : ∀ κ, (S_D.machine κ).IsBounded (κ + 1) := fun κ =>
      (hSD κ).mono (by simp only [Polynomial.eval_one]; omega)
    obtain ⟨hHD, hComp⟩ := composeAdaptive_dummy_indistinguishableWithin (.of_erasing rfl)
      (.of_erasing rfl) (.of_erasing rfl) hHybridB hSD' hIndD
    exact ⟨adaptiveHybridSim .adaptive C₀ S_D, hHD, hComp⟩
  have hDummy0 : ∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
          (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit),
        (∀ κ, (S_D.machine κ).IsBounded 1) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive trivialIdProto (adaptiveDummyAdversary C₀ Unit Unit))
            (adaptiveWorld .adaptive trivialIdProto S_D) AdaptiveEnvWithin (fun _ _ => 0) :=
    fun C₀ =>
      let ⟨S_D, hSD, hInd⟩ := adaptiveEmulatesDummyWithin_to_game hDW C₀
      ⟨S_D, fun κ => by simpa only [Polynomial.eval_one] using hSD κ, hInd⟩
  have _ : AdaptiveEmulatesDummyWithin .adaptive trivialIdProto trivialIdProto 1 (fun _ _ => 0) :=
    adaptiveEmulatesDummyWithin_of_game fun C₀ =>
      let ⟨S_D, hSD, hInd⟩ := hDummy0 C₀
      ⟨S_D, fun κ => by simpa only [Polynomial.eval_one] using hSD κ, hInd⟩
  have hDummyAsym : AdaptiveEmulatesDummy .adaptive trivialIdProto trivialIdProto :=
    adaptiveEmulatesDummy_of_game (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩)
      (fun _ => negligible_zero) hDummy0
  have _ : AdaptiveEmulatesWithin .adaptive trivialIdProto trivialIdProto Polynomial.X
      (fun _ _ _ => 0) :=
    adaptiveEmulatesWithin_of_game (g := Polynomial.X) fun _ _ A qA hA => by
      obtain ⟨S, hS, hInd⟩ := adaptiveEmulatesWithin_to_game
        (AdaptiveEmulatesWithin.refl .adaptive trivialIdProto) A qA hA
      exact ⟨S, fun κ => by simpa only [Polynomial.eval_X] using hS κ, hInd⟩
  have _ : ∀ (AdvQ AdvR : Type)
      (A : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
        (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit) AdvQ AdvR)
      (qA : ℕ → ℕ), (∀ κ, (A.machine κ).IsBounded (qA κ)) →
      ∃ S, (∀ κ, (S.machine κ).IsBounded (ucCompSimBound 2 (qA κ))) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) A)
          (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S)
          AdaptiveEnvWithin (fun _ _ => 0) := by
    intro AdvQ AdvR A qA hA
    obtain ⟨S_D, hSD, hIndD⟩ := hDummy0 A.initial
    exact ⟨_, composeAdaptive_indistinguishableWithin A (.of_erasing rfl) (.of_erasing rfl)
      (.of_erasing rfl) hHybridB hSD hA hIndD⟩
  have hAsym : AdaptiveEmulates .adaptive trivialIdProto trivialIdProto :=
    adaptiveEmulates_of_game (simOverhead := fun _ q => q)
      (fun _ _ A qA hA => ⟨A, hA, Game.IndistinguishableWithin.refl _ _⟩)
      (fun pA => ⟨pA, fun _ => le_rfl⟩) (fun _ _ => negligible_zero)
  exact ⟨hDummy, hDummyAsym, hAsym⟩

private def trueOutputProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | Sum.inl _ => pure (some true, ())
      | Sum.inr _ => pure ((), ())
  }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private def probePartyZeroEnv : AdaptiveEnvironment 1 Unit Bool
    (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit) := fun _ _ => do
  let out : Option Bool ← ProbOracleComp.query
    (spec := adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (Sum.inl (AdaptivePartyQ.party 0 ()))
  pure (match out with | some true => true | _ => false)

private theorem probePartyZeroEnv_bounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (probePartyZeroEnv κ z) 1 := by
  change OracleComp.IsQueryBounded
    (OracleComp.query (spec := probOracleSpec
      (adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)))
      (Sum.inr (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))) >>= fun out =>
        pure (match out with | some true => true | _ => false)) 1
  exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem eval_trueOutputProto_dummy :
    (adaptiveExec .adaptive trueOutputProto (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      probePartyZeroEnv 0 []).eval true = 1 := by
  rw [adaptiveExec_dummyAdversary]
  simp only [probePartyZeroEnv]
  have hstep :
      ((adaptiveRouter .adaptive trueOutputProto 0 ∅).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run
        { inner := (), corrupted := ∅, trace := fun _ => [()] } =
      pure (some true,
        { inner := (), corrupted := ∅, trace := fun _ => [(), ()] }) := by
    simp [adaptiveRouter, trueOutputProto, AdaptiveProtocol.recordSnapshot, StateT.run]
    rfl
  rw [Machine.run]
  change (Machine.closeProgram (ProbOracleComp.sample _ >>= fun s =>
    Prod.fst <$> (adaptiveRouter .adaptive trueOutputProto 0 ∅).runFrom
      (ProbOracleComp.query
        (spec := adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit)
          (AdaptiveNetR Bool Unit Unit))
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ())) >>= fun out =>
        pure (match out with | some true => true | _ => false)) s)).eval true = 1
  have hinit : (adaptiveRouter .adaptive trueOutputProto 0 ∅).init =
      pure { inner := (), corrupted := ∅, trace := fun _ => [()] } := by
    simp [adaptiveRouter, trueOutputProto, AdaptiveProtocol.applyInitialCorruptions]
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    hstep, pure_bind, Machine.runFrom_pure, map_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_apply]
  simp

private theorem eval_trivialIdProto_any
    (S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)) :
    (adaptiveExec .adaptive trivialIdProto S_D probePartyZeroEnv 0 []).eval true = 0 := by
  have hnone : ∀ s, ∃ s',
      ((adaptiveRouter .adaptive trivialIdProto 0 (S_D.initial 0)).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run s =
      pure (none, s') := fun s => by
    simp only [adaptiveRouter, trivialIdProto, IdealFunctionality.toAdaptive, trivialIdFunc,
      StateT.run]
    split_ifs
    · exact ⟨s, rfl⟩
    · exact ⟨_, rfl⟩
  have hstep : ∀ s, ∃ s',
      ((adaptiveExecMachine .adaptive trivialIdProto S_D 0).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run s =
      pure (none, s') := fun s => by
    obtain ⟨s', hs'⟩ := hnone s.2
    refine ⟨(s.1, s'), ?_⟩
    simp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      StateT.run, StateT.lift]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hs', pure_bind, Machine.runFrom_pure,
      map_pure]
    rfl
  have hzero : ∀ s,
      (Machine.closeProgram (Prod.fst <$>
        (adaptiveExecMachine .adaptive trivialIdProto S_D 0).runFrom
          (probePartyZeroEnv 0 []) s)).eval true = 0 := fun s => by
    obtain ⟨s', hs'⟩ := hstep s
    simp only [probePartyZeroEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hs', pure_bind, Machine.runFrom_pure,
      map_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_apply]
    simp
  rw [adaptiveExec, Machine.run, Machine.link, Machine.closeProgram_bind, ProbComp.eval_bind,
    PMF.bind_apply, tsum_eq_zero_iff]
  intro s
  rw [hzero s, mul_zero]

private theorem not_adaptiveWorld_indistinguishableWithin_leak
    (S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)) :
    ¬ Game.IndistinguishableWithin
      (adaptiveWorld .adaptive trueOutputProto (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
      (adaptiveWorld .adaptive trivialIdProto S_D)
      AdaptiveEnvWithin (fun _ _ => 1 / 4) := by
  intro hadv
  have hle := hadv 0 1 ⟨probePartyZeroEnv, []⟩ (probePartyZeroEnv_bounded 0 [])
  have hadv1 : Game.advantage
      (adaptiveWorld .adaptive trueOutputProto
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨probePartyZeroEnv, []⟩ 0)
      (adaptiveWorld .adaptive trivialIdProto S_D ⟨probePartyZeroEnv, []⟩ 0) = 1 := by
    rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    simp only [adaptiveWorld]
    rw [eval_trueOutputProto_dummy, eval_trivialIdProto_any S_D]
    norm_num
  rw [hadv1, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-! ### 2. Non-surjective `ZMod 7 × ZMod 7` Schnorr `SigmaZK` (`2 ^ (-128)`) -/

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev schnorr7Gen : ZMod 7 × ZMod 7 := (1, 0)

private def schnorr7Rel (w : ZMod 7) (x : ZMod 7 × ZMod 7) : Prop :=
  w • schnorr7Gen = x

private instance : DecidableRel schnorr7Rel := fun w x =>
  inferInstanceAs (Decidable (w • schnorr7Gen = x))

private theorem schnorr7Rel_mem_and_not_mem :
    (∃ w : ZMod 7, schnorr7Rel w (3, 0)) ∧ ¬ ∃ w : ZMod 7, schnorr7Rel w (0, 1) := by
  refine ⟨⟨3, by decide⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h2 := congrArg Prod.snd hw
  simp [schnorr7Gen] at h2

private noncomputable abbrev schnorr7 :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) schnorr7Gen

private noncomputable def schnorr7ParCommit (k : ℕ) (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((Fin k → ZMod 7 × ZMod 7) × (Fin k → ZMod 7)) := do
  let r ← ProbComp.uniform (Fin k → ZMod 7)
  return (fun i => r i • schnorr7Gen, r)

private noncomputable def schnorr7ParSim (k : ℕ) (x : ZMod 7 × ZMod 7) (e : Fin k → ZMod 7) :
    ProbComp ((Fin k → ZMod 7 × ZMod 7) × (Fin k → ZMod 7)) := do
  let z ← ProbComp.uniform (Fin k → ZMod 7)
  return (fun i => z i • schnorr7Gen - e i • x, z)

private theorem schnorr7ParCommit_realized (k : ℕ) :
    (schnorr7.parallelRepetition k).CommitRealizedBy (schnorr7ParCommit k) := by
  classical
  intro w x
  simp only [schnorr7ParCommit, SigmaProtocol.parallelRepetition, schnorr7, schnorr, linear,
    LinearMap.toSpanSingleton_apply, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    Probability.PMF.iid_map, Probability.PMF.iid_uniformOfFintype, PMF.map_comp, Function.comp_def]
  rfl

private theorem schnorr7ParSim_eval (k : ℕ) (x : ZMod 7 × ZMod 7) (e : Fin k → ZMod 7) :
    (schnorr7ParSim k x e).eval =
      SigmaProtocol.parallelSimulate
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7Gen)
          id (Function.Embedding.refl (ZMod 7))) k x e := by
  classical
  simp only [schnorr7ParSim, SigmaProtocol.parallelSimulate, linearSimulate,
    LinearMap.toSpanSingleton_apply, Function.Embedding.refl_apply, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, Probability.PMF.piFin_eq_pi,
    Probability.PMF.pi_map, Probability.PMF.pi_uniformOfFintype, PMF.map_comp, Function.comp_def]
  rfl

private theorem sigmaZK_schnorr46_128bit {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7))
      (SigmaZKFullNetQ (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7)
        (Fin 46 → ZMod 7))
      (SigmaZKFullNetR (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7)
        (Fin 46 → ZMod 7))
      AdvQ AdvR) :
    Game.IndistinguishableWithin
      (ucGame (sigmaZKProtocol
        (constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46))) A)
      (ucGame (fzkMembership schnorr7Rel).toProtocol
        (compSim (sigmaZKSim
          (constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46))
          fun _ => schnorr7ParSim 46) A))
      (fun (_ _ : ℕ) _ => True)
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 128) := by
  have hrep := sigmaZK_parallelRepetition_indistinguishableWithin 46 schnorr7
    (schnorr7ParCommit 46) (schnorr7ParSim 46) (schnorr7ParCommit_realized 46)
    schnorr_specialSoundness schnorr_specialHVZK (schnorr7ParSim_eval 46) A
    (Within := fun (_ _ : ℕ) _ => True)
  refine hrep.mono fun _ _ => ?_
  rw [ZMod.card, ← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem sigmaZK_schnorr46_compose_128bit {NQ NR : Type}
    {π_com : Protocol 2 (ValComInput (Fin 46 → ZMod 7)) (ValComOutput (Fin 46 → ZMod 7)) NQ NR}
    (S_com : Adversary 2
      (RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) NQ)
      (RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) NR)
      (RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) CommitmentBackdoor)
      (RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) (Option (ValComOutput (Fin 46 → ZMod 7)))))
    {ε_com : ℕ → ℕ → ℝ≥0}
    (hcom : Game.IndistinguishableWithin
      (ucDummyGame π_com) (ucGame (fcomVal 1 (Fin 46 → ZMod 7)).toProtocol S_com)
      ucWithinCalls ε_com) :
    let cfg := constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46)
    Game.IndistinguishableWithin
      (ucDummyGame (compose (sigmaZKHybrid cfg) π_com))
      (ucGame (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg fun _ => schnorr7ParSim 46) (hybridSim S_com)))
      ucWithinCalls
      (fun κ qZ => ε_com κ (ucAbsorbBound qZ 4) + (2 : ℝ≥0)⁻¹ ^ 128) ∧
      ∀ (AdvQ AdvR : Type)
        (A : ExecAdversary 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7))
          (SigmaZKNetQ (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7) ⊕
            RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) NQ)
          (SigmaZKNetR (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7) ⊕
            RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) NR) AdvQ AdvR)
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        Game.IndistinguishableWithin
          (ucGame (compose (sigmaZKHybrid cfg) π_com) A)
          (ucGame (fzkMembership cfg.rel).toProtocol
            (compSim (compSim (sigmaZKSim cfg fun _ => schnorr7ParSim 46) (hybridSim S_com)) A))
          ucWithinCalls
          (fun κ qZ => ε_com κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) 4) +
            (2 : ℝ≥0)⁻¹ ^ 128) := by
  classical
  intro cfg
  have hsec := sigmaZKSecurity_const (R := schnorr7Rel) (schnorr7.parallelRepetition 46)
    (schnorr7ParCommit 46) (schnorr7ParSim 46) (schnorr7ParCommit_realized 46)
    (SigmaProtocol.parallelRepetition_specialSoundness schnorr_specialSoundness)
    (SigmaProtocol.parallelRepetition_specialHVZK schnorr_specialHVZK) (schnorr7ParSim_eval 46)
  have hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded 1 := fun _ _ _ => by
    simp only [cfg, constParams, schnorr7ParCommit]
    exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded 1 := fun _ =>
    ProbComp.isQueryBounded_uniform _
  have h7 : (Fintype.card (Fin 46 → ZMod 7) : ℝ≥0)⁻¹ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, inv_pow, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  refine ⟨?_, fun _ _ A _ hA => ?_⟩
  · refine (sigmaZK_compose_indistinguishableWithin_dummy cfg hsec hCom hCh S_com hcom).mono
      fun _ _ => ?_
    rw [show 1 + 1 + 2 = 4 from rfl, max_eq_right zero_le]
    exact add_le_add_right h7 _
  · refine (sigmaZK_compose_indistinguishableWithin cfg hsec hCom hCh S_com A hA hcom).mono
      fun _ _ => ?_
    rw [show 1 + 1 + 2 = 4 from rfl, max_eq_right zero_le]
    exact add_le_add_right h7 _

/-! ### 3. Concrete dynamic multi-session UC with genuine `7⁻¹` single-session error -/

private noncomputable def schnorr7Commit (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let r ← ProbComp.uniform (ZMod 7)
  return (r • schnorr7Gen, r)

private noncomputable def schnorr7Sim (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let z ← ProbComp.uniform (ZMod 7)
  return (z • schnorr7Gen - e • x, z)

private def idleSchnorrDynHybrid : DynHybridProtocol ℕ 2 Unit Unit Unit Unit
    (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7)) := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q _ => match q with
    | Sum.inl _ => pure (none, ())
    | Sum.inr _ => pure ((), ())
}

private theorem composeDyn_schnorr7_routerBound :
    let cfg := constParams schnorr7Rel schnorr7 schnorr7Commit
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn idleSchnorrDynHybrid (sigmaZKProtocol cfg)))
      (ucGame (composeDyn idleSchnorrDynHybrid (fzkMembership schnorr7Rel).toProtocol)
        (dynHybridSim (sigmaZKSim cfg fun _ => schnorr7Sim)))
      (StaticDynRouterWithin idleSchnorrDynHybrid)
      (fun _κ b => ((b + 1 : ℕ) : ℝ≥0) * (7 : ℝ≥0)⁻¹) ∧
      ∀ (AdvQ AdvR : Type)
        (A : ExecAdversary 2 Unit Unit
          (DynNetQ ℕ Unit (RoutedNetQ 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7))
            (SigmaZKFullNetQ (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7))))
          (Unit ⊕ RoutedNetR (ZKOutput (ZMod 7 × ZMod 7))
            (SigmaZKFullNetR (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7)))
          AdvQ AdvR)
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        Game.IndistinguishableWithin
          (ucGame (composeDyn idleSchnorrDynHybrid (sigmaZKProtocol cfg)) A)
          (ucGame (composeDyn idleSchnorrDynHybrid (fzkMembership schnorr7Rel).toProtocol)
            (compSim (dynHybridSim (sigmaZKSim cfg fun _ => schnorr7Sim)) A))
          ucWithinCalls
          (fun κ qZ =>
            ((ucAbsorbBound (ucAbsorbBound qZ (qA κ)) 0 + 1 : ℕ) : ℝ≥0) * (7 : ℝ≥0)⁻¹) := by
  intro cfg
  have hcom : schnorr7.CommitRealizedBy schnorr7Commit := fun w x => by
    simp only [schnorr7Commit, schnorr7, schnorr, linear, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply]
  have hsim : ∀ x e, (schnorr7Sim x e).eval =
      linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7Gen)
        id (Function.Embedding.refl (ZMod 7)) x e := fun x e => by
    simp only [schnorr7Sim, linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply,
      Function.Embedding.refl_apply, id_eq]
  have hsec := sigmaZKSecurity_const (R := schnorr7Rel) schnorr7 schnorr7Commit schnorr7Sim
    hcom schnorr_specialSoundness schnorr_specialHVZK hsim
  have hComB : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ _ _ => by
      simp only [cfg, constParams, schnorr7Commit, Polynomial.eval_one]
      exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hChB : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ => by
      simp only [cfg, Polynomial.eval_one]
      exact ProbComp.isQueryBounded_uniform _
  have hSimB : ∀ κ x e, (schnorr7Sim x e).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ _ _ => by
      simp only [schnorr7Sim, Polynomial.eval_one]
      exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hρ : ∀ κ C, (idleSchnorrDynHybrid κ C).IsBounded 0 := fun _ _ =>
    ⟨.pure _ _, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  have hπ : ∀ κ C, (sigmaZKProtocol cfg κ C).IsBounded 5 := fun κ C => by
    simpa [sigmaZKProtocol] using compose_polyBounded (sigmaZKHybrid_polyBounded cfg hComB hChB)
      (fcomVal_polyBounded 1 (ZMod 7)) κ C
  have hφ : ∀ κ C, ((fzkMembership schnorr7Rel).toProtocol κ C).IsBounded 0 := fun κ C => by
    simpa using fzkMembership_polyBounded schnorr7Rel κ C
  have hS : ∀ κ C, (sigmaZKSim cfg (fun _ => schnorr7Sim) κ C).IsBounded 4 := fun κ C => by
    simpa using sigmaZKSim_polyBounded cfg hChB hSimB κ C
  have hInd1 := (sigmaZK_indistinguishableWithin_dummy cfg hsec (Within := ucWithinCalls)).mono
    (fun _ _ => by rw [max_eq_right zero_le, ZMod.card])
  refine ⟨indistinguishableWithin_composeDyn_dummy_of_routerBound (SID := ℕ)
      (ρ := idleSchnorrDynHybrid) hπ hφ hS hInd1, fun _ _ A _ hA => ?_⟩
  exact indistinguishableWithin_composeDyn (SID := ℕ) A hρ hπ hφ hS hA hInd1

end CslibFrontierTests.Crypto.UCAdaptiveDynConcrete
