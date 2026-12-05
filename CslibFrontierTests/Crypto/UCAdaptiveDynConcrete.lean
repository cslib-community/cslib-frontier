/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import Mathlib.Tactic.NormNum

/-!
# Tests and concrete instantiations for `AdaptiveConcrete`, `DynamicMultiSessionConcrete`,
`SigmaZK.Concrete`, and `DolevStrong.Concrete`

Provides:
1. Positive and negative witnesses for `AdaptiveEmulatesDummyConcrete`, `AdaptiveEmulatesConcrete`,
   and `AdaptiveRealizesConcrete` (referenced by
   `manual/programs-crypto-and-probability/assumptions.md`), plus concrete transitivity
   (`1 / 16 + 1 / 16 = 1 / 8`) and single-session composition.
2. Concrete dynamic multi-session composition (`SID = ℕ`) at exact router query bound `b = 2`
   with concrete numerical error bound `(2 + 1) * (1 / 16) = 3 / 16`.
3. Concrete `SigmaZK` instantiation (`ZMod 7`, `46`-fold parallel Schnorr) achieving
   `(7 : ℝ≥0)⁻¹ ^ 46 ≤ (2 : ℝ≥0)⁻¹ ^ 128`, plus concrete vertical `compose (sigmaZKHybrid ...)`
   realization.
4. Concrete dishonest-majority (`n = 4, t = 3`) Dolev–Strong `0`-error concrete realization,
   honest completeness, and `C.card > t` separation at `n = 4, t = 1`.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCAdaptiveDynConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. Adaptive concrete UC witnesses (`AdaptiveConcrete`) -/

/-- Trivial 1-party ideal functionality ignoring inputs and backdoor queries. -/
def trivialIdFunc : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure none
  onBackdoor _ := pure ()

/-- Embedding of `trivialIdFunc` as an adaptive protocol with `Unit` leakage view. -/
def trivialIdProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  trivialIdFunc.toAdaptive fun _ _ _ => ()

/-- Positive witness for `AdaptiveEmulatesDummyConcrete` (by reflexivity). -/
theorem adaptiveEmulatesDummyConcrete_id_witness :
    AdaptiveEmulatesDummyConcrete .adaptive trivialIdProto trivialIdProto
      (fun _ => 1) (fun _ => 3) (fun _ => 0) :=
  AdaptiveEmulatesDummyConcrete.refl .adaptive trivialIdProto (fun _ => 3)

/-- Positive witness for `AdaptiveEmulatesConcrete` (by reflexivity). -/
theorem adaptiveEmulatesConcrete_erasing_witness :
    AdaptiveEmulatesConcrete .adaptive trivialIdProto trivialIdProto
      (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 0) :=
  AdaptiveEmulatesConcrete.refl .adaptive trivialIdProto (fun _ => 1) (fun _ => 3)

/-- Positive witness for `AdaptiveRealizesConcrete` (by reflexivity). -/
theorem adaptiveRealizesConcrete_id_witness :
    AdaptiveRealizesConcrete .adaptive trivialIdProto trivialIdFunc (fun _ _ _ => ())
      (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 0) :=
  AdaptiveEmulatesConcrete.refl .adaptive trivialIdProto (fun _ => 1) (fun _ => 3)

/-- 1-party adaptive protocol whose party `0` always outputs `some true` when activated. -/
def trueOutputProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit where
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

/-- Negative witness showing `trueOutputProto` does NOT concretely dummy-emulate `trivialIdProto`
within error `1 / 4` (actual distinguishing advantage is `1`). -/
theorem not_adaptiveEmulatesDummyConcrete_leak :
    ¬ AdaptiveEmulatesDummyConcrete .adaptive trueOutputProto trivialIdProto
      (fun _ => 1) (fun _ => 1) (fun _ => 1 / 4) := by
  intro h
  obtain ⟨S_D, -, hadv⟩ := h (fun _ => ∅)
  have hle := hadv 0 () (probePartyZeroEnv, []) (probePartyZeroEnv_bounded 0 [])
  have hadv1 : Game.advantage
      (adaptiveWorld .adaptive trueOutputProto
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (probePartyZeroEnv, []) 0)
      (adaptiveWorld .adaptive trivialIdProto S_D (probePartyZeroEnv, []) 0) = 1 := by
    rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    simp only [adaptiveWorld]
    rw [eval_trueOutputProto_dummy, eval_trivialIdProto_any S_D]
    norm_num
  rw [hadv1] at hle
  rw [← NNReal.coe_le_coe] at hle
  norm_num at hle

/-- Negative witness for `AdaptiveEmulatesConcrete` (`1 > 1 / 4`). -/
theorem not_adaptiveEmulatesConcrete_leak :
    ¬ AdaptiveEmulatesConcrete .adaptive trueOutputProto trivialIdProto
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 4) := fun h =>
  not_adaptiveEmulatesDummyConcrete_leak h.emulatesDummyConcrete

/-- Negative witness for `AdaptiveRealizesConcrete` (`1 > 1 / 4`). -/
theorem not_adaptiveRealizesConcrete_leak :
    ¬ AdaptiveRealizesConcrete .adaptive trueOutputProto trivialIdFunc (fun _ _ _ => ())
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 4) :=
  not_adaptiveEmulatesConcrete_leak

/-- Concrete adaptive transitivity instantiation combining two `1 / 16` bounds into `1 / 8`. -/
theorem adaptiveConcrete_trans_witness :
    AdaptiveEmulatesConcrete .adaptive trivialIdProto trivialIdProto
      (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => (1 : ℝ≥0) / 8) := by
  have h1 : AdaptiveEmulatesConcrete .adaptive trivialIdProto trivialIdProto
      (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => (1 : ℝ≥0) / 16) :=
    (AdaptiveEmulatesConcrete.refl .adaptive trivialIdProto _ _).mono (fun _ => le_rfl)
      fun _ => by simp
  exact (h1.trans h1).mono (fun _ => le_rfl) fun _ => by norm_num

/-! ### 2. Concrete dynamic multi-session UC (`DynamicMultiSessionConcrete`) -/

/-- Trivial 1-party static protocol making zero oracle queries per activation. -/
def unitStaticProto : Protocol 1 Unit Unit Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q _ => match q with
    | Sum.inl _ => pure (none, ())
    | Sum.inr _ => pure ((), ())
}

/-- Trivial 1-party dynamic hybrid protocol making zero oracle queries per activation. -/
def unitDynHybrid : DynHybridProtocol ℕ 1 Unit Unit Unit Unit Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q _ => match q with
    | Sum.inl _ => pure (none, ())
    | Sum.inr _ => pure ((), ())
}

private theorem isBounded_unitStaticProto (κ : ℕ) (C : Finset (Fin 1)) :
    (unitStaticProto κ C).IsBounded 0 :=
  ⟨.pure () 0, fun q _ => by
    cases q <;> exact .pure _ 0⟩

/-- Concrete dynamic multi-session instantiation over `SID = ℕ` with exact router query bound
`b = 2` and sharp error `(2 + 1) * (1 / 16) = 3 / 16`. -/
theorem composeDyn_concrete_router2 :
    Game.IndistinguishableWithin
      (staticWorld (composeDyn unitDynHybrid unitStaticProto) (dummyAdversary 1 _ _))
      (staticWorld (composeDyn unitDynHybrid unitStaticProto)
        (dynHybridSim (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit))))
      (StaticDynRouterWithin unitDynHybrid)
      (fun _κ b => ((b + 1 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 16)) := by
  refine indistinguishableWithin_composeDyn_dummy_of_routerBound
    (qπ := fun _ => 0) (qφ := fun _ => 0) (qD := fun _ => 1)
    isBounded_unitStaticProto isBounded_unitStaticProto
    (fun κ C => by
      simpa using dummyAdversary_polyBounded 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Unit Unit) κ C)
    ?_
  intro b
  exact (Game.IndistinguishableWithin.refl _ _).mono fun _ _ => by simp

theorem composeDyn_concrete_router2_eval :
    ((2 + 1 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 16) = (3 : ℝ≥0) / 16 := by
  norm_num

/-! ### 3. Concrete `SigmaZK` with `2 ^ (-128)` soundness and vertical composition -/

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `46`-fold parallel repetition of Schnorr over `ZMod 7` concretely realizes `fzkMembership`
with distinguishing error at most `(2 : ℝ≥0)⁻¹ ^ 128` (`7⁻¹ ^ 46 ≤ 2⁻¹ ^ 128`). -/
theorem sigmaZK_schnorr46_128bit
    (sampleCommit : ZMod 7 → ZMod 7 → ProbComp
      ((Fin 46 → ZMod 7) ×
        ((schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).parallelRepetition 46).State))
    (simComp : ZMod 7 → (Fin 46 → ZMod 7) → ProbComp ((Fin 46 → ZMod 7) × (Fin 46 → ZMod 7)))
    (hcom : ((schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).parallelRepetition
      46).CommitRealizedBy sampleCommit)
    (hsim : ∀ x e, (simComp x e).eval =
      SigmaProtocol.parallelSimulate
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7) 1) id
          (Function.Embedding.refl (ZMod 7))) 46 x e)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput (ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7))
      (SigmaZKFullNetQ (ZMod 7) (Fin 46 → ZMod 7) (Fin 46 → ZMod 7) (Fin 46 → ZMod 7))
      (SigmaZKFullNetR (ZMod 7) (Fin 46 → ZMod 7) (Fin 46 → ZMod 7) (Fin 46 → ZMod 7))
      AdvQ AdvR) :
    Game.IndistinguishableWithin
      (staticWorld
        (sigmaZKProtocol
          (constParams (fun α u : ZMod 7 => α • (1 : ZMod 7) = u)
            ((schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).parallelRepetition 46)
            sampleCommit))
        A)
      (staticWorld (fzkMembership (fun α u : ZMod 7 => α • (1 : ZMod 7) = u)).toProtocol
        (compSim
          (sigmaZKSim
            (constParams (fun α u : ZMod 7 => α • (1 : ZMod 7) = u)
              ((schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).parallelRepetition 46)
              sampleCommit)
            fun _ => simComp)
          A))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 128) := by
  have hrep := sigmaZK_parallelRepetition_indistinguishableWithin 46
    (schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7))
    sampleCommit simComp hcom schnorr_specialSoundness schnorr_specialHVZK hsim A
  refine hrep.mono fun _ _ => ?_
  rw [ZMod.card, ← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem isQueryBounded_uniform_concrete {α : Type} [Fintype α] [Nonempty α] :
    (ProbComp.uniform α).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbComp.isQueryBounded_unifFin (Fintype.card α - 1))

/-- Concrete vertical composition for `SigmaZK` replacing `fcomVal 1 E` with `(fcomVal 1
(ZMod 7)).toProtocol` (`0`-error dummy realization) preserves the concrete `2 ^ (-128)` bound. -/
theorem sigmaZK_schnorr46_compose_dummy_128bit
    (sampleCommit : ZMod 7 → ZMod 7 → ProbComp
      ((Fin 46 → ZMod 7) ×
        ((schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).parallelRepetition 46).State))
    (simComp : ZMod 7 → (Fin 46 → ZMod 7) → ProbComp ((Fin 46 → ZMod 7) × (Fin 46 → ZMod 7)))
    {bCom : ℕ} (hComB : ∀ w x, (sampleCommit w x).IsQueryBounded bCom)
    (hcom : ((schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).parallelRepetition
      46).CommitRealizedBy sampleCommit)
    (hsim : ∀ x e, (simComp x e).eval =
      SigmaProtocol.parallelSimulate
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7) 1) id
          (Function.Embedding.refl (ZMod 7))) 46 x e)
    (qZ : ℕ → ℕ) :
    let cfg := constParams (fun α u : ZMod 7 => α • (1 : ZMod 7) = u)
      ((schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).parallelRepetition 46)
      sampleCommit
    Game.IndistinguishableWithin
      (staticWorld (compose (sigmaZKHybrid cfg) (fcomVal 1 (Fin 46 → ZMod 7)).toProtocol)
        (dummyAdversary 2 _ _))
      (staticWorld (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg fun _ => simComp) (hybridSim (dummyAdversary 2 _ _))))
      (StaticEnvWithin qZ)
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 128) := by
  intro cfg
  have hsec : SigmaZKSecurity cfg (fun _ => simComp)
      (fun _ => 0) (fun _ => (2 : ℝ≥0)⁻¹ ^ 128) := {
    commit_realized := fun _ => hcom
    sound := fun _ =>
      ⟨_, SigmaProtocol.parallelRepetition_specialSoundness schnorr_specialSoundness⟩
    hvzk := fun _ w x hR e => by
      rw [hsim x e,
        (SigmaProtocol.parallelRepetition_specialHVZK schnorr_specialHVZK).transcript_eq
          w x hR e]
      exact Probability.CloseTo.refl _
    challenge_atom := fun _ e => by
      change (ProbComp.uniform (Fin 46 → ZMod 7)).eval e ≤ _
      rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply]
      have hcard : Fintype.card (Fin 46 → ZMod 7) = 7 ^ 46 := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [hcard, ← ENNReal.coe_natCast, ← ENNReal.coe_inv (by positivity), ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe]
      push_cast
      norm_num }
  have hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded ((1 : Polynomial ℕ).eval κ) := fun _ => by
    rw [Polynomial.eval_one]
    exact isQueryBounded_uniform_concrete
  have hcomp := sigmaZK_compose_indistinguishableWithin_dummy cfg hsec
    (pCom := Polynomial.C bCom) (pCh := 1) (qZ := qZ)
    (fun _ w x => by simpa [cfg, constParams] using hComB w x) hCh
    (dummyAdversary 2 _ _) (Game.IndistinguishableWithin.refl _ _)
  exact hcomp.mono fun _ _ => by simp

/-! ### 4. Concrete dishonest-majority Dolev–Strong (`DolevStrong.Concrete`) -/

/-- `n = 4, t = 3` dishonest-majority `0`-error concrete UC realization of `fbc 4 0 Bool`
against all static corruption sets `C : Finset (Fin 4)` with simulator call budget `2`. -/
theorem ds4_dishonest_majority_dummy :
    Game.IndistinguishableWithin
      (staticWorld (DolevStrong.dsProtocol 4 (0 : Fin 4) 3 Bool) (dummyAdversary 4 _ _))
      (staticWorld (fbc 4 (0 : Fin 4) Bool).toProtocol (DolevStrong.dsSim 4 (0 : Fin 4) 3 Bool))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  DolevStrong.ds_indistinguishableWithin_dummy (n := 4) (M := Bool) 0

/-- `n = 4, t = 3` dishonest-majority simulator budget (`2` for dummy, `3 * qA + 2` general). -/
theorem ds4_sim_budget (κ : ℕ) (C : Finset (Fin 4)) :
    ((DolevStrong.dsSim 4 (0 : Fin 4) 3 Bool) κ C).IsBounded 2 :=
  DolevStrong.ds_isBounded_dsSim_concrete (n := 4) (M := Bool) 0 3 κ C

/-- `n = 4, t = 3` honest-run completeness. -/
theorem ds4_honest_complete (κ : ℕ) (z : List Bool) :
    (exec (DolevStrong.dsProtocol 4 (0 : Fin 4) 3 Bool) (dummyAdversary 4 _ _) ∅
      (DolevStrong.honestBroadcastEnv 4 0 3 Bool true) κ z).eval = PMF.pure true :=
  DolevStrong.eval_exec_dolevStrong_honest_complete 0 3 true κ z

/-- Threshold separation witness at `n = 4, t = 1`: `C = {0, 1}` violates
`C.card ≤ 1 ∨ C = Finset.univ`. -/
theorem ds4_threshold_violation_witness :
    ¬ (({0, 1} : Finset (Fin 4)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 4)) = Finset.univ) := by
  decide

end CslibFrontierTests.Crypto.UCAdaptiveDynConcrete

end
