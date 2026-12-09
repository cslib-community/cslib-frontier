/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Call-Bounded UC Security and Separation for `UCVSS`

This module equips `Cslib.Crypto.Protocols.UC.UCVSS`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean`) and `fvss` /
`fvssHiding` / `fvssCommitted`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`) with concrete call-bounded UC bounds
in the statistical, call-bounded port model (#6043, #11047):

* **Originality:** All theorems and definitions in this module are new formalizations in this
  library for the statistical, call-bounded, pull-based UC framework (`ConcreteCalls.lean`),
  beyond the asymptotic framework of [Canetti2020], secret sharing of [Shamir1979], and Feldman's
  scheme as presented in [BonehShoup2023] (Section 22.5.2). Call budgets count external oracle
  queries and private random samples only; local computation and message lengths remain unbounded.

## Model and scope

* **Statistical, call-bounded port model.** Participants have unbounded local computation;
  computational polynomial-time execution remains open in #6043 and #11047. Corruptions
  `C : Finset (Fin n)` are static, party counts `n` and single-session structure are fixed, and
  message delivery is pull-only. Both `Machine.IsBounded` / `PolyBounded` and
  `OracleComp.IsQueryBounded` charge `1` per external query and private random sample.
* **Concrete `fvss` deal privacy:** `fvss_dealPrivacy_indistinguishableWithin` lifts
  `fvss_deal_privacy` to arbitrary `ExecAdversary` and `NoHonestOpenReq`-respecting `UCTest`
  distinguishers with error `0`.
* **Sharp `1 / 2` separation against `fvssHiding`:** because `vssProtocol` publicly broadcasts
  Feldman commitment `s • g` during `stepDealer`, a `4`-call environment `commitLeakEnv`
  distinguishes `vssProtocol` from `(fvssHiding, S)` with advantage `1 / 2` for every simulator
  `S`, refuting `Game.IndistinguishableWithin`, `UC.EmulatesDummyWithin`, `UC.RealizesWithin`,
  and `UC.Realizes` of `fvssHiding`.
* **Exact `0`-error concrete UC realization of `fvssCommitted`:** `vssSim` simulates the dummy
  adversary in at most `2` calls per activation (`vssSim_isBounded`), matching
  `corruptRouter C (vssProtocol ...)` identically in distribution whenever
  `dealer ∉ C → C.card ≤ params.threshold` and `dealer ∈ C → params.threshold + C.card < n`
  (in particular whenever `2 * params.threshold < n` and `C.card ≤ params.threshold`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.fvssAfterDeal`: post-deal `fvss` functionality initialized
  with dealer submission `s`.
* `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv`,
  `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakTest`: `4`-call Feldman commitment-leakage
  distinguisher against `fvssHiding`.
* `Cslib.Crypto.Protocols.UC.UCVSS.VSSSimState`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssSim`: constant `2`-call dummy-adversary simulator for
  `vssProtocol` against `fvssCommitted`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.fvss_dealPrivacy_eq`,
  `Cslib.Crypto.Protocols.UC.UCVSS.fvss_dealPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.UCVSS.fvssHiding_dealPrivacy_indistinguishableWithin`: concrete
  `0`-error deal-phase privacy for `fvss` and `fvssHiding`.
* `Cslib.Crypto.Protocols.UC.UCVSS.succProbability_vssProtocol_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.succProbability_fvssHiding_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.advantage_vssProtocol_fvssHiding_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_indistinguishableWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_emulatesDummyWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_realizesWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_realizes_fvssHiding`: sharp `1 / 2`
  impossibility of realizing `fvssHiding`.
* `Cslib.Crypto.Protocols.UC.UCVSS.vssSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssSim_polyBounded`: constant `2`-call budget of `vssSim`.
* `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compSim_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compose_sim_isBounded`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_threshold_indistinguishableWithin`: concrete
  `0`-error UC realization and composition bounds of `vssProtocol` against `fvssCommitted`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal

/-! ### 1. Concrete deal-phase privacy for `fvss` and `fvssHiding` -/

section DealPrivacy

/-- Post-deal `fvss` functionality initialized right after dealer `dealer` submits `s`. -/
@[expose] def fvssAfterDeal (n : ℕ) (dealer : Fin n) (S L : Type) (leak : S → L)
    (s : S) :
    IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) where
  State := VSSState n S
  init _ C := pure (VSSState.onInput dealer dealer (.deal s) { corrupt := C }).2
  onInput i x st := pure (VSSState.onInput dealer i x st)
  onBackdoor q st := pure (VSSState.onBackdoor dealer leak q st)

private theorem queriesSatisfy_liftNet_noHonestOpenReq {n : ℕ} {S Out L α : Type}
    (C : Finset (Fin n))
    (p : ProbOracleComp
      (netSpec (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
        (RoutedNetR (VSSOutput S) (VSSBackR n S L))) α) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C)
      (@liftNet n (VSSInput S) Out _ _ α p) := by
  dsimp only [ProbOracleComp.QueriesSatisfy]
  induction p using OracleComp.induction with
  | pure a => exact OracleComp.IsCostBounded.pure a 0
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, liftNet, Machine.liftRightProgram_bind]
    refine (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ ih).mono (by simp)
    rcases q with k | bq
    · have hs : (OracleComp.query (Sum.inl k) : ProbOracleComp
          (netSpec (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
            (RoutedNetR (VSSOutput S) (VSSBackR n S L))) _) =
          ProbOracleComp.sample (ProbComp.unifFin k) := by
        simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_query]
      rw [hs, Machine.liftRightProgram_sample]
      simp only [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_query]
      exact (OracleComp.IsCostBounded.query (Sum.inl k)).mono (by simp)
    · have hb : (OracleComp.query (Sum.inr bq) : ProbOracleComp
          (netSpec (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
            (RoutedNetR (VSSOutput S) (VSSBackR n S L))) _) = ProbOracleComp.query bq := rfl
      rw [hb, Machine.liftRightProgram_query]
      exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr bq))).mono (by simp [NoHonestOpenReq])

private theorem queriesSatisfy_noHonestOpenReq_runFrom_liftAdversary {n : ℕ}
    {S L AdvQ AdvR α : Type} (C : Finset (Fin n))
    (A : Machine
      (netSpec (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
        (RoutedNetR (VSSOutput S) (VSSBackR n S L)))
      (netSpec AdvQ AdvR))
    (prog : ProbOracleComp (execSpec n (VSSInput S) (VSSOutput S) AdvQ AdvR) α)
    (hZ : ProbOracleComp.QueriesSatisfy
      (fun q => match q with | .inl (i, .openReq) => i ∈ C | _ => True) prog)
    (sA : A.State) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C)
      (Prod.fst <$> (liftAdversary A).runFrom prog sA) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  induction prog using OracleComp.induction generalizing sA with
  | pure a => exact .pure (a, sA) 0
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hZ ⊢
    rcases OracleComp.QueriesSatisfy.liftBind_iff.mp hZ with ⟨hq, hcont⟩
    have hcont' : ∀ r, ProbOracleComp.QueriesSatisfy
        (fun x => match x with | .inl (i, .openReq) => i ∈ C | _ => True) (cont r) :=
      fun r => by simpa [pure_bind] using hcont r
    rcases q with k | ⟨i, x⟩ | a
    · erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left]
      exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (.inl k))
        fun r => ih r (hcont' r) sA).mono (by simp)
    · erw [Machine.runFrom_bind, Machine.runFrom_query]
      dsimp only [liftAdversary, Machine.liftRight, StateT.lift, StateT.run]
      rw [bind_assoc]
      simp only [pure_bind]
      refine (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_
        fun r => ih r (hcont' r) sA).mono (by simp)
      exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (i, x)))).mono
        (by split_ifs with h <;> first | exact le_rfl |
          exact False.elim (h (by cases x <;> simp_all [NoHonestOpenReq])))
    · erw [Machine.runFrom_bind, Machine.runFrom_query]
      exact (OracleComp.IsCostBounded.bind (n := 0) (m := 0)
        (queriesSatisfy_liftNet_noHonestOpenReq (Out := VSSOutput S) C ((A.handle a).run sA))
        fun (r : AdvR × A.State) => ih r.1 (hcont' r.1) r.2).mono (by simp)

/-- Starting from dealer submissions `s₁` and `s₂` with `leak s₁ = leak s₂`, any adversary `A`
and any environment `Z` making no honest `.openReq` queries produce the exact same execution
distribution on `fvss`. -/
theorem fvss_dealPrivacy_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {s₁ s₂ : S} (hleak : leak s₁ = leak s₂)
    (hZ : ProbOracleComp.QueriesSatisfy
      (fun q => match q with | .inl (i, .openReq) => i ∈ C | _ => True) (Z κ z)) :
    (exec (fvssAfterDeal n dealer S L leak s₁).toProtocol A C Z κ z).eval =
      (exec (fvssAfterDeal n dealer S L leak s₂).toProtocol A C Z κ z).eval := by
  have hrun (s : S) :
      (exec (fvssAfterDeal n dealer S L leak s).toProtocol A C Z κ z).eval =
        ((A κ C).init.eval).bind fun sA =>
          (Machine.closeEval (Prod.fst <$>
            (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom
              (Prod.fst <$> (liftAdversary (A κ C)).runFrom (Z κ z) sA)
              (VSSState.onInput dealer dealer (.deal s) { corrupt := C }).2)) := by
    let P := corruptRouter C ((fvssAfterDeal n dealer S L leak s).toProtocol κ C)
    let x₀ : P.State := (VSSState.onInput dealer dealer (.deal s) { corrupt := C }).2
    rw [exec_eq_exec_dummy, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hinit : P.init = (pure x₀ : ProbComp P.State) := rfl
    change P.init.eval.bind (fun st =>
        (Machine.closeEval (P.runFrom (absorbAdversary C A Z κ z) st)).map Prod.fst) = _
    rw [hinit, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [absorbAdversary, Machine.link]
    rw [Machine.runFrom_bind]
    erw [Machine.runFrom_sample]
    rw [bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun sA => ?_)
    dsimp only
    rw [← Machine.closeEval_map]
    rfl
  rw [hrun s₁, hrun s₂]
  refine congrArg (PMF.bind _) (funext fun sA => ?_)
  have hprog := queriesSatisfy_noHonestOpenReq_runFrom_liftAdversary C (A κ C) (Z κ z) hZ sA
  exact congrArg Machine.closeEval
    (fvss_deal_privacy dealer leak κ C hleak
      (Prod.fst <$> (liftAdversary (A κ C)).runFrom (Z κ z) sA) hprog)

/-- Concrete `0`-advantage deal-phase privacy of `fvss` for every adversary `A` and every test
environment making no honest `.openReq` queries. -/
theorem fvss_dealPrivacy_indistinguishableWithin {n : ℕ} {S L AdvQ AdvR : Type}
    {Resource : Type*} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {s₁ s₂ : S} (hleak : leak s₁ = leak s₂) :
    Game.IndistinguishableWithin
      (ucGame (fvssAfterDeal n dealer S L leak s₁).toProtocol A)
      (ucGame (fvssAfterDeal n dealer S L leak s₂).toProtocol A)
      (fun κ (_ : Resource) test => ProbOracleComp.QueriesSatisfy
        (fun q => match q with | .inl (i, .openReq) => i ∈ test.corrupted | _ => True)
        (test.env κ test.aux))
      (fun _ _ => 0) := by
  intro κ _ test hnoOpen
  simp only [ucGame]
  rw [fvss_dealPrivacy_eq dealer leak A test.corrupted test.env κ test.aux hleak hnoOpen,
    Game.advantage_self]

/-- Concrete `0`-advantage deal-phase privacy of `fvssHiding` for arbitrary secrets `s₁, s₂ : S`.
-/
theorem fvssHiding_dealPrivacy_indistinguishableWithin {n : ℕ} {S AdvQ AdvR : Type}
    {Resource : Type*} (dealer : Fin n)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S Unit) AdvQ AdvR)
    (s₁ s₂ : S) :
    Game.IndistinguishableWithin
      (ucGame (fvssAfterDeal n dealer S Unit (fun _ => ()) s₁).toProtocol A)
      (ucGame (fvssAfterDeal n dealer S Unit (fun _ => ()) s₂).toProtocol A)
      (fun κ (_ : Resource) test => ProbOracleComp.QueriesSatisfy
        (fun q => match q with | .inl (i, .openReq) => i ∈ test.corrupted | _ => True)
        (test.env κ test.aux))
      (fun _ _ => 0) :=
  fvss_dealPrivacy_indistinguishableWithin dealer (fun _ => ()) A rfl

end DealPrivacy

/-! ### 2. Sharp `1 / 2` separation between `vssProtocol` and `fvssHiding` -/

section HidingImpossibility

/-- Post-deal query suffix of `commitLeakEnv` checking `C_vec 0 = g`. -/
private def commitLeakPredProg (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) :
    ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))) Bool := do
  let _ ← queryAdv (.inr (.inl .stepDealer))
  let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
  return match res with
    | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
    | _ => false

/-- Four-call UC distinguisher against `fvssHiding` (`C = ∅`): samples a uniform coin `b`, deals
`if b then 1 else 0` to `dealer`, activates `stepDealer`, reads the Feldman commitment vector on
`commitB .poll`, and guesses whether `C_vec 0 = g` matches `b`. -/
@[expose] def commitLeakEnv (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [DecidableEq G]
    (t : ℕ) (g : G) :
    Environment n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) := fun _ _ => do
  let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (k.val = 0)
  let _ ← queryParty dealer (.deal (if b then 1 else 0))
  let _ ← queryAdv (.inr (.inl .stepDealer))
  let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
  let pred : Bool := match res with
    | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
    | _ => false
  return decide (pred = b)

/-- Concrete `UCTest` bundling `C = ∅`, `commitLeakEnv`, and empty auxiliary input. -/
@[expose] def commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [DecidableEq G]
    (t : ℕ) (g : G) :
    UCTest n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) where
  corrupted := ∅
  env := commitLeakEnv n dealer F G t g
  aux := []

private theorem isCostBounded_commitLeakEnv {n : ℕ} {F G : Type} {t : ℕ}
    (cost : (ℕ ⊕ Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t)) → ℕ)
    (h1 : ∀ x, cost x ≤ 1) [Field F] [DecidableEq G] (dealer : Fin n) (g : G) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsCostBounded cost (commitLeakEnv n dealer F G t g κ z) 4 := by
  have hq (q : ℕ ⊕ Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t)) :
      OracleComp.IsCostBounded (spec := probOracleSpec (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)))) cost (OracleComp.query q) 1 :=
    (OracleComp.IsCostBounded.query q).mono (h1 q)
  dsimp only [commitLeakEnv, queryParty, queryAdv, ProbOracleComp.sample, ProbComp.unifFin,
    ProbOracleComp.query]
  rw [OracleComp.substitute_query]
  exact (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
    (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `commitLeakEnv` makes at most `4` calls (`1` sample and `3` queries). -/
theorem commitLeakEnv_isQueryBounded (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (commitLeakEnv n dealer F G t g κ z) 4 :=
  isCostBounded_commitLeakEnv (fun _ => 1) (fun _ => le_rfl) dealer g κ z

/-- `commitLeakTest` satisfies `ucWithinCalls κ 4` for every `κ`. -/
theorem ucWithinCalls_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) (κ : ℕ) :
    ucWithinCalls κ 4 (commitLeakTest n dealer F G t g) :=
  commitLeakEnv_isQueryBounded n dealer F G t g κ []

/-- `commitLeakEnv` has constant polynomial budget `Polynomial.C 4`. -/
theorem commitLeakEnv_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) :
    (commitLeakEnv n dealer F G t g).PolyBounded (Polynomial.C 4) := fun κ z => by
  rw [Polynomial.eval_C]
  exact isCostBounded_commitLeakEnv _ (fun x => by cases x <;> decide) dealer g κ z

private theorem commitBcast_sendSharesNet {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (σ : Fin n → F) (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (sendSharesNet dealer codec σ ps stN).commitBcast = stN.commitBcast := by
  induction ps generalizing stN with
  | nil => rfl
  | cons p ps ih =>
    simp only [sendSharesNet, List.foldl_cons] at ih ⊢
    exact (ih _).trans (by simp [VSSNetState.onInput])

private theorem stepRouted_commitB_poll {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n)) (stN : VSSNetState n F G t) :
    VSSNetState.stepRouted dealer codec C (.inr (.commitB .poll)) stN =
      (.inr (.commitR (.status stN.commitBcast.submitted stN.commitBcast.outcome
        stN.commitBcast.delivered)), stN) := by
  simp [VSSNetState.stepRouted, routedPure, VSSNetState.onBackdoor, BroadcastState.onBackdoor]

/-- On `vssProtocol` with `g ≠ 0` and `C = ∅`, `commitLeakTest` succeeds with probability `1`. -/
theorem succProbability_vssProtocol_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) :
    Game.succProbability
        (ucDummyGame (vssProtocol n dealer F G params g codec)
          (commitLeakTest n dealer F G params.threshold g) κ) = 1 := by
  let stN₀ := VSSNetState.init n dealer F G params.threshold κ ∅
  let P := corruptRouter (∅ : Finset (Fin n)) (vssProtocol n dealer F G params g codec κ ∅)
  let s₀ : P.State := (({} : VSSHybridState n F G params), stN₀)
  have heval : ucDummyGame (vssProtocol n dealer F G params g codec)
      (commitLeakTest n dealer F G params.threshold g) κ = PMF.pure true := by
    dsimp only [ucDummyGame, ucGame, commitLeakTest]
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
      show P.init = (pure s₀ : ProbComp P.State) from rfl, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [commitLeakEnv]
    rw [Machine.runFrom_bind]
    erw [Machine.runFrom_sample]
    rw [bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
    refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans
      (PMF.bind_const _ (PMF.pure true))
    dsimp only
    set b : Bool := decide (k.val = 0)
    set s : F := if b then 1 else 0
    let st₁ : P.State := (({ dealerInput := some s } : VSSHybridState n F G params), stN₀)
    let st₂ (r : Shamir.Randomness params) : P.State :=
      stepDealerWithRand dealer params g codec r s { dealerInput := some s } stN₀
    have hp1 : Machine.closeEval (P.runFrom (queryParty dealer (.deal s)) s₀) =
        PMF.pure (none, st₁) := by
      rw [queryParty, Machine.runFrom_query]
      exact (closeEval_real_party dealer params g codec κ ∅ dealer (.deal s) {} stN₀).trans
        (by simp [st₁]; rfl)
    have hp2 : Machine.closeEval (P.runFrom (queryAdv (.inr (.inl .stepDealer))) st₁) =
        PMF.map (fun r => (Sum.inr (Sum.inl VSSHybridNetR.ack), st₂ r))
          (ProbComp.uniform (Shamir.Randomness params)).eval := by
      rw [queryAdv, Machine.runFrom_query]
      exact (closeEval_real_stepDealer dealer params g codec κ ∅
        ({ dealerInput := some s } : VSSHybridState n F G params) stN₀).trans
        (by simp [st₂]; rfl)
    have hp3 (r : Shamir.Randomness params) : Machine.closeEval
        (P.runFrom (queryAdv (.inr (.inr (.inr (.commitB .poll))))) (st₂ r)) =
        PMF.pure (.inr (.inr (.inr (.commitR
          (.status (some (Shamir.Feldman.commit params g r s)) none ∅)))), st₂ r) := by
      rw [queryAdv, Machine.runFrom_query]
      refine (closeEval_real_subNet dealer params g codec κ ∅ (.inr (.commitB .poll))
        (st₂ r).1 (st₂ r).2).trans ?_
      dsimp only [st₂, stepDealerWithRand]
      rw [stepRouted_commitB_poll]
      simp [commitBcast_sendSharesNet, VSSNetState.onInput,
        BroadcastState.onInput, VSSNetState.init, stN₀]; rfl
    have hres (r : Shamir.Randomness params) :
        decide (decide (Shamir.Feldman.commit params g r s 0 = g) = b) = true := by
      change decide (decide ((s • g) = g) = b) = true
      cases hb : b <;> simp [s, hb, zero_smul, one_smul, hg.symm]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, hp1, PMF.pure_bind,
      Machine.runFrom_bind, Machine.closeEval_bind, hp2, PMF.bind_map, PMF.map_bind,
      ← PMF.bind_const (ProbComp.uniform (Shamir.Randomness params)).eval (PMF.pure true)]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    dsimp only [Function.comp_def]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, hp3 r, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    exact congrArg PMF.pure (hres r)
  simp [heval, Game.succProbability]

private theorem queriesSatisfy_commitLeakPredProg (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) (sS : (S κ ∅).State) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq ∅)
      (Prod.fst <$> (liftAdversary (S κ ∅)).runFrom (commitLeakPredProg n F G t g) sS) := by
  refine queriesSatisfy_noHonestOpenReq_runFrom_liftAdversary ∅ (S κ ∅)
    (commitLeakPredProg n F G t g) ?_ sS
  dsimp only [ProbOracleComp.QueriesSatisfy, commitLeakPredProg, queryAdv, ProbOracleComp.query]
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
    (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono le_rfl).mono le_rfl <;>
    exact (OracleComp.IsCostBounded.query _).mono
      (by split_ifs with h <;> first | exact le_rfl | exact False.elim (h trivial))

private theorem closeEval_exec_liftAdversary_map_fst (n : ℕ) (In Out NQ NR AQ AR : Type)
    (π : Protocol n In Out NQ NR) (A : ExecAdversary n In Out NQ NR AQ AR)
    (κ : ℕ) (C : Finset (Fin n)) (program : ProbOracleComp (execSpec n In Out AQ AR) Bool)
    (sA : (A κ C).State) (sP : (corruptRouter C (π κ C)).State) :
    (Machine.closeEval ((execMachine π A κ C).runFrom program
        ((sA : (liftAdversary (A κ C)).State), sP))).map Prod.fst =
      Machine.closeEval (Prod.fst <$> (corruptRouter C (π κ C)).runFrom
        (Prod.fst <$> (liftAdversary (A κ C)).runFrom program sA) sP) := by
  let LA := @liftAdversary n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) AQ AR (A κ C)
  let sSA : LA.State := sA
  have h1 : (Prod.fst : Bool × (LA.State × (corruptRouter C (π κ C)).State) → Bool) <$>
      (LA.comp (corruptRouter C (π κ C))).runFrom program (sSA, sP) =
      Prod.fst <$> (corruptRouter C (π κ C)).runFrom (Prod.fst <$> LA.runFrom program sSA) sP := by
    rw [Machine.runFrom_comp, Functor.map_map, Machine.runFrom_map, Functor.map_map]
    exact congrArg (· <$> (corruptRouter C (π κ C)).runFrom (LA.runFrom program sSA) sP)
      (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  rw [← Machine.closeEval_map]
  exact congrArg Machine.closeEval h1

private theorem commitLeakPredProg_decide (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) (b : Bool) :
    (do let _ ← queryAdv (n := n) (In := VSSInput F) (Out := VSSOutput F)
          (.inr (.inl VSSHybridNetQ.stepDealer))
        let res ← queryAdv (.inr (.inr (.inr (VSSNetBackQ.commitB .poll))))
        return decide ((match res with
          | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
          | _ => false) = b)) =
      (do let pred ← commitLeakPredProg n F G t g; return decide (pred = b)) := by
  simp [commitLeakPredProg]

private theorem eval_fvssHiding_commitLeakEnv (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    ∃ μ : (S κ ∅).State → PMF Bool,
      ucGame (fvssHiding n dealer F).toProtocol S (commitLeakTest n dealer F G t g) κ =
        (S κ ∅).init.eval.bind fun sS =>
          (μ sS).bind fun pred =>
            (ProbComp.unifFin 1).eval.map fun k => decide (pred = decide (k.val = 0)) := by
  let M := execMachine (fvssHiding n dealer F).toProtocol S κ ∅
  let P := corruptRouter (∅ : Finset (Fin n)) ((fvssHiding n dealer F).toProtocol κ ∅)
  let st (s : F) : P.State := (VSSState.onInput dealer dealer (.deal s) { corrupt := ∅ }).2
  let x₀ : P.State := ({ corrupt := ∅ } : VSSState n F)
  let mkSt (sS : (S κ ∅).State) (x : P.State) : M.State := (sS, x)
  let μ (sS : (S κ ∅).State) : PMF Bool :=
    (Machine.closeEval (M.runFrom (commitLeakPredProg n F G t g) (mkSt sS (st 0)))).map Prod.fst
  refine ⟨μ, ?_⟩
  have hdeal1 (sS : (S κ ∅).State) :
      (Machine.closeEval (M.runFrom (commitLeakPredProg n F G t g) (mkSt sS (st 1)))).map
        Prod.fst = μ sS := by
    rw [closeEval_exec_liftAdversary_map_fst (π := (fvssHiding n dealer F).toProtocol)
      (A := S) (sP := st 1), fvss_deal_privacy dealer (fun (_ : F) => ()) κ ∅ (s₁ := 1)
      (s₂ := 0) rfl _ (queriesSatisfy_commitLeakPredProg n F G t g S κ sS),
      ← closeEval_exec_liftAdversary_map_fst (π := (fvssHiding n dealer F).toProtocol)
      (A := S) (sP := st 0)]
  have hMinit : M.init.eval = ((S κ ∅).init.eval).map (fun sS => mkSt sS x₀) := by
    simp only [M, mkSt, x₀, execMachine, Machine.comp, fvssHiding, fvss,
      IdealFunctionality.toProtocol, corruptRouter, liftAdversary, Machine.liftRight,
      ProbComp.eval_bind, pure_bind, ProbComp.eval_pure]; rfl
  dsimp only [ucGame, commitLeakTest, commitLeakEnv, exec]
  rw [Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind (fun s => (Machine.closeEval (M.runFrom _ s)).map Prod.fst) = _
  rw [hMinit, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sS => ?_)
  dsimp only [Function.comp_def]
  rw [Machine.runFrom_bind]
  erw [Machine.runFrom_sample]
  rw [bind_map_left, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
  trans ((ProbComp.unifFin 1).eval.bind fun k =>
      (μ sS).map (fun pred => decide (pred = decide (k.val = 0))))
  · refine congrArg (PMF.bind (ProbComp.unifFin 1).eval) (funext fun k => ?_)
    rw [Machine.runFrom_bind, Machine.closeEval_bind]
    have hq : Machine.closeEval (M.runFrom
        (queryParty dealer (.deal (if decide (k.val = 0) then (1 : F) else 0))) (mkSt sS x₀)) =
        PMF.pure (none, mkSt sS (st (if decide (k.val = 0) then (1 : F) else 0))) := by
      rw [queryParty, Machine.runFrom_query]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty dealer),
        Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map]
      simp only [P, x₀, mkSt, st, corruptRouter, fvssHiding, fvss, IdealFunctionality.toProtocol,
        VSSState.onInput, StateT.run, ProbOracleComp.sample_pure, Option.isNone_none, and_self,
        ↓reduceIte, Fin.val_eq_zero_iff]
      rfl
    rw [hq, PMF.pure_bind]
    erw [commitLeakPredProg_decide n F G t g (decide (k.val = 0))]
    rw [Machine.runFrom_bind, Machine.closeEval_bind]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
    rw [show (fun x : Bool × M.State => PMF.pure (decide (x.1 = decide (k.val = 0)))) =
      (PMF.pure ∘ (fun pred => decide (pred = decide (k.val = 0))) ∘ Prod.fst) from rfl,
      PMF.bind_pure_comp, ← PMF.map_comp]
    by_cases hk : k.val = 0 <;> simp [hk, μ, hdeal1 sS]
  · pmf_swap

/-- Against `fvssHiding` with `C = ∅`, EVERY simulator `S` succeeds in `commitLeakTest` with
probability `1 / 2`. -/
theorem succProbability_fvssHiding_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    Game.succProbability
        (ucGame (fvssHiding n dealer F).toProtocol S
          (commitLeakTest n dealer F G t g) κ) = 1 / 2 := by
  obtain ⟨μ, heval⟩ := eval_fvssHiding_commitLeakEnv n dealer F G t g S κ
  have hunif (pred : Bool) :
      ((ProbComp.unifFin 1).eval.map (fun k : Fin 2 =>
        decide (pred = decide (k.val = 0)))) true = (1 : ENNReal) / 2 := by
    rw [PMF.map_apply, ProbComp.eval_unifFin, tsum_fintype, Fin.sum_univ_two]
    cases pred <;> simp [PMF.uniformOfFintype_apply]
  rw [← NNReal.coe_inj, Game.coe_succProbability, heval, PMF.bind_apply]
  have hsum : (∑' sS, (S κ ∅).init.eval sS * ((μ sS).bind fun pred =>
      (ProbComp.unifFin 1).eval.map (fun k => decide (pred = decide (k.val = 0)))) true) =
      (1 : ENNReal) / 2 := by
    simp_rw [PMF.bind_apply, hunif]
    simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hsum]
  norm_num

/-- `commitLeakTest` achieves distinguishing advantage `1 / 2` between `vssProtocol` and
`(fvssHiding, S)` for EVERY simulator `S` when `g ≠ 0`. -/
theorem advantage_vssProtocol_fvssHiding_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (vssProtocol n dealer F G params g codec)
          (commitLeakTest n dealer F G params.threshold g) κ)
        (ucGame (fvssHiding n dealer F).toProtocol S
          (commitLeakTest n dealer F G params.threshold g) κ) = 1 / 2 := by
  rw [← NNReal.coe_inj, Game.coe_advantage,
    succProbability_vssProtocol_commitLeakTest n dealer F G params hg codec κ,
    succProbability_fvssHiding_commitLeakTest n dealer F G params.threshold g S κ]
  norm_num

/-- `vssProtocol` is not concretely indistinguishable from `(fvssHiding, S)` under `ucWithinCalls`
for any error bound `< 1 / 2` at `qZ = 4` (for ANY simulator `S`, even without query bounds). -/
theorem not_vssProtocol_indistinguishableWithin_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (ε : ℕ → ℕ → ℝ≥0) (κ : ℕ) (hgap : ε κ 4 < 1 / 2) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (vssProtocol n dealer F G params g codec))
        (ucGame (fvssHiding n dealer F).toProtocol S) ucWithinCalls ε := by
  intro h
  have hle := h κ 4 (commitLeakTest n dealer F G params.threshold g)
    (ucWithinCalls_commitLeakTest n dealer F G params.threshold g κ)
  rw [advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete impossibility against the dummy adversary: `vssProtocol` does not emulate
`fvssHiding` within any `(pD, ε)` with `ε 4 κ < 1 / 2`. -/
theorem not_vssProtocol_emulatesDummyWithin_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ε (Polynomial.C 4) κ < 1 / 2) :
    ¬ EmulatesDummyWithin (vssProtocol n dealer F G params g codec)
        (fvssHiding n dealer F).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv ∅ (commitLeakEnv n dealer F G params.threshold g) (Polynomial.C 4)
    (commitLeakEnv_polyBounded n dealer F G params.threshold g) κ []
  have heq : advantage (vssProtocol n dealer F G params g codec)
      (fvssHiding n dealer F).toProtocol (dummyAdversary n _ _) S ∅
      (commitLeakEnv n dealer F G params.threshold g) κ [] = 1 / 2 :=
    advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ
  rw [heq] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete impossibility of realizing `fvssHiding`: `vssProtocol` does not UC-realize
`fvssHiding` within any `(gBound, ε)` having `ε 1 (Polynomial.C 4) κ < 1 / 2`. -/
theorem not_vssProtocol_realizesWithin_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (gBound : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ε 1 (Polynomial.C 4) κ < 1 / 2) :
    ¬ RealizesWithin (vssProtocol n dealer F G params g codec) (fvssHiding n dealer F) gBound ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_vssProtocol_emulatesDummyWithin_fvssHiding n dealer F G params hg codec pD (ε 1) κ hgap hd

/-- Asymptotic impossibility of realizing `fvssHiding` (for every `n ≥ 1`, `dealer : Fin n`, and
nonzero `g ≠ 0`). -/
theorem not_vssProtocol_realizes_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F) :
    ¬ Realizes (vssProtocol n dealer F G params g codec) (fvssHiding n dealer F) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim (Polynomial.C 4)
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  obtain ⟨κ, hκ⟩ :=
    ((by simpa using hν_neg 0 : Filter.Tendsto ν Filter.atTop (nhds 0)).eventually_lt_const
      hhalf).exists
  have hle := hν ∅ (commitLeakEnv n dealer F G params.threshold g)
    (commitLeakEnv_polyBounded n dealer F G params.threshold g) κ []
  have heq : advantage (vssProtocol n dealer F G params g codec)
      (fvssHiding n dealer F).toProtocol (dummyAdversary n _ _) S ∅
      (commitLeakEnv n dealer F G params.threshold g) κ [] = 1 / 2 :=
    advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ
  rw [heq] at hle
  exact not_lt_of_ge hle hκ

end HidingImpossibility

/-! ### 3. Concrete UC realization of `fvssCommitted` (`2`-call `vssSim`) and composition -/

section Realization

private noncomputable def vssSimT {n : ℕ} {F : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n)) : Finset (Fin n) :=
  if hC : C.card ≤ params.threshold then
    Classical.choose (Finset.exists_superset_card_eq hC
      (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))
  else ∅

private theorem vssSimT_subset {n : ℕ} {F : Type} [Field F]
    {params : Shamir.Params F (Fin n)} {C : Finset (Fin n)} (hC : C.card ≤ params.threshold) :
    C ⊆ vssSimT params C := by
  dsimp only [vssSimT]; split_ifs
  exact (Classical.choose_spec (Finset.exists_superset_card_eq hC
    (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))).1

private theorem vssSimT_card {n : ℕ} {F : Type} [Field F]
    {params : Shamir.Params F (Fin n)} {C : Finset (Fin n)} (hC : C.card ≤ params.threshold) :
    (vssSimT params C).card = params.threshold := by
  dsimp only [vssSimT]; split_ifs
  exact (Classical.choose_spec (Finset.exists_superset_card_eq hC
    (by simpa only [Fintype.card_fin] using params.threshold_lt_card.le))).2

private noncomputable def commitVecOfC0 {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (params : Shamir.Params F (Fin n)) (g : G) (T : Finset (Fin n))
    (C₀ : G) (σT : ↥T → F) (m : Fin (params.threshold + 1)) : G :=
  (Lagrange.basis (Finset.insertNone T) params.pointOrZero none).coeff m.val • C₀ +
    ∑ j : ↥T,
      ((Lagrange.basis (Finset.insertNone T) params.pointOrZero (some j.val)).coeff m.val *
        σT j) • g

private theorem eval_zero_sharingPolynomial {F : Type} [Field F] (s : F) {t : ℕ}
    (r : Fin t → F) :
    (Shamir.Polynomial.sharingPolynomial s (Shamir.Polynomial.tailPolynomial t r)).eval 0 = s := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_apply,
    Shamir.Polynomial.constantCoeff_sharingPolynomial]

private theorem commitVecOfC0_eq_commit {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (params : Shamir.Params F (Fin n)) (g : G) (T : Finset (Fin n))
    (hT : T.card = params.threshold) (s : F) (σT : ↥T → F) :
    commitVecOfC0 params g T (s • g) σT =
      Shamir.Feldman.commit params g (Shamir.interpCoeffs params T hT.le s σT) s := by
  let r := Shamir.interpCoeffs params T hT.le s σT
  let f := Shamir.Polynomial.sharingPolynomial s
    (Shamir.Polynomial.tailPolynomial params.threshold r)
  have hdeg : f.degree < ↑(Finset.insertNone T).card := by
    rw [Finset.card_insertNone, hT]
    exact Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ s params.threshold r
  have hf := Lagrange.eq_interpolate
    (params.pointOrZero_injective.injOn (s := ↑(Finset.insertNone T))) hdeg
  ext m
  rw [Shamir.Feldman.commit_eq_commitPoly, Shamir.Feldman.commitPoly]
  have hm := congrArg (fun p : Polynomial F => p.coeff m.val) hf
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Finset.sum_insertNone] at hm
  simp only [Polynomial.coeff_C_mul, f, Shamir.Params.pointOrZero_none,
    Shamir.Params.pointOrZero_some, eval_zero_sharingPolynomial] at hm
  rw [hm, add_smul, Finset.sum_smul, commitVecOfC0, mul_comm s _, mul_smul]
  refine congrArg (_ + ·) (Finset.sum_bij (fun (j : ↥T) _ => j.val)
    (fun j _ => j.property) (fun _ _ _ _ h => Subtype.ext h)
    (fun i hi => ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun j _ => ?_))
  rw [show Polynomial.eval (params.point j.val) f = σT j from
      Shamir.share_interpCoeffs params T hT.le s σT j, mul_comm (σT j)]

private noncomputable def randomnessEquivShares {n : ℕ} {F : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (T : Finset (Fin n)) (hT : T.card = params.threshold)
    (s : F) : Shamir.Randomness params ≃ (↥T → F) where
  toFun r j := Shamir.share params r s j.val
  invFun σT := Shamir.interpCoeffs params T hT.le s σT
  right_inv σT := funext fun j => Shamir.share_interpCoeffs params T hT.le s σT j
  left_inv r := by
    let σr : ↥T → F := fun j => Shamir.share params r s j.val
    let r' := Shamir.interpCoeffs params T hT.le s σr
    let poly (c : Shamir.Randomness params) :=
      Shamir.Polynomial.sharingPolynomial s (Shamir.Polynomial.tailPolynomial params.threshold c)
    have hdeg (c : Shamir.Randomness params) : (poly c).degree < ↑(Finset.insertNone T).card := by
      rw [Finset.card_insertNone, hT]
      exact Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ s params.threshold c
    have hinj := params.pointOrZero_injective.injOn (s := ↑(Finset.insertNone T))
    have hpoly : poly r' = poly r := by
      rw [Lagrange.eq_interpolate hinj (hdeg r'), Lagrange.eq_interpolate hinj (hdeg r)]
      refine Finset.sum_congr rfl fun o ho => ?_
      rcases o with _ | j
      · simp [poly]
      · have hj : j ∈ T := Finset.some_mem_insertNone.mp ho
        simp only [Shamir.Params.pointOrZero_some]
        exact congrArg (fun v => Polynomial.C v * Lagrange.basis _ _ _)
          (Shamir.share_interpCoeffs params T hT.le s σr ⟨j, hj⟩)
    funext k
    have hc := congrArg (fun p : Polynomial F => p.coeff (k.val + 1)) hpoly
    simpa only [poly, Shamir.Polynomial.sharingPolynomial, Polynomial.coeff_add,
      Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul,
      Shamir.Polynomial.tailPolynomial_coeff] using hc

private theorem map_uniform_interpCoeffs_eq {n : ℕ} {F : Type} [Field F] [Fintype F]
    (params : Shamir.Params F (Fin n)) (T : Finset (Fin n)) (hT : T.card = params.threshold)
    (s : F) :
    (ProbComp.uniform (↥T → F)).eval.map (Shamir.interpCoeffs params T hT.le s) =
      (ProbComp.uniform (Shamir.Randomness params)).eval := by
  rw [ProbComp.eval_uniform, ProbComp.eval_uniform]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (randomnessEquivShares params T hT s).symm

private noncomputable def honestShareAtDeal {n : ℕ} {F G : Type} [Field F]
    (dealer : Fin n) (params : Shamir.Params F (Fin n))
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) (j : Fin n) : F :=
  let rc := stN.onInput dealer codec i .pollCommit
  let compl := (pollComplainMap i rc.2).getD (fun _ => none)
  if compl j == some true then
    match (rc.2.onInput dealer codec i .pollResolve).1 with
    | some (.resolveOut (.delivered (some rm))) => (rm j).getD 0
    | _ => 0
  else (stH.partyShare j).getD 0

private noncomputable def extractCorruptSecret {n : ℕ} {F G : Type} [Field F]
    (dealer : Fin n) (params : Shamir.Params F (Fin n))
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) : F :=
  Shamir.reconstruct params (Finset.univ \ C) fun j =>
    honestShareAtDeal dealer params codec i stH stN j.val

private theorem reconstructFromOpens_smul_eq {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C_vec : Fin (params.threshold + 1) → G) (shares : Fin n → Option F) {v : F}
    (hv : reconstructFromOpens params g C_vec shares = some v) : v • g = C_vec 0 := by
  dsimp only [reconstructFromOpens] at hv
  split_ifs at hv with hauth
  · rw [Option.some.injEq] at hv; rw [← hv]
    refine Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params g C_vec hauth _
      fun j => ?_
    have hj := (Finset.mem_filter.mp j.property).2
    cases hfj : shares j.val with
    | none => simp [hfj] at hj
    | some σ =>
      rw [hfj] at hj; dsimp only at hj
      by_cases hok : Shamir.Feldman.verifyShare params g C_vec j.val σ
      · simp [hok]
      · exfalso; simp [hok] at hj

/-- Internal state of `vssSim` for `vssProtocol` realizing `fvssCommitted`. -/
structure VSSSimState (n : ℕ) (F G : Type) [Field F]
    (params : Shamir.Params F (Fin n)) : Type where
  /-- Simulated local hybrid-protocol party state. -/
  hybrid : VSSHybridState n F G params := {}
  /-- Simulated internal `(fsmt, fbc)` subroutine network state. -/
  net : VSSNetState n F G params.threshold
  /-- Simulated shares on `vssSimT params C` sampled once when the honest dealer sends shares. -/
  simTShares : Option (Fin n → F) := none

private abbrev vssBackSpec (n : ℕ) (F G : Type) :
    OracleSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) :=
  netSpec (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G))

private noncomputable def simStepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if dealer ∈ C then pure (.inr (.inl .ack), st)
  else if st.hybrid.dealerSent then
    pure (.inr (.inl .ack),
      { st with net := flushSharesNet dealer codec (List.finRange n) st.net })
  else do
    let r ← ProbOracleComp.query (.inr .poll)
    match r with
    | .inr (.status stS) =>
      match stS.submittedLeak with
      | none => return (.inr (.inl .ack), st)
      | some C₀ =>
        let σT ← ProbOracleComp.sample (ProbComp.uniform (↥(vssSimT params C) → F))
        let C_vec := commitVecOfC0 params g (vssSimT params C) C₀ σT
        let net₁ := (st.net.onInput dealer codec dealer (.sendCommit C_vec)).2
        let σDummy : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
        let net₂ := sendSharesNet dealer codec σDummy (List.finRange n) net₁
        return (.inr (.inl .ack),
          { hybrid := { st.hybrid with dealerSent := true }
            net := net₂
            simTShares := some σDummy })
    | _ => return (.inr (.inl .ack), st)

private def simStepPartyCheck {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n) (st : VSSSimState n F G params) :
    VSSSimState n F G params :=
  if i ∈ C || st.hybrid.checked i then st
  else if dealer ∈ C then
    let p := stepPartyCheckPure dealer params g codec i st.hybrid st.net
    { st with hybrid := p.1, net := p.2 }
  else
    let rc := st.net.onInput dealer codec i .pollCommit
    let rs := rc.2.onInput dealer codec i .recvShare
    match rc.1, rs.1 with
    | some (.commitOut (.delivered (some _))), some (.shareOut _) =>
      { st with
          hybrid := { st.hybrid with checked := Function.update st.hybrid.checked i true }
          net := (rs.2.onInput dealer codec i (.sendComplain false)).2 }
    | _, _ => { st with net := rs.2 }

private def simStepDealerResolve {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (st : VSSSimState n F G params) : VSSSimState n F G params :=
  if dealer ∈ C || st.hybrid.dealerResolved || !st.hybrid.dealerSent then st
  else match st.simTShares with
    | none => st
    | some σT =>
      match pollComplainMap dealer st.net with
      | none => st
      | some compl =>
        if hasComplaint compl then
          let resMap : Fin n → Option F := fun j =>
            if compl j == some true then some (σT j) else none
          { st with
              hybrid := { st.hybrid with dealerResolved := true }
              net := (st.net.onInput dealer codec dealer (.sendResolve resMap)).2 }
        else st

private noncomputable def simStepFinishDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n) (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if i ∈ C || (st.hybrid.dealOut i).isSome then pure (.inr (.inl .ack), st)
  else
    let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
    match p.1.dealOut i with
    | none => pure (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })
    | some true =>
      if dealer ∈ C then do
        let val := extractCorruptSecret dealer params codec C i st.hybrid st.net
        let _ ← ProbOracleComp.query (.inr (.corruptDeal (some val)))
        let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
        return (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })
      else do
        let _ ← ProbOracleComp.query (.inr .finalizeDeal)
        let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
        return (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })
    | some false => do
      let _ ← ProbOracleComp.query (.inr (.corruptDeal none))
      let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
      return (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })

private noncomputable def simOpenCont {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n)
    (st : VSSSimState n F G params) (r : RoutedNetR (VSSOutput F) (VSSBackR n F G)) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  match r with
  | .inr (.status stS) =>
    if i ∉ stS.openReqs then return (.inr (.inl .ack), st)
    else if dealer ∈ C then
      match st.hybrid.partyShare i with
      | none => return (.inr (.inl .ack), st)
      | some σ =>
        return (.inr (.inl .ack),
          { st with
              hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
              net := (st.net.onInput dealer codec i (.sendOpen σ)).2 })
    else
      match stS.openedSecret, st.simTShares with
      | some s, some σT =>
        if hT : (vssSimT params C).card = params.threshold then
          let rCoins := Shamir.interpCoeffs params (vssSimT params C) hT.le s fun j => σT j.val
          let σ := Shamir.share params rCoins s i
          return (.inr (.inl .ack),
            { st with
                hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
                net := (st.net.onInput dealer codec i (.sendOpen σ)).2 })
        else return (.inr (.inl .ack), st)
      | _, _ => return (.inr (.inl .ack), st)
  | _ => return (.inr (.inl .ack), st)

private noncomputable def simStepOpen {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n)
    (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if i ∈ C || st.hybrid.openSent i || st.hybrid.dealOut i != some true then
    pure (.inr (.inl .ack), st)
  else ProbOracleComp.query (.inr .poll) >>= simOpenCont dealer params codec C i st

private noncomputable def simFinishOpenCont {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (i : Fin n)
    (C_vec : Fin (params.threshold + 1) → G) (st : VSSSimState n F G params)
    (r : RoutedNetR (VSSOutput F) (VSSBackR n F G)) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  match r with
  | .inr (.status stS) =>
    if i ∉ stS.openReqs then return (.inr (.inl .ack), st)
    else match reconstructFromOpens params g C_vec (pollOpenMap i st.net) with
      | none => return (.inr (.inl .ack), st)
      | some v => do
        let _ ← ProbOracleComp.query (.inr (.deliverOpen i))
        return (.inr (.inl .ack), { st with
          hybrid := { st.hybrid with openOut := Function.update st.hybrid.openOut i (some v) } })
  | _ => return (.inr (.inl .ack), st)

private noncomputable def simStepFinishOpen {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C : Finset (Fin n)) (i : Fin n) (st : VSSSimState n F G params) :
    ProbOracleComp (vssBackSpec n F G)
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params) :=
  if i ∈ C || (st.hybrid.openOut i).isSome then pure (.inr (.inl .ack), st)
  else match st.hybrid.dealOut i, st.hybrid.dealCommit i with
    | some true, some C_vec =>
      ProbOracleComp.query (.inr .poll) >>= simFinishOpenCont params g i C_vec st
    | _, _ => pure (.inr (.inl .ack), st)

/-- Constant `2`-call dummy-adversary simulator for `vssProtocol` realizing `fvssCommitted`. -/
noncomputable def vssSim (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G)) :=
  fun κ C =>
    { State := VSSSimState n F G params
      init := pure { net := VSSNetState.init n dealer F G params.threshold κ C }
      handle := fun q st =>
        match q with
        | .inl _ => pure (.inl none, st)
        | .inr (.inr subQ) =>
          let res := st.net.stepRouted dealer codec C subQ
          pure (.inr (.inr res.1), { st with net := res.2 })
        | .inr (.inl .stepDealer) => simStepDealer dealer params g codec C st
        | .inr (.inl (.stepPartyCheck i)) =>
          pure (.inr (.inl .ack), simStepPartyCheck dealer params g codec C i st)
        | .inr (.inl .stepDealerResolve) =>
          pure (.inr (.inl .ack), simStepDealerResolve dealer params codec C st)
        | .inr (.inl (.stepFinishDeal i)) => simStepFinishDeal dealer params g codec C i st
        | .inr (.inl (.stepOpen i)) => simStepOpen dealer params codec C i st
        | .inr (.inl (.stepFinishOpen i)) => simStepFinishOpen params g C i st }

/-- Every activation of `vssSim` makes at most `2` calls (counting backdoor queries and coins). -/
theorem vssSim_isBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) :
    (vssSim n dealer F G params g codec κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with p | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ
  · exact OracleComp.IsCostBounded.pure _ 2
  · dsimp only [vssSim, StateT.run, simStepDealer]
    split_ifs <;> try exact OracleComp.IsCostBounded.pure _ 2
    · refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun r => ?_
      rcases r with _ | (⟨stS⟩ | ⟨⟩) <;> dsimp only <;>
        try exact OracleComp.IsCostBounded.pure _ 1
      cases stS.submittedLeak
      · exact OracleComp.IsCostBounded.pure _ 1
      · refine (Machine.isQueryBounded_sample (by
          simp only [OracleComp.IsQueryBounded, ProbComp.uniform, PFunctor.FreeM.map_eq_map,
            OracleComp.isCostBounded_map_iff]
          exact OracleComp.IsCostBounded.query _)).bind (m := 0) fun _ => .pure _ 0
  · exact OracleComp.IsCostBounded.pure _ 2
  · exact OracleComp.IsCostBounded.pure _ 2
  · dsimp only [vssSim, StateT.run, simStepFinishDeal]
    by_cases hdone : (decide (i ∈ C) || (st.hybrid.dealOut i).isSome) = true
    · simp only [hdone, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 2
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      cases (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealOut i
      · exact OracleComp.IsCostBounded.pure _ 2
      · rename_i b
        cases b <;> split_ifs
        all_goals exact (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · dsimp only [vssSim, StateT.run, simStepOpen]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ 2
    · refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r => ?_).mono (by omega)
      rcases r with _ | (⟨stS⟩ | ⟨⟩) <;> dsimp only [simOpenCont] <;>
        try exact OracleComp.IsCostBounded.pure _ 0
      by_cases hreq : i ∈ stS.openReqs <;> simp only [hreq]
      · by_cases hC : dealer ∈ C
        · simp only [hC, ↓reduceIte]
          cases st.hybrid.partyShare i <;> exact OracleComp.IsCostBounded.pure _ 0
        · simp only [hC, ↓reduceIte]
          cases stS.openedSecret <;> cases st.simTShares <;> try exact .pure _ 0
          split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 0
  · dsimp only [vssSim, StateT.run, simStepFinishOpen]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ 2
    · cases st.hybrid.dealOut i <;> try exact OracleComp.IsCostBounded.pure _ 2
      rename_i b; cases b <;> try exact OracleComp.IsCostBounded.pure _ 2
      cases hcv : st.hybrid.dealCommit i <;> try exact OracleComp.IsCostBounded.pure _ 2
      refine (OracleComp.IsCostBounded.query _).bind (m := 1) fun r => ?_
      rcases r with _ | (⟨stS⟩ | ⟨⟩) <;> dsimp only [simFinishOpenCont] <;>
        try exact OracleComp.IsCostBounded.pure _ 1
      by_cases hreq : i ∈ stS.openReqs
      · simp only [hreq, not_true_eq_false, ↓reduceIte]
        rename_i Cv
        cases reconstructFromOpens params g Cv (pollOpenMap i st.net)
        · exact OracleComp.IsCostBounded.pure _ 1
        · exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
      · simp only [hreq, not_false_eq_true, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ 1
  · exact OracleComp.IsCostBounded.pure _ 2

/-- `vssSim` has constant polynomial call budget `Polynomial.C 2`. -/
theorem vssSim_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    (vssSim n dealer F G params g codec).PolyBounded (Polynomial.C 2) := fun κ C => by
  rw [Polynomial.eval_C]; exact vssSim_isBounded n dealer F G params g codec κ C

private theorem runWith_fvss_backdoor {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (g : G) (C : Finset (Fin n)) (bq : VSSBackQ n F) {α : Type}
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) → ProbOracleComp (vssBackSpec n F G) α)
    (stF : VSSState n F) :
    ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
        (ProbOracleComp.query (.inr bq) >>= k) stF =
      ProbOracleComp.runWith (idealNetOracle (fvssCommitted n dealer F G g) C)
        (k (.inr (stF.onBackdoor dealer (fun s => s • g) bq).1))
        (stF.onBackdoor dealer (fun s => s • g) bq).2 := by
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr]
  simp only [fvssCommitted, fvss, StateT.run, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]

private theorem closeEval_exec_ideal_party {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (st : VSSSimState n F G params) (stF : VSSState n F) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inl (i, x))).run (st, stF)) =
      if i ∈ C then PMF.pure (none, (st, stF))
      else PMF.pure ((stF.onInput dealer i x).1, (st, (stF.onInput dealer i x).2)) := by
  erw [closeEval_execMachine_ideal_inl]
  split_ifs
  · rfl
  · simp only [fvssCommitted, fvss, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    rfl

private theorem closeEval_exec_ideal_pure {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {κ : ℕ} {C : Finset (Fin n)}
    {q : RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold)}
    {r : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)}
    {st st' : VSSSimState n F G params} {stF : VSSState n F}
    (hS : ((vssSim n dealer F G params g codec κ C).handle q).run st = pure (r, st')) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr q)).run (st, stF)) =
      PMF.pure (r, (st', stF)) := by
  erw [closeEval_execMachine_ideal_inr, hS, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

private theorem closeEval_exec_ideal_two_backdoor {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F) (bq₁ bq₂ : VSSBackQ n F)
    (res : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st = (do
      let _ ← ProbOracleComp.query (.inr bq₁)
      let _ ← ProbOracleComp.query (.inr bq₂)
      return res)) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      PMF.pure (res.1, (res.2,
        ((stF.onBackdoor dealer (fun s => s • g) bq₁).2.onBackdoor dealer
          (fun s => s • g) bq₂).2)) := by
  erw [closeEval_execMachine_ideal_inr, hS, runWith_fvss_backdoor, runWith_fvss_backdoor,
    ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

/-! #### 3A. Corrupt-dealer kernel (`dealer ∈ C`) -/

private theorem broadcast_onInput_preserves {n : ℕ} {M : Type} (sender i : Fin n)
    (x : BroadcastInput M) (s : BroadcastState n M) :
    let s' := (s.onInput sender i x).2
    s'.senderCorrupt = s.senderCorrupt ∧ s'.outcome = s.outcome ∧
      (∀ m, s.submitted = some m → s'.submitted = some m) := by
  cases x with
  | broadcast m => simp only [BroadcastState.onInput]; split_ifs <;> simp_all
  | poll => simp only [BroadcastState.onInput]; split_ifs <;> simp

private theorem broadcast_onBackdoor_preserves {n : ℕ} {M : Type} (q : BroadcastBackQ n M)
    (s : BroadcastState n M) :
    let s' := (s.onBackdoor q).2
    s'.senderCorrupt = s.senderCorrupt ∧ s'.submitted = s.submitted ∧
      (∀ v, s.outcome = some v → s'.outcome = some v) ∧
      ((!s.senderCorrupt → s.outcome = none ∨
          ∃ m, s.submitted = some m ∧ s.outcome = some (some m)) →
        !s'.senderCorrupt → s'.outcome = none ∨
          ∃ m, s'.submitted = some m ∧ s'.outcome = some (some m)) := by
  cases q with
  | poll => exact ⟨rfl, rfl, fun _ h => h, id⟩
  | finalize =>
    cases hm : s.submitted <;> (dsimp [BroadcastState.onBackdoor]; split_ifs) <;> simp_all
  | corruptBroadcast _ => dsimp [BroadcastState.onBackdoor]; split_ifs <;> simp_all
  | deliver _ => dsimp [BroadcastState.onBackdoor]; split_ifs <;> simp_all

private theorem broadcast_onInput_ne_submitted {n : ℕ} {M : Type} {sender i : Fin n}
    (hne : i ≠ sender) (x : BroadcastInput M) (s : BroadcastState n M) :
    (s.onInput sender i x).2.submitted = s.submitted := by
  cases x with
  | broadcast _ =>
    simp only [BroadcastState.onInput]
    split_ifs with h
    · exact False.elim (hne h.1)
    · rfl
  | poll => simp only [BroadcastState.onInput]; split_ifs <;> rfl

private theorem vssNet_onInput_broadcast_preserves {n : ℕ} {F G : Type} {t : ℕ}
    (dealer : Fin n) (codec : ShareCodec F) (i : Fin n) (x : VSSSubIn n F G t)
    (s : VSSNetState n F G t) :
    let s' := (s.onInput dealer codec i x).2
    s'.commitBcast.senderCorrupt = s.commitBcast.senderCorrupt ∧
      s'.commitBcast.outcome = s.commitBcast.outcome ∧
      (∀ m, s.commitBcast.submitted = some m → s'.commitBcast.submitted = some m) ∧
      (∀ j, (s'.complainBcast j).senderCorrupt = (s.complainBcast j).senderCorrupt ∧
        (s'.complainBcast j).outcome = (s.complainBcast j).outcome ∧
        (∀ b, (s.complainBcast j).submitted = some b → (s'.complainBcast j).submitted = some b)) ∧
      s'.resolveBcast.senderCorrupt = s.resolveBcast.senderCorrupt ∧
      s'.resolveBcast.outcome = s.resolveBcast.outcome ∧
      (∀ m, s.resolveBcast.submitted = some m → s'.resolveBcast.submitted = some m) := by
  cases x with
  | sendCommit C_vec =>
    have h := broadcast_onInput_preserves dealer i (.broadcast C_vec) s.commitBcast
    exact ⟨h.1, h.2.1, h.2.2, fun j => ⟨rfl, rfl, fun _ hj => hj⟩, rfl, rfl, fun _ hr => hr⟩
  | sendComplain b =>
    have h := broadcast_onInput_preserves i i (.broadcast b) (s.complainBcast i)
    refine ⟨rfl, rfl, fun _ hc => hc, fun j => ?_, rfl, rfl, fun _ hr => hr⟩
    rcases eq_or_ne j i with rfl | hji
    · simpa [VSSNetState.onInput] using h
    · simp [VSSNetState.onInput, Function.update_of_ne hji]
  | sendResolve m =>
    have h := broadcast_onInput_preserves dealer i (.broadcast m) s.resolveBcast
    exact ⟨rfl, rfl, fun _ hc => hc, fun j => ⟨rfl, rfl, fun _ hj => hj⟩, h.1, h.2.1, h.2.2⟩
  | sendOpen _ | pollCommit | pollComplain _ | pollResolve | pollOpen _ | recvShare =>
    exact ⟨rfl, rfl, fun _ hc => hc, fun j => ⟨rfl, rfl, fun _ hj => hj⟩, rfl, rfl, fun _ hr => hr⟩
  | sendShare _ _ | flushShare _ =>
    dsimp [VSSNetState.onInput]
    split_ifs <;> exact ⟨rfl, rfl, fun _ hc => hc, fun j => ⟨rfl, rfl, fun _ hj => hj⟩,
      rfl, rfl, fun _ hr => hr⟩

private theorem vssNet_onInput_ne_submitted {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C)
    (x : VSSSubIn n F G t) (s : VSSNetState n F G t) :
    (∀ j ∉ C, ((s.onInput dealer codec i x).2.complainBcast j).submitted =
      (s.complainBcast j).submitted) ∧
    (dealer ∉ C →
      (s.onInput dealer codec i x).2.commitBcast.submitted = s.commitBcast.submitted ∧
      (s.onInput dealer codec i x).2.resolveBcast.submitted = s.resolveBcast.submitted) := by
  have hneD : dealer ∉ C → i ≠ dealer := fun hd he => hd (he ▸ hi)
  cases x with
  | sendComplain b =>
    refine ⟨fun j hj => ?_, fun _ => ⟨rfl, rfl⟩⟩
    have hji : i ≠ j := fun h => hj (h ▸ hi)
    simp [VSSNetState.onInput, Function.update_of_ne hji.symm]
  | sendCommit _ =>
    exact ⟨fun _ _ => rfl, fun hd => ⟨broadcast_onInput_ne_submitted (hneD hd) _ _, rfl⟩⟩
  | sendResolve _ =>
    exact ⟨fun _ _ => rfl, fun hd => ⟨rfl, broadcast_onInput_ne_submitted (hneD hd) _ _⟩⟩
  | sendOpen _ | pollCommit | pollComplain _ | pollResolve | pollOpen _ | recvShare =>
    exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | sendShare _ _ | flushShare _ =>
    dsimp [VSSNetState.onInput]
    split_ifs <;> exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private def NetOutcomeMono {n : ℕ} {F G : Type} {t : ℕ} (s₁ s₂ : VSSNetState n F G t) : Prop :=
  (∀ v, s₁.commitBcast.outcome = some v → s₂.commitBcast.outcome = some v) ∧
  (∀ k v, (s₁.complainBcast k).outcome = some v → (s₂.complainBcast k).outcome = some v) ∧
  (∀ v, s₁.resolveBcast.outcome = some v → s₂.resolveBcast.outcome = some v)

private theorem netOutcomeMono_onInput {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (x : VSSSubIn n F G t) (s : VSSNetState n F G t) :
    NetOutcomeMono s (s.onInput dealer codec i x).2 := by
  obtain ⟨-, hco, -, hcb, -, hro, -⟩ := vssNet_onInput_broadcast_preserves dealer codec i x s
  exact ⟨fun v hv => hco ▸ hv, fun k v hk => (hcb k).2.1 ▸ hk, fun v hv => hro ▸ hv⟩

private theorem netOutcomeMono_stepRouted {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (q : RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t)) (s : VSSNetState n F G t) :
    NetOutcomeMono s (s.stepRouted dealer codec C q).2 := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · simpa [VSSNetState.stepRouted, routedPure_inl, hi] using
        netOutcomeMono_onInput dealer codec i x s
    · simp [VSSNetState.stepRouted, routedPure_inl, hi, NetOutcomeMono]
  · cases bq with
    | commitB q =>
      obtain ⟨-, -, hmo, -⟩ := broadcast_onBackdoor_preserves q s.commitBcast
      exact ⟨hmo, fun _ _ h => h, fun _ h => h⟩
    | complainB j q =>
      refine ⟨fun _ h => h, fun k v hk => ?_, fun _ h => h⟩
      rcases eq_or_ne k j with rfl | hkj
      · dsimp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
        rw [Function.update_self]
        obtain ⟨-, -, hmo, -⟩ := broadcast_onBackdoor_preserves q (s.complainBcast k)
        exact hmo v hk
      · simpa [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor,
          Function.update_of_ne hkj] using hk
    | resolveB q =>
      obtain ⟨-, -, hmo, -⟩ := broadcast_onBackdoor_preserves q s.resolveBcast
      exact ⟨fun _ h => h, fun _ _ h => h, hmo⟩
    | shareB _ _ | openB _ _ =>
      dsimp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩

private def netAborted {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (stN : VSSNetState n F G params.threshold) : Prop :=
  stN.commitBcast.outcome = some none ∨
    ∃ C_vec, stN.commitBcast.outcome = some (some C_vec) ∧
      (∃ k, (stN.complainBcast k).outcome = some (some true)) ∧
      (stN.resolveBcast.outcome = some none ∨
        ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
          (∀ k, (stN.complainBcast k).outcome.isSome) ∧
          ¬validResMap params g C_vec (fun k => (stN.complainBcast k).outcome.getD none) rm)

private def netCommitted {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (stN : VSSNetState n F G params.threshold) (C_vec : Fin (params.threshold + 1) → G) : Prop :=
  stN.commitBcast.outcome = some (some C_vec) ∧
    (∀ k, (stN.complainBcast k).outcome.isSome) ∧
    let compl := fun k => (stN.complainBcast k).outcome.getD none
    (¬hasComplaint compl ∨ ∃ rm, stN.resolveBcast.outcome = some (some rm) ∧
      validResMap params g C_vec compl rm = true)

private theorem netAborted_mono {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {s₁ s₂ : VSSNetState n F G params.threshold} (hm : NetOutcomeMono s₁ s₂)
    (h : netAborted params g s₁) : netAborted params g s₂ := by
  rcases h with h0 | ⟨C_vec, hC, ⟨k, hk⟩, hres⟩
  · exact Or.inl (hm.1 none h0)
  · refine Or.inr ⟨C_vec, hm.1 (some C_vec) hC, ⟨k, hm.2.1 k (some true) hk⟩, ?_⟩
    rcases hres with hr0 | ⟨rm, hrm, hks, hbad⟩
    · exact Or.inl (hm.2.2 none hr0)
    · refine Or.inr ⟨rm, hm.2.2 (some rm) hrm, fun j => ?_, ?_⟩
      · rcases Option.isSome_iff_exists.mp (hks j) with ⟨v, hv⟩; simp [hm.2.1 j v hv]
      · have hfn : (fun j => (s₂.complainBcast j).outcome.getD none) =
            fun j => (s₁.complainBcast j).outcome.getD none := funext fun j => by
          rcases Option.isSome_iff_exists.mp (hks j) with ⟨v, hv⟩; simp [hv, hm.2.1 j v hv]
        simpa [hfn] using hbad

private theorem netCommitted_mono {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {s₁ s₂ : VSSNetState n F G params.threshold} {C_vec : Fin (params.threshold + 1) → G}
    (hm : NetOutcomeMono s₁ s₂) (h : netCommitted params g s₁ C_vec) :
    netCommitted params g s₂ C_vec := by
  rcases h with ⟨hC, hks, hok⟩
  have hfn : (fun j => (s₂.complainBcast j).outcome.getD none) =
      fun j => (s₁.complainBcast j).outcome.getD none := funext fun j => by
    rcases Option.isSome_iff_exists.mp (hks j) with ⟨v, hv⟩; simp [hv, hm.2.1 j v hv]
  refine ⟨hm.1 (some C_vec) hC, fun j => ?_, ?_⟩
  · rcases Option.isSome_iff_exists.mp (hks j) with ⟨v, hv⟩; simp [hm.2.1 j v hv]
  · rw [hfn]
    rcases hok with hnc | ⟨rm, hrm, hval⟩
    · exact Or.inl hnc
    · exact Or.inr ⟨rm, hm.2.2 (some rm) hrm, hval⟩

private theorem not_netAborted_of_netCommitted {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {stN : VSSNetState n F G params.threshold} {C_vec : Fin (params.threshold + 1) → G}
    (hc : netCommitted params g stN C_vec) (ha : netAborted params g stN) : False := by
  rcases hc with ⟨hC, _, hok⟩
  rcases ha with h0 | ⟨C_vec', hC', ⟨k, hk⟩, hres⟩
  · simp [hC] at h0
  · have hEq : C_vec = C_vec' := by simpa [hC] using hC'
    subst hEq
    have hcomp : hasComplaint (fun j => (stN.complainBcast j).outcome.getD none) = true :=
      List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hk]⟩
    rcases hok with hnc | ⟨rm, hrm, hval⟩
    · exact hnc hcomp
    · rcases hres with hr0 | ⟨rm', hrm', _, hbad⟩
      · simp [hrm] at hr0
      · have hEqRm : rm = rm' := by simpa [hrm] using hrm'
        subst hEqRm
        exact hbad hval

private def HonestComplainBcastInv {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (params : Shamir.Params F (Fin n)) (g : G) (j : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) : Prop :=
  (stN.complainBcast j).senderCorrupt = false ∧
    ((stN.complainBcast j).outcome = none ∨
      ∃ b, (stN.complainBcast j).submitted = some b ∧
        (stN.complainBcast j).outcome = some (some b)) ∧
    (!stH.checked j →
      (stN.complainBcast j).submitted = none ∧ (stN.complainBcast j).outcome = none ∧
        stH.partyShare j = none) ∧
    ((stN.complainBcast j).submitted = some false →
      ∃ C_vec σ, stN.commitBcast.outcome = some (some C_vec) ∧
        stH.partyShare j = some σ ∧ Shamir.Feldman.verifyShare params g C_vec j σ)

private def vssProj {n : ℕ} {F G : Type} [Field F] (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (s : VSSSimState n F G params × VSSState n F) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  ({ s.1.hybrid with
      openReq := fun j => if j ∈ C then s.1.hybrid.openReq j else decide (j ∈ s.2.openReqs) },
    s.1.net)

private theorem vssProj_insert_openReq {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n)) (st : VSSSimState n F G params)
    (stF : VSSState n F) {i : Fin n} (hi : i ∉ C) :
    (({ (vssProj params C (st, stF)).1 with
          openReq := Function.update (vssProj params C (st, stF)).1.openReq i true },
        st.net) : VSSHybridState n F G params × VSSNetState n F G params.threshold) =
      vssProj params C
        (st, { stF with openReqs := insert i stF.openReqs, honestOpen := true }) := by
  dsimp only [vssProj]; congr 2; funext j
  by_cases hji : j = i
  · subst hji; simp [hi]
  · by_cases hjC : j ∈ C
    · simp [Function.update_of_ne hji, hjC]
    · simp [hjC, hji]

private theorem stepPartyCheckPure_openReq {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (openReq : Fin n → Bool) (stN : VSSNetState n F G params.threshold) :
    stepPartyCheckPure dealer params g codec i { stH with openReq := openReq } stN =
      ({ (stepPartyCheckPure dealer params g codec i stH stN).1 with openReq := openReq },
        (stepPartyCheckPure dealer params g codec i stH stN).2) := by
  dsimp only [stepPartyCheckPure]
  by_cases hchk : stH.checked i
  · simp [hchk]
  · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
    rcases (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try rfl
    rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
        .recvShare).1 with _ | ⟨_ | w | _ | _ | _⟩ <;> try rfl
    dsimp only
    cases hd : codec.dec w with
    | none => dsimp only
    | some σ => dsimp only; split_ifs <;> rfl

private theorem stepFinishDealPure_openReq {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (openReq : Fin n → Bool) (stN : VSSNetState n F G params.threshold) :
    stepFinishDealPure dealer params g codec i { stH with openReq := openReq } stN =
      ({ (stepFinishDealPure dealer params g codec i stH stN).1 with openReq := openReq },
        (stepFinishDealPure dealer params g codec i stH stN).2) := by
  dsimp only [stepFinishDealPure]
  by_cases hds : (stH.dealOut i).isSome
  · simp [hds]
  · simp only [hds, Bool.false_eq_true, ↓reduceIte]
    rcases (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try rfl
    cases pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
    | none => rfl
    | some compl =>
      by_cases hnc : (!hasComplaint compl) = true
      · simp [hnc]
      · simp only [hnc, Bool.false_eq_true, ↓reduceIte, finishDealOfReplies]
        rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
            .pollResolve).1 with _ | ⟨_ | _ | _ | ⟨_ | rm⟩ | _⟩ <;> try rfl
        by_cases hval : validResMap params g Cv compl rm <;> simp [hval]

private structure InvCorrupt {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (C : Finset (Fin n))
    (st : VSSSimState n F G params) (stF : VSSState n F) : Prop where
  corruptEq : stF.corrupt = C
  notSent : ¬st.hybrid.dealerSent
  notResolved : ¬st.hybrid.dealerResolved
  dealerInputNone : st.hybrid.dealerInput = none
  dealerRandNone : st.hybrid.dealerRand = none
  complainHonest : ∀ j ∉ C, HonestComplainBcastInv params g j st.hybrid st.net
  dealNone : ∀ j ∉ C, st.hybrid.dealOut j = none ↔ j ∉ stF.dealtDelivered
  dealAbort : (stF.dealOutcome = some none → netAborted params g st.net) ∧
    (∀ j ∉ C, st.hybrid.dealOut j = some false → stF.dealOutcome = some none)
  dealOk : (∀ v, stF.dealOutcome = some (some v) →
      ∃ C_vec, netCommitted params g st.net C_vec ∧ v • g = C_vec 0) ∧
    (∀ j ∉ C, st.hybrid.dealOut j = some true →
      ∃ C_vec v, st.hybrid.dealCommit j = some C_vec ∧ stF.dealOutcome = some (some v) ∧
        netCommitted params g st.net C_vec ∧ v • g = C_vec 0)
  openReqDealt : ∀ j, j ∈ stF.openReqs →
    (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered
  openReqHonest : (∃ j ∉ C, j ∈ stF.openReqs) → stF.honestOpen = true
  openOutSync : (∀ j ∉ C, st.hybrid.openOut j = none ↔ j ∉ stF.openDelivered) ∧
    (∀ j ∉ C, ∀ v, st.hybrid.openOut j = some v → stF.dealOutcome = some (some v))

private theorem invCorrupt_init {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (κ : ℕ)
    (C : Finset (Fin n)) :
    InvCorrupt params g C { net := VSSNetState.init n dealer F G params.threshold κ C }
      { corrupt := C } :=
  { corruptEq := rfl
    notSent := Bool.false_ne_true
    notResolved := Bool.false_ne_true
    dealerInputNone := rfl
    dealerRandNone := rfl
    complainHonest := fun j hj => by simp [HonestComplainBcastInv, VSSNetState.init, hj]
    dealNone := fun _ _ => by simp
    dealAbort := ⟨(fun h => by cases h), (fun _ _ h => by cases h)⟩
    dealOk := ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    openReqDealt := fun _ h => by simp at h
    openReqHonest := fun ⟨_, _, h⟩ => by simp at h
    openOutSync := ⟨fun _ _ => by simp, fun _ _ _ h => by cases h⟩ }

private theorem partyView_eq_of_sync {n : ℕ} {F G : Type} [Field F]
    {params : Shamir.Params F (Fin n)} {h : VSSHybridState n F G params} {stF : VSSState n F}
    {j : Fin n} (hoN : h.openOut j = none ↔ j ∉ stF.openDelivered)
    (hoS : ∀ v, h.openOut j = some v → stF.dealOutcome = some (some v))
    (hdN : h.dealOut j = none ↔ j ∉ stF.dealtDelivered)
    (hfalse : h.dealOut j = some false → stF.dealOutcome = some none)
    (htrue : h.dealOut j = some true → ∃ v, stF.dealOutcome = some (some v)) :
    h.partyView j = stF.partyView j := by
  dsimp only [VSSHybridState.partyView, VSSState.partyView]
  cases hoo : h.openOut j with
  | some v =>
    rw [hoS v hoo]
    simp [not_not.mp (hoN.not.mp (by simp [hoo]))]
  | none =>
    have hnot := hoN.mp hoo
    cases hd : h.dealOut j with
    | none =>
      have hnd := hdN.mp hd
      cases stF.dealOutcome with
      | none => rfl
      | some o => cases o <;> simp [hnot, hnd]
    | some b =>
      have hdd : j ∈ stF.dealtDelivered := not_not.mp (hdN.not.mp (by simp [hd]))
      cases b with
      | false => rw [hfalse hd]; simp [hdd]
      | true =>
        obtain ⟨v, hv⟩ := htrue hd
        rw [hv]; simp [hnot, hdd]

private theorem invCorrupt_partyView_eq {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {C : Finset (Fin n)} {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvCorrupt params g C st stF) {j : Fin n} (hj : j ∉ C) :
    st.hybrid.partyView j = stF.partyView j :=
  partyView_eq_of_sync (inv.openOutSync.1 j hj) (inv.openOutSync.2 j hj) (inv.dealNone j hj)
    (inv.dealAbort.2 j hj) fun hd =>
      let ⟨_, v, _, hv, _⟩ := inv.dealOk.2 j hj hd
      ⟨v, hv⟩

private theorem invCorrupt_openReq_iff {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {C : Finset (Fin n)} {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvCorrupt params g C st stF) {j : Fin n} (hj : j ∉ C) :
    st.hybrid.dealOut j = some true ↔
      (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered := by
  constructor
  · intro h
    obtain ⟨_, v, _, hv, _, _⟩ := inv.dealOk.2 j hj h
    exact ⟨⟨v, hv⟩, not_not.mp ((inv.dealNone j hj).not.mp (by simp [h]))⟩
  · rintro ⟨⟨v, hv⟩, hdd⟩
    cases h : st.hybrid.dealOut j with
    | none => exact False.elim (((inv.dealNone j hj).mp h) hdd)
    | some b => cases b with
      | false => have ha := inv.dealAbort.2 j hj h; rw [ha] at hv; cases hv
      | true => rfl

private theorem invCorrupt_openReq_false_of_dealOut_ne_true {n : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {C : Finset (Fin n)} {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvCorrupt params g C st stF) {j : Fin n} (hj : j ∉ C)
    (hne : st.hybrid.dealOut j ≠ some true) : j ∉ stF.openReqs :=
  fun hr => hne ((invCorrupt_openReq_iff inv hj).mpr (inv.openReqDealt j hr))

private theorem invCorrupt_of_netStep {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G} {C : Finset (Fin n)}
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF)
    {stH' : VSSHybridState n F G params} {stN' : VSSNetState n F G params.threshold}
    (hm : NetOutcomeMono st.net stN') (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH' stN')
    (hk : stH'.dealerSent = st.hybrid.dealerSent ∧ stH'.dealerResolved = st.hybrid.dealerResolved ∧
      stH'.dealerInput = st.hybrid.dealerInput ∧ stH'.dealerRand = st.hybrid.dealerRand ∧
      stH'.openOut = st.hybrid.openOut ∧ stH'.dealOut = st.hybrid.dealOut)
    (hdc : ∀ j ∉ C, st.hybrid.dealOut j = some true → stH'.dealCommit j = st.hybrid.dealCommit j) :
    InvCorrupt params g C { st with hybrid := stH', net := stN' } stF := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
  exact
    { corruptEq := inv.corruptEq
      notSent := h1 ▸ inv.notSent
      notResolved := h2 ▸ inv.notResolved
      dealerInputNone := h3.trans inv.dealerInputNone
      dealerRandNone := h4.trans inv.dealerRandNone
      complainHonest := hc
      dealNone := h6 ▸ inv.dealNone
      dealAbort := ⟨fun h => netAborted_mono hm (inv.dealAbort.1 h), h6 ▸ inv.dealAbort.2⟩
      dealOk := ⟨fun v hv =>
          let ⟨Cv, hnc, hvg⟩ := inv.dealOk.1 v hv
          ⟨Cv, netCommitted_mono hm hnc, hvg⟩,
        fun j hj hd =>
          let ⟨Cv, v, hdc', hdo, hnc, hvg⟩ := inv.dealOk.2 j hj (h6 ▸ hd)
          ⟨Cv, v, (hdc j hj (h6 ▸ hd)).trans hdc', hdo, netCommitted_mono hm hnc, hvg⟩⟩
      openReqDealt := inv.openReqDealt
      openReqHonest := inv.openReqHonest
      openOutSync := h5 ▸ inv.openOutSync }

private theorem step_of_pure_eq {n : ℕ} {dealer : Fin n} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {κ : ℕ} {C : Finset (Fin n)}
    (proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold)
    {q : Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold)}
    {st st' : VSSSimState n F G params} {stF stF' : VSSState n F}
    {r : execSpec n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) q}
    {Inv : VSSSimState n F G params → VSSState n F → Prop}
    (hL : Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      q).run (proj (st, stF))) = PMF.pure (r, proj (st', stF')))
    (hR : Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF)) =
      PMF.pure (r, (st', stF')))
    (hInv : Inv st' stF') :
    (PMF.pure (proj (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          q).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF))).bind
        (fun y => (PMF.pure (proj y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF))).support,
      Inv y.2.1 y.2.2 := by
  have hL' : Machine.closeEval (((corruptRouter C
      (vssProtocol n dealer F G params g codec κ C)).handle q).run
      (proj (st, stF))) =
      PMF.pure (r, (proj (st', stF') : (corruptRouter C
        (vssProtocol n dealer F G params g codec κ C)).State)) := hL
  have hR' : Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF)) =
      PMF.pure (r, ((st', stF') : (execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).State)) := hR
  refine ⟨?_, fun y hy => ?_⟩
  · rw [PMF.pure_bind]; erw [hL', hR', PMF.pure_bind]
    change PMF.pure (r, proj (st', stF')) =
      (PMF.pure (proj (st', stF'))).bind fun s₁ => PMF.pure (r, s₁)
    rw [PMF.pure_bind]
  · erw [hR', PMF.mem_support_pure_iff] at hy; subst hy; exact hInv

private theorem closeEval_exec_ideal_poll_ret {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F)
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params))
    (res : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st =
      ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status (fun s => s • g)))) = pure res) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      PMF.pure (res.1, res.2, stF) := by
  erw [closeEval_execMachine_ideal_inr, hS, runWith_fvss_backdoor]
  simp only [VSSState.onBackdoor]
  erw [hk, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

private theorem closeEval_exec_ideal_poll_backdoor {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F) (bq : VSSBackQ n F)
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params))
    (res : RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st =
      ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status (fun s => s • g)))) =
      (ProbOracleComp.query (.inr bq) >>= fun _ => pure res)) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      PMF.pure (res.1, res.2, (stF.onBackdoor dealer (fun s => s • g) bq).2) := by
  erw [closeEval_execMachine_ideal_inr, hS, runWith_fvss_backdoor]
  simp only [VSSState.onBackdoor]
  erw [hk, runWith_fvss_backdoor, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

private theorem honestComplainBcastInv_stepRouted {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold)
      (VSSNetBackQ n F G params.threshold))
    {stH : VSSHybridState n F G params} {stN : VSSNetState n F G params.threshold}
    {j : Fin n} (hj : j ∉ C) (h : HonestComplainBcastInv params g j stH stN) :
    HonestComplainBcastInv params g j stH (stN.stepRouted dealer codec C subQ).2 := by
  obtain ⟨hsc, hout, hbef, hsubF⟩ := h
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hsub := (vssNet_onInput_ne_submitted dealer codec hi x stN).1 j hj
      obtain ⟨-, hco, -, hcb, -⟩ := vssNet_onInput_broadcast_preserves dealer codec i x stN
      obtain ⟨hsc', hout', -⟩ := hcb j
      simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte]
      refine ⟨hsc' ▸ hsc, hout' ▸ hsub ▸ hout, fun hchk => ?_, fun hsf => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hbef hchk
        exact ⟨hsub ▸ h1, hout' ▸ h2, h3⟩
      · obtain ⟨Cv, σ, hCv, hps, hv⟩ := hsubF (hsub ▸ hsf)
        exact ⟨Cv, σ, hco ▸ hCv, hps, hv⟩
    · simpa [VSSNetState.stepRouted, routedPure_inl, hi] using ⟨hsc, hout, hbef, hsubF⟩
  · have hm := (netOutcomeMono_stepRouted dealer codec C (.inr bq) stN).1
    cases bq with
    | complainB k q =>
      rcases eq_or_ne k j with rfl | hkj
      · obtain ⟨hb1, hb2, -, hb4⟩ := broadcast_onBackdoor_preserves q (stN.complainBcast k)
        have hout' := hb4 (fun _ => hout) (by simp [hb1, hsc])
        dsimp only [HonestComplainBcastInv, VSSNetState.stepRouted, routedPure_inr,
          VSSNetState.onBackdoor]
        simp only [Function.update_self]
        refine ⟨hb1.trans hsc, hout', fun hchk => ?_, fun hsf => ?_⟩
        · obtain ⟨h1, h2, h3⟩ := hbef hchk
          refine ⟨hb2.trans h1, ?_, h3⟩
          rcases hout' with hnone | ⟨b, hsb, _⟩
          · exact hnone
          · simp [hb2.trans h1] at hsb
        · obtain ⟨Cv, σ, hCv, hps, hv⟩ := hsubF (hb2 ▸ hsf)
          exact ⟨Cv, σ, hm (some Cv) hCv, hps, hv⟩
      · dsimp only [HonestComplainBcastInv, VSSNetState.stepRouted, routedPure_inr,
          VSSNetState.onBackdoor]
        simp only [Function.update_of_ne hkj.symm]
        exact ⟨hsc, hout, hbef, fun hsf =>
          let ⟨Cv, σ, hCv, hps, hv⟩ := hsubF hsf; ⟨Cv, σ, hm (some Cv) hCv, hps, hv⟩⟩
    | commitB _ | shareB _ _ | resolveB _ | openB _ _ =>
      dsimp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact ⟨hsc, hout, hbef, fun hsf =>
        let ⟨Cv, σ, hCv, hps, hv⟩ := hsubF hsf; ⟨Cv, σ, hm (some Cv) hCv, hps, hv⟩⟩

private theorem invCorrupt_step_party_deal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (hne : i ≠ dealer) (m : F) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inl (i, .deal m))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, .deal m))).run
        (st, stF))).bind (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, .deal m))).run
        (st, stF))).support, InvCorrupt params g C y.2.1 y.2.2 := by
  have hst : stF.onInput dealer i (.deal m) = (none, stF) := by simp [VSSState.onInput, hne]
  exact step_of_pure_eq (vssProj params C)
    (by erw [closeEval_real_party]
        simp [hi, hne]; rfl)
    (by erw [closeEval_exec_ideal_party]
        simp [hi, hst]; rfl)
    inv

private theorem invCorrupt_step_party {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (i : Fin n)
    (x : VSSInput F) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inl (i, x))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, x))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, x))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  by_cases hi : i ∈ C
  · refine step_of_pure_eq (vssProj params C)
      (by erw [closeEval_real_party]
          simp [hi]; rfl)
      (by erw [closeEval_exec_ideal_party]
          simp [hi]; rfl) inv
  · have hne : i ≠ dealer := fun he => hi (he ▸ hd)
    cases x with
    | deal m =>
      exact invCorrupt_step_party_deal dealer params g codec κ C hi hne m inv
    | poll =>
      refine step_of_pure_eq (vssProj params C)
        (by erw [closeEval_real_party]
            simp only [hi, ↓reduceIte]
            change PMF.pure (st.hybrid.partyView i, vssProj params C (st, stF)) = _
            rw [invCorrupt_partyView_eq inv hi])
        (by erw [closeEval_exec_ideal_party]
            simp [hi, VSSState.onInput]; rfl)
        inv
    | openReq =>
      by_cases hdo : st.hybrid.dealOut i = some true
      · obtain ⟨⟨v, hv⟩, hdd⟩ := (invCorrupt_openReq_iff inv hi).mp hdo
        have hst : stF.onInput dealer i .openReq =
            (none, { stF with openReqs := insert i stF.openReqs, honestOpen := true }) := by
          simp [VSSState.onInput, hv, hdd, inv.corruptEq, hi]
        have hInv' : InvCorrupt params g C st
            { stF with openReqs := insert i stF.openReqs, honestOpen := true } :=
          { inv with
            openReqDealt := fun j hj => (Finset.mem_insert.mp hj).elim
              (fun h => h.symm ▸ ⟨⟨v, hv⟩, hdd⟩) (inv.openReqDealt j)
            openReqHonest := fun _ => rfl }
        refine step_of_pure_eq (vssProj params C)
          (by erw [closeEval_real_party]
              simp only [vssProj, hi, ↓reduceIte, hdo]
              exact congrArg (fun p => PMF.pure (none, p))
                (vssProj_insert_openReq params C st stF hi))
          (by erw [closeEval_exec_ideal_party]
              simp [hi, hst]; rfl)
          hInv'
      · have hnot : ¬((∃ v, stF.dealOutcome = some (some v)) ∧ i ∈ stF.dealtDelivered) :=
          fun h => hdo ((invCorrupt_openReq_iff inv hi).mpr h)
        have hst : stF.onInput dealer i .openReq = (none, stF) := by
          dsimp only [VSSState.onInput]
          rcases hdoF : stF.dealOutcome with _ | (_ | v)
          · rfl
          · rfl
          · simp [show i ∉ stF.dealtDelivered from fun hd' => hnot ⟨⟨v, hdoF⟩, hd'⟩]
        refine step_of_pure_eq (vssProj params C)
          (by erw [closeEval_real_party]
              simp [vssProj, hi, hdo]; rfl)
          (by erw [closeEval_exec_ideal_party]
              simp [hi, hst]; rfl) inv

private theorem honestComplainBcastInv_of_unchanged {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] {params : Shamir.Params F (Fin n)} {g : G} {j : Fin n}
    {stH stH' : VSSHybridState n F G params} {stN stN' : VSSNetState n F G params.threshold}
    (h : HonestComplainBcastInv params g j stH stN) (hc : stH'.checked j = stH.checked j)
    (hp : (stN.complainBcast j).outcome ≠ some (some true) →
      stH'.partyShare j = stH.partyShare j)
    (hcb : stN'.complainBcast j = stN.complainBcast j)
    (hcm : ∀ v, stN.commitBcast.outcome = some v → stN'.commitBcast.outcome = some v) :
    HonestComplainBcastInv params g j stH' stN' := by
  obtain ⟨hsc, hout, hbef, hsub⟩ := h
  refine ⟨hcb ▸ hsc, hcb ▸ hout, fun hchk => ?_, fun hsf => ?_⟩
  · obtain ⟨a, b, c⟩ := hbef (hc ▸ hchk)
    exact ⟨hcb ▸ a, hcb ▸ b, (hp (by simp [b])).trans c⟩
  · obtain ⟨Cv, σ, hCv, hps, hv⟩ := hsub (hcb ▸ hsf)
    refine ⟨Cv, σ, hcm (some Cv) hCv, (hp ?_).trans hps, hv⟩
    rcases hout with h0 | ⟨b, hsb, hb⟩
    · simp [h0]
    · have hsf' : (stN.complainBcast j).submitted = some false := hcb ▸ hsf
      obtain rfl := Option.some.inj (hsb.symm.trans hsf')
      simp [hb]

private theorem netOutcomeMono_trans {n : ℕ} {F G : Type} {t : ℕ}
    {s₁ s₂ s₃ : VSSNetState n F G t} (h₁₂ : NetOutcomeMono s₁ s₂) (h₂₃ : NetOutcomeMono s₂ s₃) :
    NetOutcomeMono s₁ s₃ :=
  ⟨fun v h => h₂₃.1 v (h₁₂.1 v h), fun k v h => h₂₃.2.1 k v (h₁₂.2.1 k v h),
    fun v h => h₂₃.2.2 v (h₁₂.2.2 v h)⟩

private theorem commitOut_delivered_outcome {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (s : VSSNetState n F G t) {Cv : Option (Fin (t + 1) → G)}
    (h : (s.onInput dealer codec i .pollCommit).1 = some (.commitOut (.delivered Cv))) :
    s.commitBcast.outcome = some Cv := by
  dsimp [VSSNetState.onInput, BroadcastState.onInput] at h
  split_ifs at h
  · cases hbo : s.commitBcast.outcome with
    | none => rw [hbo] at h; cases h
    | some o => rw [hbo] at h; cases h; rfl
  · cases h

private theorem stepPartyCheckPure_props {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) {C : Finset (Fin n)} (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold)
    (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH stN) :
    let p := stepPartyCheckPure dealer params g codec i stH stN
    (∃ c ps, p.1 = { stH with checked := c, partyShare := ps }) ∧ NetOutcomeMono stN p.2 ∧
      ∀ j ∉ C, HonestComplainBcastInv params g j p.1 p.2 := by
  dsimp only [stepPartyCheckPure]
  by_cases hchk : stH.checked i
  · simp only [hchk, ↓reduceIte]
    exact ⟨⟨_, _, rfl⟩, ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩, hc⟩
  simp only [hchk, Bool.false_eq_true, ↓reduceIte]
  have h12 := netOutcomeMono_trans (netOutcomeMono_onInput dealer codec i .pollCommit stN)
    (netOutcomeMono_onInput dealer codec i .recvShare _)
  have hnone : ∀ j ∉ C, HonestComplainBcastInv params g j stH
      ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i .recvShare).2 :=
    fun j hj => honestComplainBcastInv_of_unchanged (hc j hj) rfl (fun _ => rfl) rfl (fun _ => id)
  rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
      .recvShare).1 with _ | ⟨_ | w | _ | _ | _⟩ <;> try exact ⟨⟨_, _, rfl⟩, h12, hnone⟩
  have leaf (b : Bool) (ps : Fin n → Option F) (hps : ∀ j ≠ i, ps j = stH.partyShare j)
      (hb : b = false → ∃ σ, ps i = some σ ∧ Shamir.Feldman.verifyShare params g Cv i σ) :
      let s' := (((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
        .recvShare).2.onInput dealer codec i (.sendComplain b)).2
      let h' := { stH with checked := Function.update stH.checked i true, partyShare := ps }
      (∃ c ps', h' = { stH with checked := c, partyShare := ps' }) ∧ NetOutcomeMono stN s' ∧
        ∀ j ∉ C, HonestComplainBcastInv params g j h' s' := by
    refine ⟨⟨_, _, rfl⟩, netOutcomeMono_trans h12 (netOutcomeMono_onInput _ _ _ _ _),
      fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨hsc, -, hbef, -⟩ := hc j hj
      obtain ⟨h1, h2, -⟩ := hbef (by simp [hchk])
      simp only [HonestComplainBcastInv, VSSNetState.onInput, BroadcastState.onInput, Fin.isValue,
        h1, Option.isNone_none, h2, and_self, ↓reduceIte, hsc, Option.map_none,
        Function.update_self, Option.some.injEq, reduceCtorEq, and_false, exists_const, or_false,
        Bool.not_true, Bool.false_eq_true, true_and, false_and, imp_self, exists_and_left]
      exact fun hb0 =>
        let ⟨σ, hσ, hv⟩ := hb hb0
        ⟨Cv, commitOut_delivered_outcome _ _ _ _ hrc, σ, hσ, hv⟩
    · exact honestComplainBcastInv_of_unchanged (hc j hj) (by simp [Function.update_of_ne hji])
        (fun _ => hps j hji) (by simp [VSSNetState.onInput, Function.update_of_ne hji])
        (fun _ => id)
  dsimp only
  cases codec.dec w with
  | none => exact leaf true stH.partyShare (fun _ _ => rfl) nofun
  | some σ =>
    dsimp only
    split_ifs with hv
    · exact leaf false _ (fun j hji => Function.update_of_ne hji _ _) fun _ => ⟨σ, by simp, hv⟩
    · exact leaf true stH.partyShare (fun _ _ => rfl) nofun

private theorem invCorrupt_step_partyCheck {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl (.stepPartyCheck i))))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepPartyCheck i))))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepPartyCheck i))))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  have heq : ((vssSim n dealer F G params g codec κ C).handle
      (.inr (.inl (.stepPartyCheck i)))).run st =
      pure (.inr (.inl .ack), simStepPartyCheck dealer params g codec C i st) := rfl
  by_cases hi : i ∈ C
  · refine step_of_pure_eq (vssProj params C)
      (by erw [closeEval_real_stepPartyCheck]
          simp [hi]; rfl)
      (by rw [closeEval_exec_ideal_pure heq]
          simp [simStepPartyCheck, hi]; rfl) inv
  · by_cases hchk : st.hybrid.checked i
    · exact step_of_pure_eq (vssProj params C)
        (by erw [closeEval_real_stepPartyCheck]
            simp [hi, vssProj, stepPartyCheckPure, hchk]; rfl)
        (by rw [closeEval_exec_ideal_pure heq]
            simp [simStepPartyCheck, hi, hchk]; rfl)
        inv
    · obtain ⟨⟨c, ps, hp1⟩, hm, hc⟩ :=
        stepPartyCheckPure_props dealer params g codec i st.hybrid st.net inv.complainHonest
      have hInv' := invCorrupt_of_netStep inv hm hc (hp1 ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
        fun _ _ _ => hp1 ▸ rfl
      refine step_of_pure_eq (vssProj params C)
        (by erw [closeEval_real_stepPartyCheck]
            simp [hi, vssProj, stepPartyCheckPure_openReq, hp1]; rfl)
        (by rw [closeEval_exec_ideal_pure heq]
            simp [simStepPartyCheck, hi, hd, hchk]; rfl)
        hInv'

private theorem pollComplainMap_props {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n)
    {stN : VSSNetState n F G t} {compl : Fin n → Option Bool}
    (h : pollComplainMap i stN = some compl) :
    (∀ k, (stN.complainBcast k).outcome.isSome) ∧
      compl = fun k => (stN.complainBcast k).outcome.getD none := by
  dsimp only [pollComplainMap] at h
  split_ifs at h with ha
  · exact ⟨fun k => (ha k).2, (Option.some.inj h).symm⟩

private theorem resolveOut_delivered_outcome {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (s : VSSNetState n F G t) {rm? : Option (Fin n → Option F)}
    (h : (s.onInput dealer codec i .pollResolve).1 = some (.resolveOut (.delivered rm?))) :
    s.resolveBcast.outcome = some rm? := by
  dsimp [VSSNetState.onInput, BroadcastState.onInput] at h
  split_ifs at h
  · cases hbo : s.resolveBcast.outcome with
    | none => rw [hbo] at h; cases h
    | some o => rw [hbo] at h; cases h; rfl
  · cases h

private theorem stepFinishDealPure_fields {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    let p := stepFinishDealPure dealer params g codec i stH stN
    NetOutcomeMono stN p.2 ∧
    p.1.dealerSent = stH.dealerSent ∧ p.1.dealerResolved = stH.dealerResolved ∧
    p.1.dealerInput = stH.dealerInput ∧ p.1.dealerRand = stH.dealerRand ∧
    p.1.checked = stH.checked ∧ p.1.openReq = stH.openReq ∧ p.1.openSent = stH.openSent ∧
    p.1.openOut = stH.openOut ∧ (∀ j ≠ i, p.1.dealOut j = stH.dealOut j ∧
      p.1.dealCommit j = stH.dealCommit j ∧ p.1.partyShare j = stH.partyShare j) ∧
    (∀ j, p.2.complainBcast j = stN.complainBcast j) ∧
    (p.1.partyShare i ≠ stH.partyShare i → (stN.complainBcast i).outcome = some (some true)) := by
  dsimp only [stepFinishDealPure]
  split_ifs
  · exact ⟨⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun h => False.elim (h rfl)⟩
  · have h1 := netOutcomeMono_onInput dealer codec i .pollCommit stN
    have h12 := netOutcomeMono_trans h1
      (netOutcomeMono_onInput dealer codec i .pollResolve _)
    let noOp (s : VSSNetState n F G params.threshold) (hm : NetOutcomeMono stN s)
        (hcb : ∀ j, s.complainBcast j = stN.complainBcast j) :=
      (⟨hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, hcb,
        fun h => False.elim (h rfl)⟩ :
        NetOutcomeMono stN s ∧ stH.dealerSent = stH.dealerSent ∧
        stH.dealerResolved = stH.dealerResolved ∧ stH.dealerInput = stH.dealerInput ∧
        stH.dealerRand = stH.dealerRand ∧ stH.checked = stH.checked ∧ stH.openReq = stH.openReq ∧
        stH.openSent = stH.openSent ∧ stH.openOut = stH.openOut ∧
        (∀ j ≠ i, stH.dealOut j = stH.dealOut j ∧ stH.dealCommit j = stH.dealCommit j ∧
          stH.partyShare j = stH.partyShare j) ∧
        (∀ j, s.complainBcast j = stN.complainBcast j) ∧
        (stH.partyShare i ≠ stH.partyShare i → (stN.complainBcast i).outcome = some (some true)))
    rcases (stN.onInput dealer codec i .pollCommit).1 with
      _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> try exact noOp _ h1 (fun _ => rfl)
    · exact ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
        simp [Function.update_of_ne hji], fun _ => rfl, fun h => False.elim (h rfl)⟩
    · cases hpc' : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
      | none => exact noOp _ h1 (fun _ => rfl)
      | some compl =>
        dsimp only; split_ifs with hnc
        · exact ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
            simp [Function.update_of_ne hji], fun _ => rfl, fun h => False.elim (h rfl)⟩
        · obtain ⟨hks, hcompl⟩ := pollComplainMap_props i hpc'
          dsimp only [finishDealOfReplies]
          rcases ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
              .pollResolve).1 with _ | ⟨_ | _ | _ | ⟨_ | rm⟩ | _⟩ <;>
            try exact noOp _ h12 (fun _ => rfl)
          · exact ⟨h12, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
              simp [Function.update_of_ne hji], fun _ => rfl, fun h => False.elim (h rfl)⟩
          · dsimp only
            split_ifs with hval hct
            · refine ⟨h12, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => ?_,
                fun _ => rfl, fun _ => ?_⟩
              · simp [Function.update_of_ne hji]
              · rcases Option.isSome_iff_exists.mp (hks i) with ⟨v, hv⟩
                have hc' : (stN.complainBcast i).outcome.getD none = some true := by
                  rw [hcompl] at hct; simpa [VSSNetState.onInput] using hct
                dsimp [VSSNetState.onInput] at hv
                rw [hv, Option.getD_some] at hc'
                exact hv.trans (congrArg some hc')
            · refine ⟨h12, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => ?_,
                fun _ => rfl, fun h => ?_⟩
              · simp [Function.update_of_ne hji]
              · simp at h
            · exact ⟨h12, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hji => by
                simp [Function.update_of_ne hji], fun _ => rfl, fun h => False.elim (h rfl)⟩

private theorem verifyShare_honestShareAtDeal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) {i : Fin n} {stH : VSSHybridState n F G params}
    {stN : VSSNetState n F G params.threshold} {Cv : Fin (params.threshold + 1) → G}
    {compl : Fin n → Option Bool} (hCv : stN.commitBcast.outcome = some (some Cv))
    (_hrc : (stN.onInput dealer codec i .pollCommit).1 = some (.commitOut (.delivered (some Cv))))
    (hpc : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 = some compl)
    (hres : ¬hasComplaint compl ∨
      ∃ rm, ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i .pollResolve).1 =
        some (.resolveOut (.delivered (some rm))) ∧ validResMap params g Cv compl rm = true)
    {k : Fin n} (hk : HonestComplainBcastInv params g k stH stN) :
    Shamir.Feldman.verifyShare params g Cv k
      (honestShareAtDeal dealer params codec i stH stN k) := by
  obtain ⟨hks, hcompl⟩ := pollComplainMap_props i hpc
  obtain ⟨-, hout, -, hsub⟩ := hk
  rcases hout with h0 | ⟨b, hsb, hb⟩
  · exact False.elim (by have hs := hks k; simp [VSSNetState.onInput, h0] at hs)
  · have hck : compl k = some b := by simp [hcompl, VSSNetState.onInput, hb]
    dsimp only [honestShareAtDeal]; rw [hpc, Option.getD_some, hck]
    cases b
    · obtain ⟨Cv', σ, hCv', hps, hver⟩ := hsub hsb
      have hEq : Cv = Cv' := by simpa [hCv] using hCv'
      subst hEq
      simpa [hps] using hver
    · have hhas : hasComplaint compl = true :=
        List.any_eq_true.mpr ⟨k, List.mem_finRange k, by simp [hck]⟩
      obtain ⟨rm, hrr, hval⟩ := hres.resolve_left (not_not.mpr hhas)
      have hkval := (List.all_eq_true.mp hval) k (List.mem_finRange k)
      cases hrm : rm k <;> simp_all

private theorem stepFinishDealPure_true_committed_aux {n : ℕ} (dealer : Fin n) {F G : Type}
    [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) {C : Finset (Fin n)} (hSum : params.threshold + C.card < n)
    {i : Fin n} {stH : VSSHybridState n F G params} {stN : VSSNetState n F G params.threshold}
    {Cv : Fin (params.threshold + 1) → G} {compl : Fin n → Option Bool}
    (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH stN)
    (hCv : stN.commitBcast.outcome = some (some Cv))
    (hrc : (stN.onInput dealer codec i .pollCommit).1 = some (.commitOut (.delivered (some Cv))))
    (hpc : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 = some compl)
    (hres : ¬hasComplaint compl ∨
      ∃ rm, ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i .pollResolve).1 =
        some (.resolveOut (.delivered (some rm))) ∧ validResMap params g Cv compl rm = true) :
    (extractCorruptSecret dealer params codec C i stH stN) • g = Cv 0 := by
  have hauth : Shamir.authorized params (Finset.univ \ C) := by
    rw [Shamir.authorized, Finset.card_sdiff]
    simp [Finset.subset_univ]
    omega
  exact Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params g Cv hauth _ fun k =>
    verifyShare_honestShareAtDeal dealer params g codec hCv hrc hpc hres
      (hc k.val (Finset.mem_sdiff.mp k.property).2)

private theorem stepFinishDealPure_some {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) {C : Finset (Fin n)} (hSum : params.threshold + C.card < n) {i : Fin n}
    {stH : VSSHybridState n F G params} {stN : VSSNetState n F G params.threshold}
    (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH stN) (hdn : stH.dealOut i = none)
    {b : Bool} (hb : (stepFinishDealPure dealer params g codec i stH stN).1.dealOut i = some b) :
    let p := stepFinishDealPure dealer params g codec i stH stN
    (b = false → netAborted params g p.2) ∧
      (b = true → ∃ Cv, p.1.dealCommit i = some Cv ∧ netCommitted params g p.2 Cv ∧
        (extractCorruptSecret dealer params codec C i stH stN) • g = Cv 0) := by
  dsimp only [stepFinishDealPure] at hb ⊢
  simp only [hdn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
    _ | ⟨⟨_ | ⟨Cv⟩⟩ | _ | _ | _ | _⟩ <;> simp only [hrc] at hb ⊢ <;> try (simp [hdn] at hb; done)
  · simp only [Function.update_self, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ => Or.inl (commitOut_delivered_outcome dealer codec i stN hrc), nofun⟩
  cases hpc : pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
  | none => simp [hpc, hdn] at hb
  | some compl =>
    have hCv := commitOut_delivered_outcome dealer codec i stN hrc
    have aux := stepFinishDealPure_true_committed_aux dealer params g codec hSum hc hCv hrc hpc
    obtain ⟨hks, rfl⟩ := pollComplainMap_props i hpc
    simp only [hpc] at hb ⊢
    split_ifs at hb ⊢ with hnc
    · simp only [Function.update_self, Option.some.injEq] at hb
      subst hb
      have hno : ¬hasComplaint (fun k => ((stN.onInput dealer codec i
          .pollCommit).2.complainBcast k).outcome.getD none) := by simpa using hnc
      exact ⟨nofun, fun _ => ⟨Cv, by simp, ⟨hCv, hks, Or.inl hno⟩, aux (Or.inl hno)⟩⟩
    have hc' : hasComplaint (fun k => ((stN.onInput dealer codec i
        .pollCommit).2.complainBcast k).outcome.getD none) = true := by simpa using hnc
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hc'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hks k)
    dsimp [VSSNetState.onInput] at hv hk
    rw [hv, Option.getD_some, beq_iff_eq] at hk
    have hcomp : ∃ k, (stN.complainBcast k).outcome = some (some true) := ⟨k, hk ▸ hv⟩
    dsimp only [finishDealOfReplies] at hb ⊢
    rcases hrr : ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
        .pollResolve).1 with _ | ⟨_ | _ | _ | ⟨⟨_ | rm⟩⟩ | _⟩ <;>
      simp only [hrr] at hb ⊢ <;> try (simp [hdn] at hb; done)
    · simp only [Function.update_self, Option.some.injEq] at hb
      subst hb
      exact ⟨fun _ => Or.inr ⟨Cv, hCv, hcomp,
        Or.inl (resolveOut_delivered_outcome dealer codec i _ hrr)⟩, nofun⟩
    have hres := resolveOut_delivered_outcome dealer codec i _ hrr
    by_cases hval : validResMap params g Cv (fun k => ((stN.onInput dealer codec i
        .pollCommit).2.complainBcast k).outcome.getD none) rm = true
    · simp only [hval, ↓reduceIte, Function.update_self, Option.some.injEq] at hb ⊢
      subst hb
      exact ⟨nofun, fun _ => ⟨Cv, by simp, ⟨hCv, hks, Or.inr ⟨rm, hres, hval⟩⟩,
        aux (Or.inr ⟨rm, hrr, hval⟩)⟩⟩
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, Function.update_self,
        Option.some.injEq] at hb
      subst hb
      exact ⟨fun _ => Or.inr ⟨Cv, hCv, hcomp, Or.inr ⟨rm, hres, hks,
        by simpa [VSSNetState.onInput] using hval⟩⟩, nofun⟩

private theorem invCorrupt_of_deliverDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G} {C : Finset (Fin n)}
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF)
    {stH' : VSSHybridState n F G params} {stN' : VSSNetState n F G params.threshold}
    (hm : NetOutcomeMono st.net stN') (hc : ∀ j ∉ C, HonestComplainBcastInv params g j stH' stN')
    (hk : stH'.dealerSent = st.hybrid.dealerSent ∧ stH'.dealerResolved = st.hybrid.dealerResolved ∧
      stH'.dealerInput = st.hybrid.dealerInput ∧ stH'.dealerRand = st.hybrid.dealerRand ∧
      stH'.openOut = st.hybrid.openOut)
    {i : Fin n} (hoth : ∀ j ≠ i, stH'.dealOut j = st.hybrid.dealOut j ∧
      stH'.dealCommit j = st.hybrid.dealCommit j ∧ stH'.partyShare j = st.hybrid.partyShare j)
    {b : Bool} (hp : stH'.dealOut i = some b) (val : F) (hab : b = false → netAborted params g stN')
    (hcom : b = true → ∃ Cv, stH'.dealCommit i = some Cv ∧ netCommitted params g stN' Cv ∧
      val • g = Cv 0) :
    InvCorrupt params g C { st with hybrid := stH', net := stN' } { stF with
      dealOutcome := some (stF.dealOutcome.getD (if b then some val else none)),
      dealtDelivered := insert i stF.dealtDelivered } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  generalize ho : stF.dealOutcome.getD (if b then some val else none) = o
  have hold : ∀ x, stF.dealOutcome = some x → x = o := fun x h => by
    rw [← ho, h, Option.getD_some]
  have hG : (o = none → netAborted params g stN') ∧
      ∀ v, o = some v → ∃ Cv, netCommitted params g stN' Cv ∧ v • g = Cv 0 := by
    rcases hdo : stF.dealOutcome with _ | _ | v₀
    · cases b <;> simp only [hdo, Option.getD_none, Bool.false_eq_true, ↓reduceIte] at ho <;>
        subst ho
      · exact ⟨fun _ => hab rfl, nofun⟩
      · obtain ⟨Cv, -, hnc, hv⟩ := hcom rfl
        exact ⟨nofun, fun v h => ⟨Cv, hnc, Option.some.inj h ▸ hv⟩⟩
    · rw [← hold _ hdo]
      exact ⟨fun _ => netAborted_mono hm (inv.dealAbort.1 hdo), nofun⟩
    · obtain ⟨Cv, hnc, hv⟩ := inv.dealOk.1 v₀ hdo
      rw [← hold _ hdo]
      exact ⟨nofun, fun v h => ⟨Cv, netCommitted_mono hm hnc, Option.some.inj h ▸ hv⟩⟩
  have hb0 : b = false → o = none := fun hb => by
    cases o with
    | none => rfl
    | some v =>
      obtain ⟨Cv, hnc, -⟩ := hG.2 v rfl
      exact (not_netAborted_of_netCommitted hnc (hab hb)).elim
  have hb1 : b = true → ∃ Cv v, stH'.dealCommit i = some Cv ∧ o = some v ∧
      netCommitted params g stN' Cv ∧ v • g = Cv 0 := fun hb => by
    obtain ⟨Cv, hdc, hnc, -⟩ := hcom hb
    cases o with
    | none => exact (not_netAborted_of_netCommitted hnc (hG.1 rfl)).elim
    | some v =>
      obtain ⟨Cv', hnc', hv⟩ := hG.2 v rfl
      obtain rfl : Cv = Cv' := by simpa [hnc.1] using hnc'.1
      exact ⟨Cv, v, hdc, rfl, hnc, hv⟩
  exact
    { corruptEq := inv.corruptEq
      notSent := h1 ▸ inv.notSent
      notResolved := h2 ▸ inv.notResolved
      dealerInputNone := h3.trans inv.dealerInputNone
      dealerRandNone := h4.trans inv.dealerRandNone
      complainHonest := hc
      dealNone := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp [hp]
        · simp [(hoth j hji).1, hji, inv.dealNone j hj]
      dealAbort := ⟨fun h => hG.1 (Option.some.inj h), fun j hj h => congrArg some <| by
        rcases eq_or_ne j i with rfl | hji
        · exact hb0 (by simpa [hp] using h)
        · exact (hold _ (inv.dealAbort.2 j hj ((hoth j hji).1 ▸ h))).symm⟩
      dealOk := ⟨fun v h => hG.2 v (Option.some.inj h), fun j hj h => by
        rcases eq_or_ne j i with rfl | hji
        · obtain ⟨Cv, v, hdc, hv, hnc, hvg⟩ := hb1 (by simpa [hp] using h)
          exact ⟨Cv, v, hdc, congrArg some hv, hnc, hvg⟩
        · obtain ⟨Cv, v, hdc, hv, hnc, hvg⟩ := inv.dealOk.2 j hj ((hoth j hji).1 ▸ h)
          exact ⟨Cv, v, (hoth j hji).2.1.trans hdc, congrArg some (hold _ hv).symm,
            netCommitted_mono hm hnc, hvg⟩⟩
      openReqDealt := fun j hj =>
        let ⟨⟨v, hv⟩, hdd⟩ := inv.openReqDealt j hj
        ⟨⟨v, congrArg some (hold _ hv).symm⟩, Finset.mem_insert_of_mem hdd⟩
      openReqHonest := inv.openReqHonest
      openOutSync := ⟨fun j hj => h5 ▸ inv.openOutSync.1 j hj,
        fun j hj v h => congrArg some (hold _ (inv.openOutSync.2 j hj v (h5 ▸ h))).symm⟩ }

private theorem invCorrupt_step_finishDeal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C)
    (hSum : params.threshold + C.card < n) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl (.stepFinishDeal i))))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepFinishDeal i))))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepFinishDeal i))))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  by_cases hskip : (decide (i ∈ C) || (st.hybrid.dealOut i).isSome) = true
  · refine step_of_pure_eq (vssProj params C) ?_ (closeEval_exec_ideal_pure (r := .inr (.inl .ack))
      (by simp [vssSim, simStepFinishDeal, StateT.run, hskip])) inv
    erw [closeEval_real_stepFinishDeal]
    by_cases hi : i ∈ C
    · simp only [hi]
      rfl
    · simp only [hi, vssProj, stepFinishDealPure, show (st.hybrid.dealOut i).isSome = true from by
        simpa [hi] using hskip, ↓reduceIte]
      rfl
  have hi : i ∉ C := fun h => by simp [h] at hskip
  have hdn : st.hybrid.dealOut i = none := by simpa [hi, Option.isSome_iff_ne_none] using hskip
  let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
  obtain ⟨hm, h1, h2, h3, h4, hchk, hor, -, hoo, hoth, hcb, hps⟩ :=
    stepFinishDealPure_fields dealer params g codec i st.hybrid st.net
  have hc : ∀ j ∉ C, HonestComplainBcastInv params g j p.1 p.2 := fun j hj =>
    honestComplainBcastInv_of_unchanged (inv.complainHonest j hj) (congrFun hchk j)
      (fun ho => by
        rcases eq_or_ne j i with rfl | hji
        · exact not_not.mp fun hne => ho (hps hne)
        · exact (hoth j hji).2.2)
      (hcb j) hm.1
  cases hp : p.1.dealOut i with
  | none =>
    refine step_of_pure_eq (vssProj params C)
      (by erw [closeEval_real_stepFinishDeal]
          simp only [hi, vssProj, stepFinishDealPure_openReq, p, hor]
          rfl)
      (closeEval_exec_ideal_pure (by simp [vssSim, simStepFinishDeal, StateT.run, hskip, p, hp]))
      (invCorrupt_of_netStep inv hm hc ⟨h1, h2, h3, h4, hoo, funext fun j => ?_⟩ fun j _ hj => ?_)
    · rcases eq_or_ne j i with rfl | hji
      · exact hp.trans hdn.symm
      · exact (hoth j hji).1
    · refine (hoth j fun h => ?_).2.1
      simp [h, hdn] at hj
  | some b =>
    have hstF (w : Option F) :
        ((stF.onBackdoor dealer (fun s => s • g) (.corruptDeal w)).2.onBackdoor dealer
          (fun s => s • g) (.deliverDeal i)).2 = { stF with
          dealOutcome := some (stF.dealOutcome.getD w),
          dealtDelivered := insert i stF.dealtDelivered } := by
      cases hdo : stF.dealOutcome <;> simp [VSSState.onBackdoor, inv.corruptEq, hd, hdo]
    have hS : ((vssSim n dealer F G params g codec κ C).handle
        (.inr (.inl (.stepFinishDeal i)))).run st =
        (do let _ ← ProbOracleComp.query (.inr (VSSBackQ.corruptDeal (if b then
              some (extractCorruptSecret dealer params codec C i st.hybrid st.net) else none)))
            let _ ← ProbOracleComp.query (.inr (VSSBackQ.deliverDeal i))
            return (.inr (.inl .ack), { st with hybrid := p.1, net := p.2 })) := by
      cases b <;> simp [vssSim, simStepFinishDeal, StateT.run, hskip, hd, p, hp]
    refine step_of_pure_eq (vssProj params C) ?_
      (closeEval_exec_ideal_two_backdoor dealer params g codec κ C _ st stF _ _ _ hS) ?_
    · erw [closeEval_real_stepFinishDeal]
      simp only [hi, vssProj, stepFinishDealPure_openReq, p, hor, hstF]
      rfl
    rw [hstF]
    cases b
    · exact invCorrupt_of_deliverDeal inv hm hc ⟨h1, h2, h3, h4, hoo⟩ hoth hp _
        (stepFinishDealPure_some dealer params g codec hSum inv.complainHonest hdn hp).1 nofun
    · exact invCorrupt_of_deliverDeal inv hm hc ⟨h1, h2, h3, h4, hoo⟩ hoth hp _ nofun
        (stepFinishDealPure_some dealer params g codec hSum inv.complainHonest hdn hp).2

private theorem invCorrupt_step_open {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl (.stepOpen i))))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepOpen i))))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepOpen i))))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  by_cases hskip : (decide (i ∈ C) || st.hybrid.openSent i ||
      st.hybrid.dealOut i != some true) = true
  · refine step_of_pure_eq (vssProj params C) ?_ (closeEval_exec_ideal_pure (r := .inr (.inl .ack))
      (by simp [vssSim, simStepOpen, StateT.run, hskip])) inv
    erw [closeEval_real_stepOpen]
    by_cases hi : i ∈ C
    · simp only [hi]
      rfl
    · simp only [hi, decide_false, Bool.false_or] at hskip
      rcases Bool.or_eq_true_iff.mp hskip with hos | hdn
      · simp [hi, vssProj, stepOpenPure, hos]; rfl
      · have hor := invCorrupt_openReq_false_of_dealOut_ne_true inv hi (by simpa using hdn)
        simp [hi, vssProj, stepOpenPure, hor]; rfl
  · have hi : i ∉ C := fun h => by simp [h] at hskip
    have hs : (decide (i ∈ C) || st.hybrid.openSent i || st.hybrid.dealOut i != some true) =
        false := Bool.eq_false_iff.mpr hskip
    have hos : st.hybrid.openSent i = false := by
      by_contra h
      simp [Bool.eq_true_of_not_eq_false h] at hskip
    have hdo : st.hybrid.dealOut i = some true := by
      by_contra h
      simp [hi, hos, h] at hskip
    let k := simOpenCont dealer params codec C i st
    have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl (.stepOpen i)))).run
        st = ProbOracleComp.query (.inr .poll) >>= k := by
      simp [vssSim, simStepOpen, StateT.run, hs, k]
    by_cases hmem : i ∈ stF.openReqs
    · cases hps : st.hybrid.partyShare i with
      | none =>
        refine step_of_pure_eq (vssProj params C)
          (by erw [closeEval_real_stepOpen]
              simp [hi, vssProj, stepOpenPure, hmem, hos, hdo, hps]; rfl)
          (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
            (.inr (.inl .ack), st) hS (by simp [k, simOpenCont, VSSState.status, hmem, hd, hps]))
            inv
      | some σ =>
        let st' : VSSSimState n F G params :=
          { st with
              hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true }
              net := (st.net.onInput dealer codec i (.sendOpen σ)).2 }
        have hInv' : InvCorrupt params g C st' stF :=
          { inv with
            complainHonest := fun j hj => honestComplainBcastInv_of_unchanged
              (inv.complainHonest j hj) rfl (fun _ => rfl) rfl (fun _ => id) }
        exact step_of_pure_eq (vssProj params C)
          (by erw [closeEval_real_stepOpen]
              simp [hi, vssProj, stepOpenPure, hmem, hos, hdo, hps, st']; rfl)
          (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
            (.inr (.inl .ack), st') hS
            (by simp [k, simOpenCont, VSSState.status, hmem, hps, hd, st'])) hInv'
    · exact step_of_pure_eq (vssProj params C)
        (by erw [closeEval_real_stepOpen]
            simp [hi, vssProj, stepOpenPure, hmem]; rfl)
        (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
          (.inr (.inl .ack), st) hS (by simp [k, simOpenCont, VSSState.status, hmem])) inv

private theorem openOutSync_deliverOpen {n : ℕ} {F : Type} (C : Finset (Fin n))
    (openOut : Fin n → Option F) (stF : VSSState n F) {i : Fin n} {w v : F} (hw : w = v)
    (hv : stF.dealOutcome = some (some v))
    (h : (∀ j ∉ C, openOut j = none ↔ j ∉ stF.openDelivered) ∧
      (∀ j ∉ C, ∀ u, openOut j = some u → stF.dealOutcome = some (some u))) :
    (∀ j ∉ C, Function.update openOut i (some w) j = none ↔
        j ∉ insert i stF.openDelivered) ∧
      (∀ j ∉ C, ∀ u, Function.update openOut i (some w) j = some u →
        ({ stF with openDelivered := insert i stF.openDelivered } : VSSState n F).dealOutcome =
          some (some u)) :=
  ⟨fun j hj => by
      rcases eq_or_ne j i with rfl | hji <;> simp [Function.update_of_ne, *, h.1 j hj],
    fun j hj u hu => by
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self, Option.some.injEq] at hu
        subst hu
        subst hw
        exact hv
      · exact h.2 j hj u (by simpa [Function.update_of_ne hji] using hu)⟩

private theorem invCorrupt_step_finishOpen_skip {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF)
    (hskip : (decide (i ∈ C) || (st.hybrid.openOut i).isSome) = true) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl (.stepFinishOpen i))))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepFinishOpen i))))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepFinishOpen i))))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  refine step_of_pure_eq (vssProj params C) ?_ (closeEval_exec_ideal_pure (r := .inr (.inl .ack))
    (by simp [vssSim, simStepFinishOpen, StateT.run, hskip])) inv
  erw [closeEval_real_stepFinishOpen]
  by_cases hi : i ∈ C
  · simp [hi]; rfl
  · simp only [hi, vssProj, stepFinishOpenPure,
      show (st.hybrid.openOut i).isSome = true from by simpa [hi] using hskip,
      Bool.or_true, ↓reduceIte]
    rfl

private theorem invCorrupt_step_finishOpen {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF)
    (hg : g ≠ 0) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl (.stepFinishOpen i))))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepFinishOpen i))))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl (.stepFinishOpen i))))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  by_cases hskip : (decide (i ∈ C) || (st.hybrid.openOut i).isSome) = true
  · exact invCorrupt_step_finishOpen_skip dealer params g codec κ C i inv hskip
  · have hi : i ∉ C := fun h => by simp [h] at hskip
    have hs := Bool.eq_false_iff.mpr hskip
    have hon : (st.hybrid.openOut i).isSome = false := by simpa [hi] using hskip
    by_cases hdo : st.hybrid.dealOut i = some true
    · obtain ⟨Cv, v, hdc, hv, _, hvCv⟩ := inv.dealOk.2 i hi hdo
      let k := simFinishOpenCont params g i Cv st
      have hS : ((vssSim n dealer F G params g codec κ C).handle
          (.inr (.inl (.stepFinishOpen i)))).run st = ProbOracleComp.query (.inr .poll) >>= k := by
        simp [vssSim, simStepFinishOpen, StateT.run, hs, hdo, hdc, k]
      by_cases hmem : i ∈ stF.openReqs
      · cases hrec : reconstructFromOpens params g Cv (pollOpenMap i st.net) with
        | none =>
          exact step_of_pure_eq (vssProj params C)
            (by erw [closeEval_real_stepFinishOpen]
                simp only [hi, vssProj, stepFinishOpenPure, hmem, hon, hdo, hdc, hrec]; rfl)
            (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepFinishOpen i)
              st stF k (.inr (.inl .ack), st) hS (by
                simp [k, simFinishOpenCont, VSSState.status, hrec])) inv
        | some w =>
          have hstF : (stF.onBackdoor dealer (fun s => s • g) (.deliverOpen i)).2 =
              { stF with openDelivered := insert i stF.openDelivered } := by
            simp [VSSState.onBackdoor, hv, inv.openReqHonest ⟨i, hi, hmem⟩,
              not_not.mp ((inv.dealNone i hi).not.mp (by simp [hdo])), hmem]
          let st' : VSSSimState n F G params := { st with
            hybrid := { st.hybrid with openOut := Function.update st.hybrid.openOut i (some w) } }
          exact step_of_pure_eq (vssProj params C) (by
            erw [closeEval_real_stepFinishOpen]
            simp [hi, vssProj, stepFinishOpenPure, hmem, hon, hdo, hdc, hrec]; rfl) (by
            rw [← hstF]
            exact closeEval_exec_ideal_poll_backdoor dealer params g codec κ C (.stepFinishOpen i)
              st stF (.deliverOpen i) k (.inr (.inl .ack), st') hS
              (by simp [k, simFinishOpenCont, VSSState.status, hmem, hrec, st'])) ({ inv with
            openOutSync := openOutSync_deliverOpen C st.hybrid.openOut stF ((smul_left_inj hg).mp
              ((reconstructFromOpens_smul_eq params g Cv _ hrec).trans hvCv.symm)) hv
              inv.openOutSync } :
            InvCorrupt params g C st' { stF with openDelivered := insert i stF.openDelivered })
      · exact step_of_pure_eq (vssProj params C)
          (by erw [closeEval_real_stepFinishOpen]
              simp only [hi, vssProj, stepFinishOpenPure, hmem]; rfl)
          (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepFinishOpen i) st stF
            k (.inr (.inl .ack), st) hS (by simp [k, simFinishOpenCont, VSSState.status, hmem]))
          inv
    · have hor := invCorrupt_openReq_false_of_dealOut_ne_true inv hi hdo
      exact step_of_pure_eq (vssProj params C) (by
          erw [closeEval_real_stepFinishOpen]
          simp only [hi, vssProj, stepFinishOpenPure, hor]; rfl)
        (closeEval_exec_ideal_pure (by
          rcases hdo' : st.hybrid.dealOut i with _ | b
          · simp [vssSim, simStepFinishOpen, StateT.run, hs, hdo']
          · cases b <;> first | exact False.elim (hdo hdo') |
              simp [vssSim, simStepFinishOpen, StateT.run, hs, hdo'])) inv

private theorem invCorrupt_step_dealer_noop {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl .stepDealer)))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealer)))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealer)))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  have heq : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl .stepDealer))).run st =
      pure (.inr (.inl .ack), st) := by
    dsimp only [vssSim, simStepDealer, StateT.run]; simp [hd]
  exact step_of_pure_eq (vssProj params C) (by erw [closeEval_real_stepDealer]; simp [hd]; rfl)
    (closeEval_exec_ideal_pure heq) inv

private theorem invCorrupt_step_dealerResolve_noop {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C)
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl .stepDealerResolve)))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealerResolve)))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealerResolve)))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  have heq : ((vssSim n dealer F G params g codec κ C).handle
      (.inr (.inl .stepDealerResolve))).run st = pure (.inr (.inl .ack), st) := by
    dsimp only [vssSim, simStepDealerResolve, StateT.run]; simp [hd]
  exact step_of_pure_eq (vssProj params C)
      (by erw [closeEval_real_stepDealerResolve]; simp [hd]; rfl)
    (closeEval_exec_ideal_pure heq) inv

private theorem invCorrupt_step_subNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold)
      (VSSNetBackQ n F G params.threshold))
    {st : VSSSimState n F G params} {stF : VSSState n F} (inv : InvCorrupt params g C st stF) :
    (PMF.pure (vssProj params C (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inr subQ)))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inr subQ)))).run (st, stF))).bind
        (fun y => (PMF.pure (vssProj params C y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inr subQ)))).run (st, stF))).support,
      InvCorrupt params g C y.2.1 y.2.2 := by
  have hInv' : InvCorrupt params g C
      ({ st with net := (st.net.stepRouted dealer codec C subQ).2 }) stF :=
    invCorrupt_of_netStep inv (netOutcomeMono_stepRouted dealer codec C subQ st.net)
      (fun j hj => honestComplainBcastInv_stepRouted dealer params g codec C subQ hj
        (inv.complainHonest j hj)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun _ _ _ => rfl
  exact step_of_pure_eq (vssProj params C) (by erw [closeEval_real_subNet]; dsimp only [vssProj])
    (closeEval_exec_ideal_pure rfl) hInv'

private theorem eval_exec_vssProtocol_eq_of_kernel {n : ℕ} {dealer : Fin n} {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    {params : Shamir.Params F (Fin n)} {g : G} {codec : ShareCodec F} {κ : ℕ} {C : Finset (Fin n)}
    (Inv : VSSSimState n F G params → VSSState n F → Prop)
    (proj : VSSSimState n F G params × VSSState n F →
      VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (hstep : ∀ q (st : VSSSimState n F G params) (stF : VSSState n F), Inv st stF →
      (PMF.pure (proj (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          q).run s₁)) =
        (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
          (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF))).bind
          (fun y => (PMF.pure (proj y.2)).map fun s₁ => (y.1, s₁)))
    (hkeep : ∀ q (st : VSSSimState n F G params) (stF : VSSState n F), Inv st stF →
      ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
          (vssSim n dealer F G params g codec) κ C).handle q).run (st, stF))).support,
        Inv y.2.1 y.2.2)
    (hproj : proj ({ net := VSSNetState.init n dealer F G params.threshold κ C },
      { corrupt := C }) =
      ({ }, VSSNetState.init n dealer F G params.threshold κ C))
    (hinit : Inv { net := VSSNetState.init n dealer F G params.threshold κ C } { corrupt := C })
    {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  refine Machine.eval_run_eq_of_kernel
    (corruptRouter C (vssProtocol n dealer F G params g codec κ C))
    (execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec) κ C)
    (fun s => Inv s.1 s.2) (fun s => PMF.pure (proj s))
    (fun q s => hstep q s.1 s.2) (fun q s => hkeep q s.1 s.2) ?_ ?_ program
  · dsimp only [corruptRouter, vssProtocol, compose, vssHybrid, hybridWrap, fvssNet,
      execMachine, Machine.comp, liftAdversary, Machine.liftRight, vssSim, fvssCommitted, fvss,
      IdealFunctionality.toProtocol]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hproj]
  · intro s hs
    simp only [execMachine, Machine.comp, vssSim, fvssCommitted, fvss,
      IdealFunctionality.toProtocol, corruptRouter, liftAdversary, Machine.liftRight,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hs
    erw [PMF.mem_support_pure_iff] at hs
    subst hs
    exact hinit

private theorem eval_exec_vssProtocol_eq_ideal_corrupt {n : ℕ} (dealer : Fin n) {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∈ C) (hSum : params.threshold + C.card < n)
    {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  refine eval_exec_vssProtocol_eq_of_kernel (InvCorrupt params g C) (vssProj params C)
    (fun q st stF inv => ?_) (fun q st stF inv y hy => ?_) ?_ (invCorrupt_init dealer params g κ C)
    program
  · rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact (invCorrupt_step_party dealer params g codec κ C hd i x inv).1
    · exact (step_of_pure_eq (vssProj params C)
        (by erw [closeEval_real_routed_party]; dsimp only [vssProj])
        (closeEval_exec_ideal_pure rfl) inv).1
    · exact (invCorrupt_step_dealer_noop dealer params g codec κ C hd inv).1
    · exact (invCorrupt_step_partyCheck dealer params g codec κ C hd i inv).1
    · exact (invCorrupt_step_dealerResolve_noop dealer params g codec κ C hd inv).1
    · exact (invCorrupt_step_finishDeal dealer params g codec κ C hd hSum i inv).1
    · exact (invCorrupt_step_open dealer params g codec κ C hd i inv).1
    · exact (invCorrupt_step_finishOpen dealer params g codec κ C i inv hg).1
    · exact (invCorrupt_step_subNet dealer params g codec κ C subQ inv).1
  · rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact (invCorrupt_step_party dealer params g codec κ C hd i x inv).2 y hy
    · exact (step_of_pure_eq (vssProj params C)
        (by erw [closeEval_real_routed_party]; dsimp only [vssProj])
        (closeEval_exec_ideal_pure rfl) inv).2 y hy
    · exact (invCorrupt_step_dealer_noop dealer params g codec κ C hd inv).2 y hy
    · exact (invCorrupt_step_partyCheck dealer params g codec κ C hd i inv).2 y hy
    · exact (invCorrupt_step_dealerResolve_noop dealer params g codec κ C hd inv).2 y hy
    · exact (invCorrupt_step_finishDeal dealer params g codec κ C hd hSum i inv).2 y hy
    · exact (invCorrupt_step_open dealer params g codec κ C hd i inv).2 y hy
    · exact (invCorrupt_step_finishOpen dealer params g codec κ C i inv hg).2 y hy
    · exact (invCorrupt_step_subNet dealer params g codec κ C subQ inv).2 y hy
  · simp only [vssProj, Prod.mk.injEq, and_true]
    congr 1
    funext j
    simp

/-! #### 3B. Honest-dealer kernel (`dealer ∉ C`) -/

private noncomputable def rSimOf {n : ℕ} {F : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (s : F) (σT : Fin n → F) :
    Shamir.Randomness params :=
  Shamir.interpCoeffs params (vssSimT params C) hT.le s fun j => σT j.val

private theorem share_rSimOf {n : ℕ} {F : Type} [Field F] (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hT : (vssSimT params C).card = params.threshold) (s : F)
    (σT : Fin n → F) {j : Fin n} (hj : j ∈ vssSimT params C) :
    Shamir.share params (rSimOf params C hT s σT) s j = σT j :=
  Shamir.share_interpCoeffs params (vssSimT params C) hT.le s (fun k => σT k.val) ⟨j, hj⟩

private noncomputable def honestHybridOf {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    (st : VSSSimState n F G params) (stF : VSSState n F) : VSSHybridState n F G params :=
  let rand := if st.hybrid.dealerSent then
      match stF.submitted, st.simTShares with
      | some s, some σT => some (rSimOf params C hT s σT)
      | _, _ => none
    else none
  { dealerInput := stF.submitted
    dealerRand := rand
    dealerSent := st.hybrid.dealerSent
    dealerResolved := st.hybrid.dealerResolved
    checked := st.hybrid.checked
    partyShare := fun j =>
      match stF.submitted, rand with
      | some s, some r => if st.hybrid.checked j then some (Shamir.share params r s j) else none
      | _, _ => none
    dealOut := st.hybrid.dealOut
    dealCommit := st.hybrid.dealCommit
    openReq := fun j => if j ∈ C then st.hybrid.openReq j else decide (j ∈ stF.openReqs)
    openSent := st.hybrid.openSent
    openOut := st.hybrid.openOut }

private noncomputable def honestNetOf {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    (st : VSSSimState n F G params) (stF : VSSState n F) : VSSNetState n F G params.threshold :=
  if st.hybrid.dealerSent then
    match stF.submitted, st.simTShares with
    | some s, some σT =>
      let r := rSimOf params C hT s σT
      { st.net with
        shareChan := fun j =>
          let c := st.net.shareChan j
          if j ∈ C then c else { c with msg := some (codec.enc (Shamir.share params r s j)) } }
    | _, _ => st.net
  else st.net

private noncomputable def honestProj {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    (s : VSSSimState n F G params × VSSState n F) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  (honestHybridOf params C hT s.1 s.2, honestNetOf params codec C hT s.1 s.2)

private def HonestBcast {n : ℕ} {M : Type} (b : BroadcastState n M) : Prop :=
  b.senderCorrupt = false ∧
    (b.outcome = none ∨ ∃ m, b.submitted = some m ∧ b.outcome = some (some m))

private theorem honestBcast_onInput {n : ℕ} {M : Type} {sender i : Fin n} {x : BroadcastInput M}
    {b : BroadcastState n M} (h : HonestBcast b) (hne : x = .poll ∨ i = sender) :
    HonestBcast (b.onInput sender i x).2 := by
  have hp := broadcast_onInput_preserves sender i x b
  refine ⟨hp.1.trans h.1, ?_⟩
  rcases h.2 with hnone | ⟨m, hm, ho⟩
  · left; cases x <;> dsimp [BroadcastState.onInput] <;> split_ifs <;> simp_all
  · right; exact ⟨m, hp.2.2 m hm, hp.2.1.trans ho⟩

private theorem honestBcast_onBackdoor {n : ℕ} {M : Type} {q : BroadcastBackQ n M}
    {b : BroadcastState n M} (h : HonestBcast b) : HonestBcast (b.onBackdoor q).2 := by
  obtain ⟨hc, -, -, hk⟩ := broadcast_onBackdoor_preserves q b
  exact ⟨hc.trans h.1, hk (fun _ => h.2) (by simp [hc, h.1])⟩

private theorem honestBcast_ne_some_none {n : ℕ} {M : Type} {b : BroadcastState n M}
    (h : HonestBcast b) : b.outcome ≠ some none := by
  intro ho; rcases h.2 with hn | ⟨_, _, h2⟩
  · simp [ho] at hn
  · simp [ho] at h2

private structure InvHonest {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (C : Finset (Fin n)) (hT : (vssSimT params C).card = params.threshold)
    (st : VSSSimState n F G params) (stF : VSSState n F) : Prop where
  corruptEq : stF.corrupt = C
  notSent : ¬st.hybrid.dealerSent →
    st.simTShares = none ∧ stF.dealOutcome = none ∧ ¬st.hybrid.dealerResolved ∧
      (∀ j, j ∉ C → st.hybrid.checked j = false ∧ st.hybrid.dealOut j = none ∧
        st.hybrid.dealCommit j = none ∧ ¬st.hybrid.openSent j ∧ st.hybrid.openOut j = none) ∧
      st.net.commitBcast.submitted = none ∧ st.net.resolveBcast.submitted = none ∧
      (∀ j, (st.net.shareChan j).msg = none ∧ (st.net.shareChan j).live = false ∧
        (st.net.shareChan j).delivered = false)
  notSentChecked : ¬st.hybrid.dealerSent → ∀ j ∈ C, st.hybrid.checked j = false
  sentOk : st.hybrid.dealerSent = true →
    ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      st.net.commitBcast.submitted =
        some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s) ∧
      (∀ j, (st.net.shareChan j).msg =
        some (codec.enc (if j ∈ vssSimT params C then σT j else 0)))
  commitHonest : HonestBcast st.net.commitBcast
  resolveHonest : HonestBcast st.net.resolveBcast
  notResolved : ¬st.hybrid.dealerResolved → st.net.resolveBcast.submitted = none
  resolveSubmitted : ∀ rm, st.net.resolveBcast.submitted = some rm →
    ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      ∃ compl : Fin n → Option Bool,
        (∀ k, compl k = (st.net.complainBcast k).outcome.getD none ∧
          (st.net.complainBcast k).outcome.isSome) ∧
        hasComplaint compl = true ∧
        rm = fun j => if compl j == some true then some (σT j) else none
  complainHonest : ∀ j ∉ C, HonestBcast (st.net.complainBcast j) ∧
    ((st.net.complainBcast j).submitted = none ∨ (st.net.complainBcast j).submitted = some false) ∧
    (st.hybrid.checked j = true ↔ (st.net.complainBcast j).submitted = some false)
  dealOutcomeSync :
    stF.dealOutcome = none ∨ ∃ s, stF.submitted = some s ∧ stF.dealOutcome = some (some s)
  dealNone : ∀ j ∉ C, st.hybrid.dealOut j = none ↔ j ∉ stF.dealtDelivered
  dealTrue : ∀ j ∉ C, st.hybrid.dealOut j = some true →
    st.hybrid.checked j = true ∧ ∃ s σT, stF.submitted = some s ∧ st.simTShares = some σT ∧
      stF.dealOutcome = some (some s) ∧
      st.hybrid.dealCommit j = some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s)
  dealNeFalse : ∀ j ∉ C, st.hybrid.dealOut j ≠ some false
  openReqDealt : ∀ j, j ∈ stF.openReqs →
    (∃ v, stF.dealOutcome = some (some v)) ∧ j ∈ stF.dealtDelivered
  openReqHonest : (∃ j ∉ C, j ∈ stF.openReqs) → stF.honestOpen = true
  openOutSync : (∀ j ∉ C, st.hybrid.openOut j = none ↔ j ∉ stF.openDelivered) ∧
    (∀ j ∉ C, ∀ v, st.hybrid.openOut j = some v → stF.dealOutcome = some (some v))

private theorem InvHonest.sent_of_commit {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) {Cv : Fin (params.threshold + 1) → G}
    (h : st.net.commitBcast.submitted = some Cv) : st.hybrid.dealerSent = true := by
  by_contra hns
  obtain ⟨-, -, -, -, h0, -⟩ := inv.notSent hns
  simp [h0] at h

private theorem InvHonest.sent_of_dealOut {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) {j : Fin n} (hj : j ∉ C) {b : Bool}
    (h : st.hybrid.dealOut j = some b) : st.hybrid.dealerSent = true := by
  by_contra hns
  obtain ⟨-, -, -, hpar, -⟩ := inv.notSent hns
  simp [(hpar j hj).2.1] at h

private theorem InvHonest.of_shareChan {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) {net : VSSNetState n F G params.threshold}
    (hc : net.commitBcast = st.net.commitBcast) (hco : net.complainBcast = st.net.complainBcast)
    (hr : net.resolveBcast = st.net.resolveBcast)
    (hm : ∀ j, (net.shareChan j).msg = (st.net.shareChan j).msg)
    (hns : ¬st.hybrid.dealerSent → ∀ j, (net.shareChan j).live = false ∧
      (net.shareChan j).delivered = false) :
    InvHonest dealer params g codec C hT { st with net := net } stF :=
  { inv with
    notSent := fun hn =>
      let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv.notSent hn
      ⟨h1, h2, h3, h4, hc ▸ h5, hr ▸ h6, fun j => ⟨(hm j).trans (h7 j).1, hns hn j⟩⟩
    sentOk := fun hd =>
      let ⟨s, σT, hs, hsim, hcb, hmsg⟩ := inv.sentOk hd
      ⟨s, σT, hs, hsim, hc ▸ hcb, fun j => (hm j).trans (hmsg j)⟩
    commitHonest := hc ▸ inv.commitHonest
    resolveHonest := hr ▸ inv.resolveHonest
    notResolved := fun hn => hr ▸ inv.notResolved hn
    resolveSubmitted := fun rm h =>
      let ⟨s, σT, hs, hsim, compl, hck, hhas, hrm⟩ := inv.resolveSubmitted rm (hr ▸ h)
      ⟨s, σT, hs, hsim, compl, fun k => hco ▸ hck k, hhas, hrm⟩
    complainHonest := fun j hj => hco ▸ inv.complainHonest j hj }

private theorem invHonest_init {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) :
    InvHonest dealer params g codec C hT
      { net := VSSNetState.init n dealer F G params.threshold κ C } { corrupt := C } :=
  { corruptEq := rfl
    notSent := fun _ => ⟨rfl, rfl, Bool.false_ne_true,
      fun _ _ => ⟨rfl, rfl, rfl, Bool.false_ne_true, rfl⟩,
      rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    notSentChecked := fun _ _ _ => rfl
    sentOk := fun h => by simp at h
    commitHonest := ⟨by simp [VSSNetState.init, hd], Or.inl rfl⟩
    resolveHonest := ⟨by simp [VSSNetState.init, hd], Or.inl rfl⟩
    notResolved := fun _ => rfl
    resolveSubmitted := fun _ h => by cases h
    complainHonest := fun j hj => ⟨⟨by simp [VSSNetState.init, hj], Or.inl rfl⟩, Or.inl rfl,
      ⟨Bool.false_ne_true.elim, fun h => by cases h⟩⟩
    dealOutcomeSync := Or.inl rfl
    dealNone := fun _ _ => by simp
    dealTrue := fun _ _ h => by cases h
    dealNeFalse := fun _ _ h => by cases h
    openReqDealt := fun _ h => by simp at h
    openReqHonest := fun ⟨_, _, h⟩ => by simp at h
    openOutSync := ⟨fun _ _ => by simp, fun _ _ _ h => by cases h⟩ }

private theorem honestHybridOf_partyView {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (st : VSSSimState n F G params)
    (stF : VSSState n F) (j : Fin n) :
    (honestHybridOf params C hT st stF).partyView j = st.hybrid.partyView j := by
  simp [VSSHybridState.partyView, honestHybridOf]

private theorem invHonest_partyView_eq {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) {j : Fin n} (hj : j ∉ C) :
    st.hybrid.partyView j = stF.partyView j :=
  partyView_eq_of_sync (inv.openOutSync.1 j hj) (inv.openOutSync.2 j hj) (inv.dealNone j hj)
    (fun hd => absurd hd (inv.dealNeFalse j hj)) fun hd =>
      let ⟨_, _, _, _, _, hdo, _⟩ := inv.dealTrue j hj hd
      ⟨_, hdo⟩

private theorem honestProj_insert_openReq {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (st : VSSSimState n F G params)
    (stF : VSSState n F) {i : Fin n} (hi : i ∉ C) :
    (({ (honestProj params codec C hT (st, stF)).1 with
          openReq := Function.update (honestProj params codec C hT (st, stF)).1.openReq i true },
        (honestProj params codec C hT (st, stF)).2) :
        VSSHybridState n F G params × VSSNetState n F G params.threshold) =
      honestProj params codec C hT
        (st, { stF with openReqs := insert i stF.openReqs, honestOpen := true }) := by
  dsimp only [honestProj, honestHybridOf, honestNetOf]
  simp only [Prod.mk.injEq, VSSHybridState.mk.injEq, true_and, and_true]
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp [hi]
  · by_cases hjC : j ∈ C <;> simp [Function.update_of_ne, hji, hjC]

private theorem invHonest_step_party_deal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C) (m : F)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inl (i, .deal m))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, .deal m))).run
        (st, stF))).bind
        (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, .deal m))).run
        (st, stF))).support, InvHonest dealer params g codec C hT y.2.1 y.2.2 := by
  by_cases hact : i = dealer ∧ stF.submitted.isNone = true ∧ !st.hybrid.dealerSent = true
  · obtain ⟨rfl, hsub, hns⟩ := hact
    have hns' : ¬st.hybrid.dealerSent := by simpa using hns
    obtain ⟨-, hdo, -, -, -, hres0, -⟩ := inv.notSent hns'
    have hst : stF.onInput i i (.deal m) = (none, { stF with submitted := some m }) := by
      simp [VSSState.onInput, hsub, hdo]
    have hInv' : InvHonest i params g codec C hT st { stF with submitted := some m } :=
      { inv with
        notSent := fun hn => inv.notSent hn
        sentOk := fun hs => False.elim (hns' hs)
        resolveSubmitted := fun rm hr => by rw [hres0] at hr; cases hr
        dealOutcomeSync := Or.inl hdo
        dealTrue := fun j hj hdt => absurd (inv.sent_of_dealOut hj hdt) hns' }
    have hnet : honestNetOf params codec C hT st { stF with submitted := some m } =
        honestNetOf params codec C hT st stF := by
      simp [honestNetOf, show st.hybrid.dealerSent = false from Bool.eq_false_iff.mpr hns']
    exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_party]
          simp only [hi, ↓reduceIte, honestProj, honestHybridOf, hsub]
          simp [hnet, hns']; rfl)
      (by erw [closeEval_exec_ideal_party]
          simp [hi, hst]; rfl)
      hInv'
  · have hst : stF.onInput dealer i (.deal m) = (none, stF) := by
      dsimp only [VSSState.onInput]
      split_ifs with hc
      · exfalso
        apply hact
        refine ⟨hc.1, hc.2.1, ?_⟩
        by_contra hds
        have hs' : st.hybrid.dealerSent = true := Bool.eq_true_of_not_eq_false (by simpa using hds)
        obtain ⟨_, _, hsub, _⟩ := inv.sentOk hs'
        rw [hsub] at hc
        simp at hc
      · rfl
    have hLnone : (i = dealer && stF.submitted.isNone && !st.hybrid.dealerSent) = false := by
      by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true] at h
      exact hact ⟨of_decide_eq_true h.1.1, h.1.2, h.2⟩
    exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_party]
          simp only [hi, ↓reduceIte, honestProj, honestHybridOf]
          simp [hLnone]; rfl)
      (by erw [closeEval_exec_ideal_party]
          simp [hi, hst]; rfl)
      inv

private theorem invHonest_step_party_openReq {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inl (i, .openReq))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, .openReq))).run
        (st, stF))).bind
        (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, .openReq))).run
        (st, stF))).support, InvHonest dealer params g codec C hT y.2.1 y.2.2 := by
  by_cases hdo : st.hybrid.dealOut i = some true
  · obtain ⟨_, s, σT, _, _, hds, _⟩ := inv.dealTrue i hi hdo
    have hdd : i ∈ stF.dealtDelivered := not_not.mp ((inv.dealNone i hi).not.mp (by simp [hdo]))
    have hst : stF.onInput dealer i .openReq =
        (none, { stF with openReqs := insert i stF.openReqs, honestOpen := true }) := by
      simp [VSSState.onInput, hds, hdd, inv.corruptEq, hi]
    have hInv' : InvHonest dealer params g codec C hT st
        { stF with openReqs := insert i stF.openReqs, honestOpen := true } :=
      { inv with
        openReqDealt := fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact ⟨⟨s, hds⟩, hdd⟩
          · exact inv.openReqDealt j hmem
        openReqHonest := fun _ => rfl }
    exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_party]
          simp only [hi, ↓reduceIte, honestProj, honestHybridOf, hdo]
          exact congrArg (fun p => PMF.pure (none, p))
            (honestProj_insert_openReq params codec C hT st stF hi))
      (by erw [closeEval_exec_ideal_party]; simp [hi, hst]; rfl) hInv'
  · have hnot : ¬((∃ v, stF.dealOutcome = some (some v)) ∧ i ∈ stF.dealtDelivered) := by
      rintro ⟨⟨_, hv⟩, hdd⟩
      cases h : st.hybrid.dealOut i with
      | none => exact (inv.dealNone i hi).mp h hdd
      | some b => cases b with
        | false => exact inv.dealNeFalse i hi h
        | true => exact hdo h
    have hst : stF.onInput dealer i .openReq = (none, stF) := by
      dsimp only [VSSState.onInput]
      rcases inv.dealOutcomeSync with hdoF | ⟨s, _, hdoF⟩
      · rw [hdoF]
      · rw [hdoF]; simp [show i ∉ stF.dealtDelivered from fun hd' => hnot ⟨⟨s, hdoF⟩, hd'⟩]
    exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_party]; simp [honestProj, honestHybridOf, hi, hdo]; rfl)
      (by erw [closeEval_exec_ideal_party]; simp [hi, hst]; rfl) inv

private theorem invHonest_step_party {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (x : VSSInput F)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inl (i, x))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, x))).run (st, stF))).bind
        (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inl (i, x))).run (st, stF))).support,
      InvHonest dealer params g codec C hT y.2.1 y.2.2 := by
  by_cases hi : i ∈ C
  · exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_party]; simp [hi]; rfl)
      (by erw [closeEval_exec_ideal_party]; simp [hi]; rfl) inv
  · cases x with
    | deal m => exact invHonest_step_party_deal dealer params g codec κ C hT i hi m inv
    | poll =>
      exact step_of_pure_eq (honestProj params codec C hT)
        (by erw [closeEval_real_party]; simp only [hi, ↓reduceIte]
            change PMF.pure ((honestHybridOf params C hT st stF).partyView i,
              honestProj params codec C hT (st, stF)) = _
            rw [honestHybridOf_partyView, invHonest_partyView_eq inv hi])
        (by erw [closeEval_exec_ideal_party]; simp [hi, VSSState.onInput]; rfl) inv
    | openReq => exact invHonest_step_party_openReq dealer params g codec κ C hT i hi inv

private theorem honestNetOf_stepRouted {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hd : dealer ∉ C) (hT : (vssSimT params C).card = params.threshold)
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold) (VSSNetBackQ n F G params.threshold))
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (hsent : st.hybrid.dealerSent = true → ∃ s σT, stF.submitted = some s ∧
      st.simTShares = some σT ∧ ∀ j, (st.net.shareChan j).msg.isSome = true) :
    (honestNetOf params codec C hT st stF).stepRouted dealer codec C subQ =
      ((st.net.stepRouted dealer codec C subQ).1,
        honestNetOf params codec C hT ({ st with net := (st.net.stepRouted dealer codec C subQ).2 })
          stF) := by
  by_cases hds : st.hybrid.dealerSent
  · obtain ⟨s, σT, hsub, hsim, hmsg⟩ := hsent hds
    rcases subQ with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · have hne : i ≠ dealer := fun he => hd (he ▸ hi)
        cases x with
        | sendCommit _ | sendShare _ _ | flushShare _ | sendResolve _ | pollCommit | pollResolve =>
          simp [VSSNetState.stepRouted, routedPure_inl, hi, honestNetOf, hds, hsub, hsim,
            VSSNetState.onInput, hne]
        | sendComplain _ | sendOpen _ | pollComplain _ | pollOpen _ =>
          simp [VSSNetState.stepRouted, routedPure_inl, hi, honestNetOf, hds, hsub, hsim,
            VSSNetState.onInput]
        | recvShare =>
          simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput,
            honestNetOf, hds, hsub, hsim, Prod.mk.injEq, VSSNetState.mk.injEq, true_and, and_true]
          funext j; rcases eq_or_ne j i with rfl | hji
          · simp [hi]
          · simp [hji]
      · simp [VSSNetState.stepRouted, routedPure_inl, hi, honestNetOf, hds, hsub, hsim]
    · cases bq with
      | commitB _ | complainB _ _ | resolveB _ | openB _ =>
        simp [VSSNetState.stepRouted, routedPure_inr, honestNetOf, hds, hsub, hsim,
          VSSNetState.onBackdoor]
      | shareB j q =>
        by_cases hj : j ∈ C
        · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor, honestNetOf,
            hds, hsub, hsim, ↓reduceIte, hj, Prod.mk.injEq, VSSNetState.mk.injEq, true_and,
            and_true]
          funext k; rcases eq_or_ne k j with rfl | hkj
          · simp [hj]
          · simp [hkj]
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg j)
          cases q with
          | status | arm =>
            simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor,
              honestNetOf, hds, hsub, hsim, ↓reduceIte, hj, hw, SmtState.backdoor, Prod.mk.injEq,
              VSSNetState.mk.injEq, Option.isSome_some, true_and, and_true]
            funext k; rcases eq_or_ne k j with rfl | hkj
            · simp [hj]
            · simp [hkj]
          | deliver =>
            simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor,
              honestNetOf, hds, hsub, hsim, ↓reduceIte, hj, SmtState.backdoor]
            split_ifs <;>
              simp only [Prod.mk.injEq, VSSNetState.mk.injEq, hw, Option.isSome_some, true_and,
                and_true] <;>
              (funext k; rcases eq_or_ne k j with rfl | hkj
               · simp [hj]
               · simp [hkj])
  · simp [honestNetOf, hds]

private theorem vssNet_stepRouted_onInput_preserves {n d : ℕ} (dealer : Fin n) {F G : Type}
    (codec : ShareCodec F) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (i : Fin n) (x : VSSSubIn n F G d) (net : VSSNetState n F G d) :
    let s' := (net.stepRouted dealer codec C (.inl (i, x))).2
    s'.commitBcast.submitted = net.commitBcast.submitted ∧
    s'.resolveBcast.submitted = net.resolveBcast.submitted ∧
    (∀ j, (net.shareChan j).msg = none → (net.shareChan j).live = false →
      (net.shareChan j).delivered = false →
      (s'.shareChan j).msg = none ∧ (s'.shareChan j).live = false ∧
        (s'.shareChan j).delivered = false) ∧
    (∀ j w, (net.shareChan j).msg = some w → (s'.shareChan j).msg = some w) ∧
    (∀ j ∉ C, (s'.complainBcast j).submitted = (net.complainBcast j).submitted) := by
  by_cases hi : i ∈ C
  · have hne : i ≠ dealer := fun he => hd (he ▸ hi)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases x <;> simp [VSSNetState.stepRouted, routedPure_inl, hi, VSSNetState.onInput,
        BroadcastState.onInput, hne]
    · cases x <;> simp [VSSNetState.stepRouted, routedPure_inl, hi, VSSNetState.onInput,
        BroadcastState.onInput, hne]
    · cases x
      case sendShare | flushShare =>
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput, hne]
        exact fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
      case recvShare =>
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput]
        intro j h1 h2 h3; rcases eq_or_ne j i with rfl | hji
        · simp [SmtState.input, h1, h2, h3]
        · simp [h1, h2, h3, hji]
      all_goals
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput]
        exact fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
    · cases x
      case sendShare | flushShare =>
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput, hne]
        exact fun _ _ h => h
      case recvShare =>
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput]
        intro j w h; rcases eq_or_ne j i with rfl | hji
        · simp [SmtState.input, h]
        · simp [h, hji]
      all_goals
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput]
        exact fun _ _ h => h
    · cases x
      case sendComplain =>
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput]
        intro j hj; rw [Function.update_of_ne (fun h => by subst h; exact hj hi)]
      all_goals simp [VSSNetState.stepRouted, routedPure_inl, hi, VSSNetState.onInput, hne]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [VSSNetState.stepRouted, routedPure_inl, hi]
    · simp [VSSNetState.stepRouted, routedPure_inl, hi]
    · simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte]
      exact fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
    · simp [VSSNetState.stepRouted, routedPure_inl, hi]
    · simp [VSSNetState.stepRouted, routedPure_inl, hi]

private theorem vssNet_stepRouted_onBackdoor_preserves {n d : ℕ} (dealer : Fin n) {F G : Type}
    (codec : ShareCodec F) (C : Finset (Fin n)) (bq : VSSNetBackQ n F G d)
    (net : VSSNetState n F G d) :
    let s' := (net.stepRouted dealer codec C (.inr bq)).2
    s'.commitBcast.submitted = net.commitBcast.submitted ∧
    s'.resolveBcast.submitted = net.resolveBcast.submitted ∧
    (∀ j, (net.shareChan j).msg = none → (net.shareChan j).live = false →
      (net.shareChan j).delivered = false →
      (s'.shareChan j).msg = none ∧ (s'.shareChan j).live = false ∧
        (s'.shareChan j).delivered = false) ∧
    (∀ j w, (net.shareChan j).msg = some w → (s'.shareChan j).msg = some w) ∧
    (∀ j ∉ C, (s'.complainBcast j).submitted = (net.complainBcast j).submitted) := by
  cases bq with
  | commitB q =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact (broadcast_onBackdoor_preserves q net.commitBcast).2.1
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
  | resolveB q =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact (broadcast_onBackdoor_preserves q net.resolveBcast).2.1
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
  | complainB j q =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      intro k _; rcases eq_or_ne k j with rfl | hkj
      · rw [Function.update_self]
        exact (broadcast_onBackdoor_preserves q (net.complainBcast k)).2.1
      · simp [hkj]
  | openB _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      exact fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
  | shareB j q =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      intro k h1 h2 h3; rcases eq_or_ne k j with rfl | hkj
      · cases q <;> simp [SmtState.backdoor, h1, h2, h3]
      · simp [hkj, h1, h2, h3]
    · simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      intro k w h; rcases eq_or_ne k j with rfl | hkj
      · cases q <;> by_cases hl : (net.shareChan k).live <;> simp [SmtState.backdoor, h, hl]
      · simp [hkj, h]
    · simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]

private theorem vssNet_stepRouted_preserves {n d : ℕ} (dealer : Fin n) {F G : Type}
    (codec : ShareCodec F) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (subQ : RoutedNetQ n (VSSSubIn n F G d) (VSSNetBackQ n F G d))
    (net : VSSNetState n F G d) :
    let s' := (net.stepRouted dealer codec C subQ).2
    s'.commitBcast.submitted = net.commitBcast.submitted ∧
    s'.resolveBcast.submitted = net.resolveBcast.submitted ∧
    (∀ j, (net.shareChan j).msg = none → (net.shareChan j).live = false →
      (net.shareChan j).delivered = false →
      (s'.shareChan j).msg = none ∧ (s'.shareChan j).live = false ∧
        (s'.shareChan j).delivered = false) ∧
    (∀ j w, (net.shareChan j).msg = some w → (s'.shareChan j).msg = some w) ∧
    (∀ j ∉ C, (s'.complainBcast j).submitted = (net.complainBcast j).submitted) := by
  rcases subQ with ⟨i, x⟩ | bq
  · exact vssNet_stepRouted_onInput_preserves dealer codec C hd i x net
  · exact vssNet_stepRouted_onBackdoor_preserves dealer codec C bq net

private theorem HonestBcast.stepRouted_commit {n d : ℕ} {dealer : Fin n} {F G : Type}
    {codec : ShareCodec F} {C : Finset (Fin n)} {st : VSSNetState n F G d}
    (h : HonestBcast st.commitBcast) (hd : dealer ∉ C)
    (subQ : RoutedNetQ n (VSSSubIn n F G d) (VSSNetBackQ n F G d)) :
    HonestBcast (st.stepRouted dealer codec C subQ).2.commitBcast := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hne : i ≠ dealer := fun he => hd (he ▸ hi)
      cases x <;> simp [VSSNetState.stepRouted, routedPure_inl, hi, VSSNetState.onInput,
        BroadcastState.onInput, hne, h]
    · simp [VSSNetState.stepRouted, routedPure_inl, hi, h]
  · cases bq with
    | commitB q =>
      simpa [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor] using
        honestBcast_onBackdoor h
    | shareB _ _ | complainB _ _ | resolveB _ | openB _ =>
      simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor, h]

private theorem HonestBcast.stepRouted_resolve {n d : ℕ} {dealer : Fin n} {F G : Type}
    {codec : ShareCodec F} {C : Finset (Fin n)} {st : VSSNetState n F G d}
    (h : HonestBcast st.resolveBcast) (hd : dealer ∉ C)
    (subQ : RoutedNetQ n (VSSSubIn n F G d) (VSSNetBackQ n F G d)) :
    HonestBcast (st.stepRouted dealer codec C subQ).2.resolveBcast := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hne : i ≠ dealer := fun he => hd (he ▸ hi)
      cases x <;> simp [VSSNetState.stepRouted, routedPure_inl, hi, VSSNetState.onInput,
        BroadcastState.onInput, hne, h]
    · simp [VSSNetState.stepRouted, routedPure_inl, hi, h]
  · cases bq with
    | resolveB q =>
      simpa [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor] using
        honestBcast_onBackdoor h
    | commitB _ | shareB _ _ | complainB _ _ | openB _ =>
      simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor, h]

private theorem HonestBcast.stepRouted_complain {n d : ℕ} {dealer : Fin n} {F G : Type}
    {codec : ShareCodec F} {C : Finset (Fin n)} {st : VSSNetState n F G d} {j : Fin n}
    (h : HonestBcast (st.complainBcast j)) (hj : j ∉ C)
    (subQ : RoutedNetQ n (VSSSubIn n F G d) (VSSNetBackQ n F G d)) :
    HonestBcast ((st.stepRouted dealer codec C subQ).2.complainBcast j) := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hij : j ≠ i := fun he => hj (he ▸ hi)
      cases x <;>
        (simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte, VSSNetState.onInput]
         try split_ifs) <;>
        first | (rw [Function.update_of_ne hij]; exact h) | exact h
    · simpa [VSSNetState.stepRouted, routedPure_inl, hi] using h
  · cases bq with
    | complainB k q =>
      simp only [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor]
      rcases eq_or_ne j k with rfl | hjk
      · simpa using honestBcast_onBackdoor h
      · simp [hjk, h]
    | commitB _ | shareB _ _ | resolveB _ | openB _ =>
      simp [VSSNetState.stepRouted, routedPure_inr, VSSNetState.onBackdoor, h]

private theorem invHonest_step_subNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold)
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold) (VSSNetBackQ n F G params.threshold))
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inr subQ)))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inr subQ)))).run (st, stF))).bind
        (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inr subQ)))).run (st, stF))).support,
      InvHonest dealer params g codec C hT y.2.1 y.2.2 := by
  have hm := netOutcomeMono_stepRouted dealer codec C subQ st.net
  have hr := honestNetOf_stepRouted params codec C hd hT subQ fun hds =>
    let ⟨s, σT, hsub, hsim, _, hmsg⟩ := inv.sentOk hds
    ⟨s, σT, hsub, hsim, fun j => by simp [hmsg j]⟩
  obtain ⟨hpc, hpr, hpch, hpm, hpcb⟩ := vssNet_stepRouted_preserves dealer codec C hd subQ st.net
  have hInv' : InvHonest dealer params g codec C hT
      ({ st with net := (st.net.stepRouted dealer codec C subQ).2 }) stF :=
    { inv with
      notSent := fun hn =>
        let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv.notSent hn
        ⟨h1, h2, h3, h4, hpc ▸ h5, hpr ▸ h6, fun j => hpch j (h7 j).1 (h7 j).2.1 (h7 j).2.2⟩
      sentOk := fun hds =>
        let ⟨s, σT, hsub, hsim, hcb, hmsg⟩ := inv.sentOk hds
        ⟨s, σT, hsub, hsim, hpc ▸ hcb, fun j => hpm j _ (hmsg j)⟩
      commitHonest := inv.commitHonest.stepRouted_commit hd subQ
      resolveHonest := inv.resolveHonest.stepRouted_resolve hd subQ
      notResolved := fun hn => hpr ▸ inv.notResolved hn
      resolveSubmitted := fun rm hrm => by
        obtain ⟨s, σT, hsub, hsim, compl, hck, hhas, hrmeq⟩ :=
          inv.resolveSubmitted rm (hpr ▸ hrm)
        exact ⟨s, σT, hsub, hsim, compl, fun k => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hck k).2
          simp [(hck k).1, hv, hm.2.1 k v hv], hhas, hrmeq⟩
      complainHonest := fun j hj =>
        let ⟨h1, h2, h3⟩ := inv.complainHonest j hj
        ⟨h1.stepRouted_complain hj subQ, hpcb j hj ▸ h2, hpcb j hj ▸ h3⟩ }
  exact step_of_pure_eq (honestProj params codec C hT)
    (by erw [closeEval_real_subNet]
        dsimp only [honestProj]
        rw [hr]
        rfl)
    (closeEval_exec_ideal_pure rfl) hInv'

private theorem invHonest_step_routedParty {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (x : VSSInput F)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inl (i, x)))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inr (.inl (i, x)))).run
        (st, stF))).bind
        (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle (.inr (.inl (i, x)))).run
        (st, stF))).support,
      InvHonest dealer params g codec C hT y.2.1 y.2.2 :=
  step_of_pure_eq (honestProj params codec C hT)
    (closeEval_real_routed_party dealer params g codec κ C i x _ _)
    (closeEval_exec_ideal_pure (q := .inl (i, x)) (st' := st) rfl) inv

private noncomputable def overrideSharesNet {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (net : VSSNetState n F G params.threshold) :
    VSSNetState n F G params.threshold :=
  { net with
    shareChan := fun j =>
      let c := net.shareChan j
      if j ∈ C then c else { c with msg := some (codec.enc (Shamir.share params r s j)) } }

private theorem overrideSharesNet_eq_honestNetOf {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (hds : st.hybrid.dealerSent = true) {s : F} (hsub : stF.submitted = some s)
    {σT : Fin n → F} (hsim : st.simTShares = some σT) :
    honestNetOf params codec C hT st stF =
      overrideSharesNet params codec C (rSimOf params C hT s σT) s st.net := by
  simp [honestNetOf, hds, hsub, hsim, overrideSharesNet]

private theorem flushSharesNet_fields {n : ℕ} (dealer : Fin n) {F G : Type} {t : ℕ}
    (codec : ShareCodec F) (ps : List (Fin n)) (net : VSSNetState n F G t) :
    let s' := flushSharesNet dealer codec ps net
    s'.commitBcast = net.commitBcast ∧
    s'.complainBcast = net.complainBcast ∧
    s'.resolveBcast = net.resolveBcast ∧
    s'.openBcast = net.openBcast ∧
    (∀ j, (s'.shareChan j).msg = (net.shareChan j).msg) := by
  induction ps generalizing net with
  | nil => simp [flushSharesNet]
  | cons a rest ih =>
    let net₁ := (net.onInput dealer codec dealer (.flushShare a)).2
    have h1 : net₁.commitBcast = net.commitBcast ∧ net₁.complainBcast = net.complainBcast ∧
        net₁.resolveBcast = net.resolveBcast ∧ net₁.openBcast = net.openBcast ∧
        ∀ j, (net₁.shareChan j).msg = (net.shareChan j).msg := by
      refine ⟨by simp [net₁, VSSNetState.onInput], by simp [net₁, VSSNetState.onInput],
        by simp [net₁, VSSNetState.onInput], by simp [net₁, VSSNetState.onInput], fun j => ?_⟩
      simp only [net₁, VSSNetState.onInput, ↓reduceIte]
      rcases eq_or_ne j a with rfl | hja
      · simp only [Function.update_self, SmtState.input]; split_ifs <;> rfl
      · simp only [Function.update_of_ne hja]
    obtain ⟨hc, hco, hr, ho, hm⟩ := ih net₁
    obtain ⟨h1c, h1co, h1r, h1o, h1m⟩ := h1
    exact ⟨hc.trans h1c, hco.trans h1co, hr.trans h1r, ho.trans h1o, fun j => (hm j).trans (h1m j)⟩

private theorem flushSharesNet_overrideSharesNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (ps : List (Fin n))
    (net : VSSNetState n F G params.threshold)
    (hmsg : ∀ j, (net.shareChan j).msg.isSome = true) :
    flushSharesNet dealer codec ps (overrideSharesNet params codec C r s net) =
      overrideSharesNet params codec C r s (flushSharesNet dealer codec ps net) := by
  induction ps generalizing net with
  | nil => rfl
  | cons a rest ih =>
    have hfl' : ((overrideSharesNet params codec C r s net).onInput dealer codec dealer
        (.flushShare a)).2 = overrideSharesNet params codec C r s
          (net.onInput dealer codec dealer (.flushShare a)).2 := by
      simp only [VSSNetState.onInput, ↓reduceIte, overrideSharesNet]
      congr 1
      funext j
      rcases eq_or_ne j a with rfl | hja
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmsg j)
        by_cases hj : j ∈ C <;> by_cases harm : (net.shareChan j).armed <;>
          simp [hj, SmtState.input, hw, harm]
      · simp [hja]
    obtain ⟨-, -, -, -, hm1⟩ := flushSharesNet_fields dealer codec [a] net
    dsimp only [flushSharesNet]
    rw [List.foldl_cons, hfl']
    exact ih _ fun j => (congrArg Option.isSome (hm1 j)).trans (hmsg j)

private theorem smt_send_override {F : Type} (codec : ShareCodec F) (x y : F) (c : SmtState)
    (hc : c.msg = none) :
    (SmtState.input (shareDom codec) 0 (.send (codec.enc x)) c).2 =
      { (SmtState.input (shareDom codec) 0 (.send (codec.enc y)) c).2 with
        msg := some (codec.enc x) } := by
  by_cases harm : c.armed <;> simp [SmtState.input, shareDom, codec.dec_enc, hc, harm]

private theorem sendSharesNet_fields {n : ℕ} (dealer : Fin n) {F G : Type} {t : ℕ}
    (codec : ShareCodec F) (σ : Fin n → F) (ps : List (Fin n)) (hnd : ps.Nodup)
    (net : VSSNetState n F G t) :
    let s' := sendSharesNet dealer codec σ ps net
    s'.complainBcast = net.complainBcast ∧
    s'.resolveBcast = net.resolveBcast ∧
    s'.openBcast = net.openBcast ∧
    (∀ j, s'.shareChan j = if j ∈ ps then
      (SmtState.input (shareDom codec) 0 (.send (codec.enc (σ j))) (net.shareChan j)).2
      else net.shareChan j) := by
  induction ps generalizing net with
  | nil => simp [sendSharesNet]
  | cons a rest ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    let net₁ := (net.onInput dealer codec dealer (.sendShare a (codec.enc (σ a)))).2
    have h1 : net₁ = { net with
        shareChan := Function.update net.shareChan a
          (SmtState.input (shareDom codec) 0 (.send (codec.enc (σ a))) (net.shareChan a)).2 } := by
      simp [net₁, VSSNetState.onInput]
    obtain ⟨hc, hr, ho, hs⟩ := ih hnd' net₁
    refine ⟨hc.trans (by simp [h1]), hr.trans (by simp [h1]), ho.trans (by simp [h1]), fun j => ?_⟩
    rw [sendSharesNet, List.foldl_cons]
    change (sendSharesNet dealer codec σ rest net₁).shareChan j = _
    rw [hs j, h1]
    rcases eq_or_ne j a with rfl | hja
    · simp [ha]
    · simp only [List.mem_cons, hja, false_or, Function.update_of_ne hja]

private theorem sendSharesNet_overrideSharesNet {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (m₂ : Fin n → F)
    (hm : ∀ j ∈ C, m₂ j = Shamir.share params r s j)
    (net : VSSNetState n F G params.threshold) (hnone : ∀ j, (net.shareChan j).msg = none) :
    sendSharesNet dealer codec (Shamir.share params r s) (List.finRange n) net =
      overrideSharesNet params codec C r s (sendSharesNet dealer codec m₂ (List.finRange n) net) ∧
    ∀ j, ((sendSharesNet dealer codec m₂ (List.finRange n) net).shareChan j).msg =
      some (codec.enc (m₂ j)) := by
  obtain ⟨h1c, h1r, h1o, h1s⟩ := sendSharesNet_fields dealer codec (Shamir.share params r s)
    (List.finRange n) (List.nodup_finRange n) net
  obtain ⟨h2c, h2r, h2o, h2s⟩ :=
    sendSharesNet_fields dealer codec m₂ (List.finRange n) (List.nodup_finRange n) net
  refine ⟨?_, fun j => ?_⟩
  · have hcb : (sendSharesNet dealer codec (Shamir.share params r s) (List.finRange n)
        net).commitBcast =
        (sendSharesNet dealer codec m₂ (List.finRange n) net).commitBcast := by
      rw [commitBcast_sendSharesNet, commitBcast_sendSharesNet]
    dsimp only [overrideSharesNet]
    rw [VSSNetState.mk.injEq]
    refine ⟨hcb, ?_, h1c.trans h2c.symm, h1r.trans h2r.symm, h1o.trans h2o.symm⟩
    funext j
    rw [h1s j, h2s j]
    simp only [List.mem_finRange, ↓reduceIte]
    by_cases hj : j ∈ C
    · simp [hj, hm j hj]
    · simp [hj, smt_send_override codec (Shamir.share params r s j) (m₂ j) _ (hnone j)]
  · rw [h2s j]
    simp only [List.mem_finRange, SmtState.input, shareDom, codec.dec_enc, hnone j]
    by_cases harm : (net.shareChan j).armed <;> simp [harm]

private theorem closeEval_exec_ideal_poll_sample {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n)
    (st : VSSSimState n F G params) (stF : VSSState n F) {α : Type} [Fintype α] [Nonempty α]
    (k : RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params))
    (f : α → RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) ×
      VSSSimState n F G params)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl q))).run st =
      ProbOracleComp.query (.inr .poll) >>= k)
    (hk : k (.inr (.status (stF.status (fun s => s • g)))) =
      f <$> ProbOracleComp.sample (ProbComp.uniform α)) :
    Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle (.inr (.inr (.inl q)))).run (st, stF)) =
      (ProbComp.uniform α).eval.map fun a => ((f a).1, (f a).2, stF) := by
  erw [closeEval_execMachine_ideal_inr, hS, runWith_fvss_backdoor]
  simp only [VSSState.onBackdoor]
  erw [hk, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample]
  simp only [PMF.map_comp]
  rfl

private noncomputable def simStepDealerCont {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSSimState n F G params) :
    RoutedNetR (VSSOutput F) (VSSBackR n F G) →
      ProbOracleComp (vssBackSpec n F G)
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold) × VSSSimState n F G params)
  | .inr (.status stS) => match stS.submittedLeak with
    | none => return (.inr (.inl .ack), st)
    | some C₀ => do
      let σT ← ProbOracleComp.sample (ProbComp.uniform (↥(vssSimT params C) → F))
      let C_vec := commitVecOfC0 params g (vssSimT params C) C₀ σT
      let net₁ := (st.net.onInput dealer codec dealer (.sendCommit C_vec)).2
      let σDummy : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
      let net₂ := sendSharesNet dealer codec σDummy (List.finRange n) net₁
      let st' : VSSSimState n F G params :=
        { hybrid := { st.hybrid with dealerSent := true }
          net := net₂
          simTShares := some σDummy }
      return (.inr (.inl .ack), st')
  | _ => return (.inr (.inl .ack), st)

private theorem sendDummy_facts {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) {C : Finset (Fin n)} (hC : C.card ≤ params.threshold)
    (hT : (vssSimT params C).card = params.threshold) (s : F) (σT : ↥(vssSimT params C) → F)
    (net : VSSNetState n F G params.threshold) (hnone : ∀ j, (net.shareChan j).msg = none) :
    let σDummy : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
    let C_vec := commitVecOfC0 params g (vssSimT params C) (s • g) σT
    let net₁ := (net.onInput dealer codec dealer (.sendCommit C_vec)).2
    Shamir.interpCoeffs params (vssSimT params C) hT.le s (fun j => σT j) =
        rSimOf params C hT s σDummy ∧
      C_vec = Shamir.Feldman.commit params g (rSimOf params C hT s σDummy) s ∧
      sendSharesNet dealer codec (Shamir.share params (rSimOf params C hT s σDummy) s)
          (List.finRange n) net₁ = overrideSharesNet params codec C (rSimOf params C hT s σDummy) s
          (sendSharesNet dealer codec σDummy (List.finRange n) net₁) ∧
      ∀ j, ((sendSharesNet dealer codec σDummy (List.finRange n) net₁).shareChan j).msg =
        some (codec.enc (σDummy j)) := by
  intro σDummy C_vec net₁
  have hr : Shamir.interpCoeffs params (vssSimT params C) hT.le s (fun j => σT j) =
      rSimOf params C hT s σDummy := by
    dsimp only [rSimOf]
    congr 1
    funext ⟨j, hj⟩
    simp [σDummy, hj]
  exact ⟨hr, (commitVecOfC0_eq_commit params g (vssSimT params C) hT s σT).trans (by rw [hr]),
    sendSharesNet_overrideSharesNet dealer params codec C _ s σDummy
      (fun j hj => (share_rSimOf params C hT s σDummy (vssSimT_subset hC hj)).symm) net₁
      fun j => by simp [net₁, VSSNetState.onInput, hnone j]⟩

private theorem invHonest_of_dealerSent {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {C : Finset (Fin n)} (hC : C.card ≤ params.threshold)
    {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF)
    (hns : ¬st.hybrid.dealerSent) {s : F} (hsub : stF.submitted = some s)
    (σT : ↥(vssSimT params C) → F) :
    let σDummy : Fin n → F := fun j => if hj : j ∈ vssSimT params C then σT ⟨j, hj⟩ else 0
    let C_vec := commitVecOfC0 params g (vssSimT params C) (s • g) σT
    let net₁ := (st.net.onInput dealer codec dealer (.sendCommit C_vec)).2
    let net₂ := sendSharesNet dealer codec σDummy (List.finRange n) net₁
    InvHonest dealer params g codec C hT
      { hybrid := { st.hybrid with dealerSent := true }, net := net₂,
        simTShares := some σDummy } stF := by
  intro σDummy C_vec net₁ net₂
  obtain ⟨-, -, -, hpar, hcb0, hres0, hch⟩ := inv.notSent hns
  obtain ⟨-, hcb_eq, -, hmsg⟩ :=
    sendDummy_facts dealer params g codec hC hT s σT st.net fun j => (hch j).1
  have hcb' : net₂.commitBcast =
      (BroadcastState.onInput dealer dealer (.broadcast C_vec) st.net.commitBcast).2 := by
    rw [commitBcast_sendSharesNet]; rfl
  have hfields := sendSharesNet_fields dealer codec σDummy (List.finRange n)
    (List.nodup_finRange n) net₁
  have hnone_o : st.net.commitBcast.outcome = none :=
    inv.commitHonest.2.elim id fun ⟨_, hm, _⟩ => by rw [hcb0] at hm; cases hm
  exact { inv with
    notSent := fun hn => (hn rfl).elim
    notSentChecked := fun hn => (hn rfl).elim
    sentOk := fun _ => ⟨s, σDummy, hsub, rfl,
      hcb_eq ▸ by simp [hcb', BroadcastState.onInput, hcb0, hnone_o, C_vec],
      fun j => (hmsg j).trans (by by_cases hj : j ∈ vssSimT params C <;> simp [σDummy, hj])⟩
    commitHonest := hcb' ▸ honestBcast_onInput inv.commitHonest (Or.inr rfl)
    resolveHonest := hfields.2.1 ▸ inv.resolveHonest
    notResolved := fun hn => hfields.2.1 ▸ inv.notResolved hn
    resolveSubmitted := fun rm hr => by
      cases hres0.symm.trans (hfields.2.1 ▸ hr)
    dealTrue := fun j hj hdt => by cases (hpar j hj).2.1.symm.trans hdt
    complainHonest := fun j hj => hfields.1 ▸ inv.complainHonest j hj }

private theorem invHonest_step_dealer_send {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF)
    (hns : st.hybrid.dealerSent = false) {s : F} (hsub : stF.submitted = some s)
    (hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl .stepDealer))).run st =
      ProbOracleComp.query (.inr .poll) >>= simStepDealerCont dealer params g codec C st) :
    (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl .stepDealer)))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealer)))).run (st, stF))).bind
        (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealer)))).run (st, stF))).support,
      InvHonest dealer params g codec C hT y.2.1 y.2.2 := by
  have hns' : ¬st.hybrid.dealerSent := by simp [hns]
  obtain ⟨-, hdo0, -, hpar, -, -, hch⟩ := inv.notSent hns'
  have hR := closeEval_exec_ideal_poll_sample dealer params g codec κ C .stepDealer st stF
    (simStepDealerCont dealer params g codec C st) _ hS (by
      simp [simStepDealerCont, VSSState.status, hsub, hdo0]; rfl)
  refine ⟨?_, fun y hy => ?_⟩
  · erw [PMF.pure_bind, closeEval_real_stepDealer]
    simp only [hd, ↓reduceIte, honestProj, honestHybridOf, honestNetOf, hns, Bool.false_eq_true,
      hsub]
    rw [hR, ← map_uniform_interpCoeffs_eq params (vssSimT params C) hT s, PMF.map_comp]
    erw [PMF.bind_map]
    simp only [Function.comp_def, PMF.pure_map]
    refine congrArg (PMF.map · _) (funext fun σT => ?_)
    obtain ⟨hr_eq, hc_eq, hsend, -⟩ :=
      sendDummy_facts dealer params g codec hC hT s σT st.net fun j => (hch j).1
    rw [hr_eq, stepDealerWithRand, ← hc_eq]
    dsimp only
    rw [hsend]
    have hch0 : ∀ j, st.hybrid.checked j = false := fun j =>
      if hj : j ∈ C then inv.notSentChecked hns' j hj else (hpar j hj).1
    exact congrArg (fun x => (Sum.inr (Sum.inl VSSHybridNetR.ack), x))
      (Prod.ext (by simp [hsub, hch0]) (by simp [hsub, overrideSharesNet]))
  · rw [hR] at hy
    erw [PMF.mem_support_map_iff] at hy
    obtain ⟨σT, _, rfl⟩ := hy
    exact invHonest_of_dealerSent hC inv hns' hsub σT

private theorem invHonest_step_dealer {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
        Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
          (.inr (.inr (.inl .stepDealer)))).run s₁)) =
      (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealer)))).run (st, stF))).bind
        (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
    ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) κ C).handle
        (.inr (.inr (.inl .stepDealer)))).run (st, stF))).support,
      InvHonest dealer params g codec C hT y.2.1 y.2.2 := by
  by_cases hds : st.hybrid.dealerSent = true
  · obtain ⟨s, σT, hsub, hsim, -, hmsg⟩ := inv.sentOk hds
    have hfl := flushSharesNet_overrideSharesNet dealer params codec C (rSimOf params C hT s σT) s
      (List.finRange n) st.net (fun j => by simp [hmsg j])
    obtain ⟨hfc, hfco, hfr, -, hfm⟩ := flushSharesNet_fields dealer codec (List.finRange n) st.net
    exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_stepDealer]
          simp only [hd, ↓reduceIte, honestProj, honestHybridOf, hds]
          have hnetR := overrideSharesNet_eq_honestNetOf params codec C hT (st := { st with
            net := flushSharesNet dealer codec (List.finRange n) st.net }) hds hsub hsim
          rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim, hfl, ← hnetR])
      (closeEval_exec_ideal_pure (q := .inr (.inl .stepDealer))
        (by simp [vssSim, simStepDealer, hd, hds, StateT.run]))
      (inv.of_shareChan hfc hfco hfr hfm fun hn => absurd hds hn)
  · have hns : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
    have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl .stepDealer))).run
        st = ProbOracleComp.query (.inr .poll) >>=
          simStepDealerCont dealer params g codec C st := by
      simp only [vssSim, simStepDealer, hd, StateT.run, ↓reduceIte, hns, Bool.false_eq_true,
        bind_pure_comp]
      rfl
    cases hsub : stF.submitted with
    | some s => exact invHonest_step_dealer_send dealer params g codec κ C hd hC hT inv hns hsub hS
    | none =>
      exact step_of_pure_eq (honestProj params codec C hT)
        (by erw [closeEval_real_stepDealer]
            simp [honestProj, honestHybridOf, honestNetOf, hd, hns, hsub]; rfl)
        (closeEval_exec_ideal_poll_ret dealer params g codec κ C .stepDealer st stF
          (simStepDealerCont dealer params g codec C st) (.inr (.inl .ack), st) hS (by
            simp [simStepDealerCont, VSSState.status, hsub])) inv

private def IsBcastSubIn {n : ℕ} {F G : Type} {d : ℕ} : VSSSubIn n F G d → Prop
  | .sendShare .. | .flushShare .. | .recvShare => False
  | _ => True

private theorem overrideSharesNet_nonShare {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (i : Fin n) (x : VSSSubIn n F G params.threshold)
    (hx : IsBcastSubIn x) (net : VSSNetState n F G params.threshold) :
    ((overrideSharesNet params codec C r s net).onInput dealer codec i x).1 =
      (net.onInput dealer codec i x).1 ∧
    ((overrideSharesNet params codec C r s net).onInput dealer codec i x).2 =
      overrideSharesNet params codec C r s (net.onInput dealer codec i x).2 := by
  cases x <;> simp_all [IsBcastSubIn, VSSNetState.onInput, overrideSharesNet]

private theorem overrideSharesNet_recvShare {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) {σ : Fin n → F} {i : Fin n} (hi : i ∉ C)
    (net : VSSNetState n F G params.threshold)
    (hmsg : (net.shareChan i).msg = some (codec.enc (σ i))) :
    ((overrideSharesNet params codec C r s net).onInput dealer codec i .recvShare).2 =
      overrideSharesNet params codec C r s (net.onInput dealer codec i .recvShare).2 ∧
    ((overrideSharesNet params codec C r s net).onInput dealer codec i .recvShare).1 =
      (if (net.shareChan i).delivered then
        some (.shareOut (codec.enc (Shamir.share params r s i))) else none) ∧
    (net.onInput dealer codec i .recvShare).1 =
      (if (net.shareChan i).delivered then some (.shareOut (codec.enc (σ i))) else none) := by
  simp only [VSSNetState.onInput, overrideSharesNet, hi, ↓reduceIte, SmtState.input, hmsg]
  by_cases hdel : (net.shareChan i).delivered <;> refine ⟨?_, by simp [hdel], by simp [hdel]⟩
  · congr 1; funext j; rcases eq_or_ne j i with rfl | hji
    · simp [hi, hdel]
    · simp [hji]
  · congr 1; funext j; rcases eq_or_ne j i with rfl | hji
    · simp [hi, hdel]
    · simp [hji]

private theorem honestBcast_commit_poll {n : ℕ} {dealer : Fin n} {F G : Type} {d : ℕ}
    {codec : ShareCodec F} {i : Fin n} {net : VSSNetState n F G d}
    (hon : HonestBcast net.commitBcast) :
    (∀ {C_vec : Fin (d + 1) → G}, (net.onInput dealer codec i .pollCommit).1 =
      some (.commitOut (.delivered (some C_vec))) → net.commitBcast.submitted = some C_vec) ∧
    (net.onInput dealer codec i .pollCommit).2 = net := by
  refine ⟨fun hp => ?_, by simp [VSSNetState.onInput, BroadcastState.onInput]⟩
  rcases hon.2 with h0 | ⟨m, hm, ho⟩
  · dsimp only [VSSNetState.onInput, BroadcastState.onInput] at hp
    rw [h0] at hp; split_ifs at hp <;> cases hp
  · dsimp only [VSSNetState.onInput, BroadcastState.onInput] at hp
    rw [ho] at hp; split_ifs at hp
    · cases hp; exact hm
    · cases hp

private theorem recvShare_net_props {n : ℕ} {dealer : Fin n} {F G : Type} {d : ℕ}
    (codec : ShareCodec F) (i : Fin n) (net : VSSNetState n F G d) :
    let r2 := (net.onInput dealer codec i .recvShare).2
    r2.commitBcast = net.commitBcast ∧ r2.complainBcast = net.complainBcast ∧
    r2.resolveBcast = net.resolveBcast ∧ r2.openBcast = net.openBcast ∧
    (∀ j, (r2.shareChan j).msg = (net.shareChan j).msg) ∧
    (∀ j, (net.shareChan j).msg = none → (r2.shareChan j).msg = none ∧
      (r2.shareChan j).live = (net.shareChan j).live ∧
      (r2.shareChan j).delivered = (net.shareChan j).delivered) := by
  refine ⟨by simp [VSSNetState.onInput], by simp [VSSNetState.onInput],
    by simp [VSSNetState.onInput], by simp [VSSNetState.onInput], fun j => ?_, fun j hj => ?_⟩
  · simp only [VSSNetState.onInput]; rcases eq_or_ne j i with rfl | hji
    · by_cases hdel : (net.shareChan j).delivered <;> simp [SmtState.input, hdel]
    · simp [hji]
  · simp only [VSSNetState.onInput]; rcases eq_or_ne j i with rfl | hji
    · simp [hj, SmtState.input]
    · simp [hji, hj]

private abbrev HonestStepRel {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (st : VSSSimState n F G params)
    (stF : VSSState n F) (q : VSSHybridNetQ n) : Prop :=
  (PMF.pure (honestProj params codec C hT (st, stF))).bind (fun s₁ =>
      Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
        (.inr (.inr (.inl q)))).run s₁)) =
    (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle
      (.inr (.inr (.inl q)))).run (st, stF))).bind
      (fun y => (PMF.pure (honestProj params codec C hT y.2)).map fun s₁ => (y.1, s₁)) ∧
  ∀ y ∈ (Machine.closeEval (((execMachine (fvssCommitted n dealer F G g).toProtocol
      (vssSim n dealer F G params g codec) κ C).handle
      (.inr (.inr (.inl q)))).run (st, stF))).support,
    InvHonest dealer params g codec C hT y.2.1 y.2.2

private theorem invHonest_recvShare {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    (i : Fin n) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    InvHonest dealer params g codec C hT
      { st with net := (st.net.onInput dealer codec i .recvShare).2 } stF :=
  let ⟨hc, hco, hr, _, hm, hnone⟩ := recvShare_net_props (dealer := dealer) codec i st.net
  inv.of_shareChan hc hco hr hm fun hn j =>
    let ⟨_, _, _, _, _, _, h7⟩ := inv.notSent hn
    let ⟨_, e2, e3⟩ := hnone j (h7 j).1
    ⟨e2.trans (h7 j).2.1, e3.trans (h7 j).2.2⟩

private theorem pollCommit_honest_cases {n : ℕ} {dealer : Fin n} {F G : Type} {d : ℕ}
    {codec : ShareCodec F} {i : Fin n} {net : VSSNetState n F G d}
    (hon : HonestBcast net.commitBcast) :
    (net.onInput dealer codec i .pollCommit).1 = none ∨
      ∃ Cv, (net.onInput dealer codec i .pollCommit).1 =
        some (.commitOut (.delivered (some Cv))) := by
  dsimp only [VSSNetState.onInput, BroadcastState.onInput]
  split_ifs
  · cases ho : net.commitBcast.outcome with
    | none => simp
    | some mv => cases mv with
      | none => exact False.elim (honestBcast_ne_some_none hon ho)
      | some Cv => exact Or.inr ⟨Cv, by simp⟩
  · exact Or.inl rfl

private theorem pollResolve_honest_cases {n : ℕ} {dealer : Fin n} {F G : Type} [Field F] {d : ℕ}
    {codec : ShareCodec F} {i : Fin n} {net : VSSNetState n F G d}
    (hon : HonestBcast net.resolveBcast) :
    (net.onInput dealer codec i .pollResolve).1 = none ∨
      ∃ rm, (net.onInput dealer codec i .pollResolve).1 =
        some (.resolveOut (.delivered (some rm))) := by
  dsimp only [VSSNetState.onInput, BroadcastState.onInput]
  split_ifs
  · cases ho : net.resolveBcast.outcome with
    | none => simp
    | some mv => cases mv with
      | none => exact False.elim (honestBcast_ne_some_none hon ho)
      | some rm => exact Or.inr ⟨rm, by simp⟩
  · exact Or.inl rfl

private theorem invHonest_step_partyCheck_noop {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F} (hchk : st.hybrid.checked i = false)
    (inv : InvHonest dealer params g codec C hT st stF)
    (hno : ¬(st.hybrid.dealerSent = true ∧ (∃ C_vec, (st.net.onInput dealer codec i .pollCommit).1 =
      some (.commitOut (.delivered (some C_vec)))) ∧ (st.net.shareChan i).delivered = true)) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepPartyCheck i) := by
  let r2 := (st.net.onInput dealer codec i .recvShare).2
  have hpc := honestBcast_commit_poll (dealer := dealer) (codec := codec) (i := i) inv.commitHonest
  have hSim : ((vssSim n dealer F G params g codec κ C).handle
      (.inr (.inl (.stepPartyCheck i)))).run st =
      pure (.inr (.inl .ack), { st with net := r2 }) := by
    simp only [vssSim, simStepPartyCheck, hi, hchk, hd, ↓reduceIte, hpc.2, StateT.run, r2]
    rcases pollCommit_honest_cases inv.commitHonest
        (dealer := dealer) (codec := codec) (i := i) with hp | ⟨C_vec, hp⟩
    · simp [hp]
    · have hds := inv.sent_of_commit (hpc.1 hp)
      have hdelF : (st.net.shareChan i).delivered = false :=
        Bool.eq_false_iff.mpr fun hdel => hno ⟨hds, ⟨C_vec, hp⟩, hdel⟩
      simp [hp, show (st.net.onInput dealer codec i .recvShare).1 = none by
        simp [VSSNetState.onInput, SmtState.input, hdelF]]
  refine step_of_pure_eq (honestProj params codec C hT) ?_
    (closeEval_exec_ideal_pure hSim)
    (invHonest_recvShare i inv)
  erw [closeEval_real_stepPartyCheck]
  by_cases hds : st.hybrid.dealerSent = true
  · obtain ⟨s, σT, hsub, hsim, _, hmsg⟩ := inv.sentOk hds
    have hp1 := overrideSharesNet_nonShare dealer params codec C (rSimOf params C hT s σT) s
      i .pollCommit trivial st.net
    have hp2 := overrideSharesNet_recvShare dealer params codec C (rSimOf params C hT s σT) s
      (σ := fun j => if j ∈ vssSimT params C then σT j else 0) hi st.net (hmsg i)
    have hnetR : overrideSharesNet params codec C (rSimOf params C hT s σT) s r2 =
        honestNetOf params codec C hT
          { hybrid := st.hybrid, net := r2, simTShares := some σT } stF := by
      simp [honestNetOf, hds, hsub]; rfl
    dsimp only [stepPartyCheckPure, honestProj]
    rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim]
    simp only [hi, ↓reduceIte, honestHybridOf, hds, hchk, Bool.false_eq_true, hsub, hsim,
      hp1.1, hp1.2, hpc.2, hp2.1, hp2.2.1]
    rcases pollCommit_honest_cases inv.commitHonest
        (dealer := dealer) (codec := codec) (i := i) with hp | ⟨C_vec, hp⟩
    · rw [hp]
      cases hdel : (st.net.shareChan i).delivered <;> rw [hnetR]
    · have hdelF : (st.net.shareChan i).delivered = false :=
        Bool.eq_false_iff.mpr fun hd1 => hno ⟨hds, ⟨C_vec, hp⟩, hd1⟩
      rw [hp]
      simp only [hdelF, Bool.false_eq_true, ↓reduceIte]
      rw [hnetR]
  · have hdsF : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
    simp only [hi, ↓reduceIte, stepPartyCheckPure, honestProj, honestHybridOf, honestNetOf, hchk,
      hdsF, Bool.false_eq_true]
    rcases pollCommit_honest_cases inv.commitHonest
        (dealer := dealer) (codec := codec) (i := i) with hp | ⟨C_vec, hp⟩
    · simp only [hp]
      cases (st.net.onInput dealer codec i .recvShare).1 <;> rfl
    · exact absurd (inv.sent_of_commit (hpc.1 hp)) hds

private theorem complainHonest_sendComplain_false {n : ℕ} {dealer : Fin n} {F G : Type}
    [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card =
      params.threshold} {st : VSSSimState n F G params} {stF : VSSState n F} (i : Fin n)
    (inv : InvHonest dealer params g codec C hT st stF) :
    ∀ j ∉ C, HonestBcast ((st.net.onInput dealer codec i (.sendComplain false)).2.complainBcast j) ∧
      (((st.net.onInput dealer codec i (.sendComplain false)).2.complainBcast j).submitted = none ∨
        ((st.net.onInput dealer codec i (.sendComplain false)).2.complainBcast j).submitted =
          some false) ∧
      (Function.update st.hybrid.checked i true j = true ↔
        ((st.net.onInput dealer codec i (.sendComplain false)).2.complainBcast j).submitted =
          some false) := fun j hj => by
  simp only [VSSNetState.onInput]; rcases eq_or_ne j i with rfl | hji
  · have hsubf : ((BroadcastState.onInput j j (.broadcast false)
        (st.net.complainBcast j)).2).submitted = some false := by
      rcases (inv.complainHonest j hj).2.1 with hno | hsf
      · have ho := (inv.complainHonest j hj).1.2.elim id fun ⟨_, hm, _⟩ => by
          rw [hno] at hm; cases hm
        dsimp only [BroadcastState.onInput]; rw [hno, ho]; simp [Option.isNone_none]
      · dsimp only [BroadcastState.onInput]; rw [hsf]; simp [Option.isNone_some, hsf]
    simp only [Function.update_self]
    exact ⟨honestBcast_onInput (inv.complainHonest j hj).1 (Or.inr rfl), Or.inr hsubf,
      ⟨fun _ => hsubf, fun _ => trivial⟩⟩
  · have hc := inv.complainHonest j hj; simp only [Function.update_of_ne hji]; exact hc

private theorem invHonest_step_partyCheck_complain {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F} (hchk : st.hybrid.checked i = false)
    (inv : InvHonest dealer params g codec C hT st stF) (hds : st.hybrid.dealerSent = true)
    {C_vec : Fin (params.threshold + 1) → G}
    (hCvec : (st.net.onInput dealer codec i .pollCommit).1 =
      some (.commitOut (.delivered (some C_vec))))
    (hdel : (st.net.shareChan i).delivered = true) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepPartyCheck i) := by
  obtain ⟨s, σT, hsub, hsim, hcb, hmsg⟩ := inv.sentOk hds
  have hpc := honestBcast_commit_poll (dealer := dealer) (codec := codec) (i := i) inv.commitHonest
  have hCeq : C_vec = Shamir.Feldman.commit params g (rSimOf params C hT s σT) s :=
    Option.some.inj ((hpc.1 hCvec).symm.trans hcb)
  let r2 := (st.net.onInput dealer codec i .recvShare).2
  let r3 := (r2.onInput dealer codec i (.sendComplain false)).2
  have hp1 := overrideSharesNet_nonShare dealer params codec C (rSimOf params C hT s σT) s
    i .pollCommit trivial st.net
  have hp2 := overrideSharesNet_recvShare dealer params codec C (rSimOf params C hT s σT) s
    (σ := fun j => if j ∈ vssSimT params C then σT j else 0) hi st.net (hmsg i)
  have hp3 := overrideSharesNet_nonShare dealer params codec C (rSimOf params C hT s σT) s
    i (.sendComplain false) trivial r2
  have hInv2 : InvHonest dealer params g codec C hT { st with net := r2 } stF :=
    invHonest_recvShare i inv
  have hcom3 := complainHonest_sendComplain_false (st := { st with net := r2 }) i hInv2
  let st' : VSSSimState n F G params :=
    { hybrid := { st.hybrid with checked := Function.update st.hybrid.checked i true }
      net := r3, simTShares := st.simTShares }
  have hInv' : InvHonest dealer params g codec C hT st' stF :=
    { hInv2 with
      notSent := fun hn => False.elim (hn hds), notSentChecked := fun hn => False.elim (hn hds)
      resolveSubmitted := fun rm hr => by
        obtain ⟨s', σ', hs', hsim', compl, hck, hhas, hrm⟩ := hInv2.resolveSubmitted rm hr
        refine ⟨s', σ', hs', hsim', compl, fun k => ?_, hhas, hrm⟩
        have heq : (r3.complainBcast k).outcome = (r2.complainBcast k).outcome := by
          simp only [r3, VSSNetState.onInput]
          rcases eq_or_ne k i with rfl | hki
          · simp only [Function.update_self, BroadcastState.onInput]
            split_ifs <;> rfl
          · simp only [Function.update_of_ne hki]
        exact heq ▸ hck k
      complainHonest := hcom3
      dealTrue := fun j hj hdt =>
        ⟨by rcases eq_or_ne j i with rfl | hji <;>
              [simp [st']; simpa [st', hji] using (hInv2.dealTrue j hj hdt).1],
          (hInv2.dealTrue j hj hdt).2⟩ }
  refine step_of_pure_eq (honestProj params codec C hT) ?_
    (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (st' := st') (by
      simp [vssSim, simStepPartyCheck, hi, hchk, hd, hCvec, hpc.2, hp2.2.2, hdel, r2, r3, st',
        StateT.run])) hInv'
  erw [closeEval_real_stepPartyCheck]
  have hnetR : overrideSharesNet params codec C (rSimOf params C hT s σT) s r3 =
      honestNetOf params codec C hT { hybrid := st'.hybrid, net := r3, simTShares := some σT }
        stF := by
    simp [st', honestNetOf, hds, hsub]; rfl
  have hps : Function.update (fun j => if st.hybrid.checked j = true then
        some (Shamir.share params (rSimOf params C hT s σT) s j) else none) i
      (some (Shamir.share params (rSimOf params C hT s σT) s i)) = fun j =>
      if Function.update st.hybrid.checked i true j = true then
        some (Shamir.share params (rSimOf params C hT s σT) s j) else none := funext fun j => by
    rcases eq_or_ne j i with rfl | hji <;> simp [Function.update, *]
  dsimp only [stepPartyCheckPure, honestProj]
  rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim]
  dsimp only [r2, r3] at hp3 hnetR
  simp only [hi, ↓reduceIte, honestHybridOf, hds, hchk, Bool.false_eq_true, hsub, hsim,
    hp1.1, hp1.2, hpc.2, hCvec, hp2.1, hp2.2.1, hdel, codec.dec_enc, hCeq,
    Shamir.Feldman.verifyShare_commit, hp3.2, hnetR]
  congr 1
  simp only [st', hds, hsim, r3, r2, ↓reduceIte, hps]

private theorem invHonest_step_partyCheck {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepPartyCheck i) := by
  by_cases hact : i ∈ C ∨ st.hybrid.checked i = true
  · have hSim : ((vssSim n dealer F G params g codec κ C).handle
        (.inr (.inl (.stepPartyCheck i)))).run st = pure (.inr (.inl .ack), st) := by
      rcases hact with hi | hchk
      · simp [vssSim, simStepPartyCheck, hd, hi, StateT.run]
      · simp [vssSim, simStepPartyCheck, hd, hchk, StateT.run]
    refine step_of_pure_eq (honestProj params codec C hT) ?_
      (closeEval_exec_ideal_pure hSim) inv
    erw [closeEval_real_stepPartyCheck]
    rcases hact with hi | hchk
    · simp [honestProj, hi]; rfl
    · by_cases hi : i ∈ C
      · simp [hi]; rfl
      · simp [hi, stepPartyCheckPure, honestProj, honestHybridOf, hchk]; rfl
  · push Not at hact; obtain ⟨hi, hchk⟩ := hact
    have hchkF : st.hybrid.checked i = false := Bool.eq_false_iff.mpr hchk
    by_cases hds : st.hybrid.dealerSent = true
    · by_cases hcond : (∃ C_vec, (st.net.onInput dealer codec i .pollCommit).1 =
          some (.commitOut (.delivered (some C_vec)))) ∧ (st.net.shareChan i).delivered = true
      · obtain ⟨⟨_, hCvec⟩, hdel⟩ := hcond
        exact invHonest_step_partyCheck_complain dealer params g codec κ C hd hT i hi hchkF inv
          hds hCvec hdel
      · exact invHonest_step_partyCheck_noop dealer params g codec κ C hd hT i hi hchkF inv
          fun h => hcond ⟨h.2.1, h.2.2⟩
    · exact invHonest_step_partyCheck_noop dealer params g codec κ C hd hT i hi hchkF inv
        fun h => hds h.1

private theorem commit_eval_zero {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (params : Shamir.Params F (Fin n)) (g : G) (r : Shamir.Randomness params) (s : F) :
    Shamir.Feldman.commit params g r s 0 = s • g := by
  rw [Shamir.Feldman.commit_eq_commitPoly, Shamir.Feldman.commitPoly]
  rw [Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero, eval_zero_sharingPolynomial]

private theorem honestNetOf_openBcast {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (st : VSSSimState n F G params)
    (stF : VSSState n F) :
    (honestNetOf params codec C hT st stF).openBcast = st.net.openBcast := by
  dsimp only [honestNetOf]; split_ifs <;> try rfl
  cases stF.submitted <;> cases st.simTShares <;> rfl

private theorem honestBcast_resolve_poll {n : ℕ} {dealer : Fin n} {F G : Type} {d : ℕ}
    {codec : ShareCodec F} {i : Fin n} {net : VSSNetState n F G d}
    (hon : HonestBcast net.resolveBcast) :
    (∀ {rm : Fin n → Option F}, (net.onInput dealer codec i .pollResolve).1 =
      some (.resolveOut (.delivered (some rm))) → net.resolveBcast.submitted = some rm) ∧
    (net.onInput dealer codec i .pollResolve).2 = net := by
  refine ⟨fun hp => ?_, by simp [VSSNetState.onInput, BroadcastState.onInput]⟩
  rcases hon.2 with h0 | ⟨m, hm, ho⟩
  · dsimp only [VSSNetState.onInput, BroadcastState.onInput] at hp; rw [h0] at hp
    split_ifs at hp <;> cases hp
  · dsimp only [VSSNetState.onInput, BroadcastState.onInput] at hp; rw [ho] at hp
    split_ifs at hp
    · cases hp; exact hm
    · cases hp

private theorem honest_compl_true_mem_corrupt {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) (k : Fin n)
    (hk : (st.net.complainBcast k).outcome = some (some true)) : k ∈ C := by
  by_contra hkC
  rcases (inv.complainHonest k hkC).1.2 with hn | ⟨m, hm, ho⟩
  · simp [hn] at hk
  · rw [hk, Option.some.injEq, Option.some.injEq] at ho
    rcases (inv.complainHonest k hkC).2.1 with hs | hs
    · rw [hs] at hm; cases hm
    · rw [← ho, hs] at hm; cases hm

private theorem pollComplainMap_true_mem_corrupt {n : ℕ} {dealer : Fin n} {F G : Type}
    [Field F] [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)}
    {g : G} {codec : ShareCodec F} {C : Finset (Fin n)}
    {hT : (vssSimT params C).card = params.threshold} {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF) {i j : Fin n}
    {compl : Fin n → Option Bool} (hpc : pollComplainMap i st.net = some compl)
    (hj : compl j = some true) : j ∈ C := by
  obtain ⟨hk, hkeq⟩ := pollComplainMap_props i hpc
  have hjk := congrFun hkeq j
  refine honest_compl_true_mem_corrupt inv j ?_
  cases ho : (st.net.complainBcast j).outcome with
  | none => simpa [ho] using hk j
  | some c =>
    rw [hj, ho, Option.getD_some] at hjk
    rw [hjk]

private theorem pollComplainMap_overrideSharesNet {n : ℕ} {F G : Type} [Field F]
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (C : Finset (Fin n))
    (r : Shamir.Randomness params) (s : F) (k : Fin n)
    (stN : VSSNetState n F G params.threshold) :
    pollComplainMap k (overrideSharesNet params codec C r s stN) = pollComplainMap k stN :=
  rfl

private theorem invHonest_step_dealerResolve_noop {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF)
    (hS : ((vssSim n dealer F G params g codec κ C).handle
      (.inr (.inl .stepDealerResolve))).run st = pure (.inr (.inl .ack), st))
    (hR : stepDealerResolvePure dealer params codec (honestHybridOf params C hT st stF)
        (honestNetOf params codec C hT st stF) =
      honestProj params codec C hT (st, stF)) :
    HonestStepRel dealer params g codec κ C hT st stF .stepDealerResolve :=
  step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_stepDealerResolve]; simp [hd, hR]; rfl)
    (closeEval_exec_ideal_pure hS) inv

private theorem invHonest_step_dealerResolve_active {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) (hdrF : st.hybrid.dealerResolved ≠ true)
    (hds : st.hybrid.dealerSent = true) {compl : Fin n → Option Bool}
    (hpc : pollComplainMap dealer st.net = some compl) (hc : hasComplaint compl = true) :
    HonestStepRel dealer params g codec κ C hT st stF .stepDealerResolve := by
  have hdr0 : st.hybrid.dealerResolved = false := Bool.eq_false_iff.mpr hdrF
  obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
  let r := rSimOf params C hT s σT
  let resMap : Fin n → Option F := fun j => if compl j == some true then some (σT j) else none
  let r' := (st.net.onInput dealer codec dealer (.sendResolve resMap)).2
  have hp := overrideSharesNet_nonShare dealer params codec C r s dealer (.sendResolve resMap)
    trivial st.net
  have hres_eq : (fun j => if compl j == some true then some (Shamir.share params r s j)
      else none) = resMap := funext fun j => by
    by_cases hj : compl j = some true
    · have hjC := pollComplainMap_true_mem_corrupt inv hpc hj
      simp [resMap, hj, share_rSimOf params C hT s σT (vssSimT_subset hC hjC), r]
    · simp [resMap, hj]
  let st' : VSSSimState n F G params :=
    { st with hybrid := { st.hybrid with dealerResolved := true }, net := r' }
  have hsub0 := inv.notResolved hdrF
  have hno0 : st.net.resolveBcast.outcome = none :=
    inv.resolveHonest.2.elim id fun ⟨_, hm, _⟩ => by rw [hsub0] at hm; cases hm
  have hInv' : InvHonest dealer params g codec C hT st' stF :=
    { inv with
      notSent := fun hn => False.elim (hn hds), notSentChecked := fun hn => False.elim (hn hds)
      notResolved := fun hn => False.elim (hn rfl)
      resolveHonest := by
        simpa [st', r', VSSNetState.onInput] using
          honestBcast_onInput inv.resolveHonest (Or.inr rfl)
      resolveSubmitted := fun rm hrm => by
        dsimp only [st'] at hrm
        exact ⟨s, σT, hsub, hsim, compl, fun k =>
          ⟨congrFun (pollComplainMap_props dealer hpc).2 k, (pollComplainMap_props dealer hpc).1 k⟩,
          hc, Option.some.inj (hrm.symm.trans (by
            simp [r', resMap, VSSNetState.onInput, BroadcastState.onInput, hsub0, hno0,
              Option.isNone_none]))⟩ }
  refine step_of_pure_eq (honestProj params codec C hT) ?_
      (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
    simp [vssSim, simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hc, StateT.run, resMap, r',
      st'])) hInv'
  erw [closeEval_real_stepDealerResolve]
  have hnet0 := overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim
  have hnetR : overrideSharesNet params codec C r s r' = honestNetOf params codec C hT
      { hybrid := st'.hybrid, net := r', simTShares := some σT } stF := by
    simp [st', honestNetOf, hds, hsub, r]; rfl
  dsimp only [stepDealerResolvePure, honestProj]; rw [hnet0, pollComplainMap_overrideSharesNet]
  dsimp only [r, resMap, r', st'] at hres_eq hp hnetR
  simp only [hd, ↓reduceIte, honestHybridOf, hds, hdr0, Bool.false_eq_true, hsub, hsim,
    hpc, hc, hres_eq, hp.2, hnetR, st', r']; rfl

private theorem invHonest_step_dealerResolve {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    HonestStepRel dealer params g codec κ C hT st stF .stepDealerResolve := by
  by_cases hnoop : st.hybrid.dealerResolved = true ∨ ¬st.hybrid.dealerSent
  · have hnoop' : st.hybrid.dealerResolved = true ∨ st.hybrid.dealerSent = false :=
      hnoop.imp id Bool.eq_false_iff.mpr
    exact invHonest_step_dealerResolve_noop dealer params g codec κ C hd hT inv
      (by rcases hnoop' with h | h <;> simp [vssSim, simStepDealerResolve, hd, h, StateT.run])
      (by rcases hnoop' with h | h <;> simp [stepDealerResolvePure, honestProj, honestHybridOf, h])
  · push Not at hnoop; obtain ⟨hdrF, hds⟩ := hnoop
    have hdr0 : st.hybrid.dealerResolved = false := Bool.eq_false_iff.mpr hdrF
    obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
    have hnet0 := overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim
    cases hpc : pollComplainMap dealer st.net with
    | none =>
      exact invHonest_step_dealerResolve_noop dealer params g codec κ C hd hT inv
        (by simp [vssSim, simStepDealerResolve, hd, hdr0, hds, hsim, hpc, StateT.run])
        (by dsimp only [stepDealerResolvePure, honestProj]
            rw [hnet0, pollComplainMap_overrideSharesNet]
            simp [honestHybridOf, hds, hdr0, hsub, hsim, hpc])
    | some compl =>
      by_cases hc : hasComplaint compl = true
      · exact invHonest_step_dealerResolve_active dealer params g codec κ C hd hC hT inv hdrF hds
          hpc hc
      · have hcf : hasComplaint compl = false := Bool.eq_false_iff.mpr hc
        exact invHonest_step_dealerResolve_noop dealer params g codec κ C hd hT inv
          (by simp [vssSim, simStepDealerResolve, hd, hdr0, hds, hsim, hpc, hcf, StateT.run])
          (by dsimp only [stepDealerResolvePure, honestProj]
              rw [hnet0, pollComplainMap_overrideSharesNet]
              simp [honestHybridOf, hds, hdr0, hsub, hsim, hpc, hcf])

private theorem finishDeal_validResMap_honest {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {i : Fin n} {st : VSSSimState n F G params} {stF : VSSState n F}
    (hC : C.card ≤ params.threshold) (inv : InvHonest dealer params g codec C hT st stF)
    {s : F} {σT : Fin n → F} (hsim : st.simTShares = some σT) {compl : Fin n → Option Bool}
    {rm : Fin n → Option F} (hpc : pollComplainMap i st.net = some compl)
    (hrr : (st.net.onInput dealer codec i .pollResolve).1 =
      some (.resolveOut (.delivered (some rm)))) :
    validResMap params g (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s) compl rm =
      true := by
  obtain ⟨_, _, _, hsim', _, hck₀, _, hrm⟩ := inv.resolveSubmitted rm
    ((honestBcast_resolve_poll (dealer := dealer) (codec := codec) (i := i)
      inv.resolveHonest).1 hrr)
  rw [validResMap, List.all_eq_true]
  intro j _
  by_cases hc : compl j = some true
  · have hjC := pollComplainMap_true_mem_corrupt inv hpc hc
    have hrmj : rm j = some (σT j) := by
      rw [hrm, Option.some.inj (hsim.symm.trans hsim')]
      simp [(hck₀ j).1, ← congrFun (pollComplainMap_props i hpc).2 j, hc]
    simp [hc, hrmj, ← share_rSimOf params C hT s σT (vssSimT_subset hC hjC),
      Shamir.Feldman.verifyShare_commit]
  · simp [hc]

private theorem finishDeal_honest_cases {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)} {hT : (vssSimT params C).card = params.threshold}
    {i : Fin n} (hi : i ∉ C) (hC : C.card ≤ params.threshold) {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF)
    (hdoN : st.hybrid.dealOut i = none) :
    stepFinishDealPure dealer params g codec i st.hybrid st.net = (st.hybrid, st.net) ∨
      ∃ s σT, st.hybrid.dealerSent = true ∧ stF.submitted = some s ∧ st.simTShares = some σT ∧
        st.hybrid.checked i = true ∧
        (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealOut i = some true ∧
        (stepFinishDealPure dealer params g codec i st.hybrid st.net).2 = st.net ∧
        (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealCommit i =
          some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s) := by
  have hcp := honestBcast_commit_poll (dealer := dealer) (codec := codec) (i := i) inv.commitHonest
  have hpr2 := (honestBcast_resolve_poll (dealer := dealer) (codec := codec) (i := i)
    inv.resolveHonest).2
  dsimp only [stepFinishDealPure]
  simp only [hdoN, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hcp.2]
  rcases pollCommit_honest_cases inv.commitHonest (dealer := dealer) (codec := codec) (i := i) with
    hrc | ⟨Cv, hrc⟩
  · simp [hrc]
  have hds := inv.sent_of_commit (hcp.1 hrc)
  obtain ⟨s, σT, hsub, hsim, hcb, _⟩ := inv.sentOk hds
  obtain rfl : Cv = Shamir.Feldman.commit params g (rSimOf params C hT s σT) s :=
    Option.some.inj ((hcp.1 hrc).symm.trans hcb)
  simp only [hrc]
  cases hpc : pollComplainMap i st.net with
  | none => simp
  | some compl =>
    obtain ⟨⟨-, hout⟩, hsub', hchk⟩ := inv.complainHonest i hi
    replace hchk := hchk.mpr <| hsub'.resolve_left fun hn => by
      rcases hout with h0 | ⟨_, hm, _⟩
      · simpa [h0] using (pollComplainMap_props i hpc).1 i
      · simp [hn] at hm
    cases hhc : hasComplaint compl with
    | false => refine Or.inr ⟨s, σT, hds, hsub, hsim, hchk, ?_, ?_, ?_⟩ <;> simp [hhc]
    | true =>
      simp only [hhc, hpr2]
      rcases pollResolve_honest_cases inv.resolveHonest (dealer := dealer) (codec := codec)
          (i := i) with hrr | ⟨rm, hrr⟩
      · simp [hrr, finishDealOfReplies]
      · have hvr := finishDeal_validResMap_honest hC inv (s := s) hsim hpc hrr
        refine Or.inr ⟨s, σT, hds, hsub, hsim, hchk, ?_, rfl, ?_⟩ <;>
          simp [hrr, hvr, finishDealOfReplies]

private theorem stepFinishDealPure_honest_eq {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (hT : (vssSimT params C).card = params.threshold)
    (i : Fin n) (hi : i ∉ C) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
    stepFinishDealPure dealer params g codec i (honestHybridOf params C hT st stF)
        (honestNetOf params codec C hT st stF) =
      honestProj params codec C hT ({ st with hybrid := p.1, net := p.2 }, stF) ∧
    p.1.partyShare = st.hybrid.partyShare := by
  have hpc_p := honestBcast_commit_poll
    (dealer := dealer) (codec := codec) (i := i) inv.commitHonest
  have hpc2 := hpc_p.2
  by_cases hdo : (st.hybrid.dealOut i).isSome
  · simp [stepFinishDealPure, honestProj, honestHybridOf, hdo]
  · by_cases hds : st.hybrid.dealerSent = true
    · obtain ⟨s, σT, hsub, hsim, _, _⟩ := inv.sentOk hds
      let r := rSimOf params C hT s σT
      have hp1 := overrideSharesNet_nonShare dealer params codec C r s i .pollCommit trivial st.net
      have hp3 := overrideSharesNet_nonShare dealer params codec C r s i .pollResolve trivial st.net
      dsimp only [r] at hp1 hp3
      have hnet0 := overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim
      dsimp only [stepFinishDealPure, honestProj, honestHybridOf]
      simp only [hdo, Bool.false_eq_true, ↓reduceIte]
      rcases pollCommit_honest_cases inv.commitHonest
          (dealer := dealer) (codec := codec) (i := i) with hrc | ⟨Cv, hrc⟩
      · rw [hnet0]
        exact ⟨by rw [hp1.1, hp1.2]; simp [hds, hsub, hsim, hrc, honestNetOf, overrideSharesNet],
          by simp [hrc]⟩
      · have hnc : ∀ {compl : Fin n → Option Bool}, pollComplainMap i st.net = some compl →
            (compl i == some true) = false := fun hpc => Bool.eq_false_iff.mpr fun hci =>
          hi (pollComplainMap_true_mem_corrupt inv hpc (beq_iff_eq.mp hci))
        rw [hnet0]
        simp only [hds, hsub, hsim, hp1.1, hp1.2, hrc, hpc2]
        rw [pollComplainMap_overrideSharesNet]
        cases hpc : pollComplainMap i st.net with
        | none =>
          exact ⟨by simp [honestNetOf, overrideSharesNet, hds, hsub], by simp⟩
        | some compl =>
          cases hhc : hasComplaint compl with
          | false =>
            exact ⟨by simp [hhc, honestNetOf, overrideSharesNet, hsub], by simp [hhc]⟩
          | true =>
            simp only [hhc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, finishDealOfReplies,
              hp3.1, hp3.2]
            rcases pollResolve_honest_cases inv.resolveHonest
                (dealer := dealer) (codec := codec) (i := i) with hrr | ⟨rm, hrr⟩
            · exact ⟨by simp [hrr, honestNetOf, overrideSharesNet, hds, hsub], by simp [hrr]⟩
            · simp only [hrr, hnc hpc, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
              by_cases hvr : validResMap params g Cv compl rm = true <;>
                exact ⟨by simp [hvr, honestNetOf, overrideSharesNet, hds, hsub], by simp [hvr]⟩
    · have hdsF : st.hybrid.dealerSent = false := Bool.eq_false_iff.mpr hds
      dsimp only [stepFinishDealPure, honestProj]
      simp only [honestHybridOf, honestNetOf, hdo, Bool.false_eq_true, ↓reduceIte, hdsF]
      rcases pollCommit_honest_cases inv.commitHonest
          (dealer := dealer) (codec := codec) (i := i) with hrc | ⟨Cv, hrc⟩
      · constructor <;> simp [hrc, hpc2, hdsF]
      · exact absurd (inv.sent_of_commit (hpc_p.1 hrc)) hds

private theorem invHonest_finishDeal_true_sync {n : ℕ} {dealer : Fin n} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] [DecidableEq G] {params : Shamir.Params F (Fin n)} {g : G}
    {codec : ShareCodec F} {C : Finset (Fin n)}
    {hT : (vssSimT params C).card = params.threshold} {st : VSSSimState n F G params}
    {stF : VSSState n F} (i : Fin n) (s : F) (hsub : stF.submitted = some s)
    (inv : InvHonest dealer params g codec C hT st stF) :
    let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
    let stF' : VSSState n F :=
      { stF with dealOutcome := some (some s), dealtDelivered := insert i stF.dealtDelivered }
    (∀ j, j ∈ stF'.openReqs → (∃ s', stF'.dealOutcome = some (some s')) ∧ j ∈ stF'.dealtDelivered) ∧
      ((∀ j ∉ C, p.1.openOut j = none ↔ j ∉ stF'.openDelivered) ∧
        (∀ j ∉ C, ∀ v, p.1.openOut j = some v → stF'.dealOutcome = some (some v))) := by
  obtain ⟨-, -, -, -, -, -, -, -, hoo, -⟩ :=
    stepFinishDealPure_fields dealer params g codec i st.hybrid st.net
  refine ⟨fun j hj => ⟨⟨s, rfl⟩, Finset.mem_insert_of_mem (inv.openReqDealt j hj).2⟩,
    ⟨fun j hj => by simpa [hoo] using inv.openOutSync.1 j hj, fun j hj v hv => by
      have hdo0 := inv.openOutSync.2 j hj v (hoo ▸ hv)
      rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hds'⟩
      · simp [h0] at hdo0
      · rw [Option.some.inj (hs'.symm.trans hsub)] at hds'
        rw [hds'] at hdo0
        exact hdo0⟩⟩

private theorem invHonest_step_finishDeal_true {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) (hdoN : st.hybrid.dealOut i = none)
    {s : F} {σT : Fin n → F} (hds : st.hybrid.dealerSent = true) (hsub : stF.submitted = some s)
    (hsim : st.simTShares = some σT) (hchk_i : st.hybrid.checked i = true)
    (hp : (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealOut i = some true)
    (hnet_eq : (stepFinishDealPure dealer params g codec i st.hybrid st.net).2 = st.net)
    (hcom_i : (stepFinishDealPure dealer params g codec i st.hybrid st.net).1.dealCommit i =
      some (Shamir.Feldman.commit params g (rSimOf params C hT s σT) s)) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepFinishDeal i) := by
  let p := stepFinishDealPure dealer params g codec i st.hybrid st.net
  have heq := (stepFinishDealPure_honest_eq params g codec C hT i hi inv).1
  obtain ⟨-, hfs, hfr, -, -, hfc, -, -, -, hfo, -⟩ :=
    stepFinishDealPure_fields dealer params g codec i st.hybrid st.net
  rw [hnet_eq] at heq
  have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl (.stepFinishDeal i)))).run
      st = (do let _ ← ProbOracleComp.query (.inr .finalizeDeal)
               let _ ← ProbOracleComp.query (.inr (.deliverDeal i))
               return (.inr (.inl .ack), { st with hybrid := p.1 })) := by
    simp [vssSim, simStepFinishDeal, StateT.run, hi, hdoN, hd, p, hp, hnet_eq]
  have hdo_step : ((stF.onBackdoor dealer (fun x => x • g) .finalizeDeal).2.onBackdoor dealer
      (fun x => x • g) (.deliverDeal i)).2 =
      { stF with dealOutcome := some (some s), dealtDelivered := insert i stF.dealtDelivered } := by
    rcases inv.dealOutcomeSync with h0 | ⟨s', hs', hdoF⟩
    · simp [VSSState.onBackdoor, hsub, hd, inv.corruptEq, h0]
    · simp [VSSState.onBackdoor, hsub, hdoF, Option.some.inj (hs'.symm.trans hsub)]
  let st' : VSSSimState n F G params := { st with hybrid := p.1 }
  have hInv' : InvHonest dealer params g codec C hT st'
      { stF with dealOutcome := some (some s), dealtDelivered := insert i stF.dealtDelivered } :=
    { inv with
      notSent := fun hn => False.elim (hn (hfs.trans hds))
      notSentChecked := fun hn => False.elim (hn (hfs.trans hds))
      sentOk := fun _ => inv.sentOk hds
      notResolved := fun hn => inv.notResolved (hfr ▸ hn)
      complainHonest := fun j hj => by simpa [st', p, hfc] using inv.complainHonest j hj
      dealOutcomeSync := Or.inr ⟨s, hsub, rfl⟩
      dealNone := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp [st', p, hp]
        · simpa [st', p, hji, (hfo j hji).1] using inv.dealNone j hj
      dealTrue := fun j hj hdt => by
        rcases eq_or_ne j i with rfl | hji
        · exact ⟨hfc ▸ hchk_i, s, σT, hsub, hsim, rfl, hcom_i⟩
        · have hne := hfo j hji
          obtain ⟨hc0, s', σ', a, b, _, d⟩ := inv.dealTrue j hj (hne.1 ▸ hdt)
          exact ⟨hfc ▸ hc0, s', σ', a, b,
            by rw [a] at hsub; cases hsub; rfl, hne.2.1 ▸ d⟩
      dealNeFalse := fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        · simp [st', p, hp]
        · exact (hfo j hji).1 ▸ inv.dealNeFalse j hj
      openReqDealt := (invHonest_finishDeal_true_sync i s hsub inv).1
      openOutSync := (invHonest_finishDeal_true_sync i s hsub inv).2 }
  exact step_of_pure_eq (honestProj params codec C hT)
    (by erw [closeEval_real_stepFinishDeal]
        simp only [hi, ↓reduceIte]
        exact congrArg (fun z => PMF.pure (Sum.inr (Sum.inl VSSHybridNetR.ack), z)) heq)
    (by rw [← hdo_step]
        exact closeEval_exec_ideal_two_backdoor dealer params g codec κ C _ st stF .finalizeDeal
          (.deliverDeal i) (.inr (.inl .ack), st') hS) hInv'

private theorem invHonest_step_finishDeal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hC : C.card ≤ params.threshold) (hT : (vssSimT params C).card = params.threshold)
    (i : Fin n) {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepFinishDeal i) := by
  by_cases hact : i ∈ C ∨ (st.hybrid.dealOut i).isSome
  · refine step_of_pure_eq (honestProj params codec C hT) ?_
      (closeEval_exec_ideal_pure (r := .inr (.inl .ack))
        (by simp [vssSim, simStepFinishDeal, StateT.run, hact])) inv
    erw [closeEval_real_stepFinishDeal]
    by_cases hi : i ∈ C
    · simp [hi]; rfl
    · simp [hi, stepFinishDealPure, honestProj, honestHybridOf, hact.resolve_left hi]; rfl
  · obtain ⟨hi, hdo⟩ := not_or.mp hact
    have hdoN : st.hybrid.dealOut i = none := Option.not_isSome_iff_eq_none.mp hdo
    rcases finishDeal_honest_cases hi hC inv hdoN with hp_eq | ⟨s, σT, hds, hsub, hsim, hchk, hp⟩
    · have heq := (stepFinishDealPure_honest_eq params g codec C hT i hi inv).1
      rw [hp_eq] at heq
      refine step_of_pure_eq (honestProj params codec C hT)
        (by erw [closeEval_real_stepFinishDeal]; simp [hi, honestProj, heq]; rfl)
        (closeEval_exec_ideal_pure (by
          simp [vssSim, simStepFinishDeal, hi, hdoN, hp_eq, StateT.run])) inv
    · exact invHonest_step_finishDeal_true dealer params g codec κ C hd hT i hi inv hdoN hds hsub
        hsim hchk hp.1 hp.2.1 hp.2.2

private theorem invHonest_step_open_active {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    (g : G) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) (hosF : st.hybrid.openSent i ≠ true)
    (hdo : st.hybrid.dealOut i = some true) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepOpen i) := by
  have hos : st.hybrid.openSent i = false := Bool.eq_false_iff.mpr hosF
  obtain ⟨hchk, s, σT, hsub, hsim, hdoF, _⟩ := inv.dealTrue i hi hdo
  have hds := inv.sent_of_dealOut hi hdo
  let r := rSimOf params C hT s σT
  let σ := Shamir.share params r s i
  let k := simOpenCont dealer params codec C i st
  have hS : ((vssSim n dealer F G params g codec κ C).handle (.inr (.inl (.stepOpen i)))).run st =
      ProbOracleComp.query (.inr .poll) >>= k := by
    simp [vssSim, simStepOpen, StateT.run, hi, hos, hdo, k]
  by_cases hmem : i ∈ stF.openReqs
  · let r' := (st.net.onInput dealer codec i (.sendOpen σ)).2
    let st' : VSSSimState n F G params :=
      { st with
        hybrid := { st.hybrid with openSent := Function.update st.hybrid.openSent i true },
        net := r' }
    have hp := overrideSharesNet_nonShare dealer params codec C r s i (.sendOpen σ) trivial st.net
    have hInv' : InvHonest dealer params g codec C hT st' stF :=
      { inv with
        notSent := fun hn => False.elim (hn hds), notSentChecked := fun hn => False.elim (hn hds) }
    have hret : k (.inr (.status (stF.status fun x => x • g))) = pure (.inr (.inl .ack), st') := by
      simp [k, simOpenCont, VSSState.status, inv.openReqHonest ⟨i, hi, hmem⟩, hdoF, hmem, hd,
        hsim, hT, r, rSimOf, σ, r', st']
    refine step_of_pure_eq (honestProj params codec C hT) ?_
      (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
        (.inr (.inl .ack), st') hS hret) hInv'
    erw [closeEval_real_stepOpen]
    have hnetR : overrideSharesNet params codec C r s r' = honestNetOf params codec C hT
        { hybrid := st'.hybrid, net := r', simTShares := some σT } stF := by
      simp [st', honestNetOf, hds, hsub, r]; rfl
    dsimp only [stepOpenPure, honestProj]
    rw [overrideSharesNet_eq_honestNetOf params codec C hT hds hsub hsim]
    dsimp only [r, σ, r', st'] at hp hnetR
    simp only [hi, ↓reduceIte, honestHybridOf, hmem, hos, hdo, hds, hsub, hsim, hchk, hp.2, hnetR,
      st', r, σ, r', decide_true, Bool.not_true, Bool.false_or]
    rfl
  · exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_stepOpen]
          simp [hi, stepOpenPure, honestProj, honestHybridOf, hmem]; rfl)
      (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepOpen i) st stF k
        (.inr (.inl .ack), st) hS (by simp [k, simOpenCont, VSSState.status, hmem])) inv

private theorem invHonest_step_open {n : ℕ} (dealer : Fin n) {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepOpen i) := by
  by_cases hskip : i ∈ C ∨ st.hybrid.openSent i = true ∨ st.hybrid.dealOut i ≠ some true
  · refine step_of_pure_eq (honestProj params codec C hT) ?_
        (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
      rcases hskip with hi | hos | hdo
      · simp [vssSim, simStepOpen, hi, StateT.run]
      · simp [vssSim, simStepOpen, hos, StateT.run]
      · simp [vssSim, simStepOpen, hdo, StateT.run])) inv
    erw [closeEval_real_stepOpen]; rcases hskip with hi | hos | hdo
    · simp [hi]; rfl
    · by_cases hi : i ∈ C
      · simp [hi]; rfl
      · simp [hi, stepOpenPure, honestProj, honestHybridOf, hos]; rfl
    · by_cases hi : i ∈ C
      · simp [hi]; rfl
      · have hno : i ∉ stF.openReqs := fun hm => by
          have hne := (inv.dealNone i hi).not.mpr (not_not.mpr (inv.openReqDealt i hm).2)
          cases hdi : st.hybrid.dealOut i with
          | none => exact hne hdi
          | some b => cases b with
            | false => exact inv.dealNeFalse i hi hdi
            | true => exact hdo hdi
        simp [hi, stepOpenPure, honestProj, honestHybridOf, hno]; rfl
  · push Not at hskip; obtain ⟨hi, hosF, hdo⟩ := hskip
    exact invHonest_step_open_active dealer params g codec κ C hd hT i hi inv hosF hdo

private theorem invHonest_step_finishOpen_true {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) (hi : i ∉ C)
    {st : VSSSimState n F G params} {stF : VSSState n F}
    (inv : InvHonest dealer params g codec C hT st stF) (hoo : ¬(st.hybrid.openOut i).isSome)
    (hdo : st.hybrid.dealOut i = some true) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepFinishOpen i) := by
  obtain ⟨_, s, σT, hsub, hsim, hdoF, hdc⟩ := inv.dealTrue i hi hdo
  have hds := inv.sent_of_dealOut hi hdo
  let Cv := Shamir.Feldman.commit params g (rSimOf params C hT s σT) s
  let k := simFinishOpenCont params g i Cv st
  have hS : ((vssSim n dealer F G params g codec κ C).handle
      (.inr (.inl (.stepFinishOpen i)))).run st = ProbOracleComp.query (.inr .poll) >>= k := by
    simp [vssSim, simStepFinishOpen, StateT.run, hi, hoo, hdo, hdc, Cv, k]
  have hpo : pollOpenMap i (honestNetOf params codec C hT st stF) = pollOpenMap i st.net := by
    unfold pollOpenMap; rw [honestNetOf_openBcast]
  by_cases hmem : i ∈ stF.openReqs
  · cases hrec : reconstructFromOpens params g Cv (pollOpenMap i st.net) with
    | none =>
      exact step_of_pure_eq (honestProj params codec C hT) (by
          erw [closeEval_real_stepFinishOpen]
          simp [hi, stepFinishOpenPure, honestProj, honestHybridOf, hoo, hmem, hdo, hdc, Cv, hpo,
            hrec]; rfl)
        (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepFinishOpen i) st stF k
          (.inr (.inl .ack), st) hS (by simp [k, simFinishOpenCont, VSSState.status, hrec])) inv
    | some v =>
      have hv : v = s := (smul_left_inj hg).mp
        ((reconstructFromOpens_smul_eq params g Cv _ hrec).trans (commit_eval_zero params g _ s))
      have hstF : (stF.onBackdoor dealer (fun x => x • g) (.deliverOpen i)).2 =
          { stF with openDelivered := insert i stF.openDelivered } := by
        simp [VSSState.onBackdoor, hdoF, inv.openReqHonest ⟨i, hi, hmem⟩,
          (inv.openReqDealt i hmem).2, hmem]
      let st' : VSSSimState n F G params := { st with
        hybrid := { st.hybrid with openOut := Function.update st.hybrid.openOut i (some v) } }
      have hInv' : InvHonest dealer params g codec C hT st'
          { stF with openDelivered := insert i stF.openDelivered } :=
        { inv with
          notSent := fun hn => False.elim (hn hds), notSentChecked := fun hn => False.elim (hn hds)
          openOutSync := openOutSync_deliverOpen C st.hybrid.openOut stF hv hdoF inv.openOutSync }
      refine step_of_pure_eq (honestProj params codec C hT)
        (by erw [closeEval_real_stepFinishOpen]
            simp only [hi, stepFinishOpenPure, honestProj, honestHybridOf, hoo, hmem, hdo, hdc,
              Cv, hpo, hrec, st']
            rfl)
        (by rw [← hstF]
            exact closeEval_exec_ideal_poll_backdoor dealer params g codec κ C (.stepFinishOpen i)
              st stF (.deliverOpen i) k (.inr (.inl .ack), st') hS
              (by simp [k, simFinishOpenCont, VSSState.status, hmem, hrec, st'])) hInv'
  · exact step_of_pure_eq (honestProj params codec C hT)
      (by erw [closeEval_real_stepFinishOpen]
          simp only [hi, stepFinishOpenPure, honestProj, honestHybridOf, hoo, hmem]
          rfl)
      (closeEval_exec_ideal_poll_ret dealer params g codec κ C (.stepFinishOpen i) st stF k
        (.inr (.inl .ack), st) hS (by simp [k, simFinishOpenCont, VSSState.status, hmem])) inv

private theorem invHonest_step_finishOpen {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hT : (vssSimT params C).card = params.threshold) (i : Fin n) {st : VSSSimState n F G params}
    {stF : VSSState n F} (inv : InvHonest dealer params g codec C hT st stF) :
    HonestStepRel dealer params g codec κ C hT st stF (.stepFinishOpen i) := by
  by_cases hskip : i ∈ C ∨ (st.hybrid.openOut i).isSome
  · refine step_of_pure_eq (honestProj params codec C hT) ?_
        (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
      rcases hskip with hi | hoo
      · simp [vssSim, simStepFinishOpen, hi, StateT.run]
      · simp [vssSim, simStepFinishOpen, hoo, StateT.run])) inv
    erw [closeEval_real_stepFinishOpen]; rcases hskip with hi | hoo
    · simp [hi]; rfl
    · by_cases hi : i ∈ C
      · simp [hi]; rfl
      · simp [hi, stepFinishOpenPure, honestProj, honestHybridOf, hoo]; rfl
  · push Not at hskip; obtain ⟨hi, hoo⟩ := hskip
    cases hdo : st.hybrid.dealOut i with
    | none =>
      refine step_of_pure_eq (honestProj params codec C hT) ?_
          (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
        simp [vssSim, simStepFinishOpen, hi, hoo, hdo, StateT.run])) inv
      erw [closeEval_real_stepFinishOpen]
      simp [hi, stepFinishOpenPure, honestProj, honestHybridOf, hoo, hdo]; rfl
    | some b => cases b with
      | false =>
        refine step_of_pure_eq (honestProj params codec C hT) ?_
            (closeEval_exec_ideal_pure (r := .inr (.inl .ack)) (by
          simp [vssSim, simStepFinishOpen, hi, hoo, hdo, StateT.run])) inv
        erw [closeEval_real_stepFinishOpen]
        simp [hi, stepFinishOpenPure, honestProj, honestHybridOf, hoo, hdo]; rfl
      | true => exact invHonest_step_finishOpen_true dealer params hg codec κ C hT i hi inv hoo hdo

private theorem eval_exec_vssProtocol_eq_ideal_honest {n : ℕ} (dealer : Fin n) {F G : Type}
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C) (hC : C.card ≤ params.threshold)
    {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  have hT := vssSimT_card hC
  refine eval_exec_vssProtocol_eq_of_kernel (InvHonest dealer params g codec C hT)
    (honestProj params codec C hT) (fun q st stF inv => ?_) (fun q st stF inv y hy => ?_) ?_
    (invHonest_init dealer params g codec κ C hd hT) program
  · rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact (invHonest_step_party dealer params g codec κ C hT i x inv).1
    · exact (invHonest_step_routedParty dealer params g codec κ C hT i x inv).1
    · exact (invHonest_step_dealer dealer params g codec κ C hd hC hT inv).1
    · exact (invHonest_step_partyCheck dealer params g codec κ C hd hT i inv).1
    · exact (invHonest_step_dealerResolve dealer params g codec κ C hd hC hT inv).1
    · exact (invHonest_step_finishDeal dealer params g codec κ C hd hC hT i inv).1
    · exact (invHonest_step_open dealer params g codec κ C hd hT i inv).1
    · exact (invHonest_step_finishOpen dealer params hg codec κ C hT i inv).1
    · exact (invHonest_step_subNet dealer params g codec κ C hd hT subQ inv).1
  · rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | (⟨⟩ | i | ⟨⟩ | i | i | i) | subQ⟩
    · exact (invHonest_step_party dealer params g codec κ C hT i x inv).2 y hy
    · exact (invHonest_step_routedParty dealer params g codec κ C hT i x inv).2 y hy
    · exact (invHonest_step_dealer dealer params g codec κ C hd hC hT inv).2 y hy
    · exact (invHonest_step_partyCheck dealer params g codec κ C hd hT i inv).2 y hy
    · exact (invHonest_step_dealerResolve dealer params g codec κ C hd hC hT inv).2 y hy
    · exact (invHonest_step_finishDeal dealer params g codec κ C hd hC hT i inv).2 y hy
    · exact (invHonest_step_open dealer params g codec κ C hd hT i inv).2 y hy
    · exact (invHonest_step_finishOpen dealer params hg codec κ C hT i inv).2 y hy
    · exact (invHonest_step_subNet dealer params g codec κ C hd hT subQ inv).2 y hy
  · simp only [honestProj, honestHybridOf, honestNetOf, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, and_true]
    congr 1
    funext j
    simp

private theorem eval_exec_vssProtocol_eq_ideal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hC : dealer ∉ C → C.card ≤ params.threshold)
    (hSum : dealer ∈ C → params.threshold + C.card < n) {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  by_cases hd : dealer ∈ C
  · exact eval_exec_vssProtocol_eq_ideal_corrupt dealer params hg codec κ C hd (hSum hd) program
  · exact eval_exec_vssProtocol_eq_ideal_honest dealer params hg codec κ C hd (hC hd) program

/-! ### 4. Public concrete UC realization and composition for `fvssCommitted` -/

/-- **Concrete `0`-error UC realization of `fvssCommitted` (dummy adversary):** in the statistical,
call-bounded, static-corruption, pull-only UC model, `vssProtocol` is identically distributed to
`(fvssCommitted, vssSim)` against every dummy-adversary environment (even call-unbounded) whenever
`dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold` and
`dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n`. -/
theorem vssProtocol_dummy_indistinguishableWithin (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucDummyGame (vssProtocol n dealer F G params g codec))
      (ucGame (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec))
      (fun (_ : ℕ) (_ : Resource) test =>
        (dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold) ∧
          (dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n))
      (fun _ _ => 0) := by
  intro κ _ test ⟨hC, hSum⟩
  have heq : ucDummyGame (vssProtocol n dealer F G params g codec) test κ =
      ucGame (fvssCommitted n dealer F G g).toProtocol
        (vssSim n dealer F G params g codec) test κ := by
    simp only [ucDummyGame, ucGame, exec_dummyAdversary]
    exact eval_exec_vssProtocol_eq_ideal dealer params hg codec κ test.corrupted hC hSum
      (test.env κ test.aux)
  simp [Game.advantage, heq]

/-- An adversary `A` of per-activation budget `qA` at `(κ, C)` compiles via `compSim (vssSim ...) A`
to a simulator of per-activation call budget `ucCompSimBound 2 qA` at `(κ, C)`. -/
theorem vssProtocol_compSim_isBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) {AdvQ AdvR : Type}
    (A : ExecAdversary n (VSSInput F) (VSSOutput F) (VSSFullNetQ n F G params.threshold)
      (VSSFullNetR n F G params.threshold) AdvQ AdvR)
    {κ : ℕ} {C : Finset (Fin n)} {qA : ℕ} (hA : (A κ C).IsBounded qA) :
    ((compSim (vssSim n dealer F G params g codec) A) κ C).IsBounded (ucCompSimBound 2 qA) :=
  hA.comp (vssSim_isBounded n dealer F G params g codec κ C)

/-- **Concrete `0`-error black-box UC realization of `fvssCommitted`:** for every adversary `A`
(even call-unbounded), `compSim (vssSim ...) A` achieves exact `0` distinguishing advantage against
every environment whenever `dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold` and
`dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n`. -/
theorem vssProtocol_compSim_indistinguishableWithin (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (VSSInput F) (VSSOutput F)
      (VSSFullNetQ n F G params.threshold) (VSSFullNetR n F G params.threshold) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (vssProtocol n dealer F G params g codec) A)
      (ucGame (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A))
      (fun (_ : ℕ) (_ : Resource) test =>
        (dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold) ∧
          (dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n))
      (fun _ _ => 0) := by
  intro κ r test htest
  change advantage (vssProtocol n dealer F G params g codec)
      (fvssCommitted n dealer F G g).toProtocol A
      (compSim (vssSim n dealer F G params g codec) A) test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compSim]
  exact vssProtocol_dummy_indistinguishableWithin n dealer F G params hg codec κ r
    ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩ htest

/-- Compiling an outer adversary `A` of budget `qA` at `(κ, C)` on top of `hybridSim (vssSim ...)`
gives per-activation call budget `ucCompSimBound 3 qA` at `(κ, C)`. -/
theorem vssProtocol_compose_sim_isBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F)
    {In Out NetQ NetR AdvQ AdvR : Type}
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (NetR ⊕ RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) AdvQ AdvR)
    {κ : ℕ} {C : Finset (Fin n)} {qA : ℕ} (hA : (A κ C).IsBounded qA) :
    ((compSim (hybridSim (vssSim n dealer F G params g codec)) A) κ C).IsBounded
      (ucCompSimBound 3 qA) :=
  hA.comp (hybridSim_isBounded_at (fun C' => vssSim_isBounded n dealer F G params g codec κ C') C)

/-- **Concrete `0`-error single-session UC composition with `vssProtocol`:** replacing
`vssProtocol` by `fvssCommitted.toProtocol` inside any hybrid protocol `ρ` incurs `0` distinguishing
error against every adversary `A` and environment whenever `test.corrupted` satisfies the
honest/corrupt dealer admissibility bounds. -/
theorem vssProtocol_compose_indistinguishableWithin (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    {In Out NetQ NetR AdvQ AdvR : Type}
    (ρ : HybridProtocol n In Out NetQ NetR (VSSInput F) (VSSOutput F))
    (A : ExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (NetR ⊕ RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold)) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (UC.compose ρ (vssProtocol n dealer F G params g codec)) A)
      (ucGame (UC.compose ρ (fvssCommitted n dealer F G g).toProtocol)
        (compSim (hybridSim (vssSim n dealer F G params g codec)) A))
      (fun (_ : ℕ) (_ : Resource) test =>
        (dealer ∉ test.corrupted → test.corrupted.card ≤ params.threshold) ∧
          (dealer ∈ test.corrupted → params.threshold + test.corrupted.card < n))
      (fun _ _ => 0) := by
  intro κ r test htest
  change advantage (UC.compose ρ (vssProtocol n dealer F G params g codec))
      (UC.compose ρ (fvssCommitted n dealer F G g).toProtocol) A
      (compSim (hybridSim (vssSim n dealer F G params g codec)) A)
      test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compSim, advantage_compose]
  exact vssProtocol_dummy_indistinguishableWithin n dealer F G params hg codec κ r
    ⟨test.corrupted, absorbHybrid test.corrupted ρ (absorbAdversary test.corrupted A test.env),
      test.aux⟩ htest

/-- **Honest-majority (`2 * t < n`) `0`-error UC realization:** when `2 * params.threshold < n`,
every static corruption set with `test.corrupted.card ≤ params.threshold` is admissible regardless
of whether `dealer ∈ test.corrupted`. -/
theorem vssProtocol_threshold_indistinguishableWithin (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (h2t : 2 * params.threshold < n) {AdvQ AdvR : Type}
    (A : ExecAdversary n (VSSInput F) (VSSOutput F) (VSSFullNetQ n F G params.threshold)
      (VSSFullNetR n F G params.threshold) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (vssProtocol n dealer F G params g codec) A)
      (ucGame (fvssCommitted n dealer F G g).toProtocol
        (compSim (vssSim n dealer F G params g codec) A))
      (fun (_ : ℕ) (_ : Resource) test => test.corrupted.card ≤ params.threshold)
      (fun _ _ => 0) :=
  fun κ r test hC => vssProtocol_compSim_indistinguishableWithin n dealer F G params hg codec A κ r
    test ⟨fun _ => hC, fun _ => by omega⟩

end Realization

end Cslib.Crypto.Protocols.UC.UCVSS
