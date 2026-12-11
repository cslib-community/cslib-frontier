/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Indifferentiability Framework and Single-Stage Composition

This module defines the indifferentiability framework between a real construction `(C^P, P)` built
from an ideal primitive `P` and an ideal functionality with a stateful simulator `(F, S^F)`,
together with the single-stage game composition theorem (`indiff_composition`, after
[MaurerRennerHolenstein2004]).

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers `D` and simulators `S` are
  arbitrary probabilistic oracle programs; security guarantees are purely information-theoretic
  against query budgets (`IndiffDistinguisher.CostBounded`, `IndiffSimulator.QueryBounded`) with no
  computational runtime bounds on `D` or `S`.
* **`IndiffSimulator.QueryBounded`:** `S.QueryBounded qS` bounds the number of ideal-functionality
  `F`-queries made **per `P`-call** `S.sim p s` (ignoring private coins).
* **Citation status (unregistered framework step):** `[MaurerRennerHolenstein2004]` is cited as
  background from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not
  inspected locally, so no internal theorem, section, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.IndiffSpec`: the disjoint sum `(fun _ : HQuery => HDigest) ⊕ₒ
  (fun _ : PQuery => PResp)` of the public hash interface and the underlying primitive interface.
* `Cslib.Crypto.IndiffOracle`: a stateful probabilistic oracle with an initial state distribution,
  covering both eagerly sampled finite primitives (`indiffEagerUniformFunc`) and lazy
  infinite-domain random oracles (`indiffLazyUniformRO`).
* `Cslib.Crypto.IndiffConstruction`, `Cslib.Crypto.IndiffSimulator`,
  `Cslib.Crypto.IndiffDistinguisher`: constructions, stateful simulators querying `F`, and adaptive
  distinguishers with private randomness.
* `Cslib.Crypto.indiffRealGame`, `Cslib.Crypto.indiffIdealGame`, `Cslib.Crypto.indiffAdvantage`:
  real and ideal execution games and the indifferentiability distinguishing advantage.
* `Cslib.Crypto.IndiffSingleStageGame`, `Cslib.Crypto.distinguisherOf`: single-stage
  cryptographic games and the canonical distinguisher wrapper.

## Main results

* `Cslib.Crypto.indiffRunSingleStage_eq_distinguisherOf`: exact single-stage game distribution
  identity underlying `indiff_composition`.
* `Cslib.Crypto.indiff_composition`: single-stage composition identity — for any single-stage game
  `G` and adversary `A`, the real-vs-ideal game probability gap equals
  `indiffAdvantage C P F S (distinguisherOf G A)`.
* `Cslib.Crypto.distinguisherOf_costBounded`: transfers challenger and adversary query-cost bounds
  to `(distinguisherOf G A).CostBounded`.

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Indifferentiability interfaces, oracles, constructions, and simulators -/

/-- The combined oracle specification exposed to an indifferentiability distinguisher: left
queries (`HQuery → HDigest`) address the hash interface (`C^P` or `F`), while right queries
(`PQuery → PResp`) address the primitive interface (`P` or `S^F`). -/
abbrev IndiffSpec (HQuery HDigest PQuery PResp : Type) : OracleSpec (HQuery ⊕ PQuery) :=
  (fun _ : HQuery => HDigest) ⊕ₒ (fun _ : PQuery => PResp)

/-- A stateful probabilistic oracle with an initial state distribution, covering both eagerly
sampled finite ideal primitives and lazily sampled random oracles on infinite domains. -/
structure IndiffOracle (Query Resp : Type) where
  /-- Internal state carrier. -/
  State : Type
  /-- Distribution of the initial state. -/
  init : PMF State
  /-- Stateful query handler. -/
  answer : Query → StateT State PMF Resp

/-- An oracle construction `C` answering each hash query in `HQuery` via queries to a primitive
`PQuery → PResp`. -/
abbrev IndiffConstruction (HQuery HDigest PQuery PResp : Type) :=
  HQuery → OracleComp (fun _ : PQuery => PResp) HDigest

/-- A stateful probabilistic simulator `S` answering primitive queries in `PQuery` with oracle
access to the ideal functionality `F : HQuery → HDigest`. -/
structure IndiffSimulator (HQuery HDigest PQuery PResp : Type) where
  /-- Internal simulator state. -/
  State : Type
  /-- Initial simulator state. -/
  init : State
  /-- Stateful simulator handler with private coins and oracle access to `F`. -/
  sim : PQuery → StateT State (ProbOracleComp (fun _ : HQuery => HDigest)) PResp

/-- An adaptive indifferentiability distinguisher with private randomness querying `IndiffSpec`. -/
abbrev IndiffDistinguisher (HQuery HDigest PQuery PResp : Type) :=
  ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) Bool

/-- Query the left (hash / ideal functionality) interface of `IndiffSpec`. -/
@[expose] def indiffQueryH {HQuery HDigest PQuery PResp : Type} (x : HQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) HDigest :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inl x)

/-- Query the right (primitive / simulator) interface of `IndiffSpec`. -/
@[expose] def indiffQueryP {HQuery HDigest PQuery PResp : Type} (p : PQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) PResp :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inr p)

/-- Per-call query budget predicate for a simulator: every call `S.sim p s` makes at most `qS`
queries to the ideal functionality `F` (ignoring private coin draws). -/
@[expose] def IndiffSimulator.QueryBounded {HQuery HDigest PQuery PResp : Type}
    (S : IndiffSimulator HQuery HDigest PQuery PResp) (qS : ℕ) : Prop :=
  ∀ p s, ProbOracleComp.IsQueryBounded (S.sim p s) qS

/-- Query budget predicate on a distinguisher's external calls (`HQuery ⊕ PQuery`), assigning zero
cost to private uniform draws. -/
@[expose] def IndiffDistinguisher.CostBounded {HQuery HDigest PQuery PResp : Type}
    (cost : HQuery ⊕ PQuery → ℕ)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) (Q : ℕ) : Prop :=
  IsCostBounded (Sum.elim (fun _ => 0) cost) D Q

/-! ### Standard ideal oracles -/

/-- Eagerly sampled ideal primitive drawn from `μ` and answered deterministically by `eval`. -/
@[expose] noncomputable def indiffEagerOracle {Impl Query Resp : Type}
    (μ : PMF Impl) (eval : Impl → Query → Resp) : IndiffOracle Query Resp where
  State := Impl
  init := μ
  answer q impl := PMF.pure (eval impl q, impl)

/-- Eagerly sampled uniformly random function `f : Query → Resp`. -/
@[expose] noncomputable def indiffEagerUniformFunc (Query Resp : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Resp] [Nonempty Resp] :
    IndiffOracle Query Resp :=
  indiffEagerOracle (PMF.uniformOfFintype (Query → Resp)) (fun f q => f q)

/-- Lazily sampled uniformly random oracle `F : Query → Resp` (valid on infinite `Query`). -/
@[expose] noncomputable def indiffLazyUniformRO (Query Resp : Type)
    [DecidableEq Query] [Fintype Resp] [Nonempty Resp] : IndiffOracle Query Resp where
  State := RandomOracle.Cache (fun _ : Query => Resp)
  init := PMF.pure (fun _ => none)
  answer := RandomOracle.answer (fun _ => PMF.uniformOfFintype Resp)

/-! ### Real and ideal indifferentiability games -/

/-- Stateful handler for the real world `(C^P, P)` on state `P.State`. -/
@[expose] noncomputable def indiffRealHandler {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT P.State PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler (fun x => interpret P.answer (C x)) P.answer)

/-- Real indifferentiability game: run distinguisher `D` against `(C^P, P)`. -/
@[expose] noncomputable def indiffRealGame {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  P.init.bind fun s₀ => ((interpret (indiffRealHandler C P) D).run s₀).map Prod.fst

/-- Run `D` against a fixed deterministic primitive `eval` in the real world. -/
@[expose] noncomputable def indiffRealFixed {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (eval : PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  interpret (sumHandler ProbComp.unifOracle
    (sumHandler (fun x => interpret (fun p => PMF.pure (eval p)) (C x))
      (fun p => PMF.pure (eval p)))) D

/-- On an eager ideal primitive `indiffEagerOracle μ eval`, `indiffRealGame` samples `impl ← μ`
and evaluates `D` deterministically against `eval impl`. -/
theorem indiffRealGame_eagerOracle {Impl HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (μ : PMF Impl) (eval : Impl → PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffRealGame C (indiffEagerOracle μ eval) D =
      μ.bind (fun impl => indiffRealFixed C (eval impl) D) := by
  unfold indiffRealGame indiffRealFixed
  dsimp only [indiffEagerOracle]
  congr 1
  funext impl
  let h : (q : ℕ ⊕ (HQuery ⊕ PQuery)) → Impl →
      PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
    fun q s => sumHandler ProbComp.unifOracle
      (sumHandler (fun x => interpret (fun p => PMF.pure (eval s p)) (C x))
        (fun p => PMF.pure (eval s p))) q
  have hro : indiffRealHandler C (indiffEagerOracle μ eval) =
      fun q (s : Impl) => (fun a => (a, s)) <$> h q s := by
    funext q s
    rcases q with n | (x | p)
    · simp only [indiffRealHandler, h, StateT.lift, bind_pure_comp]; rfl
    · have h1 := run_interpret_readOnly (fun p (s : Impl) => PMF.pure (eval s p)) (C x) s
      have h2 : (fun (p : PQuery) (s : Impl) => (fun a => (a, s)) <$> PMF.pure (eval s p)) =
          (fun p (s : Impl) => PMF.pure (eval s p, s)) := by
        funext p s
        exact PMF.pure_map _ _
      rw [h2] at h1
      exact h1
    · exact (PMF.pure_map (fun a => (a, s)) (eval s p)).symm
  have hrun := run_interpret_readOnly h D impl
  have hstep : (interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl =
      (fun a => (a, impl)) <$> interpret (fun q => h q impl) D :=
    (congrArg (fun f => (interpret (m := StateT Impl PMF) f D).run impl) hro).trans hrun
  change ((interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl).map Prod.fst = _
  rw [hstep]
  change ((interpret (fun q => h q impl) D).map (·, impl)).map Prod.fst = _
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- Stateful handler for the ideal world `(F, S^F)` on joint state `F.State × S.State`. -/
@[expose] noncomputable def indiffIdealHandler {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT (F.State × S.State) PMF
        (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler
      (fun x st => (F.answer x st.1).map fun (y, f') => (y, (f', st.2)))
      (fun p st =>
        ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) F.answer)
          (S.sim p st.2)).run st.1).map fun ((r, s'), f') => (r, (f', s'))))

/-- Ideal indifferentiability game: run distinguisher `D` against `(F, S^F)`. -/
@[expose] noncomputable def indiffIdealGame {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  F.init.bind fun f₀ =>
    ((interpret (indiffIdealHandler F S) D).run (f₀, S.init)).map Prod.fst

/-- Indifferentiability distinguishing advantage `|Pr[Real = true] - Pr[Ideal = true]|`,
defined as the real coercion of `Cslib.Crypto.Game.advantage`. -/
@[expose] noncomputable def indiffAdvantage {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : ℝ :=
  (Game.advantage (indiffRealGame C P D) (indiffIdealGame F S D) : ℝ)

/-- Expand `indiffAdvantage` as `|Pr[Real = true] - Pr[Ideal = true]|`. -/
theorem indiffAdvantage_eq {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffAdvantage C P F S D =
      |(indiffRealGame C P D true).toReal - (indiffIdealGame F S D true).toReal| := by
  rw [indiffAdvantage, Game.coe_advantage]
  rfl

/-! ### MRH '04 Single-Stage Game Composition Theorem -/

/-- A single-stage cryptographic game (after [MaurerRennerHolenstein2004]) interacting with a
single adversary:
the challenger only accesses the hash interface `HQuery → HDigest` (plus private coins), exposes
an interactive challenger oracle `ChallSpec` to the adversary, and decides win/loss at the end. -/
structure IndiffSingleStageGame (HQuery HDigest : Type) where
  /-- Challenger oracle query type. -/
  ChallQ : Type
  /-- Challenger oracle response specification. -/
  ChallSpec : OracleSpec ChallQ
  /-- Challenge input handed to the adversary. -/
  In : Type
  /-- Output returned by the adversary. -/
  Out : Type
  /-- Internal challenger state. -/
  State : Type
  /-- Initial setup generating `(inp, st)` using only private coins and the hash oracle. -/
  setup : ProbOracleComp (fun _ : HQuery => HDigest) (In × State)
  /-- Stateful challenger oracle answering `ChallSpec` using only private coins and hash calls. -/
  chalAnswer :
    (q : ChallQ) → StateT State (ProbOracleComp (fun _ : HQuery => HDigest)) (ChallSpec q)
  /-- Final verification predicate using only private coins and the hash oracle. -/
  verify : State → Out → ProbOracleComp (fun _ : HQuery => HDigest) Bool

/-- An adversary for a single-stage game `G`, given oracle access to `G`'s challenger interface
together with both interfaces of `IndiffSpec`. -/
abbrev IndiffGameAdversary {HQuery HDigest : Type}
    (G : IndiffSingleStageGame HQuery HDigest) (PQuery PResp : Type) :=
  G.In → ProbOracleComp (G.ChallSpec ⊕ₒ IndiffSpec HQuery HDigest PQuery PResp) G.Out

/-- The canonical single-stage distinguisher `distinguisherOf G A`: executes `G.setup`, runs
adversary
`A` while simulating `G.chalAnswer` internally via `H`-queries, and outputs `G.verify`. -/
@[expose] def distinguisherOf {HQuery HDigest PQuery PResp : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) Bool := do
  let (inp, st₀) ← interpret
    (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) (fun x => indiffQueryH x))
    G.setup
  let (out, st₁) ←
    (interpret
      (m := StateT G.State (ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp)))
      (sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (sumHandler
          (fun q st => interpret
            (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
              (fun x => indiffQueryH x))
            (G.chalAnswer q st))
          (fun e => StateT.lift (ProbOracleComp.query e))))
      (A inp)).run st₀
  interpret
    (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) (fun x => indiffQueryH x))
    (G.verify st₁ out)

/-- Execute a single-stage game `G` with adversary `A` against an arbitrary stateful oracle
handler `oracle` for `IndiffSpec` starting from state distribution `init`. -/
@[expose] noncomputable def indiffRunSingleStage {HQuery HDigest PQuery PResp σ : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp)
    (init : PMF σ)
    (oracle : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q)) : PMF Bool :=
  let hashOracle : (q : ℕ ⊕ HQuery) → StateT σ PMF (probOracleSpec (fun _ : HQuery => HDigest) q) :=
    sumHandler (fun n => oracle (.inl n)) (fun x => oracle (.inr (.inl x)))
  let advOracle : (q : ℕ ⊕ (G.ChallQ ⊕ (HQuery ⊕ PQuery))) →
      StateT (G.State × σ) PMF
        (probOracleSpec (G.ChallSpec ⊕ₒ IndiffSpec HQuery HDigest PQuery PResp) q) :=
    sumHandler
      (fun n st => (oracle (.inl n) st.2).map fun (a, s') => (a, (st.1, s')))
      (sumHandler
        (fun q st =>
          ((interpret hashOracle (G.chalAnswer q st.1)).run st.2).map
            fun ((a, g'), s') => (a, (g', s')))
        (fun e st => (oracle (.inr e) st.2).map fun (a, s') => (a, (st.1, s'))))
  init.bind fun s₀ => do
    let ((inp, g₀), s₁) ← (interpret hashOracle G.setup).run s₀
    let (out, (g₁, s₂)) ← (interpret advOracle (A inp)).run (g₀, s₁)
    let (res, _) ← (interpret hashOracle (G.verify g₁ out)).run s₂
    PMF.pure res

/-- Interpreting hash-lifted programs against `oracle` equals interpreting against the hash-only
restriction of `oracle`. -/
private theorem run_interpret_indiffLiftH {HQuery HDigest PQuery PResp α σ : Type}
    (oracle : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q))
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) (s : σ) :
    (interpret oracle
      (interpret (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (fun x => indiffQueryH x)) prog)).run s =
      (interpret (sumHandler (fun n => oracle (.inl n)) (fun x => oracle (.inr (.inl x))))
        prog).run s := by
  rw [interpret_interpret]
  congr 2
  funext q
  cases q with
  | inl n =>
    change interpret oracle (ProbOracleComp.sample (ProbComp.unifFin n)) = oracle (.inl n)
    rw [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_query, interpret_query]
  | inr x =>
    change interpret oracle (indiffQueryH x) = oracle (.inr (.inl x))
    rw [indiffQueryH, ProbOracleComp.query, interpret_query]

/-- Running `G` with `A` against any stateful handler `oracle` has the exact same distribution
as running `distinguisherOf G A` against `oracle`. -/
theorem indiffRunSingleStage_eq_distinguisherOf {HQuery HDigest PQuery PResp σ : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp)
    (init : PMF σ)
    (oracle : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q)) :
    indiffRunSingleStage G A init oracle =
      init.bind fun s₀ => ((interpret oracle (distinguisherOf G A)).run s₀).map Prod.fst := by
  unfold indiffRunSingleStage distinguisherOf
  dsimp only
  congr 1
  funext s₀
  simp only [run_interpret_bind, PMF.monad_bind_eq_bind, run_interpret_indiffLiftH, PMF.map_bind]
  refine congrArg _ (funext fun p => ?_)
  rcases p with ⟨⟨inp, g₀⟩, s₁⟩
  rw [run_interpret_run_interpret]
  have hstep :
      (fun q (st : G.State × σ) =>
        (fun x : (_ × G.State) × σ => (x.1.1, x.1.2, x.2)) <$>
          (interpret oracle
            ((sumHandler
              (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
              (sumHandler (fun q st => interpret
                (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
                  (fun x => indiffQueryH x)) (G.chalAnswer q st))
                (fun e => StateT.lift (ProbOracleComp.query e))) q).run st.1)).run st.2) =
      sumHandler (m := StateT (G.State × σ) PMF)
        (fun n st => (oracle (.inl n) st.2).map fun (a, s') => (a, (st.1, s')))
        (sumHandler (m := StateT (G.State × σ) PMF)
          (fun q st =>
            ((interpret (sumHandler (fun n => oracle (.inl n))
              (fun x => oracle (.inr (.inl x)))) (G.chalAnswer q st.1)).run st.2).map
              fun ((a, g'), s') => (a, (g', s')))
          (fun e st => (oracle (.inr e) st.2).map fun (a, s') => (a, (st.1, s')))) := by
    funext q ⟨g, s⟩
    rcases q with n | (q | e)
    · change (((interpret oracle (ProbOracleComp.sample (ProbComp.unifFin n) >>=
          fun a => pure (a, g))).run s).map _) = _
      rw [run_interpret_bind, ProbOracleComp.sample, ProbComp.unifFin,
        OracleComp.substitute_query, run_interpret_query]
      simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map]
      rfl
    · exact congrArg (PMF.map _) (run_interpret_indiffLiftH oracle (G.chalAnswer q g) s)
    · change (((interpret oracle (ProbOracleComp.query e >>=
          fun a => pure (a, g))).run s).map _) = _
      rw [run_interpret_bind, ProbOracleComp.query, run_interpret_query]
      simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map]
      rfl
  rw [hstep]
  change _ = (PMF.map _ _).bind _
  rw [PMF.bind_map]
  rfl

/-- Single-stage game composition identity (step after [MaurerRennerHolenstein2004];
unregistered): for any single-stage game `G` and adversary `A`, replacing the ideal functionality
and simulator `(F, S^F)` with `(C^P, P)` changes the winning probability of `A` in `G` by
`indiffAdvantage C P F S (distinguisherOf G A)`. -/
theorem indiff_composition {HQuery HDigest PQuery PResp : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp) :
    |(indiffRunSingleStage G A P.init (indiffRealHandler C P) true).toReal -
        (indiffRunSingleStage G A (F.init.map (·, S.init)) (indiffIdealHandler F S) true).toReal| =
      indiffAdvantage C P F S (distinguisherOf G A) := by
  rw [indiffRunSingleStage_eq_distinguisherOf, indiffRunSingleStage_eq_distinguisherOf,
    indiffAdvantage_eq]
  have hideal :
      (F.init.map (·, S.init)).bind
        (fun s₀ => ((interpret (indiffIdealHandler F S) (distinguisherOf G A)).run s₀).map
          Prod.fst) =
      indiffIdealGame F S (distinguisherOf G A) := by
    simp [indiffIdealGame, PMF.bind_map, Function.comp_def]
  rw [hideal]
  rfl

/-- Transfer query-cost budgets on a single-stage game `G` and adversary `A` to
`(distinguisherOf G A).CostBounded`. -/
theorem distinguisherOf_costBounded {HQuery HDigest PQuery PResp : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp)
    (cost : HQuery ⊕ PQuery → ℕ)
    (costC : G.ChallQ → ℕ) (qSetup qAdv qVerify : ℕ)
    (hsetup : IsCostBounded (Sum.elim (fun _ => 0) (fun x => cost (.inl x))) G.setup qSetup)
    (hchal : ∀ q st,
      IsCostBounded (Sum.elim (fun _ => 0) (fun x => cost (.inl x))) (G.chalAnswer q st) (costC q))
    (hadv : ∀ inp, IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim costC cost)) (A inp) qAdv)
    (hverify : ∀ st out,
      IsCostBounded (Sum.elim (fun _ => 0) (fun x => cost (.inl x))) (G.verify st out) qVerify) :
    IndiffDistinguisher.CostBounded cost (distinguisherOf G A) (qSetup + qAdv + qVerify) := by
  have hlift {α : Type} {prog : ProbOracleComp (fun _ : HQuery => HDigest) α} {k : ℕ}
      (hp : IsCostBounded (Sum.elim (fun _ => 0) (fun x => cost (.inl x))) prog k) :
      IsCostBounded (Sum.elim (fun _ => 0) cost)
        (interpret (m := ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp))
          (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (fun x => indiffQueryH (PQuery := PQuery) (PResp := PResp) x)) prog) k := by
    refine hp.interpret fun q => ?_
    cases q with
    | inl n => exact ProbOracleComp.isCostBounded_sample cost (ProbComp.unifFin n)
    | inr x => exact ProbOracleComp.isCostBounded_query cost (.inl x)
  have hchalRun (q : G.ChallQ ⊕ (HQuery ⊕ PQuery)) (st : G.State) :
      IsCostBounded (Sum.elim (fun _ => 0) cost)
        ((sumHandler
          (fun q st => interpret (m := ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp))
            (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
              (fun x => indiffQueryH (PQuery := PQuery) (PResp := PResp) x)) (G.chalAnswer q st))
          (fun e => StateT.lift (ProbOracleComp.query e)) q).run st)
        (Sum.elim costC cost q) := by
    cases q with
    | inl cq => exact hlift (hchal cq st)
    | inr e =>
      exact ((ProbOracleComp.isCostBounded_query cost e).bind fun a => .pure (a, st) 0).mono
        (by simp)
  unfold IndiffDistinguisher.CostBounded distinguisherOf
  dsimp only
  refine ((hlift hsetup).bind fun p =>
    ((ProbOracleComp.IsCostBounded.run_interpret hchalRun (hadv p.1) p.2).bind
      fun r => hlift (hverify r.2 r.1))).mono (by omega)

end Cslib.Crypto
