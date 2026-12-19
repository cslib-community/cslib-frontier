/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDBasic
public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeBasic
public import CslibFrontier.Languages.Probabilistic.Notation

import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.GameHop
import Mathlib.Tactic.Linarith

/-!
# Single-Stage Indifferentiability Composition

This module formalizes the classical **single-stage indifferentiability composition theorem**
(after [MaurerRennerHolenstein2004]), building directly on top of the indifferentiability
framework in `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.{Basic,PrefixFreeMD,
Sponge}` without duplicating its core definitions or games.

Given a single-stage cryptosystem / security game `G` with oracle access to a hash interface
`HQuery → HDigest`, a construction `C^P` over an underlying ideal primitive `P`, an ideal
functionality `F`, and a stateful simulator `S^F`:

1. **Exact distributional equivalences:** Wrapping `(G, A)` as an indifferentiability distinguisher
   `G.toDistinguisher A` reproduces the real-world execution `singleStageRealGame G C P A` against
   `(C^P, P)` exactly (`singleStageRealGame_eq_indiffRealGame`), and composing `A` with `S` into
   an ideal-world adversary `A.composeSimulator S` reproduces the ideal-world execution against
   `(F, S^F)` exactly (`singleStageIdealGame_composeSimulator_eq_indiffIdealGame`).
2. **Explicit query / cost transfer:** Any hash-query cost budget on `G` and `(qG, qP)` query
   budget on `A` transfer to an explicit `IndiffDistinguisher.CostBounded` certificate for
   `G.toDistinguisher A` (`toDistinguisher_costBounded`, `toDistinguisher_countH_costBounded`,
   `toDistinguisher_countP_costBounded`, `toDistinguisher_queriesSatisfy`), and any per-call
   simulator budget `S.QueryBounded qS` transfers to `(A.composeSimulator S).QueryBounded qG
   (qP * qS)` (`composeSimulator_queryBounded`).
3. **Composition theorems:** One-sided (search / forgery / property) preservation
   (`singleStage_composition_succProbability_le`,
   `singleStage_composition_succProbability_le_nnreal`) and two-game distinguishing preservation
   (`singleStage_composition_advantage_le`, `singleStage_composition_advantage_le_nnreal`) follow
   directly, and are instantiated end-to-end with prefix-free Merkle–Damgård (`stopBitEncode`,
   `Q² / |H|`) and the Sponge construction (`pad10star`, `Q² / |C|` for random transformations and
   `Q² / |C| + Q(Q - 1) / (2 |R| |C|)` for random permutations).

## Scope

* **Information-theoretic / query-bounded model:** Matching
  `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic`, all cryptosystems `G`,
  adversaries `A`, simulators `S`, and distinguishers `D` are arbitrary probabilistic oracle
  programs (`ProbOracleComp`); resource bounds are query/cost budgets (`CostBounded`,
  `QueryBounded`) with no computational runtime bounds (`IsPPT` / `IsOraclePPT`).
* **Simulator query bound:** `S.QueryBounded qS` bounds the number of ideal-functionality
  `F`-queries made **per `P`-call**, so an adversary making at most `qP` direct primitive queries
  compiles to an ideal adversary making at most `qP * qS` direct `F`-queries.
* **Citation status (unregistered query-bounded step, `#5293`):** `[MaurerRennerHolenstein2004]`,
  `[CoronDodisMalinaudPuniya2005]`, and `[BertoniDaemenPeetersVanAssche2008]` are cited as
  background from bibliographic metadata only; primary PDFs were not inspected locally, so internal
  section, theorem, and page locators or `CslibFrontierResults/` entries are omitted (tracking
  issue `#5293`).

## Main definitions

* `Cslib.Crypto.SingleStageSpec`, `Cslib.Crypto.SingleStageGame`,
  `Cslib.Crypto.SingleStageAdversary`: single-stage cryptosystems and adaptive adversaries.
* `Cslib.Crypto.SingleStageGame.CostBounded`, `Cslib.Crypto.SingleStageGame.QueryBounded`,
  `Cslib.Crypto.SingleStageGame.HashQueriesSatisfy`,
  `Cslib.Crypto.SingleStageAdversary.QueryBounded`, `Cslib.Crypto.singleStageDistCost`:
  query and cost budgets.
* `Cslib.Crypto.singleStageRealGame`, `Cslib.Crypto.singleStageIdealGame`: direct real-world
  (`C^P, P`) and ideal-world (`F, F`) executions of a single-stage game.
* `Cslib.Crypto.SingleStageGame.toDistinguisher`,
  `Cslib.Crypto.SingleStageAdversary.composeSimulator`: explicit indifferentiability distinguisher
  and ideal-world composed adversary.

## Main results

* `Cslib.Crypto.singleStageRealGame_eq_indiffRealGame`,
  `Cslib.Crypto.singleStageIdealGame_composeSimulator_eq_indiffIdealGame`: exact distributional
  equivalences between single-stage game executions and indifferentiability games.
* `Cslib.Crypto.toDistinguisher_costBounded`, `Cslib.Crypto.toDistinguisher_countH_costBounded`,
  `Cslib.Crypto.toDistinguisher_countP_costBounded`, `Cslib.Crypto.toDistinguisher_queriesSatisfy`,
  `Cslib.Crypto.composeSimulator_queryBounded`: explicit cost and query-budget transfer.
* `Cslib.Crypto.advantage_singleStageRealGame_idealGame`,
  `Cslib.Crypto.abs_sub_succProbability_singleStageRealGame`,
  `Cslib.Crypto.succProbability_singleStageRealGame_le_add_indiffAdvantage`,
  `Cslib.Crypto.singleStage_composition_succProbability_le`,
  `Cslib.Crypto.singleStage_composition_succProbability_le_nnreal`,
  `Cslib.Crypto.advantage_singleStageRealGame_le`,
  `Cslib.Crypto.singleStage_composition_advantage_le`,
  `Cslib.Crypto.singleStage_composition_advantage_le_nnreal`: query-bounded Maurer–Renner–Holenstein
  single-stage composition theorems (one-sided and two-game).
* `Cslib.Crypto.singleStage_prefixFreeMD_succProbability_le`,
  `Cslib.Crypto.singleStage_prefixFreeMD_stopBitEncode_succProbability_le`,
  `Cslib.Crypto.singleStage_spongeRF_succProbability_le`,
  `Cslib.Crypto.singleStage_spongeRP_succProbability_le`,
  `Cslib.Crypto.singleStage_spongeRF_pad10star_succProbability_le`,
  `Cslib.Crypto.singleStage_spongeRP_pad10star_succProbability_le`: end-to-end composition
  instantiations for prefix-free Merkle–Damgård and Sponge.

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.PRF Cslib.RandomPermutation
open scoped NNReal

/-! ### Single-stage cryptosystems, adversaries, and query budgets -/

/-- Oracle specification exposed to a single-stage adversary: left queries address the
cryptosystem/game interface `GSpec`, while right queries address the auxiliary interface
(`PQuery → PResp` in the real world, or `HQuery → HDigest` in the ideal world). -/
abbrev SingleStageSpec {GQuery : Type} (GSpec : OracleSpec GQuery) (AuxQuery AuxResp : Type) :
    OracleSpec (GQuery ⊕ AuxQuery) :=
  GSpec ⊕ₒ (fun _ : AuxQuery => AuxResp)

/-- A single-stage cryptographic game (or honest cryptosystem environment) with oracle access to
a hash interface `HQuery → HDigest`.

Execution runs in three phases against a single adaptive adversary:
1. `init` initializes the challenger state using private coins and `H`-queries;
2. `answer` interactively responds to `GSpec` queries using challenger state, private coins, and
   `H`-queries;
3. `finalize` evaluates the adversary's final output `Out` against the final challenger state (with
   private coins and `H`-queries) to emit a Boolean verdict. -/
structure SingleStageGame (HQuery HDigest GQuery : Type) (GSpec : OracleSpec GQuery)
    (Out : Type) where
  /-- Internal challenger state type (such as secret keys and query logs). -/
  State : Type
  /-- Setup phase producing the initial challenger state. -/
  init : ProbOracleComp (fun _ : HQuery => HDigest) State
  /-- Interactive query handler answering `GSpec` requests. -/
  answer : (q : GQuery) → StateT State (ProbOracleComp (fun _ : HQuery => HDigest)) (GSpec q)
  /-- Final verdict predicate judging the adversary's output against the final state. -/
  finalize : Out → State → ProbOracleComp (fun _ : HQuery => HDigest) Bool

/-- A single-stage adaptive adversary with private coins interacting with the game oracle `GSpec`
(left) and an auxiliary primitive or ideal-functionality oracle `AuxQuery → AuxResp` (right),
outputting a value of type `Out`. -/
structure SingleStageAdversary {GQuery : Type} (GSpec : OracleSpec GQuery)
    (AuxQuery AuxResp Out : Type) where
  /-- The adversary's interactive probabilistic oracle program. -/
  run : ProbOracleComp (SingleStageSpec GSpec AuxQuery AuxResp) Out

/-- Query the left (game / cryptosystem) interface of `SingleStageSpec`. -/
@[expose] def singleStageQueryG {GQuery : Type} {GSpec : OracleSpec GQuery}
    {AuxQuery AuxResp : Type} (q : GQuery) :
    ProbOracleComp (SingleStageSpec GSpec AuxQuery AuxResp) (GSpec q) :=
  ProbOracleComp.query (spec := SingleStageSpec GSpec AuxQuery AuxResp) (.inl q)

/-- Query the right (auxiliary primitive or ideal-hash) interface of `SingleStageSpec`. -/
@[expose] def singleStageQueryAux {GQuery : Type} {GSpec : OracleSpec GQuery}
    {AuxQuery AuxResp : Type} (q : AuxQuery) :
    ProbOracleComp (SingleStageSpec GSpec AuxQuery AuxResp) AuxResp :=
  ProbOracleComp.query (spec := SingleStageSpec GSpec AuxQuery AuxResp) (.inr q)

/-- Cost function counting left (game) queries of a single-stage adversary. -/
@[expose] def singleStageCountG {GQuery AuxQuery : Type} : GQuery ⊕ AuxQuery → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost function counting right (auxiliary primitive or ideal-hash) queries of a single-stage
adversary. -/
@[expose] def singleStageCountAux {GQuery AuxQuery : Type} : GQuery ⊕ AuxQuery → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Left queries contribute `1` to `singleStageCountG`. -/
@[simp, scoped grind =]
theorem singleStageCountG_inl {GQuery AuxQuery : Type} (q : GQuery) :
    singleStageCountG (AuxQuery := AuxQuery) (.inl q) = 1 := rfl

/-- Right queries contribute `0` to `singleStageCountG`. -/
@[simp, scoped grind =]
theorem singleStageCountG_inr {GQuery AuxQuery : Type} (q : AuxQuery) :
    singleStageCountG (GQuery := GQuery) (.inr q) = 0 := rfl

/-- Left queries contribute `0` to `singleStageCountAux`. -/
@[simp, scoped grind =]
theorem singleStageCountAux_inl {GQuery AuxQuery : Type} (q : GQuery) :
    singleStageCountAux (AuxQuery := AuxQuery) (.inl q) = 0 := rfl

/-- Right queries contribute `1` to `singleStageCountAux`. -/
@[simp, scoped grind =]
theorem singleStageCountAux_inr {GQuery AuxQuery : Type} (q : AuxQuery) :
    singleStageCountAux (GQuery := GQuery) (.inr q) = 1 := rfl

/-- Linear distinguisher cost budget induced by a game `(cInit, cAns, cFin)`, primitive query unit
cost `cP`, and adversary query budgets `(qG, qP)`. -/
@[expose] def singleStageDistCost (cInit cAns cP cFin qG qP : ℕ) : ℕ :=
  cInit + qG * cAns + qP * cP + cFin

/-- Unfolding equation for `singleStageDistCost` available to `grind`. -/
@[scoped grind =]
theorem singleStageDistCost_eq (cInit cAns cP cFin qG qP : ℕ) :
    singleStageDistCost cInit cAns cP cFin qG qP = cInit + qG * cAns + qP * cP + cFin := rfl

/-- Monotonicity of `singleStageDistCost` in all arguments. -/
theorem singleStageDistCost_mono {cInit cInit' cAns cAns' cP cP' cFin cFin' qG qG' qP qP' : ℕ}
    (hInit : cInit ≤ cInit') (hAns : cAns ≤ cAns') (hP : cP ≤ cP') (hFin : cFin ≤ cFin')
    (hG : qG ≤ qG') (hQ : qP ≤ qP') :
    singleStageDistCost cInit cAns cP cFin qG qP ≤
      singleStageDistCost cInit' cAns' cP' cFin' qG' qP' := by
  have h1 : qG * cAns ≤ qG' * cAns' := Nat.mul_le_mul hG hAns
  have h2 : qP * cP ≤ qP' * cP' := Nat.mul_le_mul hQ hP
  grind

scoped grind_pattern singleStageDistCost_mono =>
  singleStageDistCost cInit cAns cP cFin qG qP, singleStageDistCost cInit' cAns' cP' cFin' qG' qP'

/-- Hash-query cost budget on a single-stage game `G` under per-query cost `costH`: `init` costs
at most `cInit`, each `answer q s` call costs at most `cAns`, and `finalize out s` costs at most
`cFin` (ignoring private coin draws). -/
structure SingleStageGame.CostBounded {HQuery HDigest GQuery : Type} {GSpec : OracleSpec GQuery}
    {Out : Type} (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (costH : HQuery → ℕ) (cInit cAns cFin : ℕ) : Prop where
  /-- Cost budget for `G.init`. -/
  init_le : IsCostBounded (Sum.elim (fun _ => 0) costH) G.init cInit
  /-- Uniform per-call cost budget for `G.answer`. -/
  answer_le : ∀ q s, IsCostBounded (Sum.elim (fun _ => 0) costH) ((G.answer q).run s) cAns
  /-- Cost budget for `G.finalize`. -/
  finalize_le : ∀ out s, IsCostBounded (Sum.elim (fun _ => 0) costH) (G.finalize out s) cFin

/-- Raw hash-query count budget on a single-stage game `G` (unit cost per `H`-query). -/
abbrev SingleStageGame.QueryBounded {HQuery HDigest GQuery : Type} {GSpec : OracleSpec GQuery}
    {Out : Type} (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (qInit qAns qFin : ℕ) : Prop :=
  G.CostBounded (fun _ => 1) qInit qAns qFin

/-- Predicate asserting that every hash query issued by `G` (during `init`, `answer`, or
`finalize`) satisfies `p`. -/
structure SingleStageGame.HashQueriesSatisfy {HQuery HDigest GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out) (p : HQuery → Prop) : Prop where
  /-- Every hash query of `G.init` satisfies `p`. -/
  init_satisfies : ProbOracleComp.QueriesSatisfy p G.init
  /-- Every hash query of `G.answer` satisfies `p`. -/
  answer_satisfies : ∀ q s, ProbOracleComp.QueriesSatisfy p ((G.answer q).run s)
  /-- Every hash query of `G.finalize` satisfies `p`. -/
  finalize_satisfies : ∀ out s, ProbOracleComp.QueriesSatisfy p (G.finalize out s)

/-- Query budget predicate on a single-stage adversary: at most `qG` queries to the game oracle
`GSpec` and at most `qAux` queries to the auxiliary oracle (`P` in the real world, `F` in the
ideal world), ignoring private coin draws. -/
structure SingleStageAdversary.QueryBounded {GQuery : Type} {GSpec : OracleSpec GQuery}
    {AuxQuery AuxResp Out : Type}
    (A : SingleStageAdversary GSpec AuxQuery AuxResp Out) (qG qAux : ℕ) : Prop where
  /-- Upper bound on game oracle queries. -/
  game_le : IsCostBounded (Sum.elim (fun _ => 0) singleStageCountG) A.run qG
  /-- Upper bound on auxiliary oracle queries. -/
  aux_le : IsCostBounded (Sum.elim (fun _ => 0) singleStageCountAux) A.run qAux

/-- Monotonicity of `SingleStageAdversary.QueryBounded` in both query budgets. -/
theorem SingleStageAdversary.QueryBounded.mono {GQuery : Type} {GSpec : OracleSpec GQuery}
    {AuxQuery AuxResp Out : Type} {A : SingleStageAdversary GSpec AuxQuery AuxResp Out}
    {qG qG' qAux qAux' : ℕ} (h : A.QueryBounded qG qAux) (hG : qG ≤ qG') (hAux : qAux ≤ qAux') :
    A.QueryBounded qG' qAux' where
  game_le := h.game_le.mono hG
  aux_le := h.aux_le.mono hAux

/-! ### Direct single-stage execution semantics -/

private noncomputable def singleStageRunH {HQuery HDigest OracleState α : Type}
    (hOracle : HQuery → StateT OracleState PMF HDigest)
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) :
    StateT OracleState PMF α :=
  OracleComp.interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) hOracle) prog

private noncomputable def singleStageWorldHandler {HQuery HDigest GQuery : Type}
    {GSpec : OracleSpec GQuery} {AuxQuery AuxResp Out OracleState : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (hOracle : HQuery → StateT OracleState PMF HDigest)
    (auxOracle : AuxQuery → StateT OracleState PMF AuxResp) :
    (q : ℕ ⊕ (GQuery ⊕ AuxQuery)) →
      StateT (G.State × OracleState) PMF
        (probOracleSpec (SingleStageSpec GSpec AuxQuery AuxResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler
      (fun gq st =>
        let (gSt, oSt) := st
        ((singleStageRunH hOracle ((G.answer gq).run gSt)).run oSt).map
          fun ((resp, gSt'), oSt') => (resp, (gSt', oSt')))
      (fun aq st =>
        let (gSt, oSt) := st
        (auxOracle aq oSt).map fun (resp, oSt') => (resp, (gSt, oSt'))))

private noncomputable def singleStageExec {HQuery HDigest GQuery : Type}
    {GSpec : OracleSpec GQuery} {AuxQuery AuxResp Out OracleState : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (initOracle : PMF OracleState)
    (hOracle : HQuery → StateT OracleState PMF HDigest)
    (auxOracle : AuxQuery → StateT OracleState PMF AuxResp)
    (A : SingleStageAdversary GSpec AuxQuery AuxResp Out) : Game :=
  initOracle.bind fun o₀ =>
    ((singleStageRunH hOracle G.init).run o₀).bind fun (g₀, o₁) =>
      ((OracleComp.interpret (singleStageWorldHandler G hOracle auxOracle) A.run).run
        (g₀, o₁)).bind fun (out, (g₁, o₂)) =>
          ((singleStageRunH hOracle (G.finalize out g₁)).run o₂).map Prod.fst

/-- Direct real-world execution of a single-stage game `G` with hash construction `C^P` and
primitive `P` against a real adversary `A` accessing `(G^{C^P}, P)`. -/
noncomputable def singleStageRealGame {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) : Game :=
  singleStageExec G P.init (fun x => OracleComp.interpret P.answer (C x)) P.answer A

/-- Direct ideal-world execution of a single-stage game `G` with ideal functionality `F` against an
ideal adversary `A'` accessing `(G^F, F)`. -/
noncomputable def singleStageIdealGame {HQuery HDigest GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (F : IndiffOracle HQuery HDigest)
    (A' : SingleStageAdversary GSpec HQuery HDigest Out) : Game :=
  singleStageExec G F.init F.answer F.answer A'

/-- On an eager ideal primitive `indiffEagerOracle μ eval`, `singleStageRealGame` samples
`impl ← μ` and executes `G` and `A` against the deterministic primitive `eval impl`. -/
theorem singleStageRealGame_eagerOracle {Impl HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (μ : PMF Impl) (eval : Impl → PQuery → PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    singleStageRealGame G C (indiffEagerOracle μ eval) A =
      μ.bind fun impl =>
        let hFixed : HQuery → PMF HDigest := fun x =>
          OracleComp.interpret (fun p => PMF.pure (eval impl p)) (C x)
        (OracleComp.interpret (sumHandler ProbComp.unifOracle hFixed) G.init).bind fun g₀ =>
          (ProbOracleComp.runWith
            (sumHandler (m := StateT G.State PMF)
              (fun gq gSt =>
                OracleComp.interpret (sumHandler ProbComp.unifOracle hFixed)
                  ((G.answer gq).run gSt))
              (fun pq gSt => PMF.pure (eval impl pq, gSt)))
            A.run g₀).bind fun (out, g₁) =>
              OracleComp.interpret (sumHandler ProbComp.unifOracle hFixed)
                (G.finalize out g₁) := by
  unfold singleStageRealGame singleStageExec singleStageRunH singleStageWorldHandler
    indiffEagerOracle
  dsimp only
  congr 1
  funext impl
  have hC (x : HQuery) (s : Impl) :
      (OracleComp.interpret (m := StateT Impl PMF)
        (fun p (st : Impl) => PMF.pure (eval st p, st)) (C x)).run s =
      (OracleComp.interpret (fun p => PMF.pure (eval s p)) (C x)).map (·, s) := by
    have h1 := OracleComp.run_interpret_readOnly
      (fun p (st : Impl) => PMF.pure (eval st p)) (C x) s
    have h2 :
        (fun (p : PQuery) (st : Impl) => (fun a => (a, st)) <$> PMF.pure (eval st p)) =
        (fun p (st : Impl) => PMF.pure (eval st p, st)) := by
      funext p st
      exact PMF.pure_map _ _
    rw [h2] at h1
    exact h1
  have hH {α : Type} (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) (s : Impl) :
      (OracleComp.interpret
        (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (fun x => OracleComp.interpret (m := StateT Impl PMF)
            (fun p (st : Impl) => PMF.pure (eval st p, st)) (C x))) prog).run s =
      (OracleComp.interpret
        (sumHandler ProbComp.unifOracle
          (fun x => OracleComp.interpret (fun p => PMF.pure (eval s p)) (C x))) prog).map
        (·, s) := by
    have h1 := ProbOracleComp.run_interpret_readOnly
      (fun x (st : Impl) => OracleComp.interpret (fun p => PMF.pure (eval st p)) (C x)) prog s
    have h2 :
        (fun (x : HQuery) (st : Impl) =>
          (OracleComp.interpret (fun p => PMF.pure (eval st p)) (C x)).map (·, st)) =
        (fun x => OracleComp.interpret (m := StateT Impl PMF)
          (fun p (st : Impl) => PMF.pure (eval st p, st)) (C x)) := by
      funext x st
      exact (hC x st).symm
    rw [h2] at h1
    exact h1
  rw [hH G.init impl, PMF.bind_map]
  congr 1
  funext g₀
  dsimp only [Function.comp_def, singleStageRunH]
  have hmid :
      (OracleComp.interpret
        (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (sumHandler
            (fun gq (st : G.State × Impl) =>
              let (gSt, oSt) := st
              ((OracleComp.interpret
                (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (fun x => OracleComp.interpret (m := StateT Impl PMF)
                    (fun p (s : Impl) => PMF.pure (eval s p, s)) (C x)))
                ((G.answer gq).run gSt)).run oSt).map fun ((resp, gSt'), oSt') =>
                  (resp, (gSt', oSt')))
            (fun aq (st : G.State × Impl) =>
              let (gSt, oSt) := st
              (PMF.pure (eval oSt aq, oSt)).map fun (resp, oSt') => (resp, (gSt, oSt')))))
        A.run).run (g₀, impl) =
      (ProbOracleComp.runWith
        (sumHandler (m := StateT G.State PMF)
          (fun gq gSt =>
            OracleComp.interpret
              (sumHandler ProbComp.unifOracle
                (fun x => OracleComp.interpret (fun p => PMF.pure (eval impl p)) (C x)))
              ((G.answer gq).run gSt))
          (fun pq gSt => PMF.pure (eval impl pq, gSt)))
        A.run g₀).map fun (out, g₁) => (out, (g₁, impl)) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    symm
    refine ProbOracleComp.run_interpret_map_state _ _ (fun gSt => (gSt, impl))
      (fun q gSt => ?_) A.run g₀
    rcases q with gq | pq
    · simp only [OracleComp.sumHandler, hH ((G.answer gq).run gSt) impl, PMF.map_comp,
        Function.comp_def]
    · simp [OracleComp.sumHandler, PMF.pure_map]
  rw [hmid, PMF.bind_map]
  congr 1
  funext ⟨out, g₁⟩
  dsimp only [Function.comp_def]
  rw [hH (G.finalize out g₁) impl, PMF.map_comp]
  exact PMF.map_id _

/-- Unfolding characterization of `singleStageIdealGame` via `ProbOracleComp.runWith` on the
game-and-oracle joint state. -/
theorem singleStageIdealGame_eq_runWith {HQuery HDigest GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (F : IndiffOracle HQuery HDigest)
    (A' : SingleStageAdversary GSpec HQuery HDigest Out) :
    singleStageIdealGame G F A' =
      F.init.bind fun f₀ =>
        (ProbOracleComp.runWith F.answer G.init f₀).bind fun (g₀, f₁) =>
          (ProbOracleComp.runWith
            (sumHandler (m := StateT (G.State × F.State) PMF)
              (fun gq (st : G.State × F.State) =>
                let (g, f) := st
                (ProbOracleComp.runWith F.answer ((G.answer gq).run g) f).map
                  fun ((resp, g'), f') => (resp, (g', f')))
              (fun aq (st : G.State × F.State) =>
                let (g, f) := st
                (F.answer aq f).map fun (resp, f') => (resp, (g, f'))))
            A'.run (g₀, f₁)).bind fun (out, (g₁, f₂)) =>
              (ProbOracleComp.runWith F.answer (G.finalize out g₁) f₂).map Prod.fst := by
  unfold singleStageIdealGame singleStageExec singleStageRunH singleStageWorldHandler
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  rfl

/-! ### Explicit indifferentiability distinguisher and simulator-composed adversary -/

private def liftHashToIndiff {HQuery HDigest PQuery PResp α : Type}
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) α :=
  OracleComp.interpret
    (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (fun x => indiffQueryH x)) prog

private def liftHashToAux {GQuery : Type} {GSpec : OracleSpec GQuery}
    {HQuery HDigest α : Type}
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) :
    ProbOracleComp (SingleStageSpec GSpec HQuery HDigest) α :=
  OracleComp.interpret
    (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (fun x => singleStageQueryAux x)) prog

private def singleStageDistHandler {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out) :
    (q : GQuery ⊕ PQuery) →
      StateT G.State (ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp))
        (SingleStageSpec GSpec PQuery PResp q) :=
  sumHandler
    (fun gq gSt => liftHashToIndiff ((G.answer gq).run gSt))
    (fun pq => StateT.lift (indiffQueryP pq))

/-- Explicit indifferentiability distinguisher built from a single-stage game `G` and real-world
adversary `A`: runs `G` against the left (`H`) interface while forwarding `A`'s auxiliary queries
directly to the right (`P`) interface. -/
def SingleStageGame.toDistinguisher {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    IndiffDistinguisher HQuery HDigest PQuery PResp :=
  show ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) Bool from do
    let g₀ ← liftHashToIndiff G.init
    let (out, g₁) ←
      (OracleComp.interpret
        (sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (singleStageDistHandler G)) A.run).run g₀
    liftHashToIndiff (G.finalize out g₁)

private def singleStageSimHandler {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery}
    (S : IndiffSimulator HQuery HDigest PQuery PResp) :
    (q : GQuery ⊕ PQuery) →
      StateT S.State (ProbOracleComp (SingleStageSpec GSpec HQuery HDigest))
        (SingleStageSpec GSpec PQuery PResp q) :=
  sumHandler
    (fun gq => StateT.lift (singleStageQueryG gq))
    (fun pq sSt => liftHashToAux (S.sim pq sSt))

/-- Explicit ideal-world adversary `A.composeSimulator S` obtained by answering every direct
primitive query of `A` using the stateful simulator `S` (which queries the right ideal-hash
interface `F`), while forwarding `A`'s game queries unchanged to `G`. -/
def SingleStageAdversary.composeSimulator {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    SingleStageAdversary GSpec HQuery HDigest Out where
  run :=
    Prod.fst <$>
      (OracleComp.interpret
        (sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (singleStageSimHandler S)) A.run).run S.init

/-! ### Exact distributional equivalences -/

private theorem interpret_liftHashToIndiff {HQuery HDigest PQuery PResp State α : Type}
    (hOracle : HQuery → StateT State PMF HDigest)
    (pOracle : PQuery → StateT State PMF PResp)
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) (st : State) :
    (OracleComp.interpret
      (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (sumHandler hOracle pOracle))
      (liftHashToIndiff prog)).run st =
      (singleStageRunH hOracle prog).run st := by
  unfold liftHashToIndiff singleStageRunH
  rw [OracleComp.interpret_interpret]
  congr 2
  funext q
  rcases q with n | x
  · simp [OracleComp.sumHandler, ProbOracleComp.interpret_sample, ProbComp.unifFin]
  · simp [OracleComp.sumHandler, indiffQueryH]

private theorem interpret_liftHashToIndiff_ideal {HQuery HDigest PQuery PResp α : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α)
    (fSt : F.State) (sSt : S.State) :
    (OracleComp.interpret (indiffIdealHandler F S) (liftHashToIndiff prog)).run (fSt, sSt) =
      ((singleStageRunH F.answer prog).run fSt).map fun (a, fSt') => (a, (fSt', sSt)) := by
  have h1 := interpret_liftHashToIndiff
    (fun x (st : F.State × S.State) =>
      let (f, s) := st
      (F.answer x f).map fun (y, f') => (y, (f', s)))
    (fun p (st : F.State × S.State) =>
      let (f, s) := st
      ((OracleComp.interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) F.answer)
        (S.sim p s)).run f).map fun ((r, s'), f') => (r, (f', s')))
    prog (fSt, sSt)
  change (OracleComp.interpret
      (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (sumHandler _ _))
      (liftHashToIndiff prog)).run (fSt, sSt) = _
  rw [h1]
  unfold singleStageRunH
  symm
  refine ProbOracleComp.run_interpret_map_state F.answer
    (fun x (st : F.State × S.State) =>
      let (f, s) := st
      (F.answer x f).map fun (y, f') => (y, (f', s)))
    (fun f => (f, sSt)) (fun x f => rfl) prog fSt

private theorem interpret_liftHashToAux_ideal {HQuery HDigest GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out α : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (F : IndiffOracle HQuery HDigest)
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α)
    (gSt : G.State) (fSt : F.State) :
    (OracleComp.interpret (singleStageWorldHandler G F.answer F.answer)
      (liftHashToAux prog)).run (gSt, fSt) =
      ((singleStageRunH F.answer prog).run fSt).map fun (a, fSt') => (a, (gSt, fSt')) := by
  unfold liftHashToAux singleStageWorldHandler
  rw [OracleComp.interpret_interpret]
  have hhandler :
      (fun q => OracleComp.interpret
        (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (sumHandler
            (fun gq (st : G.State × F.State) =>
              let (g, f) := st
              ((singleStageRunH F.answer ((G.answer gq).run g)).run f).map
                fun ((resp, g'), f') => (resp, (g', f')))
            (fun aq (st : G.State × F.State) =>
              let (g, f) := st
              (F.answer aq f).map fun (resp, f') => (resp, (g, f')))))
        (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (fun x => singleStageQueryAux x) q)) =
      sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun x (st : G.State × F.State) =>
          let (g, f) := st
          (F.answer x f).map fun (resp, f') => (resp, (g, f'))) := by
    funext q
    rcases q with n | x
    · simp [OracleComp.sumHandler, ProbOracleComp.interpret_sample, ProbComp.unifFin]
    · simp [OracleComp.sumHandler, singleStageQueryAux]
  rw [hhandler]
  unfold singleStageRunH
  symm
  refine ProbOracleComp.run_interpret_map_state F.answer
    (fun x (st : G.State × F.State) =>
      let (g, f) := st
      (F.answer x f).map fun (resp, f') => (resp, (g, f')))
    (fun f => (gSt, f)) (fun x f => rfl) prog fSt

/-- Exact real-world distributional equivalence: executing `G` with `(C^P, P)` against `A` produces
the exact same Boolean distribution as running `G.toDistinguisher A` in `indiffRealGame C P`. -/
theorem singleStageRealGame_eq_indiffRealGame {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    singleStageRealGame G C P A = indiffRealGame C P (G.toDistinguisher A) := by
  unfold singleStageRealGame singleStageExec indiffRealGame SingleStageGame.toDistinguisher
  congr 1
  funext p₀
  simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.map_bind]
  rw [indiffRealHandler, interpret_liftHashToIndiff]
  congr 1
  funext ⟨g₀, p₁⟩
  rw [ProbOracleComp.run_interpret_run_interpret (singleStageDistHandler G)
    (sumHandler (fun x => OracleComp.interpret P.answer (C x)) P.answer) A.run g₀ p₁]
  simp only [PMF.bind_map, Function.comp_def]
  have hmid :
      (OracleComp.interpret
        (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (fun q (st : G.State × P.State) =>
            ((OracleComp.interpret (indiffRealHandler C P)
              ((singleStageDistHandler G q).run st.1)).run st.2).map
                fun ((a, b), c) => (a, (b, c)))) A.run).run (g₀, p₁) =
      (OracleComp.interpret
        (singleStageWorldHandler G (fun x => OracleComp.interpret P.answer (C x)) P.answer)
        A.run).run (g₀, p₁) := by
    congr 2
    funext q
    rcases q with n | (gq | pq)
    · rfl
    · funext ⟨gSt, pSt⟩
      change (((OracleComp.interpret (indiffRealHandler C P)
        (liftHashToIndiff ((G.answer gq).run gSt))).run pSt).map
          fun ((a, b), c) => (a, (b, c))) = _
      rw [indiffRealHandler, interpret_liftHashToIndiff]
      rfl
    · funext ⟨gSt, pSt⟩
      change (((OracleComp.interpret (indiffRealHandler C P)
        ((StateT.lift (indiffQueryP pq)).run gSt)).run pSt).map
          fun ((a, b), c) => (a, (b, c))) = _
      simp only [StateT.run_lift, interp_norm, indiffQueryP, indiffRealHandler,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
      rfl
  rw [← hmid]
  congr 1
  funext ⟨out, g₁, p₂⟩
  change ((singleStageRunH (fun x => OracleComp.interpret P.answer (C x))
    (G.finalize out g₁)).run p₂).map Prod.fst =
    ((OracleComp.interpret (indiffRealHandler C P)
      (liftHashToIndiff (G.finalize out g₁))).run p₂).map Prod.fst
  rw [indiffRealHandler, interpret_liftHashToIndiff]

private theorem singleStageIdeal_mid_map_state {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) (g₀ : G.State) (f₁ : F.State) :
    ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun q (st : S.State × (G.State × F.State)) =>
          let (s, gf) := st
          ((OracleComp.interpret (singleStageWorldHandler G F.answer F.answer)
            ((singleStageSimHandler S q).run s)).run gf).map fun ((a, b), c) => (a, (b, c))))
      A.run).run (S.init, (g₀, f₁))).map (fun (out, (s, (g, f))) => (out, (g, (f, s)))) =
    (OracleComp.interpret
      (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun q (st : G.State × (F.State × S.State)) =>
          let (g, fs) := st
          ((OracleComp.interpret (indiffIdealHandler F S)
            ((singleStageDistHandler G q).run g)).run fs).map fun ((a, b), c) => (a, (b, c))))
      A.run).run (g₀, (f₁, S.init)) := by
  refine ProbOracleComp.run_interpret_map_state _ _
    (fun (s, (g, f)) => (g, (f, s))) (fun q ⟨s, g, f⟩ => ?_) A.run (S.init, (g₀, f₁))
  rcases q with gq | pq
  · change ((((OracleComp.interpret (singleStageWorldHandler G F.answer F.answer)
      ((StateT.lift (singleStageQueryG gq)).run s)).run (g, f)).map
        fun ((a, b), c) => (a, (b, c))).map fun (a, (s', (g', f'))) => (a, (g', (f', s')))) =
      (((OracleComp.interpret (indiffIdealHandler F S)
        (liftHashToIndiff ((G.answer gq).run g))).run (f, s)).map
          fun ((a, b), c) => (a, (b, c)))
    rw [interpret_liftHashToIndiff_ideal]
    simp only [StateT.run_lift, interp_norm, singleStageQueryG, singleStageWorldHandler,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
      Function.comp_def]
    simp only [StateT.run, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  · change ((((OracleComp.interpret (singleStageWorldHandler G F.answer F.answer)
      (liftHashToAux (S.sim pq s))).run (g, f)).map
        fun ((a, b), c) => (a, (b, c))).map fun (a, (s', (g', f'))) => (a, (g', (f', s')))) =
      (((OracleComp.interpret (indiffIdealHandler F S)
        ((StateT.lift (indiffQueryP pq)).run g)).run (f, s)).map
          fun ((a, b), c) => (a, (b, c)))
    rw [interpret_liftHashToAux_ideal]
    simp only [StateT.run_lift, interp_norm, indiffQueryP, indiffIdealHandler, singleStageRunH,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp,
      Function.comp_def]
    simp only [StateT.run, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Exact ideal-world distributional equivalence: executing `G` with `F` against the
simulator-composed ideal adversary `A.composeSimulator S` produces the exact same Boolean
distribution as running `G.toDistinguisher A` in `indiffIdealGame F S`. -/
theorem singleStageIdealGame_composeSimulator_eq_indiffIdealGame
    {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    singleStageIdealGame G F (A.composeSimulator S) =
      indiffIdealGame F S (G.toDistinguisher A) := by
  unfold singleStageIdealGame singleStageExec indiffIdealGame
    SingleStageGame.toDistinguisher SingleStageAdversary.composeSimulator
  congr 1
  funext f₀
  simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.map_bind]
  rw [interpret_liftHashToIndiff_ideal]
  simp only [PMF.bind_map, Function.comp_def]
  congr 1
  funext ⟨g₀, f₁⟩
  dsimp only
  rw [PMF.monad_map_eq_map, PMF.bind_map]
  have hlhs := ProbOracleComp.run_interpret_run_interpret (singleStageSimHandler S)
    (sumHandler (m := StateT (G.State × F.State) PMF)
      (fun gq (st : G.State × F.State) =>
        let (g, f) := st
        ((singleStageRunH F.answer ((G.answer gq).run g)).run f).map
          fun ((resp, g'), f') => (resp, (g', f')))
      (fun aq (st : G.State × F.State) =>
        let (g, f) := st
        (F.answer aq f).map fun (resp, f') => (resp, (g, f'))))
    A.run S.init (g₀, f₁)
  have hrhs := ProbOracleComp.run_interpret_run_interpret (singleStageDistHandler G)
    (sumHandler (m := StateT (F.State × S.State) PMF)
      (fun x (st : F.State × S.State) =>
        let (f, s) := st
        (F.answer x f).map fun (y, f') => (y, (f', s)))
      (fun p (st : F.State × S.State) =>
        let (f, s) := st
        ((OracleComp.interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) F.answer)
          (S.sim p s)).run f).map fun ((r, s'), f') => (r, (f', s'))))
    A.run g₀ (f₁, S.init)
  change ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) _) _).run (g₀, f₁)).bind _ =
    ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) _) _).run (f₁, S.init)).bind _
  rw [hlhs, hrhs]
  simp only [PMF.bind_map, Function.comp_def]
  have hmid := singleStageIdeal_mid_map_state G F S A g₀ f₁
  symm
  change ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun q (st : G.State × (F.State × S.State)) =>
          let (g, fs) := st
          ((OracleComp.interpret (indiffIdealHandler F S)
            ((singleStageDistHandler G q).run g)).run fs).map fun ((a, b), c) => (a, (b, c))))
      A.run).run (g₀, (f₁, S.init))).bind _ = _
  rw [← hmid, PMF.bind_map]
  congr 1
  funext ⟨out, s₂, g₁, f₂⟩
  dsimp only [Function.comp_def]
  rw [interpret_liftHashToIndiff_ideal, PMF.map_comp]
  rfl

/-! ### Cost and query-budget transfer theorems -/

private theorem isCostBounded_liftHashToIndiff {HQuery HDigest PQuery PResp α : Type}
    (cost : HQuery ⊕ PQuery → ℕ) (prog : ProbOracleComp (fun _ : HQuery => HDigest) α)
    (n : ℕ) (h : IsCostBounded (Sum.elim (fun _ => 0) (fun x => cost (.inl x))) prog n) :
    IsCostBounded (Sum.elim (fun _ => 0) cost)
      (liftHashToIndiff (PQuery := PQuery) (PResp := PResp) prog) n := by
  refine h.interpret fun q => ?_
  rcases q with k | x
  · exact ProbOracleComp.isCostBounded_sample cost (ProbComp.unifFin k)
  · exact ProbOracleComp.isCostBounded_query cost (.inl x)

private theorem queriesSatisfy_liftHashToIndiff {HQuery HDigest PQuery PResp α : Type}
    (p : HQuery → Prop) (prog : ProbOracleComp (fun _ : HQuery => HDigest) α)
    (h : ProbOracleComp.QueriesSatisfy p prog) :
    ProbOracleComp.QueriesSatisfy (Sum.elim p (fun _ => True))
      (liftHashToIndiff (PQuery := PQuery) (PResp := PResp) prog) := by
  classical
  refine (isCostBounded_liftHashToIndiff
    (fun q : HQuery ⊕ PQuery => if Sum.elim p (fun _ => True) q then 0 else 1)
    prog 0 (h.of_le fun q => ?_)).of_le fun q => ?_
  · rcases q with k | x
    · simp
    · simp only [Sum.elim_inr]
      exact le_rfl
  · rcases q with k | (x | pq)
    · simp
    · simp only [Sum.elim_inr, Sum.elim_inl]
      exact le_rfl
    · simp

/-- General cost-budget transfer for `G.toDistinguisher A`: if `G`'s hash calls respect
`(cInit, cAns, cFin)` under `cost ∘ Sum.inl`, each direct primitive call costs at most `cP` under
`cost ∘ Sum.inr`, and `A` makes at most `(qG, qP)` queries, then `G.toDistinguisher A` has total
`cost` at most `singleStageDistCost cInit cAns cP cFin qG qP`
(`= cInit + qG * cAns + qP * cP + cFin`). -/
theorem toDistinguisher_costBounded {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (A : SingleStageAdversary GSpec PQuery PResp Out)
    (cost : HQuery ⊕ PQuery → ℕ) (cInit cAns cP cFin qG qP : ℕ)
    (hG : G.CostBounded (fun x => cost (.inl x)) cInit cAns cFin)
    (hP : ∀ p, cost (.inr p) ≤ cP)
    (hA : A.QueryBounded qG qP) :
    (G.toDistinguisher A).CostBounded cost
      (singleStageDistCost cInit cAns cP cFin qG qP) := by
  unfold SingleStageGame.toDistinguisher IndiffDistinguisher.CostBounded
  let aCost : GQuery ⊕ PQuery → ℕ := fun | .inl _ => cAns | .inr _ => cP
  have hA_cost : IsCostBounded (Sum.elim (fun _ => 0) aCost) A.run (qG * cAns + qP * cP) := by
    have h1 := hA.game_le.mul_of_le (c := cAns) (cost' := Sum.elim (fun _ => 0)
      (fun q => singleStageCountG q * cAns)) fun q => by
        rcases q with _ | (_ | _) <;> simp
    have h2 := hA.aux_le.mul_of_le (c := cP) (cost' := Sum.elim (fun _ => 0)
      (fun q => singleStageCountAux q * cP)) fun q => by
        rcases q with _ | (_ | _) <;> simp
    refine (h1.add h2).of_le fun q => ?_
    rcases q with _ | (gq | pq) <;> simp [aCost]
  have hmid (g₀ : G.State) :
      IsCostBounded (Sum.elim (fun _ => 0) cost)
        ((OracleComp.interpret
          (sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (singleStageDistHandler G)) A.run).run g₀) (qG * cAns + qP * cP) := by
    refine ProbOracleComp.IsCostBounded.run_interpret (cost := aCost) (fun q s => ?_) hA_cost g₀
    rcases q with gq | pq
    · exact isCostBounded_liftHashToIndiff cost ((G.answer gq).run s) cAns (hG.answer_le gq s)
    · simp only [singleStageDistHandler, OracleComp.sumHandler, StateT.run_lift, aCost]
      exact ((ProbOracleComp.isCostBounded_query cost (.inr pq)).bind
        fun r => .pure (r, s) 0).mono (by simpa using hP pq)
  refine ((isCostBounded_liftHashToIndiff cost G.init cInit hG.init_le).bind fun g₀ =>
    (hmid g₀).bind fun res =>
      isCostBounded_liftHashToIndiff cost (G.finalize res.1 res.2) cFin
        (hG.finalize_le res.1 res.2)).mono ?_
  grind

/-- Hash-query count transfer for `G.toDistinguisher A` under `mdIndiffCountH`. -/
theorem toDistinguisher_countH_costBounded {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (A : SingleStageAdversary GSpec PQuery PResp Out)
    (qInit qAns qFin qG qP : ℕ)
    (hG : G.QueryBounded qInit qAns qFin)
    (hA : A.QueryBounded qG qP) :
    (G.toDistinguisher A).CostBounded mdIndiffCountH (qInit + qG * qAns + qFin) := by
  have h := toDistinguisher_costBounded G A mdIndiffCountH qInit qAns 0 qFin qG qP hG
    (fun _ => le_rfl) hA
  exact h.mono (by grind)

/-- Primitive-query count transfer for `G.toDistinguisher A` under `mdIndiffCountP`: since `G`
never queries `P` directly, the distinguisher makes at most `qP` primitive queries. -/
theorem toDistinguisher_countP_costBounded {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (A : SingleStageAdversary GSpec PQuery PResp Out)
    (qG qP : ℕ) (hA : A.QueryBounded qG qP) :
    (G.toDistinguisher A).CostBounded mdIndiffCountP qP := by
  have hG0 : G.CostBounded (fun x => mdIndiffCountP (PQuery := PQuery) (.inl x)) 0 0 0 :=
    { init_le := IsCostBounded.of_forall_cost_eq_zero (fun q => by rcases q with _ | _ <;> rfl) _
      answer_le := fun _ _ =>
        IsCostBounded.of_forall_cost_eq_zero (fun q => by rcases q with _ | _ <;> rfl) _
      finalize_le := fun _ _ =>
        IsCostBounded.of_forall_cost_eq_zero (fun q => by rcases q with _ | _ <;> rfl) _ }
  have h := toDistinguisher_costBounded G A mdIndiffCountP 0 0 1 0 qG qP hG0 (fun _ => le_rfl) hA
  exact h.mono (by grind)

/-- Query-predicate transfer for `G.toDistinguisher A`: if every hash query of `G` satisfies `p`,
then every external query of `G.toDistinguisher A` satisfies `Sum.elim p (fun _ => True)`. -/
theorem toDistinguisher_queriesSatisfy {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (A : SingleStageAdversary GSpec PQuery PResp Out)
    (p : HQuery → Prop) (hG : G.HashQueriesSatisfy p) :
    ProbOracleComp.QueriesSatisfy (Sum.elim p (fun _ => True)) (G.toDistinguisher A) := by
  classical
  unfold SingleStageGame.toDistinguisher
  refine OracleComp.QueriesSatisfy.bind (queriesSatisfy_liftHashToIndiff p G.init hG.init_satisfies)
    fun g₀ => OracleComp.QueriesSatisfy.bind ?_ fun res =>
      queriesSatisfy_liftHashToIndiff p (G.finalize res.1 res.2)
        (hG.finalize_satisfies res.1 res.2)
  have hzero : IsCostBounded (Sum.elim (fun _ => 0) (fun _ : GQuery ⊕ PQuery => 0)) A.run 0 :=
    IsCostBounded.of_forall_cost_eq_zero (fun q => by rcases q with _ | _ <;> rfl) A.run
  refine (ProbOracleComp.IsCostBounded.run_interpret
    (cost := fun _ : GQuery ⊕ PQuery => 0)
    (cost' := fun q : HQuery ⊕ PQuery => if Sum.elim p (fun _ => True) q then 0 else 1)
    (fun q s => ?_) hzero g₀).of_le fun q => by
      rcases q with _ | (x | pq)
      · simp
      · simp only [Sum.elim_inr, Sum.elim_inl]
        exact le_rfl
      · simp
  rcases q with gq | pq
  · exact (queriesSatisfy_liftHashToIndiff p ((G.answer gq).run s)
      (hG.answer_satisfies gq s)).of_le fun q => by
        rcases q with _ | (x | pq)
        · simp
        · simp only [Sum.elim_inr, Sum.elim_inl]
          exact le_rfl
        · simp
  · simp only [singleStageDistHandler, OracleComp.sumHandler, StateT.run_lift]
    exact ((ProbOracleComp.isCostBounded_query
      (spec := IndiffSpec HQuery HDigest PQuery PResp)
      (fun q : HQuery ⊕ PQuery => if Sum.elim p (fun _ => True) q then 0 else 1)
      (.inr pq)).bind fun r => .pure (r, s) 0).mono (by simp)

/-- Query-budget transfer for `A.composeSimulator S`: if `A` makes at most `qG` game queries and
`qP` primitive queries, and each simulator call makes at most `qS` ideal `F`-queries, then
`A.composeSimulator S` makes at most `qG` game queries and `qP * qS` ideal `F`-queries. -/
theorem composeSimulator_queryBounded {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out)
    (qG qP qS : ℕ)
    (hS : S.QueryBounded qS) (hA : A.QueryBounded qG qP) :
    (A.composeSimulator S).QueryBounded qG (qP * qS) where
  game_le := by
    unfold SingleStageAdversary.composeSimulator
    rw [isCostBounded_map_iff]
    refine ProbOracleComp.IsCostBounded.run_interpret (cost := singleStageCountG)
      (cost' := singleStageCountG) (fun q s => ?_) hA.game_le S.init
    rcases q with gq | pq
    · simp only [singleStageSimHandler, OracleComp.sumHandler, StateT.run_lift, singleStageQueryG,
        singleStageCountG_inl]
      exact ((ProbOracleComp.isCostBounded_query singleStageCountG (.inl gq)).bind
        fun r => .pure (r, s) 0).mono (by simp)
    · simp only [singleStageSimHandler, OracleComp.sumHandler, singleStageCountG_inr]
      have h0 : IsCostBounded (fun _ : ℕ ⊕ HQuery => 0) (S.sim pq s) 0 :=
        IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) (S.sim pq s)
      refine h0.interpret fun r => ?_
      rcases r with k | x
      · exact ProbOracleComp.isCostBounded_sample singleStageCountG (ProbComp.unifFin k)
      · exact ProbOracleComp.isCostBounded_query singleStageCountG (.inr x)
  aux_le := by
    unfold SingleStageAdversary.composeSimulator
    rw [isCostBounded_map_iff]
    have hA_scaled : IsCostBounded (Sum.elim (fun _ => 0) (fun q => singleStageCountAux q * qS))
        A.run (qP * qS) :=
      hA.aux_le.mul_of_le fun q => by
        rcases q with _ | (gq | pq) <;> simp
    refine ProbOracleComp.IsCostBounded.run_interpret
      (cost := fun q => singleStageCountAux q * qS)
      (cost' := singleStageCountAux) (fun q s => ?_) hA_scaled S.init
    rcases q with gq | pq
    · simp only [singleStageSimHandler, OracleComp.sumHandler, StateT.run_lift, singleStageQueryG,
        singleStageCountAux_inl, zero_mul]
      exact ((ProbOracleComp.isCostBounded_query singleStageCountAux (.inl gq)).bind
        fun r => .pure (r, s) 0).mono (by simp)
    · simp only [singleStageSimHandler, OracleComp.sumHandler, singleStageCountAux_inr, one_mul]
      refine (hS pq s).interpret fun r => ?_
      rcases r with k | x
      · exact ProbOracleComp.isCostBounded_sample singleStageCountAux (ProbComp.unifFin k)
      · exact ProbOracleComp.isCostBounded_query singleStageCountAux (.inr x)

/-! ### Classical Maurer–Renner–Holenstein (2004) single-stage composition theorems -/

/-- Exact `ℝ≥0` advantage identity between a single-stage game in the real world `(C^P, P)` and
in the ideal world `(F, S^F)` with simulator-composed adversary `A.composeSimulator S`. -/
theorem advantage_singleStageRealGame_idealGame {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    Game.advantage (singleStageRealGame G C P A)
        (singleStageIdealGame G F (A.composeSimulator S)) =
      Game.advantage (indiffRealGame C P (G.toDistinguisher A))
        (indiffIdealGame F S (G.toDistinguisher A)) := by
  rw [singleStageRealGame_eq_indiffRealGame,
    singleStageIdealGame_composeSimulator_eq_indiffIdealGame]

/-- Real-valued difference between single-stage real and ideal success probabilities equals the
indifferentiability advantage of `G.toDistinguisher A`. -/
theorem abs_sub_succProbability_singleStageRealGame {HQuery HDigest PQuery PResp GQuery : Type}
    {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    |Pr[singleStageRealGame G C P A] - Pr[singleStageIdealGame G F (A.composeSimulator S)]| =
      indiffAdvantage C P F S (G.toDistinguisher A) := by
  rw [indiffAdvantage_eq, ← singleStageRealGame_eq_indiffRealGame,
    ← singleStageIdealGame_composeSimulator_eq_indiffIdealGame]

/-- Pointwise one-sided single-stage composition bound: the real-world success probability of `A`
is at most the ideal-world success probability of `A.composeSimulator S` plus the
indifferentiability advantage of `G.toDistinguisher A`. -/
theorem succProbability_singleStageRealGame_le_add_indiffAdvantage
    {HQuery HDigest PQuery PResp GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    Pr[singleStageRealGame G C P A] ≤
      Pr[singleStageIdealGame G F (A.composeSimulator S)] +
        indiffAdvantage C P F S (G.toDistinguisher A) := by
  have habs := abs_sub_succProbability_singleStageRealGame G C P F S A
  have hle := le_abs_self
    (Pr[singleStageRealGame G C P A] - Pr[singleStageIdealGame G F (A.composeSimulator S)])
  linarith

/-- **Single-stage indifferentiability composition (one-sided / search-game preservation, `ℝ`)**
(unregistered query-bounded step after [MaurerRennerHolenstein2004], `#5293`): if every
`(qG, qP * qS)`-bounded ideal adversary wins `G^F` with probability at most `δ`, and `(C, P)` is
`(Q, ε)`-indifferentiable from `(F, S)` under cost model `cost` with `S.QueryBounded qS` and
`singleStageDistCost cInit cAns cP cFin qG qP ≤ Q`, then every `(qG, qP)`-bounded real adversary
wins `G^{C^P}` with probability at most `δ + ε`. -/
theorem singleStage_composition_succProbability_le
    {HQuery HDigest PQuery PResp GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (cost : HQuery ⊕ PQuery → ℕ) (cInit cAns cP cFin qG qP qS Q : ℕ) (δ ε : ℝ)
    (hS : S.QueryBounded qS)
    (hG : G.CostBounded (fun x => cost (.inl x)) cInit cAns cFin)
    (hP : ∀ p, cost (.inr p) ≤ cP)
    (hQ : singleStageDistCost cInit cAns cP cFin qG qP ≤ Q)
    (hindiff : ∀ D, D.CostBounded cost Q → indiffAdvantage C P F S D ≤ ε)
    (hideal : ∀ A' : SingleStageAdversary GSpec HQuery HDigest Out,
      A'.QueryBounded qG (qP * qS) → Pr[singleStageIdealGame G F A'] ≤ δ)
    (A : SingleStageAdversary GSpec PQuery PResp Out) (hA : A.QueryBounded qG qP) :
    Pr[singleStageRealGame G C P A] ≤ δ + ε := by
  have hstep := succProbability_singleStageRealGame_le_add_indiffAdvantage G C P F S A
  have hD : (G.toDistinguisher A).CostBounded cost Q :=
    (toDistinguisher_costBounded G A cost cInit cAns cP cFin qG qP hG hP hA).mono hQ
  have hA' : (A.composeSimulator S).QueryBounded qG (qP * qS) :=
    composeSimulator_queryBounded S A qG qP qS hS hA
  linarith [hindiff (G.toDistinguisher A) hD, hideal (A.composeSimulator S) hA']

/-- **Single-stage indifferentiability composition (one-sided / search-game preservation, `ℝ≥0`)**
(unregistered query-bounded step after [MaurerRennerHolenstein2004], `#5293`): `ℝ≥0` form via
`Game.succProbability` and `Game.advantage`. -/
theorem singleStage_composition_succProbability_le_nnreal
    {HQuery HDigest PQuery PResp GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (G : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (cost : HQuery ⊕ PQuery → ℕ) (cInit cAns cP cFin qG qP qS Q : ℕ) (δ ε : ℝ≥0)
    (hS : S.QueryBounded qS)
    (hG : G.CostBounded (fun x => cost (.inl x)) cInit cAns cFin)
    (hP : ∀ p, cost (.inr p) ≤ cP)
    (hQ : singleStageDistCost cInit cAns cP cFin qG qP ≤ Q)
    (hindiff : ∀ D, D.CostBounded cost Q →
      Game.advantage (indiffRealGame C P D) (indiffIdealGame F S D) ≤ ε)
    (hideal : ∀ A' : SingleStageAdversary GSpec HQuery HDigest Out,
      A'.QueryBounded qG (qP * qS) → (singleStageIdealGame G F A').succProbability ≤ δ)
    (A : SingleStageAdversary GSpec PQuery PResp Out) (hA : A.QueryBounded qG qP) :
    (singleStageRealGame G C P A).succProbability ≤ δ + ε := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_succProbability]
  exact singleStage_composition_succProbability_le G C P F S cost cInit cAns cP cFin qG qP qS Q
    (δ : ℝ) (ε : ℝ) hS hG hP hQ
    (fun D hD => by
      rw [indiffAdvantage]
      exact NNReal.coe_le_coe.mpr (hindiff D hD))
    (fun A' hA' => by
      rw [← Game.coe_succProbability]
      exact NNReal.coe_le_coe.mpr (hideal A' hA'))
    A hA

/-- Pointwise two-game distinguishing triangle inequality in `ℝ≥0`: distinguishing `G₁^{C^P}` from
`G₂^{C^P}` is at most distinguishing `G₁^F` from `G₂^F` via `A.composeSimulator S` plus the
indifferentiability advantages of `G₁.toDistinguisher A` and `G₂.toDistinguisher A`. -/
theorem advantage_singleStageRealGame_le
    {HQuery HDigest PQuery PResp GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (G₁ G₂ : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (A : SingleStageAdversary GSpec PQuery PResp Out) :
    Game.advantage (singleStageRealGame G₁ C P A) (singleStageRealGame G₂ C P A) ≤
      Game.advantage (singleStageIdealGame G₁ F (A.composeSimulator S))
        (singleStageIdealGame G₂ F (A.composeSimulator S)) +
      Game.advantage (indiffRealGame C P (G₁.toDistinguisher A))
        (indiffIdealGame F S (G₁.toDistinguisher A)) +
      Game.advantage (indiffRealGame C P (G₂.toDistinguisher A))
        (indiffIdealGame F S (G₂.toDistinguisher A)) := by
  have htri :
      Game.advantage (singleStageRealGame G₁ C P A) (singleStageRealGame G₂ C P A) ≤
        Game.advantage (indiffRealGame C P (G₁.toDistinguisher A))
          (indiffIdealGame F S (G₁.toDistinguisher A)) +
        Game.advantage (singleStageIdealGame G₁ F (A.composeSimulator S))
          (singleStageIdealGame G₂ F (A.composeSimulator S)) +
        Game.advantage (indiffRealGame C P (G₂.toDistinguisher A))
          (indiffIdealGame F S (G₂.toDistinguisher A)) := by
    game_trans [singleStageIdealGame G₁ F (A.composeSimulator S),
        singleStageIdealGame G₂ F (A.composeSimulator S)]
      using [le_of_eq (advantage_singleStageRealGame_idealGame G₁ C P F S A),
        le_rfl,
        le_of_eq (advantage_singleStageRealGame_idealGame G₂ C P F S A)]
  exact htri.trans_eq (by ring)

/-- **Single-stage indifferentiability composition (two-game distinguishing preservation, `ℝ`)**
(unregistered query-bounded step after [MaurerRennerHolenstein2004], `#5293`): if every
`(qG, qP * qS)`-bounded ideal adversary distinguishes `G₁^F` from `G₂^F` with advantage at most
`δ`, and `(C, P)` is `(Q₁, ε₁)`- and `(Q₂, ε₂)`-indifferentiable from `(F, S)` under cost model
`cost`, then every `(qG, qP)`-bounded real adversary distinguishes `G₁^{C^P}` from `G₂^{C^P}` with
advantage at most `δ + ε₁ + ε₂`. -/
theorem singleStage_composition_advantage_le
    {HQuery HDigest PQuery PResp GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (G₁ G₂ : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (cost : HQuery ⊕ PQuery → ℕ)
    (cInit₁ cAns₁ cFin₁ cInit₂ cAns₂ cFin₂ cP qG qP qS Q₁ Q₂ : ℕ) (δ ε₁ ε₂ : ℝ)
    (hS : S.QueryBounded qS)
    (hG₁ : G₁.CostBounded (fun x => cost (.inl x)) cInit₁ cAns₁ cFin₁)
    (hG₂ : G₂.CostBounded (fun x => cost (.inl x)) cInit₂ cAns₂ cFin₂)
    (hP : ∀ p, cost (.inr p) ≤ cP)
    (hQ₁ : singleStageDistCost cInit₁ cAns₁ cP cFin₁ qG qP ≤ Q₁)
    (hQ₂ : singleStageDistCost cInit₂ cAns₂ cP cFin₂ qG qP ≤ Q₂)
    (hindiff₁ : ∀ D, D.CostBounded cost Q₁ → indiffAdvantage C P F S D ≤ ε₁)
    (hindiff₂ : ∀ D, D.CostBounded cost Q₂ → indiffAdvantage C P F S D ≤ ε₂)
    (hideal : ∀ A' : SingleStageAdversary GSpec HQuery HDigest Out,
      A'.QueryBounded qG (qP * qS) →
      (Game.advantage (singleStageIdealGame G₁ F A') (singleStageIdealGame G₂ F A') : ℝ) ≤ δ)
    (A : SingleStageAdversary GSpec PQuery PResp Out) (hA : A.QueryBounded qG qP) :
    (Game.advantage (singleStageRealGame G₁ C P A) (singleStageRealGame G₂ C P A) : ℝ) ≤
      δ + ε₁ + ε₂ := by
  have htri := NNReal.coe_le_coe.mpr (advantage_singleStageRealGame_le G₁ G₂ C P F S A)
  simp only [NNReal.coe_add] at htri
  have hD₁ : (G₁.toDistinguisher A).CostBounded cost Q₁ :=
    (toDistinguisher_costBounded G₁ A cost cInit₁ cAns₁ cP cFin₁ qG qP hG₁ hP hA).mono hQ₁
  have hD₂ : (G₂.toDistinguisher A).CostBounded cost Q₂ :=
    (toDistinguisher_costBounded G₂ A cost cInit₂ cAns₂ cP cFin₂ qG qP hG₂ hP hA).mono hQ₂
  have hA' : (A.composeSimulator S).QueryBounded qG (qP * qS) :=
    composeSimulator_queryBounded S A qG qP qS hS hA
  have h1 := hindiff₁ (G₁.toDistinguisher A) hD₁
  have h2 := hindiff₂ (G₂.toDistinguisher A) hD₂
  have hid := hideal (A.composeSimulator S) hA'
  rw [indiffAdvantage] at h1 h2
  linarith

/-- **Single-stage indifferentiability composition (two-game distinguishing preservation, `ℝ≥0`)**
(unregistered query-bounded step after [MaurerRennerHolenstein2004], `#5293`): `ℝ≥0` form via
`Game.advantage`. -/
theorem singleStage_composition_advantage_le_nnreal
    {HQuery HDigest PQuery PResp GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (G₁ G₂ : SingleStageGame HQuery HDigest GQuery GSpec Out)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (cost : HQuery ⊕ PQuery → ℕ)
    (cInit₁ cAns₁ cFin₁ cInit₂ cAns₂ cFin₂ cP qG qP qS Q₁ Q₂ : ℕ) (δ ε₁ ε₂ : ℝ≥0)
    (hS : S.QueryBounded qS)
    (hG₁ : G₁.CostBounded (fun x => cost (.inl x)) cInit₁ cAns₁ cFin₁)
    (hG₂ : G₂.CostBounded (fun x => cost (.inl x)) cInit₂ cAns₂ cFin₂)
    (hP : ∀ p, cost (.inr p) ≤ cP)
    (hQ₁ : singleStageDistCost cInit₁ cAns₁ cP cFin₁ qG qP ≤ Q₁)
    (hQ₂ : singleStageDistCost cInit₂ cAns₂ cP cFin₂ qG qP ≤ Q₂)
    (hindiff₁ : ∀ D, D.CostBounded cost Q₁ →
      Game.advantage (indiffRealGame C P D) (indiffIdealGame F S D) ≤ ε₁)
    (hindiff₂ : ∀ D, D.CostBounded cost Q₂ →
      Game.advantage (indiffRealGame C P D) (indiffIdealGame F S D) ≤ ε₂)
    (hideal : ∀ A' : SingleStageAdversary GSpec HQuery HDigest Out,
      A'.QueryBounded qG (qP * qS) →
      Game.advantage (singleStageIdealGame G₁ F A') (singleStageIdealGame G₂ F A') ≤ δ)
    (A : SingleStageAdversary GSpec PQuery PResp Out) (hA : A.QueryBounded qG qP) :
    Game.advantage (singleStageRealGame G₁ C P A) (singleStageRealGame G₂ C P A) ≤
      δ + ε₁ + ε₂ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add]
  exact singleStage_composition_advantage_le G₁ G₂ C P F S cost
    cInit₁ cAns₁ cFin₁ cInit₂ cAns₂ cFin₂ cP qG qP qS Q₁ Q₂ (δ : ℝ) (ε₁ : ℝ) (ε₂ : ℝ)
    hS hG₁ hG₂ hP hQ₁ hQ₂
    (fun D hD => by
      rw [indiffAdvantage]
      exact NNReal.coe_le_coe.mpr (hindiff₁ D hD))
    (fun D hD => by
      rw [indiffAdvantage]
      exact NNReal.coe_le_coe.mpr (hindiff₂ D hD))
    (fun A' hA' => NNReal.coe_le_coe.mpr (hideal A' hA'))
    A hA

/-! ### Concrete end-to-end instantiations: Prefix-Free Merkle–Damgård and Sponge -/

/-- End-to-end single-stage composition for generic prefix-free Merkle–Damgård
(`indiffAdvantage_prefixFreeMD_le`, after [MaurerRennerHolenstein2004],
[CoronDodisMalinaudPuniya2005]): ideal-RO single-stage security `δ` against `(qG, qP)`-bounded
adversaries transfers to `prefixFreeMDConstruction iv pf` up to additive error `Q² / |H|`
whenever `cInit + qG * cAns + qP + cFin ≤ Q`. -/
theorem singleStage_prefixFreeMD_succProbability_le
    {M H B GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    (iv : H) (pf : M → List B) (hpf : IsPrefixFreeEncoding pf)
    (pfInv : List B → Option M) (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (G : SingleStageGame M H GQuery GSpec Out)
    (cInit cAns cFin qG qP Q : ℕ) (δ : ℝ)
    (hG : G.CostBounded (fun m => (pf m).length) cInit cAns cFin)
    (hQ : singleStageDistCost cInit cAns 1 cFin qG qP ≤ Q)
    (hideal : ∀ A' : SingleStageAdversary GSpec M H Out,
      A'.QueryBounded qG qP → Pr[singleStageIdealGame G (indiffLazyUniformRO M H) A'] ≤ δ)
    (A : SingleStageAdversary GSpec (H × B) H Out) (hA : A.QueryBounded qG qP) :
    Pr[singleStageRealGame G (prefixFreeMDConstruction iv pf)
        (indiffEagerUniformFunc (H × B) H) A] ≤
      δ + (Q : ℝ) ^ 2 / Fintype.card H :=
  singleStage_composition_succProbability_le G (prefixFreeMDConstruction iv pf)
    (indiffEagerUniformFunc (H × B) H) (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv)
    (mdIndiffCost pf) cInit cAns 1 cFin qG qP 1 Q δ ((Q : ℝ) ^ 2 / Fintype.card H)
    (simPrefixFreeMD_queryBounded iv pfInv) hG (fun _ => le_rfl) hQ
    (fun D hD => indiffAdvantage_prefixFreeMD_le iv pf hpf pfInv hpfInv D Q hD)
    (fun A' hA' => hideal A' (by simpa only [mul_one] using hA'))
    A hA

/-- End-to-end single-stage composition for `stopBitEncode` prefix-free Merkle–Damgård
(`indiffAdvantage_prefixFreeMD_stopBitEncode_le`, after [MaurerRennerHolenstein2004],
[CoronDodisMalinaudPuniya2005]): ideal-RO single-stage security `δ` against `(qG, qP)`-bounded
adversaries transfers to `prefixFreeMDConstruction iv stopBitEncode` up to additive error
`((qInit + qG * qAns + qFin) * L + qP)² / |H|`. -/
theorem singleStage_prefixFreeMD_stopBitEncode_succProbability_le
    {n : ℕ} {H GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (iv : H)
    (G : SingleStageGame {m : List (BitString n) // m ≠ []} H GQuery GSpec Out)
    (qInit qAns qFin L qG qP : ℕ) (δ : ℝ)
    (hG : G.QueryBounded qInit qAns qFin)
    (hLen : G.HashQueriesSatisfy (fun m => m.val.length ≤ L))
    (hideal : ∀ A' : SingleStageAdversary GSpec {m : List (BitString n) // m ≠ []} H Out,
      A'.QueryBounded qG qP →
      Pr[singleStageIdealGame G (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H) A'] ≤ δ)
    (A : SingleStageAdversary GSpec (H × BitString (n + 1)) H Out) (hA : A.QueryBounded qG qP) :
    Pr[singleStageRealGame G
        (prefixFreeMDConstruction iv
          (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (H × BitString (n + 1)) H) A] ≤
      δ + (((qInit + qG * qAns + qFin) * L + qP : ℕ) : ℝ) ^ 2 / Fintype.card H := by
  have hstep := succProbability_singleStageRealGame_le_add_indiffAdvantage G
    (prefixFreeMDConstruction iv
      (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
    (indiffEagerUniformFunc (H × BitString (n + 1)) H)
    (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H)
    (simPrefixFreeMD iv stopBitDecode) A
  have hH := toDistinguisher_countH_costBounded G A qInit qAns qFin qG qP hG hA
  have hF := toDistinguisher_countP_costBounded G A qG qP hA
  have hL : ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe L) (G.toDistinguisher A) := by
    refine (toDistinguisher_queriesSatisfy G A (fun m => m.val.length ≤ L) hLen).mono fun q hq => ?_
    rcases q with m | p
    · exact hq
    · trivial
  have hind := indiffAdvantage_prefixFreeMD_stopBitEncode_le iv (G.toDistinguisher A)
    (qInit + qG * qAns + qFin) L qP hH hL hF
  have hA' : (A.composeSimulator (simPrefixFreeMD iv stopBitDecode)).QueryBounded qG qP := by
    simpa only [mul_one] using
      composeSimulator_queryBounded (simPrefixFreeMD iv stopBitDecode) A qG qP 1
        (simPrefixFreeMD_queryBounded iv stopBitDecode) hA
  linarith [hideal _ hA']

/-- End-to-end single-stage composition for the random-transformation Sponge construction
(`spongeRF_indifferentiable`, after [MaurerRennerHolenstein2004],
[BertoniDaemenPeetersVanAssche2008]): ideal-RO single-stage security `δ` transfers to
`spongeRFConstruction pad k` up to additive error `Q² / |C|`. -/
theorem singleStage_spongeRF_succProbability_le
    {M R C GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    [DecidableEq M] [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (G : SingleStageGame M (Fin (k + 1) → R) GQuery GSpec Out)
    (cInit cAns cFin qG qP Q : ℕ) (δ : ℝ)
    (hG : G.CostBounded (fun m => (pad m).length + k) cInit cAns cFin)
    (hQ : singleStageDistCost cInit cAns 1 cFin qG qP ≤ Q)
    (hideal : ∀ A' : SingleStageAdversary GSpec M (Fin (k + 1) → R) Out,
      A'.QueryBounded qG qP →
      Pr[singleStageIdealGame G (indiffLazyUniformRO M (Fin (k + 1) → R)) A'] ≤ δ)
    (A : SingleStageAdversary GSpec (R × C) (R × C) Out) (hA : A.QueryBounded qG qP) :
    Pr[singleStageRealGame G (spongeRFConstruction pad k)
        (indiffEagerUniformFunc (R × C) (R × C)) A] ≤
      δ + (Q : ℝ) ^ 2 / Fintype.card C :=
  singleStage_composition_succProbability_le G (spongeRFConstruction pad k)
    (indiffEagerUniformFunc (R × C) (R × C)) (indiffLazyUniformRO M (Fin (k + 1) → R))
    (simSpongeRF k padInv) (spongeRFCost pad k) cInit cAns 1 cFin qG qP 1 Q δ
    ((Q : ℝ) ^ 2 / Fintype.card C) (simSpongeRF_queryBounded k padInv) hG (fun _ => le_rfl) hQ
    (fun D hD => spongeRF_indifferentiable pad hpad k padInv hpadInv D Q hD)
    (fun A' hA' => hideal A' (by simpa only [mul_one] using hA'))
    A hA

/-- End-to-end single-stage composition for the random-permutation Sponge construction
(`spongeRP_indifferentiable`, after [MaurerRennerHolenstein2004],
[BertoniDaemenPeetersVanAssche2008]): ideal-RO single-stage security `δ` transfers to
`spongeRPConstruction pad k` up to additive error `Q² / |C| + Q(Q - 1) / (2 |R| |C|)`. -/
theorem singleStage_spongeRP_succProbability_le
    {M R C GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    [DecidableEq M] [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (G : SingleStageGame M (Fin (k + 1) → R) GQuery GSpec Out)
    (cInit cAns cFin qG qP Q : ℕ) (δ : ℝ)
    (hG : G.CostBounded (fun m => (pad m).length + k) cInit cAns cFin)
    (hQ : singleStageDistCost cInit cAns 1 cFin qG qP ≤ Q)
    (hideal : ∀ A' : SingleStageAdversary GSpec M (Fin (k + 1) → R) Out,
      A'.QueryBounded qG qP →
      Pr[singleStageIdealGame G (indiffLazyUniformRO M (Fin (k + 1) → R)) A'] ≤ δ)
    (A : SingleStageAdversary GSpec (PermQuery (R × C)) (R × C) Out) (hA : A.QueryBounded qG qP) :
    Pr[singleStageRealGame G (spongeRPConstruction pad k)
        (indiffEagerUniformPerm (R × C)) A] ≤
      δ + ((Q : ℝ) ^ 2 / Fintype.card C +
        (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C)) :=
  singleStage_composition_succProbability_le G (spongeRPConstruction pad k)
    (indiffEagerUniformPerm (R × C)) (indiffLazyUniformRO M (Fin (k + 1) → R))
    (simSpongeRP k padInv) (spongeRPCost pad k) cInit cAns 1 cFin qG qP 1 Q δ
    ((Q : ℝ) ^ 2 / Fintype.card C +
      (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C))
    (simSpongeRP_queryBounded k padInv) hG (fun _ => le_rfl) hQ
    (fun D hD => spongeRP_indifferentiable pad hpad k padInv hpadInv D Q hD)
    (fun A' hA' => hideal A' (by simpa only [mul_one] using hA'))
    A hA

/-- End-to-end single-stage composition for random-transformation Sponge with `pad10star`
(`spongeRF_pad10star_indifferentiable`). -/
theorem singleStage_spongeRF_pad10star_succProbability_le
    {r c : ℕ} {GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (hr : 0 < r) (k : ℕ)
    (G : SingleStageGame (List Bool) (Fin (k + 1) → BitString r) GQuery GSpec Out)
    (cInit cAns cFin qG qP Q : ℕ) (δ : ℝ)
    (hG : G.CostBounded (fun m => (spongePad10Star r m).length + k) cInit cAns cFin)
    (hQ : singleStageDistCost cInit cAns 1 cFin qG qP ≤ Q)
    (hideal : ∀ A' : SingleStageAdversary GSpec (List Bool) (Fin (k + 1) → BitString r) Out,
      A'.QueryBounded qG qP →
      Pr[singleStageIdealGame G
        (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r)) A'] ≤ δ)
    (A : SingleStageAdversary GSpec (BitString r × BitString c) (BitString r × BitString c) Out)
    (hA : A.QueryBounded qG qP) :
    Pr[singleStageRealGame G (spongeRFConstruction (spongePad10Star r) k)
        (indiffEagerUniformFunc (BitString r × BitString c) (BitString r × BitString c)) A] ≤
      δ + (Q : ℝ) ^ 2 / Fintype.card (BitString c) :=
  singleStage_spongeRF_succProbability_le (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) G cInit cAns cFin qG qP Q δ
    hG hQ hideal A hA

/-- End-to-end single-stage composition for random-permutation Sponge with `pad10star`
(`spongeRP_pad10star_indifferentiable`). -/
theorem singleStage_spongeRP_pad10star_succProbability_le
    {r c : ℕ} {GQuery : Type} {GSpec : OracleSpec GQuery} {Out : Type}
    (hr : 0 < r) (k : ℕ)
    (G : SingleStageGame (List Bool) (Fin (k + 1) → BitString r) GQuery GSpec Out)
    (cInit cAns cFin qG qP Q : ℕ) (δ : ℝ)
    (hG : G.CostBounded (fun m => (spongePad10Star r m).length + k) cInit cAns cFin)
    (hQ : singleStageDistCost cInit cAns 1 cFin qG qP ≤ Q)
    (hideal : ∀ A' : SingleStageAdversary GSpec (List Bool) (Fin (k + 1) → BitString r) Out,
      A'.QueryBounded qG qP →
      Pr[singleStageIdealGame G
        (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r)) A'] ≤ δ)
    (A : SingleStageAdversary GSpec (PermQuery (BitString r × BitString c))
      (BitString r × BitString c) Out)
    (hA : A.QueryBounded qG qP) :
    Pr[singleStageRealGame G (spongeRPConstruction (spongePad10Star r) k)
        (indiffEagerUniformPerm (BitString r × BitString c)) A] ≤
      δ + ((Q : ℝ) ^ 2 / Fintype.card (BitString c) +
        (Q : ℝ) * ((Q : ℝ) - 1) /
          (2 * Fintype.card (BitString r) * Fintype.card (BitString c))) :=
  singleStage_spongeRP_succProbability_le (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) G cInit cAns cFin qG qP Q δ
    hG hQ hideal A hA

end Cslib.Crypto
