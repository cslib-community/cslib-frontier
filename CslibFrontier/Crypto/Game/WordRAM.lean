/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.AttackResources
public import CslibFrontier.Computability.WordRAM.Oracle

/-!
# Concrete Oracle Word-RAM resource predicates for cryptographic games

Connects the canonical Oracle Word-RAM machine (`Cslib.WordRAM`) with finite concrete security
(`Cslib.Crypto.Game.IndistinguishableWithin`, `Cslib.Crypto.Game.SuccWithin`, and
`Cslib.Crypto.Game.AttackResources`).

Adversaries are concrete `WordOracleComp Op β` programs whose uniform Oracle Word-RAM realization
(`ComputesOracleWordRAM`) runs within a componentwise `WordRAMBudget Op` (time, code size,
workspace, total queries, per-op queries, and max request length) without scalar collapse.

## Main definitions

* `Cslib.Crypto.Game.WithinWordRAMUpTo`, `Cslib.Crypto.Game.WithinWordRAM`: concrete
  Word-RAM admissibility at parameter `n` within a `WordRAMBudget Op`.
* `Cslib.Crypto.Game.WordRAMBudget.IsPolynomial`: componentwise polynomial Word-RAM schedules.
* `Cslib.Crypto.Game.WordRAMBudget.toAttackExecutionResources`, `.FitsAttackResources`:
  componentwise alignment with `AttackResources.Fits`.

## Main results

* `Cslib.Crypto.Game.WithinWordRAMUpTo.mono`, `.queriesBounded`, `.withinQueries`:
  budget monotonicity and query extraction.
* `Cslib.Crypto.Game.IndistinguishableWithin.of_queryBounded_withinWordRAM`: any query-bounded
  security proof immediately yields `WithinWordRAM` concrete security.
* `Cslib.Crypto.Game.IndistinguishableWithin.of_wordRAM_reduction`,
  `Cslib.Crypto.Game.SuccWithin.of_wordRAM_reduction`: concrete Word-RAM reduction transfers.
* `Cslib.Crypto.Game.Indistinguishable.of_withinWordRAM`: concrete-to-asymptotic bridge.
-/

@[expose] public section

namespace Cslib.Crypto.Game

open Cslib.WordRAM Cslib.Probability

/-! ## Polynomial schedules and `AttackResources` alignment -/

namespace WordRAMBudget

variable {Op : Type*}

/-- A schedule of Word-RAM budgets is polynomial when each coordinate is polynomially bounded
independently. -/
structure IsPolynomial (schedule : ℕ → WordRAMBudget Op) : Prop where
  /-- Time bound grows at most polynomially. -/
  time : PolynomiallyBounded fun n => (schedule n).time
  /-- Static code size grows at most polynomially. -/
  codeSize : PolynomiallyBounded fun n => (schedule n).codeSize
  /-- Accessed cell workspace grows at most polynomially. -/
  workspace : PolynomiallyBounded fun n => (schedule n).workspace
  /-- Total oracle query bound grows at most polynomially. -/
  totalQueries : PolynomiallyBounded fun n => (schedule n).totalQueries
  /-- Each per-operation query count grows at most polynomially. -/
  queries : ∀ op, PolynomiallyBounded fun n => (schedule n).queries op
  /-- Each per-operation max request length grows at most polynomially. -/
  maxReqLen : ∀ op, PolynomiallyBounded fun n => (schedule n).maxReqLen op

/-- Componentwise alignment between a `WordRAMBudget` and an `AttackResources` profile, keeping
time, code size, workspace, queries, and request length separate. -/
def FitsAttackResources (budget : WordRAMBudget Op) (res : AttackResources) : Prop :=
  budget.time ≤ res.execution.onlineTime ∧
    budget.codeSize ≤ res.programBits ∧
    budget.workspace ≤ res.execution.onlineWorkspace ∧
    budget.totalQueries ≤ res.execution.classicalQueries ∧
    ∀ op, budget.maxReqLen op ≤ res.execution.requestBits

theorem fitsAttackResources_mono {b₁ b₂ : WordRAMBudget Op} {r₁ r₂ : AttackResources}
    (hb : b₁.Fits b₂) (hfit : FitsAttackResources b₂ r₁) (hr : r₁.Fits r₂) :
    FitsAttackResources b₁ r₂ :=
  ⟨hb.1.trans (hfit.1.trans hr.2.2.2.2.2.2.2.2.2.2.2.1),
   hb.2.1.trans (hfit.2.1.trans hr.2.2.1),
   hb.2.2.1.trans (hfit.2.2.1.trans hr.2.2.2.2.2.2.2.2.2.2.2.2.1),
   hb.2.2.2.1.trans (hfit.2.2.2.1.trans hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   fun op => (hb.2.2.2.2.2 op).trans
     ((hfit.2.2.2.2 op).trans hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩

/-- Zero-phase ledger carrying only online time and workspace coordinates for Word-RAM
projection. -/
def toAttackExecutionResources (inputBits replyBits outputBits maxReqBits : ℕ)
    (budget : WordRAMBudget Op) : AttackExecutionResources :=
  let zeroPhase : OnlinePhaseResources := ⟨0, 0⟩
  { inputBits := inputBits
    onlineTime := budget.time
    onlineWorkspace := budget.workspace
    phases :=
      { inputRead := zeroPhase
        compiler := zeroPhase
        compilerOutputCopy := zeroPhase
        marshalling := zeroPhase
        tags := zeroPhase
        dispatch := zeroPhase
        queryRequest := zeroPhase
        queryReply := zeroPhase
        handler := zeroPhase
        interpreter := ⟨budget.time, budget.workspace⟩
        controller := zeroPhase
        outputProduction := zeroPhase
        outputCopy := zeroPhase }
    compiler := ⟨0, 0⟩
    randomBits := 0
    classicalQueries := budget.totalQueries
    quantumQueries := 0
    qubits := 0
    gates := 0
    requestBits := maxReqBits
    replyBits := replyBits
    outputBits := outputBits }

end WordRAMBudget

/-! ## Concrete Word-RAM predicates for `Game` -/

/-- At parameter `n`, `adversary` is realized by a uniform Oracle Word-RAM program within
componentwise budget `r` on every auxiliary input of length at most `auxLen n`. -/
def WithinWordRAMUpTo (B : Basis) {Op β : Type} [DecidableEq Op]
    (output : β ↪ ℕ) (allowed : ℕ × List Bool → ℕ → Prop) (replyBound auxLen : ℕ → ℕ)
    (n : ℕ) (r : WordRAMBudget Op) (adversary : ℕ → List Bool → WordOracleComp Op β) : Prop :=
  ∃ Bsched : ℕ → ℕ → WordRAMBudget Op,
    (∀ m ≤ auxLen n, (Bsched n m).Fits r) ∧
    ComputesOracleWordRAM B output allowed (fun k _ => replyBound k) Bsched adversary

/-- At parameter `n` on empty auxiliary input `[]`, `adversary` is realized by a uniform Oracle
Word-RAM program within componentwise budget `r`. -/
abbrev WithinWordRAM (B : Basis) {Op β : Type} [DecidableEq Op]
    (output : β ↪ ℕ) (allowed : ℕ × List Bool → ℕ → Prop) (replyBound : ℕ → ℕ) :
    ℕ → WordRAMBudget Op → (ℕ → List Bool → WordOracleComp Op β) → Prop :=
  WithinWordRAMUpTo B output allowed replyBound (fun _ => 0)

theorem withinWordRAM_iff {B : Basis} {Op β : Type} [DecidableEq Op]
    {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop} {replyBound : ℕ → ℕ}
    {n : ℕ} {r : WordRAMBudget Op} {adversary : ℕ → List Bool → WordOracleComp Op β} :
    WithinWordRAM B output allowed replyBound n r adversary ↔
      ∃ Bsched : ℕ → ℕ → WordRAMBudget Op,
        (Bsched n 0).Fits r ∧
        ComputesOracleWordRAM B output allowed (fun k _ => replyBound k) Bsched adversary := by
  simp [WithinWordRAM, WithinWordRAMUpTo]

/-- Joint concrete predicate pairing `WithinWordRAM` with an explicit empty-auxiliary query
bound witness (mirroring `Game.WithinTimeAndQueries`). -/
def WithinWordRAMTimeAndQueries (B : Basis) {Op β : Type} [DecidableEq Op]
    (output : β ↪ ℕ) (allowed : ℕ × List Bool → ℕ → Prop) (replyBound : ℕ → ℕ)
    (n : ℕ) (r : WordRAMBudget Op) (adversary : ℕ → List Bool → WordOracleComp Op β) : Prop :=
  WithinWordRAM B output allowed replyBound n r adversary ∧
    QueriesBounded (adversary n []) r.totalQueries r.queries r.maxReqLen List.length

namespace WithinWordRAMUpTo

variable {B : Basis} {Op β : Type} [DecidableEq Op]
  {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop} {replyBound auxLen : ℕ → ℕ}
  {n : ℕ} {r r' : WordRAMBudget Op} {adversary : ℕ → List Bool → WordOracleComp Op β}

/-- Componentwise budget monotonicity for `WithinWordRAMUpTo`. -/
theorem mono (h : WithinWordRAMUpTo B output allowed replyBound auxLen n r adversary)
    (hfit : r.Fits r') :
    WithinWordRAMUpTo B output allowed replyBound auxLen n r' adversary :=
  let ⟨Bsched, hle, hcomp⟩ := h
  ⟨Bsched, fun m hm => (hle m hm).trans hfit, hcomp⟩

/-- Extract total, per-operation, and request-length query bounds on `adversary n []`. -/
theorem queriesBounded (h : WithinWordRAMUpTo B output allowed replyBound auxLen n r adversary) :
    QueriesBounded (adversary n []) r.totalQueries r.queries r.maxReqLen List.length := by
  obtain ⟨Bsched, hle, hcomp⟩ := h
  have h0 : (Bsched n 0).Fits r := hle 0 (Nat.zero_le _)
  have hqb := ComputesOracleWordRAMOn.query_bounds hcomp (n, [])
  simpa using hqb.mono h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2

/-- Extract `Game.WithinQueries` on `adversary n []`. -/
theorem withinQueries (h : WithinWordRAMUpTo B output allowed replyBound auxLen n r adversary) :
    WithinQueries n r.totalQueries adversary :=
  h.queriesBounded.1

/-- Promote `WithinWordRAM` to `WithinWordRAMTimeAndQueries`. -/
theorem withinWordRAMTimeAndQueries
    (h : WithinWordRAM B output allowed replyBound n r adversary) :
    WithinWordRAMTimeAndQueries B output allowed replyBound n r adversary :=
  ⟨h, h.queriesBounded⟩

end WithinWordRAMUpTo

/-! ## Concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` transfers -/

section Transfers

open scoped NNReal

/-- Every query-bounded advantage bound immediately yields concrete `WithinWordRAM` security using
the budget's `totalQueries` coordinate. -/
theorem IndistinguishableWithin.of_queryBounded_withinWordRAM (B : Basis) {Op β : Type}
    [DecidableEq Op] {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop}
    {replyBound : ℕ → ℕ}
    {game1 game2 : (ℕ → List Bool → WordOracleComp Op β) → ℕ → Game}
    (ε : ℕ → ℕ → ℝ≥0)
    (hbound : ∀ n Q adversary, (adversary n []).IsQueryBounded Q →
      advantage (game1 adversary n) (game2 adversary n) ≤ ε n Q) :
    IndistinguishableWithin game1 game2 (WithinWordRAM B output allowed replyBound)
      (fun n r => ε n r.totalQueries) :=
  fun n r adversary hw => hbound n r.totalQueries adversary hw.withinQueries

/-- Contravariant budget-map transfer for `IndistinguishableWithin` along any Word-RAM
admissibility refinement. -/
theorem IndistinguishableWithin.of_wordRAM_within {Op β : Type}
    {game1 game2 : (ℕ → List Bool → WordOracleComp Op β) → ℕ → Game}
    {SourceWithin TargetWithin :
      ℕ → WordRAMBudget Op → (ℕ → List Bool → WordOracleComp Op β) → Prop}
    {ε : ℕ → WordRAMBudget Op → ℝ≥0}
    (h : IndistinguishableWithin game1 game2 SourceWithin ε)
    (mapBudget : ℕ → WordRAMBudget Op → WordRAMBudget Op)
    (hsub : ∀ n r adversary,
      TargetWithin n r adversary → SourceWithin n (mapBudget n r) adversary) :
    IndistinguishableWithin game1 game2 TargetWithin (fun n r => ε n (mapBudget n r)) :=
  h.of_within mapBudget hsub

/-- **Two-sided concrete Word-RAM reduction.** Transfers `IndistinguishableWithin` from any
source assumption `(SourceWithin, ε)` to target `WithinWordRAM` adversaries via a concrete
reduction `reduce` and resource map `mapBudget`. -/
theorem IndistinguishableWithin.of_wordRAM_reduction
    {SourceAdversary OpTarget βTarget : Type} [DecidableEq OpTarget]
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → WordOracleComp OpTarget βTarget) → ℕ → Game}
    {SourceResource : Type}
    {SourceWithin : ℕ → SourceResource → SourceAdversary → Prop}
    {B : Basis} {output : βTarget ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop}
    {replyBound : ℕ → ℕ} {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : IndistinguishableWithin source1 source2 SourceWithin ε)
    (reduce : (ℕ → List Bool → WordOracleComp OpTarget βTarget) → SourceAdversary)
    (mapBudget : ℕ → WordRAMBudget OpTarget → SourceResource)
    (loss err : ℕ → WordRAMBudget OpTarget → ℝ≥0)
    (hwithin : ∀ n r adversary, WithinWordRAM B output allowed replyBound n r adversary →
      SourceWithin n (mapBudget n r) (reduce adversary))
    (hbound : ∀ n r adversary, WithinWordRAM B output allowed replyBound n r adversary →
      advantage (target1 adversary n) (target2 adversary n) ≤
        loss n r * advantage (source1 (reduce adversary) n) (source2 (reduce adversary) n) +
          err n r) :
    IndistinguishableWithin target1 target2 (WithinWordRAM B output allowed replyBound)
      (fun n r => loss n r * ε n (mapBudget n r) + err n r) :=
  hsource.of_reduction reduce mapBudget loss err hwithin hbound

/-- **One-sided concrete Word-RAM reduction.** Transfers `SuccWithin` from any source game to
target `WithinWordRAM` adversaries. -/
theorem SuccWithin.of_wordRAM_reduction
    {SourceAdversary OpTarget βTarget : Type} [DecidableEq OpTarget]
    {source : SourceAdversary → ℕ → Game}
    {target : (ℕ → List Bool → WordOracleComp OpTarget βTarget) → ℕ → Game}
    {SourceResource : Type}
    {SourceWithin : ℕ → SourceResource → SourceAdversary → Prop}
    {B : Basis} {output : βTarget ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop}
    {replyBound : ℕ → ℕ} {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : SuccWithin source SourceWithin ε)
    (reduce : (ℕ → List Bool → WordOracleComp OpTarget βTarget) → SourceAdversary)
    (mapBudget : ℕ → WordRAMBudget OpTarget → SourceResource)
    (loss err : ℕ → WordRAMBudget OpTarget → ℝ≥0)
    (hwithin : ∀ n r adversary, WithinWordRAM B output allowed replyBound n r adversary →
      SourceWithin n (mapBudget n r) (reduce adversary))
    (hbound : ∀ n r adversary, WithinWordRAM B output allowed replyBound n r adversary →
      succProbability (target adversary n) ≤
        loss n r * succProbability (source (reduce adversary) n) + err n r) :
    SuccWithin target (WithinWordRAM B output allowed replyBound)
      (fun n r => loss n r * ε n (mapBudget n r) + err n r) :=
  hsource.of_reduction reduce mapBudget loss err hwithin hbound

/-- **Concrete Word-RAM to asymptotic `Indistinguishable` bridge.** Whenever every `Admissible`
adversary admits a componentwise-polynomial `WordRAMBudget` schedule and `ε` is negligible along
every polynomial schedule, concrete `WithinWordRAM` security implies asymptotic security. -/
theorem Indistinguishable.of_withinWordRAM {B : Basis} {Op β : Type} [DecidableEq Op]
    {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop} {replyBound : ℕ → ℕ}
    {game1 game2 : (ℕ → List Bool → WordOracleComp Op β) → ℕ → Game}
    {ε : ℕ → WordRAMBudget Op → ℝ≥0}
    {Admissible : (ℕ → List Bool → WordOracleComp Op β) → Prop}
    (h : IndistinguishableWithin game1 game2 (WithinWordRAM B output allowed replyBound) ε)
    (hsched : ∀ adversary, Admissible adversary →
      ∃ r : ℕ → WordRAMBudget Op,
        WordRAMBudget.IsPolynomial r ∧
        ∀ n, WithinWordRAM B output allowed replyBound n (r n) adversary)
    (hneg : ∀ r : ℕ → WordRAMBudget Op, WordRAMBudget.IsPolynomial r →
      Negligible (fun n => ε n (r n))) :
    Indistinguishable game1 game2 Admissible :=
  h.indistinguishable WordRAMBudget.IsPolynomial hsched hneg

end Transfers

end Cslib.Crypto.Game
