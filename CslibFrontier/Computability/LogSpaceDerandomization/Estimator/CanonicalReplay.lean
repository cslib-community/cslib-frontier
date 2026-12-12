/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
-- A terminal read unfolds through the private owner row of its record.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
-- The lower tasks are read off the unexposed bodies of `firstRowTask` and `firstRowCall`.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
-- The final lookup is read off the unexposed body of `terminalReadCall`.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit

/-!
# Terminal replays keep rows canonical

A row context is *canonical* when its row is entered from the data of a mathematical row task
`τ : RowTask P HP` and environment `σ : Environment P 3` over its field modulus `P`:
`⟨P, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩`. The lemmas below show that the
recursive lookups of the forward stack stay among such contexts: every lower row reconstructed
from a canonical row's descriptors is the data of a mathematical task and environment, at a
smaller clock. Hence every owner that a chain of terminal records replays from a canonical root is
canonical, with a clock at most the root's. Separately, every row in a scope of the forward stack
has its numeric exponent bounded by the initial row's exponent allowance.

## Main results

* `DescKind.firstRowTask_ofTask_eq_some`, `Desc.terminalReadCall_ofTask_eq_some`: the lower rows
  of a mathematical task are mathematical tasks, for any number of correction rounds.
* `ForwardTerminal.TerminalFrame.replay_canonical`: replaying terminal records from a canonical
  root gives a canonical context, at a clock no larger than the root's.
* `ForwardTerminal.Invocation.context_exponent_le`: the exponent of a row in a reconstructed
  scope is at most the initial exponent allowance.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

/-- Every first lower task selected from a mathematical task is a mathematical task, whatever
the number of correction rounds used by a negation or a copy's left factor. -/
theorem DescKind.firstRowTask_ofTask_eq_some (κ : DescKind (Fin (HP.m + 1))) (τ : RowTask P HP)
    (rounds k : ℕ) {child : RowTaskData HP.m}
    (h : κ.firstRowTask (.ofTask τ) rounds P k = some child) :
    ∃ τ' : RowTask P HP, child = .ofTask τ' := by
  cases κ with
  | prep =>
    simp only [firstRowTask] at h
    split at h
    · cases h
      exact ⟨τ.preparation, (RowTaskData.ofTask_preparation τ).symm⟩
    · cases h
  | direct =>
    cases h
    exact ⟨τ.direct k, (RowTaskData.ofTask_direct τ k).symm⟩
  | product =>
    obtain ⟨κ', -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨τ.left κ', (RowTaskData.ofTask_left τ κ').symm⟩
  | neg =>
    cases h
    refine ⟨{ τ.negative with kind := .corr (rounds - 1) }, ?_⟩
    have h := RowTaskData.ofTask_negative τ
    simp only [RowTaskData.ofTask, RowTaskData.negative, RowTaskData.mk.injEq] at h ⊢
    exact ⟨h.1.symm, h.2.1.symm, trivial, h.2.2.2.symm⟩
  | exact => cases h
  | copy i j =>
    cases h
    exact ⟨τ.copy k i j, (RowTaskData.ofTask_copy τ k i j).symm⟩

/-- The first lookup of a mathematical task's descriptor asks for a mathematical task. -/
theorem Desc.firstRowCall_ofTask_eq_some (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (rounds N M d : ℕ) (σ : EnvData 3) {r : RowCallData HP.m}
    (h : D.firstRowCall p (.ofTask τ) rounds N M d P σ = some r) :
    ∃ τ' : RowTask P HP, r.task = .ofTask τ' := by
  obtain ⟨visit, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨child, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact D.kind.firstRowTask_ofTask_eq_some τ rounds _ hc

/-- The final lookup of a mathematical task's descriptor is the data of a mathematical task and
environment, at a clock reduced by at least the slack. -/
theorem Desc.terminalReadCall_ofTask_eq_some (D : Desc HP.m) (p : EstimatorParams)
    (τ : RowTask P HP) (rounds N M d : ℕ) (σ : Environment P 3) {r : Desc.TerminalReadCall HP.m}
    (h : D.terminalReadCall p (.ofTask τ) rounds N M d P (ofEnv σ) = some r) :
    ∃ (τ' : RowTask P HP) (σ' : Environment P 3),
      r.row = ⟨.ofTask τ', r.row.clock, ofEnv σ', r.row.port⟩ ∧ r.row.clock + d ≤ M := by
  obtain ⟨σ', env⟩ := D.terminalReadCall_environment p _ rounds N M d σ h
  have task : ∃ τ' : RowTask P HP, r.row.task = .ofTask τ' := by
    obtain ⟨visit, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i product
      obtain ⟨second, hs, he⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj he
      rw [D.secondRowCall_of_product p _ rounds N M d P _ product] at hs
      obtain ⟨first, -, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨τ.right _, (RowTaskData.ofTask_right τ _).symm⟩
    · obtain ⟨first, hf, he⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj he
      exact D.firstRowCall_ofTask_eq_some p τ rounds N M d _ hf
  obtain ⟨τ', task⟩ := task
  refine ⟨τ', σ', ?_, D.terminalReadCall_budget_add_slack_le p _ rounds N M d P _ h⟩
  rw [← task, ← env]

namespace ForwardTerminal

/-- A terminal record read at a row of a mathematical task and environment over the context's
field enters the data of a mathematical task and environment, at a smaller clock. -/
theorem TerminalFrame.read_ofTask_eq_some (p : EstimatorParams) (rounds N : ℕ)
    {f : TerminalFrame} {c : Context HP.m} (τ : RowTask P HP) (σ : Environment P 3)
    (query : KeptVisitInput) (hrow : c.row = some ⟨.ofTask τ, ofEnv σ, query⟩)
    (hmod : c.modulus = P) {call : Desc.TerminalReadCall HP.m}
    (h : f.read p rounds N c = some call) :
    ∃ (τ' : RowTask P HP) (σ' : Environment P 3),
      call.row = ⟨.ofTask τ', call.row.clock, ofEnv σ', call.row.port⟩ ∧
        call.row.clock < query.budget := by
  obtain ⟨-, -, drop⟩ := read_spec p rounds N hrow h
  have slack : 0 < f.slack query := Cslib.RowCompression.dyadicSlack_pos _ _
  change call.row.clock + f.slack query ≤ query.budget at drop
  simp only [read, owner, hrow, bind, Option.bind_some] at h
  split at h
  · rw [Option.bind_some] at h
    obtain ⟨κ, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Context.terminalRead, ownerRow, bind, Option.bind_some, hmod] at h
    obtain ⟨τ', σ', row, -⟩ := Desc.terminalReadCall_ofTask_eq_some _ _ τ rounds N _ _ σ
      ((DescriptorTerminal.Kind.terminalRequest κ (K := 0)).terminalChild_eq_some _ _ _ rounds N
        _ _ _ _ h)
    exact ⟨τ', σ', row, by omega⟩
  · cases h

/-- **Terminal replays keep rows canonical.** Replaying a chain of terminal records from a
canonical root, whose row enters a mathematical task and environment over the root's field,
reconstructs a canonical context with the same field and roof, at a clock at most the root's. -/
theorem TerminalFrame.replay_canonical (p : EstimatorParams) (rounds N roof : ℕ)
    (τ : RowTask P HP) (M : ℕ) (σ : Environment P 3) (port : ℕ) {frames : List TerminalFrame}
    {owner : Context HP.m}
    (h : replay p rounds N ⟨P, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ frames =
      some owner) :
    ∃ (τ' : RowTask P HP) (M' : ℕ) (σ' : Environment P 3) (port' : ℕ),
      owner = ⟨P, roof, some (Row.ofCall ⟨.ofTask τ', M', ofEnv σ', port'⟩)⟩ ∧ M' ≤ M := by
  induction frames generalizing owner with
  | nil =>
    cases h
    exact ⟨τ, M, σ, port, rfl, le_rfl⟩
  | cons f older ih =>
    change replayStep p rounds N f (replay p rounds N _ older) = _ at h
    obtain ⟨parent, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨call, hread, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨τ', M', σ', port', rfl, hM⟩ := ih hp
    obtain ⟨τ'', σ'', row, lt⟩ := read_ofTask_eq_some p rounds N τ' σ' _ rfl rfl hread
    refine ⟨τ'', call.row.clock, σ'', call.row.port, ?_, ?_⟩
    · rw [← row]
    · exact (Nat.le_of_lt lt).trans hM

/-- A row in the scope of a reconstructed invocation has a numeric exponent at most the initial
row's largest exponent plus its clock. Selecting a comparison side keeps the row's task. -/
theorem Invocation.context_exponent_le {α : Type} (p : EstimatorParams) (rounds : ℕ)
    {m l K N b ηBits : ℕ} (init : α → Context m) (stack : Stack m l K N b ηBits) (a : α)
    {r : Row m} (hr : (Invocation.reconstruct p rounds init (stack, a)).context.row = some r) :
    r.task.frame.a ≤ (init a).exponentAllowance := by
  obtain ⟨q, waiting⟩ := stack
  let i := Invocation.reconstruct p rounds init ((q, waiting), a)
  have base : ∃ r', i.base.row = some r' ∧ r'.task = r.task := by
    change i.context.row = some r at hr
    unfold Invocation.context at hr
    split at hr
    · exact ⟨r, hr, rfl⟩
    · split at hr
      · cases hr
      · simp only [Context.replayKept] at hr
        obtain ⟨r', hr', kept⟩ := Option.bind_eq_some_iff.mp hr
        refine ⟨r', hr', ?_⟩
        simp only [Row.kept] at kept
        split at kept <;> cases kept <;> rfl
  obtain ⟨r', hr', task⟩ := base
  rw [← task]
  exact Context.exponent_le_reconstruct p rounds N init a q waiting hr'

end ForwardTerminal

end Matrix.HierarchyParams.H4RankEnvironment
