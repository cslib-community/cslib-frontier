/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescent

/-!
# The lower rows of the lines of the capped descent

A line of the capped descent that ends at the capped position of a lower row of correction kind
(`lowLine`, and the left factor of a product) moves along the capped move of that row. The move of
a line along a lower row (`LowerMove`) runs the tour of that row, and the procedures of that tour
read its root row from the context, which names it through the node at which the line was entered
(`CtxRoot`). This file names that row.

The lower row of a line is `lowRow`, built as `descentLine` builds the line: at the budget of the
descriptor of the line, so it pays the slack of the group of the line from the budget of the row
of the line (`lowRow_budget`). A line moves along the base ports, or enters a child row and has no
lower row, or moves along the capped move of its lower row entered at its port
(`descentLine_lowRow`).

Three nodes run the move of a line: the chosen node `chosen rs ℓ e` moves up along the line
`(ℓ, e)` of the row of `rs`; the arrived node `arrived rs r` and, for a line that enters a child
row (the product), the first walk node `walk (r :: rs) 0 o` of the child row move back along the
line of the record `r` (`PositionDescent.backSpec`). The lower row of the line at a node is
`capLowRoot`, and `none` at every other node.

## Main definitions

* `lowRow`: the lower row of a line of the capped descent.
* `capLowRoot`: the lower row of the line at a node of a tour.

## Main results

* `lowRow_budget`: the lower row of a line pays the slack of its group.
* `descentLine_lowRow`: a line moves along the base ports, enters a child row, or moves along the
  capped move of its lower row.
* `capLowRoot_eq_some`: the lower row of the line at a node is the lower row of a line of a row
  of the tour.
* `capLowRoot_budget`: the lower row of the line at a node pays the slack of the group of the line
  from the budget of a row of the tour.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams PositionDescent
open Turing.CounterProgram.WithCalls

variable {P : ℕ} (p : EstimatorParams) (N M₀ : ℕ)

open Classical in
/-- **The lower row of a line of the capped descent**: the row whose capped position the line of
the term `e` of the group with code `ℓ` of the row `r` moves along (`lowLine`, and the left factor
of a product), as `descentLine` builds it, at the budget of the descriptor of the line. -/
noncomputable def lowRow (r : DescentRow P) (ℓ e : ℕ) : Option (DescentRow P) :=
  let D := Desc.ofNat concreteParams.m N (r.slack ℓ) e
  if ℓ < groups r.budget ∧ r.budget ≤ M₀ ∧ D.Admissible p r.task r.budget (r.slack ℓ) then
    let row (t : RowTask P concreteParams) : DescentRow P :=
      ⟨t, D.budget r.task.frame.a r.budget (r.slack ℓ),
        D.move r.task p.walk r.budget (r.slack ℓ) r.env⟩
    let first (t : RowTask P concreteParams) : Option (DescentRow P) :=
      if D.right % N = 0 ∧ t.kind.isCorrection then some (row t) else none
    match D.kind with
    | .product => r.task.leftKind.map fun κ => row (r.task.left κ)
    | .prep => if r.task.masked then first r.task.preparation else none
    | .direct => first (r.task.direct (D.exponent r.task.frame.a (r.slack ℓ)))
    | .neg => first r.task.negative
    | _ => none
  else none

variable (D : PositionDescent (DescentRow P) ℕ) (root : DescentRow P) in
/-- **The lower row of the line at a node** of the tour from `root`: the line `(ℓ, e)` of the row
of `rs` at the chosen node `chosen rs ℓ e`, and the line of the record `r` at the arrived node
`arrived rs r` and at the first walk node `walk (r :: rs) 0 o` of its child row. Only these nodes
move along a line. -/
noncomputable def capLowRoot : Node → Option (DescentRow P)
  | .chosen rs ℓ e => (D.row root rs).bind fun r => lowRow p N M₀ r ℓ e
  | .arrived rs r => (D.row root rs).bind fun c => lowRow p N M₀ c r.code r.term
  | .walk (r :: rs) 0 _ => (D.row root rs).bind fun c => lowRow p N M₀ c r.code r.term
  | _ => none

variable {p N M₀}

/-- **The lower row of a line pays the slack of its group** from the budget of the row of the
line, as the child rows do (`descentLine_child`). -/
theorem lowRow_budget {r r' : DescentRow P} {ℓ e : ℕ} (h : lowRow p N M₀ r ℓ e = some r') :
    r'.budget + r.slack ℓ ≤ r.budget := by
  unfold lowRow at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hA
  have hlt := hA.2.2.budget_add_slack_le
  generalize (Desc.ofNat concreteParams.m N (r.slack ℓ) e).budget r.task.frame.a r.budget
    (r.slack ℓ) = tb at hlt h
  revert h
  cases (Desc.ofNat concreteParams.m N (r.slack ℓ) e).kind with
  | product =>
    intro h
    obtain ⟨κ, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hlt
  | exact | copy _ _ =>
    intro h
    cases h
  | _ =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    exact hlt

/-- **The lines of the capped descent and their lower rows**: a line moves along the base ports
and has no lower row, or enters a child row and has no lower row, or moves along the capped
position of its lower row (`lowRow`) entered at its port. -/
theorem descentLine_lowRow [Fact P.Prime] {base : Move ℕ}
    {low : RowCallData concreteParams.m → Move ℕ} {r : DescentRow P} {ℓ e : ℕ}
    {l : DescentLine (DescentRow P) ℕ}
    (h : descentLine p N base low M₀ r ℓ e = some l) :
    ((∃ g, l.move = guardMove base g) ∧ lowRow p N M₀ r ℓ e = none) ∨
      (l.child.isSome ∧ lowRow p N M₀ r ℓ e = none) ∨
      ∃ r' g, lowRow p N M₀ r ℓ e = some r' ∧ l.move = guardMove (low (r'.call l.port)) g := by
  unfold descentLine at h
  unfold lowRow
  dsimp only at h ⊢
  split at h
  swap
  · cases h
  rename_i hA
  simp only [hA, and_self, ↓reduceIte]
  revert h
  cases (Desc.ofNat concreteParams.m N (r.slack ℓ) e).kind with
  | exact =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    dsimp only
    exact .inl ⟨⟨_, rfl⟩, rfl⟩
  | product =>
    intro h
    obtain ⟨κ, hκ, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [hκ, Option.map_some]
    exact .inr (.inr ⟨_, _, rfl, rfl⟩)
  | copy i j =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    exact .inr (.inl ⟨rfl, rfl⟩)
  | _ =>
    intro h
    dsimp only at h ⊢
    split_ifs at h
    all_goals
      cases h
      dsimp only [lowLine, enterLine]
      first
      | refine .inr (.inr ⟨_, _, ?_, rfl⟩)
        simp_all
      | exact .inr (.inl ⟨rfl, by simp_all⟩)

/-- **The lower row of the line at a node** is the lower row of a line of a row of the tour. -/
theorem capLowRoot_eq_some {D : PositionDescent (DescentRow P) ℕ} {root r' : DescentRow P}
    {k : Node} (h : capLowRoot p N M₀ D root k = some r') :
    ∃ rs r ℓ e, D.row root rs = some r ∧ lowRow p N M₀ r ℓ e = some r' := by
  unfold capLowRoot at h
  split at h
  iterate 3
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨_, r, _, _, hr, h⟩
  · cases h

/-- **The lower row of the line at a node pays the slack of its group** from the budget of the row
of the line. -/
theorem capLowRoot_budget {D : PositionDescent (DescentRow P) ℕ} {root r' : DescentRow P}
    {k : Node} (h : capLowRoot p N M₀ D root k = some r') :
    ∃ rs r ℓ, D.row root rs = some r ∧ r'.budget + r.slack ℓ ≤ r.budget :=
  let ⟨rs, r, ℓ, _, hr, h⟩ := capLowRoot_eq_some h
  ⟨rs, r, ℓ, hr, lowRow_budget h⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
