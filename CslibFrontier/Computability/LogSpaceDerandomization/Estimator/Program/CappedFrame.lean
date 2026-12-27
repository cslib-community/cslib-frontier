/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedLowRoot
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.LowerMove

/-!
# The frames of the rows of the capped descent

The row procedures of the capped descent read the row they work on from registers: the arguments
of its task, its budget, its environment and the stacks of its suffixes (`RowArgIdx`,
`RowCallIdx`). The context of the tour of a lower row carries the frame of its root row behind the
node at which the line was entered (`CtxRoot`), so that the row procedures of that tour read the
frame instead of recomputing it. This file gives the property of the rows that the decoding of
that frame needs.

The registers of the suffix stacks hold codes of lists of symbols at most `m`
(`RowCallIdx.Stores`), while a row keeps its suffixes as residues. The rows of the descent keep
their suffix symbols at most `m` (`SymOk`): a copy row pushes a symbol `j : Fin (m + 1)`, and the
other child rows and the lower rows keep or clear the suffixes. So every row that a context names
has this property if the outermost root has it (`ctxRoot_symOk`).

## Main definitions

* `SymOk`: the suffix symbols of a task are at most `m`.

## Main results

* `descentLine_child_symOk`, `lowRow_symOk`: the child rows and the lower rows keep `SymOk`.
* `capDescent_row_symOk`, `ctxRoot_symOk`: so do the rows of a tour and the root rows that the
  contexts name.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Matrix Cslib.RowCompression NormalizedMoments
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams PositionDescent
open Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

variable {P : ℕ}

/-- **The suffix symbols of a task are at most `m`**, so that their codes decode
(`RowCall.suffixOfCode_suffixCode`). -/
def SymOk (τ : RowTask P concreteParams) : Prop :=
  ∀ s ∈ τ.frame.ss ++ τ.frame.st, s.val ≤ concreteParams.m

/-- The factors and copies of a task keep `SymOk`: a copy pushes symbols at most `m`, and the
factors clear a suffix. The preparation, direct and negative tasks have the same suffixes. -/
private theorem symOk_children {τ : RowTask P concreteParams} (h : SymOk τ) :
    (∀ κ, SymOk (τ.left κ)) ∧ (∀ k, SymOk (τ.right k)) ∧ ∀ k i j, SymOk (τ.copy k i j) := by
  refine ⟨fun _ s hs => h s ?_, fun _ s hs => h s ?_, fun _ i j s hs => ?_⟩
  · simp only [RowTask.left, RowTask.leftFrame, List.append_nil] at hs
    exact List.mem_append_left _ hs
  · simp only [RowTask.right, RowTask.rightFrame, List.nil_append] at hs
    exact List.mem_append_right _ hs
  simp only [RowTask.copy, RowTask.copyFrame, List.cons_append, List.mem_cons,
    List.mem_append] at hs
  have hv (a : Fin (concreteParams.m + 1)) : ((a.val : ZMod P)).val ≤ concreteParams.m := by
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (Nat.lt_succ_iff.mp a.isLt)
  rcases hs with rfl | hs | rfl | hs
  · exact hv i
  · exact h s (List.mem_append_left _ hs)
  · exact hv j
  · exact h s (List.mem_append_right _ hs)

variable {p : EstimatorParams} {N M₀ : ℕ}

/-- **The lower rows keep `SymOk`.** -/
theorem lowRow_symOk {r r' : DescentRow P} {ℓ e : ℕ} (h : lowRow p N M₀ r ℓ e = some r')
    (hr : SymOk r.task) : SymOk r'.task := by
  obtain ⟨hl, -, -⟩ := symOk_children hr
  unfold lowRow at h
  dsimp only at h
  split at h
  swap
  · cases h
  revert h
  cases (Desc.ofNat concreteParams.m N (r.slack ℓ) e).kind with
  | product =>
    intro h
    obtain ⟨κ, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hl κ
  | exact | copy _ _ =>
    intro h
    cases h
  | _ =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    exact hr

/-- **The child rows keep `SymOk`**: the child of a line of the capped descent is a right factor,
a copy, or a preparation, direct or negative task of the row. -/
theorem descentLine_child_symOk [Fact P.Prime] {base : Move ℕ}
    {low : RowCallData concreteParams.m → Move ℕ} {r c : DescentRow P} {ℓ e q : ℕ}
    {l : DescentLine (DescentRow P) ℕ} (h : descentLine p N base low M₀ r ℓ e = some l)
    (hc : l.child = some (c, q)) (hr : SymOk r.task) : SymOk c.task := by
  obtain ⟨-, hR, hC⟩ := symOk_children hr
  unfold descentLine at h
  dsimp only at h
  split at h
  swap
  · cases h
  revert h
  cases (Desc.ofNat concreteParams.m N (r.slack ℓ) e).kind with
  | exact =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    cases hc
  | product =>
    intro h
    obtain ⟨κ, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hc
    exact hR _
  | copy i j =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    cases hc
    exact hC _ _ _
  | _ =>
    intro h
    dsimp only at h
    split_ifs at h <;> cases h
    all_goals first
      | simp [lowLine] at hc
      | simp only [enterLine, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        exact hr

variable {read : DescriptorRead concreteParams.m} {ζBits ηBits c₀ margin : ℕ} {base : Move ℕ}
  {low : RowCallData concreteParams.m → Move ℕ} {tokens : ℕ} {admits : ℕ → ℕ → Bool} {K : ℕ}

/-- **The rows of a tour of the capped descent keep `SymOk`** of its root row. -/
theorem capDescent_row_symOk [Fact P.Prime] {root c : DescentRow P} {rs : List Record}
    (hroot : SymOk root.task)
    (h : (capDescent read p N ζBits ηBits c₀ margin base low M₀ tokens admits K).row root rs =
      some c) : SymOk c.task := by
  induction rs generalizing c with
  | nil =>
    cases h
    exact hroot
  | cons r rs ih =>
    obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp h
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    exact descentLine_child_symOk hl' hq (ih hc')

/-- **The root rows that the contexts name keep `SymOk`** of the outermost root. -/
theorem ctxRoot_symOk [Fact P.Prime] {B : ℕ} {frame : DescentRow P → ℕ} {root₀ r : DescentRow P}
    {v : ℕ}
    (h : CtxRoot (capDescent read p N ζBits ηBits c₀ margin base low M₀ tokens admits K) B
      (capLowRoot p N M₀ (capDescent read p N ζBits ηBits c₀ margin base low M₀ tokens admits K))
      frame root₀ v r)
    (h₀ : SymOk root₀.task) : SymOk r.task := by
  induction h with
  | outer => exact h₀
  | push _ hk ih =>
    obtain ⟨rs, c, _, _, hc, hl⟩ := capLowRoot_eq_some hk
    exact lowRow_symOk hl (capDescent_row_symOk ih hc)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
