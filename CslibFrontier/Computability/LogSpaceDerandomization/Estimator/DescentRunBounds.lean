/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentRank
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Tactic.Linarith

/-!
# The length of a run of the descent tour and its stack potential

The visit keeps one digit per step of the run, so it needs the run to end within a number of
steps that is linear in the budget of the root row. The height of `PositionDescent.hyp` is too
large for that: it multiplies the number of records by the digits of a term. Here a potential
that pays for each step from the budgets of the rows and the digits of the records
(`PositionDescent.Budgeted`) gives the bound `(α + 5) * (budget root + 1) + 1`
(`PositionDescent.run_ends`), when every group code `ℓ` of a row has `ℓ + 1` at most its slack
and its slack at most the budget of the row plus one.

Visits nest: a step of a visit can run another visit, which pushes onto the same stack. A step
that does so is a walk (whose route compares candidates) or a move (of a chosen term or an
arrived leaf), and these come before the first close of the run. The stack potential
(`PositionDescent.stackPot`) counts four digits per unit of budget spent below a top budget `M₀`
and two per group code; it grows by at least one per step until the first close
(`PositionDescent.stackPot_run`) and is at most `4 * M₀ + 3` (`PositionDescent.stackPot_le`). So
a visit that starts with at most the potential of its node in digits leaves at most the
potential of the node where an inner visit starts.

## Main definitions

* `PositionDescent.stackPot`: the stack potential of a node.

## Main results

* `PositionDescent.run_ends`: the run from a legal state ends within a number of steps linear in
  the budget of the root row.
* `PositionDescent.stackPot_run`, `PositionDescent.stackPot_le`: the stack potential grows along
  the opening of a run and is bounded.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type*} {D : PositionDescent ρ σ} {root : ρ}

section Length

variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ} {Lb : σ → Prop}

/-- The steps that closing the records `rs` takes: per record, its close, its digits, its group
code and the end of its row. -/
private def out (rs : List Record) : ℕ := (rs.map fun r => Nat.size r.pack + r.code + 2).sum

variable (D root budget α) in
/-- A potential that every forward step lowers. -/
private def pot : Node → ℕ
  | .start _ => (α + 5) * (budget root + 1) + 1
  | .walk rs ℓ _ => out rs + ((α + 5) * (rowBudget D root budget rs + 1) - ℓ)
  | .chosen rs ℓ _ => out rs + ((α + 5) * (rowBudget D root budget rs + 1) - (ℓ + 1))
  | .arrived rs r => out (r :: rs)
  | .done rs => out rs
  | .pop rs ℓ n => out rs + Nat.size n + ℓ + 1

/-! ### The digits that a visit holds -/

variable (D root budget) in
/-- **The stack potential** of a node before the first close of a run, for the top budget `M₀`:
four digits per unit of budget spent since `M₀`, and two per group code. A visit that starts at a
node holds at most this many digits on its stack plus one; its run raises the potential by at
least one per step until its first close, so a visit opened inside it, at a later node, again
holds at most the potential of that node plus one. -/
def stackPot (M₀ : ℕ) : Node → ℕ
  | .walk rs ℓ _ => 4 * (M₀ - rowBudget D root budget rs) + 2 * ℓ + 1
  | .chosen rs ℓ _ => 4 * (M₀ - rowBudget D root budget rs) + 2 * ℓ + 2
  | .arrived rs r => 4 * (M₀ - rowBudget D root budget rs) + 2 * r.code + 3
  | _ => 0

/-- The nodes before the first close of a run: starts, walks and chosen terms. -/
private def Opening : Node → Prop
  | .start _ | .walk .. | .chosen .. => True
  | _ => False

/-- The nodes up to the first close of a run: walks, chosen terms and arrived leaves. -/
private def Opened : Node → Prop
  | .walk .. | .chosen .. | .arrived .. => True
  | _ => False

/-- Only an opening node steps to an opened one. -/
private theorem opening_of_step {z z' : σ × Node} (h : D.step root z = some z')
    (h' : Opened z'.2) : Opening z.2 := by
  refine step_cases (Q := fun z z' => Opened z'.2 → Opening z.2) h ?_ (fun _ _ _ _ _ _ _ _ _ =>
    trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) ?_ ?_ ?_ ?_ h' <;>
    intros <;> simp_all [Opened, Opening]

/-- No step leads to a start. -/
private theorem not_start_of_step {z z' : σ × Node} (h : D.step root z = some z') :
    ¬ (Opening z'.2 ∧ ¬ Opened z'.2) := by
  refine step_cases (Q := fun _ z' => ¬ (Opening z'.2 ∧ ¬ Opened z'.2)) h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ <;> intros <;> simp [Opening, Opened]

variable (hB : D.Budgeted budget slack α)
  (hsl : ∀ {c : ρ} {ℓ : ℕ}, ℓ < D.groups c → ℓ + 1 ≤ slack c ℓ ∧ slack c ℓ ≤ budget c + 1)
include hB hsl

/-- The steps that close a record of a row cost at most `α + 3` times the slack of its group. -/
private theorem close_le {c : ρ} {r : Record} (h : D.RecordOk c r) :
    Nat.size r.pack + r.code + 2 ≤ (α + 3) * slack c r.code := by
  have hp := hB.pop_le h.1 (pack_le h)
  have hs := (hsl h.1).1
  nlinarith

/-- A step that chooses a term and moves: the record of the move and the rest of the run cost
less than the walk node of its group. -/
private theorem enter_lt {c : ρ} {ℓ e t M : ℕ} (hℓ : ℓ < D.groups c) (he : e < D.terms c ℓ)
    (ht : t < D.tokens) (hM : M + slack c ℓ ≤ budget c + 1) :
    Nat.size (Record.pack ⟨ℓ, e, t⟩) + ℓ + 2 + (α + 5) * M <
      (α + 5) * (budget c + 1) - (ℓ + 1) := by
  have hc := close_le hB hsl (c := c) (r := ⟨ℓ, e, t⟩) ⟨hℓ, he, ht⟩
  have hs := (hsl hℓ).1
  have : (α + 5) * M + (α + 5) * slack c ℓ ≤ (α + 5) * (budget c + 1) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hM
  simp only at hc
  have h1 : (α + 3) * slack c ℓ + slack c ℓ + 1 ≤ (α + 5) * slack c ℓ := by nlinarith
  omega

/-- **Every forward step from a legal state lowers the potential.** -/
private theorem pot_step (hv : D.Valid root Lb) {z z' : σ × Node} (hz : D.NodeLegal root z.2)
    (h : D.step root z = some z') : pot D root budget α z'.2 < pot D root budget α z.2 := by
  refine step_cases (Q := fun z z' => D.NodeLegal root z.2 →
      pot D root budget α z'.2 < pot D root budget α z.2) h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz
  · intro _ _ _ _
    simp [pot, out, rowBudget, row]
  iterate 2
    · rintro _ rs ℓ _ _ c hc - ⟨-, c', hc', hℓ, -⟩
      cases hc.symm.trans hc'
      have := hsl hℓ
      have : ℓ + 1 ≤ (α + 5) * (budget c + 1) := by nlinarith
      simp only [pot, rowBudget, hc, Option.elim_some]
      omega
  · rintro x _ rs ℓ e t l hl hu - ⟨-, c, hc, hℓ, he⟩
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    cases hc.symm.trans hc'
    have hlt := enter_lt hB hsl (M := 0) hℓ he (hv.down_up hl' he hu).2 (by simpa using (hsl hℓ).2)
    simp only [pot, out, rowBudget, hc, Option.elim_some, List.map_cons, List.sum_cons] at hlt ⊢
    omega
  · rintro x _ rs ℓ e t l c₁ q hl hu hch ⟨-, c, hc, hℓ, he⟩
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    cases hc.symm.trans hc'
    have hrow : D.row root (⟨ℓ, e, t⟩ :: rs) = some c₁ := row_cons_eq_some.mpr ⟨l, hl, q, hch⟩
    have hlt := enter_lt hB hsl (M := budget c₁ + 1) hℓ he (hv.down_up hl' he hu).2
      (by have := hB.child_le hl' hch; omega)
    simp only [pot, out, rowBudget, hc, hrow, Option.elim_some, List.map_cons,
      List.sum_cons] at hlt ⊢
    omega
  · rintro _ _ rs r k _ (rfl | rfl) _ _ _ - <;> simp [pot, out] <;> omega
  · rintro _ rs ℓ n hn -
    have := Nat.size_div_two_add_one (n := n) (by omega)
    simp only [pot]
    omega
  · rintro _ rs n hn -
    simp only [pot]
    omega
  · rintro _ rs ℓ n hn ⟨-, -, -, -, hn0, -⟩
    obtain rfl : n = 1 := by omega
    simp [pot]

/-- Closing the records of a legal list costs at most `α + 5` times the budget spent. -/
private theorem out_le {rs : List Record} {c : ρ} (hs : D.Stack root rs)
    (hc : D.row root rs = some c) :
    out rs + (α + 5) * (budget c + 1) ≤ (α + 5) * (budget root + 1) := by
  induction rs generalizing c with
  | nil =>
    cases hc
    simp [out]
  | cons r rs ih =>
    obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    have h₁ := ih hs.1 hc'
    have h₂ := close_le hB hsl (hs.2 c' hc')
    have h₃ := Nat.mul_le_mul_left (α + 5) (hB.child_le hl' hq)
    have h₄ : (α + 3) * slack c' r.code ≤ (α + 5) * slack c' r.code :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add] at h₃
    have h₅ : (α + 5) * (budget c + 1) = (α + 5) * budget c + (α + 5) := Nat.mul_succ _ _
    have h₆ : (α + 5) * (budget c' + 1) = (α + 5) * budget c' + (α + 5) := Nat.mul_succ _ _
    simp only [out, List.map_cons, List.sum_cons] at h₁ ⊢
    omega

/-- The potential of a legal node is at most that of a start. -/
private theorem pot_le {k : Node} (hk : D.NodeLegal root k) :
    pot D root budget α k ≤ (α + 5) * (budget root + 1) + 1 := by
  cases k with
  | start => exact le_rfl
  | walk rs ℓ _ | chosen rs ℓ _ =>
    obtain ⟨hs, c, hc, -⟩ := hk
    have := out_le hB hsl hs hc
    simp only [pot, rowBudget, hc, Option.elim_some]
    omega
  | arrived rs r =>
    obtain ⟨hs, c, hc, hr⟩ := hk
    have := out_le hB hsl hs hc
    have h₁ := close_le hB hsl hr
    have h₂ : (α + 3) * slack c r.code ≤ (α + 5) * (budget c + 1) :=
      Nat.mul_le_mul (by omega) (hsl hr.1).2
    simp only [pot, out, List.map_cons, List.sum_cons] at this ⊢
    omega
  | done rs =>
    obtain ⟨hs, hc⟩ := hk
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
    have := out_le hB hsl hs hc
    simp only [pot]
    omega
  | pop rs ℓ n =>
    obtain ⟨hs, c, hc, hℓ, -, hn⟩ := hk
    have := out_le hB hsl hs hc
    have h₁ := hB.pop_le hℓ hn
    have h₂ := (hsl hℓ).1
    have h₃ : α * slack c ℓ + slack c ℓ ≤ (α + 5) * (budget c + 1) := by
      have := (hsl hℓ).2
      nlinarith
    simp only [pot]
    omega

/-- **The run of the descent ends within a number of steps linear in the budget**: from a legal
state, the run reaches a state without a successor within `(α + 5) * (budget root + 1) + 1`
steps. -/
theorem run_ends (hv : D.Valid root Lb) {z : σ × Node} (hz : D.Legal root Lb z) :
    ∃ N ye, N ≤ (α + 5) * (budget root + 1) + 1 ∧ (D.tour root).stepN N z = some ye ∧
      (D.tour root).step ye = none := by
  obtain ⟨N, ye, hN, h⟩ := (sound hv).ends_within (fun z => pot D root budget α z.2)
    (fun hx hs => pot_step hB hsl hv hx.2 hs) hz
  exact ⟨N, ye, hN.trans (pot_le hB hsl hz.2), h⟩

omit hsl in
/-- The budget of a replayed row is at most that of the root. -/
private theorem budget_le {rs : List Record} {c : ρ} (hs : D.Stack root rs)
    (hc : D.row root rs = some c) : budget c ≤ budget root := by
  rcases rs.eq_nil_or_concat with rfl | ⟨e, r, rfl⟩
  · cases hc
    exact le_rfl
  · rw [List.concat_eq_append] at hs hc
    have := rowBudget_append_lt hB (rs := []) hs (by simp [hc])
    simp only [rowBudget, hc, Option.elim_some] at this
    exact this.le

omit hsl in
/-- A step from a legal opening node raises the stack potential by at least one. -/
private theorem stackPot_step (hsl : ∀ {c : ρ} {ℓ : ℕ}, ℓ < D.groups c → ℓ + 1 ≤ slack c ℓ)
    {M₀ : ℕ} (hM : budget root ≤ M₀)
    {z z' : σ × Node} (hz : D.NodeLegal root z.2) (ho : Opening z.2)
    (h : D.step root z = some z') :
    stackPot D root budget M₀ z.2 + 1 ≤ stackPot D root budget M₀ z'.2 := by
  refine step_cases (Q := fun z z' => D.NodeLegal root z.2 → Opening z.2 →
      stackPot D root budget M₀ z.2 + 1 ≤ stackPot D root budget M₀ z'.2) h ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ hz ho
  · intro _ _ _ _ _
    simp only [stackPot, rowBudget, row, Option.elim_some]
    omega
  · intros
    simp only [stackPot]
    omega
  · intros
    simp only [stackPot]
    omega
  · intros
    simp only [stackPot]
    omega
  · rintro x _ rs ℓ e t l c₁ q hl hu hch ⟨hs, c, hc, hℓ, he⟩ -
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    cases hc.symm.trans hc'
    have hrow : D.row root (⟨ℓ, e, t⟩ :: rs) = some c₁ := row_cons_eq_some.mpr ⟨l, hl, q, hch⟩
    have h₁ := hB.child_le hl' hch
    have h₂ := hsl hℓ
    have h₃ := budget_le hB hs hc
    simp only [stackPot, rowBudget, hc, hrow, Option.elim_some]
    omega
  · rintro _ _ _ _ _ _ (rfl | rfl) _ _ _ _ h <;> exact h.elim
  all_goals intros; simp_all [Opening]

omit hsl in
/-- **The stack potential grows along the opening of a run**: if the state after `j` steps of the
run from a legal opening node is a walk, a chosen term or an arrived leaf, the potential there is
at least that of the start plus `j`. -/
theorem stackPot_run (hsl : ∀ {c : ρ} {ℓ : ℕ}, ℓ < D.groups c → ℓ + 1 ≤ slack c ℓ)
    (hv : D.Valid root Lb) {M₀ : ℕ} (hM : budget root ≤ M₀) {z₀ y : σ × Node}
    {j : ℕ} (hz : D.Legal root Lb z₀) (hrun : (D.tour root).stepN j z₀ = some y)
    (hy : y.2 matches .walk .. | .chosen .. | .arrived ..) :
    stackPot D root budget M₀ z₀.2 + j ≤ stackPot D root budget M₀ y.2 := by
  have hy' : Opened y.2 := by
    rcases y with ⟨_, _ | _ | _ | _ | _ | _⟩ <;> simp_all [Opened]
  clear hy
  induction j generalizing y with
  | zero =>
    cases hrun
    exact le_rfl
  | succ j ih =>
    obtain ⟨y₀, h₀, hs⟩ := Option.bind_eq_some_iff.mp hrun
    have ho := opening_of_step hs hy'
    have hl := (sound hv).legal_stepN hz h₀
    have : stackPot D root budget M₀ z₀.2 + j ≤ stackPot D root budget M₀ y₀.2 := by
      by_cases hop : Opened y₀.2
      · exact ih h₀ hop
      cases j with
      | zero =>
        cases h₀
        exact le_rfl
      | succ j =>
        obtain ⟨y₁, -, hs₁⟩ := Option.bind_eq_some_iff.mp h₀
        exact (not_start_of_step hs₁ ⟨ho, hop⟩).elim
    have := stackPot_step hB hsl hM hl.2 ho hs
    omega

/-- **The stack potential of a legal node** is at most `4 * M₀ + 3`. -/
theorem stackPot_le {M₀ : ℕ} (hM : budget root ≤ M₀) {k : Node} (hk : D.NodeLegal root k) :
    stackPot D root budget M₀ k ≤ 4 * M₀ + 3 := by
  cases k with
  | walk rs ℓ o =>
    obtain ⟨hs, c, hc, hℓ, -⟩ := hk
    have := hsl hℓ
    have := budget_le hB hs hc
    simp only [stackPot, rowBudget, hc, Option.elim_some]
    omega
  | chosen rs ℓ e =>
    obtain ⟨hs, c, hc, hℓ, -⟩ := hk
    have := hsl hℓ
    have := budget_le hB hs hc
    simp only [stackPot, rowBudget, hc, Option.elim_some]
    omega
  | arrived rs r =>
    obtain ⟨hs, c, hc, hr⟩ := hk
    have := hsl hr.1
    have := budget_le hB hs hc
    simp only [stackPot, rowBudget, hc, Option.elim_some]
    omega
  | _ => simp [stackPot]

end Length

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
