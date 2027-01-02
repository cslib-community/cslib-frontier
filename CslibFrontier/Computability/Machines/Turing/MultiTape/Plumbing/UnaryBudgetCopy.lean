/-
Copyright (c) 2027 Edward Lockhart, Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Copying input under a unary work-tape budget

`Turing.MultiTapeTM.copyWithUnaryBudget` copies one input symbol per nonblank budget cell,
without writing to the budget tape. `Turing.MultiTapeTM.runFrom_copyWithUnaryBudget` describes
the halted configuration from arbitrary indices of the two words.
-/

public section

namespace Turing.MultiTapeTM

/-- Copy to output while both heads see a symbol, advancing both heads once per symbol.
Halt at the first blank on either tape, without moving either head on that step. -/
def copyWithUnaryBudget (Symbol : Type*) : MultiTapeTM 1 Symbol Unit :=
  ofTr () fun _ inp work =>
    match inp.filter (fun _ => (work 0).isSome) with
    | some a => ⟨1, fun _ => (none, 1), some a, some ()⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

/-- From input index `i` and budget index `j` with `remaining` budget cells left, append the
requested prefix of the unread input. Both heads move only as far as the output advances, and
the budget word is unchanged. The final step detects the first exhausted word. -/
theorem runFrom_copyWithUnaryBudget {Symbol : Type*} (x budget : List Symbol)
    (remaining i j : ℕ) (hi : i ≤ x.length) (hj : j + remaining = budget.length)
    (out : List Symbol) :
    let n := min remaining (x.length - i)
    (copyWithUnaryBudget Symbol).runFrom
      (⟨some (copyWithUnaryBudget Symbol).q₀, ⟨i + 1, by omega⟩, fun _ => tapeOfList budget,
        fun _ => (j : ℤ), out⟩ : Cfg 1 Symbol Unit x) (n + 1) =
      ⟨none, ⟨i + n + 1, by omega⟩, fun _ => tapeOfList budget, fun _ => ((j + n : ℕ) : ℤ),
        out ++ (x.drop i).take remaining⟩ := by
  induction remaining generalizing i j out with
  | zero =>
    have hw : tapeOfList budget (j : ℤ) = none :=
      (tapeOfList_eq_none_iff _ _).mpr (.inr (by omega))
    simp only [Nat.zero_min]
    rw [runFrom_one, step_of_state rfl]
    tm_step [copyWithUnaryBudget, hw, Option.filter]
  | succ remaining ih =>
    by_cases h : i < x.length
    · have hbudget : j < budget.length := by omega
      have hw : tapeOfList budget (j : ℤ) = some budget[j] := List.getElem?_eq_getElem hbudget
      have hs : (copyWithUnaryBudget Symbol).step
          (⟨some (copyWithUnaryBudget Symbol).q₀, ⟨i + 1, by omega⟩, fun _ => tapeOfList budget,
            fun _ => (j : ℤ), out⟩ : Cfg 1 Symbol Unit x) =
          ⟨some (copyWithUnaryBudget Symbol).q₀, ⟨i + 1 + 1, by omega⟩, fun _ => tapeOfList budget,
            fun _ => ((j + 1 : ℕ) : ℤ), out ++ [x[i]]⟩ := by
        rw [step_of_state rfl, inputSymbolInner i (Nat.add_comm _ _) h]
        tm_step [copyWithUnaryBudget, hw, Option.filter]
      have hn : min (remaining + 1) (x.length - i) =
          min remaining (x.length - (i + 1)) + 1 := by omega
      dsimp only
      conv_lhs => rw [hn]
      rw [runFrom_succ_eq_step, hs, ih (i + 1) (j + 1) h (by omega) (out ++ [x[i]])]
      have hdrop : x[i] :: ((x.drop (i + 1)).take remaining) =
          (x.drop i).take (remaining + 1) := by
        rw [List.drop_eq_getElem_cons h, List.take_succ_cons]
      tm_step [List.append_assoc, List.singleton_append, hdrop]
    · obtain rfl : i = x.length := by omega
      simp only [Nat.sub_self, Nat.min_zero]
      rw [runFrom_one, step_of_state rfl, inputSymbol_eq_none_of_boundary (.inr rfl)]
      tm_step [copyWithUnaryBudget, Option.filter]

end Turing.MultiTapeTM
