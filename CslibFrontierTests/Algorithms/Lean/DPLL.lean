/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.DPLL.RefutationSize
public import CslibFrontier.Algorithms.Lean.DPLL.Trail
public meta import CslibFrontier.Algorithms.Lean.DPLL
public meta import CslibFrontier.Logics.Propositional.CNF.StdSat
public meta import Std.Tactic.BVDecide.LRAT.Checker

/-!
# The DPLL solver, refutation sizes, and explicit trail execution

Kernel-checked (`decide`) tests for DPLL on `PHP(3, 2)` (including LRAT verification and
refutation/certificate size bounds), implication chains, repeated-variable formulas, and explicit
trail stepping.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.DPLL

open Cslib.Logic.PL Cslib.Algorithms.Lean.DPLL Std.Tactic.BVDecide

/-- Pigeon `i` sits in hole `j`. -/
private abbrev p (i j : ℕ) : ℕ := 2 * i + j

/-- PHP(3, 2): every pigeon has a hole, and no hole has two pigeons. -/
private abbrev php : CNF ℕ :=
  [[(p 0 0, true), (p 0 1, true)], [(p 1 0, true), (p 1 1, true)], [(p 2 0, true), (p 2 1, true)],
    [(p 0 0, false), (p 1 0, false)], [(p 0 0, false), (p 2 0, false)],
    [(p 1 0, false), (p 2 0, false)], [(p 0 1, false), (p 1 1, false)],
    [(p 0 1, false), (p 2 1, false)], [(p 1 1, false), (p 2 1, false)]]

example : (solve php).isSat = false := by decide

example : ¬ php.Satisfiable := by
  rw [← isSat_solve_iff]
  decide

-- Lean core's checker accepts the certificate.
/-- info: true -/
#guard_msgs in
#eval match solve php with
  | .unsat cert => LRAT.check cert php.toStdSat
  | .sat _ => false

/-- `a`, `a → b`, `b → c`. -/
private abbrev chain : CNF ℕ := [[(0, true)], [(0, false), (1, true)], [(1, false), (2, true)]]

example : (solve chain).isSat = true := by decide

example : (match solve chain with
    | .sat σ => chain.eval σ
    | .unsat _ => false) = true := by
  decide

/-- Variables `0` and `5` occur in several clauses, so `CNF.vars` lists them more than once. -/
private abbrev repeated : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(0, true), (3, true), (4, true)],
    [(5, true), (6, true), (7, true)], [(5, false), (6, false), (7, false)]]

-- The search starts from the variables without repetitions, which are open; the list with
-- repetitions is not, so a variable cannot be chosen again after it is assigned.
example : OpenVars repeated [] repeated.vars.eraseDups :=
  ⟨fun _ hx => .inl (List.mem_eraseDups.2 hx), by simp, List.nodup_eraseDups⟩

example : ¬ OpenVars repeated [] repeated.vars := fun h => by
  have := h.nodup
  revert this
  decide

-- After `0` is assigned, the open variables are the others, and the search branches on `1`,
-- which is unassigned.
example : ((1, true) : Literal ℕ) ∉ [((0, true) : Literal ℕ)] ∧
    ((1, false) : Literal ℕ) ∉ [((0, true) : Literal ℕ)] :=
  OpenVars.fresh (φ := repeated) (x := 1) (xs := [2, 3, 4, 5, 6, 7])
    ⟨by decide, by decide, by decide⟩ rfl

example : (match solve repeated with
    | .sat σ => repeated.eval σ
    | .unsat _ => false) = true := by
  decide

namespace RefutationSize

open Cslib.Logic.PL.CNF

/-- PHP(3, 2) over `ℕ`: pigeon `i` in hole `j` is the variable `2 * i + j`. -/
private abbrev phpRelabel : CNF ℕ := (pigeonhole 3 2).relabel fun x => 2 * x.1 + x.2

private theorem injective_index : Function.Injective fun x : Fin 3 × Fin 2 => 2 * x.1.val + x.2 :=
  by decide

example : (refutation? phpRelabel).map (·.size) = some 21 := by decide

example : (match solve phpRelabel with
    | .unsat cert => some cert.size
    | .sat _ => none) = some 11 := by
  decide

example : phpRelabel.vars.toFinset.card = 6 := by decide

example : ∃ d, refutation? phpRelabel = some d ∧ (2 / 2 + 1) ^ (2 / 2) ≤ d.size :=
  pow_half_le_size_refutation?_pigeonhole injective_index (by decide)

example : ∃ cert, solve phpRelabel = .unsat cert ∧ (2 / 2 + 1) ^ (2 / 2) ≤ cert.size :=
  pow_half_le_size_solve_pigeonhole injective_index (by decide)

end RefutationSize

namespace TrailTests

/-- Every clause over two variables: unsatisfiable. -/
private def full : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- `x2 ∨ x0`, `¬x0`: the unit clause `¬x0` forces `x2`. -/
private def unitFirst : CNF ℕ := [[(2, true), (0, true)], [(0, false)]]

example : Trail.answer full = .unsat := by decide
example : Trail.run full 8 [] = some (Trail.answer full) := by decide
example : Trail.answer unitFirst = .sat [(2, true), (0, false)] := by decide
example : Trail.run unitFirst 8 [] = some (Trail.answer unitFirst) := by decide

/-- `x0 ∨ x1 ∨ ¬x0`: its variables occur in the order `0, 1, 0`. -/
private def firstOccurrence : CNF ℕ := [[(0, true), (1, true), (0, false)]]

example : nextLiteral firstOccurrence [] = (0, true) := by decide
example : Trail.answer firstOccurrence = .sat [(0, true)] := by decide
example : depth full = 2 ∧ (Trail.run full 7 []).isSome = true := by decide
example : (solve unitFirst).isSat = true ∧ (dfs unitFirst (depth unitFirst) []).isSome = true := by
  decide

end TrailTests

end CslibFrontierTests.Algorithms.Lean.DPLL
