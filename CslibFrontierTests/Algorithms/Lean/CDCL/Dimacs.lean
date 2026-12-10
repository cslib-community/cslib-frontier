/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.CDCL.Dimacs
import CslibFrontier.Algorithms.Lean.CDCL.Watched
import CslibFrontier.Logics.Propositional.Pigeonhole
public meta import CslibFrontier.Algorithms.Lean.CDCL.Dimacs
public meta import CslibFrontier.Algorithms.Lean.CDCL.Watched
public meta import CslibFrontier.Logics.Propositional.Pigeonhole

/-!
# Compiled CDCL checks: DIMACS executable output, dense variable renaming, and PHP(5, 4)

Compiled (`#guard`) tests for `answerDIMACS`, `solveCompact` (dense variable renaming on variable
`10⁹`, empty/singleton slot allocation), and learned-clause / conflict / minimization-mode checks
on `PHP(5, 4)`.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.CDCL.Dimacs

open Cslib.Logic.PL Cslib.Algorithms.Lean.CDCL

private def out (text : String) : Option (String × UInt32) :=
  (answerDIMACS {} text).toOption.map fun a => (a.output, a.code)

#guard out "p cnf 0 0\n" == some ("s SATISFIABLE\nv 0\n", 10)
#guard out "p cnf 1000000 1\n1000000 0\n" == some ("s SATISFIABLE\nv 1000000 0\n", 10)
#guard out "p cnf 1000000 1\n-1000000 0\n" == some ("s SATISFIABLE\nv -1000000 0\n", 10)
/-- The DIMACS variables of the `v` lines of an answer, in the order printed, with the final `0`. -/
private def modelVars (output : String) : List ℕ :=
  ((output.splitOn "\n").filter (·.startsWith "v ")).flatMap fun line =>
    ((line.splitOn " ").drop 1).filterMap fun t => t.toInt?.map Int.natAbs

#guard (out "p cnf 5 3\n5 -2 0\n2 5 0\n-5 3 -2 0\n").map (modelVars ·.1) == some [2, 3, 5, 0]

#guard occurringVars [[(4, true), (1, false)], [(1, true), (4, false)], []] == [1, 4]

-- A long model is split into `v` lines of at most 80 characters, the last one ending with `0`.
#guard (modelLines (fun _ => true) (List.range 100)).splitOn "\n" |>.all (·.length ≤ 80)

#guard match answerDIMACS {} "p cnf 1 2\n1 0\n-1 0\n" with
  | .ok a => a.output == "s UNSATISFIABLE\n" && a.code == 20 &&
      a.cert.any (a.formula.checkLRUP ·)
  | .error _ => false

#guard (answerDIMACS {} "p cnf 1 1\n2 0\n").toOption.isNone

-- A formula built in Lean and printed: the answer is about the formula itself.
#guard (answerDIMACS {} (CNF.toDIMACS [[(0, true)], [(0, false)]])).toOption.map (·.code) ==
  some 20

example {a : DimacsAnswer} {cert : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : answerDIMACS {} (CNF.toDIMACS [[(0, true)], [(0, false)]]) = .ok a)
    (hc : a.cert = some cert) : ¬ CNF.Satisfiable [[(0, true)], [(0, false)]] :=
  CNF.not_satisfiable_of_checkLRUP (checkLRUP_of_answerDIMACS_toDIMACS h hc)

section Compact

private abbrev big : CNF ℕ := [[], [(1000000000, true)]]

#guard (CNF.denseRenaming big).size == 1
#guard match solveCompact big with
  | .unsat cert => big.checkLRUP cert
  | .sat _ => false

private abbrev chain : CNF ℕ := [[(1000000000, true)], [(1000000000, false), (7, true)]]

#guard match solveCompact chain with
  | .sat σ => chain.eval σ
  | .unsat _ => false

#guard (WExec.init ([] : CNF ℕ) {}).act.score.size == 0
#guard (WExec.init ([[]] : CNF ℕ) {}).act.score.size == 0
#guard varSlots big == 1000000001
#guard (WExec.init ([[(2, true)], [(0, false)]] : CNF ℕ) {}).act.score.size == 3
#guard (WExec.init ([] : CNF ℕ) {}).phase.saved.size == 0
#guard (WExec.init ([[]] : CNF ℕ) {}).phase.saved.size == 0
#guard (WExec.init ([[(2, true)], [(0, false)]] : CNF ℕ) {}).phase.saved.size == 3

/-- The learned clauses of a certificate, its RUP steps, each with whether it repeats no literal. -/
private def learnedSteps (cert : Array Std.Tactic.BVDecide.LRAT.IntAction) : List Bool :=
  cert.toList.filterMap fun
    | .addRup _ c _ => some (decide c.toList.Nodup)
    | _ => none

/-- PHP(5, 4), with pigeon `i` in hole `j` as `4 * i + j`. -/
private def php54 : CNF ℕ := (CNF.pigeonhole 5 4).relabel fun x => 4 * x.1.val + x.2.val

-- On PHP(5, 4) no learned clause, minimized or not, repeats a literal: the asserting literal is
-- not kept in the tail as well as at the head.
#guard match (solveWith {} php54).1 with
  | .unsat cert => !(learnedSteps cert).isEmpty && (learnedSteps cert).all id
  | .sat _ => false

/-- Whether a certificate has one RUP step per conflict but the last, and closes with its only
empty-clause step, for the last conflict, which has no decision. -/
private def oneStepPerConflict (cert : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (conflicts : ℕ) : Bool :=
  let isRup : Std.Tactic.BVDecide.LRAT.IntAction → Bool
    | .addRup .. => true
    | _ => false
  let isEmpty : Std.Tactic.BVDecide.LRAT.IntAction → Bool
    | .addEmpty .. => true
    | _ => false
  cert.toList.countP isRup + 1 == conflicts && cert.toList.countP isEmpty == 1 &&
    (cert.back?.map isEmpty).getD false

-- On PHP(5, 4), with conflicts at decisions and a last one without, each conflict at a decision
-- adds one RUP step, its learned clause, and the last one the empty clause, in every mode.
#guard [CcminMode.none, .basic, .recursive].all fun m =>
  match solveWith { ccminMode := m } php54 with
  | (.unsat cert, s) => 1 < s.conflicts && oneStepPerConflict cert s.conflicts
  | (.sat _, _) => false

-- The mode is selected on PHP(5, 4): both modes remove literals, and the recursive one more in
-- total. `CslibFrontierTests.Algorithms.Lean.CDCL.VSIDS` compares the two modes on one fixed
-- clause. All three modes' certificates are accepted.
#guard (solveWith { ccminMode := .basic } php54).2.literals <
    (solveWith { ccminMode := .basic } php54).2.maxLiterals &&
  (solveWith { ccminMode := .recursive } php54).2.literals <
    (solveWith { ccminMode := .basic } php54).2.literals
#guard [CcminMode.none, .basic, .recursive].all fun m =>
  match (solveWith { ccminMode := m } php54).1 with
  | .unsat cert => php54.checkLRUP cert
  | .sat _ => false

end Compact

end CslibFrontierTests.Algorithms.Lean.CDCL.Dimacs
