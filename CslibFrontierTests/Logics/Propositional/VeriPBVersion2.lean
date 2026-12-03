/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate
-- `#guard` runs the front end, the elaborator and the kernel checker at compile time.
public meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate

/-! The front end of version 2.0 (`Cslib.Logic.PL.VeriPB.Elab.toVersion3`) on proofs written by
RoundingSat (commit `d4edbf7`, built without SoPlex), each accepted by VeriPB 3.0.2 (commit
`f50be284`), which reads version 2.0 too, and each rewritten proof accepted by VeriPB 3.0.2 as a
proof of version 3.0. RoundingSat ends its `p` lines with a space, dropped here; a test below
puts one back.

* the log of #9658, `BOUNDS 3 3`, with the same kernel proof as its rewriting to version 3.0 by
  hand;
* the core-guided log of the same instance: `red` with `begin`, `proofgoal #1`, `end -1` and
  `end`, `ia`, `del id`, `s` and literal axioms in `p`;
* `--log-debug=1`: `*` comments and `e`;
* `conclusion UNSAT : id`, for an OPB instance and a DIMACS formula, and `conclusion SAT : lits`;
* a `red` with an empty witness, as RoundingSat writes it for the cuts of its LP solver (written
  by hand), rewritten to `pbc`, and one without a subproof, numbered as VeriPB 3.0.2 numbers it.

And rejections: the bound `4` in place of `3`, the changed `red` subproofs and cut that VeriPB
rejects, the short rules `u`, `#` and `w` of version 2.0, which the front end does not read, the
operations `c`, `m`, `n` and `-` of `pol` with or without spaces around them, also before a
token that the reader of version 3.0 rejects and with any names of variables, a `proofgoal` line
with more than its goal, a `;` after `end`, a subproof left open at `conclusion` or at the end of
the text, and a proof goal in the subproof of a `red` with an empty witness. -/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.VeriPBVersion2

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Elab

/-- The instance of #9658. -/
def tiny : String := "* #variable= 4 #constraint= 3 #equal= 0 intsize= 2
min: +3 x1 +2 x2 +2 x3 +1 x4 ;
+1 x1 +1 x2 >= 1 ;
+1 x2 +1 x3 +1 x4 >= 2 ;
+1 ~x1 +1 ~x2 >= 1 ;
"

/-- RoundingSat's log for `tiny` (`roundingsat --proof-log=tiny.pbp tiny.opb`). -/
def tinyLog : String := "pseudo-Boolean proof version 2.0
f 3
rup >= 0 ;
soli ~x1 x2 ~x3 x4
rup +1 ~x1 >= 1 ; 5
rup +1 x2 >= 1 ; 6 1
rup +1 ~x3 >= 1 ; 7 5
rup +1 ~x4 >= 1 ; 7 5
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 ; 8 9
p 2 10 +
output NONE
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4
end pseudo-Boolean proof
"

/-- `tinyLog` rewritten to version 3.0 by hand, following VeriPB's migration guide. -/
def tinyLog3 : String := "pseudo-Boolean proof version 3.0
f 3;
rup >= 0 ;
soli ~x1 x2 ~x3 x4;
rup +1 ~x1 >= 1 : 5;
rup +1 x2 >= 1 : 6 1;
rup +1 ~x3 >= 1 : 7 5;
rup +1 ~x4 >= 1 : 7 5;
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 : 8 9;
pol 2 10 +;
output NONE;
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4;
end pseudo-Boolean proof;
"

/-- Whether the conclusion is `BOUNDS lb … ub …`. -/
def isBounds (lb ub : ℤ) : Option Conclusion → Bool
  | some (.bounds (some l) _ (some u) _) => l == lb && u == ub
  | _ => false

#guard isBounds 3 3 (checkAugmented tiny tinyLog)
#guard isBounds 3 3 (checkAugmented tiny (tinyLog.replace "p 2 10 +\n" "p 2 10 + \n"))
-- With the bound `4`, which the proof does not derive, the log is rejected.
#guard checkAugmented tiny (tinyLog.replace "BOUNDS 3 3" "BOUNDS 4 4") == none
-- The log and its rewriting by hand have the same kernel proof.
#guard match Text.parseOPB tiny with
  | some I =>
    let k (pbp : String) := (elaborateAnyVersion I.constraints I.objective I.preserved pbp
      (Text.opbNames tiny)).toOption.map fun r => reprStr r.proof
    (k tinyLog).isSome && k tinyLog == k tinyLog3
  | none => false
-- A proof of version 3.0 is left unchanged.
#guard (toVersion3 tinyLog3).toOption == some tinyLog3

/-- RoundingSat's core-guided log for `tiny` (`--opt-mode=coreguided`): two `red` steps with
subproofs, which define the variables `x5` and `x6` of the cores. -/
def coreLog : String := "pseudo-Boolean proof version 2.0
f 3
rup >= 0 ;
red +1 ~x1 +1 ~x2 +1 x5 >= 1 ; x5 -> 1 ;
red +1 x1 +1 x2 +1 ~x5 >= 2 ; x5 -> 0 ; begin
proofgoal #1
pol -1 1 +
end -1
end
p 4 9 2 * +
p 4 9 2 * +
ia +1 x1 +2 x3 +1 x4 +2 x5 >= 0 ; 4
p 12 11 +
del id 12
p 13 s
p 2 ~x2 +
red +1 ~x3 +1 ~x4 +1 x6 >= 1 ; x6 -> 1 ;
red +1 x3 +1 x4 +1 ~x6 >= 2 ; x6 -> 0 ; begin
proofgoal #1
pol -1 15 +
end -1
end
p 10 20 +
p 11 20 +
ia +1 x1 +1 x3 +2 x5 +1 x6 >= 0 ; 4
p 23 22 +
del id 10 11 23
soli ~x1 x2 ~x3 x4 ~x5 ~x6
rup +1 ~x1 >= 1 ; 25
rup +1 x2 >= 1 ; 26 1
rup +1 ~x5 >= 1 ; 26 9
rup +1 ~x3 >= 1 ; 27 25
rup +1 ~x4 >= 1 ; 27 25
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 ; 29 30
p 2 31 +
output NONE
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4 ~x5 ~x6
end pseudo-Boolean proof
"

#guard isBounds 3 3 (checkAugmented tiny coreLog)
-- Without the step that closes the first proof goal, or with `x5 ↦ 1` in the second `red`, the
-- goal is not closed by its hint.
#guard checkAugmented tiny (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1\n") ==
  none
#guard checkAugmented tiny (coreLog.replace "x5 -> 0 ; begin" "x5 -> 1 ; begin") == none

/-- RoundingSat's log for `tiny` with `--log-debug=1`: comments and `e` checks. -/
def debugLog : String := "pseudo-Boolean proof version 2.0
f 3
rup >= 0 ;
* 1 Attach
e +1 x1 +1 x2 >= 1 ; 1
* 1 Attach
e +1 x2 +1 x3 +1 x4 >= 2 ; 2
* 1 Attach
e +1 ~x1 +1 ~x2 >= 1 ; 3
soli ~x1 x2 ~x3 x4
e +3 ~x1 +2 ~x2 +2 ~x3 +1 ~x4 >= 6 ; 5
* 15 Attach
e +3 ~x1 +2 ~x2 +2 ~x3 +1 ~x4 >= 6 ; 5
rup +1 ~x1 >= 1 ; 5
rup +1 x2 >= 1 ; 6 1
rup +1 ~x3 >= 1 ; 7 5
rup +1 ~x4 >= 1 ; 7 5
rup +1 ~x2 +1 ~x3 +1 ~x4 >= 2 ; 8 9
* 28 Inconsistency
p 2 10 +
e >= 1 ; 11
output NONE
conclusion BOUNDS 3 3 : ~x1 x2 ~x3 x4
end pseudo-Boolean proof
"

#guard isBounds 3 3 (checkAugmented tiny debugLog)
-- A wrong `e` check is rejected.
#guard checkAugmented tiny (debugLog.replace "e >= 1 ; 11" "e >= 1 ; 10") == none

/-- PHP(3, 2), with RoundingSat's header. -/
def php32 : String := "* #variable= 6 #constraint= 5 #equal= 0 intsize= 1
1 x1 1 x2 >= 1 ;
1 x3 1 x4 >= 1 ;
1 x5 1 x6 >= 1 ;
1 ~x1 1 ~x3 1 ~x5 >= 2 ;
1 ~x2 1 ~x4 1 ~x6 >= 2 ;
"

/-- RoundingSat's log for `php32`. -/
def php32Log : String := "pseudo-Boolean proof version 2.0
f 5
rup >= 0 ;
p 4 3 + 2 + 5 +
rup +1 ~x1 >= 1 ; 7
rup +1 ~x2 >= 1 ; 7
rup +1 ~x1 +1 ~x2 >= 2 ; 8 9
p 1 10 +
output NONE
conclusion UNSAT : 11
end pseudo-Boolean proof
"

#guard match checkAugmented php32 php32Log with | some (.unsat _) => true | _ => false

/-- PHP(3, 2) as clauses. -/
def php32cnf : String := "p cnf 6 9
1 2 0
3 4 0
5 6 0
-1 -3 0
-1 -5 0
-3 -5 0
-2 -4 0
-2 -6 0
-4 -6 0
"

/-- RoundingSat's log for `php32cnf`. -/
def php32cnfLog : String := "pseudo-Boolean proof version 2.0
f 9
rup >= 0 ;
p 6 3 + 2 + 8 + 7 + s
rup +1 x1 >= 1 ; 11 1
rup +1 ~x3 >= 1 ; 12 4
rup +1 ~x5 >= 1 ; 12 5
rup +1 x4 >= 1 ; 13 2
rup +1 x6 >= 1 ; 14 3
rup +1 x4 +1 x6 >= 2 ; 15 16
p 9 17 +
output NONE
conclusion UNSAT : 18
end pseudo-Boolean proof
"

#guard match checkAugmentedDIMACS php32cnf php32cnfLog with | some (.unsat _) => true | _ => false

/-- RoundingSat's log for a satisfiable instance. -/
def satLog : String := "pseudo-Boolean proof version 2.0
f 1
rup >= 0 ;
output NONE
conclusion SAT : ~x1 x2
end pseudo-Boolean proof
"

#guard checkAugmented "* #variable= 2 #constraint= 1 #equal= 0 intsize= 1
1 x1 1 x2 >= 1 ;
" satLog == some (.sat (some [(0, false), (1, true)]))

/-! The short rules of version 2.0 are not read, with an error naming the rule and its line. -/

/-- The error of the front end on `pbp`, if any. -/
def frontEndError (pbp : String) : Option String :=
  match toVersion3 pbp with
  | .ok _ => none
  | .error e => some e

#guard frontEndError (tinyLog.replace "rup +1 ~x1 >= 1 ; 5" "u +1 ~x1 >= 1 ; 5") == some
  "line 5: the rule `u` of version 2.0 is not supported (supported: f, p, pol, rup, ia, e, soli, \
  del id, red, proofgoal, end, output, conclusion)"
#guard checkAugmented tiny (tinyLog.replace "rup +1 ~x1 >= 1 ; 5" "u +1 ~x1 >= 1 ; 5") == none
#guard (frontEndError (php32Log.replace "f 5\n" "f 5\n# 1\n")).any
  (·.startsWith "line 3: the rule `#` of version 2.0 is not supported")
#guard (frontEndError (php32Log.replace "output NONE" "w 1\noutput NONE")).any
  (·.startsWith "line 9: the rule `w` of version 2.0 is not supported")
-- So is an operation of `pol` that version 2.0 does not have, also when written without a space
-- before or after it, as the reader of version 3.0 reads it.
#guard frontEndError (php32Log.replace "p 1 10 +" "p 1 2 c") ==
  some "line 8: the operation `c` of `pol` is not in version 2.0"
#guard [("p 1 2c", "c"), ("p 1 2m", "m"), ("p 1 2n", "n"), ("p 1 2-", "-"), ("p 1 2 c+", "c"),
    ("p 1 2 -+", "-"), ("pol 1 2m +", "m")].all fun (l, o) =>
  frontEndError (php32Log.replace "p 1 10 +" l) ==
    some s!"line 8: the operation `{o}` of `pol` is not in version 2.0"
#guard ["p 1 2c", "p 1 2m", "p 1 2n", "p 1 2-", "p 1 2 c+", "p 1 2 -+"].all fun l =>
  checkAugmented php32 (php32Log.replace "p 1 10 +" l) == none
-- A relative reference `-1` and a name with `-` in it are not the operation `-`.
#guard (toVersion3 (php32Log.replace "p 1 10 +" "p 1 -1 + x-1 +")).toOption.isSome
-- A variable name has at least two characters, so in `2 c1` the token after the number `2` is
-- the variable `c1`, not the operation `c`; likewise `m1` and `n1`. The step is rewritten
-- unchanged, and the reader of version 3.0 and the kernel checker accept the proof.
/-- `php32Log` with a step that adds the variables `c1`, `m1` and `n1`. -/
def php32NamesLog : String :=
  php32Log.replace "p 1 10 +\n" "p 1 10 +\np 2 c1 + 3 + m1 + n1 2 * +\n"

#guard (toVersion3 php32NamesLog).toOption.any
  fun t => (t.splitOn "\n").contains "pol 2 c1 + 3 + m1 + n1 2 * +;"
#guard match checkAugmented php32 php32NamesLog with
  | some (.unsat _) => true
  | _ => false
-- An operation of version 3.0 is rejected also when a later token is not read by the reader of
-- version 3.0 (`c` is not a variable name), and whatever names the elaborator is given.
#guard [("p 1 2 c c +", "c"), ("p 1 2 c 0", "c"), ("p 1 2 m + x +", "m"),
    ("p 1 2n + c +", "n"), ("p 1 2 - 3 +", "-")].all fun (l, o) =>
  frontEndError (php32Log.replace "p 1 10 +" l) ==
    some s!"line 8: the operation `{o}` of `pol` is not in version 2.0"
#guard match elaborateAnyVersion [] none none
    "pseudo-Boolean proof version 2.0\np 1 2 c c +\n" ⟨["c"], 0⟩ with
  | .error e => e == "line 2: the operation `c` of `pol` is not in version 2.0"
  | .ok _ => false

/-! A proof goal is a line of its own, `proofgoal g`; the rule that proves it is on the next
lines, as in VeriPB's parser of version 2.0, which reads one rule per line. A `;` that would end
a rule of version 3.0 early is rejected after `proofgoal` and `end`, and so is a subproof left
open at a `conclusion` or at the end of the text. -/

#guard frontEndError (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1 pol -1 1 +;\n") ==
  some "line 6: unexpected `;` after `proofgoal`"
#guard frontEndError (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1 pol -1 1 +\n") ==
  some "line 6: expected a goal and the end of the line after `proofgoal`"
#guard frontEndError (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal\n#1 pol -1 1 +\n") ==
  some "line 6: expected a goal and the end of the line after `proofgoal`"
#guard checkAugmented tiny
  (coreLog.replace "proofgoal #1\npol -1 1 +\n" "proofgoal #1 pol -1 1 +;\n") == none
-- The goal is one token as the reader of version 3.0 splits them: `#1extra` is `#1` and `extra`.
#guard frontEndError (coreLog.replace "proofgoal #1\n" "proofgoal #1extra\n") ==
  some "line 6: expected a goal and the end of the line after `proofgoal`"
#guard checkAugmented tiny (coreLog.replace "proofgoal #1\n" "proofgoal #1extra\n") == none
#guard frontEndError (coreLog.replace "end -1\nend\np 4 9" "end -1;load_order\nend\np 4 9") ==
  some "line 8: unexpected `;` after `end`"
#guard frontEndError (coreLog.replace "end -1\nend\np 4 9" "end -1;qed\np 4 9") ==
  some "line 8: unexpected `;` after `end`"
#guard frontEndError (tinyLog.replace "output NONE" "red +1 ~x1 >= 1 ; x1 -> 0 ; begin") ==
  some "line 12: `conclusion` inside a subproof"
#guard frontEndError "pseudo-Boolean proof version 2.0
f 3
red +1 ~x1 >= 1 ; x1 -> 0 ; begin
proofgoal #1
pol -1 1 +
end -1" == some "line 6: the proof ends inside a subproof"
#guard checkAugmented tiny "pseudo-Boolean proof version 2.0
f 3
red +1 ~x1 >= 1 ; x1 -> 0 ; begin
proofgoal #1
pol -1 1 +
end -1" == none

/-! A variable named `begin` in the witness of a `red` that ends with `;`, and a `begin` without
the `;` before it. -/

#guard (toVersion3 "pseudo-Boolean proof version 2.0\nred +1 begin >= 1 ; begin -> 1 ;").toOption ==
  some "pseudo-Boolean proof version 3.0\nred +1 begin >= 1 : begin -> 1 ;"
#guard frontEndError "pseudo-Boolean proof version 2.0\nred +1 x5 >= 1 ; x5 -> 1 begin" ==
  some "line 2: expected `;` before `begin`"

/-! A `red` with an empty witness is a proof by contradiction, `pbc` in version 3.0. RoundingSat
writes one for each cut of its LP solver (`src/LpSolver.cpp`; only in a build with SoPlex): the
derivation of a contradiction from the negation of the cut directly in the subproof, closed by
`end -1`. The log below is written by hand in that spelling, as RoundingSat was not built with
SoPlex; VeriPB 3.0.2 accepts it and its rewriting, and rejects it with the multiplier `2` left
out. -/

/-- An instance in which `2 x1 + 2 x2 ≥ 1` is cut to `x1 + x2 ≥ 1`. -/
def cut : String := "* #variable= 2 #constraint= 2 #equal= 0 intsize= 1
+2 x1 +2 x2 >= 1 ;
+1 ~x1 >= 1 ;
"

/-- The cut, as RoundingSat logs it: the negation is constraint `3`, the cut `5`. -/
def cutLog : String := "pseudo-Boolean proof version 2.0
f 2
* Cut Generation
red +1 x1 +1 x2 >= 1 ; ; begin
pol 1 3 2 * +
end -1
p 5 2 +
output NONE
conclusion NONE
end pseudo-Boolean proof
"

#guard (toVersion3 cutLog).toOption == some "pseudo-Boolean proof version 3.0
f 2;

pbc +1 x1 +1 x2 >= 1 : subproof
pol 1 3 2 * +;
qed : -1;
pol 5 2 +;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;"
#guard checkAugmented cut cutLog == some .noClaim
#guard checkAugmented cut (cutLog.replace "pol 1 3 2 * +" "pol 1 3 +") == none
-- Without a subproof, the rule is `pbc C;`.
#guard (toVersion3 "pseudo-Boolean proof version 2.0\nred +1 x1 +1 x2 >= 1 ; ;").toOption ==
  some "pseudo-Boolean proof version 3.0\npbc +1 x1 +1 x2 >= 1 ;"

/-- `red C ; ;` without a subproof, its goal found by RUP, then `C` checked by its number `id`. -/
def pbcLog (id : ℕ) : String := s!"pseudo-Boolean proof version 2.0
f 2
red +1 x1 +1 x2 >= 1 ; ;
e +1 x1 +1 x2 >= 1 ; {id}
output NONE
conclusion NONE
end pseudo-Boolean proof
"

-- `C` is constraint `3`, the negation taking no number, as VeriPB 3.0.2 numbers it: it accepts
-- `pbcLog 3` and rejects `pbcLog 4`, which is out of its range.
#guard checkAugmented cut (pbcLog 3) == some .noClaim
#guard checkAugmented cut (pbcLog 4) == none
-- A proof goal in its subproof, which `pbc` does not have, is rejected at its line.
#guard frontEndError
    (cutLog.replace "pol 1 3 2 * +\nend -1" "proofgoal #1\npol 1 -1 2 * +\nend -1\nend") ==
  some "line 5: `proofgoal` in the subproof of a `red` with an empty witness is not supported"

end CslibFrontierTests.Logics.Propositional.VeriPBVersion2
