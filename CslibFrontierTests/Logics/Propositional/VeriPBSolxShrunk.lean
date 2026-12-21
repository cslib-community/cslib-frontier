/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
import CslibFrontierTests.Logics.Propositional.VeriPBProofText
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
meta import CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! # Tests and fixtures for VeriPB `solx` with shrunk variables -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBSolxShrunkFixtures.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk

/-- The instance `correct/version3/solution_excluding_shrunk.opb`. -/
def shrunkOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk.pbp`. -/
def shrunkPbp : String := "pseudo-Boolean proof version 3.0
f 2;
% Excludes the 4 solutions with x2 = 1.
solx *x1 x2 *x3;
% The remaining solution ~x1 ~x2 x3 is obtained by propagation.
solx;
rup >= 1 ;
output NONE;
conclusion ENUMERATION_COMPLETE 5;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk.pbp`. -/
def shrunkElab : String := "pseudo-Boolean proof version 3.0
f 2;
solx x2 *x1 *x3;
solx ~x1 ~x2 x3;
rup >= 1 : 3 2 1 4;
output NONE ;
conclusion ENUMERATION_COMPLETE 5 : 5;
end pseudo-Boolean proof;
"

/-- The instance `correct/version3/solution_excluding_shrunk_all_preserved.opb`. -/
def shrunkAllPreservedOpb : String := "* #variable= 3 #constraint= 1
preserved: x1 x3 ;
1 x2 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk_all_preserved.pbp`. -/
def shrunkAllPreservedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% All preserved variables are shrunk, so the excluding constraint is the contradiction `>= 1`.
solx x2 *x1 *x3;
output NONE;
conclusion ENUMERATION_COMPLETE 4;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk_all_preserved.pbp`. -/
def shrunkAllPreservedElab : String := "pseudo-Boolean proof version 3.0
f 1;
solx x2 *x1 *x3;
output NONE ;
conclusion ENUMERATION_COMPLETE 4 : 2;
end pseudo-Boolean proof;
"

/-- The instance `correct/version3/solution_excluding_shrunk_propagation.opb`. -/
def shrunkPropagationOpb : String := "* #variable= 4 #constraint= 3
preserved: x1 x2 x3 x4 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
1 ~x2 1 x4 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk_propagation.pbp`. -/
def shrunkPropagationPbp : String := "pseudo-Boolean proof version 3.0
f 3;
% The quick check fails as x4 is unassigned, but x4 is propagated to true.
solx *x1 x2 *x3;
% The first solx excluded the 4 solutions with x2 = 1 (and hence x4 = 1).
rup 1 ~x2 >= 1 ;
% The quick check fails as ~x1 x2 is not satisfied, but x1 is propagated to false.
solx ~x2 x3 *x4;
rup >= 1 ;
output NONE;
conclusion ENUMERATION_COMPLETE 6;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk_propagation.pbp`. -/
def shrunkPropagationElab : String := "pseudo-Boolean proof version 3.0
f 3;
solx x2 x4 *x1 *x3;
rup 1 ~x2 >= 1 : ~ 4 3;
solx ~x1 ~x2 x3 *x4;
rup >= 1 : 5 2 1 6;
output NONE ;
conclusion ENUMERATION_COMPLETE 6 : 7;
end pseudo-Boolean proof;
"

/-- The instance `correct/version3/solution_excluding_shrunk_repeated.opb`. -/
def shrunkRepeatedOpb : String := "* #variable= 2 #constraint= 1
preserved: x1 x2 ;
1 x1 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk_repeated.pbp`. -/
def shrunkRepeatedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Marking a variable as shrunk more than once has no additional effect.
solx x1 *x2 *x2;
rup >= 1 ;
output NONE;
conclusion ENUMERATION_COMPLETE 2;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk_repeated.pbp`. -/
def shrunkRepeatedElab : String := "pseudo-Boolean proof version 3.0
f 1;
solx x1 *x2 *x2;
rup >= 1 : 2 1;
output NONE ;
conclusion ENUMERATION_COMPLETE 2 : 3;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_assigned.opb`. -/
def shrunkAssignedOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_assigned.pbp`. -/
def shrunkAssignedPbp : String := "pseudo-Boolean proof version 3.0
f 2;
solx *x1 x2 *x2 *x3;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_literal.opb`. -/
def shrunkLiteralOpb : String := "* #variable= 2 #constraint= 1
preserved: x1 x2 ;
1 x1 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_literal.pbp`. -/
def shrunkLiteralPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Only variables, not literals, can be marked as shrunk.
solx x1 *~x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_not_preserved.opb`. -/
def shrunkNotPreservedOpb : String := "* #variable= 2 #constraint= 1
preserved: x1 ;
1 x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_not_preserved.pbp`. -/
def shrunkNotPreservedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Only preserved variables can be shrunk, but x2 is not preserved.
solx x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_not_satisfied.opb`. -/
def shrunkNotSatisfiedOpb : String := "* #variable= 3 #constraint= 1
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_not_satisfied.pbp`. -/
def shrunkNotSatisfiedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% The constraint is not satisfied if x1 and x2 are both false.
solx *x1 *x2 ~x3;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_objective.opb`. -/
def shrunkObjectiveOpb : String := "* #variable= 3 #constraint= 1
min: 1 x1 1 x2 ;
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_objective.pbp`. -/
def shrunkObjectivePbp : String := "pseudo-Boolean proof version 3.0
f 1;
% solx is not allowed when the problem has an objective, also with shrunk variables.
solx x3 *x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_preserved_unassigned.opb`. -/
def shrunkPreservedUnassignedOpb : String := "* #variable= 3 #constraint= 1
preserved: x1 x2 x3 ;
1 x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_preserved_unassigned.pbp`. -/
def shrunkPreservedUnassignedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% The preserved variable x3 is neither assigned (even after propagation) nor marked as shrunk.
solx x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_propagated.opb`. -/
def shrunkPropagatedOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_propagated.pbp`. -/
def shrunkPropagatedPbp : String := "pseudo-Boolean proof version 3.0
f 2;
% ~x2 propagates ~x1, but x1 is marked as shrunk.
solx *x1 ~x2 *x3;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_wrong_count.opb`. -/
def shrunkWrongCountOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_wrong_count.pbp`. -/
def shrunkWrongCountPbp : String := "pseudo-Boolean proof version 3.0
f 2;
solx *x1 x2 *x3;
solx;
rup >= 1 ;
output NONE;
% The first solx excludes 4 solutions, so 5 solutions are enumerated.
conclusion ENUMERATION_COMPLETE 2;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_shrunk_sol.opb`. -/
def shrunkInSolOpb : String := "* #variable= 2 #constraint= 1
1 x1 >= 1 ;
"

/-- The proof `incorrect/version3/solution_shrunk_sol.pbp`. -/
def shrunkInSolPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Shrunk variables are only allowed in solx.
sol x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_shrunk_soli.opb`. -/
def shrunkInSoliOpb : String := "* #variable= 2 #constraint= 1
min: 1 x2 ;
1 x1 >= 1 ;
"

/-- The proof `incorrect/version3/solution_shrunk_soli.pbp`. -/
def shrunkInSoliPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Shrunk variables are only allowed in solx.
soli x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The clause `x1 ∨ x2 ∨ x3 ∨ x4`, preserving every variable: `15` projected solutions. -/
def clause4Opb : String := "* #variable= 4 #constraint= 1
preserved: x1 x2 x3 x4 ;
1 x1 1 x2 1 x3 1 x4 >= 1 ;
"

/-- The compressed enumeration of `clause4Opb`: `solx ~x1 … ~x(i-1) xi *x(i+1) … *x4` for
`i = 1, …, 4`, counting `8 + 4 + 2 + 1`, then `rup` of the contradiction `6` from the four
exclusions. -/
def clause4Pbp : String := "pseudo-Boolean proof version 3.0
f 1 ;
solx x1 *x2 *x3 *x4 ;
solx ~x1 x2 *x3 *x4 ;
solx ~x1 ~x2 x3 *x4 ;
solx ~x1 ~x2 ~x3 x4 ;
rup >= 1 ;
output NONE ;
conclusion ENUMERATION_COMPLETE 15 : 6 ;
end pseudo-Boolean proof ;
"

/-- `y ↔ (x1 ∨ x2)`, with `y` the auxiliary `x3` outside the preserved set `{x1, x2}`: all
four projections are solutions. -/
def tseitinOpb : String := "* #variable= 3 #constraint= 3
preserved: x1 x2 ;
1 ~x3 1 x1 1 x2 >= 1 ;
1 x3 1 ~x1 >= 1 ;
1 x3 1 ~x2 >= 1 ;
"

/-- The cover by three subcubes, `~x1 ~x2` with `~y`, `x1 *x2` and `~x1 x2` with `y`, counting
`1 + 2 + 1`, then `rup` of the contradiction `7`. -/
def tseitinPbp : String := "pseudo-Boolean proof version 3.0
f 3 ;
solx ~x1 ~x2 ~x3 ;
solx x1 *x2 x3 ;
solx ~x1 x2 x3 ;
rup >= 1 ;
output NONE ;
conclusion ENUMERATION_COMPLETE 4 : 7 ;
end pseudo-Boolean proof ;
"

/-- The cube `*x1 *x2` with `y`: rejected, as no single value of `y` works (with `~y`, VeriPB
propagates `~x1`). -/
def tseitinCube : String := "pseudo-Boolean proof version 3.0
f 3 ;
solx *x1 *x2 x3 ;
output NONE ;
conclusion NONE ;
end pseudo-Boolean proof ;
"

/-- `solution_excluding_shrunk_wrong_count` in the kernel form: `shrunkElab` claiming `2`. -/
def shrunkWrongCountElab : String := "pseudo-Boolean proof version 3.0
f 2;
solx x2 *x1 *x3;
solx ~x1 ~x2 x3;
rup >= 1 : 3 2 1 4;
output NONE ;
conclusion ENUMERATION_COMPLETE 2 : 5;
end pseudo-Boolean proof;
"

end CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk
end

/-! ## Logics/Propositional/VeriPBSolxShrunk.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text
open CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! ### VeriPB's tests -/

-- The kernel proofs elaborated by VeriPB are accepted, with VeriPB's counts.
#guard checkOPB shrunkOpb shrunkElab == some (.enumComplete 5 5)
#guard checkOPB shrunkAllPreservedOpb shrunkAllPreservedElab == some (.enumComplete 4 2)
#guard checkOPB shrunkPropagationOpb shrunkPropagationElab == some (.enumComplete 6 7)
#guard checkOPB shrunkRepeatedOpb shrunkRepeatedElab == some (.enumComplete 2 3)
-- So is `ENUMERATION_PARTIAL` with the same count; as in VeriPB, the count must match.
#guard checkOPB shrunkOpb (shrunkElab.replace "COMPLETE 5 : 5" "PARTIAL 5") ==
  some (.enumPartial 5)
#guard (checkOPB shrunkOpb (shrunkElab.replace "COMPLETE 5 : 5" "PARTIAL 4")).isNone
#guard (checkOPB shrunkOpb (shrunkElab.replace "COMPLETE 5 : 5" "PARTIAL 6")).isNone
-- `solution_excluding_shrunk_wrong_count` in the kernel form: the first `solx` counts `4`, so the
-- count is `5`, not `2` (VeriPB rejects).
#guard (checkOPB shrunkWrongCountOpb shrunkWrongCountElab).isNone
#guard shrunkWrongCountElab == shrunkElab.replace "COMPLETE 5" "COMPLETE 2"
#guard checkOPB shrunkWrongCountOpb shrunkElab == some (.enumComplete 5 5)
-- As VeriPB's tests write them, the accepted proofs need propagation (`solx;`, or literals that
-- satisfy a constraint only after propagation) or name no contradiction: not kernel proofs.
#guard (checkOPB shrunkOpb shrunkPbp).isNone
#guard (checkOPB shrunkAllPreservedOpb shrunkAllPreservedPbp).isNone
#guard (checkOPB shrunkPropagationOpb shrunkPropagationPbp).isNone
#guard (checkOPB shrunkRepeatedOpb shrunkRepeatedPbp).isNone
-- With the contradiction named, `solution_excluding_shrunk_all_preserved` is a kernel proof: the
-- exclusion of `solx x2 *x1 *x3` is the contradiction `0 >= 1`, numbered `2`.
#guard checkOPB shrunkAllPreservedOpb (shrunkAllPreservedPbp.replace "COMPLETE 4;"
  "COMPLETE 4 : 2;") == some (.enumComplete 4 2)
-- VeriPB's rejected tests are rejected.
#guard (checkOPB shrunkAssignedOpb shrunkAssignedPbp).isNone
#guard (checkOPB shrunkLiteralOpb shrunkLiteralPbp).isNone
#guard (checkOPB shrunkNotPreservedOpb shrunkNotPreservedPbp).isNone
#guard (checkOPB shrunkNotSatisfiedOpb shrunkNotSatisfiedPbp).isNone
#guard (checkOPB shrunkObjectiveOpb shrunkObjectivePbp).isNone
#guard (checkOPB shrunkPreservedUnassignedOpb shrunkPreservedUnassignedPbp).isNone
#guard (checkOPB shrunkPropagatedOpb shrunkPropagatedPbp).isNone
#guard (checkOPB shrunkWrongCountOpb shrunkWrongCountPbp).isNone
#guard (checkOPB shrunkInSolOpb shrunkInSolPbp).isNone
#guard (checkOPB shrunkInSoliOpb shrunkInSoliPbp).isNone
-- Without their shrunk variables, the proofs of `sol` and `soli` are accepted: the rejection is
-- that of `*x2`.
#guard checkOPB shrunkInSolOpb (shrunkInSolPbp.replace " *x2" "") == some .noClaim
#guard checkOPB shrunkInSoliOpb (shrunkInSoliPbp.replace "x1 *x2" "x1 ~x2") == some .noClaim

/-! ### Error cases and the unchanged rules -/

/-- A proof of one `solx` line `l` for `shrunkOpb` with no claim. -/
def oneSolx (l : String) : String :=
  s!"pseudo-Boolean proof version 3.0\nf 2;\n{l}\noutput NONE;\nconclusion NONE;\n" ++
    "end pseudo-Boolean proof;\n"

#guard checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x3;") == some .noClaim
-- The order of the items does not matter.
#guard checkOPB shrunkOpb (oneSolx "solx x2 *x3 *x1;") == some .noClaim
-- A shrunk variable assigned by the solution (VeriPB's `SolutionShrunkVarAssigned`).
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x2;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 ~x3 *x3;")).isNone
-- A preserved variable neither assigned nor shrunk.
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2;")).isNone
-- A shrunk literal, or a starred token that is not a variable, does not parse.
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *~x3;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 **x3;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 * x3;")).isNone
-- A literal must satisfy the constraints whatever the shrunk variables are: `x1 x3` with `x2`
-- shrunk fails `~x1 + x2 >= 1` at `x2 = 0`.
#guard (checkOPB shrunkOpb (oneSolx "solx x1 *x2 x3;")).isNone
-- Not after an unchecked deletion (VeriPB and the rule without shrunk variables reject).
#guard (checkOPB shrunkOpb (oneSolx "delc 2;\nsolx *x1 x2 *x3;")).isNone
-- A variable shrunk twice counts once (VeriPB's `solution_excluding_shrunk_repeated`), so this
-- count is `4 + 1`.
#guard checkOPB shrunkOpb (shrunkElab.replace "solx x2 *x1 *x3;" "solx x2 *x1 *x3 *x1;") ==
  some (.enumComplete 5 5)
-- The exclusion of a `solx` with shrunk variables excludes its whole subcube: logging a point
-- of it afterwards is rejected.
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x3;\nsolx x1 x2 x3;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x3;\nsolx ~x1 x2 *x3;")).isNone

/-! ### The one-clause family -/

/-- The name `xi`. -/
def var (i : ℕ) : String := s!"x{i}"

/-- The clause `x1 ∨ … ∨ xn`, preserving every variable. -/
def clauseOpb (n : ℕ) : String :=
  s!"* #variable= {n} #constraint= 1\npreserved: " ++
    " ".intercalate ((List.range n).map (var ∘ (· + 1))) ++ " ;\n" ++
    String.join ((List.range n).map fun i => s!"1 {var (i + 1)} ") ++ ">= 1 ;\n"

/-- The compressed enumeration of `clauseOpb n` claiming `c` solutions: for `i = 1, …, n`,
`solx ~x1 … ~x(i-1) xi *x(i+1) … *xn`, counting `2 ^ (n - i)`, and the contradiction `n + 2`
by `rup`. -/
def clausePbp (n c : ℕ) : String :=
  "pseudo-Boolean proof version 3.0\nf 1 ;\n" ++
    String.join ((List.range n).map fun i =>
      "solx " ++ " ".intercalate ((List.range n).map fun j =>
        if j < i then "~" ++ var (j + 1) else if j = i then var (j + 1) else "*" ++ var (j + 1))
        ++ " ;\n") ++
    s!"rup >= 1 ;\noutput NONE ;\nconclusion ENUMERATION_COMPLETE {c} : {n + 2} ;\n" ++
    "end pseudo-Boolean proof ;\n"

#guard clauseOpb 4 == clause4Opb
#guard clausePbp 4 15 == clause4Pbp
-- `n = 40`: `2 ^ 40 - 1` projections in `40` steps (VeriPB verifies it).
#guard checkOPB (clauseOpb 40) (clausePbp 40 (2 ^ 40 - 1)) == some (.enumComplete (2 ^ 40 - 1) 42)
-- A count off by one is rejected (VeriPB rejects it).
#guard (checkOPB (clauseOpb 40) (clausePbp 40 (2 ^ 40 - 2))).isNone
#guard (checkOPB (clauseOpb 40) (clausePbp 40 (2 ^ 40))).isNone

/-! ### The cover respecting an auxiliary variable -/

#guard checkOPB tseitinOpb tseitinPbp == some (.enumComplete 4 7)
#guard (checkOPB tseitinOpb tseitinCube).isNone
#guard (checkOPB tseitinOpb (tseitinCube.replace "x3 ;" "~x3 ;")).isNone

/-! ### Printing and reading back -/

/-- The kernel steps of `tseitinPbp`, with the shrunk variable `x2` of the second `solx`, and the
hints of the closing `rup` that `veripb --elaborate` writes. -/
def tseitinSteps : List TopStep :=
  [.solx [(0, false), (1, false), (2, false)], .solx [(0, true), (2, true)] [1],
    .solx [(0, false), (1, true), (2, true)], .step (.rup ⟨[], 1⟩ [.id 5, .id 6, .id 4])]

-- The printer writes `*x2`, and the parser reads the steps back.
#guard stepText (.solx [(0, true), (2, true)] [1]) == "solx x1 x3 *x2 ;\n"
#guard (parseProof 3 3 (pbpText 3 ⟨tseitinSteps, .enumComplete 4 7⟩)).map
    (fun P => (reprStr P.steps, P.conclusion)) == some (reprStr tseitinSteps, .enumComplete 4 7)
-- The printed proof checks.
#guard checkOPB tseitinOpb (pbpText 3 ⟨tseitinSteps, .enumComplete 4 7⟩) ==
  some (.enumComplete 4 7)

end CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk
end

/-! ## Logics/Propositional/VeriPBSolxShrunkDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text

/-- The compressed enumeration of `x1 ∨ x2 ∨ x3 ∨ x4` is accepted with
`ENUMERATION_COMPLETE 15 : 6`. -/
theorem clause4_accepted : checkOPB clause4Opb clause4Pbp = some (.enumComplete 15 6) := by
  decide +kernel

-- So the clause has exactly `15` projected solutions.
example : ∃ I P, parseOPB clause4Opb = some I ∧ I.preserved = some P ∧
    (projections I.constraints P).encard = 15 :=
  encard_eq_of_checkOPB_enumComplete (out := none) clause4_accepted

/-- The cover of `y ↔ (x1 ∨ x2)` by the subcubes `~x1 ~x2`, `x1 *x2` and `~x1 x2` is accepted
with `ENUMERATION_COMPLETE 4 : 7`. -/
theorem tseitin_accepted : checkOPB tseitinOpb tseitinPbp = some (.enumComplete 4 7) := by
  decide +kernel

/-- The single cube `*x1 *x2` is rejected: no value of `y` works for all four projections. -/
theorem tseitinCube_rejected : checkOPB tseitinOpb tseitinCube = none := by
  decide +kernel

/-- The kernel proofs that VeriPB elaborates from its four accepted tests are accepted, with
VeriPB's counts `5`, `4`, `6` and `2`. -/
theorem veripb_shrunk_accepted :
    checkOPB shrunkOpb shrunkElab = some (.enumComplete 5 5) ∧
      checkOPB shrunkAllPreservedOpb shrunkAllPreservedElab = some (.enumComplete 4 2) ∧
      checkOPB shrunkPropagationOpb shrunkPropagationElab = some (.enumComplete 6 7) ∧
      checkOPB shrunkRepeatedOpb shrunkRepeatedElab = some (.enumComplete 2 3) := by
  decide +kernel

/-- `solution_excluding_shrunk_wrong_count`, in the kernel form, is rejected: the count is `5`,
not `2`. -/
theorem veripb_shrunk_wrongCount_rejected :
    checkOPB shrunkWrongCountOpb shrunkWrongCountElab = none := by
  decide +kernel

-- So `x1 + x2 + x3 >= 1` and `~x1 + x2 >= 1` have exactly `5` projected solutions.
example : ∃ I P, parseOPB shrunkOpb = some I ∧ I.preserved = some P ∧
    (projections I.constraints P).encard = 5 :=
  encard_eq_of_checkOPB_enumComplete (out := none) veripb_shrunk_accepted.1

end CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk
end
