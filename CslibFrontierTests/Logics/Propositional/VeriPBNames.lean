/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate
import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate

/-! # Tests for VeriPB OPB/DIMACS printing, variable names, and constraint labels -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBPrint.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBPrint

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text

/-- Minimize `x1 + x2 + x3` subject to `x1 + x2 >= 1` and `x2 + x3 >= 1`. -/
def cover : Instance :=
  ⟨[⟨[(1, (0, true)), (1, (1, true))], 1⟩, ⟨[(1, (1, true)), (1, (2, true))], 1⟩],
    some ⟨[(0, 1), (1, 1), (2, 1)], 0⟩, none⟩


/-- An instance with a negative literal, a negative weight, a constant and a preserved set. -/
def mixed : Instance :=
  ⟨[⟨[(2, (0, true)), (3, (4, false))], 3⟩, ⟨[], 0⟩], some ⟨[(4, -2), (0, 0)], 7⟩, some [4, 0]⟩

-- Both are in the normal form of the parser, so they are read back exactly.
example : parseOPB (printOPB cover) = some cover := parseOPB_printOPB_of_normal (by decide)
example : parseOPB (printOPB mixed) = some mixed := parseOPB_printOPB_of_normal (by decide)

-- Outside it, the terms on one variable are merged: `x1 + x1 + ~x1 >= 2` is read back as
-- `x1 >= 1`, with the same solutions.
example : reread ⟨[⟨[(1, (0, true)), (1, (0, true)), (1, (0, false))], 2⟩], none, none⟩ =
    ⟨[⟨[(1, (0, true))], 1⟩], none, none⟩ := by
  decide +kernel

example : ¬ Normal ⟨[⟨[(1, (0, true)), (1, (0, true))], 2⟩], none, none⟩ := by decide

/-- A CNF formula with a repeated literal and an empty clause. -/
def φ : CNF ℕ := [[(0, true), (2, false)], [(1, true), (1, true)], []]

example : CNF.toDIMACS φ = "p cnf 3 3\n1 -3 0\n2 2 0\n0\n" := by decide +kernel
example : parseDIMACS (CNF.toDIMACS φ) = some φ := parseDIMACS_toDIMACS φ
example : CNF.ofDIMACS (CNF.toDIMACS φ) = .ok φ := CNF.ofDIMACS_toDIMACS φ

end CslibFrontierTests.Logics.Propositional.VeriPBPrint
end

/-! ## Logics/Propositional/VeriPBPrintDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBPrint

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text

example : printOPB cover = "* #variable= 3 #constraint= 2 \nmin: 1 x1 1 x2 1 x3 ; \n\
    1 x1 1 x2 >= 1 ; \n1 x2 1 x3 >= 1 ; \n" := by
  decide +kernel
example : printOPB mixed = "* #variable= 5 #constraint= 2 \nmin: -2 x5 0 x1 7 ; \n\
    preserved: x5 x1 ; \n2 x1 3 ~x5 >= 3 ; \n>= 0 ; \n" := by
  decide +kernel
example : parseOPB (printOPB cover) = some cover := by decide +kernel
example : parseOPB (printOPB mixed) = some mixed := by decide +kernel
example : parseDIMACS (CNF.toDIMACS φ) = some φ := by decide +kernel

/-- The optimality proof of `cover`, elaborated by VeriPB 3.0.2. -/
def coverProof : String := "pseudo-Boolean proof version 3.0
f 2;
red 1 ~x1 >= 1 : x1 -> 0 x2 -> 1 : subproof
qed;
soli ~x1 x2 ~x3;
rup >= 1 : 5 1;
output NONE ;
conclusion BOUNDS 1 : 6 1;
end pseudo-Boolean proof;
"

theorem cover_accepted :
    checkOPB (printOPB cover) coverProof = some (.bounds (some 1) 6 (some 1) none) := by
  decide +kernel

/-- **The optimum of `cover` is `1`**, from the acceptance of the proof against its printed text. -/
example : ∃ f, cover.objective = some f ∧
    (∀ σ : ℕ → Bool, (∀ c ∈ cover.constraints, c.Holds σ) → 1 ≤ f.eval σ) ∧
    ∃ σ : ℕ → Bool, (∀ c ∈ cover.constraints, c.Holds σ) ∧ f.eval σ ≤ 1 := by
  obtain ⟨f, hf, hlb, hub⟩ := bounds_of_checkOPB_printOPB (stdNames_covers _) (out := none)
    (show (checkOPBOutput (printOPB cover) coverProof).map (·.1) = _ from cover_accepted)
  refine ⟨f, hf, fun σ hσ => ?_, hub 1 rfl⟩
  obtain ⟨l, hl, hle⟩ := hlb σ hσ
  cases hl
  exact hle

/-- `x1 >= 1` and `~x1 >= 1`. -/
def contra : Instance := ⟨[⟨[(1, (0, true))], 1⟩, ⟨[(1, (0, false))], 1⟩], none, none⟩

/-- Their sum `x1 + ~x1 >= 2` is a contradiction. -/
def contraProof : String := "pseudo-Boolean proof version 3.0
f 2;
pol 1 2 +;
output NONE;
conclusion UNSAT : 3;
end pseudo-Boolean proof;
"

theorem contra_accepted : checkOPB (printOPB contra) contraProof = some (.unsat 3) := by
  decide +kernel

/-- **`contra` has no solution**, from the acceptance of the refutation against its printed text. -/
example : ∀ σ : ℕ → Bool, ¬ ∀ c ∈ contra.constraints, c.Holds σ :=
  not_satisfiable_of_checkOPB_printOPB (stdNames_covers _) (out := none)
    (show (checkOPBOutput (printOPB contra) contraProof).map (·.1) = _ from contra_accepted)

/-- The formula `x1`, `¬x1`. -/
def contraCNF : CNF ℕ := [[(0, true)], [(0, false)]]

theorem contraCNF_accepted : checkDIMACS contraCNF.toDIMACS contraProof = some (.unsat 3) := by
  decide +kernel

/-- **`contraCNF` is unsatisfiable**, from the refutation of its DIMACS text. -/
example : ¬ contraCNF.Satisfiable := not_satisfiable_of_checkDIMACS_toDIMACS contraCNF_accepted

end CslibFrontierTests.Logics.Propositional.VeriPBPrint
end

/-! ## Logics/Propositional/VeriPBNames.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBNames

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text

/-! ### Named text -/

/-- `a1 + b_2 >= 1` and `~a1 + c[3] >= 1`. -/
def namedOPB : String := "* #variable= 3 #constraint= 2
1 a1 1 b_2 >= 1 ;
1 ~a1 1 c[3] >= 1 ;
"

-- The names are numbered in order of first appearance.
example : opbNames namedOPB = ⟨["a1", "b_2", "c[3]"], 0⟩ := by decide +kernel
example : parseOPB namedOPB = some ⟨[⟨[(1, (0, true)), (1, (1, true))], 1⟩,
    ⟨[(1, (0, false)), (1, (2, true))], 1⟩], none, none⟩ := by
  decide +kernel

/-- A `red` step introducing the fresh name `zz`, then a logged solution and its assignment. -/
def namedProof : String := "pseudo-Boolean proof version 3.0
f 2;
red 1 ~zz 1 a1 >= 1 : zz -> 0;
sol a1 ~b_2 c[3] ~zz;
output NONE;
conclusion SAT : a1 ~b_2 c[3];
end pseudo-Boolean proof;
"

/-- The proof is accepted, its assignment read with the names of the instance: `a1` is `0`. -/
theorem named_accepted :
    checkOPB namedOPB namedProof = some (.sat (some [(0, true), (1, false), (2, true)])) := by
  decide +kernel

-- The proof's own names are the next variables, in order of first appearance; the keywords
-- `pseudo-Boolean`, `proof`, `version` and `red` are names too, so `zz` is the variable `7`.
example : (proofNames namedOPB namedProof).var? "zz" = some 7 := by decide +kernel

/-- The same proof with the one-letter name `z`, which is not a name. -/
def namedProofZ : String := "pseudo-Boolean proof version 3.0
f 2;
red 1 ~z 1 a1 >= 1 : z -> 0;
sol a1 ~b_2 c[3] ~z;
output NONE;
conclusion SAT : a1 ~b_2 c[3];
end pseudo-Boolean proof;
"

example : checkOPB namedOPB namedProofZ = none := by decide +kernel

/-- A `red` step whose witness moves the input variable `a1` without a subproof. -/
def namedBad : String := "pseudo-Boolean proof version 3.0
f 2;
sol a1 ~b_2 c[3];
red 1 ~a1 >= 1 : a1 -> 0;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

example : checkOPB namedOPB namedBad = none := by decide +kernel

/-- **The named instance is satisfiable under an assignment of its names**: the conclusion holds
for the instance read through the names of its text. -/
example : ∃ I, parseOPB namedOPB = some I ∧
    ∃ τ : String → Bool, ∀ c ∈ I.constraints, c.Holds (τ ∘ (opbNames namedOPB).name) := by
  obtain ⟨I, hI, hσ⟩ := exists_satisfies_of_checkOPB (out := none)
    (show (checkOPBOutput namedOPB namedProof).map (·.1) = _ from named_accepted)
  refine ⟨I, hI, ?_⟩
  have hne : (I.values []).Nonempty := (Instance.satisfiable_iff I).1 hσ
  rw [← Instance.valuesVia_eq (e := (opbNames namedOPB).name)
    (Names.name_injective (opbNames_wf _)).injOn] at hne
  obtain ⟨_, τ, hτ, -⟩ := hne
  exact ⟨τ, hτ⟩

/-! ### Standard names without leading zeros -/

/-- `x1 >= 1` and `~x01 >= 1`, over two variables. -/
def leadOPB : String := "* #variable= 2 #constraint= 2
1 x1 >= 1 ;
1 ~x01 >= 1 ;
"

example : opbNames leadOPB = ⟨["x01"], 1⟩ := by decide +kernel

/-- The sum of the two constraints is not a contradiction. -/
def leadUnsat : String := "pseudo-Boolean proof version 3.0
f 2;
pol 1 2 +;
output NONE;
conclusion UNSAT : 3;
end pseudo-Boolean proof;
"

/-- `x1 = 1`, `x01 = 0` is a solution. -/
def leadSat : String := "pseudo-Boolean proof version 3.0
f 2;
sol x1 ~x01;
output NONE;
conclusion SAT;
end pseudo-Boolean proof;
"

example : checkOPB leadOPB leadUnsat = none := by decide +kernel
example : checkOPB leadOPB leadSat = some (.sat none) := by decide +kernel

/-! ### Auxiliary names in instances and proofs -/

/-- `$a >= 1`. The name `$a` of an auxiliary variable is not an OPB name, so VeriPB 3.0.2 rejects
the instance ("Expected literal!"; CakePB accepts it). -/
def auxOPB : String := "* #variable= 1 #constraint= 1
1 $a >= 1 ;
"

example : opbNames auxOPB = ⟨[], 0⟩ := by decide +kernel
example : parseOPB auxOPB = none := by decide +kernel

/-- `x1 >= 1`. -/
def x1OPB : String := "* #variable= 1 #constraint= 1
1 x1 >= 1 ;
"

/-- A proof that introduces the auxiliary variable `$a` by `red`, then derives `$a + x1 >= 2`. -/
def auxProof : String := "pseudo-Boolean proof version 3.0
f 1;
red 1 $a >= 1 : $a -> 1;
rup 1 $a 1 x1 >= 2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

-- A proof may name `$a`, a fresh variable after the keywords (VeriPB 3.0.2 accepts the proof).
example : (proofNames x1OPB auxProof).var? "$a" = some 5 := by decide +kernel
example : checkOPB x1OPB auxProof = some .noClaim := by decide +kernel
-- An output formula may not, even read with the names of that proof.
example : parseOPBWith (proofNames x1OPB auxProof) auxOPB = none := by decide +kernel
/-- `x₀ >= 1`, printed `1 x1 >= 1 ;` with the standard names. -/
def x1I : Instance := ⟨[⟨[(1, (0, true))], 1⟩], none, none⟩

-- `Covers` guarantees that `printOPB` writes an OPB name for every variable of the instance;
-- `printOPB` itself takes any names. Well-formed names that give `x₀` the name `$a` do not
-- cover `x1I`: with them `printOPB` writes `1 $a >= 1 ;`, which the parser rejects.
example : (⟨["$a"], 0⟩ : Names).WF := by decide
example : ¬ (⟨["$a"], 0⟩ : Names).Covers x1I := by decide
example : printOPB x1I ⟨["$a"], 0⟩ = "* #variable= 1 #constraint= 1 \n1 $a >= 1 ; \n" := by
  decide +kernel
example : parseOPB (printOPB x1I ⟨["$a"], 0⟩) = none := by decide +kernel

/-- Names with `$a` for the variable `1`, which `x1I` does not use: `x₀` keeps `x1`. -/
def auxN : Names := ⟨["$a"], 1⟩

-- They cover `x1I`, so the round trip and the soundness theorems end to end apply.
example : auxN.Covers x1I := by decide
example : printOPB x1I auxN = "* #variable= 1 #constraint= 1 \n1 x1 >= 1 ; \n" := by
  decide +kernel
example : parseOPB (printOPB x1I auxN) = some x1I := by
  rw [parseOPB_printOPB_of_var? (by decide) (by decide +kernel), reread_eq (by decide)]

/-- A solution of `x1I`. -/
def x1Proof : String := "pseudo-Boolean proof version 3.0
f 1;
sol x1;
output NONE;
conclusion SAT : x1;
end pseudo-Boolean proof;
"

theorem x1_accepted : checkOPB (printOPB x1I auxN) x1Proof = some (.sat (some [(0, true)])) := by
  decide +kernel

/-- **`x1I` has a solution**, from the proof checked against its text printed with `auxN`. -/
example : ∃ σ : ℕ → Bool, ∀ c ∈ x1I.constraints, c.Holds σ :=
  exists_satisfies_of_checkOPB_printOPB (N := auxN) (by decide) (out := none)
    (show (checkOPBOutput (printOPB x1I auxN) x1Proof).map (·.1) = _ from x1_accepted)

/-! ### Printing with names -/

/-- Minimize `3 x₀ - x₁` subject to `x₀ + x₁ >= 1` and `2 ¬x₁ + x₂ >= 2`, preserving `x₂`. -/
def grid : Instance :=
  ⟨[⟨[(1, (0, true)), (1, (1, true))], 1⟩, ⟨[(2, (1, false)), (1, (2, true))], 2⟩],
    some ⟨[(0, 3), (1, -1)], 0⟩, some [2]⟩

/-- Names in the order in which the printed text first mentions the variables. -/
def gridN : Names := ⟨["e_0_1", "e_1_2", "sel[0]"], 0⟩

example : gridN.Covers grid := by decide
example : printOPB grid gridN = "* #variable= 3 #constraint= 2 \nmin: 3 e_0_1 -1 e_1_2 ; \n\
    preserved: sel[0] ; \n1 e_0_1 1 e_1_2 >= 1 ; \n2 ~e_1_2 1 sel[0] >= 2 ; \n" := by
  decide +kernel

-- The names read each variable as itself, so `grid` is read back as printed.
theorem gridN_canonical : ∀ v ∈ grid.varList,
    (opbNames (printOPB grid gridN)).var? (gridN.name v) = some v := by
  decide +kernel

example : parseOPB (printOPB grid gridN) = some grid := by
  rw [parseOPB_printOPB_of_var? (by decide) gridN_canonical, reread_eq (by decide)]

/-- `grid` with the terms of its objective swapped, so that its text mentions `x₁` first. -/
def gridR : Instance :=
  ⟨[⟨[(1, (0, true)), (1, (1, true))], 1⟩, ⟨[(2, (1, false)), (1, (2, true))], 2⟩],
    some ⟨[(1, -1), (0, 3)], 0⟩, some [2]⟩

-- So `x₁`, named `e_1_2`, is read back as `0` and `x₀` as `1`: the instance is renumbered, with
-- the same names (`exists_parseOPB_printOPB`).
example : opbNames (printOPB gridR gridN) = ⟨["e_1_2", "e_0_1", "sel[0]"], 0⟩ := by
  decide +kernel
example : parseOPB (printOPB gridR gridN) = some ⟨[⟨[(1, (1, true)), (1, (0, true))], 1⟩,
    ⟨[(2, (0, false)), (1, (2, true))], 2⟩], some ⟨[(0, -1), (1, 3)], 0⟩, some [2]⟩ := by
  decide +kernel

/-- `ab >= 1`, `~cd >= 1` and `cd + ~ab >= 1`, with the names `ab` and `cd`. -/
def abI : Instance :=
  ⟨[⟨[(1, (0, true))], 1⟩, ⟨[(1, (1, false))], 1⟩, ⟨[(1, (1, true)), (1, (0, false))], 1⟩],
    none, none⟩

/-- The names of `abI`. -/
def abN : Names := ⟨["ab", "cd"], 0⟩

/-- Their sum is a contradiction. -/
def abProof : String := "pseudo-Boolean proof version 3.0
f 3;
pol 1 3 + 2 +;
output NONE;
conclusion UNSAT : 4;
end pseudo-Boolean proof;
"

theorem ab_accepted : checkOPB (printOPB abI abN) abProof = some (.unsat 4) := by
  decide +kernel

/-- **`abI` has no solution**, from the refutation of its text printed with names. -/
example : ∀ σ : ℕ → Bool, ¬ ∀ c ∈ abI.constraints, c.Holds σ :=
  not_satisfiable_of_checkOPB_printOPB (by decide) (out := none)
    (show (checkOPBOutput (printOPB abI abN) abProof).map (·.1) = _ from ab_accepted)

/-- `ab + cd >= 1`, named in the order `cd`, `ab`: the printed text mentions `cd` first. -/
def orI : Instance := ⟨[⟨[(1, (1, true)), (1, (0, true))], 1⟩], none, none⟩

/-- A solution with `cd` false and `ab` true. -/
def orProof : String := "pseudo-Boolean proof version 3.0
f 1;
sol ~cd ab;
output NONE;
conclusion SAT : ~cd ab;
end pseudo-Boolean proof;
"

theorem or_accepted :
    checkOPB (printOPB orI abN) orProof = some (.sat (some [(0, false), (1, true)])) := by
  decide +kernel

/-- **The assignment of `SAT : ρ` solves `orI`, translated by names**: in the text the variable
`1` of `orI`, named `cd`, is read as `0`, so `ρ` makes `0` false and `1` true; through the names,
`ab` (the variable `0` of `orI`) is true. -/
example : ∀ c ∈ orI.constraints, c.Holds fun v =>
    ([("cd", false), ("ab", true)] : List (String × Bool)).contains (abN.name v, true) := by
  have h := holds_of_checkOPB_printOPB_sat (by decide) (out := none)
    (show (checkOPBOutput (printOPB orI abN) orProof).map (·.1) = _ from or_accepted)
  have hρ : ([(0, false), (1, true)] : List (Literal ℕ)).map
      (fun l => ((proofNames (printOPB orI abN) orProof none).name l.1, l.2)) =
      [("cd", false), ("ab", true)] := by
    decide +kernel
  rwa [hρ] at h

end CslibFrontierTests.Logics.Propositional.VeriPBNames
end

/-! ## Logics/Propositional/VeriPBLabels.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBLabels

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text Cslib.Logic.PL.VeriPB.Elab

/-! ### Instances -/

/-- `x1 + x2 = 1`, labelled `@both_lo` (`≥`) and `@both_hi` (`≤`), `x1 >= 1` and `x2 >= 1`:
unsatisfiable. -/
def eqOPB : String := "* #variable= 2 #constraint= 4
@both_lo @both_hi 1 x1 1 x2 = 1 ;
@one 1 x1 >= 1 ;
@two 1 x2 >= 1 ;
"

/-- `eqOPB` without its labels. -/
def eqPlain : String := "* #variable= 2 #constraint= 4
1 x1 1 x2 = 1 ;
1 x1 >= 1 ;
1 x2 >= 1 ;
"

-- The labels name the constraints `1` to `4`, an equality giving `≥` before `≤`.
example : (parseOPBLabelled (opbNames eqOPB) eqOPB).map (·.2) =
    some [("@both_lo", 1), ("@both_hi", 2), ("@one", 3), ("@two", 4)] := by
  decide +kernel

-- The labels do not change the instance.
example : parseOPB eqOPB = parseOPB eqPlain ∧ (parseOPB eqOPB).isSome := by decide +kernel

/-- VeriPB's test `input_equality_with_label`: labels with all the characters of a name. -/
def charsOPB : String := "* #variable= 3 #constraint= 4
@first^_-{[1]} 2 x1 +1 x2 +1 x3 >= 2 ;
@second^_-{[2]} -2 x1 -1 x2 -1 x3 >= -2 ;
@third^_-{[3]} -2 x1 -1 x2 -1 x3 >= -1 ;
@fourth^_-{[4]} 2 x1 1 x2 1 x3 >= 1 ;
"

example : (parseOPBLabelled (opbNames charsOPB) charsOPB).map (·.2) = some [("@first^_-{[1]}", 1),
    ("@second^_-{[2]}", 2), ("@third^_-{[3]}", 3), ("@fourth^_-{[4]}", 4)] := by
  decide +kernel

-- One label for the two constraints of an equality, two for one inequality, a label before
-- `min:` and a bare `@` are rejected.
example : parseOPB "@only_one 1 x1 1 x2 = 1 ;\n" = none := by decide +kernel
example : parseOPB "@one @two 1 x1 >= 1 ;\n" = none := by decide +kernel
example : parseOPB "@l min: 1 x1 ;\n1 x1 >= 0 ;\n" = none := by decide +kernel
example : parseOPB "@ 1 x1 >= 0 ;\n" = none := by decide +kernel

/-! ### Kernel proofs -/

/-- The kernel refutation of `eqOPB`: `~x1 + ~x2 >= 1` plus `x1 >= 1` plus `x2 >= 1`. -/
def eqKernel : String := "pseudo-Boolean proof version 3.0
f 4;
pol 2 3 + 4 + ;
output NONE;
conclusion UNSAT : 5;
end pseudo-Boolean proof;
"

theorem eqKernel_accepted : checkOPB eqOPB eqKernel = some (.unsat 5) := by decide +kernel

-- So the labelled instance `eqOPB` has no solution.
example : ∃ I, parseOPB eqOPB = some I ∧ ∀ σ : ℕ → Bool, ¬ ∀ c ∈ I.constraints, c.Holds σ :=
  not_satisfiable_of_checkOPB eqKernel_accepted

/-- `eqKernel` with the label `@both_hi` for the constraint `2`. -/
def eqKernelLabel : String := "pseudo-Boolean proof version 3.0
f 4;
pol @both_hi 3 + 4 + ;
output NONE;
conclusion UNSAT : 5;
end pseudo-Boolean proof;
"

-- The kernel text front end resolves the labels of the instance; CakePB rejects a label in a
-- proof.
theorem eqKernelLabel_accepted : checkOPB eqOPB eqKernelLabel = some (.unsat 5) := by
  decide +kernel

/-- The refutation of `eqOPB` through its labels, with a label of the proof for the
contradiction. -/
def eqLabelled : String := "pseudo-Boolean proof version 3.0
f 4;
@c pol @both_hi @one + @two + ;
output NONE;
conclusion UNSAT : @c;
end pseudo-Boolean proof;
"

theorem eqLabelled_accepted : checkOPB eqOPB eqLabelled = some (.unsat 5) := by decide +kernel

-- So the labelled proof certifies that `eqOPB` has no solution.
example : ∃ I, parseOPB eqOPB = some I ∧ ∀ σ : ℕ → Bool, ¬ ∀ c ∈ I.constraints, c.Holds σ :=
  not_satisfiable_of_checkOPB eqLabelled_accepted

-- An undefined label, and two labels before one rule, are rejected.
#guard checkOPB eqOPB "pseudo-Boolean proof version 3.0
f 4;
@c pol @both_hi @three + @two + ;
output NONE;
conclusion UNSAT : @c;
end pseudo-Boolean proof;
" == none

#guard checkOPB eqOPB "pseudo-Boolean proof version 3.0
f 4;
@a @b pol @both_hi @one + @two + ;
output NONE;
conclusion UNSAT : @a;
end pseudo-Boolean proof;
" == none

-- So is a label before a rule that derives no constraint.
#guard checkOPB eqOPB "pseudo-Boolean proof version 3.0
f 4;
@d deld 3;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == none

-- A label before `e C : j` names `j`, as in VeriPB.
#guard checkOPB eqOPB "pseudo-Boolean proof version 3.0
f 4;
@h e 1 ~x1 1 ~x2 >= 1 : 2;
@c pol @h @one + @two + ;
output NONE;
conclusion UNSAT : @c;
end pseudo-Boolean proof;
" == some (.unsat 5)

-- A label given again names its new constraint from then on, here `~x1 >= 1`.
#guard checkOPB eqOPB "pseudo-Boolean proof version 3.0
f 4;
@one pol @both_hi @two + ;
@c pol @one 3 + ;
output NONE;
conclusion UNSAT : @c;
end pseudo-Boolean proof;
" == some (.unsat 6)

/-- Labels in subproofs: `@r` names the constraint of a `red` step after its subproof, `@g` a
constraint derived in a `proofgoal` block, `@n` one derived in the subproof of `pbc`, and `@p`
the constraint of the `pbc` step; `e` checks the constraints that `@r` and `@p` name. VeriPB's
elaboration numbers them `8`, `7`, `10` and `11`. -/
def subLabelled : String := "pseudo-Boolean proof version 3.0
f 4;
@r red 1 ~x3 >= 1 : x3 -> 0 : subproof
proofgoal #1
@g pol 6;
qed : @g;
qed;
e 1 ~x3 >= 1 : @r;
@p pbc 1 ~x1 >= 1 : subproof
@n pol @both_hi @two + 9 +;
qed : @n;
e 1 ~x1 >= 1 : @p;
@c pol @p @one +;
output NONE;
conclusion UNSAT : @c;
end pseudo-Boolean proof;
"

theorem subLabelled_accepted : checkOPB eqOPB subLabelled = some (.unsat 12) := by
  decide +kernel

/-- `x1 + x2 >= 1`, minimizing `x1 + x2`. -/
def sym2OPB : String := "* #variable= 2 #constraint= 1
min: +1 x1 +1 x2 ;
+1 x1 +1 x2 >= 1 ;
"

/-- The optimality proof by `dom` of
`CslibFrontierTests.Logics.Propositional.VeriPBText.domAuxObjProof` with labels, after a labelled
literal axiom `@t`. Inside the order, the specification and the transitivity and reflexivity
proofs have labels of their own, so `@t` still names the axiom afterwards. The scope `scope geq`
and the negated order `#2` take numbers, so `@g` is `7`, `@d` `8`, `@i` `9` and `@b` `10`, as in
VeriPB's elaboration. -/
def domLabelled : String := "pseudo-Boolean proof version 3.0
f 1;
@t pol x1;
def_order notaux
vars
left u1;
right v1;
aux $a1;
end;
spec
@s red 1 $a1 1 u1 >= 1 : $a1 -> 1 : subproof
qed;
red 1 ~$a1 1 ~u1 >= 1 : $a1 -> 0 : subproof
qed;
end;
def
1 $a1 1 v1 >= 1;
end;
transitivity
vars
fresh_right w1;
fresh_aux_1 $b1;
fresh_aux_2 $c1;
end;
proof
proofgoal #1
@t pol 9 5 + 2 + 7 + 4 + 8 +;
qed : @t;
qed;
end;
reflexivity
proof
proofgoal #1
@t pol 11 13 +;
qed : @t;
qed;
end;
end;
e 1 x1 >= 0 : @t;
load_order notaux x1;
@d dom 1 ~x1 1 x2 >= 1 : x1 -> x2 x2 -> x1 : subproof
scope geq
proofgoal #2
@g pol 6 5 + 3 +;
qed : @g;
end;
qed;
e 1 ~x1 1 x2 >= 1 : @d;
@i soli ~x1 x2;
@b pol 1 @i +;
output NONE;
conclusion BOUNDS 1 : @b 1;
end pseudo-Boolean proof;
"

-- A label before `sol`, which adds no constraint, is rejected, as by VeriPB.
#guard checkOPB sym2OPB "pseudo-Boolean proof version 3.0
f 1;
@s sol ~x1 x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
" == none

-- The proof with an order and `dom` is run by `#guard`, as kernel evaluation of the checker on
-- it is costly; `CslibFrontierTests.Logics.Propositional.VeriPBText` decides the unlabelled
-- `domAuxObjProof` and applies the soundness theorem to it.
#guard checkOPB sym2OPB domLabelled == some (.bounds (some 1) 10 (some 1) none)
-- After the order, `@t` names the axiom `x1 >= 0`, which does not imply `x1 >= 1`.
#guard checkOPB sym2OPB (domLabelled.replace "e 1 x1 >= 0 : @t;" "e 1 x1 >= 1 : @t;") == none

-- A DIMACS formula has no labels, but its proof may have some.
example : checkDIMACS "p cnf 1 2\n1 0\n-1 0\n" "pseudo-Boolean proof version 3.0
f 2;
@c pol 1 2 + ;
output NONE;
conclusion UNSAT : @c;
end pseudo-Boolean proof;
" = some (.unsat 3) := by decide +kernel

/-! ### Augmented proofs -/

#guard checkAugmented eqOPB eqLabelled == some (.unsat 5)
-- `@both_lo` is `x1 + x2 >= 1`, which does not refute.
#guard checkAugmented eqOPB (eqLabelled.replace "@both_hi" "@both_lo") == none
-- Without the labels of the instance, the proof is rejected.
#guard checkAugmented eqPlain eqLabelled == none

/-- VeriPB's test `input_equality_with_label`: each labelled constraint checked by `e`. -/
def charsProof : String := "pseudo-Boolean proof version 3.0
f 4;
e -2 x1 -1 x2 -1 x3 >= -2 : @second^_-{[2]};
e  2 x1 +1 x2 +1 x3 >= 2 : @first^_-{[1]};
e  2 x1  1 x2  1 x3 >= 1 : @fourth^_-{[4]};
e -2 x1 -1 x2 -1 x3 >= -1 : @third^_-{[3]};
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkAugmented charsOPB charsProof == some .noClaim
#guard checkAugmented charsOPB (charsProof.replace ": @second" ": @first") == none

/-- Two constraints with the same label `@a`. -/
def dupOPB : String := "* #variable= 2 #constraint= 2
@a 1 x1 >= 0 ;
@a 1 x2 >= 0 ;
"

/-- A proof with the steps `steps` and no conclusion, for an instance of `m` constraints. -/
def noClaim (m : ℕ) (steps : String) : String :=
  "pseudo-Boolean proof version 3.0\nf " ++ toString m ++ ";\n" ++ steps ++
    "output NONE;\nconclusion NONE;\nend pseudo-Boolean proof;\n"

-- The later label of the instance takes precedence, and a label of the proof over both.
#guard checkAugmented dupOPB (noClaim 2 "e 1 x2 >= 0 : @a ;\n") == some .noClaim
#guard checkAugmented dupOPB (noClaim 2 "e 1 x1 >= 0 : @a ;\n") == none
#guard checkAugmented dupOPB (noClaim 2 "@a pol 1 ;\ne 1 x1 >= 0 : @a ;\n") == some .noClaim

/-! #### Labels inside `def_order` -/

/-- VeriPB's test `def_order_labels`, without its comments: the label `@x` of the transitivity
proof is local to it, so after the order `@x` names the last constraint labelled at top level,
`x9 >= 0`. -/
def defOrderLabels : String := "pseudo-Boolean proof version 3.0
f 0;
@x pol x1;
@x pol x2;
@x pol x3;
@x pol x4;
@x pol x5;
@x pol x6;
@x pol x7;
@x pol x8;
@x pol x9;
def_order lex3
    vars
        left u1 u2 u3;
        right v1 v2 v3;
        aux;
    end vars;

    def
        -1 u1 +1 v1 -2 u2 +2 v2 -4 u3 +4 v3 >= 0;
    end def;

    transitivity
        vars
            fresh_right w1 w2 w3;
        end vars;

        proof
            proofgoal #1
                @x pol 1 2 + 3 +;
            qed #1 : @x;
        qed proof;
    end transitivity;
end def_order;
e +1 x9 >= 0 : @x;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

#guard checkAugmented "" defOrderLabels == some .noClaim
#guard checkAugmented "" (defOrderLabels.replace "e +1 x9" "e +1 x8") == none
-- The kernel text front end gives the transitivity proof its own labels too.
#guard checkOPB "" defOrderLabels == some .noClaim
#guard checkOPB "" (defOrderLabels.replace "e +1 x9" "e +1 x8") == none

/-- The order `u1 ≤ v1` through `$a1` of
`CslibFrontierTests.Logics.Propositional.VeriPBText.notAux`, the first step of its specification
labelled `@s1`, and the goal of `@s1` under the second step's witness, given as `goal`, proved
explicitly; the transitivity proof labels its contradiction `@x`, and the proof refers to its own
`@x` after the order. -/
def specLabels (goal : String) : String := "pseudo-Boolean proof version 3.0
f 1;
@x pol 1;
def_order notaux
vars
left u1;
right v1;
aux $a1;
end;
spec
@s1 red 1 $a1 1 u1 >= 1 : $a1 -> 1 : subproof
qed;
red 1 ~$a1 1 ~u1 >= 1 : $a1 -> 0 : subproof
proofgoal " ++ goal ++ "
rup >= 1 : -1 -2 ;
qed : -1;
qed;
end;
def
1 $a1 1 v1 >= 1;
end;
transitivity
vars
fresh_right w1;
fresh_aux_1 $b1;
fresh_aux_2 $c1;
end;
proof
proofgoal #1
@x pol 9 5 + 2 + 7 + 4 + 8 +;
qed : @x;
qed;
end;
reflexivity
proof
proofgoal #1
pol 11 13 +;
qed : 14;
qed;
end;
end;
e 1 x1 >= 0 : @x;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- `x1 >= 0`. -/
def trivOPB : String := "* #variable= 1 #constraint= 1\n1 x1 >= 0 ;\n"

#guard checkAugmented trivOPB (specLabels "@s1") == some .noClaim
-- `@s1` is not a label of the transitivity proof.
#guard checkAugmented trivOPB ((specLabels "@s1").replace "qed : @x;\nqed;\nend;\nreflexivity"
  "qed : @s1;\nqed;\nend;\nreflexivity") == none

/-- `specLabels goal` with the subproof `body` of its `proofgoal`, closed by the label `@y`. -/
def specGoal (goal body : String) : String :=
  (specLabels goal).replace "rup >= 1 : -1 -2 ;\nqed : -1;" (body ++ "\nqed : @y;")

-- The goal of a `proofgoal` is resolved before its subproof, so a label `@s1` given again inside
-- the subproof does not change it, and a label first given there does not name it.
#guard checkAugmented trivOPB (specGoal "@s1" "@y rup >= 1 : -1 -2 ;") == some .noClaim
#guard checkAugmented trivOPB ((specGoal "@s1" "@s1 rup >= 1 : -1 -2 ;").replace "@y" "@s1") ==
  some .noClaim
#guard checkAugmented trivOPB ((specGoal "@u" "@u rup >= 1 : -1 -2 ;").replace "@y" "@u") == none

/-- `specGoal goal body` with a first step `@s1` of the specification without a subproof: its
negation takes a kernel number but no augmented one, so the augmented references of the
specification are sent to kernel numbers. -/
def specNoSub (goal body : String) : String :=
  (specGoal goal body).replace "1 u1 >= 1 : $a1 -> 1 : subproof\nqed;" "1 u1 >= 1 : $a1 -> 1 ;"

-- A labelled step referring to the first step by number or by label, and a `proofgoal` naming
-- the first step by number or by label; `1 -1 +` is not a contradiction.
#guard checkAugmented trivOPB (specNoSub "1" "@y pol 1 -2 + -1 2 * + ;") == some .noClaim
#guard checkAugmented trivOPB (specNoSub "@s1" "@y pol @s1 -2 + -1 2 * + ;") == some .noClaim
#guard checkAugmented trivOPB (specNoSub "1" "@y pol -2 -1 + ;") == some .noClaim
#guard checkAugmented trivOPB (specNoSub "@s1" "@y pol -2 -1 + ;") == some .noClaim
#guard checkAugmented trivOPB (specNoSub "1" "@y pol 1 -1 + ;") == none
-- Absolute references to the negation `2` of the second step and to the negated goal `3`.
#guard checkAugmented trivOPB (specNoSub "1" "@y rup >= 1 : 3 2 ;") == some .noClaim
#guard checkAugmented trivOPB (specNoSub "@s1" "@y pol 3 2 + ;") == some .noClaim
#guard checkAugmented trivOPB (specNoSub "1" "@y rup >= 1 : 3 ;") == none

/-- `specLabels "@s1"` in the kernel format: the subproof of `proofgoal @s1` refers to the
negated goal `4` and to the negation `3` of the second step by number, and names its
contradiction `@y`. -/
def specKernel : String :=
  (specLabels "@s1").replace "rup >= 1 : -1 -2 ;\nqed : -1;" "@y rup >= 1 : 4 3 ;\nqed : @y;"

-- The kernel text front end resolves `@s1` to the constraint `2` of the specification, and does
-- not see it in the transitivity proof.
#guard checkOPB trivOPB specKernel == some .noClaim
#guard checkOPB trivOPB (specKernel.replace "qed : @x;\nqed;\nend;\nreflexivity"
  "qed : @s1;\nqed;\nend;\nreflexivity") == none
#guard checkOPB trivOPB (specKernel.replace "proofgoal @s1" "proofgoal 2") == some .noClaim
#guard checkOPB trivOPB (specKernel.replace "proofgoal @s1" "proofgoal 1") == none

end CslibFrontierTests.Logics.Propositional.VeriPBLabels
end
