/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CNF.DenseRenaming
import CslibFrontier.Logics.Propositional.CNF.Dimacs
import CslibFrontier.Logics.Propositional.CNF.LRATFast
import CslibFrontier.Logics.Propositional.CNF.LRATFile
import CslibFrontier.Logics.Propositional.CNF.LRATKernel
import CslibFrontier.Logics.Propositional.CNF.LRATRelabel
import CslibFrontier.Logics.Propositional.CNF.LRATTrim
import CslibFrontier.Logics.Propositional.CNF.XorCNF
import CslibFrontier.Logics.Propositional.Pigeonhole
meta import CslibFrontier.Logics.Propositional.CNF.DenseRenaming
meta import CslibFrontier.Logics.Propositional.CNF.Dimacs
meta import CslibFrontier.Logics.Propositional.CNF.LRATFast
meta import CslibFrontier.Logics.Propositional.CNF.LRATFile
meta import CslibFrontier.Logics.Propositional.CNF.LRATTrim
meta import CslibFrontier.Logics.Propositional.Pigeonhole
meta import CslibFrontierTests.Logics.Propositional.CNF.LRAT

/-! # Tests for CNF DIMACS, renaming, LRAT checkers, and XorCNF -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/CNF/LRATFast.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CNF.LRATFast

open Cslib.Logic.PL Std.Tactic.BVDecide
open CslibFrontierTests.Logics.Propositional.CNF.LRAT (php phpCert)

/-- info: true -/
#guard_msgs in
#eval php.checkLRATFast phpCert

/-- Every clause over two variables, as in the tests of `CNF.checkLRUP`. -/
private abbrev φ : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- The refutation: the unit clause `a`, then the empty clause. -/
private abbrev cert : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]

#guard φ.checkLRATFast cert

-- A repeated literal counts once.
#guard CNF.checkLRATFast [[(0, true), (0, true)], [(0, false)]] #[.addEmpty 3 #[1, 2]]

-- The steps after an accepted empty-clause step are not read.
#guard φ.checkLRATFast (cert ++ #[.addRat 7 #[1] (0, true) #[] #[]])

/-! Each failing case of the tests of `CNF.checkLRUP` is rejected. -/

-- Hints that do not propagate to a conflict.
#guard !φ.checkLRATFast #[.addEmpty 5 #[3, 4]]

-- A certificate that does not reach an empty-clause step.
#guard !φ.checkLRATFast #[.addRup 5 #[1] #[1, 2]]

-- A RAT step on `a` whose candidates `¬a ∨ b` and `¬a ∨ ¬b` have no RAT hints.
#guard !φ.checkLRATFast #[.addRat 5 #[1] (0, true) #[] #[], .addEmpty 6 #[5, 3, 4]]

-- A hint naming a deleted clause.
#guard !φ.checkLRATFast #[.del #[1], .addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]

-- A hint naming no clause.
#guard !φ.checkLRATFast #[.addEmpty 5 #[9]]

-- A RUP step whose hint leaves two literals open.
#guard !φ.checkLRATFast #[.addRup 5 #[1] #[3], .addEmpty 6 #[5, 3, 4]]

/-! Each step starts from an empty assignment. -/

/-- The satisfiable formula `a ∨ b`, `a ∨ ¬b`, `¬b`. -/
private abbrev ψ : CNF ℕ := [[(0, true), (1, true)], [(0, true), (1, false)], [(1, false)]]

/-- Clause `4`, `a`, is a RUP clause: from `¬a`, clause `1` forces `b`, which falsifies clause `2`.
Without a reset, `b` would still be true in the next step and falsify clause `3`. -/
private abbrev staleUnit : Array LRAT.IntAction :=
  #[.addRup 4 #[1] #[1, 2], .addEmpty 5 #[3]]

example : ψ.checkLRUP staleUnit = false := by decide

#guard !ψ.checkLRATFast staleUnit

/-- The satisfiable formula `a ∨ b`, `a ∨ ¬b`. -/
private abbrev χ : CNF ℕ := [[(0, true), (1, true)], [(0, true), (1, false)]]

/-- Clause `3`, `a`, is a RUP clause as above. Without a reset, `¬a` would still be true in the
next step, so that clause `1` forces `b` and clause `2` is false. -/
private abbrev staleNegation : Array LRAT.IntAction :=
  #[.addRup 3 #[1] #[1, 2], .addEmpty 4 #[1, 2]]

example : χ.checkLRUP staleNegation = false := by decide

#guard !χ.checkLRATFast staleNegation

/-! Edge cases of the reference checker. -/

/-- The clause `a ∨ ¬a` is added with hint `1`: both `¬a` and `a` are assumed, so the clause `a`
has no literal left, and the step is accepted. -/
private abbrev tautology : Array LRAT.IntAction :=
  #[.addRup 3 #[1, -1] #[1], .addEmpty 4 #[1, 2]]

example : CNF.checkLRUP [[(0, true)], [(0, false)]] tautology = true := by decide

#guard CNF.checkLRATFast [[(0, true)], [(0, false)]] tautology

/-- Clause `1`, `a ∨ b`, is replaced by the unit clause `a` under the same number, a RUP clause
as in `cert`. The empty clause then uses the new clause `1`, where the old one would leave two
literals open. -/
private abbrev reuse : Array LRAT.IntAction :=
  #[.addRup 1 #[1] #[1, 2], .addEmpty 5 #[1, 3, 4]]

example : φ.checkLRUP reuse = true := by decide

#guard φ.checkLRATFast reuse

-- Deleting an absent clause number does nothing.
example : φ.checkLRUP (#[.del #[7, 1000]] ++ cert) = true := by decide

#guard φ.checkLRATFast (#[.del #[7, 1000]] ++ cert)

end CslibFrontierTests.Logics.Propositional.CNF.LRATFast
end

/-! ## Logics/Propositional/CNF/LRATKernel.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CNF.LRATKernel

open Cslib.Logic.PL Std.Tactic.BVDecide
open CslibFrontierTests.Logics.Propositional.CNF.LRAT (php phpCert)

example : php.checkLRATKernel phpCert = true := by decide +kernel

example : ¬ php.Satisfiable :=
  CNF.not_satisfiable_of_checkLRATRat (cert := phpCert)
    ((CNF.checkLRATKernel_eq_checkLRATRat _ _).symm.trans (by decide +kernel))

/-- Every clause over two variables, as in the tests of `CNF.checkLRUP`. -/
private abbrev φ : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- The refutation: the unit clause `a`, then the empty clause. -/
private abbrev cert : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]

example : φ.checkLRATKernel cert = true := by decide +kernel

-- A repeated literal counts once.
example : CNF.checkLRATKernel [[(0, true), (0, true)], [(0, false)]] #[.addEmpty 3 #[1, 2]] =
    true := by
  decide +kernel

-- The steps after an accepted empty-clause step are not read.
example : φ.checkLRATKernel (cert ++ #[.addRat 7 #[1] (0, true) #[] #[]]) = true := by
  decide +kernel

/-! Each failing case of the tests of `CNF.checkLRUP` is rejected. -/

-- Hints that do not propagate to a conflict.
example : φ.checkLRATKernel #[.addEmpty 5 #[3, 4]] = false := by decide +kernel

-- A certificate that does not reach an empty-clause step.
example : φ.checkLRATKernel #[.addRup 5 #[1] #[1, 2]] = false := by decide +kernel

-- A RAT step on `a` whose candidates `¬a ∨ b` and `¬a ∨ ¬b` have no RAT hints.
example : φ.checkLRATKernel #[.addRat 5 #[1] (0, true) #[] #[], .addEmpty 6 #[5, 3, 4]] =
    false := by
  decide +kernel

-- A hint naming a deleted clause.
example : φ.checkLRATKernel #[.del #[1], .addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]] =
    false := by
  decide +kernel

-- A hint naming no clause.
example : φ.checkLRATKernel #[.addEmpty 5 #[9]] = false := by decide +kernel

-- A RUP step whose hint leaves two literals open.
example : φ.checkLRATKernel #[.addRup 5 #[1] #[3], .addEmpty 6 #[5, 3, 4]] = false := by
  decide +kernel

/-! Each step starts from an empty trail. -/

-- From `¬a`, clause `1` of `a ∨ b`, `a ∨ ¬b`, `¬b` forces `b`, which falsifies clause `2`. The
-- formula is satisfiable: `b` must not stay true in the next step and falsify clause `3`.
example : CNF.checkLRATKernel [[(0, true), (1, true)], [(0, true), (1, false)], [(1, false)]]
    #[.addRup 4 #[1] #[1, 2], .addEmpty 5 #[3]] = false := by
  decide +kernel

-- As above on `a ∨ b`, `a ∨ ¬b`: `¬a` must not stay true in the next step.
example : CNF.checkLRATKernel [[(0, true), (1, true)], [(0, true), (1, false)]]
    #[.addRup 3 #[1] #[1, 2], .addEmpty 4 #[1, 2]] = false := by
  decide +kernel

/-! Edge cases of the reference checker. -/

-- The clause `a ∨ ¬a` assumes both `¬a` and `a`, so the clause `a` has no literal left.
example : CNF.checkLRATKernel [[(0, true)], [(0, false)]]
    #[.addRup 3 #[1, -1] #[1], .addEmpty 4 #[1, 2]] = true := by
  decide +kernel

-- Reusing the number `1` shadows the clause `a ∨ b` by the unit clause `a`.
example : φ.checkLRATKernel #[.addRup 1 #[1] #[1, 2], .addEmpty 5 #[1, 3, 4]] = true := by
  decide +kernel

-- Deleting an absent clause number does nothing.
example : φ.checkLRATKernel (#[.del #[7, 1000]] ++ cert) = true := by decide +kernel

/-! Large clause numbers and variables. -/

-- Clause numbers far from the formula's, and a deletion of one of them.
example : φ.checkLRATKernel #[.addRup 1000000 #[1] #[1, 2], .addRup 65536 #[1] #[1, 2],
    .del #[1000000], .addEmpty 1000001 #[65536, 3, 4]] = true := by
  decide +kernel

example : φ.checkLRATKernel #[.addRup 1000000 #[1] #[1, 2], .del #[1000000],
    .addEmpty 1000001 #[1000000, 3, 4]] = false := by
  decide +kernel

-- The variable `999`, at bits `1998` and `1999` of the trail.
example : CNF.checkLRATKernel [[(999, true), (0, true)], [(999, false), (0, true)], [(0, false)]]
    #[.addEmpty 4 #[3, 1, 2]] = true := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.CNF.LRATKernel
end

/-! ## Logics/Propositional/CNF/LRATTrim.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CNF.LRATTrim

open Cslib.Logic.PL Std.Tactic.BVDecide
open CslibFrontierTests.Logics.Propositional.CNF.LRAT (php phpCert)

#guard php.checkLRUP (CNF.renumberCert php.length (CNF.trimCert phpCert))

/-- Every clause over two variables, as in the tests of `CNF.checkLRUP`. -/
private abbrev φ : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- A refutation with an unused step `7`, a deletion, and the steps after the empty clause. -/
private abbrev cert : Array LRAT.IntAction :=
  #[.addRup 7 #[2] #[1, 3], .addRup 9 #[1] #[1, 2], .del #[7], .addEmpty 10 #[9, 3, 4],
    .addRup 11 #[2] #[1, 3]]

#guard φ.checkLRUP cert

-- The unused step, the deletion and the steps after the empty clause are dropped.
#guard CNF.trimCert cert == #[.addRup 9 #[1] #[1, 2], .addEmpty 10 #[9, 3, 4]]

-- The added clauses are numbered after the four clauses of the formula.
#guard CNF.renumberCert φ.length (CNF.trimCert cert) ==
  #[.addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]

/-- The number `9` is used for `¬a`, which is deleted, and then for `a`, which the empty clause
uses. -/
private abbrev reuseDeleted : Array LRAT.IntAction :=
  #[.addRup 9 #[-1] #[3, 4], .del #[9], .addRup 9 #[1] #[1, 2], .addEmpty 10 #[9, 3, 4]]

#guard φ.checkLRUP reuseDeleted
#guard φ.checkLRUP (CNF.trimCert reuseDeleted)
#guard φ.checkLRUP (CNF.renumberCert φ.length (CNF.trimCert reuseDeleted))

/-- Clause `1` of the formula is replaced by `a` under the same number, as in the tests of
`CNF.checkLRUP`; the hint `1` of the step adding it names the clause of the formula. -/
private abbrev reuseFormula : Array LRAT.IntAction :=
  #[.addRup 1 #[1] #[1, 2], .addEmpty 5 #[1, 3, 4]]

#guard φ.checkLRUP reuseFormula
#guard CNF.renumberCert φ.length (CNF.trimCert reuseFormula) ==
  #[.addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]
#guard φ.checkLRUP (CNF.renumberCert φ.length (CNF.trimCert reuseFormula))

/-- A deletion of the absent number `5` before the refutation. -/
private abbrev deleteAbsent : Array LRAT.IntAction :=
  #[.addRup 9 #[1] #[1, 2], .del #[5], .addEmpty 10 #[9, 3, 4]]

#guard φ.checkLRUP deleteAbsent
#guard φ.checkLRUP (CNF.renumberCert φ.length deleteAbsent)

-- Renumbering the deletion along with the clauses would delete the clause numbered `5`.
#guard !φ.checkLRUP #[.addRup 5 #[1] #[1, 2], .del #[5], .addEmpty 6 #[5, 3, 4]]

end CslibFrontierTests.Logics.Propositional.CNF.LRATTrim
end

/-! ## Logics/Propositional/CNF/LRATFile.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CNF.LRATFile

open Cslib.Logic.PL

/-- Every clause over two variables, in DIMACS. -/
private def cnf : String :=
  CNF.toDIMACS [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- The refutation through the fresh variable `3`, as a text LRAT file. -/
private def proof : String := "5 3 0 0\n6 -3 1 0 -5 1 2 0\n7 1 0 6 5 0\n8 0 7 3 4 0\n"

#guard CNF.checkDIMACSLRAT cnf proof.toUTF8 matches .ok ()

-- The same proof without its empty-clause step.
#guard CNF.checkDIMACSLRAT cnf "5 3 0 0\n6 -3 1 0 -5 1 2 0\n7 1 0 6 5 0\n".toUTF8 matches .error _

-- A proof that does not parse.
#guard CNF.checkDIMACSLRAT cnf "5 3 x 0\n".toUTF8 matches .error _

-- A header announcing more clauses than the file has.
#guard CNF.checkDIMACSLRAT "p cnf 2 5\n1 0\n" proof.toUTF8 matches .error _

end CslibFrontierTests.Logics.Propositional.CNF.LRATFile
end

/-! ## Logics/Propositional/CNF/DenseRenaming.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CNF.DenseRenaming

open Cslib.Logic.PL
open Std.Tactic.BVDecide (LRAT.IntAction)

#guard (CNF.denseRenaming [[], [((1000000000 : ℕ), true)]]).size == 1
#guard (CNF.denseRenaming [[], [((1000000000 : ℕ), true)]]).toDense 1000000000 == 0
#guard (CNF.denseRenaming [[], [((1000000000 : ℕ), true)]]).fromDense 0 == 1000000000

private abbrev ψ : CNF ℕ := [[(7, true)], [(7, false), (3, true)]]

#guard (ψ.relabel (CNF.denseRenaming ψ).toDense) == [[(0, true)], [(0, false), (1, true)]]
#guard ((ψ.relabel (CNF.denseRenaming ψ).toDense).relabel (CNF.denseRenaming ψ).fromDense) == ψ

private abbrev contra : CNF ℕ := [[(5, true)], [(5, false)]]

private abbrev cert : Array LRAT.IntAction := #[.addEmpty 3 #[1, 2]]

example : contra.checkLRUP cert = true := by decide

-- The LRUP checker accepts the certificate renamed along the injective map `v ↦ v + 2`.
example : (contra.relabel (· + 2)).checkLRUP (cert.map (relabelAction (· + 2))) = true := by
  rw [CNF.checkLRUP_relabel (fun _ _ h => by simpa using h)]
  decide

end CslibFrontierTests.Logics.Propositional.CNF.DenseRenaming
end

/-! ## Logics/Propositional/CNF/Dimacs.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CNF.Dimacs

open Cslib.Logic.PL

-- Comments, a clause across two lines, and the SATLIB ending.
#guard CNF.ofDIMACS "c a comment\np cnf 3 2\n 1 -3 0\n2\n3 -1 0\n%\n0\n" =
  .ok [[(0, true), (2, false)], [(1, true), (2, true), (0, false)]]

/-- PHP(4, 3) with the variable of pigeon `i` in hole `j` as `3 * i + j`. -/
private def php43 : CNF ℕ := (CNF.pigeonhole 4 3).relabel fun x => 3 * x.1.val + x.2.val

-- Reading what is written gives the formula back.
#guard CNF.ofDIMACS php43.toDIMACS = .ok php43

#guard CNF.ofDIMACS (CNF.toDIMACS [[(0, true), (0, true)], [], [(4, false)]]) =
  .ok [[(0, true), (0, true)], [], [(4, false)]]

-- Windows line endings.
#guard CNF.ofDIMACS "p cnf 2 1\r\n1 -2 0\r\n" = .ok [[(0, true), (1, false)]]

-- The written text: the header gives one more variable than the greatest, and the number of
-- clauses.
#guard CNF.toDIMACS [[(0, true), (2, false)], []] = "p cnf 3 2\n1 -3 0\n0\n"
#guard CNF.toDIMACS [] = "p cnf 0 0\n"

#guard (CNF.toDIMACS [[(0, true), (2, false)]]).startsWith "p cnf 3 1\n"

-- Digit separators, as `String.toNat?` and `String.toInt?` read them: in the header and in a
-- clause.
#guard CNF.ofDIMACS "p cnf 1_0 1\n10 0\n" = .ok [[(9, true)]]
#guard CNF.ofDIMACS "p cnf 10 1\n-1_0 0\n" = .ok [[(9, false)]]
example : Dimacs.header? [['p'], ['c', 'n', 'f'], ['1', '_', '0'], ['1']] = some (10, 1) := by
  decide
example : Dimacs.intOfChars? ['-', '1', '_', '0'] = some (-10) := by decide

-- The number readers agree with `String.toNat?` and `String.toInt?`.
#guard ["0", "7", "007", "10", "1_0", "1_000_000", "", "_", "_1", "1_", "1__0", "-1", "+1",
  "1a", "-", "-0_1", "-_1", "--1", "1-"].all fun t =>
    Dimacs.natOfChars? t.toList == t.toNat? && Dimacs.intOfChars? t.toList == t.toInt?

-- Malformed files.
#guard (CNF.ofDIMACS "1 2 0\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 2 1\n1 3 0\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 2 2\n1 2 0\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 2 1\n1 2\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 2 1\n1 x 0\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 2\n1 2 0\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 10_ 1\n1 0\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 10 1\n-_1 0\n").toOption.isNone
#guard (CNF.ofDIMACS "p cnf 10 1\n1__0 0\n").toOption.isNone

end CslibFrontierTests.Logics.Propositional.CNF.Dimacs
end

/-! ## Logics/Propositional/CNF/XorCNF.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CNF.XorCNF

open Finset Cslib.Logic.PL

/-- A single 3-variable parity equation `x₀ ⊕ x₁ ⊕ x₂ = true` expands to 4 clauses of length 3,
is satisfied by `x = (· = 0)` (odd weight `1`), and is falsified by `x = (· ≠ 2)`
(even weight `2`). -/
example :
    let H : Fin 1 → Finset (Fin 3) := fun _ => {0, 1, 2}
    let b : Fin 1 → Bool := fun _ => true
    let aSat : Fin 3 → Bool := fun i => decide (i = 0)
    let aUnsat : Fin 3 → Bool := fun i => decide (i ≠ 2)
    (xorCNF H b).length = 4 ∧
      (∀ c ∈ xorCNF H b, c.length = 3) ∧
      (xorCNF H b).eval aSat = true ∧
      (xorCNF H b).eval aUnsat = false := by
  intro H b aSat aUnsat
  have hk : ∀ e : Fin 1, #(H e) = 3 := fun _ => rfl
  refine ⟨length_xorCNF_eq_four_mul hk b, fun c hc => length_of_mem_xorCNF hk b hc, ?_, ?_⟩
  · rw [CNF.eval_eq_true_iff]
    intro c hc
    simp only [xorCNF, List.mem_flatMap, List.mem_finRange, true_and] at hc
    obtain ⟨e, he⟩ := hc
    exact (CNF.eval_eq_true_iff aSat _).1
      ((CNF.eval_parityOnEq_eq_true_iff (H e) (b e) aSat).2 (by decide)) c he
  · rw [Bool.eq_false_iff]
    intro heval
    have h0 := (CNF.eval_parityOnEq_eq_true_iff (H 0) (b 0) aUnsat).1 <|
      (CNF.eval_eq_true_iff aUnsat _).2 fun c hc =>
        (CNF.eval_eq_true_iff aUnsat _).1 heval c
          (List.mem_flatMap.2 ⟨0, List.mem_finRange 0, hc⟩)
    exact absurd h0 (by decide)

/-- Two copies of `{0, 1, 2}` with opposite parities (`false` vs `true`) yield an unsatisfiable
8-clause 3-CNF. -/
example :
    let H : Fin 2 → Finset (Fin 3) := fun _ => {0, 1, 2}
    let b : Fin 2 → Bool := fun e => decide (e = 1)
    (xorCNF H b).length = 8 ∧ ¬ (xorCNF H b).Satisfiable := by
  intro H b
  refine ⟨length_xorCNF_eq_four_mul (fun _ => rfl) b, fun ⟨a, ha⟩ => ?_⟩
  have hmem (e : Fin 2) : (CNF.parityOnEq (H e) (b e)).eval a = true :=
    (CNF.eval_eq_true_iff a _).2 fun c hc =>
      (CNF.eval_eq_true_iff a _).1 ha c (List.mem_flatMap.2 ⟨e, List.mem_finRange e, hc⟩)
  have h0 := (CNF.eval_parityOnEq_eq_true_iff (H 0) (b 0) a).1 (hmem 0)
  have h1 := (CNF.eval_parityOnEq_eq_true_iff (H 1) (b 1) a).1 (hmem 1)
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- General `CNF.length_parityOnEq`: a 1-variable parity constraint expands to `1` clause and a
4-variable parity constraint expands to `8` clauses. -/
example :
    (CNF.parityOnEq ({0} : Finset (Fin 4)) false).length = 1 ∧
      (CNF.parityOnEq ({0, 1, 2, 3} : Finset (Fin 4)) true).length = 8 :=
  ⟨CNF.length_parityOnEq (by decide) false, CNF.length_parityOnEq (by decide) true⟩

end CslibFrontierTests.Logics.Propositional.CNF.XorCNF
end
