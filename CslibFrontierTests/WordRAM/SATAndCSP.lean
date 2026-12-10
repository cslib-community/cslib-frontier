/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

-- module: exempt (executable #guard interpreter checks)
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.DPLL.Refutation
import CslibFrontier.Algorithms.WordRAM.LRAT.Checker
import CslibFrontier.Algorithms.WordRAM.PPSZ.Amplify
import CslibFrontier.Algorithms.WordRAM.PPSZ.Implied
import CslibFrontier.Algorithms.WordRAM.PPSZ.Round
import CslibFrontier.Algorithms.WordRAM.PPZ.Amplify
import CslibFrontier.Algorithms.WordRAM.PPZ.Forced
import CslibFrontier.Algorithms.WordRAM.PPZ.Round
import CslibFrontier.Algorithms.WordRAM.Schoening.Amplify
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.General
import CslibFrontier.Computability.Complexity.FineGrained.PPZ.LazyOrder

set_option linter.hashCommand false
/-! ## WordRAMDPLL -/

section WordRAMDPLLSection

/-! An ordinary-module client of the DPLL solver on the word RAM: the encoding of small formulas,
runs of the exported compiled program that return the solver's answer and model, and the exported
cost theorem `program_spec` at word size `64`; then the variant that writes its search tree. -/



namespace CslibFrontierTests.WordRAMDPLL

open Cslib.WordRAM Cslib.Logic.PL Cslib.Algorithms.WordRAM.DPLL

/-- Every clause over two variables: unsatisfiable. -/
def full : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- `x2 ∨ x0`, `¬x0`: satisfiable, with `x0` false and `x2` true. -/
def unitFirst : CNF ℕ := [[(2, true), (0, true)], [(0, false)]]

-- The input: the bound `N = 3`, then each clause as its length and the codes `2 v + b`.
example : encode 3 unitFirst = [3, 2, 5, 1, 1, 0] := rfl

/-- Run the compiled solver at word size `64` and read its output list. -/
def runList (p : Program .standard 32) : ℕ → State 32 → Option (List ℕ × ℕ)
  | 0, _ => none
  | fuel + 1, s =>
    match step 64 p s with
    | .next t => (runList p fuel t).map fun ln => (ln.1, ln.2 + 1)
    | .halt v => some (outputList s.data.mem v, 1)
    | .fault => none

/-- The solver on `encode N φ` with a generous instruction budget. -/
def runSolver (N : ℕ) (φ : CNF ℕ) : Option (List ℕ × ℕ) :=
  runList program 100000 (State.init (encode N φ))

-- An unsatisfiable formula gives `[0]`, the output of `solve`, in `1587` instructions.
#guard runSolver 2 full == some ([0], 1587)

#guard answerWords 2 full == [0]

-- A satisfiable formula gives `1` and the solver's model on the variables below `N`.
#guard (runSolver 3 unitFirst).map Prod.fst == some [1, 0, 0, 1]

#guard answerWords 3 unitFirst == [1, 0, 0, 1]

/-- `x0 ∨ x1 ∨ ¬x0`: without a unit clause, the search branches on the variable that occurs
first. -/
def firstOccurrence : CNF ℕ := [[(0, true), (1, true), (0, false)]]

#guard (runSolver 2 firstOccurrence).map Prod.fst == some [1, 1, 0]

#guard answerWords 2 firstOccurrence == [1, 1, 0]

-- The empty formula: the model with every variable false.
#guard (runSolver 2 []).map Prod.fst == some [1, 0, 0]

-- The empty clause is falsified at once.
#guard (runSolver 1 [[]]).map Prod.fst == some [0]

-- `program_spec` bounds the count by `2 ^ 3 · (37 · 13 + 62) + 10 · 2 + 14 = 4378`.

example : (encode 2 full).length = 13 ∧ Cslib.Algorithms.Lean.DPLL.depth full = 2 := by decide

-- The hypothesis of `program_spec` holds at word size `64`, so the solver returns the output of
-- `solve` within the bound.
example : ∃ n ≤ 2 ^ (Cslib.Algorithms.Lean.DPLL.depth full + 1) * (37 * (encode 2 full).length +
      62) + 10 * 2 + 14,
    ExecutesList 64 program (State.init (encode 2 full)) (answerWords 2 full) n :=
  program_spec 2 full (by decide) (w := 64) (by decide)

/-! ### The variant writing the search tree -/

/-- The variant on `encode N φ` with a generous instruction budget. -/
def runSolverLog (N : ℕ) (φ : CNF ℕ) : Option (List ℕ × ℕ) :=
  runList programLog 100000 (State.init (encode N φ))

-- On `full`, the clauses start at addresses `2, 5, 8, 11` and the literal array at `T = 14`. The
-- search branches on `x0` (cell `14 + 1`), propagates `x1` (cell `14 + 3`), which falsifies the
-- clause at `11`, and its negation, which falsifies the clause at `8`; then on `¬x0` it
-- propagates `x1` again, falsifying the clauses at `5` and at `2`. The output is `0` followed by
-- these words in preorder.
#guard (runSolverLog 2 full).map Prod.fst == some [0, 15, 17, 11, 8, 17, 5, 2]

#guard refutationWords 2 full == [0, 15, 17, 11, 8, 17, 5, 2]

-- The words read back to a tree with four leaves, and nothing is left over.
#guard (decodeTree full 7 [15, 17, 11, 8, 17, 5, 2]).map (fun r => (r.1.leafCount, r.2)) ==
  some (4, [])

-- On a satisfiable formula the variant returns the model, as the solver does.
#guard (runSolverLog 3 unitFirst).map Prod.fst == some [1, 0, 0, 1]

#guard refutationWords 3 unitFirst == answerWords 3 unitFirst

-- The search tree of `full` has four leaves, so every run takes at least four instructions.
example : (Cslib.Algorithms.Lean.DPLL.searchTree full 2 []).leafCount = 4 := by decide

/-- The numbering `(i, j) ↦ 2 i + j` of the variables of `PHP^3_2`. -/
def number (p : Fin 3 × Fin 2) : ℕ := 2 * (p.1 : ℕ) + p.2

theorem number_injective : Function.Injective number := fun p q h => by
  have := p.2.isLt
  have := q.2.isLt
  simp only [number] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

-- The hypotheses of `programLog_pigeonhole` hold for `PHP^3_2` numbered by `number`, with `N = 6`
-- at word size `64`.
example : (∃ k ≤ 301 * 2 ^ 6 * (encode 6 ((CNF.pigeonhole 3 2).relabel number)).length,
        ExecutesList 64 programLog (State.init (encode 6 ((CNF.pigeonhole 3 2).relabel number)))
          (refutationWords 6 ((CNF.pigeonhole 3 2).relabel number)) k) ∧
      ∀ v k, Executes 64 programLog (State.init (encode 6 ((CNF.pigeonhole 3 2).relabel number)))
        v k → (2 / 2 + 1) ^ (2 / 2) ≤ k :=
  programLog_pigeonhole number_injective (by decide) 6 (by decide) (w := 64) (by decide)

end CslibFrontierTests.WordRAMDPLL

end WordRAMDPLLSection

/-! ## WordRAMLRAT -/

section WordRAMLRATSection

/-! The LRAT checker on the word RAM: the encoding of a small formula and certificate, runs of the
compiled program that accept a certificate and reject others, the quantities of the coarser bound
of `program_spec_dbWidth`, and the hypothesis of both bounds at word size `64`, also on a
certificate of width `0`. -/


namespace CslibFrontierTests.WordRAMLRAT

open Cslib.WordRAM Cslib.Logic.PL Std.Tactic.BVDecide Cslib.Algorithms.WordRAM.LRAT

/-- Every clause over two variables. -/
def φ : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- The refutation: the unit clause `a`, then the empty clause. -/
def cert : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]

-- The input: the number of clauses, each clause as its length and the codes `2 v + b`, then the
-- steps: `1, 5, [1, 1], [2, 1, 2]` adds clause `5` = `a` with hints `1, 2`, and `0, [3, 5, 3, 4]`
-- is the empty clause with hints `5, 3, 4`.
example : encode φ cert =
    [4, 2, 1, 3, 2, 1, 2, 2, 0, 3, 2, 0, 2, 1, 5, 1, 1, 2, 1, 2, 0, 3, 5, 3, 4] := rfl

example : φ.checkLRUP cert = true := by decide

/-- The compiled checker at word size `64` with a generous instruction budget. -/
def runChecker (ψ : CNF ℕ) (c : Array LRAT.IntAction) : Option (ℕ × ℕ) :=
  run 64 program 100000 (State.init (encode ψ c))

-- The checker accepts the certificate in `324` instructions; `program_spec` bounds the count by
-- `60 · 25 + 20 · 9 + 21 = 1701`, where `9` is the total length of the hinted clauses.
#guard runChecker φ cert == some (1, 324)

example : certWork φ cert = 9 := by decide

-- The quantities of `program_spec_dbWidth`: the longest clause of the database has length `2`, the
-- formula is encoded by `12` words, and the certificate has `5` hints and is encoded by `12` words,
-- so `certWork φ cert = 9 ≤ 5 · 2` and the coarser bound is `80 · (12 + 12 · 2) + 81 = 2961`.
example : dbWidth φ cert = 2 := by decide

example : CNF.lrupHintCount cert.toList = 5 := by decide

example : (φ.flatMap Cslib.Algorithms.WordRAM.ClauseCode.encodeClause).length = 12 := by decide

example : (stepWords cert.toList).length = 12 := by decide

-- An added clause can be the widest: the RUP step adds a clause of length `3`.
example : dbWidth [[(0, true)]] #[.addRup 2 #[1, 2, 3] #[], .addEmpty 3 #[]] = 3 := by decide

-- Hints that do not propagate to a conflict are rejected.
#guard runChecker φ #[.addEmpty 5 #[3, 4]] == some (0, 121)

-- A certificate must reach an empty-clause step.
#guard (runChecker φ #[.addRup 5 #[1] #[1, 2]]).map Prod.fst == some 0

-- RAT steps are rejected.
#guard (runChecker φ #[.addRat 5 #[1] (0, true) #[] #[], .addEmpty 6 #[5, 3, 4]]).map Prod.fst ==
  some 0

-- A hint naming a deleted clause is rejected.
#guard (runChecker φ #[.addRup 5 #[1] #[1, 2], .del #[5], .addEmpty 6 #[5, 3, 4]]).map
  Prod.fst == some 0

-- A repeated literal counts once: `a ∨ a` forces `a`, which falsifies `¬a`.
#guard (runChecker [[(0, true), (0, true)], [(0, false)]] #[.addEmpty 3 #[1, 2]]).map Prod.fst ==
  some 1

-- The hypothesis of `program_spec` holds at word size `64`, so the checker halts with the answer
-- of `checkLRUP` within the bound.
example : ∃ n ≤ 60 * (encode φ cert).length + 20 * certWork φ cert + 21,
    Executes 64 program (State.init (encode φ cert)) 1 n :=
  program_spec φ cert (w := 64) (by decide)

-- The coarser bound at word size `64`.
example : ∃ n ≤ 2961, Executes 64 program (State.init (encode φ cert)) 1 n := by
  obtain ⟨n, hn, he⟩ := program_spec_dbWidth φ cert (w := 64) (by decide)
  exact ⟨n, hn.trans_eq (by decide), he⟩

/-- A certificate of width `0`: `100` deletions over the empty formula, encoded by `300` words. -/
def dels : Array LRAT.IntAction := Array.replicate 100 (.del #[1])

example : dbWidth [] dels = 0 := by decide +kernel

example : (stepWords dels.toList).length = 300 := by decide +kernel

-- The checker reads every deletion before rejecting the certificate, which never reaches an
-- empty-clause step: the run grows with the certificate although no clause is ever read.
#guard runChecker [] dels == some (0, 2118)

-- The coarser bound still charges every step at width `0`: `80 · (0 + 300 · max 1 0) + 81 = 24081`.
example : ∃ n ≤ 24081, Executes 64 program (State.init (encode [] dels)) 0 n := by
  obtain ⟨n, hn, he⟩ := program_spec_dbWidth [] dels (w := 64) (by decide +kernel)
  exact ⟨n, hn.trans_eq (by decide +kernel), he⟩

end CslibFrontierTests.WordRAMLRAT

end WordRAMLRATSection

/-! ## WordRAMPPZ -/

section WordRAMPPZSection

/-! PPZ on the word RAM: concrete runs of the forced-value scan and of the satisfaction check on a
small 3-CNF, checked against `Cslib.Complexity.PPZ.forced` and `CNF.eval`, the lazy form of a round
on no variables, the round program's specification at word size `8`, and the amplified algorithm:
its count of rounds computed on the machine, and its specification and failure bound on the same
formula. -/

namespace CslibFrontierTests.WordRAMPPZ

open Cslib.WordRAM Cslib.Logic.PL Cslib.Complexity.PPZ Cslib.Algorithms.WordRAM.PPZ

/-- `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁ ∨ x₂)`. -/
def φ : CNF (Fin 3) := [[(0, true), (1, true)], [(0, false), (1, true), (2, true)]]

/-- The partial assignment `x₀ = false`, with `x₁` and `x₂` unset. -/
def τ : Fin 3 → Option Bool := ![some false, none, none]

-- Under `τ`, the first clause is a unit clause on `x₁`; the second is satisfied by `¬x₀`.
example : forced φ τ 1 = some true := by decide
example : forced φ τ 2 = none := by decide

/-- The clauses of `φ` at addresses `2, …, 8`, the partial assignment `τ` at `9, 10, 11`, and the
variable `x` in `xReg`. -/
def forcedInput (x : ℕ) : Data 32 where
  regs i := if i = Reg.one then 1 else if i = Reg.two then 2 else if i = Reg.cBeg then 2
    else if i = Reg.cEnd then 9 else if i = Reg.tBase then 9 else if i = Reg.xReg then x else 0
  mem a := if a = 9 then 0 else if a = 10 ∨ a = 11 then 2
    else (Cslib.Algorithms.WordRAM.Schoening.encode φ).getD (a - 1) 0

-- The scan stores `optCode (forced φ τ x)`: `1` (forced true) for `x₁`, `2` (unforced) for `x₂`.
example : ((forcedCode.eval 16 8 (forcedInput 1)).map fun z => z.1.regs Reg.res) =
    some (optCode (forced φ τ 1)) := by
  decide

example : ((forcedCode.eval 16 8 (forcedInput 2)).map fun z => z.1.regs Reg.res) =
    some (optCode (forced φ τ 2)) := by
  decide

-- A round on no variables changes nothing.
example (O : (Fin 3 → Option Bool) → Fin 3 → Option Bool) (g : Fin 0 → Fin 3) :
    roundOn O g τ = PMF.pure τ :=
  roundOn_zero O g τ

/-- The clauses of `φ` at addresses `2, …, 8`, the frame of a round with `τ` at `9, 10, 11`, and
the total assignment `σ` stored there. -/
def checkInput (σ : Fin 3 → Bool) : Data 32 where
  regs i := if i = Reg.one then 1 else if i = Reg.two then 2 else if i = Reg.cBeg then 2
    else if i = Reg.cEnd then 9 else if i = Reg.tBase then 9 else if i = Reg.nReg then 3
    else if i = Reg.pBase then 12 else 0
  mem a := if 9 ≤ a ∧ a < 12 then (σ ⟨(a - 9) % 3, Nat.mod_lt _ (by omega)⟩).toNat
    else (Cslib.Algorithms.WordRAM.Schoening.encode φ).getD (a - 1) 0

-- `x₀ = false, x₁ = true, x₂ = false` satisfies `φ`; `x₀ = true, x₁ = x₂ = false` falsifies its
-- second clause. The check outputs whether the stored assignment satisfies `φ`.
example : φ.eval ![false, true, false] = true := by decide
example : φ.eval ![true, false, false] = false := by decide

example : ((roundCheck.eval 16 8 (checkInput ![false, true, false])).map
    fun z => z.1.regs Reg.out) = some 1 := by
  decide

example : ((roundCheck.eval 16 8 (checkInput ![true, false, false])).map
    fun z => z.1.regs Reg.out) = some 0 := by
  decide

-- A stored partial assignment reads back.
example : partialAssignmentAt (fun a => if a = 9 then 0 else if a = 10 then 2 else 1) 9 3 =
    ![some false, none, some true] := by
  decide

-- The round program's specification applies at word size `8` to `φ`, whose input has length `8`.
example := roundProgram_spec φ (w := 8) (by decide)

/-! ### The amplified algorithm -/

-- With `k = 3` and `n = 3` there are `2 ^ ⌈2 · 3 / 3⌉ = 4` rounds per unit of confidence.
example : ppzExp 3 3 = 2 := by decide
example : ppzRounds 3 3 5 = 20 := by decide
example : ppzDigits 3 3 5 = [0, 0, 1, 0, 1] := by decide

/-- The input `k :: c :: encode φ` with `k = 3` and `c = 5`; its length is `10`. -/
def ampInput : List ℕ := 3 :: 5 :: Cslib.Algorithms.WordRAM.Schoening.encode φ

-- The setup computes the counter `20 = 0b10100` at address `10 + 1 + 2 · 3 = 17`, low digit first.
example : ((ram[ ⟪ampSetup⟫; ⟪countSetup⟫ ].eval 16 8 (Data.init ampInput : Data 32)).map
    fun z => (z.1.regs Reg.bBase, z.1.regs Reg.bLen, (List.range 5).map fun i => z.1.mem (17 + i)))
    = some (17, 5, [0, 0, 1, 0, 1]) := by
  decide

-- The specification applies at word size `8`, and on the satisfiable `φ` the failure probability
-- is at most `e ^ (-5)`.
example := ampProgram_spec 3 5 (by decide) φ (w := 8) (by decide)

example : ((evalRand 8 ampProgram (ampTime 3 3 5 ampInput.length) (.init ampInput)).map
    RandCfg.accepts false).toReal ≤ Real.exp (-5) := by
  exact_mod_cast ampProgram_failure_le_exp (k := 3) (c := 5) (by decide)
    ⟨![false, true, false], by decide⟩ (by decide) (by decide)

end CslibFrontierTests.WordRAMPPZ

end WordRAMPPZSection

/-! ## WordRAMPPSZ -/

section WordRAMPPSZSection

/-! PPSZ on the word RAM. Its oracle: on a formula where `x₁ = true` is implied by two clauses but
not by one, the finite search `Cslib.Complexity.PPSZ.impliedTest` and the implied value
`Cslib.Complexity.PPSZ.implied`, concrete runs of `Cslib.Algorithms.WordRAM.PPSZ.impliedCode`
checked against them, the odometer on a small list of lists, and the specification of
`impliedCode` at word size `8`. Its round: concrete runs of the setup and of the oracle in the
frame the setup builds, the round program's specification at word size `8`, and the PPSZ success
bound for the program's output. The amplified algorithm: its count of rounds computed on the
machine, and its specification and failure bound on the same formula. -/

namespace CslibFrontierTests.WordRAMPPSZ

open Cslib.WordRAM Cslib.Logic.PL Cslib.Complexity.PPSZ Cslib.Algorithms.WordRAM.PPSZ
open Cslib.Algorithms.WordRAM.PPZ (optCode)

/-- `x₀ ∧ (¬x₀ ∨ x₁)`. -/
def φ : CNF (Fin 2) := [[(0, true)], [(0, false), (1, true)]]

/-- The empty partial assignment. -/
def τ : Fin 2 → Option Bool := fun _ => none

-- Two clauses imply `x₁ = true`; no single clause does, and nothing implies `x₁ = false`.
example : impliedTest φ 2 τ 1 true = true := by decide
example : impliedTest φ 1 τ 1 true = false := by decide
example : impliedTest φ 2 τ 1 false = false := by decide
example : WImplied φ 2 τ 1 true := (wImplied_iff_test _ _ _ _ _).mpr (by decide)
example : ¬WImplied φ 1 τ 1 true := fun h => absurd ((wImplied_iff_test _ _ _ _ _).mp h)
  (by decide)
example : implied φ 2 τ 1 = some true := by rw [implied_eq_test]; decide +kernel
example : implied φ 1 τ 1 = none := by rw [implied_eq_test]; decide +kernel
example : implied φ 1 τ 0 = some true := by rw [implied_eq_test]; decide +kernel

-- The odometer steps through the sections of `[[0, 1], [5, 6]]` in order, first entry fastest.
example : [[0, 1], [5, 6]].sections = [[0, 5], [1, 5], [0, 6], [1, 6]] := by decide
example : nextSection [[0, 1], [5, 6]] [1, 5] = some [0, 6] := by decide
example : nextSection [[0, 1], [5, 6]] [1, 6] = none := by decide

open Cslib.Algorithms.WordRAM.PPZ.Reg in
/-- The clauses of `φ` at addresses `2, …, 6`, the empty partial assignment at `7, 8`, the bound
`s` at `7 + 2 · 2 = 11` with zero scratch memory after it, and the variable `x` in `xReg`. -/
def input (s x : ℕ) : Data 32 where
  regs i := if i = one then 1 else if i = two then 2 else if i = cBeg then 2
    else if i = cEnd then 7 else if i = tBase then 7 else if i = nReg then 2
    else if i = xReg then x else 0
  mem a := if a = 7 ∨ a = 8 then 2 else if a = 11 then s
    else (Cslib.Algorithms.WordRAM.Schoening.encodeClauses φ).getD (a - 2) 0

/-- The register of the result. -/
abbrev resReg : Fin 32 := Cslib.Algorithms.WordRAM.PPZ.Reg.res

-- The program stores `optCode (implied φ s τ x)`: `1` for `x₁` with `s = 2`, `2` (none) with
-- `s = 1`, and `1` for `x₀` with `s = 1`; it leaves the scratch memory zero.
example : ((impliedCode.eval 16 20 (input 2 1)).map fun z => z.1.regs resReg) =
    some (optCode (implied φ 2 τ 1)) := by
  rw [implied_eq_test]; decide +kernel

example : ((impliedCode.eval 16 20 (input 1 1)).map fun z => z.1.regs resReg) =
    some (optCode (implied φ 1 τ 1)) := by
  rw [implied_eq_test]; decide +kernel

example : ((impliedCode.eval 16 20 (input 1 0)).map fun z => z.1.regs resReg) =
    some (optCode (implied φ 1 τ 0)) := by
  rw [implied_eq_test]; decide +kernel

example : ((impliedCode.eval 16 20 (input 2 1)).map fun z =>
    (List.range 4).map fun i => z.1.mem (12 + i)) = some [0, 0, 0, 0] := by
  decide +kernel

-- The specification applies at word size `8`.
example := impliedCode_spec (w := 8) φ τ 1 2 (C := 2) (Tb := 7) (input 2 1) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
  (by decide) (by decide)

/-! ### The round -/

section Round

open Cslib.Algorithms.WordRAM.PPZ.Reg

-- The input `s :: encode φ` with `s = 2` has length `7`.
example : Cslib.Algorithms.WordRAM.Schoening.encode φ = [2, 1, 1, 2, 0, 3] := rfl

-- The setup: the clauses at `[3, 8)`, the partial assignment at `8`, the order array at `10`, and
-- `s = 2` copied to `8 + 2 · 2 = 12`, in `12` instructions.
example : ((roundSetup.eval 16 8
      (Data.init (2 :: Cslib.Algorithms.WordRAM.Schoening.encode φ) : Data 32)).map fun z =>
    ([z.1.regs cBeg, z.1.regs cEnd, z.1.regs tBase, z.1.regs nReg, z.1.regs pBase, z.1.mem 12],
      z.2)) = some ([3, 8, 8, 2, 10, 2], 12) := by
  decide

-- In the frame built by the setup and the initial arrays, the oracle code finds `x₁ = true`
-- implied by two clauses, as `implied φ 2 τ 1` says, and leaves the scratch memory zero.
example : ((ram[ ⟪roundSetup⟫; iReg ← zero; ⟪Cslib.Algorithms.WordRAM.PPZ.initLoop⟫; xReg ← one;
      ⟪impliedCode⟫ ].eval 16 20
      (Data.init (2 :: Cslib.Algorithms.WordRAM.Schoening.encode φ) : Data 32)).map fun z =>
    (z.1.regs res, (List.range 4).map fun i => z.1.mem (13 + i))) =
    some (optCode (implied φ 2 τ 1), [0, 0, 0, 0]) := by
  rw [implied_eq_test]; decide +kernel

-- The round program's specification applies at word size `8` with `s = 3`.
example := roundProgram_spec 3 φ (w := 8) (by decide)

-- So the law of the assignment the program leaves is a round of PPSZ, and the PPSZ bound for
-- satisfiable 3-CNF applies: the program finds the satisfying assignment `x₀ = x₁ = true` with
-- probability at least `2 ^ (-(39 / 70) · 2)`.
example : (2 : ℝ) ^ (-(39 / 70 * 2 : ℝ)) ≤
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin 2 → Bool => φ.eval σ = true),
      (((evalRand 8 roundProgram
        (roundTime 3 2 (3 :: Cslib.Algorithms.WordRAM.Schoening.encode φ).length)
        (.init (3 :: Cslib.Algorithms.WordRAM.Schoening.encode φ))).map
          (Cslib.Algorithms.WordRAM.PPZ.cfgPartial
            ((3 :: Cslib.Algorithms.WordRAM.Schoening.encode φ).length + 1) 2))
        fun x => some (σ x)).toReal := by
  rw [(roundProgram_spec 3 φ (w := 8) (by decide)).2.2.2]
  exact_mod_cast round_success_of_satisfiable_three le_rfl ⟨fun _ => true, by decide⟩ (by decide)

end Round

/-! ### The amplified algorithm -/

section Amplify

open Cslib.Algorithms.WordRAM.PPZ.Reg

-- With the bound `39 / 70` on the exponent and `n = 2` there are `2 ^ ⌈78 / 70⌉ = 4` rounds per
-- unit of confidence. With `(a, b) = (k - 1, k)` the exponent is that of PPZ.
example : ppszExp 39 70 2 = 2 := by decide
example : ppszRounds 39 70 2 5 = 20 := by decide
example : ppszDigits 39 70 2 5 = [0, 0, 1, 0, 1] := by decide
example : ppszExp 2 3 5 = Cslib.Algorithms.WordRAM.PPZ.ppzExp 3 5 := rfl

/-- The input `s :: a :: b :: c :: encode φ` with `(s, a, b, c) = (3, 39, 70, 5)`; its length is
`10`. -/
def ampInput : List ℕ := 3 :: 39 :: 70 :: 5 :: Cslib.Algorithms.WordRAM.Schoening.encode φ

-- The setup copies `s = 3` to `10 + 1 + 2 · 2 = 15`, and computes the counter `20 = 0b10100` at
-- `15 + 1 + 2 · 3 = 22`, after the oracle's six scratch words, low digit first.
example : ((ram[ ⟪ampSetup⟫; ⟪Cslib.Algorithms.WordRAM.PPZ.countSetup⟫ ].eval 16 8
      (Data.init ampInput : Data 32)).map fun z =>
    (z.1.mem 15, z.1.regs bBase, z.1.regs bLen, (List.range 5).map fun i => z.1.mem (22 + i))) =
    some (3, 22, 5, [0, 0, 1, 0, 1]) := by
  decide

-- The specification applies at word size `8`, and on the satisfiable `φ` the failure probability
-- is at most `e ^ (-5)`.
example := ampProgram_spec 3 39 70 5 φ (w := 8) (by decide)

example : ((evalRand 8 ampProgram (ampTime 3 39 70 5 2 ampInput.length) (.init ampInput)).map
    RandCfg.accepts false).toReal ≤ Real.exp (-5) := by
  exact_mod_cast ampProgram_failure_le_exp_three (c := 5) ⟨fun _ => true, by decide⟩ (by decide)
    (by decide)

end Amplify

end CslibFrontierTests.WordRAMPPSZ

end WordRAMPPSZSection

/-! ## WordRAMSchoening -/

section WordRAMSchoeningSection

/-! Schöning's algorithm on the randomized word RAM: the encoding of a small 3-CNF, concrete runs
of the deterministic scan and of the multiword counter, the trial count, and the hypotheses of the
trial and amplification theorems at small word sizes. -/

namespace CslibFrontierTests.WordRAMSchoening

open Cslib.WordRAM Cslib.Logic.PL Cslib.Complexity.Schoening Cslib.Algorithms.WordRAM.Schoening

/-- `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁ ∨ x₂)`: satisfiable, with clauses of at most three literals. -/
def φ : CNF (Fin 3) := [[(0, true), (1, true)], [(0, false), (1, true), (2, true)]]

theorem φ_satisfiable : φ.Satisfiable := ⟨fun _ => true, by decide⟩

theorem φ_three : ∀ c ∈ φ, c.length ≤ 3 := by decide

-- The input: `n = 3`, then each clause as its length followed by the literal codes `2 v + b`.
example : encode φ = [3, 2, 1, 3, 3, 0, 3, 5] := rfl

/-- Registers and memory as after the setup of a trial on `encode φ`, with the assignment
`x₀ = x₁ = false`, `x₂ = true` stored at address `9`: the first clause is falsified. -/
def scanInput : Data 24 where
  regs i := if i = Reg.one then 1 else if i = Reg.cBeg then 2 else if i = Reg.aBase then 9
    else if i = Reg.nReg then 3 else 0
  mem a := if a = 0 then 8 else if a = 11 then 1 else (encode φ).getD (a - 1) 0

-- The scan finds the first clause, stored at address `2`, in `38` instructions (the bound of
-- `scan_spec` is `12 · 7 + 4 = 88`).
example : (scan.eval 16 4 scanInput).map (fun z => (z.1.regs Reg.found, z.1.regs Reg.cPtr, z.2)) =
    some (1, 2, 38) := by
  decide

-- With `x₁ = true` both clauses are satisfied and the scan reports none.
example : (scan.eval 16 4
      { scanInput with mem := fun a => if a = 10 then 1 else scanInput.mem a }).map
    (fun z => z.1.regs Reg.found) = some 0 := by
  decide

-- `scan_spec` agrees: the first falsified clause under `x₀ = x₁ = false` is `x₀ ∨ x₁`.
example : firstUnsat φ ![false, false, true] = some [(0, true), (1, true)] := by decide

-- The hypotheses of `trialProgram_spec` hold at word size `16`, so a trial halts within
-- `trialTime 3 8 = 1177` instructions and leaves an assignment with the law of `trial φ`.
example : (evalRand 16 trialProgram (trialTime 3 (encode φ).length) (.init (encode φ))).map
    (cfgAssignment ((encode φ).length + 1) 3) = trial φ :=
  (trialProgram_spec φ (w := 16) (by decide)).2.2.2

example : trialTime 3 (encode φ).length = 1177 := by decide

-- Zero trials never succeed.
example : repeatTrial φ 0 = PMF.pure false := rfl

/-! The multiword counter on concrete digits. -/

/-- A counter of value `5`, digits `[1, 0, 1]` at address `10`, with multiplier `3`, carry `1`
and divisor `3`. -/
def counter5 : Data 24 where
  regs i := if i = Reg.one then 1 else if i = Reg.bBase then 10 else if i = Reg.bLen then 3
    else if i = Reg.mulr then 3 else if i = Reg.carry then 1 else if i = Reg.dvs then 3 else 0
  mem a := if a = 10 then 1 else if a = 12 then 1 else 0

-- `5 · 3 + 1 = 16`: two digits are appended (the bound of `mulAdd_spec` is `10 · 5 + 5 = 55`).
example : (mulAdd.eval 16 8 counter5).map
    (fun z => (z.1.regs Reg.bLen, (List.range 5).map fun i => z.1.mem (10 + i), z.2)) =
    some (5, [0, 0, 0, 0, 1], 49) := by
  decide

example : mulAddDigits 3 1 [1, 0, 1] = [0, 0, 0, 0, 1] := by decide

/-- A counter of value `16`, digits `[0, 0, 0, 0, 1]`. -/
def counter16 : Data 24 :=
  { counter5 with
    regs := fun i => if i = Reg.bLen then 5 else counter5.regs i
    mem := fun a => if a = 14 then 1 else 0 }

-- `⌊16 / 3⌋ = 5` with remainder `1`, in exactly the `10 · 5 + 4` instructions of
-- `divFloor_spec`.
example : (divFloor.eval 16 8 counter16).map
    (fun z => ((List.range 5).map fun i => z.1.mem (10 + i), z.1.regs Reg.rmd, z.2)) =
    some ([1, 0, 1, 0, 0], 1, 54) := by
  decide

-- `16 - 1 = 15`: the decrement reads all five digits and reports a nonzero counter.
example : (decCounter.eval 16 8 counter16).map
    (fun z => ((List.range 5).map fun i => z.1.mem (10 + i), z.1.regs Reg.found)) =
    some ([1, 1, 1, 1, 0], 1) := by
  decide

-- A zero counter is reported as zero.
example : (decCounter.eval 16 8 { counter16 with mem := fun _ => 0 }).map
    (fun z => z.1.regs Reg.found) = some 0 := by
  decide

/-! The trial count and the amplified algorithm. -/

/-- The program computes `⌈10 (4 / 3) ^ 3⌉ = 24` trials for confidence `1` on three
variables. -/
theorem counterDigits_three : Nat.ofDigits 2 (counterDigits 3 3 1) = 24 := by decide

example : schoeningTrials 3 3 1 = 24 := by
  rw [← ofDigits_counterDigits le_rfl, counterDigits_three]

example : counterLen 3 3 1 = 49 := by decide

-- On the satisfiable `φ`, the program with `k = 3` and `c = 1` fails with probability at most
-- `e⁻¹`, already at word size `8`.
example : ((evalRand 8 ampProgram (ampTime 3 3 1 (3 :: 1 :: encode φ).length)
      (.init (3 :: 1 :: encode φ))).map RandCfg.accepts false).toReal ≤ Real.exp (-1) := by
  have hw : Fits 8
      ((3 :: 1 :: encode φ).length + 6 * 3 + 4 * 3 + 2 * 1 + counterLen 3 3 1 + 2) := by
    decide
  have h := ampProgram_failure_le_exp (k := 3) (c := 1) le_rfl φ_satisfiable φ_three hw
  rwa [Nat.cast_one] at h

end CslibFrontierTests.WordRAMSchoening

end WordRAMSchoeningSection
