/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.CDCL.Watched
import CslibFrontier.Logics.Propositional.CNF.LRATRat
import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.PseudoBoolean.CompileCuttingPlanes
import CslibFrontier.Logics.Propositional.PseudoBoolean.Completeness
import CslibFrontier.Logics.Propositional.PseudoBoolean.CuttingPlanes
import CslibFrontier.Logics.Propositional.PseudoBoolean.OfLRAT
import CslibFrontier.Logics.Propositional.PseudoBoolean.PigeonholeSeparation
import CslibFrontier.Logics.Propositional.PseudoBoolean.ToLRAT
import CslibFrontierTests.Logics.Propositional.CNF.LRAT

/-! # Tests for VeriPB kernel, Cutting Planes, completeness, LRAT, and PHP -/

set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPB.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPB

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB

/-- PHP(3, 2): pigeon `i` in hole `j` is the variable `2 i + j`. Constraints `1`–`3` say that each
pigeon is in a hole; constraints `4`–`6` and `7`–`9` say that no two pigeons share hole `0` and
hole `1`. -/
def php : CNF ℕ :=
  [[(0, true), (1, true)], [(2, true), (3, true)], [(4, true), (5, true)],
    [(0, false), (2, false)], [(0, false), (4, false)], [(2, false), (4, false)],
    [(1, false), (3, false)], [(1, false), (5, false)], [(3, false), (5, false)]]

/-- The kernel proof, in VeriPB syntax:
```
pseudo-Boolean proof version 3.0
f 9 ;
pol 4 5 + 6 + 2 d ;
pol 7 8 + 9 + 2 d ;
pol 1 2 + 3 + 10 + 11 + ;
output NONE ;
conclusion UNSAT : 12 ;
end pseudo-Boolean proof ;
```
Constraint `10` is `~x0 + ~x2 + ~x4 >= 2`: the three hole-`0` clauses sum to
`2 ~x0 + 2 ~x2 + 2 ~x4 >= 3`, and division by `2` rounds `3 / 2` up. Constraint `11` is the same
for hole `1`. Constraint `12` adds the pigeon clauses to both: every variable appears with both
signs, so it normalizes to `0 >= 1`. -/
def proof : Proof :=
  ⟨[.pol [.id 4, .id 5, .add, .id 6, .add, .div 2],
    .pol [.id 7, .id 8, .add, .id 9, .add, .div 2],
    .pol [.id 1, .id 2, .add, .id 3, .add, .id 10, .add, .id 11, .add]], 12⟩

example : check (php.map Clause.toPB) proof = true := by decide

theorem php_unsat : ¬ php.Satisfiable := not_satisfiable_cnf_of_check (P := proof) (by decide)

-- The proof uses only `pol` steps without saturation, so it is a cutting planes refutation of the
-- clause inequalities of `php`.
example : ∃ s, CuttingPlanes.RefutableInSize php.toIneqs s :=
  exists_isProof_contra_of_check_cnf (P := proof) (by decide) (by decide)

-- Dividing by `3` instead of `2` gives `~x0 + ~x2 + ~x4 >= 1`, and the sum is no contradiction.
example : check (php.map Clause.toPB)
    ⟨[.pol [.id 4, .id 5, .add, .id 6, .add, .div 3],
      .pol [.id 7, .id 8, .add, .id 9, .add, .div 2],
      .pol [.id 1, .id 2, .add, .id 3, .add, .id 10, .add, .id 11, .add]], 12⟩ = false := by
  decide

-- Leaving out the third pigeon clause leaves `~x4 + ~x5 >= 2`, which is no contradiction.
example : check (php.map Clause.toPB)
    ⟨[.pol [.id 4, .id 5, .add, .id 6, .add, .div 2],
      .pol [.id 7, .id 8, .add, .id 9, .add, .div 2],
      .pol [.id 1, .id 2, .add, .id 10, .add, .id 11, .add]], 12⟩ = false := by
  decide

-- Multiplication and division by `0` are rejected, as in the kernel format. Here `0 *` would turn
-- constraint `1` into the trivial `0 >= 0`, and `0 d` would leave constraint `10` unchanged.
example : check (php.map Clause.toPB)
    ⟨proof.steps ++ [.pol [.id 1, .mul 0]], 12⟩ = false := by decide

example : check (php.map Clause.toPB)
    ⟨[.pol [.id 4, .id 5, .add, .id 6, .add, .div 0]] ++ proof.steps.tail, 12⟩ = false := by
  decide

-- The conclusion must name a contradiction.
example : check (php.map Clause.toPB) ⟨proof.steps, 11⟩ = false := by decide

-- RUP with hints: from `x0 >= 1` (constraint `1`) and `~x0 >= 1` (constraint `2`), the empty
-- constraint `>= 1` follows; `~` is its negation `>= 0`, which propagates nothing.
example : check [⟨[(1, (0, true))], 1⟩, ⟨[(1, (0, false))], 1⟩]
    ⟨[.rup ⟨[], 1⟩ [.neg, .id 1, .id 2]], 3⟩ = true := by decide

-- Hints missing a constraint: `~` and constraint `1` alone propagate `x0` without a conflict.
example : check [⟨[(1, (0, true))], 1⟩, ⟨[(1, (0, false))], 1⟩]
    ⟨[.rup ⟨[], 1⟩ [.neg, .id 1]], 3⟩ = false := by decide

-- The hintless extension `rupSearch`, and a wrong claim rejected.
example : check [⟨[(1, (0, true))], 1⟩, ⟨[(1, (0, false))], 1⟩]
    ⟨[.rupSearch ⟨[], 1⟩], 3⟩ = true := by decide

example : check [⟨[(1, (0, true)), (1, (1, true))], 1⟩]
    ⟨[.rupSearch ⟨[(1, (0, true))], 1⟩], 2⟩ = false := by decide

-- Deleting a pigeon clause the proof uses breaks it.
example : check (php.map Clause.toPB) ⟨[.del [3]] ++ proof.steps, 12⟩ = false := by decide

-- Deletion takes no number. After constraint `10` is derived, the hole-`0` clauses `4`–`6` are no
-- longer needed and are deleted; the next derived constraints are still `11` and `12`, so the
-- last step's reference to `11` and the conclusion `12` stay valid, and nothing is numbered `13`.
example : check (php.map Clause.toPB)
    ⟨[.pol [.id 4, .id 5, .add, .id 6, .add, .div 2], .del [4, 5, 6]] ++ proof.steps.tail, 12⟩ =
      true := by
  decide

example : check (php.map Clause.toPB)
    ⟨[.pol [.id 4, .id 5, .add, .id 6, .add, .div 2], .del [4, 5, 6]] ++ proof.steps.tail, 13⟩ =
      false := by
  decide

-- Proof by contradiction: from `x1 >= 1` and `~x1 + x2 >= 1`, prove `x2 >= 1`. The subproof starts
-- from its negation `~x2 >= 1` (number `4`) and derives `>= 1` (number `5`) by RUP; `x2 >= 1`
-- takes number `6`, and with `~x2 >= 1`, the third constraint, RUP gives the contradiction `7`.
example : check [⟨[(1, (1, true))], 1⟩, ⟨[(1, (1, false)), (1, (2, true))], 1⟩,
      ⟨[(1, (2, false))], 1⟩]
    ⟨[.pbc ⟨[(1, (2, true))], 1⟩ [.rup ⟨[], 1⟩ [.id 4, .id 1, .id 2]] 5,
      .rup ⟨[], 1⟩ [.id 3, .id 6]], 7⟩ = true := by decide

-- The subproof's constraints are dropped after `qed`: number `5` is gone.
example : check [⟨[(1, (1, true))], 1⟩, ⟨[(1, (1, false)), (1, (2, true))], 1⟩,
      ⟨[(1, (2, false))], 1⟩]
    ⟨[.pbc ⟨[(1, (2, true))], 1⟩ [.rup ⟨[], 1⟩ [.id 4, .id 1, .id 2]] 5], 5⟩ = false := by
  decide

end CslibFrontierTests.Logics.Propositional.VeriPB
end

/-! ## Logics/Propositional/VeriPBCompileCuttingPlanes.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBCompileCuttingPlanes

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB

/-- PHP(3, 2): pigeon `i` in hole `j` is the variable `2 i + j`. Constraints `1`–`3` say that each
pigeon is in a hole; constraints `4`–`6` and `7`–`9` say that no two pigeons share hole `0` and
hole `1`. -/
def php : CNF ℕ :=
  [[(0, true), (1, true)], [(2, true), (3, true)], [(4, true), (5, true)],
    [(0, false), (2, false)], [(0, false), (4, false)], [(2, false), (4, false)],
    [(1, false), (3, false)], [(1, false), (5, false)], [(3, false), (5, false)]]

/-- The cutting planes refutation of PHP(3, 2), first line first. Lines `0`–`5` add the three
hole-`0` inequalities `-xᵢ - xⱼ ≥ -1` to `-2 x₀ - 2 x₂ - 2 x₄ ≥ -3` and divide by `2`, giving
`-x₀ - x₂ - x₄ ≥ -1`; lines `6`–`11` do the same for hole `1`. Lines `12`–`16` add the pigeon
inequalities, and lines `17` and `18` add the two hole lines, giving `0 ≥ 1`. -/
def refutation : List CPLine :=
  [.hyp 4, .hyp 5, .add 0 1, .hyp 6, .add 2 3, .div 2 4,
    .hyp 7, .hyp 8, .add 6 7, .hyp 9, .add 8 9, .div 2 10,
    .hyp 1, .hyp 2, .add 12 13, .hyp 3, .add 14 15, .add 16 5, .add 17 11]

/-- The formula has `9` constraints, so the line at position `p` is constraint `10 + p` and the
last line, at position `18`, is constraint `28`. -/
def proof : Proof := ⟨refutation.map (CPLine.toStep 10), 28⟩

example : check (php.map Clause.toPB) proof = true := by decide

example : proof.steps.all Step.IsCP := by decide

-- Adding the first hole line twice instead of both hole lines is no contradiction.
example : check (php.map Clause.toPB)
    ⟨(refutation.take 18 ++ [CPLine.add 17 5]).map (CPLine.toStep 10), 28⟩ = false := by
  decide

/-- **The compiled constraint can be strictly stronger than its line.** The cutting planes line
`x₀ ≥ 0` plus `-x₀ ≥ -1` is `0 ≥ -1`. VeriPB adds and normalizes the literal axioms `x₀ ≥ 0` and
`¬x₀ ≥ 0` to `0 ≥ 0`, whose inequality has bound `0`: the degree of a constraint is a natural
number. -/
example : (PBConstr.litAxiom (0, true)).add (PBConstr.litAxiom (0, false)) = ⟨[], 0⟩ := by
  decide

/-- The compilation applies to any cutting planes refutation of a CNF's clause inequalities. -/
example {φ : CNF ℕ} {s : ℕ} (h : CuttingPlanes.RefutableInSize φ.toIneqs s) :
    ∃ P : Proof, check (φ.map Clause.toPB) P = true ∧ P.steps.length ≤ s :=
  let ⟨P, hP, hlen, _⟩ := exists_check_cnf_of_refutableInSize h
  ⟨P, hP, hlen⟩

/-- The compiled pigeonhole proof has at most three operations per step. -/
example : opCount proof.steps ≤ 3 * proof.steps.length := by decide

/-- `opCount` counts the operations of `pbc` subproofs too. -/
example : opCount [.pbc ⟨[], 1⟩ [.pol [.id 1, .id 2, .add]] 3, .pol [.id 1], .del [1]] = 4 := by
  decide

/-- A cutting planes refutation of a CNF with `s` lines compiles into at most `3 s` operations. -/
example {φ : CNF ℕ} {s : ℕ} (h : CuttingPlanes.RefutableInSize φ.toIneqs s) :
    ∃ P : Proof, check (φ.map Clause.toPB) P = true ∧ opCount P.steps ≤ 3 * s :=
  let ⟨P, hP, _, hops, _⟩ := exists_check_cnf_of_refutableInSize h
  ⟨P, hP, hops⟩

/-- The literal axioms of a step, to check the hypothesis of `refutableInSize_of_check` on the
variables of the literal axioms by `decide`. -/
def lits : Step → List (Literal ℕ)
  | .pol ops => ops.filterMap fun | .lit l => some l | _ => none
  | _ => []

theorem lits_mem {ss : List Step} {S : Finset ℕ} (h : ∀ s ∈ ss, ∀ l ∈ lits s, l.1 ∈ S) :
    ∀ ops, Step.pol ops ∈ ss → ∀ l, PolOp.lit l ∈ ops → l.1 ∈ S :=
  fun _ hops l hl => h _ hops l (List.mem_filterMap.2 ⟨_, hl, rfl⟩)

/-- **Back to cutting planes**: the compiled pigeonhole proof, on the six variables of PHP(3, 2),
gives a cutting planes refutation with at most `16 (6 + 1) (9 + m + 1)` lines, `m` its number of
operations. -/
example : CuttingPlanes.RefutableInSize {I | ∃ c ∈ php.map Clause.toPB, c.toIneq = I}
    (16 * ((Finset.range 6).card + 1) * ((php.map Clause.toPB).length + opCount proof.steps + 1)) :=
  refutableInSize_of_check (by decide) (by decide) (by decide) (lits_mem (by decide))

/-- `x₀ + x₁ + x₂ ≥ 4` is refuted by the kernel with no steps, but cutting planes need a line for
each axiom `-xᵥ ≥ -1`. -/
example : check [wideContra 3] ⟨[], 1⟩ = true := by decide

example {s : ℕ} (h : CuttingPlanes.RefutableInSize {I | ∃ c ∈ [wideContra 3], c.toIneq = I} s) :
    3 ≤ s :=
  le_of_refutableInSize_wideContra h

/-- The kernel's refutation of `x₀ + x₁ + x₂ ≥ 4` with no steps, on the variables `{0, 1, 2}`,
gives a cutting planes refutation with at most `16 (3 + 1) (1 + 0 + 1) = 128` lines. -/
example : CuttingPlanes.RefutableInSize {I | ∃ c ∈ [wideContra 3], c.toIneq = I} 128 := by
  simpa using refutableInSize_of_check (S := Finset.range 3) (check_wideContra 3) (by decide)
    (by decide) (fun _ h => absurd h List.not_mem_nil)

/-- No bound in the number of constraints, steps and operations alone: for every `g`, some checked
proof has no cutting planes refutation with `g (|F| + steps + operations)` lines. -/
example (g : ℕ → ℕ) : ∃ (F : List PBConstr) (P : Proof), check F P = true ∧
    P.steps.all Step.IsCP ∧
    ¬ CuttingPlanes.RefutableInSize {I | ∃ c ∈ F, c.toIneq = I}
      (g (F.length + P.steps.length + opCount P.steps)) := by
  by_contra h
  push Not at h
  exact not_exists_refutableInSize_of_check ⟨g, h⟩

end CslibFrontierTests.Logics.Propositional.VeriPBCompileCuttingPlanes
end

/-! ## Logics/Propositional/VeriPBCompleteness.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBCompleteness

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB

/-! ### `UNSAT` -/

/-- `x1 + x2 + x3 ≥ 2` and `¬x1 + ¬x2 + ¬x3 ≥ 2`: their sum is `3 ≥ 4`. -/
def card : List PBConstr :=
  [⟨[(1, (1, true)), (1, (2, true)), (1, (3, true))], 2⟩,
    ⟨[(1, (1, false)), (1, (2, false)), (1, (3, false))], 2⟩]

/-- One `pol` step adds the two constraints, which normalizes to the contradiction `0 ≥ 1`,
numbered `3`. -/
def cardProof : Proof := ⟨[.pol [.id 1, .id 2, .add]], 3⟩

theorem cardProof_ok : check card cardProof = true ∧ cardProof.steps.all Step.IsCP := by
  decide +kernel

example : checkRed card none ⟨cardProof.steps.map .step, .unsat 3⟩ = true := by decide +kernel

example : ¬ ∃ σ, ∀ c ∈ card, c.Holds σ :=
  not_satisfiable_iff_exists_check.2 ⟨_, cardProof_ok.1⟩

/-! ### `BOUNDS` -/

/-- The knapsack constraint `2 x1 + 3 x2 ≤ 4`, as `2 ¬x1 + 3 ¬x2 ≥ 1`: the items of weights `2` and
`3` do not both fit. -/
def knap : List PBConstr := [⟨[(2, (1, false)), (3, (2, false))], 1⟩]

/-- Maximize the value `3 x1 + 4 x2`: minimize `-3 x1 - 4 x2`. -/
def knapObj : Objective := ⟨[(1, -3), (2, -4)], 0⟩

/-- The optimal solution: the second item alone, of value `-4`. -/
def knapOpt : ℕ → Bool := fun v => v == 2

/-- The proof that the completeness construction builds: `soli` logs the full assignment of
`knapOpt` to `x1, x2`, adding the improving constraint `3 x1 + 4 x2 ≥ 5` as `2`. Adding the literal
axioms `3 ¬x1` and `4 ¬x2` to it and dividing gives `x2 ≥ 1` (`3`) and `x1 ≥ 1` (`4`), and
`1 + 2 · 4 + 3 · 3` is the contradiction `5`. -/
def knapProof : RedProof :=
  ⟨[.soli (solutionOf [1, 2] knapOpt),
    .step (.pol [.id 2, .lit (1, false), .mul 3, .add, .div 4]),
    .step (.pol [.id 2, .lit (2, false), .mul 4, .add, .div 3]),
    .step (.pol [.id 1, .id 4, .mul 2, .add, .id 3, .mul 3, .add])],
    .bounds (some (-4)) 5 (some (-4)) none⟩

example : knapObj.eval knapOpt = -4 := by decide +kernel

theorem knapProof_ok : checkRed knap (some knapObj) knapProof = true := by decide +kernel

/-- The optimum is `-4`. -/
example : IsLeast (knapObj.eval '' {σ | ∀ c ∈ knap, c.Holds σ}) (-4) :=
  isLeast_iff_exists_checkRed_bounds.2 ⟨_, 5, rfl, knapProof_ok⟩

/-- The `pol` refutation of `card` also proves `BOUNDS INF : 3 INF`, for any objective. -/
theorem cardBoundsInf_ok :
    checkRed card (some knapObj) ⟨cardProof.steps.map .step, .bounds none 3 none none⟩ = true := by
  decide +kernel

example : ¬ ∃ σ, ∀ c ∈ card, c.Holds σ :=
  not_satisfiable_iff_exists_checkRed_boundsInf.2 ⟨_, 3, rfl, cardBoundsInf_ok⟩

/-- Without the improving constraint the database is satisfiable, so `BOUNDS INF` is rejected. -/
example : checkRed knap (some knapObj) ⟨[], .bounds none 1 none none⟩ = false := by decide +kernel

/-! ### `ENUMERATION_COMPLETE` -/

/-- `x1 + x2 ≥ 1`, with the three solutions `10`, `01` and `11` on the preserved set `x1, x2`. -/
def enumF : List PBConstr := [⟨[(1, (1, true)), (1, (2, true))], 1⟩]

/-- The proof that the completeness construction builds: one `solx` per projection, of the full
assignment of a solution, adding the solution-excluding constraints `2`, `3` and `4`. The four
clauses on `x1, x2` give `x2 ≥ 1` (`5`) and `¬x2 ≥ 1` (`6`), whose sum is the contradiction `7`. -/
def enumProof : RedProof :=
  ⟨[.solx (solutionOf [1, 2] fun v => v == 1), .solx (solutionOf [1, 2] fun v => v == 2),
    .solx (solutionOf [1, 2] fun _ => true),
    .step (.pol [.id 1, .id 2, .add, .div 2]), .step (.pol [.id 3, .id 4, .add, .div 2]),
    .step (.pol [.id 5, .id 6, .add])],
    .enumComplete 3 7⟩

theorem enumProof_ok : checkRed enumF none enumProof (some [1, 2]) = true := by decide +kernel

/-- `x1 + x2 ≥ 1` has exactly three solutions on `x1, x2`. -/
example : (projections enumF [1, 2]).encard = 3 :=
  encard_eq_iff_exists_checkRed_enumComplete.2 ⟨_, 7, rfl, enumProof_ok⟩

/-- Two of the three projections are not a complete enumeration: the database stays
satisfiable. -/
example : checkRed enumF none
    ⟨[.solx (solutionOf [1, 2] fun v => v == 1), .solx (solutionOf [1, 2] fun v => v == 2)],
      .enumComplete 2 3⟩ (some [1, 2]) = false := by decide +kernel

/-! ### `SAT` -/

example : checkRed enumF none ⟨[], .sat (some (solutionOf [1, 2] fun v => v == 1))⟩ = true := by
  decide +kernel

/-! ### The produced proofs

The producers build proofs for the same instances, accepted by `decide +kernel`: the decision-tree
refutation of `card` (`15` `rup` steps over its three variables), the optimum `-4` of `knap`, and
the three projections of `enumF`. -/

theorem refute_card_ok :
    ((refute card).map fun P => (checkRed card none P, P.conclusion, P.steps.length)) =
      some (true, .unsat 17, 15) := by
  decide +kernel

example : ¬ ∃ σ, ∀ c ∈ card, c.Holds σ := isSome_refute.1 (by decide +kernel)

theorem optimize_knap_ok : checkRed knap (some knapObj) (optimize knap knapObj) = true ∧
    (optimize knap knapObj).conclusion = .bounds (some (-4)) 9 (some (-4)) none := by
  decide +kernel

/-- The optimum is `-4`, from the produced proof. -/
example : IsLeast (knapObj.eval '' {σ | ∀ c ∈ knap, c.Holds σ}) (-4) :=
  isLeast_iff_exists_checkRed_bounds.2 ⟨_, 9, optimize_knap_ok.2, optimize_knap_ok.1⟩

theorem enumerate_enumF_ok : checkRed enumF none (enumerate enumF [1, 2]) (some [1, 2]) = true ∧
    (enumerate enumF [1, 2]).conclusion = .enumComplete 3 11 := by
  decide +kernel

/-- `x1 + x2 ≥ 1` has exactly three solutions on `x1, x2`, from the produced proof. -/
example : (projections enumF [1, 2]).encard = 3 :=
  encard_eq_iff_exists_checkRed_enumComplete.2
    ⟨_, 11, enumerate_enumF_ok.2, enumerate_enumF_ok.1⟩

example : ((solve enumF).map fun P => checkRed enumF none P) = some true := by decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBCompleteness
end

/-! ## Logics/Propositional/VeriPBOfLRAT.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBOfLRAT

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Algorithms.Lean Std.Tactic.BVDecide

/-- Every clause over two variables. -/
private abbrev φ : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- The refutation: the unit clause `a`, then the empty clause. -/
private abbrev cert : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[1, 2], .addEmpty 6 #[5, 3, 4]]

example : (φ.toVeriPB cert).steps =
    [.rup ⟨[(1, (0, true))], 1⟩ [.neg, .id 1, .id 2], .rup ⟨[], 1⟩ [.id 5, .id 3, .id 4]] ∧
    (φ.toVeriPB cert).conclusion = 6 :=
  ⟨rfl, rfl⟩

example : check (φ.map Clause.toPB) (φ.toVeriPB cert) = true :=
  CNF.check_toVeriPB (by decide +kernel)

example : check (φ.map Clause.toPB) (φ.toVeriPB cert) = true := by decide +kernel

example : checkRed (φ.map Clause.toPB) none
    ⟨(φ.toVeriPB cert).steps.map .step, .unsat (φ.toVeriPB cert).conclusion⟩ = true :=
  CNF.checkRed_toVeriPB (by decide +kernel) none

example : hintTight (φ.map Clause.toPB) (φ.toVeriPB cert) = true := by decide +kernel

/-- The converse: the kernel's acceptance of the translation gives the LRUP checker's. -/
example : φ.checkLRUP cert = true :=
  (CNF.checkLRUP_iff_check_toVeriPB (by decide +kernel)).2 (by decide +kernel)

/-- Certificate numbers far from the kernel numbers, a number reused after a deletion, and a
deletion of a number that is not present. -/
private abbrev certRenamed : Array LRAT.IntAction :=
  #[.addRup 100 #[1] #[1, 2], .del #[100, 77], .addRup 100 #[1] #[1, 2],
    .addEmpty 7 #[100, 3, 4]]

example : φ.checkLRUP certRenamed = true := by decide +kernel

example : (φ.toVeriPB certRenamed).steps =
    [.rup ⟨[(1, (0, true))], 1⟩ [.neg, .id 1, .id 2], .del [5],
      .rup ⟨[(1, (0, true))], 1⟩ [.neg, .id 1, .id 2], .rup ⟨[], 1⟩ [.id 6, .id 3, .id 4]] ∧
    (φ.toVeriPB certRenamed).conclusion = 7 :=
  ⟨rfl, rfl⟩

example : check (φ.map Clause.toPB) (φ.toVeriPB certRenamed) = true := by decide +kernel

example : φ.checkLRUP certRenamed = true ↔
    check (φ.map Clause.toPB) (φ.toVeriPB certRenamed) = true :=
  CNF.checkLRUP_iff_check_toVeriPB (by decide +kernel)

/-- The number `100` reused while its clause `a ∨ b` is present: the unit `a` shadows it, the hint
`100` names `a`, and the deletion of `100` deletes both clauses. -/
private abbrev certShadowed : Array LRAT.IntAction :=
  #[.addRup 100 #[1, 2] #[1], .addRup 100 #[1] #[1, 2], .addRup 8 #[1] #[100], .del #[100],
    .addEmpty 9 #[8, 3, 4]]

example : φ.checkLRUP certShadowed = true := by decide +kernel

example : (φ.toVeriPB certShadowed).steps =
    [.rup ⟨[(1, (0, true)), (1, (1, true))], 1⟩ [.neg, .id 1],
      .rup ⟨[(1, (0, true))], 1⟩ [.neg, .id 1, .id 2], .rup ⟨[(1, (0, true))], 1⟩ [.neg, .id 6],
      .del [6, 5], .rup ⟨[], 1⟩ [.id 7, .id 3, .id 4]] ∧
    (φ.toVeriPB certShadowed).conclusion = 8 :=
  ⟨rfl, rfl⟩

example : check (φ.map Clause.toPB) (φ.toVeriPB certShadowed) = true := by decide +kernel

example : φ.checkLRUP certShadowed = true ↔
    check (φ.map Clause.toPB) (φ.toVeriPB certShadowed) = true :=
  CNF.checkLRUP_iff_check_toVeriPB (by decide +kernel)

/-- A tautological RUP clause, `a ∨ ¬a ∨ b`: its negation conflicts at once. -/
private abbrev certTaut : Array LRAT.IntAction :=
  #[.addRup 5 #[1, -1, 2] #[1], .addRup 6 #[1] #[1, 2], .addEmpty 7 #[6, 3, 4]]

example : φ.checkLRUP certTaut = true := by decide +kernel

example : check (φ.map Clause.toPB) (φ.toVeriPB certTaut) = true := by decide +kernel

/-- The kernel refutes the negation of `a ∨ ¬a ∨ b` by itself, so its run skips the hint `1`. -/
example : hintTight (φ.map Clause.toPB) (φ.toVeriPB certTaut) = false := by decide +kernel

/-- A hint `9` that names no clause: both checkers reject the certificate. -/
private abbrev certDangling : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[9, 1, 2], .addEmpty 6 #[5, 3, 4]]

example : (φ.toVeriPB certDangling).steps.head? =
    some (.rup ⟨[(1, (0, true))], 1⟩ [.neg, .id 0, .id 1, .id 2]) :=
  rfl

example : φ.checkLRUP certDangling = false := by decide +kernel

example : check (φ.map Clause.toPB) (φ.toVeriPB certDangling) = false := by decide +kernel

example : φ.checkLRUP certDangling = true ↔
    check (φ.map Clause.toPB) (φ.toVeriPB certDangling) = true :=
  CNF.checkLRUP_iff_check_toVeriPB (by decide +kernel)

/-- A full-LRAT refutation using RAT steps: accepted by `CNF.checkLRATRat`, rejected by
`CNF.checkLRUP`, and aborted by `CNF.toVeriPB` into an empty proof rejected by `VeriPB.check`. -/
private abbrev certRat : Array LRAT.IntAction :=
  #[.addRat 5 #[3] (3, true) #[] #[], .addRat 6 #[-3, 1] (3, false) #[] #[(5, #[1, 2])],
    .addRup 7 #[1] #[6, 5], .addEmpty 8 #[7, 3, 4]]

example : φ.checkLRATRat certRat = true ∧ φ.checkLRUP certRat = false ∧
    check (φ.map Clause.toPB) (φ.toVeriPB certRat) = false := by
  decide +kernel

/-! ### The converse fails -/

/-- The certificate with the superfluous non-unit hint `3`. -/
private abbrev certSuperfluous : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[3, 1, 2], .addEmpty 6 #[5, 3, 4]]

example : φ.checkLRUP certSuperfluous = false := by decide +kernel

example : check (φ.map Clause.toPB) (φ.toVeriPB certSuperfluous) = true := by decide +kernel

/-- The run skips the hint `3`, so the certificate violates the hypothesis of the converse. -/
example : hintTight (φ.map Clause.toPB) (φ.toVeriPB certSuperfluous) = false := by decide +kernel

/-- The tautology `a ∨ ¬a` without hints. -/
private abbrev certTautNoHints : Array LRAT.IntAction :=
  #[.addRup 5 #[1, -1] #[], .addRup 6 #[1] #[1, 2], .addEmpty 7 #[6, 3, 4]]

example : φ.checkLRUP certTautNoHints = false := by decide +kernel

example : check (φ.map Clause.toPB) (φ.toVeriPB certTautNoHints) = true := by decide +kernel

/-- The negation of `a ∨ ¬a` conflicts by itself, so the run violates the hypothesis. -/
example : hintTight (φ.map Clause.toPB) (φ.toVeriPB certTautNoHints) = false := by decide +kernel

/-- A run that skips the hint `3` and then runs out of hints: the kernel rejects the translation,
and the run still violates the hypothesis, which checks the run up to where it stops. -/
private abbrev certSkipFail : Array LRAT.IntAction := #[.addRup 5 #[1] #[3]]

example : check (φ.map Clause.toPB) (φ.toVeriPB certSkipFail) = false := by decide +kernel

example : hintTight (φ.map Clause.toPB) (φ.toVeriPB certSkipFail) = false := by decide +kernel

/-! ### Subproofs -/

/-- A kernel proof that derives `a` by contradiction: the subproof starts from `¬a`, numbered `5`,
and refutes it with `rup 0 ≥ 1 : 5 1 2`, numbered `6`; then `a` is numbered `7`, and the
empty constraint follows with `rup 0 ≥ 1 : 7 3 4`. -/
private abbrev pbcProof (sub : List Hint) : Proof :=
  ⟨[.pbc ⟨[(1, (0, true))], 1⟩ [.rup ⟨[], 1⟩ sub] 6, .rup ⟨[], 1⟩ [.id 7, .id 3, .id 4]], 8⟩

example : check (φ.map Clause.toPB) (pbcProof [.id 5, .id 1, .id 2]) = true := by decide +kernel

example : hintTight (φ.map Clause.toPB) (pbcProof [.id 5, .id 1, .id 2]) = true := by
  decide +kernel

/-- With the superfluous hint `3` inside the subproof, the kernel still accepts, but the run of
the subproof skips the hint. -/
example : check (φ.map Clause.toPB) (pbcProof [.id 5, .id 3, .id 1, .id 2]) = true := by
  decide +kernel

example : hintTight (φ.map Clause.toPB) (pbcProof [.id 5, .id 3, .id 1, .id 2]) = false := by
  decide +kernel

/-! ### Certificates from the solvers -/

example : (match DPLL.solve φ with
    | .unsat c => check (φ.map Clause.toPB) (φ.toVeriPB c)
    | .sat _ => false) = true := by
  decide +kernel

example : (match DPLL.solve φ with
    | .unsat c => hintTight (φ.map Clause.toPB) (φ.toVeriPB c)
    | .sat _ => false) = true := by
  decide +kernel

/-- PHP(3, 2), with pigeon `i` in hole `j` as `2 * i + j`. -/
private abbrev php : CNF ℕ := (CNF.pigeonhole 3 2).relabel fun x => 2 * x.1.val + x.2.val

example : (match CDCL.solve php with
    | .unsat c => check (php.map Clause.toPB) (php.toVeriPB c)
    | .sat _ => false) = true := by
  decide +kernel

example : (match CDCL.solve php with
    | .unsat c => hintTight (php.map Clause.toPB) (php.toVeriPB c)
    | .sat _ => false) = true := by
  decide +kernel

/-- The certificate CaDiCaL 3.0.1 emits for PHP(5, 4), with 47 RUP steps and 7 deletions
(`CslibFrontierTests.Logics.Propositional.CNF.LRAT.phpCert`), translates into an accepted kernel
proof. -/
example : check (CNF.LRAT.php.map Clause.toPB) (CNF.LRAT.php.toVeriPB CNF.LRAT.phpCert) = true := by
  decide +kernel

/-- Its run skips no hint, so the iff applies to it. -/
example : CNF.LRAT.php.checkLRUP CNF.LRAT.phpCert = true ↔
    check (CNF.LRAT.php.map Clause.toPB) (CNF.LRAT.php.toVeriPB CNF.LRAT.phpCert) = true :=
  CNF.checkLRUP_iff_check_toVeriPB (by decide +kernel)

end CslibFrontierTests.Logics.Propositional.VeriPBOfLRAT
end

/-! ## Logics/Propositional/VeriPBToLRAT.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBToLRAT

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Std.Tactic.BVDecide

/-- Every clause over two variables. -/
private abbrev φ : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

/-- The clausal kernel proof. -/
private abbrev P : Proof :=
  ⟨[.rup ⟨[(2, (0, true))], 1⟩ [.id 1, .neg, .id 1, .id 2],
    .rup ⟨[(1, (0, true)), (1, (0, false))], 1⟩ [.neg], .del [6],
    .rup ⟨[], 1⟩ [.id 5, .id 3, .id 4]], 7⟩

example : check (φ.map Clause.toPB) P = true := by decide +kernel

example : P.steps.all Step.isClausal = true := by decide +kernel

example : (toLRUP φ P ==
    #[.addRup 5 #[1] #[1, 1, 2], .del #[6], .addRup 7 #[] #[5, 3, 4], .addEmpty 8 #[7]]) =
      true := by
  decide +kernel

example : φ.checkLRUP (toLRUP φ P) = true :=
  checkLRUP_toLRUP (by decide +kernel) (by decide +kernel)

example : φ.checkLRUP (toLRUP φ P) = true := by decide +kernel

/-- A `pol` step is not clausal. -/
example : (Step.pol [.id 1, .id 2, .add]).isClausal = false := by decide +kernel

/-- A proof with no steps, whose conclusion names the empty clause of the formula: the
back-translation needs one step and one hint more than the proof. -/
example : check (List.map Clause.toPB [[]]) ⟨[], 1⟩ = true ∧
    (toLRUP [[]] ⟨[], 1⟩ == #[.addEmpty 2 #[1]]) = true ∧
    CNF.checkLRUP [[]] (toLRUP [[]] ⟨[], 1⟩) = true := by
  decide +kernel

/-! ### Round trips and RAT boundary -/

/-- The certificate with the superfluous non-unit hint `3`, which the LRUP checker rejects. -/
private abbrev certSuperfluous : Array LRAT.IntAction :=
  #[.addRup 5 #[1] #[3, 1, 2], .addEmpty 6 #[5, 3, 4]]

example : φ.checkLRUP certSuperfluous = false := by decide +kernel

example : (toLRUP φ (φ.toVeriPB certSuperfluous) ==
    #[.addRup 5 #[1] #[1, 2], .addRup 6 #[] #[5, 3, 4], .addEmpty 7 #[6]]) = true := by
  decide +kernel

example : φ.checkLRUP (toLRUP φ (φ.toVeriPB certSuperfluous)) = true := by decide +kernel

example : CNF.LRAT.php.checkLRUP
    (toLRUP CNF.LRAT.php (CNF.LRAT.php.toVeriPB CNF.LRAT.phpCert)) = true := by
  decide +kernel

/-- A full-LRAT certificate using RAT steps is accepted by `CNF.checkLRATRat` and rejected by the
RUP-only fragment `CNF.checkLRUP` targeted by `toLRUP`. -/
private abbrev certRat : Array LRAT.IntAction :=
  #[.addRat 5 #[3] (3, true) #[] #[], .addRat 6 #[-3, 1] (3, false) #[] #[(5, #[1, 2])],
    .addRup 7 #[1] #[6, 5], .addEmpty 8 #[7, 3, 4]]

example : φ.checkLRATRat certRat = true ∧ φ.checkLRUP certRat = false := by decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBToLRAT
end

/-! ## Logics/Propositional/VeriPBPigeonholeSeparation.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation

open Cslib Cslib.Logic.PL Cslib.Logic.PL.VeriPB

/-- The variable of pigeon `i` and hole `j` is `i n + j`. -/
def name (n : ℕ) (p : Fin (n + 1) × Fin n) : ℕ := (finProdFinEquiv p : ℕ)

theorem name_injective (n : ℕ) : (name n).Injective :=
  Fin.val_injective.comp finProdFinEquiv.injective

-- Cubic-size cutting-planes VeriPB proofs of `PHP^{n+1}_n`.
example (n : ℕ) :
    ∃ P : Proof, check (((CNF.pigeonhole (n + 1) n).relabel (name n)).map Clause.toPB) P = true ∧
      P.steps.length ≤ (n + 1) * (n + 2) ^ 2 ∧ P.size ≤ 4 * ((n + 1) * (n + 2) ^ 2) ∧
      P.isKernel = true :=
  let ⟨P, hP, hlen, _, hsize, hker, _⟩ := exists_check_pigeonhole n.lt_succ_self (name_injective n)
  ⟨P, hP, hlen, hsize, hker⟩

-- No polynomially bounded translation of these cutting-planes VeriPB proofs into LRUP certificates.
example :
    ¬ ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧ ∀ (n s : ℕ) (P : Proof),
      check (((CNF.pigeonhole (n + 1) n).relabel (name n)).map Clause.toPB) P = true →
      P.steps.all Step.IsCP → P.size ≤ s →
      ∃ cert, ((CNF.pigeonhole (n + 1) n).relabel (name n)).checkLRUP cert = true ∧
        min (CNF.lrupHintCount cert.toList) cert.size ≤ g s :=
  not_exists_polynomiallyBounded_checkLRUP_pigeonhole name_injective

-- Every accepted LRUP certificate for these formulas gives an accepted kernel VeriPB proof whose
-- `Proof.size` is polynomially bounded in that of the certificate.
example : ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧
    ∀ (n : ℕ) (cert : Array Std.Tactic.BVDecide.LRAT.IntAction),
    ((CNF.pigeonhole (n + 1) n).relabel (name n)).checkLRUP cert = true →
    ∃ P : Proof, check (((CNF.pigeonhole (n + 1) n).relabel (name n)).map Clause.toPB) P = true ∧
      P.isKernel = true ∧ P.size ≤ g (cert.size + CNF.lrupHintCount cert.toList) :=
  let ⟨g, hg, h⟩ := exists_polynomiallyBounded_check_of_checkLRUP
  ⟨g, hg, fun _ cert hc => h _ _ cert hc le_rfl⟩

-- For every polynomially bounded `g`, some CNF has an accepted kernel VeriPB proof of size `s` and
-- no accepted LRUP certificate of size at most `g s`.
example {g : ℕ → ℕ} (hg : PolynomiallyBounded g) :
    ∃ (φ : CNF ℕ) (s : ℕ) (P : Proof), check (φ.map Clause.toPB) P = true ∧
      P.isKernel = true ∧ P.size ≤ s ∧
      ∀ cert, φ.checkLRUP cert = true → g s < cert.size + CNF.lrupHintCount cert.toList := by
  by_contra h
  push Not at h
  exact not_exists_polynomiallyBounded_checkLRUP_of_check ⟨g, hg, h⟩

end CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation


namespace CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Std.Tactic.BVDecide

/-! ### Boundary witnesses for `Proof.size`, `Proof.isKernel`, and RAT rejection -/

/-- A 3-clause Horn chain `x₀, ¬x₀ ∨ x₁, ¬x₁`. -/
private abbrev horn : CNF ℕ := [[(0, true)], [(0, false), (1, true)], [(1, false)]]

/-- Single-step `.pol` refutation of `horn`: `steps.length = 1` and `hintCount = 0`, yet
`Proof.size = 6` because the five `PolOp`s are charged. -/
private abbrev hornPolProof : Proof := ⟨[.pol [.id 1, .id 2, .add, .id 3, .add]], 4⟩

example : check (horn.map Clause.toPB) hornPolProof = true ∧ hornPolProof.steps.length = 1 ∧
    hintCount hornPolProof.steps = 0 ∧ hornPolProof.isKernel = true ∧ hornPolProof.size = 6 := by
  decide +kernel

/-- A `pbc` proof whose subproof uses a 5-operation `.pol` step: `Proof.size = 10` charges the
outer `pbc`, the nested `.pol` step and its 5 operations, and the concluding `.rup` step and its
2 hints. -/
private abbrev hornPbcProof : Proof :=
  ⟨[.pbc ⟨[(1, (1, true))], 1⟩ [.pol [.id 1, .id 2, .add, .id 4, .add]] 5,
    .rup ⟨[], 1⟩ [.id 6, .id 3]], 7⟩

example : check (horn.map Clause.toPB) hornPbcProof = true ∧ hornPbcProof.isKernel = true ∧
    hornPbcProof.size = 10 := by
  decide +kernel

/-- Top-level hintless `rupSearch` is accepted by `check` but excluded by `Proof.isKernel`. -/
private abbrev hornRupSearchProof : Proof := ⟨[.rupSearch ⟨[], 1⟩], 4⟩

example : check (horn.map Clause.toPB) hornRupSearchProof = true ∧
    hornRupSearchProof.isKernel = false := by
  decide +kernel

/-- Nested hintless `rupSearch` inside `pbc` is accepted by `check` but excluded by
`Proof.isKernel`. -/
private abbrev hornNestedRupSearchProof : Proof :=
  ⟨[.pbc ⟨[(1, (1, true))], 1⟩ [.rupSearch ⟨[], 1⟩] 5, .rup ⟨[], 1⟩ [.id 6, .id 3]], 7⟩

example : check (horn.map Clause.toPB) hornNestedRupSearchProof = true ∧
    hornNestedRupSearchProof.isKernel = false := by
  decide +kernel

/-- Every clause over two variables, with a full-LRAT refutation using RAT steps: accepted by
`CNF.checkLRATRat`, rejected by `CNF.checkLRUP`. -/
private abbrev twoVar : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

private abbrev certRat : Array LRAT.IntAction :=
  #[.addRat 5 #[3] (3, true) #[] #[], .addRat 6 #[-3, 1] (3, false) #[] #[(5, #[1, 2])],
    .addRup 7 #[1] #[6, 5], .addEmpty 8 #[7, 3, 4]]

example : twoVar.checkLRATRat certRat = true ∧ twoVar.checkLRUP certRat = false := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation
end
