/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all`: the kernel evaluates `certify` and its private helpers (`order`, `step`,
-- `bound`, `Pref`, …), whose bodies are not exposed.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling
import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackDP
-- `import all`: the kernel evaluates `propagate` and its private helpers (`Inst.run`,
-- `Inst.emit`, `Inst.backAll`, `Inst.remAll`, …), whose bodies are not exposed.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackPropagator
-- `import all`: the kernel evaluates `Inst.propagate` and its private helpers (`Inst.emit`,
-- `Inst.forward`, `Inst.backAll`, `Inst.remAll`, …), whose bodies are not exposed.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick
import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrickProof
-- `import all`: the kernel evaluates `certify` and its private helpers (`visit`, `live`,
-- `dead`, `longest`, `Ctx`, `Run`, …), whose bodies are not exposed.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.LongestPath
import Mathlib.Data.Fin.VecNotation

/-! # Kernel-decided VeriPB dynamic programming and knapsack propagator clients -/

set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBIntervalSchedulingDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBIntervalSchedulingDecide

open Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Graph
  Cslib.Logic.PL.VeriPB.IntervalScheduling

/-- The starts. -/
def a : Fin 5 → ℕ := ![0, 1, 3, 2, 4]

/-- The finishes: `[0, 3)`, `[1, 4)`, `[3, 6)`, `[2, 5)` and the empty `[4, 4)`. -/
def f : Fin 5 → ℕ := ![3, 4, 6, 5, 4]

/-- The values. -/
def v : Fin 5 → ℕ := ![5, 1, 8, 4, 0]

/-- The checker accepts the proof of the dynamic program. -/
theorem accepted :
    checkRed (cliqueConstraints (compat a f)) (some (negProfit v)) (certify a f v).proof =
      true := by
  decide +kernel

theorem optimum_eq : (certify a f v).optimum = 13 := by decide +kernel

/-- **The optimum is `13`**: `[0, 3)` and `[3, 6)`, and no better set of disjoint intervals. -/
theorem isGreatest :
    IsGreatest ((fun S : Finset (Fin 5) => ∑ i ∈ S, v i) ''
      {S : Finset (Fin 5) |
        (S : Set (Fin 5)).Pairwise fun i j => min (f i) (f j) ≤ max (a i) (a j)}) 13 :=
  optimum_eq ▸ isGreatest_of_checkRed_certify accepted

/-- With no intervals, the optimum is `0`. -/
example : checkRed (cliqueConstraints (compat ![] ![])) (some (negProfit ![]))
    (certify ![] ![] ![]).proof = true ∧ (certify ![] ![] ![]).optimum = 0 := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBIntervalSchedulingDecide
end

/-! ## Logics/Propositional/VeriPBLongestPathDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBLongestPathDecide

open Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.LongestPath

/-- The sources of the edges `3 → 1`, `1 → 0`, `3 → 2`, `2 → 0`, `1 → 2`, `1 → 4` and `4 → 2`. -/
def src : Fin 7 → Fin 5 := ![3, 1, 3, 2, 1, 1, 4]

/-- The targets of the edges. -/
def dst : Fin 7 → Fin 5 := ![1, 0, 2, 0, 2, 4, 2]

/-- The lengths of the edges. -/
def c : Fin 7 → ℕ := ![2, 3, 4, 1, 5, 2, 7]

/-- The graph is acyclic: positions in the order `3, 1, 4, 2, 0` increase along every edge. -/
theorem acyclic : Relation.Acyclic fun u v => ∃ e, src e = u ∧ dst e = v := by
  have hstep : ∀ e, (![4, 1, 3, 0, 2] (src e) : ℕ) < ![4, 1, 3, 0, 2] (dst e) := by decide
  have key : ∀ u v, Relation.TransGen (fun u v => ∃ e, src e = u ∧ dst e = v) u v →
      (![4, 1, 3, 0, 2] u : ℕ) < ![4, 1, 3, 0, 2] v := by
    intro u v h
    induction h with
    | single h => obtain ⟨e, rfl, rfl⟩ := h; exact hstep e
    | tail _ h ih => obtain ⟨e, rfl, rfl⟩ := h; exact ih.trans (hstep e)
  exact ⟨fun v h => lt_irrefl _ (key v v h)⟩

/-- The checker accepts the proof of the dynamic program from `3` to `0`. -/
theorem accepted :
    checkRed (formula src dst 3 0) (some (negProfit c)) (certify src dst c 3 0).proof = true := by
  decide +kernel

theorem optimum_eq : (certify src dst c 3 0).optimum = some 12 := by decide +kernel

/-- **The longest walk from `3` to `0` has length `12`**: `3 → 1 → 4 → 2 → 0`. -/
theorem isGreatest :
    IsGreatest ((fun l => (l.map c).sum) '' {l | IsWalk src dst 3 l 0}) 12 :=
  (isGreatest_of_checkRed_certify acyclic accepted).1 12 optimum_eq

/-- **There is no walk from `4` to `1`.** -/
theorem no_walk (l : List (Fin 7)) : ¬ IsWalk src dst 4 l 1 :=
  (isGreatest_of_checkRed_certify (c := c) acyclic (by decide +kernel)).2 (by decide +kernel) l

end CslibFrontierTests.Logics.Propositional.VeriPBLongestPathDecide
end

/-! ## Logics/Propositional/VeriPBKnapsackPropagatorDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsackPropagatorDecide

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack

/-- The weights. -/
def w : Fin 4 → ℕ := ![3, 4, 5, 2]

/-- The profits. -/
def p : Fin 4 → ℕ := ![4, 5, 6, 3]

/-- The domains: item `1` fixed to `1`, the others free. -/
def dom : Fin 4 → Option Bool := ![none, some true, none, none]

theorem removed_eq : (propagate w p 7 9 dom).removed = [(3, true), (2, true), (0, false)] := by
  decide +kernel

/-- The checker accepts the proof, as `checkRed_propagate` says of every instance. -/
example : checkRed (propFormula w p 7 9) none (propagate w p 7 9 dom).proof
    (some (List.range 4)) = true := by
  decide +kernel

/-- **Item `2` cannot be taken**: with item `1` taken, no set of weight at most `7` and profit at
least `9` contains item `2`. -/
example : ¬ Supported w p 7 9 dom 2 true :=
  ((mem_removed_iff w p 7 9 dom 2 true).1 (by rw [removed_eq]; decide)).2

/-- **Item `0` must be taken.** -/
example : ¬ Supported w p 7 9 dom 0 false :=
  ((mem_removed_iff w p 7 9 dom 0 false).1 (by rw [removed_eq]; decide)).2

/-- **Taking item `0` is supported**, the value not being removed. -/
example : Supported w p 7 9 dom 0 true := by
  by_contra h
  have := (mem_removed_iff w p 7 9 dom 0 true).2 ⟨.inl rfl, h⟩
  rw [removed_eq] at this
  simp at this

/-- **An unjustified removal is rejected**: appending `x₁ ⇒ x₀ ≠ 1`, which no RUP step derives,
makes the checker reject the proof. -/
example : checkRed (propFormula w p 7 9) none
    ⟨(propagate w p 7 9 dom).proof.steps ++ [.step (.rup (clause [(1, false), (0, false)]) [.neg])],
      .noClaim⟩ (some (List.range 4)) = false := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsackPropagatorDecide
end

/-! ## Logics/Propositional/VeriPBKnapsackTrickDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsackTrickDecide

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack.Trick

/-- The instance. -/
def J : Inst :=
  ⟨2, fun j => [2, 3].getD j 0, fun j => [1, 2].getD j 0,
    fun j => [[(0, true), (1, true), (2, true)], [(0, true), (1, true)]].getD j [],
    [(0, true), (1, true), (2, true), (3, true), (4, true)], [(2, true), (3, true)]⟩

theorem removed_eq : J.propagate.removed = [(0, 1)] := by decide +kernel

theorem removedW_eq : J.propagate.removedW = [0, 1, 2] := by decide +kernel

theorem removedP_eq : J.propagate.removedP = [1] := by decide +kernel

/-- The checker accepts the proof, as `Inst.checkRed_propagate` says of every instance. -/
example : checkRed J.formula none J.propagate.proof (some J.pres) = true := by
  decide +kernel

/-- **`x₀ = 1` is unsupported**: no solution takes it. -/
example : ¬ J.SupportedN 0 1 :=
  (J.mem_removed_iff.1 (by rw [removed_eq]; decide)).2.2

/-- **`W = 2` is unsupported.** -/
example : ¬ J.SupportedS false 2 :=
  (J.mem_removedW_iff.1 (by rw [removedW_eq]; decide)).2

/-- **`x₀ = 2` is supported**, the value not being removed. -/
example : J.SupportedN 0 2 := by
  by_contra h
  have := J.mem_removed_iff.2 ⟨by decide, by decide, h⟩
  rw [removed_eq] at this
  simp at this

/-- **An unjustified removal is rejected**: appending `[x₀ ≠ 0]`, which no RUP step derives,
makes the checker reject the proof. -/
example : checkRed J.formula none
    ⟨J.propagate.proof.steps ++ [.step (.rup (Knapsack.clause [(0, false)]) [.neg])], .noClaim⟩
    (some J.pres) = false := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsackTrickDecide
end
