/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Problems.SuccinctGraph

/-!
# Tests for `SuccinctConn` and `SuccinctSTConn`

Kernel-checked strict-`module` tests (without `import all`, `sorry`, `axiom`, or `native_decide`)
exercising `CslibFrontier.Computability.Complexity.Problems.SuccinctGraph`:

1. **Connected and reachable witness (`completeGraph1`):** 1-bit complete graph `K₂` via
   `x₀ ∨ ¬x₀`, verifying `completeGraph1 ∈ SuccinctConn`,
   `⟨completeGraph1, [false], [true]⟩ ∈ SuccinctSTConn`, and looplessness despite
   `rawAdj [false] [false] = true`.
2. **Disconnected and unreachable witness (`emptyGraph1`):** 1-bit empty graph `E₂` via
   `x₀ ∧ ¬x₀`, verifying `emptyGraph1 ∉ SuccinctConn` and
   `⟨emptyGraph1, [false], [true]⟩ ∉ SuccinctSTConn`.
3. **Asymmetric circuit symmetrization and short-input padding (`asymGraph1`):** raw circuit
   `¬x₀ ∧ x₁` firing only on `([false], [true])` and not on `([true], [false])`, verifying
   undirected adjacency in both directions, membership in `SuccinctConn`, and independent
   right-zero-padding on short `u` (`rawAdj [] [true] = true`).
4. **Ill-formed arity boundary (`illFormedGraph`):** circuit with 1 input for `numBits = 1`
   (`1 ≠ 2 * 1`) is rejected by both `SuccinctConn` and `SuccinctSTConn`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.SuccinctGraph

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Constant-`true` 2-input De Morgan circuit `x₀ ∨ ¬x₀`. -/
@[expose] def trueCirc2 : Circuit signature 2 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.or, ![.input 0, .gate 0]⟩,
    ![.gate 1]⟩

/-- Constant-`false` 2-input De Morgan circuit `x₀ ∧ ¬x₀`. -/
@[expose] def falseCirc2 : Circuit signature 2 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.and, ![.input 0, .gate 0]⟩,
    ![.gate 1]⟩

/-- Asymmetric 2-input De Morgan circuit `¬x₀ ∧ x₁`. -/
@[expose] def asymCirc2 : Circuit signature 2 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.and, ![.gate 0, .input 1]⟩,
    ![.gate 1]⟩

/-- 1-bit complete graph `K₂` (`2` vertices, all pairs adjacent). -/
@[expose] def completeGraph1 : SuccinctGraphInstance := ⟨1, ⟨2, trueCirc2⟩⟩

/-- 1-bit empty graph `E₂` (`2` isolated vertices). -/
@[expose] def emptyGraph1 : SuccinctGraphInstance := ⟨1, ⟨2, falseCirc2⟩⟩

/-- 1-bit graph defined by asymmetric raw circuit `¬x₀ ∧ x₁`. -/
@[expose] def asymGraph1 : SuccinctGraphInstance := ⟨1, ⟨2, asymCirc2⟩⟩

/-- Ill-formed succinct graph (`circuit.fst = 1 ≠ 2 * 1`). -/
@[expose] def illFormedGraph : SuccinctGraphInstance :=
  ⟨1, ⟨1, ⟨Program.empty (σ := signature), ![.input 0]⟩⟩⟩

private theorem bit1_cases (u : Fin 1 → Bool) : u = ![false] ∨ u = ![true] := by
  cases h : u 0
  · left
    funext i
    fin_cases i
    exact h
  · right
    funext i
    fin_cases i
    exact h

private theorem ofList1_eq (b : Bool) : BitString.ofList 1 [b] = ![b] := by
  funext i
  fin_cases i
  rfl

/-- `K₂` lies in `SuccinctConn`, `([false], [true])` lies in `SuccinctSTConn`, and the simple
graph remains loopless even though `rawAdj [false] [false] = true`. -/
example :
    completeGraph1 ∈ SuccinctConn ∧
    (⟨completeGraph1, [false], [true]⟩ : SuccinctSTGraphInstance) ∈ SuccinctSTConn ∧
    completeGraph1.rawAdj [false] [false] = true ∧
    ¬completeGraph1.toSimpleGraph.Adj ![false] ![false] := by
  have hne : (![false] : Fin 1 → Bool) ≠ ![true] := fun h => by
    have := congrFun h 0
    cases this
  have hadj01 : completeGraph1.toSimpleGraph.Adj ![false] ![true] := ⟨hne, by decide⟩
  have hconn : completeGraph1.toSimpleGraph.Connected := by
    refine ⟨fun u v => ?_⟩
    rcases bit1_cases u with rfl | rfl <;> rcases bit1_cases v with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj01.reachable
    · exact hadj01.reachable.symm
    · exact SimpleGraph.Reachable.refl _
  refine ⟨⟨rfl, hconn⟩, ⟨⟨rfl, rfl, rfl⟩, ?_⟩, by decide, fun h => h.1 rfl⟩
  change completeGraph1.toSimpleGraph.Reachable (BitString.ofList 1 [false])
    (BitString.ofList 1 [true])
  rw [ofList1_eq, ofList1_eq]
  exact hadj01.reachable

/-- `E₂` is neither connected nor `(0, 1)`-reachable. -/
example :
    emptyGraph1 ∉ SuccinctConn ∧
    (⟨emptyGraph1, [false], [true]⟩ : SuccinctSTGraphInstance) ∉ SuccinctSTConn := by
  have hnoAdj : ∀ u v : Fin 1 → Bool, ¬emptyGraph1.toSimpleGraph.Adj u v := by
    intro u v ⟨_, h⟩
    rcases bit1_cases u with rfl | rfl <;> rcases bit1_cases v with rfl | rfl <;>
      exact absurd h (by decide)
  have hnoReach : ¬emptyGraph1.toSimpleGraph.Reachable ![false] ![true] := by
    have hwalk : ∀ {u v : Fin 1 → Bool}, emptyGraph1.toSimpleGraph.Walk u v → u = v := by
      intro u v w
      induction w with
      | nil => rfl
      | cons hadj _ _ => exact absurd hadj (hnoAdj _ _)
    rintro ⟨w⟩
    have := congrFun (hwalk w) 0
    cases this
  refine ⟨fun ⟨_, hc⟩ => hnoReach (hc.preconnected ![false] ![true]), fun ⟨_, hr⟩ => ?_⟩
  change emptyGraph1.toSimpleGraph.Reachable (BitString.ofList 1 [false])
    (BitString.ofList 1 [true]) at hr
  rw [ofList1_eq, ofList1_eq] at hr
  exact hnoReach hr

/-- Asymmetric raw circuit (`rawAdj [false] [true] = true`, `rawAdj [true] [false] = false`)
symmetrizes to an undirected edge in both directions, yields a connected `SuccinctConn` instance,
and independently right-pads short `u` with `false` rather than shifting `v` left. -/
example :
    asymGraph1.rawAdj [false] [true] = true ∧
    asymGraph1.rawAdj [true] [false] = false ∧
    asymGraph1.rawAdj [] [true] = true ∧
    asymGraph1.rawAdj [] [] = false ∧
    asymGraph1.toSimpleGraph.Adj ![true] ![false] ∧
    asymGraph1 ∈ SuccinctConn := by
  have hne : (![true] : Fin 1 → Bool) ≠ ![false] := fun h => by
    have := congrFun h 0
    cases this
  have hadj10 : asymGraph1.toSimpleGraph.Adj ![true] ![false] := ⟨hne, by decide⟩
  have hconn : asymGraph1.toSimpleGraph.Connected := by
    refine ⟨fun u v => ?_⟩
    rcases bit1_cases u with rfl | rfl <;> rcases bit1_cases v with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj10.reachable.symm
    · exact hadj10.reachable
    · exact SimpleGraph.Reachable.refl _
  exact ⟨by decide, by decide, by decide, by decide, hadj10, ⟨rfl, hconn⟩⟩

/-- Ill-formed arity (`1 ≠ 2 * 1`) excludes an instance from both `SuccinctConn` and
`SuccinctSTConn`. -/
example :
    illFormedGraph ∉ SuccinctConn ∧
    (⟨illFormedGraph, [false], [false]⟩ : SuccinctSTGraphInstance) ∉ SuccinctSTConn :=
  ⟨fun ⟨hwf, _⟩ => (by cases hwf), fun ⟨⟨hwf, _, _⟩, _⟩ => (by cases hwf)⟩

end CslibFrontierTests.Computability.Complexity.Problems.SuccinctGraph
