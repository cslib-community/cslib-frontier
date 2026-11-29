/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF

/-! Incidence-graph 2-CNF tests: the number of inputs, two values, and restriction. -/

public section

namespace CslibFrontierTests.IncidenceCNF

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF

-- `K_4` has four vertex bits and six edge bits.
example : Fintype.card (Var (Fin 4)) = 10 := by rw [card_var]; rfl

-- Marking everything is a vertex cover.
example : H (Fin 3) (fun _ => true) = true := (H_eq_true_iff _).mpr fun _ => .inl rfl

-- Marking nothing is not: the edge `{0, 1}` is uncovered.
example : H (Fin 2) (fun _ => false) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  rcases (H_eq_true_iff _).mp h ⟨s(0, 1), by simp⟩ with h | h
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true (h 0 (Sym2.mem_mk_left _ _))

-- A circuit for `P` on four vertices gives one on three.
example (K : Type) [Field K] {s : ℕ} (h : Arithmetic.ComputedWithin (P (Fin 4) K) s) :
    Arithmetic.ComputedWithin (P (Fin 3) K) (5 * s) :=
  computedWithin_P_of_embedding ⟨Fin.castSucc, Fin.castSucc_injective _⟩ h

end CslibFrontierTests.IncidenceCNF
