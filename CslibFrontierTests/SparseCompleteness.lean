/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.SparseCompleteness

/-! Tests for sparse completeness projections: a caller on a one-gate circuit, and the graph of a
formula with one variable. -/

public section

namespace CslibFrontierTests.SparseCompleteness

open Cslib Cslib.Circuits SparseCompleteness

-- The AND of two guesses, accepted, with one weighted output repeating the acceptance bit: some
-- arc labels of order at most `148 · 5` have its weighted sum as Hamiltonian cycle sum.
example (C : Circuit (fullSignature 2 Bool) 2 2) (hC : C.size = 1) :
    ∃ m ≤ 148 * 5, ∃ lab : Fin m → Fin m → Fin 1 ⊕ Bool,
      ∀ (R : Type) [CommSemiring R] (w : Fin 1 → R),
        (Matrix.of fun p q =>
            Sum.elim w (fun e => if e then 1 else 0) (lab p q)).hamiltonianCycleSum =
          ∑ g, if C.eval fullInterpretation g 0 then
            ∏ j, (if C.eval fullInterpretation g j.succ then w j else 1) else 0 := by
  obtain ⟨m, hm, lab, -, h⟩ := C.exists_hamiltonianCycleSum_labels
  exact ⟨m, by rw [hC] at hm; simpa using hm, lab, fun R _ w => h R w⟩

-- A path with no items has `3` vertices; one variable and no clauses give `3 + 0 + 1` vertices.
example : Fintype.card (PV 0) = 3 := PV.card 0

example : (⟨1, 0, 0, fun _ => 0, fun _ t => t.elim0⟩ : Spec).Sat fun _ => true :=
  fun c => c.elim0

end CslibFrontierTests.SparseCompleteness
