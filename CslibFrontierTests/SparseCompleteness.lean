/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.SparseCompleteness

/-! Tests for sparse completeness projections: the AND of two guesses, whose only accepted guess
contributes its weight, and a formula with one variable. -/

public section

namespace CslibFrontierTests.SparseCompleteness

open Cslib Cslib.Circuits SparseCompleteness

/-- The AND of two guesses, as its acceptance bit and as its one weighted output. -/
@[expose] def andCircuit : Circuit (fullSignature 2 Bool) 2 2 :=
  ⟨Program.gate Program.empty ⟨.fn fun x => x 0 && x 1, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

theorem andCircuit_eval (g : Fin 2 → Bool) (i : Fin 2) :
    andCircuit.eval fullInterpretation g i = (g 0 && g 1) :=
  rfl

-- Its labels have order at most `148 · 5`, the weight labels exactly one arc, and the
-- Hamiltonian cycle sum is the weight `w`: the guess `(true, true)` contributes `w`, and the
-- three rejected guesses contribute nothing.
example (R : Type) [CommSemiring R] (w : R) :
    ∃ m ≤ 148 * 5, ∃ lab : Fin m → Fin m → Fin 1 ⊕ Bool,
      (∀ j, ∃! pq : Fin m × Fin m, lab pq.1 pq.2 = .inl j) ∧
      (Matrix.of fun p q => Sum.elim (fun _ => w) (fun e => if e then 1 else 0)
        (lab p q)).hamiltonianCycleSum = w := by
  obtain ⟨m, hm, lab, hlab, h⟩ := andCircuit.exists_hamiltonianCycleSum_labels
  refine ⟨m, hm, lab, hlab, ?_⟩
  rw [h R fun _ => w, Finset.sum_eq_single fun _ => true]
  · simp [andCircuit_eval]
  · intro g _ hg
    have h0 : (g 0 && g 1) = false := by
      by_contra hc
      refine hg (funext fun i => ?_)
      fin_cases i <;> simp_all
    simp [andCircuit_eval, h0]
  · simp

-- A path with no items has `3` vertices; with one variable and no clauses every assignment
-- satisfies the formula.
example : Fintype.card (PV 0) = 3 := PV.card 0

example : (⟨1, 0, 0, fun _ => 0, fun _ t => t.elim0⟩ : Spec).Sat fun _ => true :=
  fun c => c.elim0

end CslibFrontierTests.SparseCompleteness
