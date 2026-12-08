/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity

/-!
# Tests for `QAC0Depth2Parity`

Plain-`import` boundary and non-vacuity witnesses for
`CslibFrontier/Computability/Circuit/Quantum/QAC0Depth2Parity.lean`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Quantum.QAC0Depth2Parity

open Cslib.Quantum

/-- Concrete `place_multiCZ_eq_czOn`, `multiCZ_apply`, and `czOn_apply` witnesses on `Fin 3`,
including both the `-1` all-ones branch and a `+1` non-all-ones branch. -/
example :
    let e : Fin 2 ↪ Fin 3 :=
      ⟨fun i => if i = 0 then 0 else 2, by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp at h ⊢⟩
    place e (multiCZ 2) = czOn (Finset.univ.image e) ∧
    (multiCZ 2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (fun _ => true) (fun _ => true) = -1 ∧
    (czOn ({0, 2} : Finset (Fin 3)) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      (fun i => i != 1) (fun i => i != 1) = -1 ∧
    (czOn ({0, 2} : Finset (Fin 3)) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      (fun i => i == 0) (fun i => i == 0) = 1 := by
  refine ⟨place_multiCZ_eq_czOn _, ?_, ?_, ?_⟩
  · rw [multiCZ_apply]
    simp
  · rw [czOn_apply]
    simp
  · rw [czOn_apply]
    simp

/-- Concrete `parityInput` wire layout check for `n = 2, a = 1`: input bits on wires `0, 1`,
target/control bit on wire `2`, and clean ancilla `false` on wire `3`. -/
example :
    let x : Fin 2 → Bool := fun i => i == 0
    parityInput 2 1 x true 0 = true ∧
    parityInput 2 1 x true 1 = false ∧
    parityInput 2 1 x true 2 = true ∧
    parityInput 2 1 x true 3 = false := by
  decide

/-- Concrete `singleLayer_mul`, `singleLayer_one`, `QACLayer.unitary_apply_eq_prod`, and
`Depth2QAC.eval` boundary test: a plain-`import` client proves the trivial `Depth2QAC 4` circuit
acts as the identity on every `ket z`, and is rejected by both impossibility bounds. -/
example (z : Fin 4 → Bool) :
    let emptyL : QACLayer 4 :=
      ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    let idC : Depth2QAC (3 + 1 + 0) :=
      ⟨fun _ => 1, emptyL, fun _ => 1, emptyL, fun _ => 1⟩
    singleLayer (fun _ : Fin 4 => (1 : Gate 1)) * singleLayer (fun _ : Fin 4 => (1 : Gate 1)) = 1 ∧
    idC.eval (ket z) = ket z ∧
    ¬ CleanlyComputesFanout 3 0 idC ∧ ¬ CleanlyComputesParity 3 0 idC := by
  intro emptyL idC
  have hL : emptyL.unitary = 1 := Subtype.ext <| Matrix.ext fun y x => by
    rw [QACLayer.unitary_apply_eq_prod, OneMemClass.coe_one, Matrix.one_apply]
    simp [emptyL]
  have hmul :
      singleLayer (fun _ : Fin 4 => (1 : Gate 1)) *
        singleLayer (fun _ : Fin 4 => (1 : Gate 1)) = 1 := by
    rw [singleLayer_mul]
    simpa [mul_one] using (singleLayer_one (N := 4))
  have heval : idC.eval (ket z) = ket z := by
    rw [Depth2QAC.eval, Depth2QAC.unitary]
    dsimp only [idC]
    rw [singleLayer_one, hL, mul_one, mul_one, mul_one, mul_one, unitaryEquiv_one]
  exact ⟨hmul, heval, no_depth2QAC_clean_fanout (by decide) _,
    no_depth2QAC_clean_parity (by decide) _⟩

/-- Sharpness witness at `n = 2, a = 0`: `Parity_2` and `Fanout_2` are both cleanly computable
in depth-2 `QAC⁰` with `0` ancillas; a witnessing `Parity_2` circuit flips `b` on `(1, 0)` while
preserving `b` on `(1, 1)`, and a witnessing `Fanout_2` circuit flips `(0, 1)` to `(1, 0)` when
the control bit is `true`. -/
example :
    (∃ C : Depth2QAC (2 + 1 + 0),
      CleanlyComputesParity 2 0 C ∧
      C.eval (ket (parityInput 2 0 (fun i => i == 0) false)) =
        ket (parityInput 2 0 (fun i => i == 0) true) ∧
      C.eval (ket (parityInput 2 0 (fun _ => true) false)) =
        ket (parityInput 2 0 (fun _ => true) false)) ∧
    (∃ C : Depth2QAC (2 + 1 + 0),
      CleanlyComputesFanout 2 0 C ∧
      C.eval (ket (parityInput 2 0 (fun i => i == 1) true)) =
        ket (parityInput 2 0 (fun i => i == 0) true)) := by
  constructor
  · obtain ⟨C, hC⟩ := exists_depth2QAC_clean_parity_two
    refine ⟨C, hC, ?_, ?_⟩
    · have h1 := hC (fun i => i == 0) false
      have hp : Cslib.parity 2 (fun i : Fin 2 => i == 0) = true := by decide
      simpa [hp] using h1
    · have h2 := hC (fun _ => true) false
      have hp : Cslib.parity 2 (fun _ : Fin 2 => true) = false := by decide
      simpa [hp] using h2
  · obtain ⟨C, hC⟩ := (cleanlyComputesParity_iff_fanout 2 0).mp exists_depth2QAC_clean_parity_two
    refine ⟨C, hC, ?_⟩
    have h1 := hC (fun i => i == 1) true
    have hxor : (fun i : Fin 2 => (i == 1) ^^ true) = fun i : Fin 2 => i == 0 := by decide
    rwa [hxor] at h1

end CslibFrontierTests.Computability.Circuit.Quantum.QAC0Depth2Parity
