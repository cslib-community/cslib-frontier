/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.SolveInput
import Mathlib.Combinatorics.Matroid.Constructions

/-!
# A complete native matroid intersection starting from dirty memory

Two free matroids on one element force a successful augmentation followed by a stopping phase.
The output word begins at 57 and ends at one. The distance workspace holds a tight partition.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionSolve

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private abbrev b : Block := ⟨0, 1⟩
private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def ask : Code .standard 9 := .op (.const 8 1)
private def M : Matroid (Fin 1) := Matroid.freeOn Set.univ

private theorem routine : IndepRoutine g 6 32 1 b (fun _ => true) ask := by
  constructor
  intro S d _ _ _
  exact ⟨d.set 8 1, 1, Exec.const (by decide), le_rfl, by change (d.set 8 1).regs 8 = 1; simp,
    fun i _ hi => Function.update_of_ne hi _ _, fun _ _ => rfl⟩

example : ∃ (s C : ℕ) (code : Code .standard (4 + ((13 + searchRegisters s 9) +
    (13 + searchRegisters s 9)))) (d z : Data (4 + ((13 + searchRegisters s 9) +
    (13 + searchRegisters s 9)))),
    (∀ j, d.mem j = 57) ∧ ExecWithin 6 code d z (9 + 2 * (4 + C * 16 +
      (13 + searchRegisters s 9) + 3)) ∧ z.mem 0 = 1 ∧
      CertifiedOutput M M Finset.univ 1 10 z.mem := by
  obtain ⟨s, C, fr, args, _, dis, solvers⟩ := exists_solver_code
  obtain ⟨code, run⟩ := solvers g ask ask
  obtain ⟨d, dm, hb, p, setup⟩ := exists_solver_input (w := 6) fr args dis g b 1 10
    (fun _ => 57) (fun _ => by decide) (by decide) (by decide)
  have correct (S : Finset (Fin b.length)) : true = true ↔ M.Indep (S : Set (Fin b.length)) := by
    simp [M, Matroid.freeOn_indep_iff]
  obtain ⟨z, I, hz, bits, cert⟩ := run b (fun _ => true) (fun _ => true) 1 10 d correct correct hb
    p setup routine routine (by decide) (by decide) (by decide) (by decide)
  obtain ⟨U, mask, hmax, rank⟩ := cert
  have both : IsCommonIndep M M (Finset.univ : Finset (Fin 1)) := ⟨(correct _).mp rfl,
    (correct _).mp rfl⟩
  have hall := Finset.eq_of_subset_of_card_le (Finset.subset_univ I) (hmax.2.2 _ (by rfl) both)
  subst I
  exact ⟨s, C, code, d, z, fun j => congrFun dm j, hz, by
    simpa [Block.read, b, membership] using bits (0 : Fin 1), U, mask, hmax, rank⟩

end CslibFrontierTests.MatroidIntersectionSolve
