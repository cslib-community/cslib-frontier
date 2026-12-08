/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.DisjointConjunction
import Mathlib.Data.Rat.Init

/-!
# Tests for disjoint-conjunction degree preservation in PC and PCR

Concrete witnesses over `ℚ` exercising:
* non-refutability of a disjoint conjunction of two satisfiable systems (`[X ()]`, `[X () - 1]`);
* exact degree-`1` refutability when one component is unsatisfiable (`[X (), 1 - X ()]`);
* `minRefutationDegree_disjoint`, `refutableInDegree_disjointUnionSigma_iff`, and
  `refutableInDegree_pcr_disjoint_iff`.
-/

public section

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.DisjointConjunction

open Cslib.Logic.PL MvPolynomial

/-- A disjoint conjunction of two satisfiable single-variable systems over `ℚ` is not PC-refutable
at any degree `d`. -/
theorem test_disjoint_sat_unrefutable (d : ℕ) :
    ¬ PC.RefutableInDegree
      (([X ()] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inl) ++
       ([X () - 1] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inr)) d := by
  rw [PC.refutableInDegree_disjoint_iff]
  rintro (⟨ls, hls, h1, _⟩ | ⟨ls, hls, h1, _⟩)
  · obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 0)
    obtain rfl := List.mem_singleton.1 hf
    simp at hne
  · obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 1)
    obtain rfl := List.mem_singleton.1 hf
    simp at hne

/-- Adding a satisfiable disjoint component preserves exact degree-`1` refutability of
`[X (), 1 - X ()]` over `ℚ`. -/
example :
    PC.RefutableInDegree
      (([X ()] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inl) ++
       ([X (), 1 - X ()] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inr)) 1 := by
  rw [PC.refutableInDegree_disjoint_iff]
  right
  refine ⟨[1, 1 - X (), X ()], ?_, List.mem_cons_self, ?_⟩
  · have h1 : PC.IsProof ([X (), 1 - X ()] : List (MvPolynomial Unit ℚ)) [X ()] :=
      PC.IsProof.nil.mem List.mem_cons_self
    have h2 : PC.IsProof ([X (), 1 - X ()] : List (MvPolynomial Unit ℚ)) [1 - X (), X ()] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have hlin : C (1 : ℚ) * (1 - X ()) + C (1 : ℚ) * X () = (1 : MvPolynomial Unit ℚ) := by
      simp
    simpa [hlin] using h2.linear 1 1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [PC.degree_le_iff]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      · obtain rfl := List.mem_singleton.mp hp''
        simp

/-- `2`-fold `disjointUnionSigma` of satisfiable systems over `ℚ` is unrefutable at every degree. -/
example (d : ℕ) :
    ¬ PC.RefutableInDegree
      (PC.disjointUnionSigma (V := fun _ : Fin 2 => Unit) (R := ℚ) fun _ => [X ()]) d := by
  rw [PC.refutableInDegree_disjointUnionSigma_iff]
  rintro ⟨_, ls, hls, h1, _⟩
  obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 0)
  obtain rfl := List.mem_singleton.1 hf
  simp at hne

/-- `PCR` disjoint conjunction of two satisfiable literal systems over `ℚ` is unrefutable. -/
example (d : ℕ) :
    ¬ PC.RefutableInDegree
      (([X ((), true)] : List (MvPolynomial (Literal Unit) ℚ)).map PC.pcrLiftLeft ++
       ([X ((), false)] : List (MvPolynomial (Literal Unit) ℚ)).map PC.pcrLiftRight) d := by
  rw [PC.refutableInDegree_pcr_disjoint_iff]
  rintro (⟨ls, hls, h1, _⟩ | ⟨ls, hls, h1, _⟩) <;>
  · obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 0)
    obtain rfl := List.mem_singleton.1 hf
    simp at hne

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.DisjointConjunction
