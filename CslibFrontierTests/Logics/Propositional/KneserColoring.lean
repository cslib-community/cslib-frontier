/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.KneserColoring

/-!
# Tests for Kneser graph coloring CNF formulas
-/

public section

namespace Cslib.Logic.PL.Tests.KneserColoring

open Cslib.Logic.PL CNF

/-! ## Small exact clause-count and threshold checks -/

example : (kneserColoringCNF 3 1 2).length = 9 := by
  rw [kneserColoringCNF_length]
  decide

example : (kneserColoringCNF 5 2 2).length = 40 := by
  rw [kneserColoringCNF_length]
  decide

example : (kneserColoringCNF 5 2 3).length = 55 := by
  rw [kneserColoringCNF_length]
  decide

example : ∀ cl ∈ kneserColoringCNF 5 2 3, cl.length ≤ 3 := fun _ h =>
  (length_le_of_mem_kneserColoringCNF h).trans (by decide)

/-! ## Petersen graph `KG(5, 2)`: critical UNSAT at `c = 2`, SAT witness at `c = 3` -/

example : ¬ (kneserColoringCNF 5 2 2).Satisfiable :=
  not_satisfiable_kneserColoringCNF (n := 5) (k := 2) (by omega) (by omega)

example : (kneserColoringCNF 5 2 3).Satisfiable :=
  (satisfiable_kneserColoringCNF_iff (n := 5) (k := 2) (c := 3) (by omega) (by omega)).2
    (by omega)

/-- Explicit proper 3-coloring of the Petersen graph `KG(5, 2)`. -/
def petersenColor (S : {S : Finset (Fin 5) // S.card = 2}) : Fin 3 :=
  if (0 : Fin 5) ∈ S.val then 0 else if (1 : Fin 5) ∈ S.val then 1 else 2

/-- `petersenColor` satisfies `kneserColoringCNF 5 2 3`. -/
lemma petersenColor_eval :
    (kneserColoringCNF 5 2 3).eval (fun p => decide (petersenColor p.1 = p.2)) = true := by
  rw [eval_kneserColoringCNF_eq_true_iff]
  refine ⟨fun S => ⟨petersenColor S, by simp⟩, fun S T j hdisj hS hT => ?_⟩
  simp only [decide_eq_true_eq] at hS hT
  have heq : petersenColor S = petersenColor T := hS.trans hT.symm
  by_contra hne
  have hsub234 : ∀ (A : Finset (Fin 5)), (0 : Fin 5) ∉ A → (1 : Fin 5) ∉ A →
      A ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
    intro A h0 h1 i hi
    fin_cases i <;> simp_all
  unfold petersenColor at heq
  split_ifs at heq
  · exact Finset.disjoint_left.1 hdisj ‹(0 : Fin 5) ∈ S.val› ‹(0 : Fin 5) ∈ T.val›
  · contradiction
  · contradiction
  · contradiction
  · exact Finset.disjoint_left.1 hdisj ‹(1 : Fin 5) ∈ S.val› ‹(1 : Fin 5) ∈ T.val›
  · contradiction
  · contradiction
  · contradiction
  · have hA : S.val ⊆ ({2, 3, 4} : Finset (Fin 5)) := hsub234 S.val ‹_› ‹_›
    have hB : T.val ⊆ ({2, 3, 4} : Finset (Fin 5)) := hsub234 T.val ‹_› ‹_›
    have hcard_un : (S.val ∪ T.val).card ≤ ({2, 3, 4} : Finset (Fin 5)).card :=
      Finset.card_le_card (Finset.union_subset hA hB)
    rw [Finset.card_union_of_disjoint hdisj, S.property, T.property] at hcard_un
    have : ({2, 3, 4} : Finset (Fin 5)).card ≤ 3 := by decide
    omega

example : (kneserColoringCNF 5 2 3).Satisfiable :=
  ⟨fun p => decide (petersenColor p.1 = p.2), petersenColor_eval⟩

/-! ## Additional small cases (`KG(3, 1)`, `KG(4, 2)`) and `k = 1` pigeonhole isomorphism -/

example : ¬ (kneserColoringCNF 3 1 2).Satisfiable :=
  not_satisfiable_kneserColoringCNF (n := 3) (k := 1) (by omega) (by omega)

example : (kneserColoringCNF 3 1 3).Satisfiable :=
  (satisfiable_kneserColoringCNF_iff (n := 3) (k := 1) (c := 3) (by omega) (by omega)).2
    (by omega)

example : ¬ (kneserColoringCNF 4 2 1).Satisfiable :=
  not_satisfiable_kneserColoringCNF (n := 4) (k := 2) (by omega) (by omega)

example : (kneserColoringCNF 4 2 2).Satisfiable :=
  (satisfiable_kneserColoringCNF_iff (n := 4) (k := 2) (c := 2) (by omega) (by omega)).2
    (by omega)

example :
    ((pigeonhole 3 2).relabel (Prod.map (singletonEquiv 3) id)).length = 9 := by
  rw [relabel_pigeonhole_eq, kneserColoringCNF_length]
  decide

end Cslib.Logic.PL.Tests.KneserColoring
