/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.CarrySave

/-!
# Client tests for `CslibFrontier.Logics.Propositional.Frege.CarrySave`

Exercises sized tautology compilation (`derivesIn_tautSubst`), carry-save tree size bounds
(`csaTree`, `pairSizeLe_csaTreePairs`), and Frege proofs of binary arithmetic laws
(`grows_addBin_comm`, `grows_constBin_add`, `grows_not_leBin_constBin`) on concrete instances
from a strict `module` client.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.CarrySave

open Cslib.Logic.PL
open Cslib.Logic.PL.Frege
open Cslib.Logic.PL.Frege.CarrySave

example (A : Formula ℕ) (hA : A.size ≤ 5) :
    DerivesIn ([] : List (Formula ℕ)) (Formula.imp A A) (tautBound 1 3 * 6) := by
  let ψ : Formula (Fin 1) := Formula.imp (Formula.var 0) (Formula.var 0)
  have hψ : ∀ σ : Fin 1 → Bool, ψ.eval σ = true := fun σ => by simp [ψ]
  have hsz : ψ.size = 3 := by simp [ψ, Proposition.size]
  have h := derivesIn_tautSubst (Γ := []) (M := 5) ψ hψ (fun _ : Fin 1 => A) (fun _ => hA)
  rw [hsz] at h
  exact h

example : PairSizeLe (csaTree 2 [Formula.var (0 : ℕ), Formula.var 1]) (256 ^ 1 * 2) := by
  refine pairSizeLe_csaTreePairs (b := 2) (M := 2) (by omega) _ fun P hP => ?_
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hP
  obtain ⟨a, rfl | rfl, rfl⟩ := hP <;>
    exact ⟨fun r => (size_bitToBin_le 2 _ r).trans (by simp [Proposition.size]),
      fun r => by rw [size_zeroBin]; omega⟩

example :
    ∃ L', GrowsSize ([] : List (Formula (Fin 0))) [] L'
        ((2 * 2 + 1) * (bitStepConst * (workSize 2 3 + 1))) ∧
      BinEqIn L' (addBin (constBin 2 1) (constBin 2 2)) (addBin (constBin 2 2) (constBin 2 1)) := by
  obtain ⟨L', g', hEq, -⟩ := grows_addBin_comm (V := Fin 0) Frege.IsProof.nil
    (constBin 2 1) (constBin 2 2) (size_constBin_le 2 1) (size_constBin_le 2 2)
  exact ⟨L', g', hEq⟩

example :
    ∃ L', GrowsSize ([] : List (Formula (Fin 0))) [] L' ((3 + 1) * tautBound 0 (200 * (3 + 2))) ∧
      BinEqIn L' (addBin (constBin 3 2) (constBin 3 3)) (constBin 3 5) ∧
      Proposition.neg (addCarryOut (constBin 3 2) (constBin 3 3)) ∈ L' :=
  grows_constBin_add (V := Fin 0) Frege.IsProof.nil (b := 3) (k₁ := 2) (k₂ := 3) (by decide)

example :
    ∃ L', GrowsSize ([] : List (Formula (Fin 0))) [] L' (tautBound 0 (100 * (3 + 2))) ∧
      Proposition.neg (leBin (constBin 3 5) (constBin 3 3)) ∈ L' :=
  grows_not_leBin_constBin (V := Fin 0) Frege.IsProof.nil (b := 3) (k₁ := 5) (k₂ := 3)
    (by decide) (by decide)

end CslibFrontierTests.Logics.Propositional.Frege.CarrySave
