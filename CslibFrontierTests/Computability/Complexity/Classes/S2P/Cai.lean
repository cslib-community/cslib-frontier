/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Complexity.Classes.S2P.Cai

/-!
# Tests for `S2P.Cai`

Non-vacuity and concrete client witnesses for the Cai–Sengupta collapse `NP ⊆ P/poly ⇒ PH = S₂P`
and the unconditional fixed-polynomial circuit lower bound `S₂P ⊄ SIZE(O(n ^ k))`.
-/

namespace CslibFrontierTests.S2PCai

open Cslib Cslib.Complexity Cslib.Circuits.Boolean Cslib.Logic.PL Turing.MultiTapeTM

/-- Non-vacuity of the circuit class escaped by `exists_mem_S2P_notMem_SIZE`: the empty language
lies in `S₂P` and has 1-gate circuits, yet no cubic size bound `c * (n + 1) ^ 3` holds all of
`S₂P`. -/
example (c : ℕ) :
    ((0 : Language Bool) : Set (List Bool)) ∈ S2P encBits ∧
    (0 : Language Bool) ∈ SIZE (fun n => 1 * (n + 1) ^ 3) ∧
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ S2P encBits →
      L ∈ SIZE fun n => c * (n + 1) ^ 3 := by
  refine ⟨?_, ?_, fun h => let ⟨L, hL, hS⟩ := exists_mem_S2P_notMem_SIZE 3; hS c (h L hL)⟩
  · refine P_subset_S2P ⟨fun _ => false, by fun_prop, fun _ => ?_⟩
    exact ⟨fun h => False.elim h, fun h => Bool.noConfusion h⟩
  · intro n
    have hslice : (0 : Language Bool).slice n = fun _ => false := by
      funext x
      simp [Language.slice]
    rw [hslice, complexity_const]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- Concrete positive and negative membership witnesses for the `NP ⊆ S₂P` fallback language
`encCNF '' SAT` used in `exists_mem_S2P_notMem_SIZE`. -/
example :
    (encCNF '' SAT : Set (List Bool)) ∈ S2P encBits ∧
    encCNF ([[(0, true)]] : CNF ℕ) ∈ encCNF '' SAT ∧
    encCNF ([[(0, true)], [(0, false)]] : CNF ℕ) ∉ encCNF '' SAT := by
  refine ⟨NP_subset_S2P image_SAT_mem_NP, ⟨[[(0, true)]], ⟨fun _ => true, by decide⟩, rfl⟩, ?_⟩
  rintro ⟨φ, ⟨τ, hτ⟩, hφ⟩
  have hEq : φ = [[(0, true)], [(0, false)]] := encCNF.injective hφ
  subst hEq
  cases h0 : τ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h0] at hτ

/-- Under `NP ⊆ P/poly`, Kannan's concrete `Σ₃` language `Kannan.language 2` lands in `S₂P`, and
`Π₂` coincides with `S₂P` across encodings (here illustrated for `encCNF`). -/
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    (Kannan.language 2 : Set (List Bool)) ∈ S2P encBits ∧
    PiP 2 encCNF = S2P encCNF := by
  refine ⟨?_, Set.Subset.antisymm ?_ S2P_subset_PiP_two⟩
  · rw [← PH_eq_S2P_of_NP_subset_PPoly (enc := encBits) hNP]
    exact SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three 2)
  · rw [← PH_eq_S2P_of_NP_subset_PPoly (enc := encCNF) hNP]
    exact PiP_subset_PH 2

end CslibFrontierTests.S2PCai
