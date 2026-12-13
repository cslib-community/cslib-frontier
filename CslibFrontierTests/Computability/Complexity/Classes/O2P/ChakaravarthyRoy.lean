/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.O2P.ChakaravarthyRoy
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan

/-!
# Tests for `O2P.ChakaravarthyRoy`

Client and non-vacuity checks for the Chakaravarthy–Roy collapse `SAT ∈ P/poly ⇒ Σ₂ ⊆ O₂P`,
`PH = O₂P`, and the exact biconditionals `NP ⊆ P/poly ↔ PH = O₂P` and `SAT ∈ P/poly ↔ SAT ∈ O₂P`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.O2P.ChakaravarthyRoy

open Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Under `SAT ∈ P/poly`, concrete `Σ₂` and `Σ₃` problems land in `O₂P` across encodings:
`{true} : Set Bool` via `SigmaP_two_subset_O2P_of_SAT`, `Kannan.language 2` via `PH_eq_O2P_of_SAT`,
and `Π₂ encCNF = O₂P encCNF`. -/
example (hSAT : SAT ∈ PPolyOn encCNF) :
    ({true} : Set Bool) ∈ O2P encBool ∧
    (Kannan.language 2 : Set (List Bool)) ∈ O2P encBits ∧
    PiP 2 encCNF = O2P encCNF := by
  have hBool : ({true} : Set Bool) ∈ SigmaP 2 encBool := by
    refine ⟨[0, 0], fun p => p.1, rfl, ComputableInPolyTime.fst encBool encBits, fun b => ?_⟩
    cases b <;> simp [alternation_true_cons, alternation_false_cons, alternation_nil]
  refine ⟨SigmaP_two_subset_O2P_of_SAT hSAT encBool hBool, ?_, ?_⟩
  · rw [← PH_eq_O2P_of_SAT hSAT]
    exact SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three 2)
  · refine Set.Subset.antisymm ?_ (O2P_subset_S2P.trans S2P_subset_PiP_two)
    rw [← PH_eq_O2P_of_SAT hSAT]
    exact PiP_subset_PH 2

/-- Both directions of `NP_subset_PPolyOn_iff_PH_eq_O2P` and a concrete client of
`SAT_mem_PPolyOn_iff_SAT_mem_O2P` tested on `encCNF '' SAT` and `Kannan.language 2`. -/
example :
    (([[(0, true)]] : CNF ℕ) ∈ SAT ∧ ([[(0, true)], [(0, false)]] : CNF ℕ) ∉ SAT) ∧
    (NP encBits ⊆ PPolyOn encBits → (Kannan.language 2 : Set (List Bool)) ∈ O2P encBits) ∧
    (PH encBits = O2P encBits → (encCNF '' SAT : Set (List Bool)) ∈ PPolyOn encBits) ∧
    (SAT ∈ O2P encCNF → (Kannan.language 2 : Set (List Bool)) ∈ O2P encBits) := by
  refine ⟨⟨⟨fun _ => true, by decide⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    cases h0 : τ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h0] at hτ
  · intro hNP
    rw [← NP_subset_PPolyOn_iff_PH_eq_O2P.1 hNP]
    exact SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three 2)
  · intro hPH
    exact (NP_subset_PPolyOn_iff_PH_eq_O2P.2 hPH) image_SAT_mem_NP
  · intro hSAT_O2P
    rw [← PH_eq_O2P_of_SAT (SAT_mem_PPolyOn_iff_SAT_mem_O2P.2 hSAT_O2P)]
    exact SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three 2)

end CslibFrontierTests.Computability.Complexity.Classes.O2P.ChakaravarthyRoy
