/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.RP.Closure

/-!
# Public-API and non-vacuity tests for `Oracle.ZPPNP`

Verifies that external `module` clients can consume `ZPPWithOracle`, `coRPWithOracle`, the
Zachos–Heller theorem (`BPP ⊆ RP^{SAT} ∩ coRP^{SAT} = ZPP^{SAT} ⊆ Σ₂ ∩ Π₂`), and the `ZPP` oracle
lowness theorems (`RP^{ZPP} = RP`, `coRP^{ZPP} = coRP`, `ZPP^{ZPP} = ZPP`, `P^{ZPP} ⊆ ZPP`)
on concrete non-vacuous instances.
-/

namespace CslibFrontierTests.OracleZPPNP

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete non-vacuity of Zachos–Heller: `∅ ∈ BPP` yields `∅ ∈ ZPP^{encCNF '' SAT}`,
`∅ ∈ BPP^{encCNF '' SAT}`, and `∅ ∈ Σ₂ ∩ Π₂` through the public chain. -/
example : (∅ : Set (List Bool)) ∈ ZPPWithOracle (encCNF '' SAT) encBits ∧
    (∅ : Set (List Bool)) ∈ BPPWithOracle (encCNF '' SAT) encBits ∧
    (∅ : Set (List Bool)) ∈ SigmaP 2 encBits ∩ PiP 2 encBits := by
  have hBPP : (∅ : Set (List Bool)) ∈ BPP encBits :=
    RP_subset_BPP (ZPP_subset_RP (P_subset_ZPP empty_mem_P))
  have hZPP : (∅ : Set (List Bool)) ∈ ZPPWithOracle (encCNF '' SAT) encBits :=
    BPP_subset_ZPPWithOracle_image_SAT encBits hBPP
  exact ⟨hZPP, ZPPWithOracle_subset_BPPWithOracle _ encBits hZPP,
    ZPPWithOracle_subset_SigmaP_two_inter_PiP_two image_SAT_mem_NP encBits hZPP⟩

/-- Concrete non-vacuity of `ZPP` oracle lowness on the `ZPP` oracles `∅` and `Set.univ`. -/
example : RPWithOracle (∅ : Set (List Bool)) encBits = RP encBits ∧
    coRPWithOracle (∅ : Set (List Bool)) encBits = coRP encBits ∧
    ZPPWithOracle (∅ : Set (List Bool)) encBits = ZPP encBits ∧
    PWithOracle (Set.univ : Set (List Bool)) encBits ⊆ ZPP encBits := by
  have hempty : (∅ : Set (List Bool)) ∈ ZPP encBits := P_subset_ZPP empty_mem_P
  have huniv : (Set.univ : Set (List Bool)) ∈ ZPP encBits := by
    simpa using compl_mem_ZPP hempty
  exact ⟨RPWithOracle_eq_RP_of_mem_ZPP hempty encBits,
    coRPWithOracle_eq_coRP_of_mem_ZPP hempty encBits,
    ZPPWithOracle_eq_ZPP_of_mem_ZPP hempty encBits,
    PWithOracle_subset_ZPP_of_mem_ZPP huniv encBits⟩

/-- Concrete check of `ZPP^A = RP^A ∩ coRP^A` and the exact lowness equivalences on `∅`. -/
example : (∅ : Set (List Bool)) ∈ RPWithOracle ∅ encBits ∩ coRPWithOracle ∅ encBits ∧
    (RPWithOracle (∅ : Set (List Bool)) encBits = RP encBits ↔
      (∅ : Set (List Bool)) ∈ ZPP encBits) := by
  refine ⟨?_, RPWithOracle_eq_RP_iff⟩
  rw [← ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle]
  exact ZPP_subset_ZPPWithOracle ∅ encBits (P_subset_ZPP empty_mem_P)

end CslibFrontierTests.OracleZPPNP
