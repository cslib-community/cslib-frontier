/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
import CslibFrontier.Computability.Complexity.Classes.NP.Image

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

/-- The empty bit-string language lies in `ZPP` (via `ZPP = RP ∩ coRP`). -/
public theorem empty_mem_ZPP : (∅ : Set (List Bool)) ∈ ZPP encBits := by
  rw [ZPP_eq_RP_inter_coRP]
  refine ⟨?_, ?_⟩
  · exact ⟨0, fun _ => false, by fun_prop, fun _ => ⟨fun h => h.elim, fun _ _ => rfl⟩⟩
  · exact ⟨0, fun _ => true, by fun_prop, fun w =>
      ⟨fun _ => by
        have hpos : 0 < acceptCount (fun _ : List Bool × List Bool => true) w 0 :=
          Finset.card_pos.2 ⟨Fin.elim0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
        simp only [Polynomial.eval_zero, pow_zero]
        omega,
        fun h => (h (Set.notMem_empty _)).elim⟩⟩

/-- Concrete non-vacuity of Zachos–Heller: `∅ ∈ BPP` yields `∅ ∈ ZPP^{encCNF '' SAT}` and
`∅ ∈ Σ₂ ∩ Π₂` through the public chain. -/
example : (∅ : Set (List Bool)) ∈ ZPPWithOracle (encCNF '' SAT) encBits ∧
    (∅ : Set (List Bool)) ∈ SigmaP 2 encBits ∩ PiP 2 encBits := by
  have hBPP : (∅ : Set (List Bool)) ∈ BPP encBits :=
    RP_subset_BPP (ZPP_subset_RP empty_mem_ZPP)
  have hZPP : (∅ : Set (List Bool)) ∈ ZPPWithOracle (encCNF '' SAT) encBits :=
    BPP_subset_ZPPWithOracle_image_SAT encBits hBPP
  exact ⟨hZPP, ZPPWithOracle_subset_SigmaP_two_inter_PiP_two image_SAT_mem_NP encBits hZPP⟩

/-- The universal bit-string language also lies in `ZPP`. -/
private theorem univ_mem_ZPP : (Set.univ : Set (List Bool)) ∈ ZPP encBits := by
  have hcompl := compl_mem_ZPP empty_mem_ZPP
  simpa using hcompl

/-- Concrete non-vacuity of `ZPP` oracle lowness on the `ZPP` oracles `∅` and `Set.univ`. -/
example : RPWithOracle (∅ : Set (List Bool)) encBits = RP encBits ∧
    coRPWithOracle (∅ : Set (List Bool)) encBits = coRP encBits ∧
    ZPPWithOracle (∅ : Set (List Bool)) encBits = ZPP encBits ∧
    PWithOracle (Set.univ : Set (List Bool)) encBits ⊆ ZPP encBits :=
  ⟨RPWithOracle_eq_RP_of_mem_ZPP empty_mem_ZPP encBits,
    coRPWithOracle_eq_coRP_of_mem_ZPP empty_mem_ZPP encBits,
    ZPPWithOracle_eq_ZPP_of_mem_ZPP empty_mem_ZPP encBits,
    PWithOracle_subset_ZPP_of_mem_ZPP univ_mem_ZPP encBits⟩

/-- Concrete check of `ZPP^A = RP^A ∩ coRP^A` and the exact lowness equivalences on `∅`. -/
example : (∅ : Set (List Bool)) ∈ RPWithOracle ∅ encBits ∩ coRPWithOracle ∅ encBits ∧
    (RPWithOracle (∅ : Set (List Bool)) encBits = RP encBits ↔
      (∅ : Set (List Bool)) ∈ ZPP encBits) := by
  refine ⟨?_, RPWithOracle_eq_RP_iff⟩
  rw [← ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle]
  exact ZPP_subset_ZPPWithOracle ∅ encBits empty_mem_ZPP

end CslibFrontierTests.OracleZPPNP
