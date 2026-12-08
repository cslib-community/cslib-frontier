/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Promise.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.RP.Closure

/-!
# Tests for `Classes.Promise.SelfReduction`

Strict `module` client checks exercising `coRPWithPromiseOracle`, `ZPPWithPromiseOracle`,
oracle elimination for `PromiseP` and `ZPP`, uniform zero-error downward self-reduction of `SAT`
from `RPReducible`, and the unrelativized `SAT ∈ coRP ⇒ NP = ZPP = coNP` collapses.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Promise.SelfReduction

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete non-vacuity and oracle-elimination witnesses -/

example :
    coRPWithPromiseOracle (PromiseProblem.ofSet (∅ : Set (List Bool))) encBits encBits =
      coRP encBits ∧
    ZPPWithPromiseOracle (PromiseProblem.ofSet (∅ : Set (List Bool))) encBits encBits =
      ZPP encBits := by
  have hemptyP : PromiseProblem.ofSet (∅ : Set (List Bool)) ∈ PromiseP encBits :=
    ofSet_mem_promiseClass.2 empty_mem_P
  exact ⟨coRPWithPromiseOracle_eq_coRP_of_mem_PromiseP Decoder.bits hemptyP encBits,
    ZPPWithPromiseOracle_ofSet_eq_ZPP_of_mem_ZPP Decoder.bits (P_subset_ZPP empty_mem_P) encBits⟩

example : (∅ : Set (List Bool)) ∈
    RPWithPromiseOracle (PromiseProblem.ofSet (∅ : Set (List Bool))) encBits encBits ∩
      coRPWithPromiseOracle (PromiseProblem.ofSet (∅ : Set (List Bool))) encBits encBits := by
  rw [← ZPPWithPromiseOracle_eq_RPWithPromiseOracle_inter_coRPWithPromiseOracle]
  exact ZPP_subset_ZPPWithPromiseOracle _ encBits encBits (P_subset_ZPP empty_mem_P)

/-! ### Unconditional self-reduction on `PromiseProblem.ofSet SAT` and collapse endpoints -/

example :
    SAT ∈ ZPPWithPromiseOracle (PromiseProblem.ofSet SAT) encCNF encCNF ∧
    NP encBits ⊆ ZPPWithPromiseOracle (PromiseProblem.ofSet SAT) encCNF encBits ∧
    coNP encBits ⊆ ZPPWithPromiseOracle (PromiseProblem.ofSet SAT) encCNF encBits := by
  have hrefl : PromiseProblem.RPReducible encCNF encCNF
      (PromiseProblem.ofSet SAT) (PromiseProblem.ofSet SAT) :=
    PromiseProblem.RPReducible.refl encCNF (PromiseProblem.ofSet SAT)
  exact ⟨SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle hrefl.mem_coRPWithPromiseOracle,
    hrefl.NP_subset_ZPPWithPromiseOracle encBits,
    hrefl.coNP_subset_ZPPWithPromiseOracle encBits⟩

example (hSAT : SAT ∈ coRP encCNF) :
    SAT ∈ ZPP encCNF ∧ NP encBits = ZPP encBits ∧ coNP encBits = ZPP encBits :=
  ⟨SAT_mem_ZPP_of_mem_coRP hSAT, NP_eq_ZPP_of_SAT_mem_coRP hSAT encBits,
    coNP_eq_ZPP_of_SAT_mem_coRP hSAT encBits⟩

example {β : Type} {Q : PromiseProblem β} {encQ : β ↪ List Bool}
    (hred : PromiseProblem.RPReducible encCNF encQ (PromiseProblem.ofSet SAT) Q)
    (hQ : Q ∈ PromiseCoRP encQ) :
    NP encBits = ZPP encBits ∧ coNP encBits = ZPP encBits :=
  ⟨PromiseProblem.NP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP hred hQ encBits,
    PromiseProblem.coNP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP hred hQ encBits⟩

end CslibFrontierTests.Computability.Complexity.Classes.Promise.SelfReduction
