/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.DNFSwitching

/-!
# Tests for `FpFourierSwitching.DNFSwitching`

Concrete `p = 3, n = 2` witnesses for generalized `FpDNF` evaluation, well-formedness,
canonical decision tree depth, encoding invertibility (`fpDecode_fpEncode`), and switching bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.DNFSwitching

open Finset Cslib.Circuits.Boolean.FpFourierSwitching

/-- Width-2 ternary DNF `(x₀ ∈ {1, 2} ∧ x₁ ∈ {0}) ∨ (x₀ ∈ {0})`. -/
private def sampleDNF : FpDNF 3 2 :=
  [[(0, {1, 2}), (1, {0})], [(0, {0})]]

private theorem sampleDNF_wf : sampleDNF.WellFormed 2 := by
  intro t ht
  simp only [sampleDNF, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp
  · refine ⟨by decide, by decide, ?_⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    simp

/-- Concrete evaluation on accepting and rejecting inputs over `(ZMod 3)²`. -/
example :
    sampleDNF.eval ![1, 0] = true ∧
    sampleDNF.eval ![0, 2] = true ∧
    sampleDNF.eval ![2, 1] = false := by
  decide

/-- Under the empty restriction on `2` variables, `fpEncode` of length `1` inverts via
`fpDecode`. -/
example :
    let ρ₀ : FpRestrict 3 2 := fun _ => none
    let r := fpEncode sampleDNF ![1, 0] 1 ρ₀
    fpDecode sampleDNF r.1 r.2 = ρ₀ := by
  intro ρ₀ r
  have hfl : sampleDNF.firstLive ρ₀ = some [(0, {1, 2}), (1, {0})] := by decide
  have hlen : 1 ≤ canonPathLen sampleDNF 3 ρ₀ ![1, 0] :=
    (by decide : 1 ≤ (FpTerm.freeLits (p := 3) (n := 2) [(0, {1, 2}), (1, {0})] ρ₀).length).trans
      (le_canonPathLen_of_firstLive (fuel := 2) hfl ![1, 0])
  exact fpDecode_fpEncode sampleDNF_wf ![1, 0] hlen

-- Concrete counting switching bound on `sampleDNF` at `s = 1, ℓ = 2`.
open Classical in
example :
    let ρ₀ : FpRestrict 3 2 := fun _ => none
    #((withFreeExt ρ₀ 2).filter fun ρ => ¬ ShallowFp 1 ρ sampleDNF.eval) ≤
      #(withFreeExt ρ₀ 1) * (2 * 3 * 2) ^ 1 := by
  exact fpDNF_card_switching_le sampleDNF_wf (fun _ => none) (by decide : 1 ≤ 2)

end CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.DNFSwitching
