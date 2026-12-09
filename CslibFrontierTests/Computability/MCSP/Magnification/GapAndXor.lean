/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.FormulaMagnification.SublinearAverageCase
import CslibFrontier.Computability.MCSP.Magnification.GapAndXor
import CslibFrontier.Computability.MCSP.Magnification.MaskOracle

set_option linter.privateModule false

/-!
# Tests for magnification from `NQuasiP ⊆ NC¹` into GapAND of Formula-XOR

Exercises:
1. `Cslib.Circuits.Boolean.GapAndFormulaXorClass` is not vacuous: overlapping promises admit no
   gate of any size, and an empty yes-side admits constant-false entries of one leaf.
2. `Cslib.GapMCSP.gapAndFormulaXorClass_yesSet_of_NQuasiP_subset_NC_one` at the threshold
   `Cslib.MCSP.sqrtThreshold`, with sizes eventually at most `N ^ (1/10)`.
3. `Cslib.GapMCSP.not_NQuasiP_subset_NC_one_of_forall_not_gapAndFormulaXorClass` at `ε = 1/2`.
4. The oracle reads back the header and value bits of a query, and
   `Cslib.GapMCSP.MaskOracle.seedsOk_ofFn_iff` at one explicit seed.
-/

namespace CslibFrontierTests.Computability.MCSP.Magnification.GapAndXor

open Filter
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.GapMCSP
  Turing.MultiTapeTM

/-! ### Section 1: the class is not vacuous -/

/-- Overlapping promises admit no gate: at length `0` the single entry accepts the empty word,
which is also a no-instance. -/
example (S : ℕ → ℕ) : ¬GapAndFormulaXorClass (fun N => N + 1) S ⊤ ⊤ := by
  intro h
  obtain ⟨-, E, -, hYes, hNo⟩ := h 0
  have hall := hYes Fin.elim0 trivial
  have hcount := hNo Fin.elim0 trivial
  simp [hall] at hcount

/-- With no yes-instances, constant-false entries of one leaf reject every word. -/
example : GapAndFormulaXorClass (fun N => N + 1) (fun _ => 1) 0 ⊤ := fun N =>
  ⟨N.succ_pos, fun _ => ⟨0, Fin.elim0, Formula.const false⟩,
    fun _ => by simp [FormulaXor.size, Formula.const], fun _ h => (Language.notMem_zero _ h).elim,
    fun _ _ => by simp [FormulaXor.eval]⟩

/-! ### Section 2: the threshold `⌊2 ^ √n⌋` -/

/-- If `NQuasiP ⊆ NC 1`, a GapAND gate of fan-in `N + 1` over Formula-XOR circuits of size
eventually at most `N ^ (1/10)` decides `MCSP[⌊2 ^ √n⌋]`. -/
example (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ NC 1) :
    ∃ S : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) ∧
      GapAndFormulaXorClass (fun N => N + 1) S (yesSet MCSP.sqrtThreshold)
        (yesSet MCSP.sqrtThreshold)ᶜ := by
  obtain ⟨S, hS, hC⟩ := gapAndFormulaXorClass_yesSet_of_NQuasiP_subset_NC_one hN
    MCSP.subexponentiallyBounded_sqrtThreshold
  exact ⟨S, hS _ (by norm_num), hC⟩

/-! ### Section 3: the statement of the source at `ε = 1/2` -/

example (h : ∀ S : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)) →
      ¬GapAndFormulaXorClass (fun N => N + 1) S
        (yesSet fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊)
        (yesSet fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊)ᶜ) :
    ¬∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ NC 1 :=
  not_NQuasiP_subset_NC_one_of_forall_not_gapAndFormulaXorClass (by norm_num) h

/-! ### Section 4: queries to the oracle -/

example (h : MaskOracle.Header) (v : List Bool) :
    MaskOracle.header (MaskOracle.query h v) = h ∧
      Cslib.Encoding.dropDelimited (MaskOracle.query h v) = v := by
  simp

/-- One seed: the check compares one mask bit. -/
example (y a b : List Bool) (c : Bool) :
    MaskOracle.seedsOk y [(a, b)] [c] = true ↔ MaskOracle.maskBit y a b = c := by
  simpa using MaskOracle.seedsOk_ofFn_iff y ![(a, b)] ![c]

end CslibFrontierTests.Computability.MCSP.Magnification.GapAndXor
