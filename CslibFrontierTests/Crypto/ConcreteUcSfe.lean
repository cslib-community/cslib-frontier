/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.SFEConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Tests for `fsfe` Privacy and Output Distinguishing

Checked finite instantiations exercising
`CslibFrontier/Crypto/Protocols/UC/SFEConcrete.lean`:
- `0`-error concrete SFE honest-input privacy on 2-party XOR when corrupted outputs agree
  (`fsfe_corrupt_inputs_indistinguishableWithin`) vs. the `2`-query output-distinguishing break
  (`not_fsfe_corrupt_inputs_withinQueries`) when they differ.
- Pre-delivery SFE privacy on 2-party XOR even with `C = {0}` and differing outputs, provided
  `.deliver 0` is forbidden (`WithinPreDeliver`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteUcSfe

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Concrete `0`-error SFE privacy on 2-party XOR (`fun x _ => xor (x 0) (x 1)`) when party `0` is
corrupted and corrupted outputs agree (`C = ∅`), vs. `2`-query distinguishing break when `C = {0}`
and corrupted outputs differ. -/
theorem fsfe_xor_privacy_and_break_test (z : ℕ → List Bool) (κ : ℕ) :
    let xorFn : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => xor (x 0) (x 1)
    Game.IndistinguishableWithin
        (fun P κ' => sfeNetworkGame ∅ xorFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z P κ')
        (fun P κ' => sfeNetworkGame ∅ xorFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z P κ')
        Game.WithinQueries (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (fun P κ' => sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z P κ')
        (fun P κ' => sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z P κ')
        Game.WithinQueries (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  intro xorFn
  refine ⟨fsfe_corrupt_inputs_indistinguishableWithin ∅ xorFn (fun _ hi => by cases hi)
    (fun _ hi => by cases hi) (fun _ => false) false z Game.WithinQueries, ?_⟩
  exact not_fsfe_corrupt_inputs_withinQueries (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    (by decide : xorFn ![true, false] 0 ≠ xorFn ![true, true] 0) (fun _ => false) z κ
    (by norm_num)

/-- Pre-delivery SFE privacy on 2-party XOR even with `C = {0}` and differing outputs
`true ≠ false`, provided `.deliver 0` is forbidden (`WithinPreDeliver`). -/
theorem fsfe_xor_predeliver_privacy_test (z : ℕ → List Bool) :
    let xorFn : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => xor (x 0) (x 1)
    Game.IndistinguishableWithin
      (fun P κ => sfeNetworkGame {0} xorFn
        { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
          aborted := false } z P κ)
      (fun P κ => sfeNetworkGame {0} xorFn
        { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
          aborted := false } z P κ)
      (WithinPreDeliver {0} z Game.WithinQueries) (fun _ _ => 0) := by
  intro xorFn
  let s₁ : SFEState 2 Bool :=
    { inputs := fun i => some (![true, false] i), delivered := fun _ => false, aborted := false }
  let s₂ : SFEState 2 Bool :=
    { inputs := fun i => some (![true, true] i), delivered := fun _ => false, aborted := false }
  exact fsfe_preDeliver_indistinguishableWithin {0} xorFn (s₁ := s₁) (s₂ := s₂)
    ⟨fun i hi => by
      fin_cases i
      · rfl
      · simp at hi,
     fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩ z Game.WithinQueries

end CslibFrontierTests.Crypto.ConcreteUcSfe
