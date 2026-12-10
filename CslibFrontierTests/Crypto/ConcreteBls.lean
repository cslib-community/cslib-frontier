/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontierTests.Crypto.Pairing

/-!
# Concrete test fixtures for BLS signatures

Finite instantiations exercising `CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete` over
the shared `ZMod 7` fixture `primePairing` from `CslibFrontierTests.Crypto.Pairing`: exact
`(2 * q - 1) / q ^ 2 = 13 / 49` zero-signature guess probability (refuting `(0, 0)`-query
`Game.SuccWithin` directly on `eufCmaGame (primePairing.blsTypedROMScheme d7)`) and
deterministic fixed-hash correctness alongside a `(1, 0)`-query collision-forgery refutation. All
declarations are kept `private` (`0` exported user declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBls

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped NNReal

private instance : NeZero d7.val := ⟨by decide⟩

private noncomputable instance (d : primePairing.G₀.Desc) :
    Fintype (primePairing.G₀.Carrier d) :=
  primePairing.fintypeG₀ d

private theorem bls_d7_zeroSig_exact_and_refutes :
    Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7)
          (primePairing.blsZeroSigForger d7 [true])) = (13 : ℝ≥0) / 49 ∧
      ¬ Game.SuccWithin (fun A _ => eufCmaGame (primePairing.blsTypedROMScheme d7) A)
        (fun _ (q : ℕ) A => q = 0 ∧ A.CallBounded 0 0)
        (fun _ _ => (12 : ℝ≥0) / 49) := by
  have hex : Game.succProbability
      (eufCmaGame (primePairing.blsTypedROMScheme d7)
        (primePairing.blsZeroSigForger d7 [true])) = (13 : ℝ≥0) / 49 := by
    rw [primePairing.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq d7 [true]]
    norm_num [primePairing, d7, primeFields]
  refine ⟨hex, Game.SuccWithin.not_of_lt 0 0 (primePairing.blsZeroSigForger d7 [true])
    ⟨rfl, primePairing.callBounded_blsZeroSigForger d7 [true]⟩ ?_⟩
  rw [hex]
  norm_num

private theorem bls_d7_collapsedHash_correct_eq_one_and_refutes :
    let H : List Bool → primePairing.G₀.Carrier d7 := fun _ => (2 : ZMod d7.val)
    (primePairing.blsFixedHashScheme d7 H).Correct ∧
      Game.succProbability (eufCmaGame (primePairing.blsFixedHashScheme d7 H)
        (primePairing.blsCollapsedHashForger d7 [false] [true])) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => eufCmaGame (primePairing.blsFixedHashScheme d7 H) A)
        (fun _ (q : ℕ) A => q = 1 ∧ A.CallBounded 1 0)
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro H
  have hne : ([false] : List Bool) ≠ [true] := by decide
  refine ⟨primePairing.blsFixedHashScheme_correct d7 H,
    primePairing.succProbability_blsFixedHashScheme_collapsed_eq_one d7 H hne rfl,
    Game.SuccWithin.not_of_lt 0 1 (primePairing.blsCollapsedHashForger d7 [false] [true])
      ⟨rfl, primePairing.callBounded_blsCollapsedHashForger d7 [false] [true]⟩ ?_⟩
  rw [primePairing.succProbability_blsFixedHashScheme_collapsed_eq_one d7 H hne rfl]
  norm_num

end CslibFrontierTests.Crypto.ConcreteBls
