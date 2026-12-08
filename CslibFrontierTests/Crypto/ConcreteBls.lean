/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete
import CslibFrontierTests.Crypto.Pairing

/-!
# Concrete test fixtures for BLS signatures

Finite instantiations exercising `CslibFrontier.Crypto.Computational.Pairing.BLS.Concrete` over
the shared `ZMod 7` fixture `primePairing` / `primeDecodablePairing` from
`CslibFrontierTests.Crypto.Pairing`: concrete native `Game.WithinQueries` SUF-CMA / EUF-CMA
equivalence, exact `(2 * q - 1) / q ^ 2 = 13 / 49` zero-signature guess probability (refuting
`(0, 0)`-query `Game.SuccWithin`), zero-key `(0, 0)`-query refutation, non-degenerate `[2, 3]`
(`sum = 5 ≠ 0 mod 7`) honest same-message aggregate verification alongside a `1`-query rogue-key
refutation, and deterministic fixed-hash correctness alongside a `(1, 0)`-query collision-forgery
refutation. All declarations are kept `private` (`0` exported user declarations).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBls

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped NNReal

private instance : NeZero d7.val := ⟨by decide⟩

private noncomputable instance (d : primePairing.G₀.Desc) :
    Fintype (primePairing.G₀.Carrier d) :=
  primePairing.fintypeG₀ d

private theorem bls_d7_native_suf_iff_euf_withinQueries (ε : ℕ → ℕ → ℝ≥0) :
    Game.SuccWithin (fun A n => wordSufCmaGame
        ⟨primeDecodablePairing.G₀.encode d7, primeDecodablePairing.G₀.encode_injective _⟩
        (primeDecodablePairing.blsNativeROMScheme n d7) (A n))
      Game.WithinQueries ε ↔
    Game.SuccWithin (fun A n => wordEufCmaGame
        ⟨primeDecodablePairing.G₀.encode d7, primeDecodablePairing.G₀.encode_injective _⟩
        (primeDecodablePairing.blsNativeROMScheme n d7) (A n))
      Game.WithinQueries ε :=
  primeDecodablePairing.blsNative_sufCma_succWithin_iff_eufCma_succWithin
    (fun _ => d7) Game.WithinQueries ε

private theorem bls_d7_zeroSig_exact_and_refutes :
    Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7)
          (primePairing.blsZeroSigForger d7 [true])) = (13 : ℝ≥0) / 49 ∧
      ¬ Game.SuccWithin (primePairing.blsTypedEufCmaGame fun _ => PMF.pure d7)
        (fun _ (q : ℕ) F => q = 0 ∧ (F 0 d7).CallBounded 0 0)
        (fun _ _ => (12 : ℝ≥0) / 49) := by
  have hex : Game.succProbability
      (eufCmaGame (primePairing.blsTypedROMScheme d7)
        (primePairing.blsZeroSigForger d7 [true])) = (13 : ℝ≥0) / 49 := by
    rw [primePairing.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq d7 [true]]
    norm_num [primePairing, d7, primeFields]
  refine ⟨hex, Game.SuccWithin.not_of_lt 0 0 (fun _ d' => primePairing.blsZeroSigForger d' [true])
    ⟨rfl, primePairing.callBounded_blsZeroSigForger d7 [true]⟩ ?_⟩
  simp only [blsTypedEufCmaGame, PMF.pure_bind]
  rw [@PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq
    primePairing d7 (primePairing.fintypeG₀ d7) [true]]
  norm_num [primePairing, d7, primeFields]

private theorem bls_d7_zeroKey_eq_one_and_refutes :
    Game.succProbability
        (primePairing.blsZeroKeyEufCmaGame d7 (primePairing.blsZeroSigForger d7 [false])) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => primePairing.blsZeroKeyEufCmaGame d7 A)
        (fun _ (q : ℕ) A => q = 0 ∧ A.CallBounded 0 0)
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine ⟨primePairing.succProbability_blsZeroKeyEufCmaGame_eq_one d7 [false],
    Game.SuccWithin.not_of_lt 0 0 (primePairing.blsZeroSigForger d7 [false])
      ⟨rfl, primePairing.callBounded_blsZeroSigForger d7 [false]⟩ ?_⟩
  rw [primePairing.succProbability_blsZeroKeyEufCmaGame_eq_one d7 [false]]
  norm_num

private theorem bls_d7_rogueKey_honest_and_attack :
    primePairing.blsNaiveAggregateVerify d7
        ([(2 : ZMod d7.val), (3 : ZMod d7.val)].map (· • primePairing.G₁.generator d7))
        (4 : ZMod d7.val)
        ([(2 : ZMod d7.val), (3 : ZMod d7.val)].map (· • (4 : ZMod d7.val))).sum = true ∧
      Game.succProbability
        (primePairing.blsRogueKeyGame d7
          (primePairing.blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val))) = 1 ∧
      ¬ Game.SuccWithin (fun A _ => primePairing.blsRogueKeyGame d7 A)
        (fun _ (q : ℕ) A => q = 1 ∧ ∀ pk₀, (A.attack pk₀).IsQueryBounded 1)
        (fun _ _ => (3 : ℝ≥0) / 4) := by
  refine ⟨primePairing.blsNaiveAggregateVerify_honest_eq_true d7 [2, 3] (4 : ZMod d7.val),
    primePairing.succProbability_blsRogueKeyGame_eq_one d7 [true, false] (3 : ZMod d7.val),
    Game.SuccWithin.not_of_lt 0 1
      (primePairing.blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val))
      ⟨rfl, primePairing.isQueryBounded_blsRogueKeyAttack d7 [true, false] (3 : ZMod d7.val)⟩ ?_⟩
  rw [primePairing.succProbability_blsRogueKeyGame_eq_one d7 [true, false] (3 : ZMod d7.val)]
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
