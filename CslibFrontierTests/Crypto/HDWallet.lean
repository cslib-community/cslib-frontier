/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.HDWallet

/-!
# Tests for Hierarchical Deterministic Wallets

Executable `decide` checks, exact `PMF` child-key unlinkability over `ZMod 7` and `ZMod 11`,
single-step and multi-level BIP-32 unhardened key-recovery attacks, hardened non-evaluability,
and negative boundary witnesses for `CslibFrontier.Crypto.Protocols.HDWallet`.
-/

public section

namespace CslibFrontierTests.Crypto.HDWallet

open scoped ENNReal
open Cslib.Crypto.Protocols.HDWallet
open Cslib.Probability.PMF (uniformOfFintype)

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Hoisted Fixtures -/

/-- Generator in `ZMod 7`. -/
@[expose] def genSeven : ZMod 7 := 3

/-- Root extended private key over `ZMod 7` with `ℕ` chain code and `ℕ` indices. -/
@[expose] def rootPrivSeven : ExtPrivKey 7 ℕ :=
  ⟨2, 10⟩

/-- Unhardened tweak oracle over `ZMod 7`. -/
@[expose] def oracleSeven : ZMod 7 → ℕ → ℕ → TweakOut 7 ℕ :=
  fun pk cc idx => ⟨(((pk.val + cc * 3 + idx + 1) : ℕ) : ZMod 7), cc + idx + 2⟩

/-- Hardened tweak oracle over `ZMod 7`. -/
@[expose] def hardOracleSeven : ZMod 7 → ℕ → ℕ → TweakOut 7 ℕ :=
  fun sk cc idx => ⟨(((sk.val * 5 + cc + idx + 1) : ℕ) : ZMod 7), cc + idx + 3⟩

/-- First two-hop path prefix over `ZMod 7`. -/
@[expose] def pathPrefixSeven : List ℕ := [1, 4]

/-- Third hop suffix over `ZMod 7`. -/
@[expose] def pathSuffixSeven : List ℕ := [2]

/-- Three-level derivation path `[1, 4, 2]`. -/
@[expose] def pathFullSeven : List ℕ := [1, 4, 2]

/-- Generator in `ZMod 11`. -/
@[expose] def genEleven : ZMod 11 := 5

/-- Root extended private key over `ZMod 11`. -/
@[expose] def rootPrivEleven : ExtPrivKey 11 ℕ :=
  ⟨4, 3⟩

/-- Unhardened tweak oracle over `ZMod 11`. -/
@[expose] def oracleEleven : ZMod 11 → ℕ → ℕ → TweakOut 11 ℕ :=
  fun pk cc idx => ⟨(((pk.val * 2 + cc + idx + 1) : ℕ) : ZMod 11), cc + idx + 1⟩

/-- Degenerate zero-generator private key A over `ZMod 7`. -/
@[expose] def zeroGenPrivA : ExtPrivKey 7 ℕ := ⟨1, 5⟩

/-- Degenerate zero-generator private key B over `ZMod 7` sharing `toExtPubKey 0`. -/
@[expose] def zeroGenPrivB : ExtPrivKey 7 ℕ := ⟨4, 5⟩

/-- Composite-modulus colliding private key A over `ZMod 6` for `g = 2`. -/
@[expose] def modSixPrivA : ExtPrivKey 6 ℕ := ⟨0, 7⟩

/-- Composite-modulus colliding private key B over `ZMod 6` for `g = 2` (`3 * 2 = 0`). -/
@[expose] def modSixPrivB : ExtPrivKey 6 ℕ := ⟨3, 7⟩

/-- Hardened tweak oracle over `ZMod 6` yielding distinct hardened public keys on `0` and `3`. -/
@[expose] def hardOracleSix : ZMod 6 → ℕ → ℕ → TweakOut 6 ℕ :=
  fun sk cc idx => ⟨if sk = 0 then 1 else 2, cc + idx + 1⟩

/-! ### Path Commutation, Homomorphism, and Key Recovery -/

/-- Three-level public-private commutation, `append` homomorphisms, and single-step/sibling/root
recovery over `ZMod 7` and `ZMod 11`. -/
theorem path_commutation_and_recovery_decide :
    toExtPubKey genSeven (ckdPriv genSeven oracleSeven rootPrivSeven 1) =
        ckdPub genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven) 1 ∧
      toExtPubKey genSeven (derivePrivPath genSeven oracleSeven rootPrivSeven pathFullSeven) =
        derivePubPath genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven) pathFullSeven ∧
      derivePrivPath genSeven oracleSeven rootPrivSeven (pathPrefixSeven ++ pathSuffixSeven) =
        derivePrivPath genSeven oracleSeven
          (derivePrivPath genSeven oracleSeven rootPrivSeven pathPrefixSeven) pathSuffixSeven ∧
      derivePubPath genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven)
          (pathPrefixSeven ++ pathSuffixSeven) =
        derivePubPath genSeven oracleSeven
          (derivePubPath genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven)
            pathPrefixSeven)
          pathSuffixSeven ∧
      recoverParentSk oracleSeven (toExtPubKey genSeven rootPrivSeven) 1
          (ckdPriv genSeven oracleSeven rootPrivSeven 1).sk =
        rootPrivSeven.sk ∧
      recoverSiblingSk genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven) 1
          (ckdPriv genSeven oracleSeven rootPrivSeven 1).sk 4 =
        (ckdPriv genSeven oracleSeven rootPrivSeven 4).sk ∧
      recoverRootSk genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven) pathFullSeven
          (derivePrivPath genSeven oracleSeven rootPrivSeven pathFullSeven).sk =
        rootPrivSeven.sk ∧
      toExtPubKey genEleven
          (derivePrivPath genEleven oracleEleven rootPrivEleven pathFullSeven) =
        derivePubPath genEleven oracleEleven (toExtPubKey genEleven rootPrivEleven)
          pathFullSeven ∧
      recoverRootSk genEleven oracleEleven (toExtPubKey genEleven rootPrivEleven) pathFullSeven
          (derivePrivPath genEleven oracleEleven rootPrivEleven pathFullSeven).sk =
        rootPrivEleven.sk := by
  refine ⟨toExtPubKey_ckdPriv genSeven oracleSeven rootPrivSeven 1,
    toExtPubKey_derivePrivPath genSeven oracleSeven rootPrivSeven pathFullSeven,
    derivePrivPath_append genSeven oracleSeven rootPrivSeven pathPrefixSeven pathSuffixSeven,
    derivePubPath_append genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven)
      pathPrefixSeven pathSuffixSeven,
    recoverParentSk_ckdPriv genSeven oracleSeven rootPrivSeven 1,
    recoverSiblingSk_ckdPriv genSeven oracleSeven rootPrivSeven 1 4,
    recoverRootSk_derivePrivPath genSeven oracleSeven rootPrivSeven pathFullSeven,
    toExtPubKey_derivePrivPath genEleven oracleEleven rootPrivEleven pathFullSeven,
    recoverRootSk_derivePrivPath genEleven oracleEleven rootPrivEleven pathFullSeven⟩

/-- Concrete `decide` execution verifying `ExtPrivKey` and `ExtPubKey` equalities and derived
scalars directly. -/
theorem concrete_derivation_and_recovery_decide :
    derivePrivPath genSeven oracleSeven rootPrivSeven pathFullSeven = ⟨1, 23⟩ ∧
      derivePubPath genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven) pathFullSeven =
        ⟨3, 23⟩ ∧
      recoverRootSk genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven) pathFullSeven 1 =
        2 ∧
      recoverSiblingSk genSeven oracleSeven (toExtPubKey genSeven rootPrivSeven) 1
          (ckdPriv genSeven oracleSeven rootPrivSeven 1).sk 4 =
        1 := by
  decide

/-! ### Exact PMF Child-Key Unlinkability -/

/-- Exact uniform distribution and `(7 : ℝ≥0∞)⁻¹` / `(11 : ℝ≥0∞)⁻¹` point masses under uniform
child tweaks, plus unlinkability between distinct parent public keys. -/
theorem pmf_child_unlinkability_zmod7_and_zmod11 :
    (uniformOfFintype (ZMod 7)).map
          (fun delta => (ckdPub genSeven (fun _ _ _ => ⟨delta, 99⟩)
            (toExtPubKey genSeven rootPrivSeven) 0).pk) =
        (uniformOfFintype (ZMod 7)).map
          (fun delta => (ckdPub genSeven (fun _ _ _ => ⟨delta, 99⟩)
            ⟨(0 : ZMod 7), 1⟩ 0).pk) ∧
      ((uniformOfFintype (ZMod 7)).map
          (fun delta => (ckdPub genSeven (fun _ _ _ => ⟨delta, 99⟩)
            (toExtPubKey genSeven rootPrivSeven) 0).pk)) (4 : ZMod 7) =
        (7 : ℝ≥0∞)⁻¹ ∧
      ((uniformOfFintype (ZMod 11)).map
          (fun delta => (ckdPub genEleven (fun _ _ _ => ⟨delta, 99⟩)
            (toExtPubKey genEleven rootPrivEleven) 0).pk)) (8 : ZMod 11) =
        (11 : ℝ≥0∞)⁻¹ := by
  have h7a := map_ckdPub_pk_uniform (ZMod.card 7) (by decide : genSeven ≠ 0)
    (toExtPubKey genSeven rootPrivSeven) 99 0
  have h7b := map_ckdPub_pk_uniform (ZMod.card 7) (by decide : genSeven ≠ 0)
    ⟨(0 : ZMod 7), 1⟩ 99 0
  have h11 := map_ckdPub_pk_uniform (ZMod.card 11) (by decide : genEleven ≠ 0)
    (toExtPubKey genEleven rootPrivEleven) 99 0
  refine ⟨h7a.trans h7b.symm, ?_, ?_⟩
  · rw [h7a]
    simp [uniformOfFintype]
  · rw [h11]
    simp [uniformOfFintype]

/-! ### Negative Boundary Witnesses and Hardened Separation -/

/-- Wrong chain code, wrong index, degenerate `g = 0` key collapse, non-surjective `ZMod 6`
exponent `g = 2`, and impossibility of public-key evaluation for `ckdPrivHardened`. -/
theorem negative_boundaries_and_hardened_separation :
    recoverParentSk oracleSeven ⟨(toExtPubKey genSeven rootPrivSeven).pk, 11⟩ 1
          (ckdPriv genSeven oracleSeven rootPrivSeven 1).sk ≠
        rootPrivSeven.sk ∧
      recoverParentSk oracleSeven (toExtPubKey genSeven rootPrivSeven) 2
          (ckdPriv genSeven oracleSeven rootPrivSeven 1).sk ≠
        rootPrivSeven.sk ∧
      (ckdPub (0 : ZMod 7) oracleSeven (toExtPubKey 0 zeroGenPrivA) 1).pk =
        (toExtPubKey (0 : ZMod 7) zeroGenPrivA).pk ∧
      (∀ delta : ZMod 6,
        (ckdPub (2 : ZMod 6) (fun _ _ _ => ⟨delta, 0⟩) ⟨(0 : ZMod 6), 0⟩ 0).pk ≠ 1) ∧
      (¬ ∃ F : ExtPubKey (ZMod 7) ℕ → ℕ → ExtPrivKey 7 ℕ,
        ∀ xprv, F (toExtPubKey (0 : ZMod 7) xprv) 1 = ckdPrivHardened hardOracleSeven xprv 1) ∧
      (¬ ∃ F : ExtPubKey (ZMod 6) ℕ → ℕ → ExtPubKey (ZMod 6) ℕ,
        ∀ xprv, F (toExtPubKey (2 : ZMod 6) xprv) 0 =
          toExtPubKey (2 : ZMod 6) (ckdPrivHardened hardOracleSix xprv 0)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact no_pub_evaluator_ckdPrivHardened (0 : ZMod 7) hardOracleSeven zeroGenPrivA zeroGenPrivB
      1 (by decide) (by decide)
  · exact no_pubKey_evaluator_ckdPrivHardened (2 : ZMod 6) hardOracleSix modSixPrivA modSixPrivB
      0 (by decide) (by decide)

end CslibFrontierTests.Crypto.HDWallet
