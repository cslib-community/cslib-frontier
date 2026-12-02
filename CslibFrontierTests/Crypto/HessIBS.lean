/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.HessIBS

/-!
# Tests for `Cslib.Crypto.Protocols.HessIBS`

Concrete checked witnesses and negative boundary tests for
`CslibFrontier.Crypto.Protocols.HessIBS` over `ZMod 7`:

1. Exhaustive verification completeness (`s = 2, qid = 4, ∀ m k : ZMod 7`) and rejection of
   tampered `u`/`v`, wrong message, wrong identity, wrong public key, and forged wrong `sk`.
2. Two-fork key extraction and nonce-reuse key recovery on concrete `ZMod 7` signatures.
3. Degenerate `zeroPair7` boundary where left-nondegeneracy fails and arbitrary `u` verifies.
4. Non-vacuity `decide` witness for the uniformity hypotheses of `map_commit_uniform` and
   `map_sign_ideal_uniform`.
-/

public section

namespace CslibFrontierTests.Crypto.HessIBS

open Cslib.Crypto.Protocols.HessIBS

/-- Sample nondegenerate `ZMod 7` parameters using multiplication as the bilinear pairing. -/
@[expose] def hess7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { p₁ := 3
    g₂ := 5
    pair := LinearMap.mul (ZMod 7) (ZMod 7) }

/-- Degenerate `ZMod 7` parameters with zero pairing breaking left-nondegeneracy. -/
@[expose] def zeroPair7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { p₁ := 3
    g₂ := 5
    pair := 0 }

/-- Toy hash function non-constant in both message and commitment. -/
@[expose] def toyHash (m r : ZMod 7) : ZMod 7 := 2 * m + r + 1

/-- Honest sample signature for `s = 2, qid = 4, m = 3, k = 5`. -/
@[expose] def sig7 : Signature (ZMod 7) 7 := hess7.sign toyHash 1 3 5

/-- Second-fork signature sharing the commitment of `sig7` with distinct challenge `v = 2`. -/
@[expose] def sig7Fork : Signature (ZMod 7) 7 := ⟨3, 2⟩

theorem completeness_and_rejections_zmod7 :
    sig7 = ⟨6, 5⟩ ∧
      (∀ m k : ZMod 7, hess7.Verify toyHash (hess7.mpk 2) 4 m (hess7.sign toyHash (2 • 4) m k)) ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 3 ⟨5, 5⟩ ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 3 ⟨6, 4⟩ ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 4 sig7 ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 5 3 sig7 ∧
      ¬ hess7.Verify toyHash (hess7.mpk 3) 4 3 sig7 ∧
      ¬ hess7.Verify toyHash (hess7.mpk 2) 4 3 (hess7.sign toyHash 3 3 5) := by
  decide

theorem fork_and_nonce_reuse_recovery_zmod7 :
    (hess7.pair sig7.u hess7.g₂ - sig7.v • hess7.pair 4 (hess7.mpk 2) =
        hess7.pair sig7Fork.u hess7.g₂ - sig7Fork.v • hess7.pair 4 (hess7.mpk 2)) ∧
      sig7.v ≠ sig7Fork.v ∧
      extractKey sig7 sig7Fork = (2 : ZMod 7) • 4 ∧
      sig7.v ≠ (hess7.sign toyHash 1 4 5).v ∧
      extractKey sig7 (hess7.sign toyHash 1 4 5) = 1 := by
  decide +kernel

theorem zeroPairing_degenerate_boundary :
    (∀ x : ZMod 7, hess7.pair x hess7.g₂ = 0 → x = 0) ∧
      zeroPair7.pair 1 zeroPair7.g₂ = 0 ∧
      zeroPair7.Verify toyHash (zeroPair7.mpk 2) 4 3 ⟨0, toyHash 3 0⟩ ∧
      zeroPair7.Verify toyHash (zeroPair7.mpk 2) 4 3 ⟨6, toyHash 3 0⟩ := by
  decide

theorem uniformity_hypotheses_nonvacuous_zmod7 :
    Nat.Prime 7 ∧ Fintype.card (ZMod 7) = 7 ∧
      hess7.pair hess7.p₁ hess7.g₂ ≠ 0 ∧ hess7.p₁ ≠ 0 := by
  decide

end CslibFrontierTests.Crypto.HessIBS
