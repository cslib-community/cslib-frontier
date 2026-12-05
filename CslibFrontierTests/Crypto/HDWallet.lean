/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.HDWallet

/-!
# Tests for Additive Hierarchical Deterministic Key Derivation

Executable `decide` checks, negative boundary witnesses (wrong chain code, wrong index, degenerate
`g = 0`, composite `ZMod 6`, and mixed-path hardened containment), and non-vacuity checks for
`CslibFrontier.Crypto.Protocols.HDWallet`.
-/

public section

namespace CslibFrontierTests.Crypto.HDWallet

open Cslib Probability Cslib.Crypto.Protocols.HDWallet

private def sampleTweak (pk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨pk + (cc : ZMod 7) + (i : ZMod 7) + 1, cc + i + 1⟩

private def sampleHardTweak (sk : ZMod 7) (cc : ℕ) (i : ℕ) : TweakOut 7 ℕ :=
  ⟨sk * 2 + (cc : ZMod 7) + (i : ZMod 7) + 3, cc * 3 + i + 7⟩

private def rootXprv : ExtPrivKey 7 ℕ := ⟨4, 10⟩
private def gen7 : ZMod 7 := 3

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Executable `decide` checks covering unhardened commutation, `List.foldl` path derivation,
parent/root extended-key recovery, and mixed-path derivation. -/
example :
    toExtPubKey gen7 (ckdPriv gen7 sampleTweak rootXprv 2) =
        ckdPub gen7 sampleTweak (toExtPubKey gen7 rootXprv) 2 ∧
      toExtPubKey gen7 (derivePrivPath gen7 sampleTweak rootXprv [0, 3, 5]) =
        derivePubPath gen7 sampleTweak (toExtPubKey gen7 rootXprv) [0, 3, 5] ∧
      recoverParentXprv sampleTweak (toExtPubKey gen7 rootXprv) 2
          (ckdPriv gen7 sampleTweak rootXprv 2).sk = rootXprv ∧
      recoverRootXprv gen7 sampleTweak (toExtPubKey gen7 rootXprv) [0, 3, 5]
          (derivePrivPath gen7 sampleTweak rootXprv [0, 3, 5]).sk = rootXprv ∧
      (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
          [.normal 1, .hardened 2, .normal 4]).chainCode = 50 := by
  decide

/-- Negative boundaries: wrong chain code, wrong index, degenerate `g = 0` collision, composite
`ZMod 6` subgroup collapse, and mixed-path hardened recovery stopping at `midXprv`. -/
example :
    recoverParentXprv sampleTweak ⟨(toExtPubKey gen7 rootXprv).pk, 99⟩ 2
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      recoverParentXprv sampleTweak (toExtPubKey gen7 rootXprv) 3
          (ckdPriv gen7 sampleTweak rootXprv 2).sk ≠ rootXprv ∧
      (toExtPubKey (q := 7) (0 : ZMod 7) ⟨1, 10⟩ = toExtPubKey (q := 7) (0 : ZMod 7) ⟨5, 10⟩ ∧
        (⟨1, 10⟩ : ExtPrivKey 7 ℕ) ≠ ⟨5, 10⟩) ∧
      (toExtPubKey (q := 6) (3 : ZMod 6) ⟨1, 5⟩ = toExtPubKey (q := 6) (3 : ZMod 6) ⟨3, 5⟩ ∧
        (⟨1, 5⟩ : ExtPrivKey 6 ℕ) ≠ ⟨3, 5⟩) ∧
      (let midXprv := deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
          [.normal 1, .hardened 2]
        let fullPath := [.normal 1, .hardened 2, .normal 4]
        recoverRootXprv gen7 sampleTweak (toExtPubKey gen7 midXprv) [4]
            (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv fullPath).sk = midXprv ∧
          midXprv ≠ rootXprv) := by
  decide

/-- Concrete non-vacuity check for `recoverSuffixXprv_deriveMixedPath`. -/
example :
    let midXprv := deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv
      [.normal 0, .hardened 2]
    let full := [.normal 0, .hardened 2, .normal 3]
    recoverRootXprv gen7 sampleTweak (toExtPubKey gen7 midXprv) [3]
        (deriveMixedPath gen7 sampleTweak sampleHardTweak rootXprv full).sk = midXprv ∧
      midXprv ≠ rootXprv := by
  refine ⟨recoverSuffixXprv_deriveMixedPath gen7 sampleTweak sampleHardTweak
      rootXprv [.normal 0] 2 [3], by decide⟩

/-- Negative boundary for raw concatenation vs self-delimiting padding: raw concatenation collides
(`[true] ++ [false, true] = [true, false] ++ [true]`), while `hdPRFInput` keeps them distinct. -/
example :
    [true] ++ [false, true] = [true, false] ++ [true] ∧
      hdPRFInput 3 [true] [false, true] ≠ hdPRFInput 3 [true, false] [true] ∧
      (hdPRFInput 3 [true, false] [true]).length = 8 := by
  decide

/-- Non-vacuity check for `succProbability_hardenedPredict_le_hit` and
`succProbability_hardenedSiblingPredict_le_hit` over `ZMod 7`, covering both constant and
oracle-querying adversaries. -/
example :
    let xprv7 : ExtPrivKey 7 Unit := ⟨4, ()⟩
    let adv1 : ExtPubKey (ZMod 7) Unit → ZMod 7 →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit)
          (ExtPubKey (ZMod 7) Unit) :=
      fun xpub idx => do
        let out ← ProbOracleComp.query (4, (), idx)
        return ⟨xpub.pk + out.delta • gen7, out.chainCode⟩
    let adv2 : ExtPubKey (ZMod 7) Unit → ZMod 7 → ZMod 7 → ExtPrivKey 7 Unit →
        ProbOracleComp (fun _ : HardQuery 7 Unit (ZMod 7) => TweakOut 7 Unit)
          (ExtPubKey (ZMod 7) Unit) :=
      fun xpub _ _ _ => pure xpub
    Crypto.Game.succProbability (ProbComp.eval (hardenedPredictGame gen7 xprv7 1 adv1)) ≤
      Crypto.Game.succProbability (ProbComp.eval (hardenedPredictHitGame gen7 xprv7 1 adv1)) +
        1 / 7 ∧
    Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictGame gen7 xprv7 0 1 adv2)) ≤
      Crypto.Game.succProbability
        (ProbComp.eval (hardenedSiblingPredictHitGame gen7 xprv7 0 1 adv2)) +
        1 / 7 := by
  refine ⟨succProbability_hardenedPredict_le_hit gen7 (by decide) ⟨4, ()⟩ 1 _,
    succProbability_hardenedSiblingPredict_le_hit gen7 (by decide) ⟨4, ()⟩ (by decide) _⟩

end CslibFrontierTests.Crypto.HDWallet
