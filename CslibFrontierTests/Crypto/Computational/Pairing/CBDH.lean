/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Pairing.CBDH
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontierTests.Crypto.BLSSignature

/-!
# Tests for Computational Bilinear Diffie–Hellman Assumption and Reductions
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal PairingGroupFamily

namespace CslibFrontierTests.Crypto.Computational.Pairing.CBDH

/-- On the additive pairing `(x, y) ↦ x * y` over `ZMod 5`, a constant CBDH guesser wins with
probability at most the Decision BDH advantage of `cbdhToDBDH` plus `1 / 5`, and both `coCdhToCBDH`
and `cdhOneToCBDH` preserve the concrete advantage ordering. -/
example (A₀ : ZMod 5 → ZMod 5 → ZMod 5 → ProbComp (ZMod 5))
    (A₁ : ZMod 5 → ZMod 5 → ProbComp (ZMod 5)) :
    let constA : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → ProbComp (ZMod 5) := fun _ _ _ _ => pure 0
    cbdhAdvantage 5 (1 : ZMod 5) (1 : ZMod 5) (1 : ZMod 5) constA ≤
      dbdhAdvantage 5 (1 : ZMod 5) (1 : ZMod 5) (1 : ZMod 5) (cbdhToDBDH constA) + 1 / 5 ∧
    coCdhAdvantage 5 (1 : ZMod 5) (1 : ZMod 5) A₀ ≤
      cbdhAdvantage 5 (1 : ZMod 5) (1 : ZMod 5) (1 : ZMod 5) (coCdhToCBDH (· * ·) A₀) ∧
    cdhAdvantage 5 (1 : ZMod 5) A₁ ≤
      cbdhAdvantage 5 (1 : ZMod 5) (1 : ZMod 5) (1 : ZMod 5) (cdhOneToCBDH (· * ·) A₁) := by
  have hinj : Function.Injective fun c : ZMod 5 => c • (1 : ZMod 5) := by
    intro x y h; simpa using h
  have hpair : ∀ x y : ZMod 5, (x • (1 : ZMod 5)) * (y • (1 : ZMod 5)) = (x * y) • (1 : ZMod 5) :=
    fun x y => by simp
  exact ⟨cbdhAdvantage_le_dbdhAdvantage_add 5 1 1 1 hinj _,
    coCdhAdvantage_le_cbdhAdvantage_coCdhToCBDH 5 1 1 1 (· * ·) hpair A₀,
    cdhAdvantage_le_cbdhAdvantage_cdhOneToCBDH 5 1 1 1 (· * ·) hpair A₁⟩

/-- Non-trivial input-reading witness for `CBDHAdversary.IsPPT`: pairing the challenge elements
`u₀` and `w₁` is uniform strict PPT across parameters. -/
example (P : PairingGroupFamily) :
    let A : P.CBDHAdversary := fun _ d u₀ _ _ w₁ => pure (P.pair d u₀ w₁)
    A.IsPPT := by
  intro A
  have hpair : ComputableInPolyTime
      (fun x : P.CBDHInput =>
        P.pairEncoded (x.groupParameters, P.G₀.encode x.groupParameters x.leftZero,
          P.G₁.encode x.groupParameters x.thirdOne))
      P.encCBDHInput encBits :=
    P.computableInPolyTime_pairEncoded.comp (by fun_prop)
  refine (ComputableInPolyTime.isPPTOn hpair).congr fun x => ?_
  simp [A, P.pairEncoded_encode]

/-- **Computational BDH fails for every fixed pairing group**, since `CBDH` implies `CoCDH`. -/
private theorem not_cbdh_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ P.CBDH fun _ => PMF.pure d :=
  fun hCBDH => CslibFrontierTests.Crypto.BLSSignature.not_coCdh_const P.G₀ P.G₁ d hCBDH.coCdh

end CslibFrontierTests.Crypto.Computational.Pairing.CBDH
