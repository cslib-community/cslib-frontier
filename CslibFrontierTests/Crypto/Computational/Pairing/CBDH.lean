/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Pairing.CBDH
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontierTests.Crypto.BLSSignature
import Mathlib.Tactic.NormNum

/-!
# Tests for Computational Bilinear Diffie–Hellman Assumption and Reductions
-/

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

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

/-- End-to-end asymptotic implication chain over any pairing group family `P` whose supported
group orders grow at least exponentially (`2 ^ n ≤ order d`): `DecisionBDH` simultaneously implies
`CBDH`, `CoCDH`, source-group `CDH` and `DiscreteLog` in both `G₀` and `G₁`, and target-group
`DiscreteLog` in `GT`. -/
example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ n ≤ P.G₀.order d)
    (hDBDH : P.DecisionBDH setup) :
    P.CBDH setup ∧ P.G₀.CoCDH P.G₁ setup ∧ P.G₀.CDH setup ∧ P.G₁.toFamily.CDH setup ∧
      P.G₀.DiscreteLog setup ∧ P.G₁.toFamily.DiscreteLog setup ∧
      P.GT.toFamily.DiscreteLog setup := by
  have hinv : Negligible fun n => (1 / (2 ^ n : ℕ) : ℝ≥0) := by
    simpa [one_div, inv_pow] using negligible_geometric (ratio := 2⁻¹) (by norm_num)
  have hCBDH : P.CBDH setup := hDBDH.cbdh (fun n => by positivity) hord hinv
  exact ⟨hCBDH, hCBDH.coCdh, hCBDH.cdh, hCBDH.cdh_sourceOne, hCBDH.discreteLog,
    hCBDH.discreteLog_sourceOne, hCBDH.discreteLog_target⟩

/-- **Computational BDH fails for every fixed pairing group**, since `CBDH` implies `CoCDH`. -/
public theorem not_cbdh_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ P.CBDH fun _ => PMF.pure d :=
  fun hCBDH => CslibFrontierTests.Crypto.BLSSignature.not_coCdh_const P.G₀ P.G₁ d hCBDH.coCdh

end CslibFrontierTests.Crypto.Computational.Pairing.CBDH
