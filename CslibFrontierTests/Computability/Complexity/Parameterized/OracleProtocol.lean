/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.NormNum

/-! # Tests for `CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol` -/

public section

namespace CslibFrontierTests.Computability.Complexity.Parameterized.OracleProtocol

open Cslib Cslib.Complexity Cslib.Complexity.OracleProtocol Turing.MultiTapeTM

/-- Concrete 2-round adaptive oracle communication protocol: Player 1 sends `b.headD false`, reads
the oracle's reply `[r₁]`, sends `r₁`, and outputs `(r₂ == b.getLastD false)`. Checks `exec`,
`reconstructHist`, `verifyTranscript`, and `exec_of_verifyTranscript` on a concrete run. -/
example :
    let step : List Bool × List (List Bool) → Bool ⊕ Bool := fun (b, hist) =>
      match hist with
      | [] => Sum.inr (b.headD false)
      | [r₁] => Sum.inr (r₁.headD false)
      | [_, r₂] => Sum.inl (r₂.headD false == b.getLastD false)
      | _ => Sum.inl false
    let oracle : List Bool → List Bool := fun msgs => [!msgs.getLastD false]
    let st := exec step oracle [true, true] 3
    st = ⟨[true, false], [[false], [true]], some true⟩ ∧
      st.hist = reconstructHist oracle st.msgs ∧
      verifyTranscript step [true, true] [true, false] [[false], [true]] true = true ∧
      verifyTranscript step [true, false] [true, false] [[false], [true]] false = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete instantiation of `IsOracleProtocol.of_polyTime_compression` (leading-bit language over
`List Bool` compressed to a 1-bit string) and `exists_poly_packing_threshold` (cubic packing
`d = 3` strictly beating exponent `e = 5 / 2`). -/
example :
    (∃ step oracle,
      IsOracleProtocol encBits {w : List Bool | w.headD false = true}
        step oracle (fun _ => 1)) ∧
      ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧ (∀ n, 1 ≤ r n) ∧
        ∀ n m : ℕ,
          (m : ℝ) ≤ 4 * ((2 * r n * (n + 1) ^ 2 + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) →
            m < (r n) ^ 3 := by
  have hget : (fun w : List Bool => [w.headD false]) =
      (fun b : Bool => [b]) ∘ fun w : List Bool => w.getD 0 false :=
    funext fun w => by cases w <;> rfl
  have hcomp : ComputableInPolyTime (fun w : List Bool => [w.headD false]) encBits encBits :=
    hget ▸ (ComputableInPolyTime.of_eq (f := fun b : Bool => [b])
      (encIn := encBool) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const 0) false)
  refine ⟨IsOracleProtocol.of_polyTime_compression (Z := {[true]}) hcomp
    (fun w => by cases w with | nil => simp | cons b _ => cases b <;> simp) (fun _ => le_rfl),
    exists_poly_packing_threshold (by decide : 1 ≤ 3) (by norm_num : ((5 : ℝ) / 2) < (3 : ℕ))
      4 2 2⟩

end CslibFrontierTests.Computability.Complexity.Parameterized.OracleProtocol
