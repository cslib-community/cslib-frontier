/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.VOLE.PSI
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete witnesses for the Unhashed Linear VOLE-PSI Core

Non-vacuity, computational `decide`, quantitative, boundary, and external `module` witnesses over
`ZMod 11` and `ZMod 101` exercising:
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput` (both exact recovery at `v = ![0, 1, 0]`
  and a `v = ![0, 0, 0]` collision boundary witness showing why randomness over `v` is required),
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist`,
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSISenderViewWorld_eq_uniform` (unfolding
  `volePSISenderViewProgram` to the explicit two-query VOLE session without `import all`),
* `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_falsePositive_le`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VOLEPSI

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
open Cslib.Probability
open scoped ENNReal

private local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private local instance fact_prime_one_hundred_one : Fact (Nat.Prime 101) := ⟨by norm_num⟩

private abbrev psiO : LinearOKVS (ZMod 11) (ZMod 11) 3 := vandermondeOKVS (ZMod 11) 3

private abbrev psiH : ZMod 11 → ZMod 11 := fun k => k ^ 3

private abbrev psiY : Fin 3 → ZMod 11 := ![2, 5, 7]

private abbrev psiX : Fin 3 → ZMod 11 := ![1, 2, 5]

private abbrev psiP : Fin 3 → ZMod 11 := ![4, 7, 3]

private def psiRightInv : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
  !![6, 5, 1; 8, 7, 7; 3, 9, 10]

private theorem psiO_mul_rightInv : psiO.rowMatrix psiY * psiRightInv = 1 := by decide

private theorem psiP_encodes : ∀ i, psiO.decode psiP (psiY i) = psiH (psiY i) := by decide

/-- Exact receiver-side intersection recovery at a concrete correlation: `X ∩ Y = {2, 5}`. -/
example : volePSIReceiverOutput psiO (voleSample ![1, 2, 3] ![0, 1, 0] 4)
    (voleSenderMessage psiO psiH (voleSample ![1, 2, 3] ![0, 1, 0] 4) psiP psiX) psiY =
    {2, 5} := by
  decide

/-- **Collision boundary witness**: fixing `v = ![0, 0, 0]` makes `receiverOPRF` collide across all
keys in `Y`, causing `7 ∈ Y \ X` to appear as a false positive in `volePSIReceiverOutput` for
every `Δ` (showing why exact recovery requires randomness over `v` in `voleIdealDist`). -/
example : volePSIReceiverOutput psiO (voleSample ![1, 2, 3] ![0, 0, 0] 4)
    (voleSenderMessage psiO psiH (voleSample ![1, 2, 3] ![0, 0, 0] 4) psiP psiX) psiY =
    {2, 5, 7} := by
  decide

/-- End-to-end exact receiver-side intersection recovery via `encodeDist`: under
`voleIdealDist (ZMod 11) 3`, `volePSIReceiverOutput` equals `{2, 5}` except with probability
`≤ 9 / 11`. -/
example :
    (voleIdealDist (ZMod 11) 3).toOuterMeasure
        {c | volePSIReceiverOutput psiO c (voleSenderMessage psiO psiH c psiP psiX) psiY ≠
          Finset.univ.image psiX ∩ Finset.univ.image psiY} ≤ (3 * 3 : ℝ≥0∞) / 11 := by
  have hmem : psiP ∈ (encodeDist (psiO.rowMatrix psiY) psiRightInv (psiH ∘ psiY)).support :=
    (mem_support_encodeDist_iff psiO_mul_rightInv (psiH ∘ psiY) psiP).2 (funext psiP_encodes)
  have h := volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist psiO psiH psiO_mul_rightInv hmem
    (X := psiX) (by decide)
  simpa [ZMod.card] using h

/-- External `module` accessibility check: `volePSISenderViewProgram` unfolds across the `module`
boundary without `import all`, so a client writing the two-query VOLE-PSI session directly
obtains uniformity in `voleWorld`. -/
example : (voleWorld (ZMod 11) 3).eval (do
      let uv ← Cslib.ProbOracleComp.query (Sum.inl ())
      let share ← Cslib.ProbOracleComp.query (Sum.inr ())
      return (share, voleCommitWitness psiP uv.1)) =
    PMF.uniformOfFintype ((ZMod 11 × (Fin 3 → ZMod 11)) × (Fin 3 → ZMod 11)) :=
  volePSISenderViewWorld_eq_uniform psiP

/-- Over `ZMod 101`, three-by-three non-member OPRF collisions occur with probability below
`1 / 10` over uniform `Δ`. -/
example (u v P : Fin 3 → ZMod 101) (X Y : Fin 3 → ZMod 101) :
    ((PMF.uniformOfFintype (ZMod 101)).toOuterMeasure
        {Δ | ∃ a b, (vandermondeOKVS (ZMod 101) 3).decode P (X a) ≠ X a ^ 3 ∧
          senderOPRF (vandermondeOKVS (ZMod 101) 3) (· ^ 3) (voleSample u v Δ) P (X a) =
            receiverOPRF (vandermondeOKVS (ZMod 101) 3) (voleSample u v Δ) (Y b)}).toReal <
      1 / 10 := by
  have h := voleOPRF_falsePositive_le (vandermondeOKVS (ZMod 101) 3) (· ^ 3) u v P X Y
  have h' := ENNReal.toReal_mono (ENNReal.div_lt_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3) (ENNReal.natCast_ne_top 3))
    (by simp [ZMod.card])).ne h
  refine lt_of_le_of_lt h' ?_
  simp [ZMod.card, ENNReal.toReal_div]
  norm_num

end CslibFrontierTests.Crypto.VOLEPSI
