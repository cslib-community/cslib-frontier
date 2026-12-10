/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CMAC
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.AdjacentPRF
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial

/-!
# Cascade composed with the CMAC encoding

The CMAC randomized prefix-free encoding extends cascade from whole blocks to bounded bit
messages. Exercise 6.14(b) of [BonehShoup2023] asks for this construction.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOver.cascade_cmacRpfWord_indistinguishable`:
  block width may vary independently of the cascade key width.
* `Cslib.Crypto.PseudorandomFunction.cascade_cmacRpfWord_indistinguishable`: strict oracle-PPT
  word security with independently sampled masks and the full cascade output.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability PRF Turing.MultiTapeTM

open scoped NNReal

/-- Word-model step toward the width-general form of [BonehShoup2023], v0.6, Exercise 6.14(b),
printed p. 249, tracked in #5801. Cascade uses CMAC masks at an independently scheduled block
width.
The base PRF and cascade use `n`-bit keys and replies and `blockWidth n`-bit input blocks.
The two independent encoding masks each have width `blockWidth n`. The inverse block
alphabet size must be negligible. The game rejects all requests at zero block width. -/
theorem PseudorandomFunctionOver.cascade_cmacRpfWord_indistinguishable
    {blockWidth ℓ : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver blockWidth id F)
    (hwidth : ComputableInPolyTime blockWidth encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hmask : Negligible (fun n => ((2 : ℝ≥0) ^ blockWidth n)⁻¹)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (blockWidth n + blockWidth n))
        (boundedBitWordValid blockWidth ℓ) (fun n => cmacRpfWord (blockWidth n))
        (cascadeFamily blockWidth F) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (boundedBitWordValid blockWidth ℓ) id A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  have hcap := hℓ.unary_add' (ComputableInPolyTime.const 1)
  have hpos : ∀ᶠ n in Filter.atTop, 0 < blockWidth n := by
    filter_upwards [(negligible_iff_eventually_lt_inv_pow.mp hmask) 0] with n hn
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hn
  have hCascade := hF.prefixFree_cascade (computableInPolyTime_nonemptyBlockWordValid hwidth hcap)
    hwidth hcap hpos
    (fun _ _ h => (nonemptyBlockWordValid_spec.mp h).2.1)
    (fun _ _ h => (nonemptyBlockWordValid_spec.mp h).2.2)
  exact hCascade.cmacRpfWord_indistinguishable hwidth hℓ hmask

/-- The strict oracle-PPT word specialization of [BonehShoup2023], v0.6, Exercise 6.14(b),
printed p. 249. At positive security levels `n`, the base PRF uses `n`-bit keys, blocks and
replies. The real game independently samples a cascade key and the two CMAC masks. It encodes
bit messages of length at most `n * ℓ n` into at most `ℓ n + 1` blocks and returns the full
cascade output. The cap schedule is polynomial-time on unary inputs. The ideal oracle returns
uniform `n`-bit words on valid queries. Invalid queries receive an empty reply in both games,
and the domain is empty at level zero. -/
theorem PseudorandomFunction.cascade_cmacRpfWord_indistinguishable
    {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
        (cascadeFamily id F) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n))
      (IsOraclePPT (Operation := Unit) encBool) :=
  PseudorandomFunctionOver.cascade_cmacRpfWord_indistinguishable hF
    ComputableInPolyTime.id' hℓ negligible_inv_two_pow

end Cslib.Crypto
