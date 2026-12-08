/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Word
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Tactic.PolyTime

/-!
# Strict oracle reduction for the PMAC0 affine mask

The wrapper for the inner switch of PMAC0 ([BonehShoup2023], v0.6, §7.3.3,
printed p. 266) is an instance of the word hash-then-PRF wrapper. It takes a polynomial-time
domain test for the tagged input words and prepends independent fair-bit
sampling for the private mask. At parameter `n` the sampler reads the
modulus bit length plus `n` fair bits. Reading this word modulo `p` changes
the uniform mask law by at most `1 / 2 ^ n`.

## Main definitions

* `Cslib.Crypto.PRF.pmac0MaskKeyWidth`: the number of fair bits read for the mask.
* `Cslib.Crypto.PRF.pmac0MaskWordHash`: the scheduled affine mask with a fair-bit key.

## Main results

* `Cslib.Crypto.PRF.closeTo_uniform_pmac0MaskKey`: statistical error of the fair-bit mask.
* `Cslib.Crypto.PRF.isOraclePPT_pmac0MaskReduction`: the strict oracle-PPT certificate
  for the existing hash-then-PRF wrapper specialized to this mask.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- The number of fair bits for the PMAC0 mask is the modulus bit length plus the security
parameter. -/
@[expose] def pmac0MaskKeyWidth (modulus n : ℕ) : ℕ :=
  modulus.size + n

/-- The encoded PMAC0 mask with a fair-bit key, interpreted modulo the level's modulus. -/
@[expose] def pmac0MaskWordHash (p ℓ width : ℕ → ℕ) (n : ℕ)
    (key request : List Bool) : List Bool :=
  pmac0MaskedWord ⟨p n, ℓ n, width n, BitString.binaryValue key % p n, request⟩

/-- With a positive modulus that fits the declared width, the masked word encodes a residue
in exactly that width. -/
theorem pmac0MaskWordHash_width_and_residue {p ℓ width : ℕ → ℕ} {n : ℕ}
    (hfit : p n ≤ 2 ^ width n) (hp : 0 < p n) (key word : List Bool) :
    (pmac0MaskWordHash p ℓ width n key word).length = width n ∧
      BitString.binaryValue (pmac0MaskWordHash p ℓ width n key word) < p n := by
  refine ⟨length_pmac0MaskedWord _ hp hfit, ?_⟩
  simp only [pmac0MaskWordHash, pmac0MaskedWord, BitString.binaryValue_binaryWord]
  exact Nat.mod_lt _ hp

/-- The deterministic hash for the scheduled PMAC0 mask is polynomial time in the
framed security parameter, fair-bit key and tagged query. -/
@[fun_prop]
theorem computableInPolyTime_pmac0MaskWordHash {p ℓ width : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (fun x => pmac0MaskWordHash p ℓ width x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  unfold pmac0MaskWordHash
  apply computableInPolyTime_pmac0MaskedWord.comp
  apply encPMAC0MaskInput_mk_polyTime
  · exact hp.comp (.fst _ _)
  · exact hℓ.comp (.fst _ _)
  · exact hwidth.comp (.fst _ _)
  · exact .binary_mod' (ComputableInPolyTime.bitsBinaryValue.comp (by polytime))
      (hp.comp (.fst _ _))
  · polytime

/-- The prime-field mask draw can be approximated by the actual fair-bit key of the
wrapper. The bound holds for any positive modulus. -/
theorem closeTo_uniform_pmac0MaskKey (p n : ℕ) [NeZero p] :
    CloseTo (PMF.uniformOfFintype (ZMod p))
      ((ProbComp.eval (BitString.sampleList (pmac0MaskKeyWidth p n))).map
        fun key => (BitString.binaryValue key : ZMod p))
      (1 / 2 ^ n) := by
  have hLaw : (ProbComp.eval (ProbComp.sampleModNat (pmac0MaskKeyWidth p n) p)).map
      (Nat.cast : ℕ → ZMod p) =
      (ProbComp.eval (BitString.sampleList (pmac0MaskKeyWidth p n))).map
        (fun key => (BitString.binaryValue key : ZMod p)) := by
    simp only [ProbComp.sampleModNat, ProbComp.sampleBinaryNat, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def, ZMod.natCast_mod]
  rw [← hLaw]
  refine (closeTo_uniform_sampleModNat (pmac0MaskKeyWidth p n) p).mono ?_
  have hp : (p : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ p.size := by exact_mod_cast (Nat.lt_size_self p).le
  calc (p : ℝ≥0∞) / 2 ^ pmac0MaskKeyWidth p n
      ≤ 2 ^ p.size / (2 ^ p.size * 2 ^ n) := by
        rw [pmac0MaskKeyWidth, pow_add]
        exact ENNReal.div_le_div_right hp _
    _ = 1 / 2 ^ n := by
      simpa only [mul_one] using
        (ENNReal.mul_div_mul_left (c := (2 : ℝ≥0∞) ^ p.size) 1 (2 ^ n)
          (pow_ne_zero _ two_ne_zero) (by simp))

/-- The existing hash-then-PRF wrapper for the affine mask is strict oracle PPT for
polynomial-time schedules, a polynomial-time tagged domain test, and a strict oracle-PPT test. -/
theorem isOraclePPT_pmac0MaskReduction {p ℓ width outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun x => valid x.1 x.2) (encProd encUnary encBits) encBool)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool
      (hashThenPRFWordReduction (fun n => pmac0MaskKeyWidth (p n) n) outLen valid
        (pmac0MaskWordHash p ℓ width) A) :=
  isOraclePPT_hashThenPRFWordReduction
    (.unary_add' (ComputableInPolyTime.binary_size.comp hp) .id') hout hvalid
    (computableInPolyTime_pmac0MaskWordHash hp hℓ hwidth) hA

end Cslib.Crypto.PRF
