/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.BitString.ToeplitzHash
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.MinEntropy.LeftoverHash
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.Field.ZMod

set_option linter.privateModule false

/-! Leftover hashing in bits, with concrete parameters.

A source with min-entropy at least `k`, hashed by an independent public two-universal family into
a set of size `2 ^ m`, is within statistical distance `Real.sqrt (2 ^ (m - k)) / 2` of the seed
paired with an independent uniform value. With `k = 128` and `m = 64` this is `2⁻³³`, for the
affine Toeplitz family over `ZMod 2`, for the linear Toeplitz family of bit strings
(`Cslib.BitString.toeplitzLinearExt`) and for uniformly random Boolean matrices. The bits form is
`Cslib.Probability.IsTwoUniversal.leftover_hash_two_pow`.

With `k` bits of min-entropy and `m = k - 2 e` output bits the bound is `2 ^ (-(e + 1))`, that of
[Håstad, Impagliazzo, Levin, Luby][HILL1999], Section 4.5, Lemma 4.8 (p. 1378), which assumes
Rényi entropy at least `k` and a pairwise independent family. That paper does not use the name
"leftover hash lemma". -/

namespace CslibFrontierTests.Probability.LeftoverHash

open Cslib Cslib.Probability Cslib.Probability.PMF

/-- `Real.sqrt (2 ^ (64 - 128)) / 2 = 2⁻³³`. -/
private theorem sqrt_two_rpow_sub : Real.sqrt (2 ^ (((64 : ℕ) : ℝ) - 128)) / 2 = 1 / 2 ^ 33 := by
  rw [show ((64 : ℕ) : ℝ) - 128 = ((-32 : ℤ) : ℝ) * 2 by norm_num, Real.rpow_mul zero_le_two,
    Real.rpow_intCast, Real.rpow_two, Real.sqrt_sq (by positivity)]
  norm_num

/-- Toeplitz hashing over `ZMod 2` of a source with 128 bits of min-entropy to 64 bits is within
`2⁻³³` of uniform, with the seed public. -/
theorem toeplitz_leftover_hash {n : ℕ} (source : PMF (Fin n → ZMod 2))
    (hk : (128 : ℝ) ≤ minEntropy source) :
    dist (seededHash (PMF.uniformOfFintype ((Fin (64 + n - 1) → ZMod 2) × (Fin 64 → ZMod 2)))
        source toeplitzHash)
      ((PMF.uniformOfFintype ((Fin (64 + n - 1) → ZMod 2) × (Fin 64 → ZMod 2))).bind
        fun s => (PMF.uniformOfFintype (Fin 64 → ZMod 2)).map (s, ·)) ≤ 1 / 2 ^ 33 :=
  ((isPairwiseIndependentHash_toeplitzHash (F := ZMod 2)).isTwoUniversal.leftover_hash_two_pow
    (m := 64) (by simp [ZMod.card]) hk).trans_eq sqrt_two_rpow_sub

/-- Linear Toeplitz hashing of bit strings, with a `(63 + n)`-bit seed and no offset, extracts
64 bits within `2⁻³³` of uniform from a source with 128 bits of min-entropy, with the seed
public. -/
theorem toeplitzLinearExt_leftover_hash_128_64 {n : ℕ} (source : PMF (BitString n))
    (hk : (128 : ℝ) ≤ minEntropy source) :
    dist (seededHash (PMF.uniformOfFintype (BitString (64 + n - 1))) source
        fun a x => BitString.toeplitzLinearExt n 64 x a)
      ((PMF.uniformOfFintype (BitString (64 + n - 1))).bind fun s =>
        (PMF.uniformOfFintype (BitString 64)).map (s, ·)) ≤ 1 / 2 ^ 33 :=
  ((BitString.isTwoUniversal_toeplitzLinear n 64).leftover_hash_two_pow (by simp) hk).trans_eq
    sqrt_two_rpow_sub

/-- Multiplying by a uniformly random Boolean `64 × n` matrix is a strong extractor for 128 bits
of min-entropy with error `2⁻³³`. -/
theorem linearHash_isStrongExtractor (n : ℕ) :
    IsStrongExtractor
      (fun (x : BitString n) (rows : Fin 64 → BitString n) => BitString.LinearHash.hash rows x)
      128 (1 / 2 ^ 33) := by
  have h := BitString.LinearHash.isStrongExtractor n 64 (δ := 1 / 2 ^ 32) (by norm_num)
    (k := 128) (by
      rw [one_div, inv_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num)
  convert h using 1
  norm_num

-- The entropy hypothesis is satisfiable: the uniform 128-bit source has min-entropy 128.
example : (128 : ℝ) ≤ minEntropy (PMF.uniformOfFintype (BitString 128)) := by
  rw [minEntropy_uniformOfFintype, BitString.logb_card]
  norm_num

-- The scalar affine family `x ↦ a x + b` over `ZMod 5` is two-universal.
example : IsTwoUniversal (PMF.uniformOfFintype (ZMod 5 × ZMod 5)) fun p (x : ZMod 5) =>
    p.1 * x + p.2 :=
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  isPairwiseIndependentHash_mul_add.isTwoUniversal

end CslibFrontierTests.Probability.LeftoverHash
