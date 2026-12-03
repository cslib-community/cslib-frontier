/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.MinEntropy.LeftoverHash
import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.Field.ZMod

set_option linter.privateModule false

/-! Leftover hashing in bits, with concrete parameters.

A source with min-entropy at least `k`, hashed by an independent public two-universal family into
a set of size `2 ^ m`, is within statistical distance `Real.sqrt (2 ^ (m - k)) / 2` of the seed
paired with an independent uniform value. With `k = 128` and `m = 64` this is `2⁻³³`, for the
Toeplitz family over `ZMod 2` and for uniformly random Boolean matrices. The scalar affine family
`x ↦ a x + b` over a finite field is two-universal.

With `k` bits of min-entropy and `m = k - 2 e` output bits the bound is `2 ^ (-(e + 1))`, that of
[Håstad, Impagliazzo, Levin, Luby][HILL1999], Section 4.5, Lemma 4.8 (p. 1378), which assumes
Rényi entropy at least `k` and a pairwise independent family. That paper does not use the name
"leftover hash lemma". -/

namespace CslibFrontierTests.Probability.LeftoverHash

open Cslib Cslib.Probability Cslib.Probability.PMF

/-- The leftover hash lemma for a `k`-source and a two-universal family into `2 ^ m` values, in
bits: the joint law of the seed and the digest is within `Real.sqrt (2 ^ (m - k)) / 2` of the
seed paired with an independent uniform value. -/
private theorem leftover_hash_two_pow {Seed Input Output : Type} [Fintype Seed] [Finite Input]
    [Fintype Output] [Nonempty Output] {seed : PMF Seed} {hash : Seed → Input → Output}
    (hhash : IsTwoUniversal seed hash) {m : ℕ} (hm : Fintype.card Output = 2 ^ m)
    {source : PMF Input} {k : ℝ} (hk : k ≤ minEntropy source) :
    dist (seededHash seed source hash)
        (seed.bind fun s => (PMF.uniformOfFintype Output).map (s, ·)) ≤
      Real.sqrt (2 ^ ((m : ℝ) - k)) / 2 := by
  have := Fintype.ofFinite Input
  have h := hhash.leftover_hash_of_isSource (isSource_of_le_minEntropy hk 0)
  rw [hm, NNReal.coe_zero, zero_add] at h
  refine h.trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
    sub_eq_add_neg]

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
  (leftover_hash_two_pow (isPairwiseIndependentHash_toeplitzHash (F := ZMod 2)).isTwoUniversal
    (m := 64) (by simp [ZMod.card]) hk).trans_eq sqrt_two_rpow_sub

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

/-- The scalar affine family `x ↦ a x + b` over a finite field, with `a` and `b` uniform, is
two-universal. -/
theorem isTwoUniversal_mul_add {F : Type} [Field F] [Fintype F] :
    IsTwoUniversal (PMF.uniformOfFintype (F × F)) fun p (x : F) => p.1 * x + p.2 := by
  classical
  exact (isPairwiseIndependentHash_add_of_surjective
    (AddMonoidHom.mk' (fun (a x : F) => a * x) fun a b => funext fun x => add_mul a b x)
    fun x₁ x₂ hx c => ⟨c / (x₁ - x₂), by
      simp only [AddMonoidHom.mk'_apply, ← mul_sub, div_mul_cancel₀ c (sub_ne_zero.2 hx)]⟩
    ).isTwoUniversal

end CslibFrontierTests.Probability.LeftoverHash
