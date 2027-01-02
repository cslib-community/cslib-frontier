/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.FreivaldsSmallBias

/-!
# Collected results: derandomized Freivalds' verifier on the randomized Word RAM
-/

register_result "odonnell-freivalds-small-bias" where
  title := "Derandomized O(log n)-random-bit O(n²)-time Freivalds' verifier over 𝔽₂"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.25(b)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 166" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.FreivaldsSmallBias.randomBits_le,
    Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyTime_le,
    Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram_law,
    Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram_spec
  ]
  scope := "Formalizes O'Donnell Exercise 6.25(b) as a uniform, zero-advice randomized Word-RAM \
    program verifyProgram over ZMod 2: given n :: encodeMatrix A ++ encodeMatrix B ++ \
    encodeMatrix C for n × n matrices A, B, C over 𝔽₂, at any word width w with \
    Fits w (wordBound n) (O(log n) word bits by wordBound_le), verifyProgram constructs the \
    explicit irreducible trinomial modulus trinomialPolyCode (3 ^ trinomialExp n) of degree \
    degree n = 2 * 3 ^ trinomialExp n for TrinomialField (trinomialExp n) in O(log n) \
    instructions, draws randomBits n = 2 * degree n = O(log n) uniform random bits \
    (randomBits_le), generates the AGHP powering 1/3-biased probe vector in O(n log n) \
    instructions, and checks A *ᵥ (B *ᵥ x) = C *ᵥ x in O(n²) total worst-case instructions \
    (verifyTime_le), with completeness 1 when A * B = C and false-acceptance probability at \
    most 2 / 3 when A * B ≠ C."
