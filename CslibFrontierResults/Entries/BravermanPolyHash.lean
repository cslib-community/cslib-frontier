/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash

/-!
# Explicit polynomial-time `k`-wise independent polynomial-hash generator fooling `AC⁰`
-/

register_result "braverman-explicit-polytime-polyhash-ac0-prg" where
  title := "Explicit polynomial-time k-wise independent polynomial-hash generator fooling AC⁰"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := Braverman2010,
      theorem := "Main Theorem and Corollary 2 (r(m, d, ε)-independence ε-fools depth-d size-m \
        AC⁰ circuits)",
      locator := "ECCC TR09-011 (2009, SHA-256 6f28e9e9), §1.2 p. 2 & §3 p. 9 \
        (JACM 2010 unverified)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Braverman.polyHashBits_fools,
    Cslib.Circuits.Boolean.Braverman.ac0Independence_le,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_polyHashPRG,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0FieldTable,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_polyHashBits',
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_seedCoeffs',
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0Independence,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0FieldWidth
  ]
  review := .recorded
  reviewNote := "Primary open-access ECCC TR09-011 PDF for Braverman2010 (SHA-256 6f28e9e9, \
    matching Entries/MCSPAC0LowerBound.lean) inspected by author for locator recording; \
    published JACM 2010 is paywalled/unverified; awaits independent non-author source check."
  scope := "Provides an end-to-end closed multi-tape Turing-machine polynomial-time computable \
    (ComputableInPolyTime) PRG polyHashBits (fieldTable (ac0FieldWidth m)) (along with \
    component combinators) for bit-level Horner evaluation of k-wise independent polynomials \
    over BinaryField w with width ac0FieldWidth m and polylogarithmic independence \
    ac0Independence d Δ m (bounded via ac0Independence_le by \
    (64 * ac0ParamQ d m) ^ ((2 * Δ + 3) * (Δ + 7) + 1)). Fools every m-input unbounded-fan-in \
    Boolean circuit of size ≤ (m + 1)^d, FanInAtMost ((m + 1)^d), and depth ≤ Δ (depth counting \
    negations and constants, matching Braverman.Fooling) with fixed error 1 / 12 (rather than \
    parametric ε). Deviations from Braverman2010 Corollary 2: fixed 1 / 12 error, this \
    library's own constants and quadratic depth exponent (2 * Δ + 3) * (Δ + 7) + 1 (weaker than \
    Braverman's), and fixed (d, Δ) parameters outside the TM input with unary output length \
    encUnary m."
