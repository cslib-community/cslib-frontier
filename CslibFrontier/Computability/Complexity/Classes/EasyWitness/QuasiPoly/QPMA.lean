/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Cslib.Foundations.Data.BitString
public import Mathlib.Computability.Language

/-!
# Quasi-polynomial Merlin–Arthur protocols with advice and perfect completeness

`Cslib.Complexity.EasyWitness.QuasiPoly.QPMA` packages a Merlin–Arthur protocol of the kind
produced by [MurrayWilliams2018], Theorem 3.1: Arthur runs in polynomial time in the instance, the
advice, the proof and the coins together; the proofs and the coins have quasi-polynomial length
`2 ^ O((log n) ^ k)`, computable in polynomial time in unary `n`; the advice, which depends only on
the length of the instance, has `O((log n) ^ k)` bits. Completeness is perfect: an instance is in
the language when some proof is accepted on every coin string. For an instance outside the
language, every proof is accepted on at most a third of the coin strings (the `promise`).

The Merlin–Arthur verifiers of `Cslib.Complexity.IsMerlinArthurVerifier` are not reused: they have
no advice, their proofs and coin strings have polynomial length, and they only need bounded error
on members, while the protocol of Theorem 3.1 reads advice of `O((log n) ^ k)` bits, has proofs and
coins of quasi-polynomial length, and accepts members with probability one, which the
derandomization uses.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.Inp`: the input of Arthur.
* `Cslib.Complexity.EasyWitness.QuasiPoly.encInp`: the encoding of Arthur's input.
* `Cslib.Complexity.EasyWitness.QuasiPoly.QPMA`: the protocols.
* `Cslib.Complexity.EasyWitness.QuasiPoly.QPMA.language`: the language of a protocol.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 3.1
-/

open Turing.MultiTapeTM Finset

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- The input of Arthur: an instance, the advice, a proof and a coin string. -/
structure Inp where
  /-- The instance. -/
  word : List Bool
  /-- The advice for the length of the instance. -/
  advice : List Bool
  /-- The proof. -/
  proof : List Bool
  /-- The coin string. -/
  coins : List Bool

/-- The encoding of the input of Arthur: the instance, the advice and the proof framed, followed
by the coin string. -/
enc_structure encInp : Inp where
  word : encBits, advice : encBits, proof : encBits, coins : encBits

/-- **A Merlin–Arthur protocol with advice and perfect completeness**, of quasi-polynomial proof
and coin length: Arthur is the polynomial-time predicate `arthur` on an instance, the advice for
its length, a proof and a coin string. The lengths `proofLen n` and `coinLen n` sum to at most
`2 ^ (log₂ n + 1) ^ k`, and the advice has at most `(log₂ n + 1) ^ k` bits. If no proof is
accepted on every coin string, then every proof is accepted on at most a third of them. -/
structure QPMA where
  /-- The advice for instances of a given length. -/
  advice : ℕ → List Bool
  /-- The length of the proof for instances of a given length. -/
  proofLen : ℕ → ℕ
  /-- The number of coins flipped on instances of a given length. -/
  coinLen : ℕ → ℕ
  /-- The verifier on an instance, advice, proof and coin string. -/
  arthur : Inp → Bool
  /-- The exponent of the quasi-polynomial bounds. -/
  k : ℕ
  /-- The verifier is polynomial-time in all four arguments together. -/
  arthur_polyTime : ComputableInPolyTime arthur encInp encBool
  /-- The proof length is computable in polynomial time in `n`, given in unary. -/
  proofLen_polyTime : ComputableInPolyTime proofLen encUnary encNat
  /-- The coin length is computable in polynomial time in `n`, given in unary. -/
  coinLen_polyTime : ComputableInPolyTime coinLen encUnary encNat
  /-- The advice has `O((log n) ^ k)` bits. -/
  advice_le : ∀ n, (advice n).length ≤ (Nat.log 2 n + 1) ^ k
  /-- The proof and the coins have quasi-polynomial length. -/
  len_le : ∀ n, proofLen n + coinLen n ≤ 2 ^ (Nat.log 2 n + 1) ^ k
  /-- Soundness: if no proof is accepted on every coin string, every proof is accepted on at most
  a third of the coin strings. -/
  promise : ∀ x : List Bool,
    (¬ ∃ π : BitString (proofLen x.length), ∀ ρ : BitString (coinLen x.length),
      arthur ⟨x, advice x.length, List.ofFn π, List.ofFn ρ⟩ = true) →
    ∀ π : BitString (proofLen x.length),
      3 * #{ρ : BitString (coinLen x.length) |
        arthur ⟨x, advice x.length, List.ofFn π, List.ofFn ρ⟩ = true} ≤ 2 ^ coinLen x.length

/-- The language of a protocol: the instances `x` with a proof accepted on every coin string,
given the advice for `|x|`. -/
def QPMA.language (M : QPMA) : Language Bool :=
  {x | ∃ π : BitString (M.proofLen x.length), ∀ ρ : BitString (M.coinLen x.length),
    M.arthur ⟨x, M.advice x.length, List.ofFn π, List.ofFn ρ⟩ = true}

/-- Membership in the language of a protocol, unfolded. -/
theorem QPMA.mem_language_iff (M : QPMA) (x : List Bool) :
    x ∈ M.language ↔ ∃ π : BitString (M.proofLen x.length),
      ∀ ρ : BitString (M.coinLen x.length),
        M.arthur ⟨x, M.advice x.length, List.ofFn π, List.ofFn ρ⟩ = true :=
  Iff.rfl

/-- **Soundness** for an instance outside the language: every proof is accepted on at most a third
of the coin strings. -/
theorem QPMA.card_le_of_notMem_language (M : QPMA) {x : List Bool} (hx : x ∉ M.language)
    (π : BitString (M.proofLen x.length)) :
    3 * #{ρ : BitString (M.coinLen x.length) |
      M.arthur ⟨x, M.advice x.length, List.ofFn π, List.ofFn ρ⟩ = true} ≤
      2 ^ M.coinLen x.length :=
  M.promise x hx π

end Cslib.Complexity.EasyWitness.QuasiPoly
