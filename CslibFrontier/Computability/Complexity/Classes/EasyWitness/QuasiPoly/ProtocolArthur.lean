/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ProtocolParams
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Tactic.PolyTime

/-!
# Arthur in the protocol of Murray and Williams, Theorem 3.1

The verifier of the Merlin–Arthur protocol of [MurrayWilliams2018], Theorem 3.1
([Santhanam2009] for the checker of `K`). On an instance `x` of length `n`, advice `adv` (the
binary digits of a number `a`), proof `π` and coins `ρ`, with the parameters of
`Cslib.Complexity.EasyWitness.QuasiPoly.instBound` at fixed exponents `r` (of the padding), `c`
and `d`:

1. **Guard.** Accept only if `n ≥ 2`, `|π| = proofLen n`, `|ρ| = coinLen n` and
   `a ≤ instBound n`.
2. **Instance.** If `a = instBound n`, the instance `z` of `K` is the reduction `R x` of the
   padded word `x ++ true ^ padLen n`, padded on the left with `true`s to length `a`. Otherwise
   `z` is the word `x` with its leading `true`s stripped, padded on the left to length `a`; reject
   if the stripped word is longer than `a`.
3. **Check.** Run the checker `chk` of `K` on `z`, the framed word that starts `π`, and the first
   `q |z|` coins.

Quasi-polynomial quantities (the padding, `instBound n`, `a`) are clamped to `|π|`, which does
not change the run on inputs that pass the guard, so that the verifier is polynomial-time on all
inputs.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.arthur`: the verifier.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.arthur_polyTime`: the verifier is
  polynomial-time in all four arguments.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.proofLen_polyTime`,
  `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.coinLen_polyTime`: the lengths are
  polynomial-time in unary `n`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 3.1
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
-/

open Turing.MultiTapeTM

@[expose] public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly.Protocol

/-- The advice, read as a binary number. -/
def adviceVal (a : Inp) : ℕ := ofBits a.advice

/-- The padding of the instance, clamped to the length of the proof. -/
def padCount (r : ℕ) (a : Inp) : ℕ := min a.proof.length (padLen r a.word.length)

/-- The length `instBound r c n` of the instances of `K`, clamped to the length of the proof. -/
def topCount (r c : ℕ) (a : Inp) : ℕ := min a.proof.length (instBound r c a.word.length)

/-- The advice, clamped to the length of the proof. -/
def lowCount (a : Inp) : ℕ := min a.proof.length (adviceVal a)

/-- The reduction `f` applied to the instance padded by `true`s (clamped). -/
def reduced (f : List Bool → List Bool) (r : ℕ) (a : Inp) : List Bool :=
  f (a.word ++ List.replicate (padCount r a) true)

/-- The instance with its leading `true`s stripped. -/
def stripped (a : Inp) : List Bool := a.word.dropWhile (· = true)

/-- Whether the advice is the largest one (the first branch of the protocol). -/
def isTop (r c : ℕ) (a : Inp) : Bool := lowCount a == topCount r c a

/-- The instance of `K` that Arthur checks. -/
def instWord (f : List Bool → List Bool) (r c : ℕ) (a : Inp) : List Bool :=
  if isTop r c a then
    List.replicate (topCount r c a - (reduced f r a).length) true ++ reduced f r a
  else List.replicate (lowCount a - (stripped a).length) true ++ stripped a

/-- Whether the instance is well formed: the first branch, or a stripped word that fits in the
advice. -/
def wellFormed (r c : ℕ) (a : Inp) : Bool :=
  isTop r c a || decide ((stripped a).length ≤ lowCount a)

/-- The guard: the instance has length at least `2`, the proof and the coins have their lengths,
and the advice is at most the largest one. -/
def passes (r c d : ℕ) (a : Inp) : Bool :=
  decide (2 ≤ a.word.length) && (a.proof.length == proofLen r c a.word.length) &&
    (a.coins.length == coinLen r c d a.word.length) &&
    decide (adviceVal a ≤ instBound r c a.word.length)

/-- The word that starts the proof: the first frame of the proof, with its frame. -/
def checkWord (a : Inp) : List Bool := delimit (undelimit a.proof)

/-- The first coins, as many as the checker reads on the instance. -/
def coins (f : List Bool → List Bool) (r c : ℕ) (q : Polynomial ℕ) (a : Inp) : List Bool :=
  a.coins.take (q.eval (instWord f r c a).length)

/-- **Arthur** in the protocol of [MurrayWilliams2018], Theorem 3.1: the guard, a well-formed
instance, and the checker `chk` of `K` on the instance, the word that starts the proof and the
first coins. -/
def arthur (f : List Bool → List Bool) (r c d : ℕ) (q : Polynomial ℕ)
    (chk : List Bool × List Bool × List Bool → Bool) (a : Inp) : Bool :=
  passes r c d a && wellFormed r c a &&
    chk (instWord f r c a, checkWord a, coins f r c q a)

/-! ### Polynomial time -/

section polytime

open ComputableInPolyTime

/-- The length of the proofs is polynomial-time in `n`, in unary. -/
@[local fun_prop]
theorem proofLen_polyTime (r c : ℕ) : ComputableInPolyTime (proofLen r c) encUnary encNat := by
  have hexp : ComputableInPolyTime (proofExp r c) encUnary encUnary := by
    have := unary_log_two
    polytime [proofExp]
  unfold proofLen
  exact ite_decide (unary_lt' id' (const 2)) (const 0) (binary_two_pow.comp hexp)

/-- The number of coins is polynomial-time in `n`, in unary. -/
@[local fun_prop]
theorem coinLen_polyTime (r c d : ℕ) : ComputableInPolyTime (coinLen r c d) encUnary encNat := by
  have hexp : ComputableInPolyTime (coinExp r c d) encUnary encUnary := by
    have := unary_log_two
    polytime [coinExp]
  have := binary_two_pow
  polytime [coinLen]

@[local fun_prop]
private theorem poly_stripped : ComputableInPolyTime stripped encInp encBits :=
  listToBits.comp (dropWhileWithInput (xs := fun a : Inp => a.word)
    (pred := fun _ b => decide (b = true))
    (bitsToList.comp (encInp_word_polyTime id')) (by polytime))

/-- **Arthur is polynomial-time** in the instance, the advice, the proof and the coins together,
when the reduction `f` and the checker `chk` are. -/
theorem arthur_polyTime {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (r c d : ℕ) (q : Polynomial ℕ)
    {chk : List Bool × List Bool × List Bool → Bool}
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool) :
    ComputableInPolyTime (arthur f r c d q chk) encInp encBool := by
  have := unary_log_two
  have := binary_two_pow
  have := bitsToNat
  have := ComputableInPolyTime.delimit
  have := ComputableInPolyTime.undelimit
  have := unary_eval q
  have hinst : ComputableInPolyTime (instWord f r c) encInp encBits := by
    polytime [instWord, isTop, reduced, padCount, topCount, lowCount, adviceVal, padLen, instBound]
  have hcoins : ComputableInPolyTime (coins f r c q) encInp encBits := by
    polytime [coins]
  polytime [arthur, passes, wellFormed, isTop, checkWord, lowCount, topCount, adviceVal, instBound]

end polytime

end Cslib.Complexity.EasyWitness.QuasiPoly.Protocol
