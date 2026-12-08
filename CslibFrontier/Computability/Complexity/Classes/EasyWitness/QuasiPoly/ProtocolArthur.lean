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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-!
# Arthur in the protocol of Murray and Williams, Theorem 3.1

The verifier of the Merlin–Arthur protocol of [MurrayWilliams2018], Theorem 3.1
([Santhanam2009] for the checker of `K`). On an instance `x` of length `n`, advice `adv` (the
binary digits of a number `a`), proof `π` and coins `ρ`:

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
def padCount (a : Inp) : ℕ := min a.proof.length (padLen a.word.length)

/-- The length `instBound c n` of the instances of `K`, clamped to the length of the proof. -/
def topCount (c : ℕ) (a : Inp) : ℕ := min a.proof.length (instBound c a.word.length)

/-- The advice, clamped to the length of the proof. -/
def lowCount (a : Inp) : ℕ := min a.proof.length (adviceVal a)

/-- The reduction `f` applied to the instance padded by `true`s (clamped). -/
def reduced (f : List Bool → List Bool) (a : Inp) : List Bool :=
  f (a.word ++ List.replicate (padCount a) true)

/-- The instance with its leading `true`s stripped. -/
def stripped (a : Inp) : List Bool := a.word.dropWhile (· = true)

/-- Whether the advice is the largest one (the first branch of the protocol). -/
def isTop (c : ℕ) (a : Inp) : Bool := lowCount a == topCount c a

/-- The instance of `K` that Arthur checks. -/
def instWord (f : List Bool → List Bool) (c : ℕ) (a : Inp) : List Bool :=
  if isTop c a then
    List.replicate (topCount c a - (reduced f a).length) true ++ reduced f a
  else List.replicate (lowCount a - (stripped a).length) true ++ stripped a

/-- Whether the instance is well formed: the first branch, or a stripped word that fits in the
advice. -/
def wellFormed (c : ℕ) (a : Inp) : Bool :=
  isTop c a || decide ((stripped a).length ≤ lowCount a)

/-- The guard: the instance has length at least `2`, the proof and the coins have their lengths,
and the advice is at most the largest one. -/
def passes (c d : ℕ) (a : Inp) : Bool :=
  decide (2 ≤ a.word.length) && (a.proof.length == proofLen c a.word.length) &&
    (a.coins.length == coinLen c d a.word.length) &&
    decide (adviceVal a ≤ instBound c a.word.length)

/-- The word that starts the proof: the first frame of the proof, with its frame. -/
def checkWord (a : Inp) : List Bool := delimit (undelimit a.proof)

/-- The first coins, as many as the checker reads on the instance. -/
def coins (f : List Bool → List Bool) (c : ℕ) (q : Polynomial ℕ) (a : Inp) : List Bool :=
  a.coins.take (q.eval (instWord f c a).length)

/-- **Arthur** in the protocol of [MurrayWilliams2018], Theorem 3.1: the guard, a well-formed
instance, and the checker `chk` of `K` on the instance, the word that starts the proof and the
first coins. -/
def arthur (f : List Bool → List Bool) (c d : ℕ) (q : Polynomial ℕ)
    (chk : List Bool × List Bool × List Bool → Bool) (a : Inp) : Bool :=
  passes c d a && wellFormed c a && chk (instWord f c a, checkWord a, coins f c q a)

/-! ### Polynomial time -/

section polytime

open ComputableInPolyTime

private theorem poly_n : ComputableInPolyTime (fun a : Inp => a.word.length) encInp encUnary :=
  length_bits.comp (encInp_word_polyTime id')

private theorem poly_T :
    ComputableInPolyTime (fun a : Inp => a.proof.length) encInp encUnary :=
  length_bits.comp (encInp_proof_polyTime id')

private theorem poly_R :
    ComputableInPolyTime (fun a : Inp => a.coins.length) encInp encUnary :=
  length_bits.comp (encInp_coins_polyTime id')

/-- `⌊log₂ n⌋ + 1`, in unary, from `n` in unary. -/
private theorem poly_lg {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => Nat.log 2 (n a) + 1) input encUnary :=
  unary_add' (unary_log_two.comp hn) (const 1)

private theorem poly_padLen {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => padLen (n a)) input encNat :=
  binary_two_pow.comp ((unary_pow 2).comp (poly_lg hn))

private theorem poly_instBound (c : ℕ) {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => instBound c (n a)) input encNat :=
  binary_two_pow.comp (unary_mul' (const (c + 1)) ((unary_pow 2).comp (poly_lg hn)))

private theorem poly_proofLen (c : ℕ) {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => proofLen c (n a)) input encNat := by
  have hexp : ComputableInPolyTime (fun a => proofExp c (n a)) input encUnary :=
    unary_add' (unary_mul' (const 2) (unary_mul' (const ((c + 2) ^ 2))
      ((unary_pow 4).comp (poly_lg hn)))) (const 12)
  have h := ite' (unary_lt' hn (const 2)) (const 0) (binary_two_pow.comp hexp)
  convert h using 2 with a
  simp only [proofLen, decide_eq_true_eq]
  rfl

private theorem poly_coinLen (c d : ℕ) {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => coinLen c d (n a)) input encNat := by
  have hexp : ComputableInPolyTime (fun a => coinExp c d (n a)) input encUnary :=
    unary_mul' (const d) (unary_add' (unary_mul' (const (c + 1))
      ((unary_pow 2).comp (poly_lg hn))) (const 2))
  have h := ite' (unary_lt' hn (const 2)) (const 0) (binary_two_pow.comp hexp)
  convert h using 2 with a
  simp only [coinLen, decide_eq_true_eq]
  rfl

/-- The length of the proofs is polynomial-time in `n`, in unary. -/
theorem proofLen_polyTime (c : ℕ) : ComputableInPolyTime (proofLen c) encUnary encNat :=
  poly_proofLen c id'

/-- The number of coins is polynomial-time in `n`, in unary. -/
theorem coinLen_polyTime (c d : ℕ) : ComputableInPolyTime (coinLen c d) encUnary encNat :=
  poly_coinLen c d id'

private theorem poly_adviceVal : ComputableInPolyTime adviceVal encInp encNat :=
  bitsToNat.comp (encInp_advice_polyTime id')

private theorem poly_padCount : ComputableInPolyTime padCount encInp encUnary :=
  binary_min_unary' poly_T (poly_padLen poly_n)

private theorem poly_topCount (c : ℕ) : ComputableInPolyTime (topCount c) encInp encUnary :=
  binary_min_unary' poly_T (poly_instBound c poly_n)

private theorem poly_lowCount : ComputableInPolyTime lowCount encInp encUnary :=
  binary_min_unary' poly_T poly_adviceVal

private theorem poly_reduced {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (reduced f) encInp encBits :=
  hf.comp (bitsAppend (encInp_word_polyTime id') ((bitsReplicate true).comp poly_padCount))

private theorem poly_stripped : ComputableInPolyTime stripped encInp encBits := by
  have hp : ComputableInPolyTime (fun p : Inp × Bool => decide (p.2 = true))
      (encProd encInp encBool) encBool := by
    simpa using snd encInp encBool
  have h := dropWhileWithInput (xs := fun a : Inp => a.word) (pred := fun _ b => decide (b = true))
    (bitsToList.comp (encInp_word_polyTime id')) hp
  exact listToBits.comp h

private theorem poly_isTop (c : ℕ) : ComputableInPolyTime (isTop c) encInp encBool :=
  unary_beq poly_lowCount (poly_topCount c)

private theorem poly_instWord {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (c : ℕ) :
    ComputableInPolyTime (instWord f c) encInp encBits := by
  have htop : ComputableInPolyTime (fun a => List.replicate (topCount c a - (reduced f a).length)
      true ++ reduced f a) encInp encBits :=
    bitsAppend ((bitsReplicate true).comp (unary_sub' (poly_topCount c)
      (length_bits.comp (poly_reduced hf)))) (poly_reduced hf)
  have hlow : ComputableInPolyTime (fun a => List.replicate (lowCount a - (stripped a).length)
      true ++ stripped a) encInp encBits :=
    bitsAppend ((bitsReplicate true).comp (unary_sub' poly_lowCount
      (length_bits.comp poly_stripped))) poly_stripped
  exact ite' (poly_isTop c) htop hlow

private theorem poly_wellFormed (c : ℕ) : ComputableInPolyTime (wellFormed c) encInp encBool :=
  bool_or' (poly_isTop c) (unary_le' (length_bits.comp poly_stripped) poly_lowCount)

private theorem poly_passes (c d : ℕ) : ComputableInPolyTime (passes c d) encInp encBool := by
  have h2 : ComputableInPolyTime (fun a : Inp => decide (2 ≤ a.word.length)) encInp encBool :=
    unary_le' (const 2) poly_n
  have h3 : ComputableInPolyTime
      (fun a : Inp => a.proof.length == proofLen c a.word.length) encInp encBool :=
    (unary_to_binary.comp poly_T).beq (poly_proofLen c poly_n)
  have h4 : ComputableInPolyTime
      (fun a : Inp => a.coins.length == coinLen c d a.word.length) encInp encBool :=
    (unary_to_binary.comp poly_R).beq (poly_coinLen c d poly_n)
  have h5 : ComputableInPolyTime
      (fun a : Inp => decide (adviceVal a ≤ instBound c a.word.length)) encInp encBool :=
    binary_le' poly_adviceVal (poly_instBound c poly_n)
  exact bool_and' (bool_and' (bool_and' h2 h3) h4) h5

private theorem poly_checkWord : ComputableInPolyTime checkWord encInp encBits :=
  delimit.comp (undelimit.comp (encInp_proof_polyTime id'))

private theorem poly_coins {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (c : ℕ) (q : Polynomial ℕ) :
    ComputableInPolyTime (coins f c q) encInp encBits :=
  bitsTakeWithInput (encInp_coins_polyTime id')
    ((unary_eval q).comp (length_bits.comp (poly_instWord hf c)))

/-- **Arthur is polynomial-time** in the instance, the advice, the proof and the coins together,
when the reduction `f` and the checker `chk` are. -/
theorem arthur_polyTime {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (c d : ℕ) (q : Polynomial ℕ)
    {chk : List Bool × List Bool × List Bool → Bool}
    (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool) :
    ComputableInPolyTime (arthur f c d q chk) encInp encBool :=
  bool_and' (bool_and' (poly_passes c d) (poly_wellFormed c))
    (hchk.comp ((poly_instWord hf c).prod (poly_checkWord.prod (poly_coins hf c q))))

end polytime

end Cslib.Complexity.EasyWitness.QuasiPoly.Protocol
