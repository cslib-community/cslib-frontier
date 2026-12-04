/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Game.RepeatedInversion.SlotBound
public import CslibFrontier.Crypto.Protocols.HashChainAuth
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Computational security of Lamport / S/KEY hash-chain authentication

This module upgrades the algebraic hash-chain core in `Cslib.Crypto.Protocols.HashChainAuth`
to asymptotic and concrete computational security on bit strings (`List Bool`).

1. **Polynomial-time S/KEY algorithms (`encVerifierState`, `computableInPolyTime_otp`,
   `computableInPolyTime_initState`, `computableInPolyTime_verifyNext`,
   `computableInPolyTime_advanceNext`, `computableInPolyTime_verifySkip`)**:
   when `f : List Bool → List Bool` is deterministic polynomial time and length-preserving, word
   key derivation (`otp`), initial verifier setup (`initState`), single-step verification
   (`verifyNext`), state advancement (`advanceNext`), and skip verification (`verifySkip` with
   unary skip bound) are all computable in deterministic polynomial time.
2. **Adaptive S/KEY chain authentication (`hashChainAuthGame`, `hashChainInverter`,
   `OneWayPermutation.hashChainAuth_secure`)**: for a chain length schedule `d : ℕ → ℕ`, the
   challenger samples a uniform `n`-bit seed, initializes `st := initState f seed (d n)`, gives the
   forger `st.current = otp f seed (d n) 0`, answers adaptive token-reveal queries `i ∈ [1, d n]`
   with `otp f seed (d n) i`, and accepts any `(skip, tok)` passing `verifySkip f st skip tok`
   such that every revealed step `r ∈ [1, d n]` satisfies `r < skip`. Modeling `f` as a
   `OneWayPermutation` is essential: arbitrary `OneWay` functions can collapse after two steps
   (`CslibFrontier.Crypto.Computational.OneWay.IterateCounterexample`), whereas a one-way
   permutation keeps every intermediate chain value uniform on `{0,1}ⁿ` (`uniformList_map_iterate`,
   applying equally to TESLA keys `otp f seed n k`) and embeds directly into
   `RepeatedInversion.SlotBound` with concrete loss factor `dyadicSize (d n)` via the certified
   strict-PPT reduction `hashChainInverter` (`isPPT_hashChainInverter`).
3. **Single-state skip unforgeability (`hashChainStateGame`, `hashChainStateInverter`,
   `OneWayPermutation.hashChainState_secure`)**: at any fixed polynomial-time step schedule
   `s n < d n`, bridging `Protocols.HashChainAuth.probComp_verifySkip_le_inversionExperiment` gives
   an exact factor-`1` reduction from forging on `⟨otp f seed (d n) (s n), s n, d n⟩` to inverting
   a `OneWayPermutation`.

## Main definitions

* `Cslib.Crypto.encVerifierState`: word encoding of `Protocols.HashChainAuth.VerifierState`.
* `Cslib.Crypto.hashChainAuthGame`, `Cslib.Crypto.hashChainInverter`: adaptive S/KEY chain
  authentication game and its certified strict-PPT reduction to inverting `f`.
* `Cslib.Crypto.hashChainStateGame`, `Cslib.Crypto.hashChainStateInverter`: fixed-state
  `verifySkip` game and its factor-`1` strict-PPT reduction.

## Main results

* `Cslib.Crypto.succProbability_hashChainAuthGame_le`,
  `Cslib.Crypto.OneWayPermutation.hashChainAuth_secure`: concrete `dyadicSize (d n)` bound and
  asymptotic adaptive security of S/KEY hash-chain authentication from any `OneWayPermutation`.
* `Cslib.Crypto.succProbability_hashChainStateGame_le`,
  `Cslib.Crypto.OneWayPermutation.hashChainState_secure`: exact factor-`1` concrete bound and
  asymptotic security for fixed-state `verifySkip` verification.

## References

* [BonehShoup2023], Section 13.4.1 (Attack Game 13.3, Lemma 13.5, pp. 539–540) and Exercise 14.15
  (p. 612), via `Cslib.Crypto.repeatedIterateExperiment`.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Crypto.Protocols.HashChainAuth Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Encodings and polynomial-time hash-chain operations -/

/-- Framed word encoding of `VerifierState (List Bool)` with unary `step` and `limit` counters, so
iterated chain verification up to `limit` stays in polynomial time. -/
enc_structure encVerifierState : VerifierState (List Bool) where
  current : encBits,
  step : encUnary,
  limit : encUnary

/-- Framed word encoding for `otp` inputs `(seed, limit, step)`. -/
abbrev encOtpArgs : (List Bool × ℕ × ℕ) ↪ List Bool :=
  encProd encBits (encProd encUnary encUnary)

/-- Framed word encoding for `verifySkip` inputs `(state, skip, token)`. -/
abbrev encSkipArgs : (VerifierState (List Bool) × ℕ × List Bool) ↪ List Bool :=
  encProd encVerifierState (encProd encUnary encBits)

/-- Framed word encoding for hash-chain forger outputs `(skip, token)`. -/
abbrev encHashChainOut : (ℕ × List Bool) ↪ List Bool :=
  encProd encUnary encBits

/-- Framed word encoding for state-based S/KEY forger inputs `(n, state)`. -/
abbrev encHashChainStateIn : (ℕ × VerifierState (List Bool)) ↪ List Bool :=
  encProd encUnary encVerifierState

/-- An adaptive S/KEY hash-chain forger: given `(n, anchor)`, it adaptively queries token steps
via its word oracle and outputs `(skip, tok)`. -/
abbrev HashChainForger := ℕ → List Bool → WordOracleComp Unit (ℕ × List Bool)

/-- A non-oracle S/KEY forger attacking a given `VerifierState`. -/
abbrev HashChainStateForger := ℕ → VerifierState (List Bool) → ProbComp (ℕ × List Bool)

/-- Iterating a length-preserving function preserves bit length. -/
theorem length_iterate_eq {f : List Bool → List Bool}
    (hlen : ∀ word, (f word).length = word.length) (m : ℕ) (x : List Bool) :
    (f^[m] x).length = x.length :=
  congrFun (Function.iterate_invariant (g := List.length) (funext hlen) m) x

/-- Every iterate of a `OneWayPermutation` preserves uniform bitstrings on `{0,1}ⁿ`. In
particular, every S/KEY token and TESLA key `otp f seed n k` has a uniform distribution. -/
theorem uniformList_map_iterate {f : List Bool → List Bool} (hf : OneWayPermutation f)
    (m n : ℕ) : (BitString.uniformList n).map f^[m] = BitString.uniformList n := by
  induction m with
  | zero => exact PMF.map_id _
  | succ m ih =>
    rw [Function.iterate_succ', ← PMF.map_comp, ih]
    exact hf.uniformList_map n

private theorem eval_map_iterate_sampleList {f : List Bool → List Bool} (hf : OneWayPermutation f)
    (m n : ℕ) : ProbComp.eval (f^[m] <$> BitString.sampleList n) = BitString.uniformList n := by
  rw [ProbComp.eval_map, BitString.eval_sampleList, uniformList_map_iterate hf]

section PolyTime

variable {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
  (hlen : ∀ word, (f word).length = word.length)
include hf hlen

/-- Hash-chain token derivation `otp` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_otp :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => otp f p.1 p.2.1 p.2.2) encOtpArgs
      encBits := by
  have hcount : ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => p.2.1 - p.2.2) encOtpArgs
      encUnary := by polytime
  simpa only [otp] using ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) hcount
    (ComputableInPolyTime.fst encBits (encProd encUnary encUnary)) hf
    (fun _ => by simp [encBits, hlen])

/-- Initial S/KEY verifier setup `initState` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_initState :
    ComputableInPolyTime (fun p : List Bool × ℕ => initState f p.1 p.2)
      (encProd encBits encUnary) encVerifierState := by
  have hotp : ComputableInPolyTime (fun p : List Bool × ℕ => otp f p.1 p.2 0)
      (encProd encBits encUnary) encBits :=
    (computableInPolyTime_otp hf hlen).comp
      ((ComputableInPolyTime.fst encBits encUnary).prod
        ((ComputableInPolyTime.snd encBits encUnary).prod (ComputableInPolyTime.const 0)))
  exact encVerifierState_mk_polyTime hotp (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.snd encBits encUnary)

/-- Skip S/KEY verification `verifySkip` is deterministic polynomial time when `skip` is unary. -/
theorem computableInPolyTime_verifySkip :
    ComputableInPolyTime
      (fun p : VerifierState (List Bool) × ℕ × List Bool => verifySkip f p.1 p.2.1 p.2.2)
      encSkipArgs encBool := by
  have hpos : ComputableInPolyTime
      (fun p : VerifierState (List Bool) × ℕ × List Bool => decide (0 < p.2.1))
      encSkipArgs encBool := by polytime
  have hle : ComputableInPolyTime
      (fun p : VerifierState (List Bool) × ℕ × List Bool => decide (p.1.step + p.2.1 ≤ p.1.limit))
      encSkipArgs encBool := by polytime
  have hiter : ComputableInPolyTime
      (fun p : VerifierState (List Bool) × ℕ × List Bool => f^[p.2.1] p.2.2) encSkipArgs
      encBits :=
    ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) (by polytime) (by polytime) hf
      (fun _ => by simp [encBits, hlen])
  have heq : ComputableInPolyTime
      (fun p : VerifierState (List Bool) × ℕ × List Bool => f^[p.2.1] p.2.2 == p.1.current)
      encSkipArgs encBool :=
    hiter.beq (by polytime)
  have hfn : (fun p : VerifierState (List Bool) × ℕ × List Bool => verifySkip f p.1 p.2.1 p.2.2) =
      fun p => decide (0 < p.2.1) &&
        (decide (p.1.step + p.2.1 ≤ p.1.limit) && (f^[p.2.1] p.2.2 == p.1.current)) := by
    funext p; rw [Bool.eq_iff_iff]; simp [verifySkip]
  rw [hfn]
  exact ComputableInPolyTime.bool_and.comp
    (hpos.prod (ComputableInPolyTime.bool_and.comp (hle.prod heq)))

end PolyTime

/-- Single-step S/KEY verification `verifyNext` is deterministic polynomial time. -/
theorem computableInPolyTime_verifyNext {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (fun p : VerifierState (List Bool) × List Bool => verifyNext f p.1 p.2)
      (encProd encVerifierState encBits) encBool := by
  have hstep : ComputableInPolyTime (fun p : VerifierState (List Bool) × List Bool =>
      decide (p.1.step + 1 ≤ p.1.limit)) (encProd encVerifierState encBits) encBool := by polytime
  have heq : ComputableInPolyTime (fun p : VerifierState (List Bool) × List Bool =>
      f p.2 == p.1.current) (encProd encVerifierState encBits) encBool :=
    (hf.comp (ComputableInPolyTime.snd encVerifierState encBits)).beq (by polytime)
  have hfn : (fun p : VerifierState (List Bool) × List Bool => verifyNext f p.1 p.2) =
      fun p => decide (p.1.step + 1 ≤ p.1.limit) && (f p.2 == p.1.current) := by
    funext p; rw [Bool.eq_iff_iff]; simp [verifyNext]
  rw [hfn]
  exact ComputableInPolyTime.bool_and.comp (hstep.prod heq)

/-- Advancing the S/KEY verifier state `advanceNext` is computable in deterministic polynomial
time. -/
theorem computableInPolyTime_advanceNext :
    ComputableInPolyTime
      (fun p : List Bool × VerifierState (List Bool) => advanceNext p.1 p.2)
      (encProd encBits encVerifierState) encVerifierState := by
  unfold advanceNext
  exact encVerifierState_mk_polyTime (by polytime) (by polytime) (by polytime)

/-! ### Adaptive S/KEY hash-chain security game and reduction -/

/-- Decoded unary step index of a hash-chain reveal request. -/
def hashChainRequestStep (req : Unit × List Bool) : ℕ :=
  Decoder.unary.decode req.2

/-- Token-reveal oracle for an S/KEY chain of depth `d n`: queries for steps `1 ≤ i ≤ d n`
receive `otp f seed (d n) i`, and out-of-range queries receive the empty word. -/
def hashChainOracle (f : List Bool → List Bool) (d : ℕ → ℕ) (seed : List Bool)
    (n : ℕ) (req : Unit × List Bool) : List Bool :=
  let step := hashChainRequestStep req
  if 1 ≤ step ∧ step ≤ d n then otp f seed (d n) step else []

/-- Freshness predicate for an adaptive S/KEY claim `(skip, _)`: every valid revealed token query
`r ∈ [1, D]` in `log` must have strictly smaller step `r < skip`. -/
def hashChainFresh (D skip : ℕ)
    (log : List ((Unit × List Bool) × List Bool)) : Bool :=
  log.all fun entry =>
    let step := hashChainRequestStep entry.1
    !(decide (1 ≤ step) && decide (step ≤ D)) || decide (step < skip)

/-- Adaptive S/KEY hash-chain authentication experiment at security parameter `n`. The challenger
samples a uniform `n`-bit seed, hands `adversary` the anchor `(initState f seed (d n)).current`,
answers adaptive reveal queries via `hashChainOracle`, and accepts any valid `verifySkip` output
`(skip, tok)` strictly beyond all revealed chain steps. -/
noncomputable def hashChainAuthGame (f : List Bool → List Bool) (d : ℕ → ℕ)
    (adversary : HashChainForger) (n : ℕ) : ProbComp Bool := do
  let seed ← BitString.sampleList n
  let st := initState f seed (d n)
  let out ← ProbOracleComp.runLogWith (adversary n st.current)
    (fun _ req => some (pure (hashChainOracle f d seed n req)))
  let (skip, tok) := out.1
  return verifySkip f st skip tok && hashChainFresh (d n) skip out.2

/-- Map S/KEY step indices to 0-based chain positions for `RepeatedInversion` (`n = 1` chain of
depth `D`). Valid steps `1 ≤ i ≤ D` map to `D - i < D`; out-of-range steps map to `D`. -/
private def chainIdx (D i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ D then D - i else D

/-- Typed adversary adapter translating `HashChainForger` into `RepeatedInversion`'s query/claim
type `Unit × List Bool` using unary step encoding on the output claim. -/
private noncomputable def toRepeatedForger (n : ℕ) (adversary : HashChainForger) :
    List (List Bool) → ProbOracleComp (fun _ : Unit × List Bool => List Bool)
      ((Unit × List Bool) × List Bool) :=
  fun ys => do
    let out ← adversary n (ys.getD 0 [])
    return (((), encUnary out.1), out.2)

/-- Word-level S/KEY reduction inverting `f` from an adaptive `HashChainForger`: guesses a chain
position `g ← sampleDyadicIndex (d n)`, plants challenge `c` at step `d n - g - 1` (anchor
`f^[d n - 1 - g] c`), simulates tokens for steps `1 ≤ step < d n - g`, and iterates the forger's
claim back to preimage level `g`. -/
noncomputable def hashChainInverter (f : List Bool → List Bool) (d : ℕ → ℕ)
    (adversary : HashChainForger) : Inverter := fun n c => do
  let g ← ProbComp.sampleDyadicIndex (d n)
  if g < d n then do
    let anchor := f^[d n - 1 - g] c
    let out ← ((adversary n anchor).runState fun req (_ : Unit) =>
      let step := hashChainRequestStep req
      if 1 ≤ step ∧ step < d n - g then
        return (f^[d n - step - g - 1] c, ())
      else
        return ([], ())).run ()
    let (skip, tok) := out.1
    if d n - g ≤ skip ∧ skip ≤ d n then
      return f^[skip - (d n - g)] tok
    else
      return []
  else
    return []

private structure ChainCtx where
  param : ℕ
  challenge : List Bool
  guess : ℕ

private enc_structure encChainCtx : ChainCtx where
  param : encUnary,
  challenge : encBits,
  guess : encUnary

private def chainPrepare (f : List Bool → List Bool) (d : ℕ → ℕ) (ctx : ChainCtx) :
    ℕ × List Bool :=
  (ctx.param, f^[d ctx.param - 1 - ctx.guess] ctx.challenge)

private def chainHandler (f : List Bool → List Bool) (d : ℕ → ℕ) (ctx : ChainCtx)
    (req : Unit × List Bool) (_ : Unit) : ProbComp (List Bool × Unit) :=
  let step := hashChainRequestStep req
  if 1 ≤ step ∧ step < d ctx.param - ctx.guess then
    pure (f^[d ctx.param - step - ctx.guess - 1] ctx.challenge, ())
  else
    pure ([], ())

private def chainPost (f : List Bool → List Bool) (d : ℕ → ℕ)
    (r : ChainCtx × (ℕ × List Bool) × Unit) : List Bool :=
  let (ctx, (skip, tok), _) := r
  if d ctx.param - ctx.guess ≤ skip ∧ skip ≤ d ctx.param then
    f^[skip - (d ctx.param - ctx.guess)] tok
  else
    []

private theorem computableInPolyTime_chainPrepare {f : List Bool → List Bool} {d : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (chainPrepare f d) encChainCtx (encProd encUnary encBits) := by
  have hcount : ComputableInPolyTime (fun ctx : ChainCtx => d ctx.param - 1 - ctx.guess)
      encChainCtx encUnary := by
    have hd' : ComputableInPolyTime (fun ctx : ChainCtx => d ctx.param) encChainCtx encUnary :=
      hd.comp (by polytime)
    polytime
  have hbase : ComputableInPolyTime (fun ctx : ChainCtx => ctx.challenge) encChainCtx encBits :=
    encChainCtx_challenge_polyTime ComputableInPolyTime.id'
  have hanchor := ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) hcount hbase hf
    (fun _ => by simp [encBits, hlen])
  exact (encChainCtx_param_polyTime ComputableInPolyTime.id').prod hanchor

private theorem isPPTOn_chainHandler {f : List Bool → List Bool} {d : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsPPTOn (encHandlerCall encChainCtx encUnit encUnit) (encProd encBits encUnit)
      (fun p => chainHandler f d p.1 p.2.1 p.2.2) := by
  have hstep : ComputableInPolyTime (fun p : ChainCtx × (Unit × List Bool) × Unit =>
      hashChainRequestStep p.2.1) (encHandlerCall encChainCtx encUnit encUnit) encUnary := by
    have heq : (fun p : ChainCtx × (Unit × List Bool) × Unit => hashChainRequestStep p.2.1) =
        fun p => p.2.1.2.length := rfl
    rw [heq]
    exact ComputableInPolyTime.length_bits.comp (by polytime)
  have hd' : ComputableInPolyTime (fun p : ChainCtx × (Unit × List Bool) × Unit => d p.1.param)
      (encHandlerCall encChainCtx encUnit encUnit) encUnary := hd.comp (by polytime)
  have hcond : ComputableInPolyTime (fun p : ChainCtx × (Unit × List Bool) × Unit =>
      decide (1 ≤ hashChainRequestStep p.2.1 ∧
        hashChainRequestStep p.2.1 < d p.1.param - p.1.guess))
      (encHandlerCall encChainCtx encUnit encUnit) encBool := by polytime
  have hcount : ComputableInPolyTime (fun p : ChainCtx × (Unit × List Bool) × Unit =>
      d p.1.param - hashChainRequestStep p.2.1 - p.1.guess - 1)
      (encHandlerCall encChainCtx encUnit encUnit) encUnary := by polytime
  have hbase : ComputableInPolyTime (fun p : ChainCtx × (Unit × List Bool) × Unit =>
      p.1.challenge) (encHandlerCall encChainCtx encUnit encUnit) encBits :=
    encChainCtx_challenge_polyTime (by polytime)
  have hthen := (ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) hcount hbase hf
    (fun _ => by simp [encBits, hlen])).prod
      (ComputableInPolyTime.const (encIn := encHandlerCall encChainCtx encUnit encUnit)
        (encOut := encUnit) ())
  have heq : (fun p : ChainCtx × (Unit × List Bool) × Unit => chainHandler f d p.1 p.2.1 p.2.2) =
      fun p : ChainCtx × (Unit × List Bool) × Unit =>
        pure (if decide (1 ≤ hashChainRequestStep p.2.1 ∧
            hashChainRequestStep p.2.1 < d p.1.param - p.1.guess) = true then
          (f^[d p.1.param - hashChainRequestStep p.2.1 - p.1.guess - 1] p.1.challenge, ())
        else ([], ())) := by
    funext p
    by_cases h : 1 ≤ hashChainRequestStep p.2.1 ∧
        hashChainRequestStep p.2.1 < d p.1.param - p.1.guess <;>
      simp [chainHandler, h]
  rw [heq]
  exact (ComputableInPolyTime.ite hcond hthen (ComputableInPolyTime.const _)).isPPTOn

private theorem computableInPolyTime_chainPost {f : List Bool → List Bool} {d : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime (chainPost f d)
      (encProd encChainCtx (encProd (encProd encUnary encBits) encUnit)) encBits := by
  have hd' : ComputableInPolyTime (fun r : ChainCtx × (ℕ × List Bool) × Unit => d r.1.param)
      (encProd encChainCtx (encProd (encProd encUnary encBits) encUnit)) encUnary :=
    hd.comp (by polytime)
  have hcond : ComputableInPolyTime (fun r : ChainCtx × (ℕ × List Bool) × Unit =>
      decide (d r.1.param - r.1.guess ≤ r.2.1.1 ∧ r.2.1.1 ≤ d r.1.param))
      (encProd encChainCtx (encProd (encProd encUnary encBits) encUnit)) encBool := by polytime
  have hcount : ComputableInPolyTime (fun r : ChainCtx × (ℕ × List Bool) × Unit =>
      r.2.1.1 - (d r.1.param - r.1.guess))
      (encProd encChainCtx (encProd (encProd encUnary encBits) encUnit)) encUnary := by polytime
  have hbase : ComputableInPolyTime (fun r : ChainCtx × (ℕ × List Bool) × Unit => r.2.1.2)
      (encProd encChainCtx (encProd (encProd encUnary encBits) encUnit)) encBits := by polytime
  have hthen := ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) hcount hbase hf
    (fun _ => by simp [encBits, hlen])
  have heq : chainPost f d = fun r : ChainCtx × (ℕ × List Bool) × Unit =>
      if decide (d r.1.param - r.1.guess ≤ r.2.1.1 ∧ r.2.1.1 ≤ d r.1.param) = true then
        f^[r.2.1.1 - (d r.1.param - r.1.guess)] r.2.1.2
      else [] := by
    funext r; simp [chainPost]
  rw [heq]
  exact ComputableInPolyTime.ite hcond hthen (ComputableInPolyTime.const [])

/-- `hashChainInverter` runs in uniform strict PPT whenever `f`, `d`, and `adversary` do. -/
theorem isPPT_hashChainInverter {f : List Bool → List Bool} {d : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    {adversary : HashChainForger} (hadversary : IsOraclePPT (encProd encUnary encBits) adversary) :
    IsPPT encBits (hashChainInverter f d adversary) := by
  have hres : ComputableInPolyTime (fun p : ChainCtx × List Bool => p.1.challenge.length)
      (encProd encChainCtx encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (by polytime)
  have hpres : ∀ ctx (_req : Unit × List Bool) (_s : Unit), True →
      ∀ res ∈ (ProbComp.eval (chainHandler f d ctx _req _s)).support,
        True ∧ res.1.length ≤ ctx.challenge.length ∧
          (encUnit res.2).length ≤ (encUnit _s).length + ctx.challenge.length := by
    intro ctx req _ _ res hres
    refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
    dsimp only [chainHandler] at hres
    split_ifs at hres <;>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres <;>
      subst hres <;> simp [length_iterate_eq hlen]
  have hrun := IsOraclePPT.isPPTOn_runState (resources := fun ctx _ => ctx.challenge.length)
    hadversary (computableInPolyTime_chainPrepare hf hlen hd)
    (isPPTOn_chainHandler hf hlen hd) (ComputableInPolyTime.const ()) (fun _ _ => True)
    (fun _ => trivial) hres hpres
  have hsample : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (d p.1)) :=
    isPPTOn_sampleDyadicIndex (hd.comp (by polytime))
  have hd' : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => d p.1.1)
      (encProd (encProd encUnary encBits) encUnary) encUnary := hd.comp (by polytime)
  have hlt : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => decide (p.2 < d p.1.1))
      (encProd (encProd encUnary encBits) encUnary) encBool := by polytime
  have hctx : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => (⟨p.1.1, p.1.2, p.2⟩ : ChainCtx))
      (encProd (encProd encUnary encBits) encUnary) encChainCtx :=
    encChainCtx_mk_polyTime (by polytime) (by polytime) (by polytime)
  have hdo : IsPPTOn (encProd (encProd encUnary encBits) encUnary) encBits
      (fun p : (ℕ × List Bool) × ℕ =>
        let ctx : ChainCtx := ⟨p.1.1, p.1.2, p.2⟩
        do
          let out ← ((adversary (chainPrepare f d ctx).1 (chainPrepare f d ctx).2).runState
            (fun req s => chainHandler f d ctx req s)).run ()
          return chainPost f d (ctx, out)) := by
    simpa only [bind_pure_comp] using (hrun.preprocess hctx).map_with
      ((computableInPolyTime_chainPost hf hlen hd).comp
        ((hctx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  let body : ℕ → List Bool → ProbComp (List Bool) := fun n c => do
    let g ← ProbComp.sampleDyadicIndex (d n)
    if decide (g < d n) = true then
      let ctx : ChainCtx := ⟨n, c, g⟩
      let out ← ((adversary (chainPrepare f d ctx).1 (chainPrepare f d ctx).2).runState
        (fun req s => chainHandler f d ctx req s)).run ()
      return chainPost f d (ctx, out)
    else
      return []
  have hbody : IsPPTOn (encProd encUnary encBits) encBits (fun input => body input.1 input.2) :=
    hsample.bind_with (IsPPTOn.ite hlt hdo
      (ComputableInPolyTime.const (encIn := encProd (encProd encUnary encBits) encUnary)
        (encOut := encBits) []).isPPTOn)
  exact hbody.isPPT.congr fun n c => by
    dsimp only [body, chainPrepare, chainHandler, chainPost, hashChainInverter]
    simp only [decide_eq_true_eq, apply_ite pure]

private theorem chainIdx_verify_eq (f : List Bool → List Bool) {D : ℕ} (hD : 0 < D)
    (seed : List Bool) (q : Unit × List Bool) (tok : List Bool) :
    verifySkip f (initState f seed D) (Decoder.unary.decode q.2) tok =
      chainVerify f D [f^[D] seed] (chainIdx D (hashChainRequestStep q)) tok := by
  simp only [verifySkip, chainVerify, initState, otp, Nat.sub_zero, Nat.zero_add,
    hashChainRequestStep]
  by_cases h : 1 ≤ Decoder.unary.decode q.2 ∧ Decoder.unary.decode q.2 ≤ D
  · have hlt : D - Decoder.unary.decode q.2 < D := Nat.sub_lt hD h.1
    have hidx : chainIdx D (Decoder.unary.decode q.2) = D - Decoder.unary.decode q.2 := by
      simp [chainIdx, h]
    rw [hidx, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
      show D - (D - Decoder.unary.decode q.2) = Decoder.unary.decode q.2 by omega,
      Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, beq_iff_eq, List.getElem?_cons_zero, Option.some.injEq]
    exact ⟨fun ⟨_, _, heq⟩ => heq.symm, fun heq => ⟨h.1, h.2, heq.symm⟩⟩
  · have hfalse : ¬ (0 < Decoder.unary.decode q.2 ∧ Decoder.unary.decode q.2 ≤ D ∧
        f^[Decoder.unary.decode q.2] tok = f^[D] seed) := by omega
    have hidx : chainIdx D (Decoder.unary.decode q.2) = D := by simp [chainIdx, h]
    rw [hidx, Nat.div_self hD, decide_eq_false hfalse]
    simp

private theorem chainIdx_fresh_eq {D : ℕ} (hD : 0 < D) (q : Unit × List Bool)
    (tok : List Bool) (log : List ((Unit × List Bool) × List Bool))
    (h1 : 1 ≤ Decoder.unary.decode q.2) (h2 : Decoder.unary.decode q.2 ≤ D) :
    hashChainFresh D (Decoder.unary.decode q.2) log =
      chainUnrevealed (fun q : Unit × List Bool => chainIdx D (hashChainRequestStep q))
        D q tok log := by
  dsimp only [hashChainFresh, chainUnrevealed, hashChainRequestStep]
  congr 1 with entry
  have hqlt : D - Decoder.unary.decode q.2 < D := Nat.sub_lt hD h1
  have hq : 1 ≤ Decoder.unary.decode q.2 ∧ Decoder.unary.decode q.2 ≤ D := ⟨h1, h2⟩
  have hqidx : chainIdx D (Decoder.unary.decode q.2) = D - Decoder.unary.decode q.2 := by
    simp [chainIdx, hq]
  simp only [hqidx, Nat.div_eq_of_lt hqlt, Nat.mod_eq_of_lt hqlt]
  by_cases hr : 1 ≤ Decoder.unary.decode entry.1.2 ∧ Decoder.unary.decode entry.1.2 ≤ D
  · have hrlt : D - Decoder.unary.decode entry.1.2 < D := Nat.sub_lt hD hr.1
    have he : chainIdx D (Decoder.unary.decode entry.1.2) =
        D - Decoder.unary.decode entry.1.2 := by
      simp [chainIdx, hr]
    simp only [he, Nat.div_eq_of_lt hrlt, Nat.mod_eq_of_lt hrlt]
    simp [hr.1, hr.2]
    omega
  · have he : chainIdx D (Decoder.unary.decode entry.1.2) = D := by simp [chainIdx, hr]
    simp only [he, Nat.div_self hD]
    simp
    omega

private theorem eval_hashChainAuthGame_eq_repeated (f : List Bool → List Bool) {D n : ℕ}
    (hD : 0 < D) (adversary : HashChainForger) :
    ProbComp.eval (hashChainAuthGame f (fun _ => D) adversary n) =
      ProbComp.eval (repeatedIterateUnrevealedExperiment
        (fun q : Unit × List Bool => chainIdx D (hashChainRequestStep q))
        (BitString.sampleList n) f 1 D (toRepeatedForger n adversary)) := by
  simp only [hashChainAuthGame, repeatedIterateUnrevealedExperiment, forgeExperiment,
    chainKeyGen, OracleComp.replicate_succ, OracleComp.replicate_zero, List.map_cons,
    List.map_nil, toRepeatedForger, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  have hinit : ([f^[D] seed].getD 0 []) = (initState f seed D).current := by
    simp [initState, otp]
  have hsign : (chainSigner (fun q : Unit × List Bool =>
        chainIdx D (hashChainRequestStep q)) f D) [seed] =
      fun _ req => some (pure (hashChainOracle f (fun _ => D) seed n req)) := by
    funext _ req
    simp only [chainSigner, Signer.ofSign_apply, hashChainOracle, chainIdx, chainSlot]
    split_ifs with h
    · have hlt : D - hashChainRequestStep req < D := Nat.sub_lt hD h.1
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      simp [otp]
    · have hdef : (default : List Bool) = [] := rfl
      simp [Nat.div_self hD, Nat.mod_self, Function.iterate_zero, hdef]
  have hlog :
      ProbComp.eval (ProbOracleComp.runLogWith (adversary n (initState f seed D).current)
        (fun _ req => some (pure (hashChainOracle f (fun _ => D) seed n req)))) =
      (ProbComp.eval (ProbOracleComp.runLogWith
        (do
          let out ← adversary n ([f^[D] seed].getD 0 [])
          return (((), encUnary out.1), out.2))
        (chainSigner (fun q : Unit × List Bool => chainIdx D (hashChainRequestStep q))
          f D [seed]))).map
        fun r => ((Decoder.unary.decode r.1.1.2, r.1.2), r.2) := by
    rw [hinit, hsign]
    have hmap :
        (do
          let out ← adversary n (initState f seed D).current
          return (((), encUnary out.1), out.2)) =
        (fun out : ℕ × List Bool => (((), encUnary out.1), out.2)) <$>
          adversary n (initState f seed D).current :=
      bind_pure_comp (fun out : ℕ × List Bool => (((), encUnary out.1), out.2))
        (adversary n (initState f seed D).current)
    rw [hmap, ProbOracleComp.runLogWith_map, ProbComp.eval_map, PMF.map_comp]
    have hcomp : ((fun r : ((Unit × List Bool) × List Bool) ×
          List ((Unit × List Bool) × List Bool) =>
        ((Decoder.unary.decode r.1.1.2, r.1.2), r.2)) ∘
        Prod.map (fun out : ℕ × List Bool => (((), encUnary out.1), out.2)) id) = id := by
      funext r
      dsimp only [Function.comp_apply, Prod.map, id]
      simp only [Decoder.unary.decode_enc]
    rw [hcomp, PMF.map_id]
  rw [hlog, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨q, tok⟩, log⟩ _ => ?_
  change PMF.pure (verifySkip f (initState f seed D) (Decoder.unary.decode q.2) tok &&
      hashChainFresh D (Decoder.unary.decode q.2) log) = _
  by_cases hv : verifySkip f (initState f seed D) (Decoder.unary.decode q.2) tok = true
  · simp only [← chainIdx_verify_eq f hD seed q tok, hv, Bool.true_and]
    simp only [verifySkip, initState] at hv
    have hv' := of_decide_eq_true hv
    exact congrArg PMF.pure (chainIdx_fresh_eq hD q tok log hv'.1 (by omega))
  · simp [← chainIdx_verify_eq f hD seed q tok, hv]

private noncomputable def hashChainBranch (f : List Bool → List Bool) (D n g : ℕ)
    (adversary : HashChainForger) (c : List Bool) : ProbComp (List Bool) := do
  let anchor := f^[D - 1 - g] c
  let out ← ((adversary n anchor).runState fun req (_ : Unit) =>
    let step := hashChainRequestStep req
    if 1 ≤ step ∧ step < D - g then
      return (f^[D - step - g - 1] c, ())
    else
      return ([], ())).run ()
  let (skip, tok) := out.1
  if D - g ≤ skip ∧ skip ≤ D then
    return f^[skip - (D - g)] tok
  else
    return []

private theorem slotOracle_eq_branch (f : List Bool → List Bool) {D g : ℕ}
    (hD : 0 < D) (c : List Bool) (req : Unit × List Bool) :
    (if chainIdx D (hashChainRequestStep req) / D = 0 then
        if g < chainIdx D (hashChainRequestStep req) % D then
          f^[chainIdx D (hashChainRequestStep req) % D - g - 1] c
        else ([] : List Bool)
      else chainSlot f D [[]] (chainIdx D (hashChainRequestStep req))) =
    (let step := hashChainRequestStep req
     if 1 ≤ step ∧ step < D - g then f^[D - step - g - 1] c else []) := by
  by_cases h1 : 1 ≤ hashChainRequestStep req ∧ hashChainRequestStep req ≤ D
  · have hlt : D - hashChainRequestStep req < D := Nat.sub_lt hD h1.1
    have hidx : chainIdx D (hashChainRequestStep req) = D - hashChainRequestStep req := by
      simp [chainIdx, h1]
    rw [hidx, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    by_cases h2 : hashChainRequestStep req < D - g
    · have hg : g < D - hashChainRequestStep req := by omega
      simp [h1.1, h2, hg]
    · have hg : ¬ (g < D - hashChainRequestStep req) := by omega
      simp [h2, hg]
  · have hidx : chainIdx D (hashChainRequestStep req) = D := by simp [chainIdx, h1]
    rw [hidx, Nat.div_self hD]
    have hneg : ¬ (1 ≤ hashChainRequestStep req ∧ hashChainRequestStep req < D - g) := by omega
    have hdef : (default : List Bool) = [] := rfl
    simp [chainSlot, Nat.div_self hD, Nat.mod_self, Function.iterate_zero, hneg, hdef]

private theorem eval_slotInverter_eq_branch (f : List Bool → List Bool) {D n g : ℕ}
    (hD : 0 < D) (hg : g < D) (adversary : HashChainForger) (c : List Bool) :
    ProbComp.eval (slotInverter (fun q : Unit × List Bool => chainIdx D (hashChainRequestStep q))
      (BitString.sampleList n) f 1 D g (toRepeatedForger n adversary) c) =
    ProbComp.eval (hashChainBranch f D n g adversary c) := by
  have hst : (fun req (_ : Unit) =>
      let step := hashChainRequestStep req
      if 1 ≤ step ∧ step < D - g then
        (return (f^[D - step - g - 1] c, ()) : ProbComp (List Bool × Unit))
      else
        return ([], ())) =
      fun req => StateT.lift (pure (let step := hashChainRequestStep req
        if 1 ≤ step ∧ step < D - g then f^[D - step - g - 1] c else [])) := by
    funext req s
    dsimp only [StateT.lift]
    split_ifs <;> simp
  have hrep : (OracleComp.replicate (1 - 1) (BitString.sampleList n) :
      ProbComp (List (List Bool))) = pure [] := by
    rw [Nat.sub_self, OracleComp.replicate_zero]
  have hdef : (default : List Bool) = [] := rfl
  simp only [slotInverter, hashChainBranch, Nat.div_eq_of_lt hg, Nat.mod_eq_of_lt hg,
    Nat.sub_zero, hrep, toRepeatedForger]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, List.map_nil,
    List.nil_append, List.getD_cons_zero, ProbOracleComp.run_bind,
    ProbOracleComp.run_pure, PMF.bind_bind]
  rw [hst, ProbOracleComp.runState_lift]
  simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def, hdef,
    slotOracle_eq_branch f hD c]
  refine PMF.bind_congr_on_support _ _ _ fun (out : ℕ × List Bool) _ => ?_
  simp only [hashChainRequestStep, Decoder.unary.decode_enc]
  by_cases h1 : 1 ≤ out.1 ∧ out.1 ≤ D
  · have hlt : D - out.1 < D := Nat.sub_lt hD h1.1
    have hidx : chainIdx D out.1 = D - out.1 := by simp [chainIdx, h1]
    rw [hidx, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    by_cases h2 : D - g ≤ out.1
    · have hle : D - out.1 ≤ g := by omega
      have hpow : f^[g - (D - out.1)] out.2 = f^[out.1 - (D - g)] out.2 := by
        congr 1; omega
      simp [h2, h1.2, hle, hpow]
    · have hnle : ¬ (D - out.1 ≤ g) := by omega
      have hne : ¬ (D - g ≤ out.1 ∧ out.1 ≤ D) := by omega
      simp only [hnle, and_false, hne, ite_false, ProbComp.eval_pure]
  · have hidx : chainIdx D out.1 = D := by simp [chainIdx, h1]
    rw [hidx, Nat.div_self hD]
    have hne : ¬ (D - g ≤ out.1 ∧ out.1 ≤ D) := by omega
    simp only [one_ne_zero, false_and, hne, ite_false, ProbComp.eval_pure]

private theorem sum_range_branch_le_dyadic {f : List Bool → List Bool} (d : ℕ → ℕ)
    (adversary : HashChainForger) (n : ℕ) :
    ∑ g ∈ Finset.range (d n),
      ProbComp.eval (inversionExperiment (BitString.sampleList n) f
        (hashChainBranch f (d n) n g adversary)) true ≤
    (dyadicSize (d n) : ℝ≥0∞) *
      ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n) true := by
  have hcomm :
      ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n) =
      (ProbComp.eval (ProbComp.sampleDyadicIndex (d n))).bind fun g =>
        if g < d n then
          ProbComp.eval (inversionExperiment (BitString.sampleList n) f
            (hashChainBranch f (d n) n g adversary))
        else
          (BitString.uniformList n).bind fun x => PMF.pure (f [] == f x) := by
    simp only [inversionGame, inversionExperiment, hashChainInverter, hashChainBranch,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, BitString.eval_sampleList]
    rw [PMF.bind_comm]
    congr 1 with g
    split_ifs with hg
    · simp [ProbComp.eval_bind, PMF.bind_bind]
    · simp [ProbComp.eval_pure, PMF.pure_bind]
  rw [hcomm, ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply]
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Function.comp_apply,
    ← Finset.mul_sum]
  have hsub : ∑ g ∈ Finset.range (d n),
        ProbComp.eval (inversionExperiment (BitString.sampleList n) f
          (hashChainBranch f (d n) n g adversary)) true ≤
      ∑ i : Fin (dyadicSize (d n)),
        (if i.val < d n then
          ProbComp.eval (inversionExperiment (BitString.sampleList n) f
            (hashChainBranch f (d n) n i.val adversary))
        else
          (BitString.uniformList n).bind fun x => PMF.pure (f [] == f x)) true := by
    simp only [apply_ite (fun μ : PMF Bool => μ true)]
    rw [Fin.sum_univ_eq_sum_range (fun g =>
      if g < d n then
        ProbComp.eval (inversionExperiment (BitString.sampleList n) f
          (hashChainBranch f (d n) n g adversary)) true
      else
        ((BitString.uniformList n).bind fun x => PMF.pure (f [] == f x)) true)]
    calc ∑ g ∈ Finset.range (d n),
            ProbComp.eval (inversionExperiment (BitString.sampleList n) f
              (hashChainBranch f (d n) n g adversary)) true
        = ∑ g ∈ Finset.range (d n),
            (if g < d n then
              ProbComp.eval (inversionExperiment (BitString.sampleList n) f
                (hashChainBranch f (d n) n g adversary)) true
            else
              ((BitString.uniformList n).bind fun x => PMF.pure (f [] == f x)) true) :=
          Finset.sum_congr rfl fun g hg => by simp [Finset.mem_range.mp hg]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (lt_dyadicSize (d n)).le)
  calc ∑ g ∈ Finset.range (d n),
          ProbComp.eval (inversionExperiment (BitString.sampleList n) f
            (hashChainBranch f (d n) n g adversary)) true
      ≤ _ := hsub
    _ = (dyadicSize (d n) : ℝ≥0∞) * (((dyadicSize (d n) : ℝ≥0∞))⁻¹ * _) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (dyadicSize_pos _).ne')
          (ENNReal.natCast_ne_top _), one_mul]

/-- Concrete adaptive security bound for `hashChainAuthGame`: any `HashChainForger` wins at
security parameter `n` with probability at most `dyadicSize (d n)` times the inversion success of
`hashChainInverter f d adversary` against the `OneWayPermutation` `f`. -/
theorem succProbability_hashChainAuthGame_le {f : List Bool → List Bool} (hf : OneWayPermutation f)
    (d : ℕ → ℕ) (adversary : HashChainForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
      dyadicSize (d n) *
        Game.succProbability
          (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) := by
  by_cases hD : 0 < d n
  · have hgame : hashChainAuthGame f d adversary n =
        hashChainAuthGame f (fun _ => d n) adversary n := by
      simp only [hashChainAuthGame, hashChainOracle]
    let idx := fun q : Unit × List Bool => chainIdx (d n) (hashChainRequestStep q)
    have hstep1 : Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) =
        Experiment.succProbability (repeatedIterateExperiment idx (BitString.sampleList n) f 1
          (d n) (toRepeatedForger n adversary)) := by
      rw [hgame, Game.succProbability, eval_hashChainAuthGame_eq_repeated f hD adversary]
      exact succProbability_repeatedIterateUnrevealedExperiment_of_injective idx
        (BitString.sampleList n) hf.bijective.injective 1 hD (toRepeatedForger n adversary)
    have hstep2 := succProbability_repeatedIterateExperiment_le_sum idx (BitString.sampleList n)
      f 1 hD (toRepeatedForger n adversary)
    rw [one_mul] at hstep2
    have hterms : ∀ g ∈ Finset.range (d n),
        Experiment.succProbability
          (@inversionExperiment ProbComp _ (List Bool) (List Bool) instBEqOfDecidableEq
            (f^[g % d n] <$> BitString.sampleList n) f
            (slotInverter idx (BitString.sampleList n) f 1 (d n) g
              (toRepeatedForger n adversary))) =
        (ProbComp.eval (inversionExperiment (BitString.sampleList n) f
          (hashChainBranch f (d n) n g adversary)) true).toNNReal := by
      intro g hg
      have hg' : g < d n := Finset.mem_range.mp hg
      simp only [Nat.mod_eq_of_lt hg', Experiment.succProbability, Game.succProbability,
        inversionExperiment]
      refine congrArg (fun μ : PMF Bool => (μ true).toNNReal) ?_
      rw [ProbComp.eval_bind, ProbComp.eval_bind, eval_map_iterate_sampleList hf,
        BitString.eval_sampleList]
      refine PMF.bind_congr_on_support _ _ _ fun c _ => ?_
      rw [ProbComp.eval_bind, ProbComp.eval_bind,
        eval_slotInverter_eq_branch f hD hg' adversary (f c)]
      refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
      exact congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
    have hle := sum_range_branch_le_dyadic (f := f) d adversary n
    have hnn := ENNReal.toNNReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hle
    have htop : ∀ g ∈ Finset.range (d n),
        ProbComp.eval (inversionExperiment (BitString.sampleList n) f
          (hashChainBranch f (d n) n g adversary)) true ≠ ⊤ := fun _ _ => PMF.apply_ne_top _ _
    rw [ENNReal.toNNReal_sum htop, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] at hnn
    calc Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n))
        = _ := hstep1
      _ ≤ _ := hstep2
      _ = _ := Finset.sum_congr rfl hterms
      _ ≤ _ := hnn
  · have hdz : d n = 0 := Nat.eq_zero_of_not_pos hD
    have hzero : ProbComp.eval (hashChainAuthGame f d adversary n) = PMF.pure false := by
      simp only [hashChainAuthGame, hdz, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList]
      rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure false)]
      refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
      rw [← PMF.bind_const _ (PMF.pure false)]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨skip, tok⟩, log⟩ _ => ?_
      have hfail : (decide (0 < skip) && decide ((initState f seed 0).step + skip ≤
          (initState f seed 0).limit)) = false := by
        simp only [initState, Nat.zero_add, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp [verifySkip, ← Bool.and_assoc, hfail]
    simp [Game.succProbability, hzero]

/-- Asymptotic S/KEY hash-chain security: if `f` is a `OneWayPermutation` and `d` is a
polynomial-time chain depth schedule, every strict oracle-PPT forger wins `hashChainAuthGame` with
negligible probability. -/
theorem OneWayPermutation.hashChainAuth_secure {f : List Bool → List Bool}
    (hf : OneWayPermutation f) {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (adversary : HashChainForger) (hadversary : IsOraclePPT (encProd encUnary encBits) adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) := by
  have hneg := hf.oneWay.inversion_negligible _
    (isPPT_hashChainInverter hf.oneWay.polyTime hf.length_eq hd hadversary)
  have hpoly : PolynomiallyBounded (fun n => dyadicSize (d n)) :=
    (ComputableInPolyTime.unary_dyadicSize.comp hd).polynomiallyBounded
  exact negligible_of_le (hneg.polynomiallyBounded_mul hpoly)
    (succProbability_hashChainAuthGame_le hf d adversary)

/-! ### Fixed-state skip unforgeability (bridging `probComp_verifySkip_le_inversionExperiment`) -/

/-- Non-oracle S/KEY unforgeability experiment at a fixed intermediate step `s n < d n`:
given `⟨otp f seed (d n) (s n), s n, d n⟩`, the forger tries to output `(skip, tok)` passing
`verifySkip`. -/
noncomputable def hashChainStateGame (f : List Bool → List Bool) (d s : ℕ → ℕ)
    (adversary : HashChainStateForger) (n : ℕ) : ProbComp Bool := do
  if s n < d n then
    let seed ← BitString.sampleList n
    let st : VerifierState (List Bool) := ⟨otp f seed (d n) (s n), s n, d n⟩
    let p ← adversary n st
    return verifySkip f st p.1 p.2
  else
    return false

/-- Exact factor-`1` inverter reducing `hashChainStateGame` to inverting `f`: sets
`st := ⟨c, s n, d n⟩`, runs `adversary n st`, and returns `f^[skip - 1] tok`. -/
noncomputable def hashChainStateInverter (f : List Bool → List Bool) (d s : ℕ → ℕ)
    (adversary : HashChainStateForger) : Inverter := fun n c => do
  if s n < d n then
    let p ← adversary n ⟨c, s n, d n⟩
    return f^[p.1 - 1] p.2
  else
    return []

/-- `hashChainStateInverter` is uniform strict PPT whenever `f`, `d`, `s`, and `adversary` are. -/
theorem isPPT_hashChainStateInverter {f : List Bool → List Bool} {d s : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {adversary : HashChainStateForger}
    (hadversary : IsPPTOn encHashChainStateIn encHashChainOut (fun p => adversary p.1 p.2)) :
    IsPPT encBits (hashChainStateInverter f d s adversary) := by
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (s p.1 < d p.1))
      (encProd encUnary encBits) encBool := by
    have hs' : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1)
        (encProd encUnary encBits) encUnary := hs.comp (by polytime)
    have hd' : ComputableInPolyTime (fun p : ℕ × List Bool => d p.1)
        (encProd encUnary encBits) encUnary := hd.comp (by polytime)
    polytime
  have hst : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, (⟨p.2, s p.1, d p.1⟩ : VerifierState (List Bool))))
      (encProd encUnary encBits) encHashChainStateIn := by
    have hcur : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        (encProd encUnary encBits) encBits := by polytime
    have hs' : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1)
        (encProd encUnary encBits) encUnary := hs.comp (by polytime)
    have hd' : ComputableInPolyTime (fun p : ℕ × List Bool => d p.1)
        (encProd encUnary encBits) encUnary := hd.comp (by polytime)
    exact (ComputableInPolyTime.fst encUnary encBits).prod
      (encVerifierState_mk_polyTime hcur hs' hd')
  have hiter : ComputableInPolyTime (fun q : ℕ × List Bool => f^[q.1 - 1] q.2)
      encHashChainOut encBits :=
    ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) (by polytime) (by polytime) hf
      (fun _ => by simp [encBits, hlen])
  have hthen : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => do
        let q ← adversary p.1 ⟨p.2, s p.1, d p.1⟩
        return f^[q.1 - 1] q.2) := by
    simpa only [bind_pure_comp] using
      (hadversary.preprocess hst).map_with (hiter.comp (ComputableInPolyTime.snd _ _))
  exact (IsPPTOn.ite hcond hthen (ComputableInPolyTime.const []).isPPTOn).isPPT

/-- Exact factor-`1` concrete bound connecting `hashChainStateGame` to `inversionGame` via
`Protocols.HashChainAuth.probComp_verifySkip_le_inversionExperiment`. -/
theorem succProbability_hashChainStateGame_le {f : List Bool → List Bool}
    (hf : OneWayPermutation f) (d s : ℕ → ℕ) (adversary : HashChainStateForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (inversionGame f (hashChainStateInverter f d s adversary) n)) := by
  by_cases hs : s n < d n
  · have hprot := Protocols.HashChainAuth.probComp_verifySkip_le_inversionExperiment
      (BitString.sampleList n) f hs (fun st => adversary n st)
    have hle : ProbComp.eval (hashChainStateGame f d s adversary n) true ≤
        ProbComp.eval (inversionGame f (hashChainStateInverter f d s adversary) n) true := by
      calc ProbComp.eval (hashChainStateGame f d s adversary n) true
          = ProbComp.eval (do
              let seed ← BitString.sampleList n
              let p ← adversary n ⟨otp f seed (d n) (s n), s n, d n⟩
              return verifySkip f ⟨otp f seed (d n) (s n), s n, d n⟩ p.1 p.2) true := by
            simp [hashChainStateGame, hs]
        _ ≤ ProbComp.eval (@inversionExperiment ProbComp _ (List Bool) (List Bool) List.instBEq
              (f^[d n - s n - 1] <$> BitString.sampleList n) f
              fun c => do
                let p ← adversary n ⟨c, s n, d n⟩
                return f^[p.1 - 1] p.2) true := by
            convert hprot
        _ = ProbComp.eval (inversionGame f (hashChainStateInverter f d s adversary) n) true := by
            simp only [inversionGame, inversionExperiment, hashChainStateInverter, hs, ite_true]
            rw [ProbComp.eval_bind, ProbComp.eval_bind, eval_map_iterate_sampleList hf,
              BitString.eval_sampleList]
    exact Game.succProbability_mono hle
  · simp [hashChainStateGame, hs, Game.succProbability]

/-- Fixed-state S/KEY `verifySkip` verification is asymptotically unforgeable under any
`OneWayPermutation`. -/
theorem OneWayPermutation.hashChainState_secure {f : List Bool → List Bool}
    (hf : OneWayPermutation f) {d s : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (adversary : HashChainStateForger)
    (hadversary : IsPPTOn encHashChainStateIn encHashChainOut (fun p => adversary p.1 p.2)) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) :=
  negligible_of_le (hf.oneWay.inversion_negligible _
    (isPPT_hashChainStateInverter hf.oneWay.polyTime hf.length_eq hd hs hadversary))
    (succProbability_hashChainStateGame_le hf d s adversary)

end Cslib.Crypto
