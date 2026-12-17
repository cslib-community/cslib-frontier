/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# One-More Gap Tweaked-Inversion Diffie–Hellman (`OneMoreGapTDH`)

This module formalizes the interactive word-level One-More Gap Tweaked-Inversion Diffie–Hellman
(`OneMoreGapTDH`) oracle game and its algebraic, self-reduction, query-conservation, and
single-challenge Gap-Inversion-DH reduction properties over a `DecodablePrimeOrderGroupFamily`,
matching the oracle and encoding conventions of
`CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/Assumption.lean`.

## Game specification

Given a group-parameter generator `gen : ℕ → PMF F.Desc`, `oneMoreGapTDHGame F gen adv κ` samples
`d ← gen κ` and a uniform secret key `sk ← ZMod (F.order d)`, exposes the public key
`pk = F.encode d (sk • F.generator d)` inside `Input F.toPrimeOrderGroupFamily`, and grants `adv`
adaptive access to three word-level oracle channels (`OneMoreGapTDHOp`):

1. `challenge`: samples a fresh uniform unit `u ← (ZMod (F.order d))ˣ`, appends
   `h_i := u • F.generator d` to the chronological challenge list `st.challenges`, and returns
   `F.encode d h_i`.
2. `tweakEval`: decodes a tweak `t : ZMod (F.order d)` and candidate word `w : List Bool`; when
   `sk + t ≠ 0` and `F.isElem (d, w) = true`, returns
   `encSilentOption encBits (some (F.encode d ((sk + t)⁻¹ • x)))` (where `F.decode d w = some x`)
   and increments `st.evalCount t` by `1`; otherwise aborts with `encSilentOption encBits none`
   without incrementing `st.evalCount`.
3. `tweakDDH`: decodes `(t, a, b)` and returns `encBool true` iff `sk + t ≠ 0`,
   `F.isElem (d, a) = true`, `F.isElem (d, b) = true`, and `(sk + t) • F.decode d b = F.decode d a`
   (equivalently `b = (sk + t)⁻¹ • a`), without modifying `st`.

The adversary outputs `out : Output` consisting of a target tweak `t* = (out.targetTweak : ZMod
(F.order d))` and a list of candidate `(challengeIndex, solutionWord)` pairs (`Solution`), winning
(`oneMoreGapTDHAccept`) iff:

* `sk + t* ≠ 0`,
* every `(i, z) ∈ out.solutions` satisfies `i < st.challenges.length`, `F.decode d z = some Z`,
  and `(sk + t*) • Z = st.challenges[i]`, and
* `(distinctValidIndices F d sk t* st.challenges out.solutions).card > st.evalCount t*`.

This module defines the interactive game and concrete advantage `oneMoreGapTDHAdvantage` without
declaring a registered asymptotic `Prop` hardness assumption.

## Main definitions

* `Cslib.Crypto.OneMoreGapTDH.OneMoreGapTDHOp`: three-channel oracle operation type
  (`.challenge`, `.tweakEval`, `.tweakDDH`).
* `Cslib.Crypto.OneMoreGapTDH.Input`, `Cslib.Crypto.OneMoreGapTDH.encInput`,
  `Cslib.Crypto.OneMoreGapTDH.TweakEvalQuery`, `Cslib.Crypto.OneMoreGapTDH.encTweakEvalQuery`,
  `Cslib.Crypto.OneMoreGapTDH.tweakEvalQueryDecoder`,
  `Cslib.Crypto.OneMoreGapTDH.TweakDDHQuery`, `Cslib.Crypto.OneMoreGapTDH.encTweakDDHQuery`,
  `Cslib.Crypto.OneMoreGapTDH.tweakDDHQueryDecoder`,
  `Cslib.Crypto.OneMoreGapTDH.Solution`, `Cslib.Crypto.OneMoreGapTDH.encSolution`,
  `Cslib.Crypto.OneMoreGapTDH.Output`, `Cslib.Crypto.OneMoreGapTDH.encOutput`:
  structured game inputs, oracle payloads, and outputs with canonical encodings and decoders.
* `Cslib.Crypto.OneMoreGapTDH.queryChallenge`, `Cslib.Crypto.OneMoreGapTDH.queryTweakEval`,
  `Cslib.Crypto.OneMoreGapTDH.queryTweakDDH`: oracle-call helpers with strict oracle-PPT
  certificates.
* `Cslib.Crypto.OneMoreGapTDH.challengeCost`, `Cslib.Crypto.OneMoreGapTDH.tweakEvalCost`,
  `Cslib.Crypto.OneMoreGapTDH.tweakDDHCost`: per-channel query cost functions.
* `Cslib.Crypto.OneMoreGapTDH.tweakEvalReply`, `Cslib.Crypto.OneMoreGapTDH.tweakDDHPred`:
  word-level tweaked-inversion reply and tweaked-DDH decision predicate.
* `Cslib.Crypto.OneMoreGapTDH.State`, `Cslib.Crypto.OneMoreGapTDH.Adversary`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHOracle`,
  `Cslib.Crypto.OneMoreGapTDH.isValidSolution`, `Cslib.Crypto.OneMoreGapTDH.distinctValidIndices`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHAccept`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHExperiment`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHGame`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHAdvantage`,
  `Cslib.Crypto.OneMoreGapTDH.trivAdversary`:
  challenger state, stateful oracle, acceptance predicate, interactive game, concrete advantage,
  and trivial empty-output adversary.
* `Cslib.Crypto.OneMoreGapTDH.shiftAdversary`: black-box tweak-shift self-reduction shifting
  `sk ↦ sk + t₀` and `t ↦ t - t₀`.
* `Cslib.Crypto.OneMoreGapTDH.gapInvDHExperiment`, `Cslib.Crypto.OneMoreGapTDH.gapInvDHGame`,
  `Cslib.Crypto.OneMoreGapTDH.gapInvDHAdvantage`,
  `Cslib.Crypto.OneMoreGapTDH.zeroQueryTDHToGapInvDH`,
  `Cslib.Crypto.OneMoreGapTDH.gapInvDHToOneMoreGapTDH`:
  single-challenge Gap-Inversion-DH experiment and certified bidirectional reductions with the
  single-challenge, zero-`tweakEval`, `t* = 0` specialization of `OneMoreGapTDH`.

## Main results

* `Cslib.Crypto.OneMoreGapTDH.tweakDDH_iff_inv_smul`: algebraic equivalence
  `(sk + t) • b = a ↔ b = (sk + t)⁻¹ • a` whenever `sk + t ≠ 0`.
* `Cslib.Crypto.OneMoreGapTDH.tweakEvalReply_eq_some_iff_tweakDDHPred`: exact word-level
  agreement between `tweakEvalReply` and `tweakDDHPred`.
* `Cslib.Crypto.OneMoreGapTDH.evalCount_le_totalQueries`,
  `Cslib.Crypto.OneMoreGapTDH.challenges_length_le_totalQueries`,
  `Cslib.Crypto.OneMoreGapTDH.distinctValidIndices_card_le_challenges_length`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHAccept_implies_evalCount_lt_challenges_length`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDH_win_le_one`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDH_eq_zero_of_no_challenges`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDH_trivAdversary_eq_zero`:
  concrete query-budget and conservation invariants.
* `Cslib.Crypto.OneMoreGapTDH.isOraclePPTOn_shiftAdversary`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDH_tweak_shift_equiv`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHGame_shiftAdversary`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDHAdvantage_shiftAdversary`:
  exact measure-preserving bijection of the game law under `sk ↦ sk + t₀`, `t ↦ t - t₀`.
* `Cslib.Crypto.OneMoreGapTDH.isOraclePPTOn_zeroQueryTDHToGapInvDH`,
  `Cslib.Crypto.OneMoreGapTDH.oneMoreGapTDH_zeroQuery_reduces_to_gapInvDH`,
  `Cslib.Crypto.OneMoreGapTDH.isOraclePPTOn_gapInvDHToOneMoreGapTDH`,
  `Cslib.Crypto.OneMoreGapTDH.gapInvDH_reduces_to_oneMoreGapTDH`,
  `Cslib.Crypto.OneMoreGapTDH.invDH_eq_cdh_rebased`:
  exact zero-loss equivalence between single-challenge `evalCount = 0`, `t* = 0` `OneMoreGapTDH`
  and `gapInvDHGame` (with generator-rebasing algebraic equivalence to `GapCDH`).

## References

* N. Tyagi, S. Celi, T. Ristenpart, N. Sullivan, S. Tessaro, and C. A. Wood, *A Fast and Simple
  Partially Oblivious PRF, with Applications*, EUROCRYPT 2022 / ePrint 2021/864 (locator not
  verified): background for `3HashTDH` POPRF and tweaked-inversion one-more gap Diffie–Hellman.
* A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023 (locator not verified):
  background for POPRF mode `0x02` tweaked-key inversion `(sk + t)⁻¹`.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  §12.4.4, p. 434 (`GapCDH` and fixed-base DDH oracle `ddhFunctionOracle`).
-/

public section

namespace Cslib.Crypto.OneMoreGapTDH

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Oracle channels, structured payloads, and query helpers -/

/-- Oracle operations of the interactive word-level One-More Gap Tweaked-Inversion Diffie–Hellman
(`OneMoreGapTDH`) game. -/
inductive OneMoreGapTDHOp where
  /-- Sample a fresh uniform nonzero challenge element `h_i ← (ZMod q)ˣ • g`. -/
  | challenge
  /-- Evaluate `(sk + t)⁻¹ • w` on a tweak `t` and valid group word `w`, incrementing
  `evalCount t` on success and returning `none` when `sk + t = 0` or `w` is invalid. -/
  | tweakEval
  /-- Decide whether `sk + t ≠ 0`, `a` and `b` are valid group words, and `(sk + t) • b = a`
  (without modifying challenger state). -/
  | tweakDDH
  deriving DecidableEq, Repr

instance : Finite OneMoreGapTDHOp :=
  Finite.of_injective
    (fun
      | .challenge => (0 : Fin 3)
      | .tweakEval => 1
      | .tweakDDH => 2)
    (by rintro (_ | _ | _) (_ | _ | _) h <;> first | rfl | exact absurd h (by decide))

/-- Input `(1^κ, d, pk)` of a word-level `OneMoreGapTDH` adversary over `F`: unary security
parameter `κ`, group description `d`, and encoded public key `F.encode d (sk • g)`. -/
structure Input (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the group, its prime order, and its generator. -/
  groupParameters : F.Desc
  /-- Encoded public key `F.encode d (sk • F.generator d)`. -/
  publicKey : List Bool

/-- Encoding of `Input F`: unary `secParam`, `groupParameters` under `F.encDesc`, and `publicKey`
under `encBits`, framed as a nested pair. -/
enc_structure encInput (F : PrimeOrderGroupFamily) : Input F where
  secParam : encUnary, groupParameters : F.encDesc, publicKey : encBits

/-- Wire payload `(tweak, word)` for a `OneMoreGapTDHOp.tweakEval` query, where `tweak : ℕ` is
interpreted modulo `F.order d`. -/
structure TweakEvalQuery where
  /-- Natural-number representative of the tweak `t : ZMod (F.order d)`. -/
  tweak : ℕ
  /-- Candidate encoded group element word `w`. -/
  word : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `TweakEvalQuery`: binary `tweak` framed before
`word`. -/
dec_structure encTweakEvalQuery tweakEvalQueryDecoder : TweakEvalQuery where
  tweak : Decoder.nat, word : Decoder.bits

/-- Wire payload `(tweak, elemWord, invWord)` for a `OneMoreGapTDHOp.tweakDDH` query, asking
whether `sk + t ≠ 0`, both words are valid group encodings, and `(sk + t) • invWord = elemWord`. -/
structure TweakDDHQuery where
  /-- Natural-number representative of the tweak `t : ZMod (F.order d)`. -/
  tweak : ℕ
  /-- Candidate encoded group element `a` (the target of `(sk + t) • b = a`). -/
  elemWord : List Bool
  /-- Candidate encoded tweaked inversion `b` (purporting to equal `(sk + t)⁻¹ • a`). -/
  invWord : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `TweakDDHQuery`: binary `tweak` and `elemWord`
framed before `invWord`. -/
dec_structure encTweakDDHQuery tweakDDHQueryDecoder : TweakDDHQuery where
  tweak : Decoder.nat, elemWord : Decoder.bits, invWord : Decoder.bits

/-- A candidate solution `(challengeIndex, solutionWord)` pairing a `0`-based index into the
chronological challenge list with a candidate tweaked-inversion word. -/
structure Solution where
  /-- Chronological `0`-based index into the issued challenge list. -/
  challengeIndex : ℕ
  /-- Candidate encoded group element `z` purporting to satisfy `(sk + t*) • z = h_i`. -/
  solutionWord : List Bool
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `Solution`: binary `challengeIndex` framed before
`solutionWord`. -/
enc_structure encSolution : Solution where
  challengeIndex : encNat, solutionWord : encBits

/-- Adversary output `(targetTweak, solutions)` in the `OneMoreGapTDH` game: a natural-number
representative of the target tweak `t* : ZMod (F.order d)` and a list of candidate solutions. -/
structure Output where
  /-- Natural-number representative of the target tweak `t* : ZMod (F.order d)`. -/
  targetTweak : ℕ
  /-- Candidate `(challengeIndex, solutionWord)` pairs. -/
  solutions : List Solution
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `Output`: binary `targetTweak` framed before `solutions`. -/
enc_structure encOutput : Output where
  targetTweak : encNat, solutions : (encList encSolution)

/-- Request a fresh challenge word from `OneMoreGapTDHOp.challenge`, reading up to `lenBound`
reply bits. -/
@[expose] def queryChallenge (lenBound : ℕ) :
    FunctionOracleComp OneMoreGapTDHOp (List Bool) :=
  List.take lenBound <$>
    ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
      (.challenge, [])

/-- Request a tweaked inversion from `OneMoreGapTDHOp.tweakEval` on tweak representative `t` and
word `w`, reading up to `lenBound + 1` reply bits and decoding via `Decoder.option Decoder.bits`. -/
@[expose] def queryTweakEval (lenBound : ℕ) (t : ℕ) (w : List Bool) :
    FunctionOracleComp OneMoreGapTDHOp (Option (List Bool)) :=
  (Decoder.option Decoder.bits).decode <$>
    (List.take (lenBound + 1) <$>
      ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
        (.tweakEval, encTweakEvalQuery ⟨t, w⟩))

/-- Query the tweaked DDH oracle `OneMoreGapTDHOp.tweakDDH` on `(t, a, b)` and decode its 1-bit
Boolean reply via `Decoder.bool`. -/
@[expose] def queryTweakDDH (t : ℕ) (a b : List Bool) :
    FunctionOracleComp OneMoreGapTDHOp Bool :=
  Decoder.bool.decode <$>
    ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
      (.tweakDDH, encTweakDDHQuery ⟨t, a, b⟩)

/-- `queryChallenge` is uniform strict oracle-PPT whenever `lenBound` is computable in unary
polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryChallenge {α : Type} {input : α ↪ List Bool} {lenBound : α → ℕ}
    (hlen : ComputableInPolyTime lenBound input encUnary) :
    IsOraclePPTOn input encBits (fun a => queryChallenge (lenBound a)) :=
  IsOraclePPTOn.query_take OneMoreGapTDHOp.challenge (ComputableInPolyTime.const []) hlen

/-- `queryTweakEval` is uniform strict oracle-PPT whenever `lenBound` (unary), `t` (binary), and
`w` are computable in polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryTweakEval {α : Type} {input : α ↪ List Bool} {lenBound t : α → ℕ}
    {w : α → List Bool} (hlen : ComputableInPolyTime lenBound input encUnary)
    (ht : ComputableInPolyTime t input encNat) (hw : ComputableInPolyTime w input encBits) :
    IsOraclePPTOn input (encSilentOption encBits)
      (fun a => queryTweakEval (lenBound a) (t a) (w a)) := by
  have hreq := (encTweakEvalQuery_mk_polyTime ht hw).encoding_comp
  have hbound : ComputableInPolyTime (fun a => lenBound a + 1) input encUnary :=
    hlen.unary_add' (ComputableInPolyTime.const 1)
  exact (IsOraclePPTOn.query_take OneMoreGapTDHOp.tweakEval hreq hbound).map
    (Decoder.option Decoder.bits).computableInPolyTime

/-- `queryTweakDDH` is uniform strict oracle-PPT whenever `t` (binary) and `a`, `b` are
computable in polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryTweakDDH {α : Type} {input : α ↪ List Bool} {t : α → ℕ}
    {a b : α → List Bool} (ht : ComputableInPolyTime t input encNat)
    (ha : ComputableInPolyTime a input encBits) (hb : ComputableInPolyTime b input encBits) :
    IsOraclePPTOn input encBool (fun x => queryTweakDDH (t x) (a x) (b x)) := by
  have hreq := (encTweakDDHQuery_mk_polyTime ht ha hb).encoding_comp
  have htake : IsOraclePPTOn input encBits (fun x =>
      List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
          (.tweakDDH, encTweakDDHQuery ⟨t x, a x, b x⟩)) :=
    IsOraclePPTOn.query_take OneMoreGapTDHOp.tweakDDH hreq (ComputableInPolyTime.const 1)
  refine (htake.map Decoder.bool.computableInPolyTime).congr fun x State oracle s => ?_
  have hhead : ∀ w : List Bool, Decoder.bool.decode (List.take 1 w) = Decoder.bool.decode w := by
    intro w; cases w <;> rfl
  simp only [queryTweakDDH, Functor.map_map, hhead]

/-! ### Per-channel query cost functions -/

/-- Query cost counting `1` per `.challenge` query and `0` on other channels. -/
@[expose] def challengeCost : OneMoreGapTDHOp × List Bool → ℕ
  | (.challenge, _) => 1
  | _ => 0

/-- Query cost counting `1` per `.tweakEval` query and `0` on other channels. -/
@[expose] def tweakEvalCost : OneMoreGapTDHOp × List Bool → ℕ
  | (.tweakEval, _) => 1
  | _ => 0

/-- Query cost counting `1` per `.tweakDDH` query and `0` on other channels. -/
@[expose] def tweakDDHCost : OneMoreGapTDHOp × List Bool → ℕ
  | (.tweakDDH, _) => 1
  | _ => 0

/-! ### Tweaked-inversion algebra and word-level predicates -/

/-- **Algebraic tweaked-inversion equivalence:** whenever `sk + t ≠ 0` in the prime field
`ZMod (F.order d)`, `(sk + t) • b = a` holds in `F.Carrier d` if and only if
`b = (sk + t)⁻¹ • a`. -/
theorem tweakDDH_iff_inv_smul {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {sk t : ZMod (F.order d)} (h : sk + t ≠ 0) (a b : F.Carrier d) :
    (sk + t) • b = a ↔ b = (sk + t)⁻¹ • a := by
  constructor
  · intro hab
    calc b = (1 : ZMod (F.order d)) • b := (one_smul _ _).symm
      _ = ((sk + t)⁻¹ * (sk + t)) • b := by rw [inv_mul_cancel₀ h]
      _ = (sk + t)⁻¹ • ((sk + t) • b) := mul_smul _ _ _
      _ = (sk + t)⁻¹ • a := by rw [hab]
  · intro hba
    calc (sk + t) • b = (sk + t) • ((sk + t)⁻¹ • a) := by rw [hba]
      _ = ((sk + t) * (sk + t)⁻¹) • a := (mul_smul _ _ _).symm
      _ = (1 : ZMod (F.order d)) • a := by rw [mul_inv_cancel₀ h]
      _ = a := one_smul _ _

/-- Word-level tweaked-inversion reply: returns `some (F.encode d ((sk + t)⁻¹ • x))` when
`sk + t ≠ 0` and `F.decode d w = some x` (equivalently `F.isElem (d, w) = true`), and aborts
with `none` when `sk + t = 0` or `w` is not a canonical group element word. -/
@[expose] def tweakEvalReply (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (w : List Bool) : Option (List Bool) :=
  if sk + t ≠ 0 then
    (F.decode d w).map fun x => F.encode d ((sk + t)⁻¹ • x)
  else
    none

/-- Word-level tweaked DDH predicate: `true` iff `sk + t ≠ 0`, both `a` and `b` are valid group
element words, and `(sk + t) • decode b = decode a` (equivalently `decode b = (sk + t)⁻¹ •
decode a`). Reuses `DecodablePrimeOrderGroupFamily.ddhOraclePred` with swapped element order. -/
@[expose] def tweakDDHPred (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (a b : List Bool) : Bool :=
  decide (sk + t ≠ 0) && F.ddhOraclePred d (sk + t) b a

/-- On a canonical group encoding `F.encode d x`, `tweakEvalReply` returns
`some (F.encode d ((sk + t)⁻¹ • x))` when `sk + t ≠ 0` and `none` otherwise. -/
@[simp] theorem tweakEvalReply_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (x : F.Carrier d) :
    tweakEvalReply F d sk t (F.encode d x) =
      if sk + t ≠ 0 then some (F.encode d ((sk + t)⁻¹ • x)) else none := by
  simp only [tweakEvalReply, F.decode_encode, Option.map_some]

/-- `tweakEvalReply` aborts with `none` whenever `sk + t = 0`. -/
theorem tweakEvalReply_of_add_eq_zero {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {sk t : ZMod (F.order d)} (h : sk + t = 0) (w : List Bool) :
    tweakEvalReply F d sk t w = none := by
  simp [tweakEvalReply, h]

/-- `tweakEvalReply` aborts with `none` whenever `w` is not a valid group element encoding. -/
theorem tweakEvalReply_of_isElem_false {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    (sk t : ZMod (F.order d)) {w : List Bool} (hw : F.isElem (d, w) = false) :
    tweakEvalReply F d sk t w = none := by
  have hdec : F.decode d w = none :=
    (F.decode_eq_none_iff).mpr ((F.isElem_eq_false_iff d w).mp hw)
  simp [tweakEvalReply, hdec]

/-- On canonical group encodings `F.encode d a` and `F.encode d b`, `tweakDDHPred` decides
`sk + t ≠ 0 ∧ (sk + t) • b = a`. -/
@[simp] theorem tweakDDHPred_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (a b : F.Carrier d) :
    tweakDDHPred F d sk t (F.encode d a) (F.encode d b) =
      decide (sk + t ≠ 0 ∧ (sk + t) • b = a) := by
  rw [Bool.eq_iff_iff]
  simp only [tweakDDHPred, F.ddhOraclePred_encode, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right fun _ => eq_comm

/-- `tweakDDHPred` returns `false` whenever `sk + t = 0`. -/
theorem tweakDDHPred_of_add_eq_zero {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {sk t : ZMod (F.order d)} (h : sk + t = 0) (a b : List Bool) :
    tweakDDHPred F d sk t a b = false := by
  simp [tweakDDHPred, h]

/-- Characterization of `tweakDDHPred F d sk t a b = true` in terms of `F.encode d`. -/
theorem tweakDDHPred_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (a b : List Bool) :
    tweakDDHPred F d sk t a b = true ↔
      sk + t ≠ 0 ∧ ∃ A B : F.Carrier d,
        a = F.encode d A ∧ b = F.encode d B ∧ (sk + t) • B = A := by
  simp only [tweakDDHPred, Bool.and_eq_true, decide_eq_true_eq, F.ddhOraclePred_eq_true_iff]
  constructor
  · rintro ⟨hne, B, rfl, rfl⟩
    exact ⟨hne, (sk + t) • B, B, rfl, rfl, rfl⟩
  · rintro ⟨hne, A, B, rfl, rfl, rfl⟩
    exact ⟨hne, B, rfl, rfl⟩

/-- **Exact agreement between `tweakEvalReply` and `tweakDDHPred`:** `tweakEvalReply` returns
`some b` on `(t, a)` if and only if `tweakDDHPred` accepts `(t, a, b)`. -/
theorem tweakEvalReply_eq_some_iff_tweakDDHPred (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (a b : List Bool) :
    tweakEvalReply F d sk t a = some b ↔ tweakDDHPred F d sk t a b = true := by
  rw [tweakDDHPred_eq_true_iff]
  by_cases hne : sk + t ≠ 0
  · simp only [tweakEvalReply, hne, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    cases hdec : F.decode d a with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
      rintro A _ rfl _ _
      have hsome := F.decode_encode d A
      rw [hdec] at hsome
      cases hsome
    | some A =>
      have ha : a = F.encode d A := F.encode_eq_of_decode_eq_some hdec
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro hb
        refine ⟨A, (sk + t)⁻¹ • A, ha, hb.symm, (tweakDDH_iff_inv_smul hne A _).mpr rfl⟩
      · rintro ⟨A', B, ha', rfl, hmul⟩
        have hA : A' = A := F.encode_injective d (ha'.symm.trans ha)
        subst hA
        exact congrArg (F.encode d) ((tweakDDH_iff_inv_smul hne A' B).mp hmul).symm
  · simp [tweakEvalReply, hne]

/-! ### Challenger state, stateful oracle, acceptance predicate, and game -/

/-- Stateful challenger state for `oneMoreGapTDHOracle`: chronological list of issued nonzero
challenge group elements and per-tweak count of answered `tweakEval` queries. -/
structure State (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Chronological list of issued nonzero challenge group elements `h_0, h_1, …`. -/
  challenges : List (F.Carrier d) := []
  /-- Number of successful `tweakEval` queries answered for each tweak `t : ZMod (F.order d)`. -/
  evalCount : ZMod (F.order d) → ℕ := fun _ => 0

/-- A word-level `OneMoreGapTDH` adversary over `F` maps `Input F.toPrimeOrderGroupFamily` to
`Output` using private coins and adaptive access to `OneMoreGapTDHOp`. -/
abbrev Adversary (F : DecodablePrimeOrderGroupFamily) : Type :=
  Input F.toPrimeOrderGroupFamily → FunctionOracleComp OneMoreGapTDHOp Output

/-- Stateful PMF oracle for `oneMoreGapTDHExperiment`:
* `.challenge`: samples uniform `u : (ZMod (F.order d))ˣ`, appends `u • F.generator d` to
  `st.challenges`, and returns `F.encode d (u • F.generator d)`.
* `.tweakEval`: decodes canonical `(t, w)` and evaluates `tweakEvalReply F d sk t w`; on `some z`,
  returns `encSilentOption encBits (some z)` and increments `st.evalCount t`; on `none` or
  malformed wire payload, returns `encSilentOption encBits none` without modifying `st`.
* `.tweakDDH`: decodes canonical `(t, a, b)` and returns `encBool (tweakDDHPred F d sk t a b)`
  without modifying `st`. -/
@[expose] noncomputable def oneMoreGapTDHOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) :
    OneMoreGapTDHOp × List Bool → StateT (State F d) PMF (List Bool)
  | (.challenge, _), st =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u =>
        (F.encode d (u • F.generator d),
          { st with challenges := st.challenges ++ [u • F.generator d] })
  | (.tweakEval, w), st =>
      let q := tweakEvalQueryDecoder.decode w
      if encTweakEvalQuery q == w then
        let t : ZMod (F.order d) := (q.tweak : ZMod (F.order d))
        match tweakEvalReply F d sk t q.word with
        | some z =>
            PMF.pure (encSilentOption encBits (some z),
              { st with evalCount := Function.update st.evalCount t (st.evalCount t + 1) })
        | none =>
            PMF.pure (encSilentOption encBits none, st)
      else
        PMF.pure (encSilentOption encBits none, st)
  | (.tweakDDH, w), st =>
      let q := tweakDDHQueryDecoder.decode w
      let t : ZMod (F.order d) := (q.tweak : ZMod (F.order d))
      PMF.pure
        (encBool (encTweakDDHQuery q == w && tweakDDHPred F d sk t q.elemWord q.invWord), st)

/-- Executing `queryChallenge lenBound` against `oneMoreGapTDHOracle` when
`F.elemLenBound d ≤ lenBound` draws a uniform nonzero challenge and appends it to `challenges`. -/
theorem runWith_queryChallenge (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) {lenBound : ℕ} (hlen : F.elemLenBound d ≤ lenBound) (st : State F d) :
    ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) (queryChallenge lenBound) st =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u =>
        (F.encode d (u • F.generator d),
          { st with challenges := st.challenges ++ [u • F.generator d] }) := by
  simp only [queryChallenge, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oneMoreGapTDHOracle, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
  congr 1
  funext u
  rw [List.take_of_length_le ((F.length_encode_le_elemLenBound d _).trans hlen)]

/-- Executing `queryTweakEval lenBound t w` against `oneMoreGapTDHOracle` when
`F.elemLenBound d ≤ lenBound` returns `tweakEvalReply F d sk t w` and increments `st.evalCount t`
exactly when the reply is `some _`. -/
theorem runWith_queryTweakEval (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) {lenBound : ℕ} (hlen : F.elemLenBound d ≤ lenBound)
    (t : ℕ) (w : List Bool) (st : State F d) :
    ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) (queryTweakEval lenBound t w) st =
      match tweakEvalReply F d sk (t : ZMod (F.order d)) w with
      | some z =>
          PMF.pure (some z,
            { st with
                evalCount := Function.update st.evalCount (t : ZMod (F.order d))
                  (st.evalCount (t : ZMod (F.order d)) + 1) })
      | none => PMF.pure (none, st) := by
  simp only [queryTweakEval, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oneMoreGapTDHOracle, tweakEvalQueryDecoder.decode_enc, beq_self_eq_true, ↓reduceIte]
  cases hrep : tweakEvalReply F d sk (t : ZMod (F.order d)) w with
  | none =>
    simp [PMF.pure_map, encSilentOption, Decoder.option]
  | some z =>
    have hzlen : z.length ≤ F.elemLenBound d := by
      have hddh := (tweakEvalReply_eq_some_iff_tweakDDHPred F d sk _ w z).mp hrep
      obtain ⟨_, _, B, _, rfl, _⟩ := (tweakDDHPred_eq_true_iff F d sk _ w z).mp hddh
      exact F.length_encode_le_elemLenBound d B
    have htake : List.take (lenBound + 1) (encSilentOption encBits (some z)) =
        encSilentOption encBits (some z) := by
      apply List.take_of_length_le
      simp only [encSilentOption_some, encBits_apply, List.length_cons]
      omega
    simp only [PMF.pure_map, Prod.map, id_eq, htake, (Decoder.option Decoder.bits).decode_enc]

/-- Executing `queryTweakDDH t a b` against `oneMoreGapTDHOracle` decides `tweakDDHPred` without
modifying `st`. -/
@[simp] theorem runWith_queryTweakDDH (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) (t : ℕ) (a b : List Bool) (st : State F d) :
    ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) (queryTweakDDH t a b) st =
      PMF.pure (tweakDDHPred F d sk (t : ZMod (F.order d)) a b, st) := by
  simp only [queryTweakDDH, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    oneMoreGapTDHOracle, tweakDDHQueryDecoder.decode_enc, beq_self_eq_true, Bool.true_and,
    PMF.pure_map, Prod.map, id_eq, Decoder.bool.decode_enc]

/-- Whether a single candidate solution `(i, z)` is valid for secret key `sk`, tweak `t`, and
issued challenge list `challenges`: `i < challenges.length`, `F.decode d z = some Z`, and
`(sk + t) • Z = challenges[i]`. -/
@[expose] def isValidSolution (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (challenges : List (F.Carrier d)) (sol : Solution) : Bool :=
  match challenges[sol.challengeIndex]?, F.decode d sol.solutionWord with
  | some h, some z => decide ((sk + t) • z = h)
  | _, _ => false

/-- Characterization of `isValidSolution = true`. -/
theorem isValidSolution_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (challenges : List (F.Carrier d)) (sol : Solution) :
    isValidSolution F d sk t challenges sol = true ↔
      ∃ h : F.Carrier d, challenges[sol.challengeIndex]? = some h ∧
        ∃ z : F.Carrier d, F.decode d sol.solutionWord = some z ∧ (sk + t) • z = h := by
  unfold isValidSolution
  cases hget : challenges[sol.challengeIndex]? with
  | none => simp
  | some h =>
    cases hdec : F.decode d sol.solutionWord with
    | none => simp
    | some z =>
      exact ⟨fun hm => ⟨h, rfl, z, rfl, of_decide_eq_true hm⟩,
        fun ⟨_, hh, _, hz, hm⟩ => decide_eq_true (Option.some.inj hh ▸ Option.some.inj hz ▸ hm)⟩

/-- Finset of distinct challenge indices occurring in valid solutions of `solutions` for secret key
`sk`, tweak `t`, and issued challenge list `challenges`. -/
@[expose] def distinctValidIndices (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (challenges : List (F.Carrier d))
    (solutions : List Solution) : Finset ℕ :=
  ((solutions.filter (isValidSolution F d sk t challenges)).map Solution.challengeIndex).toFinset

/-- Acceptance predicate for the `OneMoreGapTDH` game: `sk + t* ≠ 0`, every submitted solution is
valid for `t* = (out.targetTweak : ZMod (F.order d))`, and the number of distinct valid challenge
indices strictly exceeds `st.evalCount t*`. -/
@[expose] def oneMoreGapTDHAccept (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) (st : State F d) (out : Output) : Bool :=
  let tStar : ZMod (F.order d) := (out.targetTweak : ZMod (F.order d))
  decide (sk + tStar ≠ 0) &&
    out.solutions.all (isValidSolution F d sk tStar st.challenges) &&
    decide (st.evalCount tStar <
      (distinctValidIndices F d sk tStar st.challenges out.solutions).card)

/-- Characterization of `oneMoreGapTDHAccept = true`. -/
theorem oneMoreGapTDHAccept_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) (st : State F d) (out : Output) :
    oneMoreGapTDHAccept F d sk st out = true ↔
      let tStar : ZMod (F.order d) := (out.targetTweak : ZMod (F.order d))
      sk + tStar ≠ 0 ∧
        (∀ sol ∈ out.solutions, isValidSolution F d sk tStar st.challenges sol = true) ∧
        st.evalCount tStar <
          (distinctValidIndices F d sk tStar st.challenges out.solutions).card := by
  simp only [oneMoreGapTDHAccept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Single-group `OneMoreGapTDH` experiment for descriptor `d`: sample uniform
`sk : ZMod (F.order d)`, run `adv ⟨κ, d, F.encode d (sk • g)⟩` against `oneMoreGapTDHOracle F d sk`,
and evaluate `oneMoreGapTDHAccept`. -/
@[expose] noncomputable def oneMoreGapTDHExperiment (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (adv : Adversary F) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
    (ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk)
      (adv ⟨κ, d, F.encode d (sk • F.generator d)⟩) {}).map fun (out, st) =>
        oneMoreGapTDHAccept F d sk st out

/-- Asymptotic `OneMoreGapTDH` game for group-parameter generator `gen`. -/
@[expose] noncomputable def oneMoreGapTDHGame (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (adv : Adversary F) (κ : ℕ) : Game :=
  (gen κ).bind fun d => oneMoreGapTDHExperiment F d adv κ

/-- Concrete winning probability (advantage) of `adv` in `oneMoreGapTDHGame F gen adv κ`. -/
@[expose] noncomputable def oneMoreGapTDHAdvantage (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (adv : Adversary F) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability (oneMoreGapTDHGame F gen adv κ)

/-- Trivial zero-query adversary outputting target tweak `0` and an empty solution list. -/
@[expose] def trivAdversary (F : DecodablePrimeOrderGroupFamily) : Adversary F :=
  fun _ => pure ⟨0, []⟩

/-! ### Query-budget and conservation invariants -/

private theorem evalCount_step_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk t : ZMod (F.order d)) (q : OneMoreGapTDHOp × List Bool) (st : State F d)
    (res : List Bool) (st' : State F d)
    (hmem : (res, st') ∈ (oneMoreGapTDHOracle F d sk q st).support) :
    st'.evalCount t ≤ st.evalCount t + tweakEvalCost q := by
  rcases q with ⟨op, w⟩
  cases op with
  | challenge =>
    simp only [oneMoreGapTDHOracle, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, _, _, rfl⟩
    simp [tweakEvalCost]
  | tweakEval =>
    simp only [oneMoreGapTDHOracle] at hmem
    split_ifs at hmem with hcan
    · cases hrep : tweakEvalReply F d sk ((tweakEvalQueryDecoder.decode w).tweak : ZMod (F.order d))
          (tweakEvalQueryDecoder.decode w).word with
      | none =>
        simp only [hrep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        simp [tweakEvalCost]
      | some z =>
        simp only [hrep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        by_cases ht : t = ((tweakEvalQueryDecoder.decode w).tweak : ZMod (F.order d))
        · simp [ht, tweakEvalCost]
        · simp [ht, tweakEvalCost]
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      simp [tweakEvalCost]
  | tweakDDH =>
    simp only [oneMoreGapTDHOracle, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    simp [tweakEvalCost]

private theorem challenges_length_step_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) (q : OneMoreGapTDHOp × List Bool) (st : State F d)
    (res : List Bool) (st' : State F d)
    (hmem : (res, st') ∈ (oneMoreGapTDHOracle F d sk q st).support) :
    st'.challenges.length ≤ st.challenges.length + challengeCost q := by
  rcases q with ⟨op, w⟩
  cases op with
  | challenge =>
    simp only [oneMoreGapTDHOracle, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, _, _, rfl⟩
    simp [challengeCost]
  | tweakEval =>
    simp only [oneMoreGapTDHOracle] at hmem
    split_ifs at hmem with hcan
    · cases hrep : tweakEvalReply F d sk ((tweakEvalQueryDecoder.decode w).tweak : ZMod (F.order d))
          (tweakEvalQueryDecoder.decode w).word with
      | none =>
        simp only [hrep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        simp [challengeCost]
      | some z =>
        simp only [hrep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩
        simp [challengeCost]
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      simp [challengeCost]
  | tweakDDH =>
    simp only [oneMoreGapTDHOracle, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    simp [challengeCost]

/-- Any program making at most `totalQueries` external oracle queries leaves `st.evalCount t ≤
totalQueries` on every supported execution for every tweak `t`. -/
theorem evalCount_le_totalQueries {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {sk : ZMod (F.order d)} {α : Type} {prog : FunctionOracleComp OneMoreGapTDHOp α}
    {totalQueries : ℕ} (hq : prog.IsQueryBounded totalQueries) {a : α} {st : State F d}
    (hm : (a, st) ∈ (ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) prog {}).support)
    (t : ZMod (F.order d)) :
    st.evalCount t ≤ totalQueries := by
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) tweakEvalCost) prog totalQueries :=
    hq.of_le fun q => by
      rcases q with _ | ⟨op, _⟩
      · simp
      · cases op <;> simp [tweakEvalCost]
  have hle := ProbOracleComp.IsCostBounded.measure_runWith_le hcost (oneMoreGapTDHOracle F d sk)
    (fun s => s.evalCount t) (evalCount_step_le F d sk t) hm
  simpa using hle

/-- Any program making at most `totalQueries` external oracle queries draws at most `totalQueries`
challenges (`st.challenges.length ≤ totalQueries`) on every supported execution. -/
theorem challenges_length_le_totalQueries {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {sk : ZMod (F.order d)} {α : Type} {prog : FunctionOracleComp OneMoreGapTDHOp α}
    {totalQueries : ℕ} (hq : prog.IsQueryBounded totalQueries) {a : α} {st : State F d}
    (hm : (a, st) ∈ (ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) prog {}).support) :
    st.challenges.length ≤ totalQueries := by
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) challengeCost) prog totalQueries :=
    hq.of_le fun q => by
      rcases q with _ | ⟨op, _⟩
      · simp
      · cases op <;> simp [challengeCost]
  have hle := ProbOracleComp.IsCostBounded.measure_runWith_le hcost (oneMoreGapTDHOracle F d sk)
    (fun s => s.challenges.length) (challenges_length_step_le F d sk) hm
  simpa using hle

/-- Every index in `distinctValidIndices` lies below `challenges.length`, so
`distinctValidIndices.card ≤ challenges.length`. -/
theorem distinctValidIndices_card_le_challenges_length (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (sk t : ZMod (F.order d)) (challenges : List (F.Carrier d))
    (solutions : List Solution) :
    (distinctValidIndices F d sk t challenges solutions).card ≤ challenges.length := by
  have hsub : distinctValidIndices F d sk t challenges solutions ⊆
      Finset.range challenges.length := by
    intro i hi
    simp only [distinctValidIndices, List.mem_toFinset, List.mem_map, List.mem_filter] at hi
    rcases hi with ⟨sol, ⟨_, hval⟩, rfl⟩
    obtain ⟨_, hget, _⟩ := (isValidSolution_eq_true_iff F d sk t challenges sol).mp hval
    exact Finset.mem_range.mpr ((List.getElem?_eq_some_iff.mp hget).1)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range challenges.length)

/-- Conservation of queries vs. challenges: winning `oneMoreGapTDHAccept` requires strictly more
issued challenges than `tweakEval` queries on the target tweak `t*`. -/
theorem oneMoreGapTDHAccept_implies_evalCount_lt_challenges_length
    {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {sk : ZMod (F.order d)}
    {st : State F d} {out : Output} (h : oneMoreGapTDHAccept F d sk st out = true) :
    st.evalCount (out.targetTweak : ZMod (F.order d)) < st.challenges.length := by
  have hacc := (oneMoreGapTDHAccept_eq_true_iff F d sk st out).mp h
  exact lt_of_lt_of_le hacc.2.2
    (distinctValidIndices_card_le_challenges_length F d sk _ st.challenges out.solutions)

/-- The `OneMoreGapTDH` advantage (winning probability) is always at most `1`. -/
theorem oneMoreGapTDH_win_le_one (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (adv : Adversary F) (κ : ℕ) :
    oneMoreGapTDHAdvantage F gen adv κ ≤ 1 :=
  Game.succProbability_le_one _

/-- Any adversary making `0` `.challenge` queries wins `oneMoreGapTDHGame` with probability `0`. -/
theorem oneMoreGapTDH_eq_zero_of_no_challenges {F : DecodablePrimeOrderGroupFamily}
    (gen : ℕ → PMF F.Desc) (adv : Adversary F)
    (hNoChal : ∀ inp : Input F.toPrimeOrderGroupFamily,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) challengeCost) (adv inp) 0) (κ : ℕ) :
    oneMoreGapTDHAdvantage F gen adv κ = 0 := by
  have hgame : oneMoreGapTDHGame F gen adv κ = PMF.pure false := by
    simp only [oneMoreGapTDHGame, oneMoreGapTDHExperiment]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun d _ => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    rw [← PMF.bind_pure_comp]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨out, st⟩ hm => ?_).trans
      (PMF.bind_const _ _)
    have hlen : st.challenges.length ≤ 0 := by
      simpa using ProbOracleComp.IsCostBounded.measure_runWith_le
        (hNoChal ⟨κ, d, F.encode d (sk • F.generator d)⟩)
        (oneMoreGapTDHOracle F d sk) (fun s => s.challenges.length)
        (challenges_length_step_le F d sk) hm
    have hfalse : oneMoreGapTDHAccept F d sk st out = false := by
      by_contra hne
      have htrue : oneMoreGapTDHAccept F d sk st out = true := Bool.eq_true_of_not_eq_false hne
      have hlt := oneMoreGapTDHAccept_implies_evalCount_lt_challenges_length htrue
      omega
    simp [hfalse]
  simp [oneMoreGapTDHAdvantage, hgame, Game.succProbability]

/-- The trivial zero-query, empty-output adversary wins `oneMoreGapTDHGame` with probability `0`. -/
theorem oneMoreGapTDH_trivAdversary_eq_zero (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (κ : ℕ) :
    oneMoreGapTDHAdvantage F gen (trivAdversary F) κ = 0 :=
  oneMoreGapTDH_eq_zero_of_no_challenges gen (trivAdversary F)
    (fun _ => OracleComp.IsCostBounded.pure _ 0) κ

/-! ### Tweak-shift self-reducibility (`sk ↦ sk + t₀`, `t ↦ t - t₀`) -/

/-- Natural-number representative of `-(t : ZMod q)` in `{0, …, q - 1}` (for `0 < q`). -/
@[expose] def modNeg (q t : ℕ) : ℕ :=
  (q - t % q) % q

private theorem natCast_modNeg {q : ℕ} (hq : 0 < q) (t : ℕ) :
    ((modNeg q t : ℕ) : ZMod q) = -(t : ZMod q) := by
  have hlt : t % q < q := Nat.mod_lt t hq
  rw [modNeg, ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private theorem natCast_add_modNeg {q : ℕ} (hq : 0 < q) (t t₀ : ℕ) :
    (((t + modNeg q t₀) % q : ℕ) : ZMod q) = (t : ZMod q) - (t₀ : ZMod q) := by
  rw [ZMod.natCast_mod, Nat.cast_add, natCast_modNeg hq, sub_eq_add_neg]

private theorem computableInPolyTime_modNeg {α : Type} {enc : α ↪ List Bool} {q t : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat) (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => modNeg (q a) (t a)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' ht hq)) hq

/-- Stateless wire-level oracle handler shifting every `tweakEval` and `tweakDDH` tweak by
`-t₀ (mod F.order d)` while forwarding `.challenge` unchanged. -/
@[expose] noncomputable def shiftHandler (F : DecodablePrimeOrderGroupFamily)
    (t₀ : F.Desc → ℕ) (d : F.Desc) :
    OneMoreGapTDHOp × List Bool → FunctionOracleComp OneMoreGapTDHOp (List Bool)
  | (.challenge, _) =>
      List.take (F.elemLenBound d) <$>
        ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
          (.challenge, [])
  | (.tweakEval, req) =>
      let q := tweakEvalQueryDecoder.decode req
      if encTweakEvalQuery q == req then
        let t' := (q.tweak + modNeg (F.order d) (t₀ d)) % F.order d
        List.take (F.elemLenBound d + 1) <$>
          ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
            (.tweakEval, encTweakEvalQuery ⟨t', q.word⟩)
      else
        pure (encSilentOption encBits none)
  | (.tweakDDH, req) =>
      let q := tweakDDHQueryDecoder.decode req
      if encTweakDDHQuery q == req then
        let t' := (q.tweak + modNeg (F.order d) (t₀ d)) % F.order d
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
            (.tweakDDH, encTweakDDHQuery ⟨t', q.elemWord, q.invWord⟩)
      else
        pure (encBool false)

/-- Black-box tweak-shift self-reduction: given a public key `pk = (sk + t₀) • g`, shifts `pk`
back to `pk₀ = sk • g`, translates every oracle query `t ↦ t - t₀`, and shifts the adversary's
output target tweak `t* ↦ t* - t₀`. -/
@[expose] noncomputable def shiftAdversary (F : DecodablePrimeOrderGroupFamily)
    (t₀ : F.Desc → ℕ) (adv : Adversary F) : Adversary F := fun inp =>
  let d := inp.groupParameters
  let neg := modNeg (F.order d) (t₀ d)
  let pk₀ := F.add (d, inp.publicKey, F.smul (d, neg, F.encode d (F.generator d)))
  (fun out : Output => ⟨(out.targetTweak + neg) % F.order d, out.solutions⟩) <$>
    OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (shiftHandler F t₀ d))
      (adv ⟨inp.secParam, d, pk₀⟩)

/-- `shiftAdversary` preserves uniform strict oracle-PPT whenever the shift `t₀ : F.Desc → ℕ` is
computable in polynomial time. -/
theorem isOraclePPTOn_shiftAdversary {F : DecodablePrimeOrderGroupFamily}
    {t₀ : F.Desc → ℕ} (ht₀ : ComputableInPolyTime t₀ F.encDesc encNat)
    {adv : Adversary F}
    (hA : IsOraclePPTOn (encInput F.toPrimeOrderGroupFamily) encOutput adv) :
    IsOraclePPTOn (encInput F.toPrimeOrderGroupFamily) encOutput (shiftAdversary F t₀ adv) := by
  let encIn := encInput F.toPrimeOrderGroupFamily
  let encCall := encStatelessHandlerCall encIn (encFinite OneMoreGapTDHOp)
  have hsec : ComputableInPolyTime (fun x : Input F.toPrimeOrderGroupFamily => x.secParam)
      encIn encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun x : Input F.toPrimeOrderGroupFamily => x.groupParameters)
      encIn F.encDesc := by fun_prop
  have hpk : ComputableInPolyTime (fun x : Input F.toPrimeOrderGroupFamily => x.publicKey)
      encIn encBits := by fun_prop
  have hord := F.computableInPolyTime_order_comp hd
  have hneg := computableInPolyTime_modNeg hord (ht₀.comp hd)
  have hpk0 := F.computableInPolyTime_add_comp hd hpk
    (F.computableInPolyTime_smul_comp hd hneg (F.computableInPolyTime_encode_generator hd))
  have hprep := encInput_mk_polyTime F.toPrimeOrderGroupFamily hsec hd hpk0
  have hdCall := hd.comp
    (ComputableInPolyTime.fst encIn (encProd (encFinite OneMoreGapTDHOp) encBits))
  have hreqCall := (ComputableInPolyTime.snd (encFinite OneMoreGapTDHOp) encBits).comp
    (ComputableInPolyTime.snd encIn (encProd (encFinite OneMoreGapTDHOp) encBits))
  have hopCall := (ComputableInPolyTime.fst (encFinite OneMoreGapTDHOp) encBits).comp
    (ComputableInPolyTime.snd encIn (encProd (encFinite OneMoreGapTDHOp) encBits))
  have hordCall := F.computableInPolyTime_order_comp hdCall
  have hnegCall := computableInPolyTime_modNeg hordCall (ht₀.comp hdCall)
  have hlenCall := F.computableInPolyTime_elemLenBound hdCall
  have hhandler : IsOraclePPTOn (encStatelessHandlerCall encIn (encFinite OneMoreGapTDHOp)) encBits
      (fun p => shiftHandler F t₀ p.1.groupParameters p.2) := by
    refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite OneMoreGapTDHOp) hopCall
      (branch := fun op p => shiftHandler F t₀ p.1.groupParameters (op, p.2.2)) ?_).congr
      fun _ _ _ _ => rfl
    rintro (_ | _ | _)
    · exact IsOraclePPTOn.query_take OneMoreGapTDHOp.challenge
        (ComputableInPolyTime.const []) hlenCall
    · have hdec := tweakEvalQueryDecoder.computableInPolyTime.comp hreqCall
      have ht' := ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_add'
          (encTweakEvalQuery_tweak_polyTime hdec) hnegCall) hordCall
      have hq' := (encTweakEvalQuery_mk_polyTime ht'
        (encTweakEvalQuery_word_polyTime hdec)).encoding_comp
      exact IsOraclePPTOn.cond (hdec.encoding_comp.beq hreqCall)
        (IsOraclePPTOn.query_take OneMoreGapTDHOp.tweakEval hq'
          (hlenCall.unary_add' (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.const (encSilentOption encBits none)).isOraclePPTOn
    · have hdec := tweakDDHQueryDecoder.computableInPolyTime.comp hreqCall
      have ht' := ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_add'
          (encTweakDDHQuery_tweak_polyTime hdec) hnegCall) hordCall
      have hq' := (encTweakDDHQuery_mk_polyTime ht'
        (encTweakDDHQuery_elemWord_polyTime hdec)
        (encTweakDDHQuery_invWord_polyTime hdec)).encoding_comp
      exact IsOraclePPTOn.cond (hdec.encoding_comp.beq hreqCall)
        (IsOraclePPTOn.query_take OneMoreGapTDHOp.tweakDDH hq' (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const (encBool false)).isOraclePPTOn
  have hsim := hA.interpret_preprocess_open
    (handler := fun inp req => shiftHandler F t₀ inp.groupParameters req)
    (operationEncoding := encFinite OneMoreGapTDHOp) hprep hhandler
  have hpost := encOutput_mk_polyTime
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (encOutput_targetTweak_polyTime (ComputableInPolyTime.snd encIn encOutput))
        (hneg.comp (ComputableInPolyTime.fst encIn encOutput)))
      (hord.comp (ComputableInPolyTime.fst encIn encOutput)))
    (encOutput_solutions_polyTime (ComputableInPolyTime.snd encIn encOutput))
  exact hsim.map_with hpost

private def shiftState {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    (t₀ : ZMod (F.order d)) (st : State F d) : State F d :=
  { challenges := st.challenges
    evalCount := fun t => st.evalCount (t + t₀) }

private theorem runWith_shiftHandler (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (t₀ : F.Desc → ℕ) (sk : ZMod (F.order d)) {α : Type}
    (prog : FunctionOracleComp OneMoreGapTDHOp α) (st : State F d) :
    (ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) prog st).map
        (fun (a, st') => (a, shiftState (t₀ d : ZMod (F.order d)) st')) =
      ProbOracleComp.runWith (oneMoreGapTDHOracle F d (sk + (t₀ d : ZMod (F.order d))))
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (shiftHandler F t₀ d)) prog)
        (shiftState (t₀ d : ZMod (F.order d)) st) := by
  have hpos : 0 < F.order d := (F.prime_order d).pos
  let t0 : ZMod (F.order d) := (t₀ d : ZMod (F.order d))
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  refine ProbOracleComp.runWith_map_state (oneMoreGapTDHOracle F d sk)
    (fun q s => ProbOracleComp.runWith (oneMoreGapTDHOracle F d (sk + t0))
      (shiftHandler F t₀ d q) s)
    (shiftState t0) (fun q s => ?_) prog st
  rcases q with ⟨op, req⟩
  cases op with
  | challenge =>
    simp only [oneMoreGapTDHOracle, shiftHandler, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
    congr 1
    funext u
    have htake : List.take (F.elemLenBound d) (F.encode d (u • F.generator d)) =
        F.encode d (u • F.generator d) :=
      List.take_of_length_le (F.length_encode_le_elemLenBound d _)
    simp [shiftState, htake]
  | tweakEval =>
    simp only [oneMoreGapTDHOracle, shiftHandler]
    set q := tweakEvalQueryDecoder.decode req
    by_cases hcan : (encTweakEvalQuery q == req) = true
    · simp only [hcan, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        oneMoreGapTDHOracle, tweakEvalQueryDecoder.decode_enc, beq_self_eq_true]
      have hkey : (sk + t0) + (((q.tweak + modNeg (F.order d) (t₀ d)) % F.order d : ℕ) :
          ZMod (F.order d)) = sk + (q.tweak : ZMod (F.order d)) := by
        rw [natCast_add_modNeg hpos]
        ring
      have hrep_eq :
          tweakEvalReply F d (sk + t0)
              (((q.tweak + modNeg (F.order d) (t₀ d)) % F.order d : ℕ) : ZMod (F.order d)) q.word =
            tweakEvalReply F d sk (q.tweak : ZMod (F.order d)) q.word := by
        simp only [tweakEvalReply, hkey]
      rw [hrep_eq]
      cases hrep : tweakEvalReply F d sk (q.tweak : ZMod (F.order d)) q.word with
      | none =>
        simp [PMF.pure_map, encSilentOption]
      | some z =>
        have hzlen : z.length ≤ F.elemLenBound d := by
          have hddh := (tweakEvalReply_eq_some_iff_tweakDDHPred F d sk _ q.word z).mp hrep
          obtain ⟨_, _, B, _, rfl, _⟩ := (tweakDDHPred_eq_true_iff F d sk _ q.word z).mp hddh
          exact F.length_encode_le_elemLenBound d B
        have htake : List.take (F.elemLenBound d + 1) (encSilentOption encBits (some z)) =
            encSilentOption encBits (some z) := by
          apply List.take_of_length_le
          simp only [encSilentOption_some, encBits_apply, List.length_cons]
          omega
        simp only [PMF.pure_map, Prod.map, id_eq, htake]
        congr 1
        refine Prod.ext rfl ?_
        simp only [shiftState, State.mk.injEq, true_and]
        funext u
        rw [natCast_add_modNeg hpos]
        have hiff : u = (q.tweak : ZMod (F.order d)) - t0 ↔ u + t0 = (q.tweak : ZMod (F.order d)) :=
          ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [← h, add_sub_cancel_right]⟩
        by_cases hu : u + t0 = (q.tweak : ZMod (F.order d))
        · have hu' : u = (q.tweak : ZMod (F.order d)) - t0 := hiff.mpr hu
          rw [hu, Function.update_self, hu', Function.update_self, sub_add_cancel]
        · have hu' : u ≠ (q.tweak : ZMod (F.order d)) - t0 := fun h => hu (hiff.mp h)
          rw [Function.update_of_ne hu, Function.update_of_ne hu']
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, ProbOracleComp.runWith_pure]
  | tweakDDH =>
    simp only [oneMoreGapTDHOracle, shiftHandler]
    set q := tweakDDHQueryDecoder.decode req
    by_cases hcan : (encTweakDDHQuery q == req) = true
    · have hkey : (sk + t0) + (((q.tweak + modNeg (F.order d) (t₀ d)) % F.order d : ℕ) :
          ZMod (F.order d)) = sk + (q.tweak : ZMod (F.order d)) := by
        rw [natCast_add_modNeg hpos]
        ring
      have hpred : tweakDDHPred F d (sk + t0)
          (((q.tweak + modNeg (F.order d) (t₀ d)) % F.order d : ℕ) : ZMod (F.order d))
          q.elemWord q.invWord =
          tweakDDHPred F d sk (q.tweak : ZMod (F.order d)) q.elemWord q.invWord := by
        simp only [tweakDDHPred, hkey]
      have hlen1 : (encBool (tweakDDHPred F d sk (q.tweak : ZMod (F.order d))
          q.elemWord q.invWord)).length = 1 := by
        simp [encBool]
      simp only [hcan, Bool.true_and, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, oneMoreGapTDHOracle, tweakDDHQueryDecoder.decode_enc,
        beq_self_eq_true, hpred, PMF.pure_map, Prod.map, id_eq,
        List.take_of_length_le hlen1.le]
    · simp only [hcan, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
        ProbOracleComp.runWith_pure]

/-- **Exact tweak-shift bijection of the `OneMoreGapTDH` experiment law:** shifting secret key
`sk ↦ sk + t₀` and all tweaks `t ↦ t - t₀` via `shiftAdversary` preserves the single-group
`PMF Bool` game distribution identically. -/
theorem oneMoreGapTDH_tweak_shift_equiv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (t₀ : F.Desc → ℕ) (adv : Adversary F) (κ : ℕ) :
    oneMoreGapTDHExperiment F d (shiftAdversary F t₀ adv) κ =
      oneMoreGapTDHExperiment F d adv κ := by
  have hpos : 0 < F.order d := (F.prime_order d).pos
  let t0 : ZMod (F.order d) := (t₀ d : ZMod (F.order d))
  unfold oneMoreGapTDHExperiment
  rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addRight t0)]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun sk => ?_)
  have hpk :
      F.add (d, F.encode d ((sk + t0) • F.generator d),
        F.smul (d, modNeg (F.order d) (t₀ d), F.encode d (F.generator d))) =
      F.encode d (sk • F.generator d) := by
    rw [F.smul_encode, F.add_encode, natCast_modNeg hpos, ← add_smul, add_assoc,
      add_neg_cancel, add_zero]
  simp only [Equiv.coe_addRight, shiftAdversary, hpk, ProbOracleComp.runWith_map]
  have hrun := runWith_shiftHandler F d t₀ sk
    (adv ⟨κ, d, F.encode d (sk • F.generator d)⟩) {}
  have hinit : shiftState t0 ({} : State F d) = {} := rfl
  rw [hinit] at hrun
  rw [← hrun, PMF.map_comp, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun ⟨out, st⟩ => ?_)
  have hkey : (sk + t0) + (((out.targetTweak + modNeg (F.order d) (t₀ d)) % F.order d : ℕ) :
      ZMod (F.order d)) = sk + (out.targetTweak : ZMod (F.order d)) := by
    rw [natCast_add_modNeg hpos]
    ring
  have hcnt : st.evalCount
      ((((out.targetTweak + modNeg (F.order d) (t₀ d)) % F.order d : ℕ) : ZMod (F.order d)) +
        (t₀ d : ZMod (F.order d))) =
      st.evalCount (out.targetTweak : ZMod (F.order d)) := by
    rw [natCast_add_modNeg hpos, sub_add_cancel]
  have hvalid :
      isValidSolution F d (sk + t0)
        (((out.targetTweak + modNeg (F.order d) (t₀ d)) % F.order d : ℕ) : ZMod (F.order d))
        st.challenges =
      isValidSolution F d sk (out.targetTweak : ZMod (F.order d)) st.challenges := by
    funext sol
    simp only [isValidSolution, hkey]
  simp only [Function.comp_apply, Prod.map, id_eq, oneMoreGapTDHAccept, distinctValidIndices,
    shiftState, hkey, hvalid, hcnt]
  rfl

/-- Tweak-shift invariance lifted to the `gen`-averaged `oneMoreGapTDHGame`. -/
theorem oneMoreGapTDHGame_shiftAdversary (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (t₀ : F.Desc → ℕ) (adv : Adversary F) (κ : ℕ) :
    oneMoreGapTDHGame F gen (shiftAdversary F t₀ adv) κ =
      oneMoreGapTDHGame F gen adv κ := by
  simp only [oneMoreGapTDHGame, oneMoreGapTDH_tweak_shift_equiv]

/-- Tweak-shift invariance of `oneMoreGapTDHAdvantage`. -/
theorem oneMoreGapTDHAdvantage_shiftAdversary (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (t₀ : F.Desc → ℕ) (adv : Adversary F) (κ : ℕ) :
    oneMoreGapTDHAdvantage F gen (shiftAdversary F t₀ adv) κ =
      oneMoreGapTDHAdvantage F gen adv κ :=
  congrArg Game.succProbability (oneMoreGapTDHGame_shiftAdversary F gen t₀ adv κ)

/-! ### Single-challenge zero-query specialization and Gap-Inversion-DH -/

/-- Single-group Gap-Inversion-DH experiment for descriptor `d`: sample uniform `sk : ZMod q`
and uniform unit `u : (ZMod q)ˣ`, give `adv` the `GapCDHInput` `(κ, d, u • g, sk • g)` with
fixed-base DDH oracle `F.ddhFunctionOracle d sk`, and accept when `sk ≠ 0` and the output word
equals `F.encode d (sk⁻¹ • (u • g))`. -/
@[expose] noncomputable def gapInvDHExperiment (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (adv : F.GapCDHAdversary) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sk =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
      ((adv ⟨κ, d, F.encode d (u • F.generator d), F.encode d (sk • F.generator d)⟩).run
        fun req => pure (F.ddhFunctionOracle d sk req.2)).eval.map fun guess =>
          decide (sk ≠ 0 ∧ guess = F.encode d (sk⁻¹ • (u • F.generator d)))

/-- Asymptotic Gap-Inversion-DH game for group-parameter generator `gen`. -/
@[expose] noncomputable def gapInvDHGame (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (adv : F.GapCDHAdversary) (κ : ℕ) : Game :=
  (gen κ).bind fun d => gapInvDHExperiment F d adv κ

/-- Concrete winning probability (advantage) of `adv` in `gapInvDHGame F gen adv κ`. -/
@[expose] noncomputable def gapInvDHAdvantage (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (adv : F.GapCDHAdversary) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability (gapInvDHGame F gen adv κ)

/-- Stateless oracle handler embedding a zero-`tweakEval`, single-challenge `OneMoreGapTDH`
adversary into `GapInvDH` using only the fixed-base DDH oracle `F.ddhFunctionOracle d sk`:
* `.challenge` returns the given Gap-Inversion-DH challenge word `chal`;
* `.tweakEval` returns `none` (never reached by zero-`tweakEval` adversaries);
* `.tweakDDH t a b` tests `pk ≠ (-t) • g` (i.e., `sk + t ≠ 0`) and valid group membership of
  `a, b`, then queries `O_sk(b, a - t • b)` using `(sk + t) • B = A ↔ sk • B = A - t • B`. -/
@[expose] noncomputable def zeroQueryHandler (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (chal pk : List Bool) :
    OneMoreGapTDHOp × List Bool → FunctionOracleComp Unit (List Bool)
  | (.challenge, _) => pure chal
  | (.tweakEval, _) => pure (encSilentOption encBits none)
  | (.tweakDDH, req) =>
      let q := tweakDDHQueryDecoder.decode req
      let neg := modNeg (F.order d) q.tweak
      let negGen := F.smul (d, neg, F.encode d (F.generator d))
      if encTweakDDHQuery q == req && !(pk == negGen) &&
          F.isElem (d, q.elemWord) && F.isElem (d, q.invWord) then
        let shifted := F.add (d, q.elemWord, F.smul (d, neg, q.invWord))
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encDDHOracleQuery ⟨q.invWord, shifted⟩)
      else
        pure (encBool false)

/-- Certified reduction converting a single-challenge, zero-`tweakEval` `OneMoreGapTDH` adversary
into a `GapInvDH` adversary using `F.ddhFunctionOracle d sk`. -/
@[expose] noncomputable def zeroQueryTDHToGapInvDH (F : DecodablePrimeOrderGroupFamily)
    (adv : Adversary F) : F.GapCDHAdversary := fun inp =>
  (fun out : Output => (out.solutions.headD ⟨0, []⟩).solutionWord) <$>
    OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (zeroQueryHandler F inp.groupParameters inp.leftPublic inp.rightPublic))
      (adv ⟨inp.secParam, inp.groupParameters, inp.rightPublic⟩)

/-- `zeroQueryTDHToGapInvDH` preserves uniform strict oracle-PPT. -/
theorem isOraclePPTOn_zeroQueryTDHToGapInvDH {F : DecodablePrimeOrderGroupFamily}
    {adv : Adversary F}
    (hA : IsOraclePPTOn (encInput F.toPrimeOrderGroupFamily) encOutput adv) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (zeroQueryTDHToGapInvDH F adv) := by
  let encGap := encGapCDHInput F.toPrimeOrderGroupFamily
  let encCall := encStatelessHandlerCall encGap (encFinite OneMoreGapTDHOp)
  have hsec : ComputableInPolyTime (fun x : GapCDHInput F.toPrimeOrderGroupFamily => x.secParam)
      encGap encUnary := by fun_prop
  have hd : ComputableInPolyTime
      (fun x : GapCDHInput F.toPrimeOrderGroupFamily => x.groupParameters) encGap F.encDesc := by
    fun_prop
  have hL : ComputableInPolyTime (fun x : GapCDHInput F.toPrimeOrderGroupFamily => x.leftPublic)
      encGap encBits := by fun_prop
  have hpk : ComputableInPolyTime (fun x : GapCDHInput F.toPrimeOrderGroupFamily => x.rightPublic)
      encGap encBits := by fun_prop
  have hprep := encInput_mk_polyTime F.toPrimeOrderGroupFamily hsec hd hpk
  have hfst := ComputableInPolyTime.fst encGap (encProd (encFinite OneMoreGapTDHOp) encBits)
  have hsnd := ComputableInPolyTime.snd encGap (encProd (encFinite OneMoreGapTDHOp) encBits)
  have hdCall := hd.comp hfst
  have hchalCall := hL.comp hfst
  have hpkCall := hpk.comp hfst
  have hopCall := (ComputableInPolyTime.fst (encFinite OneMoreGapTDHOp) encBits).comp hsnd
  have hreqCall := (ComputableInPolyTime.snd (encFinite OneMoreGapTDHOp) encBits).comp hsnd
  have hhandler : IsOraclePPTOn
      (encStatelessHandlerCall encGap (encFinite OneMoreGapTDHOp)) encBits
      (fun p => zeroQueryHandler F p.1.groupParameters p.1.leftPublic p.1.rightPublic p.2) := by
    refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite OneMoreGapTDHOp) hopCall
      (branch := fun op p =>
        zeroQueryHandler F p.1.groupParameters p.1.leftPublic p.1.rightPublic (op, p.2.2)) ?_).congr
      fun _ _ _ _ => rfl
    rintro (_ | _ | _)
    · exact hchalCall.isOraclePPTOn
    · exact (ComputableInPolyTime.const (encSilentOption encBits none)).isOraclePPTOn
    · have hdec := tweakDDHQueryDecoder.computableInPolyTime.comp hreqCall
      have ht := encTweakDDHQuery_tweak_polyTime hdec
      have ha := encTweakDDHQuery_elemWord_polyTime hdec
      have hb := encTweakDDHQuery_invWord_polyTime hdec
      have hneg := computableInPolyTime_modNeg (F.computableInPolyTime_order_comp hdCall) ht
      have hnegGen := F.computableInPolyTime_smul_comp hdCall hneg
        (F.computableInPolyTime_encode_generator hdCall)
      have hcond1 := ComputableInPolyTime.bool_and.comp
        ((hdec.encoding_comp.beq hreqCall).prod
          (ComputableInPolyTime.bool_not.comp (hpkCall.beq hnegGen)))
      have hcond2 := ComputableInPolyTime.bool_and.comp
        (hcond1.prod (F.computableInPolyTime_isElem_app hdCall ha))
      have hcond := ComputableInPolyTime.bool_and.comp
        (hcond2.prod (F.computableInPolyTime_isElem_app hdCall hb))
      have hshifted := F.computableInPolyTime_add_comp hdCall ha
        (F.computableInPolyTime_smul_comp hdCall hneg hb)
      have hddhReq := (encDDHOracleQuery_mk_polyTime hb hshifted).encoding_comp
      exact IsOraclePPTOn.cond hcond
        (IsOraclePPTOn.query_take () hddhReq (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const (encBool false)).isOraclePPTOn
  have hsim := hA.interpret_preprocess_open
    (handler := fun inp req =>
      zeroQueryHandler F inp.groupParameters inp.leftPublic inp.rightPublic req)
    (operationEncoding := encFinite OneMoreGapTDHOp) hprep hhandler
  have hpost := encSolution_solutionWord_polyTime
    (ComputableInPolyTime.listHeadDWithInput
      (encOutput_solutions_polyTime (ComputableInPolyTime.id' (encIn := encOutput)))
      (ComputableInPolyTime.const (⟨0, []⟩ : Solution)))
  exact hsim.map hpost

/-- First-challenge pre-sampled step oracle: draws the first challenge from `draw` and subsequent
challenges uniformly from `(ZMod (F.order d))ˣ • g`. -/
private noncomputable def firstChalOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) (draw : PMF (F.Carrier d)) :
    OneMoreGapTDHOp × List Bool → StateT (State F d) PMF (List Bool)
  | (.challenge, _), st =>
      if st.challenges.isEmpty then
        draw.map fun h => (F.encode d h, { st with challenges := [h] })
      else
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u =>
          (F.encode d (u • F.generator d),
            { st with challenges := st.challenges ++ [u • F.generator d] })
  | q, st => oneMoreGapTDHOracle F d sk q st

private theorem firstChalOracle_eq_oracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) :
    firstChalOracle F d sk
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map (· • F.generator d)) =
      oneMoreGapTDHOracle F d sk := by
  funext q st
  rcases q with ⟨op, req⟩
  cases op with
  | challenge =>
    cases hch : st.challenges with
    | nil =>
      simp only [firstChalOracle, oneMoreGapTDHOracle, hch, List.isEmpty_nil, ↓reduceIte,
        List.nil_append, PMF.map_comp, Function.comp_def]
    | cons h tl =>
      simp only [firstChalOracle, oneMoreGapTDHOracle, hch, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
  | tweakEval => rfl
  | tweakDDH => rfl

private theorem runWith_presample_firstChal (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) {α : Type} (prog : FunctionOracleComp OneMoreGapTDHOp α) :
    ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) prog {} =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u₀ =>
        ProbOracleComp.runWith
          (firstChalOracle F d sk (PMF.pure (u₀ • F.generator d))) prog {} := by
  let dR : PMF (F.Carrier d) :=
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map (· • F.generator d)
  let read : State F d → Option (F.Carrier d) := fun st => st.challenges[0]?
  let oracle₂ : OneMoreGapTDHOp × List Bool →
      StateT (State F d × F.Carrier d) PMF (List Bool) :=
    fun q p => (firstChalOracle F d sk (PMF.pure p.2) q p.1).map fun x => (x.1, (x.2, p.2))
  have hstep : ∀ q (s : State F d),
      (oneMoreGapTDHOracle F d sk q s).bind
          (fun p => (ProbOracleComp.presampleRelate dR read p.2).map (p.1, ·)) =
        (ProbOracleComp.presampleRelate dR read s).bind (oracle₂ q) := by
    intro q s
    rw [← firstChalOracle_eq_oracle F d sk]
    rcases q with ⟨op, req⟩
    cases op with
    | challenge =>
      cases hch : s.challenges with
      | nil =>
        simp only [firstChalOracle, oracle₂, ProbOracleComp.presampleRelate, read, hch,
          List.isEmpty_nil, ↓reduceIte, List.getElem?_nil, List.getElem?_cons_zero,
          PMF.bind_map, PMF.pure_map, PMF.map_comp, Function.comp_def]
        dsimp only [dR]
        rw [PMF.bind_map]
        rfl
      | cons h tl =>
        refine ProbOracleComp.presample_indep_step _ (fun _ s' hm => ?_) (fun r => ?_)
        · simp only [firstChalOracle, hch, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            PMF.mem_support_map_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, _, rfl⟩
          simp [read, hch]
        · simp [oracle₂, firstChalOracle, hch]
    | tweakEval =>
      refine ProbOracleComp.presample_indep_step _ (fun _ s' hm => ?_) (fun r => rfl)
      simp only [firstChalOracle, oneMoreGapTDHOracle] at hm
      split_ifs at hm with hcan
      · cases hrep : tweakEvalReply F d sk ((tweakEvalQueryDecoder.decode req).tweak :
            ZMod (F.order d)) (tweakEvalQueryDecoder.decode req).word with
        | none =>
          simp only [hrep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; rfl
        | some z =>
          simp only [hrep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; rfl
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; rfl
    | tweakDDH =>
      refine ProbOracleComp.presample_indep_step _ (fun _ s' hm => ?_) (fun r => rfl)
      simp only [firstChalOracle, oneMoreGapTDHOracle, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; rfl
  have hsim := ProbOracleComp.runWith_simulation (oneMoreGapTDHOracle F d sk) oracle₂
    (ProbOracleComp.presampleRelate dR read) hstep prog {}
  have hproj := congrArg (PMF.map fun x : α × (State F d × F.Carrier d) => (x.1, x.2.1)) hsim
  have hlhs :
      ((ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) prog {}).bind
          fun p => (ProbOracleComp.presampleRelate dR read p.2).map (p.1, ·)).map
          (fun x => (x.1, x.2.1)) =
        ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk) prog {} := by
    rw [PMF.map_bind]
    have hinner : ∀ p : α × State F d,
        ((ProbOracleComp.presampleRelate dR read p.2).map (p.1, ·)).map
            (fun x => (x.1, x.2.1)) = PMF.pure p := by
      intro p
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure p) fun ⟨s', r⟩ hm => ?_).trans
        (PMF.bind_const _ _)
      have hs' := ProbOracleComp.presampleRelate_fst_eq hm
      simp [hs']
    simp only [hinner, PMF.bind_pure]
  rw [hlhs] at hproj
  rw [hproj]
  have hinit : ProbOracleComp.presampleRelate dR read {} = dR.map ({}, ·) := by
    simp [ProbOracleComp.presampleRelate, read]
  rw [hinit, PMF.bind_map, PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d))ˣ)) (funext fun u₀ => ?_)
  exact ProbOracleComp.runWith_map_state_of_invariant oracle₂
    (firstChalOracle F d sk (PMF.pure (u₀ • F.generator d))) Prod.fst
    (fun p => p.2 = u₀ • F.generator d)
    (fun q p hp _ p' hm => by
      simp only [oracle₂, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, _, _, rfl⟩
      exact hp)
    (fun q ⟨s, h⟩ hp => by
      dsimp only at hp
      subst hp
      simp only [oracle₂, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _)
    prog ({}, u₀ • F.generator d) rfl

private theorem run_zeroQueryHandler_tweakDDH (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sk : ZMod (F.order d)) (chal : List Bool) (req : List Bool) :
    ((zeroQueryHandler F d chal (F.encode d (sk • F.generator d)) (.tweakDDH, req)).run
      fun r => pure (F.ddhFunctionOracle d sk r.2)).eval =
    PMF.pure (encBool (encTweakDDHQuery (tweakDDHQueryDecoder.decode req) == req &&
      tweakDDHPred F d sk ((tweakDDHQueryDecoder.decode req).tweak : ZMod (F.order d))
        (tweakDDHQueryDecoder.decode req).elemWord (tweakDDHQueryDecoder.decode req).invWord)) := by
  have hpos : 0 < F.order d := (F.prime_order d).pos
  set q := tweakDDHQueryDecoder.decode req
  set neg := modNeg (F.order d) q.tweak
  have hnegGen : F.smul (d, neg, F.encode d (F.generator d)) =
      F.encode d ((-(q.tweak : ZMod (F.order d))) • F.generator d) := by
    rw [F.smul_encode, natCast_modNeg hpos]
  have hne_iff :
      (!(F.encode d (sk • F.generator d) == F.smul (d, neg, F.encode d (F.generator d)))) =
        decide (sk + (q.tweak : ZMod (F.order d)) ≠ 0) := by
    rw [hnegGen, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
    rw [not_iff_not, (F.encode_injective d).eq_iff, (F.smul_generator_injective d).eq_iff]
    exact ⟨fun h => by rw [h, neg_add_cancel], fun h => eq_neg_of_add_eq_zero_left h⟩
  dsimp only [zeroQueryHandler]
  split_ifs with hcond
  · have hcond' := hcond
    simp only [Bool.and_eq_true] at hcond'
    obtain ⟨⟨⟨hcan, hneB⟩, hAelem⟩, hBelem⟩ := hcond'
    have hne : sk + (q.tweak : ZMod (F.order d)) ≠ 0 := by
      rw [show (!F.encode d (sk • F.generator d) ==
          F.smul (d, modNeg (F.order d) (tweakDDHQueryDecoder.decode req).tweak,
            F.encode d (F.generator d))) =
          decide (sk + (q.tweak : ZMod (F.order d)) ≠ 0) from hne_iff,
        decide_eq_true_eq] at hneB
      exact hneB
    obtain ⟨A, -, hAenc⟩ := F.exists_decode_eq_some_of_isElem hAelem
    obtain ⟨B, -, hBenc⟩ := F.exists_decode_eq_some_of_isElem hBelem
    have hshift :
        F.add (d, q.elemWord, F.smul (d, neg, q.invWord)) =
          F.encode d (A - (q.tweak : ZMod (F.order d)) • B) := by
      rw [← hAenc, ← hBenc, F.smul_encode, natCast_modNeg hpos, F.add_encode, neg_smul,
        sub_eq_add_neg]
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
      ProbComp.eval_pure, DecodablePrimeOrderGroupFamily.ddhFunctionOracle_encDDHOracleQuery]
    rw [show F.add (d, (tweakDDHQueryDecoder.decode req).elemWord,
          F.smul (d, modNeg (F.order d) (tweakDDHQueryDecoder.decode req).tweak,
            (tweakDDHQueryDecoder.decode req).invWord)) =
        F.encode d (A - (q.tweak : ZMod (F.order d)) • B) from hshift]
    rw [show (tweakDDHQueryDecoder.decode req).invWord = F.encode d B from hBenc.symm,
      F.ddhOraclePred_encode, ← hAenc, tweakDDHPred_encode]
    have hiff : A - (q.tweak : ZMod (F.order d)) • B = sk • B ↔
        (sk + (q.tweak : ZMod (F.order d))) • B = A := by
      rw [add_smul, sub_eq_iff_eq_add, eq_comm]
    rw [show (encTweakDDHQuery q == req) = true from hcan]
    simp [hne, hiff]
  · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
    have hfalse :
        (encTweakDDHQuery q == req &&
          tweakDDHPred F d sk (q.tweak : ZMod (F.order d)) q.elemWord q.invWord) = false := by
      by_contra hne
      have htrue := Bool.eq_true_of_not_eq_false hne
      simp only [Bool.and_eq_true] at htrue
      obtain ⟨hcan, hddh⟩ := htrue
      obtain ⟨hskt, A, B, hA, hB, _⟩ := (tweakDDHPred_eq_true_iff F d sk _ _ _).mp hddh
      have hall :
          (encTweakDDHQuery q == req &&
            !(F.encode d (sk • F.generator d) == F.smul (d, neg, F.encode d (F.generator d))) &&
            F.isElem (d, q.elemWord) && F.isElem (d, q.invWord)) = true := by
        rw [hcan, hne_iff]
        simp [hskt, hA, hB]
      exact hcond hall
    rw [hfalse]

private theorem runWith_firstChal_zeroQuery_eq {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {sk : ZMod (F.order d)} {h₀ : F.Carrier d} {α : Type}
    (prog : FunctionOracleComp OneMoreGapTDHOp α) :
    ∀ (nChal : ℕ) (st : State F d),
      st.challenges.length + nChal ≤ 1 →
      (∀ t, st.evalCount t = 0) →
      (∀ h ∈ st.challenges, h = h₀) →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) challengeCost) prog nChal →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) tweakEvalCost) prog 0 →
      (ProbOracleComp.runWith (firstChalOracle F d sk (PMF.pure h₀)) prog st).map Prod.fst =
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (zeroQueryHandler F d (F.encode d h₀) (F.encode d (sk • F.generator d)))) prog).run
          fun req => pure (F.ddhFunctionOracle d sk req.2)).eval ∧
      ∀ a st', (a, st') ∈ (ProbOracleComp.runWith (firstChalOracle F d sk (PMF.pure h₀))
          prog st).support →
        st'.challenges.length ≤ 1 ∧ (∀ t, st'.evalCount t = 0) ∧
          (∀ h ∈ st'.challenges, h = h₀) := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro nChal st hlen heval hmem _ _
    refine ⟨by simp [ProbOracleComp.runWith_pure, ProbOracleComp.run_pure], ?_⟩
    intro a' st' hm
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩
    exact ⟨by omega, heval, hmem⟩
  | query_bind q cont ih =>
    intro nChal st hlen heval hmem hChal hEval
    have ⟨hleC, hcontC⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hChal
    have ⟨hleE, hcontE⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hEval
    rcases q with m | ⟨op, req⟩
    · simp only [Sum.elim_inl, Nat.sub_zero] at hcontC hcontE
      have hih := fun x => ih x nChal st hlen heval hmem (hcontC x) (hcontE x)
      constructor
      · simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler, ProbOracleComp.runWith_bind,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
          ProbComp.eval_unifFin, PMF.map_bind]
        rw [show OracleComp.query (Sum.inl m) = ProbOracleComp.sample (ProbComp.unifFin m) from rfl,
          ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, PMF.bind_map]
        exact congrArg (PMF.bind (PMF.uniformOfFintype (Fin (m + 1)))) (funext fun x => (hih x).1)
      · intro a' st' hm
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_bind,
          show OracleComp.query (Sum.inl m) = ProbOracleComp.sample (ProbComp.unifFin m) from rfl,
          ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, PMF.bind_map,
          PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨x, _, hmx⟩
        exact (hih x).2 a' st' hmx
    · cases op with
      | challenge =>
        simp only [Sum.elim_inr, challengeCost, tweakEvalCost, Nat.sub_zero] at hleC hcontC hcontE
        have hst0 : st.challenges = [] := by
          cases hch : st.challenges with
          | nil => rfl
          | cons _ _ => simp [hch] at hlen; omega
        let st1 : State F d := { st with challenges := [h₀] }
        have hih1 := ih (F.encode d h₀) 0 st1 (by simp [st1]) heval
          (fun h hh => by simpa [st1] using hh)
          ((hcontC _).mono (by omega)) (hcontE _)
        have hstep : firstChalOracle F d sk (PMF.pure h₀) (.challenge, req) st =
            PMF.pure (F.encode d h₀, st1) := by
          simp [firstChalOracle, hst0, st1]
        have hqEq :
            (OracleComp.query (Sum.inr (OneMoreGapTDHOp.challenge, req)) :
              FunctionOracleComp OneMoreGapTDHOp (List Bool)) =
              ProbOracleComp.query (OneMoreGapTDHOp.challenge, req) := rfl
        constructor
        · simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            ProbOracleComp.runWith_bind, hqEq, ProbOracleComp.interpret_query, zeroQueryHandler,
            ProbOracleComp.runWith_query, hstep, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
          exact hih1.1
        · intro a' st' hm
          rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_bind, hqEq,
            ProbOracleComp.runWith_query, hstep, PMF.pure_bind] at hm
          exact hih1.2 a' st' hm
      | tweakEval =>
        simp only [Sum.elim_inr, tweakEvalCost] at hleE
        omega
      | tweakDDH =>
        simp only [Sum.elim_inr, challengeCost, tweakEvalCost, Nat.sub_zero] at hcontC hcontE
        let ans : List Bool := encBool (encTweakDDHQuery (tweakDDHQueryDecoder.decode req) == req &&
          tweakDDHPred F d sk ((tweakDDHQueryDecoder.decode req).tweak : ZMod (F.order d))
            (tweakDDHQueryDecoder.decode req).elemWord (tweakDDHQueryDecoder.decode req).invWord)
        have hihA := ih ans nChal st hlen heval hmem (hcontC ans) (hcontE ans)
        have hstep : firstChalOracle F d sk (PMF.pure h₀) (.tweakDDH, req) st =
            PMF.pure (ans, st) := rfl
        have hqEq :
            (OracleComp.query (Sum.inr (OneMoreGapTDHOp.tweakDDH, req)) :
              FunctionOracleComp OneMoreGapTDHOp (List Bool)) =
              ProbOracleComp.query (OneMoreGapTDHOp.tweakDDH, req) := rfl
        constructor
        · simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            ProbOracleComp.runWith_bind, hqEq, ProbOracleComp.interpret_query,
            ProbOracleComp.runWith_query, hstep, ProbOracleComp.run_bind, ProbComp.eval_bind,
            run_zeroQueryHandler_tweakDDH, PMF.pure_bind]
          exact hihA.1
        · intro a' st' hm
          rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_bind, hqEq,
            ProbOracleComp.runWith_query, hstep, PMF.pure_bind] at hm
          exact hihA.2 a' st' hm

/-- **Single-challenge zero-`tweakEval` specialization reduces to Gap-Inversion-DH:** any
`OneMoreGapTDH` adversary making at most `1` `.challenge` query, `0` `.tweakEval` queries, and
targeting tweak `0 (mod F.order d)` reduces with zero probability loss to `gapInvDHGame` via the
certified reduction `zeroQueryTDHToGapInvDH` using only `F.ddhFunctionOracle d sk`. -/
theorem oneMoreGapTDH_zeroQuery_reduces_to_gapInvDH {F : DecodablePrimeOrderGroupFamily}
    (gen : ℕ → PMF F.Desc) (adv : Adversary F)
    (hChal : ∀ inp : Input F.toPrimeOrderGroupFamily,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) challengeCost) (adv inp) 1)
    (hEval : ∀ inp : Input F.toPrimeOrderGroupFamily,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) tweakEvalCost) (adv inp) 0)
    (hTarget : ∀ κ d (sk : ZMod (F.order d)) out st,
      (out, st) ∈ (ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk)
        (adv ⟨κ, d, F.encode d (sk • F.generator d)⟩) {}).support →
      (out.targetTweak : ZMod (F.order d)) = 0)
    (κ : ℕ) :
    oneMoreGapTDHAdvantage F gen adv κ ≤
      gapInvDHAdvantage F gen (zeroQueryTDHToGapInvDH F adv) κ := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [oneMoreGapTDHGame, gapInvDHGame, oneMoreGapTDHExperiment, gapInvDHExperiment,
    PMF.bind_apply]
  refine tsum_le_tsum fun d => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun sk => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [runWith_presample_firstChal, PMF.map_bind, PMF.bind_apply]
  refine tsum_le_tsum fun u₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  let h₀ : F.Carrier d := u₀ • F.generator d
  have hcouple := runWith_firstChal_zeroQuery_eq
    (F := F) (d := d) (sk := sk) (h₀ := h₀)
    (adv ⟨κ, d, F.encode d (sk • F.generator d)⟩) 1 {} (by simp) (fun _ => rfl) (by simp)
    (hChal _) (hEval _)
  have hred :
      (((zeroQueryTDHToGapInvDH F adv
          ⟨κ, d, F.encode d h₀, F.encode d (sk • F.generator d)⟩).run
        fun req => pure (F.ddhFunctionOracle d sk req.2)).eval.map fun guess =>
          decide (sk ≠ 0 ∧ guess = F.encode d (sk⁻¹ • h₀))) =
      (ProbOracleComp.runWith (firstChalOracle F d sk (PMF.pure h₀))
        (adv ⟨κ, d, F.encode d (sk • F.generator d)⟩) {}).map fun (out, _) =>
          decide (sk ≠ 0 ∧ (out.solutions.headD ⟨0, []⟩).solutionWord =
            F.encode d (sk⁻¹ • h₀)) := by
    simp only [zeroQueryTDHToGapInvDH, ProbOracleComp.run_map, ProbComp.eval_map, PMF.map_comp]
    rw [← hcouple.1, PMF.map_comp]
    rfl
  rw [hred, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨out, st⟩ hm => ?_
  by_cases hacc : oneMoreGapTDHAccept F d sk st out = true
  · have hmOrig : (out, st) ∈ (ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk)
        (adv ⟨κ, d, F.encode d (sk • F.generator d)⟩) {}).support := by
      rw [runWith_presample_firstChal, PMF.mem_support_bind_iff]
      exact ⟨u₀, PMF.mem_support_uniformOfFintype u₀, hm⟩
    have ht0 : (out.targetTweak : ZMod (F.order d)) = 0 := hTarget κ d sk out st hmOrig
    have hprops := hcouple.2 out st hm
    have hacc' := (oneMoreGapTDHAccept_eq_true_iff F d sk st out).mp hacc
    dsimp only at hacc'
    rw [ht0, add_zero] at hacc'
    obtain ⟨hsk, hall, hcard⟩ := hacc'
    have hne : out.solutions ≠ [] := by
      intro hnil
      simp [hnil, distinctValidIndices] at hcard
    cases hsols : out.solutions with
    | nil => exact absurd hsols hne
    | cons sol rest =>
      have hsolValid : isValidSolution F d sk 0 st.challenges sol = true :=
        hall sol (by simp [hsols])
      obtain ⟨h, hget, z, hdec, hmul⟩ := (isValidSolution_eq_true_iff F d sk 0 st.challenges sol).mp
        hsolValid
      have hh0 : h = h₀ := hprops.2.2 h (List.mem_of_getElem? hget)
      subst hh0
      have hz : z = sk⁻¹ • h₀ := by
        have h' : (sk + 0) • z = h₀ := by simpa using hmul
        simpa using (tweakDDH_iff_inv_smul (t := 0) (by simpa using hsk) h₀ z).mp h'
      have hword : sol.solutionWord = F.encode d (sk⁻¹ • h₀) := by
        rw [F.encode_eq_of_decode_eq_some hdec, hz]
      simp [hacc, hsk, hsols, hword]
  · simp [hacc]

/-- Certified converse reduction lifting any `GapInvDH` (`F.GapCDHAdversary`) adversary into a
single-challenge, zero-`tweakEval`, `t* = 0` `OneMoreGapTDH` adversary. -/
@[expose] noncomputable def gapInvDHToOneMoreGapTDH (F : DecodablePrimeOrderGroupFamily)
    (adv : F.GapCDHAdversary) : Adversary F := fun inp => do
  let chal ← queryChallenge (F.elemLenBound inp.groupParameters)
  (fun guess => ⟨0, [⟨0, guess⟩]⟩) <$>
    OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (fun req : Unit × List Bool =>
          let q := ddhOracleQueryDecoder.decode req.2
          if encDDHOracleQuery q == req.2 then
            List.take 1 <$>
              ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
                (.tweakDDH, encTweakDDHQuery ⟨0, q.target, q.base⟩)
          else
            pure (encBool false)))
      (adv ⟨inp.secParam, inp.groupParameters, chal, inp.publicKey⟩)

/-- `gapInvDHToOneMoreGapTDH` preserves uniform strict oracle-PPT. -/
theorem isOraclePPTOn_gapInvDHToOneMoreGapTDH {F : DecodablePrimeOrderGroupFamily}
    {adv : F.GapCDHAdversary}
    (hA : IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits adv) :
    IsOraclePPTOn (encInput F.toPrimeOrderGroupFamily) encOutput
      (gapInvDHToOneMoreGapTDH F adv) := by
  let encTDH := encInput F.toPrimeOrderGroupFamily
  have hd : ComputableInPolyTime
      (fun inp : Input F.toPrimeOrderGroupFamily => inp.groupParameters) encTDH F.encDesc := by
    fun_prop
  have hchal : IsOraclePPTOn encTDH encBits
      (fun inp => queryChallenge (F.elemLenBound inp.groupParameters)) :=
    isOraclePPTOn_queryChallenge (F.computableInPolyTime_elemLenBound hd)
  have hprep : ComputableInPolyTime
      (fun p : Input F.toPrimeOrderGroupFamily × List Bool =>
        (⟨p.1.secParam, p.1.groupParameters, p.2, p.1.publicKey⟩ :
          GapCDHInput F.toPrimeOrderGroupFamily))
      (encProd encTDH encBits) (encGapCDHInput F.toPrimeOrderGroupFamily) := by
    have hsec : ComputableInPolyTime
        (fun p : Input F.toPrimeOrderGroupFamily × List Bool => p.1.secParam)
        (encProd encTDH encBits) encUnary := by fun_prop
    have hd' : ComputableInPolyTime
        (fun p : Input F.toPrimeOrderGroupFamily × List Bool => p.1.groupParameters)
        (encProd encTDH encBits) F.encDesc := by fun_prop
    have hch : ComputableInPolyTime
        (fun p : Input F.toPrimeOrderGroupFamily × List Bool => p.2)
        (encProd encTDH encBits) encBits := by fun_prop
    have hpk : ComputableInPolyTime
        (fun p : Input F.toPrimeOrderGroupFamily × List Bool => p.1.publicKey)
        (encProd encTDH encBits) encBits := by fun_prop
    exact encGapCDHInput_mk_polyTime F.toPrimeOrderGroupFamily hsec hd' hch hpk
  have hreq : ComputableInPolyTime
      (fun req : Unit × List Bool => req.2) (encProd encUnit encBits) encBits :=
    ComputableInPolyTime.snd encUnit encBits
  have hdec := ddhOracleQueryDecoder.computableInPolyTime.comp hreq
  have hcan := hdec.encoding_comp.beq hreq
  have htdhReq := (encTweakDDHQuery_mk_polyTime (ComputableInPolyTime.const 0)
    (encDDHOracleQuery_target_polyTime hdec)
    (encDDHOracleQuery_base_polyTime hdec)).encoding_comp
  have hfwd : IsOraclePPTOn (encProd encUnit encBits) encBits
      (fun req : Unit × List Bool =>
        let q := ddhOracleQueryDecoder.decode req.2
        if encDDHOracleQuery q == req.2 then
          List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
              (.tweakDDH, encTweakDDHQuery ⟨0, q.target, q.base⟩)
        else
          pure (encBool false)) :=
    IsOraclePPTOn.cond hcan
      (IsOraclePPTOn.query_take OneMoreGapTDHOp.tweakDDH htdhReq (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const (encBool false)).isOraclePPTOn
  have hstep := hfwd.preprocess
    (ComputableInPolyTime.snd (encProd encTDH encBits) (encProd encUnit encBits))
  have hsim : IsOraclePPTOn (encProd encTDH encBits) encBits (fun p =>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (fun req : Unit × List Bool =>
            let q := ddhOracleQueryDecoder.decode req.2
            if encDDHOracleQuery q == req.2 then
              List.take 1 <$>
                ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
                  (.tweakDDH, encTweakDDHQuery ⟨0, q.target, q.base⟩)
            else
              pure (encBool false)))
        (adv ⟨p.1.secParam, p.1.groupParameters, p.2, p.1.publicKey⟩)) :=
    hA.interpret_preprocess_open hprep hstep
  have hwrap : ComputableInPolyTime
      (fun w : List Bool => (⟨0, [⟨0, w⟩]⟩ : Output)) encBits encOutput :=
    encOutput_mk_polyTime (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.cons'
        (encSolution_mk_polyTime (ComputableInPolyTime.const 0) ComputableInPolyTime.id')
        (ComputableInPolyTime.const ([] : List Solution)))
  exact hchal.bind_with (hsim.map hwrap)

/-- `gapInvDHToOneMoreGapTDH` makes at most `1` `.challenge` query, `0` `.tweakEval` queries, and
always outputs `targetTweak = 0` (non-vacuity witness for
`oneMoreGapTDH_zeroQuery_reduces_to_gapInvDH`). -/
theorem gapInvDHToOneMoreGapTDH_queryBounds (F : DecodablePrimeOrderGroupFamily)
    (adv : F.GapCDHAdversary) :
    (∀ inp : Input F.toPrimeOrderGroupFamily,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) challengeCost)
        (gapInvDHToOneMoreGapTDH F adv inp) 1) ∧
    (∀ inp : Input F.toPrimeOrderGroupFamily,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) tweakEvalCost)
        (gapInvDHToOneMoreGapTDH F adv inp) 0) ∧
    (∀ κ d (sk : ZMod (F.order d)) out st,
      (out, st) ∈ (ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk)
        (gapInvDHToOneMoreGapTDH F adv ⟨κ, d, F.encode d (sk • F.generator d)⟩) {}).support →
      (out.targetTweak : ZMod (F.order d)) = 0) := by
  have hfwdCost (cost : OneMoreGapTDHOp × List Bool → ℕ)
      (hddh : ∀ w, cost (.tweakDDH, w) = 0) {α : Type} (p : FunctionOracleComp Unit α) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (fun req : Unit × List Bool =>
              let q := ddhOracleQueryDecoder.decode req.2
              if encDDHOracleQuery q == req.2 then
                List.take 1 <$>
                  ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
                    (.tweakDDH, encTweakDDHQuery ⟨0, q.target, q.base⟩)
              else
                pure (encBool false))) p) 0 := by
    induction p using OracleComp.induction with
    | pure a => exact OracleComp.IsCostBounded.pure a 0
    | query_bind q cont ih =>
      rcases q with m | ⟨_, req⟩
      · rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
        exact ((ProbOracleComp.isCostBounded_sample cost (ProbComp.unifFin m)).bind fun x =>
          by simpa using ih x).mono (by omega)
      · rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
        dsimp only [OracleComp.sumHandler]
        split_ifs
        · have hq0 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
              (List.take 1 <$>
                ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
                  (.tweakDDH, encTweakDDHQuery
                    ⟨0, (ddhOracleQueryDecoder.decode req).target,
                      (ddhOracleQueryDecoder.decode req).base⟩)) 0 := by
            rw [OracleComp.isCostBounded_map_iff]
            exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) cost)
              (Sum.inr _)).mono (by simp [hddh])
          exact (hq0.bind fun x => by simpa using ih x).mono (by omega)
        · exact ((OracleComp.IsCostBounded.pure _ 0).bind fun x => by simpa using ih x).mono
            (by omega)
  refine ⟨fun inp => ?_, fun inp => ?_, fun κ d sk out st hm => ?_⟩
  · have hq1 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) challengeCost)
        (queryChallenge (F.elemLenBound inp.groupParameters)) 1 := by
      rw [queryChallenge, OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) challengeCost)
        (Sum.inr (.challenge, []))
    refine (hq1.bind (m := 0) fun chal => ?_).mono (by omega)
    rw [OracleComp.isCostBounded_map_iff]
    simpa using hfwdCost challengeCost (fun _ => rfl)
      (adv ⟨inp.secParam, inp.groupParameters, chal, inp.publicKey⟩)
  · have hq0 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) tweakEvalCost)
        (queryChallenge (F.elemLenBound inp.groupParameters)) 0 := by
      rw [queryChallenge, OracleComp.isCostBounded_map_iff]
      exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) tweakEvalCost)
        (Sum.inr (.challenge, []))).mono (by simp [tweakEvalCost])
    refine (hq0.bind (m := 0) fun chal => ?_).mono (by omega)
    rw [OracleComp.isCostBounded_map_iff]
    simpa using hfwdCost tweakEvalCost (fun _ => rfl)
      (adv ⟨inp.secParam, inp.groupParameters, chal, inp.publicKey⟩)
  · simp only [gapInvDHToOneMoreGapTDH, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨_, _, _, _, ⟨rfl, _⟩⟩
    simp

private theorem runWith_forwardGapDDHToTweakZero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {sk : ZMod (F.order d)} (hsk : sk ≠ 0) {α : Type} (prog : FunctionOracleComp Unit α)
    (st : State F d) :
    ProbOracleComp.runWith (oneMoreGapTDHOracle F d sk)
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (fun req : Unit × List Bool =>
            let q := ddhOracleQueryDecoder.decode req.2
            if encDDHOracleQuery q == req.2 then
              List.take 1 <$>
                ProbOracleComp.query (spec := fun _ : OneMoreGapTDHOp × List Bool => List Bool)
                  (.tweakDDH, encTweakDDHQuery ⟨0, q.target, q.base⟩)
            else
              pure (encBool false))) prog) st =
    (prog.run (fun req => pure (F.ddhFunctionOracle d sk req.2))).eval.map (·, st) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp [ProbOracleComp.runWith_pure, ProbOracleComp.run_pure]
  | query_bind q cont ih =>
    rcases q with m | ⟨_, req⟩
    · simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.run, ProbComp.eval_bind,
        ProbComp.eval_unifFin, PMF.bind_map, PMF.map_bind, Function.comp_def, ih]
    · by_cases hcan : (encDDHOracleQuery (ddhOracleQueryDecoder.decode req) == req) = true
      · have hddh : tweakDDHPred F d sk 0 (ddhOracleQueryDecoder.decode req).target
            (ddhOracleQueryDecoder.decode req).base =
            F.ddhOraclePred d sk (ddhOracleQueryDecoder.decode req).base
              (ddhOracleQueryDecoder.decode req).target := by
          simp [tweakDDHPred, hsk]
        have hlen : (encBool (F.ddhOraclePred d sk (ddhOracleQueryDecoder.decode req).base
            (ddhOracleQueryDecoder.decode req).target)).length = 1 := by
          simp [encBool]
        have hfo : F.ddhFunctionOracle d sk req =
            encBool (F.ddhOraclePred d sk (ddhOracleQueryDecoder.decode req).base
              (ddhOracleQueryDecoder.decode req).target) := by
          simp only [DecodablePrimeOrderGroupFamily.ddhFunctionOracle, hcan, Bool.true_and]
        simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler, hcan, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          oneMoreGapTDHOracle, tweakDDHQueryDecoder.decode_enc, beq_self_eq_true, Bool.true_and,
          Nat.cast_zero, hddh, List.take_of_length_le hlen.le, PMF.pure_map, PMF.pure_bind,
          Prod.map, id_eq, ProbOracleComp.run, ProbComp.eval_bind, ProbComp.eval_pure, hfo, ih]
      · have hcanF : (encDDHOracleQuery (ddhOracleQueryDecoder.decode req) == req) = false :=
          Bool.eq_false_iff.mpr hcan
        have hfo : F.ddhFunctionOracle d sk req = encBool false := by
          simp only [DecodablePrimeOrderGroupFamily.ddhFunctionOracle, hcanF, Bool.false_and]
        simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.sumHandler, hcanF, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
          ProbOracleComp.run, ProbComp.eval_bind, ProbComp.eval_pure, hfo, ih]

/-- **Converse exact embedding of `GapInvDH` into `OneMoreGapTDH`:** any `GapInvDH` adversary
achieves the exact same winning probability in `oneMoreGapTDHGame` via
`gapInvDHToOneMoreGapTDH`. -/
theorem gapInvDH_reduces_to_oneMoreGapTDH (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → PMF F.Desc) (adv : F.GapCDHAdversary) (κ : ℕ) :
    gapInvDHAdvantage F gen adv κ =
      oneMoreGapTDHAdvantage F gen (gapInvDHToOneMoreGapTDH F adv) κ := by
  refine congrArg Game.succProbability ?_
  simp only [gapInvDHGame, oneMoreGapTDHGame, gapInvDHExperiment, oneMoreGapTDHExperiment]
  refine congrArg (PMF.bind (gen κ)) (funext fun d =>
    congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun sk => ?_))
  by_cases hsk : sk = 0
  · subst hsk
    have hlhs :
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
          ((adv ⟨κ, d, F.encode d (u • F.generator d), F.encode d ((0 : ZMod (F.order d)) •
            F.generator d)⟩).run fun req =>
              pure (F.ddhFunctionOracle d 0 req.2)).eval.map fun guess =>
                decide ((0 : ZMod (F.order d)) ≠ 0 ∧
                  guess = F.encode d ((0 : ZMod (F.order d))⁻¹ • (u • F.generator d)))) =
        PMF.pure false := by
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun u _ => ?_).trans
        (PMF.bind_const _ _)
      rw [← PMF.bind_pure_comp]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ => ?_).trans
        (PMF.bind_const _ _)
      simp
    have hrhs :
        ((ProbOracleComp.runWith (oneMoreGapTDHOracle F d 0)
          (gapInvDHToOneMoreGapTDH F adv
            ⟨κ, d, F.encode d ((0 : ZMod (F.order d)) • F.generator d)⟩) {}).map fun (out, st) =>
          oneMoreGapTDHAccept F d 0 st out) = PMF.pure false := by
      rw [← PMF.bind_pure_comp]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨out, st⟩ hm => ?_).trans
        (PMF.bind_const _ _)
      have ht0 := (gapInvDHToOneMoreGapTDH_queryBounds F adv).2.2 κ d 0 out st hm
      simp [oneMoreGapTDHAccept, ht0]
    rw [hlhs, hrhs]
  · simp only [gapInvDHToOneMoreGapTDH, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      runWith_queryChallenge F d sk le_rfl, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, Prod.map, id_eq, List.nil_append]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d))ˣ)) (funext fun u => ?_)
    rw [runWith_forwardGapDDHToTweakZero F d hsk, PMF.map_comp]
    congr 1
    funext guess
    have hacc :
        oneMoreGapTDHAccept F d sk
            { challenges := [u • F.generator d], evalCount := fun _ => 0 }
            ⟨0, [⟨0, guess⟩]⟩ =
          decide (sk ≠ 0 ∧ guess = F.encode d (sk⁻¹ • (u • F.generator d))) := by
      rw [Bool.eq_iff_iff, oneMoreGapTDHAccept_eq_true_iff, decide_eq_true_eq]
      simp only [Nat.cast_zero, add_zero, List.mem_singleton, forall_eq,
        isValidSolution_eq_true_iff, List.getElem?_cons_zero, Option.some.injEq, exists_eq_left']
      constructor
      · rintro ⟨hsk', ⟨z, hdec, hmul⟩, _⟩
        refine ⟨hsk', ?_⟩
        have hz : z = sk⁻¹ • (u • F.generator d) := by
          simpa using (tweakDDH_iff_inv_smul (t := 0) (by simpa using hsk') _ z).mp
            (by simpa using hmul)
        rw [F.encode_eq_of_decode_eq_some hdec, hz]
      · rintro ⟨hsk', rfl⟩
        have hmul0 : (sk + 0) • (sk⁻¹ • (u • F.generator d)) = u • F.generator d := by
          rw [add_zero, smul_smul, mul_inv_cancel₀ hsk', one_smul]
        have hval : isValidSolution F d sk 0 [u • F.generator d]
            ⟨0, F.encode d (sk⁻¹ • (u • F.generator d))⟩ = true := by
          rw [isValidSolution_eq_true_iff]
          exact ⟨u • F.generator d, rfl, sk⁻¹ • (u • F.generator d), F.decode_encode d _, hmul0⟩
        refine ⟨hsk', ?_, ?_⟩
        · exact ⟨sk⁻¹ • (u • F.generator d), F.decode_encode d _, by simpa using hmul0⟩
        · simp [distinctValidIndices, hval]
    exact hacc.symm

/-- **Algebraic generator-rebasing equivalence between `GapInvDH` and `GapCDH`:** for any nonzero
secret key `sk ≠ 0` and exponent `u`, rebasing the generator to `g' := sk • F.generator d` with
exponents `a' := u * sk⁻¹` and `b' := sk⁻¹` maps the `GapInvDH` instance `(sk • g, u • g)` and
inversion target `sk⁻¹ • (u • g)` to the `GapCDH` instance `(a' • g', b' • g') = (u • g, g)` and
DH target `(a' * b') • g' = sk⁻¹ • (u • g)`, while the fixed-base DDH oracle `O_{b'}(U, V)`
coincides with `O_sk(V, U)`. -/
theorem invDH_eq_cdh_rebased {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {sk : ZMod (F.order d)} (hsk : sk ≠ 0) (u : ZMod (F.order d)) :
    let g := F.generator d
    let g' := sk • g
    let a' := u * sk⁻¹
    let b' := sk⁻¹
    a' • g' = u • g ∧
      b' • g' = g ∧
      (a' * b') • g' = sk⁻¹ • (u • g) ∧
      ∀ U V : F.Carrier d, V = b' • U ↔ U = sk • V := by
  refine ⟨?_, ?_, ?_, fun U V => ?_⟩
  · rw [smul_smul, mul_assoc, inv_mul_cancel₀ hsk, mul_one]
  · rw [smul_smul, inv_mul_cancel₀ hsk, one_smul]
  · rw [smul_smul, smul_smul, mul_assoc, mul_assoc, inv_mul_cancel₀ hsk, mul_one, mul_comm]
  · simpa [eq_comm] using (tweakDDH_iff_inv_smul (t := 0) (by simpa using hsk) U V).symm

end Cslib.Crypto.OneMoreGapTDH
