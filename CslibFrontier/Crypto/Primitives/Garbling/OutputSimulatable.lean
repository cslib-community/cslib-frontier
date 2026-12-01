/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.FoundationsAsymptotic
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-!
# Output-simulatable garbling and token-checked output decoding

This module formalizes output-simulatable garbling in the sense of Boneh and Shoup
[BonehShoup2023], version 0.6, §23.3.5, Definition 23.4 (p. 1028), together with the
token-checked output-decoding transform `Scheme.withTokenDecoding` after [BonehShoup2023], §23.3.4,
eq. `(23.12)` (p. 1023), and applies both to `PointPermute.scheme`.

A garbling scheme `G` is *output simulatable* (`Scheme.OutputSimulatable G`) when there exists a
uniform polynomial-time deterministic algorithm `reverse` on `(d, y)` such that for every `k > 0`,
every function `f`, every valid input `x`, and every `(F, e, d)` in the support of `G.garble k f`,
`G.evalGarbled F (G.encode e x) = reverse d (G.ev f x)`.

In contrast to unauthenticated bit-level decoding such as `PointPermute.decodeWord`—which only
checks `Y.length % d.length = 0` and recovers output bits from colour parities, allowing any
adversary to flip bits of `Y` and break authenticity with probability `1`
(`PointPermute.autAdvantage_flipForger`, `PointPermute.not_autSecure`) and failing output
simulatability (`PointPermute.not_outputSimulatable`)—token-checked decoding
(`Scheme.withTokenDecoding`) stores tags of the honest per-wire output token pairs `(tok₀, tok₁)`
in `decInfo` and accepts an output word `Y` only when every wire chunk tags uniquely to one of the
two expected wire tokens (`decode_withTokenDecoding_eq_some_iff`). With raw wire tokens
(`spec.tag = fun _ => id`, as in [BonehShoup2023], eq. `(23.12)`), `G.withTokenDecoding spec` is
output-simulatable unconditionally whenever `spec` is sound (`outputSimulatable_withTokenDecoding`).

## Main definitions

* `Cslib.Crypto.Garbling.Scheme.IsOutputReverser`, `Cslib.Crypto.Garbling.Scheme.OutputSimulatable`:
  output-simulatable garbling ([BonehShoup2023], §23.3.5, Definition 23.4, p. 1028).
* `Cslib.Crypto.Garbling.encTokenDecInfo`, `Cslib.Crypto.Garbling.tokenDecInfo`,
  `Cslib.Crypto.Garbling.tokenDecode`: encoding and verification for token-checked decoding.
* `Cslib.Crypto.Garbling.OutputTokenSpec`, `Cslib.Crypto.Garbling.OutputTokenSpec.Sound`,
  `Cslib.Crypto.Garbling.Scheme.withTokenDecoding`: token-checked output decoding transform.
* `Cslib.Crypto.Garbling.PointPermute.outputTokenSpec`: output token specification for
  `PointPermute.scheme`.
* `Cslib.Crypto.Garbling.PointPermute.flipForger`: strict-PPT bit-flipping `Aut` adversary against
  `PointPermute.scheme`.

## Main results

* `Cslib.Crypto.Garbling.decode_withTokenDecoding_eq_some_iff`,
  `Cslib.Crypto.Garbling.decode_withTokenDecoding_id_eq_some_iff`,
  `Cslib.Crypto.Garbling.decode_withTokenDecoding_forgery_witness`: exact acceptance
  characterization and forgery witness for `Scheme.withTokenDecoding`.
* `Cslib.Crypto.Garbling.Scheme.IsValid.withTokenDecoding`,
  `Cslib.Crypto.Garbling.Scheme.WellTyped.withTokenDecoding`,
  `Cslib.Crypto.Garbling.Scheme.IsEfficient.withTokenDecoding`,
  `Cslib.Crypto.Garbling.obvView_withTokenDecoding`: preservation of validity, well-typedness,
  efficiency, and oblivious views under `Scheme.withTokenDecoding`.
* `Cslib.Crypto.Garbling.outputSimulatable_withTokenDecoding`: raw token-checked decoding
  (`spec.tag = fun _ => id`) yields an output-simulatable garbling scheme.
* `Cslib.Crypto.Garbling.PointPermute.withTokenDecoding_outputSimulatable`,
  `Cslib.Crypto.Garbling.PointPermute.not_outputSimulatable`,
  `Cslib.Crypto.Garbling.PointPermute.autAdvantage_flipForger`,
  `Cslib.Crypto.Garbling.PointPermute.not_autSecure`,
  `Cslib.Crypto.Garbling.PointPermute.decode_withTokenDecoding_flip_eq_none`: `PointPermute.scheme`
  fails both output-simulatability and `AutSecure` (with advantage `1`), while equipping it with
  `PointPermute.outputTokenSpec` preserves validity, well-typedness, and efficiency, satisfies
  `OutputSimulatable`, and rejects flipped forgeries.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], §23.3.4, eq. `(23.12)` (p. 1023), and §23.3.5, Definition 23.4
  (p. 1028).
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling

open Turing.MultiTapeTM Probability
open scoped NNReal

/-! ## Output-simulatable garbling ([BonehShoup2023], §23.3.5, Definition 23.4) -/

/-- A deterministic algorithm `reverse` is an **output reverser** for a garbling scheme `G`
([BonehShoup2023], version 0.6, §23.3.5, Definition 23.4, p. 1028) when, for every security
parameter `k > 0`, every function `f`, every valid input `x` of length `G.inLen f`, and every
garbled triple `(F, e, d)` in the support of `G.garble k f`, evaluating the garbled function on the
encoded input recovers `reverse d (G.ev f x)`. -/
@[expose] def Scheme.IsOutputReverser {Fn : Type} (G : Scheme Fn)
    (reverse : List Bool → List Bool → List Bool) : Prop :=
  ∀ k, 0 < k → ∀ f x, x.length = G.inLen f →
    ∀ g ∈ (ProbComp.eval (G.garble k f)).support,
      G.evalGarbled g.fn (G.encode g.encInfo x) = reverse g.decInfo (G.ev f x)

/-- **Output-simulatable garbling** ([BonehShoup2023], version 0.6, §23.3.5, Definition 23.4,
p. 1028): there exists a uniform polynomial-time deterministic algorithm `reverse` on `(d, y)`
(encoded by `encPair encBits encBits`) satisfying `G.IsOutputReverser reverse`.

Deviations from [BonehShoup2023] match `Scheme.IsEfficient`: efficiency is uniform deterministic
polynomial time (`ComputableInPolyTime`), function descriptions are abstract `Fn`, and the
universal quantifier over the security parameter restricts to `0 < k` (matching `Scheme.IsValid`
and `Scheme.WellTyped`). -/
@[expose] def Scheme.OutputSimulatable {Fn : Type} (G : Scheme Fn) : Prop :=
  ∃ reverse : List Bool → List Bool → List Bool,
    ComputableInPolyTime (fun (d, y) => reverse d y) (encPair encBits encBits) encBits ∧
    G.IsOutputReverser reverse

/-! ## Token-checked output decoding (`withTokenDecoding`) -/

/-- Encoding of `(k, w, pairs)` stored inside `decInfo` by `Scheme.withTokenDecoding`:
`k` in unary (framed), `w` in unary (framed), then the list of `(t₀, t₁)` bit-string pairs
(each `t₀` framed, then `t₁`). -/
abbrev encTokenDecInfo : (ℕ × ℕ × List (List Bool × List Bool)) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList (encPair encBits encBits)))

/-- Specification of the two valid output-wire tokens `(tok₀, tok₁)` per output wire of a garbling
scheme `G`, together with a deterministic tag/hash function `tag` stored and verified in
`decInfo`. Setting `tag := fun _ => id` gives exact raw wire-token matching (as in
[BonehShoup2023], version 0.6, §23.3.4, eq. `(23.12)`, p. 1023). -/
structure OutputTokenSpec (Fn : Type) (G : Scheme Fn) where
  /-- Length of each output-wire token at security parameter `k` and function `f`. -/
  tokenLen : ℕ → Fn → ℕ
  /-- The ordered list of `(tok₀, tok₁)` pairs (one per output wire) for `(k, f, coins)`. -/
  tokens : ℕ → Fn → List Bool → List (List Bool × List Bool)
  /-- Deterministic tag/hash applied to output tokens in `decInfo` and `decode`. -/
  tag : ℕ → List Bool → List Bool := fun _ => id

/-- Strict partial decoder for `encTokenDecInfo`. -/
private def tokenDecInfoDecoder : PartialDecoder encTokenDecInfo :=
  .pair (.ofDecoder .unary) (.pair (.ofDecoder .unary)
    (.list (.pair (.ofDecoder .bits) (.ofDecoder .bits))))

/-- Encode `(k, w, taggedPairs)` into the `decInfo` word used by `Scheme.withTokenDecoding`. -/
@[expose] def tokenDecInfo (k w : ℕ) (taggedPairs : List (List Bool × List Bool)) : List Bool :=
  encTokenDecInfo (k, w, taggedPairs)

/-- Core token verification step on decoded `(k, w, taggedPairs)` and garbled output `Y`:
accepts `[]` iff `Y = []` when `taggedPairs = []`, and otherwise requires `0 < w`,
`Y.length = taggedPairs.length * w`, distinct per-wire tags `t₀ ≠ t₁`, and every wire chunk's
tag under `tag k` equal to `t₀` (bit `false`) or `t₁` (bit `true`). -/
private def tokenDecodeCheck (tag : ℕ → List Bool → List Bool) (k w : ℕ)
    (taggedPairs : List (List Bool × List Bool)) (Y : List Bool) : Option (List Bool) :=
  if taggedPairs.isEmpty then
    if Y.isEmpty then some [] else none
  else
    let rows := BitString.listRows taggedPairs.length w Y
    let paired := taggedPairs.zip rows
    if 0 < w ∧ Y.length = taggedPairs.length * w ∧
        paired.all (fun (p, row) => p.1 != p.2 && (tag k row == p.1 || tag k row == p.2)) then
      some (paired.map fun (p, row) => tag k row == p.2)
    else
      none

/-- Decode `Y` against token-checked `decInfo` using `tag`. -/
def tokenDecode (tag : ℕ → List Bool → List Bool) (d Y : List Bool) :
    Option (List Bool) :=
  match tokenDecInfoDecoder.decode d with
  | none => none
  | some (k, w, taggedPairs) => tokenDecodeCheck tag k w taggedPairs Y

private theorem tokenDecodeCheck_polyTime {tag : ℕ → List Bool → List Bool}
    (htag : ComputableInPolyTime (fun (k, tok) => tag k tok) (encPair encUnary encBits) encBits) :
    ComputableInPolyTime
      (fun (a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool) =>
        tokenDecodeCheck tag a.1.1 a.1.2.1 a.1.2.2 a.2)
      (encPair encTokenDecInfo encBits) (encOption encBits) := by
  let E := encPair encTokenDecInfo encBits
  have hk : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool => a.1.1) E encUnary := by
    fun_prop
  have hw : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool => a.1.2.1) E encUnary := by
    fun_prop
  have hpairs : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool => a.1.2.2) E
      (encList (encPair encBits encBits)) := by
    fun_prop
  have hY : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool => a.2) E encBits := by
    fun_prop
  have hrows : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        BitString.listRows a.1.2.2.length a.1.2.1 a.2) E (encList encBits) := by
    unfold BitString.listRows
    polytime
  have hpaired : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2))
      E (encList (encPair (encPair encBits encBits) encBits)) :=
    (ComputableInPolyTime.zip (encPair encBits encBits) encBits).comp (hpairs.prod hrows)
  have hcheck : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        (a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2)).all
          (fun p => p.1.1 != p.1.2 && (tag a.1.1 p.2 == p.1.1 || tag a.1.1 p.2 == p.1.2)))
      E encBool := by
    refine ComputableInPolyTime.allWith
      (par := fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool => a.1.1)
      (list := fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2))
      (test := fun x : ℕ × (List Bool × List Bool) × List Bool =>
        x.2.1.1 != x.2.1.2 && (tag x.1 x.2.2 == x.2.1.1 || tag x.1 x.2.2 == x.2.1.2))
      ?_ hk hpaired
    let ET := encPair encUnary (encPair (encPair encBits encBits) encBits)
    have hk' : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) × List Bool => x.1) ET encUnary := by fun_prop
    have hp1 : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) × List Bool => x.2.1.1) ET encBits := by fun_prop
    have hp2 : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) × List Bool => x.2.1.2) ET encBits := by fun_prop
    have hrow : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) × List Bool => x.2.2) ET encBits := by fun_prop
    have htg : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) × List Bool => tag x.1 x.2.2) ET encBits :=
      htag.comp (hk'.prod hrow)
    have hneq : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) × List Bool => x.2.1.1 != x.2.1.2) ET encBool := by
      convert ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hp1 hp2) using 1
      funext x
      by_cases h : x.2.1.1 = x.2.1.2 <;> simp [h]
    have hmatch : ComputableInPolyTime
        (fun x : ℕ × (List Bool × List Bool) × List Bool =>
          tag x.1 x.2.2 == x.2.1.1 || tag x.1 x.2.2 == x.2.1.2) ET encBool := by
      convert ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.decide_eq' htg hp1).prod
          (ComputableInPolyTime.decide_eq' htg hp2)) using 1
      funext x
      by_cases h1 : tag x.1 x.2.2 = x.2.1.1 <;> by_cases h2 : tag x.1 x.2.2 = x.2.1.2 <;>
        simp [h1, h2]
    exact ComputableInPolyTime.bool_and' hneq hmatch
  have hbits : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        (a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2)).map
          (fun p => tag a.1.1 p.2 == p.1.2))
      E encBits := by
    have hmap := ComputableInPolyTime.mapWithInput (encB := encBool)
      (list := fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2))
      (f := fun a p => tag a.1.1 p.2 == p.1.2) hpaired ?_
    · exact (bits_encList_polyTime encBool).2.comp hmap
    let EM := encPair E (encPair (encPair encBits encBits) encBits)
    have hka : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × List (List Bool × List Bool)) × List Bool) ×
          ((List Bool × List Bool) × List Bool) => q.1.1.1) EM encUnary := by fun_prop
    have hrow : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × List (List Bool × List Bool)) × List Bool) ×
          ((List Bool × List Bool) × List Bool) => q.2.2) EM encBits := by fun_prop
    have hp2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × List (List Bool × List Bool)) × List Bool) ×
          ((List Bool × List Bool) × List Bool) => q.2.1.2) EM encBits := by fun_prop
    convert ComputableInPolyTime.decide_eq' (htag.comp (hka.prod hrow)) hp2 using 1
    funext q
    by_cases he : tag q.1.1.1 q.2.2 = q.2.1.2 <;> simp [he]
  have hcond : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        decide (0 < a.1.2.1 ∧ a.2.length = a.1.2.2.length * a.1.2.1 ∧
          (a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2)).all
            (fun (p, row) => p.1 != p.2 && (tag a.1.1 row == p.1 || tag a.1.1 row == p.2))))
      E encBool := by
    refine ComputableInPolyTime.decide_and ?_ (ComputableInPolyTime.decide_and ?_ hcheck)
    · exact ComputableInPolyTime.unary_lt' (.const 0) hw
    · exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits_comp hY)
        (ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.length_list
          (encPair encBits encBits)).comp hpairs) hw)
  have hempty : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool => a.1.2.2.isEmpty)
      E encBool := by
    have h0 := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list (encPair encBits encBits)).comp hpairs) (.const 0)
    convert h0 using 1
    funext a
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq]
    exact List.length_eq_zero_iff.symm
  have hYempty : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool => a.2.isEmpty) E encBool := by
    have h0 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits_comp hY) (.const 0)
    convert h0 using 1
    funext a
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq]
    exact List.length_eq_zero_iff.symm
  have hbranch1 : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        if a.2.isEmpty then some ([] : List Bool) else none) E (encOption encBits) :=
    hYempty.ite (.const (some [])) (.const none)
  have hbranch2 : ComputableInPolyTime
      (fun a : (ℕ × ℕ × List (List Bool × List Bool)) × List Bool =>
        if 0 < a.1.2.1 ∧ a.2.length = a.1.2.2.length * a.1.2.1 ∧
            (a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2)).all
              (fun (p, row) => p.1 != p.2 && (tag a.1.1 row == p.1 || tag a.1.1 row == p.2)) then
          some ((a.1.2.2.zip (BitString.listRows a.1.2.2.length a.1.2.1 a.2)).map
            (fun (p, row) => tag a.1.1 row == p.2))
        else none) E (encOption encBits) := by
    convert hcond.ite ((ComputableInPolyTime.optionSome encBits).comp hbits) (.const none) using 1
    funext a
    simp only [Bool.decide_and, decide_eq_true_eq, Bool.and_eq_true, Function.comp_def]
  convert hempty.ite hbranch1 hbranch2 using 1
  funext a
  simp only [tokenDecodeCheck]

private theorem tokenDecInfoDecoder_fst_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => tokenDecInfoDecoder.decode p.1)
      (encPair encBits encBits) (encOption encTokenDecInfo) :=
  tokenDecInfoDecoder.computable.comp (ComputableInPolyTime.fst encBits encBits)

/-- `tokenDecode` is computable in polynomial time whenever `tag` is. -/
theorem tokenDecode_polyTime {tag : ℕ → List Bool → List Bool}
    (htag : ComputableInPolyTime (fun (k, tok) => tag k tok) (encPair encUnary encBits) encBits) :
    ComputableInPolyTime (fun (d, Y) => tokenDecode tag d Y) (encPair encBits encBits)
      (encOption encBits) := by
  have hmatch : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × ℕ × List (List Bool × List Bool)) =>
        tokenDecodeCheck tag p.2.1 p.2.2.1 p.2.2.2 p.1.2)
      (encPair (encPair encBits encBits) encTokenDecInfo) (encOption encBits) :=
    (tokenDecodeCheck_polyTime htag).comp
      ((ComputableInPolyTime.snd (encPair encBits encBits) encTokenDecInfo).prod
        ((ComputableInPolyTime.snd encBits encBits).comp
          (ComputableInPolyTime.fst (encPair encBits encBits) encTokenDecInfo)))
  convert ComputableInPolyTime.optionElimWithInput
    (body := fun (p : List Bool × List Bool) (dec : ℕ × ℕ × List (List Bool × List Bool)) =>
      tokenDecodeCheck tag dec.1 dec.2.1 dec.2.2 p.2)
    tokenDecInfoDecoder_fst_polyTime (.const none) hmatch using 1
  funext p
  simp only [tokenDecode]
  cases tokenDecInfoDecoder.decode p.1 <;> rfl

/-- Deterministic output reverser for raw-token decoding (`spec.tag = fun _ => id`): decodes the
wire-token pairs `(tok₀, tok₁)` from `d` and concatenates the `y`-selected tokens. -/
private def tokenReverse (d y : List Bool) : List Bool :=
  match tokenDecInfoDecoder.decode d with
  | none => []
  | some (_, _, pairs) => (pairs.zip y).flatMap fun (p, b) => if b then p.2 else p.1

private theorem tokenReverse_polyTime :
    ComputableInPolyTime (fun (d, y) => tokenReverse d y) (encPair encBits encBits) encBits := by
  let E := encPair (encPair encBits encBits) encTokenDecInfo
  have hpairs : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × ℕ × List (List Bool × List Bool)) => p.2.2.2)
      E (encList (encPair encBits encBits)) := by fun_prop
  have hy : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × ℕ × List (List Bool × List Bool)) => p.1.2)
      E (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (by fun_prop)
  have hzip : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × ℕ × List (List Bool × List Bool)) =>
        p.2.2.2.zip p.1.2)
      E (encList (encPair (encPair encBits encBits) encBool)) :=
    (ComputableInPolyTime.zip (encPair encBits encBits) encBool).comp (hpairs.prod hy)
  have hsel : ComputableInPolyTime
      (fun x : (List Bool × List Bool) × Bool => if x.2 then x.1.2 else x.1.1)
      (encPair (encPair encBits encBits) encBool) encBits :=
    (ComputableInPolyTime.snd (encPair encBits encBits) encBool).ite (by fun_prop) (by fun_prop)
  have hmatch : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × ℕ × List (List Bool × List Bool)) =>
        (p.2.2.2.zip p.1.2).flatMap fun (q, b) => if b then q.2 else q.1)
      E encBits := by
    convert ComputableInPolyTime.bitsFlatten ((ComputableInPolyTime.map hsel).comp hzip) using 1
    funext p
    exact List.flatMap_def.symm
  convert ComputableInPolyTime.optionElimWithInput
    (body := fun (p : List Bool × List Bool) (dec : ℕ × ℕ × List (List Bool × List Bool)) =>
      (dec.2.2.zip p.2).flatMap fun (q, b) => if b then q.2 else q.1)
    tokenDecInfoDecoder_fst_polyTime (.const []) hmatch using 1
  funext p
  simp only [tokenReverse]
  cases tokenDecInfoDecoder.decode p.1 <;> rfl

/-- Replace a garbling scheme's decoding algorithm with token-checked output decoding: `fn`,
`encInfo`, `encode`, and `evalGarbled` are unchanged, while `decInfo` stores the tagged per-wire
output token pairs and `decode` accepts only words whose wire chunks match those tags. -/
@[expose] def Scheme.withTokenDecoding {Fn : Type} (G : Scheme Fn)
    (spec : OutputTokenSpec Fn G) : Scheme Fn where
  inLen := G.inLen
  outLen := G.outLen
  size := G.size
  ev := G.ev
  coinLen := G.coinLen
  gb k f coins :=
    let g := G.gb k f coins
    ⟨g.fn, g.encInfo,
      tokenDecInfo k (spec.tokenLen k f)
        ((spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2))⟩
  encode := G.encode
  evalGarbled := G.evalGarbled
  decode := tokenDecode spec.tag

/-- Replacing `decode` via `withTokenDecoding` leaves the oblivious view `(F, X)` unchanged. -/
theorem obvView_withTokenDecoding {Fn : Type} (G : Scheme Fn) (spec : OutputTokenSpec Fn G)
    (k : ℕ) (q : Query Fn) :
    (G.withTokenDecoding spec).obvView k q = G.obvView k q := by
  simp [Scheme.obvView, Scheme.garble, Scheme.withTokenDecoding, Scheme.coins]

/-- Replacing `decode` via `withTokenDecoding` preserves every `obv.sim` advantage identically. -/
theorem obvSimAdvantage_withTokenDecoding {Fn Λ σ : Type} (G : Scheme Fn)
    (spec : OutputTokenSpec Fn G) (Φ : SideInfo Fn Λ) (k : ℕ) (S : ObvSimulator Λ)
    (B : ObvSimAdversary Fn σ) :
    obvSimAdvantage (G.withTokenDecoding spec) Φ k S B = obvSimAdvantage G Φ k S B := by
  simp only [obvSimAdvantage, obvSimExperiment, obvView_withTokenDecoding]
  rfl

/-- Replacing `decode` via `withTokenDecoding` preserves every `obv.ind` advantage identically. -/
theorem obvIndAdvantage_withTokenDecoding {Fn Λ σ : Type} [DecidableEq Λ] (G : Scheme Fn)
    (spec : OutputTokenSpec Fn G) (Φ : SideInfo Fn Λ) (k : ℕ) (A : ObvIndAdversary Fn σ) :
    obvIndAdvantage (G.withTokenDecoding spec) Φ k A = obvIndAdvantage G Φ k A := by
  simp only [obvIndAdvantage, obvIndExperiment, obvIndValid, obvView_withTokenDecoding]
  rfl

/-- Structural soundness conditions on an `OutputTokenSpec` (for `0 < k`, matching `Scheme.IsValid`
and `Scheme.WellTyped`) ensuring that `G.withTokenDecoding spec` satisfies `IsValid` and
`WellTyped`. -/
structure OutputTokenSpec.Sound {Fn : Type} (G : Scheme Fn) (spec : OutputTokenSpec Fn G) : Prop
    where
  /-- Number of output token pairs equals `G.outLen f`. -/
  length_tokens : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f) →
    (spec.tokens k f coins).length = G.outLen f
  /-- Output token width is positive whenever `G.outLen f > 0`. -/
  tokenLen_pos : ∀ k, 0 < k → ∀ f, 0 < G.outLen f → 0 < spec.tokenLen k f
  /-- Every output token pair has both tokens of length `spec.tokenLen k f`. -/
  token_lengths : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f) →
    ∀ p ∈ spec.tokens k f coins, p.1.length = spec.tokenLen k f ∧ p.2.length = spec.tokenLen k f
  /-- Tagged tokens for `false` and `true` are distinct on every output wire. -/
  tag_distinct : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f) →
    ∀ p ∈ spec.tokens k f coins, spec.tag k p.1 ≠ spec.tag k p.2
  /-- Evaluation of an honestly garbled circuit yields the exact active output tokens. -/
  eval_eq_activeTokens : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f) →
    ∀ x, x.length = G.inLen f →
      G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x) =
        ((spec.tokens k f coins).zip (G.ev f x)).flatMap
          (fun (p, b) => if b then p.2 else p.1)
  /-- The encoded tagged pairs depend in length only on `k` and the scheme shape. -/
  decInfo_length_eq : ∀ k, 0 < k → ∀ f f' coins coins',
    G.inLen f = G.inLen f' → G.outLen f = G.outLen f' → G.size f = G.size f' →
    coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f) →
    coins'.length = G.coinLen k (G.inLen f') (G.outLen f') (G.size f') →
    (tokenDecInfo k (spec.tokenLen k f)
        ((spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2))).length =
      (tokenDecInfo k (spec.tokenLen k f')
        ((spec.tokens k f' coins').map fun p => (spec.tag k p.1, spec.tag k p.2))).length
  /-- `tokenLen` and `tokens` depend only on `(k, coins)` and the scheme shape. -/
  nonDegenerate : ∀ k, 0 < k → ∀ f f' coins,
    G.inLen f = G.inLen f' → G.outLen f = G.outLen f' → G.size f = G.size f' →
    coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f) →
    spec.tokenLen k f = spec.tokenLen k f' ∧ spec.tokens k f coins = spec.tokens k f' coins

private theorem zip_tokens_flatMap_eq_flatten {m w : ℕ}
    (toks : List (List Bool × List Bool)) (bits : List Bool)
    (htoks : toks.length = m) (hbits : bits.length = m)
    (hlen : ∀ p ∈ toks, p.1.length = w ∧ p.2.length = w) :
    (toks.zip bits).flatMap (fun (p, b) => if b then p.2 else p.1) =
      (List.ofFn fun o : Fin m =>
        let p := toks.getD o ([], [])
        if bits.getD o false then p.2 else p.1).flatten ∧
    ((toks.zip bits).flatMap (fun (p, b) => if b then p.2 else p.1)).length = m * w := by
  let exp := List.ofFn fun o : Fin m =>
    let p := toks.getD o ([], [])
    if bits.getD o false then p.2 else p.1
  have hexp_flat : (toks.zip bits).flatMap (fun (p, b) => if b then p.2 else p.1) =
      exp.flatten := by
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [exp, htoks, hbits]
    · intro i hi1 hi2
      have hi_m : i < m := by simpa [exp] using hi2
      simp only [List.getElem_map, List.getElem_zip, exp, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < toks.length),
        List.getElem?_eq_getElem (by omega : i < bits.length), Option.getD_some]
  have hexp_len : ∀ v ∈ exp, v.length = w := by
    intro v hv
    obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hv
    have ho : (o : ℕ) < toks.length := by omega
    have hmem : toks.getD o ([], []) ∈ toks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
      exact List.getElem_mem ho
    have hp := hlen _ hmem
    simp only [List.getD_eq_getElem?_getD] at hp
    cases hbit : bits.getD o false
    · exact hp.1
    · exact hp.2
  refine ⟨hexp_flat, ?_⟩
  rw [hexp_flat, List.length_flatten]
  have hmap : exp.map List.length = List.replicate m w := by
    apply List.ext_getElem (by simp [exp])
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_replicate]
    exact hexp_len _ (List.getElem_mem (by simpa using hi1))
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Exact acceptance characterization of `withTokenDecoding` for a sound token specification:
`decode` returns `some y` iff `y` has length `m = G.outLen f`, `Y` has length `m * w`, and on every
wire `o < m` the tag of chunk `o` equals the tag of the `y[o]`-token. -/
theorem decode_withTokenDecoding_eq_some_iff {Fn : Type} {G : Scheme Fn}
    {spec : OutputTokenSpec Fn G} (hs : spec.Sound) {k : ℕ} (hk : 0 < k) {f : Fn}
    {coins : List Bool}
    (hc : coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f))
    (Y y : List Bool) :
    (G.withTokenDecoding spec).decode ((G.withTokenDecoding spec).gb k f coins).decInfo Y =
        some y ↔
      y.length = G.outLen f ∧
        (G.outLen f = 0 → Y = []) ∧
        (0 < G.outLen f → Y.length = G.outLen f * spec.tokenLen k f ∧
          ∀ o : Fin (G.outLen f),
            let p := (spec.tokens k f coins).getD o ([], [])
            let row := BitString.listRow (spec.tokenLen k f) o Y
            spec.tag k row = spec.tag k (if y.getD o false then p.2 else p.1)) := by
  let tagged := (spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2)
  have hlen : tagged.length = G.outLen f := by
    simp [tagged, hs.length_tokens k hk f coins hc]
  have hdec : (G.withTokenDecoding spec).decode
      ((G.withTokenDecoding spec).gb k f coins).decInfo Y =
      tokenDecodeCheck spec.tag k (spec.tokenLen k f) tagged Y := by
    simp only [Scheme.withTokenDecoding, tokenDecode, tokenDecInfo, tagged]
    rw [PartialDecoder.decode_enc tokenDecInfoDecoder]
  rw [hdec, tokenDecodeCheck]
  by_cases hm : G.outLen f = 0
  · have hempty : tagged.isEmpty = true := by
      rw [List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, hlen, hm]
    simp only [hempty, ↓reduceIte, hm, forall_const, Nat.lt_irrefl, IsEmpty.forall_iff,
      and_true]
    by_cases hY : Y.isEmpty
    · have hYnil : Y = [] := List.isEmpty_iff.mp hY
      simp [hYnil, eq_comm]
    · have hYne : Y ≠ [] := fun h => hY (by simp [h])
      simp [hY, hYne]
  · have hmpos : 0 < G.outLen f := Nat.pos_of_ne_zero hm
    have hwpos : 0 < spec.tokenLen k f := hs.tokenLen_pos k hk f hmpos
    have hempty : tagged.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, hlen]
      exact hm
    simp only [hempty, Bool.false_eq_true, ↓reduceIte, hm, IsEmpty.forall_iff, hmpos, forall_const,
      true_and, hlen, hwpos]
    have hdistinct : ∀ i : Fin (G.outLen f),
        (tagged.getD i ([], [])).1 ≠ (tagged.getD i ([], [])).2 := by
      intro i
      have hi : (i : ℕ) < (spec.tokens k f coins).length := by
        rw [hs.length_tokens k hk f coins hc]; exact i.isLt
      have hmem : (spec.tokens k f coins)[i.val]'hi ∈ spec.tokens k f coins := List.getElem_mem hi
      have hneq := hs.tag_distinct k hk f coins hc _ hmem
      simpa [tagged, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi] using hneq
    have hget : ∀ (i : ℕ)
        (hi : i < (tagged.zip (BitString.listRows (G.outLen f) (spec.tokenLen k f) Y)).length),
        (tagged.zip (BitString.listRows (G.outLen f) (spec.tokenLen k f) Y))[i]'hi =
          (tagged.getD i ([], []), BitString.listRow (spec.tokenLen k f) i Y) := by
      intro i hi
      have hi' : i < tagged.length := by
        simp only [List.length_zip, BitString.length_listRows, hlen, min_self] at hi
        omega
      rw [List.getElem_zip]
      refine Prod.ext ?_ ?_
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      · simp [BitString.listRows, List.getElem_map, List.getElem_range]
    have htagget : ∀ i : Fin (G.outLen f),
        tagged.getD i ([], []) =
          (spec.tag k ((spec.tokens k f coins).getD i ([], [])).1,
           spec.tag k ((spec.tokens k f coins).getD i ([], [])).2) := by
      intro i
      have hi : i.val < (spec.tokens k f coins).length := by
        rw [hs.length_tokens k hk f coins hc]; exact i.isLt
      simp [tagged, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    constructor
    · intro h
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨hYlen, hall⟩, rfl⟩ := h
      refine ⟨by simp [hlen], hYlen, fun o => ?_⟩
      have ho_zip :
          o.val < (tagged.zip (BitString.listRows (G.outLen f) (spec.tokenLen k f) Y)).length := by
        simp [hlen, BitString.length_listRows, o.isLt]
      have hall'' := List.all_eq_true.mp hall _ (List.getElem_mem ho_zip)
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hall''
      rw [hget o.val ho_zip] at hall''
      obtain ⟨hne, hor⟩ := hall''
      have hyget : (((tagged.zip (BitString.listRows (G.outLen f) (spec.tokenLen k f) Y)).map
          fun (p, row) => spec.tag k row == p.2).getD o false) =
          (spec.tag k (BitString.listRow (spec.tokenLen k f) o Y) ==
            (tagged.getD o ([], [])).2) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ho_zip,
          hget o.val ho_zip]
        rfl
      rw [hyget, htagget o]
      rcases hor with h0 | h1
      · have hf : (spec.tag k (BitString.listRow (spec.tokenLen k f) o Y) ==
            (tagged.getD o ([], [])).2) = false := by
          rw [h0, beq_eq_false_iff_ne]
          exact hne
        rw [htagget o] at hf h0
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact h0
      · have ht : (spec.tag k (BitString.listRow (spec.tokenLen k f) o Y) ==
            (tagged.getD o ([], [])).2) = true := by
          rw [h1, beq_self_eq_true]
        rw [htagget o] at ht h1
        simp only [ht, ↓reduceIte]
        exact h1
    · rintro ⟨hylen, hYlen, hrow⟩
      have hall : (tagged.zip (BitString.listRows (G.outLen f) (spec.tokenLen k f) Y)).all
          (fun x => x.1.1 != x.1.2 &&
            (spec.tag k x.2 == x.1.1 || spec.tag k x.2 == x.1.2)) = true := by
        rw [List.all_eq_true]
        intro ⟨p, row⟩ hmem
        obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.mp hmem
        rw [← hp, hget i hi]
        have hi' : i < G.outLen f := by
          simp only [List.length_zip, BitString.length_listRows, hlen, min_self] at hi
          exact hi
        have hne := hdistinct ⟨i, hi'⟩
        have hri := hrow ⟨i, hi'⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq]
        refine ⟨hne, ?_⟩
        rw [htagget ⟨i, hi'⟩]
        cases hyi : y.getD i false <;> simp only [hyi, Bool.false_eq_true, ↓reduceIte] at hri
        · exact Or.inl hri
        · exact Or.inr hri
      simp only [hYlen, hall, and_self, ↓reduceIte]
      congr 1
      apply List.ext_getElem
      · simp [hlen, BitString.length_listRows, hylen]
      · intro i hi1 hi2
        have hi' : i < G.outLen f := by simpa [hylen] using hi2
        have hri := hrow ⟨i, hi'⟩
        simp only [List.getElem_map, List.getElem_zip, BitString.listRows, List.getElem_range]
        have htag_eq : tagged[i]'(by omega) = tagged.getD i ([], []) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < tagged.length)]
        rw [htag_eq, htagget ⟨i, hi'⟩]
        have hyget : y[i]'hi2 = y.getD i false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        rw [hyget]
        have hne := hdistinct ⟨i, hi'⟩
        rw [htagget ⟨i, hi'⟩] at hne
        cases hyi : y.getD i false <;> simp only [hyi, Bool.false_eq_true, ↓reduceIte] at hri
        · simp only [hri, beq_eq_false_iff_ne]
          exact hne
        · simp [hri]

/-- Concatenating the `y`-selected output wire tokens decodes to `some y` under
`withTokenDecoding` whenever `y.length = G.outLen f`. -/
private theorem decode_withTokenDecoding_activeTokens {Fn : Type} {G : Scheme Fn}
    {spec : OutputTokenSpec Fn G} (hs : spec.Sound) {k : ℕ} (hk : 0 < k) {f : Fn}
    {coins y : List Bool}
    (hc : coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f))
    (hylen : y.length = G.outLen f) :
    (G.withTokenDecoding spec).decode ((G.withTokenDecoding spec).gb k f coins).decInfo
      (((spec.tokens k f coins).zip y).flatMap fun (p, b) => if b then p.2 else p.1) =
      some y := by
  rw [decode_withTokenDecoding_eq_some_iff hs hk hc]
  refine ⟨hylen, ?_, ?_⟩
  · intro hm
    have hnil : spec.tokens k f coins = [] :=
      List.eq_nil_iff_length_eq_zero.mpr ((hs.length_tokens k hk f coins hc).trans hm)
    simp [hnil]
  · intro _
    obtain ⟨hflat, hlen⟩ := zip_tokens_flatMap_eq_flatten (spec.tokens k f coins) y
      (hs.length_tokens k hk f coins hc) hylen (hs.token_lengths k hk f coins hc)
    refine ⟨hlen, fun o => ?_⟩
    rw [hflat]
    have hexp_len : ∀ o' : Fin (G.outLen f),
        (let p := (spec.tokens k f coins).getD o' ([], [])
         if y.getD o' false then p.2 else p.1).length = spec.tokenLen k f := by
      intro o'
      have ho : (o' : ℕ) < (spec.tokens k f coins).length := by
        rw [hs.length_tokens k hk f coins hc]; exact o'.isLt
      have hmem : (spec.tokens k f coins).getD o' ([], []) ∈ spec.tokens k f coins := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
        exact List.getElem_mem ho
      have hp := hs.token_lengths k hk f coins hc _ hmem
      simp only [List.getD_eq_getElem?_getD] at hp
      cases hbit : y.getD o' false
      · exact hp.1
      · exact hp.2
    exact congrArg (spec.tag k) (BitString.listRow_flatten_ofFn _ hexp_len o)

/-- Exact raw-token acceptance characterization when `spec.tag := fun _ => id`: `decode` returns
`some y` iff `y.length = G.outLen f` and `Y` is the exact concatenation of the `y`-indexed wire
tokens. -/
theorem decode_withTokenDecoding_id_eq_some_iff {Fn : Type} {G : Scheme Fn}
    {spec : OutputTokenSpec Fn G} (htag : spec.tag = fun _ => id) (hs : spec.Sound)
    {k : ℕ} (hk : 0 < k) {f : Fn} {coins : List Bool}
    (hc : coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f))
    (Y y : List Bool) :
    (G.withTokenDecoding spec).decode ((G.withTokenDecoding spec).gb k f coins).decInfo Y =
        some y ↔
      y.length = G.outLen f ∧
        Y = ((spec.tokens k f coins).zip y).flatMap (fun (p, b) => if b then p.2 else p.1) := by
  constructor
  · intro h
    rw [decode_withTokenDecoding_eq_some_iff hs hk hc Y y] at h
    simp only [htag, id_eq] at h
    obtain ⟨hylen, h0, hpos⟩ := h
    refine ⟨hylen, ?_⟩
    by_cases hm : G.outLen f = 0
    · rw [h0 hm]
      have hnil : spec.tokens k f coins = [] :=
        List.eq_nil_iff_length_eq_zero.mpr ((hs.length_tokens k hk f coins hc).trans hm)
      simp [hnil]
    · have hmpos : 0 < G.outLen f := Nat.pos_of_ne_zero hm
      obtain ⟨hYlen, hrow⟩ := hpos hmpos
      obtain ⟨hflat, _⟩ := zip_tokens_flatMap_eq_flatten (spec.tokens k f coins) y
        (hs.length_tokens k hk f coins hc) hylen (hs.token_lengths k hk f coins hc)
      rw [hflat, ← BitString.flatten_listRows_of_length hYlen]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi_m : i < G.outLen f := by simpa using hi2
      simpa [BitString.listRows] using hrow ⟨i, hi_m⟩
  · rintro ⟨hylen, rfl⟩
    exact decode_withTokenDecoding_activeTokens hs hk hc hylen

/-- A valid, well-typed scheme equipped with a sound `OutputTokenSpec` remains valid under
`withTokenDecoding`. -/
theorem Scheme.IsValid.withTokenDecoding {Fn : Type} {G : Scheme Fn}
    {spec : OutputTokenSpec Fn G} (hv : G.IsValid) (hwt : G.WellTyped) (hs : spec.Sound) :
    (G.withTokenDecoding spec).IsValid where
  length k hk f f' hshape g hg g' hg' := by
    obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
    obtain ⟨coins', hc', rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg'
    have hgb := hv.length k hk f f' hshape (G.gb k f coins)
      (G.mem_support_eval_garble_iff.mpr ⟨coins, hc, rfl⟩)
      (G.gb k f' coins')
      (G.mem_support_eval_garble_iff.mpr ⟨coins', hc', rfl⟩)
    obtain ⟨hfn, henc, -⟩ := hgb
    obtain ⟨hn, hm, hq⟩ := hshape
    exact ⟨hfn, henc, hs.decInfo_length_eq k hk f f' coins coins' hn hm hq hc hc'⟩
  nonDegenerate k hk f f' hshape coins hc := by
    have hnd := hv.nonDegenerate k hk f f' hshape coins hc
    obtain ⟨hn, hm, hq⟩ := hshape
    obtain ⟨hw, htoks⟩ := hs.nonDegenerate k hk f f' coins hn hm hq hc
    refine ⟨hnd.1, ?_⟩
    simp only [Scheme.withTokenDecoding, hw, htoks]
  correct k hk f x hx g hg := by
    obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
    change (G.withTokenDecoding spec).decode
      ((G.withTokenDecoding spec).gb k f coins).decInfo
      (G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x)) = some (G.ev f x)
    rw [hs.eval_eq_activeTokens k hk f coins hc x hx]
    exact decode_withTokenDecoding_activeTokens hs hk hc (hwt.1 f x hx)

/-- Replacing `decode` via `withTokenDecoding` preserves `WellTyped` when `spec` is sound. -/
theorem Scheme.WellTyped.withTokenDecoding {Fn : Type} {G : Scheme Fn}
    {spec : OutputTokenSpec Fn G} (hwt : G.WellTyped) (hs : spec.Sound) :
    (G.withTokenDecoding spec).WellTyped :=
  ⟨hwt.1, fun k hk f g hg Y y hy => by
    obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
    exact ((decode_withTokenDecoding_eq_some_iff hs hk hc Y y).mp hy).1⟩

/-- Replacing `decode` via `withTokenDecoding` preserves `Scheme.IsEfficient` whenever
`spec.tokenLen`, `spec.tokens`, and `spec.tag` are computable in polynomial time. -/
theorem Scheme.IsEfficient.withTokenDecoding {Fn : Type} {G : Scheme Fn}
    {encFn : Fn ↪ List Bool} {spec : OutputTokenSpec Fn G}
    (heff : G.IsEfficient encFn)
    (htlen : ComputableInPolyTime (fun (k, f) => spec.tokenLen k f) (encPair encUnary encFn)
      encUnary)
    (htoks : ComputableInPolyTime (fun (k, f, coins) => spec.tokens k f coins)
      (encPair encUnary (encPair encFn encBits)) (encList (encPair encBits encBits)))
    (htag : ComputableInPolyTime (fun (k, tok) => spec.tag k tok) (encPair encUnary encBits)
      encBits) :
    (G.withTokenDecoding spec).IsEfficient encFn where
  inLen := heff.inLen
  outLen := heff.outLen
  coins := heff.coins
  gb := by
    let E := encPair encUnary (encPair encFn encBits)
    have hk : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => p.1) E encUnary := by fun_prop
    have hf : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => p.2.1) E encFn := by fun_prop
    have hgb0 : ComputableInPolyTime (fun (k, f, coins) => G.gb k f coins) E Scheme.encGarbled :=
      heff.gb
    have hfn : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => (G.gb p.1 p.2.1 p.2.2).fn)
        E encBits :=
      Scheme.encGarbled_fn_polyTime hgb0
    have henc : ComputableInPolyTime
        (fun p : ℕ × Fn × List Bool => (G.gb p.1 p.2.1 p.2.2).encInfo) E encBits :=
      Scheme.encGarbled_encInfo_polyTime hgb0
    have hmapped : ComputableInPolyTime
        (fun a : ℕ × Fn × List Bool =>
          (spec.tokens a.1 a.2.1 a.2.2).map fun p => (spec.tag a.1 p.1, spec.tag a.1 p.2))
        E (encList (encPair encBits encBits)) := by
      refine ComputableInPolyTime.mapWithInput htoks ?_
      let EM := encPair E (encPair encBits encBits)
      have hka : ComputableInPolyTime (fun q : (ℕ × Fn × List Bool) × List Bool × List Bool =>
          q.1.1) EM encUnary := by fun_prop
      have hp1 : ComputableInPolyTime (fun q : (ℕ × Fn × List Bool) × List Bool × List Bool =>
          q.2.1) EM encBits := by fun_prop
      have hp2 : ComputableInPolyTime (fun q : (ℕ × Fn × List Bool) × List Bool × List Bool =>
          q.2.2) EM encBits := by fun_prop
      exact (htag.comp (hka.prod hp1)).prod (htag.comp (hka.prod hp2))
    have hdecInfo : ComputableInPolyTime
        (fun a : ℕ × Fn × List Bool =>
          tokenDecInfo a.1 (spec.tokenLen a.1 a.2.1)
            ((spec.tokens a.1 a.2.1 a.2.2).map fun p => (spec.tag a.1 p.1, spec.tag a.1 p.2)))
        E encBits := by
      have htri := hk.prod ((htlen.comp (hk.prod hf)).prod hmapped)
      exact htri.of_enc_eq fun _ => rfl
    have hpack := Scheme.encGarbled_mk_polyTime hfn henc hdecInfo
    have heq : (fun a : ℕ × Fn × List Bool => (⟨(G.gb a.1 a.2.1 a.2.2).fn,
        (G.gb a.1 a.2.1 a.2.2).encInfo,
        tokenDecInfo a.1 (spec.tokenLen a.1 a.2.1)
          ((spec.tokens a.1 a.2.1 a.2.2).map fun p => (spec.tag a.1 p.1, spec.tag a.1 p.2))⟩ :
          Scheme.Garbled)) =
        fun (k, f, coins) => (G.withTokenDecoding spec).gb k f coins := by
      funext ⟨k, f, coins⟩
      rfl
    exact heq ▸ hpack
  encode := heff.encode
  evalGarbled := heff.evalGarbled
  decode := tokenDecode_polyTime htag
  ev := heff.ev

/-- Any successful decoding forgery `Y' ≠ Ev(F, X)` against `G.withTokenDecoding spec` must
produce a wire chunk `Y'_o` differing from the honest wire token `(Ev(F, X))_o` whose tag under
`spec.tag k` equals `spec.tag k tok₀_o` or `spec.tag k tok₁_o`. In particular, for exact token
matching (`spec.tag = fun _ => id`), `Y'_o` must equal the inactive wire token. -/
theorem decode_withTokenDecoding_forgery_witness {Fn : Type} {G : Scheme Fn}
    {spec : OutputTokenSpec Fn G} (hwt : G.WellTyped) (hs : spec.Sound)
    {k : ℕ} (hk : 0 < k) {f : Fn} {coins x Y' y' : List Bool}
    (hc : coins.length = G.coinLen k (G.inLen f) (G.outLen f) (G.size f))
    (hx : x.length = G.inLen f)
    (hne : Y' ≠ G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x))
    (hdec : (G.withTokenDecoding spec).decode
      ((G.withTokenDecoding spec).gb k f coins).decInfo Y' = some y') :
    ∃ o : Fin (G.outLen f),
      let p := (spec.tokens k f coins).getD o ([], [])
      let row := BitString.listRow (spec.tokenLen k f) o Y'
      row ≠ (if (G.ev f x).getD o false then p.2 else p.1) ∧
        (spec.tag k row = spec.tag k p.1 ∨ spec.tag k row = spec.tag k p.2) := by
  obtain ⟨_, h0, hpos⟩ := (decode_withTokenDecoding_eq_some_iff hs hk hc Y' y').mp hdec
  by_cases hm : G.outLen f = 0
  · exfalso
    have hev := hs.eval_eq_activeTokens k hk f coins hc x hx
    have hnil : spec.tokens k f coins = [] :=
      List.eq_nil_iff_length_eq_zero.mpr ((hs.length_tokens k hk f coins hc).trans hm)
    rw [h0 hm, hev, hnil, List.zip_nil_left, List.flatMap_nil] at hne
    exact hne rfl
  · have hmpos : 0 < G.outLen f := Nat.pos_of_ne_zero hm
    obtain ⟨hY'len, hrow⟩ := hpos hmpos
    have hlen_ev : (G.ev f x).length = G.outLen f := hwt.1 f x hx
    obtain ⟨hflat, _⟩ := zip_tokens_flatMap_eq_flatten (spec.tokens k f coins) (G.ev f x)
      (hs.length_tokens k hk f coins hc) hlen_ev (hs.token_lengths k hk f coins hc)
    have hY_eq := (hs.eval_eq_activeTokens k hk f coins hc x hx).trans hflat
    have hdiff : ∃ o : Fin (G.outLen f),
        BitString.listRow (spec.tokenLen k f) o Y' ≠
          (let p := (spec.tokens k f coins).getD o ([], [])
           if (G.ev f x).getD o false then p.2 else p.1) := by
      by_contra hall
      push Not at hall
      apply hne
      rw [hY_eq, ← BitString.flatten_listRows_of_length hY'len]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi_m : i < G.outLen f := by simpa using hi2
      simpa [BitString.listRows] using hall ⟨i, hi_m⟩
    obtain ⟨o, ho⟩ := hdiff
    refine ⟨o, ho, ?_⟩
    have hro := hrow o
    cases hyo : y'.getD o false <;> simp only [hyo, Bool.false_eq_true, ↓reduceIte] at hro
    · exact Or.inl hro
    · exact Or.inr hro

/-- Raw token-checked decoding (`spec.tag = fun _ => id`, as in [BonehShoup2023], version 0.6,
§23.3.4, eq. `(23.12)`, p. 1023) makes `G.withTokenDecoding spec` output-simulatable
([BonehShoup2023], §23.3.5, Definition 23.4, p. 1028) for every sound `spec`. -/
theorem outputSimulatable_withTokenDecoding {Fn : Type} {G : Scheme Fn}
    {spec : OutputTokenSpec Fn G} (htag : spec.tag = fun _ => id) (hs : spec.Sound) :
    (G.withTokenDecoding spec).OutputSimulatable := by
  refine ⟨tokenReverse, tokenReverse_polyTime, fun k hk f x hx g hg => ?_⟩
  obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
  have hmap : ((spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2)) =
      spec.tokens k f coins := by
    simp [htag]
  change G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x) =
    tokenReverse (tokenDecInfo k (spec.tokenLen k f)
      ((spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2))) (G.ev f x)
  rw [hs.eval_eq_activeTokens k hk f coins hc x hx, hmap, tokenReverse, tokenDecInfo,
    PartialDecoder.decode_enc tokenDecInfoDecoder]

/-! ## Point-and-permute token decoding vs `PointPermute.decodeWord` -/

namespace PointPermute

/-- Output token specification for `PointPermute.scheme family`: each output wire `o` has tokens
`(labelOf ... perm, labelOf ... (!perm))` of width `k + 2`. -/
@[expose] def outputTokenSpec (family : List Bool → List Bool → List Bool)
    (tag : ℕ → List Bool → List Bool := fun _ => id) :
    OutputTokenSpec ValidCircuit (PointPermute.scheme family) where
  tokenLen k _ := k + 2
  tokens k f coins := List.ofFn fun o : Fin f.val.m =>
    let v := f.val.n + f.val.q - f.val.m + o
    let p := permOf coins v
    (labelOf k (f.val.n + f.val.q) coins v p, labelOf k (f.val.n + f.val.q) coins v (!p))
  tag := tag

private theorem labelOf_perm_ne_not (k wires : ℕ) (coins : List Bool) (v : ℕ) (p : Bool) :
    labelOf k wires coins v p ≠ labelOf k wires coins v (!p) := by
  intro heq
  have hbit := congrArg (fun l => l.getD (k + 1) false) heq
  simp only [labelOf] at hbit
  have hlen1 : (keyOf k wires coins v p).length = k + 1 := by simp [keyOf]
  have hlen2 : (keyOf k wires coins v (!p)).length = k + 1 := by simp [keyOf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
    at hbit
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen2, Nat.sub_self]
    at hbit
  cases p <;> simp at hbit

open ConventionalCircuit Circuits in
private theorem eval_eq_activeTokens_pointPermute (family : List Bool → List Bool → List Bool)
    (tag : ℕ → List Bool → List Bool) (k : ℕ) (f : ValidCircuit) (coins x : List Bool)
    (hx : x.length = (scheme family).inLen f) :
    (scheme family).evalGarbled ((scheme family).gb k f coins).fn
        ((scheme family).encode ((scheme family).gb k f coins).encInfo x) =
      (((outputTokenSpec family tag).tokens k f coins).zip ((scheme family).ev f x)).flatMap
        (fun (p, b) => if b then p.2 else p.1) := by
  rw [gb_eq_encodeGarbled]
  simp only [scheme, encodeGarbled, garbleWith]
  rw [projectiveEncode_labelBits (n := f.val.n) _ hx,
    evalWord_encodeFn family k f _
      (fun i => inputEncoding (keyFn k coins) (permFn coins) i (BitString.ofList f.val.n x i)) _
      (evalStep_activeLabel (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k) (keyFn k coins) (permFn coins)
        (BitString.ofList f.val.n x))]
  have heval_circ : ∀ o : Fin f.val.m,
      (toCircuit f).eval fullInterpretation (BitString.ofList f.val.n x) o =
        (f.val.evalCirc x).getD o false := by
    intro o
    have h := congrArg (fun l => l.getD o.val false)
      (eval_toCircuit f (BitString.ofList f.val.n x))
    rw [BitString.ofFn_ofList (n := f.val.n) hx] at h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, o.isLt] using h
  have hlen_ev : (f.val.evalCirc x).length = f.val.m :=
    ConventionalCircuit.length_evalCirc f.val x f.property.m_le_q
  have hq : f.val.n + (toCircuit f).size = f.val.n + f.val.q := by rw [size_toCircuit]
  obtain ⟨hflat, _⟩ := zip_tokens_flatMap_eq_flatten (w := k + 2)
    ((outputTokenSpec family tag).tokens k f coins) (f.val.evalCirc x)
    (by simp [outputTokenSpec]) hlen_ev (fun p hp => by
      simp only [outputTokenSpec, List.mem_ofFn] at hp
      obtain ⟨o, rfl⟩ := hp
      simp)
  rw [hflat]
  congr 1
  apply List.ext_getElem (by simp)
  intro o ho1 ho2
  have ho' : o < f.val.m := by simpa using ho1
  simp only [List.getElem_ofFn, activeLabel, Circuit.eval] at *
  have hbit : (toCircuit f).program.trace fullInterpretation (BitString.ofList f.val.n x)
      ((toCircuit f).outputs ⟨o, ho'⟩) = (f.val.evalCirc x).getD o false :=
    heval_circ ⟨o, ho'⟩
  have hout : ((toCircuit f).outputs ⟨o, ho'⟩).toNat = f.val.n + f.val.q - f.val.m + o := by
    rw [toNat_outputs_toCircuit]
  have hlabel := labelBits_keyFn k coins ((toCircuit f).outputs ⟨o, ho'⟩)
    ((toCircuit f).program.trace fullInterpretation (BitString.ofList f.val.n x)
      ((toCircuit f).outputs ⟨o, ho'⟩) + permFn coins ((toCircuit f).outputs ⟨o, ho'⟩))
  have hperm : permFn coins ((toCircuit f).outputs ⟨o, ho'⟩) =
      permOf coins (f.val.n + f.val.q - f.val.m + o) := by
    simp [permFn, hout]
  simp only [outputTokenSpec]
  rw [hlabel, hq, hout, hbit, hperm, Bool.add_eq_xor]
  cases (f.val.evalCirc x).getD o false <;> simp [ho']

/-- Soundness of `PointPermute.outputTokenSpec family tag` whenever `tag k` separates distinct
`(k + 2)`-bit tokens and has output length depending only on `k` (in particular for raw exact token
matching `tag := fun _ => id`). -/
theorem outputTokenSpec_sound (family : List Bool → List Bool → List Bool)
    (tag : ℕ → List Bool → List Bool)
    (htag_inj : ∀ (k : ℕ) (u v : List Bool), u.length = k + 2 → v.length = k + 2 →
      tag k u = tag k v → u = v)
    (htag_len : ∀ (k : ℕ) (u : List Bool), u.length = k + 2 →
      (tag k u).length = (tag k (List.replicate (k + 2) false)).length) :
    (outputTokenSpec family tag).Sound where
  length_tokens k _ f _ _ := by simp [outputTokenSpec, scheme]
  tokenLen_pos k _ _ _ := by simp [outputTokenSpec]
  token_lengths k _ f coins _ p hp := by
    simp only [outputTokenSpec, List.mem_ofFn] at hp
    obtain ⟨o, rfl⟩ := hp
    simp [outputTokenSpec]
  tag_distinct k _ f coins _ p hp := by
    simp only [outputTokenSpec, List.mem_ofFn] at hp
    obtain ⟨o, rfl⟩ := hp
    intro hcol
    have hlen1 : (labelOf k (f.val.n + f.val.q) coins (f.val.n + f.val.q - f.val.m + o)
        (permOf coins (f.val.n + f.val.q - f.val.m + o))).length = k + 2 :=
      length_labelOf _ _ _ _ _
    have hlen2 : (labelOf k (f.val.n + f.val.q) coins (f.val.n + f.val.q - f.val.m + o)
        (!(permOf coins (f.val.n + f.val.q - f.val.m + o)))).length = k + 2 :=
      length_labelOf _ _ _ _ _
    exact labelOf_perm_ne_not k (f.val.n + f.val.q) coins _ _ (htag_inj k _ _ hlen1 hlen2 hcol)
  eval_eq_activeTokens k _ f coins _ x hx :=
    eval_eq_activeTokens_pointPermute family tag k f coins x hx
  decInfo_length_eq k _ f f' coins coins' hn hm hq _ _ := by
    let T := (tag k (List.replicate (k + 2) false)).length
    let L := 2 * T + 1 + T
    have hlen_list : ∀ (g : ValidCircuit) (c : List Bool),
        (encList (encPair encBits encBits)
          (((outputTokenSpec family tag).tokens k g c).map
            fun p => (tag k p.1, tag k p.2))).length = g.val.m * (2 * L + 1) := by
      intro g c
      rw [Turing.MultiTapeTM.length_encList]
      have hmap : (((outputTokenSpec family tag).tokens k g c).map
          fun p => (tag k p.1, tag k p.2)).map
          (fun x => 2 * (encPair encBits encBits x).length + 1) =
          List.replicate g.val.m (2 * L + 1) := by
        apply List.ext_getElem (by simp [outputTokenSpec])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate, outputTokenSpec, List.getElem_ofFn,
          length_encPair, encBits_apply, htag_len k _ (length_labelOf _ _ _ _ _), T, L]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    simp only [tokenDecInfo, length_encPair, outputTokenSpec] at hlen_list ⊢
    have hm' : f.val.m = f'.val.m := hm
    rw [hlen_list f coins, hlen_list f' coins', hm']
  nonDegenerate k _ f f' coins hn hm hq _ := by
    simp only [scheme] at hn hm hq
    refine ⟨rfl, ?_⟩
    apply List.ext_getElem
    · simp [outputTokenSpec, hm]
    · intro i hi1 hi2
      simp only [outputTokenSpec, List.getElem_ofFn, Fin.val_cast, hn, hq, hm]

/-- `PointPermute.outputTokenSpec family` with raw exact token matching (`tag := fun _ => id`) is
sound. -/
theorem outputTokenSpec_id_sound (family : List Bool → List Bool → List Bool) :
    (outputTokenSpec family).Sound :=
  outputTokenSpec_sound family (fun _ => id) (fun _ _ _ _ _ h => h) (fun _ _ h => by simp [h])

/-- `PointPermute.scheme family` is well typed. -/
theorem scheme_wellTyped (family : List Bool → List Bool → List Bool) :
    (scheme family).WellTyped :=
  ⟨fun f x _ => by simp [scheme, ConventionalCircuit.length_evalCirc f.val x f.property.m_le_q],
   fun k _ f g hg Y y hy => by
     obtain ⟨coins, _, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg
     simp only [scheme, decodeWord] at hy
     split_ifs at hy with hd
     · cases hy
       simp [decInfoWord, scheme]
     · cases hy⟩

/-- `(PointPermute.scheme family).withTokenDecoding (PointPermute.outputTokenSpec family)` is a
valid garbling scheme. -/
theorem withTokenDecoding_isValid (family : List Bool → List Bool → List Bool) :
    ((scheme family).withTokenDecoding (outputTokenSpec family)).IsValid :=
  (scheme_isValid family).withTokenDecoding (scheme_wellTyped family)
    (outputTokenSpec_id_sound family)

/-- `(PointPermute.scheme family).withTokenDecoding (PointPermute.outputTokenSpec family)` is well
typed. -/
theorem withTokenDecoding_wellTyped (family : List Bool → List Bool → List Bool) :
    ((scheme family).withTokenDecoding (outputTokenSpec family)).WellTyped :=
  (scheme_wellTyped family).withTokenDecoding (outputTokenSpec_id_sound family)

private theorem outputTokenSpec_tokens_polyTime (family : List Bool → List Bool → List Bool) :
    ComputableInPolyTime
      (fun (k, f, coins) => (outputTokenSpec family).tokens k f coins)
      (encPair encUnary (encPair encValidCircuit encBits)) (encList (encPair encBits encBits)) := by
  let E := encPair encUnary (encPair encValidCircuit encBits)
  have hd : ComputableInPolyTime
      (fun p : ℕ × ValidCircuit × List Bool => (p.2.1.val.n, p.2.1.val.m, p.2.1.val.gateList))
      E encCircuitData :=
    circuitData_polyTime.comp (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.snd _ _))
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × List Bool =>
        (List.range p.2.2.1).map fun o =>
          let v := p.2.1 + p.2.2.2.1 - p.2.2.1 + o
          let pm := permOf p.2.2.2.2 v
          (labelOf p.1 (p.2.1 + p.2.2.2.1) p.2.2.2.2 v pm,
           labelOf p.1 (p.2.1 + p.2.2.2.1) p.2.2.2.2 v (!pm)))
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits))))
      (encList (encPair encBits encBits)) := by
    have hperm : ComputableInPolyTime
        (fun a : (ℕ × ℕ × ℕ × ℕ × List Bool) × ℕ =>
          permOf a.1.2.2.2.2 (a.1.2.1 + a.1.2.2.2.1 - a.1.2.2.1 + a.2))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits))))
          encUnary) encBool :=
      permOf_polyTime (by fun_prop) (by fun_prop)
    have hl1 : ComputableInPolyTime
        (fun a : (ℕ × ℕ × ℕ × ℕ × List Bool) × ℕ =>
          labelOf a.1.1 (a.1.2.1 + a.1.2.2.2.1) a.1.2.2.2.2
            (a.1.2.1 + a.1.2.2.2.1 - a.1.2.2.1 + a.2)
            (permOf a.1.2.2.2.2 (a.1.2.1 + a.1.2.2.2.1 - a.1.2.2.1 + a.2)))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits))))
          encUnary) encBits :=
      labelOf_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hperm
    have hl2 : ComputableInPolyTime
        (fun a : (ℕ × ℕ × ℕ × ℕ × List Bool) × ℕ =>
          labelOf a.1.1 (a.1.2.1 + a.1.2.2.2.1) a.1.2.2.2.2
            (a.1.2.1 + a.1.2.2.2.1 - a.1.2.2.1 + a.2)
            (!(permOf a.1.2.2.2.2 (a.1.2.1 + a.1.2.2.2.1 - a.1.2.2.1 + a.2))))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits))))
          encUnary) encBits :=
      labelOf_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (ComputableInPolyTime.bool_not.comp hperm)
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range' (by fun_prop)) (hl1.prod hl2)
  have heq :
      (fun (k, f, coins) => (outputTokenSpec family).tokens k f coins) =
        fun p : ℕ × ValidCircuit × List Bool =>
          (List.range p.2.1.val.m).map fun o =>
            let v := p.2.1.val.n + p.2.1.val.gateList.length - p.2.1.val.m + o
            let pm := permOf p.2.2 v
            (labelOf p.1 (p.2.1.val.n + p.2.1.val.gateList.length) p.2.2 v pm,
             labelOf p.1 (p.2.1.val.n + p.2.1.val.gateList.length) p.2.2 v (!pm)) := by
    funext ⟨k, f, coins⟩
    apply List.ext_getElem
    · simp [outputTokenSpec]
    · intro i hi1 hi2
      simp [outputTokenSpec, ConventionalCircuit.length_gateList]
  rw [heq]
  have hk : ComputableInPolyTime (fun p : ℕ × ValidCircuit × List Bool => p.1) E encUnary := by
    fun_prop
  have hcoins : ComputableInPolyTime (fun p : ℕ × ValidCircuit × List Bool => p.2.2) E encBits := by
    fun_prop
  have hn := hd.fst'
  have hm := hd.snd'.fst'
  have hq := (ComputableInPolyTime.length_list (encPair encNat (encPair encNat encBits))).comp
    hd.snd'.snd'
  exact hrange.comp (hk.prod (hn.prod (hm.prod (hq.prod hcoins))))

/-- `(PointPermute.scheme family).withTokenDecoding (PointPermute.outputTokenSpec family)` is
efficient whenever `family` is computable in polynomial time. -/
theorem withTokenDecoding_isEfficient {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) :
    ((scheme family).withTokenDecoding (outputTokenSpec family)).IsEfficient encValidCircuit :=
  (scheme_isEfficient hf).withTokenDecoding
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _) (.const 2))
    (outputTokenSpec_tokens_polyTime family)
    (ComputableInPolyTime.snd _ _)

/-- Equipping `PointPermute.scheme family` with raw token-checked output decoding
(`PointPermute.outputTokenSpec family`) makes it output-simulatable ([BonehShoup2023], version 0.6,
§23.3.5, Definition 23.4, p. 1028). -/
theorem withTokenDecoding_outputSimulatable (family : List Bool → List Bool → List Bool) :
    ((scheme family).withTokenDecoding (outputTokenSpec family)).OutputSimulatable :=
  outputSimulatable_withTokenDecoding rfl (outputTokenSpec_id_sound family)

/-- A minimal valid two-input, one-output, one-gate circuit used to witness output-simulatability
failure and bit-flipping forgeries against `PointPermute.decodeWord`. -/
@[expose] def oneGateCircuit : ValidCircuit :=
  mTopoInv ⟨sizeTopo ⟨2, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    sizeTopo_isValid ⟨2, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl⟩⟩

private theorem oneGateCircuit_dims :
    oneGateCircuit.val.n = 2 ∧ oneGateCircuit.val.m = 1 ∧ oneGateCircuit.val.q = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- `PointPermute.scheme family` is **not** output-simulatable ([BonehShoup2023], version 0.6,
§23.3.5, Definition 23.4, p. 1028): on `oneGateCircuit` at `k = 1`, `decInfo` records only the
single output permutation bit (`m = 1`), whereas `evalWord` outputs the `(k + 2)`-bit active
output-wire label whose `(k + 1)`-bit key varies independently of `decInfo`. -/
theorem not_outputSimulatable (family : List Bool → List Bool → List Bool) :
    ¬ (scheme family).OutputSimulatable := by
  rintro ⟨reverse, -, hrev⟩
  have ⟨hn, hm, hq⟩ := oneGateCircuit_dims
  let coins₀ : List Bool := List.replicate 15 false
  let coins₁ : List Bool := List.replicate 3 false ++ List.replicate 12 true
  have hc₀ : coins₀.length = (scheme family).coinLen 1 ((scheme family).inLen oneGateCircuit)
      ((scheme family).outLen oneGateCircuit) ((scheme family).size oneGateCircuit) := by
    simp [coins₀, scheme, hn, hq]
  have hc₁ : coins₁.length = (scheme family).coinLen 1 ((scheme family).inLen oneGateCircuit)
      ((scheme family).outLen oneGateCircuit) ((scheme family).size oneGateCircuit) := by
    simp [coins₁, scheme, hn, hq]
  have hx : ([false, false] : List Bool).length = (scheme family).inLen oneGateCircuit := by
    simp [scheme, hn]
  have hrev₀ := hrev 1 Nat.zero_lt_one oneGateCircuit [false, false] hx
    ((scheme family).gb 1 oneGateCircuit coins₀)
    ((scheme family).mem_support_eval_garble_iff.mpr ⟨coins₀, hc₀, rfl⟩)
  have hrev₁ := hrev 1 Nat.zero_lt_one oneGateCircuit [false, false] hx
    ((scheme family).gb 1 oneGateCircuit coins₁)
    ((scheme family).mem_support_eval_garble_iff.mpr ⟨coins₁, hc₁, rfl⟩)
  have hdec_eq : ((scheme family).gb 1 oneGateCircuit coins₀).decInfo =
      ((scheme family).gb 1 oneGateCircuit coins₁).decInfo := by
    simp only [scheme, decInfoWord]
    rw [List.ofFn_congr hm]
    simp [List.ofFn_succ, List.ofFn_zero, hn, hm, hq, permOf, coins₀, coins₁]
  have heval_eq := hrev₀.trans (hdec_eq ▸ hrev₁.symm)
  have hlen_ev : ((scheme family).ev oneGateCircuit [false, false]).length = 1 := by
    simp [scheme, ConventionalCircuit.length_evalCirc oneGateCircuit.val [false, false]
      oneGateCircuit.property.m_le_q, hm]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen_ev
  have heval_active : ∀ coins : List Bool,
      (scheme family).evalGarbled ((scheme family).gb 1 oneGateCircuit coins).fn
        ((scheme family).encode ((scheme family).gb 1 oneGateCircuit coins).encInfo
          [false, false]) =
        labelOf 1 3 coins 2 (if b then !(permOf coins 2) else permOf coins 2) := by
    intro coins
    rw [eval_eq_activeTokens_pointPermute family (fun _ => id) 1 oneGateCircuit coins [false, false]
      hx, hb]
    simp only [outputTokenSpec, scheme]
    rw [List.ofFn_congr hm]
    simp only [List.ofFn_succ, List.ofFn_zero, hn, hm, hq, Nat.reduceAdd, Nat.reduceSub,
      List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    cases b <;> rfl
  rw [heval_active coins₀, heval_active coins₁] at heval_eq
  have hbit := congrArg (fun l => l.getD 0 false) heval_eq
  have hbit_label : ∀ (coins : List Bool) (col : Bool),
      (labelOf 1 3 coins 2 col).getD 0 false = (keyOf 1 3 coins 2 col).getD 0 false := by
    intro coins col
    have hlen : (keyOf 1 3 coins 2 col).length = 2 := by simp [keyOf]
    rw [labelOf, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hlen]; omega), ← List.getD_eq_getElem?_getD]
  rw [hbit_label, hbit_label] at hbit
  have hkey_const : ∀ (v : Bool) (col : Bool),
      (keyOf 1 3 (List.replicate 3 false ++ List.replicate 12 v) 2 col).getD 0 false = v := by
    intro v col
    rw [keyOf, BitString.getD_listRow (by omega)]
    cases col <;> simp
  have hc₀_eq : coins₀ = List.replicate 3 false ++ List.replicate 12 false := rfl
  rw [hc₀_eq, hkey_const false, hkey_const true] at hbit
  exact Bool.noConfusion hbit

/-- A trivial strict-PPT `Aut` adversary against `PointPermute.scheme family`: it queries
`oneGateCircuit` on `[false, false]`, evaluates `Y = Ev(F, X)`, and flips every bit of `Y`.
Because `PointPermute.decodeWord` only checks `Y.length % d.length = 0`, it accepts `Y.map (!.)`
and breaks `aut` with probability `1`. -/
@[expose] def flipForger (family : List Bool → List Bool → List Bool) :
    AutAdversary ValidCircuit Unit where
  choose _ := pure (⟨oneGateCircuit, [false, false]⟩, ())
  guess _ view := pure ((evalWord family view.fn view.input).map (!·))

/-- `PointPermute.flipForger` runs in uniform strict PPT whenever `family` is polynomial time. -/
theorem isPPT_flipForger {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) :
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) encObvView encBits
      encUnit (fun _ => flipForger family) where
  choose := (ComputableInPolyTime.const (encIn := encPair encUnary encUnit)
    (encOut := encPair (encQuery ValidCircuit encValidCircuit) encUnit)
    (⟨oneGateCircuit, [false, false]⟩, ())).isPPTOn
  guess := by
    let EG := encPair encUnary (encPair encUnit encObvView)
    have hev : ComputableInPolyTime (fun (k, st, view) => evalWord family view.fn view.input)
        EG encBits := by
      have heval := (scheme_isEfficient hf).evalGarbled
      have hview : ComputableInPolyTime (fun p : ℕ × Unit × ObvView => p.2.2) EG
          encObvView := by fun_prop
      have hvfn := encObvView_fn_polyTime hview
      have hvin := encObvView_input_polyTime hview
      exact heval.comp (hvfn.prod hvin)
    have hmap : ComputableInPolyTime
        (fun (k, st, view) => (evalWord family view.fn view.input).map (!·)) EG encBits :=
      (bits_encList_polyTime encBool).2.comp
        ((ComputableInPolyTime.map ComputableInPolyTime.bool_not).comp
          ((bits_encList_polyTime encBool).1.comp hev))
    exact hmap.isPPTOn

private theorem length_evalWord_oneGateCircuit (family : List Bool → List Bool → List Bool)
    (k : ℕ) (coins : List Bool) :
    (evalWord family (fnWord family k oneGateCircuit.val coins)
      (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false])).length =
      k + 2 := by
  have ⟨hn, hm, _⟩ := oneGateCircuit_dims
  have hx0 : ([false, false] : List Bool).length = (scheme family).inLen oneGateCircuit := by
    simp [scheme, hn]
  have hev := eval_eq_activeTokens_pointPermute family (fun _ => id) k oneGateCircuit coins
    [false, false] hx0
  change evalWord family (fnWord family k oneGateCircuit.val coins)
      (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false]) = _ at hev
  have hlen_ev : ((scheme family).ev oneGateCircuit [false, false]).length = 1 := by
    simp [scheme, ConventionalCircuit.length_evalCirc oneGateCircuit.val [false, false]
      oneGateCircuit.property.m_le_q, hm]
  obtain ⟨_, hlen⟩ := zip_tokens_flatMap_eq_flatten (w := k + 2)
    ((outputTokenSpec family).tokens k oneGateCircuit coins)
    ((scheme family).ev oneGateCircuit [false, false])
    (by simp [outputTokenSpec, hm]) hlen_ev (fun p hp => by
      simp only [outputTokenSpec, List.mem_ofFn] at hp
      obtain ⟨o, rfl⟩ := hp
      simp)
  rw [hev, hlen, one_mul]

/-- **`PointPermute.decodeWord` fails authenticity unconditionally with advantage `1`**: for every
`family` and every security parameter `k`, `flipForger family` wins `Aut` with probability `1`. -/
theorem autAdvantage_flipForger (family : List Bool → List Bool → List Bool) (k : ℕ) :
    autAdvantage (scheme family) k (flipForger family) = 1 := by
  have ⟨hn, hm, _⟩ := oneGateCircuit_dims
  have hexp : ProbComp.eval (autExperiment (scheme family) k (flipForger family)) =
      PMF.pure true := by
    simp only [autExperiment, flipForger, ProbComp.eval_bind]
    have hvalid : ([false, false] : List Bool).length = (scheme family).inLen oneGateCircuit := by
      simp [scheme, hn]
    simp only [hvalid, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval ((scheme family).garble k oneGateCircuit)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun g hg => ?_
    obtain ⟨coins, _, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg
    have hlen : (evalWord family (fnWord family k oneGateCircuit.val coins)
        (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false])).length =
        k + 2 :=
      length_evalWord_oneGateCircuit family k coins
    have hne : ((evalWord family (fnWord family k oneGateCircuit.val coins)
        (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false])).map (!·)) ≠
        evalWord family (fnWord family k oneGateCircuit.val coins)
          (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false]) := by
      intro heq
      have hhd := congrArg (fun l => l.getD 0 false) heq
      have hpos : 0 < (evalWord family (fnWord family k oneGateCircuit.val coins)
          (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false])).length := by
        omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hpos] at hhd
      cases (evalWord family (fnWord family k oneGateCircuit.val coins)
        (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false]))[0] <;>
        simp at hhd
    have hdlen : (decInfoWord oneGateCircuit.val coins).length = 1 := by
      simp [decInfoWord, hm]
    have hdec : (decodeWord (decInfoWord oneGateCircuit.val coins)
        ((evalWord family (fnWord family k oneGateCircuit.val coins)
          (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false])).map
          (!·))).isSome = true := by
      simp [decodeWord, hdlen, Nat.mod_one]
    simp [scheme, hdec, bne_iff_ne.mpr hne]
  simp [autAdvantage, Experiment.succProbability, Game.succProbability, hexp]

/-- `PointPermute.scheme family` fails asymptotic authenticity (`Scheme.AutSecure`) whenever
`family` is computable in polynomial time, witnessed by `PointPermute.flipForger family`. -/
theorem not_autSecure {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) :
    ¬ (scheme family).AutSecure encValidCircuit := by
  intro haut
  have hneg := haut Unit encUnit (fun _ => flipForger family) (isPPT_flipForger hf)
  exact not_negligible_const one_ne_zero (by simpa [autAdvantage_flipForger] using hneg)

/-- By contrast, `(PointPermute.scheme family).withTokenDecoding (PointPermute.outputTokenSpec
family)` rejects the bit-flipped forgery on any coins whose two output wire tokens are not
bitwise complements of one another. -/
theorem decode_withTokenDecoding_flip_eq_none (family : List Bool → List Bool → List Bool)
    {k : ℕ} (hk : 0 < k) {coins : List Bool}
    (hc : coins.length = (scheme family).coinLen k 2 1 1)
    (hne_comp :
      let c := oneGateCircuit.val
      let Y := evalWord family (fnWord family k c coins)
        (projectiveEncode (encInfoWord k c coins) [false, false])
      let v := c.n + c.q - c.m + 0
      let p := permOf coins v
      Y.map (!·) ≠ labelOf k (c.n + c.q) coins v (!p) ∧
      Y.map (!·) ≠ labelOf k (c.n + c.q) coins v p) :
    let G' := (scheme family).withTokenDecoding (outputTokenSpec family)
    let g' := G'.gb k oneGateCircuit coins
    let Y := evalWord family g'.fn (G'.encode g'.encInfo [false, false])
    G'.decode g'.decInfo (Y.map (!·)) = none := by
  intro G' g' Y
  have ⟨hn, hm, hq⟩ := oneGateCircuit_dims
  by_contra hsome
  obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp hsome
  have hc' : coins.length = (scheme family).coinLen k ((scheme family).inLen oneGateCircuit)
      ((scheme family).outLen oneGateCircuit) ((scheme family).size oneGateCircuit) := by
    simpa [scheme, hn, hm, hq] using hc
  obtain ⟨hylen, hflat⟩ := (decode_withTokenDecoding_id_eq_some_iff rfl
    (outputTokenSpec_id_sound family) hk hc' (Y.map (!·)) y').mp hy'
  have h1 : y'.length = 1 := by simpa [scheme, hm] using hylen
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h1
  simp only [outputTokenSpec, scheme] at hflat
  let c := oneGateCircuit.val
  have hzip : ((List.ofFn fun o : Fin c.m =>
      let v := c.n + c.q - c.m + o
      let p := permOf coins v
      (labelOf k (c.n + c.q) coins v p,
       labelOf k (c.n + c.q) coins v (!p))).zip [b]).flatMap
      (fun (p, bit) => if bit then p.2 else p.1) =
      if b then labelOf k (c.n + c.q) coins (c.n + c.q - c.m + 0)
          (!(permOf coins (c.n + c.q - c.m + 0)))
      else labelOf k (c.n + c.q) coins (c.n + c.q - c.m + 0)
          (permOf coins (c.n + c.q - c.m + 0)) := by
    rw [List.ofFn_congr hm]
    simp [List.ofFn_succ, List.ofFn_zero]
  rw [hzip] at hflat
  cases b
  · exact hne_comp.2 (by simpa [G', g', Y, Scheme.withTokenDecoding, scheme] using hflat)
  · exact hne_comp.1 (by simpa [G', g', Y, Scheme.withTokenDecoding, scheme] using hflat)

end PointPermute

end Cslib.Crypto.Garbling
