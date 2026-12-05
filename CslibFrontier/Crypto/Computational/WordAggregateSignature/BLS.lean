/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.WordAggregateSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Naive BLS aggregate signatures and the rogue-key attack

This module instantiates the **naive** Boneh–Lynn–Shacham (BLS) aggregate signature
construction—with no proof of possession and no distinct-message requirement—as a
`WordAggregateSignatureScheme` over a decodable pairing group family
(`BiDecodablePairingGroupFamily`, `naiveBLS`), and refutes its aggregate unforgeability
(`not_asig_naiveBLS` : `¬ (naiveBLS P d hd H hH).ASIG`, refuting Attack Game 15.2 / Definition
15.5 of [BonehShoup2023], Section 15.5.2, pp. 630–632, tracked in `#5739`).

Given a target public key `pk₁ = sk₁ • g₁ ∈ G₁`, the rogue-key adversary `rogueKeyForger` chooses
any scalar `skAdv : ℕ` and fresh message `msg`, publishes the rogue second key
`pk₂ = skAdv • g₁ - pk₁` (computed in word form as `skAdv • g₁ + (q - 1) • pk₁`) with no signing
queries, and outputs `([pk₁, pk₂], [msg, msg], skAdv • H(msg))`. By bilinearity of `P.pair`,
`e(skAdv • H(msg), g₁) = e(H(msg), pk₁) + e(H(msg), pk₂)`, so the forgery wins
`WordAggregateSignatureScheme.asigGame` with probability `1` at every security parameter `n`
(`succProbability_asigGame_rogueKeyForger`).

## Scope

* **Model and issue tracking (`#5739`):** Formalizes naive BLS aggregate signatures and the
  rogue-key attack directly against the library's `WordAggregateSignatureScheme.ASIG` / `asigGame`
  definitions (`CslibFrontier/Crypto/Computational/WordAggregateSignature.lean`) and
  `PairingGroupFamily` (`CslibFrontier/Crypto/Computational/Pairing.lean`), without claiming
  verbatim verification against a PDF copy of `[BonehShoup2023]`. Single-user BLS EUF-CMA in the
  random-oracle model and rogue-key defenses (proofs of possession or distinct-message checks) are
  not formalized here.
* **Parameter tagging (`WordAggregateSignatureScheme.base`):** Because
  `WordAggregateSignatureScheme.base` is a `WordSignatureScheme` whose `sign` and `verify` do not
  receive `param`, `naiveBLS` takes a deterministic polynomial-time group schedule
  `d : ℕ → P.G₀.Desc` and tags public keys, secret keys, and `param` with the unary security
  parameter `n`. Aggregate correctness (`aggregateVerify_aggregate_naiveBLS`) is proved for every
  equal-length vector whose public keys carry the matching parameter `n` (which covers all keys
  sampled by `base.keyGen n`).
* **Hash function (`H`):** Modeled as a deterministic polynomial-time map `(d' : P.G₀.Desc) →
  List Bool → P.G₀.Carrier d'`; the rogue-key attack wins with probability `1` for every such `H`
  and every schedule `d`.

## Main definitions

* `Cslib.Crypto.BiDecodablePairingGroupFamily`: a `PairingGroupFamily` with canonical
  polynomial-time decoders for both source groups `G₀` and `G₁`.
* `Cslib.Crypto.WordAggregateSignatureScheme.naiveBLS`: naive BLS aggregate signature scheme over a
  `BiDecodablePairingGroupFamily`.
* `Cslib.Crypto.WordAggregateSignatureScheme.rogueKeyForger`: deterministic strict PPT rogue-key
  forger computing `pk₂ = skAdv • g₁ - pk₁`.

## Main results

* `Cslib.Crypto.WordAggregateSignatureScheme.aggregateVerify_aggregate_naiveBLS`: completeness of
  aggregation on equal-length valid signatures whose public keys match parameter `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.isOraclePPT_rogueKeyForger`,
  `Cslib.Crypto.WordAggregateSignatureScheme.succProbability_asigGame_rogueKeyForger`: the
  rogue-key forger is strict oracle-PPT and succeeds with probability `1` at every `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.not_asig_naiveBLS`: naive BLS fails
  `WordAggregateSignatureScheme.ASIG` for every `BiDecodablePairingGroupFamily`, polynomial-time
  group schedule `d`, and polynomial-time hash `H`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.4 (p. 625) and Section 15.5.2 (Definition 15.4, Attack Game 15.2, Definition 15.5,
  pp. 630–632).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM AggregateSignature
open scoped NNReal ENNReal

/-- A `PairingGroupFamily` equipped with canonical polynomial-time decoders and membership tests for
both source groups `G₀` and `G₁`. -/
structure BiDecodablePairingGroupFamily extends PairingGroupFamily where
  /-- Decode a bit string as an element of `G₀.Carrier d`. -/
  decode₀ : ∀ d : G₀.Desc, List Bool → Option (G₀.Carrier d)
  /-- Decoding the encoding of any element of `G₀.Carrier d` recovers that element. -/
  decode₀_encode : ∀ (d : G₀.Desc) (x : G₀.Carrier d), decode₀ d (G₀.encode d x) = some x
  /-- `decode₀` rejects non-canonical encodings. -/
  encode₀_eq_of_decode₀_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : G₀.Carrier d}, decode₀ d w = some x → w = G₀.encode d x
  /-- Testing membership in `G₀.Carrier d` is computable in polynomial time. -/
  computableInPolyTime_isElem₀ :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decode₀ p.fst p.snd).isSome)
      (encProd G₀.encDesc encBits) encBool
  /-- Decode a bit string as an element of `G₁.Carrier d`. -/
  decode₁ : ∀ d : G₀.Desc, List Bool → Option (G₁.Carrier d)
  /-- Decoding the encoding of any element of `G₁.Carrier d` recovers that element. -/
  decode₁_encode : ∀ (d : G₀.Desc) (x : G₁.Carrier d), decode₁ d (G₁.encode d x) = some x
  /-- `decode₁` rejects non-canonical encodings. -/
  encode₁_eq_of_decode₁_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : G₁.Carrier d}, decode₁ d w = some x → w = G₁.encode d x
  /-- Testing membership in `G₁.Carrier d` is computable in polynomial time. -/
  computableInPolyTime_isElem₁ :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decode₁ p.fst p.snd).isSome)
      (encProd G₀.encDesc encBits) encBool

namespace BiDecodablePairingGroupFamily

/-- First source group `G₀` packaged as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def G₀Dec (P : BiDecodablePairingGroupFamily) : DecodablePrimeOrderGroupFamily :=
  { P.G₀ with
    decode := P.decode₀
    decode_encode := P.decode₀_encode
    encode_eq_of_decode_eq_some := P.encode₀_eq_of_decode₀_eq_some
    computableInPolyTime_isElem := P.computableInPolyTime_isElem₀ }

/-- Second source group `G₁` packaged as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def G₁Dec (P : BiDecodablePairingGroupFamily) : DecodablePrimeOrderGroupFamily :=
  { P.G₁.toFamily with
    decode := P.decode₁
    decode_encode := P.decode₁_encode
    encode_eq_of_decode_eq_some := P.encode₁_eq_of_decode₁_eq_some
    computableInPolyTime_isElem := P.computableInPolyTime_isElem₁ }

end BiDecodablePairingGroupFamily

namespace WordAggregateSignatureScheme

private theorem isElem₀_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x : P.G₀.Carrier d) : P.G₀Dec.isElem (d, P.G₀.encode d x) = true :=
  P.G₀Dec.isElem_encode d x

private theorem isElem₁_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x : P.G₁.Carrier d) : P.G₁Dec.isElem (d, P.G₁.encode d x) = true :=
  P.G₁Dec.isElem_encode d x

private theorem exists_decode₀_eq_some {P : BiDecodablePairingGroupFamily} {d : P.G₀.Desc}
    {w : List Bool} (h : P.G₀Dec.isElem (d, w) = true) :
    ∃ x : P.G₀.Carrier d, P.decode₀ d w = some x ∧ P.G₀.encode d x = w :=
  P.G₀Dec.exists_decode_eq_some_of_isElem h

private theorem exists_decode₁_eq_some {P : BiDecodablePairingGroupFamily} {d : P.G₀.Desc}
    {w : List Bool} (h : P.G₁Dec.isElem (d, w) = true) :
    ∃ u : P.G₁.Carrier d, P.decode₁ d w = some u ∧ P.G₁.encode d u = w :=
  P.G₁Dec.exists_decode_eq_some_of_isElem h

/-- Decode the unary parameter prefix of a word framed by `encProd encUnary _`. -/
@[expose] def blsParamIdx (w : List Bool) : ℕ :=
  ((Decoder.unary.pair Decoder.bits).decode w).fst

/-- Step function for aggregating encoded `G₀` signatures, tracking `none` on non-canonical words
to keep accumulator length polynomially bounded across arbitrary input lists. -/
@[expose] def blsAggregateStep (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (acc : Option (List Bool)) (sig : List Bool) : Option (List Bool) :=
  acc.elim none fun a =>
    let dn := d n
    if P.G₀Dec.isElem (dn, sig) then some (P.G₀.add (dn, a, sig)) else none

/-- Step function for accumulating `∑ i, pair d (H d m_i) pk_i` in `GT`, tracking `none` on
malformed or mismatched-parameter public keys. -/
@[expose] def blsAggregateVerifyStep (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (n : ℕ)
    (acc : Option (List Bool)) (pair : List Bool × List Bool) : Option (List Bool) :=
  acc.elim none fun a =>
    let dn := d n
    let pkWord := ((Decoder.bits.pair Decoder.bits).decode pair.fst).snd
    if (pair.fst == encProd encUnary encBits (n, pkWord)) && P.G₁Dec.isElem (dn, pkWord) then
      some (P.GT.add (dn, a, P.pairEncoded (dn, P.G₀.encode dn (H dn pair.snd), pkWord)))
    else
      none

/-- Single-signature verification predicate for naive BLS signatures. -/
@[expose] def blsBaseVerify (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (pk msg sig : List Bool) : Bool :=
  let dec := (Decoder.unary.pair Decoder.bits).decode pk
  let dn := d dec.fst
  let g₁ := P.G₁.encode dn (P.G₁.generator dn)
  let h := P.G₀.encode dn (H dn msg)
  (pk == encProd encUnary encBits (dec.fst, dec.snd)) &&
    P.G₀Dec.isElem (dn, sig) &&
    P.G₁Dec.isElem (dn, dec.snd) &&
    (P.pairEncoded (dn, sig, g₁) == P.pairEncoded (dn, h, dec.snd))

/-- Deterministic aggregate signature computation for naive BLS. -/
@[expose] def naiveBLSAggregateWord (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (param : List Bool) (sigs : List (List Bool)) : List Bool :=
  let n := blsParamIdx param
  let dn := d n
  (sigs.foldl (blsAggregateStep P d n) (some (P.G₀.encode dn 0))).getD (P.G₀.encode dn 0)

/-- Deterministic aggregate signature verification predicate for naive BLS. -/
@[expose] def naiveBLSAggregateVerify (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (param : List Bool)
    (pks ms : List (List Bool)) (sigAg : List Bool) : Bool :=
  let n := blsParamIdx param
  let dn := d n
  let g₁ := P.G₁.encode dn (P.G₁.generator dn)
  let accOpt := (pks.zip ms).foldl
    (blsAggregateVerifyStep P d H n) (some (P.GT.encode dn 0))
  (param == encProd encUnary P.G₀.encDesc (n, dn)) &&
    (pks.length == ms.length) &&
    P.G₀Dec.isElem (dn, sigAg) &&
    (accOpt == some (P.pairEncoded (dn, sigAg, g₁)))

private theorem blsAggregateStep_invariant (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (n : ℕ) (l : List (List Bool)) (init : Option (List Bool))
    (hinit : init = none ∨ ∃ x : P.G₀.Carrier (d n), init = some (P.G₀.encode (d n) x)) :
    l.foldl (blsAggregateStep P d n) init = none ∨
      ∃ y : P.G₀.Carrier (d n),
        l.foldl (blsAggregateStep P d n) init = some (P.G₀.encode (d n) y) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons s l ih =>
    apply ih
    rcases hinit with rfl | ⟨x, rfl⟩
    · exact Or.inl rfl
    · dsimp only [blsAggregateStep]
      by_cases hs : P.G₀Dec.isElem (d n, s) = true
      · obtain ⟨y, _, hy⟩ := exists_decode₀_eq_some hs
        refine Or.inr ⟨x + y, ?_⟩
        simp only [hs, ↓reduceIte, Option.elim_some]
        rw [← hy]
        exact congrArg some (P.G₀.add_encode (d n) x y)
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.elim_some]
        exact Or.inl trivial

private theorem blsAggregateVerifyStep_invariant (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (n : ℕ)
    (l : List (List Bool × List Bool)) (init : Option (List Bool))
    (hinit : init = none ∨ ∃ z : P.GT.Carrier (d n), init = some (P.GT.encode (d n) z)) :
    l.foldl (blsAggregateVerifyStep P d H n) init = none ∨
      ∃ w : P.GT.Carrier (d n),
        l.foldl (blsAggregateVerifyStep P d H n) init = some (P.GT.encode (d n) w) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons pr l ih =>
    apply ih
    rcases hinit with rfl | ⟨z, rfl⟩
    · exact Or.inl rfl
    · dsimp only [blsAggregateVerifyStep]
      set pkWord := ((Decoder.bits.pair Decoder.bits).decode pr.fst).snd
      by_cases hp :
          ((pr.fst == encProd encUnary encBits (n, pkWord)) &&
            P.G₁Dec.isElem (d n, pkWord)) = true
      · have hpk : P.G₁Dec.isElem (d n, pkWord) = true := ((Bool.and_eq_true _ _).mp hp).right
        obtain ⟨u, _, hu⟩ := exists_decode₁_eq_some hpk
        have hpair :
            P.pairEncoded (d n, P.G₀.encode (d n) (H (d n) pr.snd), pkWord) =
              P.GT.encode (d n) (P.pair (d n) (H (d n) pr.snd) u) := by
          rw [← hu, P.pairEncoded_encode]
        refine Or.inr ⟨z + P.pair (d n) (H (d n) pr.snd) u, ?_⟩
        simp only [hp, ↓reduceIte, Option.elim_some, hpair]
        exact congrArg some (P.GT.add_encode (d n) z (P.pair (d n) (H (d n) pr.snd) u))
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.elim_some]
        exact Or.inl trivial

private theorem computableInPolyTime_blsParamIdx :
    ComputableInPolyTime blsParamIdx encBits encUnary :=
  ((Decoder.unary.pair Decoder.bits).computableInPolyTime).fst'

private theorem computableInPolyTime_lenBound (c k : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {encD : α → List Bool} (hD : ComputableInPolyTime encD encIn encBits) :
    ComputableInPolyTime (fun x => 1 + c * ((encD x).length + 1) ^ k) encIn encUnary := by
  have hlen := ComputableInPolyTime.length_bits_comp hD
  have hplus := ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hpow := (ComputableInPolyTime.unary_pow k).comp hplus
  have hmul := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c) hpow
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hmul

private theorem computableInPolyTime_blsBaseVerify (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => blsBaseVerify P d H t.fst t.snd.fst t.snd.snd)
      (encProd encBits (encProd encBits encBits)) encBool := by
  let encT := encProd encBits (encProd encBits encBits)
  have ht := ComputableInPolyTime.id' (encIn := encT)
  have hdec : ComputableInPolyTime (fun t => (Decoder.unary.pair Decoder.bits).decode t.fst)
      encT (encProd encUnary encBits) :=
    (Decoder.unary.pair Decoder.bits).computableInPolyTime.comp ht.fst'
  have hdn : ComputableInPolyTime (fun t => d ((Decoder.unary.pair Decoder.bits).decode t.fst).fst)
      encT P.G₀.encDesc := hd.comp hdec.fst'
  have hg₁ : ComputableInPolyTime
      (fun t => P.G₁.encode (d ((Decoder.unary.pair Decoder.bits).decode t.fst).fst)
        (P.G₁.generator (d ((Decoder.unary.pair Decoder.bits).decode t.fst).fst)))
      encT encBits :=
    PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_generator P.G₁ hdn
  have hh : ComputableInPolyTime
      (fun t => P.G₀.encode (d ((Decoder.unary.pair Decoder.bits).decode t.fst).fst)
        (H (d ((Decoder.unary.pair Decoder.bits).decode t.fst).fst) t.snd.fst))
      encT encBits :=
    hH.comp (hdn.prod ht.snd'.fst')
  have hcanon : ComputableInPolyTime
      (fun t => t.fst == encProd encUnary encBits
        ((Decoder.unary.pair Decoder.bits).decode t.fst))
      encT encBool :=
    ComputableInPolyTime.beq ht.fst' (ComputableInPolyTime.encoding_comp hdec)
  have his0 : ComputableInPolyTime
      (fun t => P.G₀Dec.isElem
        (d ((Decoder.unary.pair Decoder.bits).decode t.fst).fst, t.snd.snd))
      encT encBool :=
    DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hdn ht.snd'.snd'
  have his1 : ComputableInPolyTime
      (fun t => P.G₁Dec.isElem
        (d ((Decoder.unary.pair Decoder.bits).decode t.fst).fst,
          ((Decoder.unary.pair Decoder.bits).decode t.fst).snd))
      encT encBool :=
    DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hdn hdec.snd'
  have hp1 := P.computableInPolyTime_pairEncoded.comp (hdn.prod (ht.snd'.snd'.prod hg₁))
  have hp2 := P.computableInPolyTime_pairEncoded.comp (hdn.prod (hh.prod hdec.snd'))
  have heq := ComputableInPolyTime.beq hp1 hp2
  exact ((hcanon.bool_and' his0).bool_and' his1).bool_and' heq

private theorem computableInPolyTime_naiveBLSAggregateWord (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List (List Bool) =>
        naiveBLSAggregateWord P d t.fst t.snd.snd.snd)
      (encProd encBits (encProd (encList encBits) (encProd (encList encBits) (encList encBits))))
      encBits := by
  let encT := encProd encBits
    (encProd (encList encBits) (encProd (encList encBits) (encList encBits)))
  obtain ⟨c₀, k₀, hc₀⟩ := P.G₀.exists_length_encode_le
  have ht := ComputableInPolyTime.id' (encIn := encT)
  have hn : ComputableInPolyTime (fun t => blsParamIdx t.fst) encT encUnary :=
    computableInPolyTime_blsParamIdx.comp ht.fst'
  have hdn : ComputableInPolyTime (fun t => d (blsParamIdx t.fst)) encT P.G₀.encDesc :=
    hd.comp hn
  have hinit0 : ComputableInPolyTime (fun t => P.G₀.encode (d (blsParamIdx t.fst)) 0)
      encT encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀) hdn
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Option (List Bool)) × List Bool =>
        blsAggregateStep P d q.fst.fst q.fst.snd q.snd)
      (encProd (encProd encUnary (encOption encBits)) encBits) (encOption encBits) := by
    let encQ := encProd (encProd encUnary (encOption encBits)) encBits
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    let bodyFn : ((ℕ × Option (List Bool)) × List Bool) → List Bool → Option (List Bool) :=
      fun q a =>
        if P.G₀Dec.isElem (d q.fst.fst, q.snd) then some (P.G₀.add (d q.fst.fst, a, q.snd))
        else none
    have hp := ComputableInPolyTime.id' (encIn := encProd encQ encBits)
    have hdnP : ComputableInPolyTime (fun p : ((ℕ × Option (List Bool)) × List Bool) × List Bool =>
        d p.fst.fst.fst) (encProd encQ encBits) P.G₀.encDesc :=
      hd.comp hp.fst'.fst'.fst'
    have hisP : ComputableInPolyTime (fun p : ((ℕ × Option (List Bool)) × List Bool) × List Bool =>
        P.G₀Dec.isElem (d p.fst.fst.fst, p.fst.snd)) (encProd encQ encBits) encBool :=
      DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hdnP hp.fst'.snd'
    have haddP : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × List Bool) × List Bool =>
          some (P.G₀.add (d p.fst.fst.fst, p.snd, p.fst.snd)))
        (encProd encQ encBits) (encOption encBits) :=
      (ComputableInPolyTime.optionSome encBits).comp
        (PrimeOrderGroupFamily.computableInPolyTime_add_comp (F := P.G₀)
          hdnP hp.snd' hp.fst'.snd')
    have hbody : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × List Bool) × List Bool => bodyFn p.fst p.snd)
        (encProd encQ encBits) (encOption encBits) :=
      ComputableInPolyTime.ite hisP haddP (ComputableInPolyTime.const none)
    have helim := hq.fst'.snd'.optionElimWithInput (body := bodyFn)
      (ComputableInPolyTime.const none) hbody
    simpa only [blsAggregateStep, bodyFn] using helim
  let B := fun t : List Bool × List (List Bool) × List (List Bool) × List (List Bool) =>
    1 + c₀ * ((P.G₀.encDesc (d (blsParamIdx t.fst))).length + 1) ^ k₀
  have hB : PolyBounded (fun t => (encT t).length) B :=
    (computableInPolyTime_lenBound c₀ k₀ (ComputableInPolyTime.encoding_comp hdn)).polyBounded
  have hfold := ComputableInPolyTime.foldlWith hn ht.snd'.snd'.snd'
    ((ComputableInPolyTime.optionSome encBits).comp hinit0) hstep hB fun t i _ => by
    dsimp only [Function.comp_def]
    rcases blsAggregateStep_invariant P d (blsParamIdx t.fst) (t.snd.snd.snd.take i)
        (some (P.G₀.encode (d (blsParamIdx t.fst)) 0)) (Or.inr ⟨0, rfl⟩) with
      heq | ⟨y, heq⟩
    · rw [heq]
      simp only [encOption_none, List.length_nil]
      exact Nat.zero_le _
    · rw [heq]
      simp only [encOption_some, List.length_cons, B, encBits_apply]
      have hy := hc₀ (d (blsParamIdx t.fst)) y
      omega
  exact (ComputableInPolyTime.optionGetD encBits).comp (hfold.prod hinit0)

private theorem computableInPolyTime_naiveBLSAggregateVerify (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        naiveBLSAggregateVerify P d H t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd)
      (encProd encBits (encProd (encList encBits) (encProd (encList encBits) encBits)))
      encBool := by
  let encT := encProd encBits
    (encProd (encList encBits) (encProd (encList encBits) encBits))
  obtain ⟨cT, kT, hcT⟩ := P.GT.toFamily.exists_length_encode_le
  change ∀ (d : P.G₀.Desc) (x : P.GT.Carrier d),
    (P.GT.encode d x).length ≤ cT * ((P.G₀.encDesc d).length + 1) ^ kT at hcT
  have ht := ComputableInPolyTime.id' (encIn := encT)
  have hn : ComputableInPolyTime (fun t => blsParamIdx t.fst) encT encUnary :=
    computableInPolyTime_blsParamIdx.comp ht.fst'
  have hdn : ComputableInPolyTime (fun t => d (blsParamIdx t.fst)) encT P.G₀.encDesc :=
    hd.comp hn
  have hzip : ComputableInPolyTime (fun t => t.snd.fst.zip t.snd.snd.fst) encT
      (encList (encProd encBits encBits)) :=
    (ComputableInPolyTime.zip encBits encBits).comp (ht.snd'.fst'.prod ht.snd'.snd'.fst')
  have hinit : ComputableInPolyTime (fun t => some (P.GT.encode (d (blsParamIdx t.fst)) 0))
      encT (encOption encBits) :=
    (ComputableInPolyTime.optionSome encBits).comp
      (PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero P.GT hdn)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Option (List Bool)) × (List Bool × List Bool) =>
        blsAggregateVerifyStep P d H q.fst.fst q.fst.snd q.snd)
      (encProd (encProd encUnary (encOption encBits)) (encProd encBits encBits))
      (encOption encBits) := by
    let encQ := encProd (encProd encUnary (encOption encBits)) (encProd encBits encBits)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    let bodyFn : ((ℕ × Option (List Bool)) × (List Bool × List Bool)) → List Bool →
        Option (List Bool) :=
      fun q a =>
        let dn := d q.fst.fst
        let pkWord := ((Decoder.bits.pair Decoder.bits).decode q.snd.fst).snd
        if (q.snd.fst == encProd encUnary encBits (q.fst.fst, pkWord)) &&
            P.G₁Dec.isElem (dn, pkWord) then
          some (P.GT.add (dn, a, P.pairEncoded (dn, P.G₀.encode dn (H dn q.snd.snd), pkWord)))
        else none
    have hp := ComputableInPolyTime.id' (encIn := encProd encQ encBits)
    have hdnP : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          d p.fst.fst.fst)
        (encProd encQ encBits) P.G₀.encDesc := hd.comp hp.fst'.fst'.fst'
    have hpkWordP : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          ((Decoder.bits.pair Decoder.bits).decode p.fst.snd.fst).snd)
        (encProd encQ encBits) encBits :=
      ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hp.fst'.snd'.fst').snd'
    have hpairP : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          encProd encUnary encBits
            (p.fst.fst.fst, ((Decoder.bits.pair Decoder.bits).decode p.fst.snd.fst).snd))
        (encProd encQ encBits) encBits :=
      ComputableInPolyTime.encoding_comp (hp.fst'.fst'.fst'.prod hpkWordP)
    have hcondP : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          let pkWord := ((Decoder.bits.pair Decoder.bits).decode p.fst.snd.fst).snd
          (p.fst.snd.fst == encProd encUnary encBits (p.fst.fst.fst, pkWord)) &&
            P.G₁Dec.isElem (d p.fst.fst.fst, pkWord))
        (encProd encQ encBits) encBool :=
      (ComputableInPolyTime.beq hp.fst'.snd'.fst' hpairP).bool_and'
        (DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hdnP hpkWordP)
    have hhP := hH.comp (hdnP.prod hp.fst'.snd'.snd')
    have helemP := P.computableInPolyTime_pairEncoded.comp (hdnP.prod (hhP.prod hpkWordP))
    have haddP : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          some (P.GT.add (d p.fst.fst.fst, p.snd,
            P.pairEncoded (d p.fst.fst.fst,
              P.G₀.encode (d p.fst.fst.fst) (H (d p.fst.fst.fst) p.fst.snd.snd),
              ((Decoder.bits.pair Decoder.bits).decode p.fst.snd.fst).snd))))
        (encProd encQ encBits) (encOption encBits) :=
      (ComputableInPolyTime.optionSome encBits).comp
        (PrimeOrderGroupFamily.computableInPolyTime_add_comp (F := P.GT.toFamily)
          hdnP hp.snd' helemP)
    have hbody : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          bodyFn p.fst p.snd)
        (encProd encQ encBits) (encOption encBits) :=
      ComputableInPolyTime.ite hcondP haddP (ComputableInPolyTime.const none)
    have helim := hq.fst'.snd'.optionElimWithInput (body := bodyFn)
      (ComputableInPolyTime.const none) hbody
    simpa only [blsAggregateVerifyStep, bodyFn] using helim
  let B := fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
    1 + cT * ((P.G₀.encDesc (d (blsParamIdx t.fst))).length + 1) ^ kT
  have hB : PolyBounded (fun t => (encT t).length) B :=
    (computableInPolyTime_lenBound cT kT (ComputableInPolyTime.encoding_comp hdn)).polyBounded
  have hfold := ComputableInPolyTime.foldlWith hn hzip hinit hstep hB fun t i _ => by
    rcases blsAggregateVerifyStep_invariant P d H (blsParamIdx t.fst)
        ((t.snd.fst.zip t.snd.snd.fst).take i) (some (P.GT.encode (d (blsParamIdx t.fst)) 0))
        (Or.inr ⟨0, rfl⟩) with
      heq | ⟨w, heq⟩
    · rw [heq]
      simp only [encOption_none, List.length_nil]
      exact Nat.zero_le _
    · rw [heq]
      simp only [encOption_some, List.length_cons, B, encBits_apply]
      have hw := hcT (d (blsParamIdx t.fst)) w
      omega
  have hparamEq : ComputableInPolyTime
      (fun t => t.fst == encProd encUnary P.G₀.encDesc (blsParamIdx t.fst, d (blsParamIdx t.fst)))
      encT encBool :=
    ComputableInPolyTime.beq ht.fst' (ComputableInPolyTime.encoding_comp (hn.prod hdn))
  have hlenEq : ComputableInPolyTime (fun t => t.snd.fst.length == t.snd.snd.fst.length)
      encT encBool :=
    ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encBits).comp ht.snd'.fst')
      ((ComputableInPolyTime.length_list encBits).comp ht.snd'.snd'.fst')
  have his0 : ComputableInPolyTime (fun t => P.G₀Dec.isElem (d (blsParamIdx t.fst), t.snd.snd.snd))
      encT encBool :=
    DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hdn ht.snd'.snd'.snd'
  have hg₁ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_generator P.G₁ hdn
  have hrhs := (ComputableInPolyTime.optionSome encBits).comp
    (P.computableInPolyTime_pairEncoded.comp (hdn.prod (ht.snd'.snd'.snd'.prod hg₁)))
  have haccEq := ComputableInPolyTime.beq hfold hrhs
  exact ((hparamEq.bool_and' hlenEq).bool_and' his0).bool_and' haccEq

/-- Underlying BLS single-signature `WordSignatureScheme` over a `BiDecodablePairingGroupFamily`,
parameterized by a polynomial-time group schedule `d : ℕ → P.G₀.Desc` and hash `H`. -/
noncomputable def blsBase (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    WordSignatureScheme where
  keyGen n := do
    let dn := d n
    let α ← P.G₀.sampleExp n dn
    let pkWord := P.G₁.smul (dn, α, P.G₁.encode dn (P.G₁.generator dn))
    return (encProd encUnary encBits (n, pkWord), encProd encUnary encNat (n, α))
  sign sk msg :=
    let dec := (Decoder.unary.pair Decoder.nat).decode sk
    let dn := d dec.fst
    pure (P.G₀.smul (dn, dec.snd, P.G₀.encode dn (H dn msg)))
  verify := blsBaseVerify P d H
  keyGen_ppt := by
    have hS : IsPPTOn encUnary encNat fun n => P.G₀.sampleExp n (d n) :=
      P.G₀.isPPTOn_sampleExp .id' hd
    refine hS.bind_with ?_
    let encB := encProd encUnary encNat
    have hb := ComputableInPolyTime.id' (encIn := encB)
    have hdn : ComputableInPolyTime (fun p : ℕ × ℕ => d p.fst) encB P.G₀.encDesc :=
      hd.comp hb.fst'
    have hg₁ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_generator P.G₁ hdn
    have hpkW := PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₁.toFamily)
      hdn hb.snd' hg₁
    have hpk := ComputableInPolyTime.encoding_comp (hb.fst'.prod hpkW)
    have hsk := ComputableInPolyTime.encoding_comp hb
    exact (hpk.prod hsk).isPPTOn
  sign_ppt := by
    let encIn := encProd encBits encBits
    have ht := ComputableInPolyTime.id' (encIn := encIn)
    have hdec := (Decoder.unary.pair Decoder.nat).computableInPolyTime.comp ht.fst'
    have hdn := hd.comp hdec.fst'
    have hh := hH.comp (hdn.prod ht.snd')
    exact (PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₀)
      hdn hdec.snd' hh).isPPTOn
  verify_polyTime := computableInPolyTime_blsBaseVerify P hd hH
  verify_sign n pk sk hkeys msg sig hsig := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hkeys
    rcases hkeys with ⟨α, _, hpair⟩
    cases hpair
    have hdecSk : (Decoder.unary.pair Decoder.nat).decode (encProd encUnary encNat (n, α)) =
        (n, α) :=
      Decoder.decode_enc _ _
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    rw [hdecSk] at hsig
    subst hsig
    have hdecPk :
        (Decoder.unary.pair Decoder.bits).decode
          (encProd encUnary encBits
            (n, P.G₁.smul (d n, α, P.G₁.encode (d n) (P.G₁.generator (d n))))) =
          (n, P.G₁.smul (d n, α, P.G₁.encode (d n) (P.G₁.generator (d n)))) :=
      Decoder.decode_enc _ _
    simp only [blsBaseVerify]
    rw [hdecPk]
    simp only [beq_self_eq_true, Bool.true_and]
    rw [P.G₁.smul_encode, P.G₀.smul_encode, isElem₀_encode, isElem₁_encode,
      P.pairEncoded_encode, P.pairEncoded_encode]
    simp only [LinearMap.map_smul, LinearMap.smul_apply, Bool.true_and, beq_self_eq_true]

/-- Naive BLS aggregate signature scheme (`[BonehShoup2023]`, Section 15.5.2, without proofs of
possession or distinct-message enforcement) instantiated as a `WordAggregateSignatureScheme` over a
`BiDecodablePairingGroupFamily`. -/
noncomputable def naiveBLS (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    WordAggregateSignatureScheme where
  setup n := pure (encProd encUnary P.G₀.encDesc (n, d n))
  setup_ppt :=
    (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'.prod hd)).isPPTOn
  base := blsBase P d hd H hH
  aggregate param _ _ sigs := pure (naiveBLSAggregateWord P d param sigs)
  aggregate_ppt := (computableInPolyTime_naiveBLSAggregateWord P hd).isPPTOn
  aggregateVerify := naiveBLSAggregateVerify P d H
  aggregateVerify_polyTime := computableInPolyTime_naiveBLSAggregateVerify P hd hH

/-- Definitional equation unfolding `(blsBase P d hd H hH).verify` to `blsBaseVerify`. -/
theorem blsBase_verify_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    (blsBase P d hd H hH).verify = blsBaseVerify P d H := by
  simp only [blsBase]

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).aggregate` to
`naiveBLSAggregateWord`. -/
theorem naiveBLS_aggregate_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (param : List Bool) (pks ms sigs : List (List Bool)) :
    (naiveBLS P d hd H hH).aggregate param pks ms sigs =
      pure (naiveBLSAggregateWord P d param sigs) := by
  simp only [naiveBLS]

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).aggregateVerify` to
`naiveBLSAggregateVerify`. -/
theorem naiveBLS_aggregateVerify_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    (naiveBLS P d hd H hH).aggregateVerify = naiveBLSAggregateVerify P d H := by
  simp only [naiveBLS]

private theorem foldl_blsAggregate_and_verify (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n : ℕ) (pks ms sigs : List (List Bool))
    (hlen₁ : pks.length = ms.length) (hlen₂ : ms.length = sigs.length)
    (hparam : ∀ pk ∈ pks, blsParamIdx pk = n)
    (hver : ∀ (i : ℕ) (hi₁ : i < pks.length) (hi₂ : i < ms.length) (hi₃ : i < sigs.length),
      blsBaseVerify P d H pks[i] ms[i] sigs[i] = true)
    (accSig : P.G₀.Carrier (d n)) (accGT : P.GT.Carrier (d n))
    (hacc : P.pair (d n) accSig (P.G₁.generator (d n)) = accGT) :
    ∃ totalSig : P.G₀.Carrier (d n),
      sigs.foldl (blsAggregateStep P d n) (some (P.G₀.encode (d n) accSig)) =
        some (P.G₀.encode (d n) totalSig) ∧
      (pks.zip ms).foldl (blsAggregateVerifyStep P d H n) (some (P.GT.encode (d n) accGT)) =
        some (P.GT.encode (d n) (P.pair (d n) totalSig (P.G₁.generator (d n)))) := by
  induction pks generalizing ms sigs accSig accGT with
  | nil =>
    cases ms with
    | cons => simp at hlen₁
    | nil =>
      cases sigs with
      | cons => simp at hlen₂
      | nil => exact ⟨accSig, rfl, congrArg (some ∘ P.GT.encode (d n)) hacc.symm⟩
  | cons pk pks ih =>
    cases ms with
    | nil => simp at hlen₁
    | cons m ms =>
      cases sigs with
      | nil => simp at hlen₂
      | cons s sigs =>
        have hlen₁' : pks.length = ms.length := by simpa using hlen₁
        have hlen₂' : ms.length = sigs.length := by simpa using hlen₂
        have hpk0 := hparam pk List.mem_cons_self
        have hv0 := hver 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        dsimp only [blsBaseVerify] at hv0
        simp only [List.getElem_cons_zero, Bool.and_eq_true, beq_iff_eq] at hv0
        rcases hv0 with ⟨⟨⟨hpkCanon, hsElem⟩, hpkWordElem⟩, hpairEq⟩
        set dec := (Decoder.unary.pair Decoder.bits).decode pk
        have hdecFst : dec.fst = n := by
          simpa only [blsParamIdx] using hpk0
        rw [hdecFst] at hpkCanon hsElem hpkWordElem hpairEq
        obtain ⟨σ, _, hσ⟩ := exists_decode₀_eq_some hsElem
        obtain ⟨u, _, hu⟩ := exists_decode₁_eq_some hpkWordElem
        have hpair' :
            P.pair (d n) σ (P.G₁.generator (d n)) = P.pair (d n) (H (d n) m) u := by
          apply P.GT.encode_injective (d n)
          rw [← P.pairEncoded_encode, ← P.pairEncoded_encode, hσ, hu]
          exact hpairEq
        have hdrop : ((Decoder.bits.pair Decoder.bits).decode pk).snd = dec.snd := by
          conv_lhs => rw [hpkCanon]
          simp only [Decoder.pair, encProd_apply, dropDelimited_delimit_append, Decoder.bits]
          rfl
        have hstepSig :
            blsAggregateStep P d n (some (P.G₀.encode (d n) accSig)) s =
              some (P.G₀.encode (d n) (accSig + σ)) := by
          simp only [blsAggregateStep, Option.elim_some, hsElem, ↓reduceIte]
          rw [← hσ]
          exact congrArg some (P.G₀.add_encode (d n) accSig σ)
        have hstepGT :
            blsAggregateVerifyStep P d H n (some (P.GT.encode (d n) accGT)) (pk, m) =
              some (P.GT.encode (d n) (accGT + P.pair (d n) (H (d n) m) u)) := by
          have hcond :
              ((pk ==
                  encProd encUnary encBits (n, ((Decoder.bits.pair Decoder.bits).decode pk).snd)) &&
                P.G₁Dec.isElem (d n, ((Decoder.bits.pair Decoder.bits).decode pk).snd)) = true := by
            rw [hdrop, Bool.and_eq_true, beq_iff_eq]
            exact ⟨hpkCanon, hpkWordElem⟩
          simp only [blsAggregateVerifyStep, Option.elim_some]
          rw [hcond]
          simp only [↓reduceIte, hdrop, ← hu, P.pairEncoded_encode]
          exact congrArg some (P.GT.add_encode (d n) accGT (P.pair (d n) (H (d n) m) u))
        have hacc' :
            P.pair (d n) (accSig + σ) (P.G₁.generator (d n)) =
              accGT + P.pair (d n) (H (d n) m) u := by
          rw [map_add, LinearMap.add_apply, hacc, hpair']
        have hparam' : ∀ pk' ∈ pks, blsParamIdx pk' = n :=
          fun pk' hmem => hparam pk' (List.mem_cons_of_mem _ hmem)
        have hver' :
            ∀ (i : ℕ) (hi₁ : i < pks.length) (hi₂ : i < ms.length) (hi₃ : i < sigs.length),
              blsBaseVerify P d H pks[i] ms[i] sigs[i] = true :=
          fun i hi₁ hi₂ hi₃ =>
            hver (i + 1) (Nat.succ_lt_succ hi₁) (Nat.succ_lt_succ hi₂) (Nat.succ_lt_succ hi₃)
        simpa only [List.foldl_cons, List.zip_cons_cons, hstepSig, hstepGT] using
          ih ms sigs hlen₁' hlen₂' hparam' hver' (accSig + σ)
            (accGT + P.pair (d n) (H (d n) m) u) hacc'

/-- Honest aggregate verification completeness for `naiveBLS`: for every equal-length vector of
signatures passing `base.verify` under public keys carrying parameter `n`, aggregating them passes
`aggregateVerify`. -/
theorem aggregateVerify_aggregate_naiveBLS (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {n : ℕ} {param : List Bool}
    (hparam : param ∈ (ProbComp.eval ((naiveBLS P d hd H hH).setup n)).support)
    {pks ms sigs : List (List Bool)} (hlen₁ : pks.length = ms.length)
    (hlen₂ : ms.length = sigs.length)
    (hpks : ∀ pk ∈ pks, blsParamIdx pk = n)
    (hver : ∀ (i : ℕ) (hi₁ : i < pks.length) (hi₂ : i < ms.length) (hi₃ : i < sigs.length),
      (naiveBLS P d hd H hH).base.verify pks[i] ms[i] sigs[i] = true)
    {sigAg : List Bool}
    (hsigAg : sigAg ∈
      (ProbComp.eval ((naiveBLS P d hd H hH).aggregate param pks ms sigs)).support) :
    (naiveBLS P d hd H hH).aggregateVerify param pks ms sigAg = true := by
  simp only [naiveBLS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hparam
  subst hparam
  have hidx : blsParamIdx (encProd encUnary P.G₀.encDesc (n, d n)) = n := by
    simp only [blsParamIdx, Decoder.pair, encProd_apply, undelimit_delimit_append, Decoder.unary,
      encUnary_apply, List.length_replicate]
  obtain ⟨totalSig, hfoldSig, hfoldGT⟩ := foldl_blsAggregate_and_verify P d H n pks ms sigs
    hlen₁ hlen₂ hpks hver 0 0 (by simp only [map_zero, LinearMap.zero_apply])
  simp only [naiveBLS_aggregate_eq, naiveBLSAggregateWord] at hsigAg
  rw [hidx] at hsigAg
  simp only [hfoldSig, Option.getD_some, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsigAg
  subst hsigAg
  simp only [naiveBLS_aggregateVerify_eq, naiveBLSAggregateVerify]
  rw [hidx]
  simp only [hfoldGT, Bool.and_eq_true, beq_iff_eq, isElem₀_encode, P.pairEncoded_encode, hlen₁,
    and_self]

/-- Deterministic strict PPT rogue-key adversary ([BonehShoup2023], Section 15.5.2, Attack Game
15.2): given target key `pk`, computes the rogue key `pk₂ = skAdv • g₁ - pk` (as
`skAdv • g₁ + (q - 1) • pk`), makes zero signing queries, and outputs
`([pk, pk₂], [msg, msg], skAdv • H(msg))`. -/
@[expose] def rogueKeyForger (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (skAdv : ℕ) (msg : List Bool) :
    ASIGForger :=
  fun ⟨⟨n, _⟩, pk⟩ =>
    let dn := d n
    let g₁ := P.G₁.encode dn (P.G₁.generator dn)
    let pkWord := ((Decoder.bits.pair Decoder.bits).decode pk).snd
    let advPK := P.G₁.smul (dn, skAdv, g₁)
    let invPk := P.G₁.smul (dn, P.G₀.order dn - 1, pkWord)
    let rogueWord := P.G₁.add (dn, advPK, invPk)
    let pk₂ := encProd encUnary encBits (n, rogueWord)
    let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
    pure ([pk, pk₂], [msg, msg], sigAg)

/-- `rogueKeyForger` is uniform strict oracle-PPT (`IsOraclePPTOn asigInputEnc asigOutputEnc`). -/
theorem isOraclePPT_rogueKeyForger (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool) :
    IsOraclePPTOn asigInputEnc asigOutputEnc (rogueKeyForger P d H skAdv msg) := by
  have ht := ComputableInPolyTime.id' (encIn := asigInputEnc)
  have hn : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool => x.fst.fst)
      asigInputEnc encUnary := ht.fst'.fst'
  have hdn : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool => d x.fst.fst)
      asigInputEnc P.G₀.encDesc := hd.comp hn
  have hpk : ComputableInPolyTime (fun x : (ℕ × List Bool) × List Bool => x.snd)
      asigInputEnc encBits := ht.snd'
  have hpkWord : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool => ((Decoder.bits.pair Decoder.bits).decode x.snd).snd)
      asigInputEnc encBits :=
    ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hpk).snd'
  have hg₁ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_generator P.G₁ hdn
  have hskAdv : ComputableInPolyTime (fun _ : (ℕ × List Bool) × List Bool => skAdv)
      asigInputEnc encNat := ComputableInPolyTime.const skAdv
  have hadvPK := PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₁.toFamily)
    hdn hskAdv hg₁
  have hord := PrimeOrderGroupFamily.computableInPolyTime_order_comp (F := P.G₀) hdn
  have hq1 := ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.const 1)
  have hinvPk := PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₁.toFamily)
    hdn hq1 hpkWord
  have hrogueWord := PrimeOrderGroupFamily.computableInPolyTime_add_comp (F := P.G₁.toFamily)
    hdn hadvPK hinvPk
  have hpk₂ := ComputableInPolyTime.encoding_comp (hn.prod hrogueWord)
  have hh := hH.comp (hdn.prod (ComputableInPolyTime.const msg))
  have hsigAg := PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₀) hdn hskAdv hh
  have hpks := (ComputableInPolyTime.cons encBits).comp
    (hpk.prod ((ComputableInPolyTime.cons encBits).comp
      (hpk₂.prod (ComputableInPolyTime.const ([] : List (List Bool)) (encOut := encList encBits)))))
  have hms : ComputableInPolyTime
      (fun _ : (ℕ × List Bool) × List Bool => [msg, msg])
      asigInputEnc (encList encBits) :=
    ComputableInPolyTime.const [msg, msg]
  have hout : ComputableInPolyTime
      (fun ⟨⟨n, _⟩, pk⟩ =>
        let dn := d n
        let g₁ := P.G₁.encode dn (P.G₁.generator dn)
        let pkWord := ((Decoder.bits.pair Decoder.bits).decode pk).snd
        let advPK := P.G₁.smul (dn, skAdv, g₁)
        let invPk := P.G₁.smul (dn, P.G₀.order dn - 1, pkWord)
        let rogueWord := P.G₁.add (dn, advPK, invPk)
        let pk₂ := encProd encUnary encBits (n, rogueWord)
        let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
        ([pk, pk₂], [msg, msg], sigAg))
      asigInputEnc asigOutputEnc := by
    convert hpks.prod (hms.prod hsigAg) using 1
    funext ⟨⟨n, param⟩, pk⟩
    rfl
  exact (hout.isOraclePPTOn :
    IsOraclePPTOn asigInputEnc asigOutputEnc (rogueKeyForger P d H skAdv msg))

/-- At every security parameter `n`, `rogueKeyForger` wins Attack Game 15.2 against `naiveBLS`
with exact success probability `1`. -/
theorem succProbability_asigGame_rogueKeyForger (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((naiveBLS P d hd H hH).asigGame (rogueKeyForger P d H skAdv msg) n)) =
      1 := by
  have hall : ∀ α : ℕ,
      let dn := d n
      let pkWord := P.G₁.smul (dn, α, P.G₁.encode dn (P.G₁.generator dn))
      let pk := encProd encUnary encBits (n, pkWord)
      let advPK := P.G₁.smul (dn, skAdv, P.G₁.encode dn (P.G₁.generator dn))
      let invPk := P.G₁.smul (dn, P.G₀.order dn - 1, pkWord)
      let rogueWord := P.G₁.add (dn, advPK, invPk)
      let pk₂ := encProd encUnary encBits (n, rogueWord)
      let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
      let param := encProd encUnary P.G₀.encDesc (n, dn)
      ((naiveBLS P d hd H hH).aggregateVerify param [pk, pk₂] [msg, msg] sigAg &&
        asigFresh pk [pk, pk₂] [msg, msg] []) = true := by
    intro α
    dsimp only
    set q := P.G₀.order (d n)
    set g₁ := P.G₁.generator (d n)
    set u : P.G₁.Carrier (d n) := (α : ZMod q) • g₁
    have hpkW : P.G₁.smul (d n, α, P.G₁.encode (d n) g₁) = P.G₁.encode (d n) u :=
      P.G₁.smul_encode (d n) α g₁
    have hneg1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
      have hpos : 1 ≤ q := (P.G₀.prime_order (d n)).one_lt.le
      rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hinvW : P.G₁.smul (d n, q - 1, P.G₁.encode (d n) u) = P.G₁.encode (d n) (-u) := by
      rw [P.G₁.smul_encode, hneg1, neg_one_smul]
    have hadvW : P.G₁.smul (d n, skAdv, P.G₁.encode (d n) g₁) =
        P.G₁.encode (d n) ((skAdv : ZMod q) • g₁) := P.G₁.smul_encode (d n) skAdv g₁
    have hrogW :
        P.G₁.add (d n, P.G₁.encode (d n) ((skAdv : ZMod q) • g₁), P.G₁.encode (d n) (-u)) =
          P.G₁.encode (d n) ((skAdv : ZMod q) • g₁ + (-u)) :=
      P.G₁.add_encode (d n) ((skAdv : ZMod q) • g₁) (-u)
    have hsigW : P.G₀.smul (d n, skAdv, P.G₀.encode (d n) (H (d n) msg)) =
        P.G₀.encode (d n) ((skAdv : ZMod q) • H (d n) msg) :=
      P.G₀.smul_encode (d n) skAdv (H (d n) msg)
    have hidx : blsParamIdx (encProd encUnary P.G₀.encDesc (n, d n)) = n := by
      simp only [blsParamIdx, Decoder.pair, encProd_apply, undelimit_delimit_append,
        Decoder.unary, encUnary_apply, List.length_replicate]
    have hdrop₁ :
        ((Decoder.bits.pair Decoder.bits).decode
            (encProd encUnary encBits (n, P.G₁.encode (d n) u))).snd =
          P.G₁.encode (d n) u := by
      simp only [Decoder.pair, encProd_apply, dropDelimited_delimit_append, Decoder.bits]
      rfl
    have hdrop₂ :
        ((Decoder.bits.pair Decoder.bits).decode
          (encProd encUnary encBits (n, P.G₁.encode (d n) ((skAdv : ZMod q) • g₁ + (-u))))).snd =
          P.G₁.encode (d n) ((skAdv : ZMod q) • g₁ + (-u)) := by
      simp only [Decoder.pair, encProd_apply, dropDelimited_delimit_append, Decoder.bits]
      rfl
    have hfold :
        ([encProd encUnary encBits (n, P.G₁.encode (d n) u),
            encProd encUnary encBits (n, P.G₁.encode (d n) ((skAdv : ZMod q) • g₁ + (-u)))].zip
            [msg, msg]).foldl
          (blsAggregateVerifyStep P d H n) (some (P.GT.encode (d n) 0)) =
          some (P.GT.encode (d n)
            (P.pair (d n) ((skAdv : ZMod q) • H (d n) msg) (P.G₁.generator (d n)))) := by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
        blsAggregateVerifyStep, Option.elim_some, hdrop₁, hdrop₂, beq_self_eq_true,
        isElem₁_encode, Bool.and_self, ↓reduceIte, P.pairEncoded_encode]
      rw [P.GT.add_encode, P.GT.add_encode]
      congr 2
      simp only [zero_add, ← map_add, add_add_neg_cancel'_right, LinearMap.map_smul,
        LinearMap.smul_apply, g₁]
    have hfresh :
        asigFresh (encProd encUnary encBits (n, P.G₁.encode (d n) u))
          [encProd encUnary encBits (n, P.G₁.encode (d n) u),
           encProd encUnary encBits (n, P.G₁.encode (d n) ((skAdv : ZMod q) • g₁ + (-u)))]
          [msg, msg] [] = true := by
      simp [asigFresh]
    rw [hpkW, hinvW, hadvW, hrogW, hsigW, hfresh, Bool.and_true]
    simp only [naiveBLS_aggregateVerify_eq, naiveBLSAggregateVerify]
    rw [hidx]
    simp only [hfold, isElem₀_encode, P.pairEncoded_encode, Bool.and_eq_true, beq_iff_eq,
      List.length_cons, and_self]
  have hsetup : ProbComp.eval ((naiveBLS P d hd H hH).setup n) =
      PMF.pure (encProd encUnary P.G₀.encDesc (n, d n)) := by
    simp only [naiveBLS, ProbComp.eval_pure]
  have hkey :
      ProbComp.eval ((naiveBLS P d hd H hH).base.keyGen n) =
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun α =>
          PMF.pure
            (encProd encUnary encBits
                (n, P.G₁.smul (d n, α, P.G₁.encode (d n) (P.G₁.generator (d n)))),
              encProd encUnary encNat (n, α)) := by
    simp only [naiveBLS, blsBase, ProbComp.eval_bind, ProbComp.eval_pure]
  have hdropFun : ∀ w : List Bool,
      ((Decoder.bits.pair Decoder.bits).decode (encProd encUnary encBits (n, w))).snd = w :=
    fun w => by
      simp only [Decoder.pair, encProd_apply, dropDelimited_delimit_append, Decoder.bits]
      rfl
  have heval :
      ProbComp.eval ((naiveBLS P d hd H hH).asigGame (rogueKeyForger P d H skAdv msg) n) =
        PMF.pure true := by
    simp only [asigGame, hsetup, hkey, rogueKeyForger, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.runState_pure, StateT.run_pure, PMF.bind_bind, PMF.pure_bind, hdropFun, hall,
      PMF.bind_const]
  simp only [Game.succProbability, heval, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Attack Game 15.2 / Definition 15.5 refutation (`[BonehShoup2023]`, Section 15.5.2, p. 632):**
naive BLS aggregate signatures (without proofs of possession or distinct-message enforcement) are
not `ASIG`-secure for any `BiDecodablePairingGroupFamily`, polynomial-time group schedule `d`, or
polynomial-time hash `H`. -/
theorem not_asig_naiveBLS (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ¬ (naiveBLS P d hd H hH).ASIG := by
  intro hASIG
  have hA := isOraclePPT_rogueKeyForger P hd hH 1 []
  have hneg := hASIG.negligible_succProbability (rogueKeyForger P d H 1 []) hA
  have hone : ∀ n, (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval ((naiveBLS P d hd H hH).asigGame (rogueKeyForger P d H 1 []) n)) :=
    fun n => (succProbability_asigGame_rogueKeyForger P hd hH 1 [] n).ge
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

end WordAggregateSignatureScheme

end Cslib.Crypto
