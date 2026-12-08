/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.WordAggregateSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Naive BLS aggregate signatures and the rogue-key attack

This module instantiates the **naive** Boneh–Lynn–Shacham (BLS) aggregate signature scheme
([BonehShoup2023], Section 15.5.2, equation (15.10), p. 630)—without message augmentation or
proofs of possession ([BonehShoup2023], Section 15.5.3)—as a `WordAggregateSignatureScheme` over a
`BiDecodablePairingGroupFamily` (`Cslib.Crypto.BiDecodablePairingGroupFamily`, imported from
`CslibFrontier.Crypto.Computational.Pairing.Decodable`), and formalizes the rogue public-key attack
([BonehShoup2023], Section 15.5.2.1, equation (15.12), p. 631) refuting aggregate unforgeability
(`not_asig_naiveBLS` : `¬ (naiveBLS P d hd H hH).ASIG`, refuting Attack Game 15.2 / Definition
15.5 of [BonehShoup2023], Section 15.5.2.2, p. 632, tracked in `#5739`).

Given a target public key `pk₁ = sk₁ • g₁ ∈ G₁`, the rogue-key adversary `rogueKeyForger` chooses
any scalar `skAdv : ℕ` and fresh message `msg`, publishes the rogue second key
`pk₂ = skAdv • g₁ - pk₁` (computed in word form as `skAdv • g₁ + (q - 1) • pk₁`) with no signing
queries, and outputs `([pk₁, pk₂], [msg, msg], skAdv • H(msg))`. By bilinearity of `P.pair`,
`e(skAdv • H(msg), g₁) = e(H(msg), pk₁) + e(H(msg), pk₂)`, so the forgery wins
`WordAggregateSignatureScheme.asigGame` with probability `1` at every security parameter `n`
(`succProbability_asigGame_rogueKeyForger`).

## Scope

* **Model and issue tracking (`#5739`):** Formalizes naive BLS aggregate signatures (`naiveBLS`)
  and the rogue-key attack (`rogueKeyForger`) directly against
  `WordAggregateSignatureScheme.ASIG` / `asigGame`
  (`CslibFrontier/Crypto/Computational/WordAggregateSignature.lean`) and `PairingGroupFamily` /
  `BiDecodablePairingGroupFamily` (`CslibFrontier/Crypto/Computational/Pairing.lean`,
  `CslibFrontier/Crypto/Computational/Pairing/Decodable.lean`), matching [BonehShoup2023],
  Section 15.5.2 (pp. 630–632). Single-user BLS EUF-CMA security is in
  `CslibFrontier/Crypto/Computational/Pairing/BLSSecurity.lean`; rogue-key defenses (message
  augmentation or proofs of possession, [BonehShoup2023], Section 15.5.3, pp. 633–634) are not
  formalized here.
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

* `Cslib.Crypto.WordAggregateSignatureScheme.naiveBLS`: naive BLS aggregate signature scheme
  ([BonehShoup2023], §15.5.2, eq. (15.10), p. 630) over a `BiDecodablePairingGroupFamily`.
* `Cslib.Crypto.WordAggregateSignatureScheme.rogueKeyForger`: deterministic strict PPT rogue-key
  forger over any `PairingGroupFamily`, computing `pk₂ = skAdv • g₁ - pk₁` ([BonehShoup2023],
  §15.5.2.1, eq. (15.12), p. 631).

## Main results

* `Cslib.Crypto.WordAggregateSignatureScheme.blsParamIdx_of_mem_support_blsBase_keyGen`: keys
  sampled by `blsBase.keyGen n` carry parameter tag `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.aggregateVerify_aggregate_naiveBLS`: completeness of
  aggregation on equal-length valid signatures whose public keys match parameter `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.isOraclePPT_rogueKeyForger`,
  `Cslib.Crypto.WordAggregateSignatureScheme.succProbability_asigGame_rogueKeyForger`: the
  rogue-key forger is strict oracle-PPT and succeeds with probability `1` at every `n`.
* `Cslib.Crypto.WordAggregateSignatureScheme.not_asig_naiveBLS`: naive BLS fails
  `WordAggregateSignatureScheme.ASIG` for every `BiDecodablePairingGroupFamily`, polynomial-time
  group schedule `d`, and polynomial-time hash `H` ([BonehShoup2023], §15.5.2.2, Attack Game 15.2 /
  Definition 15.5, p. 632).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.4 (Definition 15.2, p. 625) and Section 15.5.2 (equation (15.10), equation (15.12),
  Attack Game 15.2, Definition 15.5, pp. 630–632).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM AggregateSignature
open scoped NNReal ENNReal

namespace WordAggregateSignatureScheme

/-- Decode the unary parameter prefix of a word framed by `encProd encUnary _`. -/
@[expose] def blsParamIdx (w : List Bool) : ℕ :=
  ((Decoder.unary.pair Decoder.bits).decode w).fst

@[simp, nolint simpNF]
theorem blsParamIdx_enc {α : Type} (enc : α ↪ List Bool) (n : ℕ) (a : α) :
    blsParamIdx (encProd encUnary enc (n, a)) = n := by
  simp only [blsParamIdx, Decoder.pair, encProd_apply, undelimit_delimit_append, Decoder.unary,
    encUnary_apply, List.length_replicate]

@[local fun_prop]
private theorem computableInPolyTime_decodeUnaryBitsFst {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => ((Decoder.unary.pair Decoder.bits).decode (w a)).1) enc
      encUnary :=
  ((Decoder.unary.pair Decoder.bits).computableInPolyTime.comp hw).fst'

@[local fun_prop]
private theorem computableInPolyTime_decodeUnaryBitsSnd {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => ((Decoder.unary.pair Decoder.bits).decode (w a)).2) enc
      encBits :=
  ((Decoder.unary.pair Decoder.bits).computableInPolyTime.comp hw).snd'

@[local fun_prop]
private theorem computableInPolyTime_decodeUnaryNatFst {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => ((Decoder.unary.pair Decoder.nat).decode (w a)).1) enc
      encUnary :=
  ((Decoder.unary.pair Decoder.nat).computableInPolyTime.comp hw).fst'

@[local fun_prop]
private theorem computableInPolyTime_decodeUnaryNatSnd {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => ((Decoder.unary.pair Decoder.nat).decode (w a)).2) enc
      encNat :=
  ((Decoder.unary.pair Decoder.nat).computableInPolyTime.comp hw).snd'

@[local fun_prop]
private theorem computableInPolyTime_blsParamIdx_app {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => blsParamIdx (w a)) enc encUnary :=
  ((Decoder.unary.pair Decoder.bits).computableInPolyTime.comp hw).fst'

@[local fun_prop]
private theorem computableInPolyTime_companionAdd {F : PrimeOrderGroupFamily} (C : F.Companion)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {x y : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => C.add (d a, x a, y a)) enc encBits :=
  PrimeOrderGroupFamily.computableInPolyTime_add_comp (F := C.toFamily) hd hx hy

@[local fun_prop]
private theorem computableInPolyTime_companionSmul {F : PrimeOrderGroupFamily} (C : F.Companion)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {k : α → ℕ} {x : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hk : ComputableInPolyTime k enc encNat)
    (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a => C.smul (d a, k a, x a)) enc encBits :=
  PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := C.toFamily) hd hk hx

@[local fun_prop]
private theorem computableInPolyTime_pairEncoded_app (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {u v : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc) (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => P.pairEncoded (d a, u a, v a)) enc encBits :=
  P.computableInPolyTime_pairEncoded.comp (hd.prod (hu.prod hv))

@[local fun_prop]
private theorem computableInPolyTime_encProdUnaryBits {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ × List Bool} (hf : ComputableInPolyTime f enc (encProd encUnary encBits)) :
    ComputableInPolyTime (fun a => encProd encUnary encBits (f a)) enc encBits :=
  ComputableInPolyTime.encoding_comp hf

@[local fun_prop]
private theorem computableInPolyTime_encProdUnaryDesc (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {f : α → ℕ × F.Desc}
    (hf : ComputableInPolyTime f enc (encProd encUnary F.encDesc)) :
    ComputableInPolyTime (fun a => encProd encUnary F.encDesc (f a)) enc encBits :=
  ComputableInPolyTime.encoding_comp hf

@[local fun_prop]
private theorem computableInPolyTime_optionSome_app {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f enc encB) :
    ComputableInPolyTime (fun a => some (f a)) enc (encSilentOption encB) :=
  (ComputableInPolyTime.optionSome encB).comp hf

@[local fun_prop]
private theorem computableInPolyTime_optionNone {α β : Type} {enc : α ↪ List Bool}
    (encB : β ↪ List Bool) :
    ComputableInPolyTime (fun _ : α => (none : Option β)) enc (encSilentOption encB) :=
  ComputableInPolyTime.const none

private def optionGroupStep {α : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (elem : ℕ → α → Option (List Bool)) (n : ℕ) (acc : Option (List Bool)) (a : α) :
    Option (List Bool) :=
  acc.elim none fun accW =>
    (elem n a).elim none fun elemW => some (F.add (d n, accW, elemW))

private theorem optionGroupStep_inv {α : Type} {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {elem : ℕ → α → Option (List Bool)}
    (helem : ∀ n a w, elem n a = some w → ∃ y : F.Carrier (d n), w = F.encode (d n) y)
    {n : ℕ} {acc : Option (List Bool)} {a : α}
    (hacc : acc = none ∨ ∃ x : F.Carrier (d n), acc = some (F.encode (d n) x)) :
    optionGroupStep F d elem n acc a = none ∨
      ∃ y : F.Carrier (d n), optionGroupStep F d elem n acc a = some (F.encode (d n) y) := by
  rcases hacc with rfl | ⟨x, rfl⟩
  · exact Or.inl rfl
  · cases heq : elem n a with
    | none => simp [optionGroupStep, heq]
    | some w =>
      obtain ⟨y, rfl⟩ := helem n a w heq
      exact Or.inr ⟨x + y, by simp [optionGroupStep, heq, F.add_encode]⟩

private def blsAggregateElem (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) (sig : List Bool) : Option (List Bool) :=
  if P.isElem₀ (d n, sig) then some sig else none

private def blsVerifyElem (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n : ℕ) (pair : List Bool × List Bool) : Option (List Bool) :=
  let dn := d n
  let pkWord := ((Decoder.unary.pair Decoder.bits).decode pair.fst).snd
  if (pair.fst == encProd encUnary encBits (n, pkWord)) && P.isElem₁ (dn, pkWord) then
    some (P.pairEncoded (dn, P.G₀.encode dn (H dn pair.snd), pkWord))
  else
    none

private def blsAggregateStep (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (acc : Option (List Bool)) (sig : List Bool) : Option (List Bool) :=
  optionGroupStep P.G₀ d (blsAggregateElem P d) n acc sig

private def blsAggregateVerifyStep (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (n : ℕ)
    (acc : Option (List Bool)) (pair : List Bool × List Bool) : Option (List Bool) :=
  optionGroupStep P.GT.toFamily d (blsVerifyElem P d H) n acc pair

private theorem blsAggregateStep_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) :
    blsAggregateStep P d n = fun acc sig => acc.elim none fun accW =>
      (if P.isElem₀ (d n, sig) then some sig else none).elim none fun elemW =>
        some (P.G₀.add (d n, accW, elemW)) := rfl

private theorem blsAggregateVerifyStep_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (n : ℕ) :
    blsAggregateVerifyStep P d H n = fun acc pair => acc.elim none fun accW =>
      (let pkWord := ((Decoder.unary.pair Decoder.bits).decode pair.fst).snd
       if (pair.fst == encProd encUnary encBits (n, pkWord)) && P.isElem₁ (d n, pkWord) then
         some (P.pairEncoded (d n, P.G₀.encode (d n) (H (d n) pair.snd), pkWord))
       else none).elim none fun elemW => some (P.GT.add (d n, accW, elemW)) := rfl

/-- Single-signature verification predicate for naive BLS signatures. -/
@[expose] def blsBaseVerify (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (pk msg sig : List Bool) : Bool :=
  let dec := (Decoder.unary.pair Decoder.bits).decode pk
  let dn := d dec.fst
  let g₁ := P.G₁.encode dn (P.G₁.generator dn)
  let h := P.G₀.encode dn (H dn msg)
  (pk == encProd encUnary encBits (dec.fst, dec.snd)) &&
    P.isElem₀ (dn, sig) &&
    P.isElem₁ (dn, dec.snd) &&
    (P.pairEncoded (dn, sig, g₁) == P.pairEncoded (dn, h, dec.snd))

/-- Deterministic aggregate signature computation for naive BLS. -/
@[expose] def naiveBLSAggregateWord (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (param : List Bool) (sigs : List (List Bool)) : List Bool :=
  let n := blsParamIdx param
  let dn := d n
  (sigs.foldl
    (fun acc sig => acc.elim none fun accW =>
      (if P.isElem₀ (dn, sig) then some sig else none).elim none fun elemW =>
        some (P.G₀.add (dn, accW, elemW)))
    (some (P.G₀.encode dn 0))).getD (P.G₀.encode dn 0)

/-- Deterministic aggregate signature verification predicate for naive BLS. -/
@[expose] def naiveBLSAggregateVerify (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (param : List Bool)
    (pks ms : List (List Bool)) (sigAg : List Bool) : Bool :=
  let n := blsParamIdx param
  let dn := d n
  let g₁ := P.G₁.encode dn (P.G₁.generator dn)
  let accOpt := (pks.zip ms).foldl
    (fun acc pair => acc.elim none fun accW =>
      (let pkWord := ((Decoder.unary.pair Decoder.bits).decode pair.fst).snd
       if (pair.fst == encProd encUnary encBits (n, pkWord)) && P.isElem₁ (dn, pkWord) then
         some (P.pairEncoded (dn, P.G₀.encode dn (H dn pair.snd), pkWord))
       else none).elim none fun elemW => some (P.GT.add (dn, accW, elemW)))
    (some (P.GT.encode dn 0))
  (param == encProd encUnary P.G₀.encDesc (n, dn)) &&
    (pks.length == ms.length) &&
    P.isElem₀ (dn, sigAg) &&
    (accOpt == some (P.pairEncoded (dn, sigAg, g₁)))

private theorem computableInPolyTime_lenBound (c k : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {encD : α → List Bool} (hD : ComputableInPolyTime encD encIn encBits) :
    ComputableInPolyTime (fun x => c * ((encD x).length + 1) ^ k + 1) encIn encUnary := by
  have hplus := ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits_comp hD)
    (.const 1)
  have hmul := ComputableInPolyTime.unary_mul' (.const c)
    ((ComputableInPolyTime.unary_pow k).comp hplus)
  exact ComputableInPolyTime.unary_add' hmul (.const 1)

private theorem computableInPolyTime_optionGroupFold
    {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL]
    (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {elem : ℕ → α → Option (List Bool)}
    (helemPoly : ComputableInPolyTime (fun p : ℕ × α => elem p.1 p.2)
      (encProd encUnary encA) (encSilentOption encBits))
    (helem : ∀ n a w, elem n a = some w → ∃ y : F.Carrier (d n), w = F.encode (d n) y)
    {par : γ → ℕ} {list : γ → List α}
    (hpar : ComputableInPolyTime par encIn encUnary)
    (hlist : ComputableInPolyTime list encIn encL) :
    ComputableInPolyTime
      (fun x => (list x).foldl (optionGroupStep F d elem (par x)) (some (F.encode (d (par x)) 0)))
      encIn (encSilentOption encBits) := by
  obtain ⟨c, k, hc⟩ := F.exists_length_encode_le
  have hdn : ComputableInPolyTime (fun x => d (par x)) encIn F.encDesc := by polytime
  have hinit : ComputableInPolyTime (fun x => some (F.encode (d (par x)) 0))
      encIn (encSilentOption encBits) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Option (List Bool)) × α => optionGroupStep F d elem q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encSilentOption encBits)) encA) (encSilentOption encBits) := by
    let encQ := encProd (encProd encUnary (encSilentOption encBits)) encA
    have helemQ : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × α) × List Bool => elem p.1.1.1 p.1.2)
        (encProd encQ encBits) (encSilentOption encBits) :=
      helemPoly.comp (by polytime : ComputableInPolyTime
        (fun p : ((ℕ × Option (List Bool)) × α) × List Bool => (p.1.1.1, p.1.2))
        (encProd encQ encBits) (encProd encUnary encA))
    have haddR : ComputableInPolyTime
        (fun r : (((ℕ × Option (List Bool)) × α) × List Bool) × List Bool =>
          some (F.add (d r.1.1.1.1, r.1.2, r.2)))
        (encProd (encProd encQ encBits) encBits) (encSilentOption encBits) := by
      have := hd
      polytime
    have hinner := helemQ.optionElimWithInput
      (body := fun p elemW => some (F.add (d p.1.1.1, p.2, elemW)))
      (ComputableInPolyTime.const none) haddR
    have haccQ : ComputableInPolyTime
        (fun q : (ℕ × Option (List Bool)) × α => q.1.2) encQ (encSilentOption encBits) := by
      fun_prop
    exact (haccQ.optionElimWithInput (ComputableInPolyTime.const none) hinner).of_enc_eq
      fun _ => rfl
  refine ComputableInPolyTime.foldlWith_inv hpar hlist hinit hstep
    (fun x acc => acc = none ∨ ∃ y : F.Carrier (d (par x)), acc = some (F.encode (d (par x)) y))
    (fun x => Or.inr ⟨0, rfl⟩) (fun _ _ _ _ hacc => optionGroupStep_inv helem hacc)
    (computableInPolyTime_lenBound c k (.encoding_comp hdn)).polyBounded
    fun x acc hacc => length_encOption_le encBits fun w hw => ?_
  rcases hacc with rfl | ⟨y, hy⟩
  · cases hw
  · exact Option.some.inj (hy.symm.trans hw) ▸ hc (d (par x)) y

private theorem computableInPolyTime_blsBaseVerify (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => blsBaseVerify P d H t.fst t.snd.fst t.snd.snd)
      (encProd encBits (encProd encBits encBits)) encBool := by
  let encT := encProd encBits (encProd encBits encBits)
  have := hd
  have := hH
  have hcanon : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool =>
      t.1 == encProd encUnary encBits
        (((Decoder.unary.pair Decoder.bits).decode t.1).1,
         ((Decoder.unary.pair Decoder.bits).decode t.1).2)) encT encBool :=
    ComputableInPolyTime.beq (by polytime) (by polytime)
  have hp : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool =>
      P.pairEncoded (d ((Decoder.unary.pair Decoder.bits).decode t.1).1, t.2.2,
        P.G₁.encode (d ((Decoder.unary.pair Decoder.bits).decode t.1).1)
          (P.G₁.generator (d ((Decoder.unary.pair Decoder.bits).decode t.1).1))) ==
      P.pairEncoded (d ((Decoder.unary.pair Decoder.bits).decode t.1).1,
        P.G₀.encode (d ((Decoder.unary.pair Decoder.bits).decode t.1).1)
          (H (d ((Decoder.unary.pair Decoder.bits).decode t.1).1) t.2.1),
        ((Decoder.unary.pair Decoder.bits).decode t.1).2)) encT encBool :=
    ComputableInPolyTime.beq (by polytime) (by polytime)
  exact ((hcanon.bool_and' (by polytime)).bool_and' (by polytime)).bool_and' hp

private theorem computableInPolyTime_naiveBLSAggregateWord (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List (List Bool) =>
        naiveBLSAggregateWord P d t.fst t.snd.snd.snd)
      (encProd encBits (encProd (encList encBits) (encProd (encList encBits) (encList encBits))))
      encBits := by
  let encT := encProd encBits
    (encProd (encList encBits) (encProd (encList encBits) (encList encBits)))
  have helemPoly : ComputableInPolyTime
      (fun q : ℕ × List Bool => blsAggregateElem P d q.1 q.2)
      (encProd encUnary encBits) (encSilentOption encBits) := by
    have := hd
    polytime [blsAggregateElem]
  have helem : ∀ n sig w, blsAggregateElem P d n sig = some w →
      ∃ y : P.G₀.Carrier (d n), w = P.G₀.encode (d n) y := by
    intro n sig w hw
    dsimp only [blsAggregateElem] at hw
    split_ifs at hw with his
    obtain ⟨y, _, hy⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem his
    change P.G₀.Carrier (d n) at y
    change P.G₀.encode (d n) y = sig at hy
    exact ⟨y, by rw [← Option.some.inj hw, hy]⟩
  have hpar : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List (List Bool) =>
        blsParamIdx t.1) encT encUnary := by fun_prop
  have hlist : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List (List Bool) => t.2.2.2)
      encT (encList encBits) := by fun_prop
  have hfold := computableInPolyTime_optionGroupFold P.G₀ hd helemPoly helem hpar hlist
  have hdef : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List (List Bool) =>
        P.G₀.encode (d (blsParamIdx t.1)) 0) encT encBits := by
    have := hd
    fun_prop
  exact (hfold.optionGetDWithInput hdef).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_blsVerifyElem (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => blsVerifyElem P d H q.1 q.2)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  let encQ := encProd encUnary (encProd encBits encBits)
  have := hd
  have hcanon : ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) =>
      q.2.1 == encProd encUnary encBits
        (q.1, ((Decoder.unary.pair Decoder.bits).decode q.2.1).2)) encQ encBool :=
    ComputableInPolyTime.beq (by polytime) (by polytime)
  have hh : ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) =>
      P.G₀.encode (d q.1) (H (d q.1) q.2.2)) encQ encBits :=
    hH.comp ((hd.comp (by polytime :
      ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => q.1) encQ encUnary)).prod
      (by polytime :
        ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => q.2.2) encQ encBits))
  have hsome : ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) =>
      some (P.pairEncoded (d q.1, P.G₀.encode (d q.1) (H (d q.1) q.2.2),
        ((Decoder.unary.pair Decoder.bits).decode q.2.1).2)))
      encQ (encSilentOption encBits) := by polytime
  exact (hcanon.bool_and' (by polytime)).ite hsome (.const none)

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
  let encT := encProd encBits (encProd (encList encBits) (encProd (encList encBits) encBits))
  have helem : ∀ n pr w, blsVerifyElem P d H n pr = some w →
      ∃ z : P.GT.Carrier (d n), w = P.GT.encode (d n) z := by
    intro n pr w hw
    dsimp only [blsVerifyElem] at hw
    split_ifs at hw with hcond
    obtain ⟨u, _, hu⟩ :=
      P.G₁Dec.exists_decode_eq_some_of_isElem (Bool.and_eq_true _ _ |>.mp hcond).2
    change P.G₁.Carrier (d n) at u
    change P.G₁.encode (d n) u = _ at hu
    refine ⟨P.pair (d n) (H (d n) pr.2) u, ?_⟩
    rw [← Option.some.inj hw, ← hu, P.pairEncoded_encode]
  have hpar : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        blsParamIdx t.1) encT encUnary := by fun_prop
  have hlist : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        t.2.1.zip t.2.2.1) encT (encList (encProd encBits encBits)) := by polytime
  have hfold : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        (t.2.1.zip t.2.2.1).foldl (blsAggregateVerifyStep P d H (blsParamIdx t.1))
          (some (P.GT.encode (d (blsParamIdx t.1)) 0)))
      encT (encSilentOption encBits) :=
    computableInPolyTime_optionGroupFold P.GT.toFamily hd
      (computableInPolyTime_blsVerifyElem P hd hH) helem hpar hlist
  have := hd
  have hparamEq : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        t.1 == encProd encUnary P.G₀.encDesc (blsParamIdx t.1, d (blsParamIdx t.1)))
      encT encBool := by fun_prop
  have hlenEq : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        t.2.1.length == t.2.2.1.length) encT encBool :=
    ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encBits).comp (by fun_prop))
      ((ComputableInPolyTime.length_list encBits).comp (by fun_prop))
  have his0 : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        P.isElem₀ (d (blsParamIdx t.1), t.2.2.2)) encT encBool := by fun_prop
  have hrhs : ComputableInPolyTime
      (fun t : List Bool × List (List Bool) × List (List Bool) × List Bool =>
        some (P.pairEncoded (d (blsParamIdx t.1), t.2.2.2,
          P.G₁.encode (d (blsParamIdx t.1)) (P.G₁.generator (d (blsParamIdx t.1))))))
      encT (encSilentOption encBits) := by fun_prop
  exact ((hparamEq.bool_and' hlenEq).bool_and' his0).bool_and'
    (ComputableInPolyTime.beq hfold hrhs)

private theorem blsBase_keyGen_ppt (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) fun n => do
      let dn := d n
      let α ← P.G₀.sampleExp n dn
      let pkWord := P.G₁.smul (dn, α, P.G₁.encode dn (P.G₁.generator dn))
      return (encProd encUnary encBits (n, pkWord), encProd encUnary encNat (n, α)) := by
  have hS : IsPPTOn encUnary encNat fun n => P.G₀.sampleExp n (d n) :=
    P.G₀.isPPTOn_sampleExp .id' hd
  refine hS.bind_with ?_
  have := hd
  exact ComputableInPolyTime.isPPTOn (by fun_prop : ComputableInPolyTime
    (fun p : ℕ × ℕ => (encProd encUnary encBits (p.1, P.G₁.smul (d p.1, p.2,
        P.G₁.encode (d p.1) (P.G₁.generator (d p.1)))),
      encProd encUnary encNat (p.1, p.2)))
    (encProd encUnary encNat) (encProd encBits encBits))

private theorem blsBase_sign_ppt (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    IsPPTOn (encProd encBits encBits) encBits fun p =>
      let dec := (Decoder.unary.pair Decoder.nat).decode p.1
      let dn := d dec.fst
      pure (P.G₀.smul (dn, dec.snd, P.G₀.encode dn (H dn p.2))) := by
  have := hd
  have hh : ComputableInPolyTime (fun p : List Bool × List Bool =>
      P.G₀.encode (d ((Decoder.unary.pair Decoder.nat).decode p.1).1)
        (H (d ((Decoder.unary.pair Decoder.nat).decode p.1).1) p.2))
      (encProd encBits encBits) encBits :=
    hH.comp (by polytime : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (d ((Decoder.unary.pair Decoder.nat).decode p.1).1, p.2))
      (encProd encBits encBits) (encProd P.G₀.encDesc encBits))
  exact ComputableInPolyTime.isPPTOn (by polytime : ComputableInPolyTime
    (fun p : List Bool × List Bool =>
      P.G₀.smul (d ((Decoder.unary.pair Decoder.nat).decode p.1).1,
        ((Decoder.unary.pair Decoder.nat).decode p.1).2,
        P.G₀.encode (d ((Decoder.unary.pair Decoder.nat).decode p.1).1)
          (H (d ((Decoder.unary.pair Decoder.nat).decode p.1).1) p.2)))
    (encProd encBits encBits) encBits)

private theorem blsBase_verify_sign (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n : ℕ) (pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (do
      let dn := d n
      let α ← P.G₀.sampleExp n dn
      let pkWord := P.G₁.smul (dn, α, P.G₁.encode dn (P.G₁.generator dn))
      return (encProd encUnary encBits (n, pkWord), encProd encUnary encNat (n, α))).eval.support)
    (msg sig : List Bool)
    (hsig : sig ∈ (let dec := (Decoder.unary.pair Decoder.nat).decode sk
      let dn := d dec.fst
      (pure (P.G₀.smul (dn, dec.snd, P.G₀.encode dn (H dn msg))) :
        ProbComp (List Bool))).eval.support) :
    blsBaseVerify P d H pk msg sig = true := by
  supp_cases hkeys with ⟨α, _, rfl, rfl⟩
  have hdecSk : (Decoder.unary.pair Decoder.nat).decode (encProd encUnary encNat (n, α)) =
      (n, α) :=
    Decoder.decode_enc _ _
  supp_cases hsig
  have hdecPk : (Decoder.unary.pair Decoder.bits).decode
      (encProd encUnary encBits
        (n, P.G₁.smul (d n, α, P.G₁.encode (d n) (P.G₁.generator (d n))))) =
      (n, P.G₁.smul (d n, α, P.G₁.encode (d n) (P.G₁.generator (d n)))) :=
    Decoder.decode_enc _ _
  dsimp only [blsBaseVerify]
  rw [hdecSk, hdecPk]
  have hs : P.isElem₀ (d n, P.G₀.encode (d n)
      ((α : ZMod (P.G₀.order (d n))) • H (d n) msg)) = true :=
    P.toDecodableG₀.isElem_encode (d n) _
  have hpk : P.isElem₁ (d n, P.G₁.encode (d n)
      ((α : ZMod (P.G₀.order (d n))) • P.G₁.generator (d n))) = true :=
    P.G₁Dec.isElem_encode (d n) _
  simp only [beq_self_eq_true, P.G₁.smul_encode, P.G₀.smul_encode,
    hs, hpk, P.pairEncoded_encode, LinearMap.map_smul, LinearMap.smul_apply, Bool.and_self]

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
  keyGen_ppt := blsBase_keyGen_ppt P d hd
  sign_ppt := blsBase_sign_ppt P d hd H hH
  verify_polyTime := computableInPolyTime_blsBaseVerify P hd hH
  verify_sign := blsBase_verify_sign P d H

/-- Naive BLS aggregate signature scheme ([BonehShoup2023], Section 15.5.2, equation (15.10),
p. 630, without message augmentation or proofs of possession) instantiated as a
`WordAggregateSignatureScheme` over a `BiDecodablePairingGroupFamily`. -/
noncomputable def naiveBLS (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    WordAggregateSignatureScheme where
  setup n := pure (encProd encUnary P.G₀.encDesc (n, d n))
  setup_ppt := (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'.prod hd)).isPPTOn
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

/-- Public keys sampled by `(blsBase P d hd H hH).keyGen n` carry unary parameter tag `n`. -/
theorem blsParamIdx_of_mem_support_blsBase_keyGen (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {n : ℕ} {pk sk : List Bool}
    (hmem : (pk, sk) ∈ (ProbComp.eval ((blsBase P d hd H hH).keyGen n)).support) :
    blsParamIdx pk = n := by
  supp_cases hmem [blsBase]
  exact blsParamIdx_enc _ _ _

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).setup`. -/
theorem naiveBLS_setup_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) (n : ℕ) :
    (naiveBLS P d hd H hH).setup n = pure (encProd encUnary P.G₀.encDesc (n, d n)) := by
  simp only [naiveBLS]

/-- Definitional equation unfolding `(naiveBLS P d hd H hH).base` to `blsBase`. -/
theorem naiveBLS_base_eq (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    (naiveBLS P d hd H hH).base = blsBase P d hd H hH := by
  simp only [naiveBLS]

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

/-- `naiveBLSAggregateVerify` rejects non-canonical or mismatched setup parameters. -/
theorem naiveBLSAggregateVerify_eq_false_of_param_ne (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    {param : List Bool} {pks ms : List (List Bool)} {sigAg : List Bool}
    (h : param ≠ encProd encUnary P.G₀.encDesc (blsParamIdx param, d (blsParamIdx param))) :
    naiveBLSAggregateVerify P d H param pks ms sigAg = false := by
  have hb : (param == encProd encUnary P.G₀.encDesc (blsParamIdx param, d (blsParamIdx param))) =
      false := beq_false_of_ne h
  simp only [naiveBLSAggregateVerify, hb, Bool.false_and]

/-- `naiveBLSAggregateVerify` rejects mismatched public-key and message list lengths. -/
theorem naiveBLSAggregateVerify_eq_false_of_length_ne (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    {param : List Bool} {pks ms : List (List Bool)} {sigAg : List Bool}
    (h : pks.length ≠ ms.length) :
    naiveBLSAggregateVerify P d H param pks ms sigAg = false := by
  have hb : (pks.length == ms.length) = false := beq_false_of_ne h
  simp only [naiveBLSAggregateVerify, hb, Bool.and_false, Bool.false_and]

/-- `naiveBLSAggregateVerify` rejects non-canonical or out-of-group aggregate signatures. -/
theorem naiveBLSAggregateVerify_eq_false_of_not_isElem₀ (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    {param : List Bool} {pks ms : List (List Bool)} {sigAg : List Bool}
    (h : P.isElem₀ (d (blsParamIdx param), sigAg) = false) :
    naiveBLSAggregateVerify P d H param pks ms sigAg = false := by
  simp only [naiveBLSAggregateVerify, h, Bool.and_false, Bool.false_and]

private theorem blsAggregateStep_encode (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (n : ℕ) (a b : P.G₀.Carrier (d n)) :
    blsAggregateStep P d n (some (P.G₀.encode (d n) a)) (P.G₀.encode (d n) b) =
      some (P.G₀.encode (d n) (a + b)) := by
  have hb : P.isElem₀ (d n, P.G₀.encode (d n) b) = true := P.toDecodableG₀.isElem_encode (d n) b
  simp only [blsAggregateStep, optionGroupStep, blsAggregateElem, Option.elim_some,
    hb, ↓reduceIte, P.G₀.add_encode]

private theorem blsAggregateVerifyStep_encode (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (n : ℕ)
    (z : P.GT.Carrier (d n)) (u : P.G₁.Carrier (d n)) (m : List Bool) :
    blsAggregateVerifyStep P d H n (some (P.GT.encode (d n) z))
        (encProd encUnary encBits (n, P.G₁.encode (d n) u), m) =
      some (P.GT.encode (d n) (z + P.pair (d n) (H (d n) m) u)) := by
  have hdec : (Decoder.unary.pair Decoder.bits).decode
      (encProd encUnary encBits (n, P.G₁.encode (d n) u)) = (n, P.G₁.encode (d n) u) :=
    Decoder.decode_enc _ _
  have hu : P.isElem₁ (d n, P.G₁.encode (d n) u) = true := P.G₁Dec.isElem_encode (d n) u
  simp only [blsAggregateVerifyStep, optionGroupStep, blsVerifyElem, Option.elim_some, hdec,
    beq_self_eq_true, hu, Bool.and_self, ↓reduceIte, P.pairEncoded_encode, P.GT.add_encode]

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
        have hv0 := hver 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        dsimp only [blsBaseVerify] at hv0
        simp only [List.getElem_cons_zero, Bool.and_eq_true, beq_iff_eq] at hv0
        rcases hv0 with ⟨⟨⟨hpkCanon, hsElem⟩, hpkWordElem⟩, hpairEq⟩
        have hdecFst : ((Decoder.unary.pair Decoder.bits).decode pk).fst = n :=
          hparam pk List.mem_cons_self
        rw [hdecFst] at hpkCanon hsElem hpkWordElem hpairEq
        obtain ⟨σ, _, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hsElem
        obtain ⟨u, _, hu⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem hpkWordElem
        change P.G₀.Carrier (d n) at σ
        change P.G₀.encode (d n) σ = s at hσ
        change P.G₁.Carrier (d n) at u
        change P.G₁.encode (d n) u = _ at hu
        subst hσ
        have hpair' : P.pair (d n) σ (P.G₁.generator (d n)) = P.pair (d n) (H (d n) m) u := by
          apply P.GT.encode_injective (d n)
          simpa only [P.pairEncoded_encode, ← hu] using hpairEq
        rw [← hu] at hpkCanon
        subst hpkCanon
        simpa only [List.foldl_cons, List.zip_cons_cons, blsAggregateStep_encode,
          blsAggregateVerifyStep_encode] using
          ih ms sigs (by simpa using hlen₁) (by simpa using hlen₂)
            (fun pk' hmem => hparam pk' (List.mem_cons_of_mem _ hmem))
            (fun i h₁ h₂ h₃ => hver (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
              (Nat.succ_lt_succ h₃))
            (accSig + σ) (accGT + P.pair (d n) (H (d n) m) u)
            (by rw [map_add, LinearMap.add_apply, hacc, hpair'])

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
  supp_cases hparam [naiveBLS]
  obtain ⟨totalSig, hfoldSig, hfoldGT⟩ := foldl_blsAggregate_and_verify P d H n pks ms sigs
    hlen₁ hlen₂ hpks hver 0 0 (by simp only [map_zero, LinearMap.zero_apply])
  rw [blsAggregateStep_eq] at hfoldSig
  supp_cases hsigAg [naiveBLS_aggregate_eq, naiveBLSAggregateWord]
  simp only [naiveBLS_aggregateVerify_eq, naiveBLSAggregateVerify]
  rw [blsParamIdx_enc, hfoldSig, Option.getD_some]
  rw [blsAggregateVerifyStep_eq] at hfoldGT
  rw [hfoldGT]
  have hsig : P.isElem₀ (d n, P.G₀.encode (d n) totalSig) = true :=
    P.toDecodableG₀.isElem_encode (d n) totalSig
  simp only [Bool.and_eq_true, beq_iff_eq, hsig, P.pairEncoded_encode, hlen₁, and_self]

/-- Deterministic strict PPT rogue-key adversary ([BonehShoup2023], Section 15.5.2.1, equation
(15.12), p. 631): given target key `pk`, computes the rogue key `pk₂ = skAdv • g₁ - pk` (as
`skAdv • g₁ + (q - 1) • pk`), makes zero signing queries, and outputs
`([pk, pk₂], [msg, msg], skAdv • H(msg))`. -/
@[expose] def rogueKeyForger (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (skAdv : ℕ) (msg : List Bool) :
    ASIGForger :=
  fun ⟨⟨n, _⟩, pk⟩ =>
    let dn := d n
    let g₁ := P.G₁.encode dn (P.G₁.generator dn)
    let pkWord := ((Decoder.unary.pair Decoder.bits).decode pk).snd
    let advPK := P.G₁.smul (dn, skAdv, g₁)
    let invPk := P.G₁.smul (dn, P.G₀.order dn - 1, pkWord)
    let rogueWord := P.G₁.add (dn, advPK, invPk)
    let pk₂ := encProd encUnary encBits (n, rogueWord)
    let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
    pure ([pk, pk₂], [msg, msg], sigAg)

/-- `rogueKeyForger` is uniform strict oracle-PPT (`IsOraclePPTOn asigInputEnc asigOutputEnc`). -/
theorem isOraclePPT_rogueKeyForger (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool) :
    IsOraclePPTOn asigInputEnc asigOutputEnc (rogueKeyForger P d H skAdv msg) := by
  have := hd
  have := hH
  let outFn : (ℕ × List Bool) × List Bool →
      List (List Bool) × List (List Bool) × List Bool := fun x =>
    let n := x.1.1
    let dn := d n
    let pkWord := ((Decoder.unary.pair Decoder.bits).decode x.2).snd
    let rogueWord := P.G₁.add (dn, P.G₁.smul (dn, skAdv, P.G₁.encode dn (P.G₁.generator dn)),
      P.G₁.smul (dn, P.G₀.order dn - 1, pkWord))
    ([x.2, encProd encUnary encBits (n, rogueWord)], [msg, msg],
      P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg)))
  have hout : ComputableInPolyTime outFn asigInputEnc asigOutputEnc := by polytime [outFn]
  have hEq : rogueKeyForger P d H skAdv msg = fun x => pure (outFn x) := by
    funext ⟨⟨n, _⟩, pk⟩
    rfl
  rw [hEq]
  exact hout.isOraclePPTOn

/-- Concrete rogue-key verification witness: pairing any target key word `u : P.G₁.Carrier (d n)`
with `pk₂ = (skAdv • g₁) + (q - 1) • u` passes `naiveBLSAggregateVerify` on `[msg, msg]` with
`sigAg = skAdv • H(msg)`. -/
theorem aggregateVerify_naiveBLS_roguePair (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n skAdv : ℕ) (u : P.G₁.Carrier (d n)) (msg : List Bool) :
    let dn := d n
    let pk := encProd encUnary encBits (n, P.G₁.encode dn u)
    let rogueWord := P.G₁.add (dn, P.G₁.smul (dn, skAdv, P.G₁.encode dn (P.G₁.generator dn)),
      P.G₁.smul (dn, P.G₀.order dn - 1, P.G₁.encode dn u))
    let pk₂ := encProd encUnary encBits (n, rogueWord)
    let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
    naiveBLSAggregateVerify P d H (encProd encUnary P.G₀.encDesc (n, dn))
      [pk, pk₂] [msg, msg] sigAg = true := by
  set q := P.G₀.order (d n)
  have : NeZero q := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
  set g₁ := P.G₁.generator (d n)
  have hinvW : P.G₁.smul (d n, q - 1, P.G₁.encode (d n) u) = P.G₁.encode (d n) (-u) := by
    rw [P.G₁.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul]
  have hfold :
      ([encProd encUnary encBits (n, P.G₁.encode (d n) u),
          encProd encUnary encBits (n, P.G₁.encode (d n) ((skAdv : ZMod q) • g₁ + (-u)))].zip
          [msg, msg]).foldl
        (blsAggregateVerifyStep P d H n) (some (P.GT.encode (d n) 0)) =
        some (P.GT.encode (d n) (P.pair (d n) ((skAdv : ZMod q) • H (d n) msg) g₁)) := by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
      blsAggregateVerifyStep_encode, List.foldl_cons, blsAggregateVerifyStep_encode, List.foldl_nil]
    dsimp only [g₁]
    congr 2
    simp only [zero_add, ← map_add, add_add_neg_cancel'_right, LinearMap.map_smul,
      LinearMap.smul_apply]
  dsimp only
  rw [P.G₁.smul_encode (d n) skAdv g₁, hinvW, P.G₁.add_encode, P.G₀.smul_encode]
  dsimp only [naiveBLSAggregateVerify]
  rw [blsAggregateVerifyStep_eq] at hfold
  rw [blsParamIdx_enc, hfold]
  dsimp only [g₁]
  have hsig : P.isElem₀ (d n, P.G₀.encode (d n) ((skAdv : ZMod q) • H (d n) msg)) = true :=
    P.toDecodableG₀.isElem_encode (d n) _
  simp only [hsig, P.pairEncoded_encode, Bool.and_eq_true, beq_iff_eq,
    List.length_cons, and_self]

/-- At every security parameter `n`, `rogueKeyForger` wins Attack Game 15.2 against `naiveBLS`
with exact success probability `1`. -/
theorem succProbability_asigGame_rogueKeyForger (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((naiveBLS P d hd H hH).asigGame
          (rogueKeyForger P.toPairingGroupFamily d H skAdv msg) n)) =
      1 := by
  have hall : ∀ α : ℕ,
      let dn := d n
      let pkWord := P.G₁.smul (dn, α, P.G₁.encode dn (P.G₁.generator dn))
      let pk := encProd encUnary encBits (n, pkWord)
      let pk₂ := encProd encUnary encBits (n, P.G₁.add (dn,
        P.G₁.smul (dn, skAdv, P.G₁.encode dn (P.G₁.generator dn)),
        P.G₁.smul (dn, P.G₀.order dn - 1, pkWord)))
      let sigAg := P.G₀.smul (dn, skAdv, P.G₀.encode dn (H dn msg))
      ((naiveBLS P d hd H hH).aggregateVerify (encProd encUnary P.G₀.encDesc (n, dn))
        [pk, pk₂] [msg, msg] sigAg && asigFresh pk [pk, pk₂] [msg, msg] []) = true := by
    intro α
    dsimp only
    rw [P.G₁.smul_encode, naiveBLS_aggregateVerify_eq, aggregateVerify_naiveBLS_roguePair]
    simp [asigFresh]
  have hdec : ∀ w, (Decoder.unary.pair Decoder.bits).decode (encProd encUnary encBits (n, w)) =
      (n, w) := fun w => Decoder.decode_enc _ _
  have heval :
      ProbComp.eval ((naiveBLS P d hd H hH).asigGame
        (rogueKeyForger P.toPairingGroupFamily d H skAdv msg) n) = PMF.pure true := by
    simp only [asigGame, naiveBLS, blsBase, rogueKeyForger, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.runState_pure, StateT.run_pure, PMF.bind_bind, PMF.pure_bind, hdec]
    exact (congrArg ((P.G₀.sampleExp n (d n)).eval.bind ·)
      (funext fun α => congrArg PMF.pure (hall α))).trans (PMF.bind_const _ _)
  simp only [Game.succProbability, heval, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Attack Game 15.2 / Definition 15.5 refutation ([BonehShoup2023], Section 15.5.2.2, p. 632):**
naive BLS aggregate signatures (without message augmentation or proofs of possession) are
not `ASIG`-secure for any `BiDecodablePairingGroupFamily`, polynomial-time group schedule `d`, or
polynomial-time hash `H`. -/
theorem not_asig_naiveBLS (P : BiDecodablePairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ¬ (naiveBLS P d hd H hH).ASIG := by
  intro hASIG
  have hA := isOraclePPT_rogueKeyForger P.toPairingGroupFamily hd hH 1 []
  have hneg := hASIG.negligible_succProbability (rogueKeyForger P.toPairingGroupFamily d H 1 []) hA
  have hone : ∀ n, (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval ((naiveBLS P d hd H hH).asigGame
          (rogueKeyForger P.toPairingGroupFamily d H 1 []) n)) :=
    fun n => (succProbability_asigGame_rogueKeyForger P hd hH 1 [] n).ge
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

end WordAggregateSignatureScheme

end Cslib.Crypto
