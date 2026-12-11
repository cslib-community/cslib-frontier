/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Waters Identity-Based Encryption: Scheme, Word Encoding, and Correctness

This module formalizes a standard-model identity-based encryption (IBE) scheme in the style of
Waters (EUROCRYPT 2005), formulated over any `PairingGroupFamily` `P` so it applies to both
symmetric and asymmetric bilinear groups.

For an identity length schedule `ℓ : ℕ → ℕ` and group description schedule `d : ℕ → P.G₀.Desc`,
each identity `id` of length `ℓ n` hashes to

$$H_0(\mathrm{id}) = u'_0 + \sum_{i : \mathrm{id}_i = 1} u_{0, i} \in G_0, \qquad
  H_1(\mathrm{id}) = u'_1 + \sum_{i : \mathrm{id}_i = 1} u_{1, i} \in G_1,$$

with master public key `(α • g₁, β • g₀, u'_0, u₀, u'_1, u₁)` and master secret key
`((α * β) • g₀, u'_0, u₀)`. A secret key `(msk + r • H₀(id), r • g₀)` pairs with a ciphertext
`(m + t • e(g₂, g₁), t • g₁, t • H₁(id))` via `m = c₀ - e(d₁, c₁) + e(d₂, c₂)`.

We provide:
1. A typed record `watersTypedIBE P d ℓ n` over `{ id : List Bool // id.length = ℓ n }` with
   unconditional `IBE.Correct` (`watersTypedIBE_correct`).
2. Strict-PPT word-level schemes `watersEncodedIBE P d ℓ` (encrypting canonical target-group
   words, linked to `watersTypedIBE` via `TypedMPK.encode`, `TypedMSK.encode`, `TypedSK.encode`,
   `TypedCiphertext.encode`, and `watersDecryptEncoded_encode` so `decrypt_watersEncryptEncoded`
   reduces directly to `watersTypedIBE_correct`), `watersBitIBE P d ℓ` (encrypting bits via `0` vs
   `P.GT.generator`), and `watersWordIBE P d ℓ` (bitwise encryption of arbitrary-length `List Bool`
   messages), together with `IsPPTOn` / `ComputableInPolyTime` certificates. Wrong-length
   identities are rejected in key extraction (`[]`) and cannot decrypt any valid ciphertext.

## Scope

* Unregistered development step (no `register_result` entry is included, and `manual/` and
  `references.bib` are untouched).
* The formalization follows the authors' rendering of Waters's scheme over `PairingGroupFamily`; the
  paper was not consulted locally for exact bibliography metadata or section/page locators, so no
  section, theorem, or page locators are claimed.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005.
-/

public section

namespace Cslib.Crypto

open Cslib Probability Turing.MultiTapeTM Encryption

namespace WatersIBE

/-! ### Algebraic Waters Hash and Typed IBE Scheme -/

/-- Typed master public key of the Waters IBE scheme at group parameters `d`. -/
@[ext]
structure TypedMPK (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Public element `α • g₁ ∈ G₁`. -/
  g1One : P.G₁.Carrier d
  /-- Public element `β • g₀ ∈ G₀`. -/
  g2Zero : P.G₀.Carrier d
  /-- Constant Waters hash term `u'_0 ∈ G₀`. -/
  uZeroHead : P.G₀.Carrier d
  /-- Bit-indexed Waters hash vector `u₀ ∈ G₀^ℓ`. -/
  uZeroTail : List (P.G₀.Carrier d)
  /-- Constant Waters hash term `u'_1 ∈ G₁`. -/
  uOneHead : P.G₁.Carrier d
  /-- Bit-indexed Waters hash vector `u₁ ∈ G₁^ℓ`. -/
  uOneTail : List (P.G₁.Carrier d)

/-- Typed master secret key of the Waters IBE scheme at group parameters `d`. -/
@[ext]
structure TypedMSK (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Master secret key element `(α * β) • g₀ ∈ G₀`. -/
  secretElem : P.G₀.Carrier d
  /-- Constant Waters hash term `u'_0 ∈ G₀`. -/
  uZeroHead : P.G₀.Carrier d
  /-- Bit-indexed Waters hash vector `u₀ ∈ G₀^ℓ`. -/
  uZeroTail : List (P.G₀.Carrier d)

/-- Typed identity secret key `(d₁, d₂) ∈ G₀ × G₀`. -/
@[ext]
structure TypedSK (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Key component `msk + r • H₀(id) ∈ G₀`. -/
  d1 : P.G₀.Carrier d
  /-- Randomizer component `r • g₀ ∈ G₀`. -/
  d2 : P.G₀.Carrier d

/-- Typed Waters ciphertext `(c₀, c₁, c₂) ∈ GT × G₁ × G₁`. -/
@[ext]
structure TypedCiphertext (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Masked message `m + t • e(g₂, g₁) ∈ GT`. -/
  c0 : P.GT.Carrier d
  /-- Ephemeral randomness `t • g₁ ∈ G₁`. -/
  c1 : P.G₁.Carrier d
  /-- Identity-bound randomness `t • H₁(id) ∈ G₁`. -/
  c2 : P.G₁.Carrier d

/-- Scalar Waters hash `z' + ∑_{id_i = 1} z_i` in `ZMod q`. -/
@[expose]
def watersScalarHash (q : ℕ) (head : ℕ) (tail : List ℕ) (ident : List Bool) : ZMod q :=
  (ident.zip tail).foldl (fun acc p => if p.1 then acc + (p.2 : ZMod q) else acc) (head : ZMod q)

/-- Typed group Waters hash `head + ∑_{id_i = 1} tail_i` in a `ZMod q`-module. -/
@[expose]
def watersTypedHash {G : Type} [AddCommGroup G] (head : G) (tail : List G)
    (ident : List Bool) : G :=
  (ident.zip tail).foldl (fun acc p => if p.1 then acc + p.2 else acc) head

private theorem watersTypedHash_smul_aux {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    (g : G) (initZ : ZMod q) (zs : List ℕ) (ident : List Bool) :
    (ident.zip (zs.map fun z : ℕ => (z : ZMod q) • g)).foldl
        (fun acc p => if p.1 then acc + p.2 else acc) (initZ • g) =
      ((ident.zip zs).foldl (fun acc p => if p.1 then acc + (p.2 : ZMod q) else acc) initZ) •
        g := by
  induction ident generalizing initZ zs with
  | nil => simp only [List.zip_nil_left, List.foldl_nil]
  | cons b idRest ih =>
    cases zs with
    | nil => simp only [List.map_nil, List.zip_nil_right, List.foldl_nil]
    | cons z zRest =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      cases b with
      | false => exact ih initZ zRest
      | true =>
        simp only [↓reduceIte]
        rw [← add_smul]
        exact ih (initZ + (z : ZMod q)) zRest

/-- Evaluating `watersTypedHash` on generator multiples gives `watersScalarHash • g`. -/
theorem watersTypedHash_smul {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    (g : G) (head : ℕ) (tail : List ℕ) (ident : List Bool) :
    watersTypedHash ((head : ZMod q) • g) (tail.map fun z : ℕ => (z : ZMod q) • g) ident =
      watersScalarHash q head tail ident • g :=
  watersTypedHash_smul_aux g (head : ZMod q) tail ident

/-- Typed Waters setup sampling exponents via `sampleExp`. -/
@[expose]
noncomputable def typedSetup (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ) :
    ProbComp (TypedMPK P d × TypedMSK P d) := do
  let a ← P.G₀.sampleExp n d
  let b ← P.G₀.sampleExp n d
  let zHead ← P.G₀.sampleExp n d
  let zTail ← OracleComp.replicate ℓ (P.G₀.sampleExp n d)
  let u0Head := (zHead : ZMod (P.G₀.order d)) • P.G₀.generator d
  let u0Tail := zTail.map fun z : ℕ => (z : ZMod (P.G₀.order d)) • P.G₀.generator d
  let u1Head := (zHead : ZMod (P.G₀.order d)) • P.G₁.generator d
  let u1Tail := zTail.map fun z : ℕ => (z : ZMod (P.G₀.order d)) • P.G₁.generator d
  let mpk : TypedMPK P d :=
    ⟨(a : ZMod (P.G₀.order d)) • P.G₁.generator d,
      (b : ZMod (P.G₀.order d)) • P.G₀.generator d, u0Head, u0Tail, u1Head, u1Tail⟩
  let msk : TypedMSK P d :=
    ⟨((a * b : ℕ) : ZMod (P.G₀.order d)) • P.G₀.generator d, u0Head, u0Tail⟩
  return (mpk, msk)

/-- Typed Waters key extraction on fixed-length bitstrings `{ id : List Bool // id.length = ℓ }`.
-/
@[expose]
noncomputable def typedKeyGen (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (msk : TypedMSK P d) (ident : { w : List Bool // w.length = ℓ }) : ProbComp (TypedSK P d) := do
  let r ← P.G₀.sampleExp n d
  let h0 := watersTypedHash msk.uZeroHead msk.uZeroTail ident.val
  let rz : ZMod (P.G₀.order d) := r
  return ⟨msk.secretElem + rz • h0, rz • P.G₀.generator d⟩

/-- Typed Waters encryption of `m : P.GT.Carrier d`. -/
@[expose]
noncomputable def typedEncrypt (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (mpk : TypedMPK P d) (ident : { w : List Bool // w.length = ℓ }) (m : P.GT.Carrier d) :
    ProbComp (TypedCiphertext P d) := do
  let t ← P.G₀.sampleExp n d
  let h1 := watersTypedHash mpk.uOneHead mpk.uOneTail ident.val
  let tz : ZMod (P.G₀.order d) := t
  return ⟨m + tz • P.pair d mpk.g2Zero mpk.g1One, tz • P.G₁.generator d, tz • h1⟩

/-- Typed Waters decryption returning `some m`. -/
@[expose]
def typedDecrypt (P : PairingGroupFamily) (d : P.G₀.Desc) (sk : TypedSK P d)
    (ct : TypedCiphertext P d) : Option (P.GT.Carrier d) :=
  some (ct.c0 - P.pair d sk.d1 ct.c1 + P.pair d sk.d2 ct.c2)

/-- Typed Waters IBE record over fixed-length bitstring identities of length `ℓ n`. -/
@[expose]
noncomputable def watersTypedIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) :
    IBE (TypedMPK P (d n)) (TypedMSK P (d n)) { w : List Bool // w.length = ℓ n }
      (TypedSK P (d n)) (P.GT.Carrier (d n)) (TypedCiphertext P (d n)) where
  setup := typedSetup P (d n) (ℓ n) n
  keyGen := typedKeyGen P (d n) (ℓ n) n
  encrypt := typedEncrypt P (d n) (ℓ n) n
  decrypt := typedDecrypt P (d n)

/-- **Algebraic decryption cancellation** for Waters IBE over any `PairingGroupFamily`. -/
theorem typedDecrypt_eq_message (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a b r t h : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    typedDecrypt P d
      ⟨(a * b) • P.G₀.generator d + r • (h • P.G₀.generator d), r • P.G₀.generator d⟩
      ⟨m + t • P.pair d (b • P.G₀.generator d) (a • P.G₁.generator d),
        t • P.G₁.generator d, t • (h • P.G₁.generator d)⟩ = some m := by
  have he1 : P.pair d ((a * b) • P.G₀.generator d + r • (h • P.G₀.generator d))
      (t • P.G₁.generator d) = (a * b * t + r * h * t) • P.GT.generator d := by
    rw [map_add, LinearMap.add_apply, smul_smul, P.pair_smul_generator_smul_generator,
      P.pair_smul_generator_smul_generator, ← add_smul]
  have he2 : P.pair d (r • P.G₀.generator d) (t • (h • P.G₁.generator d)) =
      (r * h * t) • P.GT.generator d := by
    rw [smul_smul t h, P.pair_smul_generator_smul_generator]
    congr 1; ring
  have he0 : t • P.pair d (b • P.G₀.generator d) (a • P.G₁.generator d) =
      (a * b * t) • P.GT.generator d := by
    rw [P.pair_smul_generator_smul_generator, smul_smul]
    congr 1; ring
  dsimp only [typedDecrypt]
  rw [he1, he2, he0, sub_eq_add_neg, ← neg_smul, add_assoc m, ← add_smul, add_assoc m, ← add_smul]
  have hz : a * b * t + -(a * b * t + r * h * t) + r * h * t = 0 := by ring
  rw [hz, zero_smul, add_zero]

/-- **Unconditional typed `IBE.Correct`** for `watersTypedIBE P d ℓ n`. -/
theorem watersTypedIBE_correct (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) : (watersTypedIBE P d ℓ n).Correct := by
  intro keys hkeys ident m sk hsk ct hct
  simp only [watersTypedIBE] at hkeys hsk hct ⊢
  supp_cases hkeys [typedSetup] with ⟨a, ha, b, hb, zh, hzh, zt, hzt, rfl⟩
  supp_cases hsk [typedKeyGen] with ⟨r, hr, rfl⟩
  supp_cases hct [typedEncrypt] with ⟨t, ht, rfl⟩
  rw [watersTypedHash_smul (P.G₀.generator (d n)), watersTypedHash_smul (P.G₁.generator (d n))]
  simpa only [Nat.cast_mul] using typedDecrypt_eq_message P (d n) a b r t
    (watersScalarHash (P.G₀.order (d n)) zh zt ident.val) m

/-! ### Bounded-Accumulator Word Operations and Packing -/

/-- Uniform polynomial upper bound `(c, k)` on canonical element encoding lengths in `F`. -/
@[expose]
noncomputable def elemLenCoeff (F : PrimeOrderGroupFamily) : ℕ × ℕ :=
  ⟨Classical.choose F.exists_length_encode_le,
    Classical.choose (Classical.choose_spec F.exists_length_encode_le)⟩

/-- Computable unary cap on canonical encoded element lengths in `F` at description `d`. -/
@[expose]
noncomputable def elemLenCap (F : PrimeOrderGroupFamily) (d : F.Desc) : ℕ :=
  (elemLenCoeff F).1 * ((F.encDesc d).length + 1) ^ (elemLenCoeff F).2

theorem length_encode_le_elemLenCap (F : PrimeOrderGroupFamily) (d : F.Desc)
    (x : F.Carrier d) : (F.encode d x).length ≤ elemLenCap F d := by
  have hspec := Classical.choose_spec (Classical.choose_spec F.exists_length_encode_le)
  exact hspec d x

@[fun_prop]
theorem computableInPolyTime_elemLenCap (F : PrimeOrderGroupFamily) {α : Type}
    {encIn : α ↪ List Bool} {d : α → F.Desc} (hd : ComputableInPolyTime d encIn F.encDesc) :
    ComputableInPolyTime (fun a => elemLenCap F (d a)) encIn encUnary := by
  dsimp only [elemLenCap]
  have hdBits : ComputableInPolyTime (fun a => F.encDesc (d a)) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := F.encDesc) (encOut := encBits) fun _ => rfl).comp hd
  have hlen : ComputableInPolyTime (fun a => (F.encDesc (d a)).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hdBits
  fun_prop

/-- Word-level Waters hash with a canonical-length cap keeping accumulators polynomially bounded
even on malformed inputs, while agreeing exactly with `watersTypedHash` on valid elements. -/
@[expose]
noncomputable def watersHashWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (uList : List (List Bool)) (ident : List Bool) : List Bool :=
  let init := if uList.isEmpty then F.encode d 0 else uList.headD []
  let cap := max init.length (elemLenCap F d)
  (ident.zip uList.tail).foldl
    (fun acc p =>
      if p.1 then
        let next := F.add (d, acc, p.2)
        if next.length ≤ cap then next else acc
      else acc)
    init

private theorem watersHashWord_foldl_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (cap : ℕ)
    (hcap : elemLenCap F d ≤ cap) (initE : F.Carrier d) (ys : List (F.Carrier d))
    (ident : List Bool) :
    (ident.zip (ys.map (F.encode d))).foldl
        (fun acc p =>
          if p.1 then
            let next := F.add (d, acc, p.2)
            if next.length ≤ cap then next else acc
          else acc)
        (F.encode d initE) =
      F.encode d ((ident.zip ys).foldl (fun acc p => if p.1 then acc + p.2 else acc) initE) := by
  induction ident generalizing initE ys with
  | nil => simp only [List.zip_nil_left, List.foldl_nil]
  | cons b idRest ih =>
    cases ys with
    | nil => simp only [List.map_nil, List.zip_nil_right, List.foldl_nil]
    | cons y yRest =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      cases b with
      | false => exact ih initE yRest
      | true =>
        have hlen : (F.encode d (initE + y)).length ≤ cap :=
          (length_encode_le_elemLenCap F d (initE + y)).trans hcap
        simp only [↓reduceIte, F.add_encode, hlen]
        exact ih (initE + y) yRest

/-- On canonical encoded group elements `head :: tail`, `watersHashWord` matches `watersTypedHash`.
-/
theorem watersHashWord_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (head : F.Carrier d)
    (tail : List (F.Carrier d)) (ident : List Bool) :
    watersHashWord F d ((head :: tail).map (F.encode d)) ident =
      F.encode d (watersTypedHash head tail ident) := by
  simp only [watersHashWord, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons, List.tail_cons]
  exact watersHashWord_foldl_eq F d _ (Nat.le_max_right _ _) head tail ident

private theorem computableInPolyTime_watersHashStep (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) =>
        if q.2.1 then
          let next := F.add (q.1.1.1, q.1.2, q.2.2)
          if next.length ≤ q.1.1.2 then next else q.1.2
        else q.1.2)
      (encProd (encProd (encProd F.encDesc encUnary) encBits) (encProd encBool encBits))
      encBits := by
  let ES := encProd (encProd (encProd F.encDesc encUnary) encBits) (encProd encBool encBits)
  have hnext : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) =>
        F.add (q.1.1.1, q.1.2, q.2.2)) ES encBits :=
    F.computableInPolyTime_add.comp (show ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) =>
        (q.1.1.1, q.1.2, q.2.2)) ES (encDescBitsPair F.encDesc) by fun_prop)
  have hcapq : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) => q.1.1.2) ES encUnary := by
    fun_prop
  have haccq : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) => q.1.2) ES encBits := by
    fun_prop
  have hbitq : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) => q.2.1) ES encBool := by
    fun_prop
  have hlennext : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) =>
        (F.add (q.1.1.1, q.1.2, q.2.2)).length) ES encUnary :=
    ComputableInPolyTime.length_bits.comp hnext
  have hinner : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) =>
        let next := F.add (q.1.1.1, q.1.2, q.2.2)
        if next.length ≤ q.1.1.2 then next else q.1.2) ES encBits :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.unary_le.comp (hlennext.prod hcapq))
      hnext haccq).of_enc_eq fun q =>
      congrArg encBits (by simp only [Function.comp_def, decide_eq_true_eq])
  exact ComputableInPolyTime.ite hbitq hinner haccq

@[fun_prop]
theorem computableInPolyTime_watersHashWord (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × List Bool => watersHashWord F p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd (encList encBits) encBits)) encBits := by
  let E := encProd F.encDesc (encProd (encList encBits) encBits)
  have hd : ComputableInPolyTime (fun p : F.Desc × List (List Bool) × List Bool => p.1)
      E F.encDesc := by fun_prop
  have hu : ComputableInPolyTime (fun p : F.Desc × List (List Bool) × List Bool => p.2.1)
      E (encList encBits) := by fun_prop
  have hid : ComputableInPolyTime (fun p : F.Desc × List (List Bool) × List Bool => p.2.2)
      E encBits := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × List Bool =>
        if p.2.1.isEmpty then F.encode p.1 0 else p.2.1.headD []) E encBits :=
    ((ComputableInPolyTime.listIsEmpty (encA := encBits) (encL := encList encBits)).comp hu).ite
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)
      ((ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp hu)
  have hcap : ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × List Bool =>
        max (if p.2.1.isEmpty then F.encode p.1 0 else p.2.1.headD []).length (elemLenCap F p.1))
      E encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.length_bits.comp hinit).prod (computableInPolyTime_elemLenCap F hd))
  have hlist : ComputableInPolyTime (fun p : F.Desc × List (List Bool) × List Bool =>
      p.2.2.zip p.2.1.tail) E (encList (encProd encBool encBits)) :=
    (ComputableInPolyTime.zip encBool encBits).comp
      ((ComputableInPolyTime.bitsToList.comp hid).prod
        ((ComputableInPolyTime.tail (encA := encBits) (encL := encList encBits)).comp hu))
  refine ComputableInPolyTime.foldlWith_inv
    (step := fun (par : F.Desc × ℕ) (acc : List Bool) (a : Bool × List Bool) =>
      if a.1 then
        let next := F.add (par.1, acc, a.2)
        if next.length ≤ par.2 then next else acc
      else acc)
    (hd.prod hcap) hlist hinit (computableInPolyTime_watersHashStep F)
    (fun p acc => (encBits acc).length ≤
      max (if p.2.1.isEmpty then F.encode p.1 0 else p.2.1.headD []).length (elemLenCap F p.1))
    (fun _ => Nat.le_max_left _ _) (fun p acc a _ hacc => ?_)
    hcap.polyBounded_length (fun _ _ h => by
      simpa only [encUnary_apply, List.length_replicate] using h)
  dsimp only
  by_cases ha : a.1
  · simp only [ha, ↓reduceIte]
    by_cases hlen : (F.add (p.1, acc, a.2)).length ≤
        max (if p.2.1.isEmpty then F.encode p.1 0 else p.2.1.headD []).length (elemLenCap F p.1)
    · simp only [hlen, ↓reduceIte, encBits_apply]
    · simp only [hlen, ↓reduceIte, hacc]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, hacc]

/-- Pack a Waters master public key `(g1One, g2Zero, uZero, uOne)` into a bit word. -/
@[expose]
def packMPK (g1One g2Zero : List Bool) (uZero uOne : List (List Bool)) : List Bool :=
  encProd encBits (encProd encBits (encProd (encList encBits) (encList encBits)))
    (g1One, g2Zero, uZero, uOne)

/-- Extract `g₁^α` word from a packed Waters master public key. -/
@[expose]
def mpkG1One (mpk : List Bool) : List Bool := undelimit mpk

/-- Extract `g₂` word from a packed Waters master public key. -/
@[expose]
def mpkG2Zero (mpk : List Bool) : List Bool := undelimit (dropDelimited mpk)

/-- Extract `G₀`-side Waters hash parameter list `u'_0 :: u₀` from a packed MPK. -/
@[expose]
def mpkUZero (mpk : List Bool) : List (List Bool) :=
  frames (undelimit (dropDelimited (dropDelimited mpk)))

/-- Extract `G₁`-side Waters hash parameter list `u'_1 :: u₁` from a packed MPK. -/
@[expose]
def mpkUOne (mpk : List Bool) : List (List Bool) :=
  frames (dropDelimited (dropDelimited (dropDelimited mpk)))

/-- Pack a Waters master secret key `(secretElem, uZero)` into a bit word. -/
@[expose]
def packMSK (secretElem : List Bool) (uZero : List (List Bool)) : List Bool :=
  encProd encBits (encList encBits) (secretElem, uZero)

/-- Extract the master secret element word from a packed MSK. -/
@[expose]
def mskSecretWord (msk : List Bool) : List Bool := undelimit msk

/-- Extract `u'_0 :: u₀` from a packed MSK. -/
@[expose]
def mskUZero (msk : List Bool) : List (List Bool) := frames (dropDelimited msk)

/-- Pack a Waters identity secret key `(d1, d2)` into a non-empty bit word. -/
@[expose]
def packSK (d1 d2 : List Bool) : List Bool := encProd encBits encBits (d1, d2)

/-- Extract `d₁` from a packed Waters secret key. -/
@[expose]
def skD1Word (sk : List Bool) : List Bool := undelimit sk

/-- Extract `d₂` from a packed Waters secret key. -/
@[expose]
def skD2Word (sk : List Bool) : List Bool := dropDelimited sk

/-- Pack a Waters ciphertext `(c0, c1, c2)` into a non-empty bit word. -/
@[expose]
def packCT (c0 c1 c2 : List Bool) : List Bool :=
  encProd encBits (encProd encBits encBits) (c0, c1, c2)

/-- Extract `c₀` from a packed Waters ciphertext. -/
@[expose]
def ctC0Word (ct : List Bool) : List Bool := undelimit ct

/-- Extract `c₁` from a packed Waters ciphertext. -/
@[expose]
def ctC1Word (ct : List Bool) : List Bool := undelimit (dropDelimited ct)

/-- Extract `c₂` from a packed Waters ciphertext. -/
@[expose]
def ctC2Word (ct : List Bool) : List Bool := dropDelimited (dropDelimited ct)

theorem packSK_ne_nil (d1 d2 : List Bool) : packSK d1 d2 ≠ [] := by
  simp only [packSK, encProd_apply, encBits_apply, ne_eq, List.append_eq_nil_iff, not_and]
  intro h
  have hlen := congrArg List.length h
  rw [length_delimit, List.length_nil] at hlen
  omega

theorem packCT_ne_nil (c0 c1 c2 : List Bool) : packCT c0 c1 c2 ≠ [] := by
  simp only [packCT, encProd_apply, encBits_apply, ne_eq, List.append_eq_nil_iff, not_and]
  intro h
  have hlen := congrArg List.length h
  rw [length_delimit, List.length_nil] at hlen
  omega

@[simp] theorem mpkG1One_packMPK (g1 g2 : List Bool) (u0 u1 : List (List Bool)) :
    mpkG1One (packMPK g1 g2 u0 u1) = g1 := by
  simp only [mpkG1One, packMPK, undelimit_encProd_encBits]

@[simp] theorem mpkG2Zero_packMPK (g1 g2 : List Bool) (u0 u1 : List (List Bool)) :
    mpkG2Zero (packMPK g1 g2 u0 u1) = g2 := by
  simp only [mpkG2Zero, packMPK, dropDelimited_encProd, undelimit_encProd]
  rfl

@[simp] theorem mpkUZero_packMPK (g1 g2 : List Bool) (u0 u1 : List (List Bool)) :
    mpkUZero (packMPK g1 g2 u0 u1) = u0 := by
  simp only [mpkUZero, packMPK, dropDelimited_encProd, undelimit_encProd, frames_encList]
  exact List.map_id u0

@[simp] theorem mpkUOne_packMPK (g1 g2 : List Bool) (u0 u1 : List (List Bool)) :
    mpkUOne (packMPK g1 g2 u0 u1) = u1 := by
  simp only [mpkUOne, packMPK, dropDelimited_encProd, frames_encList]
  exact List.map_id u1

@[simp] theorem mskSecretWord_packMSK (s : List Bool) (u0 : List (List Bool)) :
    mskSecretWord (packMSK s u0) = s := by
  simp only [mskSecretWord, packMSK, undelimit_encProd_encBits]

@[simp] theorem mskUZero_packMSK (s : List Bool) (u0 : List (List Bool)) :
    mskUZero (packMSK s u0) = u0 := by
  simp only [mskUZero, packMSK, dropDelimited_encProd, frames_encList]
  exact List.map_id u0

@[simp] theorem skD1Word_packSK (d1 d2 : List Bool) : skD1Word (packSK d1 d2) = d1 := by
  simp only [skD1Word, packSK, undelimit_encProd_encBits]

@[simp] theorem skD2Word_packSK (d1 d2 : List Bool) : skD2Word (packSK d1 d2) = d2 := by
  simp only [skD2Word, packSK, dropDelimited_encProd_encBits]

@[simp] theorem ctC0Word_packCT (c0 c1 c2 : List Bool) : ctC0Word (packCT c0 c1 c2) = c0 := by
  simp only [ctC0Word, packCT, undelimit_encProd_encBits]

@[simp] theorem ctC1Word_packCT (c0 c1 c2 : List Bool) : ctC1Word (packCT c0 c1 c2) = c1 := by
  simp only [ctC1Word, packCT, dropDelimited_encProd, undelimit_encProd]
  rfl

@[simp] theorem ctC2Word_packCT (c0 c1 c2 : List Bool) : ctC2Word (packCT c0 c1 c2) = c2 := by
  simp only [ctC2Word, packCT, dropDelimited_encProd]
  rfl

/-- Canonical packed bit-word representation of a `TypedMPK`. -/
@[expose]
def TypedMPK.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (mpk : TypedMPK P d) : List Bool :=
  packMPK (P.G₁.encode d mpk.g1One) (P.G₀.encode d mpk.g2Zero)
    ((mpk.uZeroHead :: mpk.uZeroTail).map (P.G₀.encode d))
    ((mpk.uOneHead :: mpk.uOneTail).map (P.G₁.encode d))

/-- Canonical packed bit-word representation of a `TypedMSK`. -/
@[expose]
def TypedMSK.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (msk : TypedMSK P d) : List Bool :=
  packMSK (P.G₀.encode d msk.secretElem)
    ((msk.uZeroHead :: msk.uZeroTail).map (P.G₀.encode d))

/-- Canonical packed bit-word representation of a `TypedSK`. -/
@[expose]
def TypedSK.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (sk : TypedSK P d) : List Bool :=
  packSK (P.G₀.encode d sk.d1) (P.G₀.encode d sk.d2)

/-- Canonical packed bit-word representation of a `TypedCiphertext`. -/
@[expose]
def TypedCiphertext.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (ct : TypedCiphertext P d) :
    List Bool :=
  packCT (P.GT.encode d ct.c0) (P.G₁.encode d ct.c1) (P.G₁.encode d ct.c2)

section PolyTimePack

@[fun_prop] theorem computableInPolyTime_mpkG1One :
    ComputableInPolyTime mpkG1One encBits encBits := by
  unfold mpkG1One; fun_prop

@[fun_prop] theorem computableInPolyTime_mpkG2Zero :
    ComputableInPolyTime mpkG2Zero encBits encBits := by
  unfold mpkG2Zero; fun_prop

@[fun_prop] theorem computableInPolyTime_mpkUZero :
    ComputableInPolyTime mpkUZero encBits (encList encBits) := by
  unfold mpkUZero; fun_prop

@[fun_prop] theorem computableInPolyTime_mpkUOne :
    ComputableInPolyTime mpkUOne encBits (encList encBits) := by
  unfold mpkUOne; fun_prop

@[fun_prop] theorem computableInPolyTime_mskSecretWord :
    ComputableInPolyTime mskSecretWord encBits encBits := by
  unfold mskSecretWord; fun_prop

@[fun_prop] theorem computableInPolyTime_mskUZero :
    ComputableInPolyTime mskUZero encBits (encList encBits) := by
  unfold mskUZero; fun_prop

@[fun_prop] theorem computableInPolyTime_skD1Word :
    ComputableInPolyTime skD1Word encBits encBits := by
  unfold skD1Word; fun_prop

@[fun_prop] theorem computableInPolyTime_skD2Word :
    ComputableInPolyTime skD2Word encBits encBits := by
  unfold skD2Word; fun_prop

@[fun_prop] theorem computableInPolyTime_ctC0Word :
    ComputableInPolyTime ctC0Word encBits encBits := by
  unfold ctC0Word; fun_prop

@[fun_prop] theorem computableInPolyTime_ctC1Word :
    ComputableInPolyTime ctC1Word encBits encBits := by
  unfold ctC1Word; fun_prop

@[fun_prop] theorem computableInPolyTime_ctC2Word :
    ComputableInPolyTime ctC2Word encBits encBits := by
  unfold ctC2Word; fun_prop

@[fun_prop] theorem computableInPolyTime_packMPK {α : Type} {encIn : α ↪ List Bool}
    {g1 g2 : α → List Bool} {u0 u1 : α → List (List Bool)}
    (hg1 : ComputableInPolyTime g1 encIn encBits)
    (hg2 : ComputableInPolyTime g2 encIn encBits)
    (hu0 : ComputableInPolyTime u0 encIn (encList encBits))
    (hu1 : ComputableInPolyTime u1 encIn (encList encBits)) :
    ComputableInPolyTime (fun a => packMPK (g1 a) (g2 a) (u0 a) (u1 a)) encIn encBits :=
  (hg1.prod (hg2.prod (hu0.prod hu1))).encoding_comp

@[fun_prop] theorem computableInPolyTime_packMSK {α : Type} {encIn : α ↪ List Bool}
    {s : α → List Bool} {u0 : α → List (List Bool)}
    (hs : ComputableInPolyTime s encIn encBits)
    (hu0 : ComputableInPolyTime u0 encIn (encList encBits)) :
    ComputableInPolyTime (fun a => packMSK (s a) (u0 a)) encIn encBits :=
  (hs.prod hu0).encoding_comp

@[fun_prop] theorem computableInPolyTime_packSK {α : Type} {encIn : α ↪ List Bool}
    {d1 d2 : α → List Bool}
    (hd1 : ComputableInPolyTime d1 encIn encBits)
    (hd2 : ComputableInPolyTime d2 encIn encBits) :
    ComputableInPolyTime (fun a => packSK (d1 a) (d2 a)) encIn encBits :=
  (hd1.prod hd2).encoding_comp

@[fun_prop] theorem computableInPolyTime_packCT {α : Type} {encIn : α ↪ List Bool}
    {c0 c1 c2 : α → List Bool}
    (hc0 : ComputableInPolyTime c0 encIn encBits)
    (hc1 : ComputableInPolyTime c1 encIn encBits)
    (hc2 : ComputableInPolyTime c2 encIn encBits) :
    ComputableInPolyTime (fun a => packCT (c0 a) (c1 a) (c2 a)) encIn encBits :=
  (hc0.prod (hc1.prod hc2)).encoding_comp

end PolyTimePack

/-! ### Word-Level Waters Encoded, Bit, and Multi-Bit Schemes -/

/-- Word-level Waters setup at security parameter `n` under schedules `d` and `ℓ`. -/
@[expose]
noncomputable def watersSetup (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let dn := d n
  let a ← P.G₀.sampleExp n dn
  let b ← P.G₀.sampleExp n dn
  let zHead ← P.G₀.sampleExp n dn
  let zTail ← OracleComp.replicate (ℓ n) (P.G₀.sampleExp n dn)
  let zAll := zHead :: zTail
  let g0Word := P.G₀.encode dn (P.G₀.generator dn)
  let g1Word := P.G₁.encode dn (P.G₁.generator dn)
  let g1Pub := P.G₁.smul (dn, a, g1Word)
  let g2Pub := P.G₀.smul (dn, b, g0Word)
  let mskElem := P.G₀.smul (dn, a * b, g0Word)
  let uZero := zAll.map fun z => P.G₀.smul (dn, z, g0Word)
  let uOne := zAll.map fun z => P.G₁.smul (dn, z, g1Word)
  return (packMPK g1Pub g2Pub uZero uOne, packMSK mskElem uZero)

/-- Word-level Waters key generation: extracts `(d₁, d₂)` when `ident.length == ℓ n`, and returns
`[]` on out-of-domain identity words so no key is issued for malformed or extended identities. -/
@[expose]
noncomputable def watersKeyGen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (msk ident : List Bool) : ProbComp (List Bool) :=
  if ident.length == ℓ n then do
    let dn := d n
    let hZero := watersHashWord P.G₀ dn (mskUZero msk) ident
    let r ← P.G₀.sampleExp n dn
    let d1 := P.G₀.add (dn, mskSecretWord msk, P.G₀.smul (dn, r, hZero))
    let d2 := P.G₀.smul (dn, r, P.G₀.encode dn (P.G₀.generator dn))
    return packSK d1 d2
  else
    return []

/-- Word-level Waters encryption of an encoded target-group word `m`: encrypts when
`ident.length == ℓ n`, and returns `[]` otherwise. -/
@[expose]
noncomputable def watersEncryptEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (mpk ident m : List Bool) : ProbComp (List Bool) :=
  if ident.length == ℓ n then do
    let dn := d n
    let hOne := watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident
    let t ← P.G₀.sampleExp n dn
    let pairGT := P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk)
    let c0 := P.GT.add (dn, m, P.GT.smul (dn, t, pairGT))
    let c1 := P.G₁.smul (dn, t, P.G₁.encode dn (P.G₁.generator dn))
    let c2 := P.G₁.smul (dn, t, hOne)
    return packCT c0 c1 c2
  else
    return []

/-- Deterministic word-level Waters decryption for target-group-encoded messages: rejects empty
(wrong-length-identity) keys or ciphertexts and otherwise returns `some (c₀ - e(d₁, c₁) + e(d₂,
c₂))`. -/
@[expose]
def watersDecryptEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool) : Option (List Bool) :=
  if sk.isEmpty || ct.isEmpty then
    none
  else
    let dn := d n
    let q := P.G₀.order dn
    let e1 := P.pairEncoded (dn, skD1Word sk, ctC1Word ct)
    let e2 := P.pairEncoded (dn, skD2Word sk, ctC2Word ct)
    let negE1 := P.GT.smul (dn, q - 1, e1)
    some (P.GT.add (dn, ctC0Word ct, P.GT.add (dn, negE1, e2)))

/-- Challenge-admissibility predicate for target-group-encoded Waters IBE: both identities have
length `ℓ n` and both messages pass the group membership test `isElemT (d n, ·)`. -/
@[expose]
def watersValidEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (isElemT : P.G₀.Desc × List Bool → Bool) :
    ℕ → List Bool → List Bool × List Bool → List Bool × List Bool → Bool :=
  fun n _ p₀ p₁ =>
    (p₀.1.length == ℓ n) && (p₁.1.length == ℓ n) &&
      isElemT (d n, p₀.2) && isElemT (d n, p₁.2)

/-- Word-level Waters IBE family encrypting encoded target-group words. -/
@[expose]
noncomputable def watersEncodedIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) :
    WordIBE (List Bool) := fun n =>
  { setup := watersSetup P d ℓ n
    keyGen := watersKeyGen P d ℓ n
    encrypt := watersEncryptEncoded P d ℓ n
    decrypt := watersDecryptEncoded P d n }

/-- Canonical target-group embedding of a bit `b : Bool` (`false ↦ 0`, `true ↦ P.GT.generator`).
-/
@[expose]
def bitToGTWord (P : PairingGroupFamily) (d : P.G₀.Desc) (b : Bool) : List Bool :=
  if b then P.GT.encode d (P.GT.generator d) else P.GT.encode d 0

/-- Bit decryption for Waters IBE, matching the canonical `0` and `P.GT.generator` words. -/
@[expose]
def watersDecryptBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool) : Option Bool :=
  match watersDecryptEncoded P d n sk ct with
  | none => none
  | some msgWord =>
    if msgWord == bitToGTWord P (d n) false then some false
    else if msgWord == bitToGTWord P (d n) true then some true
    else none

/-- Challenge-admissibility predicate requiring identity length `ℓ n` for single-bit messages. -/
@[expose]
def watersValid (ℓ : ℕ → ℕ) :
    ℕ → List Bool → List Bool × Bool → List Bool × Bool → Bool :=
  fun n _ p₀ p₁ => (p₀.1.length == ℓ n) && (p₁.1.length == ℓ n)

/-- Word-level single-bit Waters IBE family. -/
@[expose]
noncomputable def watersBitIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) :
    WordIBE Bool := fun n =>
  { setup := watersSetup P d ℓ n
    keyGen := watersKeyGen P d ℓ n
    encrypt := fun mpk ident b => watersEncryptEncoded P d ℓ n mpk ident (bitToGTWord P (d n) b)
    decrypt := watersDecryptBit P d n }

/-- Bitwise multi-bit Waters encryption: encrypts each message bit independently when
`ident.length == ℓ n` and prepends a `true` validity bit so even `[]` ciphertexts are non-empty. -/
@[expose]
noncomputable def watersEncryptWord (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (mpk ident m : List Bool) : ProbComp (List Bool) :=
  if ident.length == ℓ n then do
    let cts ← m.mapM fun b => watersEncryptEncoded P d ℓ n mpk ident (bitToGTWord P (d n) b)
    return true :: encList encBits cts
  else
    return []

/-- Deterministic bitwise multi-bit Waters decryption. -/
@[expose]
def watersDecryptWord (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool) : Option (List Bool) :=
  match ct with
  | true :: rest =>
    if sk.isEmpty then none
    else
      let cts := frames rest
      if cts.all fun c => (watersDecryptBit P d n sk c).isSome then
        some (cts.map fun c => (watersDecryptBit P d n sk c).getD false)
      else
        none
  | _ => none

/-- Challenge-admissibility predicate requiring identity length `ℓ n` and equal plaintext
lengths. -/
@[expose]
def watersValidWord (ℓ : ℕ → ℕ) :
    ℕ → List Bool → List Bool × List Bool → List Bool × List Bool → Bool :=
  fun n _ p₀ p₁ => (p₀.1.length == ℓ n) && (p₁.1.length == ℓ n) && (p₀.2.length == p₁.2.length)

/-- Word-level arbitrary-length message Waters IBE family. -/
@[expose]
noncomputable def watersWordIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) :
    WordIBE (List Bool) := fun n =>
  { setup := watersSetup P d ℓ n
    keyGen := watersKeyGen P d ℓ n
    encrypt := watersEncryptWord P d ℓ n
    decrypt := watersDecryptWord P d n }

/-! ### Efficiency Certificates (`IsPPTOn` and `ComputableInPolyTime`) -/

private theorem isPPTOn_watersSetup_pack (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary
      (encProd encNat (encProd encNat (encProd encNat (encList encNat))))
      (fun n => do
        let a ← P.G₀.sampleExp n (d n)
        let b ← P.G₀.sampleExp n (d n)
        let zHead ← P.G₀.sampleExp n (d n)
        let zTail ← OracleComp.replicate (ℓ n) (P.G₀.sampleExp n (d n))
        return (a, b, zHead, zTail)) := by
  have hs : IsPPTOn encUnary encNat (fun n => P.G₀.sampleExp n (d n)) :=
    P.G₀.isPPTOn_sampleExp .id' hd
  have hrep : IsPPTOn encUnary (encList encNat)
      (fun n => OracleComp.replicate (ℓ n) (P.G₀.sampleExp n (d n))) :=
    hs.replicate hℓ
  ppt

private theorem computableInPolyTime_mapGeneratorSMul (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool} {d : α → F.Desc} {zs : α → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hzs : ComputableInPolyTime zs encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => (zs a).map fun z => F.smul (d a, z, F.encode (d a) (F.generator (d a))))
      encIn (encList encBits) := by
  let EP := encProd encIn encNat
  have hdp : ComputableInPolyTime (fun p : α × ℕ => d p.1) EP F.encDesc := hd.comp (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun p : α × ℕ => F.smul (d p.1, p.2, F.encode (d p.1) (F.generator (d p.1))))
      EP encBits :=
    F.computableInPolyTime_smul.comp
      (hdp.prod ((by fun_prop : ComputableInPolyTime (fun p : α × ℕ => p.2) EP encNat).prod
        (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hdp)))
  exact ComputableInPolyTime.mapWithInput hzs hstep

/-- `watersSetup` is uniform strict PPT in unary `n`. -/
@[fun_prop]
theorem isPPTOn_watersSetup (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encBits) (watersSetup P d ℓ) := by
  let E := encProd encUnary (encProd encNat (encProd encNat (encProd encNat (encList encNat))))
  have hd' : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ => d x.1) E P.G₀.encDesc :=
    hd.comp (by fun_prop)
  have ha : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ => x.2.1) E encNat := by
    fun_prop
  have hb : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ => x.2.2.1) E encNat := by
    fun_prop
  have hzh : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ => x.2.2.2.1) E encNat := by
    fun_prop
  have hzt : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ => x.2.2.2.2)
      E (encList encNat) := by fun_prop
  have hg0 := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd'
  have hg1 := P.G₁.computableInPolyTime_encode_generator hd'
  have hg1Pub := P.G₁.computableInPolyTime_smul.comp (hd'.prod (ha.prod hg1))
  have hg2Pub := P.G₀.computableInPolyTime_smul.comp (hd'.prod (hb.prod hg0))
  have hmsk := P.G₀.computableInPolyTime_smul.comp
    (hd'.prod ((ComputableInPolyTime.binary_mul' ha hb).prod hg0))
  have hzAll := (ComputableInPolyTime.cons encNat).comp (hzh.prod hzt)
  have hu0 := computableInPolyTime_mapGeneratorSMul P.G₀ hd' hzAll
  have hu1 := computableInPolyTime_mapGeneratorSMul P.G₁.toFamily hd' hzAll
  have hpost : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ =>
        let dn := d x.1
        let zAll := x.2.2.2.1 :: x.2.2.2.2
        let g0Word := P.G₀.encode dn (P.G₀.generator dn)
        let g1Word := P.G₁.encode dn (P.G₁.generator dn)
        (packMPK (P.G₁.smul (dn, x.2.1, g1Word)) (P.G₀.smul (dn, x.2.2.1, g0Word))
          (zAll.map fun z => P.G₀.smul (dn, z, g0Word))
          (zAll.map fun z => P.G₁.smul (dn, z, g1Word)),
          packMSK (P.G₀.smul (dn, x.2.1 * x.2.2.1, g0Word))
            (zAll.map fun z => P.G₀.smul (dn, z, g0Word))))
      E (encProd encBits encBits) :=
    (computableInPolyTime_packMPK hg1Pub hg2Pub hu0 hu1).prod
      (computableInPolyTime_packMSK hmsk hu0)
  exact ((isPPTOn_watersSetup_pack P hd hℓ).map_with
    (f := fun n (y : ℕ × ℕ × ℕ × List ℕ) =>
      let dn := d n
      let zAll := y.2.2.1 :: y.2.2.2
      let g0Word := P.G₀.encode dn (P.G₀.generator dn)
      let g1Word := P.G₁.encode dn (P.G₁.generator dn)
      (packMPK (P.G₁.smul (dn, y.1, g1Word)) (P.G₀.smul (dn, y.2.1, g0Word))
        (zAll.map fun z => P.G₀.smul (dn, z, g0Word))
        (zAll.map fun z => P.G₁.smul (dn, z, g1Word)),
        packMSK (P.G₀.smul (dn, y.1 * y.2.1, g0Word))
          (zAll.map fun z => P.G₀.smul (dn, z, g0Word))))
    hpost).congr fun n => by
    simp only [watersSetup, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]

/-- `watersKeyGen` is uniform strict PPT on `(1ⁿ, msk, ident)`. -/
@[fun_prop]
theorem isPPTOn_watersKeyGen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encKeyedInput encBits) encBits (fun x => watersKeyGen P d ℓ x.1 x.2.1 x.2.2) := by
  let E := encKeyedInput encBits
  have hlen : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2.length) E encUnary :=
    ComputableInPolyTime.length_bits.comp (by fun_prop)
  have hl : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => ℓ x.1) E encUnary :=
    hℓ.comp (by fun_prop)
  have hcond := ComputableInPolyTime.unary_beq hlen hl
  have hsamp : IsPPTOn E encNat
      (fun x : ℕ × List Bool × List Bool => P.G₀.sampleExp x.1 (d x.1)) :=
    P.G₀.isPPTOn_sampleExp (by fun_prop) (hd.comp (by fun_prop))
  have hhash : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ =>
        watersHashWord P.G₀ (d p.1.1) (mskUZero p.1.2.1) p.1.2.2)
      (encProd E encNat) encBits :=
    (computableInPolyTime_watersHashWord P.G₀).comp (show ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ => (d p.1.1, mskUZero p.1.2.1, p.1.2.2))
      (encProd E encNat) _ by fun_prop)
  have hd' : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × ℕ => d p.1.1)
      (encProd E encNat) P.G₀.encDesc := hd.comp (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × ℕ =>
        packSK (P.G₀.add (d p.1.1, mskSecretWord p.1.2.1, P.G₀.smul (d p.1.1, p.2,
          watersHashWord P.G₀ (d p.1.1) (mskUZero p.1.2.1) p.1.2.2)))
          (P.G₀.smul (d p.1.1, p.2, P.G₀.encode (d p.1.1) (P.G₀.generator (d p.1.1)))))
      (encProd E encNat) encBits :=
    computableInPolyTime_packSK
      (P.G₀.computableInPolyTime_add.comp (hd'.prod (ComputableInPolyTime.prod (by fun_prop)
        (P.G₀.computableInPolyTime_smul.comp (hd'.prod (ComputableInPolyTime.prod (by fun_prop)
          hhash))))))
      (P.G₀.computableInPolyTime_smul.comp (hd'.prod (ComputableInPolyTime.prod (by fun_prop)
        (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd'))))
  have hbranch := hsamp.map_with (f := fun x r =>
      packSK (P.G₀.add (d x.1, mskSecretWord x.2.1, P.G₀.smul (d x.1, r,
        watersHashWord P.G₀ (d x.1) (mskUZero x.2.1) x.2.2)))
        (P.G₀.smul (d x.1, r, P.G₀.encode (d x.1) (P.G₀.generator (d x.1))))) hpost
  exact (IsPPTOn.ite hcond hbranch
    (ComputableInPolyTime.const (encIn := E) []).isPPTOn).congr fun x => by
    dsimp only [watersKeyGen, Function.comp_def]
    by_cases hc : x.2.2.length = ℓ x.1
    · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [hc, beq_iff_eq, ↓reduceIte]

/-- `watersEncryptEncoded` is uniform strict PPT on `(1ⁿ, mpk, (ident, m))`. -/
@[fun_prop]
theorem isPPTOn_watersEncryptEncoded (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encKeyedInput (encProd encBits encBits)) encBits
      (fun x => watersEncryptEncoded P d ℓ x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E := encKeyedInput (encProd encBits encBits)
  have hcond := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) => x.2.2.1) E encBits))
    (hℓ.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) => x.1) E encUnary))
  have hsamp : IsPPTOn E encNat
      (fun x : ℕ × List Bool × (List Bool × List Bool) => P.G₀.sampleExp x.1 (d x.1)) :=
    P.G₀.isPPTOn_sampleExp (by fun_prop) (hd.comp (by fun_prop))
  have hd' : ComputableInPolyTime
      (fun p : (ℕ × List Bool × (List Bool × List Bool)) × ℕ => d p.1.1)
      (encProd E encNat) P.G₀.encDesc := hd.comp (by fun_prop)
  have hhash : ComputableInPolyTime
      (fun p : (ℕ × List Bool × (List Bool × List Bool)) × ℕ =>
        watersHashWord P.G₁.toFamily (d p.1.1) (mpkUOne p.1.2.1) p.1.2.2.1)
      (encProd E encNat) encBits :=
    (computableInPolyTime_watersHashWord P.G₁.toFamily).comp (show ComputableInPolyTime
      (fun p : (ℕ × List Bool × (List Bool × List Bool)) × ℕ =>
        (d p.1.1, mpkUOne p.1.2.1, p.1.2.2.1))
      (encProd E encNat) _ by fun_prop)
  have hpair : ComputableInPolyTime
      (fun p : (ℕ × List Bool × (List Bool × List Bool)) × ℕ =>
        P.pairEncoded (d p.1.1, mpkG2Zero p.1.2.1, mpkG1One p.1.2.1))
      (encProd E encNat) encBits :=
    P.computableInPolyTime_pairEncoded.comp
      (hd'.prod (ComputableInPolyTime.prod (by fun_prop) (by fun_prop)))
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool × (List Bool × List Bool)) × ℕ =>
        packCT
          (P.GT.add (d p.1.1, p.1.2.2.2, P.GT.smul (d p.1.1, p.2,
            P.pairEncoded (d p.1.1, mpkG2Zero p.1.2.1, mpkG1One p.1.2.1))))
          (P.G₁.smul (d p.1.1, p.2, P.G₁.encode (d p.1.1) (P.G₁.generator (d p.1.1))))
          (P.G₁.smul (d p.1.1, p.2,
            watersHashWord P.G₁.toFamily (d p.1.1) (mpkUOne p.1.2.1) p.1.2.2.1)))
      (encProd E encNat) encBits :=
    computableInPolyTime_packCT
      (P.GT.computableInPolyTime_add.comp (hd'.prod (ComputableInPolyTime.prod (by fun_prop)
        (P.GT.computableInPolyTime_smul.comp (hd'.prod (ComputableInPolyTime.prod (by fun_prop)
          hpair))))))
      (P.G₁.computableInPolyTime_smul.comp (hd'.prod (ComputableInPolyTime.prod (by fun_prop)
        (P.G₁.computableInPolyTime_encode_generator hd'))))
      (P.G₁.computableInPolyTime_smul.comp (hd'.prod (ComputableInPolyTime.prod (by fun_prop)
        hhash)))
  exact (IsPPTOn.ite hcond (hsamp.map_with (f := fun x t => packCT
      (P.GT.add (d x.1, x.2.2.2, P.GT.smul (d x.1, t,
        P.pairEncoded (d x.1, mpkG2Zero x.2.1, mpkG1One x.2.1))))
      (P.G₁.smul (d x.1, t, P.G₁.encode (d x.1) (P.G₁.generator (d x.1))))
      (P.G₁.smul (d x.1, t,
        watersHashWord P.G₁.toFamily (d x.1) (mpkUOne x.2.1) x.2.2.1))) hpost)
    (ComputableInPolyTime.const (encIn := E) []).isPPTOn).congr fun x => by
    dsimp only [watersEncryptEncoded, Function.comp_def]
    by_cases hc : x.2.2.1.length = ℓ x.1
    · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [hc, beq_iff_eq, ↓reduceIte]

/-- `watersDecryptEncoded` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersDecryptEncoded (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => watersDecryptEncoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  let E := encKeyedInput encBits
  have hd' : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => d x.1) E P.G₀.encDesc :=
    hd.comp (by fun_prop)
  have hord : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => P.G₀.order (d x.1))
      E encNat := P.G₀.computableInPolyTime_order.comp hd'
  have hsub1 : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => P.G₀.order (d x.1) - 1)
      E encNat := ComputableInPolyTime.binary_sub' hord (.const 1)
  have he1 := P.computableInPolyTime_pairEncoded.comp
    (hd'.prod ((by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => skD1Word x.2.1) E encBits).prod
      (by fun_prop : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => ctC1Word x.2.2) E encBits)))
  have he2 := P.computableInPolyTime_pairEncoded.comp
    (hd'.prod ((by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => skD2Word x.2.1) E encBits).prod
      (by fun_prop : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => ctC2Word x.2.2) E encBits)))
  have hneg := P.GT.computableInPolyTime_smul.comp
    (hd'.prod (hsub1.prod he1))
  have hrec := P.GT.computableInPolyTime_add.comp
    (hd'.prod ((by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => ctC0Word x.2.2) E encBits).prod
      (P.GT.computableInPolyTime_add.comp (hd'.prod (hneg.prod he2)))))
  have hcond : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.1.isEmpty || x.2.2.isEmpty) E encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bitsIsEmpty.comp (by fun_prop : ComputableInPolyTime
          (fun x : ℕ × List Bool × List Bool => x.2.1) E encBits))
      (ComputableInPolyTime.bitsIsEmpty.comp (by fun_prop : ComputableInPolyTime
          (fun x : ℕ × List Bool × List Bool => x.2.2) E encBits))
  exact ComputableInPolyTime.ite hcond
    (ComputableInPolyTime.const (encOut := encSilentOption encBits) none)
    ((ComputableInPolyTime.optionSome encBits).comp hrec)

/-- `bitToGTWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bitToGTWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × Bool => bitToGTWord P p.1 p.2)
      (encProd P.G₀.encDesc encBool) encBits :=
  ComputableInPolyTime.ite (by fun_prop)
    (P.GT.computableInPolyTime_encode_generator (by fun_prop))
    (PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero (C := P.GT) (by fun_prop))

/-- `watersDecryptBit` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersDecryptBit (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => watersDecryptBit P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBool) := by
  let E := encKeyedInput encBits
  have hdec := computableInPolyTime_watersDecryptEncoded P hd
  have hd' : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => d x.1) E P.G₀.encDesc :=
    hd.comp (by fun_prop)
  have hf := (computableInPolyTime_bitToGTWord P).comp (hd'.prod (.const false))
  have ht := (computableInPolyTime_bitToGTWord P).comp (hd'.prod (.const true))
  have hcb : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool =>
        if q.2 == bitToGTWord P (d q.1.1) false then some false
        else if q.2 == bitToGTWord P (d q.1.1) true then some true
        else none)
      (encProd E encBits) (encSilentOption encBool) :=
    ComputableInPolyTime.ite
      ((by fun_prop : ComputableInPolyTime (fun q : (ℕ × List Bool × List Bool) × List Bool => q.2)
        (encProd E encBits) encBits).beq (hf.comp (by fun_prop)))
      (ComputableInPolyTime.const (encOut := encSilentOption encBool) (some false))
      (ComputableInPolyTime.ite
        ((by fun_prop : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List Bool) × List Bool => q.2)
          (encProd E encBits) encBits).beq (ht.comp (by fun_prop)))
        (ComputableInPolyTime.const (encOut := encSilentOption encBool) (some true))
        (ComputableInPolyTime.const (encOut := encSilentOption encBool) none))
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (a : ℕ × List Bool × List Bool) (msgWord : List Bool) =>
      if msgWord == bitToGTWord P (d a.1) false then some false
      else if msgWord == bitToGTWord P (d a.1) true then some true
      else none)
    hdec (ComputableInPolyTime.const (encOut := encSilentOption encBool) none) hcb).of_enc_eq
    fun x => ?_
  dsimp only [watersDecryptBit]
  cases watersDecryptEncoded P d x.1 x.2.1 x.2.2 <;> rfl

/-- `watersEncryptWord` is uniform strict PPT on `(1ⁿ, mpk, (ident, m))`. -/
@[fun_prop]
theorem isPPTOn_watersEncryptWord (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encKeyedInput (encProd encBits encBits)) encBits
      (fun x => watersEncryptWord P d ℓ x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E := encKeyedInput (encProd encBits encBits)
  have hcond := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) => x.2.2.1) E encBits))
    (hℓ.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) => x.1) E encUnary))
  have hbit := isPPTOn_watersEncryptEncoded P hd hℓ
  have hstep : IsPPTOn (encProd E encBool) encBits
      (fun p : (ℕ × List Bool × (List Bool × List Bool)) × Bool =>
        watersEncryptEncoded P d ℓ p.1.1 p.1.2.1 p.1.2.2.1 (bitToGTWord P (d p.1.1) p.2)) := by
    refine hbit.preprocess (show ComputableInPolyTime
      (fun q : (ℕ × List Bool × (List Bool × List Bool)) × Bool =>
        (q.1.1, q.1.2.1, q.1.2.2.1, bitToGTWord P (d q.1.1) q.2))
      (encProd E encBool) (encKeyedInput (encProd encBits encBits)) from ?_)
    have hd' : ComputableInPolyTime
        (fun q : (ℕ × List Bool × (List Bool × List Bool)) × Bool => d q.1.1)
        (encProd E encBool) P.G₀.encDesc := hd.comp (by fun_prop)
    have hgt := (computableInPolyTime_bitToGTWord P).comp
      (hd'.prod (by fun_prop : ComputableInPolyTime
        (fun q : (ℕ × List Bool × (List Bool × List Bool)) × Bool => q.2)
        (encProd E encBool) encBool))
    exact (by fun_prop : ComputableInPolyTime _ (encProd E encBool) encUnary).prod
      ((by fun_prop : ComputableInPolyTime _ (encProd E encBool) encBits).prod
        ((by fun_prop : ComputableInPolyTime _ (encProd E encBool) encBits).prod hgt))
  have hmap := hstep.mapMWith
    (program := fun x : ℕ × List Bool × (List Bool × List Bool) => fun b : Bool =>
      watersEncryptEncoded P d ℓ x.1 x.2.1 x.2.2.1 (bitToGTWord P (d x.1) b))
    (ComputableInPolyTime.bitsToList.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) => x.2.2.2) E encBits))
  have hwrap : ComputableInPolyTime (fun cts : List (List Bool) => true :: encList encBits cts)
      (encList encBits) encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) (.of_eq fun _ => rfl)
  exact (IsPPTOn.ite hcond (hmap.map hwrap)
    (ComputableInPolyTime.const (encIn := E) []).isPPTOn).congr fun x => by
    dsimp only [watersEncryptWord, Function.comp_def]
    by_cases hc : x.2.2.1.length = ℓ x.1
    · simp only [hc, beq_self_eq_true, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [hc, beq_iff_eq, ↓reduceIte]

/-- `watersDecryptWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersDecryptWord (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => watersDecryptWord P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  let E := encKeyedInput encBits
  have hdec := computableInPolyTime_watersDecryptBit P hd
  have hrest : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2.tail)
      E encBits :=
    ComputableInPolyTime.listToBits.comp
      ((ComputableInPolyTime.tail (encA := encBool) (encL := encList encBool)).comp
        (ComputableInPolyTime.bitsToList.comp (by fun_prop)))
  have hframes : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => frames x.2.2.tail)
      E (encList encBits) := computableInPolyTime_frames.comp hrest
  have helem : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool => watersDecryptBit P d q.1.1 q.1.2.1 q.2)
      (encProd E encBits) (encSilentOption encBool) :=
    hdec.comp (show ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool => (q.1.1, q.1.2.1, q.2))
      (encProd E encBits) E by fun_prop)
  have hall : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        (frames x.2.2.tail).all fun c => (watersDecryptBit P d x.1 x.2.1 c).isSome) E encBool :=
    ComputableInPolyTime.allWithInput hframes
      (ComputableInPolyTime.optionIsSome (encB := encBool) helem)
  have hvals : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        (frames x.2.2.tail).map fun c => (watersDecryptBit P d x.1 x.2.1 c).getD false)
      E (encList encBool) :=
    ComputableInPolyTime.mapWithInput hframes
      (ComputableInPolyTime.optionGetDWithInput (encB := encBool) helem (.const false))
  have hinner := ComputableInPolyTime.ite hall
    ((ComputableInPolyTime.optionSome encBits).comp (ComputableInPolyTime.listToBits.comp hvals))
    (ComputableInPolyTime.const (encOut := encSilentOption encBits) none)
  have hnonempty := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsIsEmpty.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2) E encBits))
  have hhead := (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool) false).comp
    (ComputableInPolyTime.bitsToList.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2) E encBits))
  have hskempty := ComputableInPolyTime.bitsIsEmpty.comp (by fun_prop : ComputableInPolyTime
    (fun x : ℕ × List Bool × List Bool => x.2.1) E encBits)
  refine (ComputableInPolyTime.ite (hnonempty.bool_and' hhead)
    (ComputableInPolyTime.ite hskempty
      (ComputableInPolyTime.const (encOut := encSilentOption encBits) none) hinner)
    (ComputableInPolyTime.const (encOut := encSilentOption encBits) none)).of_enc_eq
    fun x => ?_
  rcases x with ⟨n, sk, _ | ⟨_ | _, rest⟩⟩ <;> simp [watersDecryptWord]

/-! ### Challenge Admissibility Polynomial-Time Certificates -/

@[fun_prop]
theorem computableInPolyTime_watersValidEncoded (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
        watersValidEncoded P d ℓ isElemT x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encChallengePairInput (encProd encBits encBits)) encBool := by
  let E := encChallengePairInput (encProd encBits encBits)
  have hℓ' : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => ℓ x.1)
      E encUnary := hℓ.comp (by fun_prop)
  have hd' : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => d x.1)
      E P.G₀.encDesc := hd.comp (by fun_prop)
  have hl0 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.1.1)
      E encBits)) hℓ'
  have hl1 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.2.1)
      E encBits)) hℓ'
  have he0 := hisElem.comp (hd'.prod (by fun_prop : ComputableInPolyTime
    (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.1.2)
    E encBits))
  have he1 := hisElem.comp (hd'.prod (by fun_prop : ComputableInPolyTime
    (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.2.2)
    E encBits))
  exact ((hl0.bool_and' hl1).bool_and' (he0.bool_and' he1)).of_enc_eq fun x => by
    simp [watersValidEncoded, Bool.and_assoc]

@[fun_prop]
theorem computableInPolyTime_watersValid {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × Bool) × (List Bool × Bool) =>
        watersValid ℓ x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encChallengePairInput (encProd encBits encBool)) encBool := by
  let E := encChallengePairInput (encProd encBits encBool)
  have hℓ' : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × Bool) × (List Bool × Bool) => ℓ x.1)
      E encUnary := hℓ.comp (by fun_prop)
  have hl0 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × Bool) × (List Bool × Bool) => x.2.2.1.1)
      E encBits)) hℓ'
  have hl1 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × Bool) × (List Bool × Bool) => x.2.2.2.1)
      E encBits)) hℓ'
  exact (hl0.bool_and' hl1).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_watersValidWord {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
        watersValidWord ℓ x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encChallengePairInput (encProd encBits encBits)) encBool := by
  let E := encChallengePairInput (encProd encBits encBits)
  have hℓ' : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => ℓ x.1)
      E encUnary := hℓ.comp (by fun_prop)
  have hl0 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.1.1)
      E encBits)) hℓ'
  have hl1 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.2.1)
      E encBits)) hℓ'
  have hm := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.1.2)
      E encBits))
    (ComputableInPolyTime.length_bits.comp (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) => x.2.2.2.2)
      E encBits))
  exact ((hl0.bool_and' hl1).bool_and' hm).of_enc_eq fun _ => rfl

/-! ### Typed-to-Encoded Refinement and In-Domain Correctness -/

/-- Word-level `watersSetup` agrees with `typedSetup` pushed forward along
`(TypedMPK.encode, TypedMSK.encode)`. -/
theorem eval_watersSetup_eq_map (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) :
    ProbComp.eval (watersSetup P d ℓ n) =
      (ProbComp.eval (typedSetup P (d n) (ℓ n) n)).map
        (fun km => (km.1.encode, km.2.encode)) := by
  simp only [watersSetup, typedSetup, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b =>
    congrArg _ (funext fun zHead => congrArg _ (funext fun zTail => ?_))))
  simp only [TypedMPK.encode, TypedMSK.encode, List.map_cons, List.map_map, Function.comp_def,
    P.G₀.smul_encode, P.G₁.smul_encode]

/-- Word-level `watersKeyGen` on `msk.encode` and a fixed-length identity agrees with
`typedKeyGen` pushed forward along `TypedSK.encode`. -/
theorem eval_watersKeyGen_encode (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (msk : TypedMSK P (d n)) (ident : { w : List Bool // w.length = ℓ n }) :
    ProbComp.eval (watersKeyGen P d ℓ n msk.encode ident.val) =
      (ProbComp.eval (typedKeyGen P (d n) (ℓ n) n msk ident)).map TypedSK.encode := by
  have hlen : (ident.val.length == ℓ n) = true := beq_iff_eq.mpr ident.property
  simp only [watersKeyGen, typedKeyGen, hlen, ↓reduceIte, TypedMSK.encode, mskSecretWord_packMSK,
    mskUZero_packMSK, watersHashWord_encode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  refine congrArg _ (funext fun r => ?_)
  simp only [TypedSK.encode, P.G₀.smul_encode, P.G₀.add_encode]

/-- Word-level `watersEncryptEncoded` on `mpk.encode`, a fixed-length identity, and `P.GT.encode`
agrees with `typedEncrypt` pushed forward along `TypedCiphertext.encode`. -/
theorem eval_watersEncryptEncoded_encode (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) (mpk : TypedMPK P (d n))
    (ident : { w : List Bool // w.length = ℓ n }) (m : P.GT.Carrier (d n)) :
    ProbComp.eval (watersEncryptEncoded P d ℓ n mpk.encode ident.val (P.GT.encode (d n) m)) =
      (ProbComp.eval (typedEncrypt P (d n) (ℓ n) n mpk ident m)).map TypedCiphertext.encode := by
  have hlen : (ident.val.length == ℓ n) = true := beq_iff_eq.mpr ident.property
  simp only [watersEncryptEncoded, typedEncrypt, hlen, ↓reduceIte, TypedMPK.encode,
    mpkUOne_packMPK, mpkG2Zero_packMPK, mpkG1One_packMPK, watersHashWord_encode P.G₁.toFamily,
    P.pairEncoded_encode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun t => ?_)
  simp only [TypedCiphertext.encode, P.GT.smul_encode, P.GT.add_encode, P.G₁.smul_encode]

/-- Word-level `watersDecryptEncoded` on `sk.encode` and `ct.encode` agrees with `typedDecrypt`
followed by `P.GT.encode`. -/
theorem watersDecryptEncoded_encode (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk : TypedSK P (d n)) (ct : TypedCiphertext P (d n)) :
    watersDecryptEncoded P d n sk.encode ct.encode =
      (typedDecrypt P (d n) sk ct).map (P.GT.encode (d n)) := by
  have hsk : sk.encode.isEmpty = false := by
    simp only [TypedSK.encode]
    exact List.isEmpty_eq_false_iff.mpr (packSK_ne_nil _ _)
  have hct : ct.encode.isEmpty = false := by
    simp only [TypedCiphertext.encode]
    exact List.isEmpty_eq_false_iff.mpr (packCT_ne_nil _ _ _)
  rw [watersDecryptEncoded, hsk, hct]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, TypedSK.encode, TypedCiphertext.encode,
    skD1Word_packSK, skD2Word_packSK, ctC0Word_packCT, ctC1Word_packCT, ctC2Word_packCT,
    P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode, typedDecrypt, Option.map_some]
  congr 1
  rw [Nat.cast_sub (P.G₀.prime_order (d n)).pos, ZMod.natCast_self, zero_sub, Nat.cast_one,
    neg_one_smul, sub_eq_add_neg, add_assoc]

/-- **Word-level correctness of `watersEncodedIBE`** for every canonical identity word of length
`ℓ n` and every target-group element `m : P.GT.Carrier (d n)`, derived directly from
`watersTypedIBE_correct`. -/
theorem decrypt_watersEncryptEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support)
    {ident : List Bool} (hlen : ident.length = ℓ n) (m : P.GT.Carrier (d n))
    {sk : List Bool} (hsk : sk ∈ (ProbComp.eval (watersKeyGen P d ℓ n keys.2 ident)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (watersEncryptEncoded P d ℓ n keys.1 ident (P.GT.encode (d n) m))).support) :
    watersDecryptEncoded P d n sk ct = some (P.GT.encode (d n) m) := by
  let idSub : { w : List Bool // w.length = ℓ n } := ⟨ident, hlen⟩
  rw [eval_watersSetup_eq_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨⟨mpk, msk⟩, hkm, rfl⟩ := hkeys
  rw [eval_watersKeyGen_encode P d ℓ n msk idSub, PMF.mem_support_map_iff] at hsk
  obtain ⟨skT, hskT, rfl⟩ := hsk
  rw [eval_watersEncryptEncoded_encode P d ℓ n mpk idSub m, PMF.mem_support_map_iff] at hct
  obtain ⟨ctT, hctT, rfl⟩ := hct
  have hdec := watersTypedIBE_correct P d ℓ n (mpk, msk) hkm idSub m skT hskT ctT hctT
  dsimp only [watersTypedIBE] at hdec
  rw [watersDecryptEncoded_encode, hdec, Option.map_some]

/-- **Word-level correctness of `watersBitIBE`** for every identity of length `ℓ n` and every bit
`b : Bool`. -/
theorem decrypt_watersEncryptBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support)
    {ident : List Bool} (hlen : ident.length = ℓ n) (b : Bool)
    {sk : List Bool} (hsk : sk ∈ (ProbComp.eval (watersKeyGen P d ℓ n keys.2 ident)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident b)).support) :
    (watersBitIBE P d ℓ n).decrypt sk ct = some b := by
  have henc : watersDecryptEncoded P d n sk ct = some (bitToGTWord P (d n) b) := by
    cases b with
    | false => exact decrypt_watersEncryptEncoded P d ℓ n hkeys hlen 0 hsk hct
    | true => exact decrypt_watersEncryptEncoded P d ℓ n hkeys hlen (P.GT.generator (d n)) hsk hct
  have hne : bitToGTWord P (d n) true ≠ bitToGTWord P (d n) false := by
    simp only [bitToGTWord, ↓reduceIte, Bool.false_eq_true, ne_eq,
      (P.GT.encode_injective (d n)).eq_iff]
    exact P.GT.generator_ne_zero (d n)
  simp only [watersBitIBE, watersDecryptBit, henc]
  cases b with
  | false => simp only [beq_self_eq_true, ↓reduceIte]
  | true => simp only [beq_iff_eq, hne, ↓reduceIte]

/-- **Word-level correctness of `watersWordIBE`** for every identity of length `ℓ n` and every
message word `m : List Bool`. -/
theorem decrypt_watersEncryptWord (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support)
    {ident : List Bool} (hlen : ident.length = ℓ n) (m : List Bool)
    {sk : List Bool} (hsk : sk ∈ (ProbComp.eval (watersKeyGen P d ℓ n keys.2 ident)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (watersEncryptWord P d ℓ n keys.1 ident m)).support) :
    watersDecryptWord P d n sk ct = some m := by
  simp only [watersEncryptWord, hlen, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨cts, hcts, rfl⟩ := hct
  have hskEmpty : sk.isEmpty = false := by
    supp_cases hkeys [watersSetup] with ⟨_, _, _, _, _, _, _, _, rfl⟩
    simp only [watersKeyGen, hlen, beq_self_eq_true, ↓reduceIte] at hsk
    supp_cases hsk [ProbComp.eval_bind] with ⟨_, _, rfl⟩
    exact List.isEmpty_eq_false_iff.mpr (packSK_ne_nil _ _)
  have hall : ∀ (ms : List Bool) (cs : List (List Bool)),
      cs ∈ (ProbComp.eval (ms.mapM fun b =>
        watersEncryptEncoded P d ℓ n keys.1 ident (bitToGTWord P (d n) b))).support →
      (cs.all fun c => (watersDecryptBit P d n sk c).isSome) = true ∧
        cs.map (fun c => (watersDecryptBit P d n sk c).getD false) = ms := by
    intro ms cs hcs
    induction ms generalizing cs with
    | nil =>
      have hcs' : cs ∈ (ProbComp.eval (pure ([] : List (List Bool)))).support := hcs
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcs'
      subst hcs'
      exact ⟨rfl, rfl⟩
    | cons b ms ih =>
      rw [List.mapM_cons] at hcs
      supp_cases hcs [ProbComp.eval_bind, ProbComp.eval_pure] with ⟨c, hc, cs', hcs', rfl⟩
      have hbit := decrypt_watersEncryptBit P d ℓ n hkeys hlen b hsk hc
      dsimp only [watersBitIBE] at hbit
      obtain ⟨hrest, hmap⟩ := ih cs' hcs'
      simp only [List.all_cons, List.map_cons, hbit, Option.isSome_some, Bool.true_and,
        Option.getD_some, hrest, hmap, and_self]
  obtain ⟨h1, h2⟩ := hall m cts hcts
  have hmapId : List.map (⇑encBits) cts = cts := List.map_id cts
  simp only [watersDecryptWord, hskEmpty, Bool.false_eq_true, ↓reduceIte, frames_encList,
    hmapId, h1, h2]

end WatersIBE

end Cslib.Crypto
