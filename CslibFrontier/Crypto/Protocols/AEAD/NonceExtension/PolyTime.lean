/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.CPA
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.IntCtxt
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict oracle-PPT efficiency certificates for subkey-derivation nonce extension

This module isolates the Turing-machine encodings and fixed-parameter strict oracle-PPT
(`IsOraclePPTOn`) certificates for the four generic reductions in
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.CPA` and `IntCtxt`:

* `NonceCipher.encEncQuery` and `NonceCipher.encForgery`: framed encodings for INT-CTXT queries
  and forgeries.
* `PolyCodec`: bundles a typed single-channel `OracleCodec` with polynomial-time coders and a
  polynomial-time reply-truncation schedule. `PolyCodec` certifies syntactic word-level PPT runtime
  on encoded queries and replies only (fixed-parameter `IsOraclePPTOn` under `encQ`/`encR`, not
  asymptotic security-parameter scaling or hardware timing).
* `isOraclePPTOn_kdfCPAReduction`, `isOraclePPTOn_hybridCPAReduction`,
  `isOraclePPTOn_kdfIntCtxtReduction`, and `isOraclePPTOn_slotIntCtxtReduction`: direct
  `IsOraclePPTOn` certificates via `OracleCodec.toWord`, `IsOraclePPTOn.functionOracle_state`, and
  `IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth`.

## Main definitions

* `Cslib.Crypto.NonceCipher.encEncQuery`, `Cslib.Crypto.NonceCipher.encForgery`: framed tuple
  encodings for nonce-based INT-CTXT queries and candidate forgeries.
* `Cslib.Crypto.Protocols.AEAD.encExtCPAQuery`,
  `Cslib.Crypto.Protocols.AEAD.encNonceCipherInput`: named compound encodings for extended-nonce
  CPA queries and 4-tuple single-user cipher inputs.
* `Cslib.Crypto.Protocols.AEAD.PolyCodec`: syntactic word-level polynomial-time codec bundle for
  certifying typed oracle reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_kdfCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_hybridCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_kdfIntCtxtReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_slotIntCtxtReduction`: fixed-parameter strict
  oracle-PPT certificates for all four Layer-A reductions.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3) and Section 9.5 (Attack Game 9.3).
* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### 1. Framed encodings for `NonceCipher.EncQuery` and `NonceCipher.Forgery` -/

namespace NonceCipher

section Encodings

variable {M D C N : Type}

/-- Framed tuple encoding of `NonceCipher.EncQuery M D N`. -/
enc_structure encEncQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    EncQuery M D N where
  msg : encM, ad : encD, nonce : encN

/-- Framed tuple encoding of `NonceCipher.Forgery C D N`. -/
enc_structure encForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    Forgery C D N where
  ct : encC, ad : encD, nonce : encN

end Encodings

end NonceCipher

/-! ### 2. `PolyCodec` and shared polynomial-time helpers -/

namespace Protocols.AEAD

open NonceExtension.Internal
open scoped NonceCipher

/-- Framed tuple encoding of an extended-nonce CPA query `(pair, d, (n₁, n₂))`. -/
abbrev encExtCPAQuery {M D N₁ N₂ : Type} (encM : M ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) :
    (MessagePair M × D × (N₁ × N₂)) ↪ List Bool :=
  encProd (encMessagePair encM) (encProd encD (encProd encN₁ encN₂))

/-- Framed tuple encoding of a 4-tuple `(k', x, d, n₂)` passed to a single-user nonce-cipher
`encrypt` or `decrypt` function. -/
abbrev encNonceCipherInput {K' X D N₂ : Type} (encK' : K' ↪ List Bool) (encX : X ↪ List Bool)
    (encD : D ↪ List Bool) (encN₂ : N₂ ↪ List Bool) : (K' × X × D × N₂) ↪ List Bool :=
  encProd encK' (encProd encX (encProd encD encN₂))

private abbrev encSeenNoncePairs {N₁ N₂ : Type} (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) :
    List (N₁ × N₂) ↪ List Bool :=
  encList (encProd encN₁ encN₂)

/-- A typed single-channel word codec paired with polynomial-time query/reply coders and a reply
length cap, used to certify typed oracle reductions with `IsOraclePPTOn`.

`PolyCodec` certifies **syntactic word-level PPT runtime** on encoded queries and replies under
`encQ` and `encR` (fixed-parameter `IsOraclePPTOn` overhead; it does not certify asymptotic
security-parameter scaling or concrete hardware timing). -/
structure PolyCodec (Q R : Type) (encQ : Q ↪ List Bool) (encR : R ↪ List Bool) where
  /-- Underlying `OracleCodec` between typed queries `Q → R` and single-channel word requests. -/
  codec : OracleCodec Unit Q (fun _ => R)
  /-- Polynomial-time query decoder. -/
  hDecodeQuery : ComputableInPolyTime codec.decodeQuery (encProd (encFinEnum Unit) encBits)
    (encSilentOption encQ)
  /-- Polynomial-time query encoder. -/
  hEncodeQuery : ComputableInPolyTime codec.encodeQuery encQ (encProd (encFinEnum Unit) encBits)
  /-- Polynomial-time reply encoder. -/
  hEncodeReply : ComputableInPolyTime (fun p : Q × R => codec.encodeReply p.1 p.2)
    (encProd encQ encR) encBits
  /-- Per-query word-reply truncation cap. -/
  replyCap : Q → ℕ
  /-- Total reply decoder from capped word replies. -/
  decodeReply : Q → List Bool → R
  /-- Polynomial-time reply-cap schedule. -/
  hReplyCap : ComputableInPolyTime replyCap encQ encUnary
  /-- Polynomial-time reply decoder. -/
  hDecodeReply : ComputableInPolyTime (fun p : Q × List Bool => decodeReply p.1 p.2)
    (encProd encQ encBits) encR
  /-- Inhabited fallback query for dead `Option.getD` branches. -/
  defaultQuery : Q

private theorem polyCodec_query_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ q : Q, (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := pc.hDecodeQuery.polyBounded_length.exists_le
  refine ⟨c * 2 ^ d, d, fun q => ?_⟩
  have h := hlen (pc.codec.encodeQuery q)
  rw [pc.codec.decodeQuery_encodeQuery] at h
  have hunit : (encFinEnum Unit (pc.codec.encodeQuery q).1).length = 0 := by
    cases (pc.codec.encodeQuery q).1
    rfl
  have h2 : (encSilentOption encQ (some q)).length = (encQ q).length + 1 := by enc_len
  have h3 : (encProd (encFinEnum Unit) encBits (pc.codec.encodeQuery q)).length =
      (pc.codec.encodeQuery q).2.length + 1 := by
    rw [length_encProd, hunit, encBits_apply]
    omega
  rw [h2, h3] at h
  have h1 : (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := by
    have heq : (pc.codec.encodeQuery q).2.length + 1 + 1 = (pc.codec.encodeQuery q).2.length + 2 :=
      Nat.add_assoc _ 1 1
    rw [heq] at h
    omega
  calc (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := h1
    _ ≤ c * (2 * ((pc.codec.encodeQuery q).2.length + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    _ = c * 2 ^ d * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
        rw [Nat.mul_pow, mul_assoc]

private theorem polyCodec_reply_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ (q : Q) (w : List Bool),
      (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length ≤
        c * ((encQ q).length + 1) ^ d := by
  obtain ⟨cr, dr, hcap⟩ := pc.hReplyCap.polyBounded_length.exists_le
  obtain ⟨cd, dd, hdec⟩ := pc.hDecodeReply.polyBounded_length.exists_le
  refine ⟨cd * (2 + cr + 2) ^ dd, (dr + 1) * dd, fun q w => ?_⟩
  have hw : (List.take (pc.replyCap q) w).length ≤ cr * ((encQ q).length + 1) ^ dr := by
    have h := hcap q
    simp only [encUnary_apply, List.length_replicate] at h
    exact (List.length_take_le _ _).trans h
  have h := hdec (q, List.take (pc.replyCap q) w)
  have hbase : (encProd encQ encBits (q, List.take (pc.replyCap q) w)).length + 1 ≤
      (2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1) := by
    have hp : (encProd encQ encBits (q, List.take (pc.replyCap q) w)).length =
        2 * (encQ q).length + (List.take (pc.replyCap q) w).length + 1 := by enc_len
    have hpow1 : (encQ q).length + 1 ≤ ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero dr) _
    have hpow2 : ((encQ q).length + 1) ^ dr ≤ ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dr)
    have h1 : 2 * (encQ q).length + 2 ≤ 2 * ((encQ q).length + 1) ^ (dr + 1) := by
      have := Nat.mul_le_mul_left 2 hpow1
      omega
    have h2 : cr * ((encQ q).length + 1) ^ dr ≤ cr * ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.mul_le_mul_left cr hpow2
    have h3 : (2 + cr) * ((encQ q).length + 1) ^ (dr + 1) ≤
        (2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hp]
    calc 2 * (encQ q).length + (List.take (pc.replyCap q) w).length + 1 + 1
        ≤ (2 * (encQ q).length + 2) + cr * ((encQ q).length + 1) ^ dr := by omega
      _ ≤ 2 * ((encQ q).length + 1) ^ (dr + 1) + cr * ((encQ q).length + 1) ^ (dr + 1) :=
          Nat.add_le_add h1 h2
      _ = (2 + cr) * ((encQ q).length + 1) ^ (dr + 1) := (Nat.add_mul _ _ _).symm
      _ ≤ _ := h3
  calc (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length
      ≤ cd * ((encProd encQ encBits (q, List.take (pc.replyCap q) w)).length + 1) ^ dd := h
    _ ≤ cd * ((2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1)) ^ dd :=
        Nat.mul_le_mul_left cd (Nat.pow_le_pow_left hbase dd)
    _ = cd * (2 + cr + 2) ^ dd * ((encQ q).length + 1) ^ ((dr + 1) * dd) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]

private theorem lookup_eq_find? {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V)) (n₁ : N₁) :
    slots.lookup n₁ = (slots.find? fun e => n₁ == e.1).map Prod.snd := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [List.lookup_cons, List.find?_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

private theorem lookupSlot_eq_find? {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V))
    (n₁ : N₁) :
    lookupSlot slots n₁ =
      ((slots.zip (List.range slots.length).reverse).find? fun e => n₁ == e.1.1).map
        fun e => (e.2, e.1.2) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [lookupSlot, List.length_cons, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
      List.find?_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

private theorem computableInPolyTime_lookup {N₁ V : Type} [DecidableEq N₁]
    {encN₁ : N₁ ↪ List Bool} {encV : V ↪ List Bool} :
    ComputableInPolyTime (fun p : List (N₁ × V) × N₁ => p.1.lookup p.2)
      (encProd (encList (encProd encN₁ encV)) encN₁) (encSilentOption encV) := by
  have heq : (fun p : List (N₁ × V) × N₁ => p.1.lookup p.2) =
      fun p => (p.1.find? fun e => p.2 == e.1).map Prod.snd :=
    funext fun ⟨l, n₁⟩ => lookup_eq_find? l n₁
  rw [heq]
  realize_ppt

private theorem computableInPolyTime_lookupSlot {N₁ V : Type} [DecidableEq N₁]
    {encN₁ : N₁ ↪ List Bool} {encV : V ↪ List Bool} :
    ComputableInPolyTime (fun p : List (N₁ × V) × N₁ => lookupSlot p.1 p.2)
      (encProd (encList (encProd encN₁ encV)) encN₁) (encSilentOption (encProd encUnary encV)) := by
  have heq : (fun p : List (N₁ × V) × N₁ => lookupSlot p.1 p.2) =
      fun p => ((p.1.zip (List.range p.1.length).reverse).find? fun e => p.2 == e.1.1).map
        fun e => (e.2, e.1.2) :=
    funext fun ⟨l, n₁⟩ => lookupSlot_eq_find? l n₁
  rw [heq]
  realize_ppt

private theorem simulate_functionOracle {Q₁ Q₂ Q₃ R₁ S : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Unit Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) R₁) (req : Unit × List Bool) (s : S) :
    ProbOracleComp.simulate sim
      (c.functionOracle (m := StateT S (ProbOracleComp spec₂)) h req s) =
      c.functionOracle (m := StateT S (ProbOracleComp spec₃))
        (fun q st => ProbOracleComp.simulate sim (h q st)) req s := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q =>
    dsimp only
    let h' : StateT S (ProbOracleComp spec₃) R₁ := fun st => ProbOracleComp.simulate sim (h q st)
    change ProbOracleComp.simulate sim ((c.encodeReply q <$> h q).run s) =
      (c.encodeReply q <$> h').run s
    rw [StateT.run_map, StateT.run_map, ProbOracleComp.simulate_map]
    rfl

private theorem run_functionOracle_bounded_growth
    {Q R α State : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encOut : α ↪ List Bool} {encSt : State ↪ List Bool}
    (pcIn : PolyCodec Q R encQ encR)
    {AWord : FunctionOracleComp Unit α}
    (hA : IsOraclePPTOn encUnit encOut fun _ => AWord)
    {typed : Q → StateT State (FunctionOracleComp Unit) R}
    (htyped : IsOraclePPTOn (encProd encUnit (encProd encQ encSt)) (encProd encR encSt)
      fun p => typed p.2.1 p.2.2)
    (init : State) (inv : State → Prop) (hinit : inv init)
    {growth : List Bool → ℕ}
    (hgrowth : PolyBounded (fun p : Unit × List Bool => (encProd encUnit encBits p).length)
      fun p => growth p.2)
    (hpreserve : ∀ q st, inv st → ∀ res ∈ OracleComp.support (typed q st),
      inv res.2 ∧ (encSt res.2).length ≤ (encSt st).length + growth (pcIn.codec.encodeQuery q).2) :
    IsOraclePPTOn encUnit (encProd encOut encSt) fun _ =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (pcIn.codec.functionOracle typed)) AWord).run init := by
  have hhandler := IsOraclePPTOn.functionOracle_state (Caller := Unit)
    (input := encUnit) (opEncoding := encFinEnum Unit) (typed := fun _ => typed)
    pcIn.codec pcIn.defaultQuery pcIn.hDecodeQuery pcIn.hEncodeReply htyped
  refine hA.run_interpret_preprocess_open_of_bounded_growth
    (input := encUnit) (prepare := fun _ => ()) (initial := fun _ => init)
    (growth := fun _ w => growth w) (.const ()) hhandler (.const init)
    (fun _ => inv) (fun _ => hinit) hgrowth ?_
  intro _ req st hinv res hres
  unfold OracleCodec.functionOracle at hres
  cases hd : pcIn.codec.decodeQuery req with
  | none =>
    simp only [hd] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hinv, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hres
    change res ∈ OracleComp.support ((pcIn.codec.encodeReply q <$> typed q).run st) at hres
    rw [StateT.run_map] at hres
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hreq := (pcIn.codec.decodeQuery_eq_some_iff req q).mp hd
    rw [← hreq]
    exact hpreserve q st hinv raw hraw

private theorem computableInPolyTime_cpaGuard {M D N₁ N₂ St : Type}
    [DecidableEq N₁] [DecidableEq N₂]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {encSt : St ↪ List Bool} {valid : M → M → Bool} {validN₁ : N₁ → Bool} {validN₂ : N₂ → Bool}
    (okOf : St → Bool) (seenOf : St → List (N₁ × N₂))
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hOk : ComputableInPolyTime okOf encSt encBool)
    (hSeen : ComputableInPolyTime seenOf encSt (encSeenNoncePairs encN₁ encN₂)) :
    ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × St =>
        okOf p.2.2 && valid p.2.1.1.msg₀ p.2.1.1.msg₁ && validN₁ p.2.1.2.2.1 &&
          validN₂ p.2.1.2.2.2 && decide ((p.2.1.2.2.1, p.2.1.2.2.2) ∉ seenOf p.2.2))
      (encProd encUnit (encProd (encExtCPAQuery encM encD encN₁ encN₂) encSt)) encBool := by
  realize_ppt

private theorem computableInPolyTime_intCtxtGuard {M D N₁ N₂ St : Type}
    [DecidableEq N₁] [DecidableEq N₂]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {encSt : St ↪ List Bool} {validMsg : M → Bool} {validN₁ : N₁ → Bool} {validN₂ : N₂ → Bool}
    (okOf : St → Bool) (seenOf : St → List (N₁ × N₂))
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hOk : ComputableInPolyTime okOf encSt encBool)
    (hSeen : ComputableInPolyTime seenOf encSt (encSeenNoncePairs encN₁ encN₂)) :
    ComputableInPolyTime
      (fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × St =>
        okOf p.2.2 && validMsg p.2.1.msg && validN₁ p.2.1.nonce.1 && validN₂ p.2.1.nonce.2 &&
          decide ((p.2.1.nonce.1, p.2.1.nonce.2) ∉ seenOf p.2.2))
      (encProd encUnit (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) encSt))
      encBool := by
  realize_ppt

private theorem encQuery_component_len_le {M D N₁ N₂ : Type}
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {q : NonceCipher.EncQuery M D (N₁ × N₂)} {B : ℕ}
    (hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤ B) :
    (encM q.msg).length ≤ B ∧ (encD q.ad).length ≤ B ∧
      (encN₁ q.nonce.1).length ≤ B ∧ (encN₂ q.nonce.2).length ≤ B := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢

private theorem enc_encrypt_len_le {K' M D C N₁ N₂ : Type}
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {E : NonceCipher K' M D C N₂} {ce de B KBound : ℕ}
    (heLen : ∀ p : K' × M × D × N₂,
      (encC (E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
        ce * ((encNonceCipherInput encK' encM encD encN₂ p).length + 1) ^ de)
    {q : NonceCipher.EncQuery M D (N₁ × N₂)}
    (hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤ B)
    {k' : K'} (hk : (encK' k').length ≤ KBound) :
    (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤ ce * (2 * KBound + 6 * B + 8) ^ de := by
  obtain ⟨hM, hD, _, hN₂⟩ := encQuery_component_len_le hQ
  refine (heLen (k', q.msg, q.ad, q.nonce.2)).trans
    (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left ?_ de))
  enc_len

/-! ### 3. Private state encodings and handler PPT certificates -/

section ReductionPPT

variable {K' M D C N₁ N₂ : Type}

private enc_structure encKdfCPAState (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool)
    (encK' : K' ↪ List Bool) : KdfCPAState N₁ N₂ K' where
  ok : encBool, seen : (encSeenNoncePairs encN₁ encN₂), cache : (encList (encProd encN₁ encK'))

private enc_structure encHybridCPAState (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool)
    (encK' : K' ↪ List Bool) : HybridCPAState N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  slots : (encList (encProd encN₁ (encSilentOption encK')))

private enc_structure encKdfIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) (encK' : K' ↪ List Bool) :
    KdfIntCtxtState C D N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  log : (encList (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))),
  cache : (encList (encProd encN₁ encK'))

private enc_structure encSlotIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) (encK' : K' ↪ List Bool) :
    SlotIntCtxtState C D N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  log : (encList (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))),
  slots : (encList (encProd encN₁ (encSilentOption encK')))

private theorem isOraclePPTOn_kdfCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (encExtCPAQuery encM encD encN₁ encN₂) (encKdfCPAState encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encKdfCPAState encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfCPAHandler E valid validN₁ validN₂ b p.2.1 p.2.2) := by
  have hLookup := computableInPolyTime_lookup (encN₁ := encN₁) (encV := encK')
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encIn := encProd encUnit
    (encProd (encExtCPAQuery encM encD encN₁ encN₂) (encKdfCPAState encN₁ encN₂ encK'))
  let encOut := encProd (encSilentOption encC) (encKdfCPAState encN₁ encN₂ encK')
  have hGuard := computableInPolyTime_cpaGuard (encD := encD)
    (encSt := encKdfCPAState encN₁ encN₂ encK')
    KdfCPAState.ok KdfCPAState.seen hValid hValidN₁ hValidN₂ (by realize_ppt) (by realize_ppt)
  have hLook : ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × KdfCPAState N₁ N₂ K' =>
        p.2.2.cache.lookup p.2.1.2.2.1) encIn (encSilentOption encK') :=
    hLookup.comp
      (g := fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × KdfCPAState N₁ N₂ K' =>
        (p.2.2.cache, p.2.1.2.2.1))
      (by realize_ppt)
  have hNone : IsOraclePPTOn encIn encOut fun p =>
      (fun k' => (some (E.encrypt k' (if b then p.2.1.1.msg₁ else p.2.1.1.msg₀)
        p.2.1.2.1 p.2.1.2.2.2),
        ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, (p.2.1.2.2.1, k') :: p.2.2.cache⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply p.2.1.2.2.1 :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hSome : IsOraclePPTOn (Operation := Unit) (encProd encIn encK') encOut fun q =>
      pure (some (E.encrypt q.2 (if b then q.1.2.1.1.msg₁ else q.1.2.1.1.msg₀)
        q.1.2.1.2.1 q.1.2.1.2.2.2),
        ⟨true, (q.1.2.1.2.2.1, q.1.2.1.2.2.2) :: q.1.2.2.seen, q.1.2.2.cache⟩) := by
    realize_ppt
  have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
      pure (none, ⟨false, p.2.2.seen, p.2.2.cache⟩) := by
    realize_ppt
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p k' =>
        pure (some (E.encrypt k' (if b then p.2.1.1.msg₁ else p.2.1.1.msg₀)
          p.2.1.2.1 p.2.1.2.2.2),
          ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, p.2.2.cache⟩))
      hNone hSome) hElse).of_eq ?_
  rintro ⟨_, ⟨pair, d, n₁, n₂⟩, st⟩
  dsimp only [kdfCPAHandler, MessagePair.select]
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases st.cache.lookup n₁ <;>
      simp [Option.elim, Bool.cond_eq_ite, OracleCodec.toWord_pure, OracleCodec.toWord_map,
        OracleCodec.toWord_query]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

/-- **Fixed-parameter strict oracle-PPT certificate for `kdfCPAReduction`**: given polynomial-time
encryption/validity checks and word codecs for the extended-nonce CPA oracle (`pcIn`) and PRF
oracle (`pcOut`), translating `kdfCPAReduction` to word queries via `pcOut.codec.toWord` preserves
`IsOraclePPTOn`. -/
theorem isOraclePPTOn_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (MessagePair M × D × (N₁ × N₂)) (Option C)
      (encExtCPAQuery encM encD encN₁ encN₂) (encSilentOption encC))
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfCPAReduction E valid validN₁ validN₂ b (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_kdfCPAHandler pcOut E valid validN₁ validN₂ b
    hEnc hValid hValidN₁ hValidN₂
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hkLen⟩ := polyCodec_reply_len_le pcOut
  let growth (w : List Bool) : ℕ :=
    16 * (cq * (w.length + 1) ^ dq) + 8 * (ck * (cq * (w.length + 1) ^ dq + 1) ^ dk) + 64
  have hRun := run_functionOracle_bounded_growth pcIn hA
    (typed := fun q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (kdfCPAHandler E valid validN₁ validN₂ b q st))
    hTyped (⟨true, [], []⟩ : KdfCPAState N₁ N₂ K') (fun _ => True)
    trivial (growth := growth) (by dsimp only [growth]; growth_poly) fun q st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases q with ⟨pair, d, n₁, n₂⟩
      have hQ := hqLen (pair, d, (n₁, n₂))
      have hN₁ : (encN₁ n₁).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      have hN₂ : (encN₂ n₂).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      dsimp only [kdfCPAHandler] at hres
      split_ifs at hres
      · cases hlook : st.cache.lookup n₁ with
        | some _ =>
          simp only [hlook, OracleCodec.toWord_pure] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
        | none =>
          simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
            OracleCodec.queryWord, Functor.map_map] at hres
          obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
          have hk : (encK' (pcOut.decodeReply n₁ (List.take (pcOut.replyCap n₁) w))).length ≤
              ck * (cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq +
                1) ^ dk :=
            (hkLen n₁ w).trans (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk))
          enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [kdfCPAReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

private theorem isOraclePPTOn_hybridCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec (MessagePair M × D × N₂) (Option C)
      (encProd (encMessagePair encM) (encProd encD encN₂)) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey') :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (encExtCPAQuery encM encD encN₁ encN₂)
          (encHybridCPAState encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encHybridCPAState encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j p.2.1 p.2.2) := by
  have hLookup := computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encIn := encProd encUnit
    (encProd (encExtCPAQuery encM encD encN₁ encN₂) (encHybridCPAState encN₁ encN₂ encK'))
  let encOut := encProd (encSilentOption encC) (encHybridCPAState encN₁ encN₂ encK')
  have hGuard := computableInPolyTime_cpaGuard (encD := encD)
    (encSt := encHybridCPAState encN₁ encN₂ encK')
    HybridCPAState.ok HybridCPAState.seen hValid hValidN₁ hValidN₂ (by realize_ppt) (by realize_ppt)
  have hLook : ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K' =>
        lookupSlot p.2.2.slots p.2.1.2.2.1)
      encIn (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    hLookup.comp
      (g := fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K' =>
        (p.2.2.slots, p.2.1.2.2.1))
      (by realize_ppt)
  have hNewEq : IsOraclePPTOn encIn encOut fun p =>
      (fun reply => (reply, ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
        (p.2.1.2.2.1, none) :: p.2.2.slots⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          (p.2.1.1, p.2.1.2.1, p.2.1.2.2.2) :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hNewNe : IsOraclePPTOn encIn encOut fun p =>
      (fun k' => (some (E.encrypt k'
        (if p.2.2.slots.length < j then p.2.1.1.msg₁ else p.2.1.1.msg₀)
        p.2.1.2.1 p.2.1.2.2.2),
        ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
          (p.2.1.2.2.1, some k') :: p.2.2.slots⟩)) <$>
        ProbOracleComp.sample sampleKey' :=
    ((hSample.isOraclePPTOn (Operation := Unit)).preprocess (.const ())).map_with (by realize_ppt)
  have hNone := IsOraclePPTOn.cond
    (by realize_ppt : ComputableInPolyTime (fun p => decide (p.2.2.slots.length = j))
      encIn encBool)
    hNewEq hNewNe
  have hSomeNone : IsOraclePPTOn (encProd encIn (encProd encUnary (encSilentOption encK')))
      encOut fun q =>
      (fun reply => (reply, ⟨true, (q.1.2.1.2.2.1, q.1.2.1.2.2.2) :: q.1.2.2.seen,
        q.1.2.2.slots⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          (q.1.2.1.1, q.1.2.1.2.1, q.1.2.1.2.2.2) :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hSomeSome : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encIn (encProd encUnary (encSilentOption encK'))) encK') encOut fun r =>
      pure (some (E.encrypt r.2 (if r.1.2.1 < j then r.1.1.2.1.1.msg₁ else r.1.1.2.1.1.msg₀)
        r.1.1.2.1.2.1 r.1.1.2.1.2.2.2),
        ⟨true, (r.1.1.2.1.2.2.1, r.1.1.2.1.2.2.2) :: r.1.1.2.2.seen, r.1.1.2.2.slots⟩) := by
    realize_ppt
  have hSome := IsOraclePPTOn.optionElim
    (opt := fun q : (Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K') ×
      (ℕ × Option K') => q.2.2) (by realize_ppt)
    (onSome := fun q k' =>
      pure (some (E.encrypt k' (if q.2.1 < j then q.1.2.1.1.msg₁ else q.1.2.1.1.msg₀)
        q.1.2.1.2.1 q.1.2.1.2.2.2),
        ⟨true, (q.1.2.1.2.2.1, q.1.2.1.2.2.2) :: q.1.2.2.seen, q.1.2.2.slots⟩))
    hSomeNone hSomeSome
  have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
      pure (none, ⟨false, p.2.2.seen, p.2.2.slots⟩) := by
    realize_ppt
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p v =>
        v.2.elim
          ((fun reply => (reply, ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
            p.2.2.slots⟩)) <$>
            pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
              (p.2.1.1, p.2.1.2.1, p.2.1.2.2.2))
          (fun k' =>
            pure (some (E.encrypt k' (if v.1 < j then p.2.1.1.msg₁ else p.2.1.1.msg₀)
              p.2.1.2.1 p.2.1.2.2.2),
              ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, p.2.2.slots⟩)))
      hNone hSome) hElse).of_eq ?_
  rintro ⟨_, ⟨pair, d, n₁, n₂⟩, st⟩
  dsimp only [hybridCPAHandler, MessagePair.select]
  by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
      decide ((n₁, n₂) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases lookupSlot st.slots n₁ with
    | some val =>
      rcases val with ⟨idx, _ | k'⟩ <;>
        simp [Option.elim, Bool.cond_eq_ite, OracleCodec.toWord_pure, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
    | none =>
      by_cases hj : st.slots.length = j
      · simp only [Option.elim, hj, ↓reduceIte, decide_true, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
      · simp only [Option.elim, hj, ↓reduceIte, decide_false, Bool.false_eq_true,
          Bool.cond_eq_ite, decide_eq_true_eq, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
          OracleCodec.toWord_pure, map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

/-- **Fixed-parameter strict oracle-PPT certificate for `hybridCPAReduction`**: given
polynomial-time encryption/validity checks, an `IsPPTOn` subkey sampler `sampleKey'`, and word
codecs for the extended-nonce (`pcIn`) and single-user (`pcOut`) CPA oracles, `hybridCPAReduction`
preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (MessagePair M × D × (N₁ × N₂)) (Option C)
      (encExtCPAQuery encM encD encN₁ encN₂) (encSilentOption encC))
    (pcOut : PolyCodec (MessagePair M × D × N₂) (Option C)
      (encProd (encMessagePair encM) (encProd encD encN₂)) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_hybridCPAHandler pcOut E valid validN₁ validN₂ sampleKey' j
    hEnc hValid hValidN₁ hValidN₂ hSample
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hSampLen⟩ := hSample.length_le
  let kMax : ℕ := ck * ((encUnit ()).length + 1) ^ dk
  let growth (w : List Bool) : ℕ := 16 * (cq * (w.length + 1) ^ dq) + 8 * kMax + 64
  have hRun := run_functionOracle_bounded_growth pcIn hA
    (typed := fun q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j q st))
    hTyped (⟨true, [], []⟩ : HybridCPAState N₁ N₂ K') (fun _ => True)
    trivial (growth := growth) (by dsimp only [growth]; growth_poly) fun q st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases q with ⟨pair, d, n₁, n₂⟩
      have hQ := hqLen (pair, d, (n₁, n₂))
      have hN₁ : (encN₁ n₁).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      have hN₂ : (encN₂ n₂).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      dsimp only [hybridCPAHandler] at hres
      by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
          decide ((n₁, n₂) ∉ st.seen)) = true
      · simp only [hcond, ↓reduceIte] at hres
        cases hlook : lookupSlot st.slots n₁ with
        | some val =>
          rcases val with ⟨_, _ | _⟩
          · simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
          · simp only [hlook, OracleCodec.toWord_pure] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
        | none =>
          simp only [hlook] at hres
          by_cases hj : st.slots.length = j
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
              OracleCodec.toWord_pure] at hres
            obtain ⟨k', hk', heq⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure heq
            have hk : (encK' k').length ≤ kMax :=
              hSampLen () k' ((ProbOracleComp.support_sample sampleKey').subset hk')
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [hybridCPAReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

private theorem isOraclePPTOn_kdfIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encKdfIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encKdfIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtHandler E validMsg validN₁ validN₂ p.2.1 p.2.2) := by
  have hLookup := computableInPolyTime_lookup (encN₁ := encN₁) (encV := encK')
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encIn := encProd encUnit
    (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
      (encKdfIntCtxtState encC encD encN₁ encN₂ encK'))
  let encOut := encProd (encSilentOption encC) (encKdfIntCtxtState encC encD encN₁ encN₂ encK')
  have hGuard := computableInPolyTime_intCtxtGuard (encD := encD)
    (encSt := encKdfIntCtxtState encC encD encN₁ encN₂ encK')
    KdfIntCtxtState.ok KdfIntCtxtState.seen hValidMsg hValidN₁ hValidN₂
    (by realize_ppt) (by realize_ppt)
  have hLook : ComputableInPolyTime
      (fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × KdfIntCtxtState C D N₁ N₂ K' =>
        p.2.2.cache.lookup p.2.1.nonce.1) encIn (encSilentOption encK') :=
    hLookup.comp
      (g := fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × KdfIntCtxtState C D N₁ N₂ K' =>
        (p.2.2.cache, p.2.1.nonce.1))
      (by realize_ppt)
  have hNone : IsOraclePPTOn encIn encOut fun p =>
      (fun k' =>
        let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
        (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
          ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
          (p.2.1.nonce.1, k') :: p.2.2.cache⟩)) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply p.2.1.nonce.1 :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hSome : IsOraclePPTOn (Operation := Unit) (encProd encIn encK') encOut fun q =>
      let c := E.encrypt q.2 q.1.2.1.msg q.1.2.1.ad q.1.2.1.nonce.2
      pure (some c, ⟨true, (q.1.2.1.nonce.1, q.1.2.1.nonce.2) :: q.1.2.2.seen,
        ⟨c, q.1.2.1.ad, (q.1.2.1.nonce.1, q.1.2.1.nonce.2)⟩ :: q.1.2.2.log,
        q.1.2.2.cache⟩) := by
    realize_ppt
  have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
      pure (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.cache⟩) := by
    realize_ppt
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p k' =>
        let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
        pure (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
          ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
          p.2.2.cache⟩))
      hNone hSome) hElse).of_eq ?_
  rintro ⟨_, q, st⟩
  dsimp only [kdfIntCtxtHandler]
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases st.cache.lookup q.nonce.1 <;>
      simp [Option.elim, OracleCodec.toWord_pure, OracleCodec.toWord_map,
        OracleCodec.toWord_query]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_kdfIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (hDec : ComputableInPolyTime (fun p : K' × C × D × N₂ => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encC encD encN₂) (encSilentOption encM))
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
        (encKdfIntCtxtState encC encD encN₁ encN₂ encK')) encBool
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtFinish E validN₁ validN₂ p.1 p.2) := by
  have hLookup := computableInPolyTime_lookup (encN₁ := encN₁) (encV := encK')
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let encFP := encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
    (encKdfIntCtxtState encC encD encN₁ encN₂ encK')
  let encFS := encProd encFP (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))
  have hFGuard : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × KdfIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        q.1.2.ok && validN₁ q.2.nonce.1 && validN₂ q.2.nonce.2 && decide (q.2 ∉ q.1.2.log))
      encFS encBool := by
    realize_ppt
  have hFLook : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × KdfIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) => q.1.2.cache.lookup q.2.nonce.1)
      encFS (encSilentOption encK') :=
    hLookup.comp
      (g := fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
        KdfIntCtxtState C D N₁ N₂ K') × NonceCipher.Forgery C D (N₁ × N₂) =>
        (q.1.2.cache, q.2.nonce.1))
      (by realize_ppt)
  have hFNone : IsOraclePPTOn encFS encBool fun q =>
      (fun k' => (E.decrypt k' q.2.ct q.2.ad q.2.nonce.2).isSome) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply q.2.nonce.1 :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)
  have hFSome : IsOraclePPTOn (Operation := Unit) (encProd encFS encK') encBool fun r =>
      pure (E.decrypt r.2 r.1.2.ct r.1.2.ad r.1.2.nonce.2).isSome := by
    realize_ppt
  have hFElse : IsOraclePPTOn (Operation := Unit) encFS encBool fun _ => pure false := by
    realize_ppt
  have hSomeBranch := IsOraclePPTOn.cond hFGuard
    (IsOraclePPTOn.optionElim hFLook
      (onSome := fun q k' => pure (E.decrypt k' q.2.ct q.2.ad q.2.nonce.2).isSome)
      hFNone hFSome) hFElse
  refine (IsOraclePPTOn.optionElim (opt := fun p => p.1) (by realize_ppt)
    (onSome := fun p f =>
      if (p.2.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ p.2.log)) = true then
        (p.2.cache.lookup f.nonce.1).elim
          ((fun k' => (E.decrypt k' f.ct f.ad f.nonce.2).isSome) <$>
            pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply f.nonce.1)
          (fun k' => pure (E.decrypt k' f.ct f.ad f.nonce.2).isSome)
      else pure false)
    (by realize_ppt : IsOraclePPTOn (Operation := Unit) encFP encBool fun _ => pure false)
    hSomeBranch).of_eq ?_
  rintro ⟨out, st⟩
  cases out with
  | none => simp [Option.elim, kdfIntCtxtFinish, OracleCodec.toWord_pure]
  | some f =>
    dsimp only [Option.elim, kdfIntCtxtFinish]
    by_cases hc : (st.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ st.log)) = true
    · simp only [hc, ↓reduceIte]
      cases st.cache.lookup f.nonce.1 <;>
        simp [OracleCodec.toWord_pure, OracleCodec.toWord_map, OracleCodec.toWord_query]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

/-- **Fixed-parameter strict oracle-PPT certificate for `kdfIntCtxtReduction`**: given
polynomial-time encryption/decryption/validity checks and word codecs for the extended-nonce
encryption oracle (`pcIn`) and PRF oracle (`pcOut`), `kdfIntCtxtReduction` preserves
`IsOraclePPTOn`. -/
theorem isOraclePPTOn_kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hDec : ComputableInPolyTime (fun p : K' × C × D × N₂ => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encC encD encN₂) (encSilentOption encM))
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (hA : IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))) fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtReduction E validMsg validN₁ validN₂ (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_kdfIntCtxtHandler pcOut E validMsg validN₁ validN₂
    hEnc hValidMsg hValidN₁ hValidN₂
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hkLen⟩ := polyCodec_reply_len_le pcOut
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let inv (st : KdfIntCtxtState C D N₁ N₂ K') : Prop :=
    ∀ p ∈ st.cache, (encK' p.2).length ≤ ck * ((encN₁ p.1).length + 1) ^ dk
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let KLen (w : List Bool) : ℕ := ck * (Q w + 1) ^ dk
  let CLen (w : List Bool) : ℕ := ce * (2 * KLen w + 6 * Q w + 8) ^ de
  let growth (w : List Bool) : ℕ := 64 * Q w + 16 * KLen w + 32 * CLen w + 256
  have hRun := run_functionOracle_bounded_growth pcIn hA
    (typed := fun q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st))
    hTyped (⟨true, [], [], []⟩ : KdfIntCtxtState C D N₁ N₂ K') inv
    (by simp [inv]) (growth := growth) (by dsimp only [growth, CLen, KLen, Q]; growth_poly)
    fun q st hinv res hres => by
      have hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤
          Q (pcIn.codec.encodeQuery q).2 := hqLen q
      obtain ⟨_, hD, hN₁, hN₂⟩ := encQuery_component_len_le hQ
      dsimp only [kdfIntCtxtHandler] at hres
      split_ifs at hres
      · cases hlook : st.cache.lookup q.nonce.1 with
        | some k' =>
          simp only [hlook, OracleCodec.toWord_pure] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
          have hk : (encK' k').length ≤ KLen (pcIn.codec.encodeQuery q).2 :=
            (hinv (q.nonce.1, k') (by simp [hlist])).trans
              (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (Nat.add_le_add_right hN₁ 1) dk))
          have hC : (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤
              CLen (pcIn.codec.encodeQuery q).2 := enc_encrypt_len_le heLen hQ hk
          refine ⟨hinv, ?_⟩
          enc_len
            [encKdfIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
        | none =>
          simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
            OracleCodec.queryWord, Functor.map_map] at hres
          obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
          set k' := pcOut.decodeReply q.nonce.1 (List.take (pcOut.replyCap q.nonce.1) w)
          have hk0 := hkLen q.nonce.1 w
          have hk : (encK' k').length ≤ KLen (pcIn.codec.encodeQuery q).2 :=
            hk0.trans (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk))
          have hC : (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤
              CLen (pcIn.codec.encodeQuery q).2 := enc_encrypt_len_le heLen hQ hk
          refine ⟨fun p hp => (List.mem_cons.mp hp).elim (· ▸ hk0) (hinv p), ?_⟩
          enc_len
            [encKdfIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        refine ⟨hinv, ?_⟩
        enc_len [encKdfIntCtxtState_apply, encSeenNoncePairs, growth]
  have hFinish := isOraclePPTOn_kdfIntCtxtFinish pcOut E validN₁ validN₂ hDec hValidN₁ hValidN₂
  refine (hRun.bind hFinish).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [kdfIntCtxtReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    simulate_run_interpret, OracleCodec.interpret_adapt]
  simp_rw [simulate_functionOracle]

private def slotIntCtxtReplyUpdate (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : SlotIntCtxtState C D N₁ N₂ K') (nextSlots : List (N₁ × Option K')) (reply : Option C) :
    Option C × SlotIntCtxtState C D N₁ N₂ K' :=
  match reply with
  | some c =>
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, nextSlots⟩)
  | none => (none, ⟨false, st.seen, st.log, st.slots⟩)

private def slotIntCtxtEncryptStep (E : NonceCipher K' M D C N₂)
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (nextSlots : List (N₁ × Option K')) (k' : K') :
    Option C × SlotIntCtxtState C D N₁ N₂ K' :=
  let c := E.encrypt k' q.msg q.ad q.nonce.2
  (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
    ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, nextSlots⟩)

private theorem isOraclePPTOn_slotIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey') :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encSlotIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j p.2.1 p.2.2) := by
  have hLookup := computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  let QSt := NonceCipher.EncQuery M D (N₁ × N₂) × SlotIntCtxtState C D N₁ N₂ K'
  let encQSt := encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  let encSlots := encList (encProd encN₁ (encSilentOption encK'))
  let encIn := encProd encUnit encQSt
  let encOut := encProd (encSilentOption encC) (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  have hGuard := computableInPolyTime_intCtxtGuard (encD := encD)
    (encSt := encSlotIntCtxtState encC encD encN₁ encN₂ encK')
    SlotIntCtxtState.ok SlotIntCtxtState.seen hValidMsg hValidN₁ hValidN₂
    (by realize_ppt) (by realize_ppt)
  let In := Unit × QSt
  have hLook : ComputableInPolyTime (fun p : In => lookupSlot p.2.2.slots p.2.1.nonce.1)
      encIn (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    hLookup.comp (g := fun p : In => (p.2.2.slots, p.2.1.nonce.1)) (by realize_ppt)
  have hUpd : ComputableInPolyTime
      (fun p : QSt × List (N₁ × Option K') × Option C =>
        slotIntCtxtReplyUpdate p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encQSt (encProd encSlots (encSilentOption encC))) encOut := by
    unfold slotIntCtxtReplyUpdate
    realize_ppt
  have hEncStep : ComputableInPolyTime
      (fun p : QSt × List (N₁ × Option K') × K' =>
        slotIntCtxtEncryptStep E p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encQSt (encProd encSlots encK')) encOut := by
    unfold slotIntCtxtEncryptStep
    realize_ppt
  have hNewEq : IsOraclePPTOn encIn encOut fun p : In =>
      slotIntCtxtReplyUpdate p.2.1 p.2.2 ((p.2.1.nonce.1, none) :: p.2.2.slots) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          ⟨p.2.1.msg, p.2.1.ad, p.2.1.nonce.2⟩ :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (hUpd.comp
      (g := fun r : In × Option C => ((r.1.2.1, r.1.2.2),
        (r.1.2.1.nonce.1, none) :: r.1.2.2.slots, r.2))
      (by realize_ppt))
  have hNewNe : IsOraclePPTOn encIn encOut fun p : In =>
      (fun k' => slotIntCtxtEncryptStep E p.2.1 p.2.2 ((p.2.1.nonce.1, some k') :: p.2.2.slots) k')
        <$> ProbOracleComp.sample sampleKey' :=
    ((hSample.isOraclePPTOn (Operation := Unit)).preprocess (.const ())).map_with (hEncStep.comp
      (g := fun r : In × K' => ((r.1.2.1, r.1.2.2),
        (r.1.2.1.nonce.1, some r.2) :: r.1.2.2.slots, r.2))
      (by realize_ppt))
  have hNone := IsOraclePPTOn.cond
    (by realize_ppt : ComputableInPolyTime (fun p : In => decide (p.2.2.slots.length = j))
      encIn encBool)
    hNewEq hNewNe
  have hSomeNone : IsOraclePPTOn (encProd encIn (encProd encUnary (encSilentOption encK')))
      encOut fun q : In × (ℕ × Option K') =>
      slotIntCtxtReplyUpdate q.1.2.1 q.1.2.2 q.1.2.2.slots <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
          ⟨q.1.2.1.msg, q.1.2.1.ad, q.1.2.1.nonce.2⟩ :=
    (hQueryWord.preprocess (by realize_ppt)).map_with (hUpd.comp
      (g := fun r : (In × (ℕ × Option K')) × Option C =>
        ((r.1.1.2.1, r.1.1.2.2), r.1.1.2.2.slots, r.2))
      (by realize_ppt))
  have hSomeSome : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encIn (encProd encUnary (encSilentOption encK'))) encK') encOut
      fun r : (In × (ℕ × Option K')) × K' =>
      pure (slotIntCtxtEncryptStep E r.1.1.2.1 r.1.1.2.2 r.1.1.2.2.slots r.2) :=
    (hEncStep.comp
      (g := fun r : (In × (ℕ × Option K')) × K' =>
        ((r.1.1.2.1, r.1.1.2.2), r.1.1.2.2.slots, r.2))
      (by realize_ppt)).isOraclePPTOn
  have hSome := IsOraclePPTOn.optionElim
    (opt := fun q : In × (ℕ × Option K') => q.2.2) (by realize_ppt)
    (onSome := fun q k' => pure (slotIntCtxtEncryptStep E q.1.2.1 q.1.2.2 q.1.2.2.slots k'))
    hSomeNone hSomeSome
  have hElse : IsOraclePPTOn (Operation := Unit) encIn encOut fun p =>
      pure (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.slots⟩) := by
    realize_ppt
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p v => v.2.elim
        (slotIntCtxtReplyUpdate p.2.1 p.2.2 p.2.2.slots <$>
          pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
            ⟨p.2.1.msg, p.2.1.ad, p.2.1.nonce.2⟩)
        (fun k' => pure (slotIntCtxtEncryptStep E p.2.1 p.2.2 p.2.2.slots k')))
      hNone hSome) hElse).of_eq ?_
  rintro ⟨_, q, st⟩
  dsimp only [slotIntCtxtHandler, slotIntCtxtReplyUpdate, slotIntCtxtEncryptStep]
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte]
    cases lookupSlot st.slots q.nonce.1 with
    | some val =>
      rcases val with ⟨_, _ | k'⟩
      · simp only [Option.elim, OracleCodec.toWord_map, OracleCodec.toWord_query]
        rfl
      · simp only [Option.elim, OracleCodec.toWord_pure]
    | none =>
      by_cases hj : st.slots.length = j
      · simp only [Option.elim, hj, ↓reduceIte, decide_true, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
        rfl
      · simp only [Option.elim, hj, ↓reduceIte, decide_false, Bool.false_eq_true,
          OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_pure,
          map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem computableInPolyTime_slotIntCtxtFinish [DecidableEq C] [DecidableEq D]
    [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encD : D ↪ List Bool} {encC : C ↪ List Bool}
    {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (j : ℕ)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    ComputableInPolyTime
      (fun p : Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K' =>
        slotIntCtxtFinish validN₁ validN₂ j p.1 p.2)
      (encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
        (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
      (encSilentOption (NonceCipher.encForgery encC encD encN₂)) := by
  have hLookup := computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')
  let encPP := encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  let encPS := encProd encPP (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))
  have hPLook : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) => lookupSlot q.1.2.slots q.2.nonce.1)
      encPS (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    hLookup.comp
      (g := fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
        SlotIntCtxtState C D N₁ N₂ K') × NonceCipher.Forgery C D (N₁ × N₂) =>
        (q.1.2.slots, q.2.nonce.1))
      (by realize_ppt)
  have hPTidx : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        (lookupSlot q.1.2.slots q.2.nonce.1).elim q.1.2.slots.length Prod.fst)
      encPS encUnary :=
    ComputableInPolyTime.optionElimWithInput hPLook (by realize_ppt) (by realize_ppt)
  have hPCond : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        q.1.2.ok && validN₁ q.2.nonce.1 && validN₂ q.2.nonce.2 && decide (q.2 ∉ q.1.2.log) &&
          decide ((lookupSlot q.1.2.slots q.2.nonce.1).elim q.1.2.slots.length Prod.fst = j))
      encPS encBool := by
    realize_ppt
  have hPSome := hPCond.ite
    (by realize_ppt : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        (some ⟨q.2.ct, q.2.ad, q.2.nonce.2⟩ : Option (NonceCipher.Forgery C D N₂)))
      encPS (encSilentOption (NonceCipher.encForgery encC encD encN₂)))
    (by realize_ppt : ComputableInPolyTime
      (fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
      encPS (encSilentOption (NonceCipher.encForgery encC encD encN₂)))
  refine (ComputableInPolyTime.optionElimWithInput
    (value := fun p : Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
      SlotIntCtxtState C D N₁ N₂ K' => p.1)
    (fallback := fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
    (body := fun p f =>
      if p.2.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ p.2.log) &&
          decide ((lookupSlot p.2.slots f.nonce.1).elim p.2.slots.length Prod.fst = j) then
        some ⟨f.ct, f.ad, f.nonce.2⟩
      else none)
    (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime
      (fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
      encPP (encSilentOption (NonceCipher.encForgery encC encD encN₂)))
    hPSome).of_enc_eq fun ⟨out, st⟩ => ?_
  cases out with
  | none => rfl
  | some f =>
    dsimp only [slotIntCtxtFinish, Option.elim]
    cases lookupSlot st.slots f.nonce.1 <;> rfl

private theorem slotIntCtxt_reply_growth {encK' : K' ↪ List Bool} {encM : M ↪ List Bool}
    {encD : D ↪ List Bool} {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC)}
    {cr dr B KMax CMax : ℕ}
    (hrLen : ∀ (q : NonceCipher.EncQuery M D N₂) (w : List Bool),
      (encSilentOption encC (pcOut.decodeReply q (List.take (pcOut.replyCap q) w))).length ≤
        cr * ((NonceCipher.encEncQuery encM encD encN₂ q).length + 1) ^ dr)
    {q : NonceCipher.EncQuery M D (N₁ × N₂)} {st : SlotIntCtxtState C D N₁ N₂ K'}
    (hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤ B)
    (hinv : ∀ p ∈ st.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ KMax)
    (pushNone : Bool) (w : List Bool) :
    let nextSlots := if pushNone then (q.nonce.1, none) :: st.slots else st.slots
    let res := slotIntCtxtReplyUpdate q st nextSlots
      (pcOut.decodeReply ⟨q.msg, q.ad, q.nonce.2⟩
        (List.take (pcOut.replyCap ⟨q.msg, q.ad, q.nonce.2⟩) w))
    (∀ p ∈ res.2.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ KMax) ∧
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK' res.2).length ≤
      (encSlotIntCtxtState encC encD encN₁ encN₂ encK' st).length +
        (64 * B + 16 * KMax + 32 * CMax + 32 * (cr * (6 * B + 8) ^ dr) + 256) := by
  obtain ⟨hM, hD, hN₁, hN₂⟩ := encQuery_component_len_le hQ
  dsimp only [slotIntCtxtReplyUpdate]
  cases hdec : pcOut.decodeReply ⟨q.msg, q.ad, q.nonce.2⟩
      (List.take (pcOut.replyCap ⟨q.msg, q.ad, q.nonce.2⟩) w) with
  | none =>
    refine ⟨hinv, ?_⟩
    enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs]
  | some c =>
    have hr := hrLen ⟨q.msg, q.ad, q.nonce.2⟩ w
    rw [hdec] at hr
    have hC : (encC c).length ≤ cr * (6 * B + 8) ^ dr := by
      refine (Nat.le_of_lt (Nat.lt_succ_self _)).trans (hr.trans
        (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left ?_ dr)))
      enc_len [NonceCipher.encEncQuery_apply]
    cases pushNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hinv, ?_⟩
      enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]
    · simp only [↓reduceIte]
      refine ⟨fun p hp k' hk' => ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | htail
        · cases hk'
        · exact hinv p htail k' hk'
      · enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]

private theorem slotIntCtxt_step_growth [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    {cq dq cr dr ce de kMax : ℕ}
    (hqLen : ∀ q, (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤
      cq * ((pcIn.codec.encodeQuery q).2.length + 1) ^ dq)
    (hrLen : ∀ (q : NonceCipher.EncQuery M D N₂) (w : List Bool),
      (encSilentOption encC (pcOut.decodeReply q (List.take (pcOut.replyCap q) w))).length ≤
        cr * ((NonceCipher.encEncQuery encM encD encN₂ q).length + 1) ^ dr)
    (heLen : ∀ p : K' × M × D × N₂,
      (encC (E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
        ce * ((encNonceCipherInput encK' encM encD encN₂ p).length + 1) ^ de)
    (hSampLen : ∀ k' ∈ (ProbComp.eval sampleKey').support, (encK' k').length ≤ kMax)
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (hinv : ∀ p ∈ st.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ kMax)
    {res : Option C × SlotIntCtxtState C D N₁ N₂ K'}
    (hres : res ∈ OracleComp.support (pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q st))) :
    let Qw := cq * ((pcIn.codec.encodeQuery q).2.length + 1) ^ dq
    let CLw := ce * (2 * kMax + 6 * Qw + 8) ^ de
    let RLw := cr * (6 * Qw + 8) ^ dr
    (∀ p ∈ res.2.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ kMax) ∧
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK' res.2).length ≤
      (encSlotIntCtxtState encC encD encN₁ encN₂ encK' st).length +
        (64 * Qw + 16 * kMax + 32 * CLw + 32 * RLw + 256) := by
  obtain ⟨_, hD, hN₁, hN₂⟩ := encQuery_component_len_le (hqLen q)
  dsimp only [slotIntCtxtHandler] at hres
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte] at hres
    cases hlook : lookupSlot st.slots q.nonce.1 with
    | some val =>
      rcases val with ⟨_, _ | k'⟩
      · simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
          OracleCodec.queryWord, Functor.map_map] at hres
        obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        exact slotIntCtxt_reply_growth hrLen (hqLen q) hinv false w
      · simp only [hlook, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        have hl : st.slots.lookup q.nonce.1 = some (some k') := by
          rw [← lookupSlot_snd_eq_lookup, hlook]
          rfl
        obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hl
        have hk := hinv (q.nonce.1, some k') (by simp [hlist]) k' rfl
        have hC := enc_encrypt_len_le heLen (hqLen q) hk
        refine ⟨hinv, ?_⟩
        enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]
    | none =>
      simp only [hlook] at hres
      by_cases hj : st.slots.length = j
      · simp only [hj, ↓reduceIte, OracleCodec.toWord_map, OracleCodec.toWord_query,
          OracleCodec.queryWord, Functor.map_map] at hres
        obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        exact slotIntCtxt_reply_growth hrLen (hqLen q) hinv true w
      · simp only [hj, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
          OracleCodec.toWord_pure] at hres
        obtain ⟨k', hk', heq⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure heq
        have hk : (encK' k').length ≤ kMax :=
          hSampLen k' ((ProbOracleComp.support_sample sampleKey').subset hk')
        have hC := enc_encrypt_len_le heLen (hqLen q) hk
        refine ⟨fun p hp k'' hk'' => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | htail
          · cases hk''
            exact hk
          · exact hinv p htail k'' hk''
        · enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    refine ⟨hinv, ?_⟩
    enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs]

/-- **Fixed-parameter strict oracle-PPT certificate for `slotIntCtxtReduction`**: given
polynomial-time encryption/validity checks, an `IsPPTOn` subkey sampler `sampleKey'`, and word
codecs for the extended-nonce (`pcIn`) and single-user (`pcOut`) encryption oracles,
`slotIntCtxtReduction` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_slotIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (hA : IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))) fun _ => AWord) :
    IsOraclePPTOn encUnit (encSilentOption (NonceCipher.encForgery encC encD encN₂)) fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j
          (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_slotIntCtxtHandler pcOut E validMsg validN₁ validN₂ sampleKey' j
    hEnc hValidMsg hValidN₁ hValidN₂ hSample
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨cr, dr, hrLen⟩ := polyCodec_reply_len_le pcOut
  obtain ⟨ck, dk, hSampLen⟩ := hSample.length_le
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let kMax : ℕ := ck * ((encUnit ()).length + 1) ^ dk
  let inv (st : SlotIntCtxtState C D N₁ N₂ K') : Prop :=
    ∀ p ∈ st.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ kMax
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let CLen (w : List Bool) : ℕ := ce * (2 * kMax + 6 * Q w + 8) ^ de
  let RLen (w : List Bool) : ℕ := cr * (6 * Q w + 8) ^ dr
  let growth (w : List Bool) : ℕ := 64 * Q w + 16 * kMax + 32 * CLen w + 32 * RLen w + 256
  have hRun := run_functionOracle_bounded_growth pcIn hA hTyped
    (⟨true, [], [], []⟩ : SlotIntCtxtState C D N₁ N₂ K') inv
    (by simp [inv]) (growth := growth) (by dsimp only [growth, CLen, RLen, Q]; growth_poly)
    fun q st hinv res hres =>
      slotIntCtxt_step_growth pcIn pcOut E validMsg validN₁ validN₂ sampleKey' j
        hqLen hrLen heLen (hSampLen ()) q st hinv hres
  have hPost := computableInPolyTime_slotIntCtxtFinish (encK' := encK') (encD := encD)
    (encC := encC) (encN₁ := encN₁) (encN₂ := encN₂) validN₁ validN₂ j hValidN₁ hValidN₂
  refine (hRun.map hPost).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [slotIntCtxtReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

end ReductionPPT

end Protocols.AEAD

end Cslib.Crypto
