/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.Threshold.Signature
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Core Unified Blind, Multi-, and Threshold Signature Interfaces and Games

Core domain records, RFC 9591 `H1`–`H5` domain-separated framing, and canonical interfaces and
two-phase rushing security games for blind, multi-, and threshold signature protocols (downstream
computational reductions tracked in `#18079`). Concrete library wirings (`BlindSchnorr`, `MuSig`,
`FROST`), checked negative attack witnesses, and finite-field non-vacuity checks live in
`CslibFrontier.Crypto.Protocols.Signatures.Unified`.

## Main definitions

* **Shared records & session table:** `KeyPair`, `MsgSigPair`, `NoncePairOut`, `OpenSession`,
  `takeOpenSession`, `sampleFinTuple`, `samplePartyMap`.
* **RFC 9591 `H1`–`H5` framing:** `RFC9591HashDomain`, `RFC9591HashDomain.tagBytes`,
  `rfc9591Concat` (fixed-context RFC 9591 Section 6 concatenation), `escapeBytes`, `rfc9591Frame`
  (variable-context byte-stuffed prefix-free framing), `rfc9591H1Input`–`rfc9591H5Input`, and
  `RFC9591HashSuite` (`H1`–`H5`, `frostBindingPrefix`, `frostBindingFactor`, `frostChallenge`).
* **Blind signatures (`BlindSignature`):** interactive blind signature interface hooking into
  `Cslib.Crypto.Signature.Scheme` (`BlindSignature.toSignatureScheme`), with concurrent two-phase
  one-more unforgeability (`BlindSignature.omufOracle`, `BlindSignature.omufExperiment`,
  `BlindSignature.OMUF`) and parallel two-message blindness (`BlindSignature.blindnessExperiment`,
  `BlindSignature.Blindness`).
* **Multi-signatures (`MultiSignature`):** MuSig2-style interface with explicit `keyAgg` and a
  two-phase rushing honest-cosigner signing oracle (`MultiSignature.rogueKeyOracle`,
  `MultiSignature.rogueKeyEufCmaExperiment`, `MultiSignature.RogueKeyEUFCMA`) checking aggregate-key
  freshness `(keyAgg forgery.pks, forgery.msg)` (Nick–Ruffing–Seurin, CRYPTO 2021, Section 2.2).
* **Threshold signatures (`ThresholdSignature`):** two-round commit-then-sign `t`-of-`n` interface
  (contrasting with existing one-round `Cslib.Crypto.Protocols.Threshold.Signature.Scheme`, while
  reusing its `CombineResult` type), with a two-phase rushing signing-session oracle
  (`ThresholdSignature.tsSignOracle`, `ThresholdSignature.tsUfCmaExperiment`,
  `ThresholdSignature.TSUFCMA`) and identifiable abort (`ThresholdSignature.IdentifiableAbort`).

## Main results

* **RFC 9591 domain separation:** `rfc9591Concat_injective`, `rfc9591Frame_injective`,
  `rfc9591Frame_ne_of_domain_ne`, and bit-level `bytesToBitsBE_rfc9591Frame_injective` (reusing
  `Cslib.Crypto.bytesToBitsBE_injective`).
* **Generic correctness & OMUF boundaries:** `BlindSignature.prob_correctnessExperiment_of_correct`,
  `BlindSignature.toSignatureScheme_correct`, `BlindSignature.omufExperiment_empty_advantage_zero`,
  `BlindSignature.omufExperiment_trivial_verify_advantage_one`, and
  `ThresholdSignature.prob_honestExperiment_of_correct`.

## Scope

`RFC9591HashSuite` routes `H1`–`H5` through byte-stuffed prefix-free `rfc9591Frame` rather than raw
RFC 9591 Section 6 concatenation (`rfc9591Concat`), giving unconditional cross-context and
cross-domain separation (`rfc9591Frame_injective`); fixed-context RFC 9591 Section 6 concatenation
is provided separately by `rfc9591Concat` (`rfc9591Concat_injective`). Computational ROM / AGM
forking reductions are out of scope; asymptotic security predicates are parameterized by an
adversary class `Admissible`.

## References

* RFC 9591, *The Flexible Round-Optimized Schnorr Threshold (FROST) Protocol for Two-Round Schnorr
  Signatures*, Sections 4–6 (<https://www.rfc-editor.org/rfc/rfc9591.html>).
* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020.
* J. Nick, T. Ruffing, Y. Seurin, *MuSig2: Simple Two-Round Schnorr Multi-Signatures*, CRYPTO 2021.
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapters 13 and 22.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Signatures

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.Threshold.Signature (CombineResult)
open scoped NNReal

/-! ### 1. Shared Domain Records and Sampling Helpers -/

/-- A public verification key paired with its secret signing key. -/
@[ext] structure KeyPair (PK SK : Type) where
  /-- Public verification key. -/ pk : PK
  /-- Secret signing key. -/ sk : SK

/-- A candidate `(msg, sig)` pair for forgery and one-more unforgeability games. -/
@[ext] structure MsgSigPair (M Sig : Type) where
  /-- Message. -/ msg : M
  /-- Signature on `msg`. -/ sig : Sig

/-- Handwritten `DecidableEq` for `MsgSigPair` so `decide` unfolds cleanly across module
boundaries. -/
instance instDecidableEqMsgSigPair {M Sig : Type} [DecidableEq M] [DecidableEq Sig] :
    DecidableEq (MsgSigPair M Sig)
  | ⟨m₁, s₁⟩, ⟨m₂, s₂⟩ =>
    if hm : m₁ = m₂ then
      if hs : s₁ = s₂ then isTrue (by rw [hm, hs])
      else isFalse (fun h => hs (congrArg MsgSigPair.sig h))
    else isFalse (fun h => hm (congrArg MsgSigPair.msg h))

/-- A secret round-1 nonce state paired with its public commitment or nonce value. -/
@[ext] structure NoncePairOut (NonceSec NoncePub : Type) where
  /-- Secret nonce state kept private by the signer. -/ sec : NonceSec
  /-- Public nonce commitment broadcast in round 1. -/ pub : NoncePub

/-- An open two-round signing session tracked by a stateful interactive oracle. -/
structure OpenSession (St : Type) where
  /-- Fresh session identifier allocated in round 1. -/ sid : ℕ
  /-- Honest round-1 secret state consumed at most once in round 2. -/ state : St

/-- Look up and remove open session `sid` from `sessions` (single-use state consumption). -/
def takeOpenSession {St : Type} (sid : ℕ) :
    List (OpenSession St) → Option (St × List (OpenSession St))
  | [] => none
  | sess :: rest =>
      if sess.sid = sid then some (sess.state, rest)
      else (fun p => let (s, rem) := p; (s, sess :: rem)) <$> takeOpenSession sid rest

/-- Looking up any session identifier in an empty session table fails. -/
@[simp, scoped grind =]
theorem takeOpenSession_nil {St : Type} (sid : ℕ) :
    takeOpenSession (St := St) sid [] = none := rfl

/-- Looking up the head session identifier removes it and returns its stored round-1 state. -/
@[simp, scoped grind =]
theorem takeOpenSession_cons_self {St : Type} (sid : ℕ) (s : St) (rest : List (OpenSession St)) :
    takeOpenSession sid (⟨sid, s⟩ :: rest) = some (s, rest) := by
  simp only [takeOpenSession, ↓reduceIte]

/-- Sample `n` independent draws of `draw : ProbComp α` as a `Fin n → α` tuple. -/
def sampleFinTuple {α : Type} : (n : ℕ) → ProbComp α → ProbComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, draw => do
      let x ← draw
      let xs ← sampleFinTuple n draw
      return Fin.cons x xs

/-- Every entry of `sampleFinTuple` lies in the support of `draw`. -/
theorem mem_support_sampleFinTuple {α : Type} {n : ℕ} {draw : ProbComp α}
    {f : Fin n → α} (hf : f ∈ (ProbComp.eval (sampleFinTuple n draw)).support) (i : Fin n) :
    f i ∈ (ProbComp.eval draw).support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [sampleFinTuple] at hf
    supp_cases hf
    rename_i x hx xs hxs
    refine Fin.cases (by simpa only [Fin.cons_zero] using hx)
      (fun j => by simpa only [Fin.cons_succ] using ih hxs j) i

/-- Sample an independent value from `draw : ProbComp α` for each party in a finite `Party` type. -/
noncomputable def samplePartyMap {Party α : Type} [Fintype Party]
    (draw : ProbComp α) : ProbComp (Party → α) :=
  (fun f p => f (Fintype.equivFin Party p)) <$> sampleFinTuple (Fintype.card Party) draw

/-- Every entry of a supported `samplePartyMap` draw lies in the support of `draw`. -/
theorem mem_support_samplePartyMap {Party α : Type} [Fintype Party] {draw : ProbComp α}
    {f : Party → α} (hf : f ∈ (ProbComp.eval (samplePartyMap draw)).support) (p : Party) :
    f p ∈ (ProbComp.eval draw).support := by
  simp only [samplePartyMap] at hf
  supp_cases hf
  rename_i tup htup
  exact mem_support_sampleFinTuple htup (Fintype.equivFin Party p)

/-- An experiment whose distribution is `PMF.pure true` accepts with real probability `1`. -/
theorem prob_eq_one_of_eval_pure_true {e : Experiment}
    (h : ProbComp.eval e = PMF.pure true) : Pr[e] = 1 := by
  rw [h]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one]

/-- An experiment evaluating to `PMF.pure true` has exact advantage `1` against `PMF.pure false`. -/
theorem advantage_pure_false_eq_one_of_eval_pure_true {e : Experiment}
    (h : ProbComp.eval e = PMF.pure true) :
    Game.advantage (ProbComp.eval e) (PMF.pure false) = 1 := by
  rw [h, Game.advantage_pure_of_ne (by decide)]

/-- An experiment evaluating to `PMF.pure false` has advantage `0` against `PMF.pure false`. -/
theorem advantage_pure_false_eq_zero_of_eval_pure_false {e : Experiment}
    (h : ProbComp.eval e = PMF.pure false) :
    Game.advantage (ProbComp.eval e) (PMF.pure false) = 0 := by
  rw [h, Game.advantage_self]

/-- A bind whose continuation evaluates to `PMF.pure b` on every supported draw evaluates to
`PMF.pure b`. -/
theorem eval_bind_eq_pure_of_support {α : Type} (src : ProbComp α) (next : α → Experiment)
    (b : Bool) (h : ∀ a ∈ (ProbComp.eval src).support, ProbComp.eval (next a) = PMF.pure b) :
    ProbComp.eval (src >>= next) = PMF.pure b := by
  rw [ProbComp.eval_bind]
  exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) h).trans (PMF.bind_const _ _)

/-! ### 2. RFC 9591 `H1`–`H5` Domain-Separated Hash and Binding-Factor Framing -/

/-- The five RFC 9591 hash domains for FROST ciphersuites (RFC 9591, Sections 4 and 6). -/
inductive RFC9591HashDomain : Type where
  /-- `H1`: binding factor domain (`"rho"`). -/ | H1
  /-- `H2`: signature challenge domain (`"chal"`). -/ | H2
  /-- `H3`: nonce generation domain (`"nonce"`). -/ | H3
  /-- `H4`: message digest domain (`"msg"`). -/ | H4
  /-- `H5`: commitment-list digest domain (`"com"`). -/ | H5
  deriving DecidableEq

/-- ASCII byte tag for each RFC 9591 hash domain (`"rho"`, `"chal"`, `"nonce"`, `"msg"`,
`"com"`). -/
@[simp, scoped grind =]
def RFC9591HashDomain.tagBytes : RFC9591HashDomain → List Byte
  | .H1 => [⟨114, by decide⟩, ⟨104, by decide⟩, ⟨111, by decide⟩]
  | .H2 => [⟨99, by decide⟩, ⟨104, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩]
  | .H3 => [⟨110, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩]
  | .H4 => [⟨109, by decide⟩, ⟨115, by decide⟩, ⟨103, by decide⟩]
  | .H5 => [⟨99, by decide⟩, ⟨111, by decide⟩, ⟨109, by decide⟩]

/-- Every RFC 9591 domain tag has at least 3 bytes. -/
theorem RFC9591HashDomain.three_le_length_tagBytes (dom : RFC9591HashDomain) :
    3 ≤ dom.tagBytes.length := by
  cases dom <;> decide

scoped grind_pattern RFC9591HashDomain.three_le_length_tagBytes => dom.tagBytes.length

/-- Prefix-freeness of the five RFC 9591 domain tags. -/
theorem RFC9591HashDomain.tagBytes_append_injective {d₁ d₂ : RFC9591HashDomain}
    {p₁ p₂ : List Byte} (h : d₁.tagBytes ++ p₁ = d₂.tagBytes ++ p₂) : d₁ = d₂ ∧ p₁ = p₂ := by
  cases d₁ <;> cases d₂ <;> simp only [tagBytes, List.cons_append, List.nil_append,
    List.cons.injEq, Fin.mk.injEq] at h
  all_goals first
    | exact ⟨rfl, by tauto⟩
    | (exfalso
       omega)

/-- Fixed-context RFC 9591 domain-separated input `context ++ dom.tagBytes ++ payload`. -/
def rfc9591Concat (context : List Byte) (dom : RFC9591HashDomain) (payload : List Byte) :
    List Byte :=
  context ++ (dom.tagBytes ++ payload)

/-- Unfolding equation for fixed-context `rfc9591Concat`. -/
@[scoped grind =]
theorem rfc9591Concat_def (context : List Byte) (dom : RFC9591HashDomain) (payload : List Byte) :
    rfc9591Concat context dom payload = context ++ (dom.tagBytes ++ payload) := rfl

/-- For any fixed ciphersuite `context`, `rfc9591Concat` is injective in `(dom, payload)`. -/
theorem rfc9591Concat_injective {context : List Byte} {d₁ d₂ : RFC9591HashDomain}
    {p₁ p₂ : List Byte}
    (h : rfc9591Concat context d₁ p₁ = rfc9591Concat context d₂ p₂) : d₁ = d₂ ∧ p₁ = p₂ :=
  RFC9591HashDomain.tagBytes_append_injective (List.append_cancel_left h)

/-- For any fixed ciphersuite `context`, distinct RFC 9591 domains never collide. -/
theorem rfc9591Concat_ne_of_domain_ne {context : List Byte} {d₁ d₂ : RFC9591HashDomain}
    (hne : d₁ ≠ d₂) (p₁ p₂ : List Byte) :
    rfc9591Concat context d₁ p₁ ≠ rfc9591Concat context d₂ p₂ :=
  fun h => hne (rfc9591Concat_injective h).1

/-- Escape a single byte (`0 ↦ [1, 0]`, `1 ↦ [1, 1]`, other `b ↦ [b]`). -/
def escapeByte (b : Byte) : List Byte :=
  if b = ⟨0, by decide⟩ then [⟨1, by decide⟩, ⟨0, by decide⟩]
  else if b = ⟨1, by decide⟩ then [⟨1, by decide⟩, ⟨1, by decide⟩]
  else [b]

/-- Prefix-free byte-stuffed framing for arbitrary-length byte strings, terminated by `0`. -/
def escapeBytes : List Byte → List Byte
  | [] => [⟨0, by decide⟩]
  | b :: rest => escapeByte b ++ escapeBytes rest

/-- Byte-stuffed framing of the empty byte string is the single terminator byte `0`. -/
@[simp, scoped grind =]
theorem escapeBytes_nil : escapeBytes [] = [⟨0, by decide⟩] := rfl

/-- Recursive unfolding equation for byte-stuffed framing `escapeBytes`. -/
@[scoped grind =]
theorem escapeBytes_cons (b : Byte) (rest : List Byte) :
    escapeBytes (b :: rest) = escapeByte b ++ escapeBytes rest := rfl

/-- Every byte-stuffed framing has length at least `1`. -/
theorem one_le_length_escapeBytes (xs : List Byte) : 1 ≤ (escapeBytes xs).length := by
  cases xs with
  | nil => simp only [escapeBytes_nil, List.length_singleton, le_refl]
  | cons b rest =>
    rw [escapeBytes_cons, List.length_append]
    unfold escapeByte
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

scoped grind_pattern one_le_length_escapeBytes => (escapeBytes xs).length

private theorem escapeByte_head_ne_zero (b : Byte) (t u : List Byte) :
    escapeByte b ++ t ≠ ⟨0, by decide⟩ :: u := by
  intro h
  unfold escapeByte at h
  split_ifs at h with hb0 hb1 <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact hb0 h.1

private theorem escapeByte_append_injective {x y : Byte} {u v : List Byte}
    (h : escapeByte x ++ u = escapeByte y ++ v) : x = y ∧ u = v := by
  unfold escapeByte at h
  by_cases hx0 : x = ⟨0, by decide⟩
  · subst hx0
    simp only [↓reduceIte, List.cons_append, List.nil_append] at h
    split_ifs at h with hy0 hy1 <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    · subst hy0
      obtain ⟨_, _, htail⟩ := h
      exact ⟨rfl, htail⟩
    · obtain ⟨_, hmid, _⟩ := h
      exact absurd hmid (by decide)
    · exact absurd h.1.symm hy1
  · by_cases hx1 : x = ⟨1, by decide⟩
    · subst hx1
      simp only [hx0, ↓reduceIte, List.cons_append, List.nil_append] at h
      split_ifs at h with hy0 hy1 <;>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      · obtain ⟨_, hmid, _⟩ := h
        exact absurd hmid (by decide)
      · subst hy1
        obtain ⟨_, _, htail⟩ := h
        exact ⟨rfl, htail⟩
      · exact absurd h.1.symm hy1
    · simp only [hx0, hx1, ↓reduceIte, List.cons_append, List.nil_append] at h
      split_ifs at h with hy0 hy1 <;>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      · exact absurd h.1 hx1
      · exact absurd h.1 hx1
      · exact h

/-- Prefix-free injectivity of `escapeBytes` across arbitrary byte lists and tails. -/
theorem escapeBytes_append_injective {xs ys t₁ t₂ : List Byte}
    (h : escapeBytes xs ++ t₁ = escapeBytes ys ++ t₂) : xs = ys ∧ t₁ = t₂ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [escapeBytes_nil, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons y rest =>
      rw [escapeBytes_nil, escapeBytes_cons, List.append_assoc] at h
      exact absurd h.symm (escapeByte_head_ne_zero y _ t₁)
  | cons x rest ih =>
    cases ys with
    | nil =>
      rw [escapeBytes_nil, escapeBytes_cons, List.append_assoc] at h
      exact absurd h (escapeByte_head_ne_zero x _ t₂)
    | cons y rest' =>
      rw [escapeBytes_cons, escapeBytes_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, htail⟩ := escapeByte_append_injective h
      obtain ⟨rfl, rfl⟩ := ih htail
      exact ⟨rfl, rfl⟩

/-- Unconditional variable-context prefix-free RFC 9591 framing. -/
def rfc9591Frame (context : List Byte) (dom : RFC9591HashDomain) (payload : List Byte) :
    List Byte :=
  escapeBytes context ++ (dom.tagBytes ++ payload)

/-- Unfolding equation for prefix-free `rfc9591Frame`. -/
@[scoped grind =]
theorem rfc9591Frame_def (context : List Byte) (dom : RFC9591HashDomain) (payload : List Byte) :
    rfc9591Frame context dom payload = escapeBytes context ++ (dom.tagBytes ++ payload) := rfl

/-- **Global RFC 9591 framing injectivity**: distinct `(context, dom, payload)` triples never
collide under `rfc9591Frame`. -/
theorem rfc9591Frame_injective {c₁ c₂ : List Byte} {d₁ d₂ : RFC9591HashDomain}
    {p₁ p₂ : List Byte} (h : rfc9591Frame c₁ d₁ p₁ = rfc9591Frame c₂ d₂ p₂) :
    c₁ = c₂ ∧ d₁ = d₂ ∧ p₁ = p₂ := by
  obtain ⟨hc, htail⟩ := escapeBytes_append_injective h
  obtain ⟨hd, hp⟩ := RFC9591HashDomain.tagBytes_append_injective htail
  exact ⟨hc, hd, hp⟩

/-- **Cross-domain separation**: distinct RFC 9591 `H1`..`H5` domains never collide under
`rfc9591Frame`, even across different ciphersuite contexts and payloads. -/
theorem rfc9591Frame_ne_of_domain_ne {c₁ c₂ : List Byte} {d₁ d₂ : RFC9591HashDomain}
    (hne : d₁ ≠ d₂) (p₁ p₂ : List Byte) :
    rfc9591Frame c₁ d₁ p₁ ≠ rfc9591Frame c₂ d₂ p₂ := by
  intro h
  obtain ⟨_, hdom, _⟩ := rfc9591Frame_injective h
  exact hne hdom

/-- Framed `H1` (`"rho"`) binding-factor input. -/
abbrev rfc9591H1Input (context payload : List Byte) : List Byte := rfc9591Frame context .H1 payload
/-- Framed `H2` (`"chal"`) signature-challenge input. -/
abbrev rfc9591H2Input (context payload : List Byte) : List Byte := rfc9591Frame context .H2 payload
/-- Framed `H3` (`"nonce"`) nonce-generation input. -/
abbrev rfc9591H3Input (context payload : List Byte) : List Byte := rfc9591Frame context .H3 payload
/-- Framed `H4` (`"msg"`) message-digest input. -/
abbrev rfc9591H4Input (context payload : List Byte) : List Byte := rfc9591Frame context .H4 payload
/-- Framed `H5` (`"com"`) commitment-list digest input. -/
abbrev rfc9591H5Input (context payload : List Byte) : List Byte := rfc9591Frame context .H5 payload

/-- Bit-level RFC 9591 domain-separation injectivity into word-level random-oracle inputs,
reusing `Cslib.Crypto.bytesToBitsBE_injective`. -/
theorem bytesToBitsBE_rfc9591Frame_injective {c₁ c₂ : List Byte} {d₁ d₂ : RFC9591HashDomain}
    {p₁ p₂ : List Byte}
    (h : bytesToBitsBE (rfc9591Frame c₁ d₁ p₁) = bytesToBitsBE (rfc9591Frame c₂ d₂ p₂)) :
    c₁ = c₂ ∧ d₁ = d₂ ∧ p₁ = p₂ :=
  rfc9591Frame_injective (Cslib.Crypto.bytesToBitsBE_injective h)

/-- An RFC 9591-style domain-separated hash suite routing `H1`..`H5` through byte-stuffed
prefix-free `rfc9591Frame` (rather than raw RFC 9591 Section 6 concatenation `rfc9591Concat`) into
a single byte-level hash `rawHash` and scalar reduction `toScalar`. -/
structure RFC9591HashSuite (q : ℕ) where
  /-- Ciphersuite context string bytes. -/
  context : List Byte
  /-- Underlying byte-level hash function. -/
  rawHash : List Byte → List Byte
  /-- Scalar reduction mapping hash output bytes to `ZMod q`. -/
  toScalar : List Byte → ZMod q

namespace RFC9591HashSuite

/-- `H1` (binding factor hash) in `ZMod q`, framed via `rfc9591Frame`. -/
def H1 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : ZMod q :=
  S.toScalar (S.rawHash (rfc9591H1Input S.context payload))
/-- `H2` (signature challenge hash) in `ZMod q`, framed via `rfc9591Frame`. -/
def H2 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : ZMod q :=
  S.toScalar (S.rawHash (rfc9591H2Input S.context payload))
/-- `H3` (nonce generation hash) in `ZMod q`, framed via `rfc9591Frame`. -/
def H3 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : ZMod q :=
  S.toScalar (S.rawHash (rfc9591H3Input S.context payload))
/-- `H4` (message pre-hash) returning digest bytes, framed via `rfc9591Frame`. -/
def H4 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : List Byte :=
  S.rawHash (rfc9591H4Input S.context payload)
/-- `H5` (commitment-list digest hash) returning digest bytes, framed via `rfc9591Frame`. -/
def H5 {q : ℕ} (S : RFC9591HashSuite q) (payload : List Byte) : List Byte :=
  S.rawHash (rfc9591H5Input S.context payload)

/-- RFC 9591 Section 4.4 binding-factor input prefix `pkBytes ++ H4(msg) ++ H5(encodedCommits)`,
where `H4` and `H5` use byte-stuffed framing `rfc9591Frame` rather than raw `rfc9591Concat`. -/
def frostBindingPrefix {q : ℕ} (S : RFC9591HashSuite q)
    (pkBytes encodedCommits msgBytes : List Byte) : List Byte :=
  pkBytes ++ S.H4 msgBytes ++ S.H5 encodedCommits

/-- RFC 9591 Section 4.4 binding factor `H1(rho_input_prefix ++ signerIdBytes)`, with `H1`, `H4`,
and `H5` routed through byte-stuffed framing `rfc9591Frame` rather than raw `rfc9591Concat`. -/
def frostBindingFactor {q : ℕ} (S : RFC9591HashSuite q)
    (pkBytes encodedCommits msgBytes signerIdBytes : List Byte) : ZMod q :=
  S.H1 (S.frostBindingPrefix pkBytes encodedCommits msgBytes ++ signerIdBytes)

/-- RFC 9591 Section 4.6 signature challenge `H2(RBytes ++ pkBytes ++ msgBytes)`, with `H2` routed
through byte-stuffed framing `rfc9591Frame` rather than raw `rfc9591Concat`. -/
def frostChallenge {q : ℕ} (S : RFC9591HashSuite q) (RBytes pkBytes msgBytes : List Byte) :
    ZMod q :=
  S.H2 (RBytes ++ pkBytes ++ msgBytes)

end RFC9591HashSuite

/-! ### 3. Unified Blind Signature Interface, OMUF, and Blindness -/

/-- Signer round-1 output in a blind signature protocol. -/
@[ext] structure BlindSignerCommit (St Cmt : Type) where
  /-- Signer internal state for round 2. -/ state : St
  /-- Commitment sent to the user. -/ commit : Cmt
/-- User blinding move output in a blind signature protocol. -/
@[ext] structure BlindUserState (USt Chal : Type) where
  /-- User blinding state for unblinding. -/ state : USt
  /-- Blinded challenge sent to the signer. -/ challenge : Chal

/-- Canonical interactive blind signature protocol interface. -/
structure BlindSignature (PK SK M Cmt Chal Resp St USt Sig : Type) where
  /-- Key generation sampling `(pk, sk)`. -/ keyGen : ProbComp (KeyPair PK SK)
  /-- Round 1 (signer): generate session state and commitment. -/
  signerCommit : SK → ProbComp (BlindSignerCommit St Cmt)
  /-- Round 2 (user): blind `m` against `pk` and `cmt`. -/
  userBlind : PK → M → Cmt → ProbComp (BlindUserState USt Chal)
  /-- Round 3 (signer): answer blinded challenge `chal` using `st`. -/
  signerRespond : SK → St → Chal → ProbComp Resp
  /-- User unblinding and transcript check returning `some sig` or `none` on abort. -/
  userUnblind : PK → M → Cmt → USt → Chal → Resp → Option Sig
  /-- Standard signature verification predicate. -/ verify : PK → M → Sig → Bool

namespace BlindSignature

variable {PK SK M Cmt Chal Resp St USt Sig : Type}

/-- Honest single-session blind signing execution between signer and user. -/
def honestSign (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pk : PK) (sk : SK) (m : M) : ProbComp (Option Sig) := do
  let cm ← B.signerCommit sk
  let bl ← B.userBlind pk m cm.commit
  let resp ← B.signerRespond sk cm.state bl.challenge
  return B.userUnblind pk m cm.commit bl.state bl.challenge resp

/-- Honest correctness experiment for a fixed message `m`. -/
def correctnessExperiment (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (m : M) :
    Experiment := do
  let kp ← B.keyGen
  let res ← B.honestSign kp.pk kp.sk m
  return match res with
    | some sig => B.verify kp.pk m sig
    | none => false

/-- Support-level correctness: every honest blind signing run produces `some sig` verified by
`B.verify`. -/
def Correct (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) : Prop :=
  ∀ kp ∈ (ProbComp.eval B.keyGen).support, ∀ m : M,
    ∀ res ∈ (ProbComp.eval (B.honestSign kp.pk kp.sk m)).support,
      ∃ sig, res = some sig ∧ B.verify kp.pk m sig = true

/-- A correct blind signature scheme passes `correctnessExperiment m` with probability `1`. -/
theorem prob_correctnessExperiment_of_correct
    {B : BlindSignature PK SK M Cmt Chal Resp St USt Sig} (hB : B.Correct) (m : M) :
    Pr[B.correctnessExperiment m] = 1 := by
  refine prob_eq_one_of_eval_pure_true ?_
  refine eval_bind_eq_pure_of_support B.keyGen _ true fun kp hkp => ?_
  refine eval_bind_eq_pure_of_support (B.honestSign kp.pk kp.sk m) _ true fun res hres => ?_
  obtain ⟨sig, rfl, hver⟩ := hB kp hkp m res hres
  simp only [hver, ProbComp.eval_pure]

/-- Hook into `Cslib.Crypto.Signature.Scheme` with `Option Sig` signatures. -/
def toSignatureScheme (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pkOfSk : SK → PK) : Cslib.Crypto.Signature.Scheme PK SK M (Option Sig) where
  keyGen := (fun kp => (kp.pk, kp.sk)) <$> B.keyGen
  sign sk m := B.honestSign (pkOfSk sk) sk m
  verify pk m res := match res with
    | some sig => B.verify pk m sig
    | none => false

/-- Correctness of `B` transfers directly to `Cslib.Crypto.Signature.Scheme.Correct` for
`B.toSignatureScheme pkOfSk` whenever `pkOfSk` recovers `kp.pk` on supported key pairs. -/
theorem toSignatureScheme_correct {B : BlindSignature PK SK M Cmt Chal Resp St USt Sig}
    {pkOfSk : SK → PK} (hB : B.Correct)
    (hpk : ∀ kp ∈ (ProbComp.eval B.keyGen).support, pkOfSk kp.sk = kp.pk) :
    (B.toSignatureScheme pkOfSk).Correct := by
  intro keys hkeys m res hres
  simp only [toSignatureScheme, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨kp, hkp, rfl⟩ := hkeys
  simp only [toSignatureScheme, hpk kp hkp] at hres ⊢
  obtain ⟨sig, rfl, hver⟩ := hB kp hkp m res hres
  exact hver

/-! #### One-More Unforgeability (OMUF) -/

/-- Query submitted to the interactive OMUF blind-signing oracle. -/
inductive BlindOracleReq (Chal : Type) : Type where
  /-- Open a new signing session. -/ | openSession
  /-- Complete an open session `sid` with blinded challenge `challenge`. -/
  | completeSession (sid : ℕ) (challenge : Chal)

/-- Response returned by the interactive OMUF blind-signing oracle. -/
inductive BlindOracleResp (Cmt Resp : Type) : Type where
  /-- Session `sid` opened with signer commitment `commit`. -/
  | opened (sid : ℕ) (commit : Cmt)
  /-- Open session completed with signer response `response`. -/
  | responded (response : Resp)
  /-- Rejected completion request. -/ | rejected

/-- Mutable state of the interactive OMUF signing oracle. -/
structure OMUFOracleState (St : Type) where
  /-- Next fresh session identifier. -/ nextSid : ℕ
  /-- Currently open (uncompleted) sessions. -/ openSessions : List (OpenSession St)
  /-- Exact count `ℓ` of completed signing-oracle interactions. -/ completed : ℕ
/-- Initial empty OMUF oracle state. -/
def OMUFOracleState.empty (St : Type) : OMUFOracleState St := ⟨0, [], 0⟩

/-- Stateful interactive blind-signing oracle for the OMUF experiment. -/
def omufOracle (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (sk : SK)
    (req : BlindOracleReq Chal) :
    StateT (OMUFOracleState St) ProbComp (BlindOracleResp Cmt Resp) :=
  fun st =>
    match req with
    | .openSession => do
        let cm ← B.signerCommit sk
        let nextSt : OMUFOracleState St :=
          ⟨st.nextSid + 1, ⟨st.nextSid, cm.state⟩ :: st.openSessions, st.completed⟩
        return (.opened st.nextSid cm.commit, nextSt)
    | .completeSession sid chal =>
        match takeOpenSession sid st.openSessions with
        | none => pure (.rejected, st)
        | some (sessSt, remaining) => do
            let resp ← B.signerRespond sk sessSt chal
            let nextSt : OMUFOracleState St := ⟨st.nextSid, remaining, st.completed + 1⟩
            return (.responded resp, nextSt)

/-- OMUF adversary interacting adaptively with the blind-signing oracle. -/
abbrev OMUFAdversary (PK M Cmt Chal Resp Sig : Type) : Type :=
  PK → ProbOracleComp (fun _ : BlindOracleReq Chal => BlindOracleResp Cmt Resp)
    (List (MsgSigPair M Sig))

/-- OMUF acceptance predicate: after `completed` (`ℓ`) completed interactions, the adversary outputs
strictly more than `ℓ` (`≥ ℓ + 1`) pairwise-distinct valid `(msg, sig)` pairs. -/
def omufAccept [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pk : PK) (completed : ℕ) (forgeries : List (MsgSigPair M Sig)) : Bool :=
  decide (completed < forgeries.length) &&
  decide forgeries.Nodup &&
  forgeries.all fun pair => B.verify pk pair.msg pair.sig

/-- An empty candidate forgery list is always rejected by `omufAccept`. -/
@[simp, scoped grind =]
theorem omufAccept_nil [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (pk : PK) (completed : ℕ) :
    B.omufAccept pk completed [] = false := by
  simp only [omufAccept, List.length_nil, Nat.not_lt_zero, decide_false, Bool.false_and]

/-- Acceptance in OMUF strictly requires `completed < forgeries.length`, pairwise-distinct
forgeries, and validity of every output pair. -/
theorem omufAccept_eq_true_iff [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (pk : PK) (completed : ℕ) (forgeries : List (MsgSigPair M Sig)) :
    B.omufAccept pk completed forgeries = true ↔
      completed < forgeries.length ∧
      forgeries.Nodup ∧
      ∀ pair ∈ forgeries, B.verify pk pair.msg pair.sig = true := by
  simp only [omufAccept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Any accepting OMUF output strictly exceeds the number of completed signing interactions. -/
theorem omufAccept_implies_completed_lt [DecidableEq M] [DecidableEq Sig]
    {B : BlindSignature PK SK M Cmt Chal Resp St USt Sig}
    {pk : PK} {completed : ℕ} {forgeries : List (MsgSigPair M Sig)}
    (h : B.omufAccept pk completed forgeries = true) : completed < forgeries.length :=
  ((B.omufAccept_eq_true_iff pk completed forgeries).mp h).1

scoped grind_pattern omufAccept_implies_completed_lt => B.omufAccept pk completed forgeries

/-- Interactive one-more unforgeability (OMUF) experiment for a blind signature scheme. -/
def omufExperiment [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (A : OMUFAdversary PK M Cmt Chal Resp Sig) : Experiment := do
  let kp ← B.keyGen
  let (forgeries, finalSt) ←
    ((A kp.pk).runState (B.omufOracle kp.sk)).run (OMUFOracleState.empty St)
  return B.omufAccept kp.pk finalSt.completed forgeries

/-- Zero-query OMUF boundary check: an adversary outputting `[]` achieves exact advantage `0`,
while a scheme whose verifier accepts every signature falls to a single-pair zero-query forger
with exact advantage `= 1`. -/
theorem omufExperiment_empty_advantage_zero [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) :
    Game.advantage (ProbComp.eval (B.omufExperiment fun _ => pure [])) (PMF.pure false) = 0 := by
  refine advantage_pure_false_eq_zero_of_eval_pure_false ?_
  refine eval_bind_eq_pure_of_support B.keyGen _ false fun kp _ => ?_
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pure_bind, omufAccept_nil,
    ProbComp.eval_pure]

/-- Checked negative witness for OMUF: any blind signature scheme whose verifier accepts a fixed
`(m, sig)` under every supported public key is broken in zero oracle queries with advantage `1`. -/
theorem omufExperiment_trivial_verify_advantage_one [DecidableEq M] [DecidableEq Sig]
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig) (m : M) (sig : Sig)
    (hver : ∀ kp ∈ (ProbComp.eval B.keyGen).support, B.verify kp.pk m sig = true) :
    Game.advantage (ProbComp.eval (B.omufExperiment fun _ => pure [⟨m, sig⟩]))
      (PMF.pure false) = 1 := by
  refine advantage_pure_false_eq_one_of_eval_pure_true ?_
  refine eval_bind_eq_pure_of_support B.keyGen _ true fun kp hkp => ?_
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pure_bind, OMUFOracleState.empty,
    omufAccept, List.length_singleton, Nat.zero_lt_one, decide_true, List.nodup_singleton,
    List.all_cons, List.all_nil, Bool.and_true, hver kp hkp, ProbComp.eval_pure]

/-- Asymptotic one-more unforgeability (`OMUF`) against an admissibility class `Admissible`. -/
def OMUF
    {PK SK M Cmt Chal Resp St USt Sig : ℕ → Type}
    [∀ κ, DecidableEq (M κ)] [∀ κ, DecidableEq (Sig κ)]
    (B : (κ : ℕ) →
      BlindSignature (PK κ) (SK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (St κ) (USt κ) (Sig κ))
    (Admissible : ((κ : ℕ) →
      OMUFAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A κ => ProbComp.eval ((B κ).omufExperiment (A κ)))
    (fun _ _ => PMF.pure false)
    Admissible

/-! #### Interactive Two-Message Blindness -/

/-- Stage-1 output of a malicious blindness adversary. -/
structure BlindnessChoice (PK M Cmt St₁ : Type) where
  /-- Public verification key. -/ pk : PK
  /-- First challenge message `m₀`. -/ msg₀ : M
  /-- Second challenge message `m₁`. -/ msg₁ : M
  /-- Adversary state carried to round 2. -/ state : St₁
  /-- Signer commitment for session 0. -/ commit₀ : Cmt
  /-- Signer commitment for session 1. -/ commit₁ : Cmt
/-- Stage-2 output of a malicious blindness adversary. -/
structure BlindnessRespPair (St₂ Resp : Type) where
  /-- Final internal state handed to the distinguisher. -/ state : St₂
  /-- Signer response for session 0. -/ resp₀ : Resp
  /-- Signer response for session 1. -/ resp₁ : Resp
/-- Ordered pair of unblinded signatures `(sig₀, sig₁)` for `(msg₀, msg₁)`. -/
@[ext] structure BlindSigPair (Sig : Type) where
  /-- Unblinded signature on `msg₀`. -/ sig₀ : Sig
  /-- Unblinded signature on `msg₁`. -/ sig₁ : Sig

/-- Full view handed to the distinguisher in the parallel two-message blindness experiment. -/
structure BlindnessTranscript (PK Cmt Chal Resp Sig St₂ : Type) where
  /-- Public verification key. -/ pk : PK
  /-- Session 0 commitment. -/ commit₀ : Cmt
  /-- Session 1 commitment. -/ commit₁ : Cmt
  /-- Session 0 blinded challenge. -/ chal₀ : Chal
  /-- Session 1 blinded challenge. -/ chal₁ : Chal
  /-- Final signer state. -/ state : St₂
  /-- Session 0 response. -/ resp₀ : Resp
  /-- Session 1 response. -/ resp₁ : Resp
  /-- Released signatures in `(msg₀, msg₁)` order, or `none` if either session aborted. -/
  released : Option (BlindSigPair Sig)

/-- Interactive parallel two-message blindness adversary (malicious signer plus distinguisher). -/
structure BlindnessAdversary (PK M Cmt Chal Resp Sig St₁ St₂ : Type) where
  /-- Stage 1: choose `(pk, msg₀, msg₁)` and emit round-1 commitments `(commit₀, commit₁)`. -/
  choose : ProbComp (BlindnessChoice PK M Cmt St₁)
  /-- Stage 2: answer blinded challenges `(chal₀, chal₁)`. -/
  respond : St₁ → Chal → Chal → ProbComp (BlindnessRespPair St₂ Resp)
  /-- Stage 3: distinguish the `b = false` and `b = true` transcripts. -/
  distinguish : BlindnessTranscript PK Cmt Chal Resp Sig St₂ → Experiment

/-- Release unblinded signatures in canonical `(msg₀, msg₁)` order iff both sessions succeeded. -/
def releaseBlindPair {Sig : Type} (out₀ out₁ : Option Sig) (b : Bool) :
    Option (BlindSigPair Sig) :=
  match out₀, out₁ with
  | some s₀, some s₁ => some (if b then ⟨s₁, s₀⟩ else ⟨s₀, s₁⟩)
  | _, _ => none

/-- If the left blind-signing session aborts (`none`), `releaseBlindPair` releases `none`. -/
@[simp, scoped grind =]
theorem releaseBlindPair_none_left {Sig : Type} (out₁ : Option Sig) (b : Bool) :
    releaseBlindPair none out₁ b = none := rfl

/-- If the right blind-signing session aborts (`none`), `releaseBlindPair` releases `none`. -/
@[simp, scoped grind =]
theorem releaseBlindPair_none_right {Sig : Type} (out₀ : Option Sig) (b : Bool) :
    releaseBlindPair out₀ none b = none := by
  cases out₀ <;> rfl

/-- Parallel two-message blindness experiment with hidden message-ordering bit `b`. -/
def blindnessExperiment {St₁ St₂ : Type}
    (B : BlindSignature PK SK M Cmt Chal Resp St USt Sig)
    (A : BlindnessAdversary PK M Cmt Chal Resp Sig St₁ St₂) (b : Bool) : Experiment := do
  let ch ← A.choose
  let m0 := if b then ch.msg₁ else ch.msg₀
  let m1 := if b then ch.msg₀ else ch.msg₁
  let bl₀ ← B.userBlind ch.pk m0 ch.commit₀
  let bl₁ ← B.userBlind ch.pk m1 ch.commit₁
  let rp ← A.respond ch.state bl₀.challenge bl₁.challenge
  let out₀ := B.userUnblind ch.pk m0 ch.commit₀ bl₀.state bl₀.challenge rp.resp₀
  let out₁ := B.userUnblind ch.pk m1 ch.commit₁ bl₁.state bl₁.challenge rp.resp₁
  A.distinguish ⟨ch.pk, ch.commit₀, ch.commit₁, bl₀.challenge, bl₁.challenge,
    rp.state, rp.resp₀, rp.resp₁, releaseBlindPair out₀ out₁ b⟩

/-- Asymptotic blindness against an admissibility class `Admissible`. -/
def Blindness
    {PK SK M Cmt Chal Resp St USt Sig : ℕ → Type}
    (B : (κ : ℕ) →
      BlindSignature (PK κ) (SK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (St κ) (USt κ) (Sig κ))
    (Admissible : ∀ {St₁ St₂ : ℕ → Type},
      ((κ : ℕ) →
        BlindnessAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ) (St₁ κ) (St₂ κ)) →
      Prop) : Prop :=
  ∀ {St₁ St₂ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) →
          BlindnessAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ) (St₁ κ) (St₂ κ))
        κ => ProbComp.eval ((B κ).blindnessExperiment (A κ) false))
      (fun (A : (κ : ℕ) →
          BlindnessAdversary (PK κ) (M κ) (Cmt κ) (Chal κ) (Resp κ) (Sig κ) (St₁ κ) (St₂ κ))
        κ => ProbComp.eval ((B κ).blindnessExperiment (A κ) true))
      Admissible

end BlindSignature

/-! ### 4. Unified Multi-Signature Interface and Rogue-Key `EUF-CMA` -/

/-- Canonical `MuSig2`-style `n`-signer multi-signature interface with key aggregation `keyAgg`. -/
structure MultiSignature (n : ℕ) (PK SK M NonceSec NoncePub PartialSig Sig : Type) where
  /-- Per-signer key generation sampling `(pk_i, sk_i)`. -/
  keyGen : ProbComp (KeyPair PK SK)
  /-- Deterministic key aggregation combining `n` cosigner public keys. -/
  keyAgg : (Fin n → PK) → PK
  /-- Round 1: sample one signer's secret nonce state and public nonce contribution. -/
  nonceGen : ProbComp (NoncePairOut NonceSec NoncePub)
  /-- Round 2: produce signer `i`'s partial signature. -/
  partialSign : (Fin n → PK) → (Fin n → NoncePub) → M → Fin n → NonceSec → SK → PartialSig
  /-- Deterministic partial-signature verification for signer `i`. -/
  verifyPartial : (Fin n → PK) → (Fin n → NoncePub) → M → Fin n → PartialSig → Bool
  /-- Deterministic aggregation of `n` partial signatures into one standard signature. -/
  aggregate : (Fin n → PK) → (Fin n → NoncePub) → M → (Fin n → PartialSig) → Sig
  /-- Standard single-key signature verification under `keyAgg pks`. -/
  verify : PK → M → Sig → Bool

namespace MultiSignature

variable {n : ℕ} {PK SK M NonceSec NoncePub PartialSig Sig : Type}

/-- Honest `n`-party multi-signing execution verified under `keyAgg pks`. -/
def honestExperiment (MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig) (m : M) :
    Experiment := do
  let kps ← sampleFinTuple n MS.keyGen
  let nonces ← sampleFinTuple n MS.nonceGen
  let pks : Fin n → PK := fun i => (kps i).pk
  let pubNonces : Fin n → NoncePub := fun i => (nonces i).pub
  let partials : Fin n → PartialSig := fun i =>
    MS.partialSign pks pubNonces m i (nonces i).sec (kps i).sk
  return MS.verify (MS.keyAgg pks) m (MS.aggregate pks pubNonces m partials)

/-- Query to the two-phase rushing honest-cosigner signing oracle in rogue-key `EUF-CMA`. -/
inductive RogueKeyOracleReq (n : ℕ) (PK M NoncePub : Type) : Type where
  /-- Round 1: open a fresh signing session and receive the honest signer's public nonce. -/
  | openSession
  /-- Round 2: complete open session `sid` with adaptively chosen cosigner keys `pks`, honest
  slot `honestIdx`, rushing cosigner nonces `otherNonces`, and message `msg`. -/
  | completeSession (sid : ℕ) (pks : Fin n → PK) (honestIdx : Fin n)
      (otherNonces : Fin n → NoncePub) (msg : M)

/-- Response from the two-phase rushing honest-cosigner signing oracle. -/
inductive RogueKeyOracleResp (NoncePub PartialSig : Type) : Type where
  /-- Session `sid` opened with honest round-1 public nonce `honestNonce`. -/
  | opened (sid : ℕ) (honestNonce : NoncePub)
  /-- Open session completed with honest partial signature `partialSig`. -/
  | responded (partialSig : PartialSig)
  /-- Rejected round-2 request (unknown/consumed `sid` or `pks honestIdx ≠ pk*`). -/
  | rejected

/-- An `(aggPk, msg)` pair recording a completed rogue-key signing session for freshness. -/
@[ext] structure KeyMsgPair (PK M : Type) where
  /-- Aggregate public key `keyAgg pks`. -/ aggPk : PK
  /-- Signed message. -/ msg : M

/-- Handwritten `DecidableEq` for `KeyMsgPair` so `decide` unfolds cleanly across module
boundaries. -/
instance instDecidableEqKeyMsgPair {PK M : Type} [DecidableEq PK] [DecidableEq M] :
    DecidableEq (KeyMsgPair PK M)
  | ⟨k₁, m₁⟩, ⟨k₂, m₂⟩ =>
    if hk : k₁ = k₂ then
      if hm : m₁ = m₂ then isTrue (by rw [hk, hm])
      else isFalse (fun h => hm (congrArg KeyMsgPair.msg h))
    else isFalse (fun h => hk (congrArg KeyMsgPair.aggPk h))

/-- Mutable state of the two-phase rushing rogue-key signing oracle. -/
structure RogueKeyOracleState (PK M NonceSec NoncePub : Type) where
  /-- Next fresh session identifier. -/ nextSid : ℕ
  /-- Currently open (uncompleted) sessions holding honest round-1 nonce pairs. -/
  openSessions : List (OpenSession (NoncePairOut NonceSec NoncePub))
  /-- Completed `(keyAgg pks, msg)` pairs recorded for freshness. -/
  queried : List (KeyMsgPair PK M)

/-- Initial empty rogue-key oracle state. -/
def RogueKeyOracleState.empty (PK M NonceSec NoncePub : Type) :
    RogueKeyOracleState PK M NonceSec NoncePub := ⟨0, [], []⟩

/-- Candidate forgery output by a rogue-key `EUF-CMA` adversary after seeing `pk*`. -/
structure RogueKeyForgery (n : ℕ) (PK M Sig : Type) where
  /-- Adversary-chosen cosigner public-key vector including `pk*` at `honestIdx`. -/
  pks : Fin n → PK
  /-- Slot carrying the honest challenge key `pk*`. -/ honestIdx : Fin n
  /-- Target message (fresh under `(MS.keyAgg pks, msg)`). -/ msg : M
  /-- Candidate multi-signature verified under `keyAgg pks`. -/ sig : Sig

/-- Adaptive two-phase rushing rogue-key `EUF-CMA` adversary. -/
abbrev RogueKeyAdversary (n : ℕ) (PK M NoncePub PartialSig Sig : Type) : Type :=
  PK → ProbOracleComp
    (fun _ : RogueKeyOracleReq n PK M NoncePub => RogueKeyOracleResp NoncePub PartialSig)
    (RogueKeyForgery n PK M Sig)

/-- Stateful two-phase rushing honest-cosigner oracle for `rogueKeyEufCmaExperiment`. -/
def rogueKeyOracle [DecidableEq PK]
    (MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig) (kp : KeyPair PK SK)
    (req : RogueKeyOracleReq n PK M NoncePub) :
    StateT (RogueKeyOracleState PK M NonceSec NoncePub) ProbComp
      (RogueKeyOracleResp NoncePub PartialSig) :=
  fun st =>
    match req with
    | .openSession => do
        let np ← MS.nonceGen
        let nextSt : RogueKeyOracleState PK M NonceSec NoncePub :=
          ⟨st.nextSid + 1, ⟨st.nextSid, np⟩ :: st.openSessions, st.queried⟩
        return (.opened st.nextSid np.pub, nextSt)
    | .completeSession sid pks honestIdx otherNonces msg =>
        if pks honestIdx = kp.pk then
          match takeOpenSession sid st.openSessions with
          | none => pure (.rejected, st)
          | some (np, remaining) =>
              let fullNonces := Function.update otherNonces honestIdx np.pub
              let ps := MS.partialSign pks fullNonces msg honestIdx np.sec kp.sk
              let nextSt : RogueKeyOracleState PK M NonceSec NoncePub :=
                ⟨st.nextSid, remaining, ⟨MS.keyAgg pks, msg⟩ :: st.queried⟩
              pure (.responded ps, nextSt)
        else
          pure (.rejected, st)

/-- Rogue-key `EUF-CMA` experiment: sample honest `(pk*, sk*)`, allow concurrent two-phase rushing
signing sessions and adaptive rogue-key selection, and accept a valid forgery whose aggregate-key
message pair `(MS.keyAgg forgery.pks, forgery.msg)` was never completed in a signing session. -/
def rogueKeyEufCmaExperiment [DecidableEq PK] [DecidableEq M]
    (MS : MultiSignature n PK SK M NonceSec NoncePub PartialSig Sig)
    (A : RogueKeyAdversary n PK M NoncePub PartialSig Sig) : Experiment := do
  let kp ← MS.keyGen
  let (forgery, finalSt) ←
    ((A kp.pk).runState (MS.rogueKeyOracle kp)).run
      (RogueKeyOracleState.empty PK M NonceSec NoncePub)
  return decide (forgery.pks forgery.honestIdx = kp.pk) &&
    decide (⟨MS.keyAgg forgery.pks, forgery.msg⟩ ∉ finalSt.queried) &&
    MS.verify (MS.keyAgg forgery.pks) forgery.msg forgery.sig

/-- Asymptotic rogue-key `EUF-CMA` security against an admissibility class `Admissible`. -/
def RogueKeyEUFCMA
    {n : ℕ → ℕ} {PK SK M NonceSec NoncePub PartialSig Sig : ℕ → Type}
    [∀ κ, DecidableEq (PK κ)] [∀ κ, DecidableEq (M κ)]
    (MS : (κ : ℕ) → MultiSignature (n κ) (PK κ) (SK κ) (M κ) (NonceSec κ)
      (NoncePub κ) (PartialSig κ) (Sig κ))
    (Admissible : ((κ : ℕ) →
      RogueKeyAdversary (n κ) (PK κ) (M κ) (NoncePub κ) (PartialSig κ) (Sig κ)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A κ => ProbComp.eval ((MS κ).rogueKeyEufCmaExperiment (A κ)))
    (fun _ _ => PMF.pure false)
    Admissible

end MultiSignature

/-! ### 5. Unified `t`-of-`n` Threshold Signature Interface, `TS-UF-CMA`, and Identifiable Abort -/

/-- Output of threshold key generation. -/
structure ThresholdKeys (Party PK SK : Type) where
  /-- Single aggregate group verification public key. -/ groupPk : PK
  /-- Per-party public verification shares `vk_i`. -/ verShares : Party → PK
  /-- Per-party secret signing key shares `s_i`. -/ secShares : Party → SK

/-- Canonical `t`-of-`n` two-round threshold signature interface (`FROST` / RFC 9591 style) with
partial-signature verification and identifiable-abort aggregation via `CombineResult`. -/
structure ThresholdSignature (Party PK SK M NonceSec Commit Share Sig : Type) where
  /-- Minimum quorum size `t` required to sign. -/
  threshold : ℕ
  /-- Trusted-dealer or DKG key generation. -/
  keyGen : ProbComp (ThresholdKeys Party PK SK)
  /-- Round 1: sample one signer's secret nonce state and public commitment. -/
  commitGen : ProbComp (NoncePairOut NonceSec Commit)
  /-- Round 2: compute party `i`'s partial signature. -/
  partialSign : PK → Finset Party → (Party → Commit) → M → Party → NonceSec → SK → Share
  /-- Individual partial-signature verification checking party `i`'s share against `vk_i`. -/
  verifyShare : PK → Finset Party → (Party → Commit) → M → Party → PK → Share → Bool
  /-- Aggregate partial signatures over `quorum` (`CombineResult.signature` or `.blame`). -/
  aggregate : PK → Finset Party → (Party → Commit) → (Party → PK) → M → (Party → Share) →
    CombineResult Party Sig
  /-- Standard single-key verification under `groupPk`. -/
  verify : PK → M → Sig → Bool

namespace ThresholdSignature

variable {Party PK SK M NonceSec Commit Share Sig : Type}

/-- Support-level threshold correctness on every authorized quorum (`threshold ≤ quorum.card`). -/
def Correct (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig) : Prop :=
  ∀ keys ∈ (ProbComp.eval TS.keyGen).support,
    ∀ (quorum : Finset Party), TS.threshold ≤ quorum.card →
    ∀ (m : M) (nonces : Party → NoncePairOut NonceSec Commit),
      (∀ i ∈ quorum, nonces i ∈ (ProbComp.eval TS.commitGen).support) →
      let commits : Party → Commit := fun i => (nonces i).pub
      let shares : Party → Share := fun i =>
        TS.partialSign keys.groupPk quorum commits m i (nonces i).sec (keys.secShares i)
      (∀ i ∈ quorum, TS.verifyShare keys.groupPk quorum commits m i (keys.verShares i) (shares i) =
        true) ∧
      ∃ sig, TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .signature sig ∧
        TS.verify keys.groupPk m sig = true

/-- Honest threshold signing experiment on a fixed quorum `quorum` and message `m`. -/
noncomputable def honestExperiment [Fintype Party]
    (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (quorum : Finset Party) (m : M) : Experiment := do
  let keys ← TS.keyGen
  let nonces ← samplePartyMap (Party := Party) TS.commitGen
  let commits : Party → Commit := fun i => (nonces i).pub
  let shares : Party → Share := fun i =>
    TS.partialSign keys.groupPk quorum commits m i (nonces i).sec (keys.secShares i)
  return match TS.aggregate keys.groupPk quorum commits keys.verShares m shares with
    | .signature sig => TS.verify keys.groupPk m sig
    | .blame _ => false

/-- A correct threshold signature scheme passes `honestExperiment quorum m` with probability `1`
for every authorized quorum `quorum`. -/
theorem prob_honestExperiment_of_correct [Fintype Party]
    {TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig}
    (hTS : TS.Correct) {quorum : Finset Party} (hq : TS.threshold ≤ quorum.card) (m : M) :
    Pr[TS.honestExperiment quorum m] = 1 := by
  refine prob_eq_one_of_eval_pure_true ?_
  refine eval_bind_eq_pure_of_support TS.keyGen _ true fun keys hkeys => ?_
  refine eval_bind_eq_pure_of_support (samplePartyMap TS.commitGen) _ true fun nonces hnonces => ?_
  obtain ⟨_, sig, hagg, hver⟩ := hTS keys hkeys quorum hq m nonces
    (fun i _ => mem_support_samplePartyMap hnonces i)
  simp only [hagg, hver, ProbComp.eval_pure]

/-- **Identifiable abort and robust aggregation**: `.blame culprits` identifies only misbehaving
signers in `quorum` failing `verifyShare`, every invalid share is blamed, and every `.signature`
passes `TS.verify`. -/
def IdentifiableAbort (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig) : Prop :=
  ∀ keys ∈ (ProbComp.eval TS.keyGen).support,
    ∀ (quorum : Finset Party), TS.threshold ≤ quorum.card →
    ∀ (commits : Party → Commit) (m : M) (shares : Party → Share),
      (∀ culprits,
        TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .blame culprits →
          culprits.Nonempty ∧ culprits ⊆ quorum ∧
            ∀ j ∈ culprits,
              TS.verifyShare keys.groupPk quorum commits m j (keys.verShares j) (shares j) =
                false) ∧
      (∀ j ∈ quorum,
        TS.verifyShare keys.groupPk quorum commits m j (keys.verShares j) (shares j) = false →
          ∃ culprits,
            TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .blame culprits ∧
              j ∈ culprits) ∧
      (∀ sig,
        TS.aggregate keys.groupPk quorum commits keys.verShares m shares = .signature sig →
          TS.verify keys.groupPk m sig = true)

/-! #### `t`-of-`n` Static-Corruption Unforgeability (`TS-UF-CMA`) -/

/-- Stage-1 static corruption choice paired with adversary state. -/
structure CorruptChoice (Party τ : Type) where
  /-- Statically corrupted party subset. -/ corrupt : Finset Party
  /-- Adversary state passed to stage 2. -/ state : τ

/-- Query to the two-phase rushing honest-signer oracle in `TS-UF-CMA`. -/
inductive TSOracleReq (Party M Commit : Type) : Type where
  /-- Round 1: open a fresh threshold signing session and receive honest round-1 commitments. -/
  | openSession
  /-- Round 2: complete open session `sid` with adaptively chosen `quorum`, `msg`, and rushing
  corrupted-party commitments `corruptCommits`. -/
  | completeSession (sid : ℕ) (quorum : Finset Party) (msg : M) (corruptCommits : Party → Commit)

/-- Response from the two-phase rushing honest-signer oracle in `TS-UF-CMA`. -/
inductive TSOracleResp (Party Commit Share : Type) : Type where
  /-- Session `sid` opened with honest round-1 commitments (`some c_i` for `i ∉ corrupt`). -/
  | opened (sid : ℕ) (honestCommits : Party → Option Commit)
  /-- Open session completed with honest partial signatures (`some z_i` for
  `i ∈ quorum \ corrupt`). -/
  | responded (honestShares : Party → Option Share)
  /-- Rejected round-2 request (unknown/consumed `sid` or unauthorized `quorum`). -/
  | rejected

/-- Mutable state of the two-phase rushing `TS-UF-CMA` signing oracle. -/
structure TSOracleState (Party M NonceSec Commit : Type) where
  /-- Next fresh session identifier. -/ nextSid : ℕ
  /-- Currently open (uncompleted) sessions holding honest round-1 commitment maps. -/
  openSessions : List (OpenSession (Party → NoncePairOut NonceSec Commit))
  /-- Messages for which a round-2 threshold signing session completed. -/ queriedMsgs : List M

/-- Initial empty `TS-UF-CMA` oracle state. -/
def TSOracleState.empty (Party M NonceSec Commit : Type) :
    TSOracleState Party M NonceSec Commit := ⟨0, [], []⟩

/-- Two-stage static-corruption rushing `TS-UF-CMA` adversary. -/
structure StaticForger (Party PK SK M Commit Share Sig τ : Type) where
  /-- Stage 1: statically choose the corrupted subset and internal state. -/
  corruptChoose : ProbComp (CorruptChoice Party τ)
  /-- Stage 2: adaptively interact with concurrent two-phase signing sessions and output a
  candidate forgery `(msg, sig)`. -/
  forge : τ → PK → (Party → PK) → (Party → Option SK) →
    ProbOracleComp
      (fun _ : TSOracleReq Party M Commit => TSOracleResp Party Commit Share)
      (MsgSigPair M Sig)

/-- Secret-share view exposed to a static adversary corrupting `corrupt`. -/
def corruptSecShares [DecidableEq Party] (corrupt : Finset Party) (secShares : Party → SK) :
    Party → Option SK :=
  fun i => if i ∈ corrupt then some (secShares i) else none

/-- For a corrupted party `i ∈ corrupt`, `corruptSecShares` exposes `some (secShares i)`. -/
@[simp, scoped grind =]
theorem corruptSecShares_mem [DecidableEq Party] {corrupt : Finset Party}
    {secShares : Party → SK} {i : Party} (hi : i ∈ corrupt) :
    corruptSecShares corrupt secShares i = some (secShares i) := by
  simp only [corruptSecShares, hi, ↓reduceIte]

/-- For an honest party `i ∉ corrupt`, `corruptSecShares` hides its secret share as `none`. -/
@[simp, scoped grind =]
theorem corruptSecShares_not_mem [DecidableEq Party] {corrupt : Finset Party}
    {secShares : Party → SK} {i : Party} (hi : i ∉ corrupt) :
    corruptSecShares corrupt secShares i = none := by
  simp only [corruptSecShares, hi, ↓reduceIte]

/-- Stateful two-phase rushing honest-signer oracle for `TS-UF-CMA`. -/
noncomputable def tsSignOracle [Fintype Party] [DecidableEq Party]
    (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (corrupt : Finset Party) (keys : ThresholdKeys Party PK SK)
    (req : TSOracleReq Party M Commit) :
    StateT (TSOracleState Party M NonceSec Commit) ProbComp (TSOracleResp Party Commit Share) :=
  fun st =>
    match req with
    | .openSession => do
        let nonces ← samplePartyMap (Party := Party) TS.commitGen
        let honestCommits : Party → Option Commit := fun i =>
          if i ∈ corrupt then none else some (nonces i).pub
        let nextSt : TSOracleState Party M NonceSec Commit :=
          ⟨st.nextSid + 1, ⟨st.nextSid, nonces⟩ :: st.openSessions, st.queriedMsgs⟩
        return (.opened st.nextSid honestCommits, nextSt)
    | .completeSession sid quorum msg corruptCommits =>
        if TS.threshold ≤ quorum.card then
          match takeOpenSession sid st.openSessions with
          | none => pure (.rejected, st)
          | some (nonces, remaining) =>
              let commits : Party → Commit := fun i =>
                if i ∈ corrupt then corruptCommits i else (nonces i).pub
              let shares : Party → Option Share := fun i =>
                if i ∈ quorum ∧ i ∉ corrupt then
                  some (TS.partialSign keys.groupPk quorum commits msg i
                    (nonces i).sec (keys.secShares i))
                else
                  none
              let nextSt : TSOracleState Party M NonceSec Commit :=
                ⟨st.nextSid, remaining, msg :: st.queriedMsgs⟩
              pure (.responded shares, nextSt)
        else
          pure (.rejected, st)

/-- Parameterized static-corruption threshold forgery experiment accepting strict corruption cap
`corruptCap` (`corrupt.card < corruptCap`) with concurrent two-phase rushing signing sessions. -/
noncomputable def tsUfCmaExperimentWithCap [Fintype Party] [DecidableEq Party] [DecidableEq M]
    {τ : Type} (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (corruptCap : ℕ) (A : StaticForger Party PK SK M Commit Share Sig τ) : Experiment := do
  let choice ← A.corruptChoose
  let keys ← TS.keyGen
  let (forgery, finalSt) ←
    ((A.forge choice.state keys.groupPk keys.verShares
        (corruptSecShares choice.corrupt keys.secShares)).runState
      (TS.tsSignOracle choice.corrupt keys)).run (TSOracleState.empty Party M NonceSec Commit)
  return decide (choice.corrupt.card < corruptCap) &&
    decide (forgery.msg ∉ finalSt.queriedMsgs) &&
    TS.verify keys.groupPk forgery.msg forgery.sig

/-- Standard `t`-of-`n` threshold unforgeability (`TS-UF-CMA`) experiment (`< t` corruptions). -/
noncomputable abbrev tsUfCmaExperiment [Fintype Party] [DecidableEq Party] [DecidableEq M]
    {τ : Type} (TS : ThresholdSignature Party PK SK M NonceSec Commit Share Sig)
    (A : StaticForger Party PK SK M Commit Share Sig τ) : Experiment :=
  TS.tsUfCmaExperimentWithCap TS.threshold A

/-- Asymptotic `t`-of-`n` threshold unforgeability (`TS-UF-CMA`) against `Admissible`. -/
def TSUFCMA
    {Party PK SK M NonceSec Commit Share Sig : ℕ → Type}
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)] [∀ κ, DecidableEq (M κ)]
    (TS : (κ : ℕ) → ThresholdSignature (Party κ) (PK κ) (SK κ) (M κ)
      (NonceSec κ) (Commit κ) (Share κ) (Sig κ))
    (Admissible : ∀ {τ : ℕ → Type},
      ((κ : ℕ) →
        StaticForger (Party κ) (PK κ) (SK κ) (M κ) (Commit κ) (Share κ) (Sig κ) (τ κ)) →
      Prop) : Prop :=
  ∀ {τ : ℕ → Type},
    Game.Indistinguishable
      (fun (A : (κ : ℕ) →
          StaticForger (Party κ) (PK κ) (SK κ) (M κ) (Commit κ) (Share κ) (Sig κ) (τ κ))
        κ => ProbComp.eval ((TS κ).tsUfCmaExperiment (A κ)))
      (fun _ _ => PMF.pure false)
      Admissible

end ThresholdSignature

end Cslib.Crypto.Protocols.Signatures
