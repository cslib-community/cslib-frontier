/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.FieldTheory.Finite.Basic

/-!
# Blind Schnorr signatures

This module formalizes the algebraic core and unconditional (information-theoretic) two-message
blindness of Blind Schnorr signatures (Okamoto, CRYPTO 1992; Pointcheval and Stern, EUROCRYPT 1996
/ J. Cryptology 2000) over an additive `ZMod q`-module `G` with generator `g : G` and explicit
challenge function `H : G → M → ZMod q`.

## Protocol overview

To obtain a blind signature on a message `m : M` under public key `pk : G` (honestly `pk = x • g`
using the same additive convention `s • g = R + c • pk` as
`Cslib.Crypto.Protocols.SigmaProtocol.SchnorrIdentification`):

1. The signer emits a nonce commitment `R : G` (honestly `R = k • g`).
2. The user draws `bf = ⟨α, β⟩ : BlindFactor q` uniformly at random, forms the blinded nonce
   `R' = R + α • g + β • pk` (`blindNonce`), and sends the blinded challenge
   `c' = H R' m + β` (`blindChallenge`).
3. The signer responds with `s' : ZMod q` (honestly `s' = k + c' * x`, `honestResp`).
4. The user checks `s' • g = R + c' • pk` (`verifyBlind`) and outputs `⟨R', s' + α⟩`
   (`unblindSig`), verified by `sig.s • g = sig.R + H sig.R m • pk` (`verify`).

## Scope

* Citations to Okamoto (CRYPTO 1992) and Pointcheval–Stern (EUROCRYPT 1996 / J. Cryptology 2000)
  are given in plain prose without proceedings page or theorem locators.
* Algebraic correctness (`verifyBlind_honest`, `verify_unblind_iff`, `verify_honest`) and the
  unique blinding-factor linking characterization (`blind_eq_iff_eq_linkFactor`,
  `existsUnique_blindFactor_of_verify`) hold for every `q : ℕ` and every `ZMod q`-module `G`,
  without primality, finiteness, or `g ≠ 0`.
* Single-session uniformity (`map_blindMap_uniform`, `map_blindChallenge_uniform`,
  `map_blindNonce_uniform`) and full stateful two-message blindness (`blindnessView_eq`,
  `blindnessAdvantage_eq_zero`) require `[Fact q.Prime]`, `[Fintype G]`, `g ≠ 0`, and
  `Fintype.card G = q` so that `a ↦ a • g` is a bijection `ZMod q ≃ G`. They hold unconditionally
  for every `H : G → M → ZMod q`, every `pk : G` (including adversarially chosen or zero keys),
  every message pair `m₀, m₁ : M`, every unbounded stateful possibly-cheating/aborting signer
  `BlindSigner St₁ St₂ G q`, and every distinguisher `BlindnessView St₂ G q → PMF Bool`.
* The blindness game models a **parallel** two-message session: `signer.commit` outputs initial
  commitments `(R₀, R₁)` together with state `st₁`, then `signer.respond` receives both blinded
  challenges `(c'₀, c'₁)` and outputs `(st₂, s'₀, s'₁)`; the user verifies both `verifyBlind`
  equations and releases both unblinded signatures ordered as `(sig₀, sig₁)` for `(m₀, m₁)` or
  `none` if either check fails. Adaptively interleaved scheduling where `R₁` depends on `c'₀`,
  computational one-more unforgeability (OMUF), ROS / parallel-session forgery attacks,
  random-oracle extraction, and PPT word-level encodings are outside the scope of this module.

## Main definitions

* `Cslib.Crypto.Protocols.BlindSchnorr.BlindFactor`: blinding scalars `(alpha, beta) : ZMod q`.
* `Cslib.Crypto.Protocols.BlindSchnorr.Sig`: Schnorr signature `(R, s)`.
* `Cslib.Crypto.Protocols.BlindSchnorr.blindNonce`,
  `Cslib.Crypto.Protocols.BlindSchnorr.blindChallenge`,
  `Cslib.Crypto.Protocols.BlindSchnorr.unblindResp`,
  `Cslib.Crypto.Protocols.BlindSchnorr.unblindSig`,
  `Cslib.Crypto.Protocols.BlindSchnorr.honestResp`: blinding, unblinding, and honest signing.
* `Cslib.Crypto.Protocols.BlindSchnorr.verify`,
  `Cslib.Crypto.Protocols.BlindSchnorr.verifyBlind`: final signature and blinded-transcript
  verification predicates (with decidable instances).
* `Cslib.Crypto.Protocols.BlindSchnorr.linkFactor`: explicit blinding factor linking any valid
  signer transcript `(R, c', s')` to any valid signature `sig` on `m`.
* `Cslib.Crypto.Protocols.BlindSchnorr.BlindOutput`,
  `Cslib.Crypto.Protocols.BlindSchnorr.blindMap`: joint `(R', c')` output of blinding.
* `Cslib.Crypto.Protocols.BlindSchnorr.CommitPair`,
  `Cslib.Crypto.Protocols.BlindSchnorr.RespPair`,
  `Cslib.Crypto.Protocols.BlindSchnorr.SigPair`,
  `Cslib.Crypto.Protocols.BlindSchnorr.BlindSigner`,
  `Cslib.Crypto.Protocols.BlindSchnorr.BlindnessView`,
  `Cslib.Crypto.Protocols.BlindSchnorr.assembleOutput`,
  `Cslib.Crypto.Protocols.BlindSchnorr.blindnessView`,
  `Cslib.Crypto.Protocols.BlindSchnorr.blindnessGame`: stateful parallel two-message blindness
  experiment and adversary view.

## Main results

* `Cslib.Crypto.Protocols.BlindSchnorr.verifyBlind_honest`,
  `Cslib.Crypto.Protocols.BlindSchnorr.verify_unblind_iff`,
  `Cslib.Crypto.Protocols.BlindSchnorr.verify_honest`: honest completeness and exact equivalence
  between unblinded verification and blinded-transcript verification for arbitrary `(R, s')`.
* `Cslib.Crypto.Protocols.BlindSchnorr.blind_eq_iff_eq_linkFactor`,
  `Cslib.Crypto.Protocols.BlindSchnorr.existsUnique_blindFactor_of_verify`: every valid signer
  transcript and every valid signature on `m` are linked by a unique `BlindFactor q`.
* `Cslib.Crypto.Protocols.BlindSchnorr.map_blindMap_uniform`,
  `Cslib.Crypto.Protocols.BlindSchnorr.map_blindChallenge_uniform`,
  `Cslib.Crypto.Protocols.BlindSchnorr.map_blindNonce_uniform`: exact joint and marginal
  uniformity of `(R', c')`, `c'`, and `R'` under uniform blinding factors.
* `Cslib.Crypto.Protocols.BlindSchnorr.blindnessView_eq`,
  `Cslib.Crypto.Protocols.BlindSchnorr.blindnessAdvantage_eq_zero`: exact `PMF` identity between
  the `b = false` and `b = true` signer views and zero distinguishing advantage against any
  unbounded stateful signer and distinguisher.
-/

public section

namespace Cslib.Crypto.Protocols.BlindSchnorr

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Core data structures and operations -/

/-- Blinding scalars `(alpha, beta)` in `ZMod q` used during a Blind Schnorr session. -/
@[ext] structure BlindFactor (q : ℕ) where
  /-- Additive blinding scalar applied to the nonce (`alpha • g`) and response (`s' + alpha`). -/
  alpha : ZMod q
  /-- Additive blinding scalar applied to the public key (`beta • pk`) and challenge
  (`c + beta`). -/
  beta : ZMod q

/-- Handwritten `DecidableEq` on `BlindFactor` so client `decide` proofs unfold without relying on
opaque derived instances across `module` boundaries. -/
instance instDecidableEqBlindFactor {q : ℕ} : DecidableEq (BlindFactor q)
  | ⟨a₁, b₁⟩, ⟨a₂, b₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        isTrue (by rw [ha, hb])
      else
        isFalse (fun h => hb (congrArg BlindFactor.beta h))
    else
      isFalse (fun h => ha (congrArg BlindFactor.alpha h))

/-- Explicit equivalence between `BlindFactor q` and `ZMod q × ZMod q`. -/
@[expose] def blindFactorEquiv (q : ℕ) : BlindFactor q ≃ ZMod q × ZMod q where
  toFun bf := (bf.alpha, bf.beta)
  invFun
    | (a, b) => ⟨a, b⟩
  left_inv
    | ⟨_, _⟩ => rfl
  right_inv
    | (_, _) => rfl

instance instFintypeBlindFactor {q : ℕ} [NeZero q] : Fintype (BlindFactor q) :=
  Fintype.ofEquiv (ZMod q × ZMod q) (blindFactorEquiv q).symm

instance instNonemptyBlindFactor {q : ℕ} : Nonempty (BlindFactor q) :=
  ⟨⟨0, 0⟩⟩

/-- A Schnorr signature `(R, s)` over group `G` and scalar ring `ZMod q`. -/
@[ext] structure Sig (G : Type*) (q : ℕ) where
  /-- Signature nonce commitment `R`. -/
  R : G
  /-- Signature scalar response `s`. -/
  s : ZMod q

/-- Handwritten `DecidableEq` on `Sig` so client `decide` proofs unfold across `module`
boundaries. -/
instance instDecidableEqSig {G : Type*} {q : ℕ} [DecidableEq G] :
    DecidableEq (Sig G q)
  | ⟨r₁, s₁⟩, ⟨r₂, s₂⟩ =>
    if hr : r₁ = r₂ then
      if hs : s₁ = s₂ then
        isTrue (by rw [hr, hs])
      else
        isFalse (fun h => hs (congrArg Sig.s h))
    else
      isFalse (fun h => hr (congrArg Sig.R h))

/-- Joint output `(R', c')` of applying a blinding factor: the final signature nonce `R'` and the
blinded challenge `c'` sent to the signer. -/
@[ext] structure BlindOutput (G : Type*) (q : ℕ) where
  /-- Blinded (final) signature nonce `R'`. -/
  R' : G
  /-- Blinded challenge `c'` sent to the signer. -/
  c' : ZMod q

/-- Explicit equivalence between `BlindOutput G q` and `G × ZMod q`. -/
@[expose] def blindOutputEquiv (G : Type*) (q : ℕ) : BlindOutput G q ≃ G × ZMod q where
  toFun o := (o.R', o.c')
  invFun
    | (r, c) => ⟨r, c⟩
  left_inv
    | ⟨_, _⟩ => rfl
  right_inv
    | (_, _) => rfl

instance instFintypeBlindOutput {G : Type*} {q : ℕ} [Fintype G] [NeZero q] :
    Fintype (BlindOutput G q) :=
  Fintype.ofEquiv (G × ZMod q) (blindOutputEquiv G q).symm

instance instNonemptyBlindOutput {G : Type*} {q : ℕ} [AddCommGroup G] :
    Nonempty (BlindOutput G q) :=
  ⟨⟨0, 0⟩⟩

section Algebraic

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Blinded signature nonce `R + bf.alpha • g + bf.beta • pk`. -/
@[expose] def blindNonce (g pk R : G) (bf : BlindFactor q) : G :=
  R + bf.alpha • g + bf.beta • pk

/-- Blinded challenge `H (blindNonce g pk R bf) m + bf.beta` sent to the signer. -/
@[expose] def blindChallenge (H : G → M → ZMod q) (g pk R : G) (m : M)
    (bf : BlindFactor q) : ZMod q :=
  H (blindNonce g pk R bf) m + bf.beta

/-- Unblinded scalar response `s' + bf.alpha`. -/
@[expose] def unblindResp (s' : ZMod q) (bf : BlindFactor q) : ZMod q :=
  s' + bf.alpha

/-- Unblinded Schnorr signature `⟨blindNonce g pk R bf, unblindResp s' bf⟩`. -/
@[expose] def unblindSig (g pk R : G) (s' : ZMod q) (bf : BlindFactor q) : Sig G q :=
  ⟨blindNonce g pk R bf, unblindResp s' bf⟩

/-- Joint blinding map sending `bf` to `⟨blindNonce g pk R bf, blindChallenge H g pk R m bf⟩`. -/
@[expose] def blindMap (H : G → M → ZMod q) (g pk R : G) (m : M)
    (bf : BlindFactor q) : BlindOutput G q :=
  ⟨blindNonce g pk R bf, blindChallenge H g pk R m bf⟩

/-- Honest signer response `k + c' * x` to blinded challenge `c'` using nonce `k` and secret key
`x`. -/
@[expose] def honestResp (k x c' : ZMod q) : ZMod q :=
  k + c' * x

/-- Schnorr signature verification: `sig.s • g = sig.R + H sig.R m • pk`. -/
@[expose] def verify (g : G) (H : G → M → ZMod q) (pk : G) (m : M) (sig : Sig G q) : Prop :=
  sig.s • g = sig.R + H sig.R m • pk

instance instDecidableVerify [DecidableEq G] (g : G) (H : G → M → ZMod q)
    (pk : G) (m : M) (sig : Sig G q) : Decidable (verify g H pk m sig) :=
  inferInstanceAs (Decidable (sig.s • g = sig.R + H sig.R m • pk))

/-- User-side verification of the signer's blinded transcript: `s' • g = R + c' • pk`. -/
@[expose] def verifyBlind (g pk R : G) (c' s' : ZMod q) : Prop :=
  s' • g = R + c' • pk

instance instDecidableVerifyBlind [DecidableEq G] (g pk R : G)
    (c' s' : ZMod q) : Decidable (verifyBlind g pk R c' s') :=
  inferInstanceAs (Decidable (s' • g = R + c' • pk))

/-- Explicit blinding factor `⟨sig.s - s', c' - H sig.R m⟩` linking a signer transcript
`(R, c', s')` to a signature `sig` on message `m`. -/
@[expose] def linkFactor (H : G → M → ZMod q) (m : M) (c' s' : ZMod q)
    (sig : Sig G q) : BlindFactor q :=
  ⟨sig.s - s', c' - H sig.R m⟩

/-! ### 2. Correctness and unique blinding-factor linking -/

/-- An honest signer response `k + c' * x` to `R = k • g` and `pk = x • g` passes
`verifyBlind`. -/
theorem verifyBlind_honest (g : G) (x k c' : ZMod q) :
    verifyBlind g (x • g) (k • g) c' (honestResp k x c') := by
  rw [verifyBlind, honestResp, add_smul, mul_smul]

/-- For arbitrary `(R, s')` (including outputs of a malicious signer), the unblinded signature
passes `verify` if and only if the signer's transcript passes `verifyBlind`. -/
theorem verify_unblind_iff (g : G) (H : G → M → ZMod q) (pk R : G) (m : M)
    (s' : ZMod q) (bf : BlindFactor q) :
    verify g H pk m (unblindSig g pk R s' bf) ↔
      verifyBlind g pk R (blindChallenge H g pk R m bf) s' := by
  simp only [verify, verifyBlind, unblindSig, unblindResp, blindChallenge, add_smul]
  have hrearr :
      blindNonce g pk R bf + H (blindNonce g pk R bf) m • pk =
        (R + (H (blindNonce g pk R bf) m • pk + bf.beta • pk)) + bf.alpha • g := by
    rw [blindNonce]
    abel
  rw [hrearr]
  exact add_right_cancel_iff

/-- Completeness of Blind Schnorr signing: unblinding an honest signer interaction yields a valid
Schnorr signature. -/
theorem verify_honest (g : G) (H : G → M → ZMod q) (x k : ZMod q) (m : M)
    (bf : BlindFactor q) :
    verify g H (x • g) m
      (unblindSig g (x • g) (k • g)
        (honestResp k x (blindChallenge H g (x • g) (k • g) m bf)) bf) :=
  (verify_unblind_iff g H (x • g) (k • g) m _ bf).mpr (verifyBlind_honest g x k _)

/-- **Blinding-factor linking characterization**: given any valid signer transcript `(R, c', s')`
and any valid signature `sig` on `m`, a blinding factor `bf` transforms `(R, c', s')` into `sig`
if and only if `bf = linkFactor H m c' s' sig`. -/
theorem blind_eq_iff_eq_linkFactor (g : G) (H : G → M → ZMod q) (pk R : G) (m : M)
    (c' s' : ZMod q) (sig : Sig G q) (bf : BlindFactor q)
    (htr : verifyBlind g pk R c' s') (hsig : verify g H pk m sig) :
    (blindNonce g pk R bf = sig.R ∧
        blindChallenge H g pk R m bf = c' ∧
        unblindResp s' bf = sig.s) ↔
      bf = linkFactor H m c' s' sig := by
  constructor
  · rintro ⟨hR, hc, hs⟩
    rw [blindChallenge, hR] at hc
    rw [unblindResp] at hs
    ext
    · change bf.alpha = sig.s - s'
      rw [← hs, add_sub_cancel_left]
    · change bf.beta = c' - H sig.R m
      rw [← hc, add_sub_cancel_left]
  · rintro rfl
    have hR : blindNonce g pk R (linkFactor H m c' s' sig) = sig.R := by
      rw [blindNonce, linkFactor, sub_smul, sub_smul, htr, hsig]
      abel
    refine ⟨hR, ?_, ?_⟩
    · rw [blindChallenge, hR, linkFactor, add_sub_cancel]
    · rw [unblindResp, linkFactor, add_sub_cancel]

/-- **Unique linking witness**: for every valid signer transcript `(R, c', s')` and every valid
signature `sig` on `m`, there exists a unique `bf : BlindFactor q` linking them. -/
theorem existsUnique_blindFactor_of_verify (g : G) (H : G → M → ZMod q) (pk R : G) (m : M)
    (c' s' : ZMod q) (sig : Sig G q)
    (htr : verifyBlind g pk R c' s') (hsig : verify g H pk m sig) :
    ∃! bf : BlindFactor q,
      blindNonce g pk R bf = sig.R ∧
        blindChallenge H g pk R m bf = c' ∧
        unblindResp s' bf = sig.s :=
  ⟨linkFactor H m c' s' sig,
    (blind_eq_iff_eq_linkFactor g H pk R m c' s' sig _ htr hsig).mpr rfl,
    fun bf hbf => (blind_eq_iff_eq_linkFactor g H pk R m c' s' sig bf htr hsig).mp hbf⟩

end Algebraic

/-! ### 3. Stateful parallel two-message blindness experiment -/

/-- Round-1 output of a stateful malicious signer: internal state `st` and two nonce commitments
`R₀`, `R₁`. -/
structure CommitPair (St₁ G : Type*) where
  /-- Signer internal state passed to round 2. -/
  st : St₁
  /-- Commitment for the first parallel signing session. -/
  R₀ : G
  /-- Commitment for the second parallel signing session. -/
  R₁ : G

/-- Round-2 output of a stateful malicious signer: final internal state `st` and two blinded
responses `s'₀`, `s'₁`. -/
structure RespPair (St₂ : Type*) (q : ℕ) where
  /-- Signer final internal state handed to the distinguisher. -/
  st : St₂
  /-- Blinded response for the first parallel signing session. -/
  s'₀ : ZMod q
  /-- Blinded response for the second parallel signing session. -/
  s'₁ : ZMod q

/-- Ordered pair of unblinded signatures `(sig₀, sig₁)` for `(m₀, m₁)`. -/
@[ext] structure SigPair (G : Type*) (q : ℕ) where
  /-- Signature on message `m₀`. -/
  sig₀ : Sig G q
  /-- Signature on message `m₁`. -/
  sig₁ : Sig G q

/-- An unbounded stateful two-message signer running two parallel Blind Schnorr sessions. -/
structure BlindSigner (St₁ St₂ G : Type) (q : ℕ) where
  /-- Round 1: emit initial commitments `(R₀, R₁)` and internal state `st`. -/
  commit : PMF (CommitPair St₁ G)
  /-- Round 2: given `st` and blinded challenges `(c'₀, c'₁)`, emit final state and responses. -/
  respond : St₁ → ZMod q → ZMod q → PMF (RespPair St₂ q)

/-- Complete view exposed to the distinguisher at the end of the two-message blindness game. -/
structure BlindnessView (St₂ G : Type*) (q : ℕ) where
  /-- Commitment emitted in session 0. -/
  R₀ : G
  /-- Commitment emitted in session 1. -/
  R₁ : G
  /-- Blinded challenge sent to session 0. -/
  c'₀ : ZMod q
  /-- Blinded challenge sent to session 1. -/
  c'₁ : ZMod q
  /-- Final internal state output by the signer. -/
  st : St₂
  /-- Blinded response returned in session 0. -/
  s'₀ : ZMod q
  /-- Blinded response returned in session 1. -/
  s'₁ : ZMod q
  /-- Released signatures ordered as `(sig₀, sig₁)` for `(m₀, m₁)`, or `none` if either session
  failed `verifyBlind`. -/
  out : Option (SigPair G q)

/-- Assemble the user's final output in the parallel blindness game: verify both signer transcripts
and order the two unblinded signatures as `(sig₀, sig₁)` for `(m₀, m₁)`, returning `none` if either
check fails. -/
@[expose] def assembleOutput {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g pk R₀ R₁ : G) (c'₀ c'₁ s'₀ s'₁ : ZMod q)
    (bf₀ bf₁ : BlindFactor q) (b : Bool) : Option (SigPair G q) :=
  if verifyBlind g pk R₀ c'₀ s'₀ ∧ verifyBlind g pk R₁ c'₁ s'₁ then
    if b then
      some ⟨unblindSig g pk R₁ s'₁ bf₁, unblindSig g pk R₀ s'₀ bf₀⟩
    else
      some ⟨unblindSig g pk R₀ s'₀ bf₀, unblindSig g pk R₁ s'₁ bf₁⟩
  else
    none

/-- Full `PMF` of the distinguisher's view in the parallel two-message Blind Schnorr blindness
experiment with challenge bit `b`: session 0 signs `m₀` (if `b = false`) or `m₁` (if `b = true`),
session 1 signs the other message, and both signatures are released in `(m₀, m₁)` order only when
both transcripts satisfy `verifyBlind`. -/
noncomputable def blindnessView {q : ℕ} [NeZero q] {G St₁ St₂ : Type} {M : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (H : G → M → ZMod q) (pk : G) (m₀ m₁ : M)
    (signer : BlindSigner St₁ St₂ G q) (b : Bool) : PMF (BlindnessView St₂ G q) :=
  signer.commit.bind fun cp =>
    (PMF.uniformOfFintype (BlindFactor q)).bind fun bf₀ =>
      (PMF.uniformOfFintype (BlindFactor q)).bind fun bf₁ =>
        (signer.respond cp.st
            (blindChallenge H g pk cp.R₀ (if b then m₁ else m₀) bf₀)
            (blindChallenge H g pk cp.R₁ (if b then m₀ else m₁) bf₁)).map fun rp =>
          ⟨cp.R₀, cp.R₁,
            blindChallenge H g pk cp.R₀ (if b then m₁ else m₀) bf₀,
            blindChallenge H g pk cp.R₁ (if b then m₀ else m₁) bf₁,
            rp.st, rp.s'₀, rp.s'₁,
            assembleOutput g pk cp.R₀ cp.R₁
              (blindChallenge H g pk cp.R₀ (if b then m₁ else m₀) bf₀)
              (blindChallenge H g pk cp.R₁ (if b then m₀ else m₁) bf₁)
              rp.s'₀ rp.s'₁ bf₀ bf₁ b⟩

/-- Boolean blindness experiment obtained by feeding `blindnessView` to a distinguisher `D`. -/
noncomputable def blindnessGame {q : ℕ} [NeZero q] {G St₁ St₂ : Type} {M : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (H : G → M → ZMod q) (pk : G) (m₀ m₁ : M)
    (signer : BlindSigner St₁ St₂ G q)
    (D : BlindnessView St₂ G q → PMF Bool) (b : Bool) : Game :=
  (blindnessView g H pk m₀ m₁ signer b).bind D

/-! ### 4. Prime-order bijection, uniformity, and unconditional blindness -/

section Prime

variable {q : ℕ} [Fact q.Prime] {G : Type} {M : Type*}
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G]

omit [Fintype G] in
private theorem smul_injective_of_ne_zero {g : G} (hg : g ≠ 0) :
    Function.Injective (fun a : ZMod q => a • g) := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) • g = 0 := by
    rw [sub_smul, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)

private noncomputable def smulGenEquiv {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q) :
    ZMod q ≃ G :=
  Equiv.ofBijective (fun a : ZMod q => a • g) <| by
    rw [Fintype.bijective_iff_injective_and_card, ZMod.card, hcard]
    exact ⟨smul_injective_of_ne_zero hg, rfl⟩

private noncomputable def blindEquiv {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk R : G) (m : M) :
    BlindFactor q ≃ BlindOutput G q where
  toFun := blindMap H g pk R m
  invFun o :=
    ⟨(smulGenEquiv hg hcard).symm (o.R' - R - (o.c' - H o.R' m) • pk), o.c' - H o.R' m⟩
  left_inv bf := by
    have hbeta : blindChallenge H g pk R m bf - H (blindNonce g pk R bf) m = bf.beta := by
      rw [blindChallenge, add_sub_cancel_left]
    have hnonce : blindNonce g pk R bf - R - bf.beta • pk = bf.alpha • g := by
      rw [blindNonce]
      abel
    ext
    · change (smulGenEquiv hg hcard).symm
          (blindNonce g pk R bf - R -
            (blindChallenge H g pk R m bf - H (blindNonce g pk R bf) m) • pk) = bf.alpha
      rw [hbeta, hnonce]
      exact (smulGenEquiv hg hcard).symm_apply_apply bf.alpha
    · exact hbeta
  right_inv o := by
    have hsmul :
        (smulGenEquiv hg hcard).symm (o.R' - R - (o.c' - H o.R' m) • pk) • g =
          o.R' - R - (o.c' - H o.R' m) • pk :=
      (smulGenEquiv hg hcard).apply_symm_apply _
    have hR' :
        R + (smulGenEquiv hg hcard).symm (o.R' - R - (o.c' - H o.R' m) • pk) • g +
            (o.c' - H o.R' m) • pk = o.R' := by
      rw [hsmul]
      abel
    ext
    · exact hR'
    · change H (R + (smulGenEquiv hg hcard).symm (o.R' - R - (o.c' - H o.R' m) • pk) • g +
          (o.c' - H o.R' m) • pk) m + (o.c' - H o.R' m) = o.c'
      rw [hR', add_sub_cancel]

private noncomputable def validSig {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk : G) (m : M) (R' : G) : Sig G q :=
  ⟨R', (smulGenEquiv hg hcard).symm (R' + H R' m • pk)⟩

private theorem eq_validSig_of_verify {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk : G) (m : M) {sig : Sig G q}
    (hsig : verify g H pk m sig) :
    sig = validSig hg hcard H pk m sig.R := by
  ext
  · rfl
  · apply smul_injective_of_ne_zero hg
    change sig.s • g = smulGenEquiv hg hcard ((smulGenEquiv hg hcard).symm (sig.R + H sig.R m • pk))
    rw [(smulGenEquiv hg hcard).apply_symm_apply]
    exact hsig

omit [Module (ZMod q) G] in
private theorem uniformOfFintype_blindOutput_bind {α : Type}
    (f : BlindOutput G q → PMF α) :
    (PMF.uniformOfFintype (BlindOutput G q)).bind f =
      (PMF.uniformOfFintype G).bind fun R' =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c' => f ⟨R', c'⟩ := by
  have hpair : (PMF.uniformOfFintype (BlindOutput G q)).bind f =
      (PMF.uniformOfFintype (G × ZMod q)).bind
        (fun p => match p with | (R', c') => f ⟨R', c'⟩) := by
    symm
    exact Probability.PMF.uniformOfFintype_bind_bijective
      (blindOutputEquiv G q).symm.bijective fun p => by cases p; rfl
  rw [hpair]
  ext a
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- **Joint single-session uniformity**: when `g ≠ 0` generates a group `G` of prime order `q` and
`bf` is drawn uniformly from `BlindFactor q`, the pair `(blindNonce, blindChallenge)` is uniform
over `BlindOutput G q` (so the final nonce `R'` and blinded challenge `c'` are independent and
uniform). -/
theorem map_blindMap_uniform {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk R : G) (m : M) :
    (PMF.uniformOfFintype (BlindFactor q)).map (blindMap H g pk R m) =
      PMF.uniformOfFintype (BlindOutput G q) :=
  Probability.PMF.uniformOfFintype_map_equiv (blindEquiv hg hcard H pk R m)

/-- **Marginal challenge uniformity**: the blinded challenge sent to the signer is uniformly
distributed in `ZMod q`, independent of the message `m`, public key `pk`, and commitment `R`. -/
theorem map_blindChallenge_uniform {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk R : G) (m : M) :
    (PMF.uniformOfFintype (BlindFactor q)).map (blindChallenge H g pk R m) =
      PMF.uniformOfFintype (ZMod q) := by
  have hcomp : blindChallenge H g pk R m = BlindOutput.c' ∘ blindMap H g pk R m := rfl
  rw [hcomp, ← PMF.map_comp, map_blindMap_uniform hg hcard H pk R m]
  change (PMF.uniformOfFintype (BlindOutput G q)).bind (fun o => PMF.pure o.c') =
    PMF.uniformOfFintype (ZMod q)
  rw [uniformOfFintype_blindOutput_bind]
  calc
    (PMF.uniformOfFintype G).bind (fun _ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c' => PMF.pure c') =
      (PMF.uniformOfFintype G).bind (fun _ => PMF.uniformOfFintype (ZMod q)) := by
        congr 1 with _ : 1
        exact PMF.bind_pure _
    _ = PMF.uniformOfFintype (ZMod q) := PMF.bind_const _ _

/-- **Marginal nonce uniformity**: the resulting signature nonce `blindNonce g pk R bf` is
uniformly distributed in `G`. -/
theorem map_blindNonce_uniform {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (pk R : G) :
    (PMF.uniformOfFintype (BlindFactor q)).map (blindNonce g pk R) =
      PMF.uniformOfFintype G := by
  let H₀ : G → Unit → ZMod q := fun _ _ => 0
  have hcomp : blindNonce g pk R = BlindOutput.R' ∘ blindMap H₀ g pk R () := rfl
  rw [hcomp, ← PMF.map_comp, map_blindMap_uniform hg hcard H₀ pk R ()]
  change (PMF.uniformOfFintype (BlindOutput G q)).bind (fun o => PMF.pure o.R') =
    PMF.uniformOfFintype G
  rw [uniformOfFintype_blindOutput_bind]
  calc
    (PMF.uniformOfFintype G).bind (fun R' =>
        (PMF.uniformOfFintype (ZMod q)).bind fun _ => PMF.pure R') =
      (PMF.uniformOfFintype G).bind PMF.pure := by
        congr 1 with R' : 1
        exact PMF.bind_const _ _
    _ = PMF.uniformOfFintype G := PMF.bind_pure _

private noncomputable def idealBlindnessBody {St₂ : Type} [DecidableEq G]
    (g pk R₀ R₁ : G) (respond : ZMod q → ZMod q → PMF (RespPair St₂ q))
    (mkOut : G → G → SigPair G q) : PMF (BlindnessView St₂ G q) :=
  (PMF.uniformOfFintype G).bind fun R'₀ =>
    (PMF.uniformOfFintype G).bind fun R'₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun c'₀ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c'₁ =>
          (respond c'₀ c'₁).map fun rp =>
            BlindnessView.mk R₀ R₁ c'₀ c'₁ rp.st rp.s'₀ rp.s'₁
              (if verifyBlind g pk R₀ c'₀ rp.s'₀ ∧ verifyBlind g pk R₁ c'₁ rp.s'₁ then
                some (mkOut R'₀ R'₁)
              else
                none)

private theorem reparam_two_sessions {St₂ : Type} [DecidableEq G]
    {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk R₀ R₁ : G) (mA mB : M)
    (respond : ZMod q → ZMod q → PMF (RespPair St₂ q))
    (mkOut : G → G → SigPair G q) :
    ((PMF.uniformOfFintype (BlindFactor q)).bind fun bf₀ =>
      (PMF.uniformOfFintype (BlindFactor q)).bind fun bf₁ =>
        (respond (blindChallenge H g pk R₀ mA bf₀) (blindChallenge H g pk R₁ mB bf₁)).map fun rp =>
          BlindnessView.mk R₀ R₁
            (blindChallenge H g pk R₀ mA bf₀) (blindChallenge H g pk R₁ mB bf₁)
            rp.st rp.s'₀ rp.s'₁
            (if verifyBlind g pk R₀ (blindChallenge H g pk R₀ mA bf₀) rp.s'₀ ∧
                verifyBlind g pk R₁ (blindChallenge H g pk R₁ mB bf₁) rp.s'₁ then
              some (mkOut (blindNonce g pk R₀ bf₀) (blindNonce g pk R₁ bf₁))
            else
              none)) =
      idealBlindnessBody g pk R₀ R₁ respond mkOut := by
  refine Eq.trans
    (Probability.PMF.uniformOfFintype_bind_bijective
      (f := blindMap H g pk R₀ mA) (blindEquiv hg hcard H pk R₀ mA).bijective
      (k := fun o₀ =>
        (PMF.uniformOfFintype (BlindFactor q)).bind fun bf₁ =>
          (respond o₀.c' (blindChallenge H g pk R₁ mB bf₁)).map fun rp =>
            BlindnessView.mk R₀ R₁ o₀.c' (blindChallenge H g pk R₁ mB bf₁) rp.st rp.s'₀ rp.s'₁
              (if verifyBlind g pk R₀ o₀.c' rp.s'₀ ∧
                  verifyBlind g pk R₁ (blindChallenge H g pk R₁ mB bf₁) rp.s'₁ then
                some (mkOut o₀.R' (blindNonce g pk R₁ bf₁))
              else
                none))
      (fun _ => rfl)) ?_
  rw [uniformOfFintype_blindOutput_bind, idealBlindnessBody]
  congr 1 with R'₀ : 1
  have hinner : ∀ c'₀ : ZMod q,
      ((PMF.uniformOfFintype (BlindFactor q)).bind fun bf₁ =>
        (respond c'₀ (blindChallenge H g pk R₁ mB bf₁)).map fun rp =>
          BlindnessView.mk R₀ R₁ c'₀ (blindChallenge H g pk R₁ mB bf₁) rp.st rp.s'₀ rp.s'₁
            (if verifyBlind g pk R₀ c'₀ rp.s'₀ ∧
                verifyBlind g pk R₁ (blindChallenge H g pk R₁ mB bf₁) rp.s'₁ then
              some (mkOut R'₀ (blindNonce g pk R₁ bf₁))
            else
              none)) =
      (PMF.uniformOfFintype G).bind fun R'₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c'₁ =>
          (respond c'₀ c'₁).map fun rp =>
            BlindnessView.mk R₀ R₁ c'₀ c'₁ rp.st rp.s'₀ rp.s'₁
              (if verifyBlind g pk R₀ c'₀ rp.s'₀ ∧ verifyBlind g pk R₁ c'₁ rp.s'₁ then
                some (mkOut R'₀ R'₁)
              else
                none) := by
    intro c'₀
    refine Eq.trans
      (Probability.PMF.uniformOfFintype_bind_bijective
        (f := blindMap H g pk R₁ mB) (blindEquiv hg hcard H pk R₁ mB).bijective
        (k := fun o₁ =>
          (respond c'₀ o₁.c').map fun rp =>
            BlindnessView.mk R₀ R₁ c'₀ o₁.c' rp.st rp.s'₀ rp.s'₁
              (if verifyBlind g pk R₀ c'₀ rp.s'₀ ∧ verifyBlind g pk R₁ o₁.c' rp.s'₁ then
                some (mkOut R'₀ o₁.R')
              else
                none))
        (fun _ => rfl)) ?_
    exact uniformOfFintype_blindOutput_bind _
  simp_rw [hinner]
  exact PMF.bind_comm _ _ _

private theorem assembleOutput_eq_validSig [DecidableEq G]
    {g : G} (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk R₀ R₁ : G) (m₀ m₁ : M)
    (s'₀ s'₁ : ZMod q) (bf₀ bf₁ : BlindFactor q) (b : Bool) :
    assembleOutput g pk R₀ R₁
        (blindChallenge H g pk R₀ (if b then m₁ else m₀) bf₀)
        (blindChallenge H g pk R₁ (if b then m₀ else m₁) bf₁)
        s'₀ s'₁ bf₀ bf₁ b =
      if verifyBlind g pk R₀ (blindChallenge H g pk R₀ (if b then m₁ else m₀) bf₀) s'₀ ∧
          verifyBlind g pk R₁ (blindChallenge H g pk R₁ (if b then m₀ else m₁) bf₁) s'₁ then
        some (if b then
          ⟨validSig hg hcard H pk m₀ (blindNonce g pk R₁ bf₁),
            validSig hg hcard H pk m₁ (blindNonce g pk R₀ bf₀)⟩
        else
          ⟨validSig hg hcard H pk m₀ (blindNonce g pk R₀ bf₀),
            validSig hg hcard H pk m₁ (blindNonce g pk R₁ bf₁)⟩)
      else
        none := by
  cases b <;> simp only [assembleOutput, Bool.false_eq_true, ↓reduceIte]
  · split_ifs with h
    · rcases h with ⟨h₀, h₁⟩
      rw [eq_validSig_of_verify hg hcard H pk m₀ ((verify_unblind_iff ..).mpr h₀),
        eq_validSig_of_verify hg hcard H pk m₁ ((verify_unblind_iff ..).mpr h₁)]
      rfl
    · rfl
  · split_ifs with h
    · rcases h with ⟨h₀, h₁⟩
      rw [eq_validSig_of_verify hg hcard H pk m₁ ((verify_unblind_iff ..).mpr h₀),
        eq_validSig_of_verify hg hcard H pk m₀ ((verify_unblind_iff ..).mpr h₁)]
      rfl
    · rfl

/-- **Unconditional parallel two-message blindness (view identity)**: for every prime-order group
`G` generated by `g ≠ 0`, every challenge function `H`, every public key `pk`, every message pair
`m₀, m₁`, and every unbounded stateful possibly-cheating/aborting signer, the `b = false` and
`b = true` distinguisher views have the exact same `PMF`. -/
theorem blindnessView_eq {St₁ St₂ : Type} [DecidableEq G]
    (g : G) (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk : G) (m₀ m₁ : M)
    (signer : BlindSigner St₁ St₂ G q) :
    blindnessView g H pk m₀ m₁ signer false =
      blindnessView g H pk m₀ m₁ signer true := by
  rw [blindnessView, blindnessView]
  congr 1 with cp : 1
  have hrew : ∀ (b : Bool),
      ((PMF.uniformOfFintype (BlindFactor q)).bind fun bf₀ =>
        (PMF.uniformOfFintype (BlindFactor q)).bind fun bf₁ =>
          (signer.respond cp.st
              (blindChallenge H g pk cp.R₀ (if b then m₁ else m₀) bf₀)
              (blindChallenge H g pk cp.R₁ (if b then m₀ else m₁) bf₁)).map fun rp =>
            BlindnessView.mk cp.R₀ cp.R₁
              (blindChallenge H g pk cp.R₀ (if b then m₁ else m₀) bf₀)
              (blindChallenge H g pk cp.R₁ (if b then m₀ else m₁) bf₁)
              rp.st rp.s'₀ rp.s'₁
              (assembleOutput g pk cp.R₀ cp.R₁
                (blindChallenge H g pk cp.R₀ (if b then m₁ else m₀) bf₀)
                (blindChallenge H g pk cp.R₁ (if b then m₀ else m₁) bf₁)
                rp.s'₀ rp.s'₁ bf₀ bf₁ b)) =
      idealBlindnessBody g pk cp.R₀ cp.R₁ (signer.respond cp.st)
        (fun R'₀ R'₁ => if b then
          ⟨validSig hg hcard H pk m₀ R'₁, validSig hg hcard H pk m₁ R'₀⟩
        else
          ⟨validSig hg hcard H pk m₀ R'₀, validSig hg hcard H pk m₁ R'₁⟩) := by
    intro b
    refine Eq.trans ?_ (reparam_two_sessions hg hcard H pk cp.R₀ cp.R₁
      (if b then m₁ else m₀) (if b then m₀ else m₁) (signer.respond cp.st) _)
    congr 1 with bf₀ : 1
    congr 1 with bf₁ : 1
    congr 1 with rp : 1
    exact congrArg (BlindnessView.mk cp.R₀ cp.R₁ _ _ rp.st rp.s'₀ rp.s'₁)
      (assembleOutput_eq_validSig hg hcard H pk cp.R₀ cp.R₁ m₀ m₁ rp.s'₀ rp.s'₁ bf₀ bf₁ b)
  rw [hrew false, hrew true, idealBlindnessBody, idealBlindnessBody]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact PMF.bind_comm _ _ _

/-- **Unconditional parallel two-message blindness (zero advantage)**: every distinguisher `D` has
distinguishing advantage `0` between `blindnessGame ... false` and `blindnessGame ... true`. -/
theorem blindnessAdvantage_eq_zero {St₁ St₂ : Type} [DecidableEq G]
    (g : G) (hg : g ≠ 0) (hcard : Fintype.card G = q)
    (H : G → M → ZMod q) (pk : G) (m₀ m₁ : M)
    (signer : BlindSigner St₁ St₂ G q)
    (D : BlindnessView St₂ G q → PMF Bool) :
    Game.advantage
        (blindnessGame g H pk m₀ m₁ signer D false)
        (blindnessGame g H pk m₀ m₁ signer D true) = 0 := by
  rw [blindnessGame, blindnessGame, blindnessView_eq g hg hcard H pk m₀ m₁ signer]
  exact Game.advantage_self _

end Prime

end Cslib.Crypto.Protocols.BlindSchnorr
