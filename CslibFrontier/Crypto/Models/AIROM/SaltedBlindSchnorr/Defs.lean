/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Salted Random-Oracle Blind Schnorr Signatures: Definitions

Scheme, exact correctness, unique blinding-factor linking, adaptive concurrent `q`-session
one-more unforgeability (`OMUF`) experiment and `AI-ROM` game, and query-count bounds for salted
random-oracle Blind Schnorr signatures over a finite field `F` and additive `F`-module `(G, g)`
with salted challenge hash `H : Salt x (G x G x M) -> F`, i.e., `H (a, (pk, R', m))`.

This extends the additive convention `s * g = R + c * pk` of
`Cslib.Crypto.Protocols.BlindSchnorr` (which treats unsalted `ZMod q` with an explicit challenge
function `H : G -> M -> ZMod q`) to general finite fields `F`, public per-key salts `a : Salt`,
key-prefixed challenges `H (a, (pk, R', m))`, and adaptive concurrent `q`-session `OMUF` in the
`BF-ROM` and `AI-ROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindFactor`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.Sig`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindOutput`: blinding scalars, signatures, and blinded
  transcript outputs.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrNonce`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrChallenge`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrBlind`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrSign`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrUnblind`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerifyBlind`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerify`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.linkFactor`: scheme algorithms and linking witness.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.lookupRemove`: one-time session-nonce removal helper.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindSchnorrReply`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindSchnorrChallenge`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindSchnorrQuery`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindSchnorrOnline`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.BlindSchnorrAdversary`: concurrent interactive adversary
  interfaces.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerifyAll`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrLoop`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrExp`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrGame`: adaptive concurrent `q`-session `OMUF`
  experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerifyBlind_honest`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerify_unblind_iff`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrVerify_unblind_sign`: exact correctness.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.blindSchnorrBlind_eq_iff_eq_linkFactor`,
  `Cslib.Crypto.AIROM.SaltedBlindSchnorr.existsUnique_blindFactor_of_verify`: unique linking
  blinding factor for any valid transcript and signature.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.length_of_lookupRemove_eq_some`: session-list shrink
  lemma.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.isQueryBounded_blindSchnorrExp`: tight
  `(2 * q + 1) * T + (q + 1)` query bound.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSchnorr

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Core Data Structures -/

/-- Oracle input domain for salted Blind Schnorr: `(a, (pk, R', m))`. -/
public abbrev BlindSchnorrDomain (Salt G M : Type) : Type :=
  Salt × (G × G × M)

/-- Additive blinding scalars `(alpha, beta)` in `F`. -/
@[ext] public structure BlindFactor (F : Type) where
  /-- Scalar blinding the nonce (`alpha * g`) and response (`s' + alpha`). -/
  alpha : F
  /-- Scalar blinding the public key (`beta * pk`) and challenge (`c + beta`). -/
  beta : F

/-- Handwritten `DecidableEq` on `BlindFactor` across `module` boundaries. -/
public instance instDecidableEqBlindFactor {F : Type} [DecidableEq F] :
    DecidableEq (BlindFactor F)
  | ⟨a₁, b₁⟩, ⟨a₂, b₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then isTrue (by rw [ha, hb])
      else isFalse fun h => hb (congrArg BlindFactor.beta h)
    else isFalse fun h => ha (congrArg BlindFactor.alpha h)

/-- Equivalence between `BlindFactor F` and `F x F`. -/
@[expose] public def blindFactorEquiv (F : Type) : BlindFactor F ≃ F × F where
  toFun bf := (bf.alpha, bf.beta)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance instFintypeBlindFactor {F : Type} [Fintype F] : Fintype (BlindFactor F) :=
  Fintype.ofEquiv (F × F) (blindFactorEquiv F).symm

public instance instNonemptyBlindFactor {F : Type} [Zero F] : Nonempty (BlindFactor F) :=
  ⟨⟨0, 0⟩⟩

/-- A Schnorr signature `(R, s)` over group `G` and scalar field `F`. -/
@[ext] public structure Sig (G F : Type) where
  /-- Nonce commitment `R`. -/
  R : G
  /-- Scalar response `s`. -/
  s : F

/-- Handwritten `DecidableEq` on `Sig` across `module` boundaries. -/
public instance instDecidableEqSig {G F : Type} [DecidableEq G] [DecidableEq F] :
    DecidableEq (Sig G F)
  | ⟨r₁, s₁⟩, ⟨r₂, s₂⟩ =>
    if hr : r₁ = r₂ then
      if hs : s₁ = s₂ then isTrue (by rw [hr, hs])
      else isFalse fun h => hs (congrArg Sig.s h)
    else isFalse fun h => hr (congrArg Sig.R h)

/-- Joint output `(R', c')` of user blinding: final nonce `R'` and blinded challenge `c'`. -/
@[ext] public structure BlindOutput (G F : Type) where
  /-- Final blinded signature nonce `R'`. -/
  R' : G
  /-- Blinded challenge `c'` sent to the signer. -/
  c' : F

/-- Handwritten `DecidableEq` on `BlindOutput` across `module` boundaries. -/
public instance instDecidableEqBlindOutput {G F : Type} [DecidableEq G] [DecidableEq F] :
    DecidableEq (BlindOutput G F)
  | ⟨r₁, c₁⟩, ⟨r₂, c₂⟩ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then isTrue (by rw [hr, hc])
      else isFalse fun h => hc (congrArg BlindOutput.c' h)
    else isFalse fun h => hr (congrArg BlindOutput.R' h)

/-- Equivalence between `BlindOutput G F` and `G x F`. -/
@[expose] public def blindOutputEquiv (G F : Type) : BlindOutput G F ≃ G × F where
  toFun o := (o.R', o.c')
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance instFintypeBlindOutput {G F : Type} [Fintype G] [Fintype F] :
    Fintype (BlindOutput G F) :=
  Fintype.ofEquiv (G × F) (blindOutputEquiv G F).symm

public instance instNonemptyBlindOutput {G F : Type} [Zero G] [Zero F] :
    Nonempty (BlindOutput G F) :=
  ⟨⟨0, 0⟩⟩

/-! ### Scheme Algorithms and Exact Correctness -/

section Scheme

variable {F G Salt M : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Blinded signature nonce `R + bf.alpha * g + bf.beta * pk`. -/
@[expose] public def blindSchnorrNonce (g pk R : G) (bf : BlindFactor F) : G :=
  R + bf.alpha • g + bf.beta • pk

/-- Blinded challenge `H (a, (pk, R', m)) + bf.beta` sent to the signer. -/
@[expose] public def blindSchnorrChallenge (g pk R : G)
    (H : BlindSchnorrDomain Salt G M → F) (a : Salt) (m : M) (bf : BlindFactor F) : F :=
  H (a, (pk, blindSchnorrNonce g pk R bf, m)) + bf.beta

/-- Joint user blinding output `(R', c')`. -/
@[expose] public def blindSchnorrBlind (g pk R : G)
    (H : BlindSchnorrDomain Salt G M → F) (a : Salt) (m : M)
    (bf : BlindFactor F) : BlindOutput G F :=
  ⟨blindSchnorrNonce g pk R bf, blindSchnorrChallenge g pk R H a m bf⟩

/-- Honest signer response `k + c' * sk` for nonce `k`, secret key `sk : F^*`, and challenge `c'`.
-/
@[expose] public def blindSchnorrSign (sk : Fˣ) (k c' : F) : F :=
  k + c' * (sk : F)

/-- User unblinding of response `s'` to signature `(R', s' + bf.alpha)`. -/
@[expose] public def blindSchnorrUnblind (g pk R : G) (s' : F) (bf : BlindFactor F) : Sig G F :=
  ⟨blindSchnorrNonce g pk R bf, s' + bf.alpha⟩

/-- User-side check of a signer transcript `(R, c', s')`: `s' * g = R + c' * pk`. -/
@[expose] public def blindSchnorrVerifyBlind [DecidableEq G]
    (g pk R : G) (c' s' : F) : Bool :=
  decide (s' • g = R + c' • pk)

/-- Verification of signature `sig` on `m` under `(pk, a)`:
`sig.s * g = sig.R + H (a, (pk, sig.R, m)) * pk`. -/
@[expose] public def blindSchnorrVerify [DecidableEq G]
    (g : G) (H : BlindSchnorrDomain Salt G M → F) (pk : G) (a : Salt) (m : M)
    (sig : Sig G F) : Bool :=
  decide (sig.s • g = sig.R + H (a, (pk, sig.R, m)) • pk)

/-- Explicit blinding factor linking transcript `(R, c', s')` to signature `sig` on `(pk, a, m)`. -/
@[expose] public def linkFactor (H : BlindSchnorrDomain Salt G M → F)
    (pk : G) (a : Salt) (m : M) (c' s' : F) (sig : Sig G F) : BlindFactor F :=
  ⟨sig.s - s', c' - H (a, (pk, sig.R, m))⟩

/-- Honest signer responses `k + c' * sk` always pass `blindSchnorrVerifyBlind`. -/
@[simp] public theorem blindSchnorrVerifyBlind_honest [DecidableEq G]
    (g : G) (sk : Fˣ) (k c' : F) :
    blindSchnorrVerifyBlind g ((sk : F) • g) (k • g) c' (blindSchnorrSign sk k c') = true := by
  simp only [blindSchnorrVerifyBlind, blindSchnorrSign, decide_eq_true_eq, add_smul, mul_smul]

/-- For arbitrary (possibly malicious) `(pk, R, s')`, the unblinded signature verifies iff the
blinded transcript passes `blindSchnorrVerifyBlind`. -/
public theorem blindSchnorrVerify_unblind_iff [DecidableEq G]
    (g : G) (H : BlindSchnorrDomain Salt G M → F) (pk R : G) (a : Salt) (m : M)
    (s' : F) (bf : BlindFactor F) :
    blindSchnorrVerify g H pk a m (blindSchnorrUnblind g pk R s' bf) =
      blindSchnorrVerifyBlind g pk R (blindSchnorrChallenge g pk R H a m bf) s' := by
  apply Bool.eq_iff_iff.mpr
  simp only [blindSchnorrVerify, blindSchnorrVerifyBlind, blindSchnorrUnblind,
    blindSchnorrChallenge, decide_eq_true_eq, add_smul]
  have hrearr :
      blindSchnorrNonce g pk R bf + H (a, (pk, blindSchnorrNonce g pk R bf, m)) • pk =
        (R + (H (a, (pk, blindSchnorrNonce g pk R bf, m)) • pk + bf.beta • pk)) +
          bf.alpha • g := by
    rw [blindSchnorrNonce]
    abel
  rw [hrearr]
  exact add_right_cancel_iff

/-- Exact correctness of salted Blind Schnorr: unblinding an honest interaction always verifies. -/
@[simp] public theorem blindSchnorrVerify_unblind_sign [DecidableEq G]
    (g : G) (H : BlindSchnorrDomain Salt G M → F) (sk : Fˣ) (k : F)
    (a : Salt) (m : M) (bf : BlindFactor F) :
    blindSchnorrVerify g H ((sk : F) • g) a m
      (blindSchnorrUnblind g ((sk : F) • g) (k • g)
        (blindSchnorrSign sk k (blindSchnorrChallenge g ((sk : F) • g) (k • g) H a m bf))
        bf) = true := by
  rw [blindSchnorrVerify_unblind_iff, blindSchnorrVerifyBlind_honest]

/-- Given a valid signer transcript `(R, c', s')` and valid signature `sig` on `(pk, a, m)`, a
blinding factor transforms the transcript into `sig` iff it equals `linkFactor`. -/
public theorem blindSchnorrBlind_eq_iff_eq_linkFactor [DecidableEq G]
    (g : G) (H : BlindSchnorrDomain Salt G M → F) (pk R : G) (a : Salt) (m : M)
    (c' s' : F) (sig : Sig G F) (bf : BlindFactor F)
    (htr : blindSchnorrVerifyBlind g pk R c' s' = true)
    (hsig : blindSchnorrVerify g H pk a m sig = true) :
    (blindSchnorrNonce g pk R bf = sig.R ∧
        blindSchnorrChallenge g pk R H a m bf = c' ∧
        s' + bf.alpha = sig.s) ↔
      bf = linkFactor H pk a m c' s' sig := by
  have htr' : s' • g = R + c' • pk := of_decide_eq_true htr
  have hsig' : sig.s • g = sig.R + H (a, (pk, sig.R, m)) • pk := of_decide_eq_true hsig
  constructor
  · rintro ⟨hR, hc, hs⟩
    rw [blindSchnorrChallenge, hR] at hc
    ext
    · change bf.alpha = sig.s - s'
      rw [← hs, add_sub_cancel_left]
    · change bf.beta = c' - H (a, (pk, sig.R, m))
      rw [← hc, add_sub_cancel_left]
  · rintro rfl
    have hR : blindSchnorrNonce g pk R (linkFactor H pk a m c' s' sig) = sig.R := by
      rw [blindSchnorrNonce, linkFactor, sub_smul, sub_smul, htr', hsig']
      abel
    exact ⟨hR, by rw [blindSchnorrChallenge, hR, linkFactor, add_sub_cancel],
      by rw [linkFactor, add_sub_cancel]⟩

/-- Unique linking blinding factor for every valid signer transcript and valid signature. -/
public theorem existsUnique_blindFactor_of_verify [DecidableEq G]
    (g : G) (H : BlindSchnorrDomain Salt G M → F) (pk R : G) (a : Salt) (m : M)
    (c' s' : F) (sig : Sig G F)
    (htr : blindSchnorrVerifyBlind g pk R c' s' = true)
    (hsig : blindSchnorrVerify g H pk a m sig = true) :
    ∃! bf : BlindFactor F,
      blindSchnorrNonce g pk R bf = sig.R ∧
        blindSchnorrChallenge g pk R H a m bf = c' ∧
        s' + bf.alpha = sig.s :=
  ⟨linkFactor H pk a m c' s' sig,
    (blindSchnorrBlind_eq_iff_eq_linkFactor g H pk R a m c' s' sig _ htr hsig).mpr rfl,
    fun bf hbf =>
      (blindSchnorrBlind_eq_iff_eq_linkFactor g H pk R a m c' s' sig bf htr hsig).mp hbf⟩

end Scheme

/-! ### One-Time Session Nonce Lookup -/

/-- Remove the first entry matching `sid`, returning its nonce and the remaining session list. -/
@[expose] public def lookupRemove {F : Type} : ℕ → List (ℕ × F) → Option (F × List (ℕ × F))
  | _, [] => none
  | sid, (id, k) :: rest =>
    if id = sid then some (k, rest)
    else (lookupRemove sid rest).map fun (k', rest') => (k', (id, k) :: rest')

/-- A successful `lookupRemove` strictly decreases the session list length by `1`. -/
public theorem length_of_lookupRemove_eq_some {F : Type} {sid : ℕ} :
    ∀ {l : List (ℕ × F)} {k : F} {l' : List (ℕ × F)},
      lookupRemove sid l = some (k, l') → l'.length + 1 = l.length
  | [], _, _, h => nomatch h
  | (id, k₀) :: rest, k, l', h => by
    unfold lookupRemove at h
    by_cases hid : id = sid
    · simp only [hid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    · simp only [hid, ↓reduceIte] at h
      cases hrest : lookupRemove sid rest with
      | none => simp [hrest] at h
      | some p =>
        obtain ⟨k', rest'⟩ := p
        simp only [hrest, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have ih := length_of_lookupRemove_eq_some hrest
        simp only [List.length_cons]
        omega

/-! ### Concurrent Interactive `OMUF` Experiment and `AI-ROM` Game -/

/-- Signer reply delivered to the adversary after an `open` or `close` request. -/
public inductive BlindSchnorrReply (G F : Type) where
  /-- Fresh session identifier and nonce commitment `R = k * g`. -/
  | opened (sid : ℕ) (R : G)
  /-- Blind signature response `s' = k + c' * sk` closing a session. -/
  | closed (s' : F)

/-- Per-round input delivered to a concurrent Blind Schnorr one-more forger. -/
public structure BlindSchnorrChallenge (G Salt F State : Type) where
  /-- Public key `pk = sk * g`. -/
  pk : G
  /-- Public per-key salt `a`. -/
  salt : Salt
  /-- Adversary state and reply from the previous signer interaction, if any. -/
  reply : Option (State × BlindSchnorrReply G F)

/-- One-more forger command: open a signing session, close an open session, or submit forgeries. -/
public inductive BlindSchnorrQuery (M G F State : Type) where
  /-- Request a fresh nonce commitment `R = k * g` for a new session identifier. -/
  | openSession (nextState : State)
  /-- Send blinded challenge `c'` to open session `sid`, consuming its one-time nonce. -/
  | closeSession (sid : ℕ) (c' : F) (nextState : State)
  /-- Submit the claimed `(message, signature)` forgery list. -/
  | forge (out : List (M × Sig G F))

/-- Online adaptive concurrent Blind Schnorr one-more forger callback. -/
public abbrev BlindSchnorrOnline (G Salt M F State : Type) : Type :=
  BlindSchnorrChallenge G Salt F State →
    ProbOracleComp (fun _ : BlindSchnorrDomain Salt G M => F) (BlindSchnorrQuery M G F State)

/-- `(S, T)`-`AI-ROM` adaptive concurrent Blind Schnorr one-more forger. -/
public abbrev BlindSchnorrAdversary (G Salt M F State : Type) (S : ℕ) : Type :=
  AIROMAdversary (BlindSchnorrDomain Salt G M) F S
    (BlindSchnorrChallenge G Salt F State) (BlindSchnorrQuery M G F State)

section Experiment

variable {F G Salt M State : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Verify every `(m, sig)` pair in `out` in parallel using `OracleComp.pi` (reusing
`CslibFrontier.Languages.Probabilistic.Oracle.Vector` query-bound, execution, and simulation
lemmas). -/
@[expose] public def blindSchnorrVerifyAll [DecidableEq G]
    (g pk : G) (a : Salt) (out : List (M × Sig G F)) :
    ProbOracleComp (fun _ : BlindSchnorrDomain Salt G M => F) Bool := do
  let cs ← OracleComp.pi fun i : Fin out.length =>
    ProbOracleComp.query (a, (pk, (out.get i).2.R, (out.get i).1))
  return decide (∀ i : Fin out.length,
    (out.get i).2.s • g = (out.get i).2.R + cs i • pk)

/-- Deterministic check of `blindSchnorrVerifyAll` against a fixed oracle table `H`. -/
public theorem run_blindSchnorrVerifyAll [DecidableEq G]
    (g pk : G) (a : Salt) (H : BlindSchnorrDomain Salt G M → F) (out : List (M × Sig G F)) :
    (blindSchnorrVerifyAll g pk a out).run (fun x => pure (H x)) =
      pure (decide (∀ i : Fin out.length,
        (out.get i).2.s • g = (out.get i).2.R + H (a, (pk, (out.get i).2.R, (out.get i).1)) • pk))
    := by
  rw [blindSchnorrVerifyAll, run_bind, run_pi_query, pure_bind, run_pure]

/-- `blindSchnorrVerifyAll` issues exactly `out.length` oracle queries. -/
public theorem isQueryBounded_blindSchnorrVerifyAll [DecidableEq G]
    (g pk : G) (a : Salt) (out : List (M × Sig G F)) :
    (blindSchnorrVerifyAll g pk a out).IsQueryBounded out.length := by
  unfold blindSchnorrVerifyAll
  refine ((isQueryBounded_pi_query
    (spec := fun _ : BlindSchnorrDomain Salt G M => F)
    (fun i : Fin out.length => (a, (pk, (out.get i).2.R, (out.get i).1)))).bind
      fun _ => .pure _ 0).mono (Nat.add_zero _).le

/-- Adaptive concurrent Blind Schnorr `OMUF` loop with `remOpen` remaining session opens,
`nextSid` next session identifier, `closed` closed sessions, open nonce table `sessions`, and
previous reply `st`. A forgery list `out` wins iff it has `closed + 1` pairwise distinct messages
and every signature verifies. Closing an unknown or already-closed session aborts (`false`). -/
@[expose] public noncomputable def blindSchnorrLoop [Fintype F] [DecidableEq M] [DecidableEq G]
    (g : G) (sk : Fˣ) (a : Salt) (B : BlindSchnorrOnline G Salt M F State)
    (remOpen nextSid closed : ℕ) (sessions : List (ℕ × F))
    (st : Option (State × BlindSchnorrReply G F)) :
    ProbOracleComp (fun _ : BlindSchnorrDomain Salt G M => F) Bool := do
  match ← B ⟨(sk : F) • g, a, st⟩ with
  | .forge out =>
    if out.length = closed + 1 ∧ (out.map Prod.fst).Nodup then
      blindSchnorrVerifyAll g ((sk : F) • g) a out
    else return false
  | .openSession st' =>
    match remOpen with
    | 0 => return false
    | rem' + 1 => do
      let k ← ProbOracleComp.sample ($ᵗ F)
      blindSchnorrLoop g sk a B rem' (nextSid + 1) closed ((nextSid, k) :: sessions)
        (some (st', .opened nextSid (k • g)))
  | .closeSession sid c' st' =>
    match h : lookupRemove sid sessions with
    | none => return false
    | some (k, sessions') =>
      have _hlen : sessions'.length + 1 = sessions.length := length_of_lookupRemove_eq_some h
      blindSchnorrLoop g sk a B remOpen nextSid (closed + 1) sessions'
        (some (st', .closed (blindSchnorrSign sk k c')))
termination_by 2 * remOpen + sessions.length

/-- Adaptive concurrent `q`-session `OMUF` experiment for salted Blind Schnorr: samples uniform
`sk <- F^*` and public salt `a <- Salt`, then runs `blindSchnorrLoop` with up to `q` open sessions.
-/
@[expose] public noncomputable def blindSchnorrExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq G]
    (g : G) (q : ℕ) (B : BlindSchnorrOnline G Salt M F State) :
    ProbOracleComp (fun _ : BlindSchnorrDomain Salt G M => F) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  blindSchnorrLoop g sk a B q 0 0 [] none

/-- The `AI-ROM` concurrent one-more unforgeability game for salted Blind Schnorr. -/
@[expose] public noncomputable def blindSchnorrGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype G] [DecidableEq G]
    {S : ℕ} (g : G) (q : ℕ) (A : BlindSchnorrAdversary G Salt M F State S) : Game :=
  airomGame (blindSchnorrExp g q) A

private theorem isQueryBounded_blindSchnorrLoop [Fintype F] [DecidableEq M] [DecidableEq G]
    {T : ℕ} (g : G) (sk : Fˣ) (a : Salt) {B : BlindSchnorrOnline G Salt M F State}
    (hB : ∀ c, (B c).IsQueryBounded T) (remOpen nextSid closed : ℕ)
    (sessions : List (ℕ × F)) (st : Option (State × BlindSchnorrReply G F)) :
    (blindSchnorrLoop g sk a B remOpen nextSid closed sessions st).IsQueryBounded
      ((2 * remOpen + sessions.length + 1) * T + (closed + sessions.length + remOpen + 1)) := by
  rw [blindSchnorrLoop]
  refine ((hB _).bind
    (m := (2 * remOpen + sessions.length) * T + (closed + sessions.length + remOpen + 1))
    fun resp => ?_).mono (by
      ring_nf
      omega)
  cases resp with
  | forge out =>
    dsimp only
    by_cases hw : out.length = closed + 1 ∧ (out.map Prod.fst).Nodup
    · rw [ite_eq_left hw]
      exact (isQueryBounded_blindSchnorrVerifyAll g ((sk : F) • g) a out).mono (by omega)
    · rw [ite_eq_right hw]
      exact .pure _ _
  | openSession st' =>
    dsimp only
    cases remOpen with
    | zero => exact .pure _ _
    | succ rem' =>
      refine ((IsQueryBounded.sample ($ᵗ F)).bind
        (m := (2 * rem' + (sessions.length + 1) + 1) * T +
          (closed + (sessions.length + 1) + rem' + 1)) fun k =>
        isQueryBounded_blindSchnorrLoop g sk a hB rem' (nextSid + 1) closed
          ((nextSid, k) :: sessions) (some (st', .opened nextSid (k • g)))).mono ?_
      ring_nf
      omega
  | closeSession sid c' st' =>
    dsimp only
    split
    · exact .pure _ _
    · rename_i k sessions' h
      have hlen : sessions'.length + 1 = sessions.length := length_of_lookupRemove_eq_some h
      exact (isQueryBounded_blindSchnorrLoop g sk a hB remOpen nextSid (closed + 1) sessions'
        (some (st', .closed (blindSchnorrSign sk k c')))).mono (by
          have hstep : 2 * remOpen + sessions'.length + 1 ≤ 2 * remOpen + sessions.length := by
            omega
          have hmul := Nat.mul_le_mul_right T hstep
          omega)
termination_by 2 * remOpen + sessions.length

/-- `blindSchnorrExp` lifts a per-round `T`-query forger to a `((2 * q + 1) * T + (q + 1))`-query
experiment (at most `2 * q + 1` rounds plus at most `q + 1` verification queries). -/
public theorem isQueryBounded_blindSchnorrExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq G] {q T : ℕ}
    (g : G) {B : BlindSchnorrOnline G Salt M F State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (blindSchnorrExp g q B).IsQueryBounded ((2 * q + 1) * T + (q + 1)) := by
  unfold blindSchnorrExp
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_blindSchnorrLoop g sk a hB q 0 0 [] none).mono ?_
  simp only [List.length_nil, add_zero, zero_add]
  exact le_rfl

end Experiment

end Cslib.Crypto.AIROM.SaltedBlindSchnorr
