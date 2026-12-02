/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Abe–Okamoto Partially Blind Schnorr-OR Signatures

This module formalizes the Abe–Okamoto (CRYPTO 2000) partially blind Schnorr-OR signature scheme
over an additive `ZMod q`-module `G` with generator `g : G`, signer public key `pk : G` (honestly
`sk • g`), shared public info tag `z : G` (modeling `H_info(info)`), and challenge oracle
`H : G → G → G → M → ZMod q`.

The scheme runs a four-move blind witness-indistinguishable OR proof between the real branch
`(g, pk)` and the dummy info branch `(g, z)`:

1. **Signer commitment (`signerCommit`):** given signer coins `(u, s, d)`, the signer outputs
   `a = u • g` and `b = s • g + d • z`.
2. **User blinding (`blindCommit`, `blindChallenge`):** given blinding coins `(t₁, t₂, t₃, t₄)`,
   the user forms `a' = a + t₁ • g + t₂ • pk` and `b' = b + t₃ • g + t₄ • z`, queries
   `ε = H a' b' z m`, and sends the blinded challenge `e = ε - t₂ - t₄`.
3. **Signer response (`signerRespond`):** the signer sets `c = e - d` and `r = u - c * sk`, and
   returns `(r, c, s, d)`.
4. **User unblinding and verification (`unblind`, `reconCommit`, `verify`):** the user outputs
   `sig = (r + t₁, c + t₂, s + t₃, d + t₄)`, verified by checking
   `sig.omega + sig.delta = H (sig.rho • g + sig.omega • pk) (sig.sigma • g + sig.delta • z) z m`.

Main properties established:

* **Completeness (arbitrary `q : ℕ`):** `viewValid_honest`, `verify_userOutcome`, and
  `verify_unblind` show that every honest execution produces an accepting signature, and more
  generally any signer strategy satisfying the three transcript checks `ViewValid` yields an
  accepting signature.
* **Unconditional partial blindness:** for any fixed common info element `z`, any valid signer
  transcript `(cm, e, resp)` satisfying `ViewValid g pk z cm e resp`, and any valid signature `sig`
  on `(z, m)`, `matchBlinding resp sig` is the unique blinding tuple mapping `cm` to
  `reconCommit g pk z sig`, `H` to `e`, and `resp` to `sig` (`blindCommit_matchBlinding`,
  `blindChallenge_matchBlinding`, `unblind_matchBlinding`, `eq_matchBlinding_of_unblind`). Over
  `[NeZero q]`, every valid `(e, sig)` occurs with exact probability `((q : ℝ≥0∞) ^ 4)⁻¹` and
  invalid pairs with probability `0` (`sessionDist_apply`), yielding exact adaptive two-session
  unlinkability `twoSessionDist_eq_swapped` against an arbitrary malicious signer whose responses
  satisfy `ViewValid` on two messages `m₀, m₁` sharing the same info tag `z`.
* **Parallel OR-branch special soundness (`[Fact q.Prime]`):** given two signatures `sig₁, sig₂`
  with identical reconstructed commitments `reconCommit g pk z sig₁ = reconCommit g pk z sig₂` and
  distinct total challenges `sig₁.omega + sig₁.delta ≠ sig₂.omega + sig₂.delta`,
  `extract_witness_of_fork` (and its reprogrammed-oracle form `extract_witness_of_verify_fork`)
  explicitly extracts via `extractDlog` either a discrete logarithm of `pk` or one of `z` base `g`;
  when `g ≠ 0`, `extractDlog_eq_of_smul_eq` recovers the exact secret scalar.
* **Degenerate-generator boundary:** `verify_zero_gen_iff` shows that when `g = pk = z = 0`,
  verification ignores `rho` and `sigma` completely.

## Scope

This module captures the algebraic transcript equations, unconditional adaptive two-session
partial blindness against `ViewValid` malicious signers, and deterministic two-fork OR-branch
extraction over an abstract additive `ZMod q`-module. Random-oracle programming for `H` and
`H_info`, one-more unforgeability reductions (forking lemma / ROS / discrete logarithm), adaptive
malicious signers that abort or output invalid transcripts, and strict-PPT bitstring encodings are
out of scope. For generic interactive three-move Sigma-protocol OR composition and Schnorr
signatures over `ProbComp`, see
`CslibFrontier/Crypto/Protocols/SigmaProtocol/Composition.lean` and
`CslibFrontier/Crypto/Protocols/SigmaProtocol/SchnorrSignature.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.PartiallyBlindSig.SignerCoins`: signer randomness `(u, s, d)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.BlindingCoins`: user blinding coins `(t₁, t₂, t₃, t₄)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.CommitPair`: commitment pair `(a, b)` in `G`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.SignerResp`: signer third-move response `(r, c, s, d)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.Signature`: unblinded signature
  `(rho, omega, sigma, delta)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.SessionOutcome`: pair `(chal, sig)` observed from one
  blind signing session.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.TwoSessionOutcome`: joint view
  `(chal₀, chal₁, sig₀, sig₁)` from two sessions sharing info tag `z`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.ViewValid`: transcript validity predicate on a signer
  view `(cm, e, resp)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.signerCommit`: signer first-move commitment.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.blindCommit`: user blinded commitment.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.blindChallenge`: user blinded challenge `ε - t₂ - t₄`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.signerRespond`: honest signer third-move response.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.unblind`: user unblinding map producing a `Signature`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.reconCommit`: commitment pair reconstructed by the
  verifier.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.verify`: signature verification predicate.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.matchBlinding`: unique blinding tuple linking a valid
  signer response to a valid signature.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.userOutcome`: deterministic `(chal, sig)` produced for a
  given signer strategy `S` and blinding coins `bc`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.sessionDist`: single-session `PMF` over uniform
  blinding coins.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.twoSessionDist`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.twoSessionDistSwapped`: adaptive two-session partial
  blindness experiments for `(m₀, m₁)` and `(m₁, m₀)`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.extractDlog`: explicit two-fork discrete-log extractor
  `(c₁ - c₂)⁻¹ * (r₂ - r₁)`.

## Main results

* `Cslib.Crypto.Protocols.PartiallyBlindSig.viewValid_honest`: honest signer transcripts satisfy
  `ViewValid`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.verify_userOutcome`: every `ViewValid` signer strategy
  produces an accepting signature.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.verify_unblind`: completeness of the honest four-move
  protocol for arbitrary `q : ℕ`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.blindCommit_matchBlinding`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.blindChallenge_matchBlinding`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.unblind_matchBlinding`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.eq_matchBlinding_of_unblind`: unique blinding-coin
  correspondence for fixed common info tag `z`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.sessionDist_apply`: exact single-session point mass
  `((q : ℝ≥0∞) ^ 4)⁻¹` on valid signatures and `0` on invalid ones.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.twoSessionDist_eq_swapped`: unconditional adaptive
  two-session partial blindness across any two messages `m₀, m₁` sharing info tag `z`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.extract_witness_of_fork`,
  `Cslib.Crypto.Protocols.PartiallyBlindSig.extract_witness_of_verify_fork`: parallel OR-branch
  special soundness extracting a discrete logarithm of `pk` or `z`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.extractDlog_eq_of_smul_eq`: uniqueness of the
  extracted discrete logarithm when `g ≠ 0`.
* `Cslib.Crypto.Protocols.PartiallyBlindSig.verify_zero_gen_iff`: degeneracy characterization at
  `g = pk = z = 0`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* Claus-Peter Schnorr, *Efficient Signature Generation by Smart Cards*, Journal of Cryptology,
  1991.
-/

public section

namespace Cslib.Crypto.Protocols.PartiallyBlindSig

open Cslib.Probability
open scoped ENNReal

/-- Signer randomness `(u, s, d)` for one Abe–Okamoto signing session. -/
structure SignerCoins (q : ℕ) where
  /-- Real-branch commitment nonce. -/
  u : ZMod q
  /-- Simulated info-branch response scalar. -/
  s : ZMod q
  /-- Simulated info-branch challenge scalar. -/
  d : ZMod q

/-- User blinding coins `(t₁, t₂, t₃, t₄)` for one Abe–Okamoto signing session. -/
@[ext]
structure BlindingCoins (q : ℕ) where
  /-- Real-branch response blinding scalar. -/
  t₁ : ZMod q
  /-- Real-branch challenge blinding scalar. -/
  t₂ : ZMod q
  /-- Info-branch response blinding scalar. -/
  t₃ : ZMod q
  /-- Info-branch challenge blinding scalar. -/
  t₄ : ZMod q

/-- Decidable equality on `BlindingCoins q`. -/
instance instDecidableEqBlindingCoins {q : ℕ} : DecidableEq (BlindingCoins q)
  | ⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩ =>
    if h₁ : a₁ = b₁ then
      if h₂ : a₂ = b₂ then
        if h₃ : a₃ = b₃ then
          if h₄ : a₄ = b₄ then
            isTrue (by subst h₁; subst h₂; subst h₃; subst h₄; rfl)
          else isFalse (fun h => h₄ (congrArg BlindingCoins.t₄ h))
        else isFalse (fun h => h₃ (congrArg BlindingCoins.t₃ h))
      else isFalse (fun h => h₂ (congrArg BlindingCoins.t₂ h))
    else isFalse (fun h => h₁ (congrArg BlindingCoins.t₁ h))

/-- Nonemptiness witness `⟨0, 0, 0, 0⟩` for `BlindingCoins q`. -/
instance instNonemptyBlindingCoins {q : ℕ} : Nonempty (BlindingCoins q) :=
  ⟨⟨0, 0, 0, 0⟩⟩

/-- Finite enumeration of `BlindingCoins q` for `[NeZero q]`. -/
instance instFintypeBlindingCoins {q : ℕ} [NeZero q] : Fintype (BlindingCoins q) :=
  Fintype.ofEquiv (ZMod q × ZMod q × ZMod q × ZMod q)
    { toFun := fun | (t₁, t₂, t₃, t₄) => ⟨t₁, t₂, t₃, t₄⟩
      invFun := fun bc => (bc.t₁, bc.t₂, bc.t₃, bc.t₄)
      left_inv := fun | (_, _, _, _) => rfl
      right_inv := fun | ⟨_, _, _, _⟩ => rfl }

/-- Pair of commitments `(a, b)` for the real branch and the info branch. -/
@[ext]
structure CommitPair (G : Type*) where
  /-- Commitment on the signer public-key branch `(g, pk)`. -/
  a : G
  /-- Commitment on the public-info branch `(g, z)`. -/
  b : G

/-- Decidable equality on `CommitPair G`. -/
instance instDecidableEqCommitPair {G : Type*} [DecidableEq G] : DecidableEq (CommitPair G)
  | ⟨a₁, b₁⟩, ⟨a₂, b₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        isTrue (by subst ha; subst hb; rfl)
      else isFalse (fun h => hb (congrArg CommitPair.b h))
    else isFalse (fun h => ha (congrArg CommitPair.a h))

/-- Signer third-move response `(r, c, s, d)`. -/
@[ext]
structure SignerResp (q : ℕ) where
  /-- Real-branch response scalar. -/
  r : ZMod q
  /-- Real-branch challenge scalar. -/
  c : ZMod q
  /-- Info-branch response scalar. -/
  s : ZMod q
  /-- Info-branch challenge scalar. -/
  d : ZMod q

/-- Unblinded Abe–Okamoto partially blind signature `(rho, omega, sigma, delta)`. -/
@[ext]
structure Signature (q : ℕ) where
  /-- Unblinded real-branch response `r + t₁`. -/
  rho : ZMod q
  /-- Unblinded real-branch challenge `c + t₂`. -/
  omega : ZMod q
  /-- Unblinded info-branch response `s + t₃`. -/
  sigma : ZMod q
  /-- Unblinded info-branch challenge `d + t₄`. -/
  delta : ZMod q

/-- Decidable equality on `Signature q`. -/
instance instDecidableEqSignature {q : ℕ} : DecidableEq (Signature q)
  | ⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩ =>
    if h₁ : a₁ = b₁ then
      if h₂ : a₂ = b₂ then
        if h₃ : a₃ = b₃ then
          if h₄ : a₄ = b₄ then
            isTrue (by subst h₁; subst h₂; subst h₃; subst h₄; rfl)
          else isFalse (fun h => h₄ (congrArg Signature.delta h))
        else isFalse (fun h => h₃ (congrArg Signature.sigma h))
      else isFalse (fun h => h₂ (congrArg Signature.omega h))
    else isFalse (fun h => h₁ (congrArg Signature.rho h))

/-- Joint outcome `(chal, sig)` of one blind signing session. -/
@[ext]
structure SessionOutcome (q : ℕ) where
  /-- Blinded challenge received by the signer. -/
  chal : ZMod q
  /-- Final unblinded signature obtained by the user. -/
  sig : Signature q

/-- Joint outcome `(chal₀, chal₁, sig₀, sig₁)` of two blind signing sessions sharing info tag `z`,
with signatures reported in canonical message order `(m₀, m₁)`. -/
@[ext]
structure TwoSessionOutcome (q : ℕ) where
  /-- Blinded challenge observed in session `0`. -/
  chal₀ : ZMod q
  /-- Blinded challenge observed in session `1`. -/
  chal₁ : ZMod q
  /-- Final unblinded signature on `m₀`. -/
  sig₀ : Signature q
  /-- Final unblinded signature on `m₁`. -/
  sig₁ : Signature q

/-- Transcript validity equations for a signer view `(cm, e, resp)` under `(g, pk, z)`. -/
structure ViewValid {G : Type*} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g pk z : G) (cm : CommitPair G) (e : ZMod q) (resp : SignerResp q) : Prop where
  /-- Real-branch verification equation `cm.a = resp.r • g + resp.c • pk`. -/
  commitA_eq : cm.a = resp.r • g + resp.c • pk
  /-- Info-branch verification equation `cm.b = resp.s • g + resp.d • z`. -/
  commitB_eq : cm.b = resp.s • g + resp.d • z
  /-- Challenge-splitting equation `resp.c + resp.d = e`. -/
  chal_eq : resp.c + resp.d = e

section Protocol

variable {G M : Type*} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Signer first-move commitment `(u • g, s • g + d • z)`. -/
@[expose] def signerCommit (g z : G) (sc : SignerCoins q) : CommitPair G where
  a := sc.u • g
  b := sc.s • g + sc.d • z

/-- User blinded commitment `(a + t₁ • g + t₂ • pk, b + t₃ • g + t₄ • z)`. -/
@[expose] def blindCommit (g pk z : G) (cm : CommitPair G) (bc : BlindingCoins q) :
    CommitPair G where
  a := cm.a + bc.t₁ • g + bc.t₂ • pk
  b := cm.b + bc.t₃ • g + bc.t₄ • z

/-- User blinded challenge `H a' b' z m - t₂ - t₄`. -/
@[expose] def blindChallenge (H : G → G → G → M → ZMod q) (g pk z : G) (m : M)
    (cm : CommitPair G) (bc : BlindingCoins q) : ZMod q :=
  H (blindCommit g pk z cm bc).a (blindCommit g pk z cm bc).b z m - bc.t₂ - bc.t₄

/-- Honest signer third-move response `(u - (e - d) * sk, e - d, s, d)`. -/
@[expose] def signerRespond (sk : ZMod q) (sc : SignerCoins q) (e : ZMod q) : SignerResp q where
  r := sc.u - (e - sc.d) * sk
  c := e - sc.d
  s := sc.s
  d := sc.d

/-- User unblinding map `(r + t₁, c + t₂, s + t₃, d + t₄)`. -/
@[expose] def unblind (resp : SignerResp q) (bc : BlindingCoins q) : Signature q where
  rho := resp.r + bc.t₁
  omega := resp.c + bc.t₂
  sigma := resp.s + bc.t₃
  delta := resp.d + bc.t₄

/-- Reconstructed commitment pair `(rho • g + omega • pk, sigma • g + delta • z)`. -/
@[expose] def reconCommit (g pk z : G) (sig : Signature q) : CommitPair G where
  a := sig.rho • g + sig.omega • pk
  b := sig.sigma • g + sig.delta • z

/-- Signature verification predicate for message `m` under public key `pk` and info tag `z`. -/
@[expose] def verify (H : G → G → G → M → ZMod q) (g pk z : G) (m : M) (sig : Signature q) : Prop :=
  sig.omega + sig.delta = H (reconCommit g pk z sig).a (reconCommit g pk z sig).b z m

/-- Decidability of `verify` inherited from `DecidableEq (ZMod q)`. -/
instance instDecidableVerify (H : G → G → G → M → ZMod q) (g pk z : G) (m : M)
    (sig : Signature q) : Decidable (verify H g pk z m sig) :=
  inferInstanceAs (Decidable (_ = _))

/-- Unique blinding tuple `(rho - r, omega - c, sigma - s, delta - d)` linking a signer response
`resp` to a signature `sig`. -/
@[expose] def matchBlinding (resp : SignerResp q) (sig : Signature q) : BlindingCoins q where
  t₁ := sig.rho - resp.r
  t₂ := sig.omega - resp.c
  t₃ := sig.sigma - resp.s
  t₄ := sig.delta - resp.d

/-- Deterministic `(chal, sig)` produced by running the user with blinding coins `bc` against a
signer commitment `cm` and response function `S : ZMod q → SignerResp q`. -/
@[expose] def userOutcome (H : G → G → G → M → ZMod q) (g pk z : G) (m : M)
    (cm : CommitPair G) (S : ZMod q → SignerResp q) (bc : BlindingCoins q) : SessionOutcome q where
  chal := blindChallenge H g pk z m cm bc
  sig := unblind (S (blindChallenge H g pk z m cm bc)) bc

private theorem reconCommit_unblind {g pk z : G} {cm : CommitPair G} {e : ZMod q}
    {resp : SignerResp q} (hview : ViewValid g pk z cm e resp) (bc : BlindingCoins q) :
    reconCommit g pk z (unblind resp bc) = blindCommit g pk z cm bc := by
  ext <;> simp only [reconCommit, unblind, blindCommit, hview.commitA_eq, hview.commitB_eq,
    add_smul] <;> abel

/-- Honest signer transcripts satisfy `ViewValid` for every modulus `q : ℕ`. -/
theorem viewValid_honest (g z : G) (sk : ZMod q) (sc : SignerCoins q) (e : ZMod q) :
    ViewValid g (sk • g) z (signerCommit g z sc) e (signerRespond sk sc e) where
  commitA_eq := by
    simp only [signerCommit, signerRespond, smul_smul, ← add_smul, sub_add_cancel]
  commitB_eq := rfl
  chal_eq := sub_add_cancel e sc.d

/-- Every signer strategy whose responses satisfy `ViewValid` yields an accepting signature for
every choice of blinding coins `bc`. -/
theorem verify_userOutcome (H : G → G → G → M → ZMod q) (g pk z : G) (m : M)
    (cm : CommitPair G) (S : ZMod q → SignerResp q)
    (hS : ∀ e, ViewValid g pk z cm e (S e)) (bc : BlindingCoins q) :
    verify H g pk z m (userOutcome H g pk z m cm S bc).sig := by
  have hrec := reconCommit_unblind (hS (blindChallenge H g pk z m cm bc)) bc
  have hch := (hS (blindChallenge H g pk z m cm bc)).chal_eq
  simp only [verify, userOutcome]
  rw [hrec]
  simp only [unblind]
  calc (S (blindChallenge H g pk z m cm bc)).c + bc.t₂ +
        ((S (blindChallenge H g pk z m cm bc)).d + bc.t₄)
      = ((S (blindChallenge H g pk z m cm bc)).c + (S (blindChallenge H g pk z m cm bc)).d) +
          bc.t₂ + bc.t₄ := by ring
    _ = blindChallenge H g pk z m cm bc + bc.t₂ + bc.t₄ := by rw [hch]
    _ = H (blindCommit g pk z cm bc).a (blindCommit g pk z cm bc).b z m := by
          simp only [blindChallenge]
          ring

/-- **Completeness (arbitrary `q : ℕ`):** an honest four-move execution always produces an
accepting signature on `(z, m)`. -/
theorem verify_unblind (H : G → G → G → M → ZMod q) (g z : G) (sk : ZMod q) (m : M)
    (sc : SignerCoins q) (bc : BlindingCoins q) :
    verify H g (sk • g) z m
      (unblind (signerRespond sk sc (blindChallenge H g (sk • g) z m (signerCommit g z sc) bc))
        bc) :=
  verify_userOutcome H g (sk • g) z m (signerCommit g z sc) (signerRespond sk sc)
    (viewValid_honest g z sk sc) bc

/-- `matchBlinding resp sig` maps a valid signer commitment `cm` to `reconCommit g pk z sig`. -/
theorem blindCommit_matchBlinding {g pk z : G} {cm : CommitPair G} {e : ZMod q}
    {resp : SignerResp q} (hview : ViewValid g pk z cm e resp) (sig : Signature q) :
    blindCommit g pk z cm (matchBlinding resp sig) = reconCommit g pk z sig := by
  ext <;> simp only [blindCommit, matchBlinding, reconCommit, hview.commitA_eq, hview.commitB_eq,
    sub_smul] <;> abel

/-- `matchBlinding resp sig` maps the blinded challenge for a valid signature `sig` on `(z, m)` to
the signer's challenge `e`. -/
theorem blindChallenge_matchBlinding {H : G → G → G → M → ZMod q} {g pk z : G} {m : M}
    {cm : CommitPair G} {e : ZMod q} {resp : SignerResp q}
    (hview : ViewValid g pk z cm e resp) {sig : Signature q} (hsig : verify H g pk z m sig) :
    blindChallenge H g pk z m cm (matchBlinding resp sig) = e := by
  rw [blindChallenge, blindCommit_matchBlinding hview sig, ← hsig]
  simp only [matchBlinding]
  calc sig.omega + sig.delta - (sig.omega - resp.c) - (sig.delta - resp.d)
      = resp.c + resp.d := by ring
    _ = e := hview.chal_eq

/-- Unblinding `resp` with `matchBlinding resp sig` produces `sig`. -/
theorem unblind_matchBlinding (resp : SignerResp q) (sig : Signature q) :
    unblind resp (matchBlinding resp sig) = sig := by
  ext <;> simp only [unblind, matchBlinding, add_sub_cancel]

/-- Uniqueness of the blinding tuple linking `resp` to `sig`. -/
theorem eq_matchBlinding_of_unblind {resp : SignerResp q} {bc : BlindingCoins q}
    {sig : Signature q} (h : unblind resp bc = sig) :
    bc = matchBlinding resp sig := by
  subst h
  ext <;> simp only [matchBlinding, unblind, add_sub_cancel_left]

/-- Degenerate-generator boundary: when `g = pk = z = 0`, verification ignores `rho` and `sigma`
and checks only `sig.omega + sig.delta = H 0 0 0 m`. -/
theorem verify_zero_gen_iff (H : G → G → G → M → ZMod q) (m : M) (sig : Signature q) :
    verify H 0 0 0 m sig ↔ sig.omega + sig.delta = H 0 0 0 m := by
  simp only [verify, reconCommit, smul_zero, add_zero]

end Protocol

section PartialBlindness

variable {G M : Type*} {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]

/-- Single-session distribution of `(chal, sig)` under uniformly sampled blinding coins. -/
@[expose] noncomputable def sessionDist (H : G → G → G → M → ZMod q) (g pk z : G) (m : M)
    (cm : CommitPair G) (S : ZMod q → SignerResp q) : PMF (SessionOutcome q) :=
  (PMF.uniformOfFintype (BlindingCoins q)).map (userOutcome H g pk z m cm S)

/-- Adaptive two-session partial blindness experiment for `(m₀, m₁)` sharing info tag `z`:
session `0` signs `m₀`, the malicious signer chooses `(cm₁, S₁)` adaptively from `chal₀`, and
session `1` signs `m₁`. -/
@[expose] noncomputable def twoSessionDist (H : G → G → G → M → ZMod q) (g pk z : G) (m₀ m₁ : M)
    (cm₀ : CommitPair G) (S₀ : ZMod q → SignerResp q)
    (cm₁ : ZMod q → CommitPair G) (S₁ : ZMod q → ZMod q → SignerResp q) :
    PMF (TwoSessionOutcome q) :=
  (sessionDist H g pk z m₀ cm₀ S₀).bind fun o₀ =>
    (sessionDist H g pk z m₁ (cm₁ o₀.chal) (S₁ o₀.chal)).map fun o₁ =>
      ⟨o₀.chal, o₁.chal, o₀.sig, o₁.sig⟩

/-- Swapped adaptive two-session partial blindness experiment: session `0` signs `m₁`, session `1`
signs `m₀`, and the final signatures are reported in the same canonical order `(sig₀, sig₁)`. -/
@[expose] noncomputable def twoSessionDistSwapped (H : G → G → G → M → ZMod q) (g pk z : G)
    (m₀ m₁ : M) (cm₀ : CommitPair G) (S₀ : ZMod q → SignerResp q)
    (cm₁ : ZMod q → CommitPair G) (S₁ : ZMod q → ZMod q → SignerResp q) :
    PMF (TwoSessionOutcome q) :=
  (sessionDist H g pk z m₁ cm₀ S₀).bind fun o₀ =>
    (sessionDist H g pk z m₀ (cm₁ o₀.chal) (S₁ o₀.chal)).map fun o₁ =>
      ⟨o₀.chal, o₁.chal, o₁.sig, o₀.sig⟩

private theorem card_blindingCoins (q : ℕ) [NeZero q] :
    (Fintype.card (BlindingCoins q) : ℝ≥0∞) = (q : ℝ≥0∞) ^ 4 := by
  have h : Fintype.card (BlindingCoins q) = q ^ 4 := by
    rw [Fintype.card_congr
      ({ toFun := fun bc => (bc.t₁, bc.t₂, bc.t₃, bc.t₄)
         invFun := fun | (t₁, t₂, t₃, t₄) => ⟨t₁, t₂, t₃, t₄⟩
         left_inv := fun | ⟨_, _, _, _⟩ => rfl
         right_inv := fun | (_, _, _, _) => rfl } :
        BlindingCoins q ≃ ZMod q × ZMod q × ZMod q × ZMod q)]
    simp only [Fintype.card_prod, ZMod.card]
    ring
  rw [h, Nat.cast_pow]

/-- Exact single-session point mass: against any `ViewValid` signer strategy `S`, every pair
`out = ⟨e, sig⟩` with `verify H g pk z m sig` occurs with probability `((q : ℝ≥0∞) ^ 4)⁻¹`
(independent of `cm`, `S`, and `e`), and every invalid pair has probability `0`. -/
theorem sessionDist_apply (H : G → G → G → M → ZMod q) (g pk z : G) (m : M)
    (cm : CommitPair G) (S : ZMod q → SignerResp q)
    (hS : ∀ e, ViewValid g pk z cm e (S e)) (out : SessionOutcome q) :
    sessionDist H g pk z m cm S out =
      if verify H g pk z m out.sig then ((q : ℝ≥0∞) ^ 4)⁻¹ else 0 := by
  rw [sessionDist, PMF.map_apply]
  by_cases hsig : verify H g pk z m out.sig
  · simp only [hsig, ↓reduceIte]
    rw [tsum_eq_single (matchBlinding (S out.chal) out.sig)]
    · have hmatch : userOutcome H g pk z m cm S (matchBlinding (S out.chal) out.sig) = out := by
        apply SessionOutcome.ext
        · exact blindChallenge_matchBlinding (hS out.chal) hsig
        · dsimp only [userOutcome]
          rw [blindChallenge_matchBlinding (hS out.chal) hsig, unblind_matchBlinding]
      rw [hmatch]
      simp only [↓reduceIte, PMF.uniformOfFintype_apply, card_blindingCoins]
    · intro bc hne
      have hne' : out ≠ userOutcome H g pk z m cm S bc := by
        intro heq
        apply hne
        have hch : blindChallenge H g pk z m cm bc = out.chal :=
          (congrArg SessionOutcome.chal heq).symm
        have hsigEq : unblind (S out.chal) bc = out.sig := by
          have hs := (congrArg SessionOutcome.sig heq).symm
          dsimp only [userOutcome] at hs
          rwa [hch] at hs
        exact eq_matchBlinding_of_unblind hsigEq
      simp only [hne', ↓reduceIte]
  · simp only [hsig, ↓reduceIte]
    rw [tsum_eq_zero_iff]
    intro bc
    have hne : out ≠ userOutcome H g pk z m cm S bc := by
      intro heq
      rw [heq] at hsig
      exact hsig (verify_userOutcome H g pk z m cm S hS bc)
    simp only [hne, ↓reduceIte]

private theorem bind_map_twoSession_apply {q : ℕ}
    (p₀ : PMF (SessionOutcome q)) (p₁ : ZMod q → PMF (SessionOutcome q))
    (e₀ e₁ : ZMod q) (s₀ s₁ : Signature q) :
    (p₀.bind fun o₀ => (p₁ o₀.chal).map fun o₁ =>
        (⟨o₀.chal, o₁.chal, o₀.sig, o₁.sig⟩ : TwoSessionOutcome q)) ⟨e₀, e₁, s₀, s₁⟩ =
      p₀ ⟨e₀, s₀⟩ * p₁ e₀ ⟨e₁, s₁⟩ := by
  rw [PMF.bind_apply, tsum_eq_single (⟨e₀, s₀⟩ : SessionOutcome q)]
  · rw [PMF.map_apply, tsum_eq_single (⟨e₁, s₁⟩ : SessionOutcome q)]
    · simp only [↓reduceIte]
    · intro o₁ hne
      have hne' : (⟨e₀, e₁, s₀, s₁⟩ : TwoSessionOutcome q) ≠ ⟨e₀, o₁.chal, s₀, o₁.sig⟩ := by
        intro h
        exact hne (SessionOutcome.ext (congrArg TwoSessionOutcome.chal₁ h).symm
          (congrArg TwoSessionOutcome.sig₁ h).symm)
      simp only [hne', ↓reduceIte]
  · intro o₀ hne
    have hzero : ((p₁ o₀.chal).map fun o₁ =>
        (⟨o₀.chal, o₁.chal, o₀.sig, o₁.sig⟩ : TwoSessionOutcome q)) ⟨e₀, e₁, s₀, s₁⟩ = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro o₁
      have hne' : (⟨e₀, e₁, s₀, s₁⟩ : TwoSessionOutcome q) ≠ ⟨o₀.chal, o₁.chal, o₀.sig, o₁.sig⟩ :=
        fun h => hne (SessionOutcome.ext (congrArg TwoSessionOutcome.chal₀ h).symm
          (congrArg TwoSessionOutcome.sig₀ h).symm)
      simp only [hne', ↓reduceIte]
    rw [hzero, mul_zero]

/-- **Unconditional adaptive two-session partial blindness:** for any common public info tag `z`,
any two messages `m₀, m₁`, and any adaptive malicious signer whose responses satisfy `ViewValid`,
the joint distribution of `(chal₀, chal₁, sig₀, sig₁)` is identical whether session `0` signs `m₀`
and session `1` signs `m₁` or vice versa. -/
theorem twoSessionDist_eq_swapped (H : G → G → G → M → ZMod q) (g pk z : G) (m₀ m₁ : M)
    (cm₀ : CommitPair G) (S₀ : ZMod q → SignerResp q)
    (cm₁ : ZMod q → CommitPair G) (S₁ : ZMod q → ZMod q → SignerResp q)
    (hS₀ : ∀ e, ViewValid g pk z cm₀ e (S₀ e))
    (hS₁ : ∀ e₀ e₁, ViewValid g pk z (cm₁ e₀) e₁ (S₁ e₀ e₁)) :
    twoSessionDist H g pk z m₀ m₁ cm₀ S₀ cm₁ S₁ =
      twoSessionDistSwapped H g pk z m₀ m₁ cm₀ S₀ cm₁ S₁ := by
  ext ⟨e₀, e₁, s₀, s₁⟩
  rw [twoSessionDist,
    bind_map_twoSession_apply (p₁ := fun e => sessionDist H g pk z m₁ (cm₁ e) (S₁ e)),
    sessionDist_apply H g pk z m₀ cm₀ S₀ hS₀,
    sessionDist_apply H g pk z m₁ (cm₁ e₀) (S₁ e₀) (hS₁ e₀)]
  have hrhs : twoSessionDistSwapped H g pk z m₀ m₁ cm₀ S₀ cm₁ S₁ ⟨e₀, e₁, s₀, s₁⟩ =
      (sessionDist H g pk z m₁ cm₀ S₀).bind (fun o₀ =>
        (sessionDist H g pk z m₀ (cm₁ o₀.chal) (S₁ o₀.chal)).map fun o₁ =>
          (⟨o₀.chal, o₁.chal, o₀.sig, o₁.sig⟩ : TwoSessionOutcome q)) ⟨e₀, e₁, s₁, s₀⟩ := by
    simp only [twoSessionDistSwapped, PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun o₀ => congrArg _ (tsum_congr fun o₁ => ?_)
    have hiff : (⟨e₀, e₁, s₀, s₁⟩ : TwoSessionOutcome q) = ⟨o₀.chal, o₁.chal, o₁.sig, o₀.sig⟩ ↔
        (⟨e₀, e₁, s₁, s₀⟩ : TwoSessionOutcome q) = ⟨o₀.chal, o₁.chal, o₀.sig, o₁.sig⟩ := by
      simp only [TwoSessionOutcome.mk.injEq]
      tauto
    by_cases h : (⟨e₀, e₁, s₀, s₁⟩ : TwoSessionOutcome q) = ⟨o₀.chal, o₁.chal, o₁.sig, o₀.sig⟩
    · simp only [h, hiff.mp h, ↓reduceIte]
    · simp only [h, mt hiff.mpr h, ↓reduceIte]
  rw [hrhs,
    bind_map_twoSession_apply (p₁ := fun e => sessionDist H g pk z m₀ (cm₁ e) (S₁ e)),
    sessionDist_apply H g pk z m₁ cm₀ S₀ hS₀,
    sessionDist_apply H g pk z m₀ (cm₁ e₀) (S₁ e₀) (hS₁ e₀), mul_comm]

end PartialBlindness

section SpecialSoundness

variable {G M : Type*} {q : ℕ} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]

/-- Explicit two-fork discrete-logarithm extractor `(c₁ - c₂)⁻¹ * (r₂ - r₁)`. -/
@[expose] def extractDlog (r₁ c₁ r₂ c₂ : ZMod q) : ZMod q :=
  (c₁ - c₂)⁻¹ * (r₂ - r₁)

private theorem extractDlog_smul_eq {g y : G} {r₁ c₁ r₂ c₂ : ZMod q}
    (heq : r₁ • g + c₁ • y = r₂ • g + c₂ • y) (hne : c₁ ≠ c₂) :
    extractDlog r₁ c₁ r₂ c₂ • g = y := by
  have hdiff : (c₁ - c₂) • y = (r₂ - r₁) • g := by
    rw [sub_smul, sub_smul]
    have h := congrArg (fun v => v - r₁ • g - c₂ • y) heq
    rw [show r₁ • g + c₁ • y - r₁ • g - c₂ • y = c₁ • y - c₂ • y by abel,
      show r₂ • g + c₂ • y - r₁ • g - c₂ • y = r₂ • g - r₁ • g by abel] at h
    exact h
  have hinv : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  calc extractDlog r₁ c₁ r₂ c₂ • g
      = (c₁ - c₂)⁻¹ • ((r₂ - r₁) • g) := by rw [extractDlog, mul_smul]
    _ = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • y) := by rw [hdiff]
    _ = ((c₁ - c₂)⁻¹ * (c₁ - c₂)) • y := by rw [smul_smul]
    _ = y := by rw [inv_mul_cancel₀ hinv, one_smul]

/-- **Parallel OR-branch special soundness:** two signatures sharing the same reconstructed
commitments `(a', b')` under `(g, pk, z)` with distinct total challenges
`sig₁.omega + sig₁.delta ≠ sig₂.omega + sig₂.delta` yield an explicit discrete logarithm of either
`pk` or `z` base `g`. -/
theorem extract_witness_of_fork {g pk z : G} {sig₁ sig₂ : Signature q}
    (hrecon : reconCommit g pk z sig₁ = reconCommit g pk z sig₂)
    (hchal : sig₁.omega + sig₁.delta ≠ sig₂.omega + sig₂.delta) :
    (sig₁.omega ≠ sig₂.omega ∧
      extractDlog sig₁.rho sig₁.omega sig₂.rho sig₂.omega • g = pk) ∨
    (sig₁.delta ≠ sig₂.delta ∧
      extractDlog sig₁.sigma sig₁.delta sig₂.sigma sig₂.delta • g = z) := by
  by_cases hω : sig₁.omega = sig₂.omega
  · right
    have hδ : sig₁.delta ≠ sig₂.delta := fun h => hchal (by rw [hω, h])
    exact ⟨hδ, extractDlog_smul_eq (congrArg CommitPair.b hrecon) hδ⟩
  · left
    exact ⟨hω, extractDlog_smul_eq (congrArg CommitPair.a hrecon) hω⟩

/-- Reprogrammed-oracle form of `extract_witness_of_fork` for two accepting signatures under
oracles `H₁, H₂` with distinct hash outputs at the shared reconstructed commitment pair. -/
theorem extract_witness_of_verify_fork {H₁ H₂ : G → G → G → M → ZMod q} {g pk z : G} {m₁ m₂ : M}
    {sig₁ sig₂ : Signature q}
    (hv₁ : verify H₁ g pk z m₁ sig₁) (hv₂ : verify H₂ g pk z m₂ sig₂)
    (hrecon : reconCommit g pk z sig₁ = reconCommit g pk z sig₂)
    (hhash : H₁ (reconCommit g pk z sig₁).a (reconCommit g pk z sig₁).b z m₁ ≠
      H₂ (reconCommit g pk z sig₁).a (reconCommit g pk z sig₁).b z m₂) :
    (sig₁.omega ≠ sig₂.omega ∧
      extractDlog sig₁.rho sig₁.omega sig₂.rho sig₂.omega • g = pk) ∨
    (sig₁.delta ≠ sig₂.delta ∧
      extractDlog sig₁.sigma sig₁.delta sig₂.sigma sig₂.delta • g = z) := by
  refine extract_witness_of_fork hrecon ?_
  rw [hv₁, hv₂, ← hrecon]
  exact hhash

/-- When `g ≠ 0` and `y = sk • g`, `extractDlog` recovers the exact secret scalar `sk`. -/
theorem extractDlog_eq_of_smul_eq {g : G} (hg : g ≠ 0) {sk r₁ c₁ r₂ c₂ : ZMod q}
    (heq : r₁ • g + c₁ • (sk • g) = r₂ • g + c₂ • (sk • g)) (hne : c₁ ≠ c₂) :
    extractDlog r₁ c₁ r₂ c₂ = sk :=
  smul_left_injective (ZMod q) hg (extractDlog_smul_eq heq hne)

end SpecialSoundness

end Cslib.Crypto.Protocols.PartiallyBlindSig
