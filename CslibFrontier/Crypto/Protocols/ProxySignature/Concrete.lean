/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ProxySignature
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support

/-!
# Algebraic Games, Supplied-Fork Conditional Transfers, and Exact Witnesses for Proxy Signatures

Original algebraic `Game.SuccWithin` exercises, supplied-fork conditional transfers, and exact
probability-`1` structural witnesses over the fixed-group two-Schnorr key-addition variant in
`Cslib.Crypto.Protocols.ProxySignature` (inspired by Kim–Park–Won ICICS 1997 and
Mambo–Usuda–Okamoto ACM CCS 1996, with `pkP` bound inside `Hw w pkP commitK`).

## Scope and relation to existing definitions and literature

* **Existing algebraic core:** `Cslib.Crypto.Protocols.ProxySignature` supplies honest
  verification, conditional cross-proxy hijack rejection (`verifyDelegation_hijack_eq_false`,
  `verifyProxySig_hijack_eq_false`), and two-fork algebraic extractors
  (`extractOriginalSk_of_delegation_fork`, `extractProxySk_of_sig_fork`). The `0`-error games and
  pointwise probability inequalities below lift those exact algebraic facts into `Game.SuccWithin`.
* **Local typed discrete-log game vs. `PrimeOrderGroupFamily.discreteLogGame`:**
  `dlogRecoveryGame` operates on typed elements of `(S n).G` under an arbitrary supplied secret-key
  distribution `keyDist n` and permits `(S n).g = 0` in `Setup` (checking `(S n).g ≠ 0` inside the
  win predicate), whereas `PrimeOrderGroupFamily.discreteLogGame` is the encoded, uniform
  prime-order discrete-logarithm experiment.
* **Supplied transcript pairs vs. rewinding:** unlike
  `SigmaProtocol.ForkingReduction.exists_of_mem_support_fork`, which obtains forks by rewinding an
  oracle program, `delegationForkGame` and `proxySigForkGame` take adversary-supplied transcript
  pairs (`DelegationForkTranscript`, `ProxySigForkTranscript`), and the proxy-signature game takes
  an arbitrary delegation generator `delGen`. The conditional transfers
  `succWithin_suppliedDelegationFork_of_dlog` and `succWithin_suppliedProxySigFork_of_dlog` assume
  a resource-admission premise `hwithin` for the extracted program and do **not** rewind a forger
  or prove admissibility, time bounds, or oracle-query bounds.
* **Full adaptive proxy unforgeability left open:** adaptive registration, designation, signing,
  freshness, warrant-scope enforcement, and ROM/time/query proofs for modified Triple Schnorr
  (Boldyreva–Palacio–Warinschi, ACM CCS 2003, ePrint 2003/096, Definition 3.2, Construction 6.1,
  Theorem 6.2) are left open and out of scope here.

## Main definitions

* `Cslib.Crypto.Protocols.ProxySignature.Setup`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyAuthorizedProxySig`: fixed-group setup (arbitrary
  base element `g`) and warrant-checked proxy signature verifier.
* `Cslib.Crypto.Protocols.ProxySignature.DelegationParams`,
  `Cslib.Crypto.Protocols.ProxySignature.WarrantReplayInstance`,
  `Cslib.Crypto.Protocols.ProxySignature.WarrantReplaySubmission`,
  `Cslib.Crypto.Protocols.ProxySignature.DelegationForkTranscript`,
  `Cslib.Crypto.Protocols.ProxySignature.ProxySigForkTranscript`: named records for experiment
  samplers and adversary outputs.
* `Cslib.Crypto.Protocols.ProxySignature.proxyConsistencyGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyHijackGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyHijackUnboundGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyWarrantBindGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyWarrantDropGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyAcceptGame`: paired algebraic games and acceptance
  experiment.
* `Cslib.Crypto.Protocols.ProxySignature.dlogRecoveryGame`,
  `Cslib.Crypto.Protocols.ProxySignature.delegationForkGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxySigForkGame`,
  `Cslib.Crypto.Protocols.ProxySignature.delegationForkToDlog`,
  `Cslib.Crypto.Protocols.ProxySignature.sigForkToDlog`: typed discrete-log recovery game,
  supplied-fork games, and explicit transcript extractors.
* `Cslib.Crypto.Protocols.ProxySignature.origSignerRogueAttacker`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyLeakSigner`,
  `Cslib.Crypto.Protocols.ProxySignature.warrantDropAttacker`,
  `Cslib.Crypto.Protocols.ProxySignature.delegationNoBindHijackAttacker`: explicit probability-`1`
  witnesses.

## Main results

* `Cslib.Crypto.Protocols.ProxySignature.verifyAuthorizedProxySig_sign`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyConsistency_succWithin`: honest delegation, proxy key
  derivation, and `verifyAuthorizedProxySig` consistency.
* `Cslib.Crypto.Protocols.ProxySignature.proxyHijack_succWithin`,
  `Cslib.Crypto.Protocols.ProxySignature.succProbability_proxyHijackUnbound_sameKey_eq_zero`,
  `Cslib.Crypto.Protocols.ProxySignature.not_proxyHijackUnbound_succWithin_of_admits`: paired
  cross-proxy distinct-key reuse rejection under hash separation vs. exact `= 1` hijacking when
  `Hw` collides (plus same-key rejection).
* `Cslib.Crypto.Protocols.ProxySignature.proxyWarrantBind_succWithin`,
  `Cslib.Crypto.Protocols.ProxySignature.not_proxyWarrantDrop_succWithin_of_admits`: paired
  retained-warrant replay rejection under `verifyAuthorizedProxySig` vs. exact `= 1` replay when
  the warrant-equality check is dropped.
* `Cslib.Crypto.Protocols.ProxySignature.succWithin_suppliedDelegationFork_of_dlog`,
  `Cslib.Crypto.Protocols.ProxySignature.succWithin_suppliedProxySigFork_of_dlog`: conditional
  supplied-fork transfers to `dlogRecoveryGame`.
* `Cslib.Crypto.Protocols.ProxySignature.succProbability_origSignerRogue_eq_one`,
  `Cslib.Crypto.Protocols.ProxySignature.not_proxyAccept_origLeak_succWithin_of_admits`,
  `Cslib.Crypto.Protocols.ProxySignature.succProbability_proxyLeakSigner_eq_one`,
  `Cslib.Crypto.Protocols.ProxySignature.not_proxyAccept_proxyLeak_succWithin_of_admits`: exact
  `proxyAcceptGame` acceptance witnesses for original-signer `pkP`-cancellation and leaked
  `(del, skP)` signing material.

## References

* M. Mambo, K. Usuda, and E. Okamoto, *Proxy Signatures for Delegating Signing Operation*, ACM CCS
  1996.
* S. Kim, S. Park, and D. Won, *Proxy Signatures, Revisited*, ICICS 1997.
* A. Boldyreva, A. Palacio, and B. Warinschi, *Secure Proxy Signature Schemes for Delegation of
  Signing Rights*, ACM CCS 2003 (historical context; adaptive security definition and Triple
  Schnorr construction left open).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ProxySignature

open Cslib.Probability
open scoped NNReal

/-! ### Fixed-group setup, named records, and warrant-checked verifier -/

/-- Prime-compatible fixed-group setup for warrant-based Schnorr proxy signatures. -/
structure Setup (q : ℕ) [NeZero q] where
  /-- Cyclic/module group type for commitments and keys. -/
  G : Type
  /-- Warrant type. -/
  W : Type
  /-- Message type. -/
  M : Type
  [instAddG : AddCommGroup G]
  [instModG : Module (ZMod q) G]
  [instDecG : DecidableEq G]
  [instDecW : DecidableEq W]
  /-- Base group element `g` (arbitrary in `Setup`; extraction events require `g ≠ 0`). -/
  g : G
  /-- Delegation hash `Hw w pkP commitK`. -/
  Hw : W → G → G → ZMod q
  /-- Message signing hash `Hm w commitK m sigR`. -/
  Hm : W → G → M → G → ZMod q

attribute [instance] Setup.instAddG Setup.instModG Setup.instDecG Setup.instDecW

/-- Sampled original-signer delegation parameters `(skO, pkP, warrant, nonceK)`. -/
structure DelegationParams {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Original signer's secret key. -/
  skO : ZMod q
  /-- Intended proxy signer's public key. -/
  pkP : S.G
  /-- Authorization warrant bound into the delegation. -/
  warrant : S.W
  /-- Ephemeral delegation nonce `k`. -/
  nonceK : ZMod q

/-- Sampled proxy-signature instance `(pkO, pkP, wIssued, mIssued, sig)` for paired
retained-warrant replay experiments. -/
structure WarrantReplayInstance {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Original signer's public key. -/
  pkO : S.G
  /-- Proxy signer's public key. -/
  pkP : S.G
  /-- Warrant under which `sig` was issued. -/
  wIssued : S.W
  /-- Message under which `sig` was issued. -/
  mIssued : S.M
  /-- Issued proxy signature. -/
  sig : ProxySig S.G S.W q

/-- Adversary submission `(wTarget, mStar, sigR', sigS')` in the paired retained-warrant replay
experiments. -/
structure WarrantReplaySubmission {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Target expected warrant claimed by the adversary. -/
  wTarget : S.W
  /-- Message submitted for verification. -/
  mStar : S.M
  /-- Submitted ephemeral signing commitment. -/
  sigR' : S.G
  /-- Submitted Schnorr signing response. -/
  sigS' : ZMod q

/-- Two delegation transcripts `(c₁, del₁)` and `(c₂, del₂)` supplied together by a delegation-fork
adversary. -/
structure DelegationForkTranscript {q : ℕ} [NeZero q] (S : Setup q) where
  /-- First explicit delegation challenge. -/
  c₁ : ZMod q
  /-- First delegation transcript. -/
  del₁ : Delegation S.G S.W q
  /-- Second explicit delegation challenge. -/
  c₂ : ZMod q
  /-- Second delegation transcript. -/
  del₂ : Delegation S.G S.W q

/-- Two proxy-signature transcripts `(e₁, sig₁)` and `(e₂, sig₂)` supplied together by a
proxy-signature fork adversary. -/
structure ProxySigForkTranscript {q : ℕ} [NeZero q] (S : Setup q) where
  /-- First explicit signing challenge. -/
  e₁ : ZMod q
  /-- First proxy signature transcript. -/
  sig₁ : ProxySig S.G S.W q
  /-- Second explicit signing challenge. -/
  e₂ : ZMod q
  /-- Second proxy signature transcript. -/
  sig₂ : ProxySig S.G S.W q

/-- Warrant-checked proxy signature verifier requiring `sig.warrant = wExpected` in addition to
`verifyProxySig`. -/
noncomputable def verifyAuthorizedProxySig {q : ℕ} [NeZero q] (S : Setup q)
    (pkO pkP : S.G) (wExpected : S.W) (m : S.M) (sig : ProxySig S.G S.W q) : Bool :=
  decide (sig.warrant = wExpected) && verifyProxySig S.g S.Hw S.Hm pkO pkP m sig

/-- Honest `delegate`, `deriveProxySk`, and `sign` pass `verifyAuthorizedProxySig` whenever
`pkP = skP • S.g` and `pkO = skO • S.g`. -/
theorem verifyAuthorizedProxySig_sign {q : ℕ} [NeZero q] (S : Setup q)
    {pkO pkP : S.G} {skO skP : ZMod q} (hpkO : pkO = skO • S.g) (hpkP : pkP = skP • S.g)
    (w : S.W) (k : ZMod q) (m : S.M) (r : ZMod q) :
    let del := delegate S.g S.Hw skO w pkP k
    verifyAuthorizedProxySig S pkO pkP w m
      (sign S.g S.Hm (deriveProxySk skP del) del m r) = true := by
  dsimp only
  have hdel := verifyDelegation_delegate S.g S.Hw hpkO w pkP k
  have hsig := verifyProxySig_sign S.g S.Hw S.Hm hpkP hdel m r
  rw [verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, hsig⟩

/-! ### Private constant-bind helper -/

private theorem bind_eval_eq_pure {α β : Type} (d : PMF α) (c : α → ProbComp β)
    (p : α → β → Bool) (b : Bool)
    (h : ∀ a ∈ d.support, ∀ x ∈ (ProbComp.eval (c a)).support, p a x = b) :
    (d.bind fun a => ProbComp.eval (do let x ← c a; return p a x)) = PMF.pure b := by
  refine PMF.bind_eq_pure_of_forall_mem_support fun a ha => ?_
  rw [ProbComp.eval_bind]
  exact PMF.bind_eq_pure_of_forall_mem_support fun x hx => by
    simp [ProbComp.eval_pure, h a ha x hx]

/-! ### Concrete consistency, cross-proxy hijack resistance, and retained-warrant replay -/

/-- Adversary family choosing `(w, k, m, r)` given public keys `(pkO, pkP)`. -/
abbrev ConsistencyAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → (S n).G → ProbComp ((S n).W × ZMod (q n) × (S n).M × ZMod (q n))

/-- Concrete consistency-failure game: adversary wins iff honest `delegate`, `deriveProxySk`, or
`sign` fails delegation verification, proxy key consistency, or `verifyAuthorizedProxySig`. -/
noncomputable def proxyConsistencyGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n) × ZMod (q n)))
    (A : ConsistencyAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun keys =>
    ProbComp.eval do
      let (w, k, m, r) ← A n (keys.1 • (S n).g) (keys.2 • (S n).g)
      let del := delegate (S n).g (S n).Hw keys.1 w (keys.2 • (S n).g) k
      let skProxy := deriveProxySk keys.2 del
      let sig := sign (S n).g (S n).Hm skProxy del m r
      return decide
        (verifyDelegation (S n).g (S n).Hw (keys.1 • (S n).g) (keys.2 • (S n).g) del = false ∨
          skProxy • (S n).g ≠
            proxyPubKey (S n).Hw (keys.1 • (S n).g) (keys.2 • (S n).g) w del.commitK ∨
          verifyAuthorizedProxySig (S n) (keys.1 • (S n).g) (keys.2 • (S n).g) w m sig = false)

/-- Exact `0`-error concrete proxy key-derivation and signing consistency (`Game.SuccWithin`) over
arbitrary resource predicates `Within`. -/
theorem proxyConsistency_succWithin {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n) × ZMod (q n)))
    {Resource : Type*} (Within : ℕ → Resource → ConsistencyAdversary S → Prop) :
    Game.SuccWithin (proxyConsistencyGame S keyDist) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : proxyConsistencyGame S keyDist A n = PMF.pure false := by
    refine bind_eval_eq_pure (keyDist n)
      (fun keys => A n (keys.1 • (S n).g) (keys.2 • (S n).g)) _ false
      fun keys _ ⟨w, k, m, r⟩ _ => ?_
    rw [decide_eq_false_iff_not]
    have hdel := verifyDelegation_delegate (S n).g (S n).Hw
      (rfl : keys.1 • (S n).g = keys.1 • (S n).g) w (keys.2 • (S n).g) k
    have hkey := deriveProxySk_smul_eq_proxyPubKey
      (rfl : keys.2 • (S n).g = keys.2 • (S n).g) hdel
    have hsig := verifyAuthorizedProxySig_sign (S n)
      (rfl : keys.1 • (S n).g = keys.1 • (S n).g) (rfl : keys.2 • (S n).g = keys.2 • (S n).g)
      w k m r
    push Not
    exact ⟨by simp [hdel], hkey, by simp [hsig]⟩
  simp [hpure, Game.succProbability]

/-- Eavesdropper family attempting to reuse an honest delegation `del` bound to `pkP` under a
target key pair `(skE, skE • g)`. -/
abbrev HijackAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → (S n).G → Delegation (S n).G (S n).W (q n) →
    ProbComp (ZMod (q n) × (S n).M × ZMod (q n))

/-- Concrete cross-proxy fixed-delegation reuse game under delegation-hash separation: given
`(pkO, pkP, del)` from `paramDist n`, adversary outputs `(skE, m, r)` and wins iff `pkO ≠ 0`,
`pkE := skE • g ≠ pkP`, `Hw del.warrant pkE del.commitK ≠ Hw del.warrant pkP del.commitK`, and
either `verifyDelegation` accepts under `pkE` or naive signing with `deriveProxySk skE del` passes
`verifyProxySig` with `Hm ≠ 0`. -/
noncomputable def proxyHijackGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (A : HijackAdversary S) (n : ℕ) : Game :=
  (paramDist n).bind fun p =>
    let pkO := p.skO • (S n).g
    let del := delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK
    ProbComp.eval do
      let (skE, m, r) ← A n pkO p.pkP del
      let pkE := skE • (S n).g
      return decide
        ((S n).Hw del.warrant pkE del.commitK ≠ (S n).Hw del.warrant p.pkP del.commitK ∧
          pkO ≠ 0 ∧ pkE ≠ p.pkP ∧
          (verifyDelegation (S n).g (S n).Hw pkO pkE del = true ∨
            ((S n).Hm del.warrant del.commitK m (r • (S n).g) ≠ 0 ∧
              verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkE m
                (sign (S n).g (S n).Hm (deriveProxySk skE del) del m r) = true)))

/-- Exact `0`-error rejection (`Game.SuccWithin`, `[Fact (q n).Prime]`) of reusing a fixed honest
delegation under a distinct target key `pkE ≠ pkP` when `pkO ≠ 0`, the delegation hashes
`Hw del.warrant pkE del.commitK` and `Hw del.warrant pkP del.commitK` differ, and the signature
branch has `Hm ≠ 0`. -/
theorem proxyHijack_succWithin {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    {Resource : Type*} (Within : ℕ → Resource → HijackAdversary S → Prop) :
    Game.SuccWithin (proxyHijackGame S paramDist) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : proxyHijackGame S paramDist A n = PMF.pure false := by
    refine bind_eval_eq_pure (paramDist n)
      (fun p => A n (p.skO • (S n).g) p.pkP
        (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK))
      _ false fun p _ ⟨skE, m, r⟩ _ => ?_
    rw [decide_eq_false_iff_not]
    rintro ⟨hhash, hpkO, _, hwin⟩
    have hdel : verifyDelegation (S n).g (S n).Hw (p.skO • (S n).g) p.pkP
        (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK) = true :=
      verifyDelegation_delegate (S n).g (S n).Hw rfl p.warrant p.pkP p.nonceK
    rcases hwin with hvd | ⟨hm, hvs⟩
    · have hfalse := verifyDelegation_hijack_eq_false hpkO hdel hhash
      exact Bool.false_ne_true.symm (hvd.symm.trans hfalse)
    · have hfalse := verifyProxySig_hijack_eq_false hpkO rfl hdel hhash m r hm
      exact Bool.false_ne_true.symm (hvs.symm.trans hfalse)
  simp [hpure, Game.succProbability]

/-- Adversary family attempting to replay an issued `ProxySig` (retaining `inst.sig.warrant`) under
a different expected warrant `sub.wTarget ≠ inst.wIssued`. -/
abbrev WarrantReuseAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, WarrantReplayInstance (S n) → ProbComp (WarrantReplaySubmission (S n))

/-- Retained-warrant replay rejection game: given `inst ← instDist n`, adversary outputs
`sub : WarrantReplaySubmission (S n)`, retains `inst.sig.warrant`, and wins iff
`inst.sig.warrant = inst.wIssued`, `sub.wTarget ≠ inst.wIssued`, and `verifyAuthorizedProxySig`
accepts under `sub.wTarget`. Paired with `proxyWarrantDropGame` on the same sampler and adversary
inputs, differing only in the `sig.warrant = sub.wTarget` equality check. -/
noncomputable def proxyWarrantBindGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    (A : WarrantReuseAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    ProbComp.eval do
      let sub ← A n inst
      let replayed : ProxySig (S n).G (S n).W (q n) :=
        ⟨inst.sig.warrant, inst.sig.commitK, sub.sigR', sub.sigS'⟩
      return decide
        (inst.sig.warrant = inst.wIssued ∧ sub.wTarget ≠ inst.wIssued ∧
          verifyAuthorizedProxySig (S n) inst.pkO inst.pkP sub.wTarget sub.mStar replayed = true)

/-- Exact `0`-error **retained-warrant replay rejection** (`Game.SuccWithin`) over arbitrary
resource predicates `Within`: when the adversary must retain `inst.sig.warrant` and choose a
different expected warrant `sub.wTarget ≠ inst.wIssued`, `verifyAuthorizedProxySig` always
rejects. -/
theorem proxyWarrantBind_succWithin {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    {Resource : Type*} (Within : ℕ → Resource → WarrantReuseAdversary S → Prop) :
    Game.SuccWithin (proxyWarrantBindGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : proxyWarrantBindGame S instDist A n = PMF.pure false := by
    refine bind_eval_eq_pure (instDist n) (fun inst => A n inst) _ false fun inst _ sub _ => ?_
    rw [decide_eq_false_iff_not]
    rintro ⟨hw, hne, hauth⟩
    simp only [verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq] at hauth
    exact hne (hauth.1.symm.trans hw)
  simp [hpure, Game.succProbability]

/-! ### Supplied-fork conditional transfers (`Game.SuccWithin.of_reduction`) -/

/-- Typed discrete-log secret-recovery adversary receiving security parameter `n` and public key
`pk : (S n).G` (with base element `(S n).g` fixed by `S`). -/
abbrev DlogRecoveryAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → ProbComp (ZMod (q n))

/-- Local typed-group discrete-log secret-recovery game for `sk ← keyDist n`. Unlike
`PrimeOrderGroupFamily.discreteLogGame` (which operates on encoded uniform prime-order groups),
this game takes typed elements of `(S n).G`, allows an arbitrary supplied key distribution
`keyDist n`, permits `(S n).g = 0` in `Setup`, and checks `(S n).g ≠ 0 ∧ sk' = sk`. -/
noncomputable def dlogRecoveryGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (B : DlogRecoveryAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    ProbComp.eval do
      let sk' ← B n (sk • (S n).g)
      return decide ((S n).g ≠ 0 ∧ sk' = sk)

/-- Supplied-fork proxy-signature adversary receiving `(pkO, pkP, del)` and outputting two explicit
challenges and proxy-signature transcripts in a `ProxySigForkTranscript`. -/
abbrev ProxySigForkAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → (S n).G → Delegation (S n).G (S n).W (q n) →
    ProbComp (ProxySigForkTranscript (S n))

/-- Supplied-fork proxy-signature soundness game: draws `skP ← keyDist n`, obtains `(pkO, del)`
from an arbitrary supplied generator `delGen n (skP • g)`, and checks whether `A` outputs an
accepting proxy-signature fork sharing `(warrant, commitK, sigR)` with `(S n).g ≠ 0`. -/
noncomputable def proxySigForkGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp ((S n).G × Delegation (S n).G (S n).W (q n)))
    (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : ProxySigForkAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun skP =>
    let pkP := skP • (S n).g
    ProbComp.eval do
      let (pkO, del) ← delGen n pkP
      let tr ← A n pkO pkP del
      return decide
        ((S n).g ≠ 0 ∧ verifyDelegation (S n).g (S n).Hw pkO pkP del = true ∧ tr.e₁ ≠ tr.e₂ ∧
          tr.sig₁.warrant = del.warrant ∧ tr.sig₁.commitK = del.commitK ∧
          tr.sig₁.warrant = tr.sig₂.warrant ∧ tr.sig₁.commitK = tr.sig₂.commitK ∧
          tr.sig₁.sigR = tr.sig₂.sigR ∧
          verifyProxySigWith (S n).g (S n).Hw pkO pkP tr.e₁ tr.sig₁ = true ∧
          verifyProxySigWith (S n).g (S n).Hw pkO pkP tr.e₂ tr.sig₂ = true)

/-- Supplied-fork delegation adversary receiving `pkO` and outputting two explicit challenges and
delegations in a `DelegationForkTranscript`. -/
abbrev DelegationForkAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → ProbComp (DelegationForkTranscript (S n))

/-- Supplied-fork delegation soundness game for original signer key `pkO = skO • (S n).g`,
requiring `(S n).g ≠ 0` and an adversary-supplied accepting delegation fork sharing `commitK`. -/
noncomputable def delegationForkGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun skO =>
    let pkO := skO • (S n).g
    ProbComp.eval do
      let tr ← A n pkO
      return decide
        ((S n).g ≠ 0 ∧ tr.c₁ ≠ tr.c₂ ∧ tr.del₁.commitK = tr.del₂.commitK ∧
          verifyDelegationWith (S n).g pkO tr.c₁ tr.del₁ = true ∧
          verifyDelegationWith (S n).g pkO tr.c₂ tr.del₂ = true)

/-- Explicit extractor mapping a supplied delegation-fork transcript pair directly to a candidate
original-signer secret key via `extractOriginalSk` (no rewinding). -/
noncomputable def delegationForkToDlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (A : DelegationForkAdversary S) : DlogRecoveryAdversary S :=
  fun n pkO => do
    let tr ← A n pkO
    return extractOriginalSk tr.c₁ tr.c₂ tr.del₁ tr.del₂

private theorem succProbability_delegationForkGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) :
    Game.succProbability (delegationForkGame S keyDist A n) ≤
      Game.succProbability (dlogRecoveryGame S keyDist (delegationForkToDlog S A) n) := by
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support (keyDist n) true fun skO _ => ?_)
  have hrhs :
      (ProbComp.eval do
        let sk' ← delegationForkToDlog S A n (skO • (S n).g)
        return decide ((S n).g ≠ 0 ∧ sk' = skO)) =
      (ProbComp.eval (A n (skO • (S n).g))).map fun tr =>
        decide ((S n).g ≠ 0 ∧ extractOriginalSk tr.c₁ tr.c₂ tr.del₁ tr.del₂ = skO) := by
    simp [delegationForkToDlog]
  have hlhs :
      (ProbComp.eval do
        let tr ← A n (skO • (S n).g)
        return decide
          ((S n).g ≠ 0 ∧ tr.c₁ ≠ tr.c₂ ∧ tr.del₁.commitK = tr.del₂.commitK ∧
            verifyDelegationWith (S n).g (skO • (S n).g) tr.c₁ tr.del₁ = true ∧
            verifyDelegationWith (S n).g (skO • (S n).g) tr.c₂ tr.del₂ = true)) =
      (ProbComp.eval (A n (skO • (S n).g))).map fun tr =>
        decide
          ((S n).g ≠ 0 ∧ tr.c₁ ≠ tr.c₂ ∧ tr.del₁.commitK = tr.del₂.commitK ∧
            verifyDelegationWith (S n).g (skO • (S n).g) tr.c₁ tr.del₁ = true ∧
            verifyDelegationWith (S n).g (skO • (S n).g) tr.c₂ tr.del₂ = true) := by
    simp
  dsimp only
  rw [hlhs, hrhs]
  refine PMF.map_true_mono _ fun tr _ hwin => ?_
  rw [decide_eq_true_eq] at hwin ⊢
  obtain ⟨hg, hc, hk, h₁, h₂⟩ := hwin
  exact ⟨hg, extractOriginalSk_of_delegation_fork hg rfl hc hk h₁ h₂⟩

/-- Conditional supplied-fork algebraic transfer to `dlogRecoveryGame`: given a discrete-log bound
`hDlog` and a resource-admission premise `hwithin` for the direct extractor `delegationForkToDlog`,
transfers `ε n (mapRes n r)` to `delegationForkGame` via `extractOriginalSk_of_delegation_fork`.
The adversary supplies both accepting delegation transcripts and explicit challenges directly; this
theorem does not rewind a forger or prove admissibility, time bounds, or oracle-query bounds. -/
theorem succWithin_suppliedDelegationFork_of_dlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    {ResFork ResDlog : Type*}
    {WithinFork : ℕ → ResFork → DelegationForkAdversary S → Prop}
    {WithinDlog : ℕ → ResDlog → DlogRecoveryAdversary S → Prop}
    {ε : ℕ → ResDlog → ℝ≥0}
    (hDlog : Game.SuccWithin (dlogRecoveryGame S keyDist) WithinDlog ε)
    (mapRes : ℕ → ResFork → ResDlog)
    (hwithin : ∀ n r A, WithinFork n r A → WithinDlog n (mapRes n r) (delegationForkToDlog S A)) :
    Game.SuccWithin (delegationForkGame S keyDist) WithinFork
      (fun n r => ε n (mapRes n r)) := by
  have hred := Game.SuccWithin.of_reduction hDlog (delegationForkToDlog S) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ A _ => by
      simpa only [one_mul, add_zero] using succProbability_delegationForkGame_le S keyDist A n
  exact hred.mono fun _ _ => by simp

/-- Explicit extractor mapping a supplied delegation `(pkO, del)` from `delGen` and a supplied
proxy-signature fork transcript pair directly to a candidate proxy-signer secret key via
`extractProxySignerSk` (no rewinding). -/
noncomputable def sigForkToDlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp ((S n).G × Delegation (S n).G (S n).W (q n)))
    (A : ProxySigForkAdversary S) : DlogRecoveryAdversary S :=
  fun n pkP => do
    let (pkO, del) ← delGen n pkP
    let tr ← A n pkO pkP del
    return extractProxySignerSk del.respSigma tr.e₁ tr.e₂ tr.sig₁ tr.sig₂

private theorem succProbability_proxySigForkGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp ((S n).G × Delegation (S n).G (S n).W (q n)))
    (keyDist : ∀ n, PMF (ZMod (q n))) (A : ProxySigForkAdversary S) (n : ℕ) :
    Game.succProbability (proxySigForkGame S delGen keyDist A n) ≤
      Game.succProbability (dlogRecoveryGame S keyDist (sigForkToDlog S delGen A) n) := by
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support (keyDist n) true fun skP _ => ?_)
  have hrhs :
      (ProbComp.eval do
        let sk' ← sigForkToDlog S delGen A n (skP • (S n).g)
        return decide ((S n).g ≠ 0 ∧ sk' = skP)) =
      (ProbComp.eval (delGen n (skP • (S n).g))).bind fun pair =>
        (ProbComp.eval (A n pair.1 (skP • (S n).g) pair.2)).map fun tr =>
          decide ((S n).g ≠ 0 ∧
            extractProxySignerSk pair.2.respSigma tr.e₁ tr.e₂ tr.sig₁ tr.sig₂ = skP) := by
    simp [sigForkToDlog, ProbComp.eval_bind]
  have hlhs :
      (ProbComp.eval do
        let (pkO, del) ← delGen n (skP • (S n).g)
        let tr ← A n pkO (skP • (S n).g) del
        return decide
          ((S n).g ≠ 0 ∧ verifyDelegation (S n).g (S n).Hw pkO (skP • (S n).g) del = true ∧
            tr.e₁ ≠ tr.e₂ ∧ tr.sig₁.warrant = del.warrant ∧ tr.sig₁.commitK = del.commitK ∧
            tr.sig₁.warrant = tr.sig₂.warrant ∧ tr.sig₁.commitK = tr.sig₂.commitK ∧
            tr.sig₁.sigR = tr.sig₂.sigR ∧
            verifyProxySigWith (S n).g (S n).Hw pkO (skP • (S n).g) tr.e₁ tr.sig₁ = true ∧
            verifyProxySigWith (S n).g (S n).Hw pkO (skP • (S n).g) tr.e₂ tr.sig₂ = true)) =
      (ProbComp.eval (delGen n (skP • (S n).g))).bind fun pair =>
        (ProbComp.eval (A n pair.1 (skP • (S n).g) pair.2)).map fun tr =>
          decide
            ((S n).g ≠ 0 ∧ verifyDelegation (S n).g (S n).Hw pair.1 (skP • (S n).g) pair.2 = true ∧
              tr.e₁ ≠ tr.e₂ ∧ tr.sig₁.warrant = pair.2.warrant ∧
              tr.sig₁.commitK = pair.2.commitK ∧ tr.sig₁.warrant = tr.sig₂.warrant ∧
              tr.sig₁.commitK = tr.sig₂.commitK ∧ tr.sig₁.sigR = tr.sig₂.sigR ∧
              verifyProxySigWith (S n).g (S n).Hw pair.1 (skP • (S n).g) tr.e₁ tr.sig₁ = true ∧
              verifyProxySigWith (S n).g (S n).Hw pair.1 (skP • (S n).g) tr.e₂ tr.sig₂ = true) := by
    simp [ProbComp.eval_bind]
  dsimp only
  rw [hlhs, hrhs]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨pkO, del⟩ _ =>
    PMF.map_true_mono _ fun tr _ hwin => ?_
  rw [decide_eq_true_eq] at hwin ⊢
  obtain ⟨hg, hdel, he, hdw, hdk, hw, hk, hr, h₁, h₂⟩ := hwin
  exact ⟨hg, (extractProxySk_of_sig_fork hg rfl hdel he hdw hdk hw hk hr h₁ h₂).2⟩

/-- Conditional supplied-fork algebraic transfer to `dlogRecoveryGame`: given a discrete-log bound
`hDlog` and a resource-admission premise `hwithin` for the direct extractor `sigForkToDlog`,
transfers `ε n (mapRes n r)` to `proxySigForkGame` via `extractProxySk_of_sig_fork`. The adversary
supplies both accepting proxy-signature transcripts and explicit challenges directly (receiving a
delegation from an arbitrary supplied `delGen`); this theorem does not rewind a forger or prove
admissibility, time bounds, or oracle-query bounds. -/
theorem succWithin_suppliedProxySigFork_of_dlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp ((S n).G × Delegation (S n).G (S n).W (q n)))
    (keyDist : ∀ n, PMF (ZMod (q n)))
    {ResFork ResDlog : Type*}
    {WithinFork : ℕ → ResFork → ProxySigForkAdversary S → Prop}
    {WithinDlog : ℕ → ResDlog → DlogRecoveryAdversary S → Prop}
    {ε : ℕ → ResDlog → ℝ≥0}
    (hDlog : Game.SuccWithin (dlogRecoveryGame S keyDist) WithinDlog ε)
    (mapRes : ℕ → ResFork → ResDlog)
    (hwithin : ∀ n r A, WithinFork n r A → WithinDlog n (mapRes n r) (sigForkToDlog S delGen A)) :
    Game.SuccWithin (proxySigForkGame S delGen keyDist) WithinFork
      (fun n r => ε n (mapRes n r)) := by
  have hred := Game.SuccWithin.of_reduction hDlog (sigForkToDlog S delGen) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ A _ => by
      simpa only [one_mul, add_zero] using
        succProbability_proxySigForkGame_le S delGen keyDist A n
  exact hred.mono fun _ _ => by simp

/-! ### Exact `= 1` acceptance witnesses and paired dropped-check breaks -/

/-- Acceptance adversary receiving public keys `(pkO, pkP)` and auxiliary material `τ`, and
outputting a claimed `(w, m, sig)` tuple. -/
abbrev ProxyAcceptAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (Aux : ℕ → Type) : Type :=
  ∀ n, (S n).G → (S n).G → Aux n → ProbComp ((S n).W × (S n).M × ProxySig (S n).G (S n).W (q n))

/-- Proxy-signature acceptance experiment under `verifyAuthorizedProxySig`: the adversary receives
`(pkO, pkP, aux)` from `instDist n`, chooses `(w, m, sig)`, and wins iff
`verifyAuthorizedProxySig (S n) pkO pkP w m sig = true`. This experiment tests signature acceptance
only (it enforces no challenger-chosen warrant or freshness/non-query condition). -/
noncomputable def proxyAcceptGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (Aux : ℕ → Type)
    (instDist : ∀ n, PMF ((S n).G × (S n).G × Aux n))
    (A : ProxyAcceptAdversary S Aux) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (pkO, pkP, aux) := inst
    ProbComp.eval do
      let (w, m, sig) ← A n pkO pkP aux
      return decide (verifyAuthorizedProxySig (S n) pkO pkP w m sig = true)

/-- Dishonest original-signer `pkP`-cancellation attacker (without `skP`): given `skO` (`pkO =
skO • g`), sets `commitK := k • g - pkP` and `skForge := k + Hw w pkP commitK * skO`, producing an
accepting `ProxySig` under `verifyAuthorizedProxySig` for any chosen `(w, m)`. -/
def origSignerRogueAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n)) :
    ProxyAcceptAdversary S (fun n => ZMod (q n)) :=
  fun n _ pkP skO =>
    let w := wChoice n
    let m := mChoice n
    let commitK := kChoice n • (S n).g - pkP
    let skForge := kChoice n + (S n).Hw w pkP commitK * skO
    let sigR := rChoice n • (S n).g
    let sigS := rChoice n + (S n).Hm w commitK m sigR * skForge
    pure (w, m, ⟨w, commitK, sigR, sigS⟩)

private theorem verify_origSignerRogueAttacker {q : ℕ} [NeZero q] (S : Setup q)
    {pkO pkP : S.G} {skO : ZMod q} (hpkO : pkO = skO • S.g) (w : S.W) (m : S.M)
    (k r : ZMod q) :
    let commitK := k • S.g - pkP
    let skForge := k + S.Hw w pkP commitK * skO
    let sigR := r • S.g
    let sigS := r + S.Hm w commitK m sigR * skForge
    verifyAuthorizedProxySig S pkO pkP w m ⟨w, commitK, sigR, sigS⟩ = true := by
  dsimp only
  have hkey : (k + S.Hw w pkP (k • S.g - pkP) * skO) • S.g =
      proxyPubKey S.Hw pkO pkP w (k • S.g - pkP) := by
    simp only [proxyPubKey, add_smul, mul_smul, hpkO]
    abel
  have hsig : verifyProxySig S.g S.Hw S.Hm pkO pkP m
      ⟨w, k • S.g - pkP, r • S.g,
        r + S.Hm w (k • S.g - pkP) m (r • S.g) *
          (k + S.Hw w pkP (k • S.g - pkP) * skO)⟩ = true := by
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod q)) S.g).Accepts
      (proxyPubKey S.Hw pkO pkP w (k • S.g - pkP)) (r • S.g)
      (S.Hm w (k • S.g - pkP) m (r • S.g))
      (r + S.Hm w (k • S.g - pkP) m (r • S.g) * (k + S.Hw w pkP (k • S.g - pkP) * skO))
    rw [SigmaProtocol.schnorr_accepts_iff]
    simp only [Function.Embedding.refl_apply, add_smul, mul_smul, hkey]
  rw [verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, hsig⟩

/-- `origSignerRogueAttacker` achieves exact probability `1` in `proxyAcceptGame` over any
`instDist` supported on valid original-signer keys `pkO = skO • g`, demonstrating the absence of
proxy protection against a rogue original signer (who can produce accepting signatures for arbitrary
`(w, m)` without `skP`). -/
theorem succProbability_origSignerRogue_eq_one {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF ((S n).G × (S n).G × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, _, skO) := inst
      pkO = skO • (S n).g)
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n)) (n : ℕ) :
    Game.succProbability (proxyAcceptGame S (fun n => ZMod (q n)) instDist
      (origSignerRogueAttacker S wChoice mChoice kChoice rChoice) n) = 1 := by
  have hpure : proxyAcceptGame S (fun n => ZMod (q n)) instDist
      (origSignerRogueAttacker S wChoice mChoice kChoice rChoice) n = PMF.pure true := by
    refine bind_eval_eq_pure (instDist n)
      (fun inst => origSignerRogueAttacker S wChoice mChoice kChoice rChoice n
        inst.1 inst.2.1 inst.2.2)
      _ true fun inst hmem res hres => ?_
    simp only [origSignerRogueAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    exact decide_eq_true (verify_origSignerRogueAttacker (S n) (hsupp n inst hmem) _ _ _ _)
  simp [hpure, Game.succProbability]

/-- Any resource predicate `Within` admitting `origSignerRogueAttacker` refutes sub-`1`
`Game.SuccWithin` in `proxyAcceptGame` against a rogue or key-leaked original signer. -/
theorem not_proxyAccept_origLeak_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF ((S n).G × (S n).G × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, _, skO) := inst
      pkO = skO • (S n).g)
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n))
    {Resource : Type*}
    (Within : ℕ → Resource → ProxyAcceptAdversary S (fun n => ZMod (q n)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (origSignerRogueAttacker S wChoice mChoice kChoice rChoice))
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyAcceptGame S (fun n => ZMod (q n)) instDist) Within ε := by
  intro hsucc
  have heq := succProbability_origSignerRogue_eq_one S instDist hsupp wChoice mChoice kChoice
    rChoice n
  have hle := hsucc n r (origSignerRogueAttacker S wChoice mChoice kChoice rChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Leaked proxy-material signer: given valid delegation `del` and proxy secret key `skP`, signs
a chosen message `m` under `del.warrant` via `deriveProxySk` and `sign`. -/
def proxyLeakSigner {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) :
    ProxyAcceptAdversary S (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) :=
  fun n _ _ aux =>
    pure (aux.1.warrant, mChoice n,
      sign (S n).g (S n).Hm (deriveProxySk aux.2 aux.1) aux.1 (mChoice n) (rChoice n))

/-- `proxyLeakSigner` achieves exact probability `1` in `proxyAcceptGame` when `(del, skP)`
satisfies `verifyDelegation` for `pkP = skP • g`, recording that holding both `del` and `skP`
suffices to produce accepting signatures under `del.warrant` (without claiming a fresh-message or
warrant-scope violation). -/
theorem succProbability_proxyLeakSigner_eq_one {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × Delegation (S n).G (S n).W (q n) × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, pkP, del, skP) := inst
      pkP = skP • (S n).g ∧ verifyDelegation (S n).g (S n).Hw pkO pkP del = true)
    (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) (n : ℕ) :
    Game.succProbability (proxyAcceptGame S
      (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) instDist
      (proxyLeakSigner S mChoice rChoice) n) = 1 := by
  have hpure : proxyAcceptGame S
      (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) instDist
      (proxyLeakSigner S mChoice rChoice) n = PMF.pure true := by
    refine bind_eval_eq_pure (instDist n)
      (fun inst => proxyLeakSigner S mChoice rChoice n inst.1 inst.2.1 inst.2.2)
      _ true fun inst hmem res hres => ?_
    simp only [proxyLeakSigner, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    obtain ⟨hpkP, hdel⟩ := hsupp n inst hmem
    have hsig := verifyProxySig_sign (S n).g (S n).Hw (S n).Hm hpkP hdel (mChoice n) (rChoice n)
    rw [decide_eq_true_eq, verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, hsig⟩
  simp [hpure, Game.succProbability]

/-- Any resource predicate `Within` admitting `proxyLeakSigner` refutes sub-`1` `Game.SuccWithin`
in `proxyAcceptGame` when both `(del, skP)` are exposed. -/
theorem not_proxyAccept_proxyLeak_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × Delegation (S n).G (S n).W (q n) × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, pkP, del, skP) := inst
      pkP = skP • (S n).g ∧ verifyDelegation (S n).g (S n).Hw pkO pkP del = true)
    (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n))
    {Resource : Type*}
    (Within : ℕ → Resource →
      ProxyAcceptAdversary S (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (proxyLeakSigner S mChoice rChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyAcceptGame S
      (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) instDist) Within ε := by
  intro hsucc
  have heq := succProbability_proxyLeakSigner_eq_one S instDist hsupp mChoice rChoice n
  have hle := hsucc n r (proxyLeakSigner S mChoice rChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Paired unchecked-warrant replay game: identical to `proxyWarrantBindGame` (same `instDist`,
same adversary inputs `A n inst`, and same expected warrant `sub.wTarget`), except that the
verifier drops the `sig.warrant = sub.wTarget` check and runs bare `verifyProxySig`. -/
noncomputable def proxyWarrantDropGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    (A : WarrantReuseAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    ProbComp.eval do
      let sub ← A n inst
      let replayed : ProxySig (S n).G (S n).W (q n) :=
        ⟨inst.sig.warrant, inst.sig.commitK, sub.sigR', sub.sigS'⟩
      return decide
        (inst.sig.warrant = inst.wIssued ∧ sub.wTarget ≠ inst.wIssued ∧
          verifyProxySig (S n).g (S n).Hw (S n).Hm inst.pkO inst.pkP sub.mStar replayed = true)

/-- Explicit retained-warrant replay attacker that replays the issued signature `(inst.sig)` on
the issued message `inst.mIssued` while claiming a different expected warrant `wTargetChoice n`. -/
def warrantDropAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (wTargetChoice : ∀ n, (S n).W) : WarrantReuseAdversary S :=
  fun n inst => pure ⟨wTargetChoice n, inst.mIssued, inst.sig.sigR, inst.sig.sigS⟩

/-- Dropping the warrant equality check lets `warrantDropAttacker` succeed with probability `1`
on the exact same sampler and adversary inputs rejected by `proxyWarrantBind_succWithin`, refuting
sub-`1` `Game.SuccWithin` over arbitrary admitting `{Within}`. -/
theorem not_proxyWarrantDrop_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    (wTargetChoice : ∀ n, (S n).W)
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      inst.sig.warrant = inst.wIssued ∧ wTargetChoice n ≠ inst.wIssued ∧
        verifyProxySig (S n).g (S n).Hw (S n).Hm inst.pkO inst.pkP inst.mIssued inst.sig = true)
    {Resource : Type*} (Within : ℕ → Resource → WarrantReuseAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (warrantDropAttacker S wTargetChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyWarrantDropGame S instDist) Within ε := by
  intro hsucc
  have hpure : proxyWarrantDropGame S instDist (warrantDropAttacker S wTargetChoice) n =
      PMF.pure true := by
    refine bind_eval_eq_pure (instDist n) (fun inst => warrantDropAttacker S wTargetChoice n inst)
      _ true fun inst hmem sub hsub => ?_
    simp only [warrantDropAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsub
    subst hsub
    obtain ⟨hw, hne, hsig⟩ := hsupp n inst hmem
    exact decide_eq_true ⟨hw, hne, hsig⟩
  have heq : Game.succProbability
      (proxyWarrantDropGame S instDist (warrantDropAttacker S wTargetChoice) n) = 1 := by
    simp [hpure, Game.succProbability]
  have hle := hsucc n r (warrantDropAttacker S wTargetChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Cross-proxy hijacking attacker when `Hw` fails to bind `pkP`: submits a distinct target secret
`skEChoice n` together with `(mChoice n, rChoice n)`. -/
def delegationNoBindHijackAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (skEChoice : ∀ n, ZMod (q n)) (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) :
    HijackAdversary S :=
  fun n _ _ _ => pure (skEChoice n, mChoice n, rChoice n)

/-- Paired cross-proxy fixed-delegation reuse game without the `Hw pkE ≠ Hw pkP` hash-separation
condition: uses the exact same cross-proxy reuse event (requiring `pkO ≠ 0`, distinct target key
`skE • g ≠ pkP`, and either `verifyDelegation` or `Hm ≠ 0 ∧ verifyProxySig`) as `proxyHijackGame`,
isolating the effect of dropping delegation-hash binding on `pkP`. -/
noncomputable def proxyHijackUnboundGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (A : HijackAdversary S) (n : ℕ) : Game :=
  (paramDist n).bind fun p =>
    let pkO := p.skO • (S n).g
    let del := delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK
    ProbComp.eval do
      let (skE, m, r) ← A n pkO p.pkP del
      let pkE := skE • (S n).g
      return decide
        (pkO ≠ 0 ∧ pkE ≠ p.pkP ∧
          (verifyDelegation (S n).g (S n).Hw pkO pkE del = true ∨
            ((S n).Hm del.warrant del.commitK m (r • (S n).g) ≠ 0 ∧
              verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkE m
                (sign (S n).g (S n).Hm (deriveProxySk skE del) del m r) = true)))

/-- Any adversary submitting the original proxy's own key (`skE • g = pkP`) loses
`proxyHijackUnboundGame` with probability `0`, because the cross-proxy event requires a distinct
target key `skE • g ≠ pkP`. -/
theorem succProbability_proxyHijackUnbound_sameKey_eq_zero {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (A : HijackAdversary S) (n : ℕ)
    (hsame : ∀ p ∈ (paramDist n).support,
      ∀ out ∈ (ProbComp.eval (A n (p.skO • (S n).g) p.pkP
        (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK))).support,
      out.1 • (S n).g = p.pkP) :
    Game.succProbability (proxyHijackUnboundGame S paramDist A n) = 0 := by
  have hpure : proxyHijackUnboundGame S paramDist A n = PMF.pure false := by
    refine bind_eval_eq_pure (paramDist n)
      (fun p => A n (p.skO • (S n).g) p.pkP
        (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK))
      _ false fun p hmem ⟨skE, m, r⟩ hout => ?_
    rw [decide_eq_false_iff_not]
    rintro ⟨_, hne, _⟩
    exact hne (hsame p hmem ⟨skE, m, r⟩ hout)
  simp [hpure, Game.succProbability]

/-- When `pkO ≠ 0`, `skEChoice n • g ≠ pkP`, and `Hw` collides on `(skEChoice n • g, pkP)`,
`delegationNoBindHijackAttacker` wins `proxyHijackUnboundGame` with probability `1` (satisfying
`verifyDelegation` under the distinct key `skEChoice n • g`), refuting sub-`1` `Game.SuccWithin`
over arbitrary admitting `{Within}`. -/
theorem not_proxyHijackUnbound_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (skEChoice : ∀ n, ZMod (q n)) (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n))
    (hsupp : ∀ n p, p ∈ (paramDist n).support →
      p.skO • (S n).g ≠ 0 ∧ skEChoice n • (S n).g ≠ p.pkP ∧
        (S n).Hw p.warrant (skEChoice n • (S n).g) (p.nonceK • (S n).g) =
          (S n).Hw p.warrant p.pkP (p.nonceK • (S n).g))
    {Resource : Type*} (Within : ℕ → Resource → HijackAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (delegationNoBindHijackAttacker S skEChoice mChoice rChoice))
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyHijackUnboundGame S paramDist) Within ε := by
  intro hsucc
  have hpure : proxyHijackUnboundGame S paramDist
      (delegationNoBindHijackAttacker S skEChoice mChoice rChoice) n = PMF.pure true := by
    refine bind_eval_eq_pure (paramDist n)
      (fun p => delegationNoBindHijackAttacker S skEChoice mChoice rChoice n (p.skO • (S n).g)
        p.pkP (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK))
      _ true fun p hmem res hres => ?_
    simp only [delegationNoBindHijackAttacker, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    obtain ⟨hpkO, hne, hcoll⟩ := hsupp n p hmem
    have hdel : verifyDelegation (S n).g (S n).Hw (p.skO • (S n).g) (skEChoice n • (S n).g)
        (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK) = true := by
      have hbase := verifyDelegation_delegate (S n).g (S n).Hw
        (rfl : p.skO • (S n).g = p.skO • (S n).g) p.warrant p.pkP p.nonceK
      simpa only [verifyDelegation, delegate, hcoll] using hbase
    exact decide_eq_true ⟨hpkO, hne, Or.inl hdel⟩
  have heq : Game.succProbability (proxyHijackUnboundGame S paramDist
      (delegationNoBindHijackAttacker S skEChoice mChoice rChoice) n) = 1 := by
    simp [hpure, Game.succProbability]
  have hle := hsucc n r (delegationNoBindHijackAttacker S skEChoice mChoice rChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

end Cslib.Crypto.Protocols.ProxySignature
