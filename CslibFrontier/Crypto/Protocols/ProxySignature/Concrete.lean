/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ProxySignature
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Security Games, Two-Fork Extraction Bounds, and Sharpness Attacks for Proxy Signatures

Packages `Cslib.Crypto.Protocols.ProxySignature` into resource-indexed `Game.SuccWithin` games
and exact `= 1` structural breaks over arbitrary resource predicates `Within`:

1. **Proxy key derivation & signing consistency (`proxyConsistency_succWithin`):** `0`-error
   `Game.SuccWithin` confirmation that honest `delegate`, `deriveProxySk`, and `sign` satisfy
   `verifyDelegation`, derived key consistency, and `verifyAuthorizedProxySig`.
2. **Delegation-hijack & cross-proxy reuse resistance (`proxyHijack_succWithin`):** `0`-error
   `Game.SuccWithin` security (`[Fact (q n).Prime]`) via `verifyDelegation_hijack_eq_false` and
   `verifyProxySig_hijack_eq_false` when `pkO ≠ 0` and `Hw` separates `pkE` from `pkP`.
3. **Warrant-binding resistance (`proxyWarrantBind_succWithin`):** `0`-error `Game.SuccWithin`
   rejection of forwarding an authorized `ProxySig` from `wIssued` to `wTarget ≠ wIssued` under
   `verifyAuthorizedProxySig`.
4. **Two-fork extraction transfers (`succWithin_delegationFork_of_dlog`,
   `succWithin_sigFork_of_dlog`):** concrete `Game.SuccWithin` transfers to discrete-log secret
   recovery (`dlogRecoveryGame`) via `extractOriginalSk_of_delegation_fork` and
   `extractProxySk_of_sig_fork`.
5. **Exact `= 1` structural breaks:** dishonest original-signer `pkP`-cancellation
   (`origSignerRogueAttacker`), delegation/signing-key leak (`proxyLeakForger`), dropped warrant
   check (`warrantDropAttacker`), and unbound `Hw` cross-proxy hijacking
   (`delegationNoBindHijackAttacker`), each refuting sub-`1` `Game.SuccWithin` over arbitrary
   admitting `{Within}`.

## References

* M. Mambo, K. Usuda, and E. Okamoto, *Proxy Signatures for Delegating Signing Operation*, ACM CCS
  1996.
* S. Kim, S. Park, and D. Won, *Proxy Signatures, Revisited*, ICICS 1997.
* A. Boldyreva, A. Palacio, and B. Warinschi, *Secure Proxy Signature Schemes for Delegation of
  Signing Rights*, ACM CCS 2003.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ProxySignature

open Cslib.Probability
open scoped NNReal

/-! ### Fixed-group setup and warrant-checked verifier -/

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
  /-- Base group generator `g`. -/
  g : G
  /-- Delegation hash `Hw w pkP commitK`. -/
  Hw : W → G → G → ZMod q
  /-- Message signing hash `Hm w commitK m sigR`. -/
  Hm : W → G → M → G → ZMod q

attribute [instance] Setup.instAddG Setup.instModG Setup.instDecG Setup.instDecW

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

/-! ### Private `succProbability = 0` and `= 1` helper lemmas -/

private theorem succProbability_bind_pure_false {α : Type*} (d : PMF α) (f : α → PMF Bool)
    (hf : ∀ a ∈ d.support, f a = PMF.pure false) :
    Game.succProbability (d.bind f) = 0 := by
  have hzero : d.bind f = PMF.pure false := by
    ext b
    rw [PMF.bind_apply]
    calc
      ∑' a, d a * f a b = ∑' a, d a * PMF.pure false b := by
          refine tsum_congr fun a => ?_
          by_cases ha : a ∈ d.support
          · rw [hf a ha]
          · simp [(PMF.apply_eq_zero_iff d a).mpr ha]
      _ = PMF.pure false b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hzero]
  simp [Game.succProbability]

private theorem succProbability_bind_pure_true {α : Type*} (d : PMF α) (f : α → PMF Bool)
    (hf : ∀ a ∈ d.support, f a = PMF.pure true) :
    Game.succProbability (d.bind f) = 1 := by
  have hone : d.bind f = PMF.pure true := by
    ext b
    rw [PMF.bind_apply]
    calc
      ∑' a, d a * f a b = ∑' a, d a * PMF.pure true b := by
          refine tsum_congr fun a => ?_
          by_cases ha : a ∈ d.support
          · rw [hf a ha]
          · simp [(PMF.apply_eq_zero_iff d a).mpr ha]
      _ = PMF.pure true b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hone]
  simp [Game.succProbability]

private theorem eval_bind_pure_const {α : Type} (c : ProbComp α) (p : α → Bool) (b : Bool)
    (hp : ∀ a ∈ (ProbComp.eval c).support, p a = b) :
    ProbComp.eval (do let a ← c; return p a) = PMF.pure b := by
  rw [ProbComp.eval_bind, ← PMF.bind_const (ProbComp.eval c) (PMF.pure b)]
  simp only [ProbComp.eval_pure]
  ext x
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ (ProbComp.eval c).support
  · rw [hp a ha]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

/-! ### Concrete consistency, hijack resistance, and warrant binding (`Game.SuccWithin`) -/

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
  refine (succProbability_bind_pure_false (keyDist n) _ fun keys _ => ?_).le
  refine eval_bind_pure_const _ _ false fun ⟨w, k, m, r⟩ _ => ?_
  rw [decide_eq_false_iff_not]
  have hdel := verifyDelegation_delegate (S n).g (S n).Hw
    (rfl : keys.1 • (S n).g = keys.1 • (S n).g) w (keys.2 • (S n).g) k
  have hkey := deriveProxySk_smul_eq_proxyPubKey (rfl : keys.2 • (S n).g = keys.2 • (S n).g) hdel
  have hsig := verifyAuthorizedProxySig_sign (S n)
    (rfl : keys.1 • (S n).g = keys.1 • (S n).g) (rfl : keys.2 • (S n).g = keys.2 • (S n).g)
    w k m r
  push Not
  exact ⟨by rw [hdel]; exact Bool.false_ne_true.symm, hkey,
    by rw [hsig]; exact Bool.false_ne_true.symm⟩

/-- Eavesdropper family attempting to hijack an honest delegation `del` bound to `pkP` under a
target key pair `(skE, skE • g)`. -/
abbrev HijackAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → (S n).G → Delegation (S n).G (S n).W (q n) →
    ProbComp (ZMod (q n) × (S n).M × ZMod (q n))

/-- Concrete cross-proxy hijack game: given `(pkO, pkP, del)` with `pkO ≠ 0`, adversary outputs
`(skE, m, r)` and wins iff `Hw del.warrant (skE • g) del.commitK ≠ Hw del.warrant pkP del.commitK`
and either `verifyDelegation` accepts under `pkE` or naive signing with `deriveProxySk skE del`
passes `verifyProxySig` with `Hm ≠ 0`. -/
noncomputable def proxyHijackGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (paramDist : ∀ n, PMF (ZMod (q n) × (S n).G × (S n).W × ZMod (q n)))
    (A : HijackAdversary S) (n : ℕ) : Game :=
  (paramDist n).bind fun p =>
    let (skO, pkP, w, k) := p
    let pkO := skO • (S n).g
    let del := delegate (S n).g (S n).Hw skO w pkP k
    ProbComp.eval do
      let (skE, m, r) ← A n pkO pkP del
      let pkE := skE • (S n).g
      return decide
        (pkO ≠ 0 ∧
          (S n).Hw del.warrant pkE del.commitK ≠ (S n).Hw del.warrant pkP del.commitK ∧
          (verifyDelegation (S n).g (S n).Hw pkO pkE del = true ∨
            ((S n).Hm del.warrant del.commitK m (r • (S n).g) ≠ 0 ∧
              verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkE m
                (sign (S n).g (S n).Hm (deriveProxySk skE del) del m r) = true)))

/-- Exact `0`-error cross-proxy delegation-hijack resistance (`Game.SuccWithin`) for `[Fact (q
n).Prime]` over arbitrary resource predicates `Within`. -/
theorem proxyHijack_succWithin {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (paramDist : ∀ n, PMF (ZMod (q n) × (S n).G × (S n).W × ZMod (q n)))
    {Resource : Type*} (Within : ℕ → Resource → HijackAdversary S → Prop) :
    Game.SuccWithin (proxyHijackGame S paramDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (succProbability_bind_pure_false (paramDist n) _ fun p _ => ?_).le
  refine eval_bind_pure_const _ _ false fun ⟨skE, m, r⟩ _ => ?_
  rw [decide_eq_false_iff_not]
  rintro ⟨hpkO, hhash, hwin⟩
  have hdel : verifyDelegation (S n).g (S n).Hw (p.1 • (S n).g) p.2.1
      (delegate (S n).g (S n).Hw p.1 p.2.2.1 p.2.1 p.2.2.2) = true :=
    verifyDelegation_delegate (S n).g (S n).Hw rfl p.2.2.1 p.2.1 p.2.2.2
  rcases hwin with hvd | ⟨hm, hvs⟩
  · have hfalse := verifyDelegation_hijack_eq_false hpkO hdel hhash
    exact Bool.false_ne_true.symm (hvd.symm.trans hfalse)
  · have hfalse := verifyProxySig_hijack_eq_false hpkO rfl hdel hhash m r hm
    exact Bool.false_ne_true.symm (hvs.symm.trans hfalse)

/-- Adversary family attempting to retarget an existing `ProxySig` (preserving `sig.warrant`) to
a fresh expected warrant `wTarget ≠ sig.warrant`. -/
abbrev WarrantReuseAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → (S n).G → (S n).W → ProxySig (S n).G (S n).W (q n) →
    ProbComp ((S n).W × (S n).M × (S n).G × ZMod (q n))

/-- Concrete warrant-reuse game: adversary receives `(pkO, pkP, wIssued, sig)` with `sig.warrant =
wIssued` and outputs `(wTarget, mStar, sigR', sigS')`, retaining `sig.warrant` and trying to pass
`verifyAuthorizedProxySig` for `wTarget ≠ wIssued`. -/
noncomputable def proxyWarrantBindGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × (S n).W × ProxySig (S n).G (S n).W (q n)))
    (A : WarrantReuseAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (pkO, pkP, wIssued, sig) := inst
    ProbComp.eval do
      let (wTarget, mStar, sigR', sigS') ← A n pkO pkP wIssued sig
      let forged : ProxySig (S n).G (S n).W (q n) := ⟨sig.warrant, sig.commitK, sigR', sigS'⟩
      return decide
        (sig.warrant = wIssued ∧ wTarget ≠ wIssued ∧
          verifyAuthorizedProxySig (S n) pkO pkP wTarget mStar forged = true)

/-- Exact `0`-error warrant-binding security against signature retargeting (`Game.SuccWithin`) over
arbitrary resource predicates `Within`. -/
theorem proxyWarrantBind_succWithin {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × (S n).W × ProxySig (S n).G (S n).W (q n)))
    {Resource : Type*} (Within : ℕ → Resource → WarrantReuseAdversary S → Prop) :
    Game.SuccWithin (proxyWarrantBindGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (succProbability_bind_pure_false (instDist n) _ fun inst _ => ?_).le
  refine eval_bind_pure_const _ _ false fun ⟨wTarget, mStar, sigR', sigS'⟩ _ => ?_
  rw [decide_eq_false_iff_not]
  rintro ⟨hw, hne, hauth⟩
  simp only [verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq] at hauth
  exact hne (hauth.1.symm.trans hw)

/-! ### Concrete two-fork extraction transfers (`Game.SuccWithin.of_reduction`) -/

/-- Discrete-log secret-key recovery adversary given `(g, pk)`. -/
abbrev DlogRecoveryAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → ProbComp (ZMod (q n))

/-- Concrete discrete-log secret recovery game for `sk ← keyDist n`. -/
noncomputable def dlogRecoveryGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (B : DlogRecoveryAdversary S) (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    ProbComp.eval do
      let sk' ← B n (sk • (S n).g)
      return decide ((S n).g ≠ 0 ∧ sk' = sk)

/-- Two-fork proxy-signature adversary receiving `(pkO, pkP, del)` and outputting two distinct
challenges `(e₁, sig₁, e₂, sig₂)` targeting `pkP` via `del`. -/
abbrev ProxySigForkAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → (S n).G → Delegation (S n).G (S n).W (q n) →
    ProbComp (ZMod (q n) × ProxySig (S n).G (S n).W (q n) ×
      ZMod (q n) × ProxySig (S n).G (S n).W (q n))

/-- Two-fork proxy-signature winning predicate against `(S, pkO, skP, del)`. -/
noncomputable def ProxySigForkWin {q : ℕ} [NeZero q] (S : Setup q) (pkO : S.G)
    (del : Delegation S.G S.W q) (e₁ : ZMod q) (sig₁ : ProxySig S.G S.W q)
    (e₂ : ZMod q) (sig₂ : ProxySig S.G S.W q) (pkP : S.G) : Prop :=
  S.g ≠ 0 ∧ verifyDelegation S.g S.Hw pkO pkP del = true ∧ e₁ ≠ e₂ ∧
    sig₁.warrant = del.warrant ∧ sig₁.commitK = del.commitK ∧
    sig₁.warrant = sig₂.warrant ∧ sig₁.commitK = sig₂.commitK ∧ sig₁.sigR = sig₂.sigR ∧
    verifyProxySigWith S.g S.Hw pkO pkP e₁ sig₁ = true ∧
    verifyProxySigWith S.g S.Hw pkO pkP e₂ sig₂ = true

/-- Concrete two-fork proxy-signature soundness game. -/
noncomputable def proxySigForkGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp ((S n).G × Delegation (S n).G (S n).W (q n)))
    (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : ProxySigForkAdversary S) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (keyDist n).bind fun skP =>
    ProbComp.eval do
      let (pkO, del) ← delGen n (skP • (S n).g)
      let (e₁, sig₁, e₂, sig₂) ← A n pkO (skP • (S n).g) del
      return decide (ProxySigForkWin (S n) pkO del e₁ sig₁ e₂ sig₂ (skP • (S n).g))

/-- Two-fork delegation adversary receiving `pkO` and outputting two delegations sharing
`commitK` with distinct challenges `c₁ ≠ c₂`. -/
abbrev DelegationForkAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G →
    ProbComp (ZMod (q n) × Delegation (S n).G (S n).W (q n) ×
      ZMod (q n) × Delegation (S n).G (S n).W (q n))

/-- Two-fork delegation winning predicate against `(S, pkO)`. -/
noncomputable def DelegationForkWin {q : ℕ} [NeZero q] (S : Setup q) (pkO : S.G)
    (c₁ : ZMod q) (del₁ : Delegation S.G S.W q)
    (c₂ : ZMod q) (del₂ : Delegation S.G S.W q) : Prop :=
  S.g ≠ 0 ∧ c₁ ≠ c₂ ∧ del₁.commitK = del₂.commitK ∧
    verifyDelegationWith S.g pkO c₁ del₁ = true ∧
    verifyDelegationWith S.g pkO c₂ del₂ = true

/-- Concrete two-fork delegation soundness game for original signer key `pkO = skO • g`. -/
noncomputable def delegationForkGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (keyDist n).bind fun skO =>
    ProbComp.eval do
      let (c₁, del₁, c₂, del₂) ← A n (skO • (S n).g)
      return decide (DelegationForkWin (S n) (skO • (S n).g) c₁ del₁ c₂ del₂)

/-- Explicit two-fork delegation-to-discrete-log extractor. -/
noncomputable def delegationForkToDlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (A : DelegationForkAdversary S) : DlogRecoveryAdversary S :=
  fun n pkO => do
    let (c₁, del₁, c₂, del₂) ← A n pkO
    return extractOriginalSk c₁ c₂ del₁ del₂

private theorem succProbability_delegationForkGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) :
    Game.succProbability (delegationForkGame S keyDist A n) ≤
      Game.succProbability (dlogRecoveryGame S keyDist (delegationForkToDlog S A) n) := by
  classical
  have himp (skO : ZMod (q n)) :
      (ProbComp.eval do
        let (c₁, del₁, c₂, del₂) ← A n (skO • (S n).g)
        return decide (DelegationForkWin (S n) (skO • (S n).g) c₁ del₁ c₂ del₂)) true ≤
      (ProbComp.eval do
        let sk' ← delegationForkToDlog S A n (skO • (S n).g)
        return decide ((S n).g ≠ 0 ∧ sk' = skO)) true := by
    simp only [delegationForkToDlog, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply,
      PMF.pure_apply, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single skO]
    · by_cases hg : (S n).g = 0
      · have hnot : ∀ c₁ del₁ c₂ del₂,
            ¬ DelegationForkWin (S n) (skO • (S n).g) c₁ del₁ c₂ del₂ :=
          fun _ _ _ _ h => h.1 hg
        simp [hnot]
      · simp only [hg, ne_eq, not_false_eq_true, and_self, decide_true, ↓reduceIte]
        refine tsum_le_tsum fun ⟨c₁, del₁, c₂, del₂⟩ => ?_
        by_cases hwin : DelegationForkWin (S n) (skO • (S n).g) c₁ del₁ c₂ del₂
        · have ⟨_, hc, hk, h₁, h₂⟩ := hwin
          have hex := extractOriginalSk_of_delegation_fork hg rfl hc hk h₁ h₂
          simp [hwin, hex]
        · simp [hwin]
    · intro a ha
      simp [ha]
  have hle : delegationForkGame S keyDist A n true ≤
      dlogRecoveryGame S keyDist (delegationForkToDlog S A) n true := by
    rw [delegationForkGame, dlogRecoveryGame, PMF.bind_apply, PMF.bind_apply]
    exact tsum_le_tsum fun skO => mul_le_mul_of_nonneg_left (himp skO) zero_le
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- Concrete `Game.SuccWithin` transfer: discrete-log recovery security `ε` yields matching
two-fork delegation soundness via `extractOriginalSk_of_delegation_fork`. -/
theorem succWithin_delegationFork_of_dlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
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

/-- Explicit two-fork proxy-signature-to-discrete-log extractor. -/
noncomputable def sigForkToDlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp ((S n).G × Delegation (S n).G (S n).W (q n)))
    (A : ProxySigForkAdversary S) : DlogRecoveryAdversary S :=
  fun n pkP => do
    let (pkO, del) ← delGen n pkP
    let (e₁, sig₁, e₂, sig₂) ← A n pkO pkP del
    return extractProxySignerSk del.respSigma e₁ e₂ sig₁ sig₂

private theorem succProbability_proxySigForkGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp ((S n).G × Delegation (S n).G (S n).W (q n)))
    (keyDist : ∀ n, PMF (ZMod (q n))) (A : ProxySigForkAdversary S) (n : ℕ) :
    Game.succProbability (proxySigForkGame S delGen keyDist A n) ≤
      Game.succProbability (dlogRecoveryGame S keyDist (sigForkToDlog S delGen A) n) := by
  classical
  have himp (skP : ZMod (q n)) :
      (ProbComp.eval do
        let (pkO, del) ← delGen n (skP • (S n).g)
        let (e₁, sig₁, e₂, sig₂) ← A n pkO (skP • (S n).g) del
        return decide (ProxySigForkWin (S n) pkO del e₁ sig₁ e₂ sig₂ (skP • (S n).g))) true ≤
      (ProbComp.eval do
        let sk' ← sigForkToDlog S delGen A n (skP • (S n).g)
        return decide ((S n).g ≠ 0 ∧ sk' = skP)) true := by
    simp only [sigForkToDlog, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply,
      PMF.pure_apply, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single skP]
    · by_cases hg : (S n).g = 0
      · have hnot : ∀ pkO del e₁ sig₁ e₂ sig₂,
            ¬ ProxySigForkWin (S n) pkO del e₁ sig₁ e₂ sig₂ (skP • (S n).g) :=
          fun _ _ _ _ _ _ h => h.1 hg
        simp [hnot]
      · simp only [hg, ne_eq, not_false_eq_true, and_self, decide_true, ↓reduceIte]
        refine tsum_le_tsum fun ⟨pkO, del⟩ => ?_
        refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun ⟨e₁, sig₁, e₂, sig₂⟩ => ?_) zero_le
        by_cases hwin : ProxySigForkWin (S n) pkO del e₁ sig₁ e₂ sig₂ (skP • (S n).g)
        · have ⟨_, hdel, he, hdw, hdk, hw, hk, hr, h₁, h₂⟩ := hwin
          have hex := (extractProxySk_of_sig_fork hg rfl hdel he hdw hdk hw hk hr h₁ h₂).2
          simp [hwin, hex]
        · simp [hwin]
    · intro a ha
      simp [ha]
  have hle : proxySigForkGame S delGen keyDist A n true ≤
      dlogRecoveryGame S keyDist (sigForkToDlog S delGen A) n true := by
    rw [proxySigForkGame, dlogRecoveryGame, PMF.bind_apply, PMF.bind_apply]
    exact tsum_le_tsum fun skP => mul_le_mul_of_nonneg_left (himp skP) zero_le
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- Concrete `Game.SuccWithin` transfer: discrete-log recovery security `ε` yields matching
two-fork proxy-signature soundness via `extractProxySk_of_sig_fork`. -/
theorem succWithin_proxySigFork_of_dlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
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
      simpa only [one_mul, add_zero] using succProbability_proxySigForkGame_le S delGen keyDist A n
  exact hred.mono fun _ _ => by simp

/-! ### Exact `= 1` structural attacks: key leak, rogue original signer, dropped checks -/

/-- Forgery adversary receiving public target `(pkO, pkP)` and auxiliary trapdoor `τ`. -/
abbrev ProxyForger {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) (Trap : ℕ → Type) :
    Type :=
  ∀ n, (S n).G → (S n).G → Trap n → ProbComp ((S n).W × (S n).M × ProxySig (S n).G (S n).W (q n))

/-- Concrete authorized proxy forgery game under `verifyAuthorizedProxySig`. -/
noncomputable def proxyAuthorizedForgeGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (Trap : ℕ → Type)
    (instDist : ∀ n, PMF ((S n).G × (S n).G × Trap n))
    (A : ProxyForger S Trap) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (pkO, pkP, trap) := inst
    ProbComp.eval do
      let (w, m, sig) ← A n pkO pkP trap
      return decide (verifyAuthorizedProxySig (S n) pkO pkP w m sig = true)

/-- Dishonest original-signer `pkP`-cancellation attacker (without `skP`): given `skO` (`pkO =
skO • g`), sets `commitK := k • g - pkP` and `skForge := k + Hw w pkP commitK * skO`, producing an
authorized `ProxySig` for any chosen `(w, m)`. -/
def origSignerRogueAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n)) :
    ProxyForger S (fun n => ZMod (q n)) :=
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

/-- `origSignerRogueAttacker` achieves exact probability `1` against `verifyAuthorizedProxySig`
over any `instDist` supported on valid original-signer keys `pkO = skO • g`, demonstrating the
absence of proxy protection against a rogue or key-leaked original signer. -/
theorem succProbability_origSignerRogue_eq_one {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF ((S n).G × (S n).G × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, _, skO) := inst
      pkO = skO • (S n).g)
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n)) (n : ℕ) :
    Game.succProbability (proxyAuthorizedForgeGame S (fun n => ZMod (q n)) instDist
      (origSignerRogueAttacker S wChoice mChoice kChoice rChoice) n) = 1 := by
  refine succProbability_bind_pure_true (instDist n) _ fun inst hmem => ?_
  refine eval_bind_pure_const _ _ true fun res hres => ?_
  simp only [origSignerRogueAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
  subst hres
  exact decide_eq_true (verify_origSignerRogueAttacker (S n) (hsupp n inst hmem) _ _ _ _)

/-- Any resource predicate `Within` admitting `origSignerRogueAttacker` refutes sub-`1`
`Game.SuccWithin` proxy protection against a rogue/leaked original-signer key. -/
theorem not_proxyAuthorizedForge_origLeak_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF ((S n).G × (S n).G × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, _, skO) := inst
      pkO = skO • (S n).g)
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n))
    {Resource : Type*}
    (Within : ℕ → Resource → ProxyForger S (fun n => ZMod (q n)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (origSignerRogueAttacker S wChoice mChoice kChoice rChoice))
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyAuthorizedForgeGame S (fun n => ZMod (q n)) instDist) Within ε := by
  intro hsucc
  have heq := succProbability_origSignerRogue_eq_one S instDist hsupp wChoice mChoice kChoice
    rChoice n
  have hle := hsucc n r (origSignerRogueAttacker S wChoice mChoice kChoice rChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Delegation + proxy-key leak attacker: given `(del, skP)` with valid delegation `del` for `pkP`,
forges an authorized signature on any chosen message `m` under `del.warrant` via `deriveProxySk`
and `sign`. -/
def proxyLeakForger {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) :
    ProxyForger S (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) :=
  fun n _ _ trap =>
    pure (trap.1.warrant, mChoice n,
      sign (S n).g (S n).Hm (deriveProxySk trap.2 trap.1) trap.1 (mChoice n) (rChoice n))

/-- `proxyLeakForger` achieves exact probability `1` when `(del, skP)` satisfies
`verifyDelegation` for `pkP = skP • g`. -/
theorem succProbability_proxyLeakForger_eq_one {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × Delegation (S n).G (S n).W (q n) × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, pkP, del, skP) := inst
      pkP = skP • (S n).g ∧ verifyDelegation (S n).g (S n).Hw pkO pkP del = true)
    (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) (n : ℕ) :
    Game.succProbability (proxyAuthorizedForgeGame S
      (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) instDist
      (proxyLeakForger S mChoice rChoice) n) = 1 := by
  refine succProbability_bind_pure_true (instDist n) _ fun inst hmem => ?_
  refine eval_bind_pure_const _ _ true fun res hres => ?_
  simp only [proxyLeakForger, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
  subst hres
  obtain ⟨hpkP, hdel⟩ := hsupp n inst hmem
  have hsig := verifyProxySig_sign (S n).g (S n).Hw (S n).Hm hpkP hdel (mChoice n) (rChoice n)
  rw [decide_eq_true_eq, verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, hsig⟩

/-- Any resource predicate `Within` admitting `proxyLeakForger` refutes sub-`1` `Game.SuccWithin`
proxy unforgeability under `(del, skP)` leakage. -/
theorem not_proxyAuthorizedForge_proxyLeak_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × Delegation (S n).G (S n).W (q n) × ZMod (q n)))
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, pkP, del, skP) := inst
      pkP = skP • (S n).g ∧ verifyDelegation (S n).g (S n).Hw pkO pkP del = true)
    (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n))
    {Resource : Type*}
    (Within : ℕ → Resource →
      ProxyForger S (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (proxyLeakForger S mChoice rChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyAuthorizedForgeGame S
      (fun n => Delegation (S n).G (S n).W (q n) × ZMod (q n)) instDist) Within ε := by
  intro hsucc
  have heq := succProbability_proxyLeakForger_eq_one S instDist hsupp mChoice rChoice n
  have hle := hsucc n r (proxyLeakForger S mChoice rChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Unchecked-warrant verifier game (dropping the `sig.warrant = wTarget` check): adversary wins by
submitting any `ProxySig` passing `verifyProxySig` even when `sig.warrant ≠ wTarget`. -/
noncomputable def proxyWarrantDropGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × (S n).W × (S n).W × (S n).M ×
      ProxySig (S n).G (S n).W (q n)))
    (A : WarrantReuseAdversary S) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (pkO, pkP, wIssued, wTarget, _, sig) := inst
    ProbComp.eval do
      let (_, mStar, sigR', sigS') ← A n pkO pkP wIssued sig
      let forged : ProxySig (S n).G (S n).W (q n) := ⟨sig.warrant, sig.commitK, sigR', sigS'⟩
      return decide
        (sig.warrant = wIssued ∧ wTarget ≠ wIssued ∧
          verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkP mStar forged = true)

/-- Explicit warrant-reuse attacker that simply replays an issued valid signature under a fresh
target warrant `wTarget ≠ wIssued` when warrant equality is omitted by the verifier. -/
def warrantDropAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (wTargetChoice : ∀ n, (S n).W) (mIssuedChoice : ∀ n, (S n).M) :
    WarrantReuseAdversary S :=
  fun n _ _ _ sig => pure (wTargetChoice n, mIssuedChoice n, sig.sigR, sig.sigS)

/-- Dropping the warrant equality check lets `warrantDropAttacker` succeed with probability `1`,
refuting sub-`1` `Game.SuccWithin` over arbitrary admitting `{Within}`. -/
theorem not_proxyWarrantDrop_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF ((S n).G × (S n).G × (S n).W × (S n).W × (S n).M ×
      ProxySig (S n).G (S n).W (q n)))
    (wTargetChoice : ∀ n, (S n).W) (mIssuedChoice : ∀ n, (S n).M)
    (hsupp : ∀ n inst, inst ∈ (instDist n).support →
      let (pkO, pkP, wIssued, wTarget, _, sig) := inst
      sig.warrant = wIssued ∧ wTarget ≠ wIssued ∧
        verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkP (mIssuedChoice n) sig = true)
    {Resource : Type*} (Within : ℕ → Resource → WarrantReuseAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (warrantDropAttacker S wTargetChoice mIssuedChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyWarrantDropGame S instDist) Within ε := by
  intro hsucc
  have heq : Game.succProbability
      (proxyWarrantDropGame S instDist (warrantDropAttacker S wTargetChoice mIssuedChoice) n) =
      1 := by
    refine succProbability_bind_pure_true (instDist n) _ fun inst hmem => ?_
    refine eval_bind_pure_const _ _ true fun res hres => ?_
    simp only [warrantDropAttacker, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    obtain ⟨hw, hne, hsig⟩ := hsupp n inst hmem
    exact decide_eq_true ⟨hw, hne, hsig⟩
  have hle := hsucc n r (warrantDropAttacker S wTargetChoice mIssuedChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Cross-proxy hijacking attacker when `Hw` fails to bind `pkP`: uses an eavesdropped delegation
`del` issued for `pkP` directly under `pkE = skE • g` with `deriveProxySk skE del`. -/
def delegationNoBindHijackAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (skEChoice : ∀ n, ZMod (q n)) (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) :
    HijackAdversary S :=
  fun n _ _ _ => pure (skEChoice n, mChoice n, rChoice n)

/-- Concrete hijack game without the `Hw pkE ≠ Hw pkP` binding separation: when `Hw` omits or
collides on `pkP` (i.e. `Hw w pkE c = Hw w pkP c`), hijacking succeeds with probability `1`. -/
noncomputable def proxyHijackUnboundGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (paramDist : ∀ n, PMF (ZMod (q n) × (S n).G × (S n).W × ZMod (q n)))
    (A : HijackAdversary S) (n : ℕ) : Game :=
  (paramDist n).bind fun p =>
    let (skO, pkP, w, k) := p
    let pkO := skO • (S n).g
    let del := delegate (S n).g (S n).Hw skO w pkP k
    ProbComp.eval do
      let (skE, m, r) ← A n pkO pkP del
      let pkE := skE • (S n).g
      return decide
        (verifyDelegation (S n).g (S n).Hw pkO pkE del = true ∧
          verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkE m
            (sign (S n).g (S n).Hm (deriveProxySk skE del) del m r) = true)

/-- When `Hw` collides on `(skEChoice n • g, pkP)`, `delegationNoBindHijackAttacker` hijacks both
`verifyDelegation` and `verifyProxySig` with probability `1`, refuting sub-`1` `Game.SuccWithin`
over arbitrary admitting `{Within}`. -/
theorem not_proxyHijackUnbound_succWithin_of_admits {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (paramDist : ∀ n, PMF (ZMod (q n) × (S n).G × (S n).W × ZMod (q n)))
    (skEChoice : ∀ n, ZMod (q n)) (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n))
    (hcoll : ∀ n p, p ∈ (paramDist n).support →
      let (_, pkP, w, k) := p
      (S n).Hw w (skEChoice n • (S n).g) (k • (S n).g) =
        (S n).Hw w pkP (k • (S n).g))
    {Resource : Type*} (Within : ℕ → Resource → HijackAdversary S → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (delegationNoBindHijackAttacker S skEChoice mChoice rChoice))
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (proxyHijackUnboundGame S paramDist) Within ε := by
  intro hsucc
  have heq : Game.succProbability (proxyHijackUnboundGame S paramDist
      (delegationNoBindHijackAttacker S skEChoice mChoice rChoice) n) = 1 := by
    refine succProbability_bind_pure_true (paramDist n) _ fun p hmem => ?_
    refine eval_bind_pure_const _ _ true fun res hres => ?_
    simp only [delegationNoBindHijackAttacker, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    rcases p with ⟨skO, pkP, w, k⟩
    have hdel : verifyDelegation (S n).g (S n).Hw (skO • (S n).g) (skEChoice n • (S n).g)
        (delegate (S n).g (S n).Hw skO w pkP k) = true := by
      have hbase := verifyDelegation_delegate (S n).g (S n).Hw
        (rfl : skO • (S n).g = skO • (S n).g) w pkP k
      simpa only [verifyDelegation, delegate, hcoll n (skO, pkP, w, k) hmem] using hbase
    have hsig := verifyProxySig_sign (S n).g (S n).Hw (S n).Hm
      (rfl : skEChoice n • (S n).g = skEChoice n • (S n).g) hdel (mChoice n) (rChoice n)
    exact decide_eq_true ⟨hdel, hsig⟩
  have hle := hsucc n r (delegationNoBindHijackAttacker S skEChoice mChoice rChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

end Cslib.Crypto.Protocols.ProxySignature
