/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Languages.Probabilistic.Semantics
public import CslibFrontier.Probability.Product
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Proactive Shamir Secret Sharing and Mobile-Adversary Privacy

Proactive secret sharing (introduced by Herzberg, Jarecki, Krawczyk, and Yung, CRYPTO 1995; no
BibTeX key in `references.bib` and no specific page/section locators claimed) periodically
rerandomizes Shamir shares ([Shamir1979]) by adding fresh degree-`≤ t` zero-sharings (polynomials
with constant term `0`) without changing the underlying secret. While static Shamir secret sharing
only protects against a single fixed coalition of at most `t` corrupted parties, proactive
refreshing protects against a **mobile adversary** that can corrupt a different coalition `I e` of
size `≤ t` in each epoch `e`, even when the union `⋃ e, I e` covers every party in the system.

This module builds on `Cslib.Crypto.Protocols.SecretSharing.Shamir`, `Shamir.Linear`, and
`Shamir.Interpolation`:

1. **Single-Epoch and Multi-Epoch Zero-Share Refreshing (`refreshShare`, `refreshEpochs`,
   `epochShares`, `partyRefresh`):**
   - Adding a zero-secret Shamir sharing (`share params r 0`) preserves Shamir sharing
     (`refreshShare_share`) and Lagrange reconstruction (`reconstruct_refreshShare_share`), and
     composes additively across `E` epochs (`refreshEpochs_eq_refreshShare_sum`,
     `reconstruct_refreshEpochs_share`).
   - In multiparty additive refreshing (`partyRefresh`), each party `j` distributes a zero-sharing
     with randomness `r_party j`. As soon as even one honest party `h` samples uniform randomness
     while all other parties use arbitrary fixed or adversarial zero-polynomials, the combined
     refresh randomness is uniform (`uniformOfFintype_map_partyRefreshRandomness_update`).
2. **Exact Single-Epoch Independence and Markov Property (`PMF`):**
   - Refreshing any fixed sharing `share params r₀ a` with uniform zero-polynomial randomness yields
     `shareDist params a` (`uniformOfFintype_map_refreshShare`).
   - When `r₀` and `r_ref` are independent uniform, the pre-refresh and post-refresh sharings
     `(share params r₀ a, refreshShare params (share params r₀ a) r_ref)` have the exact product
     distribution of two independent draws from `shareDist params a`
     (`eval_refreshPair_eq_prod_shareDist`).
3. **Mobile-Adversary Information-Theoretic Privacy across `E` Epochs:**
   - The cumulative randomness map `epochRandomnessHom params E` from initial randomness `r₀` and
     epoch refreshes `δ : Fin E → Randomness params` to per-epoch randomness vectors is a surjective
     additive group homomorphism (`epochRandomnessHom_surjective`), so independent uniform `(r₀, δ)`
     induces `E` independent uniform Shamir sharings (`uniformOfFintype_map_epochRandomnessHom`).
   - Consequently, for any sequence of unauthorized coalitions `I : Fin E → Finset Party` with
     `∀ e, (I e).card ≤ params.threshold` (even when `⋃ e, I e = Finset.univ`), the mobile
     adversary's full cross-epoch view distribution `mobileAdversaryViewDist params E I a` is
     uniform on `∀ e : Fin E, I e → F` (`eval_mobileAdversaryViewDist_eq_uniform`) and hence
     identically equal for all secrets `a₀, a₁ : F` (`mobileAdversaryViewDist_eq`).
   - The multiparty variant `mobilePartyAdversaryViewDist` (and full transcript
     `mobilePartyFullTranscriptDist`) establishes the same secret-independence even when `t`
     corrupted parties choose arbitrary deterministic zero-polynomials in each epoch and only a
     single honest party `h e ∉ I e` contributes uniform randomness.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshEpochs`: single-step and `E`-epoch
  zero-share refreshing.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.epochRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.epochShares`: cumulative randomness and share
  trajectory across epochs `e : Fin E`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.partyRefreshRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.partyRefresh`: multiparty additive zero-share
  refreshing.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.shareDist`: distribution of Shamir shares of `a`
  under uniform randomness.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobileAdversaryViewDist`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobilePartyAdversaryViewDist`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobilePartyFullTranscriptDist`: cross-epoch mobile
  adversary view experiments.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshShare_share`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshEpochs_share`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_refreshEpochs_share`: algebraic closure
  and exact secret preservation across arbitrary refreshes.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_partyRefreshRandomness_update`:
  a single honest participant makes multiparty additive refresh randomness uniform.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_refreshPair_eq_prod_shareDist`: pre-refresh
  and post-refresh shares are independent and identically distributed as `shareDist params a`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_mobileAdversaryViewDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobileAdversaryViewDist_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobilePartyAdversaryViewDist_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobilePartyFullTranscriptDist_eq`: cross-epoch
  uniformity and information-theoretic privacy against mobile adversaries.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Probability

section AlgebraicRefresh

variable {F Party : Type*} [Field F] [Fintype Party]

/-! ### 1. Single-epoch and multi-epoch zero-share refreshing -/

/-- Single-epoch zero-share refresh: adds party `i`'s share of `0` under fresh randomness `r` to
the existing share `s i`. -/
@[expose] noncomputable def refreshShare (params : Params F Party) (s : Party → F)
    (r : Randomness params) (i : Party) : F :=
  s i + share params r 0 i

/-- Refreshing with zero randomness leaves shares unchanged. -/
@[simp] theorem refreshShare_zero (params : Params F Party) (s : Party → F) :
    refreshShare params s 0 = s := by
  ext i
  simp [refreshShare]

/-- Two consecutive zero-share refreshes compose by adding their randomness vectors. -/
theorem refreshShare_refreshShare (params : Params F Party) (s : Party → F)
    (r₁ r₂ : Randomness params) :
    refreshShare params (refreshShare params s r₁) r₂ = refreshShare params s (r₁ + r₂) := by
  ext i
  have h0 : share params (r₁ + r₂) 0 i = share params r₁ 0 i + share params r₂ 0 i := by
    simpa only [add_zero] using share_add params r₁ r₂ 0 0 i
  simp only [refreshShare, h0]
  ring

/-- Refreshing a Shamir sharing of `a` with zero-share randomness `r₁` yields a Shamir sharing of
the same secret `a` under randomness `r₀ + r₁`. -/
theorem refreshShare_share (params : Params F Party) (r₀ r₁ : Randomness params) (a : F) :
    refreshShare params (share params r₀ a) r₁ = share params (r₀ + r₁) a := by
  ext i
  have hadd : share params (r₀ + r₁) a i = share params r₀ a i + share params r₁ 0 i := by
    simpa only [add_zero] using share_add params r₀ r₁ a 0 i
  simp only [refreshShare, hadd]

/-- Any authorized coalition `J` recovers the exact secret `a` after a single zero-share refresh. -/
theorem reconstruct_refreshShare_share (params : Params F Party) (r₀ r₁ : Randomness params)
    (a : F) {J : Finset Party} (hJ : authorized params J) :
    reconstruct params J (fun i : J => refreshShare params (share params r₀ a) r₁ i) = a := by
  have hcongr :
      (fun i : J => refreshShare params (share params r₀ a) r₁ i) =
        fun i : J => share params (r₀ + r₁) a i := by
    ext i
    exact congrFun (refreshShare_share params r₀ r₁ a) i.val
  rw [hcongr]
  exact reconstruct_share_eq_secret params (r₀ + r₁) a hJ

/-- Sequential zero-share refreshing over `E` epochs with refresh randomness vectors
`rs : Fin E → Randomness params`. -/
@[expose] noncomputable def refreshEpochs (params : Params F Party) (s₀ : Party → F) :
    {E : ℕ} → (Fin E → Randomness params) → Party → F
  | 0, _ => s₀
  | _ + 1, rs =>
      refreshShare params (refreshEpochs params s₀ (Fin.init rs)) (rs (Fin.last _))

@[simp] theorem refreshEpochs_zero (params : Params F Party) (s₀ : Party → F)
    (rs : Fin 0 → Randomness params) :
    refreshEpochs params s₀ rs = s₀ := rfl

theorem refreshEpochs_succ (params : Params F Party) (s₀ : Party → F) {E : ℕ}
    (rs : Fin (E + 1) → Randomness params) :
    refreshEpochs params s₀ rs =
      refreshShare params (refreshEpochs params s₀ (Fin.init rs)) (rs (Fin.last E)) := rfl

/-- Applying `E` sequential refreshes equals a single refresh with the sum of all `E` refresh
randomness vectors. -/
theorem refreshEpochs_eq_refreshShare_sum (params : Params F Party) (s₀ : Party → F) {E : ℕ}
    (rs : Fin E → Randomness params) :
    refreshEpochs params s₀ rs = refreshShare params s₀ (∑ e : Fin E, rs e) := by
  induction E with
  | zero =>
    simp [refreshEpochs_zero, refreshShare_zero]
  | succ E ih =>
    rw [refreshEpochs_succ, ih (Fin.init rs), refreshShare_refreshShare, Fin.sum_univ_castSucc]
    rfl

/-- Applying `E` sequential refreshes to `share params r₀ a` yields
`share params (r₀ + ∑ e, rs e) a`. -/
theorem refreshEpochs_share (params : Params F Party) (r₀ : Randomness params) (a : F) {E : ℕ}
    (rs : Fin E → Randomness params) :
    refreshEpochs params (share params r₀ a) rs = share params (r₀ + ∑ e : Fin E, rs e) a := by
  rw [refreshEpochs_eq_refreshShare_sum, refreshShare_share]

/-- Any authorized coalition `J` recovers the exact secret `a` after any `E` refreshes. -/
theorem reconstruct_refreshEpochs_share (params : Params F Party) (r₀ : Randomness params) (a : F)
    {E : ℕ} (rs : Fin E → Randomness params) {J : Finset Party} (hJ : authorized params J) :
    reconstruct params J (fun i : J => refreshEpochs params (share params r₀ a) rs i) = a := by
  have hcongr :
      (fun i : J => refreshEpochs params (share params r₀ a) rs i) =
        fun i : J => share params (r₀ + ∑ e : Fin E, rs e) a i := by
    ext i
    exact congrFun (refreshEpochs_share params r₀ a rs) i.val
  rw [hcongr]
  exact reconstruct_share_eq_secret params (r₀ + ∑ e : Fin E, rs e) a hJ

/-! ### 2. Per-epoch cumulative randomness and share trajectories -/

/-- Cumulative Shamir randomness at epoch `e : Fin E`, starting from initial randomness `r₀` and
adding refresh randomness `δ k` at each transition `k < e`. -/
@[expose] def epochRandomness (params : Params F Party) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (e : Fin E) :
    Randomness params :=
  r₀ + ∑ k ∈ Finset.univ.filter (fun k : Fin E => k.val < e.val), δ k

/-- Shamir shares held by all parties at epoch `e : Fin E` for secret `a`. -/
@[expose] noncomputable def epochShares (params : Params F Party) (a : F) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (e : Fin E) :
    Party → F :=
  share params (epochRandomness params r₀ δ e) a

/-- At epoch `0`, the cumulative randomness equals the initial randomness `r₀`. -/
theorem epochRandomness_zero (params : Params F Party) {E : ℕ} (hE : 0 < E)
    (r₀ : Randomness params) (δ : Fin E → Randomness params) :
    epochRandomness params r₀ δ ⟨0, hE⟩ = r₀ := by
  simp [epochRandomness]

/-- Advancing from epoch `k` to epoch `k + 1` adds `δ k` to the cumulative randomness. -/
theorem epochRandomness_succ (params : Params F Party) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (k : ℕ) (hk : k + 1 < E) :
    epochRandomness params r₀ δ ⟨k + 1, hk⟩ =
      epochRandomness params r₀ δ ⟨k, Nat.lt_of_succ_lt hk⟩ +
        δ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  let hk' : k < E := Nat.lt_of_succ_lt hk
  let prev : Finset (Fin E) := Finset.univ.filter (fun j : Fin E => j.val < k)
  have hfilt :
      Finset.univ.filter (fun j : Fin E => j.val < k + 1) = insert ⟨k, hk'⟩ prev := by
    ext j
    simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hnotMem : (⟨k, hk'⟩ : Fin E) ∉ prev := by
    simp [prev]
  simp only [epochRandomness, hfilt, Finset.sum_insert hnotMem]
  abel

/-- At epoch `0`, the shares equal `share params r₀ a`. -/
theorem epochShares_zero (params : Params F Party) (a : F) {E : ℕ} (hE : 0 < E)
    (r₀ : Randomness params) (δ : Fin E → Randomness params) :
    epochShares params a r₀ δ ⟨0, hE⟩ = share params r₀ a := by
  simp [epochShares, epochRandomness_zero]

/-- Advancing from epoch `k` to epoch `k + 1` refreshes the shares with `δ k`. -/
theorem epochShares_succ (params : Params F Party) (a : F) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (k : ℕ) (hk : k + 1 < E) :
    epochShares params a r₀ δ ⟨k + 1, hk⟩ =
      refreshShare params (epochShares params a r₀ δ ⟨k, Nat.lt_of_succ_lt hk⟩)
        (δ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  simp only [epochShares, epochRandomness_succ, refreshShare_share]

/-- Any authorized coalition `J` recovers `a` at every epoch `e : Fin E`. -/
theorem reconstruct_epochShares (params : Params F Party) (a : F) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (e : Fin E)
    {J : Finset Party} (hJ : authorized params J) :
    reconstruct params J (fun i : J => epochShares params a r₀ δ e i) = a :=
  reconstruct_share_eq_secret params (epochRandomness params r₀ δ e) a hJ

/-! ### 3. Multiparty additive zero-share refresh -/

/-- Combined zero-share randomness from per-party refresh contributions `r_party`. -/
@[expose] def partyRefreshRandomness (params : Params F Party)
    (r_party : Party → Randomness params) : Randomness params :=
  ∑ j : Party, r_party j

/-- Multiparty additive refresh: each party `j` distributes a zero-sharing with randomness
`r_party j`, and party `i` adds all received zero-shares to `s i`. -/
@[expose] noncomputable def partyRefresh (params : Params F Party) (s : Party → F)
    (r_party : Party → Randomness params) (i : Party) : F :=
  s i + ∑ j : Party, share params (r_party j) 0 i

/-- Multiparty additive refresh equals `refreshShare` with the sum of all parties' refresh
randomness vectors. -/
theorem partyRefresh_eq_refreshShare (params : Params F Party) (s : Party → F)
    (r_party : Party → Randomness params) :
    partyRefresh params s r_party =
      refreshShare params s (partyRefreshRandomness params r_party) := by
  ext i
  have hsum := share_sum Finset.univ params r_party (fun _ => (0 : F)) i
  simp only [Finset.sum_const_zero] at hsum
  simp only [partyRefresh, refreshShare, partyRefreshRandomness, hsum]

/-- Multiparty additive refresh preserves Shamir sharing of `a`. -/
theorem partyRefresh_share (params : Params F Party) (r₀ : Randomness params) (a : F)
    (r_party : Party → Randomness params) :
    partyRefresh params (share params r₀ a) r_party =
      share params (r₀ + partyRefreshRandomness params r_party) a := by
  rw [partyRefresh_eq_refreshShare, refreshShare_share]

/-- Any authorized coalition `J` recovers `a` after a multiparty additive refresh. -/
theorem reconstruct_partyRefresh_share (params : Params F Party) (r₀ : Randomness params) (a : F)
    (r_party : Party → Randomness params) {J : Finset Party} (hJ : authorized params J) :
    reconstruct params J (fun i : J => partyRefresh params (share params r₀ a) r_party i) = a := by
  rw [partyRefresh_eq_refreshShare]
  exact reconstruct_refreshShare_share params r₀ (partyRefreshRandomness params r_party) a hJ

private theorem partyRefreshRandomness_update (params : Params F Party) [DecidableEq Party]
    (h : Party) (r_other : Party → Randomness params) (r_h : Randomness params) :
    partyRefreshRandomness params (Function.update r_other h r_h) =
      r_h + ∑ j ∈ Finset.univ.erase h, r_other j := by
  unfold partyRefreshRandomness
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  exact Function.update_of_ne (Finset.mem_erase.mp hj).left r_h r_other

/-- **Single-honest-party uniformity:** if even one honest party `h` samples uniform randomness
while all other parties contribute arbitrary fixed or adversarial zero-polynomials `r_other`, the
combined multiparty refresh randomness is uniformly distributed on `Randomness params`. -/
theorem uniformOfFintype_map_partyRefreshRandomness_update
    (params : Params F Party) [Fintype F] [DecidableEq Party]
    (h : Party) (r_other : Party → Randomness params) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun r_h => partyRefreshRandomness params (Function.update r_other h r_h)) =
      PMF.uniformOfFintype (Randomness params) := by
  have hfun :
      (fun r_h => partyRefreshRandomness params (Function.update r_other h r_h)) =
        (· + ∑ j ∈ Finset.univ.erase h, r_other j) :=
    funext (partyRefreshRandomness_update params h r_other)
  rw [hfun]
  exact Cslib.Probability.PMF.uniformOfFintype_map_add_right _

end AlgebraicRefresh

section MarkovIndependence

variable {F Party : Type*} [Field F] [Fintype F] [Fintype Party]

/-! ### 4. Single-epoch independence and Markov property -/

/-- Distribution of Shamir shares of `a` under uniform randomness. -/
@[expose] noncomputable def shareDist (params : Params F Party) (a : F) : PMF (Party → F) :=
  (PMF.uniformOfFintype (Randomness params)).map (fun r => share params r a)

/-- Refreshing any fixed Shamir sharing `share params r₀ a` with uniform zero-share randomness
produces a fresh sample from `shareDist params a`. -/
theorem uniformOfFintype_map_refreshShare (params : Params F Party)
    (r₀ : Randomness params) (a : F) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun r_ref => refreshShare params (share params r₀ a) r_ref) =
      shareDist params a := by
  have hfun :
      (fun r_ref => refreshShare params (share params r₀ a) r_ref) =
        (fun r => share params r a) ∘ (r₀ + ·) := by
    ext r_ref
    exact congrFun (refreshShare_share params r₀ r_ref a) _
  rw [hfun, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_add_left r₀]
  rfl

/-- Refreshing fixed shares via multiparty additive refresh with a single honest party `h`
sampling uniform randomness produces a fresh sample from `shareDist params a`. -/
theorem uniformOfFintype_map_partyRefresh_update_share (params : Params F Party) [DecidableEq Party]
    (r₀ : Randomness params) (a : F) (h : Party) (r_other : Party → Randomness params) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun r_h => partyRefresh params (share params r₀ a) (Function.update r_other h r_h)) =
      shareDist params a := by
  have hfun :
      (fun r_h => partyRefresh params (share params r₀ a) (Function.update r_other h r_h)) =
        (fun r_ref => refreshShare params (share params r₀ a) r_ref) ∘
          (fun r_h => partyRefreshRandomness params (Function.update r_other h r_h)) := by
    ext r_h
    exact congrFun (partyRefresh_eq_refreshShare params (share params r₀ a) _) _
  rw [hfun, ← PMF.map_comp, uniformOfFintype_map_partyRefreshRandomness_update params h r_other,
    uniformOfFintype_map_refreshShare]

private def addPairEquiv (R : Type*) [AddGroup R] : (R × R) ≃ (R × R) where
  toFun p := (p.fst, p.fst + p.snd)
  invFun p := (p.fst, -p.fst + p.snd)
  left_inv p := by
    rcases p with ⟨r₀, r_ref⟩
    simp
  right_inv p := by
    rcases p with ⟨r₀, r₁⟩
    simp

/-- For independent uniform `r₀` and `r_ref`, the pair `(r₀, r₀ + r_ref)` is uniformly
distributed on `Randomness params × Randomness params`. -/
theorem uniformOfFintype_bind_add_pair (params : Params F Party) :
    ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
      (PMF.uniformOfFintype (Randomness params)).map fun r_ref => (r₀, r₀ + r_ref)) =
      PMF.uniformOfFintype (Randomness params × Randomness params) := by
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_map (fun r₀ r_ref => (r₀, r₀ + r_ref))]
  exact PMF.uniformOfFintype_map_equiv (addPairEquiv (Randomness params))

/-- **Single-Epoch Markov Independence:** for a uniform initial sharing `share params r₀ a` and an
independent uniform zero-share refresh `r_ref`, the joint distribution of pre-refresh and
post-refresh shares equals the product of two independent draws from `shareDist params a`. -/
theorem eval_refreshPair_eq_prod_shareDist (params : Params F Party) (a : F) :
    ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
      (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
        (share params r₀ a, refreshShare params (share params r₀ a) r_ref)) =
      (shareDist params a).bind (fun s₀ => (shareDist params a).map fun s₁ => (s₀, s₁)) := by
  have hleft :
      ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
        (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
          (share params r₀ a, refreshShare params (share params r₀ a) r_ref)) =
        (PMF.uniformOfFintype (Randomness params × Randomness params)).map
          (fun p => (share params p.fst a, share params p.snd a)) := by
    have hcongr :
        ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
          (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
            (share params r₀ a, refreshShare params (share params r₀ a) r_ref)) =
          ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
            (PMF.uniformOfFintype (Randomness params)).map fun r_ref => (r₀, r₀ + r_ref)).map
            (fun p => (share params p.fst a, share params p.snd a)) := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, refreshShare_share]
    rw [hcongr, uniformOfFintype_bind_add_pair]
  have hright :
      ((shareDist params a).bind fun s₀ => (shareDist params a).map fun s₁ => (s₀, s₁)) =
        (PMF.uniformOfFintype (Randomness params × Randomness params)).map
          (fun p => (share params p.fst a, share params p.snd a)) := by
    simp only [shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [Cslib.Probability.PMF.uniformOfFintype_bind_map
      (fun r₀ r₁ => (share params r₀ a, share params r₁ a))]
  rw [hleft, hright]

/-- Any two unauthorized coalitions `I₀, I₁` (`I₀.card ≤ threshold`, `I₁.card ≤ threshold`)
observing pre-refresh and post-refresh shares respectively see a joint uniform distribution
independent of the secret `a`. -/
theorem eval_refreshPair_coalitionView_eq_uniform (params : Params F Party) [DecidableEq Party]
    (a : F) (I₀ I₁ : Finset Party)
    (hI₀ : I₀.card ≤ params.threshold) (hI₁ : I₁.card ≤ params.threshold) :
    ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
      (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
        (I₀.restrict (share params r₀ a),
          I₁.restrict (refreshShare params (share params r₀ a) r_ref))) =
      PMF.uniformOfFintype ((I₀ → F) × (I₁ → F)) := by
  have hmap :
      ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
        (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
          (I₀.restrict (share params r₀ a),
            I₁.restrict (refreshShare params (share params r₀ a) r_ref))) =
        ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
          (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
            (share params r₀ a, refreshShare params (share params r₀ a) r_ref)).map
          (fun sp => (I₀.restrict sp.fst, I₁.restrict sp.snd)) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hmap, eval_refreshPair_eq_prod_shareDist]
  simp only [shareDist, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have h0 :
      (PMF.uniformOfFintype (Randomness params)).map (fun r => I₀.restrict (share params r a)) =
        PMF.uniformOfFintype (I₀ → F) :=
    uniformOfFintype_map_restrict_share params I₀ hI₀ a
  have h1 :
      (PMF.uniformOfFintype (Randomness params)).map (fun r => I₁.restrict (share params r a)) =
        PMF.uniformOfFintype (I₁ → F) :=
    uniformOfFintype_map_restrict_share params I₁ hI₁ a
  have h0' :
      ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
        (PMF.uniformOfFintype (Randomness params)).map fun r₁ =>
          (I₀.restrict (share params r₀ a), I₁.restrict (share params r₁ a))) =
        ((PMF.uniformOfFintype (Randomness params)).map
          (fun r₀ => I₀.restrict (share params r₀ a))).bind fun v₀ =>
          ((PMF.uniformOfFintype (Randomness params)).map
            (fun r₁ => I₁.restrict (share params r₁ a))).map fun v₁ => (v₀, v₁) := by
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [h0', h0, h1, ← PMF.uniformOfFintype_prod]

end MarkovIndependence

section MobileAdversary

variable {F Party : Type*} [Field F] [Fintype Party]

/-! ### 5. Mobile-adversary information-theoretic privacy across `E` epochs -/

/-- Additive group homomorphism mapping initial randomness `r₀` and epoch refresh randomnesses
`δ : Fin E → Randomness params` to the cumulative randomness vector `epochRandomness params r₀ δ`.
-/
@[expose] def epochRandomnessHom (params : Params F Party) (E : ℕ) :
    (Randomness params × (Fin E → Randomness params)) →+ (Fin E → Randomness params) where
  toFun p := epochRandomness params p.fst p.snd
  map_zero' := by
    ext e k
    simp [epochRandomness]
  map_add' p₁ p₂ := by
    ext e k
    simp only [epochRandomness, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    abel

/-- `epochRandomnessHom params E` is surjective for every number of epochs `E : ℕ`. -/
theorem epochRandomnessHom_surjective (params : Params F Party) (E : ℕ) :
    Function.Surjective (epochRandomnessHom params E) := by
  intro ρ
  cases E with
  | zero =>
    exact ⟨(0, 0), Subsingleton.elim _ _⟩
  | succ n =>
    let r₀ : Randomness params := ρ 0
    let δ : Fin (n + 1) → Randomness params := fun k =>
      if hk : k.val + 1 < n + 1 then ρ ⟨k.val + 1, hk⟩ - ρ k else 0
    refine ⟨(r₀, δ), ?_⟩
    have hrec : ∀ (m : ℕ) (hm : m < n + 1),
        epochRandomnessHom params (n + 1) (r₀, δ) ⟨m, hm⟩ = ρ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact epochRandomness_zero params hm r₀ δ
      | succ m ih =>
        intro hm
        change epochRandomness params r₀ δ ⟨m + 1, hm⟩ = ρ ⟨m + 1, hm⟩
        rw [epochRandomness_succ params r₀ δ m hm]
        have hprev :
            epochRandomness params r₀ δ ⟨m, Nat.lt_of_succ_lt hm⟩ =
              ρ ⟨m, Nat.lt_of_succ_lt hm⟩ :=
          ih (Nat.lt_of_succ_lt hm)
        rw [hprev]
        simp only [δ, hm, ↓reduceDIte, add_sub_cancel]
    funext e
    exact hrec e.val e.isLt

/-- Under independent uniform initial randomness `r₀` and refresh randomnesses `δ`, the joint
distribution of cumulative randomness across all `E` epochs is `PMF.uniformOfFintype`. -/
theorem uniformOfFintype_map_epochRandomnessHom (params : Params F Party) [Fintype F] (E : ℕ) :
    (PMF.uniformOfFintype (Randomness params × (Fin E → Randomness params))).map
        (epochRandomnessHom params E) =
      PMF.uniformOfFintype (Fin E → Randomness params) :=
  Cslib.Probability.PMF.uniformOfFintype_map_addHom
    (epochRandomnessHom params E) (epochRandomnessHom_surjective params E)

variable [Fintype F]

/-- Cross-epoch mobile-adversary view experiment: epoch `0` shares secret `a` with uniform
randomness `r₀`, each transition refreshes with independent uniform zero-sharing randomness `δ e`,
and in every epoch `e : Fin E` the adversary observes
`(I e).restrict (epochShares params a r₀ δ e)`. -/
@[expose] noncomputable def mobileAdversaryViewDist (params : Params F Party)
    (E : ℕ) (I : Fin E → Finset Party) (a : F) :
    ProbComp (∀ e : Fin E, I e → F) :=
  PFunctor.FreeM.bind (ProbComp.uniform (Randomness params)) fun r₀ =>
    PFunctor.FreeM.map
      (fun δ (e : Fin E) (i : I e) => epochShares params a r₀ δ e i)
      (ProbComp.uniform (Fin E → Randomness params))

/-- **Cross-Epoch Product Uniformity:** when every epoch's corrupted coalition `I e` has size at
most `params.threshold` (even when `⋃ e, I e = Finset.univ`), the mobile adversary's full
cross-epoch view distribution is uniform on `∀ e : Fin E, I e → F`. -/
theorem eval_mobileAdversaryViewDist_eq_uniform (params : Params F Party) [DecidableEq Party]
    (E : ℕ) (I : Fin E → Finset Party) (hI : ∀ e, (I e).card ≤ params.threshold) (a : F) :
    ProbComp.eval (mobileAdversaryViewDist params E I a) =
      PMF.uniformOfFintype (∀ e : Fin E, I e → F) := by
  have heval :
      ProbComp.eval (mobileAdversaryViewDist params E I a) =
        ((PMF.uniformOfFintype (Randomness params × (Fin E → Randomness params))).map
          (epochRandomnessHom params E)).map
            (fun ρ (e : Fin E) (i : I e) => share params (ρ e) a i) := by
    rw [PMF.map_comp]
    simp only [mobileAdversaryViewDist, ProbComp.eval_freeMBind, ProbComp.eval_freeMMap,
      ProbComp.eval_uniform, Function.comp_def, epochShares, epochRandomnessHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Cslib.Probability.PMF.uniformOfFintype_bind_map
      (fun r₀ δ (e : Fin E) (i : I e) =>
        share params (epochRandomness params r₀ δ e) a i)]
  rw [heval, uniformOfFintype_map_epochRandomnessHom, ← PMF.pi_uniformOfFintype,
    ← Cslib.Probability.PMF.pi_map
      (fun _ : Fin E => PMF.uniformOfFintype (Randomness params))
      (fun e r (i : I e) => share params r a i)]
  have hcoord :
      (fun e : Fin E =>
        (PMF.uniformOfFintype (Randomness params)).map (fun r (i : I e) => share params r a i)) =
        fun e : Fin E => PMF.uniformOfFintype (I e → F) := by
    funext e
    exact uniformOfFintype_map_restrict_share params (I e) (hI e) a
  rw [hcoord, PMF.pi_uniformOfFintype]

/-- The mobile adversary's cross-epoch view distribution equals the independent product across
epochs `e : Fin E` of uniform distributions on `I e → F`. -/
theorem eval_mobileAdversaryViewDist_eq_pi_uniform (params : Params F Party) [DecidableEq Party]
    (E : ℕ) (I : Fin E → Finset Party) (hI : ∀ e, (I e).card ≤ params.threshold) (a : F) :
    ProbComp.eval (mobileAdversaryViewDist params E I a) =
      Cslib.Probability.PMF.pi (fun e : Fin E => PMF.uniformOfFintype (I e → F)) := by
  rw [eval_mobileAdversaryViewDist_eq_uniform params E I hI a, PMF.pi_uniformOfFintype]

/-- **Mobile-Adversary Information-Theoretic Privacy:** for all secrets `a₀, a₁ : F` and any
sequence of per-epoch unauthorized coalitions `I : Fin E → Finset Party` (`∀ e, (I e).card ≤ t`),
the mobile adversary's cross-epoch view distributions under `a₀` and `a₁` are identical. -/
theorem mobileAdversaryViewDist_eq (params : Params F Party)
    (E : ℕ) (I : Fin E → Finset Party) (hI : ∀ e, (I e).card ≤ params.threshold)
    (a₀ a₁ : F) :
    ProbComp.eval (mobileAdversaryViewDist params E I a₀) =
      ProbComp.eval (mobileAdversaryViewDist params E I a₁) := by
  classical
  rw [eval_mobileAdversaryViewDist_eq_uniform params E I hI a₀,
    eval_mobileAdversaryViewDist_eq_uniform params E I hI a₁]

variable [DecidableEq Party]

/-! ### 6. Multiparty mobile-adversary privacy with one honest participant per epoch -/

/-- Multiparty mobile-adversary view experiment: in each epoch `e : Fin E`, all parties other than
`h e` contribute arbitrary deterministic zero-polynomial randomness `advZero e j`, while the
honest party `h e` contributes fresh uniform randomness `r_honest e`. -/
@[expose] noncomputable def mobilePartyAdversaryViewDist (params : Params F Party)
    (E : ℕ) (I : Fin E → Finset Party) (h : Fin E → Party)
    (advZero : Fin E → Party → Randomness params) (a : F) :
    ProbComp (∀ e : Fin E, I e → F) :=
  PFunctor.FreeM.bind (ProbComp.uniform (Randomness params)) fun r₀ =>
    PFunctor.FreeM.map
      (fun r_honest (e : Fin E) (i : I e) =>
        epochShares params a r₀
          (fun e' => partyRefreshRandomness params
            (Function.update (advZero e') (h e') (r_honest e'))) e i)
      (ProbComp.uniform (Fin E → Randomness params))

/-- Full multiparty mobile-adversary transcript including both the corrupted parties' shares
and their own zero-sharing randomnesses in every epoch `e : Fin E`. -/
@[expose] noncomputable def mobilePartyFullTranscriptDist (params : Params F Party)
    (E : ℕ) (I : Fin E → Finset Party) (h : Fin E → Party)
    (advZero : Fin E → Party → Randomness params) (a : F) :
    ProbComp (∀ e : Fin E, (I e → F) × (I e → Randomness params)) :=
  PFunctor.FreeM.bind (ProbComp.uniform (Randomness params)) fun r₀ =>
    PFunctor.FreeM.map
      (fun r_honest (e : Fin E) =>
        let r_party := Function.update (advZero e) (h e) (r_honest e)
        let δ := fun e' => partyRefreshRandomness params
          (Function.update (advZero e') (h e') (r_honest e'))
        ((I e).restrict (epochShares params a r₀ δ e), (I e).restrict r_party))
      (ProbComp.uniform (Fin E → Randomness params))

/-- Replacing every party except `h e` by deterministic `advZero e` while `h e` samples uniformly
induces the exact same cross-epoch view distribution as `mobileAdversaryViewDist`. -/
theorem eval_mobilePartyAdversaryViewDist_eq_eval_mobileAdversaryViewDist
    (params : Params F Party) (E : ℕ) (I : Fin E → Finset Party)
    (h : Fin E → Party) (advZero : Fin E → Party → Randomness params) (a : F) :
    ProbComp.eval (mobilePartyAdversaryViewDist params E I h advZero a) =
      ProbComp.eval (mobileAdversaryViewDist params E I a) := by
  let shift (e : Fin E) : Randomness params :=
    ∑ j ∈ Finset.univ.erase (h e), advZero e j
  let equiv : (Fin E → Randomness params) ≃ (Fin E → Randomness params) :=
    Equiv.piCongrRight fun e => Equiv.addRight (shift e)
  have hdelta :
      ∀ (r_honest : Fin E → Randomness params) (e : Fin E),
        partyRefreshRandomness params (Function.update (advZero e) (h e) (r_honest e)) =
          equiv r_honest e := by
    intro r_honest e
    exact partyRefreshRandomness_update params (h e) (advZero e) (r_honest e)
  simp only [mobilePartyAdversaryViewDist, mobileAdversaryViewDist,
    ProbComp.eval_freeMBind, ProbComp.eval_freeMMap, ProbComp.eval_uniform]
  congr 1 with r₀ : 1
  have hcongr :
      (fun r_honest (e : Fin E) (i : I e) =>
        epochShares params a r₀
          (fun e' => partyRefreshRandomness params
            (Function.update (advZero e') (h e') (r_honest e'))) e i) =
        (fun δ (e : Fin E) (i : I e) => epochShares params a r₀ δ e i) ∘ equiv := by
    ext r_honest e i
    have hfun :
        (fun e' => partyRefreshRandomness params
          (Function.update (advZero e') (h e') (r_honest e'))) = equiv r_honest :=
      funext (hdelta r_honest)
    simp only [Function.comp_def, hfun]
  rw [hcongr, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv equiv]

/-- The multiparty mobile-adversary view distribution is uniform on `∀ e : Fin E, I e → F`. -/
theorem eval_mobilePartyAdversaryViewDist_eq_uniform
    (params : Params F Party) (E : ℕ) (I : Fin E → Finset Party)
    (hI : ∀ e, (I e).card ≤ params.threshold)
    (h : Fin E → Party) (advZero : Fin E → Party → Randomness params) (a : F) :
    ProbComp.eval (mobilePartyAdversaryViewDist params E I h advZero a) =
      PMF.uniformOfFintype (∀ e : Fin E, I e → F) := by
  rw [eval_mobilePartyAdversaryViewDist_eq_eval_mobileAdversaryViewDist,
    eval_mobileAdversaryViewDist_eq_uniform params E I hI a]

/-- **Multiparty Mobile-Adversary Information-Theoretic Privacy:** even when up to `t` corrupted
parties choose arbitrary deterministic zero-polynomials `advZero e j` in each epoch and only a
single honest party `h e` contributes uniform randomness, the mobile adversary's cross-epoch view
distribution is identical for all secrets `a₀, a₁ : F`. -/
theorem mobilePartyAdversaryViewDist_eq
    (params : Params F Party) (E : ℕ) (I : Fin E → Finset Party)
    (hI : ∀ e, (I e).card ≤ params.threshold)
    (h : Fin E → Party) (advZero : Fin E → Party → Randomness params) (a₀ a₁ : F) :
    ProbComp.eval (mobilePartyAdversaryViewDist params E I h advZero a₀) =
      ProbComp.eval (mobilePartyAdversaryViewDist params E I h advZero a₁) := by
  rw [eval_mobilePartyAdversaryViewDist_eq_uniform params E I hI h advZero a₀,
    eval_mobilePartyAdversaryViewDist_eq_uniform params E I hI h advZero a₁]

/-- Even when the mobile adversary also records the corrupted parties' own zero-sharing
randomnesses `(I e).restrict r_party` in each epoch `e` (assuming the honest contributor
`h e ∉ I e`), the full cross-epoch transcript distribution is identically equal for all secrets
`a₀, a₁ : F`. -/
theorem mobilePartyFullTranscriptDist_eq
    (params : Params F Party) (E : ℕ) (I : Fin E → Finset Party)
    (hI : ∀ e, (I e).card ≤ params.threshold)
    (h : Fin E → Party) (hh : ∀ e, h e ∉ I e)
    (advZero : Fin E → Party → Randomness params) (a₀ a₁ : F) :
    ProbComp.eval (mobilePartyFullTranscriptDist params E I h advZero a₀) =
      ProbComp.eval (mobilePartyFullTranscriptDist params E I h advZero a₁) := by
  let liftAdv :
      (∀ e : Fin E, I e → F) → ∀ e : Fin E, (I e → F) × (I e → Randomness params) :=
    fun v e => (v e, (I e).restrict (advZero e))
  have hlaw (a : F) :
      ProbComp.eval (mobilePartyFullTranscriptDist params E I h advZero a) =
        (ProbComp.eval (mobilePartyAdversaryViewDist params E I h advZero a)).map liftAdv := by
    simp only [mobilePartyFullTranscriptDist, mobilePartyAdversaryViewDist,
      ProbComp.eval_freeMBind, ProbComp.eval_freeMMap, ProbComp.eval_uniform,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1 with r₀ : 1
    congr 1 with r_honest : 1
    funext e
    refine Prod.ext rfl ?_
    ext ⟨i, hi⟩
    have hne : i ≠ h e := fun heq => hh e (heq ▸ hi)
    simp [liftAdv, Finset.restrict, Function.update_of_ne hne]
  rw [hlaw a₀, hlaw a₁, mobilePartyAdversaryViewDist_eq params E I hI h advZero a₀ a₁]

end MobileAdversary

end Cslib.Crypto.Protocols.SecretSharing.Shamir
