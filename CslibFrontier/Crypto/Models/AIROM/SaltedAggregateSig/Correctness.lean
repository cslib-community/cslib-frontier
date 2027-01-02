/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs

/-!
# Exact Signing, Aggregation, Re-Aggregation, and Verification Correctness

Proves exact correctness, order-invariance, incremental re-aggregation, hierarchical list
aggregation, multi-signer honest aggregation, multiset aggregation, and uniqueness for salted BGLS
multi-message aggregate signatures (`Cslib.Crypto.AIROM.SaltedAggregateSig`).

## Main results

* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_sign`: single honest signature correctness.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_perm`: permutation invariance of aggregate
  verification.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_combineTwo`: incremental re-aggregation of
  any two valid individual or aggregate signatures on disjoint entry lists.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_combine_of_verify`: hierarchical list
  aggregation of arbitrary verified individual or aggregate signatures.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerify_combine_sign`: direct multi-signer honest
  signing and aggregation correctness.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerifyMultiset_coe`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggVerifyMultiset_combineMultiset_of_verify`:
  multiset verification compatibility and multiset aggregation correctness.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.saltedAggSig_unique`: aggregate signature uniqueness when
  `sigma |-> pair sigma g1` is injective.
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

section Correctness

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Exact single-signature verification correctness. -/
@[simp] public theorem saltedAggVerify_sign [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (sk : F) (a : Salt) (m : M) :
    saltedAggVerify pair g₁ H a [⟨sk • g₁, m⟩] (saltedAggSign g₁ H sk a m) = true := by
  simp [saltedAggVerify, saltedAggSign, map_smul]

/-- Order invariance: permuting the `(pk, msg)` list preserves aggregate verification. -/
public theorem saltedAggVerify_perm [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt)
    {items₁ items₂ : List (SaltedAggEntry G₁ M)} (hperm : items₁.Perm items₂)
    (sig : SaltedAggSig Salt G₀) :
    saltedAggVerify pair g₁ H a items₁ sig = saltedAggVerify pair g₁ H a items₂ sig := by
  simp only [saltedAggVerify, decide_eq_decide]
  rw [hperm.nodup_iff, (hperm.map _).sum_eq]

/-- **Incremental Re-Aggregation Correctness.** Combining any two verified (individual or
aggregate) signatures on disjoint item lists via `saltedAggCombineTwo` verifies on `items1 ++
items2`. -/
public theorem saltedAggVerify_combineTwo [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt)
    {items₁ items₂ : List (SaltedAggEntry G₁ M)} {sig₁ sig₂ : SaltedAggSig Salt G₀}
    (h₁ : saltedAggVerify pair g₁ H a items₁ sig₁ = true)
    (h₂ : saltedAggVerify pair g₁ H a items₂ sig₂ = true)
    (hdisj : List.Disjoint items₁ items₂) :
    saltedAggVerify pair g₁ H a (items₁ ++ items₂) (saltedAggCombineTwo sig₁ sig₂) = true := by
  rw [saltedAggVerify, decide_eq_true_eq] at h₁ h₂ ⊢
  rcases h₁ with ⟨hn₁, hs₁, hp₁⟩
  rcases h₂ with ⟨hn₂, _, hp₂⟩
  refine ⟨List.nodup_append.mpr ⟨hn₁, hn₂, List.disjoint_iff_ne.mp hdisj⟩, hs₁, ?_⟩
  simp only [saltedAggCombineTwo, map_add, LinearMap.add_apply, hp₁, hp₂, List.map_append,
    List.sum_append]

/-- **Hierarchical List Aggregation Correctness.** Aggregating any list of verified (individual or
already-aggregated) signatures whose concatenated entries have no duplicates produces a verified
aggregate signature on the flattened entry list. -/
public theorem saltedAggVerify_combine_of_verify [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt)
    (batches : List (List (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀))
    (hnodup : (batches.map Prod.fst).flatten.Nodup)
    (hver : ∀ b ∈ batches, saltedAggVerify pair g₁ H a b.1 b.2 = true) :
    saltedAggVerify pair g₁ H a (batches.map Prod.fst).flatten
      (saltedAggCombine a (batches.map Prod.snd)) = true := by
  induction batches with
  | nil => simp [saltedAggVerify, saltedAggCombine]
  | cons hd tl ih =>
    have hhd := hver hd List.mem_cons_self
    rcases List.nodup_append.mp (by simpa using hnodup) with ⟨_, htlN, hdisjN⟩
    have htl := ih htlN fun b hb => hver b (List.mem_cons_of_mem hd hb)
    have hcomb := saltedAggVerify_combineTwo pair g₁ H a hhd htl (List.disjoint_iff_ne.mpr hdisjN)
    rcases decide_eq_true_eq.mp hhd with ⟨_, hsalt, _⟩
    simpa [saltedAggCombine, saltedAggCombineTwo, hsalt] using hcomb

/-- **Multi-Signer Honest Aggregation Correctness.** Aggregating honest individual signatures for
any list of `(sk, msg)` pairs whose resulting `(sk * g1, msg)` entries are pairwise distinct
verifies under `saltedAggVerify`. -/
public theorem saltedAggVerify_combine_sign [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt) (signers : List (F × M))
    (hnodup : (signers.map fun p => (⟨p.1 • g₁, p.2⟩ : SaltedAggEntry G₁ M)).Nodup) :
    saltedAggVerify pair g₁ H a (signers.map fun p => ⟨p.1 • g₁, p.2⟩)
      (saltedAggCombine a (signers.map fun p => saltedAggSign g₁ H p.1 a p.2)) = true := by
  let batches : List (List (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀) :=
    signers.map fun p => ([⟨p.1 • g₁, p.2⟩], saltedAggSign g₁ H p.1 a p.2)
  have hflat : (batches.map Prod.fst).flatten = signers.map fun p => ⟨p.1 • g₁, p.2⟩ := by
    clear hnodup
    induction signers with
    | nil => rfl
    | cons hd tl ih =>
      simp only [batches, List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
      exact congrArg _ ih
  have hsigs : batches.map Prod.snd = signers.map fun p => saltedAggSign g₁ H p.1 a p.2 := by
    simp [batches, List.map_map, Function.comp_def]
  rw [← hflat, ← hsigs]
  refine saltedAggVerify_combine_of_verify pair g₁ H a batches (hflat ▸ hnodup) ?_
  intro b hb
  rcases List.mem_map.mp hb with ⟨⟨sk, m⟩, _, rfl⟩
  exact saltedAggVerify_sign pair g₁ H sk a m

/-- Multiset verification coincides with list verification on list coercions. -/
public theorem saltedAggVerifyMultiset_coe [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt)
    (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) :
    saltedAggVerifyMultiset pair g₁ H a (items : Multiset (SaltedAggEntry G₁ M)) sig =
      saltedAggVerify pair g₁ H a items sig := by
  simp [saltedAggVerifyMultiset, saltedAggVerify]

/-- **Multiset Aggregation Correctness.** Aggregating any multiset of verified (individual or
aggregate) signatures whose combined entry multiset is duplicate-free verifies under
`saltedAggVerifyMultiset`. -/
public theorem saltedAggVerifyMultiset_combineMultiset_of_verify [DecidableEq Salt]
    [DecidableEq G₁] [DecidableEq M] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt)
    (batches : Multiset (Multiset (SaltedAggEntry G₁ M) × SaltedAggSig Salt G₀))
    (hnodup : (batches.bind Prod.fst).Nodup)
    (hver : ∀ b ∈ batches, saltedAggVerifyMultiset pair g₁ H a b.1 b.2 = true) :
    saltedAggVerifyMultiset pair g₁ H a (batches.bind Prod.fst)
      (saltedAggCombineMultiset a (batches.map Prod.snd)) = true := by
  classical
  simp only [saltedAggVerifyMultiset, saltedAggCombineMultiset, decide_eq_true_eq] at hver ⊢
  refine ⟨hnodup, trivial, ?_⟩
  induction batches using Multiset.induction_on with
  | zero => simp
  | cons hd tl ih =>
    rcases hver hd (Multiset.mem_cons_self _ _) with ⟨_, _, hpairHd⟩
    rcases Multiset.nodup_add.mp (by simpa using hnodup) with ⟨_, htlN, _⟩
    have htl := ih htlN fun b hb => hver b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind, Multiset.map_add,
      Multiset.sum_add, map_add, LinearMap.add_apply, hpairHd, htl]

/-- **Aggregate Signature Uniqueness.** When `sigma |-> pair sigma g1` is injective, any two
verified aggregate signatures for the same `(a, items)` are identical. -/
public theorem saltedAggSig_unique [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq Gₜ] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (H : Salt × SaltedAggEntry G₁ M → G₀) (a : Salt) (items : List (SaltedAggEntry G₁ M))
    {sig₁ sig₂ : SaltedAggSig Salt G₀}
    (h₁ : saltedAggVerify pair g₁ H a items sig₁ = true)
    (h₂ : saltedAggVerify pair g₁ H a items sig₂ = true) :
    sig₁ = sig₂ := by
  simp only [saltedAggVerify, decide_eq_true_eq] at h₁ h₂
  rcases h₁ with ⟨_, hs₁, hp₁⟩
  rcases h₂ with ⟨_, hs₂, hp₂⟩
  cases sig₁
  cases sig₂
  congr
  · exact hs₁.trans hs₂.symm
  · exact hpair (hp₁.trans hp₂.symm)

end Correctness

end Cslib.Crypto.AIROM.SaltedAggregateSig
