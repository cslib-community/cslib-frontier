/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Game.MultiUser.Forgery
public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import CslibFrontier.Crypto.Primitives.PRP.Finite
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-User AEAD Usage Limits (`draft-irtf-cfrg-aead-limits`)

This module formalizes concrete multi-user `(u, q, ℓ, v)` usage-limit bounds for AEAD schemes
following the IRTF CFRG AEAD usage-limits analysis (`draft-irtf-cfrg-aead-limits`; exact draft
section and page locators are not verified against a local PDF).

## Scope and exact models

1. **Usage profiles and explicit CFRG terms (`AEADUsageProfile`):**
   - `ctrBirthdayTerm q ℓ n := ((q * ℓ).choose 2) / 2^n` (per-user block-cipher PRP/PRF birthday
     term for `q` messages of at most `ℓ` `n`-bit blocks),
   - `multiUserBirthdayTerm u q ℓ n := u * ctrBirthdayTerm q ℓ n` (`u`-user hybrid birthday sum),
   - `multiUserKeyCollisionTerm u k := u.choose 2 / 2^k` (probability that two of `u` independent
     uniform `k`-bit keys collide),
   - `ghashForgeryTerm v ℓ t := v * (ℓ + 1) / 2^t` and
     `polyvalSivForgeryTerm v ℓ t := v * (2 * (ℓ + 1)) / 2^t` (`v`-attempt polynomial-MAC and
     RFC 8452 `POLYVAL`-SIV forgery terms, **independent of the user count `u`**).
2. **Multi-user key-collision probability (`prob_keys_not_injective_le`):**
   - Exact birthday upper bound `≤ u.choose 2 / |K|` for `u` independent uniform keys, specialized
     to 128-bit (`FixedBytes 16`) and 256-bit (`FixedBytes 32`) keys, together with defensive
     lower bounds (`prob_keys_not_injective_eq_one_of_gt` when `u > |K|` and
     `prob_keys_not_injective_ge_of_two_le` when `2 ≤ u`).
3. **Multi-user block-cipher confidentiality (`multiKeyBlockCipher_advantage_le`):**
   - Combines `PRF.multiKeyAdvantage_le_sum` (with the already-certified multi-key reduction
     `PRF.multiKeyReduction`) and `PRP.prfAdvantage_le_advantage_add` to bound `u`-user multi-key
     block-cipher PRF advantage by the sum of `u` single-key PRP advantages plus
     `u * Q.choose 2 / |D|`, specialized to 128-bit block ciphers at `Q = q * ℓ`
     (`multiKeyBlockCipher128_advantage_le_blocks`).
4. **Multi-user `v`-verification-query integrity (`succProbability_muVerify_le_mul_v`):**
   - Models an arbitrary adaptive adversary interacting with `u` independent users through an
     encryption channel (cost `0`) and a verification channel (cost `1`, budget `v`). Whenever each
     fresh verification step accepts with probability at most `ε` conditioned on the prior state,
     any adversary making at most `v` verification queries across all `u` users forges with
     probability at most `v * ε` — **independent of `u` and `q`**.
   - Instantiates this directly for:
     - `u`-user fresh-key `ghash128` verification (`succProbability_muGhashVerify_le`:
       `≤ ghashForgeryTerm v ℓ 128`), and
     - `u`-user RFC 8452 `POLYVAL` SIV tag verification (`succProbability_muPolyvalSivVerify_le`:
       `≤ polyvalSivForgeryTerm v ℓ 128`).
   - Also lifts computational single-user nonce-based ciphertext integrity to `u` users via the
     generic certified guessing reduction `MUForgeSpec.muForgeToSingle`
     (`nonceIntCtxtForgeSpec`, `succProbability_muNonceForge_le_mul_unif`,
     `isOraclePPT_muNonceForgeToSingle`).
5. **Concrete CFRG numerical safety regimes and defensive saturation theorems:**
   - Proves concrete `< 2^{-32}` / `< 2^{-43}` / `< 2^{-79}` safety bounds for standard 128-bit
     and 256-bit AEAD deployment parameters.
   - Proves defensive limit-violation theorems showing that exceeding the birthday or tag-forgery
     thresholds saturates `ctrBirthdayTerm ≥ 1/2`, `multiUserKeyCollisionTerm ≥ 1/2`, and
     `ghashForgeryTerm ≥ 1` (including short 32-bit truncated tags at `v = 2^24, ℓ = 2^8`).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.AEADUsageProfile`
* `Cslib.Crypto.Protocols.AEAD.Committing.ctrBirthdayTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserBirthdayTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserKeyCollisionTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashForgeryTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyvalSivForgeryTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cfrgConfidentialityTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cfrgIntegrityTerm`
* `Cslib.Crypto.Protocols.AEAD.Committing.MUVerifyState`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muVerifyOracle`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muVerifyExperiment`,
  `Cslib.Crypto.Protocols.AEAD.Committing.IsVerifyQueryBounded`
* `Cslib.Crypto.Protocols.AEAD.Committing.nonceIntCtxtForgeSpec`

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_fixedBytes_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_eq_one_of_gt`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_ge_of_two_le`
* `Cslib.Crypto.Protocols.AEAD.Committing.multiKeyBlockCipher_advantage_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiKeyBlockCipher128_advantage_le_blocks`
* `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muVerify_le_mul_v`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muGhashVerify_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muPolyvalSivVerify_le`
* `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muNonceForge_le_mul_unif`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPT_muNonceForgeToSingle`
* `Cslib.Crypto.Protocols.AEAD.Committing.cfrg_aes128_singleUser_safe`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cfrg_aes256_multiUser_safe`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ctrBirthdayTerm_ge_half_of_limit_exceeded`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserKeyCollisionTerm_ge_half_of_limit_exceeded`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashForgeryTerm_ge_one_of_limit_exceeded`

## References

* IRTF CFRG, *Usage Limits on AEAD Algorithms* (`draft-irtf-cfrg-aead-limits`; draft section and
  page locators not verified against a local PDF).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.4.3 (PRP/PRF switching lemma, Theorem 4.4) and Section 9.5 (nonce-based AEAD).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib.Crypto Cslib.Crypto.NonceCipher Probability Turing.MultiTapeTM
open scoped BigOperators NNReal ENNReal

/-! ### 1. Usage profiles and explicit CFRG `(u, q, ℓ, v)` bound terms -/

/-- Parameter profile for multi-user AEAD usage-limit bounds (`draft-irtf-cfrg-aead-limits`):
`users` (`u`), per-user encryption queries `encQueries` (`q`), maximum blocks per message/AD
`maxBlocks` (`ℓ`), total verification attempts `verifyQueries` (`v`), key length `keyBits` (`k`),
block size `blockBits` (`n`), and authentication tag size `tagBits` (`t`). -/
@[ext]
structure AEADUsageProfile where
  /-- Number of independent users / keys (`u`). -/
  users : ℕ
  /-- Encryption queries per user (`q`). -/
  encQueries : ℕ
  /-- Maximum number of `n`-bit blocks per encrypted or verified message/AD (`ℓ`). -/
  maxBlocks : ℕ
  /-- Total decryption / forgery verification attempts across all users (`v`). -/
  verifyQueries : ℕ
  /-- Symmetric key bit length (`k`, e.g., `128` or `256`). -/
  keyBits : ℕ
  /-- Block cipher block size in bits (`n`, e.g., `128`). -/
  blockBits : ℕ
  /-- Authentication tag bit length (`t`, e.g., `128`). -/
  tagBits : ℕ
  deriving DecidableEq, Repr

/-- Per-user CTR / PRP-to-PRF birthday term `((q * ℓ).choose 2) / 2^n` for `q` encryptions of
length at most `ℓ` `n`-bit blocks. -/
@[expose]
noncomputable def ctrBirthdayTerm (q ℓ n : ℕ) : ℝ :=
  (((q * ℓ).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ n

/-- Multi-user CTR / PRP-to-PRF birthday term `u * ((q * ℓ).choose 2) / 2^n` across `u`
independent users. -/
@[expose]
noncomputable def multiUserBirthdayTerm (u q ℓ n : ℕ) : ℝ :=
  (u : ℝ) * ctrBirthdayTerm q ℓ n

/-- Multi-user key-collision birthday term `u.choose 2 / 2^k` for `u` independent uniform
`k`-bit keys. -/
@[expose]
noncomputable def multiUserKeyCollisionTerm (u k : ℕ) : ℝ :=
  ((u.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ k

/-- Multi-user `v`-attempt polynomial-MAC (`GHASH`-style) forgery term `v * (ℓ + 1) / 2^t`
(independent of the user count `u`). -/
@[expose]
noncomputable def ghashForgeryTerm (v ℓ t : ℕ) : ℝ :=
  (v : ℝ) * (((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t)

/-- Multi-user `v`-attempt RFC 8452 `POLYVAL`-SIV forgery term `v * (2 * (ℓ + 1)) / 2^t`
accounting for the 1-bit MSB mask (independent of the user count `u`). -/
@[expose]
noncomputable def polyvalSivForgeryTerm (v ℓ t : ℕ) : ℝ :=
  (v : ℝ) * (((2 * (ℓ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ t)

/-- Combined multi-user confidentiality usage-limit term for profile `p`: key-collision birthday
term plus `u`-user block-cipher birthday term. -/
@[expose]
noncomputable def cfrgConfidentialityTerm (p : AEADUsageProfile) : ℝ :=
  multiUserKeyCollisionTerm p.users p.keyBits +
    multiUserBirthdayTerm p.users p.encQueries p.maxBlocks p.blockBits

/-- Multi-user polynomial-MAC integrity usage-limit term for profile `p`. -/
@[expose]
noncomputable def cfrgIntegrityTerm (p : AEADUsageProfile) : ℝ :=
  ghashForgeryTerm p.verifyQueries p.maxBlocks p.tagBits

/-- `ctrBirthdayTerm` is nonnegative. -/
theorem ctrBirthdayTerm_nonneg (q ℓ n : ℕ) : 0 ≤ ctrBirthdayTerm q ℓ n := by
  unfold ctrBirthdayTerm
  positivity

/-- `multiUserBirthdayTerm` is nonnegative. -/
theorem multiUserBirthdayTerm_nonneg (u q ℓ n : ℕ) : 0 ≤ multiUserBirthdayTerm u q ℓ n := by
  unfold multiUserBirthdayTerm
  exact mul_nonneg (Nat.cast_nonneg _) (ctrBirthdayTerm_nonneg q ℓ n)

/-- `multiUserKeyCollisionTerm` is nonnegative. -/
theorem multiUserKeyCollisionTerm_nonneg (u k : ℕ) : 0 ≤ multiUserKeyCollisionTerm u k := by
  unfold multiUserKeyCollisionTerm
  positivity

/-- `ghashForgeryTerm` is nonnegative. -/
theorem ghashForgeryTerm_nonneg (v ℓ t : ℕ) : 0 ≤ ghashForgeryTerm v ℓ t := by
  unfold ghashForgeryTerm
  positivity

/-- `polyvalSivForgeryTerm` is nonnegative. -/
theorem polyvalSivForgeryTerm_nonneg (v ℓ t : ℕ) : 0 ≤ polyvalSivForgeryTerm v ℓ t := by
  unfold polyvalSivForgeryTerm
  positivity

/-- `ctrBirthdayTerm` vanishes when `q = 0`. -/
@[simp, scoped grind =]
theorem ctrBirthdayTerm_zero_left (ℓ n : ℕ) : ctrBirthdayTerm 0 ℓ n = 0 := by
  simp [ctrBirthdayTerm]

/-- `multiUserBirthdayTerm` vanishes when `u = 0`. -/
@[simp, scoped grind =]
theorem multiUserBirthdayTerm_zero_users (q ℓ n : ℕ) : multiUserBirthdayTerm 0 q ℓ n = 0 := by
  simp [multiUserBirthdayTerm]

/-- `multiUserKeyCollisionTerm` vanishes for at most one user (`u = 0` or `u = 1`). -/
@[simp, scoped grind =]
theorem multiUserKeyCollisionTerm_one (k : ℕ) : multiUserKeyCollisionTerm 1 k = 0 := by
  simp [multiUserKeyCollisionTerm]

/-- `ghashForgeryTerm` vanishes when `v = 0`. -/
@[simp, scoped grind =]
theorem ghashForgeryTerm_zero (ℓ t : ℕ) : ghashForgeryTerm 0 ℓ t = 0 := by
  simp [ghashForgeryTerm]

/-- `polyvalSivForgeryTerm` equals twice `ghashForgeryTerm`. -/
theorem polyvalSivForgeryTerm_eq_two_mul_ghashForgeryTerm (v ℓ t : ℕ) :
    polyvalSivForgeryTerm v ℓ t = 2 * ghashForgeryTerm v ℓ t := by
  unfold polyvalSivForgeryTerm ghashForgeryTerm
  push_cast
  ring

scoped grind_pattern ctrBirthdayTerm_nonneg => ctrBirthdayTerm q ℓ n
scoped grind_pattern multiUserBirthdayTerm_nonneg => multiUserBirthdayTerm u q ℓ n
scoped grind_pattern multiUserKeyCollisionTerm_nonneg => multiUserKeyCollisionTerm u k
scoped grind_pattern ghashForgeryTerm_nonneg => ghashForgeryTerm v ℓ t
scoped grind_pattern polyvalSivForgeryTerm_nonneg => polyvalSivForgeryTerm v ℓ t

/-! ### 2. Multi-user key-collision birthday bound -/

section KeyCollision

private theorem card_ordered_pairs_fin (u : ℕ) :
    (Finset.univ.filter fun p : Fin u × Fin u => p.1.val < p.2.val).card = u.choose 2 := by
  induction u with
  | zero => simp
  | succ u ih =>
    let S := Finset.univ.filter fun p : Fin (u + 1) × Fin (u + 1) => p.1.val < p.2.val
    let S_old := S.filter fun p => p.2.val < u
    let S_new := S.filter fun p => ¬ p.2.val < u
    have hsplit : S.card = S_old.card + S_new.card :=
      (Finset.card_filter_add_card_filter_not (s := S) (fun p => p.2.val < u)).symm
    have hold : S_old.card = u.choose 2 := by
      rw [← ih]
      refine Finset.card_bij
        (fun p hp => (⟨p.1.val, by
          simp only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩,
          ⟨p.2.val, by
          simp only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2⟩))
        ?_ ?_ ?_
      · intro p hp
        simp only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        refine ⟨(a.castSucc, b.castSucc), ?_, by ext <;> rfl⟩
        simp only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨hab, b.isLt⟩
    have hnew : S_new.card = u := by
      have hbij : S_new.card = Fintype.card (Fin u) := by
        refine Finset.card_bij
          (fun p hp => (⟨p.1.val, by
            simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            omega⟩ : Fin u))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          simp only [Fin.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
        · intro a _
          refine ⟨(a.castSucc, Fin.last u), ?_, Fin.ext rfl⟩
          simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
            Fin.val_last]
          exact ⟨a.isLt, Nat.lt_irrefl u⟩
      exact hbij.trans (Fintype.card_fin u)
    rw [hsplit, hold, hnew, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem prob_pair_eq_uniform {u : ℕ} {K : Type} [Fintype K] [Nonempty K]
    {i j : Fin u} (hij : i ≠ j) :
    (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure {keys : Fin u → K | keys i = keys j} =
      (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  have hmeas :
      (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure {keys : Fin u → K | keys i = keys j} =
        ∑' keys : Fin u → K,
          ({keys : Fin u → K | keys i = keys j}.indicator
            (PMF.uniformOfFintype (Fin u → K))) keys :=
    PMF.toOuterMeasure_apply _ _
  rw [hmeas, tsum_fintype]
  let S : Finset (Fin u → K) := Finset.univ.filter fun keys => keys i = keys j
  have hsum : (∑ keys : Fin u → K,
      ({keys : Fin u → K | keys i = keys j}.indicator
        (PMF.uniformOfFintype (Fin u → K))) keys) =
      (S.card : ℝ≥0∞) * (Fintype.card (Fin u → K) : ℝ≥0∞)⁻¹ := by
    calc
      (∑ keys : Fin u → K,
          ({keys : Fin u → K | keys i = keys j}.indicator
            (PMF.uniformOfFintype (Fin u → K))) keys)
          = ∑ keys : Fin u → K,
              if keys i = keys j then (Fintype.card (Fin u → K) : ℝ≥0∞)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun keys _ => ?_
            by_cases hkeys : keys i = keys j <;>
              simp [Set.indicator, Set.mem_ofPred_eq, hkeys, PMF.uniformOfFintype_apply]
      _ = ∑ _keys ∈ S, (Fintype.card (Fin u → K) : ℝ≥0∞)⁻¹ := by
            rw [← Finset.sum_filter]
      _ = (S.card : ℝ≥0∞) * (Fintype.card (Fin u → K) : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  let Rest := {x : Fin u // x ≠ j} → K
  have hcardS : S.card = Fintype.card Rest := by
    refine Finset.card_bij (fun keys _ => fun x : {x : Fin u // x ≠ j} => keys x.val)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro f hf g hg hfg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
      funext x
      by_cases hx : x = j
      · subst hx
        rw [← hf, ← hg]
        exact congrFun hfg ⟨i, hij⟩
      · exact congrFun hfg ⟨x, hx⟩
    · intro r _
      refine ⟨fun x => if hx : x = j then r ⟨i, hij⟩ else r ⟨x, hx⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hij, ↓reduceDIte]
      · funext ⟨x, hx⟩
        simp [hx]
  have hcardAll : Fintype.card (Fin u → K) = Fintype.card K * Fintype.card Rest := by
    have heq : (Fin u → K) ≃ K × Rest :=
      { toFun := fun f => (f j, fun x => f x.val)
        invFun := fun p x => if hx : x = j then p.1 else p.2 ⟨x, hx⟩
        left_inv := fun f => funext fun x => by by_cases hx : x = j <;> simp [hx]
        right_inv := fun ⟨k, r⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by simp [hx]) }
    simpa only [Fintype.card_prod] using Fintype.card_congr heq
  rw [hcardS, hcardAll, Nat.cast_mul]
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hR0 : (Fintype.card Rest : ℝ≥0∞) ≠ 0 := by
    have : Nonempty Rest := ⟨fun _ => Classical.arbitrary K⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_left_comm, ENNReal.mul_inv_cancel hR0 (ENNReal.natCast_ne_top _), mul_one]

/-- **Multi-user key-collision birthday bound**: when `u` users independently draw uniform keys
from `K`, the probability that any two distinct users receive the same key is at most
`u.choose 2 / |K|`. -/
theorem prob_keys_not_injective_le {u : ℕ} {K : Type} [Fintype K] [Nonempty K] :
    ((PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
        {keys : Fin u → K | ¬ Function.Injective keys}).toReal ≤
      ((u.choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let pairs := Finset.univ.filter fun p : Fin u × Fin u => p.1.val < p.2.val
  have hsub : {keys : Fin u → K | ¬ Function.Injective keys} ⊆
      ⋃ p ∈ pairs, {keys : Fin u → K | keys p.1 = keys p.2} := by
    intro keys hnot
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hnot
    rcases hnot with ⟨i, j, heq, hne⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne (fun h : i.val = j.val => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨(i, j), by simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt,
        heq⟩
    · exact ⟨(j, i), by simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hgt,
        heq.symm⟩
  have henn : (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
        {keys : Fin u → K | ¬ Function.Injective keys} ≤
      ((u.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    calc
      (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
          {keys : Fin u → K | ¬ Function.Injective keys}
          ≤ (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
              (⋃ p ∈ pairs, {keys : Fin u → K | keys p.1 = keys p.2}) :=
            MeasureTheory.measure_mono hsub
      _ ≤ ∑ p ∈ pairs, (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
            {keys : Fin u → K | keys p.1 = keys p.2} :=
            MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _p ∈ pairs, (Fintype.card K : ℝ≥0∞)⁻¹ := by
            refine Finset.sum_congr rfl fun p hp => ?_
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact prob_pair_eq_uniform (fun heq => by rw [heq] at hp; exact Nat.lt_irrefl _ hp)
      _ = (pairs.card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((u.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
            rw [card_ordered_pairs_fin]
  have hfin : ((u.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  calc
    ((PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
        {keys : Fin u → K | ¬ Function.Injective keys}).toReal
        ≤ (((u.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹).toReal :=
          ENNReal.toReal_mono hfin henn
    _ = ((u.choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Multi-user key-collision birthday bound for `k`-byte keys (`FixedBytes k`, `8 * k` bits):
`≤ multiUserKeyCollisionTerm u (8 * k)`. -/
theorem prob_keys_not_injective_fixedBytes_le (u k : ℕ) :
    ((PMF.uniformOfFintype (Fin u → FixedBytes k)).toOuterMeasure
        {keys : Fin u → FixedBytes k | ¬ Function.Injective keys}).toReal ≤
      multiUserKeyCollisionTerm u (8 * k) := by
  have hcard : Fintype.card (FixedBytes k) = 2 ^ (8 * k) := by
    simp only [FixedBytes, Byte, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.pow_mul]
  simpa only [multiUserKeyCollisionTerm, hcard, Nat.cast_pow, Nat.cast_ofNat] using
    prob_keys_not_injective_le (u := u) (K := FixedBytes k)

/-- Multi-user key-collision bound for 128-bit keys (`FixedBytes 16`): `≤ u.choose 2 / 2^128`. -/
theorem prob_keys_not_injective_aes128_le (u : ℕ) :
    ((PMF.uniformOfFintype (Fin u → FixedBytes 16)).toOuterMeasure
        {keys : Fin u → FixedBytes 16 | ¬ Function.Injective keys}).toReal ≤
      multiUserKeyCollisionTerm u 128 :=
  prob_keys_not_injective_fixedBytes_le u 16

/-- Multi-user key-collision bound for 256-bit keys (`FixedBytes 32`): `≤ u.choose 2 / 2^256`. -/
theorem prob_keys_not_injective_aes256_le (u : ℕ) :
    ((PMF.uniformOfFintype (Fin u → FixedBytes 32)).toOuterMeasure
        {keys : Fin u → FixedBytes 32 | ¬ Function.Injective keys}).toReal ≤
      multiUserKeyCollisionTerm u 256 :=
  prob_keys_not_injective_fixedBytes_le u 32

/-- **Defensive pigeonhole witness**: whenever the user count exceeds the key space (`|K| < u`),
a multi-user key collision occurs with probability `1`. -/
theorem prob_keys_not_injective_eq_one_of_gt {u : ℕ} {K : Type} [Fintype K] [Nonempty K]
    (hgt : Fintype.card K < u) :
    ((PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
        {keys : Fin u → K | ¬ Function.Injective keys}).toReal = 1 := by
  have huniv : {keys : Fin u → K | ¬ Function.Injective keys} = Set.univ := by
    ext keys
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hinj
    have hle := Fintype.card_le_of_injective keys hinj
    rw [Fintype.card_fin] at hle
    omega
  rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ,
    (PMF.uniformOfFintype (Fin u → K)).tsum_coe, ENNReal.toReal_one]

/-- **Defensive lower bound**: for `2 ≤ u` independent users, key collision occurs with
probability at least `1 / |K|`. -/
theorem prob_keys_not_injective_ge_of_two_le {u : ℕ} {K : Type} [Fintype K] [Nonempty K]
    (hu : 2 ≤ u) :
    ((Fintype.card K : ℝ))⁻¹ ≤
      ((PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
          {keys : Fin u → K | ¬ Function.Injective keys}).toReal := by
  let i0 : Fin u := ⟨0, by omega⟩
  let i1 : Fin u := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  have hsub : {keys : Fin u → K | keys i0 = keys i1} ⊆
      {keys : Fin u → K | ¬ Function.Injective keys} := by
    intro keys heq hinj
    exact hne (hinj heq)
  have henn : (Fintype.card K : ℝ≥0∞)⁻¹ ≤
      (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
        {keys : Fin u → K | ¬ Function.Injective keys} := by
    rw [← prob_pair_eq_uniform hne]
    exact MeasureTheory.measure_mono hsub
  have huniv1 : (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
    exact (PMF.uniformOfFintype (Fin u → K)).tsum_coe
  have hfin : (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
      {keys : Fin u → K | ¬ Function.Injective keys} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq huniv1)
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using ENNReal.toReal_mono hfin henn

end KeyCollision

/-! ### 3. Multi-user block-cipher CTR confidentiality (`PRF.multiKeyReduction` + PRP switching) -/

section MultiUserConfidentiality

/-- **Multi-user block-cipher PRP-to-PRF switching bound** (`draft-irtf-cfrg-aead-limits`
multi-user CTR confidentiality core): for any finite block cipher `P : Key → Equiv.Perm D`,
`u` independent users, and any multi-key adversary `A` making at most `Q` block queries,
the multi-user distinguishing advantage from `u` independent uniform random functions is at most
the sum of `u` single-key PRP advantages (using the certified `PRF.multiKeyReduction`) plus the
explicit multi-user birthday term `u * Q.choose 2 / |D|`. -/
theorem multiKeyBlockCipher_advantage_le {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Nonempty D]
    (P : Key → Equiv.Perm D) {u Q : ℕ} {A : PRF.MultiKeyAdversary u D D}
    (hQ : A.IsQueryBounded Q) :
    (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ) ≤
      (∑ j ∈ Finset.range u,
        (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ)) +
        (u : ℝ) * (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ)) := by
  have hhyb : (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ) ≤
      ∑ j ∈ Finset.range u,
        (PRF.advantage (fun k => ⇑(P k)) (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) := by
    exact_mod_cast PRF.multiKeyAdvantage_le_sum (fun k => ⇑(P k)) A
  have hterm : ∀ j ∈ Finset.range u,
      (PRF.advantage (fun k => ⇑(P k)) (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) ≤
        (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) +
          (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ)) := by
    intro j _
    exact PRP.prfAdvantage_le_advantage_add P
      (PRF.isQueryBounded_multiKeyReduction (fun k => ⇑(P k)) j hQ)
  calc
    (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ)
        ≤ ∑ j ∈ Finset.range u,
            ((PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) +
              (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ))) :=
          hhyb.trans (Finset.sum_le_sum hterm)
    _ = (∑ j ∈ Finset.range u,
          (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ)) +
          (u : ℝ) * (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **128-bit block cipher multi-user `(u, q, ℓ)` birthday bound**: specializing
`multiKeyBlockCipher_advantage_le` to `D = FixedBytes 16` (`|D| = 2^128`) and `Q = q * ℓ` block
queries (`q` messages of at most `ℓ` 128-bit blocks) yields the explicit `multiUserBirthdayTerm`
bound `∑ j, Adv_PRP + u * ((q * ℓ).choose 2) / 2^128`. -/
theorem multiKeyBlockCipher128_advantage_le_blocks {Key : Type} [Fintype Key] [Nonempty Key]
    (P : Key → Equiv.Perm (FixedBytes 16)) {u q ℓ : ℕ}
    {A : PRF.MultiKeyAdversary u (FixedBytes 16) (FixedBytes 16)}
    (hQ : A.IsQueryBounded (q * ℓ)) :
    (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ) ≤
      (∑ j ∈ Finset.range u,
        (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ)) +
        multiUserBirthdayTerm u q ℓ 128 := by
  have hcard : Fintype.card (FixedBytes 16) = 2 ^ 128 := by
    simp only [FixedBytes, Byte, Fintype.card_fun, Fintype.card_fin]
    decide
  simpa only [multiUserBirthdayTerm, ctrBirthdayTerm, hcard, Nat.cast_pow, Nat.cast_ofNat] using
    multiKeyBlockCipher_advantage_le P hQ

end MultiUserConfidentiality

/-! ### 4. Multi-user `v`-verification-query integrity (`draft-irtf-cfrg-aead-limits`) -/

section MultiUserVerifyIntegrity

/-- State of the generic multi-user verification-query integrity experiment: tracks auxiliary
oracle state `aux : σ` and whether any verification query has succeeded (`forged : Bool`). -/
@[ext]
structure MUVerifyState (σ : Type) where
  /-- Underlying per-user encryption/log state. -/
  aux : σ
  /-- Latches `true` as soon as any fresh verification query succeeds on any user. -/
  forged : Bool
  deriving DecidableEq

/-- Query specification for a two-channel `u`-user AEAD integrity game:
* `Sum.inl (i, eq)`: encryption query to user `i : Fin u`, returning `EncOut`,
* `Sum.inr (i, dq)`: verification query to user `i : Fin u`, returning `Bool`. -/
abbrev MUVerifySpec (u : ℕ) (EncIn DecIn EncOut : Type) :
    (Fin u × EncIn) ⊕ (Fin u × DecIn) → Type :=
  Sum.elim (fun _ => EncOut) (fun _ => Bool)

/-- Query cost counting **only verification queries** (`0` on private coins and encryption queries,
`1` on verification queries across all `u` users). -/
@[expose]
def verifyQueryCost (u : ℕ) (EncIn DecIn : Type) :
    ℕ ⊕ ((Fin u × EncIn) ⊕ (Fin u × DecIn)) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

/-- Predicate asserting that a two-channel `u`-user adversary makes at most `v` total verification
queries across all `u` users (with arbitrarily many encryption queries `q` and private coins). -/
abbrev IsVerifyQueryBounded {u : ℕ} {EncIn DecIn EncOut α : Type}
    (A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α) (v : ℕ) : Prop :=
  OracleComp.IsCostBounded (verifyQueryCost u EncIn DecIn) A v

/-- Two-channel stateful oracle for multi-user verification-query integrity: encryption queries
update `aux` without altering `forged`, while verification queries invoke `verStep` and latch
`forged := st.forged || accepted`. -/
@[expose]
noncomputable def muVerifyOracle {u : ℕ} {EncIn DecIn EncOut σ : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (verStep : Fin u × DecIn → StateT σ PMF Bool) :
    (q : (Fin u × EncIn) ⊕ (Fin u × DecIn)) →
      StateT (MUVerifyState σ) PMF (MUVerifySpec u EncIn DecIn EncOut q)
  | Sum.inl eq, st =>
    (encStep eq st.aux).map fun (out, aux') => (out, ⟨aux', st.forged⟩)
  | Sum.inr dq, st =>
    (verStep dq st.aux).map fun (acc, aux') => (acc, ⟨aux', st.forged || acc⟩)

/-- Multi-user verification-query experiment returning `st.forged`. -/
@[expose]
noncomputable def muVerifyExperiment {u : ℕ} {EncIn DecIn EncOut σ α : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (verStep : Fin u × DecIn → StateT σ PMF Bool)
    (initAux : σ)
    (A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α) : PMF Bool :=
  (ProbOracleComp.runWith (muVerifyOracle encStep verStep) A ⟨initAux, false⟩).map
    fun (_, st) => st.forged

private theorem toReal_map_bool_true_bind {β : Type*} (p : PMF β) (f : β → PMF Bool) :
    ((p.bind f) true).toReal = ∑' b, (p b).toReal * ((f b) true).toReal :=
  Probability.PMF.bind_apply_toReal_tsum p f true

private theorem toReal_bind_le_const {β : Type*} (p : PMF β) (f : β → PMF Bool) {c : ℝ}
    (h : ∀ b, ((f b) true).toReal ≤ c) :
    ((p.bind f) true).toReal ≤ c := by
  rw [toReal_map_bool_true_bind]
  have hsum : Summable (fun b => (p b).toReal * ((f b) true).toReal) := by
    refine Summable.of_nonneg_of_le
      (fun b => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun b => ?_) (Probability.PMF.summable_toReal p)
    have h1 : ((f b) true).toReal ≤ 1 := Probability.PMF.toReal_apply_le_one (f b) true
    nlinarith [ENNReal.toReal_nonneg (a := p b)]
  calc
    (∑' b, (p b).toReal * ((f b) true).toReal)
        ≤ ∑' b, (p b).toReal * c := by
          refine hsum.tsum_le_tsum (fun b => ?_) ((Probability.PMF.summable_toReal p).mul_right c)
          exact mul_le_mul_of_nonneg_left (h b) ENNReal.toReal_nonneg
    _ = c := by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]

private theorem muVerify_verStep_le {σ : Type} (step : PMF (Bool × σ))
    (contProb : Bool × σ → PMF Bool) {ε rem : ℝ} (hrem : 0 ≤ rem)
    (hver : (step.map Prod.fst true).toReal ≤ ε)
    (hcont : ∀ aux', (contProb (false, aux') true).toReal ≤ rem) :
    ((step.bind contProb) true).toReal ≤ rem + ε := by
  rw [toReal_map_bool_true_bind]
  have hpt : ∀ p : Bool × σ,
      (step p).toReal * (contProb p true).toReal ≤
        (if p.1 then (step p).toReal else 0) + (step p).toReal * rem := by
    intro ⟨acc, aux'⟩
    cases acc
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (hcont aux') ENNReal.toReal_nonneg
    · simp only [↓reduceIte]
      have hle1 : (contProb (true, aux') true).toReal ≤ 1 :=
        Probability.PMF.toReal_apply_le_one _ true
      have h0 : 0 ≤ (step (true, aux')).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hsumL : Summable (fun p : Bool × σ => (step p).toReal * (contProb p true).toReal) := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun p => by
        have h1 := Probability.PMF.toReal_apply_le_one (contProb p) true
        nlinarith [ENNReal.toReal_nonneg (a := step p)])
      (Probability.PMF.summable_toReal step)
  have hsumA : Summable (fun p : Bool × σ => if p.1 then (step p).toReal else 0) :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (Probability.PMF.summable_toReal step)
  have hsumB : Summable (fun p : Bool × σ => (step p).toReal * rem) :=
    (Probability.PMF.summable_toReal step).mul_right _
  have hacc : (∑' p : Bool × σ, if p.1 then (step p).toReal else 0) =
      (step.map Prod.fst true).toReal := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun ⟨acc, aux'⟩ => by cases acc <;> simp
    · intro p; split_ifs <;> [exact step.apply_ne_top p; exact ENNReal.zero_ne_top]
  calc
    (∑' p : Bool × σ, (step p).toReal * (contProb p true).toReal)
        ≤ ∑' p : Bool × σ, ((if p.1 then (step p).toReal else 0) + (step p).toReal * rem) :=
          hsumL.tsum_le_tsum hpt (hsumA.add hsumB)
    _ = (step.map Prod.fst true).toReal + rem := by
          rw [hsumA.tsum_add hsumB, hacc, tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
    _ ≤ ε + rem := add_le_add hver le_rfl
    _ = rem + ε := add_comm _ _

private theorem muVerify_forged_bound_aux {u : ℕ} {EncIn DecIn EncOut σ α : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (verStep : Fin u × DecIn → StateT σ PMF Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hver : ∀ dq aux, ((verStep dq aux).map Prod.fst true).toReal ≤ ε)
    {A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α} {v : ℕ}
    (hA : IsVerifyQueryBounded A v) :
    ∀ aux : σ,
      (((ProbOracleComp.runWith (muVerifyOracle encStep verStep) A ⟨aux, false⟩).map
        fun (_, st) => st.forged) true).toReal ≤ (v : ℝ) * ε := by
  induction hA with
  | pure a n =>
    intro aux
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toReal_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hε0
  | liftBind q cont n _ ih =>
    intro aux
    cases q with
    | inl m =>
      have hcost : verifyQueryCost u EncIn DecIn (Sum.inl m) = 0 := rfl
      rw [hcost, Nat.add_zero]
      change (((ProbOracleComp.runWith (muVerifyOracle encStep verStep)
          (OracleComp.query (Sum.inl m) >>= cont) ⟨aux, false⟩).map
            fun (_, st) => st.forged) true).toReal ≤ (n : ℝ) * ε
      rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine toReal_bind_le_const (ProbComp.unifOracle m) _ fun r => ?_
      simpa only [ProbOracleComp.runWith] using ih r aux
    | inr extq =>
      cases extq with
      | inl eq =>
        have hcost : verifyQueryCost u EncIn DecIn (Sum.inr (Sum.inl eq)) = 0 := rfl
        rw [hcost, Nat.add_zero]
        change (((ProbOracleComp.runWith (muVerifyOracle encStep verStep)
            (OracleComp.query (Sum.inr (Sum.inl eq)) >>= cont) ⟨aux, false⟩).map
              fun (_, st) => st.forged) true).toReal ≤ (n : ℝ) * ε
        rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
        simp only [OracleComp.sumHandler, muVerifyOracle, PMF.map_bind, PMF.bind_map,
          Function.comp_def]
        refine toReal_bind_le_const (encStep eq aux) _ fun ⟨out, aux'⟩ => ?_
        simpa only [ProbOracleComp.runWith] using ih out aux'
      | inr dq =>
        have hcost : verifyQueryCost u EncIn DecIn (Sum.inr (Sum.inr dq)) = 1 := rfl
        rw [hcost, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        change (((ProbOracleComp.runWith (muVerifyOracle encStep verStep)
            (OracleComp.query (Sum.inr (Sum.inr dq)) >>= cont) ⟨aux, false⟩).map
              fun (_, st) => st.forged) true).toReal ≤ (n : ℝ) * ε + ε
        rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
        simp only [OracleComp.sumHandler, muVerifyOracle, Bool.false_or,
          PMF.map_bind, PMF.bind_map, Function.comp_def]
        refine muVerify_verStep_le (verStep dq aux) _
          (mul_nonneg (Nat.cast_nonneg _) hε0) (hver dq aux) (fun aux' => ?_)
        simpa only [ProbOracleComp.runWith] using ih false aux'

/-- **Exact CFRG `v`-verification-query multi-user forgery bound (independent of `u` and `q`)**:
for any `u`-user stateful AEAD oracle where encryption queries never latch `forged` and every
verification step has acceptance probability at most `ε`, any adaptive adversary making at most
`v` total verification queries across all `u` users forges with probability at most `v * ε`. -/
theorem succProbability_muVerify_le_mul_v {u : ℕ} {EncIn DecIn EncOut σ α : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (verStep : Fin u × DecIn → StateT σ PMF Bool)
    (initAux : σ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hver : ∀ dq aux, ((verStep dq aux).map Prod.fst true).toReal ≤ ε)
    {A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α} {v : ℕ}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability (muVerifyExperiment encStep verStep initAux A) : ℝ) ≤
      (v : ℝ) * ε := by
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, muVerifyExperiment] using
    muVerify_forged_bound_aux encStep verStep hε0 hver hA initAux

/-- One-step fresh-key `ghash128` verification oracle for a forgery query carrying two distinct
`(ad, ct)` bit-string pairs `(ad₁, ct₁) ≠ (ad₂, ct₂)` (with bit lengths `< 2^64` and at most
`ℓ + 1` `gcmHashInput` blocks each) and a target 128-bit tag XOR difference `Δ`: draws a fresh
uniform hash key `H ← BitString 128` and accepts iff
`ghash128 H (gcmHashInput ad₁ ct₁) + ghash128 H (gcmHashInput ad₂ ct₂) = Δ`. -/
@[expose]
noncomputable def ghashFreshVerifyStep {u : ℕ} (ℓ : ℕ) :
    Fin u × ((List Bool × List Bool) × (List Bool × List Bool) × BitString 128) →
      StateT Unit PMF Bool
  | (_, ((ad₁, ct₁), (ad₂, ct₂), Δ)), () =>
    if (ad₁, ct₁) ≠ (ad₂, ct₂) ∧
        ad₁.length < 2 ^ 64 ∧ ct₁.length < 2 ^ 64 ∧
        ad₂.length < 2 ^ 64 ∧ ct₂.length < 2 ^ 64 ∧
        (gcmHashInput ad₁ ct₁).length ≤ ℓ + 1 ∧
        (gcmHashInput ad₂ ct₂).length ≤ ℓ + 1 then
      (PMF.uniformOfFintype (BitString 128)).map fun h =>
        (decide (ghash128 h (gcmHashInput ad₁ ct₁) - ghash128 h (gcmHashInput ad₂ ct₂) = Δ), ())
    else
      PMF.pure (false, ())

/-- **Multi-user `ghash128` `v`-attempt forgery bound (`draft-irtf-cfrg-aead-limits`)**:
against `u` users with independent uniform 128-bit GHASH keys, any adaptive adversary making at
most `v` verification queries on framed `(ad, ct)` inputs of at most `ℓ + 1` blocks succeeds with
probability at most `ghashForgeryTerm v ℓ 128 = v * (ℓ + 1) / 2^128` (independent of `u`!). -/
theorem succProbability_muGhashVerify_le {u ℓ v : ℕ} {EncIn EncOut α : Type}
    (encStep : Fin u × EncIn → StateT Unit PMF EncOut)
    {A : ProbOracleComp
      (MUVerifySpec u EncIn
        ((List Bool × List Bool) × (List Bool × List Bool) × BitString 128) EncOut) α}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability
        (muVerifyExperiment encStep (ghashFreshVerifyStep (u := u) ℓ) () A) : ℝ) ≤
      ghashForgeryTerm v ℓ 128 := by
  unfold ghashForgeryTerm
  refine succProbability_muVerify_le_mul_v encStep (ghashFreshVerifyStep (u := u) ℓ) ()
    (by positivity) (fun ⟨_, (ad₁, ct₁), (ad₂, ct₂), Δ⟩ () => ?_) hA
  simp only [ghashFreshVerifyStep]
  split_ifs with hcond
  · rcases hcond with ⟨hne, ha₁, hc₁, ha₂, hc₂, hlen₁, hlen₂⟩
    have hmap : (((PMF.uniformOfFintype (BitString 128)).map fun h =>
        (decide (ghash128 h (gcmHashInput ad₁ ct₁) -
          ghash128 h (gcmHashInput ad₂ ct₂) = Δ), ())).map Prod.fst true) =
        (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
          {h : BitString 128 |
            ghash128 h (gcmHashInput ad₁ ct₁) - ghash128 h (gcmHashInput ad₂ ct₂) = Δ} := by
      rw [PMF.map_comp, PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun h => ?_
      by_cases heq : ghash128 h (gcmHashInput ad₁ ct₁) - ghash128 h (gcmHashInput ad₂ ct₂) = Δ <;>
        simp [heq, Set.indicator]
    rw [hmap]
    let adOf : Bool → List Bool := fun b => if b then ad₂ else ad₁
    let ctOf : Bool → List Bool := fun b => if b then ct₂ else ct₁
    have hduf := isDeltaUniversalHash_ghash128_gcmHashInput (ℓ := ℓ + 1) (X := Bool) adOf ctOf
      (fun b₁ b₂ ha hc => by
        cases b₁ <;> cases b₂
        · rfl
        · simp only [adOf, ctOf, Bool.false_eq_true, ↓reduceIte] at ha hc
          exact (hne (Prod.ext ha hc)).elim
        · simp only [adOf, ctOf, Bool.false_eq_true, ↓reduceIte] at ha hc
          exact (hne (Prod.ext ha.symm hc.symm)).elim
        · rfl)
      (fun b => by cases b <;> simpa [adOf])
      (fun b => by cases b <;> simpa [ctOf])
      (fun b => by cases b <;> simpa [adOf, ctOf])
    have henn : (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
          {h : BitString 128 |
            ghash128 h (gcmHashInput ad₁ ct₁) - ghash128 h (gcmHashInput ad₂ ct₂) = Δ} ≤
        ((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128 := by
      simpa only [adOf, ctOf, Bool.false_eq_true, ↓reduceIte] using hduf false true (by decide) Δ
    have hfin : ((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128 ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
    calc
      ((PMF.uniformOfFintype (BitString 128)).toOuterMeasure
          {h : BitString 128 |
            ghash128 h (gcmHashInput ad₁ ct₁) - ghash128 h (gcmHashInput ad₂ ct₂) = Δ}).toReal
          ≤ (((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128).toReal := ENNReal.toReal_mono hfin henn
      _ = ((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 128 := by
            rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
              ENNReal.toReal_ofNat]
  · simp only [PMF.pure_map, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    positivity

/-- One-step fresh-key RFC 8452 `POLYVAL`-SIV verification oracle for a candidate
`(ad, pt, nonce)` distinct from an authenticated `(ad', pt', nonce)` under the same nonce (with
byte lengths `< 2^61` and at most `ℓ + 1` padded blocks each): draws a fresh uniform 128-bit
`POLYVAL` key and accepts iff `gcmSivTagInput` collides. -/
@[expose]
noncomputable def polyvalSivFreshVerifyStep {u : ℕ} (ℓ : ℕ) :
    Fin u × ((List Byte × List Byte) × (List Byte × List Byte) × FixedBytes 12) →
      StateT Unit PMF Bool
  | (_, ((ad₁, pt₁), (ad₂, pt₂), nonce)), () =>
    if (ad₁, pt₁) ≠ (ad₂, pt₂) ∧
        ad₁.length < 2 ^ 61 ∧ pt₁.length < 2 ^ 61 ∧
        ad₂.length < 2 ^ 61 ∧ pt₂.length < 2 ^ 61 ∧
        (gcmSivHashBlocks ad₁ pt₁).length ≤ ℓ + 1 ∧
        (gcmSivHashBlocks ad₂ pt₂).length ≤ ℓ + 1 then
      (PMF.uniformOfFintype (FixedBytes 16)).map fun h =>
        (decide (gcmSivTagInput h nonce ad₁ pt₁ = gcmSivTagInput h nonce ad₂ pt₂), ())
    else
      PMF.pure (false, ())

/-- **Multi-user RFC 8452 `POLYVAL`-SIV `v`-attempt forgery bound**:
against `u` users with independent uniform 128-bit `POLYVAL` keys, any adaptive adversary making
at most `v` verification queries on padded inputs of at most `ℓ + 1` blocks collides tag inputs
with probability at most `polyvalSivForgeryTerm v ℓ 128 = v * (2 * (ℓ + 1)) / 2^128`
(independent of `u`!). -/
theorem succProbability_muPolyvalSivVerify_le {u ℓ v : ℕ} {EncIn EncOut α : Type}
    (encStep : Fin u × EncIn → StateT Unit PMF EncOut)
    {A : ProbOracleComp
      (MUVerifySpec u EncIn
        ((List Byte × List Byte) × (List Byte × List Byte) × FixedBytes 12) EncOut) α}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability
        (muVerifyExperiment encStep (polyvalSivFreshVerifyStep (u := u) ℓ) () A) : ℝ) ≤
      polyvalSivForgeryTerm v ℓ 128 := by
  unfold polyvalSivForgeryTerm
  refine succProbability_muVerify_le_mul_v encStep (polyvalSivFreshVerifyStep (u := u) ℓ) ()
    (by positivity) (fun ⟨_, (ad₁, pt₁), (ad₂, pt₂), nonce⟩ () => ?_) hA
  simp only [polyvalSivFreshVerifyStep]
  split_ifs with hcond
  · rcases hcond with ⟨hne, ha₁, hp₁, ha₂, hp₂, hlen₁, hlen₂⟩
    have hmap : (((PMF.uniformOfFintype (FixedBytes 16)).map fun h =>
        (decide (gcmSivTagInput h nonce ad₁ pt₁ = gcmSivTagInput h nonce ad₂ pt₂), ())).map
          Prod.fst true) =
        (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
          {h : FixedBytes 16 | gcmSivTagInput h nonce ad₁ pt₁ =
            gcmSivTagInput h nonce ad₂ pt₂} := by
      rw [PMF.map_comp, PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun h => ?_
      by_cases heq : gcmSivTagInput h nonce ad₁ pt₁ = gcmSivTagInput h nonce ad₂ pt₂ <;>
        simp [heq, Set.indicator]
    rw [hmap]
    have henn := prob_gcmSivTagInput_collision_le (ℓ := ℓ + 1) nonce hne ha₁ hp₁ ha₂ hp₂
      hlen₁ hlen₂
    have hfin : 2 * (((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity))
    calc
      ((PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
          {h : FixedBytes 16 | gcmSivTagInput h nonce ad₁ pt₁ =
            gcmSivTagInput h nonce ad₂ pt₂}).toReal
          ≤ (2 * (((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)).toReal := ENNReal.toReal_mono hfin henn
      _ = ((2 * (ℓ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 128 := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_div,
              ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
              Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  · simp only [PMF.pure_map, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    positivity

/-! #### Computational multi-user nonce-based ciphertext integrity via `MUForgeSpec` -/

/-- `MUForgeSpec` lifting a word-level `NonceCipher` family `(E, sampleKey, validMsg, validNonce)`
into the generic multi-user forgery engine (`CslibFrontier.Crypto.Game.MultiUser.Forgery`):
encryption queries decode `decodeEncQuery` and log `(ct, ad, nonce)` for valid inputs, and
`wins` checks nonce-uniqueness across the user's logged encryption queries, freshness of the
candidate forgery, valid nonce, and decryption acceptance. -/
@[expose]
def nonceIntCtxtForgeSpec
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool) :
    MUForgeSpec (Option (Forgery (List Bool) (List Bool) (List Bool)))
      (Forgery (List Bool) (List Bool) (List Bool)) where
  keyGen n := (fun k => ([], k)) <$> sampleKey n
  exposePK := false
  oracleStep n k word :=
    match decodeEncQuery word with
    | none => pure ([], none)
    | some q =>
      if validMsg n q.msg && validNonce n q.nonce then
        let ct := (E n).encrypt k q.msg q.ad q.nonce
        pure (encSilentOption encBits (some ct), some ⟨ct, q.ad, q.nonce⟩)
      else
        pure (encSilentOption encBits none, none)
  wins n _ k log opt :=
    match opt with
    | none => false
    | some f =>
      decide (log.map Forgery.nonce).Nodup && validNonce n f.nonce &&
        decide (f ∉ log) && ((E n).decrypt k f.ct f.ad f.nonce).isSome

/-- **Concrete computational multi-user nonce-based forgery bound** (reusing the certified generic
guessing reduction `MUForgeSpec.muForgeToSingle`): the `users n`-user nonce-based forgery
probability is at most `users n` times the single-user forgery probability of
`muForgeToSingle`. -/
theorem succProbability_muNonceForge_le_mul_unif
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool)
    (users : ℕ → ℕ) (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool →
      FunctionOracleComp Unit (ℕ × Option (Forgery (List Bool) (List Bool) (List Bool))))
    (n : ℕ)
    (hreply : ∀ k ∈ (ProbComp.eval (sampleKey n)).support, ∀ q,
      validMsg n q.msg = true → validNonce n q.nonce = true →
      ((E n).encrypt k q.msg q.ad q.nonce).length + 1 ≤
        replyBound n (encEncQuery encBits encBits encBits q)) :
    Game.succProbability
        (ProbComp.eval ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeGame
          users A n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).singleForgeGame
            ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeToSingle users
              (muUniformSlot users) replyBound none A) n)) := by
  refine MUForgeSpec.succProbability_muForgeGame_le_mul_unif
    (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce) users replyBound none A n ?_
  intro kp hkp payload out hout
  simp only [nonceIntCtxtForgeSpec, ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  rcases hkp with ⟨k, hk, rfl⟩
  simp only [nonceIntCtxtForgeSpec] at hout
  cases hdec : decodeEncQuery payload with
  | none =>
    simp only [hdec, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout; exact Nat.zero_le _
  | some q =>
    simp only [hdec] at hout
    split_ifs at hout with hok
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      have hpw : encEncQuery encBits encBits encBits q = payload :=
        (decodeEncQuery_eq_some_iff payload q).mp hdec
      simp only [Bool.and_eq_true] at hok
      rw [← hpw]
      simpa only [encSilentOption_some, List.length_cons, encBits_apply] using
        hreply k hk q hok.1 hok.2
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      simp [encSilentOption_none]

/-- **Strict oracle-PPT certificate** for the multi-user nonce-based forgery guessing reduction
`(nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeToSingle`. -/
theorem isOraclePPT_muNonceForgeToSingle
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool)
    {users : ℕ → ℕ} {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {A : ℕ → List Bool →
      FunctionOracleComp Unit (ℕ × Option (Forgery (List Bool) (List Bool) (List Bool)))}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hkeyGen : IsPPTOn encUnary encBits sampleKey)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) × (List Bool × List Bool) =>
        (E p.1).encrypt p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd (encProd encBits encBits) (encProd encBits encBits))) encBits)
    (hVM : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hVN : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hA : IsOraclePPT (encProd encUnary (encOption (encForgery encBits encBits encBits))) A) :
    IsOraclePPT (encOption (encForgery encBits encBits encBits))
      ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeToSingle users
        sampleSlot replyBound none A) := by
  have hkg : IsPPTOn encUnary (encProd encBits encBits)
      (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).keyGen :=
    hkeyGen.map (by realize_ppt)
  have hdecQ : ComputableInPolyTime decodeEncQuery encBits
      (encOption (encEncQuery encBits encBits encBits)) := by
    have h : decodeEncQuery = fun word =>
        let w₀ := undelimit word
        let rest := dropDelimited word
        let ad := undelimit rest
        let nonce := dropDelimited rest
        if delimit w₀ ++ delimit ad ++ nonce == word then some ⟨w₀, ad, nonce⟩ else none :=
      funext decodeEncQuery_eq_ite
    rw [h]
    realize_ppt
  have hstep : IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$>
        (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).oracleStep p.1 p.2.1 p.2.2) := by
    have hdet : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          if (decodeEncQuery p.2.2).isSome then
            let q := (decodeEncQuery p.2.2).getD ⟨[], [], []⟩
            if validMsg p.1 q.msg && validNonce p.1 q.nonce then
              encSilentOption encBits (some ((E p.1).encrypt p.2.1 q.msg q.ad q.nonce))
            else encSilentOption encBits none
          else [])
        encMUForgeOracleInput encBits := by
      have harg : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            let q := (decodeEncQuery p.2.2).getD ⟨[], [], []⟩
            (p.1, ((p.2.1, q.msg), (q.ad, q.nonce))))
          encMUForgeOracleInput
          (encProd encUnary (encProd (encProd encBits encBits) (encProd encBits encBits))) := by
        realize_ppt [encMUForgeOracleInput]
      have hct : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            let q := (decodeEncQuery p.2.2).getD ⟨[], [], []⟩
            (E p.1).encrypt p.2.1 q.msg q.ad q.nonce)
          encMUForgeOracleInput encBits :=
        hEnc.comp harg
      have hrep : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            let q := (decodeEncQuery p.2.2).getD ⟨[], [], []⟩
            encSilentOption encBits (some ((E p.1).encrypt p.2.1 q.msg q.ad q.nonce)))
          encMUForgeOracleInput encBits :=
        ((ComputableInPolyTime.optionSome encBits).comp hct).of_enc_eq fun _ => rfl
      realize_ppt [encMUForgeOracleInput]
    refine hdet.isPPTOn.congr fun ⟨n, k, word⟩ => ?_
    simp only [nonceIntCtxtForgeSpec]
    cases decodeEncQuery word with
    | none => simp [ProbComp.eval_pure]
    | some q =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      split_ifs <;> simp [ProbComp.eval_pure]
  exact MUForgeSpec.isOraclePPT_muForgeToSingle
    (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce) none
    husers hsampleSlot hkg hstep hreplyBound hA

end MultiUserVerifyIntegrity

/-! ### 5. Concrete CFRG safety regimes & defensive limit-violation saturation theorems -/

section ConcreteRegimesAndLimits

/-- **Concrete single-user CFRG AES-GCM confidentiality safety regime**: at `n = 128` block bits,
`q = 2^32` encryptions of `ℓ = 2^16` blocks (`2^48` total blocks), the CTR/PRP birthday bound is
strictly below `2^{-32}`. -/
theorem cfrg_aes128_singleUser_safe :
    ctrBirthdayTerm (2 ^ 32) (2 ^ 16) 128 < 1 / (2 : ℝ) ^ 32 := by
  unfold ctrBirthdayTerm
  have hmul : (2 ^ 32 * 2 ^ 16 : ℕ) = 2 ^ 48 := by norm_num
  rw [hmul, Nat.choose_two_right]
  norm_num

/-- **Concrete multi-user CFRG AES-256-GCM deployment regime**: with `u = 2^20` users, `q = 2^20`
encryptions per user of `ℓ = 2^12` blocks (`2^32` blocks/user), `v = 2^32` total forgery attempts,
`k = 256` key bits, and `n = t = 128` block/tag bits:
* multi-user confidentiality usage-limit term is strictly below `2^{-43}`, and
* multi-user integrity usage-limit term is strictly below `2^{-79}`. -/
theorem cfrg_aes256_multiUser_safe :
    let p : AEADUsageProfile :=
      { users := 2 ^ 20, encQueries := 2 ^ 20, maxBlocks := 2 ^ 12, verifyQueries := 2 ^ 32,
        keyBits := 256, blockBits := 128, tagBits := 128 }
    cfrgConfidentialityTerm p < 1 / (2 : ℝ) ^ 43 ∧
      cfrgIntegrityTerm p < 1 / (2 : ℝ) ^ 79 := by
  dsimp only [cfrgConfidentialityTerm, cfrgIntegrityTerm, multiUserKeyCollisionTerm,
    multiUserBirthdayTerm, ctrBirthdayTerm, ghashForgeryTerm]
  constructor
  · have hmul : (2 ^ 20 * 2 ^ 12 : ℕ) = 2 ^ 32 := by norm_num
    rw [hmul, Nat.choose_two_right, Nat.choose_two_right]
    norm_num
  · norm_num

private theorem choose_two_ge_half_pow {m k : ℕ} (hk : Even k) (hm : 2 ^ (k / 2) + 1 ≤ m) :
    (1 / 2 : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  rcases hk with ⟨r, rfl⟩
  have hhalf : (r + r) / 2 = r := by omega
  rw [hhalf] at hm
  have hnat : 2 ^ (r + r) ≤ 2 * m.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    rw [hmul2, Nat.pow_add]
    have h1 : 2 ^ r ≤ m := by omega
    have h2 : 2 ^ r ≤ m - 1 := by omega
    exact Nat.mul_le_mul h1 h2
  have hreal : (2 : ℝ) ^ (r + r) ≤ 2 * ((m.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + r) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

/-- **Defensive CTR birthday-limit violation theorem**: once a user encrypts `q * ℓ ≥ 2^(n/2) + 1`
blocks under an `n`-bit block cipher (for even `n`), the CTR/PRP birthday bound saturates to at
least `1 / 2`. -/
theorem ctrBirthdayTerm_ge_half_of_limit_exceeded {q ℓ n : ℕ} (hn : Even n)
    (hlim : 2 ^ (n / 2) + 1 ≤ q * ℓ) :
    (1 / 2 : ℝ) ≤ ctrBirthdayTerm q ℓ n :=
  choose_two_ge_half_pow hn hlim

/-- **Defensive multi-user key-collision limit violation theorem**: once `u ≥ 2^(k/2) + 1` users
independently draw `k`-bit keys (for even `k`), the multi-user key-collision birthday bound
saturates to at least `1 / 2`. -/
theorem multiUserKeyCollisionTerm_ge_half_of_limit_exceeded {u k : ℕ} (hk : Even k)
    (hlim : 2 ^ (k / 2) + 1 ≤ u) :
    (1 / 2 : ℝ) ≤ multiUserKeyCollisionTerm u k :=
  choose_two_ge_half_pow hk hlim

/-- **Defensive forgery-limit violation theorem**: whenever the verification-query / length product
satisfies `v * (ℓ + 1) ≥ 2^t`, the `ghashForgeryTerm` reaches `≥ 1` (vacuous integrity bound). -/
theorem ghashForgeryTerm_ge_one_of_limit_exceeded {v ℓ t : ℕ} (hlim : 2 ^ t ≤ v * (ℓ + 1)) :
    (1 : ℝ) ≤ ghashForgeryTerm v ℓ t := by
  unfold ghashForgeryTerm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hreal : (2 : ℝ) ^ t ≤ (v : ℝ) * ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hlim
  rw [← mul_div_assoc, one_le_div hpos]
  exact hreal

/-- **Defensive short-tag warning (`draft-irtf-cfrg-aead-limits`)**: truncating an AEAD tag to
`32` bits saturates the `GHASH` forgery bound (`≥ 1`) after only `v = 2^24` verification attempts
on `ℓ = 2^8`-block ciphertexts. -/
theorem shortTag32_forgery_saturation :
    (1 : ℝ) ≤ ghashForgeryTerm (2 ^ 24) (2 ^ 8) 32 :=
  ghashForgeryTerm_ge_one_of_limit_exceeded (by norm_num)

end ConcreteRegimesAndLimits

end Cslib.Crypto.Protocols.AEAD.Committing
