/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Bind

/-!
# Boneh–Gentry–Waters Broadcast Encryption (Algebraic KEM & Distributional Core)

This module formalizes the algebraic key-encapsulation and distributional core of the
Boneh–Gentry–Waters broadcast encryption construction (Boneh, Gentry, and Waters, CRYPTO 2005)
over additive prime-order `ZMod q`-modules `G₁`, `G₂`, `GT` equipped with a `ZMod q`-bilinear
pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` and generators `g₁ : G₁`, `g₂ : G₂`.

## Scope

This module formalizes:
1. **Punctured-exponent broadcast encapsulation and decapsulation** (`Header`, `pkG1`, `pkG2`,
   `pubV`, `userKey`, `encHeader`, `sessionKey`, `decKey`, `decKeyWith`): explicit index bounds
   proving that neither encapsulation (`encIndex_mem_range`, `encIndex_ne_target`) nor
   decapsulation (`decIndex_pos`, `decIndex_le`, `decIndex_ne_target`) ever accesses exponent
   `n + 1`, plus a syntactic punctured-key variant `decKeyWith` taking
   `pk₁ : (k : ℕ) → k ≠ n + 1 → G₁`.
2. **Recipient completeness and non-recipient / wrong-key discrepancy** (`decKey_encHeader`,
   `decKeyWith_encHeader`, `decKey_encHeader_of_notMem`,
   `decKey_encHeader_of_notMem_ne_sessionKey`, `decKey_encHeader_general`): every authorized
   recipient `i ∈ S` recovers `sessionKey`, every excluded user `i ∉ S` with valid key recovers
   `0` (distinct from `sessionKey` whenever `t ≠ 0`, `α ≠ 0`, and `pair g₁ g₂ ≠ 0`), and a
   mismatched user key shifts the output by `pair (userKey ... i - d') (t • g₂)`.
3. **Exact `PMF` uniformity** (`sampleSessionKey`, `sampleEncHeader`,
   `eval_sampleSessionKey_uniform`, `eval_sampleHeaderC0_uniform`, `eval_decKey_sampleEncHeader`):
   for uniform `t : ZMod q`, `sampleSessionKey` is exact `PMF.uniformOfFintype GT` whenever
   `α ≠ 0`, `pair g₁ g₂ ≠ 0`, and `Fintype.card GT = q`; similarly `hdr.c₀` is exact uniform on
   `G₂` when `g₂ ≠ 0` and `Fintype.card G₂ = q`.

For the Boneh–Gentry–Waters (CRYPTO 2005) construction, the computational `n`-BDHE hardness
assumption, collusion-resistant semantic security, and PPT word encodings are out of scope.

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.Header`: two-component broadcast encapsulation header `(c₀, c₁)`.
* `Cslib.Crypto.BGWBroadcastEnc.pkG1`, `Cslib.Crypto.BGWBroadcastEnc.pkG2`,
  `Cslib.Crypto.BGWBroadcastEnc.pubV`, `Cslib.Crypto.BGWBroadcastEnc.userKey`: system public-key
  powers and per-user secret keys.
* `Cslib.Crypto.BGWBroadcastEnc.encHeader`, `Cslib.Crypto.BGWBroadcastEnc.sessionKey`,
  `Cslib.Crypto.BGWBroadcastEnc.decKey`, `Cslib.Crypto.BGWBroadcastEnc.decKeyWith`:
  encapsulation, shared session key, and decapsulation (both direct and over a punctured table).
* `Cslib.Crypto.BGWBroadcastEnc.sampleSessionKey`,
  `Cslib.Crypto.BGWBroadcastEnc.sampleEncHeader`: probabilistic KEM sampling over uniform
  `t : ZMod q`.

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.encIndex_mem_range`,
  `Cslib.Crypto.BGWBroadcastEnc.decIndex_pos`,
  `Cslib.Crypto.BGWBroadcastEnc.decIndex_le`,
  `Cslib.Crypto.BGWBroadcastEnc.decIndex_ne_target`: exact exponent range and puncturing lemmas
  excluding index `n + 1`.
* `Cslib.Crypto.BGWBroadcastEnc.decKey_encHeader`,
  `Cslib.Crypto.BGWBroadcastEnc.decKeyWith_encHeader`: exact recipient correctness for all `i ∈ S`.
* `Cslib.Crypto.BGWBroadcastEnc.decKey_encHeader_of_notMem`,
  `Cslib.Crypto.BGWBroadcastEnc.decKey_encHeader_of_notMem_ne_sessionKey`: non-recipient
  collapse to `0` and separation from `sessionKey`.
* `Cslib.Crypto.BGWBroadcastEnc.eval_sampleSessionKey_uniform`,
  `Cslib.Crypto.BGWBroadcastEnc.eval_sampleHeaderC0_uniform`,
  `Cslib.Crypto.BGWBroadcastEnc.eval_decKey_sampleEncHeader`: exact `PMF` uniformity of the
  session key and header `c₀` component.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Cslib.Probability
open scoped ENNReal

/-- Broadcast encapsulation header `(c₀, c₁)` in `G₂ × G₂`. -/
@[ext]
structure Header (G₂ : Type*) where
  /-- Encapsulation randomness commitment `t • g₂`. -/
  c₀ : G₂
  /-- Recipient-set-masked key encapsulation element. -/
  c₁ : G₂
  deriving DecidableEq

section IndexBounds

/-- Encapsulation index `n - j.val` satisfies `1 ≤ n - j.val ≤ n` for `j : Fin n`. -/
theorem encIndex_mem_range {n : ℕ} (j : Fin n) : 1 ≤ n - j.val ∧ n - j.val ≤ n := by
  omega

/-- Encapsulation index `n - j.val` never equals the target exponent `n + 1`. -/
theorem encIndex_ne_target {n : ℕ} (j : Fin n) : n - j.val ≠ n + 1 := by
  omega

/-- Decapsulation cross-index `n + 1 + i.val - j.val` is at least `1` for `i, j : Fin n`. -/
theorem decIndex_pos {n : ℕ} (i j : Fin n) : 1 ≤ n + 1 + i.val - j.val := by
  omega

/-- Decapsulation cross-index `n + 1 + i.val - j.val` is at most `2 * n` for `i, j : Fin n`. -/
theorem decIndex_le {n : ℕ} (i j : Fin n) : n + 1 + i.val - j.val ≤ 2 * n := by
  omega

/-- For distinct `i, j : Fin n`, the decapsulation cross-index `n + 1 + i.val - j.val` avoids the
target exponent `n + 1`. -/
theorem decIndex_ne_target {n : ℕ} {i j : Fin n} (hj : j ≠ i) :
    n + 1 + i.val - j.val ≠ n + 1 := by
  have hval : j.val ≠ i.val := Fin.val_ne_of_ne hj
  omega

/-- User index `i.val + 1` avoids the target exponent `n + 1` and lies in `[1, n]`. -/
theorem userIndex_mem_range {n : ℕ} (i : Fin n) :
    1 ≤ i.val + 1 ∧ i.val + 1 ≤ 2 * n ∧ i.val + 1 ≠ n + 1 := by
  omega

private theorem exponent_add_eq {n : ℕ} (i j : Fin n) :
    (i.val + 1) + (n - j.val) = n + 1 + i.val - j.val := by
  omega

end IndexBounds

section Algebraic

variable {q : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- First-group public-key power `α ^ j • g₁`. -/
@[expose] def pkG1 (g₁ : G₁) (α : ZMod q) (j : ℕ) : G₁ :=
  α ^ j • g₁

/-- Second-group public-key power `α ^ j • g₂`. -/
@[expose] def pkG2 (g₂ : G₂) (α : ZMod q) (j : ℕ) : G₂ :=
  α ^ j • g₂

/-- Public group element `v = γ • g₂`. -/
@[expose] def pubV (g₂ : G₂) (γ : ZMod q) : G₂ :=
  γ • g₂

/-- Private user decryption key `d_i = (γ * α ^ (i.val + 1)) • g₁`. -/
@[expose] def userKey (g₁ : G₁) {n : ℕ} (α γ : ZMod q) (i : Fin n) : G₁ :=
  (γ * α ^ (i.val + 1)) • g₁

/-- Punctured first-group public-key table defined only for exponents `k ≠ n + 1`. -/
@[expose] def puncturedPkG1 (g₁ : G₁) (n : ℕ) (α : ZMod q) : (k : ℕ) → k ≠ n + 1 → G₁ :=
  fun k _ => pkG1 g₁ α k

/-- Broadcast encryption header `⟨t • g₂, t • (v + ∑ j ∈ S, g₂_{n - j})⟩`. -/
@[expose] def encHeader (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n))
    (t : ZMod q) : Header G₂ :=
  ⟨t • g₂, t • (pubV g₂ γ + ∑ j ∈ S, pkG2 g₂ α (n - j.val))⟩

/-- Shared session key `(t * α ^ (n + 1)) • pair g₁ g₂`. -/
@[expose] def sessionKey (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    (n : ℕ) (α t : ZMod q) : GT :=
  (t * α ^ (n + 1)) • pair g₁ g₂

/-- Decapsulation from an explicit punctured public-key table `pk₁ : (k : ℕ) → k ≠ n + 1 → G₁`,
syntactically preventing any query at exponent `n + 1`. -/
@[expose] def decKeyWith (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) {n : ℕ}
    (pk₁ : (k : ℕ) → k ≠ n + 1 → G₁) (d_i : G₁) (S : Finset (Fin n)) (i : Fin n)
    (hdr : Header G₂) : GT :=
  pair (pk₁ (i.val + 1) (userIndex_mem_range i).right.right) hdr.c₁ -
    pair (d_i + ∑ j ∈ S.erase i,
      if hj : j = i then 0 else pk₁ (n + 1 + i.val - j.val) (decIndex_ne_target hj)) hdr.c₀

/-- Broadcast decapsulation using `pkG1 g₁ α`. -/
@[expose] def decKey (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) {n : ℕ} (α : ZMod q)
    (d_i : G₁) (S : Finset (Fin n)) (i : Fin n) (hdr : Header G₂) : GT :=
  pair (pkG1 g₁ α (i.val + 1)) hdr.c₁ -
    pair (d_i + ∑ j ∈ S.erase i, pkG1 g₁ α (n + 1 + i.val - j.val)) hdr.c₀

/-- Any punctured key table `pk₁` agreeing with `pkG1 g₁ α` on `[1, 2 * n] \ {n + 1}` produces the
same `decKeyWith` output as `decKey`. -/
theorem decKeyWith_eq_decKey_of_agree (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) {n : ℕ}
    (α : ZMod q) (pk₁ : (k : ℕ) → k ≠ n + 1 → G₁)
    (hagree : ∀ k (hk : k ≠ n + 1), 1 ≤ k → k ≤ 2 * n → pk₁ k hk = pkG1 g₁ α k)
    (d_i : G₁) (S : Finset (Fin n)) (i : Fin n) (hdr : Header G₂) :
    decKeyWith pair pk₁ d_i S i hdr = decKey pair g₁ α d_i S i hdr := by
  have hi := userIndex_mem_range i
  have hfst : pk₁ (i.val + 1) hi.right.right = pkG1 g₁ α (i.val + 1) :=
    hagree (i.val + 1) hi.right.right hi.left hi.right.left
  have hsnd : ∑ j ∈ S.erase i,
      (if hj : j = i then 0 else pk₁ (n + 1 + i.val - j.val) (decIndex_ne_target hj)) =
      ∑ j ∈ S.erase i, pkG1 g₁ α (n + 1 + i.val - j.val) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [hne, ↓reduceDIte]
    exact hagree (n + 1 + i.val - j.val) (decIndex_ne_target hne)
      (decIndex_pos i j) (decIndex_le i j)
  simp only [decKeyWith, decKey, hfst, hsnd]

/-- Specializing `decKeyWith` to `puncturedPkG1 g₁ n α` recovers `decKey`. -/
theorem decKeyWith_puncturedPkG1_eq_decKey (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁)
    {n : ℕ} (α : ZMod q) (d_i : G₁) (S : Finset (Fin n)) (i : Fin n) (hdr : Header G₂) :
    decKeyWith pair (puncturedPkG1 g₁ n α) d_i S i hdr = decKey pair g₁ α d_i S i hdr :=
  decKeyWith_eq_decKey_of_agree pair g₁ α (puncturedPkG1 g₁ n α) (fun _ _ _ _ => rfl)
    d_i S i hdr

private theorem pair_pkG1_encHeader (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁)
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (i : Fin n) (t : ZMod q) :
    pair (pkG1 g₁ α (i.val + 1)) (encHeader g₂ α γ S t).c₁ =
      (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ +
        ∑ j ∈ S, (t * α ^ (n + 1 + i.val - j.val)) • pair g₁ g₂ := by
  simp only [encHeader, pkG1, pubV, pkG2, map_smul, LinearMap.smul_apply, map_add,
    map_sum, smul_add, Finset.smul_sum, smul_smul]
  refine congrArg₂ (· + ·) (by congr 1) (Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  calc t * α ^ (n - j.val) * α ^ (i.val + 1)
      = t * (α ^ (i.val + 1) * α ^ (n - j.val)) := by ring
    _ = t * α ^ (i.val + 1 + (n - j.val)) := by rw [← pow_add]
    _ = t * α ^ (n + 1 + i.val - j.val) := by rw [exponent_add_eq i j]

private theorem pair_decMask_c0 (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (i : Fin n) (t : ZMod q) (d' : G₁) :
    pair (d' + ∑ j ∈ S.erase i, pkG1 g₁ α (n + 1 + i.val - j.val)) (t • g₂) =
      (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ - pair (userKey g₁ α γ i - d') (t • g₂) +
        ∑ j ∈ S.erase i, (t * α ^ (n + 1 + i.val - j.val)) • pair g₁ g₂ := by
  have hd : pair d' (t • g₂) =
      (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ - pair (userKey g₁ α γ i - d') (t • g₂) := by
    have hsplit : d' = userKey g₁ α γ i - (userKey g₁ α γ i - d') := (sub_sub_cancel _ _).symm
    have huk : pair (userKey g₁ α γ i) (t • g₂) = (t * γ * α ^ (i.val + 1)) • pair g₁ g₂ := by
      simp only [userKey, map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      ring
    conv_lhs => rw [hsplit]
    rw [map_sub, LinearMap.sub_apply, huk]
  rw [map_add, LinearMap.add_apply, hd, map_sum, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pkG1, map_smul, LinearMap.smul_apply, smul_smul]

/-- Master decapsulation identity for arbitrary key `d'` and recipient set `S`:
if `i ∈ S`, decapsulation yields `sessionKey + pair (userKey ... i - d') (t • g₂)`;
if `i ∉ S`, decapsulation yields `pair (userKey ... i - d') (t • g₂)`. -/
theorem decKey_encHeader_general (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) (d' : G₁) (S : Finset (Fin n)) (i : Fin n) (t : ZMod q) :
    decKey pair g₁ α d' S i (encHeader g₂ α γ S t) =
      (if i ∈ S then sessionKey pair g₁ g₂ n α t else 0) +
        pair (userKey g₁ α γ i - d') (t • g₂) := by
  classical
  have h1 := pair_pkG1_encHeader pair g₁ g₂ α γ S i t
  have h2 := pair_decMask_c0 pair g₁ g₂ α γ S i t d'
  rw [decKey, h1]
  have hc0 : (encHeader g₂ α γ S t).c₀ = t • g₂ := rfl
  rw [hc0, h2]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sessionKey]
    rw [← Finset.add_sum_erase S (fun j => (t * α ^ (n + 1 + i.val - j.val)) • pair g₁ g₂) hi]
    have hdiag : n + 1 + i.val - i.val = n + 1 := by omega
    rw [hdiag]
    abel
  · simp only [hi, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem hi]
    abel

/-- **Completeness**: for every authorized recipient `i ∈ S`, decapsulating `encHeader` with
`userKey g₁ α γ i` recovers `sessionKey` identically. -/
theorem decKey_encHeader (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (t : ZMod q) :
    decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) =
      sessionKey pair g₁ g₂ n α t := by
  rw [decKey_encHeader_general]
  simp only [hi, ↓reduceIte, sub_self, map_zero, LinearMap.zero_apply, add_zero]

/-- **Punctured-table completeness**: `decKeyWith` recovers `sessionKey` for every `i ∈ S`
without accessing `pkG1` at exponent `n + 1`. -/
theorem decKeyWith_encHeader (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) (pk₁ : (k : ℕ) → k ≠ n + 1 → G₁)
    (hagree : ∀ k (hk : k ≠ n + 1), 1 ≤ k → k ≤ 2 * n → pk₁ k hk = pkG1 g₁ α k)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (t : ZMod q) :
    decKeyWith pair pk₁ (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) =
      sessionKey pair g₁ g₂ n α t := by
  rw [decKeyWith_eq_decKey_of_agree pair g₁ α pk₁ hagree, decKey_encHeader pair g₁ g₂ α γ hi t]

/-- **Non-recipient collapse**: for any excluded user `i ∉ S`, decapsulating `encHeader` with
`userKey g₁ α γ i` produces `0`. -/
theorem decKey_encHeader_of_notMem (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {n : ℕ} (α γ : ZMod q) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (t : ZMod q) :
    decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) = 0 := by
  rw [decKey_encHeader_general]
  simp only [hi, ↓reduceIte, sub_self, map_zero, LinearMap.zero_apply, add_zero]

/-- Non-recipient collapse for the punctured-table decapsulator `decKeyWith`. -/
theorem decKeyWith_encHeader_of_notMem (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁)
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (pk₁ : (k : ℕ) → k ≠ n + 1 → G₁)
    (hagree : ∀ k (hk : k ≠ n + 1), 1 ≤ k → k ≤ 2 * n → pk₁ k hk = pkG1 g₁ α k)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (t : ZMod q) :
    decKeyWith pair pk₁ (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) = 0 := by
  rw [decKeyWith_eq_decKey_of_agree pair g₁ α pk₁ hagree,
    decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t]

private theorem smul_ne_zero_of_ne_zero [Fact q.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod q) M] {c : ZMod q} {m : M} (hc : c ≠ 0) (hm : m ≠ 0) :
    c • m ≠ 0 := by
  intro hzero
  apply hm
  calc m = (c⁻¹ * c) • m := by rw [inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • (c • m) := mul_smul _ _ _
    _ = 0 := by rw [hzero, smul_zero]

/-- **Non-recipient separation**: when `q` is prime, `t ≠ 0`, `α ≠ 0`, and `pair g₁ g₂ ≠ 0`,
an excluded user `i ∉ S` receives `0 ≠ sessionKey`. -/
theorem decKey_encHeader_of_notMem_ne_sessionKey [Fact q.Prime]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ}
    {α γ t : ZMod q} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (ht : t ≠ 0) (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) :
    decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t) ≠
      sessionKey pair g₁ g₂ n α t := by
  rw [decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t]
  exact Ne.symm (smul_ne_zero_of_ne_zero (mul_ne_zero ht (pow_ne_zero (n + 1) hα)) hpair)

/-- Header encapsulation is additive in the randomness scalar `t`. -/
theorem encHeader_add (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (t₁ t₂ : ZMod q) :
    encHeader g₂ α γ S (t₁ + t₂) =
      ⟨(encHeader g₂ α γ S t₁).c₀ + (encHeader g₂ α γ S t₂).c₀,
        (encHeader g₂ α γ S t₁).c₁ + (encHeader g₂ α γ S t₂).c₁⟩ := by
  ext <;> simp only [encHeader, add_smul]

/-- Session key is additive in the randomness scalar `t`. -/
theorem sessionKey_add (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    (n : ℕ) (α t₁ t₂ : ZMod q) :
    sessionKey pair g₁ g₂ n α (t₁ + t₂) =
      sessionKey pair g₁ g₂ n α t₁ + sessionKey pair g₁ g₂ n α t₂ := by
  simp only [sessionKey, add_mul, add_smul]

end Algebraic

section Probability

variable {q : ℕ} {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Probabilistic session-key sampler drawing `t ← ProbComp.uniform (ZMod q)`. -/
@[expose] noncomputable def sampleSessionKey [Fact q.Prime]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) (α : ZMod q) :
    ProbComp GT := do
  let t ← ProbComp.uniform (ZMod q)
  return sessionKey pair g₁ g₂ n α t

/-- Probabilistic header encapsulation drawing `t ← ProbComp.uniform (ZMod q)`. -/
@[expose] noncomputable def sampleEncHeader [Fact q.Prime] (g₂ : G₂) {n : ℕ} (α γ : ZMod q)
    (S : Finset (Fin n)) : ProbComp (Header G₂) := do
  let t ← ProbComp.uniform (ZMod q)
  return encHeader g₂ α γ S t

private theorem smul_bijective_of_card_eq [Fact q.Prime] {M : Type} [AddCommGroup M]
    [Module (ZMod q) M] [Fintype M] (hcard : Fintype.card M = q) {m : M} (hm : m ≠ 0)
    {c : ZMod q} (hc : c ≠ 0) :
    Function.Bijective (fun t : ZMod q => (t * c) • m) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hcard]⟩
  intro t₁ t₂ heq
  have hsub : ((t₁ - t₂) * c) • m = 0 := by
    calc ((t₁ - t₂) * c) • m = (t₁ * c - t₂ * c) • m := by rw [sub_mul]
      _ = (t₁ * c) • m - (t₂ * c) • m := sub_smul _ _ _
      _ = 0 := sub_eq_zero.mpr heq
  by_contra hne
  exact smul_ne_zero_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hc) hm hsub

/-- **Session-key uniformity**: when `q` is prime, `α ≠ 0`, `pair g₁ g₂ ≠ 0`, and
`Fintype.card GT = q`, drawing `t` uniformly yields the exact uniform distribution on `GT`. -/
theorem eval_sampleSessionKey_uniform [Fact q.Prime] [Fintype GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) {α : ZMod q}
    (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q) :
    ProbComp.eval (sampleSessionKey pair g₁ g₂ n α) = PMF.uniformOfFintype GT := by
  have : Nonempty GT :=
    Fintype.card_pos_iff.mp (hcard ▸ Nat.Prime.pos Fact.out)
  have hbij := smul_bijective_of_card_eq hcard hpair (pow_ne_zero (n + 1) hα)
  simp only [sampleSessionKey, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  change PMF.map (fun t => sessionKey pair g₁ g₂ n α t) (PMF.uniformOfFintype (ZMod q)) =
    PMF.uniformOfFintype GT
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)

/-- **Header `c₀` uniformity**: when `q` is prime, `g₂ ≠ 0`, and `Fintype.card G₂ = q`, the
first component `hdr.c₀` of `sampleEncHeader` is distributed uniformly over `G₂`. -/
theorem eval_sampleHeaderC0_uniform [Fact q.Prime] [Fintype G₂]
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (hg₂ : g₂ ≠ 0)
    (hcard : Fintype.card G₂ = q) :
    ProbComp.eval (do
        let hdr ← sampleEncHeader g₂ α γ S
        return hdr.c₀) = PMF.uniformOfFintype G₂ := by
  have : Nonempty G₂ :=
    Fintype.card_pos_iff.mp (hcard ▸ Nat.Prime.pos Fact.out)
  have hbij : Function.Bijective (fun t : ZMod q => t • g₂) := by
    simpa only [mul_one] using smul_bijective_of_card_eq hcard hg₂ one_ne_zero
  simp only [sampleEncHeader, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    encHeader, PMF.bind_bind, PMF.pure_bind]
  change PMF.map (fun t : ZMod q => t • g₂) (PMF.uniformOfFintype (ZMod q)) =
    PMF.uniformOfFintype G₂
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)

/-- **Decapsulation distribution**: decapsulating a sampled `encHeader` with `userKey g₁ α γ i`
yields `ProbComp.eval (sampleSessionKey ...)` (`= PMF.uniformOfFintype GT` under non-degeneracy)
when `i ∈ S`, and the point mass `PMF.pure 0` when `i ∉ S`. -/
theorem eval_decKey_sampleEncHeader [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (i : Fin n) :
    ProbComp.eval (do
        let hdr ← sampleEncHeader g₂ α γ S
        return decKey pair g₁ α (userKey g₁ α γ i) S i hdr) =
      if i ∈ S then ProbComp.eval (sampleSessionKey pair g₁ g₂ n α) else PMF.pure 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sampleEncHeader, sampleSessionKey, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    congr 1
    ext t
    rw [decKey_encHeader pair g₁ g₂ α γ hi t]
  · simp only [hi, ↓reduceIte, sampleEncHeader, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hconst : (fun t : ZMod q =>
        PMF.pure (decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t))) =
        fun _ => PMF.pure 0 := by
      ext t
      rw [decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t]
    rw [hconst, PMF.bind_const]

end Probability

end Cslib.Crypto.BGWBroadcastEnc
