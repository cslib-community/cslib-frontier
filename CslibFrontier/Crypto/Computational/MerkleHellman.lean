/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# Exact Algebraic Core of Merkle–Hellman Knapsack Encryption

This module formalizes only the exact trapdoor inversion, superincreasing subset-sum uniqueness,
and greedy backward decoding algebra of the basic single-iteration Merkle–Hellman knapsack
public-key cryptosystem (Merkle and Hellman, IEEE Trans. Inf. Theory 1978).

**Cryptographic status:** the Merkle–Hellman knapsack cryptosystem is **classically insecure /
broken**—Shamir (1982) gave a polynomial-time attack recovering trapdoors or equivalent decoders
from the public key alone. Nothing in this module claims computational hardness, CPA security, or
one-wayness of the subset-sum public key.

* **Superincreasing chains (`Superincreasing`, `subsetSum`, `greedyDecode`):** a weight vector
  `w : Fin n → ℕ` with `∑ j < i, w j < w i` uniquely determines bit vectors from their subset sums
  (`subsetSum_inj_of_superincreasing`), is additive on bit-disjoint vectors
  (`subsetSum_or_of_disjoint`), and admits exact top-down greedy decoding
  (`greedyDecode_subsetSum_eq`).
* **Modular trapdoor (`pubKey`, `decrypt`):** scaling `w` modulo `q` with `Nat.Coprime r q` and
  `∑ i, w i < q` yields `pubKey q r w i := (r * w i) % q`, knapsack encryption via
  `subsetSum (pubKey q r w) m`, and `ZMod q`-inverse decoding `decrypt`, satisfying
  `decrypt_encrypt_eq` for every `m` (and more generally `decrypt_encrypt_mod` modulo `q`).
* **Bounded disjoint additive homomorphism:** for bit-disjoint messages `m₁, m₂` with combined sum
  `subsetSum w m₁ + subsetSum w m₂ < q`, ciphertext addition decrypts to pointwise `m₁ || m₂`
  (`subsetSum_or_of_disjoint`, `decrypt_encrypt_add_of_disjoint`).
* **Non-coprime / divisibility collision boundary:** shared factors `q ∣ r * w i` when
  `¬ Nat.Coprime r q` cause distinct plaintexts to collide under `subsetSum (pubKey q r w)`
  (`subsetSum_pubKey_update_eq_of_dvd`).

## Main definitions

* `Cslib.Crypto.MerkleHellman.Superincreasing`: superincreasing condition `∑ j < i, w j < w i`.
* `Cslib.Crypto.MerkleHellman.subsetSum`: binary subset sum `∑ i, if b i then w i else 0`.
* `Cslib.Crypto.MerkleHellman.greedyDecode`: top-down greedy decoder over `Fin n`.
* `Cslib.Crypto.MerkleHellman.pubKey`: modular trapdoor public weights `(r * w i) % q`.
* `Cslib.Crypto.MerkleHellman.decrypt`: trapdoor decryption via `ZMod q` multiplication by
  `(r : ZMod q)⁻¹` followed by `greedyDecode`.

## Main results

* `Cslib.Crypto.MerkleHellman.greedyDecode_subsetSum_eq`: exact greedy decoding for every
  superincreasing weight vector.
* `Cslib.Crypto.MerkleHellman.subsetSum_inj_of_superincreasing`: injectivity of `subsetSum w`.
* `Cslib.Crypto.MerkleHellman.subsetSum_or_of_disjoint`: additivity of `subsetSum w` on
  bit-disjoint Boolean vectors.
* `Cslib.Crypto.MerkleHellman.decrypt_encrypt_mod`: general `subsetSum w m % q` decryption law for
  any weight vector whenever `Nat.Coprime r q`.
* `Cslib.Crypto.MerkleHellman.decrypt_encrypt_eq`: exact decryption completeness under
  `Superincreasing w`, `∑ i, w i < q`, and `Nat.Coprime r q`.
* `Cslib.Crypto.MerkleHellman.decrypt_encrypt_add_of_disjoint`: homomorphic decryption of summed
  disjoint ciphertexts when `subsetSum w m₁ + subsetSum w m₂ < q`.
* `Cslib.Crypto.MerkleHellman.subsetSum_pubKey_update_eq_of_dvd`: plaintext collision on
  coordinate `i` whenever `q ∣ r * w i`.

## Scope

* Only the algebraic trapdoor inversion and greedy decoding mechanism of Merkle–Hellman (1978) are
  modeled; Shamir's (1982) attack, multi-iteration Merkle–Hellman, computational hardness, and PPT
  machine encodings are out of scope.
-/

public section

namespace Cslib.Crypto.MerkleHellman

section SubsetSumAndGreedy

/-- A weight vector `w : Fin n → ℕ` is superincreasing if every weight strictly exceeds the sum of
all preceding weights. -/
@[expose] def Superincreasing {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), w j < w i

/-- Binary subset sum `∑ i, if b i then w i else 0`. -/
@[expose] def subsetSum {n : ℕ} (w : Fin n → ℕ) (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if b i then w i else 0

/-- Top-down greedy decoder recovering a `Fin n → Bool` vector from a target integer sum. -/
@[expose] def greedyDecode : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ → (Fin n → Bool)
  | 0, _, _ => Fin.elim0
  | _ + 1, w, target =>
      Fin.snoc
        (greedyDecode (w ∘ Fin.castSucc)
          (if w (Fin.last _) ≤ target then target - w (Fin.last _) else target))
        (decide (w (Fin.last _) ≤ target))

private theorem subsetSum_le_sum {n : ℕ} (w : Fin n → ℕ) (b : Fin n → Bool) :
    subsetSum w b ≤ ∑ i : Fin n, w i := by
  refine Finset.sum_le_sum fun i _ => ?_
  cases b i
  · exact Nat.zero_le _
  · exact le_rfl

private theorem sum_filter_lt_castSucc {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < i), w (Fin.castSucc j) =
      ∑ k ∈ Finset.univ.filter (· < Fin.castSucc i), w k := by
  have hset :
      Finset.univ.filter (· < Fin.castSucc i) =
        (Finset.univ.filter (· < i)).image Fin.castSucc := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def,
      Fin.val_castSucc]
    refine ⟨fun hx => ⟨⟨x.val, hx.trans i.isLt⟩, hx, rfl⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩
    exact hj
  rw [hset, Finset.sum_image]
  intro a _ b _ hab
  exact Fin.castSucc_injective n hab

private theorem sum_filter_lt_last {n : ℕ} (w : Fin (n + 1) → ℕ) :
    ∑ j : Fin n, w (Fin.castSucc j) = ∑ k ∈ Finset.univ.filter (· < Fin.last n), w k := by
  have hset :
      Finset.univ.filter (· < Fin.last n) = (Finset.univ : Finset (Fin n)).image Fin.castSucc := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def,
      Fin.val_last]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  rw [hset, Finset.sum_image]
  intro a _ b _ hab
  exact Fin.castSucc_injective n hab

private theorem superincreasing_castSucc {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : Superincreasing w) :
    Superincreasing (w ∘ Fin.castSucc) := by
  intro i
  dsimp only [Function.comp_apply]
  rw [sum_filter_lt_castSucc]
  exact hw (Fin.castSucc i)

private theorem sum_castSucc_lt_last {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : Superincreasing w) :
    ∑ i : Fin n, w (Fin.castSucc i) < w (Fin.last n) := by
  rw [sum_filter_lt_last]
  exact hw (Fin.last n)

/-- Exact greedy decoding: for any superincreasing weight vector `w`, `greedyDecode w` strictly
inverts `subsetSum w`. -/
theorem greedyDecode_subsetSum_eq :
    ∀ {n : ℕ} {w : Fin n → ℕ}, Superincreasing w → ∀ b : Fin n → Bool,
      greedyDecode w (subsetSum w b) = b
  | 0, _, _, b => funext fun i => Fin.elim0 i
  | n + 1, w, hw, b => by
    have hsplit :
        subsetSum w b =
          subsetSum (w ∘ Fin.castSucc) (b ∘ Fin.castSucc) +
            (if b (Fin.last n) then w (Fin.last n) else 0) :=
      Fin.sum_univ_castSucc (fun i => if b i then w i else 0)
    have hrem : subsetSum (w ∘ Fin.castSucc) (b ∘ Fin.castSucc) < w (Fin.last n) :=
      Nat.lt_of_le_of_lt (subsetSum_le_sum _ _) (sum_castSucc_lt_last hw)
    have hih := greedyDecode_subsetSum_eq (superincreasing_castSucc hw) (b ∘ Fin.castSucc)
    have hsnoc : Fin.snoc (b ∘ Fin.castSucc) (b (Fin.last n)) = b :=
      funext (Fin.lastCases (Fin.snoc_last _ _) fun j => Fin.snoc_castSucc _ _ j)
    dsimp only [greedyDecode]
    cases hlast : b (Fin.last n)
    · have hval : subsetSum w b = subsetSum (w ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
        rw [hsplit, hlast]
        rfl
      have hnot : ¬ w (Fin.last n) ≤ subsetSum (w ∘ Fin.castSucc) (b ∘ Fin.castSucc) :=
        Nat.not_le_of_gt hrem
      rw [hval]
      simp only [hnot, decide_false, ↓reduceIte, hih]
      rw [hlast] at hsnoc
      exact hsnoc
    · have hval :
          subsetSum w b = subsetSum (w ∘ Fin.castSucc) (b ∘ Fin.castSucc) + w (Fin.last n) := by
        rw [hsplit, hlast]
        rfl
      have hle :
          w (Fin.last n) ≤ subsetSum (w ∘ Fin.castSucc) (b ∘ Fin.castSucc) + w (Fin.last n) :=
        Nat.le_add_left _ _
      rw [hval]
      simp only [hle, decide_true, ↓reduceIte, Nat.add_sub_cancel, hih]
      rw [hlast] at hsnoc
      exact hsnoc

/-- Unique subset-sum representation: `subsetSum w` is injective on `Fin n → Bool` whenever `w` is
superincreasing. -/
theorem subsetSum_inj_of_superincreasing {n : ℕ} {w : Fin n → ℕ} (hw : Superincreasing w) :
    Function.Injective (subsetSum w) :=
  fun b₁ b₂ h => by rw [← greedyDecode_subsetSum_eq hw b₁, h, greedyDecode_subsetSum_eq hw b₂]

/-- Disjoint subset-sum additivity: for bit-disjoint vectors `m₁, m₂`, the subset sum of
`m₁ || m₂` equals the sum of their individual subset sums. -/
theorem subsetSum_or_of_disjoint {n : ℕ} (w : Fin n → ℕ) {m₁ m₂ : Fin n → Bool}
    (hdisj : ∀ i, ¬(m₁ i = true ∧ m₂ i = true)) :
    subsetSum w (fun i => m₁ i || m₂ i) = subsetSum w m₁ + subsetSum w m₂ := by
  simp only [subsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm₁ : m₁ i = true <;> by_cases hm₂ : m₂ i = true
  · exact absurd ⟨hm₁, hm₂⟩ (hdisj i)
  all_goals simp [hm₁, hm₂]

end SubsetSumAndGreedy

section Trapdoor

/-- Merkle–Hellman modular public key `pubKey q r w i = (r * w i) % q`. -/
@[expose] def pubKey {n : ℕ} (q r : ℕ) (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  (r * w i) % q

/-- Merkle–Hellman trapdoor decryption using the modular inverse of `r` in `ZMod q` followed by
`greedyDecode`. -/
@[expose] def decrypt {n : ℕ} (w : Fin n → ℕ) (q r c : ℕ) : Fin n → Bool :=
  greedyDecode w ((c : ZMod q) * (r : ZMod q)⁻¹).val

private theorem natCast_subsetSum_pubKey {n : ℕ} (q r : ℕ) (w : Fin n → ℕ) (m : Fin n → Bool) :
    (subsetSum (pubKey q r w) m : ZMod q) = (r : ZMod q) * (subsetSum w m : ZMod q) := by
  simp only [pubKey, subsetSum, Nat.cast_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases m i
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero]
  · simp only [↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]

/-- General modular decryption law: whenever `Nat.Coprime r q`, decrypting an encrypted message
evaluates `greedyDecode w` at `subsetSum w m % q`. -/
theorem decrypt_encrypt_mod {n q r : ℕ} (w : Fin n → ℕ) (m : Fin n → Bool)
    (hr : Nat.Coprime r q) :
    decrypt w q r (subsetSum (pubKey q r w) m) = greedyDecode w (subsetSum w m % q) := by
  have hcast :
      (subsetSum (pubKey q r w) m : ZMod q) * (r : ZMod q)⁻¹ = (subsetSum w m : ZMod q) := by
    rw [natCast_subsetSum_pubKey, mul_comm (r : ZMod q), mul_assoc, ZMod.coe_mul_inv_eq_one r hr,
      mul_one]
  rw [decrypt, hcast, ZMod.val_natCast]

/-- Exact Merkle–Hellman decryption completeness: when `w` is superincreasing with `∑ i, w i < q`
and `Nat.Coprime r q`, decryption strictly recovers every message `m : Fin n → Bool`. -/
theorem decrypt_encrypt_eq {n q r : ℕ} (w : Fin n → ℕ) (m : Fin n → Bool)
    (hw : Superincreasing w) (hq : ∑ i : Fin n, w i < q) (hr : Nat.Coprime r q) :
    decrypt w q r (subsetSum (pubKey q r w) m) = m := by
  have hlt : subsetSum w m < q := Nat.lt_of_le_of_lt (subsetSum_le_sum w m) hq
  rw [decrypt_encrypt_mod w m hr, Nat.mod_eq_of_lt hlt, greedyDecode_subsetSum_eq hw m]

/-- Bounded homomorphic decryption of disjoint ciphertexts: when `m₁, m₂` are bit-disjoint and
their combined superincreasing sum `subsetSum w m₁ + subsetSum w m₂ < q`, decrypting the summed
ciphertext recovers `fun i => m₁ i || m₂ i`. -/
theorem decrypt_encrypt_add_of_disjoint {n q r : ℕ} (w : Fin n → ℕ)
    {m₁ m₂ : Fin n → Bool} (hw : Superincreasing w) (hr : Nat.Coprime r q)
    (hdisj : ∀ i, ¬(m₁ i = true ∧ m₂ i = true))
    (hsum : subsetSum w m₁ + subsetSum w m₂ < q) :
    decrypt w q r (subsetSum (pubKey q r w) m₁ + subsetSum (pubKey q r w) m₂) =
      fun i => m₁ i || m₂ i := by
  have hor : subsetSum w (fun i => m₁ i || m₂ i) = subsetSum w m₁ + subsetSum w m₂ :=
    subsetSum_or_of_disjoint w hdisj
  have hlt : subsetSum w (fun i => m₁ i || m₂ i) < q := hor ▸ hsum
  rw [← subsetSum_or_of_disjoint (pubKey q r w) hdisj,
    decrypt_encrypt_mod w (fun i => m₁ i || m₂ i) hr,
    Nat.mod_eq_of_lt hlt, greedyDecode_subsetSum_eq hw]

/-- Non-coprime / divisibility collision boundary: whenever `q ∣ r * w i`, public weight
`pubKey q r w i` vanishes modulo `q`, so toggling coordinate `i` produces identical ciphertexts. -/
theorem subsetSum_pubKey_update_eq_of_dvd {n : ℕ} {q r : ℕ} (w : Fin n → ℕ) (m : Fin n → Bool)
    {i : Fin n} (hdvd : q ∣ r * w i) :
    subsetSum (pubKey q r w) (Function.update m i true) =
      subsetSum (pubKey q r w) (Function.update m i false) := by
  simp only [subsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, pubKey, Nat.mod_eq_zero_of_dvd hdvd, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [Function.update_of_ne hj]

end Trapdoor

end Cslib.Crypto.MerkleHellman
