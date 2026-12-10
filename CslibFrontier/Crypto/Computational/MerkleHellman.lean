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
* **Superincreasing weight growth, overflow sharpness & parity laws:** every superincreasing chain
  grows at least exponentially (`Superincreasing.pow_le`, `Superincreasing.sum_add_one_ge_two_pow`,
  `two_pow_le_of_sum_lt`), with `superincreasingPow n` achieving the tight threshold `2 ^ n - 1`
  (`sum_superincreasingPow`, `sum_superincreasingPow_lt_two_pow`); when `q ≤ ∑ i, w i`,
  `decrypt_allOnes_ne_of_le_sum` shows `∑ w < q` is necessary via `subsetSum_greedyDecode_le`,
  while valid parameters enforce `0 < pubKey q r w i` (`pubKey_pos_of_valid`). Modulo-`2` weight
  uniformity controls ciphertext parity (`subsetSum_mod_two_eq_of_odd`,
  `subsetSum_mod_two_eq_zero_of_even`).

## Main definitions

* `Cslib.Crypto.MerkleHellman.Superincreasing`: superincreasing condition `∑ j < i, w j < w i`.
* `Cslib.Crypto.MerkleHellman.subsetSum`: binary subset sum `∑ i, if b i then w i else 0`.
* `Cslib.Crypto.MerkleHellman.greedyDecode`: top-down greedy decoder over `Fin n`.
* `Cslib.Crypto.MerkleHellman.pubKey`: modular trapdoor public weights `(r * w i) % q`.
* `Cslib.Crypto.MerkleHellman.decrypt`: trapdoor decryption via `ZMod q` multiplication by
  `(r : ZMod q)⁻¹` followed by `greedyDecode`.
* `Cslib.Crypto.MerkleHellman.superincreasingPow`: canonical minimal weights `fun i => 2 ^ (i : ℕ)`.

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
* `Cslib.Crypto.MerkleHellman.Superincreasing.pow_le`,
  `Cslib.Crypto.MerkleHellman.Superincreasing.sum_add_one_ge_two_pow`,
  `Cslib.Crypto.MerkleHellman.two_pow_le_of_sum_lt`: exponential lower bounds on weights, sums,
  and valid moduli (`2 ^ n ≤ q`).
* `Cslib.Crypto.MerkleHellman.superincreasing_superincreasingPow`,
  `Cslib.Crypto.MerkleHellman.sum_superincreasingPow`,
  `Cslib.Crypto.MerkleHellman.sum_superincreasingPow_lt_two_pow`: canonical minimal powers achieving
  `∑ i, 2 ^ (i : ℕ) = 2 ^ n - 1 < 2 ^ n`.
* `Cslib.Crypto.MerkleHellman.pubKey_pos_of_valid`,
  `Cslib.Crypto.MerkleHellman.pubKey_eq_of_mod_eq_one`: positivity of valid public weights and
  unmasked identity when `r % q = 1`.
* `Cslib.Crypto.MerkleHellman.subsetSum_greedyDecode_le`,
  `Cslib.Crypto.MerkleHellman.decrypt_allOnes_ne_of_le_sum`: greedy-sum upper bound and overflow
  decryption failure on all-ones plaintexts whenever `q ≤ ∑ i, w i`.
* `Cslib.Crypto.MerkleHellman.subsetSum_mod_two_eq_of_odd`,
  `Cslib.Crypto.MerkleHellman.subsetSum_mod_two_eq_zero_of_even`: ciphertext parity laws for odd
  and even public weights.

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

section WeightGrowthAndSharpness

private theorem sum_range_two_pow_add_one (m : ℕ) :
    (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_right_comm, ih, pow_succ, Nat.mul_two]

private theorem sum_filter_lt_two_pow {n : ℕ} (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < i), 2 ^ (j : ℕ) = ∑ k ∈ Finset.range (i : ℕ), 2 ^ k := by
  refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    have hkn : k < n := (Finset.mem_range.mp hk).trans i.isLt
    exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  · intro _ _
    rfl

/-- Canonical minimal superincreasing weight vector `superincreasingPow n i = 2 ^ (i : ℕ)`. -/
@[expose] def superincreasingPow (n : ℕ) (i : Fin n) : ℕ :=
  2 ^ (i : ℕ)

/-- `superincreasingPow n` is strictly superincreasing for every dimension `n`. -/
theorem superincreasing_superincreasingPow (n : ℕ) :
    Superincreasing (superincreasingPow n) := by
  intro i
  dsimp only [superincreasingPow]
  rw [sum_filter_lt_two_pow]
  have hsum := sum_range_two_pow_add_one (i : ℕ)
  omega

/-- Exact weight sum of `superincreasingPow n`: `∑ i, 2 ^ (i : ℕ) = 2 ^ n - 1`. -/
theorem sum_superincreasingPow (n : ℕ) :
    ∑ i : Fin n, superincreasingPow n i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ j : Fin n, superincreasingPow (n + 1) (Fin.castSucc j) =
        ∑ j : Fin n, superincreasingPow n j :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hcast, ih]
    dsimp only [superincreasingPow, Fin.val_last]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ, Nat.mul_two]
    omega

/-- `superincreasingPow n` has weight sum strictly less than `2 ^ n`. -/
theorem sum_superincreasingPow_lt_two_pow (n : ℕ) :
    ∑ i : Fin n, superincreasingPow n i < 2 ^ n := by
  rw [sum_superincreasingPow]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Every superincreasing weight vector satisfies `2 ^ (i : ℕ) ≤ w i`. -/
theorem Superincreasing.pow_le {n : ℕ} {w : Fin n → ℕ} (hw : Superincreasing w) (i : Fin n) :
    2 ^ (i : ℕ) ≤ w i := by
  obtain ⟨k, hk, hik⟩ : ∃ k < n, (i : ℕ) = k := ⟨i.val, i.isLt, rfl⟩
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst hik
    have hsum :
        ∑ j ∈ Finset.univ.filter (· < i), 2 ^ (j : ℕ) ≤
          ∑ j ∈ Finset.univ.filter (· < i), w j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hlt : (j : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hj).2
      exact ih (j : ℕ) hlt j (hlt.trans i.isLt) rfl
    rw [sum_filter_lt_two_pow] at hsum
    have hlt := hw i
    have hpow := sum_range_two_pow_add_one (i : ℕ)
    omega

/-- Every superincreasing weight vector satisfies `2 ^ n ≤ ∑ i, w i + 1`. -/
theorem Superincreasing.sum_add_one_ge_two_pow {n : ℕ} {w : Fin n → ℕ}
    (hw : Superincreasing w) :
    2 ^ n ≤ ∑ i : Fin n, w i + 1 := by
  have hle : ∑ i : Fin n, superincreasingPow n i ≤ ∑ i : Fin n, w i :=
    Finset.sum_le_sum fun i _ => hw.pow_le i
  rw [sum_superincreasingPow] at hle
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Any modulus `q` strictly exceeding a superincreasing weight sum must satisfy `2 ^ n ≤ q`,
showing `q = 2 ^ n` is the minimum possible modulus. -/
theorem two_pow_le_of_sum_lt {n q : ℕ} {w : Fin n → ℕ} (hw : Superincreasing w)
    (hq : ∑ i : Fin n, w i < q) :
    2 ^ n ≤ q := by
  have h := hw.sum_add_one_ge_two_pow
  omega

/-- Every superincreasing weight `w i` in a valid parameter tuple `(w, q, r)` with `∑ w < q` and
`Nat.Coprime r q` yields a strictly positive public key weight `0 < pubKey q r w i`. -/
theorem pubKey_pos_of_valid {n q r : ℕ} {w : Fin n → ℕ} (hw : Superincreasing w)
    (hq : ∑ i : Fin n, w i < q) (hr : Nat.Coprime r q) (i : Fin n) :
    0 < pubKey q r w i := by
  have hwi_pos : 0 < w i := lt_of_lt_of_le (Nat.two_pow_pos i) (hw.pow_le i)
  have hwi_lt : w i < q := by
    have hle : w i ≤ ∑ j : Fin n, w j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt hle hq
  have hndvd_w : ¬ q ∣ w i := Nat.not_dvd_of_pos_of_lt hwi_pos hwi_lt
  have hndvd : ¬ q ∣ r * w i := fun hd => hndvd_w (hr.symm.dvd_of_dvd_mul_left hd)
  exact Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))

/-- When `r % q = 1` and `∑ i, w i < q`, the public key equals the private weight vector `w`. -/
theorem pubKey_eq_of_mod_eq_one {n q r : ℕ} (w : Fin n → ℕ)
    (hq : ∑ i : Fin n, w i < q) (hr1 : r % q = 1) :
    pubKey q r w = w := by
  funext i
  have hwi_lt : w i < q := by
    have hle : w i ≤ ∑ j : Fin n, w j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt hle hq
  simp only [pubKey, Nat.mul_mod, hr1, one_mul, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hwi_lt

/-- General greedy-decoding weight bound: for every weight vector `w` and integer target `t`,
`subsetSum w (greedyDecode w t) ≤ t` (without assuming `Superincreasing w`). -/
theorem subsetSum_greedyDecode_le :
    ∀ {n : ℕ} (w : Fin n → ℕ) (t : ℕ), subsetSum w (greedyDecode w t) ≤ t
  | 0, _, _ => by simp [subsetSum]
  | n + 1, w, t => by
    have hsplit :
        subsetSum w (greedyDecode w t) =
          subsetSum (w ∘ Fin.castSucc) (greedyDecode w t ∘ Fin.castSucc) +
            (if greedyDecode w t (Fin.last n) then w (Fin.last n) else 0) :=
      Fin.sum_univ_castSucc _
    have hdec : greedyDecode w t =
        Fin.snoc
          (greedyDecode (w ∘ Fin.castSucc)
            (if w (Fin.last n) ≤ t then t - w (Fin.last n) else t))
          (decide (w (Fin.last n) ≤ t)) := rfl
    have hcast :
        (greedyDecode w t ∘ Fin.castSucc) =
          greedyDecode (w ∘ Fin.castSucc)
            (if w (Fin.last n) ≤ t then t - w (Fin.last n) else t) := by
      funext j
      rw [hdec]
      exact Fin.snoc_castSucc _ _ j
    have hlast : greedyDecode w t (Fin.last n) = decide (w (Fin.last n) ≤ t) := by
      rw [hdec]
      exact Fin.snoc_last _ _
    rw [hsplit, hcast, hlast]
    by_cases hle : w (Fin.last n) ≤ t
    · simp only [hle, decide_true, ↓reduceIte]
      have hih := subsetSum_greedyDecode_le (w ∘ Fin.castSucc) (t - w (Fin.last n))
      omega
    · simp only [hle, decide_false, ↓reduceIte]
      exact subsetSum_greedyDecode_le (w ∘ Fin.castSucc) t

/-- Overflow sharpness: when `0 < q`, `Nat.Coprime r q`, and `q ≤ ∑ i, w i`, trapdoor decryption
fails on the all-ones plaintext `fun _ => true`, showing `∑ i, w i < q` cannot be relaxed. -/
theorem decrypt_allOnes_ne_of_le_sum {n q r : ℕ} (w : Fin n → ℕ)
    (hq0 : 0 < q) (hr : Nat.Coprime r q) (hle : q ≤ ∑ i : Fin n, w i) :
    decrypt w q r (subsetSum (pubKey q r w) (fun _ => true)) ≠ fun _ => true := by
  intro heq
  rw [decrypt_encrypt_mod w (fun _ => true) hr] at heq
  have hsum : subsetSum w (fun _ : Fin n => true) = ∑ i : Fin n, w i := by
    simp [subsetSum]
  have hle' := subsetSum_greedyDecode_le w (subsetSum w (fun _ => true) % q)
  rw [heq, hsum] at hle'
  exact Nat.not_lt_of_ge (hle.trans hle') (Nat.mod_lt _ hq0)

/-- Ciphertext parity law for odd weights: when every weight satisfies `pk i % 2 = 1`, ciphertext
parity `subsetSum pk m % 2` equals Hamming-weight parity `(∑ i, if m i then 1 else 0) % 2`. -/
theorem subsetSum_mod_two_eq_of_odd {n : ℕ} (pk : Fin n → ℕ) (m : Fin n → Bool)
    (hodd : ∀ i, pk i % 2 = 1) :
    subsetSum pk m % 2 = (∑ i : Fin n, if m i then 1 else 0) % 2 := by
  simp only [subsetSum]
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun i => if m i then 1 else 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases m i <;> simp [hodd i]

/-- Ciphertext parity invariance for even weights: when every weight satisfies `pk i % 2 = 0`,
every ciphertext is even. -/
theorem subsetSum_mod_two_eq_zero_of_even {n : ℕ} (pk : Fin n → ℕ) (m : Fin n → Bool)
    (heven : ∀ i, pk i % 2 = 0) :
    subsetSum pk m % 2 = 0 := by
  rw [subsetSum, Finset.sum_nat_mod]
  have h0 : ∑ i : Fin n, (if m i then pk i else 0) % 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    cases m i <;> simp [heven i]
  simp [h0]

end WeightGrowthAndSharpness

end Cslib.Crypto.MerkleHellman
