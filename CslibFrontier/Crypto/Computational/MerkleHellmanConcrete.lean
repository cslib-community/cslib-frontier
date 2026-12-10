/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MerkleHellman
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security, correctness bounds, and separations for Merkle–Hellman

Provides concrete finite-parameter and resource-indexed (`Game.SuccWithin`,
`Game.IndistinguishableWithin`) correctness guarantees, superincreasing weight growth laws, and
explicit zero-coin attack separations over `CslibFrontier.Crypto.Computational.MerkleHellman`
(`#4088`, `#5293`).

* **Minimal superincreasing growth and sharp modulus threshold (`superincreasingPow`,
  `superincreasing_superincreasingPow`, `sum_superincreasingPow`, `Superincreasing.pow_le`,
  `Superincreasing.sum_add_one_ge_two_pow`, `two_pow_le_of_sum_lt`):** every superincreasing
  weight vector satisfies `2 ^ (i : ℕ) ≤ w i` and `2 ^ n ≤ ∑ i, w i + 1`, so any modulus `q`
  admitting `∑ i, w i < q` satisfies `2 ^ n ≤ q`, with `superincreasingPow n` achieving the
  minimum feasible bound `∑ i, w i = 2 ^ n - 1` (impossible at `q = 2 ^ n - 1`, complete at
  `q = 2 ^ n` with `r = 1` and at `q = 2 ^ n + 1` with `r = 2` for `1 ≤ n`).
* **Concrete `0`-error decryption and additive homomorphism games (`merkleHellmanDecErrorGame`,
  `merkleHellmanAddDecErrorGame`, `succWithin_merkleHellmanDecError`,
  `succWithin_merkleHellmanAddDecError`, `succWithin_merkleHellmanDecError_superincreasingPow`):**
  arbitrary-`{Resource} {Within}` zero-failure decryption and disjoint ciphertext addition laws
  derived from `decrypt_encrypt_eq` and `decrypt_encrypt_add_of_disjoint`.
* **Concrete IND and message-recovery guessing games (`IndAdversary`, `merkleHellmanIndGame`,
  `merkleHellmanGuessGame`, `indistinguishableWithin_merkleHellmanInd_of_all_dvd`,
  `succWithin_merkleHellmanGuess_of_all_dvd`):** explicit security games plus exact collapse
  characterizations when `∀ i, q ∣ r * w i` (trivial ciphertext `0` gives `0`-advantage IND and
  `2 ^ (-dim n)` optimal guessing, at the price of `= 1` decryption failure).
* **Explicit computable attacks (`reencryptIndAdversary`, `greedyIndAdversary`,
  `parityIndAdversary`, `greedyDecodeAdversary`, `collidingMsgAdv`, `allOnesMsgAdv`):**
  zero-coin computable distinguishers and decoders achieving exact advantage `= 1` or success
  probability `= 1` for deterministic re-encryption (breaking every valid parameter choice with
  `0 < dim n`), superincreasing public keys (`r ≡ 1 [MOD q]`), odd-weight parity leakage
  (`subsetSum_mod_two_eq_of_odd`), divisible moduli (`q ∣ r * w i`), and modulus overflow
  (`q ≤ ∑ i, w i` via `subsetSum_greedyDecode_le`). Every negative bound uses pointwise `Within`
  admission (`Game.IndistinguishableWithin.not_of_lt` / `Game.SuccWithin.not_of_lt`).

## Main definitions

* `Cslib.Crypto.MerkleHellman.superincreasingPow`: canonical minimal weights `fun i => 2 ^ (i : ℕ)`.
* `Cslib.Crypto.MerkleHellman.merkleHellmanDecErrorGame`: concrete decryption failure game.
* `Cslib.Crypto.MerkleHellman.merkleHellmanAddDecErrorGame`: concrete disjoint-sum failure game.
* `Cslib.Crypto.MerkleHellman.IndAdversary`: two-stage chosen-plaintext IND adversary.
* `Cslib.Crypto.MerkleHellman.merkleHellmanIndGame`: concrete two-message IND game.
* `Cslib.Crypto.MerkleHellman.merkleHellmanGuessGame`: uniform message-recovery game.
* `Cslib.Crypto.MerkleHellman.firstIdx`: computable smallest-index search over `Fin d`.
* `Cslib.Crypto.MerkleHellman.reencryptIndAdversary`: deterministic re-encryption distinguisher.
* `Cslib.Crypto.MerkleHellman.greedyIndAdversary`: greedy-decoding IND distinguisher.
* `Cslib.Crypto.MerkleHellman.parityIndAdversary`: ciphertext parity distinguisher.
* `Cslib.Crypto.MerkleHellman.greedyDecodeAdversary`: greedy-decoding message recovery attack.
* `Cslib.Crypto.MerkleHellman.collidingMsgAdv`: divisibility collision failure witness.
* `Cslib.Crypto.MerkleHellman.allOnesMsgAdv`: modulus overflow failure witness.

## Main results

* `Cslib.Crypto.MerkleHellman.Superincreasing.pow_le`: `2 ^ (i : ℕ) ≤ w i`.
* `Cslib.Crypto.MerkleHellman.Superincreasing.sum_add_one_ge_two_pow`: `2 ^ n ≤ ∑ i, w i + 1`.
* `Cslib.Crypto.MerkleHellman.succWithin_merkleHellmanDecError`: exact `0`-error completeness.
* `Cslib.Crypto.MerkleHellman.succWithin_merkleHellmanAddDecError`: `0`-error homomorphic add.
* `Cslib.Crypto.MerkleHellman.subsetSum_greedyDecode_le`: `subsetSum w (greedyDecode w t) ≤ t`.
* `Cslib.Crypto.MerkleHellman.not_merkleHellmanDecError_of_dvd`: `= 1` failure on `q ∣ r * w i`.
* `Cslib.Crypto.MerkleHellman.not_merkleHellmanDecError_of_le_sum`: `= 1` overflow failure.
* `Cslib.Crypto.MerkleHellman.not_merkleHellmanInd_of_valid`: deterministic `= 1` IND break.
* `Cslib.Crypto.MerkleHellman.not_merkleHellmanGuess_of_mod_eq_one`: `r ≡ 1 [MOD q]` `= 1` break.
* `Cslib.Crypto.MerkleHellman.not_merkleHellmanInd_of_odd_pubKey`: parity `= 1` IND break.
-/

public section

namespace Cslib.Crypto.MerkleHellman

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section WeightGrowthAndPowers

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
        ∑ j : Fin n, superincreasingPow n j := by
      refine Finset.sum_congr rfl fun j _ => rfl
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

/-- `superincreasingPow n` has weight sum strictly less than `2 ^ n + 1`. -/
theorem sum_superincreasingPow_lt_two_pow_add_one (n : ℕ) :
    ∑ i : Fin n, superincreasingPow n i < 2 ^ n + 1 :=
  Nat.lt_succ_of_lt (sum_superincreasingPow_lt_two_pow n)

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

/-- When `r ≡ 1 [MOD q]` and `∑ i, w i < q`, the public key equals the private weight vector `w`. -/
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

end WeightGrowthAndPowers

section ConcreteCorrectnessGames

/-- Concrete decryption failure game: adversary receives `pubKey (q n) (r n) (w n)` and samples a
challenge plaintext `m`; the game succeeds (`true`) when `decrypt` fails to recover `m`. -/
@[expose] noncomputable def merkleHellmanDecErrorGame
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (adversary : ∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) (n : ℕ) : Game := do
  let pk := pubKey (q n) (r n) (w n)
  let m ← ProbComp.eval (adversary n pk)
  PMF.pure (decide (decrypt (w n) (q n) (r n) (subsetSum pk m) ≠ m))

/-- Concrete disjoint-addition decryption failure game: adversary outputs two bit vectors
`(m₁, m₂)` given `pk`; the game succeeds (`true`) when `(m₁, m₂)` is a valid disjoint pair with
`subsetSum (w n) m₁ + subsetSum (w n) m₂ < q n` yet homomorphic decryption fails. -/
@[expose] noncomputable def merkleHellmanAddDecErrorGame
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (adversary : ∀ n, (Fin (dim n) → ℕ) →
      ProbComp ((Fin (dim n) → Bool) × (Fin (dim n) → Bool))) (n : ℕ) : Game := do
  let pk := pubKey (q n) (r n) (w n)
  let pair ← ProbComp.eval (adversary n pk)
  PMF.pure <| decide <|
    (∀ i, ¬(pair.1 i = true ∧ pair.2 i = true)) ∧
    subsetSum (w n) pair.1 + subsetSum (w n) pair.2 < q n ∧
    decrypt (w n) (q n) (r n) (subsetSum pk pair.1 + subsetSum pk pair.2) ≠
      fun i => pair.1 i || pair.2 i

/-- Exact `0`-error decryption completeness over arbitrary `{Resource} {Within}` whenever
`Superincreasing (w n)`, `∑ i, w n i < q n`, and `Nat.Coprime (r n) (q n)`. -/
theorem succWithin_merkleHellmanDecError {Resource : Type*}
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (Within : ℕ → Resource → (∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) → Prop)
    (hw : ∀ n, Superincreasing (w n))
    (hq : ∀ n, ∑ i : Fin (dim n), w n i < q n)
    (hr : ∀ n, Nat.Coprime (r n) (q n)) :
    Game.SuccWithin (merkleHellmanDecErrorGame dim q r w) Within (fun _ _ => 0) := by
  intro n _ adversary _
  have hfalse : merkleHellmanDecErrorGame dim q r w adversary n = PMF.pure false := by
    have hbody :
        (fun m => PMF.pure (decide (decrypt (w n) (q n) (r n)
          (subsetSum (pubKey (q n) (r n) (w n)) m) ≠ m))) =
          fun _ => PMF.pure false := by
      funext m
      simp [decrypt_encrypt_eq (w n) m (hw n) (hq n) (hr n)]
    dsimp only [merkleHellmanDecErrorGame]
    rw [PMF.monad_bind_eq_bind, hbody, PMF.bind_const]
  rw [hfalse]
  simp [Game.succProbability]

/-- Exact `0`-error homomorphic addition completeness over arbitrary `{Resource} {Within}` whenever
`Superincreasing (w n)` and `Nat.Coprime (r n) (q n)`. -/
theorem succWithin_merkleHellmanAddDecError {Resource : Type*}
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (Within : ℕ → Resource →
      (∀ n, (Fin (dim n) → ℕ) →
        ProbComp ((Fin (dim n) → Bool) × (Fin (dim n) → Bool))) → Prop)
    (hw : ∀ n, Superincreasing (w n))
    (hr : ∀ n, Nat.Coprime (r n) (q n)) :
    Game.SuccWithin (merkleHellmanAddDecErrorGame dim q r w) Within (fun _ _ => 0) := by
  intro n _ adversary _
  have hfalse : merkleHellmanAddDecErrorGame dim q r w adversary n = PMF.pure false := by
    have hbody :
        (fun pair : (Fin (dim n) → Bool) × (Fin (dim n) → Bool) =>
          PMF.pure <| decide <|
            (∀ i, ¬(pair.1 i = true ∧ pair.2 i = true)) ∧
            subsetSum (w n) pair.1 + subsetSum (w n) pair.2 < q n ∧
            decrypt (w n) (q n) (r n)
              (subsetSum (pubKey (q n) (r n) (w n)) pair.1 +
                subsetSum (pubKey (q n) (r n) (w n)) pair.2) ≠
              fun i => pair.1 i || pair.2 i) =
          fun _ => PMF.pure false := by
      funext pair
      by_cases hdisj : ∀ i, ¬(pair.1 i = true ∧ pair.2 i = true)
      · by_cases hsum : subsetSum (w n) pair.1 + subsetSum (w n) pair.2 < q n
        · have heq := decrypt_encrypt_add_of_disjoint (w n) (hw n) (hr n) hdisj hsum
          simp [hdisj, hsum, heq]
        · have hf :
              decide ((∀ i, ¬(pair.1 i = true ∧ pair.2 i = true)) ∧
                subsetSum (w n) pair.1 + subsetSum (w n) pair.2 < q n ∧
                decrypt (w n) (q n) (r n)
                  (subsetSum (pubKey (q n) (r n) (w n)) pair.1 +
                    subsetSum (pubKey (q n) (r n) (w n)) pair.2) ≠
                  fun i => pair.1 i || pair.2 i) = false :=
            decide_eq_false fun h => hsum h.2.1
          rw [hf]
      · have hf :
            decide ((∀ i, ¬(pair.1 i = true ∧ pair.2 i = true)) ∧
              subsetSum (w n) pair.1 + subsetSum (w n) pair.2 < q n ∧
              decrypt (w n) (q n) (r n)
                (subsetSum (pubKey (q n) (r n) (w n)) pair.1 +
                  subsetSum (pubKey (q n) (r n) (w n)) pair.2) ≠
                fun i => pair.1 i || pair.2 i) = false :=
          decide_eq_false fun h => hdisj h.1
        rw [hf]
    dsimp only [merkleHellmanAddDecErrorGame]
    rw [PMF.monad_bind_eq_bind, hbody, PMF.bind_const]
  rw [hfalse]
  simp [Game.succProbability]

/-- Exact `0`-error decryption completeness for the minimal `superincreasingPow` keys at
`q n = 2 ^ dim n + 1` and multiplier `r n = 2` (for `1 ≤ dim n`, where `Nat.Coprime 2 (2 ^ d + 1)`
holds unconditionally). -/
theorem succWithin_merkleHellmanDecError_superincreasingPow {Resource : Type*}
    (dim : ℕ → ℕ) (hdim : ∀ n, 1 ≤ dim n)
    (Within : ℕ → Resource → (∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) → Prop) :
    Game.SuccWithin
      (merkleHellmanDecErrorGame dim (fun n => 2 ^ dim n + 1) (fun _ => 2)
        (fun n => superincreasingPow (dim n)))
      Within (fun _ _ => 0) := by
  refine succWithin_merkleHellmanDecError dim _ _ _ Within
    (fun n => superincreasing_superincreasingPow (dim n))
    (fun n => sum_superincreasingPow_lt_two_pow_add_one (dim n))
    fun n => ?_
  have heven : 2 ∣ 2 ^ dim n := dvd_pow_self 2 (Nat.ne_of_gt (hdim n))
  rcases heven with ⟨k, hk⟩
  rw [hk, Nat.coprime_comm]
  simp

end ConcreteCorrectnessGames

section ConcreteSecurityGames

/-- Two-stage concrete chosen-plaintext IND adversary against `pubKey (q n) (r n) (w n)`. -/
structure IndAdversary (dim : ℕ → ℕ) where
  /-- Chooses a pair of challenge plaintexts `(m₀, m₁)` given `n` and `pk`. -/
  choose : (n : ℕ) → (Fin (dim n) → ℕ) →
    ProbComp ((Fin (dim n) → Bool) × (Fin (dim n) → Bool))
  /-- Guesses which plaintext was encrypted given `n`, `pk`, `(m₀, m₁)`, and ciphertext `c`. -/
  guess : (n : ℕ) → (Fin (dim n) → ℕ) →
    (Fin (dim n) → Bool) × (Fin (dim n) → Bool) → ℕ → ProbComp Bool

/-- Concrete two-message IND game for deterministic Merkle–Hellman public-key encryption: samples
`(m₀, m₁) ← adversary.choose n pk` and evaluates `adversary.guess n pk (m₀, m₁)` on
`subsetSum pk (if b then m₁ else m₀)`. -/
@[expose] noncomputable def merkleHellmanIndGame
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (b : Bool) (adversary : IndAdversary dim) (n : ℕ) : Game := do
  let pk := pubKey (q n) (r n) (w n)
  let msgs ← ProbComp.eval (adversary.choose n pk)
  let c := subsetSum pk (if b then msgs.2 else msgs.1)
  ProbComp.eval (adversary.guess n pk msgs c)

/-- Concrete message-recovery guessing game: samples a uniform `dim n`-bit plaintext `m` and asks
the adversary to recover `m` from `(pk, subsetSum pk m)`. -/
@[expose] noncomputable def merkleHellmanGuessGame
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (adversary : ∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool))
    (n : ℕ) : Game := do
  let pk := pubKey (q n) (r n) (w n)
  let m ← PMF.uniformOfFintype (Fin (dim n) → Bool)
  let g ← ProbComp.eval (adversary n pk (subsetSum pk m))
  PMF.pure (decide (g = m))

private theorem subsetSum_eq_zero_of_all_eq_zero {n : ℕ} {pk : Fin n → ℕ}
    (h0 : ∀ i, pk i = 0) (m : Fin n → Bool) :
    subsetSum pk m = 0 := by
  simp [subsetSum, h0]

/-- When all public weights vanish modulo `q n` (`∀ i, q n ∣ r n * w n i`), `merkleHellmanIndGame`
has exact advantage `0` for every `{Resource} {Within}` (while decryption breaks with probability
`1` for `0 < dim n`). -/
theorem indistinguishableWithin_merkleHellmanInd_of_all_dvd {Resource : Type*}
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (Within : ℕ → Resource → IndAdversary dim → Prop)
    (hdvd : ∀ n i, q n ∣ r n * w n i) :
    Game.IndistinguishableWithin
      (merkleHellmanIndGame dim q r w false)
      (merkleHellmanIndGame dim q r w true)
      Within (fun _ _ => 0) := by
  intro n _ adversary _
  have hpk0 : ∀ i, pubKey (q n) (r n) (w n) i = 0 := fun i => Nat.mod_eq_zero_of_dvd (hdvd n i)
  have heq : merkleHellmanIndGame dim q r w false adversary n =
      merkleHellmanIndGame dim q r w true adversary n := by
    dsimp only [merkleHellmanIndGame]
    simp [subsetSum_eq_zero_of_all_eq_zero hpk0]
  rw [heq, Game.advantage_self]

/-- When all public weights vanish modulo `q n`, every guessing adversary succeeds with exact
probability `((2 : ℝ≥0) ^ dim n)⁻¹`, giving an unconditional `Game.SuccWithin` bound over
arbitrary `{Resource} {Within}`. -/
theorem merkleHellmanGuessGame_succProbability_of_all_dvd
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (adversary : ∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool))
    (n : ℕ) (hdvd : ∀ i, q n ∣ r n * w n i) :
    Game.succProbability (merkleHellmanGuessGame dim q r w adversary n) =
      ((2 : ℝ≥0) ^ dim n)⁻¹ := by
  classical
  have hpk0 : ∀ i, pubKey (q n) (r n) (w n) i = 0 := fun i => Nat.mod_eq_zero_of_dvd (hdvd i)
  have htrue : merkleHellmanGuessGame dim q r w adversary n true = ((2 : ℝ≥0∞) ^ dim n)⁻¹ := by
    dsimp only [merkleHellmanGuessGame]
    have hsum0 : (fun m => subsetSum (pubKey (q n) (r n) (w n)) m) = fun _ => 0 :=
      funext (subsetSum_eq_zero_of_all_eq_zero hpk0)
    simp only [hsum0, PMF.monad_bind_eq_bind]
    rw [PMF.bind_comm]
    have hconst : ∀ g : Fin (dim n) → Bool,
        ((PMF.uniformOfFintype (Fin (dim n) → Bool)).bind fun m => PMF.pure (decide (g = m))) true =
          ((2 : ℝ≥0∞) ^ dim n)⁻¹ := by
      intro g
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single g]
      · simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
      · intro m _ hm
        simp [PMF.pure_apply, eq_comm (a := true), Ne.symm hm]
      · simp
    rw [PMF.bind_apply]
    simp_rw [hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, htrue]
  simp [ENNReal.toNNReal_ofNat]

/-- Unconditional statistical `Game.SuccWithin` guessing bound when `∀ i, q n ∣ r n * w n i`. -/
theorem succWithin_merkleHellmanGuess_of_all_dvd {Resource : Type*}
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (Within : ℕ → Resource →
      (∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool)) → Prop)
    (hdvd : ∀ n i, q n ∣ r n * w n i) :
    Game.SuccWithin (merkleHellmanGuessGame dim q r w) Within
      (fun n _ => ((2 : ℝ≥0) ^ dim n)⁻¹) := by
  intro n _ adversary _
  rw [merkleHellmanGuessGame_succProbability_of_all_dvd dim q r w adversary n (hdvd n)]

end ConcreteSecurityGames

section ExplicitAttacksAndSeparations

/-- Computable search returning the smallest index `i : Fin d` satisfying `p i = true`. -/
@[expose] def firstIdx : ∀ {d : ℕ}, (Fin d → Bool) → Option (Fin d)
  | 0, _ => none
  | _ + 1, p =>
      if p 0 then some 0
      else (firstIdx (fun j => p j.succ)).map Fin.succ

private theorem firstIdx_spec {d : ℕ} {p : Fin d → Bool} {i : Fin d}
    (h : firstIdx p = some i) : p i = true := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    dsimp only [firstIdx] at h
    split_ifs at h with h0
    · cases h
      exact h0
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      exact ih hj

private theorem exists_firstIdx_of_exists {d : ℕ} {p : Fin d → Bool} (h : ∃ i, p i = true) :
    ∃ i, firstIdx p = some i := by
  induction d with
  | zero =>
    obtain ⟨i, _⟩ := h
    exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨i, hi⟩ := h
    dsimp only [firstIdx]
    by_cases h0 : p 0 = true
    · exact ⟨0, by simp [h0]⟩
    · refine Fin.cases (fun h => absurd h h0) (fun j hj => ?_) i hi
      obtain ⟨k, hk⟩ := @ih (fun l => p l.succ) ⟨j, hj⟩
      exact ⟨k.succ, by simp [h0, hk]⟩

private theorem isCostBounded_pure {α : Type} (cost : ℕ → ℕ) (x : α) (q : ℕ) :
    OracleComp.IsCostBounded cost (pure x : ProbComp α) q :=
  OracleComp.IsCostBounded.pure x q

/-- Deterministic `0`-coin re-encryption distinguisher: locates the first coordinate `i₀` with
`pk i₀ ≠ 0`, chooses `m₀ = 0^d` vs `m₁ = e_{i₀}`, and accepts iff `c = pk i₀`. -/
@[expose] def reencryptIndAdversary (dim : ℕ → ℕ) : IndAdversary dim where
  choose _ pk :=
    match firstIdx (fun i => decide (pk i ≠ 0)) with
    | some i₀ => pure (fun _ => false, Function.update (fun _ => false) i₀ true)
    | none => pure (fun _ => false, fun _ => false)
  guess _ pk _ c :=
    match firstIdx (fun i => decide (pk i ≠ 0)) with
    | some i₀ => pure (decide (c = pk i₀))
    | none => pure false

/-- Deterministic `0`-coin greedy-decoding IND distinguisher: chooses `0^d` vs `1^d` and outputs
`decide (greedyDecode pk c = msgs.2)`. -/
@[expose] def greedyIndAdversary (dim : ℕ → ℕ) : IndAdversary dim where
  choose _ _ := pure (fun _ => false, fun _ => true)
  guess _ pk msgs c := pure (decide (greedyDecode pk c = msgs.2))

/-- Deterministic `0`-coin ciphertext parity distinguisher: locates the first odd public key weight
`pk i₀ % 2 = 1`, chooses `m₀ = 0^d` vs `m₁ = e_{i₀}`, and outputs only `decide (c % 2 = 1)`. -/
@[expose] def parityIndAdversary (dim : ℕ → ℕ) : IndAdversary dim where
  choose _ pk :=
    match firstIdx (fun i => decide (pk i % 2 = 1)) with
    | some i₀ => pure (fun _ => false, Function.update (fun _ => false) i₀ true)
    | none => pure (fun _ => false, fun _ => false)
  guess _ _ _ c := pure (decide (c % 2 = 1))

/-- Deterministic `0`-coin greedy message-recovery adversary running `greedyDecode pk c`. -/
@[expose] def greedyDecodeAdversary (dim : ℕ → ℕ) :
    ∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool) :=
  fun _ pk c => pure (greedyDecode pk c)

/-- Deterministic `0`-coin divisibility collision witness: locates the first zero public weight
`pk i₀ = 0` (`q ∣ r * w i₀`) and selects `0^d` or `e_{i₀}` according to `decrypt`. -/
@[expose] def collidingMsgAdv (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ) :
    ∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool) :=
  fun n pk =>
    match firstIdx (fun i => decide (pk i = 0)) with
    | some i₀ =>
        let dec0 := decrypt (w n) (q n) (r n) (subsetSum pk (fun _ => false))
        pure <| if dec0 i₀ then (fun _ => false) else Function.update (fun _ => false) i₀ true
    | none => pure (fun _ => false)

/-- Deterministic `0`-coin all-ones challenge adversary (`fun _ => true`), witnessing overflow past
modulus `q n ≤ ∑ i, w n i`. -/
@[expose] def allOnesMsgAdv (dim : ℕ → ℕ) :
    ∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool) :=
  fun _ _ => pure (fun _ => true)

/-- Every attack adversary in this module makes `0` coin draws under every cost function. -/
theorem isCostBounded_attacks {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (cost : ℕ → ℕ) (n k : ℕ) (pk : Fin (dim n) → ℕ)
    (msgs : (Fin (dim n) → Bool) × (Fin (dim n) → Bool)) (c : ℕ) :
    OracleComp.IsCostBounded cost ((reencryptIndAdversary dim).choose n pk) k ∧
    OracleComp.IsCostBounded cost ((reencryptIndAdversary dim).guess n pk msgs c) k ∧
    OracleComp.IsCostBounded cost ((greedyIndAdversary dim).choose n pk) k ∧
    OracleComp.IsCostBounded cost ((greedyIndAdversary dim).guess n pk msgs c) k ∧
    OracleComp.IsCostBounded cost ((parityIndAdversary dim).choose n pk) k ∧
    OracleComp.IsCostBounded cost ((parityIndAdversary dim).guess n pk msgs c) k ∧
    OracleComp.IsCostBounded cost (greedyDecodeAdversary dim n pk c) k ∧
    OracleComp.IsCostBounded cost (collidingMsgAdv dim q r w n pk) k ∧
    OracleComp.IsCostBounded cost (allOnesMsgAdv dim n pk) k := by
  refine ⟨?_, ?_, isCostBounded_pure _ _ _, isCostBounded_pure _ _ _, ?_,
    isCostBounded_pure _ _ _, isCostBounded_pure _ _ _, ?_, isCostBounded_pure _ _ _⟩
  · dsimp only [reencryptIndAdversary]
    cases firstIdx (fun i => decide (pk i ≠ 0)) <;> exact isCostBounded_pure _ _ _
  · dsimp only [reencryptIndAdversary]
    cases firstIdx (fun i => decide (pk i ≠ 0)) <;> exact isCostBounded_pure _ _ _
  · dsimp only [parityIndAdversary]
    cases firstIdx (fun i => decide (pk i % 2 = 1)) <;> exact isCostBounded_pure _ _ _
  · dsimp only [collidingMsgAdv]
    cases firstIdx (fun i => decide (pk i = 0)) <;> exact isCostBounded_pure _ _ _

private theorem subsetSum_update_true {n : ℕ} (pk : Fin n → ℕ) (i₀ : Fin n) :
    subsetSum pk (Function.update (fun _ => false) i₀ true) = pk i₀ := by
  simp only [subsetSum]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

private theorem advantage_pure_false_pure_true :
    Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
  rw [Game.advantage_pure_false_left]
  simp [Game.succProbability]

private theorem succProbability_pure_true :
    Game.succProbability (PMF.pure true) = 1 := by
  simp [Game.succProbability]

/-- Exact `= 1` deterministic IND advantage whenever at least one public key weight is nonzero. -/
theorem advantage_reencryptIndAdversary {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hpos : ∃ i : Fin (dim n), pubKey (q n) (r n) (w n) i ≠ 0) :
    Game.advantage
      (merkleHellmanIndGame dim q r w false (reencryptIndAdversary dim) n)
      (merkleHellmanIndGame dim q r w true (reencryptIndAdversary dim) n) = 1 := by
  obtain ⟨i₀, hfind⟩ :=
    exists_firstIdx_of_exists (p := fun i => decide (pubKey (q n) (r n) (w n) i ≠ 0)) <| by
      obtain ⟨i, hi⟩ := hpos
      exact ⟨i, decide_eq_true hi⟩
  have hne : pubKey (q n) (r n) (w n) i₀ ≠ 0 := of_decide_eq_true (firstIdx_spec hfind)
  have hsum0 : subsetSum (pubKey (q n) (r n) (w n)) (fun _ => false) = 0 := by
    simp [subsetSum]
  have hsum1 := subsetSum_update_true (pubKey (q n) (r n) (w n)) i₀
  have h0 :
      merkleHellmanIndGame dim q r w false (reencryptIndAdversary dim) n = PMF.pure false := by
    dsimp only [merkleHellmanIndGame, reencryptIndAdversary]
    rw [hfind]
    simp [hsum0, hne.symm]
  have h1 : merkleHellmanIndGame dim q r w true (reencryptIndAdversary dim) n = PMF.pure true := by
    dsimp only [merkleHellmanIndGame, reencryptIndAdversary]
    rw [hfind]
    simp [hsum1]
  rw [h0, h1, advantage_pure_false_pure_true]

/-- Deterministic `reencryptIndAdversary` breaks `merkleHellmanIndGame` for any `< 1` budget
whenever at least one coordinate has `pubKey (q n) (r n) (w n) i ≠ 0`. -/
theorem not_merkleHellmanInd_of_pubKey_ne_zero {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → IndAdversary dim → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource)
    (hw : Within n r₀ (reencryptIndAdversary dim))
    (hpos : ∃ i : Fin (dim n), pubKey (q n) (r n) (w n) i ≠ 0) (hε : ε n r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame dim q r w false)
      (merkleHellmanIndGame dim q r w true)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r₀ (reencryptIndAdversary dim) hw <|
    by rw [advantage_reencryptIndAdversary hpos]; exact hε

/-- **No valid Merkle–Hellman instance is IND-CPA**: every parameter choice with `0 < dim n`,
`Superincreasing (w n)`, `∑ i, w n i < q n`, and `Nat.Coprime (r n) (q n)` is broken with exact
advantage `1` by `reencryptIndAdversary`. -/
theorem not_merkleHellmanInd_of_valid {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → IndAdversary dim → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource) (hdim : 0 < dim n)
    (hw : Superincreasing (w n)) (hq : ∑ i : Fin (dim n), w n i < q n)
    (hr : Nat.Coprime (r n) (q n))
    (hadm : Within n r₀ (reencryptIndAdversary dim)) (hε : ε n r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame dim q r w false)
      (merkleHellmanIndGame dim q r w true)
      Within ε :=
  not_merkleHellmanInd_of_pubKey_ne_zero Within n r₀ hadm
    ⟨⟨0, hdim⟩, Nat.ne_of_gt (pubKey_pos_of_valid hw hq hr ⟨0, hdim⟩)⟩ hε

/-- When `0 < dim n` and `Superincreasing (pubKey (q n) (r n) (w n))`, `greedyIndAdversary`
breaks `merkleHellmanIndGame` with exact advantage `= 1`. -/
theorem advantage_greedyIndAdversary {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hdim : 0 < dim n) (hpk : Superincreasing (pubKey (q n) (r n) (w n))) :
    Game.advantage
      (merkleHellmanIndGame dim q r w false (greedyIndAdversary dim) n)
      (merkleHellmanIndGame dim q r w true (greedyIndAdversary dim) n) = 1 := by
  have hne : (fun _ : Fin (dim n) => false) ≠ fun _ : Fin (dim n) => true := by
    intro h
    have h0 := congrFun h ⟨0, hdim⟩
    cases h0
  have hdec0 := greedyDecode_subsetSum_eq hpk (fun _ => false)
  have hdec1 := greedyDecode_subsetSum_eq hpk (fun _ => true)
  have h0 : merkleHellmanIndGame dim q r w false (greedyIndAdversary dim) n = PMF.pure false := by
    dsimp only [merkleHellmanIndGame, greedyIndAdversary]
    simp [hdec0, hne]
  have h1 : merkleHellmanIndGame dim q r w true (greedyIndAdversary dim) n = PMF.pure true := by
    dsimp only [merkleHellmanIndGame, greedyIndAdversary]
    simp [hdec1]
  rw [h0, h1, advantage_pure_false_pure_true]

/-- Shamir-style superincreasing-public-key IND break: if `pubKey (q n) (r n) (w n)` is
superincreasing and `0 < dim n`, `greedyIndAdversary` refutes `Game.IndistinguishableWithin` for
every `< 1` budget. -/
theorem not_merkleHellmanInd_of_superincreasing_pubKey {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → IndAdversary dim → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource) (hdim : 0 < dim n)
    (hpk : Superincreasing (pubKey (q n) (r n) (w n)))
    (hadm : Within n r₀ (greedyIndAdversary dim)) (hε : ε n r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame dim q r w false)
      (merkleHellmanIndGame dim q r w true)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r₀ (greedyIndAdversary dim) hadm <|
    by rw [advantage_greedyIndAdversary hdim hpk]; exact hε

/-- Trivial trapdoor multiplier `r ≡ 1 [MOD q]` IND break via `greedyIndAdversary`. -/
theorem not_merkleHellmanInd_of_mod_eq_one {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → IndAdversary dim → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource) (hdim : 0 < dim n)
    (hw : Superincreasing (w n)) (hq : ∑ i : Fin (dim n), w n i < q n) (hr1 : r n % q n = 1)
    (hadm : Within n r₀ (greedyIndAdversary dim)) (hε : ε n r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame dim q r w false)
      (merkleHellmanIndGame dim q r w true)
      Within ε :=
  not_merkleHellmanInd_of_superincreasing_pubKey Within n r₀ hdim
    ((pubKey_eq_of_mod_eq_one (w n) hq hr1).symm ▸ hw) hadm hε

/-- Exact `= 1` uniform message-recovery success probability via `greedyDecodeAdversary` whenever
`Superincreasing (pubKey (q n) (r n) (w n))`. -/
theorem succProbability_greedyDecodeAdversary {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hpk : Superincreasing (pubKey (q n) (r n) (w n))) :
    Game.succProbability (merkleHellmanGuessGame dim q r w (greedyDecodeAdversary dim) n) = 1 := by
  have htrue : merkleHellmanGuessGame dim q r w (greedyDecodeAdversary dim) n = PMF.pure true := by
    have hbody :
        (fun m : Fin (dim n) → Bool =>
          ProbComp.eval (greedyDecodeAdversary dim n (pubKey (q n) (r n) (w n))
            (subsetSum (pubKey (q n) (r n) (w n)) m)) >>= fun g => PMF.pure (decide (g = m))) =
          fun _ => PMF.pure true := by
      funext m
      dsimp only [greedyDecodeAdversary]
      simp [greedyDecode_subsetSum_eq hpk m]
    dsimp only [merkleHellmanGuessGame]
    rw [PMF.monad_bind_eq_bind, hbody, PMF.bind_const]
  rw [htrue, succProbability_pure_true]

/-- Shamir-style superincreasing-public-key message-recovery break: `greedyDecodeAdversary`
refutes `Game.SuccWithin (merkleHellmanGuessGame ...)` for every `< 1` bound. -/
theorem not_merkleHellmanGuess_of_superincreasing_pubKey {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource →
      (∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource)
    (hpk : Superincreasing (pubKey (q n) (r n) (w n)))
    (hadm : Within n r₀ (greedyDecodeAdversary dim)) (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin (merkleHellmanGuessGame dim q r w) Within ε :=
  Game.SuccWithin.not_of_lt n r₀ (greedyDecodeAdversary dim) hadm <|
    by rw [succProbability_greedyDecodeAdversary hpk]; exact hε

/-- Trivial trapdoor multiplier `r ≡ 1 [MOD q]` message-recovery break (`succProbability = 1`) via
`greedyDecodeAdversary`. -/
theorem not_merkleHellmanGuess_of_mod_eq_one {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource →
      (∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource)
    (hw : Superincreasing (w n)) (hq : ∑ i : Fin (dim n), w n i < q n) (hr1 : r n % q n = 1)
    (hadm : Within n r₀ (greedyDecodeAdversary dim)) (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin (merkleHellmanGuessGame dim q r w) Within ε :=
  not_merkleHellmanGuess_of_superincreasing_pubKey Within n r₀
    ((pubKey_eq_of_mod_eq_one (w n) hq hr1).symm ▸ hw) hadm hε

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

/-- Exact `= 1` parity-distinguishing advantage whenever at least one public weight is odd
(`pubKey (q n) (r n) (w n) i % 2 = 1`). -/
theorem advantage_parityIndAdversary {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hodd : ∃ i : Fin (dim n), pubKey (q n) (r n) (w n) i % 2 = 1) :
    Game.advantage
      (merkleHellmanIndGame dim q r w false (parityIndAdversary dim) n)
      (merkleHellmanIndGame dim q r w true (parityIndAdversary dim) n) = 1 := by
  obtain ⟨i₀, hfind⟩ :=
    exists_firstIdx_of_exists (p := fun i => decide (pubKey (q n) (r n) (w n) i % 2 = 1)) <| by
      obtain ⟨i, hi⟩ := hodd
      exact ⟨i, decide_eq_true hi⟩
  have hmod : pubKey (q n) (r n) (w n) i₀ % 2 = 1 := of_decide_eq_true (firstIdx_spec hfind)
  have hsum0 : subsetSum (pubKey (q n) (r n) (w n)) (fun _ => false) = 0 := by
    simp [subsetSum]
  have hsum1 := subsetSum_update_true (pubKey (q n) (r n) (w n)) i₀
  have h0 : merkleHellmanIndGame dim q r w false (parityIndAdversary dim) n = PMF.pure false := by
    dsimp only [merkleHellmanIndGame, parityIndAdversary]
    simp [hfind, hsum0]
  have h1 : merkleHellmanIndGame dim q r w true (parityIndAdversary dim) n = PMF.pure true := by
    dsimp only [merkleHellmanIndGame, parityIndAdversary]
    simp [hfind, hsum1, hmod]
  rw [h0, h1, advantage_pure_false_pure_true]

/-- Odd-weight parity IND separation: whenever `∃ i, pubKey (q n) (r n) (w n) i % 2 = 1`,
`parityIndAdversary` breaks `merkleHellmanIndGame` with exact advantage `= 1`. -/
theorem not_merkleHellmanInd_of_odd_pubKey {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → IndAdversary dim → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource)
    (hadm : Within n r₀ (parityIndAdversary dim))
    (hodd : ∃ i : Fin (dim n), pubKey (q n) (r n) (w n) i % 2 = 1) (hε : ε n r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (merkleHellmanIndGame dim q r w false)
      (merkleHellmanIndGame dim q r w true)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r₀ (parityIndAdversary dim) hadm <|
    by rw [advantage_parityIndAdversary hodd]; exact hε

/-- Exact `= 1` decryption failure probability for `collidingMsgAdv` whenever some coordinate
satisfies `q n ∣ r n * w n i`. -/
theorem succProbability_collidingMsgAdv {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hdvd : ∃ i : Fin (dim n), q n ∣ r n * w n i) :
    Game.succProbability (merkleHellmanDecErrorGame dim q r w (collidingMsgAdv dim q r w) n) =
      1 := by
  obtain ⟨i₀, hfind⟩ :=
    exists_firstIdx_of_exists (p := fun i => decide (pubKey (q n) (r n) (w n) i = 0)) <| by
      obtain ⟨i, hi⟩ := hdvd
      exact ⟨i, decide_eq_true (Nat.mod_eq_zero_of_dvd hi)⟩
  have hpk0 : pubKey (q n) (r n) (w n) i₀ = 0 := of_decide_eq_true (firstIdx_spec hfind)
  have hdvd0 : q n ∣ r n * w n i₀ := Nat.dvd_of_mod_eq_zero hpk0
  have hcol := subsetSum_pubKey_update_eq_of_dvd (w n) (fun _ => false) hdvd0
  have hupd0 : Function.update (fun _ : Fin (dim n) => false) i₀ false = fun _ => false := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [hupd0] at hcol
  have htrue : merkleHellmanDecErrorGame dim q r w (collidingMsgAdv dim q r w) n =
      PMF.pure true := by
    dsimp only [merkleHellmanDecErrorGame, collidingMsgAdv]
    rw [hfind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
    cases hbit : decrypt (w n) (q n) (r n)
        (subsetSum (pubKey (q n) (r n) (w n)) (fun _ => false)) i₀
    · simp only [Bool.false_eq_true, ↓reduceIte, hcol]
      have hne :
          decrypt (w n) (q n) (r n)
              (subsetSum (pubKey (q n) (r n) (w n)) (fun _ => false)) ≠
            Function.update (fun _ => false) i₀ true := by
        intro heq
        have ht := congrFun heq i₀
        simp only [Function.update_self] at ht
        rw [hbit] at ht
        cases ht
      exact congrArg PMF.pure (decide_eq_true hne)
    · simp only [↓reduceIte]
      have hne :
          decrypt (w n) (q n) (r n)
              (subsetSum (pubKey (q n) (r n) (w n)) (fun _ => false)) ≠
            fun _ => false := by
        intro heq
        have ht := congrFun heq i₀
        rw [hbit] at ht
        cases ht
      exact congrArg PMF.pure (decide_eq_true hne)
  rw [htrue, succProbability_pure_true]

/-- Divisibility collision separation: whenever `∃ i, q n ∣ r n * w n i`, `collidingMsgAdv`
refutes `Game.SuccWithin (merkleHellmanDecErrorGame ...)` for every `< 1` bound. -/
theorem not_merkleHellmanDecError_of_dvd {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → (∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource)
    (hdvd : ∃ i : Fin (dim n), q n ∣ r n * w n i)
    (hadm : Within n r₀ (collidingMsgAdv dim q r w)) (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin (merkleHellmanDecErrorGame dim q r w) Within ε :=
  Game.SuccWithin.not_of_lt n r₀ (collidingMsgAdv dim q r w) hadm <|
    by rw [succProbability_collidingMsgAdv hdvd]; exact hε

/-- Even-modulus `q = 2 ^ dim n` collision separation for `superincreasingPow` with multiplier
`r = 2 ^ (dim n - 1)` when `2 ≤ dim n` (`q ∣ r * w 1`). -/
theorem not_merkleHellmanDecError_superincreasingPow_two_pow_even_r {Resource : Type*}
    {dim : ℕ → ℕ}
    (Within : ℕ → Resource → (∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource) (hdim : 2 ≤ dim n)
    (hadm : Within n r₀
      (collidingMsgAdv dim (fun m => 2 ^ dim m) (fun m => 2 ^ (dim m - 1))
        (fun m => superincreasingPow (dim m))))
    (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame dim (fun m => 2 ^ dim m) (fun m => 2 ^ (dim m - 1))
        (fun m => superincreasingPow (dim m)))
      Within ε := by
  refine not_merkleHellmanDecError_of_dvd Within n r₀ ⟨⟨1, by omega⟩, ?_⟩ hadm hε
  dsimp only [superincreasingPow]
  rw [← pow_add, show dim n - 1 + 1 = dim n by omega]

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

private theorem decrypt_allOnes_ne_of_le_sum {n q r : ℕ} (w : Fin n → ℕ)
    (hq0 : 0 < q) (hr : Nat.Coprime r q) (hle : q ≤ ∑ i : Fin n, w i) :
    decrypt w q r (subsetSum (pubKey q r w) (fun _ => true)) ≠ fun _ => true := by
  intro heq
  rw [decrypt_encrypt_mod w (fun _ => true) hr] at heq
  have hsum : subsetSum w (fun _ : Fin n => true) = ∑ i : Fin n, w i := by
    simp [subsetSum]
  have hle' := subsetSum_greedyDecode_le w (subsetSum w (fun _ => true) % q)
  rw [heq, hsum] at hle'
  exact Nat.not_lt_of_ge (hle.trans hle') (Nat.mod_lt _ hq0)

/-- Exact `= 1` decryption failure probability for `allOnesMsgAdv` whenever `0 < q n`,
`Nat.Coprime (r n) (q n)`, and `q n ≤ ∑ i, w n i`. -/
theorem succProbability_allOnesMsgAdv {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hq0 : 0 < q n) (hr : Nat.Coprime (r n) (q n)) (hle : q n ≤ ∑ i, w n i) :
    Game.succProbability (merkleHellmanDecErrorGame dim q r w (allOnesMsgAdv dim) n) = 1 := by
  have hne := decrypt_allOnes_ne_of_le_sum (w n) hq0 hr hle
  have htrue : merkleHellmanDecErrorGame dim q r w (allOnesMsgAdv dim) n = PMF.pure true := by
    dsimp only [merkleHellmanDecErrorGame, allOnesMsgAdv]
    simp [hne]
  rw [htrue, succProbability_pure_true]

/-- Overflow collision separation: whenever `0 < q n`, `Nat.Coprime (r n) (q n)`, and
`q n ≤ ∑ i, w n i`, `allOnesMsgAdv` refutes `Game.SuccWithin (merkleHellmanDecErrorGame ...)` for
every `< 1` bound. -/
theorem not_merkleHellmanDecError_of_le_sum {Resource : Type*}
    {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → (∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource)
    (hq0 : 0 < q n) (hr : Nat.Coprime (r n) (q n)) (hle : q n ≤ ∑ i, w n i)
    (hadm : Within n r₀ (allOnesMsgAdv dim)) (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin (merkleHellmanDecErrorGame dim q r w) Within ε :=
  Game.SuccWithin.not_of_lt n r₀ (allOnesMsgAdv dim) hadm <|
    by rw [succProbability_allOnesMsgAdv hq0 hr hle]; exact hε

/-- Sharp modulus impossibility for `superincreasingPow` at `q n = 2 ^ dim n - 1`: whenever
`2 ≤ dim n` (`0 < 2 ^ dim n - 1`) and `Nat.Coprime (r n) (2 ^ dim n - 1)`, decryption fails with
probability `1` on `allOnesMsgAdv`. -/
theorem not_merkleHellmanDecError_superincreasingPow_pred {Resource : Type*}
    {dim r : ℕ → ℕ}
    (Within : ℕ → Resource → (∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource) (hdim : 2 ≤ dim n)
    (hr : Nat.Coprime (r n) (2 ^ dim n - 1))
    (hadm : Within n r₀ (allOnesMsgAdv dim)) (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame dim (fun m => 2 ^ dim m - 1) r
        (fun m => superincreasingPow (dim m)))
      Within ε := by
  have hpow : 4 ≤ 2 ^ dim n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hdim
  refine not_merkleHellmanDecError_of_le_sum Within n r₀ (by omega) hr ?_ hadm hε
  rw [sum_superincreasingPow]

/-- Modulus `q = 2 ^ dim n` overflow impossibility whenever `2 ^ dim n ≤ ∑ i, w n i` (for instance
any non-minimal weights scaled above `2 ^ dim n - 1`) and `Nat.Coprime (r n) (2 ^ dim n)`. -/
theorem not_merkleHellmanDecError_of_two_pow_le_sum {Resource : Type*}
    {dim r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    (Within : ℕ → Resource → (∀ n, (Fin (dim n) → ℕ) → ProbComp (Fin (dim n) → Bool)) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r₀ : Resource)
    (hr : Nat.Coprime (r n) (2 ^ dim n)) (hle : 2 ^ dim n ≤ ∑ i, w n i)
    (hadm : Within n r₀ (allOnesMsgAdv dim)) (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin
      (merkleHellmanDecErrorGame dim (fun m => 2 ^ dim m) r w)
      Within ε :=
  not_merkleHellmanDecError_of_le_sum Within n r₀ (Nat.two_pow_pos (dim n)) hr hle hadm hε

end ExplicitAttacksAndSeparations

end Cslib.Crypto.MerkleHellman
