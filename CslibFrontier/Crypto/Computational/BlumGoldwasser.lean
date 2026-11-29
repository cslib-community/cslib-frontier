/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import Mathlib.Data.ZMod.Units
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import CslibFrontier.Foundations.NumberTheory.Primality.StrongLiars
import Mathlib.Data.Nat.Bits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponent-Killing Factoring Bound and Blum–Goldwasser Encryption

Number-theoretic factoring bounds for arbitrary killing exponents of `(ZMod n)ˣ`, explicit
Blum-modulus square-root exponentiation, and functional correctness of the Blum–Goldwasser
public-key encryption scheme.

## Main definitions

* `Cslib.Crypto.Computational.IsKillingFailure`: failure event for obtaining a nontrivial
  square root of `1` from an even killing exponent `2^k * q`.
* `Cslib.Crypto.Computational.blumOrder`, `blumSqrtExp`: quadratic-residue group exponent
  `t = (p - 1)(q - 1) / 4` and square-root exponent `u = (t + 1) / 2` for a Blum modulus `p * q`.
* `Cslib.Crypto.Computational.bgState`, `bgPadBit`, `bgEncrypt`, `bgDecrypt`: repeated
  squaring state, inner-product hard-core pad bit, and Blum–Goldwasser encryption/decryption.

## Main results

* `Cslib.Crypto.Computational.primePower_fermat_witness`: for every nontrivial power
  `n = a^j` (`a > 1`, `j ≥ 2`), `1 + a^(j - 1)` is coprime to `n` and fails Fermat's test.
* `Cslib.Crypto.Computational.two_mul_card_killingFailure_le`: for any odd composite
  `n = a * b` with coprime factors `a, b > 1` and any even killing exponent `2^k * q` (`q` odd),
  at most `φ(n) / 2` units fail to yield a nontrivial square root of `1`.
* `Cslib.Crypto.Computational.blum_sq_inv_explicit`: `t = (p - 1)(q - 1) / 4` is odd,
  `2 * u = t + 1`, and `(x^2)^u = x` for every quadratic residue `x ∈ Q_{p * q}`.
* `Cslib.Crypto.Computational.bgState_recover_s1`, `bgDecrypt_bgEncrypt`: exact seed
  recovery and decryption correctness for Blum–Goldwasser encryption.
-/

public section

namespace Cslib.Crypto.Computational

/-- For any nontrivial power `n = a^j` (`a > 1`, `j ≥ 2`), `x = 1 + a^(j - 1)` is coprime to `n`
and satisfies `x^(n - 1) ≠ 1 (mod n)`. -/
theorem primePower_fermat_witness {a j : ℕ} (ha : 1 < a) (hj : 2 ≤ j) :
    let n := a ^ j
    let m := a ^ (j - 1)
    Nat.Coprime (1 + m) n ∧ ((1 + m : ℕ) : ZMod n) ^ (n - 1) ≠ 1 := by
  intro n m
  have hn_eq : n = a * m := by
    change a ^ j = a * a ^ (j - 1)
    rw [← pow_succ', show j - 1 + 1 = j by omega]
  have hm_pos : 0 < m := Nat.pow_pos (by omega)
  have hm_lt : m < n := by
    rw [hn_eq]; exact lt_mul_of_one_lt_left hm_pos ha
  have hn_dvd_m2 : n ∣ m ^ 2 := by
    have : m ^ 2 = a ^ (2 * (j - 1)) := by
      change (a ^ (j - 1)) ^ 2 = a ^ (2 * (j - 1))
      rw [← pow_mul, mul_comm]
    rw [this]
    exact Nat.pow_dvd_pow a (by omega)
  have hcop : Nat.Coprime (1 + m) n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ 1 + m := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ n := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hp2
    have hpm : p ∣ m := hpa.trans (dvd_pow_self a (by omega))
    have hp_one : p ∣ 1 := (Nat.dvd_add_left hpm).mp hp1
    exact hp.not_dvd_one hp_one
  refine ⟨hcop, ?_⟩
  have hm2_zero : ((m : ZMod n)) ^ 2 = 0 := by
    have : ((m ^ 2 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn_dvd_m2
    simpa using this
  have hpow : ∀ k : ℕ, (1 + (m : ZMod n)) ^ k = 1 + (k : ZMod n) * (m : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      have : (1 + (k : ZMod n) * (m : ZMod n)) * (1 + (m : ZMod n)) =
          1 + ((k + 1 : ℕ) : ZMod n) * (m : ZMod n) + (k : ZMod n) * ((m : ZMod n) ^ 2) := by
        push_cast; ring
      rw [this, hm2_zero, mul_zero, add_zero]
  have h1 : ((1 + m : ℕ) : ZMod n) ^ (n - 1) = 1 - (m : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, hpow (n - 1)]
    have hn_cast : ((n - 1 : ℕ) : ZMod n) = -1 := by
      have h1le : 1 ≤ n := by omega
      have hsub : ((n - 1 : ℕ) : ZMod n) + 1 = (n : ZMod n) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel h1le]
      rw [ZMod.natCast_self] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
    rw [hn_cast]
    ring
  rw [h1]
  intro heq
  have hm0 : (m : ZMod n) = 0 := by
    have : 1 - (m : ZMod n) + (m : ZMod n) = 1 := by ring
    rw [heq] at this
    exact add_left_cancel (by simpa using this : (1 : ZMod n) + (m : ZMod n) = 1 + 0)
  have hdvd : n ∣ m := (ZMod.natCast_eq_zero_iff m n).mp hm0
  exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le_of_gt hm_lt)

/-- Failure predicate for exponent-killing factoring: given an even killing exponent
`d = 2^k * q` (`q` odd), `x ∈ (ZMod n)ˣ` fails to yield a nontrivial square root of `1` iff
`x^q = 1` or some `x^(2^i * q) = -1` (`i < k`). -/
@[expose] def IsKillingFailure (n k q : ℕ) (x : (ZMod n)ˣ) : Prop :=
  x ^ q = 1 ∨ ∃ i < k, x ^ (2 ^ i * q) = -1

/-- **General Exponent-Killing Factoring Bound**: for any odd composite `n = a * b` with coprime
factors `1 < a, 1 < b` and any exponent `d = 2^k * q` (`1 ≤ k`, `q` odd) killing `(ZMod n)ˣ`, at
most half of the units in `(ZMod n)ˣ` fail to produce a nontrivial square root of `1`. -/
theorem two_mul_card_killingFailure_le {a b k q : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b)
    (hodd_a : Odd a) (hodd_b : Odd b) (hk : 1 ≤ k) (hq : Odd q)
    (hkills : ∀ x : (ZMod (a * b))ˣ, x ^ (2 ^ k * q) = 1) :
    2 * Nat.card {x : (ZMod (a * b))ˣ // IsKillingFailure (a * b) k q x} ≤ (a * b).totient := by
  have : NeZero (a * b) := ⟨by positivity⟩
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have ha3 : 3 ≤ a := by rcases hodd_a with ⟨t, rfl⟩; omega
  have hb3 : 3 ≤ b := by rcases hodd_b with ⟨t, rfl⟩; omega
  have hneg_ne_one : ∀ {N : ℕ}, 3 ≤ N → (-1 : (ZMod N)ˣ) ≠ 1 := by
    intro N hN h
    have hval : (-1 : ZMod N) = 1 := congrArg Units.val h
    have h2 : ((2 : ℕ) : ZMod N) = 0 := by
      have h11 : (1 : ZMod N) + 1 = 0 := by
        calc (1 : ZMod N) + 1 = (-1 : ZMod N) + 1 := by rw [hval]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using h11
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2
    have hle : N ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg_ne_one_ab : (-1 : (ZMod (a * b))ˣ) ≠ 1 := hneg_ne_one (by nlinarith)
  have hneg_ne_one_b : (-1 : (ZMod b)ˣ) ≠ 1 := hneg_ne_one hb3
  have hneg_ne_one_a : (-1 : (ZMod a)ˣ) ≠ 1 := hneg_ne_one ha3
  classical
  let S : Finset ℕ := (Finset.range k).filter fun i ↦ ∃ x : (ZMod (a * b))ˣ, x ^ (2 ^ i * q) ≠ 1
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), -1, ?_⟩⟩
    simpa [hq.neg_one_pow] using hneg_ne_one_ab
  let i₀ := S.max' hS_ne
  have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hS_ne
  have hi₀_lt : i₀ < k := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
  obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hi₀_mem).2
  have hmax : ∀ j, i₀ < j → j < k → ∀ y : (ZMod (a * b))ˣ, y ^ (2 ^ j * q) = 1 := by
    intro j hj_gt hj_lt y
    by_contra hne
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, y, hne⟩
    exact absurd (Finset.le_max' S j hj_mem) (not_le_of_gt hj_gt)
  let m := 2 ^ i₀ * q
  let H : Subgroup (ZMod (a * b))ˣ := ZMod.powEqOneOrNegOne (a * b) m
  have hsub : ∀ y : (ZMod (a * b))ˣ, IsKillingFailure (a * b) k q y → y ∈ H := by
    intro y hy
    rw [ZMod.mem_powEqOneOrNegOne]
    rcases hy with hyq | ⟨j, hj_lt, hyj⟩
    · left
      change y ^ (2 ^ i₀ * q) = 1
      rw [mul_comm (2 ^ i₀) q, pow_mul, hyq, one_pow]
    · by_cases hji : j = i₀
      · right; rwa [hji] at hyj
      · by_cases hgt : i₀ < j
        · exact False.elim (hneg_ne_one_ab (hyj.symm.trans (hmax j hgt hj_lt y)))
        · left
          have hlt_j : j < i₀ := by omega
          have hexp : 2 ^ i₀ * q = (2 ^ j * q) * (2 * 2 ^ (i₀ - j - 1)) := by
            have hpow : 2 ^ i₀ = 2 ^ j * (2 * 2 ^ (i₀ - j - 1)) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            rw [hpow]; ring
          change y ^ (2 ^ i₀ * q) = 1
          rw [hexp, pow_mul, hyj, pow_mul, neg_one_sq, one_pow]
  have hH_ne_top : H ≠ ⊤ := by
    let e := ZMod.unitsChineseRemainder hab
    by_cases h1 : (e x₀).1 ^ m = 1
    · have hb_ne : (e x₀).2 ^ m ≠ 1 := by
        intro h2
        apply hx₀
        apply e.injective
        rw [map_pow, map_one]
        exact Prod.ext h1 h2
      let x' : (ZMod (a * b))ˣ := e.symm (1, (e x₀).2)
      intro htop
      have hx'_mem : x' ∈ H := htop ▸ Subgroup.mem_top x'
      rw [ZMod.mem_powEqOneOrNegOne] at hx'_mem
      rcases hx'_mem with hEq1 | hEqm1
      · have := congrArg (fun u ↦ (e u).2) hEq1
        exact hb_ne (by simpa [x', map_pow] using this)
      · have := congrArg (fun u ↦ (e u).1) hEqm1
        have he1 : (e (-1)).1 = -1 := Units.ext (by simp [e, ZMod.coe_unitsChineseRemainder_fst])
        exact hneg_ne_one_a (by simpa [x', map_pow, he1] using this.symm)
    · let x' : (ZMod (a * b))ˣ := e.symm ((e x₀).1, 1)
      intro htop
      have hx'_mem : x' ∈ H := htop ▸ Subgroup.mem_top x'
      rw [ZMod.mem_powEqOneOrNegOne] at hx'_mem
      rcases hx'_mem with hEq1 | hEqm1
      · have := congrArg (fun u ↦ (e u).1) hEq1
        exact h1 (by simpa [x', map_pow] using this)
      · have := congrArg (fun u ↦ (e u).2) hEqm1
        have he2 : (e (-1)).2 = -1 := Units.ext (by simp [e, ZMod.coe_unitsChineseRemainder_snd])
        exact hneg_ne_one_b (by simpa [x', map_pow, he2] using this.symm)
  have hcard_le : Nat.card {x : (ZMod (a * b))ˣ // IsKillingFailure (a * b) k q x} ≤
      Nat.card H := by
    refine Nat.card_le_card_of_injective
      (fun u : {x : (ZMod (a * b))ˣ // IsKillingFailure (a * b) k q x} ↦
        (⟨u.val, hsub u.val u.property⟩ : H))
      (fun u v huv ↦ Subtype.ext (by simpa using congrArg (Subtype.val : H → (ZMod (a * b))ˣ) huv))
  have hidx_ge : 2 ≤ H.index := by
    have hne0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hne1 : H.index ≠ 1 := fun h1 ↦ hH_ne_top (Subgroup.index_eq_one.mp h1)
    omega
  have hlag : H.index * Nat.card H = (a * b).totient := by
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  calc 2 * Nat.card {x : (ZMod (a * b))ˣ // IsKillingFailure (a * b) k q x}
      ≤ 2 * Nat.card H := Nat.mul_le_mul_left 2 hcard_le
    _ ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hidx_ge
    _ = (a * b).totient := hlag

/-- Blum-integer quadratic-residue exponent `t = (p - 1) * (q - 1) / 4`. -/
@[expose] def blumOrder (p q : ℕ) : ℕ :=
  (p - 1) * (q - 1) / 4

/-- Explicit modular square-root exponent `u = (t + 1) / 2` on `Q_{p * q}`. -/
@[expose] def blumSqrtExp (p q : ℕ) : ℕ :=
  (blumOrder p q + 1) / 2

/-- **Explicit Blum-Integer Exponent Inversion**: for any Blum modulus `n = p * q`,
`t = (p - 1)(q - 1) / 4` is odd, `u = (t + 1) / 2` satisfies `2 * u = t + 1`, every square
`x ∈ Q_n` satisfies `x ^ t = 1`, and `(x ^ 2) ^ u = x`. -/
theorem blum_sq_inv_explicit {p q : ℕ} (h : Cslib.Crypto.IsBlumModulus p q) :
    have : NeZero (p * q) :=
      match h with | ⟨⟨hp, _⟩, ⟨hq, _⟩, _⟩ => ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    Odd (blumOrder p q) ∧
    2 * blumSqrtExp p q = blumOrder p q + 1 ∧
    (∀ z : (ZMod (p * q))ˣ, (z ^ 2) ^ blumOrder p q = 1) ∧
    (∀ x ∈ Cslib.Crypto.quadResidueSet p q,
      x ^ blumOrder p q = 1 ∧ (x ^ 2) ^ blumSqrtExp p q = x) := by
  rcases h with ⟨⟨hp_prime, hp3⟩, ⟨hq_prime, hq3⟩, hpq⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp_prime.ne_zero hq_prime.ne_zero⟩
  obtain ⟨a, ha⟩ : ∃ a, p = 4 * a + 3 := ⟨p / 4, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q = 4 * b + 3 := ⟨q / 4, by omega⟩
  have hp1 : p - 1 = 2 * (2 * a + 1) := by omega
  have hq1 : q - 1 = 2 * (2 * b + 1) := by omega
  have ht_eq : blumOrder p q = (2 * a + 1) * (2 * b + 1) := by
    simp only [blumOrder]
    have hmul : (p - 1) * (q - 1) = 4 * ((2 * a + 1) * (2 * b + 1)) := by
      rw [hp1, hq1]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have ht_odd : Odd (blumOrder p q) := by
    rw [ht_eq]
    exact (odd_two_mul_add_one a).mul (odd_two_mul_add_one b)
  have h2u : 2 * blumSqrtExp p q = blumOrder p q + 1 := by
    rcases ht_odd with ⟨m, hm⟩
    simp only [blumSqrtExp, hm]
    omega
  have hp_dvd : p - 1 ∣ 2 * blumOrder p q := by
    refine ⟨2 * b + 1, ?_⟩
    rw [ht_eq, hp1]; ring
  have hq_dvd : q - 1 ∣ 2 * blumOrder p q := by
    refine ⟨2 * a + 1, ?_⟩
    rw [ht_eq, hq1]; ring
  have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have hz_kill : ∀ z : (ZMod (p * q))ˣ, (z ^ 2) ^ blumOrder p q = 1 := by
    intro z
    rw [← pow_mul]
    let e := ZMod.unitsChineseRemainder hcop
    apply e.injective
    rw [map_pow, map_one]
    ext
    · rcases hp_dvd with ⟨kp, hkp⟩
      rw [hkp, pow_mul]
      have hf : ((e z).1.val) ^ (p - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one (Units.ne_zero (e z).1)
      have hf' : (e z).1 ^ (p - 1) = 1 := Units.ext (by simpa using hf)
      simp [hf']
    · rcases hq_dvd with ⟨kq, hkq⟩
      rw [hkq, pow_mul]
      have hf : ((e z).2.val) ^ (q - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one (Units.ne_zero (e z).2)
      have hf' : (e z).2 ^ (q - 1) = 1 := Units.ext (by simpa using hf)
      simp [hf']
  refine ⟨ht_odd, h2u, hz_kill, fun x hx ↦ ?_⟩
  rw [Cslib.Crypto.mem_quadResidueSet_iff] at hx
  rcases hx with ⟨z, rfl⟩
  have hxt : (z * z) ^ blumOrder p q = 1 := by
    simpa [sq] using hz_kill z
  refine ⟨hxt, ?_⟩
  rw [← pow_mul, h2u, pow_succ, hxt, one_mul]

/-- Squaring sequence `s_0, s_1 = s_0^2, ..., s_k = s_{k-1}^2` modulo `n` in Blum–Goldwasser. -/
@[expose] def bgState (n : ℕ) (s₀ : (ZMod n)ˣ) : ℕ → (ZMod n)ˣ
  | 0 => s₀
  | i + 1 => (bgState n s₀ i) ^ 2

private lemma bgState_eq_pow (n : ℕ) (s₀ : (ZMod n)ˣ) (i : ℕ) :
    bgState n s₀ i = s₀ ^ (2 ^ i) := by
  induction i with
  | zero => simp [bgState]
  | succ i ih =>
    simp only [bgState, ih, ← pow_mul, Nat.pow_succ]

/-- Inner-product hard-core pad bit `S_i = (s_{i + 1} · x) mod 2`. -/
@[expose] def bgPadBit (n : ℕ) (x : List Bool) (s : (ZMod n)ˣ) : Bool :=
  (List.zipWith (fun b c ↦ b && c) x s.val.val.bits).foldl Bool.xor false

/-- **Blum–Goldwasser Public-Key Encryption**: given public Blum modulus `n`, random mask `x`,
random seed `s₀ ∈ (ZMod n)ˣ`, and `k`-bit message `m`, outputs `(x, s_k, m ⊕ S)`. -/
@[expose] def bgEncrypt {k : ℕ} (n : ℕ) (x : List Bool) (s₀ : (ZMod n)ˣ) (m : Fin k → Bool) :
    List Bool × (ZMod n)ˣ × (Fin k → Bool) :=
  (x, bgState n s₀ k, fun i ↦ xor (m i) (bgPadBit n x (bgState n s₀ (i.val + 1))))

/-- **Blum–Goldwasser Private-Key Decryption**: given secret Blum primes `(p, q)` and ciphertext
`(x, s_k, ct)`, computes `t = (p - 1)(q - 1) / 4`, `u = (t + 1) / 2`, `v = u ^ (k - 1) % t`,
recovers `s₁ = s_k ^ v`, regenerates `S_i`, and outputs `ct ⊕ S`. -/
@[expose] def bgDecrypt {k : ℕ} (p q : ℕ)
    (ct : List Bool × (ZMod (p * q))ˣ × (Fin k → Bool)) : Fin k → Bool :=
  let (x, s_k, ct_bits) := ct
  let t := blumOrder p q
  let u := blumSqrtExp p q
  let v := u ^ (k - 1) % t
  let s₁ := s_k ^ v
  fun i ↦ xor (ct_bits i) (bgPadBit (p * q) x (bgState (p * q) s₁ i.val))

/-- **Blum–Goldwasser Seed Recovery Theorem**: for any Blum modulus `n = p * q`, any `k ≥ 1`, and
any initial seed `s₀ ∈ (ZMod (p * q))ˣ`, raising `s_k` to `v = u^(k - 1) mod t` recovers
`s₁ = s₀^2` exactly. -/
theorem bgState_recover_s1 {p q k : ℕ} (h : Cslib.Crypto.IsBlumModulus p q) (hk : 1 ≤ k)
    (s₀ : (ZMod (p * q))ˣ) :
    (bgState (p * q) s₀ k) ^ (blumSqrtExp p q ^ (k - 1) % blumOrder p q) =
      bgState (p * q) s₀ 1 := by
  have : NeZero (p * q) :=
    match h with | ⟨⟨hp, _⟩, ⟨hq, _⟩, _⟩ => ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨_, h2u, hz_kill, _⟩ := blum_sq_inv_explicit h
  set t := blumOrder p q
  set u := blumSqrtExp p q
  set s₁ := bgState (p * q) s₀ 1
  have hs1_eq : s₁ = s₀ ^ 2 := by simp [s₁, bgState]
  have hs1_kill : s₁ ^ t = 1 := by rw [hs1_eq]; exact hz_kill s₀
  have hsk_eq : bgState (p * q) s₀ k = s₁ ^ (2 ^ (k - 1)) := by
    rw [bgState_eq_pow, hs1_eq, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
  have hpow_mod : ∀ a : ℕ, s₁ ^ (a % t) = s₁ ^ a := by
    intro a
    conv_rhs => rw [← Nat.div_add_mod a t]
    rw [pow_add, pow_mul, hs1_kill, one_pow, one_mul]
  have hpow_t_add_one : ∀ m : ℕ, s₁ ^ ((t + 1) ^ m) = s₁ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, pow_succ, hs1_kill, one_mul]
  rw [hsk_eq, ← pow_mul]
  have hmod_mul : s₁ ^ (2 ^ (k - 1) * (u ^ (k - 1) % t)) = s₁ ^ (2 ^ (k - 1) * u ^ (k - 1)) := by
    rw [mul_comm (2 ^ (k - 1)), pow_mul, hpow_mod, ← pow_mul, mul_comm (u ^ (k - 1))]
  rw [hmod_mul, ← mul_pow, h2u, hpow_t_add_one]

/-- **Blum–Goldwasser Decryption Correctness Theorem**: for every Blum modulus `n = p * q`, message
length `k ≥ 1`, random mask `x`, seed `s₀`, and message `m : Fin k → Bool`,
`bgDecrypt p q (bgEncrypt (p * q) x s₀ m) = m`. -/
theorem bgDecrypt_bgEncrypt {p q k : ℕ} (h : Cslib.Crypto.IsBlumModulus p q) (hk : 1 ≤ k)
    (x : List Bool) (s₀ : (ZMod (p * q))ˣ) (m : Fin k → Bool) :
    bgDecrypt p q (bgEncrypt (p * q) x s₀ m) = m := by
  funext i
  simp only [bgDecrypt, bgEncrypt]
  rw [bgState_recover_s1 h hk s₀]
  have hst : bgState (p * q) (bgState (p * q) s₀ 1) i.val = bgState (p * q) s₀ (i.val + 1) := by
    rw [bgState_eq_pow, bgState_eq_pow, bgState_eq_pow, ← pow_mul, pow_one, ← pow_succ']
  rw [hst]
  cases m i <;> cases bgPadBit (p * q) x (bgState (p * q) s₀ (i.val + 1)) <;> rfl

end Cslib.Crypto.Computational
