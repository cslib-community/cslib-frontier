/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Number theory for the realization lemma

Facts about numbers of the form `2 ^ n ± 1` used to build accepting witnesses, after
[Anonymous][Anonymous2026SetCircuits], Lemma 7.6. We write `R_r = 2 ^ r - 1`.

## Main results

* `Cslib.SetCircuit.Hardness.Realization.two_pow_add_one_dvd_iff`: for odd `A` and `R ≥ 1`,
  `2 ^ R + 1 ∣ 2 ^ A + 1 ↔ R ∣ A`.
* `Cslib.SetCircuit.Hardness.Realization.exists_prime_dvd_split`: for `t < u` and
  `2 ^ t + 2 ≤ z`, the number `2 ^ z + 2 * dpow u - dpow t` has a prime factor `3 mod 4`.
* `Cslib.SetCircuit.Hardness.Realization.mem_of_dvd_prod`: if `R_r` divides a product of
  `R_s` over a set of odd primes `s` and `r ≥ 2`, then `r` is one of the `s`.
* `Cslib.SetCircuit.Hardness.Realization.coprime_fermat`: `2 ^ 2 ^ k + 1` is coprime to `R_r`
  for odd `r`; `Cslib.SetCircuit.Hardness.Realization.not_dvd_of_mod_eight`: a prime `3 mod 8`
  divides no `R_r` with odd `r`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness.Realization

/-- For odd `A` and `R ≥ 1`, `2 ^ R + 1` divides `2 ^ A + 1` exactly when `R` divides `A`. -/
theorem two_pow_add_one_dvd_iff {R A : ℕ} (hR : 1 ≤ R) (hA : Odd A) :
    2 ^ R + 1 ∣ 2 ^ A + 1 ↔ R ∣ A := by
  constructor
  · intro hd
    set D := 2 ^ R + 1 with hD
    have h2R : (2 : ZMod D) ^ R = -1 := by
      have : ((2 ^ R + 1 : ℕ) : ZMod D) = 0 := ZMod.natCast_self D
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    have hA0 : ((2 ^ A + 1 : ℕ) : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    have hsR : A % R < R := Nat.mod_lt _ (by omega)
    have hlt : 2 ^ (A % R) < 2 ^ R := Nat.pow_lt_pow_right (by norm_num) hsR
    rw [← Nat.div_add_mod A R, pow_add, pow_mul] at hA0
    push_cast at hA0
    rw [h2R] at hA0
    rcases neg_one_pow_eq_or (ZMod D) (A / R) with h | h <;> rw [h] at hA0
    · exfalso
      have : ((2 ^ (A % R) + 1 : ℕ) : ZMod D) = 0 := by push_cast; simpa using hA0
      have := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).1 this)
      omega
    · have h1 : ((2 ^ (A % R) : ℕ) : ZMod D) = ((1 : ℕ) : ZMod D) := by
        push_cast; linear_combination -hA0
      have hD1 : 1 < D := by have := Nat.one_le_two_pow (n := R); omega
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (a := 2 ^ (A % R)) (by omega),
        Nat.mod_eq_of_lt (a := 1) hD1] at h1
      have : A % R = 0 := by
        by_contra hne
        have : 2 ≤ 2 ^ (A % R) := Nat.le_self_pow hne 2
        omega
      exact Nat.dvd_of_mod_eq_zero this
  · rintro ⟨k, rfl⟩
    have hk : Odd k := (Nat.odd_mul.1 hA).2
    simpa [pow_mul] using hk.nat_add_dvd_pow_add_pow (2 ^ R) 1

/-- A number `3 mod 4` has a prime factor `3 mod 4`. -/
theorem exists_prime_dvd_mod_four_eq_three {w : ℕ} (hw : w % 4 = 3) :
    ∃ p, p.Prime ∧ p ∣ w ∧ p % 4 = 3 := by
  by_contra! h
  have key : ∀ n, n ∣ w → n % 4 = 1 := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro h0; rw [zero_dvd_iff] at h0; omega
    | one => intro _; rfl
    | prime p hp =>
      intro hpw
      have h3 := h p hp hpw
      have h2 : p ≠ 2 := by rintro rfl; omega
      have := hp.eq_one_or_self_of_dvd 2
      rcases hp.eq_two_or_odd with h' | h'
      · exact absurd h' h2
      · omega
    | mul a b ha hb =>
      intro hab
      have h1 := ha (dvd_trans (dvd_mul_right a b) hab)
      have h2 := hb (dvd_trans (dvd_mul_left b a) hab)
      rw [Nat.mul_mod, h1, h2]
  have := key w dvd_rfl
  omega

/-- For `t < u` and `2 ^ t + 2 ≤ z`, the number `2 ^ z + 2 * dpow u - dpow t` has an odd prime
factor `3 mod 4`. -/
theorem exists_prime_dvd_split {z u t : ℕ} (htu : t < u) (hz : 2 ^ t + 2 ≤ z) :
    ∃ p, p.Prime ∧ p ∣ 2 ^ z + 2 * dpow u - dpow t ∧ p ≠ 2 ∧ p % 4 = 3 := by
  set a := 2 ^ t with ha
  have hau : 2 * a ≤ 2 ^ u := by
    rw [ha, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) htu
  have ha1 : 1 ≤ a := Nat.one_le_two_pow
  obtain ⟨b, hb⟩ : ∃ b, z = a + 2 + b := ⟨z - (a + 2), by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ u + 1 = a + 2 + c := ⟨2 ^ u + 1 - (a + 2), by omega⟩
  have hdu : 2 * dpow u = 2 ^ a * (4 * 2 ^ c) := by
    rw [dpow, ← pow_succ', show 2 ^ u + 1 = a + 2 + c from hc, pow_add, pow_add]; ring
  have hz' : 2 ^ z = 2 ^ a * (4 * 2 ^ b) := by rw [hb, pow_add, pow_add]; ring
  set w := 4 * 2 ^ b + 4 * 2 ^ c - 1 with hw
  have hw4 : w % 4 = 3 := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  have hy : 2 ^ z + 2 * dpow u - dpow t = 2 ^ a * w := by
    have h1 : 2 ^ a * w + 2 ^ a = 2 ^ a * (4 * 2 ^ b) + 2 ^ a * (4 * 2 ^ c) := by
      rw [← mul_add, ← mul_add_one]
      congr 1
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    rw [hz', hdu, dpow, ← ha]
    omega
  obtain ⟨p, hp, hpw, hp4⟩ := exists_prime_dvd_mod_four_eq_three hw4
  exact ⟨p, hp, hy ▸ dvd_mul_of_dvd_right hpw _, by rintro rfl; omega, hp4⟩

private theorem sq_sub_one (x : ℕ) : x ^ 2 - 1 = (x + 1) * (x - 1) := by
  rcases x with _ | y
  · simp
  · apply Nat.sub_eq_of_eq_add
    simp only [Nat.add_sub_cancel]
    ring

/-- `R_r` and `R_s` are coprime for coprime `r` and `s`. -/
theorem coprime_two_pow_sub_one {r s : ℕ} (h : r.Coprime s) :
    (2 ^ r - 1).Coprime (2 ^ s - 1) := by
  rw [Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one, h.gcd_eq_one]; norm_num

/-- `2 ^ 2 ^ k + 1` is coprime to `R_r` for odd `r`. -/
theorem coprime_fermat {k r : ℕ} (hr : Odd r) : (2 ^ 2 ^ k + 1).Coprime (2 ^ r - 1) := by
  have hdvd : 2 ^ 2 ^ k + 1 ∣ 2 ^ 2 ^ (k + 1) - 1 := by
    have h : 2 ^ 2 ^ (k + 1) = (2 ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
    rw [h]
    exact ⟨_, sq_sub_one _⟩
  refine Nat.Coprime.coprime_dvd_left hdvd (coprime_two_pow_sub_one ?_)
  exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
    (by rintro ⟨m, rfl⟩; exact (Nat.not_even_iff_odd.2 hr) (even_two_mul m)))

/-- A prime `3 mod 8` divides no `R_r` with `r` odd. -/
theorem not_dvd_of_mod_eight {l r : ℕ} (hl : l.Prime) (hl8 : l % 8 = 3) (hr : Odd r) :
    ¬l ∣ 2 ^ r - 1 := by
  intro hd
  have := Fact.mk hl
  have h1 : (2 : ZMod l) ^ r = 1 := by
    have : ((2 ^ r - 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at this
    push_cast at this
    exact sub_eq_zero.1 this
  obtain ⟨k, rfl⟩ := hr
  have hsq : IsSquare (2 : ZMod l) :=
    ⟨2 ^ (k + 1), by rw [← pow_add, show k + 1 + (k + 1) = 2 * k + 1 + 1 by ring, pow_succ,
      h1, one_mul]⟩
  rcases (ZMod.exists_sq_eq_two_iff (by rintro rfl; omega)).1 hsq with h | h <;> omega

/-- For numbers at least `2`, the sum is at most the product. -/
private theorem sum_le_prod (D : Finset ℕ) (hD : ∀ s ∈ D, 2 ≤ s) : ∑ s ∈ D, s ≤ ∏ s ∈ D, s := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h2 := hD a (Finset.mem_insert_self a D)
    have ih := ih fun s hs => hD s (Finset.mem_insert_of_mem hs)
    rcases D.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have : 2 ≤ ∏ s ∈ D, s := le_trans (hD b (Finset.mem_insert_of_mem hb))
        (Finset.single_le_prod (fun s hs => by
          have := hD s (Finset.mem_insert_of_mem hs); change 1 ≤ s; omega) hb)
      nlinarith

/-- If distinct primes `s ≥ 3` of `D` divide `r` and `r ∉ D`, `r ≥ 1`, then their sum is less
than `r`. -/
private theorem sum_lt_of_dvd (D : Finset ℕ) (hD : ∀ s ∈ D, s.Prime ∧ 3 ≤ s) {r : ℕ}
    (hr : 1 ≤ r) (hdvd : ∀ s ∈ D, s ∣ r) (hrD : r ∉ D) : ∑ s ∈ D, s < r := by
  have hprod : ∏ s ∈ D, s ∣ r :=
    Finset.prod_primes_dvd r (fun s hs => (hD s hs).1.prime) hdvd
  have hprod_le := Nat.le_of_dvd hr hprod
  rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp only [Finset.sum_empty]; omega
  rcases (D.erase a).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · have : D = {a} := by
      ext x; constructor
      · intro hx; by_contra hxa
        exact (Finset.notMem_empty x) (he ▸ Finset.mem_erase.2 ⟨by simpa using hxa, hx⟩)
      · intro hx; rw [Finset.mem_singleton.1 hx]; exact ha
    subst this
    simp only [Finset.sum_singleton]
    have := Nat.le_of_dvd hr (hdvd a (Finset.mem_singleton_self a))
    have : a ≠ r := fun h => hrD (h ▸ Finset.mem_singleton_self a)
    omega
  · have hsum := sum_le_prod (D.erase a) fun s hs => by
      have := (hD s (Finset.mem_of_mem_erase hs)).2; omega
    have h3 : 3 ≤ ∏ s ∈ D.erase a, s := le_trans (hD b (Finset.mem_of_mem_erase hb)).2
      (Finset.single_le_prod (fun s hs => by
        have := (hD s (Finset.mem_of_mem_erase hs)).2; change 1 ≤ s; omega) hb)
    have ha3 := (hD a ha).2
    rw [← Finset.add_sum_erase D _ ha]
    rw [← Finset.mul_prod_erase D _ ha] at hprod_le
    nlinarith

/-- If `R_r` divides `∏_{s ∈ 𝒮} R_s` for a set `𝒮` of primes `s ≥ 3` and `r ≥ 2`, then
`r ∈ 𝒮`. -/
theorem mem_of_dvd_prod {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime ∧ 3 ≤ s) {r : ℕ} (hr : 2 ≤ r)
    (hdvd : 2 ^ r - 1 ∣ ∏ s ∈ S, (2 ^ s - 1)) : r ∈ S := by
  by_contra hrS
  set D := S.filter (· ∣ r) with hD
  have h1 : 2 ^ r - 1 ∣ ∏ s ∈ D, (2 ^ s - 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ∣ r)] at hdvd
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.prod_right fun s hs => ?_) hdvd
    obtain ⟨hsS, hsr⟩ := Finset.mem_filter.1 hs
    exact coprime_two_pow_sub_one
      ((Nat.Prime.coprime_iff_not_dvd (hS s hsS).1).2 hsr).symm
  have hsum : ∑ s ∈ D, s < r :=
    sum_lt_of_dvd D (fun s hs => hS s (Finset.mem_filter.1 hs).1) (by omega)
      (fun s hs => (Finset.mem_filter.1 hs).2) (fun h => hrS (Finset.mem_filter.1 h).1)
  have hpos : 0 < ∏ s ∈ D, (2 ^ s - 1) := Finset.prod_pos fun s hs => by
    have := (hS s (Finset.mem_filter.1 hs).1).2
    have : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2
    omega
  have h2 := Nat.le_of_dvd hpos h1
  have h3 : ∏ s ∈ D, (2 ^ s - 1) ≤ 2 ^ (r - 1) := by
    calc ∏ s ∈ D, (2 ^ s - 1) ≤ ∏ s ∈ D, 2 ^ s := Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
      _ = 2 ^ ∑ s ∈ D, s := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  have h5 : 2 ≤ 2 ^ (r - 1) := Nat.le_self_pow (by omega) 2
  omega

/-- `2 ^ 2 ^ (e + 1) + 1` divides `2 ^ p - 2` when `2 ^ (e + 2)` divides `p - 1`. -/
theorem fermat_dvd_two_pow_sub_two {e p : ℕ} (hp : 1 ≤ p) (h : 2 ^ (e + 2) ∣ p - 1) :
    2 ^ 2 ^ (e + 1) + 1 ∣ 2 ^ p - 2 := by
  have h1 : 2 ^ 2 ^ (e + 1) + 1 ∣ 2 ^ 2 ^ (e + 2) - 1 := by
    have hsq : 2 ^ 2 ^ (e + 2) = (2 ^ 2 ^ (e + 1)) ^ 2 := by rw [pow_succ 2 (e + 1), pow_mul]
    rw [hsq]
    exact ⟨_, sq_sub_one _⟩
  have h2 : 2 ^ 2 ^ (e + 2) - 1 ∣ 2 ^ (p - 1) - 1 :=
    (Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)).2 h
  have h3 := dvd_mul_of_dvd_right (h1.trans h2) 2
  have h4 : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have h5 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  rwa [show 2 ^ p - 2 = 2 * (2 ^ (p - 1) - 1) by omega]

end Cslib.SetCircuit.Hardness.Realization
