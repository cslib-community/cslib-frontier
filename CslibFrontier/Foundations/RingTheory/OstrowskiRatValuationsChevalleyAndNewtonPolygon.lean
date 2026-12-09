/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.TypeStar

/-!
# Ostrowski's Rational Valuations, Dumas's Newton Polygon, and Schur's Exponential Irreducibility

Strictly zero-`Real` and zero-`Complex` development of two foundational valuation-theoretic pillars
built directly on Mathlib's zero-`Real` `multiplicity`, `padicValRat`, `ValuationSubring`,
`AddValuation`, `Archimedean`, and `AbsoluteValue` APIs:

1. **A. M. Ostrowski's (1916) complete classification on `ℚ` (`0 Real`, `0` logarithms):**
   - the `ℚˣ` product formula `|q| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p q) = 1`
     (`rat_product_formula`),
   - complete classification of `ValuationSubring ℚ` into `⊤` and the prime localizations
     `ratPLocalValuationSubring p hp` (`ostrowski_rat_valuationSubring_classification`), together
     with the Ostrowski–Krull intersection `⋂_p ℤ_{(p)} = ℤ`
     (`rat_mem_forall_pLocalValuationSubring_iff_int`, complementing Mathlib's Chevalley–Krull
     `Ideal.image_subset_nonunits_valuationSubring` and `iInf_valuationSubring_superset`),
   - complete classification of nontrivial `AddValuation ℚ (WithTop ℤ)` as positive integer
     multiples of `padicValRat p` (`ostrowski_rat_discrete_valuation_iff`),
   - complete zero-`Real`, zero-logarithm place-equivalence and trichotomy classification of
     nontrivial `AbsoluteValue ℚ F` into any `[Archimedean F]` linearly ordered field `F`,
     including `F = ℚ` (`ostrowski_ultrametric_iff_nat_bounded`,
     `ostrowski_nonarch_absVal_classification`, `ostrowski_arch_absVal_place_equiv`,
     `ostrowski_ratAbsVal_trichotomy`).
2. **G. Dumas's (1906) Newton polygon irreducibility theorem and applications:**
   - weighted tropical `p`-adic valuation `tropicalNewtonVal` and extremal achieving indices
     `tropicalNewtonMinIdx` / `tropicalNewtonMaxIdx` with exact additivity under polynomial
     multiplication (`tropicalNewton_spec`, `dumas_tropicalNewton_mul`),
   - Dumas's single-segment coprime-slope irreducibility theorem over `ℤ[X]` and `ℚ[X]`
     (`dumas_newton_polygon_irreducible_int`, `dumas_newton_polygon_irreducible_rat`), Sophie
     Germain's sharpness counterexample `X ^ 4 + 4` (`sophie_germain_dumas_coprime_sharp`), and
     direct recovery of Eisenstein's criterion (`eisenstein_irreducible_of_dumas`),
   - Königsberger–Dumas binomial irreducibility for `X ^ n + c * p ^ r` with `Nat.Coprime n r`
     (`binomial_prime_pow_irreducible`),
   - strictly zero-`Real` prime-power cyclotomic irreducibility for `Φ_{p^k}(X)`
     (`primePowCyclotomic`, `primePowCyclotomic_spec_and_irreducible`),
   - I. Schur's (1930) irreducibility of all prime-power truncated exponential polynomials
     `∑_{j=0}^{p^m} X ^ j / j!` over `ℚ` and `E_{p^m}(X)` over `ℤ` and `ℚ`
     (`scaledTruncExpPoly`, `schur_primePow_truncExp_irreducible`), derived directly from Dumas's
     theorem and Mathlib's Legendre identity `Nat.Prime.sub_one_mul_multiplicity_factorial`.

Scope note: Mathlib's `Mathlib.NumberTheory.Ostrowski` and
`Mathlib.RingTheory.Polynomial.Cyclotomic` both import `Real` (and `Cyclotomic` imports `Complex`);
here every public and private import is strictly zero-`Real` and zero-`Complex`.
Mathlib's zero-`Real` `padicValRat`, `multiplicity`, `ValuationSubring`, `AddValuation`,
`Archimedean`, `AbsoluteValue`, `Ideal.image_subset_nonunits_valuationSubring`,
`iInf_valuationSubring_superset`, and `Nat.Prime.sub_one_mul_multiplicity_factorial` are reused
directly rather than re-implemented.

## References

Historical citations; exact paper locators not verified offline.

* A. M. Ostrowski, *Über einige Lösungen der Funktionalgleichung `φ(x)·φ(y) = φ(xy)`*,
  Acta Math. 41 (1916/1918)
* W. Krull, *Allgemeine Bewertungstheorie*, J. Reine Angew. Math. 167 (1932)
* C. Chevalley, *Introduction to the Theory of Algebraic Functions of One Variable*, AMS (1951)
* G. Dumas, *Sur quelques cas d'irréductibilité des polynômes à coefficients rationnels*,
  J. Math. Pures Appl. (6) 2 (1906)
* G. Eisenstein, *Über die Irreductibilität und einige andere Eigenschaften der Gleichung, von
  welcher die Theilung der ganzen Lemniscate abhängt*, J. Reine Angew. Math. 39 (1850)
* A.-M. Legendre, *Essai sur la théorie des nombres* (1808)
* I. Schur, *Einige Sätze über Primzahlen mit Anwendungen auf Irreduzibilitätsfragen, II*,
  Sitzungsber. Preuss. Akad. Wiss. (1930)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ValuationsAndNewtonPolygon

open scoped BigOperators Polynomial

universe u

/-! ### 0. Private prime-multiplicity helpers over `ℕ`, `ℤ`, and `ℚ` -/

private theorem nat_eq_prod_prime_pow {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hSprime : ∀ p ∈ S, p.Prime) (hS : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    (n : ℚ) = ∏ p ∈ S, (p : ℚ) ^ (multiplicity p n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hn) with h1 | hgt1
    · subst h1
      have hterm : ∀ p ∈ S, (p : ℚ) ^ (multiplicity p 1 : ℤ) = 1 := fun p hp => by
        have hnot : ¬ p ∣ 1 := (hSprime p hp).not_dvd_one
        rw [multiplicity_eq_zero_of_not_dvd hnot, Nat.cast_zero, zpow_zero]
      rw [Nat.cast_one, Finset.prod_congr rfl hterm, Finset.prod_const_one]
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hqS : q ∈ S := hS q hq hqn
      have : Fact q.Prime := ⟨hq⟩
      have hq_pos : 0 < q := hq.pos
      have hm_lt : n / q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hq.one_lt
      have hm_ne : n / q ≠ 0 := by
        intro h0
        have hlt : n < q := (Nat.div_eq_zero_iff.mp h0).resolve_left hq.ne_zero
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hqn) (by omega)
      have hSm : ∀ p : ℕ, p.Prime → p ∣ n / q → p ∈ S := fun p hp hpm =>
        hS p hp (hpm.trans (Nat.div_dvd_of_dvd hqn))
      have hrec := ih (n / q) hm_lt hm_ne hSm
      have hn_eq : (n : ℚ) = (q : ℚ) * ((n / q : ℕ) : ℚ) := by
        have hnat : q * (n / q) = n := Nat.mul_div_cancel' hqn
        rw [← Nat.cast_mul, hnat]
      rw [hn_eq, hrec, ← Finset.mul_prod_erase _ _ hqS, ← Finset.mul_prod_erase _ _ hqS]
      rw [← mul_assoc]
      congr 1
      · have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
        have hmul_q : multiplicity q n = multiplicity q (n / q) + 1 := by
          have hfin : FiniteMultiplicity q (q * (n / q)) :=
            Nat.finiteMultiplicity_iff.mpr
              ⟨hq.ne_one, Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hm_ne)⟩
          have h1 := multiplicity_mul (p := q) (a := q) (b := n / q) (Nat.prime_iff.mp hq) hfin
          rw [Nat.mul_div_cancel' hqn, Nat.Prime.multiplicity_self, add_comm] at h1
          exact h1
        rw [hmul_q, Nat.cast_add, Nat.cast_one, zpow_add₀ hq0, zpow_one, mul_comm]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpne : p ≠ q := (Finset.mem_erase.mp hp).left
        have hp_prime : p.Prime := hSprime p (Finset.mem_of_mem_erase hp)
        have hsame : multiplicity p (n / q) = multiplicity p n := by
          have h1 : n = q * (n / q) := (Nat.mul_div_cancel' hqn).symm
          have hfin : FiniteMultiplicity p (q * (n / q)) :=
            Nat.finiteMultiplicity_iff.mpr
              ⟨hp_prime.ne_one, Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hm_ne)⟩
          have h2 := multiplicity_mul (p := p) (a := q) (b := n / q)
            (Nat.prime_iff.mp hp_prime) hfin
          have hq0 : multiplicity p q = 0 := multiplicity_eq_zero_of_not_dvd (by
            intro hdvd; exact hpne ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one))
          rw [← h1, hq0, zero_add] at h2
          exact h2.symm
        rw [hsame]

private theorem nat_prime_factor_step {p n : ℕ} (hp : p.Prime) (hn1 : 1 < n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ n / q < n ∧ n / q ≠ 0 ∧
      (n : ℚ) = (q : ℚ) * ((n / q : ℕ) : ℚ) ∧
      multiplicity p n = multiplicity p q + multiplicity p (n / q) := by
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hm_lt : n / q < n := Nat.div_lt_self (by omega) hq.one_lt
  have hm_ne : n / q ≠ 0 := by
    intro h0
    have hlt : n < q := (Nat.div_eq_zero_iff.mp h0).resolve_left hq.ne_zero
    exact absurd (Nat.le_of_dvd (by omega) hqn) (by omega)
  have hn_eq : (n : ℚ) = (q : ℚ) * ((n / q : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hqn]
  have hmul_m : multiplicity p n = multiplicity p q + multiplicity p (n / q) := by
    have h1 := multiplicity_mul (p := p) (a := q) (b := n / q) (Nat.prime_iff.mp hp)
      (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.mul_pos hq.pos (Nat.pos_of_ne_zero hm_ne)⟩)
    rwa [Nat.mul_div_cancel' hqn] at h1
  exact ⟨q, hq, hqn, hm_lt, hm_ne, hn_eq, hmul_m⟩

private theorem nat_prime_factor_induct {p : ℕ} (hp : p.Prime) (P : ℕ → Prop)
    (h1 : P 1)
    (hstep : ∀ {n q : ℕ}, q.Prime → q ∣ n → n / q ≠ 0 →
      (n : ℚ) = (q : ℚ) * ((n / q : ℕ) : ℚ) →
      multiplicity p n = multiplicity p q + multiplicity p (n / q) → P (n / q) → P n) :
    ∀ n : ℕ, n ≠ 0 → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hn0) with h1' | hgt1
    · rw [← h1']; exact h1
    · obtain ⟨q, hq, hqn, hm_lt, hm_ne, hn_eq, hmul_m⟩ := nat_prime_factor_step hp hgt1
      exact hstep hq hqn hm_ne hn_eq hmul_m (ih (n / q) hm_lt hm_ne)

private theorem rat_abs_eq_natAbs_div_den (q : ℚ) :
    |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [h1]
  rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    abs_of_pos (Nat.cast_pos.mpr q.pos)]

/-! ### 1. A. M. Ostrowski's (1916) Product Formula, Valuation Subrings, & Place Trichotomy -/

/-- **Product Formula on `ℚˣ` (`0 Real`).** For every nonzero `q : ℚ` and finite set of primes `S`
containing all prime divisors of `q.num.natAbs` and `q.den`,
`|q| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p q) = 1`. -/
theorem rat_product_formula {q : ℚ} (hq : q ≠ 0) (S : Finset ℕ)
    (hSprime : ∀ p ∈ S, p.Prime)
    (hnum : ∀ p : ℕ, p.Prime → p ∣ q.num.natAbs → p ∈ S)
    (hden : ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ S) :
    |q| * (∏ p ∈ S, (p : ℚ) ^ (-padicValRat p q)) = 1 := by
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden0 : q.den ≠ 0 := q.den_nz
  have hprod_num := nat_eq_prod_prime_pow hnum0 S hSprime hnum
  have hprod_den := nat_eq_prod_prime_pow hden0 S hSprime hden
  have hprod_q : |q| = ∏ p ∈ S, (p : ℚ) ^ padicValRat p q := by
    rw [rat_abs_eq_natAbs_div_den, hprod_num, hprod_den, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hSprime p hp).ne_zero
    rw [← zpow_sub₀ hp0, padicValRat_def, padicValInt]
  rw [hprod_q, ← Finset.prod_mul_distrib]
  have hone : ∀ p ∈ S,
      (p : ℚ) ^ padicValRat p q * (p : ℚ) ^ (-padicValRat p q) = 1 := fun p hp => by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hSprime p hp).ne_zero
    rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero]
  rw [Finset.prod_congr rfl hone, Finset.prod_const_one]

/-- Prime localization valuation subring `ℤ_{(p)} = {q : ℚ | ¬ p ∣ q.den}` of `ℚ`. -/
def ratPLocalValuationSubring (p : ℕ) (hp : p.Prime) : ValuationSubring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' := fun {a b} ha hb h => by
    rcases hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b)) with h1 | h2
    · exact ha h1
    · exact hb h2
  one_mem' := hp.not_dvd_one
  add_mem' := fun {a b} ha hb h => by
    rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b)) with h1 | h2
    · exact ha h1
    · exact hb h2
  zero_mem' := hp.not_dvd_one
  neg_mem' := fun {a} ha h => ha (by simpa only [Rat.neg_den] using h)
  mem_or_inv_mem' := fun q => by
    by_cases h : p ∣ q.den
    · right
      have hq0 : q ≠ 0 := by
        rintro rfl
        exact hp.not_dvd_one h
      change ¬ p ∣ q⁻¹.den
      rw [Rat.den_inv_of_ne_zero hq0]
      intro hnum
      exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hnum h)
    · exact Or.inl h

/-- Exact membership, `padicValRat` characterization, properness, and prime injectivity of
`ratPLocalValuationSubring p hp`. -/
theorem mem_ratPLocalValuationSubring_iff {p : ℕ} (hp : p.Prime) (q : ℚ) :
    (q ∈ ratPLocalValuationSubring p hp ↔ ¬ p ∣ q.den) ∧
      (q ∈ ratPLocalValuationSubring p hp ↔ q = 0 ∨ 0 ≤ padicValRat p q) ∧
      ratPLocalValuationSubring p hp ≠ ⊤ ∧
      (∀ (p' : ℕ) (hp' : p'.Prime),
        ratPLocalValuationSubring p hp = ratPLocalValuationSubring p' hp' → p = p') := by
  have : Fact p.Prime := ⟨hp⟩
  have hmem : q ∈ ratPLocalValuationSubring p hp ↔ ¬ p ∣ q.den := Iff.rfl
  have hval : (¬ p ∣ q.den) ↔ q = 0 ∨ 0 ≤ padicValRat p q := by
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨fun _ => Or.inl rfl, fun _ => hp.not_dvd_one⟩
    · simp only [hq0, false_or, padicValRat_def, padicValInt, sub_nonneg, Nat.cast_le]
      constructor
      · intro hnd
        rw [multiplicity_eq_zero_of_not_dvd hnd]
        exact Nat.zero_le _
      · intro hle hdvd
        have hpos : 1 ≤ multiplicity p q.den := one_le_multiplicity_of_dvd q.den_nz hdvd
        have hnum_ne : multiplicity p q.num.natAbs ≠ 0 := by omega
        have hdvd_num : p ∣ q.num.natAbs := Nat.multiplicity_dvd_of_ne_zero hnum_ne
        exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hdvd_num hdvd)
  have hinv_den : ∀ {r : ℕ}, r.Prime → ((r : ℚ)⁻¹).den = r := fun {r} hr => by
    have hq0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
    rw [Rat.den_inv_of_ne_zero hq0]
    simp
  have hne_top : ratPLocalValuationSubring p hp ≠ ⊤ := by
    intro heq
    have hmem_inv : (p : ℚ)⁻¹ ∈ ratPLocalValuationSubring p hp := by
      rw [heq]; exact ValuationSubring.mem_top _
    change ¬ p ∣ ((p : ℚ)⁻¹).den at hmem_inv
    rw [hinv_den hp] at hmem_inv
    exact hmem_inv dvd_rfl
  refine ⟨hmem, hmem.trans hval, hne_top, fun p' hp' heq => ?_⟩
  have hnot_in : (p' : ℚ)⁻¹ ∉ ratPLocalValuationSubring p hp := by
    rw [heq]
    intro hmem'
    change ¬ p' ∣ ((p' : ℚ)⁻¹).den at hmem'
    rw [hinv_den hp'] at hmem'
    exact hmem' dvd_rfl
  change ¬ ¬ p ∣ ((p' : ℚ)⁻¹).den at hnot_in
  rw [not_not, hinv_den hp'] at hnot_in
  exact (hp'.eq_one_or_self_of_dvd p hnot_in).resolve_left hp.ne_one

private theorem inv_prime_mem_ratPLocal_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (q : ℚ)⁻¹ ∈ ratPLocalValuationSubring p hp ↔ q ≠ p := by
  rw [(mem_ratPLocalValuationSubring_iff hp _).left]
  have hden : ((q : ℚ)⁻¹).den = q := by
    rw [Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero)]; simp
  rw [hden]
  exact ⟨fun hnd heq => hnd (heq ▸ dvd_rfl), fun hne hdvd =>
    hne ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm⟩

/-- **A. M. Ostrowski's (1916) Classification of Valuation Subrings of `ℚ`.** Every
valuation subring `V : ValuationSubring ℚ` is either `⊤` or `ratPLocalValuationSubring p hp` for
a unique prime `p`. -/
theorem ostrowski_rat_valuationSubring_classification (V : ValuationSubring ℚ) :
    V = ⊤ ∨ ∃! p : ℕ, ∃ hp : p.Prime, V = ratPLocalValuationSubring p hp := by
  let I : Ideal ℤ :=
    { carrier := {n : ℤ | n = 0 ∨ (n : ℚ)⁻¹ ∉ V}
      add_mem' := fun {a b} ha hb => by
        by_cases hab : a + b = 0
        · exact Or.inl hab
        · right
          intro hinv
          rcases ha with rfl | ha'
          · rw [zero_add] at hinv; exact hb.resolve_left (by omega) hinv
          · rcases hb with rfl | hb'
            · rw [add_zero] at hinv; exact ha' hinv
            · have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by
                intro h; exact ha' (by simp [h]))
              have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by
                intro h; exact hb' (by simp [h]))
              rcases V.mem_or_inv_mem ((a : ℚ) / (b : ℚ)) with hdiv | hdiv
              · have h1 : (b : ℚ)⁻¹ = (1 + (a : ℚ) / (b : ℚ)) * ((a + b : ℤ) : ℚ)⁻¹ := by
                  have hab0 : (a : ℚ) + (b : ℚ) ≠ 0 := by exact_mod_cast hab
                  push_cast
                  field_simp [hb0, hab0]
                  ring
                exact hb' (h1 ▸ V.mul_mem _ _ (V.add_mem _ _ V.one_mem hdiv) hinv)
              · rw [inv_div] at hdiv
                have h1 : (a : ℚ)⁻¹ = (1 + (b : ℚ) / (a : ℚ)) * ((a + b : ℤ) : ℚ)⁻¹ := by
                  have hab0 : (a : ℚ) + (b : ℚ) ≠ 0 := by exact_mod_cast hab
                  push_cast
                  field_simp [ha0, hab0]
                exact ha' (h1 ▸ V.mul_mem _ _ (V.add_mem _ _ V.one_mem hdiv) hinv)
      zero_mem' := Or.inl rfl
      smul_mem' := fun c {a} ha => by
        by_cases hca : c * a = 0
        · exact Or.inl hca
        · right
          intro hinv
          rcases ha with rfl | ha'
          · exact hca (mul_zero c)
          · have h1 : (a : ℚ)⁻¹ = (c : ℚ) * ((c * a : ℤ) : ℚ)⁻¹ := by
              have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (left_ne_zero_of_mul hca)
              have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (right_ne_zero_of_mul hca)
              push_cast
              field_simp [hc0, ha0]
            exact ha' (h1 ▸ V.mul_mem _ _ (intCast_mem V c) hinv) }
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal I
  set m : ℕ := d.natAbs
  have hm_span : I = Ideal.span {(m : ℤ)} := by
    rw [hd]
    rcases Int.natAbs_eq d with h | h
    · rw [← h]
    · have h1 : d = -(m : ℤ) := by omega
      rw [h1]
      exact Ideal.span_singleton_neg (m : ℤ)
  have hmem_of_den_notI : ∀ q : ℚ, (q.den : ℤ) ∉ I → q ∈ V := fun q hden_notI => by
    have hinvV : (q.den : ℚ)⁻¹ ∈ V := by
      by_contra hnot
      exact hden_notI (Or.inr (by simpa only [Int.cast_natCast] using hnot))
    have hq_eq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by
      rw [← div_eq_mul_inv, Rat.num_div_den]
    exact hq_eq ▸ V.mul_mem _ _ (intCast_mem V q.num) hinvV
  by_cases hm0 : m = 0
  · left
    ext q
    simp only [ValuationSubring.mem_top, iff_true]
    refine hmem_of_den_notI q ?_
    rw [hm_span, hm0, Nat.cast_zero, Ideal.span_singleton_zero, Ideal.mem_bot]
    exact Int.natCast_ne_zero.mpr q.den_nz
  · right
    have hI_prime : I.IsPrime := by
      refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
      · have h1 : (1 : ℤ) ∈ I := htop ▸ Submodule.mem_top
        rcases h1 with h0 | hinv
        · exact one_ne_zero h0
        · exact hinv (by simpa only [Int.cast_one, inv_one] using V.one_mem)
      · by_contra hnot
        push Not at hnot
        have ha_inv : (a : ℚ)⁻¹ ∈ V := by
          by_contra h; exact hnot.left (Or.inr h)
        have hb_inv : (b : ℚ)⁻¹ ∈ V := by
          by_contra h; exact hnot.right (Or.inr h)
        have ha0 : a ≠ 0 := fun h => hnot.left (Or.inl h)
        have hb0 : b ≠ 0 := fun h => hnot.right (Or.inl h)
        rcases hab with hab0 | hab_inv
        · exact mul_ne_zero ha0 hb0 hab0
        · have h1 : ((a * b : ℤ) : ℚ)⁻¹ = (a : ℚ)⁻¹ * (b : ℚ)⁻¹ := by
            push_cast; rw [mul_inv]
          exact hab_inv (h1 ▸ V.mul_mem _ _ ha_inv hb_inv)
    have hm_prime_int : Prime (m : ℤ) := by
      rw [← Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hm0), ← hm_span]
      exact hI_prime
    have hm_prime : m.Prime := Nat.prime_iff_prime_int.mpr hm_prime_int
    have hV_eq : V = ratPLocalValuationSubring m hm_prime := by
      ext q
      rw [(mem_ratPLocalValuationSubring_iff hm_prime q).left]
      constructor
      · intro hqV hdvd
        have hdenI : (q.den : ℤ) ∈ I := by
          rw [hm_span, Ideal.mem_span_singleton]
          exact Int.ofNat_dvd.mpr hdvd
        have hbez : (Int.gcd q.num q.den : ℤ) =
            q.num * Int.gcdA q.num q.den + (q.den : ℤ) * Int.gcdB q.num q.den :=
          Int.gcd_eq_gcd_ab q.num q.den
        have hgcd1 : Int.gcd q.num q.den = 1 := by
          change Nat.gcd q.num.natAbs q.den = 1
          exact q.reduced
        rw [hgcd1, Nat.cast_one] at hbez
        have hden_inv : (q.den : ℚ)⁻¹ =
            (Int.gcdA q.num q.den : ℚ) * q + (Int.gcdB q.num q.den : ℚ) := by
          have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
          have hbezq : (1 : ℚ) = (q.num : ℚ) * (Int.gcdA q.num q.den : ℚ) +
              (q.den : ℚ) * (Int.gcdB q.num q.den : ℚ) := by exact_mod_cast hbez
          calc (q.den : ℚ)⁻¹ = 1 / (q.den : ℚ) := one_div (q.den : ℚ) |>.symm
            _ = ((q.num : ℚ) * (Int.gcdA q.num q.den : ℚ) +
                  (q.den : ℚ) * (Int.gcdB q.num q.den : ℚ)) / (q.den : ℚ) := by rw [← hbezq]
            _ = (Int.gcdA q.num q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) +
                  (q.den : ℚ) * (Int.gcdB q.num q.den : ℚ) / (q.den : ℚ) := by
                rw [add_div, mul_comm (q.num : ℚ), mul_div_assoc]
            _ = (Int.gcdA q.num q.den : ℚ) * q + (Int.gcdB q.num q.den : ℚ) := by
                rw [Rat.num_div_den, mul_div_cancel_left₀ _ hd0]
        have hinvV : (q.den : ℚ)⁻¹ ∈ V :=
          hden_inv ▸ V.add_mem _ _
            (V.mul_mem _ _ (intCast_mem V _) hqV) (intCast_mem V _)
        rcases hdenI with h0 | hnotV
        · exact q.den_nz (Int.natCast_eq_zero.mp h0)
        · exact hnotV (by simpa only [Int.cast_natCast] using hinvV)
      · intro hnd
        refine hmem_of_den_notI q ?_
        rw [hm_span, Ideal.mem_span_singleton]
        intro hdvd
        exact hnd (Int.ofNat_dvd.mp hdvd)
    refine ⟨m, ⟨hm_prime, hV_eq⟩, fun p' ⟨hp', hV'⟩ => ?_⟩
    exact ((mem_ratPLocalValuationSubring_iff hm_prime 0).right.right.right p' hp'
      (hV_eq.symm.trans hV')).symm

/-- Ostrowski–Krull corollary for `ℚ`: `⋂_{p prime} ℤ_{(p)} = ℤ` (matching Mathlib's Krull
intersection `iInf_valuationSubring_superset`). -/
theorem rat_mem_forall_pLocalValuationSubring_iff_int (q : ℚ) :
    (∀ (p : ℕ) (hp : p.Prime), q ∈ ratPLocalValuationSubring p hp) ↔ ∃ z : ℤ, q = (z : ℚ) := by
  constructor
  · intro hall
    have hden1 : q.den = 1 := by
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      exact ((mem_ratPLocalValuationSubring_iff hp q).left.mp (hall p hp)) hdvd
    refine ⟨q.num, ?_⟩
    have hq := Rat.num_div_den q
    rw [hden1, Nat.cast_one, div_one] at hq
    exact hq.symm
  · rintro ⟨z, rfl⟩ p hp
    rw [(mem_ratPLocalValuationSubring_iff hp (z : ℚ)).left, Rat.den_intCast]
    exact hp.not_dvd_one

/-- **A. M. Ostrowski's (1916) Classification of Discrete Valuations of `ℚ` (`iff` + `∃!`).**
An additive valuation `v : AddValuation ℚ (WithTop ℤ)` is nontrivial (`∃ x ≠ 0, v x ≠ 0`) iff it is
a positive integer multiple of `padicValRat p` for a unique prime `p` and unique `k ≥ 1`. -/
theorem ostrowski_rat_discrete_valuation_iff (v : AddValuation ℚ (WithTop ℤ)) :
    (∃ x : ℚ, x ≠ 0 ∧ v x ≠ 0) ↔
      ∃! pk : ℕ × ℕ,
        pk.fst.Prime ∧ 1 ≤ pk.snd ∧
          ∀ x : ℚ,
            v x = if x = 0 then ⊤ else (((pk.snd : ℤ) * padicValRat pk.fst x : ℤ) : WithTop ℤ) := by
  constructor
  · rintro ⟨x₀, hx₀, hvx₀⟩
    have hv_ne_top : ∀ {x : ℚ}, x ≠ 0 → ∃ a : ℤ, v x = (a : WithTop ℤ) := fun {x} hx =>
      WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx) |>.imp fun _ h => h.symm
    have hv1 : v 1 = (0 : ℤ) := v.map_one
    have hv_neg1 : v (-1) = (0 : ℤ) := by
      obtain ⟨a, ha⟩ := hv_ne_top (neg_ne_zero.mpr one_ne_zero)
      have h1 := v.map_mul (-1) (-1)
      rw [neg_mul_neg, one_mul, hv1, ha] at h1
      have h2 : (0 : WithTop ℤ) = ((a + a : ℤ) : WithTop ℤ) := h1
      have ha0 : a = 0 := by
        have := WithTop.coe_inj.mp h2
        omega
      rw [ha, ha0]
    have hv_neg : ∀ x : ℚ, v (-x) = v x := fun x => by
      rw [neg_eq_neg_one_mul, v.map_mul, hv_neg1]
      change (0 : WithTop ℤ) + v x = v x
      rw [zero_add]
    have hv_inv : ∀ {x : ℚ} {a : ℤ}, v x = (a : WithTop ℤ) → v x⁻¹ = ((-a : ℤ) : WithTop ℤ) := by
      intro x a ha
      have hx0 : x ≠ 0 := by
        rintro rfl; rw [v.map_zero] at ha; exact WithTop.top_ne_coe ha
      obtain ⟨b, hb⟩ := hv_ne_top (inv_ne_zero hx0)
      have h1 := v.map_mul x x⁻¹
      rw [mul_inv_cancel₀ hx0, hv1, ha, hb] at h1
      have h2 : (0 : WithTop ℤ) = ((a + b : ℤ) : WithTop ℤ) := h1
      have hba : b = -a := by
        have := WithTop.coe_inj.mp h2
        omega
      rw [hb, hba]
    let V : ValuationSubring ℚ :=
      { carrier := {x : ℚ | (0 : WithTop ℤ) ≤ v x}
        mul_mem' := fun {a b} ha hb => by
          change (0 : WithTop ℤ) ≤ v (a * b)
          rw [v.map_mul]
          exact add_nonneg ha hb
        one_mem' := by change (0 : WithTop ℤ) ≤ v 1; rw [hv1]; exact le_rfl
        add_mem' := fun {a b} ha hb => (le_min ha hb).trans (v.map_add a b)
        zero_mem' := by change (0 : WithTop ℤ) ≤ v 0; rw [v.map_zero]; exact le_top
        neg_mem' := fun {a} ha => by change (0 : WithTop ℤ) ≤ v (-a); rwa [hv_neg]
        mem_or_inv_mem' := fun x => by
          by_cases hx0 : x = 0
          · left; subst hx0; change (0 : WithTop ℤ) ≤ v 0; rw [v.map_zero]; exact le_top
          · obtain ⟨a, ha⟩ := hv_ne_top hx0
            rcases le_total (0 : ℤ) a with hpos | hneg
            · left; change (0 : WithTop ℤ) ≤ v x; rw [ha]; exact WithTop.coe_le_coe.mpr hpos
            · right; change (0 : WithTop ℤ) ≤ v x⁻¹
              rw [hv_inv ha]; exact WithTop.coe_le_coe.mpr (by omega) }
    have hV_ne_top : V ≠ ⊤ := by
      intro htop
      obtain ⟨a, ha⟩ := hv_ne_top hx₀
      have h1 : (0 : WithTop ℤ) ≤ v x₀ := by
        have : x₀ ∈ V := htop ▸ ValuationSubring.mem_top x₀
        exact this
      have h2 : (0 : WithTop ℤ) ≤ v x₀⁻¹ := by
        have : x₀⁻¹ ∈ V := htop ▸ ValuationSubring.mem_top x₀⁻¹
        exact this
      rw [ha] at h1
      have h1' : (0 : ℤ) ≤ a := WithTop.coe_le_coe.mp h1
      rw [hv_inv ha] at h2
      have h2' : (0 : ℤ) ≤ -a := WithTop.coe_le_coe.mp h2
      have ha0 : a = 0 := by omega
      exact hvx₀ (by rw [ha, ha0]; rfl)
    rcases ostrowski_rat_valuationSubring_classification V with htop | ⟨p, ⟨hp, hVp⟩, _⟩
    · exact absurd htop hV_ne_top
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨k_int, hk_eq⟩ := hv_ne_top (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hk_pos : 0 < k_int := by
        have hnot_inv : (p : ℚ)⁻¹ ∉ V := by
          rw [hVp, inv_prime_mem_ratPLocal_iff hp hp]; exact not_not.mpr rfl
        have hnot_le : ¬ ((0 : WithTop ℤ) ≤ v (p : ℚ)⁻¹) := hnot_inv
        rw [hv_inv hk_eq] at hnot_le
        have : ¬ ((0 : ℤ) ≤ -k_int) := fun h => hnot_le (WithTop.coe_le_coe.mpr h)
        omega
      set k : ℕ := k_int.toNat
      have hk1 : 1 ≤ k := by omega
      have hk_cast : (k : ℤ) = k_int := Int.toNat_of_nonneg (by omega)
      have hv_prime : ∀ q : ℕ, q.Prime → q ≠ p → v (q : ℚ) = (0 : ℤ) := by
        intro q hq hqp
        have hqV : (q : ℚ) ∈ V := by
          rw [hVp, (mem_ratPLocalValuationSubring_iff hp _).left, Rat.den_natCast]
          exact hp.not_dvd_one
        have hqinvV : (q : ℚ)⁻¹ ∈ V := by
          rw [hVp, inv_prime_mem_ratPLocal_iff hp hq]; exact hqp
        obtain ⟨b, hb⟩ := hv_ne_top (Nat.cast_ne_zero.mpr hq.ne_zero)
        have h1 : (0 : WithTop ℤ) ≤ v (q : ℚ) := hqV
        have h2 : (0 : WithTop ℤ) ≤ v (q : ℚ)⁻¹ := hqinvV
        rw [hb] at h1
        have h1' : (0 : ℤ) ≤ b := WithTop.coe_le_coe.mp h1
        rw [hv_inv hb] at h2
        have h2' : (0 : ℤ) ≤ -b := WithTop.coe_le_coe.mp h2
        have hb0 : b = 0 := by omega
        rw [hb, hb0]
      have hv_nat : ∀ n : ℕ, n ≠ 0 →
          v (n : ℚ) = (((k : ℤ) * (multiplicity p n : ℤ) : ℤ) : WithTop ℤ) :=
        nat_prime_factor_induct hp (fun n =>
            v (n : ℚ) = (((k : ℤ) * (multiplicity p n : ℤ) : ℤ) : WithTop ℤ))
          (by rw [Nat.cast_one, hv1, multiplicity_eq_zero_of_not_dvd hp.not_dvd_one, Nat.cast_zero,
            mul_zero])
          (fun {n q} hq _ _ hn_eq hmul_m ih => by
            rw [hn_eq, v.map_mul, ih, hmul_m, Nat.cast_add, mul_add, WithTop.coe_add]
            by_cases hqp : q = p
            · subst hqp
              rw [hk_eq, ← hk_cast, Nat.Prime.multiplicity_self, Nat.cast_one, mul_one]
            · rw [hv_prime q hq hqp, multiplicity_eq_zero_of_not_dvd (fun hdvd =>
                hqp ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm),
                Nat.cast_zero, mul_zero])
      have hv_all : ∀ x : ℚ,
          v x = if x = 0 then ⊤ else (((k : ℤ) * padicValRat p x : ℤ) : WithTop ℤ) := by
        intro x
        by_cases hx0 : x = 0
        · rw [ite_eq_left hx0, hx0, v.map_zero]
        · rw [ite_eq_right hx0]
          have hnum0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx0)
          have hden0 : x.den ≠ 0 := x.den_nz
          have hx_abs : v x = v |x| := by
            rcases le_total 0 x with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_nonpos h, hv_neg]
          rw [hx_abs, rat_abs_eq_natAbs_div_den, div_eq_mul_inv, v.map_mul,
            hv_nat x.num.natAbs hnum0, hv_inv (hv_nat x.den hden0), padicValRat_def, padicValInt,
            ← WithTop.coe_add]
          congr 1
          ring
      refine ⟨(p, k), ⟨hp, hk1, hv_all⟩, ?_⟩
      rintro ⟨p', k'⟩ ⟨hp', hk'1, hv'⟩
      have hpp' : p' = p := by
        by_contra hne
        have h1 := hv' (p' : ℚ)
        have h2 := hv_all (p' : ℚ)
        have hp'0 : (p' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
        rw [ite_eq_right hp'0] at h1 h2
        rw [h1] at h2
        have heq := WithTop.coe_inj.mp h2
        have : Fact p'.Prime := ⟨hp'⟩
        rw [padicValRat.of_nat, Nat.Prime.multiplicity_self, Nat.cast_one, mul_one,
          padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (fun hdvd =>
            hne ((hp'.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm),
          Nat.cast_zero, mul_zero] at heq
        omega
      subst p'
      have hkk' : k' = k := by
        have h1 := hv' (p : ℚ)
        have h2 := hv_all (p : ℚ)
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [ite_eq_right hp0] at h1 h2
        rw [h1] at h2
        have heq := WithTop.coe_inj.mp h2
        rw [padicValRat.of_nat, Nat.Prime.multiplicity_self, Nat.cast_one, mul_one, mul_one] at heq
        exact Int.ofNat.inj heq
      exact Prod.ext rfl hkk'
  · rintro ⟨⟨p, k⟩, ⟨hp, hk, hv⟩, _⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨(p : ℚ), Nat.cast_ne_zero.mpr hp.ne_zero, ?_⟩
    rw [hv (p : ℚ), ite_eq_right (Nat.cast_ne_zero.mpr hp.ne_zero), padicValRat.of_nat,
      Nat.Prime.multiplicity_self, Nat.cast_one, mul_one]
    intro h0
    have : (k : ℤ) = 0 := WithTop.coe_inj.mp h0
    omega

/-! #### Zero-`Real`, zero-logarithm Ostrowski absolute-value theorems over Archimedean fields -/

private theorem quad_bernoulli_le {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {δ : F} (hδ : 0 < δ) :
    ∀ m : ℕ, 1 + (m : F) * δ + (((m * (m - 1) / 2 : ℕ) : F)) * δ ^ 2 ≤ (1 + δ) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      cases m with
      | zero => simp
      | succ m' =>
        have heven : Even ((m' + 1) * m') := by
          rcases Nat.even_or_odd m' with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨(r + r + 1) * r, by ring⟩
          · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
        rcases heven with ⟨t, ht⟩
        have h1 : (m' + 1 + 1) * (m' + 1) = 2 * (t + (m' + 1)) := by
          calc (m' + 1 + 1) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by ring
            _ = (t + t) + 2 * (m' + 1) := by rw [ht]
            _ = 2 * (t + (m' + 1)) := by ring
        have h2 : (m' + 1) * (m' + 1 - 1) = 2 * t := by
          rw [Nat.add_sub_cancel, ht]; ring
        rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    have hstep : (1 + δ) ^ (m + 1) = (1 + δ) ^ m * (1 + δ) := pow_succ (1 + δ) m
    rw [hstep]
    have h1d : (0 : F) ≤ 1 + δ := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1d
    have hnonneg : (0 : F) ≤ (((m * (m - 1) / 2 : ℕ) : F)) * δ ^ 3 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ.le 3)
    have hcast : ((((m + 1) * ((m + 1) - 1) / 2 : ℕ) : F)) =
        (((m * (m - 1) / 2 : ℕ) : F)) + (m : F) := by
      rw [Nat.add_sub_cancel, htri, Nat.cast_add]
    rw [hcast, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem exists_pow_gt_linear {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F]
    {δ A B : F} (hδ : 0 < δ) (_hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ m : ℕ, 1 ≤ m ∧ A * (m : F) + B < (1 + δ) ^ m := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  obtain ⟨N, hN⟩ := exists_nat_ge ((4 * (A + B + 1)) / δ ^ 2)
  let m : ℕ := N + 4
  have hm1 : 1 ≤ m := by omega
  have hquad := quad_bernoulli_le hδ m
  have htri : (m : F) * (m : F) ≤ 4 * (((m * (m - 1) / 2 : ℕ) : F)) := by
    have hnat : m * m ≤ 4 * (m * (m - 1) / 2) := by
      have hev : Even (m * (m - 1)) := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (m - 1), by rw [hr]; ring⟩
        · refine ⟨(2 * r + 1) * r, ?_⟩
          rw [hr, Nat.add_sub_cancel]; ring
      rcases hev with ⟨t, ht⟩
      have hmul2 : m * (m - 1) = 2 * t := by omega
      have hdiv : m * (m - 1) / 2 = t := by rw [hmul2, Nat.mul_div_right _ (by decide)]
      rw [hdiv]
      have hle : m * m ≤ 2 * (m * (m - 1)) := by
        have hm_sub : m - 1 = N + 3 := by dsimp only [m]; omega
        have hm_def : m = N + 4 := rfl
        rw [hm_sub, hm_def]
        nlinarith
      omega
    exact_mod_cast hnat
  have hNm : (N : F) < (m : F) := by
    have : N < m := by omega
    exact_mod_cast this
  have hbig : 4 * (A + B + 1) ≤ (N : F) * δ ^ 2 := by
    rwa [div_le_iff₀ hδ2] at hN
  have hm_ge1 : (1 : F) ≤ (m : F) := by exact_mod_cast hm1
  have h1 : A * (m : F) + B < (A + B + 1) * (m : F) := by nlinarith
  have h2 : 4 * ((A + B + 1) * (m : F)) ≤ (m : F) * (m : F) * δ ^ 2 := by
    have hm0 : (0 : F) ≤ (m : F) := Nat.cast_nonneg m
    have hN_lt_m : (N : F) * δ ^ 2 ≤ (m : F) * δ ^ 2 := mul_le_mul_of_nonneg_right hNm.le hδ2.le
    calc 4 * ((A + B + 1) * (m : F)) = (4 * (A + B + 1)) * (m : F) := by ring
      _ ≤ ((N : F) * δ ^ 2) * (m : F) := mul_le_mul_of_nonneg_right hbig hm0
      _ ≤ ((m : F) * δ ^ 2) * (m : F) := mul_le_mul_of_nonneg_right hN_lt_m hm0
      _ = (m : F) * (m : F) * δ ^ 2 := by ring
  have h3 : (m : F) * (m : F) * δ ^ 2 ≤ 4 * ((((m * (m - 1) / 2 : ℕ) : F)) * δ ^ 2) := by
    nlinarith
  have h4 : (A + B + 1) * (m : F) ≤ (((m * (m - 1) / 2 : ℕ) : F)) * δ ^ 2 := by linarith
  have h5 : (0 : F) ≤ (m : F) * δ := mul_nonneg (Nat.cast_nonneg m) hδ.le
  exact ⟨m, hm1, by linarith⟩

private theorem absVal_natCast_le {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (φ : AbsoluteValue ℚ F) (n : ℕ) : φ (n : ℚ) ≤ (n : F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    calc φ ((n : ℚ) + 1) ≤ φ (n : ℚ) + φ 1 := φ.add_le _ _
      _ = φ (n : ℚ) + 1 := by rw [map_one]
      _ ≤ (n : F) + 1 := add_le_add_left ih 1

/-- **Ostrowski's Ultrametric Criterion (`iff`, `0 Real`).** Over any Archimedean linearly ordered
field `F`, an `AbsoluteValue ℚ F` is ultrametric iff it is bounded by `1` on `ℕ`. -/
theorem ostrowski_ultrametric_iff_nat_bounded {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F]
    (φ : AbsoluteValue ℚ F) :
    (∀ x y : ℚ, φ (x + y) ≤ max (φ x) (φ y)) ↔ ∀ n : ℕ, φ (n : ℚ) ≤ 1 := by
  constructor
  · intro hultra n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hultra (n : ℚ) 1).trans (max_le ih (by rw [map_one]))
  · intro hbdd x y
    by_contra hgt
    push Not at hgt
    set M := max (φ x) (φ y)
    have hM_pos : 0 < M := by
      rcases lt_or_eq_of_le (le_trans (φ.nonneg x) (le_max_left _ _)) with h | h
      · exact h
      · exfalso
        have hx0 : φ x = 0 := le_antisymm (h ▸ le_max_left _ _) (φ.nonneg x)
        have hy0 : φ y = 0 := le_antisymm (h ▸ le_max_right _ _) (φ.nonneg y)
        have hx : x = 0 := (φ.eq_zero).mp hx0
        have hy : y = 0 := (φ.eq_zero).mp hy0
        subst hx hy
        simp [M] at hgt
    have hpow_le : ∀ m : ℕ, φ (x + y) ^ m ≤ ((m : F) + 1) * M ^ m := by
      intro m
      rw [← map_pow, add_pow]
      have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → ℚ), φ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, φ (f j) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (φ.add_le _ _).trans (add_le_add_right ih _)
      calc φ (∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) * (m.choose j : ℚ))
          ≤ ∑ j ∈ Finset.range (m + 1), φ (x ^ j * y ^ (m - j) * (m.choose j : ℚ)) := hsum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (m + 1), M ^ m := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [map_mul, map_mul, map_pow, map_pow]
            have h1 : φ x ^ j ≤ M ^ j := pow_le_pow_left₀ (φ.nonneg x) (le_max_left _ _) j
            have h2 : φ y ^ (m - j) ≤ M ^ (m - j) :=
              pow_le_pow_left₀ (φ.nonneg y) (le_max_right _ _) (m - j)
            have h3 : φ x ^ j * φ y ^ (m - j) ≤ M ^ m := by
              calc φ x ^ j * φ y ^ (m - j) ≤ M ^ j * M ^ (m - j) :=
                    mul_le_mul h1 h2 (pow_nonneg (φ.nonneg y) _) (pow_nonneg hM_pos.le _)
                _ = M ^ (j + (m - j)) := (pow_add M j (m - j)).symm
                _ = M ^ m := by rw [Nat.add_sub_of_le hjm]
            calc φ x ^ j * φ y ^ (m - j) * φ (m.choose j : ℚ)
                ≤ φ x ^ j * φ y ^ (m - j) * 1 :=
                  mul_le_mul_of_nonneg_left (hbdd _)
                    (mul_nonneg (pow_nonneg (φ.nonneg x) _) (pow_nonneg (φ.nonneg y) _))
              _ = φ x ^ j * φ y ^ (m - j) := mul_one _
              _ ≤ M ^ m := h3
        _ = ((m : F) + 1) * M ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    set δ : F := φ (x + y) / M - 1
    have hδ : 0 < δ := by
      dsimp only [δ]
      rw [sub_pos, one_lt_div hM_pos]
      exact hgt
    obtain ⟨m, _, hcontr⟩ := exists_pow_gt_linear hδ (A := 1) (B := 1) zero_le_one zero_le_one
    have h1d : 1 + δ = φ (x + y) / M := by dsimp only [δ]; ring
    rw [h1d, div_pow, lt_div_iff₀ (pow_pos hM_pos m)] at hcontr
    have hbound := hpow_le m
    linarith

/-- **Ostrowski's Non-Archimedean Classification (`∃!`, `0 Real`).** Every nontrivial
`φ : AbsoluteValue ℚ F` into an Archimedean linearly ordered field `F` that is bounded by `1` on
`ℕ` has the exact form `φ x = (φ p) ^ padicValRat p x` with `0 < φ p < 1` for a unique prime `p`. -/
theorem ostrowski_nonarch_absVal_classification {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F]
    (φ : AbsoluteValue ℚ F) (hφ : φ.IsNontrivial) (hbdd : ∀ n : ℕ, φ (n : ℚ) ≤ 1) :
    ∃! p : ℕ,
      p.Prime ∧ 0 < φ (p : ℚ) ∧ φ (p : ℚ) < 1 ∧
        (∀ x : ℚ, x ≠ 0 → φ x = φ (p : ℚ) ^ padicValRat p x) ∧
        (∀ x : ℚ, φ x < 1 ↔ x = 0 ∨ 0 < padicValRat p x) := by
  have hultra := (ostrowski_ultrametric_iff_nat_bounded φ).mpr hbdd
  let V : ValuationSubring ℚ :=
    { carrier := {x : ℚ | φ x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        change φ (a * b) ≤ 1
        rw [map_mul]
        calc φ a * φ b ≤ 1 * φ b := mul_le_mul_of_nonneg_right ha (φ.nonneg b)
          _ = φ b := one_mul _
          _ ≤ 1 := hb
      one_mem' := by change φ 1 ≤ 1; rw [map_one]
      add_mem' := fun {a b} ha hb => (hultra a b).trans (max_le ha hb)
      zero_mem' := by change φ 0 ≤ 1; rw [map_zero]; exact zero_le_one
      neg_mem' := fun {a} ha => by change φ (-a) ≤ 1; rwa [φ.map_neg]
      mem_or_inv_mem' := fun x => by
        by_cases hx0 : x = 0
        · left; subst hx0; change φ 0 ≤ 1; rw [map_zero]; exact zero_le_one
        · rcases le_total (φ x) 1 with h | h
          · exact Or.inl h
          · right; change φ x⁻¹ ≤ 1
            rw [map_inv₀]
            exact inv_le_one_of_one_le₀ h }
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    obtain ⟨x, hxgt⟩ := hφ.exists_abv_gt_one
    have hxV : x ∈ V := htop ▸ ValuationSubring.mem_top x
    have hle : φ x ≤ 1 := hxV
    linarith
  rcases ostrowski_rat_valuationSubring_classification V with htop | ⟨p, ⟨hp, hVp⟩, _⟩
  · exact absurd htop hV_ne_top
  · have : Fact p.Prime := ⟨hp⟩
    have hp_pos : 0 < φ (p : ℚ) := φ.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hp_lt1 : φ (p : ℚ) < 1 := by
      have hnot_inv : (p : ℚ)⁻¹ ∉ V := by
        rw [hVp, inv_prime_mem_ratPLocal_iff hp hp]; exact not_not.mpr rfl
      have h1 : ¬ (φ (p : ℚ)⁻¹ ≤ 1) := hnot_inv
      rw [map_inv₀] at h1
      push Not at h1
      rwa [one_lt_inv₀ hp_pos] at h1
    have hq_eq1 : ∀ q : ℕ, q.Prime → q ≠ p → φ (q : ℚ) = 1 := fun q hq hqp => by
      have h1 : φ (q : ℚ) ≤ 1 := hbdd q
      have hinv : φ (q : ℚ)⁻¹ ≤ 1 := by
        have hmem : (q : ℚ)⁻¹ ∈ V := by
          rw [hVp, inv_prime_mem_ratPLocal_iff hp hq]; exact hqp
        exact hmem
      rw [map_inv₀, inv_le_one₀ (φ.pos (Nat.cast_ne_zero.mpr hq.ne_zero))] at hinv
      exact le_antisymm h1 hinv
    have hnat : ∀ n : ℕ, n ≠ 0 → φ (n : ℚ) = φ (p : ℚ) ^ (multiplicity p n : ℤ) :=
      nat_prime_factor_induct hp (fun n => φ (n : ℚ) = φ (p : ℚ) ^ (multiplicity p n : ℤ))
        (by rw [Nat.cast_one, map_one, multiplicity_eq_zero_of_not_dvd hp.not_dvd_one,
          Nat.cast_zero, zpow_zero])
        (fun {n q} hq _ _ hn_eq hmul_m ih => by
          rw [hn_eq, map_mul, ih, hmul_m, Nat.cast_add, zpow_add₀ hp_pos.ne']
          by_cases hqp : q = p
          · subst hqp; rw [Nat.Prime.multiplicity_self, Nat.cast_one, zpow_one]
          · rw [hq_eq1 q hq hqp, multiplicity_eq_zero_of_not_dvd (fun hdvd =>
              hqp ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm),
              Nat.cast_zero, zpow_zero])
    have hformula : ∀ x : ℚ, x ≠ 0 → φ x = φ (p : ℚ) ^ padicValRat p x := by
      intro x hx0
      have hnum0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx0)
      have hx_abs : φ x = φ |x| := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, φ.map_neg]
      rw [hx_abs, rat_abs_eq_natAbs_div_den, map_div₀, hnat x.num.natAbs hnum0,
        hnat x.den x.den_nz, ← zpow_sub₀ hp_pos.ne', padicValRat_def, padicValInt]
    have hball : ∀ x : ℚ, φ x < 1 ↔ x = 0 ∨ 0 < padicValRat p x := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0; simp
      · simp only [hx0, false_or]
        rw [hformula x hx0]
        constructor
        · intro hlt
          by_contra hle
          push Not at hle
          have hge1 : 1 ≤ φ (p : ℚ) ^ padicValRat p x := by
            have hneg : 0 ≤ -padicValRat p x := by omega
            have h1 : φ (p : ℚ) ^ (-padicValRat p x) ≤ 1 := by
              lift (-padicValRat p x) to ℕ using hneg with m hm
              rw [zpow_natCast]
              exact pow_le_one₀ hp_pos.le hp_lt1.le
            rw [zpow_neg, inv_le_one₀ (zpow_pos hp_pos _)] at h1
            exact h1
          linarith
        · intro hpos
          lift (padicValRat p x) to ℕ using hpos.le with m hm
          have hm0 : m ≠ 0 := by omega
          rw [zpow_natCast]
          exact pow_lt_one₀ hp_pos.le hp_lt1 hm0
    refine ⟨p, ⟨hp, hp_pos, hp_lt1, hformula, hball⟩, ?_⟩
    rintro p' ⟨hp', _, hp'_lt1, _, _⟩
    by_contra hne
    have := hq_eq1 p' hp' hne
    linarith

private theorem absVal_digits_bound {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (φ : AbsoluteValue ℚ F) {a : ℕ} (ha : 2 ≤ a) (N : ℕ) :
    φ (N : ℚ) ≤
      (a : F) * ((Nat.digits a N).length : F) *
        (max 1 (φ (a : ℚ))) ^ ((Nat.digits a N).length - 1) := by
  have hof : ∀ (ds : List ℕ), (∀ d ∈ ds, d < a) →
      φ ((Nat.ofDigits a ds : ℕ) : ℚ) ≤
        (a : F) * (ds.length : F) * (max 1 (φ (a : ℚ))) ^ (ds.length - 1) := by
    intro ds
    induction ds with
    | nil => intro _; simp
    | cons d r ih =>
      intro hlt
      have hd_lt : d < a := hlt d List.mem_cons_self
      have hr_lt : ∀ x ∈ r, x < a := fun x hx => hlt x (List.mem_cons_of_mem d hx)
      have hrec := ih hr_lt
      rw [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul]
      have hd_le : φ (d : ℚ) ≤ (a : F) :=
        (absVal_natCast_le φ d).trans (Nat.cast_le.mpr hd_lt.le)
      have hM_ge1 : (1 : F) ≤ max 1 (φ (a : ℚ)) := le_max_left _ _
      have hM_ge_a : φ (a : ℚ) ≤ max 1 (φ (a : ℚ)) := le_max_right _ _
      have ha0 : (0 : F) ≤ (a : F) := Nat.cast_nonneg a
      have hM0 : (0 : F) ≤ max 1 (φ (a : ℚ)) := zero_le_one.trans hM_ge1
      cases r with
      | nil =>
        simp only [Nat.ofDigits_nil, Nat.cast_zero, mul_zero, add_zero, List.length_singleton,
          Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
        exact hd_le
      | cons d' r' =>
        have hlen_eq : (d :: d' :: r').length - 1 = ((d' :: r').length - 1) + 1 := by
          simp
        rw [hlen_eq, pow_succ]
        have hlen_cast : ((d :: d' :: r').length : F) = ((d' :: r').length : F) + 1 := by
          simp
        rw [hlen_cast]
        have hpow_ge1 : (1 : F) ≤ (max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1 + 1) :=
          one_le_pow₀ hM_ge1
        have hterm1 : φ (d : ℚ) ≤ (a : F) * ((max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1) *
            max 1 (φ (a : ℚ))) := by
          calc φ (d : ℚ) ≤ (a : F) := hd_le
            _ = (a : F) * 1 := (mul_one _).symm
            _ ≤ (a : F) * (max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1 + 1) :=
              mul_le_mul_of_nonneg_left hpow_ge1 ha0
            _ = (a : F) * ((max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1) *
                  max 1 (φ (a : ℚ))) := by rw [pow_succ]
        have hterm2 : φ (a : ℚ) * φ ((Nat.ofDigits a (d' :: r') : ℕ) : ℚ) ≤
            (a : F) * ((d' :: r').length : F) *
              ((max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1) * max 1 (φ (a : ℚ))) := by
          calc φ (a : ℚ) * φ ((Nat.ofDigits a (d' :: r') : ℕ) : ℚ)
              ≤ max 1 (φ (a : ℚ)) * ((a : F) * ((d' :: r').length : F) *
                  (max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1)) :=
                mul_le_mul hM_ge_a hrec (φ.nonneg _) hM0
            _ = (a : F) * ((d' :: r').length : F) *
                  ((max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1) * max 1 (φ (a : ℚ))) := by ring
        calc φ ((d : ℚ) + (a : ℚ) * ((Nat.ofDigits a (d' :: r') : ℕ) : ℚ))
            ≤ φ (d : ℚ) + φ ((a : ℚ) * ((Nat.ofDigits a (d' :: r') : ℕ) : ℚ)) := φ.add_le _ _
          _ = φ (d : ℚ) + φ (a : ℚ) * φ ((Nat.ofDigits a (d' :: r') : ℕ) : ℚ) := by rw [map_mul]
          _ ≤ (a : F) * ((max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1) * max 1 (φ (a : ℚ))) +
              (a : F) * ((d' :: r').length : F) *
                ((max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1) * max 1 (φ (a : ℚ))) :=
              add_le_add hterm1 hterm2
          _ = (a : F) * (((d' :: r').length : F) + 1) *
                ((max 1 (φ (a : ℚ))) ^ ((d' :: r').length - 1) * max 1 (φ (a : ℚ))) := by ring
  have h1 := hof (Nat.digits a N) (fun d hd => Nat.digits_lt_base (by omega) hd)
  rwa [Nat.ofDigits_digits] at h1

private theorem digits_length_le_of_pow_le {a N k : ℕ} (ha : 2 ≤ a) (hN : N ≤ a ^ k) :
    (Nat.digits a N).length ≤ k + 1 := by
  by_contra hgt
  push Not at hgt
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hgt
  have hlt : a ^ (k + 1) < a ^ (Nat.digits a N).length :=
    Nat.pow_lt_pow_right (by omega) hgt
  have hge := Nat.base_pow_length_digits_le a N (by omega) hN0
  have hmul : a * N ≤ a * a ^ k := Nat.mul_le_mul_left a hN
  rw [← pow_succ'] at hmul
  omega

/-- **Ostrowski's Archimedean Place-Equivalence Theorem (`0 Real`, `0` Logarithms).** For every
`φ : AbsoluteValue ℚ F` into an Archimedean linearly ordered field `F` with `∃ n : ℕ, 1 < φ n`:
`1 < φ n` for all `n ≥ 2`, `φ` preserves every exact power inequality `b ^ u ≤ a ^ v` and
`b ^ u < a ^ v`, `φ x < 1 ↔ |x| < 1` and `φ x < φ y ↔ |x| < |y|` for all `x, y : ℚ`, and
whenever `φ 2 ^ s = 2 ^ r` (`r, s ≥ 1`), `φ x ^ s = |(x : F)| ^ r` for all `x : ℚ`. -/
theorem ostrowski_arch_absVal_place_equiv {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F]
    (φ : AbsoluteValue ℚ F) (hunbdd : ∃ n : ℕ, 1 < φ (n : ℚ)) :
    (∀ n : ℕ, 2 ≤ n → 1 < φ (n : ℚ)) ∧
      (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ u v : ℕ,
        (b ^ u ≤ a ^ v ↔ φ (b : ℚ) ^ u ≤ φ (a : ℚ) ^ v) ∧
        (b ^ u < a ^ v ↔ φ (b : ℚ) ^ u < φ (a : ℚ) ^ v)) ∧
      (∀ x : ℚ, φ x < 1 ↔ |x| < 1) ∧
      (∀ x y : ℚ, φ x < φ y ↔ |x| < |y|) ∧
      (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → φ 2 ^ s = (2 : F) ^ r →
        ∀ x : ℚ, φ x ^ s = |(x : F)| ^ r) ∧
      (φ 2 = 2 → ∀ x : ℚ, φ x = |(x : F)|) := by
  obtain ⟨b₀, hb₀_gt⟩ := hunbdd
  have hb₀_ge2 : 2 ≤ b₀ := by
    by_contra hlt
    have : b₀ = 0 ∨ b₀ = 1 := by omega
    rcases this with rfl | rfl
    · simp at hb₀_gt; linarith
    · simp at hb₀_gt
  -- Step 1: `1 < φ a` for all `a ≥ 2`.
  have hgt1 : ∀ a : ℕ, 2 ≤ a → 1 < φ (a : ℚ) := by
    intro a ha
    by_contra hle1
    push Not at hle1
    have hmax1 : max 1 (φ (a : ℚ)) = 1 := max_eq_left hle1
    have hle_pow : ∀ t : ℕ, φ (b₀ : ℚ) ^ t ≤ (a : F) * ((b₀ : F) * (t : F) + 1) := by
      intro t
      have hpow : b₀ ^ t ≤ a ^ (b₀ * t) := by
        have hb_le : b₀ ≤ a ^ b₀ := by
          calc b₀ ≤ 2 ^ b₀ := (Nat.lt_two_pow_self).le
            _ ≤ a ^ b₀ := Nat.pow_le_pow_left ha b₀
        calc b₀ ^ t ≤ (a ^ b₀) ^ t := Nat.pow_le_pow_left hb_le t
          _ = a ^ (b₀ * t) := (pow_mul a b₀ t).symm
      have hlen := digits_length_le_of_pow_le ha hpow
      have hbd := absVal_digits_bound φ ha (b₀ ^ t)
      rw [hmax1, one_pow, mul_one, Nat.cast_pow, map_pow] at hbd
      have hlenF : ((Nat.digits a (b₀ ^ t)).length : F) ≤ (b₀ : F) * (t : F) + 1 := by
        exact_mod_cast hlen
      exact hbd.trans (mul_le_mul_of_nonneg_left hlenF (Nat.cast_nonneg a))
    set δ : F := φ (b₀ : ℚ) - 1
    have hδ : 0 < δ := sub_pos.mpr hb₀_gt
    obtain ⟨m, _, hcontr⟩ := exists_pow_gt_linear hδ (A := (a : F) * (b₀ : F)) (B := (a : F))
      (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b₀)) (Nat.cast_nonneg a)
    have h1d : 1 + δ = φ (b₀ : ℚ) := by dsimp only [δ]; ring
    rw [h1d] at hcontr
    have := hle_pow m
    linarith
  -- Step 2: `b ^ u ≤ a ^ v → φ b ^ u ≤ φ a ^ v` for all `a, b ≥ 2`.
  have hpow_mono : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ u v : ℕ,
      b ^ u ≤ a ^ v → φ (b : ℚ) ^ u ≤ φ (a : ℚ) ^ v := by
    intro a b ha hb u v hle
    have ha_gt1 : 1 < φ (a : ℚ) := hgt1 a ha
    have ha_pos : 0 < φ (a : ℚ) := zero_lt_one.trans ha_gt1
    have hmax_a : max 1 (φ (a : ℚ)) = φ (a : ℚ) := max_eq_right ha_gt1.le
    by_contra hgt
    push Not at hgt
    have hbound : ∀ m : ℕ, (φ (b : ℚ) ^ u / φ (a : ℚ) ^ v) ^ m ≤
        (a : F) * ((v : F) * (m : F) + 1) := by
      intro m
      have hnat : b ^ (m * u) ≤ a ^ (m * v) := by
        rw [pow_mul', pow_mul']
        exact Nat.pow_le_pow_left hle m
      have hlen := digits_length_le_of_pow_le ha hnat
      have hbd := absVal_digits_bound φ ha (b ^ (m * u))
      rw [hmax_a, Nat.cast_pow, map_pow] at hbd
      have hpow_le_mv : φ (a : ℚ) ^ ((Nat.digits a (b ^ (m * u))).length - 1) ≤
          φ (a : ℚ) ^ (m * v) :=
        pow_le_pow_right₀ ha_gt1.le (by omega)
      have hlenF : ((Nat.digits a (b ^ (m * u))).length : F) ≤ (v : F) * (m : F) + 1 := by
        have h1 : (Nat.digits a (b ^ (m * u))).length ≤ v * m + 1 := by
          rw [mul_comm v m]; exact hlen
        exact_mod_cast h1
      have h1 : φ (b : ℚ) ^ (m * u) ≤ (a : F) * ((v : F) * (m : F) + 1) * φ (a : ℚ) ^ (m * v) := by
        have hpos_rhs : (0 : F) ≤ (a : F) * ((v : F) * (m : F) + 1) :=
          mul_nonneg (Nat.cast_nonneg a)
            (add_nonneg (mul_nonneg (Nat.cast_nonneg v) (Nat.cast_nonneg m)) zero_le_one)
        calc φ (b : ℚ) ^ (m * u)
            ≤ (a : F) * ((Nat.digits a (b ^ (m * u))).length : F) *
                φ (a : ℚ) ^ ((Nat.digits a (b ^ (m * u))).length - 1) := hbd
          _ ≤ (a : F) * ((v : F) * (m : F) + 1) * φ (a : ℚ) ^ (m * v) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlenF (Nat.cast_nonneg a)) hpow_le_mv
                (pow_nonneg ha_pos.le _) hpos_rhs
      rw [div_pow, div_le_iff₀ (pow_pos (pow_pos ha_pos v) m)]
      have h2 : (φ (b : ℚ) ^ u) ^ m = φ (b : ℚ) ^ (m * u) := by rw [← pow_mul, mul_comm]
      have h3 : (φ (a : ℚ) ^ v) ^ m = φ (a : ℚ) ^ (m * v) := by rw [← pow_mul, mul_comm]
      rw [h2, h3]
      exact h1
    set δ : F := φ (b : ℚ) ^ u / φ (a : ℚ) ^ v - 1
    have hδ : 0 < δ := by
      dsimp only [δ]
      rw [sub_pos, one_lt_div (pow_pos ha_pos v)]
      exact hgt
    obtain ⟨m, _, hcontr⟩ := exists_pow_gt_linear hδ (A := (a : F) * (v : F)) (B := (a : F))
      (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg v)) (Nat.cast_nonneg a)
    have h1d : 1 + δ = φ (b : ℚ) ^ u / φ (a : ℚ) ^ v := by dsimp only [δ]; ring
    rw [h1d] at hcontr
    have := hbound m
    linarith
  -- Step 3: strict power preservation `b ^ u < a ^ v → φ b ^ u < φ a ^ v` (and full `iff`s).
  have hpow_strict : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ u v : ℕ,
      b ^ u < a ^ v → φ (b : ℚ) ^ u < φ (a : ℚ) ^ v := by
    intro a b ha hb u v hlt
    have hbu_pos : 0 < b ^ u := pow_pos (by omega) u
    have h2le : 2 * (b ^ u) ^ (b ^ u) ≤ (a ^ v) ^ (b ^ u) := by
      have hstep : b ^ u + 1 ≤ a ^ v := hlt
      have hbinom :
          (b ^ u) ^ (b ^ u) + (b ^ u) * (b ^ u) ^ (b ^ u - 1) ≤ (b ^ u + 1) ^ (b ^ u) := by
        have h1 : ∀ k : ℕ, ∀ x : ℕ, 1 ≤ k → x ^ k + k * x ^ (k - 1) ≤ (x + 1) ^ k := by
          intro k x hk
          induction k with
          | zero => omega
          | succ k' ih =>
            cases k' with
            | zero => simp
            | succ k'' =>
              have hrec := ih (by omega)
              rw [Nat.add_sub_cancel] at hrec ⊢
              rw [pow_succ, pow_succ (x + 1)]
              have hmul : (x ^ (k'' + 1) + (k'' + 1) * x ^ k'') * (x + 1) ≤
                  (x + 1) ^ (k'' + 1) * (x + 1) := Nat.mul_le_mul_right (x + 1) hrec
              have hpow : x ^ (k'' + 1) = x ^ k'' * x := pow_succ x k''
              have hexp : x ^ (k'' + 1) * x + (k'' + 1 + 1) * x ^ (k'' + 1) ≤
                  (x ^ (k'' + 1) + (k'' + 1) * x ^ k'') * (x + 1) := by
                rw [hpow]
                have hdiff : (x ^ k'' * x + (k'' + 1) * x ^ k'') * (x + 1) =
                    x ^ k'' * x * x + (k'' + 1 + 1) * (x ^ k'' * x) + (k'' + 1) * x ^ k'' := by
                  ring
                omega
              exact hexp.trans hmul
        exact h1 (b ^ u) (b ^ u) hbu_pos
      have heq : (b ^ u) * (b ^ u) ^ (b ^ u - 1) = (b ^ u) ^ (b ^ u) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hbu_pos]
      rw [heq, ← two_mul] at hbinom
      exact hbinom.trans (Nat.pow_le_pow_left hstep (b ^ u))
    let N := b ^ u
    have hNpos : 1 ≤ N := hbu_pos
    have h2ge2 : 2 ≤ 2 * b ^ (u * N) := by
      have : 1 ≤ b ^ (u * N) := Nat.one_le_pow _ _ (by omega)
      omega
    have hnat_ineq : (2 * b ^ (u * N)) ^ 1 ≤ a ^ (v * N) := by
      rw [pow_one, pow_mul, pow_mul]
      exact h2le
    have hphi_le := hpow_mono a (2 * b ^ (u * N)) ha h2ge2 1 (v * N) hnat_ineq
    rw [pow_one, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow] at hphi_le
    have h2gt : 1 < φ (2 : ℚ) := hgt1 2 le_rfl
    have hbu_phi_pos : 0 < φ (b : ℚ) ^ (u * N) :=
      pow_pos (zero_lt_one.trans (hgt1 b hb)) _
    have hstrictN : φ (b : ℚ) ^ (u * N) < φ (a : ℚ) ^ (v * N) := by
      calc φ (b : ℚ) ^ (u * N) = 1 * φ (b : ℚ) ^ (u * N) := (one_mul _).symm
        _ < φ (2 : ℚ) * φ (b : ℚ) ^ (u * N) := mul_lt_mul_of_pos_right h2gt hbu_phi_pos
        _ ≤ φ (a : ℚ) ^ (v * N) := by simpa only [Nat.cast_ofNat] using hphi_le
    rw [pow_mul, pow_mul] at hstrictN
    by_contra hnot
    push Not at hnot
    have := pow_le_pow_left₀ (pow_nonneg (φ.nonneg _) v) hnot N
    linarith
  have hpow_iff : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ u v : ℕ,
      (b ^ u ≤ a ^ v ↔ φ (b : ℚ) ^ u ≤ φ (a : ℚ) ^ v) ∧
      (b ^ u < a ^ v ↔ φ (b : ℚ) ^ u < φ (a : ℚ) ^ v) := by
    intro a b ha hb u v
    constructor
    · refine ⟨hpow_mono a b ha hb u v, fun h => ?_⟩
      by_contra hnot; push Not at hnot
      exact absurd (hpow_strict b a hb ha v u hnot) (not_lt_of_ge h)
    · refine ⟨hpow_strict a b ha hb u v, fun h => ?_⟩
      by_contra hnot; push Not at hnot
      exact absurd (hpow_mono b a hb ha v u hnot) (not_le_of_gt h)
  -- Step 4: `m < n ↔ φ m < φ n`, hence `φ x < 1 ↔ |x| < 1` and `φ x < φ y ↔ |x| < |y|`.
  have hnat_lt_iff : ∀ m n : ℕ, m < n ↔ φ (m : ℚ) < φ (n : ℚ) := by
    intro m n
    by_cases hm2 : 2 ≤ m
    · have hn2 : 2 ≤ n ∨ n < 2 := le_or_gt 2 n
      rcases hn2 with hn2 | hn2
      · simpa only [pow_one] using (hpow_iff n m hn2 hm2 1 1).right
      · constructor
        · intro h; omega
        · intro h
          have hm1 : 1 < φ (m : ℚ) := hgt1 m hm2
          have hn1 : φ (n : ℚ) ≤ 1 := by
            have : n = 0 ∨ n = 1 := by omega
            rcases this with rfl | rfl <;> simp
          linarith
    · have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · constructor
        · intro hn0; rw [Nat.cast_zero, map_zero]
          exact φ.pos (Nat.cast_ne_zero.mpr (by omega))
        · intro h
          rw [Nat.cast_zero, map_zero] at h
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0; simp at h
      · constructor
        · intro hn1
          rw [Nat.cast_one, map_one]
          exact hgt1 n (by omega)
        · intro h
          rw [Nat.cast_one, map_one] at h
          by_contra hle
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · simp at h; linarith
          · simp at h
  have hlt_iff : ∀ x y : ℚ, φ x < φ y ↔ |x| < |y| := by
    intro x y
    have hx_abs : φ x = φ |x| := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, φ.map_neg]
    have hy_abs : φ y = φ |y| := by
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, φ.map_neg]
    rw [hx_abs, hy_abs, rat_abs_eq_natAbs_div_den x, rat_abs_eq_natAbs_div_den y,
      map_div₀, map_div₀]
    have hdx_pos : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.pos
    have hdy_pos : (0 : ℚ) < (y.den : ℚ) := Nat.cast_pos.mpr y.pos
    have hpdx_pos : 0 < φ (x.den : ℚ) := φ.pos (Nat.cast_ne_zero.mpr x.den_nz)
    have hpdy_pos : 0 < φ (y.den : ℚ) := φ.pos (Nat.cast_ne_zero.mpr y.den_nz)
    rw [div_lt_div_iff₀ hpdx_pos hpdy_pos, div_lt_div_iff₀ hdx_pos hdy_pos,
      ← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt]
    exact (hnat_lt_iff _ _).symm
  have hlt1_iff : ∀ x : ℚ, φ x < 1 ↔ |x| < 1 := fun x => by
    have := hlt_iff x 1
    simpa only [map_one, abs_one] using this
  -- Step 5: Rational-power rigidity `φ 2 ^ s = 2 ^ r → φ x ^ s = |(x : F)| ^ r`.
  have hpow_rigid : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → φ 2 ^ s = (2 : F) ^ r →
      ∀ x : ℚ, φ x ^ s = |(x : F)| ^ r := by
    intro r s hr hs h2eq
    have hnat_eq : ∀ n : ℕ, φ (n : ℚ) ^ s = (n : F) ^ r := by
      intro n
      by_cases hn2 : 2 ≤ n
      · have hpos_n : 0 < (n : F) ^ r := pow_pos (Nat.cast_pos.mpr (by omega)) r
        have hpos_phi : 0 < φ (n : ℚ) ^ s := pow_pos (zero_lt_one.trans (hgt1 n hn2)) s
        have hratio_bd : ∀ m : ℕ, 1 ≤ m →
            (φ (n : ℚ) ^ s / (n : F) ^ r) ^ m ≤ (2 : F) ^ r ∧
            ((n : F) ^ r / φ (n : ℚ) ^ s) ^ m ≤ (2 : F) ^ r := by
          intro m _
          let u := (Nat.digits 2 (n ^ m)).length - 1
          have hnm0 : n ^ m ≠ 0 := pow_ne_zero m (by omega)
          have hlen_pos : 1 ≤ (Nat.digits 2 (n ^ m)).length :=
            List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hnm0)
          have hlo : 2 ^ u ≤ n ^ m := by
            have h1 := Nat.base_pow_length_digits_le 2 (n ^ m) (by decide) hnm0
            have h2 : 2 ^ (Nat.digits 2 (n ^ m)).length = 2 * 2 ^ u := by
              rw [← pow_succ', Nat.sub_add_cancel hlen_pos]
            rw [h2] at h1
            exact Nat.le_of_mul_le_mul_left h1 (by decide)
          have hhi : n ^ m < 2 ^ (u + 1) := by
            have h1 := Nat.lt_base_pow_length_digits (b := 2) (m := n ^ m) (by decide)
            rwa [Nat.sub_add_cancel hlen_pos]
          have hphi_lo : φ (2 : ℚ) ^ u ≤ φ (n : ℚ) ^ m := hpow_mono n 2 hn2 le_rfl u m hlo
          have hphi_hi : φ (n : ℚ) ^ m ≤ φ (2 : ℚ) ^ (u + 1) :=
            hpow_mono 2 n le_rfl hn2 m (u + 1) hhi.le
          have h2eq' : φ (2 : ℚ) ^ s = (2 : F) ^ r := by simpa only [Nat.cast_ofNat] using h2eq
          have hphi_lo_s : (2 : F) ^ (r * u) ≤ (φ (n : ℚ) ^ s) ^ m := by
            have h1 := pow_le_pow_left₀ (pow_nonneg (φ.nonneg _) u) hphi_lo s
            calc (2 : F) ^ (r * u) = ((2 : F) ^ r) ^ u := pow_mul (2 : F) r u
              _ = (φ (2 : ℚ) ^ s) ^ u := by rw [h2eq']
              _ = (φ (2 : ℚ) ^ u) ^ s := by rw [← pow_mul, mul_comm s u, pow_mul]
              _ ≤ (φ (n : ℚ) ^ m) ^ s := h1
              _ = (φ (n : ℚ) ^ s) ^ m := by rw [← pow_mul, mul_comm m s, pow_mul]
          have hphi_hi_s : (φ (n : ℚ) ^ s) ^ m ≤ (2 : F) ^ (r * (u + 1)) := by
            have h1 := pow_le_pow_left₀ (pow_nonneg (φ.nonneg _) m) hphi_hi s
            calc (φ (n : ℚ) ^ s) ^ m
                = (φ (n : ℚ) ^ m) ^ s := by rw [← pow_mul, mul_comm s m, pow_mul]
              _ ≤ (φ (2 : ℚ) ^ (u + 1)) ^ s := h1
              _ = (φ (2 : ℚ) ^ s) ^ (u + 1) := by rw [← pow_mul, mul_comm (u + 1) s, pow_mul]
              _ = ((2 : F) ^ r) ^ (u + 1) := by rw [h2eq']
              _ = (2 : F) ^ (r * (u + 1)) := (pow_mul (2 : F) r (u + 1)).symm
          have hn_lo_r : (2 : F) ^ (r * u) ≤ ((n : F) ^ r) ^ m := by
            have h1 : (2 : F) ^ u ≤ (n : F) ^ m := by exact_mod_cast hlo
            have h2 := pow_le_pow_left₀ (by positivity) h1 r
            calc (2 : F) ^ (r * u) = ((2 : F) ^ u) ^ r := by rw [mul_comm r u, pow_mul]
              _ ≤ ((n : F) ^ m) ^ r := h2
              _ = ((n : F) ^ r) ^ m := by rw [← pow_mul, mul_comm m r, pow_mul]
          have hn_hi_r : ((n : F) ^ r) ^ m ≤ (2 : F) ^ (r * (u + 1)) := by
            have h1 : (n : F) ^ m ≤ (2 : F) ^ (u + 1) := by exact_mod_cast hhi.le
            have h2 := pow_le_pow_left₀ (by positivity) h1 r
            calc ((n : F) ^ r) ^ m = ((n : F) ^ m) ^ r := by rw [← pow_mul, mul_comm r m, pow_mul]
              _ ≤ ((2 : F) ^ (u + 1)) ^ r := h2
              _ = (2 : F) ^ (r * (u + 1)) := by rw [← pow_mul, mul_comm (u + 1) r]
          have h2split : (2 : F) ^ (r * (u + 1)) = (2 : F) ^ r * (2 : F) ^ (r * u) := by
            rw [mul_add, mul_one, pow_add, mul_comm]
          constructor
          · rw [div_pow, div_le_iff₀ (pow_pos hpos_n m)]
            calc (φ (n : ℚ) ^ s) ^ m ≤ (2 : F) ^ (r * (u + 1)) := hphi_hi_s
              _ = (2 : F) ^ r * (2 : F) ^ (r * u) := h2split
              _ ≤ (2 : F) ^ r * ((n : F) ^ r) ^ m :=
                  mul_le_mul_of_nonneg_left hn_lo_r (by positivity)
          · rw [div_pow, div_le_iff₀ (pow_pos hpos_phi m)]
            calc ((n : F) ^ r) ^ m ≤ (2 : F) ^ (r * (u + 1)) := hn_hi_r
              _ = (2 : F) ^ r * (2 : F) ^ (r * u) := h2split
              _ ≤ (2 : F) ^ r * (φ (n : ℚ) ^ s) ^ m :=
                  mul_le_mul_of_nonneg_left hphi_lo_s (by positivity)
        have hno_gt : ∀ x y : F, 0 < x → 0 < y →
            (∀ m : ℕ, 1 ≤ m → (x / y) ^ m ≤ (2 : F) ^ r) → x ≤ y := by
          intro x y _ hy hbd
          by_contra hgt
          push Not at hgt
          set δ : F := x / y - 1
          have hδ : 0 < δ := by dsimp only [δ]; rw [sub_pos, one_lt_div hy]; exact hgt
          obtain ⟨m, hm1, hcontr⟩ := exists_pow_gt_linear hδ (A := 0) (B := (2 : F) ^ r)
            le_rfl (by positivity)
          have h1d : 1 + δ = x / y := by dsimp only [δ]; ring
          rw [h1d, zero_mul, zero_add] at hcontr
          have := hbd m hm1
          linarith
        exact le_antisymm
          (hno_gt _ _ hpos_phi hpos_n fun m hm => (hratio_bd m hm).left)
          (hno_gt _ _ hpos_n hpos_phi fun m hm => (hratio_bd m hm).right)
      · have hn01 : n = 0 ∨ n = 1 := by omega
        rcases hn01 with rfl | rfl
        · rw [Nat.cast_zero, map_zero, zero_pow (by omega), Nat.cast_zero, zero_pow (by omega)]
        · rw [Nat.cast_one, map_one, one_pow, Nat.cast_one, one_pow]
    intro x
    have hx_abs : φ x = φ |x| := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, φ.map_neg]
    have hcast_abs : |(x : F)| = (x.num.natAbs : F) / (x.den : F) := by
      have h1 : (x : F) = (x.num : F) / (x.den : F) := Rat.cast_def x
      rw [h1, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        abs_of_pos (Nat.cast_pos.mpr x.pos)]
    rw [hx_abs, rat_abs_eq_natAbs_div_den x, map_div₀, div_pow, hnat_eq x.num.natAbs,
      hnat_eq x.den, hcast_abs, div_pow]
  refine ⟨hgt1, hpow_iff, hlt1_iff, hlt_iff, hpow_rigid, fun h2 x => ?_⟩
  simpa only [pow_one] using hpow_rigid 1 1 le_rfl le_rfl (by simpa only [pow_one] using h2) x

/-- **Ostrowski's Complete Rational-Valued Absolute-Value Trichotomy (`0 Real`).** Every nontrivial
`φ : AbsoluteValue ℚ ℚ` is either ultrametric of the form `(φ p) ^ padicValRat p x` for a unique
prime `p`, or archimedean with `φ x < φ y ↔ |x| < |y|` (where any rational power law
`φ 2 ^ s = 2 ^ r` with `r, s ≥ 1` forces `φ x = |x|`); the two regimes are strictly disjoint. -/
theorem ostrowski_ratAbsVal_trichotomy (φ : AbsoluteValue ℚ ℚ) (hφ : φ.IsNontrivial) :
    ((∀ x y : ℚ, φ (x + y) ≤ max (φ x) (φ y)) ∧
      ∃! p : ℕ, p.Prime ∧ 0 < φ (p : ℚ) ∧ φ (p : ℚ) < 1 ∧
        (∀ x : ℚ, x ≠ 0 → φ x = φ (p : ℚ) ^ padicValRat p x) ∧
        (∀ x : ℚ, φ x < 1 ↔ x = 0 ∨ 0 < padicValRat p x)) ∨
    ((¬ ∀ x y : ℚ, φ (x + y) ≤ max (φ x) (φ y)) ∧
      (∀ n : ℕ, 2 ≤ n → 1 < φ (n : ℚ)) ∧
      (∀ x : ℚ, φ x < 1 ↔ |x| < 1) ∧
      (∀ x y : ℚ, φ x < φ y ↔ |x| < |y|) ∧
      (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → φ 2 ^ s = (2 : ℚ) ^ r → ∀ x : ℚ, φ x = |x|)) := by
  by_cases hbdd : ∀ n : ℕ, φ (n : ℚ) ≤ 1
  · left
    exact ⟨(ostrowski_ultrametric_iff_nat_bounded φ).mpr hbdd,
      ostrowski_nonarch_absVal_classification φ hφ hbdd⟩
  · right
    push Not at hbdd
    have hnot_ultra : ¬ ∀ x y : ℚ, φ (x + y) ≤ max (φ x) (φ y) := by
      rw [ostrowski_ultrametric_iff_nat_bounded φ]
      push Not; exact hbdd
    obtain ⟨hgt1, _, hlt1, hlt, hpow_rigid, h2rigid⟩ :=
      ostrowski_arch_absVal_place_equiv φ hbdd
    refine ⟨hnot_ultra, hgt1, hlt1, hlt, fun r s hr hs h2eq x => ?_⟩
    have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    have h2pos : 0 < φ 2 := zero_lt_one.trans (by simpa only [Nat.cast_ofNat] using hgt1 2 le_rfl)
    have h2le2 : φ 2 ≤ 2 := by simpa only [Nat.cast_ofNat] using absVal_natCast_le φ 2
    have hval := congrArg (padicValRat 2) h2eq
    rw [padicValRat.pow, padicValRat.pow] at hval
    have hv2_2 : padicValRat 2 (2 : ℚ) = 1 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        Nat.Prime.multiplicity_self, Nat.cast_one]
    rw [hv2_2, mul_one] at hval
    have hv2_pos : 0 < padicValRat 2 (φ 2) := by nlinarith
    set t : ℕ := (padicValRat 2 (φ 2)).toNat
    have ht1 : 1 ≤ t := by omega
    have hrt : r = s * t := by
      have ht_eq : (t : ℤ) = padicValRat 2 (φ 2) := Int.toNat_of_nonneg (by omega)
      rw [← ht_eq] at hval
      have : (r : ℤ) = ((s * t : ℕ) : ℤ) := by push_cast; linarith
      exact Int.ofNat.inj this
    have h2t_eq : φ 2 = (2 : ℚ) ^ t := by
      rw [hrt, pow_mul'] at h2eq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact (pow_lt_pow_left₀ hlt' h2pos.le (by omega)).ne h2eq
      · exact (pow_lt_pow_left₀ hgt' (by positivity) (by omega)).ne' h2eq
    have ht_le1 : t ≤ 1 := by
      by_contra hgt2
      have hge4 : (4 : ℚ) ≤ (2 : ℚ) ^ t := by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      linarith
    have ht_eq1 : t = 1 := by omega
    have hφ2 : φ 2 = 2 := by rw [h2t_eq, ht_eq1, pow_one]
    simpa only [Rat.cast_id] using h2rigid hφ2 x

/-! ### 2. G. Dumas's (1906) Newton Polygon Theorem, Binomials, Cyclotomics, & Schur (1930) -/

/-- G. Dumas's weighted tropical `p`-adic valuation `min_{i ∈ g.support} (n * v_p(g_i) + r * i)`
(`⊤` at `g = 0`), using Mathlib's `multiplicity p (g.coeff i).natAbs`. -/
noncomputable def tropicalNewtonVal (p n r : ℕ) (g : Polynomial ℤ) : WithTop ℕ :=
  g.support.inf (fun i => ((n * multiplicity p (g.coeff i).natAbs + r * i : ℕ) : WithTop ℕ))

/-- Smallest degree `i ∈ g.support` achieving `tropicalNewtonVal p n r g`. -/
noncomputable def tropicalNewtonMinIdx (p n r : ℕ) (g : Polynomial ℤ) : ℕ :=
  (g.support.filter (fun i =>
    ((n * multiplicity p (g.coeff i).natAbs + r * i : ℕ) : WithTop ℕ) =
      tropicalNewtonVal p n r g)).fold min g.natDegree id

/-- Largest degree `i ∈ g.support` achieving `tropicalNewtonVal p n r g`. -/
noncomputable def tropicalNewtonMaxIdx (p n r : ℕ) (g : Polynomial ℤ) : ℕ :=
  (g.support.filter (fun i =>
    ((n * multiplicity p (g.coeff i).natAbs + r * i : ℕ) : WithTop ℕ) =
      tropicalNewtonVal p n r g)).sup id

/-- Complete characterization of `tropicalNewtonVal`, `tropicalNewtonMinIdx`, and
`tropicalNewtonMaxIdx`: `tropicalNewtonVal = ⊤` iff `g = 0`, and for `g ≠ 0` the infimum is a
finite natural number achieved at `i_min` and `i_max` with every achieving index in
`[i_min, i_max]`. -/
theorem tropicalNewton_spec (p n r : ℕ) (g : Polynomial ℤ) :
    (tropicalNewtonVal p n r g = ⊤ ↔ g = 0) ∧
      (g ≠ 0 →
        let i₀ := tropicalNewtonMinIdx p n r g
        let i₁ := tropicalNewtonMaxIdx p n r g
        ∃ w : ℕ, tropicalNewtonVal p n r g = (w : WithTop ℕ) ∧
          (∀ i : ℕ, g.coeff i ≠ 0 → w ≤ n * multiplicity p (g.coeff i).natAbs + r * i) ∧
          g.coeff i₀ ≠ 0 ∧ n * multiplicity p (g.coeff i₀).natAbs + r * i₀ = w ∧
          g.coeff i₁ ≠ 0 ∧ n * multiplicity p (g.coeff i₁).natAbs + r * i₁ = w ∧
          i₀ ≤ i₁ ∧ i₁ ≤ g.natDegree ∧
          (∀ i : ℕ, g.coeff i ≠ 0 → n * multiplicity p (g.coeff i).natAbs + r * i = w →
            i₀ ≤ i ∧ i ≤ i₁)) := by
  let f : ℕ → ℕ := fun i => n * multiplicity p (g.coeff i).natAbs + r * i
  have htop : tropicalNewtonVal p n r g = ⊤ ↔ g = 0 := by
    constructor
    · intro h
      by_contra hne
      have hne_s : g.support.Nonempty := Polynomial.support_nonempty.mpr hne
      obtain ⟨i, hi⟩ := hne_s
      have hle : tropicalNewtonVal p n r g ≤ (f i : WithTop ℕ) :=
        Finset.inf_le (f := fun j => (f j : WithTop ℕ)) hi
      rw [h] at hle
      exact WithTop.top_ne_coe (top_unique hle).symm
    · rintro rfl; simp [tropicalNewtonVal]
  refine ⟨htop, fun hg => ?_⟩
  have hne_s : g.support.Nonempty := Polynomial.support_nonempty.mpr hg
  obtain ⟨k₀, hk₀s, hk₀min⟩ := Finset.exists_min_image g.support f hne_s
  have hw_eq : tropicalNewtonVal p n r g = (f k₀ : WithTop ℕ) := by
    refine le_antisymm (Finset.inf_le (f := fun j => (f j : WithTop ℕ)) hk₀s) ?_
    exact Finset.le_inf fun j hj => WithTop.coe_le_coe.mpr (hk₀min j hj)
  let S := g.support.filter (fun i => (f i : WithTop ℕ) = tropicalNewtonVal p n r g)
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀s, hw_eq.symm⟩⟩
  obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S id hS_ne
  obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S id hS_ne
  have ha_le_deg : a ≤ g.natDegree :=
    Polynomial.le_natDegree_of_mem_supp a (Finset.mem_filter.mp haS).left
  have hb_le_deg : b ≤ g.natDegree :=
    Polynomial.le_natDegree_of_mem_supp b (Finset.mem_filter.mp hbS).left
  have hmin_eq : tropicalNewtonMinIdx p n r g = a := le_antisymm
    ((Finset.fold_min_le _).mpr (Or.inr ⟨a, haS, le_rfl⟩))
    ((Finset.le_fold_min _).mpr ⟨ha_le_deg, fun i hi => hamin i hi⟩)
  have hmax_eq : tropicalNewtonMaxIdx p n r g = b := le_antisymm
    (Finset.sup_le fun i hi => hbmax i hi)
    (Finset.le_sup (f := id) hbS)
  refine ⟨f k₀, hw_eq, fun i hi => hk₀min i (Polynomial.mem_support_iff.mpr hi),
    ?_, ?_, ?_, ?_, ?_, ?_, fun i hi hfi => ?_⟩
  · rw [hmin_eq]; exact Polynomial.mem_support_iff.mp (Finset.mem_filter.mp haS).left
  · rw [hmin_eq]; exact WithTop.coe_inj.mp ((Finset.mem_filter.mp haS).right.trans hw_eq)
  · rw [hmax_eq]; exact Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hbS).left
  · rw [hmax_eq]; exact WithTop.coe_inj.mp ((Finset.mem_filter.mp hbS).right.trans hw_eq)
  · rw [hmin_eq, hmax_eq]; exact hamin b hbS
  · rw [hmax_eq]; exact hb_le_deg
  · have hiS : i ∈ S :=
      Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hi, by
        rw [hw_eq]; exact congrArg WithTop.some hfi⟩
    rw [hmin_eq, hmax_eq]
    exact ⟨hamin i hiS, hbmax i hiS⟩

private theorem multiplicity_int_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity p (a * b).natAbs = multiplicity p a.natAbs + multiplicity p b.natAbs := by
  rw [Int.natAbs_mul]
  exact multiplicity_mul (Nat.prime_iff.mp hp)
    (Nat.finiteMultiplicity_iff.mpr
      ⟨hp.ne_one, Nat.mul_pos (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb)⟩)

private theorem pow_dvd_natAbs_iff_le_multiplicity {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0)
    (k : ℕ) : ((p ^ k : ℕ) : ℤ) ∣ a ↔ k ≤ multiplicity p a.natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.ofNat_dvd_left, multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr ha)]

private theorem multiplicity_int_sum_ge {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) (m : ℕ) (hsum : ∑ x ∈ s, f x ≠ 0)
    (hle : ∀ x ∈ s, f x ≠ 0 → m ≤ multiplicity p (f x).natAbs) :
    m ≤ multiplicity p (∑ x ∈ s, f x).natAbs := by
  rw [← pow_dvd_natAbs_iff_le_multiplicity hp hsum]
  refine Finset.dvd_sum fun x hx => ?_
  by_cases hfx : f x = 0
  · rw [hfx]; exact dvd_zero _
  · exact (pow_dvd_natAbs_iff_le_multiplicity hp hfx m).mpr (hle x hx hfx)

private theorem multiplicity_int_sum_eq_unique_min {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) {x₀ : ι} (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ ≠ 0)
    (hstrict : ∀ x ∈ s, x ≠ x₀ → f x ≠ 0 →
      multiplicity p (f x₀).natAbs < multiplicity p (f x).natAbs) :
    ∑ x ∈ s, f x ≠ 0 ∧ multiplicity p (∑ x ∈ s, f x).natAbs = multiplicity p (f x₀).natAbs := by
  classical
  set m := multiplicity p (f x₀).natAbs
  have hrest_dvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ∑ x ∈ s.erase x₀, f x := by
    refine Finset.dvd_sum fun x hx => ?_
    by_cases hfx : f x = 0
    · rw [hfx]; exact dvd_zero _
    · exact (pow_dvd_natAbs_iff_le_multiplicity hp hfx (m + 1)).mpr
        (hstrict x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) hfx)
  have hx₀_ndvd : ¬ ((p ^ (m + 1) : ℕ) : ℤ) ∣ f x₀ := by
    rw [pow_dvd_natAbs_iff_le_multiplicity hp hfx₀]
    omega
  have hsplit : ∑ x ∈ s, f x = f x₀ + ∑ x ∈ s.erase x₀, f x := (Finset.add_sum_erase s f hx₀).symm
  have hsum_ndvd : ¬ ((p ^ (m + 1) : ℕ) : ℤ) ∣ ∑ x ∈ s, f x := by
    rw [hsplit]
    intro hdvd
    exact hx₀_ndvd ((dvd_add_left hrest_dvd).mp hdvd)
  have hsum_ne : ∑ x ∈ s, f x ≠ 0 := by
    intro h0; exact hsum_ndvd (h0 ▸ dvd_zero _)
  have hge : m ≤ multiplicity p (∑ x ∈ s, f x).natAbs :=
    multiplicity_int_sum_ge hp s f m hsum_ne fun x hx hfx => by
      by_cases hxx : x = x₀
      · subst hxx; exact le_rfl
      · exact (hstrict x hx hxx hfx).le
  have hlt : multiplicity p (∑ x ∈ s, f x).natAbs < m + 1 := by
    by_contra hnot
    exact hsum_ndvd ((pow_dvd_natAbs_iff_le_multiplicity hp hsum_ne (m + 1)).mpr (by omega))
  exact ⟨hsum_ne, by omega⟩

/-- **G. Dumas's (1906) Tropical Newton Valuation & Minkowski Segment-Length Additivity.** For any
prime `p`, weights `n ≥ 1` and `r`, and nonzero `g, h ∈ ℤ[X]`, `tropicalNewtonVal` is additive and
both extremal achieving indices `tropicalNewtonMinIdx` and `tropicalNewtonMaxIdx` add strictly. -/
theorem dumas_tropicalNewton_mul {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (r : ℕ)
    {g h : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0) :
    tropicalNewtonVal p n r (g * h) = tropicalNewtonVal p n r g + tropicalNewtonVal p n r h ∧
      tropicalNewtonMinIdx p n r (g * h) =
        tropicalNewtonMinIdx p n r g + tropicalNewtonMinIdx p n r h ∧
      tropicalNewtonMaxIdx p n r (g * h) =
        tropicalNewtonMaxIdx p n r g + tropicalNewtonMaxIdx p n r h := by
  obtain ⟨wg, hwg_eq, hwg_le, hg0_ne, hg0_val, hg1_ne, hg1_val, hg_le, _, hg_ext⟩ :=
    (tropicalNewton_spec p n r g).right hg
  obtain ⟨wh, hwh_eq, hwh_le, hh0_ne, hh0_val, hh1_ne, hh1_val, hh_le, _, hh_ext⟩ :=
    (tropicalNewton_spec p n r h).right hh
  set i₀ := tropicalNewtonMinIdx p n r g
  set i₁ := tropicalNewtonMaxIdx p n r g
  set j₀ := tropicalNewtonMinIdx p n r h
  set j₁ := tropicalNewtonMaxIdx p n r h
  have hgh_ne : g * h ≠ 0 := mul_ne_zero hg hh
  obtain ⟨wgh, hwgh_eq, hwgh_le, _, _, _, _, _, _, hgh_ext⟩ :=
    (tropicalNewton_spec p n r (g * h)).right hgh_ne
  -- Lower bound on every nonzero coefficient of `g * h` (and strict outside `[i₀ + j₀, i₁ + j₁]`).
  have hcoeff_ge : ∀ k : ℕ, (g * h).coeff k ≠ 0 →
      wg + wh ≤ n * multiplicity p ((g * h).coeff k).natAbs + r * k ∧
      ((k < i₀ + j₀ ∨ i₁ + j₁ < k) →
        wg + wh < n * multiplicity p ((g * h).coeff k).natAbs + r * k) := by
    intro k hk
    rw [Polynomial.coeff_mul] at hk ⊢
    have hterm_ge : ∀ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd ≠ 0 →
        wg + wh ≤ n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k ∧
        ((k < i₀ + j₀ ∨ i₁ + j₁ < k) →
          wg + wh < n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k) := by
      intro ab hab hne
      have ha_ne : g.coeff ab.fst ≠ 0 := left_ne_zero_of_mul hne
      have hb_ne : h.coeff ab.snd ≠ 0 := right_ne_zero_of_mul hne
      have hsum_ab : ab.fst + ab.snd = k := Finset.mem_antidiagonal.mp hab
      have hga := hwg_le ab.fst ha_ne
      have hhb := hwh_le ab.snd hb_ne
      have hmul_v := multiplicity_int_mul hp ha_ne hb_ne
      have hcomb : n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k =
          (n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst) +
          (n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd) := by
        rw [hmul_v, ← hsum_ab]; ring
      refine ⟨by omega, fun hout => ?_⟩
      by_contra hnot
      have heq_a : n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst = wg := by omega
      have heq_b : n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd = wh := by omega
      have ha_rng := hg_ext ab.fst ha_ne heq_a
      have hb_rng := hh_ext ab.snd hb_ne heq_b
      omega
    have hceil_bound : ∀ target : ℕ,
        (∀ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd ≠ 0 →
          target ≤ n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k) →
        target ≤ n * multiplicity p
          (∑ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k := by
      intro target htarget
      rcases le_or_gt target (r * k) with hle | hgt
      · omega
      · set q := (target - r * k + n - 1) / n
        have hnq : target - r * k ≤ n * q := by
          have hdiv := Nat.div_add_mod (target - r * k + n - 1) n
          have hmod := Nat.mod_lt (target - r * k + n - 1) (by omega : 0 < n)
          have hmul_eq : n * q + (target - r * k + n - 1) % n = target - r * k + n - 1 := by
            simpa only [q] using hdiv
          omega
        have hq_le : q ≤ multiplicity p
            (∑ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd).natAbs := by
          apply multiplicity_int_sum_ge hp _ _ q hk
          intro ab hab hne
          have hbound := htarget ab hab hne
          by_contra hlt
          have hmul : n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + n ≤ n * q := by
            have : multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + 1 ≤ q := by omega
            have := Nat.mul_le_mul_left n this
            linarith
          have hdiv := Nat.div_add_mod (target - r * k + n - 1) n
          have hmul_eq : n * q + (target - r * k + n - 1) % n = target - r * k + n - 1 := by
            simpa only [q] using hdiv
          omega
        have := Nat.mul_le_mul_left n hq_le
        omega
    exact ⟨hceil_bound (wg + wh) (fun ab hab hne => (hterm_ge ab hab hne).left),
      fun hout => hceil_bound (wg + wh + 1) (fun ab hab hne => (hterm_ge ab hab hne).right hout)⟩
  -- Helper proving strict attainment at an extremal pair `(a₀, b₀)` with `g_a₀ * h_b₀ ≠ 0`.
  have hat_ext : ∀ (a₀ b₀ : ℕ), g.coeff a₀ ≠ 0 → h.coeff b₀ ≠ 0 →
      n * multiplicity p (g.coeff a₀).natAbs + r * a₀ = wg →
      n * multiplicity p (h.coeff b₀).natAbs + r * b₀ = wh →
      (∀ ab : ℕ × ℕ, ab.fst + ab.snd = a₀ + b₀ → ab ≠ (a₀, b₀) →
        g.coeff ab.fst ≠ 0 → h.coeff ab.snd ≠ 0 →
        wg + wh < (n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst) +
          (n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd)) →
      (g * h).coeff (a₀ + b₀) ≠ 0 ∧
        n * multiplicity p ((g * h).coeff (a₀ + b₀)).natAbs + r * (a₀ + b₀) = wg + wh := by
    intro a₀ b₀ ha₀ hb₀ hval_a hval_b hstrict_pair
    rw [Polynomial.coeff_mul]
    have hmul0 : g.coeff a₀ * h.coeff b₀ ≠ 0 := mul_ne_zero ha₀ hb₀
    have huniq := multiplicity_int_sum_eq_unique_min hp (Finset.antidiagonal (a₀ + b₀))
      (fun ab => g.coeff ab.fst * h.coeff ab.snd) (x₀ := (a₀, b₀))
      (Finset.mem_antidiagonal.mpr rfl) hmul0 (fun ab hab hne hprod => by
        have ha' : g.coeff ab.fst ≠ 0 := left_ne_zero_of_mul hprod
        have hb' : h.coeff ab.snd ≠ 0 := right_ne_zero_of_mul hprod
        have hsum_ab := Finset.mem_antidiagonal.mp hab
        have hst := hstrict_pair ab hsum_ab hne ha' hb'
        have hm0 := multiplicity_int_mul hp ha₀ hb₀
        have hm1 := multiplicity_int_mul hp ha' hb'
        have hlhs : n * multiplicity p (g.coeff a₀ * h.coeff b₀).natAbs + r * (a₀ + b₀) =
            wg + wh := by rw [hm0]; linarith
        have hrhs : n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * (a₀ + b₀) =
            (n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst) +
            (n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd) := by
          rw [hm1, ← hsum_ab]; ring
        have hmul_lt : n * multiplicity p (g.coeff a₀ * h.coeff b₀).natAbs <
            n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs := by omega
        exact Nat.lt_of_mul_lt_mul_left hmul_lt)
    refine ⟨huniq.left, ?_⟩
    rw [huniq.right, multiplicity_int_mul hp ha₀ hb₀]
    linarith
  have hmin_att := hat_ext i₀ j₀ hg0_ne hh0_ne hg0_val hh0_val (fun ab hsum hne ha' hb' => by
    have hga := hwg_le ab.fst ha'
    have hhb := hwh_le ab.snd hb'
    by_contra hnot
    have heq_a : n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst = wg := by omega
    have heq_b : n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd = wh := by omega
    have ha_ge := (hg_ext ab.fst ha' heq_a).left
    have hb_ge := (hh_ext ab.snd hb' heq_b).left
    exact hne (Prod.ext (by omega) (by omega)))
  have hmax_att := hat_ext i₁ j₁ hg1_ne hh1_ne hg1_val hh1_val (fun ab hsum hne ha' hb' => by
    have hga := hwg_le ab.fst ha'
    have hhb := hwh_le ab.snd hb'
    by_contra hnot
    have heq_a : n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst = wg := by omega
    have heq_b : n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd = wh := by omega
    have ha_le := (hg_ext ab.fst ha' heq_a).right
    have hb_le := (hh_ext ab.snd hb' heq_b).right
    exact hne (Prod.ext (by omega) (by omega)))
  have hwgh_val : wgh = wg + wh := by
    have hle1 : wgh ≤ wg + wh := hmin_att.right ▸ hwgh_le (i₀ + j₀) hmin_att.left
    obtain ⟨_, _, _, h0ne, h0val, _, _, _, _, _⟩ := (tropicalNewton_spec p n r (g * h)).right hgh_ne
    have hle2 : wg + wh ≤ wgh := by
      have h := (hcoeff_ge (tropicalNewtonMinIdx p n r (g * h)) h0ne).left
      have heq : wgh = _ := WithTop.coe_inj.mp (hwgh_eq.symm.trans (by assumption))
      omega
    omega
  have hgh_min_rng := hgh_ext (i₀ + j₀) hmin_att.left (hmin_att.right.trans hwgh_val.symm)
  have hgh_max_rng := hgh_ext (i₁ + j₁) hmax_att.left (hmax_att.right.trans hwgh_val.symm)
  obtain ⟨w', hw'eq, _, hgh0_ne, hgh0_val, hgh1_ne, hgh1_val, _, _, _⟩ :=
    (tropicalNewton_spec p n r (g * h)).right hgh_ne
  have hw'w : w' = wg + wh := (WithTop.coe_inj.mp (hw'eq.symm.trans hwgh_eq)).trans hwgh_val
  have hmin_ge : i₀ + j₀ ≤ tropicalNewtonMinIdx p n r (g * h) := by
    by_contra hlt
    have := (hcoeff_ge _ hgh0_ne).right (Or.inl (by omega))
    omega
  have hmax_le : tropicalNewtonMaxIdx p n r (g * h) ≤ i₁ + j₁ := by
    by_contra hgt
    have := (hcoeff_ge _ hgh1_ne).right (Or.inr (by omega))
    omega
  refine ⟨?_, le_antisymm hgh_min_rng.left hmin_ge, le_antisymm hmax_le hgh_max_rng.right⟩
  rw [hwgh_eq, hwg_eq, hwh_eq, hwgh_val]
  rfl

/-- **G. Dumas's (1906) Single-Segment Coprime-Slope Newton Polygon Theorem over `ℤ`.** If
`f ∈ ℤ[X]` is primitive of degree `n ≥ 1`, `p ∤ f.leadingCoeff`, `r = v_p(f(0)) ≥ 1`,
`Nat.Coprime n r`, and every nonzero `f.coeff i` (`i < n`) lies on or above the Newton segment
`(0, r) — (n, 0)`, then `f` is irreducible in `ℤ[X]`. -/
theorem dumas_newton_polygon_irreducible_int {p : ℕ} (hp : p.Prime) {f : Polynomial ℤ}
    (hprim : f.IsPrimitive) (hdeg : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hc0 : f.coeff 0 ≠ 0) (hr : 1 ≤ multiplicity p (f.coeff 0).natAbs)
    (hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs)
    (hcop : Nat.Coprime f.natDegree (multiplicity p (f.coeff 0).natAbs)) :
    Irreducible f := by
  set n := f.natDegree
  set r := multiplicity p (f.coeff 0).natAbs
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hc0
  have hlc_val : multiplicity p (f.coeff n).natAbs = 0 := by
    refine multiplicity_eq_zero_of_not_dvd fun hdvd => hlc ?_
    exact Int.ofNat_dvd_left.mpr hdvd
  have hlc_ne : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hf_spec : tropicalNewtonVal p n r f = ((n * r : ℕ) : WithTop ℕ) ∧
      tropicalNewtonMinIdx p n r f = 0 ∧ tropicalNewtonMaxIdx p n r f = n := by
    obtain ⟨w, hweq, hwle, hf0_ne, hf0_val, hf1_ne, hf1_val, _, hle_n, hfext⟩ :=
      (tropicalNewton_spec p n r f).right hf_ne
    have hval0 : n * multiplicity p (f.coeff 0).natAbs + r * 0 = n * r := by simp [r]
    have hvaln : n * multiplicity p (f.coeff n).natAbs + r * n = n * r := by
      rw [hlc_val, mul_zero, zero_add, mul_comm]
    have hall_ge : ∀ i : ℕ, f.coeff i ≠ 0 →
        n * r ≤ n * multiplicity p (f.coeff i).natAbs + r * i := by
      intro i hi
      have hi_le : i ≤ n := Polynomial.le_natDegree_of_ne_zero hi
      rcases hi_le.eq_or_lt with rfl | hlt
      · omega
      · have h1 := hline i hlt hi
        have hsub : r * (n - i) + r * i = n * r := by
          rw [← mul_add, Nat.sub_add_cancel hlt.le, mul_comm]
        omega
    have hw_eq : w = n * r := le_antisymm (hval0 ▸ hwle 0 hc0) (hf0_val ▸ hall_ge _ hf0_ne)
    have h0_ext := hfext 0 hc0 (hval0.trans hw_eq.symm)
    have hn_ext := hfext n hlc_ne (hvaln.trans hw_eq.symm)
    exact ⟨hweq.trans (congrArg WithTop.some hw_eq), Nat.eq_zero_of_le_zero h0_ext.left,
      le_antisymm hle_n hn_ext.right⟩
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf_ne)
    have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf_ne)
    obtain ⟨_, hmin_add, hmax_add⟩ := dumas_tropicalNewton_mul hp hdeg r hg_ne hh_ne
    rw [← hgh, hf_spec.right.left] at hmin_add
    rw [← hgh, hf_spec.right.right] at hmax_add
    have hg_min0 : tropicalNewtonMinIdx p n r g = 0 := by omega
    set d := tropicalNewtonMaxIdx p n r g
    obtain ⟨wg, _, _, hg0_ne, hg0_val, hgd_ne, hgd_val, _, hd_le_g, _⟩ :=
      (tropicalNewton_spec p n r g).right hg_ne
    obtain ⟨_, _, _, _, _, _, _, _, hh_max_le, _⟩ := (tropicalNewton_spec p n r h).right hh_ne
    rw [hg_min0, mul_zero, add_zero] at hg0_val
    have hrd_eq : r * d =
        n * (multiplicity p (g.coeff 0).natAbs - multiplicity p (g.coeff d).natAbs) := by
      have hval_eq : n * multiplicity p (g.coeff d).natAbs + r * d =
          n * multiplicity p (g.coeff 0).natAbs := by
        dsimp only [d]
        exact hgd_val.trans hg0_val.symm
      have hge : multiplicity p (g.coeff d).natAbs ≤ multiplicity p (g.coeff 0).natAbs := by
        by_contra hlt
        have : n * multiplicity p (g.coeff 0).natAbs < n * multiplicity p (g.coeff d).natAbs :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    have hn_dvd_d : n ∣ d := hcop.dvd_of_dvd_mul_left ⟨_, hrd_eq⟩
    have hd_le_n : d ≤ n := by omega
    have hdeg_add : f.natDegree = g.natDegree + h.natDegree := by
      rw [hgh]; exact Polynomial.natDegree_mul hg_ne hh_ne
    have hunit_of_deg0 : ∀ {u : Polynomial ℤ}, u ∣ f → u.natDegree = 0 → IsUnit u := by
      intro u hu_dvd hu_deg0
      have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
      exact hu_eq ▸ Polynomial.isUnit_C.mpr (hprim (u.coeff 0) (hu_eq ▸ hu_dvd))
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hh_deg : h.natDegree = n := by omega
      exact Or.inl (hunit_of_deg0 ⟨h, hgh⟩ (by omega))
    · have hd_eq_n : d = n := le_antisymm hd_le_n (Nat.le_of_dvd hdpos hn_dvd_d)
      have hg_deg : g.natDegree = n := by omega
      exact Or.inr (hunit_of_deg0 ⟨g, mul_comm g h ▸ hgh⟩ (by omega))

/-- **G. Dumas's (1906) Single-Segment Coprime-Slope Newton Polygon Theorem over `ℚ`.** Drops
primitivity by passing to `f.primPart` and Gauss's lemma. -/
theorem dumas_newton_polygon_irreducible_rat {p : ℕ} (hp : p.Prime) {f : Polynomial ℤ}
    (hdeg : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hc0 : f.coeff 0 ≠ 0)
    (hr : 1 ≤ multiplicity p (f.coeff 0).natAbs)
    (hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs)
    (hcop : Nat.Coprime f.natDegree (multiplicity p (f.coeff 0).natAbs)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp at hc0
  have hfac : f = Polynomial.C f.content * f.primPart := f.eq_C_content_mul_primPart
  have hcont_ne : f.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hf_ne
  have hcont_ndvd : ¬ (p : ℤ) ∣ f.content := fun hdvd =>
    hlc (hdvd.trans (Polynomial.content_dvd_coeff f.natDegree))
  have hcont_v0 : multiplicity p f.content.natAbs = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun h => hcont_ndvd (Int.ofNat_dvd_left.mpr h))
  have hcoeff_eq : ∀ i : ℕ, f.coeff i = f.content * f.primPart.coeff i := fun i => by
    conv_lhs => rw [hfac]
    rw [Polynomial.coeff_C_mul]
  have hval_eq : ∀ i : ℕ, f.primPart.coeff i ≠ 0 →
      multiplicity p (f.primPart.coeff i).natAbs =
        multiplicity p (f.coeff i).natAbs := fun i hi => by
    rw [hcoeff_eq i, multiplicity_int_mul hp hcont_ne hi, hcont_v0, zero_add]
  have hdeg_eq : f.primPart.natDegree = f.natDegree := f.natDegree_primPart
  have hc0_p : f.primPart.coeff 0 ≠ 0 := fun h => hc0 (by rw [hcoeff_eq 0, h, mul_zero])
  have hlc_p : ¬ (p : ℤ) ∣ f.primPart.leadingCoeff := fun h => by
    apply hlc
    change (p : ℤ) ∣ f.coeff f.natDegree
    rw [hcoeff_eq f.natDegree]
    exact dvd_mul_of_dvd_right (hdeg_eq ▸ h) f.content
  have hirr_int : Irreducible f.primPart :=
    dumas_newton_polygon_irreducible_int hp f.isPrimitive_primPart (hdeg_eq.symm ▸ hdeg) hlc_p
      hc0_p (by rwa [hval_eq 0 hc0_p])
      (fun i hi hci => by
        rw [hdeg_eq, hval_eq 0 hc0_p, hval_eq i hci]
        exact hline i (hdeg_eq ▸ hi) (by rw [hcoeff_eq i]; exact mul_ne_zero hcont_ne hci))
      (by rwa [hdeg_eq, hval_eq 0 hc0_p])
  have hirr_rat : Irreducible (f.primPart.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp
      hirr_int
  have hmap_eq : f.map (Int.castRingHom ℚ) =
      Polynomial.C (f.content : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
  have hu : IsUnit (Polynomial.C (f.content : ℚ)) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (Int.cast_ne_zero.mpr hcont_ne))
  rw [hmap_eq]
  exact Associated.irreducible ⟨hu.unit, mul_comm _ _⟩ hirr_rat

/-- **Sophie Germain Sharpness of `Nat.Coprime n r` in Dumas's Theorem.** `X ^ 4 + 4` satisfies
every hypothesis of Dumas's theorem at `p = 2` (`n = 4, r = 2`) except `Nat.Coprime 4 2`, yet
factors as `(X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)` and is reducible over both `ℤ` and `ℚ`. -/
theorem sophie_germain_dumas_coprime_sharp :
    let f : Polynomial ℤ := Polynomial.X ^ 4 + 4
    f = (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ∧
      ¬ Irreducible f ∧ ¬ Irreducible (f.map (Int.castRingHom ℚ)) := by
  let f : Polynomial ℤ := Polynomial.X ^ 4 + 4
  let g₁ : Polynomial ℤ := Polynomial.X ^ 2 - 2 * Polynomial.X + 2
  let g₂ : Polynomial ℤ := Polynomial.X ^ 2 + 2 * Polynomial.X + 2
  have hfac : f = g₁ * g₂ := by dsimp only [f, g₁, g₂]; ring
  have h2x_lt : (2 * Polynomial.X : Polynomial ℤ).natDegree <
      (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have : (2 * Polynomial.X : Polynomial ℤ) = Polynomial.C 2 * Polynomial.X := by simp
    rw [this, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
    decide
  have hg₁_deg : g₁.natDegree = 2 := by
    have h1 : (2 : Polynomial ℤ).natDegree <
        (Polynomial.X ^ 2 - 2 * Polynomial.X : Polynomial ℤ).natDegree := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2x_lt, Polynomial.natDegree_X_pow]
      have : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
      rw [this, Polynomial.natDegree_C]
      decide
    dsimp only [g₁]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2x_lt, Polynomial.natDegree_X_pow]
  have hg₂_deg : g₂.natDegree = 2 := by
    have h2 : (2 * Polynomial.X + 2 : Polynomial ℤ).natDegree <
        (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h2x : (2 * Polynomial.X : Polynomial ℤ) = Polynomial.C 2 * Polynomial.X := by simp
      have h2x_deg : (2 * Polynomial.X : Polynomial ℤ).natDegree = 1 := by
        rw [h2x, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
      have h3 : (2 : Polynomial ℤ).natDegree < (2 * Polynomial.X : Polynomial ℤ).natDegree := by
        rw [h2x_deg, show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.natDegree_C]
        decide
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h3, h2x_deg]
      decide
    have hassoc : g₂ = Polynomial.X ^ 2 + (2 * Polynomial.X + 2) := by dsimp only [g₂]; ring
    rw [hassoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, Polynomial.natDegree_X_pow]
  refine ⟨hfac, fun hirr => ?_, fun hirr => ?_⟩
  · rcases hirr.isUnit_or_isUnit hfac with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit h2; omega
  · have hfac_q : f.map (Int.castRingHom ℚ) =
        g₁.map (Int.castRingHom ℚ) * g₂.map (Int.castRingHom ℚ) := by
      rw [hfac, Polynomial.map_mul]
    have hg₁_q : (g₁.map (Int.castRingHom ℚ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hg₁_deg]
    have hg₂_q : (g₂.map (Int.castRingHom ℚ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hg₂_deg]
    rcases hirr.isUnit_or_isUnit hfac_q with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit h2; omega

/-- **G. Eisenstein's (1850) Criterion Derived from Dumas's Newton Polygon Theorem.** -/
theorem eisenstein_irreducible_of_dumas {p : ℕ} (hp : p.Prime) {f : Polynomial ℤ}
    (hdeg : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hmid : ∀ i : ℕ, i < f.natDegree → (p : ℤ) ∣ f.coeff i)
    (hc0 : ¬ ((p ^ 2 : ℕ) : ℤ) ∣ f.coeff 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) ∧ (f.IsPrimitive → Irreducible f) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc0_ne : f.coeff 0 ≠ 0 := fun h0 => hc0 (h0 ▸ dvd_zero _)
  have hc0_dvd : (p : ℤ) ∣ f.coeff 0 := hmid 0 hdeg
  have hv0_ge1 : 1 ≤ multiplicity p (f.coeff 0).natAbs :=
    one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hc0_ne) (Int.ofNat_dvd_left.mp hc0_dvd)
  have hv0_lt2 : multiplicity p (f.coeff 0).natAbs < 2 := by
    by_contra hge
    have h2 : 2 ≤ multiplicity p (f.coeff 0).natAbs := by omega
    exact hc0 ((pow_dvd_natAbs_iff_le_multiplicity hp hc0_ne 2).mpr h2)
  have hv0 : multiplicity p (f.coeff 0).natAbs = 1 := by omega
  have hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs := by
    intro i hi hci
    rw [hv0, one_mul]
    have hv_ge1 : 1 ≤ multiplicity p (f.coeff i).natAbs :=
      one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hci) (Int.ofNat_dvd_left.mp (hmid i hi))
    have h1 : f.natDegree ≤ f.natDegree * multiplicity p (f.coeff i).natAbs :=
      Nat.le_mul_of_pos_right _ hv_ge1
    omega
  have hcop : Nat.Coprime f.natDegree (multiplicity p (f.coeff 0).natAbs) := by
    rw [hv0]; exact Nat.coprime_one_right _
  exact ⟨dumas_newton_polygon_irreducible_rat hp hdeg hlc hc0_ne (by omega) hline hcop,
    fun hprim => dumas_newton_polygon_irreducible_int hp hprim hdeg hlc hc0_ne (by omega) hline
      hcop⟩

/-- **Königsberger–Dumas Binomial Irreducibility.** `X ^ n + C (c * p ^ r)` is irreducible in
`ℤ[X]` and `ℚ[X]` whenever `p` is prime, `1 ≤ n`, `1 ≤ r`, `¬ (p : ℤ) ∣ c`, and
`Nat.Coprime n r`. -/
theorem binomial_prime_pow_irreducible {p n r : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (hcop : Nat.Coprime n r) :
    let f : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C (c * ((p ^ r : ℕ) : ℤ))
    Irreducible f ∧ Irreducible (f.map (Int.castRingHom ℚ)) := by
  let f : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C (c * ((p ^ r : ℕ) : ℤ))
  have hdeg_C : (Polynomial.C (c * ((p ^ r : ℕ) : ℤ))).natDegree <
      (Polynomial.X ^ n : Polynomial ℤ).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    exact hn
  have hmon : f.Monic := by
    dsimp only [f]
    exact (Polynomial.monic_X_pow n).add_of_left
      (by
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr hn))
  have hdeg : f.natDegree = n := by
    dsimp only [f]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_C, Polynomial.natDegree_X_pow]
  have hc_ne : c ≠ 0 := fun h => hc (h ▸ dvd_zero _)
  have hc0_eq : f.coeff 0 = c * ((p ^ r : ℕ) : ℤ) := by
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_add,
      Polynomial.coeff_C_zero]
  have hc0_ne : f.coeff 0 ≠ 0 := by
    rw [hc0_eq]
    exact mul_ne_zero hc_ne (Int.natCast_ne_zero.mpr (pow_ne_zero r hp.ne_zero))
  have hv0 : multiplicity p (f.coeff 0).natAbs = r := by
    rw [hc0_eq, multiplicity_int_mul hp hc_ne (Int.natCast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)),
      multiplicity_eq_zero_of_not_dvd (fun h => hc (Int.ofNat_dvd_left.mpr h)), zero_add,
      Int.natAbs_natCast, multiplicity_pow_self hp.ne_zero hp.prime.not_isUnit r]
  have hlc : ¬ (p : ℤ) ∣ f.leadingCoeff := by
    rw [hmon.leadingCoeff]; exact fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)
  have hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs := by
    intro i hi hci
    cases i with
    | zero => rw [Nat.sub_zero, mul_comm]
    | succ i' =>
      exfalso
      apply hci
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega),
        Polynomial.coeff_C_succ, add_zero]
  have hirr_int : Irreducible f :=
    dumas_newton_polygon_irreducible_int hp hmon.isPrimitive (hdeg.symm ▸ hn) hlc hc0_ne
      (hv0.symm ▸ hr) hline (by rw [hdeg, hv0]; exact hcop)
  exact ⟨hirr_int,
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirr_int⟩

/-- Prime-power cyclotomic polynomial `Φ_{p^k}(X) = ∑_{j=0}^{p-1} X ^ (j * p ^ (k - 1)) ∈ ℤ[X]`,
defined strictly without `Real` or `Complex`. -/
@[expose] noncomputable def primePowCyclotomic (p k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range p, Polynomial.X ^ (j * p ^ (k - 1))

/-- **Irreducibility of All Prime-Power Cyclotomic Polynomials `Φ_{p^k}(X)` (`k ≥ 1`,
`0 Real`).** -/
theorem primePowCyclotomic_spec_and_irreducible {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (Polynomial.X ^ (p ^ (k - 1)) - 1) * primePowCyclotomic p k = Polynomial.X ^ (p ^ k) - 1 ∧
      (primePowCyclotomic p k).natDegree = (p - 1) * p ^ (k - 1) ∧
      Irreducible (primePowCyclotomic p k) ∧
      Irreducible ((primePowCyclotomic p k).map (Int.castRingHom ℚ)) := by
  set m := p ^ (k - 1)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ hp.pos
  have hpk : p ^ k = p * m := by
    cases k with
    | zero => omega
    | succ k' => simp [m, pow_succ']
  have hgeom : (Polynomial.X ^ m - 1) * primePowCyclotomic p k = Polynomial.X ^ (p ^ k) - 1 := by
    unfold primePowCyclotomic
    have hmul_pow : ∀ j : ℕ, (Polynomial.X ^ m : Polynomial ℤ) ^ j = Polynomial.X ^ (j * m) :=
      fun j => by rw [← pow_mul, mul_comm]
    have hsum_eq : ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * m) =
        ∑ j ∈ Finset.range p, (Polynomial.X ^ m : Polynomial ℤ) ^ j :=
      Finset.sum_congr rfl fun j _ => (hmul_pow j).symm
    have hmul_geom := geom_sum_mul (Polynomial.X ^ m : Polynomial ℤ) p
    rw [hsum_eq, mul_comm, hmul_geom, ← pow_mul, mul_comm m p, ← hpk]
  have hmon : (primePowCyclotomic p k).Monic ∧
      (primePowCyclotomic p k).natDegree = (p - 1) * m := by
    have hp1 : 1 ≤ p := hp.one_le
    have hsplit_cyc : primePowCyclotomic p k =
        ∑ j ∈ Finset.range (p - 1), (Polynomial.X : Polynomial ℤ) ^ (j * m) +
          (Polynomial.X : Polynomial ℤ) ^ ((p - 1) * m) := by
      unfold primePowCyclotomic
      rw [← Finset.sum_range_succ (fun j => (Polynomial.X : Polynomial ℤ) ^ (j * m)) (p - 1),
        Nat.sub_add_cancel hp1]
    rw [hsplit_cyc]
    have hlt_deg : (∑ j ∈ Finset.range (p - 1), (Polynomial.X : Polynomial ℤ) ^ (j * m)).degree <
        ((Polynomial.X : Polynomial ℤ) ^ ((p - 1) * m)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j hj
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj) hm_pos)
    have hmon_top : ((Polynomial.X : Polynomial ℤ) ^ ((p - 1) * m)).Monic :=
      Polynomial.monic_X_pow _
    have hmon_sum : (∑ j ∈ Finset.range (p - 1), (Polynomial.X : Polynomial ℤ) ^ (j * m) +
        (Polynomial.X : Polynomial ℤ) ^ ((p - 1) * m)).Monic := hmon_top.add_of_right hlt_deg
    have hdeg_sum : (∑ j ∈ Finset.range (p - 1), (Polynomial.X : Polynomial ℤ) ^ (j * m) +
        (Polynomial.X : Polynomial ℤ) ^ ((p - 1) * m)).natDegree = (p - 1) * m := by
      have hlt_nat :
          (∑ j ∈ Finset.range (p - 1), (Polynomial.X : Polynomial ℤ) ^ (j * m)).natDegree <
            ((Polynomial.X : Polynomial ℤ) ^ ((p - 1) * m)).natDegree := by
        rcases eq_or_ne
            (∑ j ∈ Finset.range (p - 1), (Polynomial.X : Polynomial ℤ) ^ (j * m)) 0 with h0 | hne
        · rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]
          exact Nat.mul_pos (by have := hp.two_le; omega) hm_pos
        · exact Polynomial.natDegree_lt_natDegree hne hlt_deg
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_nat, Polynomial.natDegree_X_pow]
    exact ⟨hmon_sum, hdeg_sum⟩
  -- Shift by `X + 1`: `g = Φ_{p^k}(X + 1)` is Eisenstein at `p`!
  let g : Polynomial ℤ := (primePowCyclotomic p k).comp (Polynomial.X + 1)
  have hshift_mon : (Polynomial.X + 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_add_C 1
  have hshift_deg : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 :=
    Polynomial.natDegree_X_add_C 1
  have hg_mon : g.Monic := hmon.left.comp hshift_mon (by rw [hshift_deg]; exact one_ne_zero)
  have hg_deg : g.natDegree = (p - 1) * m := by
    rw [Polynomial.natDegree_comp, hmon.right, hshift_deg, mul_one]
  have hg_deg_pos : 1 ≤ g.natDegree := by
    rw [hg_deg]
    exact Nat.mul_pos (by have := hp.two_le; omega) hm_pos
  have hg_c0 : g.coeff 0 = (p : ℤ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, zero_add]
    unfold primePowCyclotomic
    have heval_sum : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℤ,
        (∑ j ∈ s, f j).eval 1 = ∑ j ∈ s, (f j).eval 1 := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.eval_add, ih]
    rw [heval_sum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  have : Fact p.Prime := ⟨hp⟩
  have hg_dvd : ∀ i : ℕ, i < g.natDegree → (p : ℤ) ∣ g.coeff i := by
    let φ := Int.castRingHom (ZMod p)
    have hmap_zero : ∀ i : ℕ, i < g.natDegree → (g.map φ).coeff i = 0 := by
      have hgeom_shift : ((Polynomial.X + 1) ^ m - 1) * g = (Polynomial.X + 1) ^ (p ^ k) - 1 := by
        have h := congrArg (fun q : Polynomial ℤ => q.comp (Polynomial.X + 1)) hgeom
        simpa only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
          Polynomial.X_comp, Polynomial.one_comp, g] using h
      have hmap_eq := congrArg (Polynomial.map φ) hgeom_shift
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_one] at hmap_eq
      have hfrob_m : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ m = Polynomial.X ^ m + 1 := by
        dsimp only [m]
        rw [add_pow_char_pow, one_pow]
      have hfrob_pk : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ k) =
          Polynomial.X ^ (p ^ k) + 1 := by
        rw [add_pow_char_pow, one_pow]
      rw [hfrob_m, hfrob_pk, add_sub_cancel_right, add_sub_cancel_right] at hmap_eq
      have hX_split : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ k) =
          Polynomial.X ^ m * Polynomial.X ^ ((p - 1) * m) := by
        rw [← pow_add]
        congr 1
        have hp1 : 1 ≤ p := hp.one_le
        calc p ^ k = p * m := hpk
          _ = (1 + (p - 1)) * m := by rw [Nat.add_sub_cancel' hp1]
          _ = m + (p - 1) * m := by ring
      rw [hX_split] at hmap_eq
      have hXm_ne : (Polynomial.X : Polynomial (ZMod p)) ^ m ≠ 0 :=
        pow_ne_zero m Polynomial.X_ne_zero
      have hg_map : g.map φ = Polynomial.X ^ ((p - 1) * m) := mul_left_cancel₀ hXm_ne hmap_eq
      intro i hi
      rw [hg_map, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    intro i hi
    have h0 : (g.coeff i : ZMod p) = 0 := by
      have hm := hmap_zero i hi
      rwa [Polynomial.coeff_map, Int.coe_castRingHom] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff i) p).mp h0
  have hg_c0_ne : g.coeff 0 ≠ 0 := by rw [hg_c0]; exact Int.natCast_ne_zero.mpr hp.ne_zero
  have hg_v0 : multiplicity p (g.coeff 0).natAbs = 1 := by
    rw [hg_c0, Int.natAbs_natCast, Nat.Prime.multiplicity_self]
  have hg_lc : ¬ (p : ℤ) ∣ g.leadingCoeff := by
    rw [hg_mon.leadingCoeff]; exact fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)
  have hg_irr : Irreducible g :=
    dumas_newton_polygon_irreducible_int hp hg_mon.isPrimitive hg_deg_pos hg_lc hg_c0_ne
      (by rw [hg_v0])
      (fun i hi hci => by
        rw [hg_v0, one_mul]
        have hv_ge1 : 1 ≤ multiplicity p (g.coeff i).natAbs :=
          one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hci)
            (Int.ofNat_dvd_left.mp (hg_dvd i hi))
        have h1 : g.natDegree ≤ g.natDegree * multiplicity p (g.coeff i).natAbs :=
          Nat.le_mul_of_pos_right _ hv_ge1
        omega)
      (by rw [hg_v0]; exact Nat.coprime_one_right _)
  -- Transport irreducibility back along the ring automorphism `f ↦ f.comp (X + 1)`.
  have hshift_back : g.comp (Polynomial.X - 1) = primePowCyclotomic p k := by
    dsimp only [g]
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      sub_add_cancel, Polynomial.comp_X]
  have hphi_irr : Irreducible (primePowCyclotomic p k) := by
    refine ⟨fun hu => hg_irr.not_isUnit ?_, fun a b hab => ?_⟩
    · rcases hu with ⟨u, hu⟩
      refine isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : Polynomial ℤ).comp (Polynomial.X + 1), ?_⟩
      dsimp only [g]
      rw [← Polynomial.mul_comp, ← hu, Units.mul_inv, Polynomial.one_comp]
    · have hunit_back : ∀ {u : Polynomial ℤ}, IsUnit (u.comp (Polynomial.X + 1)) → IsUnit u := by
        intro u hu
        rcases isUnit_iff_exists_inv.mp hu with ⟨c, hc⟩
        refine isUnit_iff_exists_inv.mpr ⟨c.comp (Polynomial.X - 1), ?_⟩
        have h1 := congrArg (fun q : Polynomial ℤ => q.comp (Polynomial.X - 1)) hc
        simpa only [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X] using h1
      have hcomp : g = a.comp (Polynomial.X + 1) * b.comp (Polynomial.X + 1) := by
        dsimp only [g]; rw [hab, Polynomial.mul_comp]
      exact (hg_irr.isUnit_or_isUnit hcomp).imp hunit_back hunit_back
  exact ⟨hgeom, hmon.right, hphi_irr,
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.left.isPrimitive).mp
      hphi_irr⟩

/-- Scaled degree-`n` truncated exponential polynomial
`E_n(X) = ∑_{j=0}^n (n! / j!) X ^ j ∈ ℤ[X]`. -/
@[expose] noncomputable def scaledTruncExpPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.factorial / j.factorial : ℕ) : ℤ) * Polynomial.X ^ j

/-- **I. Schur's (1930) Prime-Power Truncated Exponential Irreducibility Theorem (`0 Real`).**
For every prime `p` and every `m : ℕ` (including `m = 0`), both the monic integer polynomial
`scaledTruncExpPoly (p ^ m)` (in `ℤ[X]` and `ℚ[X]`) and the truncated exponential series
`∑_{j=0}^{p^m} (j!)⁻¹ X ^ j` (in `ℚ[X]`) are irreducible. -/
theorem schur_primePow_truncExp_irreducible {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Irreducible (scaledTruncExpPoly (p ^ m)) ∧
      Irreducible ((scaledTruncExpPoly (p ^ m)).map (Int.castRingHom ℚ)) ∧
      Irreducible (∑ j ∈ Finset.range (p ^ m + 1),
        Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j) := by
  set n := p ^ m
  have hcoeff : ∀ i : ℕ, (scaledTruncExpPoly n).coeff i =
      if i ≤ n then ((n.factorial / i.factorial : ℕ) : ℤ) else 0 := by
    intro i
    unfold scaledTruncExpPoly
    have hsum_coeff : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℤ,
        (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
    rw [hsum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hi : i ≤ n
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; rw [ite_eq_right hbi.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hi, Finset.sum_eq_zero]
      intro b hb
      have hbn := Finset.mem_range.mp hb
      rw [ite_eq_right (by omega)]
  have hdeg : (scaledTruncExpPoly n).natDegree = n := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [hcoeff i, ite_eq_right (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hcoeff n, ite_eq_left le_rfl, Nat.div_self (Nat.factorial_pos n)]
      exact one_ne_zero
  have hmon : (scaledTruncExpPoly n).Monic := by
    change (scaledTruncExpPoly n).coeff (scaledTruncExpPoly n).natDegree = 1
    rw [hdeg, hcoeff n, ite_eq_left le_rfl, Nat.div_self (Nat.factorial_pos n), Nat.cast_one]
  have hirr_int : Irreducible (scaledTruncExpPoly n) := by
    cases m with
    | zero =>
      have hn1 : n = 1 := pow_zero p
      have heq : scaledTruncExpPoly n = Polynomial.X + Polynomial.C 1 := by
        ext i
        rw [hcoeff i, hn1, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
        rcases i with _ | _ | i'
        · simp
        · simp
        · simp
      rw [heq]
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_add_C] at h0
        exact one_ne_zero h0
      · have hx1_ne : (Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ≠ 0 :=
          (Polynomial.monic_X_add_C 1).ne_zero
        have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hx1_ne)
        have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hx1_ne)
        have hdeg_add : 1 = a.natDegree + b.natDegree := by
          have := congrArg Polynomial.natDegree hab
          rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_mul ha_ne hb_ne] at this
          exact this
        have hlc_mul : 1 = a.leadingCoeff * b.leadingCoeff := by
          have := congrArg Polynomial.leadingCoeff hab
          rw [(Polynomial.monic_X_add_C 1).leadingCoeff, Polynomial.leadingCoeff_mul] at this
          exact this
        rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha0 | hb0
        · left
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff,
            by simpa only [Polynomial.leadingCoeff, ha0] using hlc_mul.symm⟩)
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff,
            by rw [mul_comm]; simpa only [Polynomial.leadingCoeff, hb0] using hlc_mul.symm⟩)
    | succ m' =>
      have : Fact p.Prime := ⟨hp⟩
      have hleg_n : (p - 1) * multiplicity p n.factorial = n - 1 := by
        have h1 := hp.sub_one_mul_multiplicity_factorial (n := n)
        have hdig : (Nat.digits p n).sum = 1 := by
          dsimp only [n]
          have haux : ∀ k : ℕ, (Nat.digits p (p ^ k)).sum = 1 := by
            intro k
            induction k with
            | zero => simp [Nat.digits_of_lt p 1 one_ne_zero hp.one_lt]
            | succ k ih =>
              rw [pow_succ', Nat.digits_base_mul hp.one_lt (pow_pos hp.pos k),
                List.sum_cons, zero_add, ih]
          exact haux (m' + 1)
        rw [hdig] at h1
        exact h1
      set r := multiplicity p n.factorial
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hn_ge2 : 2 ≤ n := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (m' + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, mul_zero] at hleg_n
        omega
      have hcop_pr : Nat.Coprime p r := by
        have hmod : p ∣ n := dvd_pow_self p (Nat.succ_ne_zero m')
        have h1 : (p - 1) * r + 1 = n := by omega
        refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hdvd1 : p ∣ 1 := by
          have h2 : p ∣ (p - 1) * r := dvd_mul_of_dvd_right hdvd (p - 1)
          exact (Nat.dvd_add_right h2).mp (h1.symm ▸ hmod)
        exact hp.not_dvd_one hdvd1
      have hcop_nr : Nat.Coprime n r := hcop_pr.pow_left (m' + 1)
      have hc0_eq : (scaledTruncExpPoly n).coeff 0 = (n.factorial : ℤ) := by
        rw [hcoeff 0, ite_eq_left (Nat.zero_le n), Nat.factorial_zero, Nat.div_one]
      have hc0_ne : (scaledTruncExpPoly n).coeff 0 ≠ 0 := by
        rw [hc0_eq]; exact Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hv0 : multiplicity p ((scaledTruncExpPoly n).coeff 0).natAbs = r := by
        rw [hc0_eq, Int.natAbs_natCast]
      have hlc : ¬ (p : ℤ) ∣ (scaledTruncExpPoly n).leadingCoeff := by
        rw [hmon.leadingCoeff]; exact fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)
      refine dumas_newton_polygon_irreducible_int hp hmon.isPrimitive (by omega) hlc hc0_ne
        (hv0.symm ▸ hr_pos) ?_ (by rw [hdeg, hv0]; exact hcop_nr)
      intro j hj _
      rw [hdeg] at hj ⊢
      rw [hv0]
      have hj_le : j ≤ n := hj.le
      have hcj : ((scaledTruncExpPoly n).coeff j).natAbs = n.factorial / j.factorial := by
        rw [hcoeff j, ite_eq_left hj_le, Int.natAbs_natCast]
      rw [hcj]
      have hdvd_fac : j.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hj_le
      have hmul_div :
          multiplicity p (n.factorial / j.factorial) + multiplicity p j.factorial = r := by
        have h1 := multiplicity_mul (p := p) (a := n.factorial / j.factorial) (b := j.factorial)
          (Nat.prime_iff.mp hp)
          (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,
            Nat.mul_pos (Nat.div_pos (Nat.factorial_le hj_le) (Nat.factorial_pos j))
              (Nat.factorial_pos j)⟩)
        rw [Nat.div_mul_cancel hdvd_fac] at h1
        exact h1.symm
      cases j with
      | zero =>
        simp only [Nat.sub_zero, Nat.factorial_zero, Nat.div_one]
        rw [mul_comm]
      | succ j' =>
        have hlt_leg : (p - 1) * multiplicity p (j' + 1).factorial < j' + 1 :=
          sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero j')
        have hmul_ineq : (p - 1) * (n * multiplicity p (j' + 1).factorial) ≤
            (p - 1) * (r * (j' + 1)) := by
          have h1 : n * ((p - 1) * multiplicity p (j' + 1).factorial) ≤ n * j' := by
            have : (p - 1) * multiplicity p (j' + 1).factorial ≤ j' := by omega
            exact Nat.mul_le_mul_left n this
          have h2 : (p - 1) * (r * (j' + 1)) = (n - 1) * (j' + 1) := by
            rw [← mul_assoc, hleg_n]
          have h3 : n * j' ≤ (n - 1) * (j' + 1) := by
            have hj1 : j' + 1 ≤ n := hj_le
            have h4 : n * j' + (j' + 1) ≤ n * j' + n := by omega
            have h5 : (n - 1) * (j' + 1) + (j' + 1) = n * (j' + 1) := by
              calc (n - 1) * (j' + 1) + (j' + 1) = (n - 1) * (j' + 1) + 1 * (j' + 1) := by ring
                _ = (n - 1 + 1) * (j' + 1) := (add_mul (n - 1) 1 (j' + 1)).symm
                _ = n * (j' + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
            have h6 : n * (j' + 1) = n * j' + n := by ring
            omega
          calc (p - 1) * (n * multiplicity p (j' + 1).factorial)
              = n * ((p - 1) * multiplicity p (j' + 1).factorial) := by ring
            _ ≤ n * j' := h1
            _ ≤ (n - 1) * (j' + 1) := h3
            _ = (p - 1) * (r * (j' + 1)) := h2.symm
        have hle_j : n * multiplicity p (j' + 1).factorial ≤ r * (j' + 1) :=
          Nat.le_of_mul_le_mul_left hmul_ineq hp1
        have hsplit : r * (n - (j' + 1)) + r * (j' + 1) = n * r := by
          rw [← mul_add, Nat.sub_add_cancel hj_le, mul_comm]
        have hsplit2 : n * multiplicity p (n.factorial / (j' + 1).factorial) +
            n * multiplicity p (j' + 1).factorial = n * r := by
          rw [← mul_add, hmul_div]
        omega
  have hirr_rat : Irreducible ((scaledTruncExpPoly n).map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirr_int
  have hscale : (∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j) =
      Polynomial.C ((n.factorial : ℚ)⁻¹) * (scaledTruncExpPoly n).map (Int.castRingHom ℚ) := by
    unfold scaledTruncExpPoly
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Int.coe_castRingHom, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hfac_dvd : j.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hjn
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnat : (n.factorial / j.factorial : ℕ) * j.factorial = n.factorial :=
      Nat.div_mul_cancel hfac_dvd
    have hq : ((n.factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast hnat
    have hq' : ((n.factorial / j.factorial : ℕ) : ℚ) = (n.factorial : ℚ) / (j.factorial : ℚ) :=
      (eq_div_iff hj0).mpr hq
    dsimp only
    rw [Int.cast_natCast, hq']
    field_simp [hn0, hj0]
  have hu : IsUnit (Polynomial.C ((n.factorial : ℚ)⁻¹)) :=
    Polynomial.isUnit_C.mpr
      (IsUnit.mk0 _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))))
  exact ⟨hirr_int, hirr_rat,
    hscale.symm ▸ Associated.irreducible ⟨hu.unit, mul_comm _ _⟩ hirr_rat⟩

end Cslib.RingTheory.ValuationsAndNewtonPolygon
