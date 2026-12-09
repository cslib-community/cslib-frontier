/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.QuaternionBasis
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.Tactic.TypeStar

/-!
# Hensel Lifting over `ℤ / p ^ k ℤ`, Hilbert's Norm-Residue Symbol, and Rational Quadratic Forms

Strictly zero-`Real`, zero-`Complex`, and zero-`Padics` development of K. Hensel's (1897)
root and factorization lifting theorems over `ℤ / p ^ k ℤ`, D. Hilbert's (1897) explicit
norm-residue symbol `(a, b)_v ∈ {-1, 1}` over `ℚ` (including the wild prime `p = 2`) and global
reciprocity product formula, the complete Hilbert-symbol criterion for all nonzero rational
conics `a x ^ 2 + b y ^ 2 = z ^ 2`, and the Hasse–Witt classification of binary and ternary
diagonal quadratic forms over `ℚ` (proved without Dirichlet's theorem via J. Tate's 1970
Steinberg quotient analysis and quaternion Brauer cancellation; J. Milnor, *Introduction to
Algebraic K-Theory*, 1971, and J.-P. Serre, *A Course in Arithmetic*, 1973).

Mathlib provides complete-ring Hensel lifting over `ℤ_p` in `Mathlib.NumberTheory.Padics.Hensel`,
well-founded `p`-adic valuation `padicValNat` / `Nat.divMaxPow` in `Mathlib.Data.Nat.PadicValNat`
/ `Mathlib.Data.Nat.MaxPowDiv` (zero-`Real`, not kernel-reducible via `decide`), `legendreSym` in
`Mathlib.NumberTheory.LegendreSymbol.Basic` (requiring `[Fact p.Prime]`), and quadratic reciprocity
in `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity` (which transitively imports `Real`
and `Complex` via Gauss sums). This module imports no `Padics`, `Real`, or `Complex` files, uses
zero-`Real` `Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas` and `QuaternionAlgebra`
privately, complements `CslibFrontier/Computability/Circuit/Arithmetic/PowerSeriesHensel.lean`, and
provides kernel-reducible `henselNatPrimeExp` / `oddPrimeQuadSym` / `hilbertSymPrime` /
`hasseWittPrime`, finite-modulus simple and singular Hensel lifts, H. Zassenhaus's (1969) monic
coprime factorization lift, Hilbert reciprocity, and binary/ternary Hasse–Witt classification.

These declarations provide classical foundational mathematical infrastructure (without
`Real`, `Complex`, or `Padics`) rather than a `CslibFrontierResults/` registry entry.

## Main definitions

* `Cslib.NumberTheory.HenselAndHilbertSymbol.henselSimpleSeq`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.henselSingularSeq`: explicit Hensel–Newton and
  singular-derivative root-lifting sequences over `ℤ`.
* `Cslib.NumberTheory.HenselAndHilbertSymbol.henselNatPrimeExp`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.henselIntPrimeFree`: kernel-reducible prime-exponent
  and prime-free-part decompositions.
* `Cslib.NumberTheory.HenselAndHilbertSymbol.oddPrimeQuadSym`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymArch`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymPrime`: kernel-reducible Legendre and
  Hilbert norm-residue symbols over `ℚ` (including `p = 2`).
* `Cslib.NumberTheory.HenselAndHilbertSymbol.hasseWittPrime`: rational diagonal quadratic-form
  Hasse–Witt invariants.

## Main results

* `Cslib.NumberTheory.HenselAndHilbertSymbol.existsUnique_hensel_simple_lift`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.existsUnique_hensel_singular_lift`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.henselZassenhaus_factor_lift`: simple, singular,
  and monic coprime factorization lifts modulo `p ^ k`.
* `Cslib.NumberTheory.HenselAndHilbertSymbol.hilbert_reciprocity_prod`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSym_ternary_iff`: global Hilbert reciprocity
  and local-global ternary conic solvability criterion.
* `Cslib.NumberTheory.HenselAndHilbertSymbol.hasseWitt_binary_equiv_iff`,
  `Cslib.NumberTheory.HenselAndHilbertSymbol.hasseWitt_ternary_equiv_iff`: binary and ternary
  diagonal quadratic-form equivalence over `ℚ`.

## References

* K. Hensel, *Untersuchung der Fundamentalgleichung einer Gattung für eine reelle Primzahl als
  Modul und Bestimmung der Theiler ihrer Discriminante*, J. Reine Angew. Math. 113 (1894),
  61–83; *Theorie der algebraischen Zahlen*, Teubner (1908).
* D. Hilbert, *Die Theorie der algebraischen Zahlkörper* (*Zahlbericht*), Jahresber. Deutsch.
  Math.-Verein. 4 (1897), 175–546.
* H. Zassenhaus, *On Hensel factorization, I*, J. Number Theory 1 (1969), 291–311.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971).
* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer (1973).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.HenselAndHilbertSymbol

open scoped BigOperators

/-! ### 1. K. Hensel's (1897) simple, singular-derivative, and Zassenhaus factorization lifts -/

/-- Explicit Hensel–Newton root-lifting sequence over `ℤ`: `henselSimpleSeq p f a₀ j` returns the
canonical residue in `[0, p ^ (j + 1))` obtained by iterating the Newton step with fixed Bézout
modular inverse `Int.gcdA (f.derivative.eval a₀) p` of `f'(a₀)` modulo `p`. -/
@[expose] noncomputable def henselSimpleSeq (p : ℕ) (f : Polynomial ℤ) (a₀ : ℤ) : ℕ → ℤ
  | 0 => a₀ % (p : ℤ)
  | j + 1 =>
    let a := henselSimpleSeq p f a₀ j
    let u₀ := Int.gcdA (f.derivative.eval a₀) (p : ℤ)
    (a - f.eval a * u₀) % (((p ^ (j + 2) : ℕ) : ℤ))

private theorem poly_eval_add_eq_taylor (f : Polynomial ℤ) (a t : ℤ) :
    ∃ q : ℤ, f.eval (a + t) = f.eval a + f.derivative.eval a * t + t ^ 2 * q := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, hq₁⟩
    rcases ih₂ with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hq₁, hq₂]
    ring
  | monomial n c =>
    have hpow : ∀ m : ℕ, ∃ q : ℤ,
        (a + t) ^ m = a ^ m + (m : ℤ) * a ^ (m - 1) * t + t ^ 2 * q := by
      intro m
      induction m with
      | zero => exact ⟨0, by ring⟩
      | succ m ihm =>
        rcases ihm with ⟨q, hq⟩
        cases m with
        | zero => exact ⟨0, by simp⟩
        | succ k =>
          refine ⟨a * q + (k + 1 : ℤ) * a ^ k + t * q, ?_⟩
          have hq' : (a + t) ^ (k + 1) = a ^ (k + 1) + (k + 1 : ℤ) * a ^ k * t + t ^ 2 * q := by
            simpa [Nat.add_sub_cancel] using hq
          calc
            (a + t) ^ (k + 2) = (a + t) ^ (k + 1) * (a + t) := by rw [pow_succ]
            _ = (a ^ (k + 1) + (k + 1 : ℤ) * a ^ k * t + t ^ 2 * q) * (a + t) := by rw [hq']
            _ = a ^ (k + 2) + ((k + 2 : ℕ) : ℤ) * a ^ (k + 1) * t +
                t ^ 2 * (a * q + (k + 1 : ℤ) * a ^ k + t * q) := by
              push_cast
              ring
    rcases hpow n with ⟨q, hq⟩
    refine ⟨c * q, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rw [hq]
    cases n with
    | zero => simp; ring
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

private theorem poly_eval_sub_dvd (f : Polynomial ℤ) (a b : ℤ) :
    (b - a) ∣ (f.eval b - f.eval a) := by
  rcases poly_eval_add_eq_taylor f a (b - a) with ⟨q, hq⟩
  have hba : a + (b - a) = b := by ring
  rw [hba] at hq
  refine ⟨f.derivative.eval a + (b - a) * q, ?_⟩
  linarith

private theorem poly_eval_modEq {m : ℤ} (f : Polynomial ℤ) {a b : ℤ} (h : a ≡ b [ZMOD m]) :
    f.eval a ≡ f.eval b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact dvd_trans h (poly_eval_sub_dvd f a b)

private theorem int_prime_dvd_one_sub_mul_gcdA {p : ℕ} (hp : p.Prime) {d : ℤ}
    (hd : ¬ (p : ℤ) ∣ d) : (p : ℤ) ∣ 1 - d * Int.gcdA d (p : ℤ) := by
  have hg_dvd_p : Int.gcd d (p : ℤ) ∣ p :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right d (p : ℤ))
  have hg1 : Int.gcd d (p : ℤ) = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ hg_dvd_p with h1 | hp_eq
    · exact h1
    · exfalso
      have hdp : ((Int.gcd d (p : ℤ) : ℕ) : ℤ) ∣ d := Int.gcd_dvd_left d (p : ℤ)
      rw [hp_eq] at hdp
      exact hd hdp
  have hbez := Int.gcd_eq_gcd_ab d (p : ℤ)
  rw [hg1, Nat.cast_one] at hbez
  refine ⟨Int.gcdB d (p : ℤ), ?_⟩
  linarith

private theorem int_prime_dvd_mul_of_prime {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p : ℤ) ∣ x * y) : (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  have hnat : p ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd]
    exact h
  rcases hp.dvd_mul.mp hnat with hx | hy
  · exact Or.inl (Int.natCast_dvd.mpr hx)
  · exact Or.inr (Int.natCast_dvd.mpr hy)

private theorem int_modEq_of_modEq_pow {p m n : ℕ} {a b : ℤ} (hmn : m ≤ n)
    (h : a ≡ b [ZMOD ((p ^ n : ℕ) : ℤ)]) : a ≡ b [ZMOD ((p ^ m : ℕ) : ℤ)] := by
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow p hmn
  exact h.of_dvd hdvd

/-- Range, congruence, root divisibility, and coherent tower law for `henselSimpleSeq`. -/
theorem henselSimpleSeq_spec {p : ℕ} (hp : p.Prime) (f : Polynomial ℤ) (a₀ : ℤ)
    (hroot : (p : ℤ) ∣ f.eval a₀) (hderiv : ¬ (p : ℤ) ∣ f.derivative.eval a₀) (j : ℕ) :
    0 ≤ henselSimpleSeq p f a₀ j ∧
      henselSimpleSeq p f a₀ j < ((p ^ (j + 1) : ℕ) : ℤ) ∧
      henselSimpleSeq p f a₀ j ≡ a₀ [ZMOD (p : ℤ)] ∧
      ((p ^ (j + 1) : ℕ) : ℤ) ∣ f.eval (henselSimpleSeq p f a₀ j) ∧
      henselSimpleSeq p f a₀ (j + 1) ≡ henselSimpleSeq p f a₀ j [ZMOD ((p ^ (j + 1) : ℕ) : ℤ)] := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hu0 : (p : ℤ) ∣ 1 - f.derivative.eval a₀ * Int.gcdA (f.derivative.eval a₀) (p : ℤ) :=
    int_prime_dvd_one_sub_mul_gcdA hp hderiv
  have hbase : ∀ n : ℕ,
      0 ≤ henselSimpleSeq p f a₀ n ∧
      henselSimpleSeq p f a₀ n < ((p ^ (n + 1) : ℕ) : ℤ) ∧
      henselSimpleSeq p f a₀ n ≡ a₀ [ZMOD (p : ℤ)] ∧
      ((p ^ (n + 1) : ℕ) : ℤ) ∣ f.eval (henselSimpleSeq p f a₀ n) := by
    intro n
    induction n with
    | zero =>
      simp only [henselSimpleSeq, zero_add, pow_one]
      have hmod : a₀ % (p : ℤ) ≡ a₀ [ZMOD (p : ℤ)] := Int.mod_modEq a₀ (p : ℤ)
      have hfev : f.eval (a₀ % (p : ℤ)) ≡ f.eval a₀ [ZMOD (p : ℤ)] :=
        poly_eval_modEq f hmod
      have hfdvd : (p : ℤ) ∣ f.eval (a₀ % (p : ℤ)) := by
        rw [Int.modEq_iff_dvd] at hfev
        rcases hfev with ⟨q, hq⟩
        rcases hroot with ⟨r, hr⟩
        exact ⟨r - q, by linarith⟩
      exact ⟨Int.emod_nonneg a₀ (ne_of_gt hp_pos), Int.emod_lt_of_pos a₀ hp_pos, hmod, hfdvd⟩
    | succ k ih =>
      rcases ih with ⟨_, _, hcongr, hdvd⟩
      set a := henselSimpleSeq p f a₀ k
      set u₀ := Int.gcdA (f.derivative.eval a₀) (p : ℤ)
      set m₁ : ℤ := ((p ^ (k + 1) : ℕ) : ℤ)
      set m₂ : ℤ := ((p ^ (k + 2) : ℕ) : ℤ)
      have hm₂_pos : (0 : ℤ) < m₂ := by
        dsimp only [m₂]
        exact_mod_cast pow_pos hp.pos (k + 2)
      have hm₂_eq : m₂ = m₁ * (p : ℤ) := by
        simp only [m₁, m₂, pow_succ, Nat.cast_mul]
      rcases hdvd with ⟨c, hc⟩
      set t := -(f.eval a * u₀)
      rcases poly_eval_add_eq_taylor f a t with ⟨q, hq⟩
      have h1_sub : (p : ℤ) ∣ 1 - f.derivative.eval a * u₀ := by
        have hda : f.derivative.eval a ≡ f.derivative.eval a₀ [ZMOD (p : ℤ)] :=
          poly_eval_modEq f.derivative hcongr
        rw [Int.modEq_iff_dvd] at hda
        rcases hda with ⟨w, hw⟩
        rcases hu0 with ⟨z, hz⟩
        refine ⟨z + w * u₀, ?_⟩
        linear_combination hz + u₀ * hw
      rcases h1_sub with ⟨s, hs⟩
      have hm₁_dvd_t : m₁ ∣ t := ⟨-(c * u₀), by simp only [t, hc]; ring⟩
      have hm₂_dvd_t2 : m₂ ∣ t ^ 2 := by
        rcases hm₁_dvd_t with ⟨v, hv⟩
        have hle : k + 2 ≤ 2 * (k + 1) := by omega
        have hpow_dvd : m₂ ∣ m₁ ^ 2 := by
          change ((p ^ (k + 2) : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) ^ 2
          rw [← Nat.cast_pow, ← pow_mul, mul_comm (k + 1) 2]
          exact_mod_cast Nat.pow_dvd_pow p hle
        rcases hpow_dvd with ⟨w, hw⟩
        refine ⟨w * v ^ 2, ?_⟩
        rw [hv, mul_pow, hw]
        ring
      have hfev_at : m₂ ∣ f.eval (a + t) := by
        rcases hm₂_dvd_t2 with ⟨r, hr⟩
        refine ⟨c * s + r * q, ?_⟩
        rw [hq, hr, hm₂_eq]
        have : f.eval a + f.derivative.eval a * t =
            m₁ * c * (1 - f.derivative.eval a * u₀) := by
          simp only [t, hc]; ring
        rw [this, hs]
        ring
      have ha_next_eq : henselSimpleSeq p f a₀ (k + 1) = (a + t) % m₂ := by
        simp only [henselSimpleSeq, a, u₀, t, m₂, sub_eq_add_neg]
      have hmod2 : (a + t) % m₂ ≡ a + t [ZMOD m₂] := Int.mod_modEq (a + t) m₂
      have hfev_next : m₂ ∣ f.eval ((a + t) % m₂) := by
        have hce := poly_eval_modEq f hmod2
        rw [Int.modEq_iff_dvd] at hce
        rcases hce with ⟨w, hw⟩
        rcases hfev_at with ⟨z, hz⟩
        exact ⟨z - w, by linarith⟩
      have hmod_p : (a + t) % m₂ ≡ a₀ [ZMOD (p : ℤ)] := by
        have hm₁_mod : (a + t) % m₂ ≡ a + t [ZMOD m₁] :=
          int_modEq_of_modEq_pow (by omega : k + 1 ≤ k + 2) hmod2
        have hp_mod : (a + t) % m₂ ≡ a + t [ZMOD (p : ℤ)] := by
          simpa using int_modEq_of_modEq_pow (by omega : 1 ≤ k + 2) hmod2
        have ht_mod : a + t ≡ a [ZMOD (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have hp_dvd_m₁ : (p : ℤ) ∣ m₁ :=
            Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.succ_ne_zero k))
          rcases dvd_trans hp_dvd_m₁ hm₁_dvd_t with ⟨w, hw⟩
          exact ⟨-w, by linarith⟩
        exact hp_mod.trans (ht_mod.trans hcongr)
      rw [ha_next_eq]
      exact ⟨Int.emod_nonneg _ (ne_of_gt hm₂_pos), Int.emod_lt_of_pos _ hm₂_pos, hmod_p, hfev_next⟩
  rcases hbase j with ⟨h0, hlt, hcongr, hdvd⟩
  refine ⟨h0, hlt, hcongr, hdvd, ?_⟩
  set a := henselSimpleSeq p f a₀ j
  set u₀ := Int.gcdA (f.derivative.eval a₀) (p : ℤ)
  have hmod2 : (a - f.eval a * u₀) % ((p ^ (j + 2) : ℕ) : ℤ) ≡
      a - f.eval a * u₀ [ZMOD ((p ^ (j + 2) : ℕ) : ℤ)] := Int.mod_modEq _ _
  have hmod1 : (a - f.eval a * u₀) % ((p ^ (j + 2) : ℕ) : ℤ) ≡
      a - f.eval a * u₀ [ZMOD ((p ^ (j + 1) : ℕ) : ℤ)] :=
    int_modEq_of_modEq_pow (by omega) hmod2
  have hsub : a - f.eval a * u₀ ≡ a [ZMOD ((p ^ (j + 1) : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    rcases hdvd with ⟨c, hc⟩
    exact ⟨c * u₀, by rw [hc]; ring⟩
  simpa only [henselSimpleSeq, a, u₀] using hmod1.trans hsub

private theorem eq_of_sub_dvd_of_bounds {n a b : ℤ} (hn : 0 < n)
    (h0a : 0 ≤ a) (hlta : a < n) (h0b : 0 ≤ b) (hltb : b < n)
    (hdvd : n ∣ a - b) : a = b := by
  rcases hdvd with ⟨w, hw⟩
  have hw1 : w < 1 := by nlinarith
  have hw2 : -1 < w := by nlinarith
  have hw0 : w = 0 := by omega
  rw [hw0, mul_zero] at hw
  linarith

private theorem fin_eq_of_modEq_lt {n : ℕ} {r : Fin n} {a : ℤ} (hn : 0 < n)
    (h0 : 0 ≤ a) (hlt : a < (n : ℤ))
    (hmod : (r.val : ℤ) ≡ a [ZMOD (n : ℤ)]) :
    r = ⟨a.toNat, by omega⟩ := by
  have heq := eq_of_sub_dvd_of_bounds (by exact_mod_cast hn) (Int.natCast_nonneg _)
    (by exact_mod_cast r.isLt) h0 hlt (Int.modEq_iff_dvd.mp hmod.symm)
  apply Fin.ext
  dsimp only
  omega

/-- **K. Hensel's (1897) Simple Root Lifting Theorem (`∃!`).** Every simple root `a₀` of `f ∈ ℤ[X]`
modulo a prime `p` lifts to a unique canonical root `r : Fin (p ^ k)` modulo `p ^ k` matching `a₀`
modulo `p`, for every `k ≥ 1`. -/
theorem existsUnique_hensel_simple_lift {p : ℕ} (hp : p.Prime) (f : Polynomial ℤ) (a₀ : ℤ)
    (hroot : (p : ℤ) ∣ f.eval a₀) (hderiv : ¬ (p : ℤ) ∣ f.derivative.eval a₀)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃! r : Fin (p ^ k),
      (r.val : ℤ) ≡ a₀ [ZMOD (p : ℤ)] ∧ ((p ^ k : ℕ) : ℤ) ∣ f.eval (r.val : ℤ) := by
  have hk_eq : k - 1 + 1 = k := by omega
  rcases henselSimpleSeq_spec hp f a₀ hroot hderiv (k - 1) with ⟨h0, hlt, hcongr, hdvd, _⟩
  rw [hk_eq] at hlt hdvd
  set a := henselSimpleSeq p f a₀ (k - 1)
  have ha_nat : a.toNat < p ^ k := by omega
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg h0
  refine ⟨⟨a.toNat, ha_nat⟩, ⟨by simpa [ha_cast] using hcongr, by simpa [ha_cast] using hdvd⟩, ?_⟩
  rintro r ⟨hr_mod, hr_dvd⟩
  have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ k → (r.val : ℤ) ≡ a [ZMOD ((p ^ m : ℕ) : ℤ)] := by
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ihm =>
      cases m with
      | zero =>
        simpa only [zero_add, pow_one] using hr_mod.trans hcongr.symm
      | succ t =>
        have hprev := ihm (by omega) (by omega)
        rw [Int.modEq_iff_dvd] at hprev
        rcases hprev with ⟨s, hs⟩
        have hsub_eq : a = (r.val : ℤ) + ((p ^ (t + 1) : ℕ) : ℤ) * s := by linarith
        rcases poly_eval_add_eq_taylor f (r.val : ℤ) (((p ^ (t + 1) : ℕ) : ℤ) * s) with ⟨q, hq⟩
        rw [← hsub_eq] at hq
        have hdvd_r : ((p ^ (t + 2) : ℕ) : ℤ) ∣ f.eval (r.val : ℤ) :=
          dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p hmk) hr_dvd
        have hdvd_a : ((p ^ (t + 2) : ℕ) : ℤ) ∣ f.eval a :=
          dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p hmk) hdvd
        have hdiff_dvd : ((p ^ (t + 2) : ℕ) : ℤ) ∣ f.eval a - f.eval (r.val : ℤ) :=
          dvd_sub hdvd_a hdvd_r
        have hpow_split : ((p ^ (t + 2) : ℕ) : ℤ) = ((p ^ (t + 1) : ℕ) : ℤ) * (p : ℤ) := by
          rw [pow_succ, Nat.cast_mul]
        have hterm2 : ((p ^ (t + 2) : ℕ) : ℤ) ∣ (((p ^ (t + 1) : ℕ) : ℤ) * s) ^ 2 * q := by
          have hle : t + 2 ≤ 2 * (t + 1) := by omega
          have hpd : ((p ^ (t + 2) : ℕ) : ℤ) ∣ ((p ^ (t + 1) : ℕ) : ℤ) ^ 2 := by
            rw [← Nat.cast_pow, ← pow_mul, mul_comm (t + 1) 2]
            exact_mod_cast Nat.pow_dvd_pow p hle
          rcases hpd with ⟨w, hw⟩
          refine ⟨w * s ^ 2 * q, ?_⟩
          rw [mul_pow, hw]
          ring
        have hterm1 : ((p ^ (t + 2) : ℕ) : ℤ) ∣
            f.derivative.eval (r.val : ℤ) * (((p ^ (t + 1) : ℕ) : ℤ) * s) := by
          have h1 : f.derivative.eval (r.val : ℤ) * (((p ^ (t + 1) : ℕ) : ℤ) * s) =
              (f.eval a - f.eval (r.val : ℤ)) - (((p ^ (t + 1) : ℕ) : ℤ) * s) ^ 2 * q := by
            linarith
          rw [h1]
          exact dvd_sub hdiff_dvd hterm2
        have hps : (p : ℤ) ∣ f.derivative.eval (r.val : ℤ) * s := by
          rw [hpow_split] at hterm1
          rcases hterm1 with ⟨w, hw⟩
          have hpm_ne : ((p ^ (t + 1) : ℕ) : ℤ) ≠ 0 := by
            exact_mod_cast pow_ne_zero (t + 1) hp.ne_zero
          refine ⟨w, ?_⟩
          apply mul_left_cancel₀ hpm_ne
          linarith
        have hnd : ¬ (p : ℤ) ∣ f.derivative.eval (r.val : ℤ) := by
          intro hbad
          have hdc := poly_eval_modEq f.derivative hr_mod
          rw [Int.modEq_iff_dvd] at hdc
          rcases hdc with ⟨w, hw⟩
          rcases hbad with ⟨z, hz⟩
          exact hderiv ⟨z + w, by linarith⟩
        rcases int_prime_dvd_mul_of_prime hp hps with hbad | hs_dvd
        · exact (hnd hbad).elim
        · rcases hs_dvd with ⟨u, hu⟩
          rw [Int.modEq_iff_dvd]
          refine ⟨u, ?_⟩
          rw [hs, hu, hpow_split]
          ring
  exact fin_eq_of_modEq_lt (pow_pos hp.pos k) h0 hlt (hstep k hk le_rfl)

/-- Explicit singular-derivative Hensel–Newton sequence over `ℤ`: for `v_p(f'(a₀)) = e` and
`p ^ (2 * e + 1) ∣ f(a₀)`, `henselSingularSeq p e f a₀ j` returns the canonical residue in
`[0, p ^ (e + 1 + j))` satisfying `≡ a₀ [ZMOD p ^ (e + 1)]` and `p ^ (2 * e + 1 + j) ∣ f(r)`. -/
@[expose] noncomputable def henselSingularSeq (p e : ℕ) (f : Polynomial ℤ) (a₀ : ℤ) : ℕ → ℤ
  | 0 => a₀ % (((p ^ (e + 1) : ℕ) : ℤ))
  | j + 1 =>
    let k := e + 1 + j
    let a := henselSingularSeq p e f a₀ j
    let c := f.eval a / (((p ^ (k + e) : ℕ) : ℤ))
    let d := f.derivative.eval a / (((p ^ e : ℕ) : ℤ))
    let u := Int.gcdA d (p : ℤ)
    (a - (((p ^ k : ℕ) : ℤ)) * (c * u)) % (((p ^ (k + 1) : ℕ) : ℤ))

private theorem singular_deriv_val {p e : ℕ} (f : Polynomial ℤ) {a₀ a : ℤ}
    (hde : p ^ e ∣ (f.derivative.eval a₀).natAbs)
    (hde_succ : ¬ p ^ (e + 1) ∣ (f.derivative.eval a₀).natAbs)
    (ha : a ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)]) :
    ((p ^ e : ℕ) : ℤ) ∣ f.derivative.eval a ∧
      ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ f.derivative.eval a := by
  have hde_int : ((p ^ e : ℕ) : ℤ) ∣ f.derivative.eval a₀ := Int.natCast_dvd.mpr hde
  have hde_succ_int : ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ f.derivative.eval a₀ := fun h =>
    hde_succ (Int.natCast_dvd.mp h)
  have hcongr : f.derivative.eval a ≡ f.derivative.eval a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] :=
    poly_eval_modEq f.derivative ha
  rw [Int.modEq_iff_dvd] at hcongr
  rcases hcongr with ⟨w, hw⟩
  constructor
  · have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (e + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ e)
    rcases hde_int with ⟨z, hz⟩
    rcases hpe_dvd with ⟨u, hu⟩
    exact ⟨z - u * w, by linear_combination hz - hw - w * hu⟩
  · intro hbad
    rcases hbad with ⟨z, hz⟩
    exact hde_succ_int ⟨z + w, by linarith⟩

private theorem singular_mod_invariance {p e k : ℕ} (f : Polynomial ℤ) {a₀ a b : ℤ}
    (hde : p ^ e ∣ (f.derivative.eval a₀).natAbs)
    (hde_succ : ¬ p ^ (e + 1) ∣ (f.derivative.eval a₀).natAbs)
    (hk : e + 1 ≤ k) (ha : a ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)])
    (hab : b ≡ a [ZMOD ((p ^ k : ℕ) : ℤ)]) :
    f.eval b ≡ f.eval a [ZMOD ((p ^ (k + e) : ℕ) : ℤ)] := by
  have hda : ((p ^ e : ℕ) : ℤ) ∣ f.derivative.eval a :=
    (singular_deriv_val f hde hde_succ ha).left
  rw [Int.modEq_iff_dvd] at hab ⊢
  rcases hab with ⟨s, hs⟩
  have hb_eq : b = a + ((p ^ k : ℕ) : ℤ) * (-s) := by linarith
  rcases poly_eval_add_eq_taylor f a (((p ^ k : ℕ) : ℤ) * (-s)) with ⟨q, hq⟩
  rw [← hb_eq] at hq
  rcases hda with ⟨d, hd⟩
  have hle : k + e ≤ 2 * k := by omega
  have hpow2 : ((p ^ (k + e) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) ^ 2 := by
    rw [← Nat.cast_pow, ← pow_mul, mul_comm k 2]
    exact_mod_cast Nat.pow_dvd_pow p hle
  rcases hpow2 with ⟨w, hw⟩
  have hpow_add : ((p ^ (k + e) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) := by
    rw [add_comm, pow_add, Nat.cast_mul]
  refine ⟨d * s - w * s ^ 2 * q, ?_⟩
  have h1 : f.eval a - f.eval b =
      -(f.derivative.eval a * (((p ^ k : ℕ) : ℤ) * (-s))) -
        (((p ^ k : ℕ) : ℤ) * (-s)) ^ 2 * q := by linarith
  rw [h1, hd, mul_pow, hw, hpow_add]
  ring

private theorem henselSingularSeq_spec {p e : ℕ} (hp : p.Prime) (f : Polynomial ℤ) (a₀ : ℤ)
    (hde : p ^ e ∣ (f.derivative.eval a₀).natAbs)
    (hde_succ : ¬ p ^ (e + 1) ∣ (f.derivative.eval a₀).natAbs)
    (hroot : ((p ^ (2 * e + 1) : ℕ) : ℤ) ∣ f.eval a₀) (j : ℕ) :
    0 ≤ henselSingularSeq p e f a₀ j ∧
      henselSingularSeq p e f a₀ j < ((p ^ (e + 1 + j) : ℕ) : ℤ) ∧
      henselSingularSeq p e f a₀ j ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] ∧
      ((p ^ (e + 1 + j + e) : ℕ) : ℤ) ∣ f.eval (henselSingularSeq p e f a₀ j) ∧
      henselSingularSeq p e f a₀ (j + 1) ≡
        henselSingularSeq p e f a₀ j [ZMOD ((p ^ (e + 1 + j) : ℕ) : ℤ)] := by
  have hbase : ∀ n : ℕ,
      0 ≤ henselSingularSeq p e f a₀ n ∧
      henselSingularSeq p e f a₀ n < ((p ^ (e + 1 + n) : ℕ) : ℤ) ∧
      henselSingularSeq p e f a₀ n ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] ∧
      ((p ^ (e + 1 + n + e) : ℕ) : ℤ) ∣ f.eval (henselSingularSeq p e f a₀ n) := by
    intro n
    induction n with
    | zero =>
      simp only [henselSingularSeq, add_zero]
      have hm_pos : (0 : ℤ) < ((p ^ (e + 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos (e + 1)
      have hmod : a₀ % ((p ^ (e + 1) : ℕ) : ℤ) ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] :=
        Int.mod_modEq _ _
      have hinv := singular_mod_invariance f hde hde_succ le_rfl (Int.ModEq.refl a₀) hmod
      rw [Int.modEq_iff_dvd] at hinv
      have hexp : e + 1 + e = 2 * e + 1 := by omega
      rw [hexp] at hinv ⊢
      rcases hinv with ⟨w, hw⟩
      rcases hroot with ⟨z, hz⟩
      exact ⟨Int.emod_nonneg _ (ne_of_gt hm_pos), Int.emod_lt_of_pos _ hm_pos, hmod,
        ⟨z - w, by linarith⟩⟩
    | succ j ih =>
      rcases ih with ⟨_, _, hcongr, hdvd⟩
      set k := e + 1 + j
      set a := henselSingularSeq p e f a₀ j
      set c := f.eval a / ((p ^ (k + e) : ℕ) : ℤ)
      set d := f.derivative.eval a / ((p ^ e : ℕ) : ℤ)
      set u := Int.gcdA d (p : ℤ)
      have hfa : f.eval a = ((p ^ (k + e) : ℕ) : ℤ) * c := (Int.mul_ediv_cancel' hdvd).symm
      rcases singular_deriv_val f hde hde_succ hcongr with ⟨hda_dvd, hda_ndvd⟩
      have hda : f.derivative.eval a = ((p ^ e : ℕ) : ℤ) * d :=
        (Int.mul_ediv_cancel' hda_dvd).symm
      have hnd_d : ¬ (p : ℤ) ∣ d := by
        intro hbad
        rcases hbad with ⟨w, hw⟩
        apply hda_ndvd
        refine ⟨w, ?_⟩
        rw [hda, hw, pow_succ, Nat.cast_mul]
        ring
      have h1_sub : (p : ℤ) ∣ 1 - d * u := int_prime_dvd_one_sub_mul_gcdA hp hnd_d
      rcases h1_sub with ⟨s, hs⟩
      set t := -(((p ^ k : ℕ) : ℤ) * (c * u))
      rcases poly_eval_add_eq_taylor f a t with ⟨q, hq⟩
      have hpow_ke1 : ((p ^ (k + 1 + e) : ℕ) : ℤ) = ((p ^ (k + e) : ℕ) : ℤ) * (p : ℤ) := by
        have : k + 1 + e = k + e + 1 := by omega
        rw [this, pow_succ, Nat.cast_mul]
      have hpow_ek : ((p ^ e : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) = ((p ^ (k + e) : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, add_comm]
      have hle2 : k + 1 + e ≤ 2 * k := by omega
      have hpow2 : ((p ^ (k + 1 + e) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) ^ 2 := by
        rw [← Nat.cast_pow, ← pow_mul, mul_comm k 2]
        exact_mod_cast Nat.pow_dvd_pow p hle2
      rcases hpow2 with ⟨w, hw⟩
      have hfev_at : ((p ^ (k + 1 + e) : ℕ) : ℤ) ∣ f.eval (a + t) := by
        refine ⟨c * s + w * (c * u) ^ 2 * q, ?_⟩
        rw [hq, hfa, hda]
        have hstep : ((p ^ (k + e) : ℕ) : ℤ) * c + ((p ^ e : ℕ) : ℤ) * d * t =
            ((p ^ (k + e) : ℕ) : ℤ) * c * (1 - d * u) := by
          simp only [t]
          linear_combination -c * u * d * hpow_ek
        rw [hstep, hs]
        have ht2 : t ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2 * (c * u) ^ 2 := by simp only [t]; ring
        rw [ht2, hw, hpow_ke1]
        ring
      have ha_next_eq : henselSingularSeq p e f a₀ (j + 1) =
          (a + t) % ((p ^ (k + 1) : ℕ) : ℤ) := by
        simp only [henselSingularSeq, k, a, c, d, u, t, sub_eq_add_neg]
      have hm_pos : (0 : ℤ) < ((p ^ (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast pow_pos hp.pos (k + 1)
      have hmod_next : (a + t) % ((p ^ (k + 1) : ℕ) : ℤ) ≡
          a + t [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := Int.mod_modEq _ _
      have hat_mod_k : a + t ≡ a [ZMOD ((p ^ k : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨c * u, by simp only [t]; ring⟩
      have hat_mod_e1 : a + t ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] :=
        (int_modEq_of_modEq_pow (by omega : e + 1 ≤ k) hat_mod_k).trans hcongr
      have hmod_e1 : (a + t) % ((p ^ (k + 1) : ℕ) : ℤ) ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] :=
        (int_modEq_of_modEq_pow (by omega : e + 1 ≤ k + 1) hmod_next).trans hat_mod_e1
      have hinv := singular_mod_invariance f hde hde_succ (by omega : e + 1 ≤ k + 1)
        hat_mod_e1 hmod_next
      rw [Int.modEq_iff_dvd] at hinv
      rcases hinv with ⟨z1, hz1⟩
      rcases hfev_at with ⟨z2, hz2⟩
      have hfev_next : ((p ^ (k + 1 + e) : ℕ) : ℤ) ∣
          f.eval ((a + t) % ((p ^ (k + 1) : ℕ) : ℤ)) :=
        ⟨z2 - z1, by linarith⟩
      rw [ha_next_eq]
      have hk1 : e + 1 + (j + 1) = k + 1 := by omega
      rw [hk1]
      exact ⟨Int.emod_nonneg _ (ne_of_gt hm_pos), Int.emod_lt_of_pos _ hm_pos, hmod_e1, hfev_next⟩
  rcases hbase j with ⟨h0, hlt, hcongr, hdvd⟩
  refine ⟨h0, hlt, hcongr, hdvd, ?_⟩
  set k := e + 1 + j
  set a := henselSingularSeq p e f a₀ j
  set c := f.eval a / ((p ^ (k + e) : ℕ) : ℤ)
  set d := f.derivative.eval a / ((p ^ e : ℕ) : ℤ)
  set u := Int.gcdA d (p : ℤ)
  have hmod1 : (a - ((p ^ k : ℕ) : ℤ) * (c * u)) % ((p ^ (k + 1) : ℕ) : ℤ) ≡
      a - ((p ^ k : ℕ) : ℤ) * (c * u) [ZMOD ((p ^ k : ℕ) : ℤ)] :=
    int_modEq_of_modEq_pow (by omega) (Int.mod_modEq _ _)
  have hsub : a - ((p ^ k : ℕ) : ℤ) * (c * u) ≡ a [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨c * u, by ring⟩
  simpa only [henselSingularSeq, k, a, c, d, u] using hmod1.trans hsub

private theorem singular_lift_modEq_unique {p e k : ℕ} (hp : p.Prime) (f : Polynomial ℤ)
    {a₀ r₁ r₂ : ℤ} (hde : p ^ e ∣ (f.derivative.eval a₀).natAbs)
    (hde_succ : ¬ p ^ (e + 1) ∣ (f.derivative.eval a₀).natAbs)
    (hk : e + 1 ≤ k)
    (hr₁_mod : r₁ ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)])
    (hr₂_mod : r₂ ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)])
    (hr₁_dvd : ((p ^ (k + e) : ℕ) : ℤ) ∣ f.eval r₁)
    (hr₂_dvd : ((p ^ (k + e) : ℕ) : ℤ) ∣ f.eval r₂) :
    r₁ ≡ r₂ [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have hstep : ∀ m : ℕ, e + 1 ≤ m → m ≤ k → r₁ ≡ r₂ [ZMOD ((p ^ m : ℕ) : ℤ)] := by
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ihm =>
      by_cases hbase : m + 1 = e + 1
      · rw [hbase]
        exact hr₁_mod.trans hr₂_mod.symm
      · have hm_ge : e + 1 ≤ m := by omega
        have hprev := ihm hm_ge (by omega)
        rw [Int.modEq_iff_dvd] at hprev
        rcases hprev with ⟨s, hs⟩
        have hr₂_eq : r₂ = r₁ + ((p ^ m : ℕ) : ℤ) * s := by linarith
        rcases poly_eval_add_eq_taylor f r₁ (((p ^ m : ℕ) : ℤ) * s) with ⟨q, hq⟩
        rw [← hr₂_eq] at hq
        rcases singular_deriv_val f hde hde_succ hr₁_mod with ⟨hd₁_dvd, hd₁_ndvd⟩
        set d₁ := f.derivative.eval r₁ / ((p ^ e : ℕ) : ℤ)
        have hd₁_eq : f.derivative.eval r₁ = ((p ^ e : ℕ) : ℤ) * d₁ :=
          (Int.mul_ediv_cancel' hd₁_dvd).symm
        have hnd₁ : ¬ (p : ℤ) ∣ d₁ := by
          intro hbad
          rcases hbad with ⟨w, hw⟩
          apply hd₁_ndvd
          exact ⟨w, by rw [hd₁_eq, hw, pow_succ, Nat.cast_mul]; ring⟩
        have hdiff_dvd : ((p ^ (m + 1 + e) : ℕ) : ℤ) ∣ f.eval r₂ - f.eval r₁ :=
          dvd_sub (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : m + 1 + e ≤ k + e))
              hr₂_dvd)
            (dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : m + 1 + e ≤ k + e))
              hr₁_dvd)
        have hle2 : m + 1 + e ≤ 2 * m := by omega
        have hterm2 : ((p ^ (m + 1 + e) : ℕ) : ℤ) ∣ (((p ^ m : ℕ) : ℤ) * s) ^ 2 * q := by
          have hpd : ((p ^ (m + 1 + e) : ℕ) : ℤ) ∣ ((p ^ m : ℕ) : ℤ) ^ 2 := by
            rw [← Nat.cast_pow, ← pow_mul, mul_comm m 2]
            exact_mod_cast Nat.pow_dvd_pow p hle2
          rcases hpd with ⟨w, hw⟩
          exact ⟨w * s ^ 2 * q, by rw [mul_pow, hw]; ring⟩
        have hterm1 : ((p ^ (m + 1 + e) : ℕ) : ℤ) ∣
            f.derivative.eval r₁ * (((p ^ m : ℕ) : ℤ) * s) := by
          have h1 : f.derivative.eval r₁ * (((p ^ m : ℕ) : ℤ) * s) =
              (f.eval r₂ - f.eval r₁) - (((p ^ m : ℕ) : ℤ) * s) ^ 2 * q := by linarith
          rw [h1]
          exact dvd_sub hdiff_dvd hterm2
        have hpow_me : ((p ^ e : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) = ((p ^ (m + e) : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add, add_comm]
        have hpow_me1 : ((p ^ (m + 1 + e) : ℕ) : ℤ) = ((p ^ (m + e) : ℕ) : ℤ) * (p : ℤ) := by
          have : m + 1 + e = m + e + 1 := by omega
          rw [this, pow_succ, Nat.cast_mul]
        have hps : (p : ℤ) ∣ d₁ * s := by
          rw [hd₁_eq, hpow_me1] at hterm1
          rcases hterm1 with ⟨w, hw⟩
          have hpme_ne : ((p ^ (m + e) : ℕ) : ℤ) ≠ 0 := by
            exact_mod_cast pow_ne_zero (m + e) hp.ne_zero
          refine ⟨w, ?_⟩
          apply mul_left_cancel₀ hpme_ne
          linear_combination hw - d₁ * s * hpow_me
        rcases int_prime_dvd_mul_of_prime hp hps with hbad | hs_dvd
        · exact (hnd₁ hbad).elim
        · rcases hs_dvd with ⟨u, hu⟩
          rw [Int.modEq_iff_dvd]
          refine ⟨u, ?_⟩
          rw [hs, hu, pow_succ, Nat.cast_mul]
          ring
  exact hstep k hk le_rfl

/-- **K. Hensel's (1897) Singular-Derivative Root Lifting Theorem (`∃!`).** If `v_p(f'(a₀)) = e`
and `p ^ (2 * e + 1) ∣ f(a₀)`, then for every `k ≥ e + 1` there exists a unique `r : Fin (p ^ k)`
with `(r.val : ℤ) ≡ a₀ [ZMOD p ^ (e + 1)]` and `p ^ (k + e) ∣ f(r.val)` (which equals
`henselSingularSeq p e f a₀ (k - (e + 1))` and in particular satisfies `p ^ k ∣ f(r.val)`). -/
theorem existsUnique_hensel_singular_lift {p e : ℕ} (hp : p.Prime) (f : Polynomial ℤ) (a₀ : ℤ)
    (hde : p ^ e ∣ (f.derivative.eval a₀).natAbs)
    (hde_succ : ¬ p ^ (e + 1) ∣ (f.derivative.eval a₀).natAbs)
    (hroot : ((p ^ (2 * e + 1) : ℕ) : ℤ) ∣ f.eval a₀)
    {k : ℕ} (hk : e + 1 ≤ k) :
    ∃! r : Fin (p ^ k),
      (r.val : ℤ) ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] ∧
        ((p ^ (k + e) : ℕ) : ℤ) ∣ f.eval (r.val : ℤ) := by
  have hk_eq : e + 1 + (k - (e + 1)) = k := by omega
  rcases henselSingularSeq_spec hp f a₀ hde hde_succ hroot (k - (e + 1)) with
    ⟨h0, hlt, hcongr, hdvd, _⟩
  rw [hk_eq] at hlt hdvd
  set a := henselSingularSeq p e f a₀ (k - (e + 1))
  have ha_nat : a.toNat < p ^ k := by omega
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg h0
  refine ⟨⟨a.toNat, ha_nat⟩, ⟨by simpa [ha_cast] using hcongr, by simpa [ha_cast] using hdvd⟩, ?_⟩
  rintro r ⟨hr_mod, hr_dvd⟩
  exact fin_eq_of_modEq_lt (pow_pos hp.pos k) h0 hlt
    (singular_lift_modEq_unique hp f hde hde_succ hk hr_mod hcongr hr_dvd hdvd)

/-- Coherent-tower existence and uniqueness for singular-derivative Hensel lifting: every
coherent sequence `(x_k)_{k ≥ 1}` of `mod p ^ k` roots matching `a₀` modulo `p ^ (e + 1)` agrees
modulo `p ^ k` with `henselSingularSeq` for every `k ≥ e + 1` (yielding `p ^ k ∣ f(r)` as well). -/
theorem hensel_singular_tower_unique {p e : ℕ} (hp : p.Prime) (f : Polynomial ℤ) (a₀ : ℤ)
    (hde : p ^ e ∣ (f.derivative.eval a₀).natAbs)
    (hde_succ : ¬ p ^ (e + 1) ∣ (f.derivative.eval a₀).natAbs)
    (hroot : ((p ^ (2 * e + 1) : ℕ) : ℤ) ∣ f.eval a₀) :
    (∀ k : ℕ, e + 1 ≤ k →
      henselSingularSeq p e f a₀ (k - (e + 1)) ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] ∧
      ((p ^ k : ℕ) : ℤ) ∣ f.eval (henselSingularSeq p e f a₀ (k - (e + 1))) ∧
      henselSingularSeq p e f a₀ (k + 1 - (e + 1)) ≡
        henselSingularSeq p e f a₀ (k - (e + 1)) [ZMOD ((p ^ k : ℕ) : ℤ)]) ∧
    (∀ x : ℕ → ℤ,
      (∀ m : ℕ, 1 ≤ m → x (m + 1) ≡ x m [ZMOD ((p ^ m : ℕ) : ℤ)]) →
      x (e + 1) ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] →
      (∀ m : ℕ, 1 ≤ m → ((p ^ m : ℕ) : ℤ) ∣ f.eval (x m)) →
      ∀ k : ℕ, e + 1 ≤ k →
        x k ≡ henselSingularSeq p e f a₀ (k - (e + 1)) [ZMOD ((p ^ k : ℕ) : ℤ)]) := by
  constructor
  · intro k hk
    have hk_eq : e + 1 + (k - (e + 1)) = k := by omega
    have hk1_eq : k + 1 - (e + 1) = k - (e + 1) + 1 := by omega
    rcases henselSingularSeq_spec hp f a₀ hde hde_succ hroot (k - (e + 1)) with
      ⟨_, _, hcongr, hdvd, hcoh⟩
    rw [hk_eq] at hdvd hcoh
    rw [hk1_eq]
    exact ⟨hcongr, dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_add_right k e)) hdvd,
      hcoh⟩
  · intro x hcoh hx0 hxroot k hk
    have hshift : ∀ m t : ℕ, 1 ≤ m → x (m + t) ≡ x m [ZMOD ((p ^ m : ℕ) : ℤ)] := by
      intro m t hm
      induction t with
      | zero => exact Int.ModEq.refl _
      | succ t iht =>
        have hstep := int_modEq_of_modEq_pow (by omega : m ≤ m + t) (hcoh (m + t) (by omega))
        exact hstep.trans iht
    have hxk_e1 : x k ≡ a₀ [ZMOD ((p ^ (e + 1) : ℕ) : ℤ)] := by
      have h1 := hshift (e + 1) (k - (e + 1)) (by omega)
      have h2 : e + 1 + (k - (e + 1)) = k := by omega
      rw [h2] at h1
      exact h1.trans hx0
    have hxke_xk : x (k + e) ≡ x k [ZMOD ((p ^ k : ℕ) : ℤ)] := hshift k e (by omega)
    have hinv := singular_mod_invariance f hde hde_succ hk hxk_e1 hxke_xk
    rw [Int.modEq_iff_dvd] at hinv
    rcases hinv with ⟨w, hw⟩
    rcases hxroot (k + e) (by omega) with ⟨z, hz⟩
    have hxk_dvd : ((p ^ (k + e) : ℕ) : ℤ) ∣ f.eval (x k) := ⟨z + w, by linarith⟩
    have hk_eq : e + 1 + (k - (e + 1)) = k := by omega
    rcases henselSingularSeq_spec hp f a₀ hde hde_succ hroot (k - (e + 1)) with
      ⟨_, _, ha_congr, ha_dvd, _⟩
    rw [hk_eq] at ha_dvd
    exact singular_lift_modEq_unique hp f hde hde_succ hk hxk_e1 ha_congr hxk_dvd ha_dvd

/-- Computable exact exponent of `p ≥ 2` dividing a nonzero natural number `n` (`0` if `p < 2`
or `n = 0`), implemented via structural `Nat.rec` fuel recursion so it is `@[expose]` and
kernel-reducible via `decide` (unlike Mathlib's well-founded `padicValNat` in
`Mathlib.Data.Nat.PadicValNat`). -/
@[expose] def henselNatPrimeExp (p n : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 0)
    (fun _ ih m => if 2 ≤ p ∧ 0 < m ∧ p ∣ m then 1 + ih (m / p) else 0)
    n) n

private theorem henselNatPrimeExp_rec_step {p fuel f' m : ℕ} (hf : fuel = f' + 1)
    (hcond : 2 ≤ p ∧ 0 < m ∧ p ∣ m) :
    (Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun _ => 0)
      (fun _ ih k => if 2 ≤ p ∧ 0 < k ∧ p ∣ k then 1 + ih (k / p) else 0)
      fuel) m =
    1 + (Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun _ => 0)
      (fun _ ih k => if 2 ≤ p ∧ 0 < k ∧ p ∣ k then 1 + ih (k / p) else 0)
      f') (m / p) := by
  subst hf
  dsimp only
  exact ite_eq_left hcond

private theorem henselNatPrimeExp_fuel_eq (p : ℕ) :
    ∀ m fuel : ℕ, m ≤ fuel →
      (Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 0)
        (fun _ ih k => if 2 ≤ p ∧ 0 < k ∧ p ∣ k then 1 + ih (k / p) else 0)
        fuel) m =
      (Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 0)
        (fun _ ih k => if 2 ≤ p ∧ 0 < k ∧ p ∣ k then 1 + ih (k / p) else 0)
        m) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro fuel hmf
    by_cases hcond : 2 ≤ p ∧ 0 < m ∧ p ∣ m
    · rcases hcond with ⟨hp2, hm0, hpm⟩
      obtain ⟨f', hf_eq⟩ : ∃ f', fuel = f' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      obtain ⟨m', hm_eq⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hdiv_lt : m / p < m := Nat.div_lt_self hm0 hp2
      rw [henselNatPrimeExp_rec_step hf_eq ⟨hp2, hm0, hpm⟩,
        henselNatPrimeExp_rec_step hm_eq ⟨hp2, hm0, hpm⟩,
        ih (m / p) hdiv_lt f' (by omega), ih (m / p) hdiv_lt m' (by omega)]
    · cases fuel with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0
        rfl
      | succ f' =>
        cases m with
        | zero => dsimp only; exact ite_eq_right hcond
        | succ m' => dsimp only; rw [ite_eq_right hcond, ite_eq_right hcond]

private theorem henselNatPrimeExp_eq (p n : ℕ) :
    henselNatPrimeExp p n =
      if 2 ≤ p ∧ 0 < n ∧ p ∣ n then 1 + henselNatPrimeExp p (n / p) else 0 := by
  by_cases hcond : 2 ≤ p ∧ 0 < n ∧ p ∣ n
  · rcases hcond with ⟨hp2, hn0, hpn⟩
    obtain ⟨n', hn_eq⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hdiv_lt : n / p < n := Nat.div_lt_self hn0 hp2
    rw [ite_eq_left ⟨hp2, hn0, hpn⟩]
    unfold henselNatPrimeExp
    rw [henselNatPrimeExp_rec_step hn_eq ⟨hp2, hn0, hpn⟩,
      henselNatPrimeExp_fuel_eq p (n / p) n' (by omega)]
  · rw [ite_eq_right hcond]
    unfold henselNatPrimeExp
    cases n with
    | zero => rfl
    | succ n' => dsimp only; exact ite_eq_right hcond

private theorem henselNatPrimeExp_nat_spec {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 →
      p ^ henselNatPrimeExp p n ∣ n ∧ ¬ p ∣ (n / p ^ henselNatPrimeExp p n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rw [henselNatPrimeExp_eq p n]
    by_cases hpn : p ∣ n
    · have hcond : 2 ≤ p ∧ 0 < n ∧ p ∣ n := ⟨hp.two_le, Nat.pos_of_ne_zero hn, hpn⟩
      rw [ite_eq_left hcond]
      have hdiv_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.two_le
      have hdiv_ne : n / p ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hpn
        rw [h0, mul_zero] at this
        exact hn this.symm
      rcases ih (n / p) hdiv_lt hdiv_ne with ⟨hdvd, hndvd⟩
      set e := henselNatPrimeExp p (n / p)
      have heq_mul : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
      have hp1 : p ^ (1 + e) = p * p ^ e := by rw [pow_add, pow_one]
      constructor
      · rw [hp1]
        conv_rhs => rw [heq_mul]
        exact Nat.mul_dvd_mul_left p hdvd
      · have hquot : n / p ^ (1 + e) = (n / p) / p ^ e := by
          rw [hp1, ← Nat.div_div_eq_div_mul]
        rw [hquot]
        exact hndvd
    · have hcond : ¬ (2 ≤ p ∧ 0 < n ∧ p ∣ n) := fun h => hpn h.right.right
      simp only [hcond, ite_false, pow_zero, Nat.div_one]
      exact ⟨one_dvd n, hpn⟩

private theorem henselNatPrimeExp_unique {p n e : ℕ} (hp : p.Prime)
    (h1 : p ^ e ∣ n) (h2 : ¬ p ∣ (n / p ^ e)) : henselNatPrimeExp p n = e := by
  have hn : n ≠ 0 := by
    intro h0
    subst h0
    simp at h2
  rcases henselNatPrimeExp_nat_spec hp n hn with ⟨hd1, hnd1⟩
  set e' := henselNatPrimeExp p n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc : e' + 1 ≤ e := hlt
    have hd_succ : p ^ (e' + 1) ∣ n := dvd_trans (Nat.pow_dvd_pow p hsucc) h1
    rcases hd_succ with ⟨q, hq⟩
    have : n / p ^ e' = p * q := by
      have hpow_pos : 0 < p ^ e' := pow_pos hp.pos e'
      rw [hq, pow_succ, mul_assoc, Nat.mul_div_right _ hpow_pos]
    exact hnd1 ⟨q, this⟩
  · have hsucc : e + 1 ≤ e' := hgt
    have hd_succ : p ^ (e + 1) ∣ n := dvd_trans (Nat.pow_dvd_pow p hsucc) hd1
    rcases hd_succ with ⟨q, hq⟩
    have : n / p ^ e = p * q := by
      have hpow_pos : 0 < p ^ e := pow_pos hp.pos e
      rw [hq, pow_succ, mul_assoc, Nat.mul_div_right _ hpow_pos]
    exact h2 ⟨q, this⟩

private theorem henselNatPrimeExp_mul {p m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : n ≠ 0) :
    henselNatPrimeExp p (m * n) = henselNatPrimeExp p m + henselNatPrimeExp p n := by
  rcases henselNatPrimeExp_nat_spec hp m hm with ⟨hm1, hm2⟩
  rcases henselNatPrimeExp_nat_spec hp n hn with ⟨hn1, hn2⟩
  set em := henselNatPrimeExp p m
  set en := henselNatPrimeExp p n
  have h1 : p ^ (em + en) ∣ m * n := by
    rw [pow_add]
    exact Nat.mul_dvd_mul hm1 hn1
  have hquot : (m * n) / p ^ (em + en) = (m / p ^ em) * (n / p ^ en) := by
    have hpow_pos : 0 < p ^ (em + en) := pow_pos hp.pos _
    apply Nat.eq_of_mul_eq_mul_left hpow_pos
    rw [Nat.mul_div_cancel' h1, pow_add]
    calc
      m * n = (p ^ em * (m / p ^ em)) * (p ^ en * (n / p ^ en)) := by
        rw [Nat.mul_div_cancel' hm1, Nat.mul_div_cancel' hn1]
      _ = p ^ em * p ^ en * (m / p ^ em * (n / p ^ en)) := by ring
  have h2 : ¬ p ∣ (m * n) / p ^ (em + en) := by
    rw [hquot]
    intro hbad
    rcases hp.dvd_mul.mp hbad with hbm | hbn
    · exact hm2 hbm
    · exact hn2 hbn
  exact henselNatPrimeExp_unique hp h1 h2

/-- Computable sign-preserving `p`-free part of an integer `a`. -/
@[expose] def henselIntPrimeFree (p : ℕ) (a : ℤ) : ℤ :=
  a / (((p ^ henselNatPrimeExp p a.natAbs : ℕ) : ℤ))

/-- Exact factorization, prime-coprimality, and multiplicativity of `henselNatPrimeExp` and
`henselIntPrimeFree` for every prime `p` and nonzero integers `a, b`. -/
theorem henselIntPrimeFree_spec {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    henselNatPrimeExp p 0 = 0 ∧
      a = ((p ^ henselNatPrimeExp p a.natAbs : ℕ) : ℤ) * henselIntPrimeFree p a ∧
      ¬ (p : ℤ) ∣ henselIntPrimeFree p a ∧
      (0 < a ↔ 0 < henselIntPrimeFree p a) ∧
      henselNatPrimeExp p (a * b).natAbs =
        henselNatPrimeExp p a.natAbs + henselNatPrimeExp p b.natAbs ∧
      henselIntPrimeFree p (a * b) = henselIntPrimeFree p a * henselIntPrimeFree p b := by
  have h0 : henselNatPrimeExp p 0 = 0 := by
    rw [henselNatPrimeExp_eq]
    simp
  have ha_nat : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hb_nat : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hfac_of : ∀ x : ℤ, x ≠ 0 →
      x = ((p ^ henselNatPrimeExp p x.natAbs : ℕ) : ℤ) * henselIntPrimeFree p x := by
    intro x hx
    rcases henselNatPrimeExp_nat_spec hp x.natAbs (Int.natAbs_ne_zero.mpr hx) with ⟨hxd, _⟩
    exact (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hxd)).symm
  rcases henselNatPrimeExp_nat_spec hp a.natAbs ha_nat with ⟨had, hand⟩
  have hfac := hfac_of a ha
  have hnd_u : ¬ (p : ℤ) ∣ henselIntPrimeFree p a := by
    intro hbad
    rcases hbad with ⟨w, hw⟩
    have hpow_ne : ((p ^ henselNatPrimeExp p a.natAbs : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast pow_ne_zero _ hp.ne_zero
    have hnat_u :
        (henselIntPrimeFree p a).natAbs = a.natAbs / p ^ henselNatPrimeExp p a.natAbs := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (henselNatPrimeExp p a.natAbs))
      rw [Nat.mul_div_cancel' had]
      have h1 := congrArg Int.natAbs hfac
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1.symm
    have : p ∣ (henselIntPrimeFree p a).natAbs := Int.natCast_dvd.mp ⟨w, hw⟩
    rw [hnat_u] at this
    exact hand this
  have hpos_pow : (0 : ℤ) < ((p ^ henselNatPrimeExp p a.natAbs : ℕ) : ℤ) := by
    exact_mod_cast pow_pos hp.pos _
  have hsign : 0 < a ↔ 0 < henselIntPrimeFree p a := by
    constructor
    · intro hpa
      by_contra hle
      push Not at hle
      have : a ≤ 0 := by rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos_pow) hle
      omega
    · intro hpu
      rw [hfac]
      exact mul_pos hpos_pow hpu
  have hmul_exp : henselNatPrimeExp p (a * b).natAbs =
      henselNatPrimeExp p a.natAbs + henselNatPrimeExp p b.natAbs := by
    rw [Int.natAbs_mul]
    exact henselNatPrimeExp_mul hp ha_nat hb_nat
  have hmul_free : henselIntPrimeFree p (a * b) =
      henselIntPrimeFree p a * henselIntPrimeFree p b := by
    have hfb := hfac_of b hb
    have hfab := hfac_of (a * b) (mul_ne_zero ha hb)
    have hpow_ne : ((p ^ henselNatPrimeExp p (a * b).natAbs : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast pow_ne_zero _ hp.ne_zero
    apply mul_left_cancel₀ hpow_ne
    rw [← hfab, hmul_exp, pow_add, Nat.cast_mul]
    calc
      a * b = (((p ^ henselNatPrimeExp p a.natAbs : ℕ) : ℤ) * henselIntPrimeFree p a) *
          (((p ^ henselNatPrimeExp p b.natAbs : ℕ) : ℤ) * henselIntPrimeFree p b) := by
        rw [← hfac, ← hfb]
      _ = ((p ^ henselNatPrimeExp p a.natAbs : ℕ) : ℤ) *
            ((p ^ henselNatPrimeExp p b.natAbs : ℕ) : ℤ) *
            (henselIntPrimeFree p a * henselIntPrimeFree p b) := by ring
  exact ⟨h0, hfac, hnd_u, hsign, hmul_exp, hmul_free⟩

/-- **Odd-prime `p`-adic square characterization (`iff`).** For any odd prime `p` and `p ∤ a`,
`a` is a square modulo every `p ^ k` (`k ≥ 1`) iff `a` is a square modulo `p`. -/
theorem oddPrime_sq_modEq_pow_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, a ≡ x ^ 2 [ZMOD ((p ^ k : ℕ) : ℤ)]) ↔
      ∃ x : ℤ, a ≡ x ^ 2 [ZMOD (p : ℤ)] := by
  constructor
  · intro hall
    simpa using hall 1 le_rfl
  · rintro ⟨x₀, hx₀⟩ k hk
    set f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a
    have hroot : (p : ℤ) ∣ f.eval x₀ := by
      rw [Int.modEq_iff_dvd] at hx₀
      simpa [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        using hx₀
    have hderiv_eval : f.derivative.eval x₀ = 2 * x₀ := by
      simp [f, Polynomial.derivative_pow]
    have hnd2 : ¬ (p : ℤ) ∣ 2 := by
      intro hbad
      have h2nat : p ∣ 2 := Int.natCast_dvd.mp hbad
      rcases (Nat.prime_two.eq_one_or_self_of_dvd p h2nat) with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2
    have hndx : ¬ (p : ℤ) ∣ x₀ := by
      intro hbad
      rw [Int.modEq_iff_dvd] at hx₀
      rcases hx₀ with ⟨q, hq⟩
      rcases hbad with ⟨w, hw⟩
      exact ha ⟨w ^ 2 * (p : ℤ) - q, by rw [hw] at hq; linarith⟩
    have hderiv : ¬ (p : ℤ) ∣ f.derivative.eval x₀ := by
      rw [hderiv_eval]
      intro hbad
      rcases int_prime_dvd_mul_of_prime hp hbad with h1 | h2
      · exact hnd2 h1
      · exact hndx h2
    rcases existsUnique_hensel_simple_lift hp f x₀ hroot hderiv hk with ⟨r, ⟨_, hr_dvd⟩, _⟩
    refine ⟨(r.val : ℤ), ?_⟩
    rw [Int.modEq_iff_dvd]
    simpa [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      using hr_dvd

/-- **Dyadic `2`-adic unit square characterization (`iff`).** An odd integer `a` is a square
modulo every `2 ^ k` (`k ≥ 1`) iff `a % 8 = 1` (covering both positive and negative odd `a`). -/
theorem two_sq_modEq_pow_iff {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) :
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, a ≡ x ^ 2 [ZMOD ((2 ^ k : ℕ) : ℤ)]) ↔ a % 8 = 1 := by
  constructor
  · intro hall
    rcases hall 3 (by decide) with ⟨x, hx⟩
    have hx_mod : a % 8 = x ^ 2 % 8 := hx
    have ha_odd : a % 2 = 1 := by omega
    have hsq : ∀ r : ℤ, 0 ≤ r → r < 8 → r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by
      intro r hr0 hr8
      interval_cases r <;> decide
    have hx8 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
      have : x ^ 2 ≡ (x % 8) ^ 2 [ZMOD 8] := (Int.mod_modEq x 8).symm.pow 2
      exact this
    rcases hsq (x % 8) (by omega) (by omega) with h0 | h1 | h4
    · omega
    · omega
    · omega
  · intro ha8 k hk
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, ?_⟩
      rw [Int.modEq_iff_dvd]
      omega
    · have hk2 : 1 + 1 ≤ k := by omega
      set f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a
      have hderiv_eval : f.derivative.eval 1 = 2 := by
        simp [f, Polynomial.derivative_pow]
      have hde : 2 ^ 1 ∣ (f.derivative.eval 1).natAbs := by rw [hderiv_eval]; decide
      have hde_succ : ¬ 2 ^ (1 + 1) ∣ (f.derivative.eval 1).natAbs := by
        rw [hderiv_eval]; decide
      have hroot : ((2 ^ (2 * 1 + 1) : ℕ) : ℤ) ∣ f.eval 1 := by
        simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        omega
      rcases existsUnique_hensel_singular_lift Nat.prime_two f 1 hde hde_succ hroot hk2 with
        ⟨r, ⟨_, hr_dvd⟩, _⟩
      refine ⟨(r.val : ℤ), ?_⟩
      rw [Int.modEq_iff_dvd]
      have hdvd_k : ((2 ^ k : ℕ) : ℤ) ∣ f.eval (r.val : ℤ) :=
        dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_succ k)) hr_dvd
      simpa [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        using hdvd_k

/-- **Complete `p`-adic square criterion (`iff`) for all primes `p` and all nonzero `a : ℤ`.** -/
theorem nonzero_int_sq_modEq_prime_pow_iff {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, a ≡ x ^ 2 [ZMOD ((p ^ k : ℕ) : ℤ)]) ↔
      Even (henselNatPrimeExp p a.natAbs) ∧
        if p = 2 then henselIntPrimeFree 2 a % 8 = 1
        else ∃ x : ℤ, henselIntPrimeFree p a ≡ x ^ 2 [ZMOD (p : ℤ)] := by
  rcases henselIntPrimeFree_spec hp ha ha with ⟨_, hfac, hnd_u, _, _, _⟩
  set α := henselNatPrimeExp p a.natAbs
  set u := henselIntPrimeFree p a
  constructor
  · intro hall
    rcases hall (α + 3) (by omega) with ⟨x₀, hx₀⟩
    rw [Int.modEq_iff_dvd] at hx₀
    have hx₀_ne : x₀ ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow (by decide), zero_sub, dvd_neg, hfac] at hx₀
      have hpow_split : ((p ^ (α + 3) : ℕ) : ℤ) =
          ((p ^ α : ℕ) : ℤ) * ((p ^ 3 : ℕ) : ℤ) := by rw [pow_add, Nat.cast_mul]
      rw [hpow_split] at hx₀
      rcases hx₀ with ⟨w, hw⟩
      have hpa_ne : ((p ^ α : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero α hp.ne_zero
      have hu_eq : u = ((p ^ 3 : ℕ) : ℤ) * w := mul_left_cancel₀ hpa_ne (by linarith)
      exact hnd_u ⟨((p ^ 2 : ℕ) : ℤ) * w, by
        rw [hu_eq, show p ^ 3 = p * p ^ 2 by ring, Nat.cast_mul]; ring⟩
    rcases henselIntPrimeFree_spec hp hx₀_ne hx₀_ne with ⟨_, hfx, hnd_ux, _, _, _⟩
    set β := henselNatPrimeExp p x₀.natAbs
    set ux := henselIntPrimeFree p x₀
    have hα_eq : α = 2 * β := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpa_dvd_x2 : ((p ^ (α + 1) : ℕ) : ℤ) ∣ x₀ ^ 2 := by
          rw [hfx, mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm β 2]
          exact dvd_mul_of_dvd_left
            (by exact_mod_cast Nat.pow_dvd_pow p (by omega : α + 1 ≤ 2 * β)) _
        have hpa_dvd_diff : ((p ^ (α + 1) : ℕ) : ℤ) ∣ x₀ ^ 2 - a :=
          dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : α + 1 ≤ α + 3)) hx₀
        have hpa_dvd_a : ((p ^ (α + 1) : ℕ) : ℤ) ∣ a := by
          have : a = x₀ ^ 2 - (x₀ ^ 2 - a) := by ring
          rw [this]
          exact dvd_sub hpa_dvd_x2 hpa_dvd_diff
        rw [hfac, pow_succ, Nat.cast_mul] at hpa_dvd_a
        rcases hpa_dvd_a with ⟨w, hw⟩
        have hpa_ne : ((p ^ α : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero α hp.ne_zero
        exact hnd_u ⟨w, mul_left_cancel₀ hpa_ne (by linarith)⟩
      · have hpb_dvd_a : ((p ^ (2 * β + 1) : ℕ) : ℤ) ∣ a := by
          rw [hfac]
          exact dvd_mul_of_dvd_left
            (by exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 * β + 1 ≤ α)) _
        have hpb_dvd_diff : ((p ^ (2 * β + 1) : ℕ) : ℤ) ∣ x₀ ^ 2 - a :=
          dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 * β + 1 ≤ α + 3)) hx₀
        have hpb_dvd_x2 : ((p ^ (2 * β + 1) : ℕ) : ℤ) ∣ x₀ ^ 2 := by
          have : x₀ ^ 2 = (x₀ ^ 2 - a) + a := by ring
          rw [this]
          exact dvd_add hpb_dvd_diff hpb_dvd_a
        rw [hfx, mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm β 2, pow_succ, Nat.cast_mul]
          at hpb_dvd_x2
        rcases hpb_dvd_x2 with ⟨w, hw⟩
        have hpb_ne : ((p ^ (2 * β) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
        have hux2 : (p : ℤ) ∣ ux * ux := ⟨w, by
          have := mul_left_cancel₀ hpb_ne (by linarith :
            ((p ^ (2 * β) : ℕ) : ℤ) * ux ^ 2 = ((p ^ (2 * β) : ℕ) : ℤ) * ((p : ℤ) * w))
          linarith [sq ux]⟩
        rcases int_prime_dvd_mul_of_prime hp hux2 with h1 | h2 <;> exact hnd_ux ‹_›
    have heven : Even α := ⟨β, by omega⟩
    have hu_sq : ∀ m : ℕ, 1 ≤ m → ∃ y : ℤ, u ≡ y ^ 2 [ZMOD ((p ^ m : ℕ) : ℤ)] := by
      intro m hm
      rcases hall (2 * β + m) (by omega) with ⟨x, hx⟩
      rw [Int.modEq_iff_dvd] at hx
      have hpb_dvd_x2 : ((p ^ (2 * β) : ℕ) : ℤ) ∣ x ^ 2 := by
        have hd1 : ((p ^ (2 * β) : ℕ) : ℤ) ∣ x ^ 2 - a :=
          dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 * β ≤ 2 * β + m)) hx
        have hd2 : ((p ^ (2 * β) : ℕ) : ℤ) ∣ a := by
          rw [hfac, hα_eq]; exact dvd_mul_right _ _
        have : x ^ 2 = (x ^ 2 - a) + a := by ring
        rw [this]
        exact dvd_add hd1 hd2
      have hpb_dvd_x : ((p ^ β : ℕ) : ℤ) ∣ x := by
        by_cases hx0 : x = 0
        · rw [hx0]; exact dvd_zero _
        · rcases henselIntPrimeFree_spec hp hx0 hx0 with ⟨_, hfx', hnd', _, _, _⟩
          set γ := henselNatPrimeExp p x.natAbs
          have hβ_le_γ : β ≤ γ := by
            by_contra hlt
            push Not at hlt
            have h1 : ((p ^ (2 * γ + 1) : ℕ) : ℤ) ∣ x ^ 2 :=
              dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 * γ + 1 ≤ 2 * β))
                hpb_dvd_x2
            rw [hfx', mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm γ 2, pow_succ, Nat.cast_mul]
              at h1
            rcases h1 with ⟨w, hw⟩
            have hpg_ne : ((p ^ (2 * γ) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
            have hdu : (p : ℤ) ∣ henselIntPrimeFree p x * henselIntPrimeFree p x := ⟨w, by
              have := mul_left_cancel₀ hpg_ne (by linarith :
                ((p ^ (2 * γ) : ℕ) : ℤ) * henselIntPrimeFree p x ^ 2 =
                  ((p ^ (2 * γ) : ℕ) : ℤ) * ((p : ℤ) * w))
              linarith [sq (henselIntPrimeFree p x)]⟩
            rcases int_prime_dvd_mul_of_prime hp hdu with h' | h' <;> exact hnd' h'
          rw [hfx']
          exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.pow_dvd_pow p hβ_le_γ) _
      rcases hpb_dvd_x with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [Int.modEq_iff_dvd]
      rw [hy, mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm β 2, hfac, hα_eq, pow_add,
        Nat.cast_mul] at hx
      rcases hx with ⟨w, hw⟩
      have hpb_ne : ((p ^ (2 * β) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
      refine ⟨w, ?_⟩
      apply mul_left_cancel₀ hpb_ne
      linarith
    refine ⟨heven, ?_⟩
    split_ifs with hp2
    · subst hp2
      exact (two_sq_modEq_pow_iff hnd_u).mp hu_sq
    · exact (oddPrime_sq_modEq_pow_iff hp hp2 hnd_u).mp hu_sq
  · rintro ⟨⟨β, hα⟩, hcond⟩ k hk
    have hu_sq : ∃ y : ℤ, u ≡ y ^ 2 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      split_ifs at hcond with hp2
      · subst hp2
        exact (two_sq_modEq_pow_iff hnd_u).mpr hcond k hk
      · exact (oddPrime_sq_modEq_pow_iff hp hp2 hnd_u).mpr hcond k hk
    rcases hu_sq with ⟨y, hy⟩
    refine ⟨((p ^ β : ℕ) : ℤ) * y, ?_⟩
    rw [Int.modEq_iff_dvd] at hy ⊢
    rcases hy with ⟨w, hw⟩
    refine ⟨((p ^ (β + β) : ℕ) : ℤ) * w, ?_⟩
    have hpow2 : ((p ^ β : ℕ) : ℤ) ^ 2 = ((p ^ (β + β) : ℕ) : ℤ) := by
      rw [pow_add, Nat.cast_mul, sq]
    rw [hfac, hα, mul_pow, hpow2]
    linear_combination ((p ^ (β + β) : ℕ) : ℤ) * hw

/-- Coefficientwise congruence `f ≡ g (mod m)` for integer polynomials. -/
@[expose] def IsPolyCongrMod (m : ℕ) (f g : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, (m : ℤ) ∣ (f - g).coeff i

/-- Canonical monic representative of degree `d` modulo `m`: monic of `natDegree = d` with all
coefficients in `[0, m)`. -/
@[expose] def IsCanonicalMonicLift (m d : ℕ) (g : Polynomial ℤ) : Prop :=
  g.Monic ∧ g.natDegree = d ∧ ∀ i : ℕ, 0 ≤ g.coeff i ∧ g.coeff i < (m : ℤ)

private theorem isPolyCongrMod_iff_map_zmod {p : ℕ} (f g : Polynomial ℤ) :
    IsPolyCongrMod p f g ↔
      f.map (Int.castRingHom (ZMod p)) = g.map (Int.castRingHom (ZMod p)) := by
  constructor
  · intro h
    ext i
    simp only [Polynomial.coeff_map, eq_intCast]
    have hi := h i
    rw [Polynomial.coeff_sub] at hi
    have h0 : (((f.coeff i - g.coeff i : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hi
    push_cast at h0
    exact sub_eq_zero.mp h0
  · intro h i
    have hi := congrArg (fun P => P.coeff i) h
    simp only [Polynomial.coeff_map, eq_intCast] at hi
    rw [Polynomial.coeff_sub]
    have h0 : (((f.coeff i - g.coeff i : ℤ) : ZMod p)) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

private theorem isPolyCongrMod_symm {m : ℕ} {f g : Polynomial ℤ}
    (h : IsPolyCongrMod m f g) : IsPolyCongrMod m g f := by
  intro i
  have hi := h i
  rw [Polynomial.coeff_sub] at hi ⊢
  simpa [neg_sub] using dvd_neg.mpr hi

private theorem isPolyCongrMod_trans {m : ℕ} {f g h : Polynomial ℤ}
    (h1 : IsPolyCongrMod m f g) (h2 : IsPolyCongrMod m g h) : IsPolyCongrMod m f h := by
  intro i
  have hi1 := h1 i
  have hi2 := h2 i
  rw [Polynomial.coeff_sub] at hi1 hi2 ⊢
  have : f.coeff i - h.coeff i = (f.coeff i - g.coeff i) + (g.coeff i - h.coeff i) := by ring
  rw [this]
  exact dvd_add hi1 hi2

private theorem coeff_eq_zero_of_monic_natDegree_gt {R : Type*} [Semiring R] {P : Polynomial R}
    {d i : ℕ} (hd : P.natDegree = d) (hi : d < i) : P.coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hi)

private theorem coeff_sum_range_C_mul_X_pow (n : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j).coeff i =
      if i < n then c i else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hik : i < k
    · have hne : i ≠ k := Nat.ne_of_lt hik
      simp [hik, hne, Nat.lt_succ_of_lt hik]
    · by_cases heq : i = k
      · subst heq; simp
      · have hnot : ¬ i < k + 1 := by omega
        simp [hik, heq, hnot]

private theorem canonical_poly_of_coeffs {m d : ℕ} (hm : 1 < m) (c : ℕ → ℤ)
    (hc : ∀ i < d, 0 ≤ c i ∧ c i < (m : ℤ)) :
    let g : Polynomial ℤ :=
      Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (c i) * Polynomial.X ^ i
    IsCanonicalMonicLift m d g ∧
      (∀ i < d, g.coeff i = c i) ∧ g.coeff d = 1 ∧ (∀ i, d < i → g.coeff i = 0) := by
  intro g
  have hsum_coeff : ∀ i : ℕ,
      (∑ j ∈ Finset.range d, Polynomial.C (c j) * Polynomial.X ^ j).coeff i =
        if i < d then c i else 0 :=
    coeff_sum_range_C_mul_X_pow d c
  have hg_coeff : ∀ i : ℕ, g.coeff i =
      (if i = d then 1 else 0) + (if i < d then c i else 0) := by
    intro i
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff]
  have hlt : ∀ i < d, g.coeff i = c i := by
    intro i hi
    rw [hg_coeff, ite_eq_right (ne_of_lt hi), ite_eq_left hi, zero_add]
  have heq_d : g.coeff d = 1 := by
    rw [hg_coeff, ite_eq_left rfl, ite_eq_right (lt_irrefl d), add_zero]
  have hgt : ∀ i, d < i → g.coeff i = 0 := by
    intro i hi
    rw [hg_coeff, ite_eq_right (ne_of_gt hi), ite_eq_right (not_lt_of_gt hi), add_zero]
  have hdeg : g.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [heq_d]; decide)
  have hmonic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, heq_d]
  have hrange : ∀ i : ℕ, 0 ≤ g.coeff i ∧ g.coeff i < (m : ℤ) := by
    intro i
    rcases lt_trichotomy i d with h1 | rfl | h3
    · rw [hlt i h1]; exact hc i h1
    · rw [heq_d]; exact ⟨by decide, by exact_mod_cast hm⟩
    · rw [hgt i h3]; exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < m)⟩
  exact ⟨⟨hmonic, hdeg, hrange⟩, hlt, heq_d, hgt⟩

/-- **Hensel–Zassenhaus Monic Polynomial Factorization Lifting Theorem (`∃!`).** If `f, g₀ ∈ ℤ[X]`
are monic, `f ≡ g₀ * h₀ (mod p)`, and the reductions of `g₀, h₀` modulo prime `p` are coprime in
`(ZMod p)[X]`, then for every `k ≥ 1` there exists a unique pair `(g_k, h_k)` of canonical monic
lifts modulo `p ^ k` of degrees `g₀.natDegree` and `f.natDegree - g₀.natDegree` matching `(g₀, h₀)`
modulo `p` and satisfying `f ≡ g_k * h_k (mod p ^ k)`. -/
theorem existsUnique_hensel_zassenhaus_lift {p : ℕ} (hp : p.Prime)
    (f g₀ h₀ : Polynomial ℤ) (hf : f.Monic) (hg₀ : g₀.Monic)
    (hfac : IsPolyCongrMod p f (g₀ * h₀))
    (hcop : IsCoprime (g₀.map (Int.castRingHom (ZMod p))) (h₀.map (Int.castRingHom (ZMod p))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃! gh : Polynomial ℤ × Polynomial ℤ,
      IsCanonicalMonicLift (p ^ k) g₀.natDegree gh.fst ∧
        IsCanonicalMonicLift (p ^ k) (f.natDegree - g₀.natDegree) gh.snd ∧
        IsPolyCongrMod p gh.fst g₀ ∧
        IsPolyCongrMod p gh.snd h₀ ∧
        IsPolyCongrMod (p ^ k) f (gh.fst * gh.snd) := by
  have : Fact p.Prime := ⟨hp⟩
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set n := f.natDegree
  set dg := g₀.natDegree
  set dh := n - dg
  set fbar := f.map φ
  set gbar := g₀.map φ
  set hbar := h₀.map φ
  have hfbar_monic : fbar.Monic := hf.map φ
  have hgbar_monic : gbar.Monic := hg₀.map φ
  have hfbar_deg : fbar.natDegree = n := hf.natDegree_map φ
  have hgbar_deg : gbar.natDegree = dg := hg₀.natDegree_map φ
  have hfac_bar : fbar = gbar * hbar := by
    have h := (isPolyCongrMod_iff_map_zmod f (g₀ * h₀)).mp hfac
    simpa [fbar, gbar, hbar, Polynomial.map_mul] using h
  have hhbar_ne : hbar ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac_bar
    exact hfbar_monic.ne_zero hfac_bar
  have hdeg_sum : n = dg + hbar.natDegree := by
    rw [← hfbar_deg, hfac_bar, Polynomial.natDegree_mul hgbar_monic.ne_zero hhbar_ne, hgbar_deg]
  have hdh_eq : dh = hbar.natDegree := by omega
  have hdg_add_dh : dg + dh = n := by omega
  have hhbar_monic : hbar.Monic := by
    have h1 : fbar.leadingCoeff = gbar.leadingCoeff * hbar.leadingCoeff := by
      rw [hfac_bar, Polynomial.leadingCoeff_mul]
    rw [hfbar_monic.leadingCoeff, hgbar_monic.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hexist : ∀ m : ℕ, 1 ≤ m →
      ∃ g h : Polynomial ℤ,
        IsCanonicalMonicLift (p ^ m) dg g ∧
        IsCanonicalMonicLift (p ^ m) dh h ∧
        IsPolyCongrMod p g g₀ ∧
        IsPolyCongrMod p h h₀ ∧
        IsPolyCongrMod (p ^ m) f (g * h) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ihm =>
      cases m with
      | zero =>
        simp only [zero_add, pow_one]
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        rcases canonical_poly_of_coeffs (m := p) hp.one_lt (fun i => g₀.coeff i % (p : ℤ))
            (fun i _ => ⟨Int.emod_nonneg _ (ne_of_gt hp_pos), Int.emod_lt_of_pos _ hp_pos⟩) with
          ⟨hg1_can, hg1_lt, hg1_eq, hg1_gt⟩
        rcases canonical_poly_of_coeffs (m := p) hp.one_lt (fun i => h₀.coeff i % (p : ℤ))
            (fun i _ => ⟨Int.emod_nonneg _ (ne_of_gt hp_pos), Int.emod_lt_of_pos _ hp_pos⟩) with
          ⟨hh1_can, hh1_lt, hh1_eq, hh1_gt⟩
        set g₁ : Polynomial ℤ :=
          Polynomial.X ^ dg +
            ∑ i ∈ Finset.range dg, Polynomial.C (g₀.coeff i % (p : ℤ)) * Polynomial.X ^ i
        set h₁ : Polynomial ℤ :=
          Polynomial.X ^ dh +
            ∑ i ∈ Finset.range dh, Polynomial.C (h₀.coeff i % (p : ℤ)) * Polynomial.X ^ i
        have hg1_mod : IsPolyCongrMod p g₁ g₀ := by
          rw [isPolyCongrMod_iff_map_zmod]
          ext i
          simp only [Polynomial.coeff_map, eq_intCast]
          rcases lt_trichotomy i dg with h1 | rfl | h3
          · rw [hg1_lt i h1]
            exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (Int.mod_modEq _ _)
          · rw [hg1_eq, show g₀.coeff dg = 1 from hg₀.leadingCoeff]
          · rw [hg1_gt i h3, coeff_eq_zero_of_monic_natDegree_gt (rfl : g₀.natDegree = dg) h3]
        have hh1_mod : IsPolyCongrMod p h₁ h₀ := by
          rw [isPolyCongrMod_iff_map_zmod]
          ext i
          simp only [Polynomial.coeff_map, eq_intCast]
          rcases lt_trichotomy i dh with h1 | rfl | h3
          · rw [hh1_lt i h1]
            exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (Int.mod_modEq _ _)
          · rw [hh1_eq]
            have hlead : (h₀.coeff dh : ZMod p) = hbar.coeff hbar.natDegree := by
              rw [← hdh_eq, Polynomial.coeff_map]
              rfl
            rw [hlead, show hbar.coeff hbar.natDegree = 1 from hhbar_monic.leadingCoeff]
            simp
          · rw [hh1_gt i h3]
            have hzero : (h₀.coeff i : ZMod p) = hbar.coeff i := by
              rw [Polynomial.coeff_map]; rfl
            rw [hzero, coeff_eq_zero_of_monic_natDegree_gt hdh_eq.symm h3]
            simp
        have hfac1 : IsPolyCongrMod p f (g₁ * h₁) := by
          rw [isPolyCongrMod_iff_map_zmod, Polynomial.map_mul,
            (isPolyCongrMod_iff_map_zmod g₁ g₀).mp hg1_mod,
            (isPolyCongrMod_iff_map_zmod h₁ h₀).mp hh1_mod]
          exact hfac_bar
        exact ⟨g₁, h₁, hg1_can, hh1_can, hg1_mod, hh1_mod, hfac1⟩
      | succ t =>
        set m := t + 1
        rcases ihm (by omega) with ⟨gm, hm_poly, hgm_can, hhm_can, hgm_mod, hhm_mod, hfac_m⟩
        rcases hgm_can with ⟨hgm_monic, hgm_deg, hgm_rng⟩
        rcases hhm_can with ⟨hhm_monic, hhm_deg, hhm_rng⟩
        have hgh_monic : (gm * hm_poly).Monic := hgm_monic.mul hhm_monic
        have hgh_deg : (gm * hm_poly).natDegree = n := by
          rw [hgm_monic.natDegree_mul hhm_monic, hgm_deg, hhm_deg, hdg_add_dh]
        have hdiff_zero_ge : ∀ i, n ≤ i → (f - gm * hm_poly).coeff i = 0 := by
          intro i hi
          rw [Polynomial.coeff_sub]
          rcases eq_or_lt_of_le hi with rfl | hgt
          · rw [show f.coeff n = 1 from hf.leadingCoeff,
              show (gm * hm_poly).coeff n = 1 from by rw [← hgh_deg]; exact hgh_monic.leadingCoeff,
              sub_self]
          · rw [coeff_eq_zero_of_monic_natDegree_gt (rfl : f.natDegree = n) hgt,
              coeff_eq_zero_of_monic_natDegree_gt hgh_deg hgt, sub_self]
        set pm : ℤ := ((p ^ m : ℕ) : ℤ)
        set ePoly : Polynomial ℤ :=
          ∑ i ∈ Finset.range n,
            Polynomial.C ((f - gm * hm_poly).coeff i / pm) * Polynomial.X ^ i
        have he_coeff : ∀ i : ℕ, ePoly.coeff i =
            if i < n then (f - gm * hm_poly).coeff i / pm else 0 :=
          coeff_sum_range_C_mul_X_pow n (fun i => (f - gm * hm_poly).coeff i / pm)
        have hdiff_eq : f - gm * hm_poly = Polynomial.C pm * ePoly := by
          ext i
          rw [Polynomial.coeff_C_mul, he_coeff]
          split_ifs with hi
          · exact (Int.mul_ediv_cancel' (hfac_m i)).symm
          · rw [hdiff_zero_ge i (not_lt.mp hi), mul_zero]
        set ebar := ePoly.map φ
        have hebar_zero_ge : ∀ i, n ≤ i → ebar.coeff i = 0 := by
          intro i hi
          simp only [ebar, Polynomial.coeff_map, he_coeff, ite_eq_right (not_lt_of_ge hi),
            map_zero]
        rcases hcop with ⟨sbar, tbar, hst⟩
        set qbar := (ebar * tbar) /ₘ gbar
        set abar := (ebar * tbar) %ₘ gbar
        set bbar := ebar * sbar + qbar * hbar
        have hab_eq : abar * hbar + bbar * gbar = ebar := by
          have hdiv := Polynomial.modByMonic_add_div (ebar * tbar) gbar
          calc
            abar * hbar + bbar * gbar =
                (abar + gbar * qbar) * hbar + ebar * (sbar * gbar) := by ring
            _ = (ebar * tbar) * hbar + ebar * (sbar * gbar) := by rw [hdiv]
            _ = ebar * (sbar * gbar + tbar * hbar) := by ring
            _ = ebar := by rw [hst, mul_one]
        have habar_zero_ge : ∀ i, dg ≤ i → abar.coeff i = 0 := by
          intro i hi
          have hlt := Polynomial.degree_modByMonic_lt (ebar * tbar) hgbar_monic
          have hdeg_le : gbar.degree = (dg : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hgbar_monic.ne_zero, hgbar_deg]
          rw [hdeg_le] at hlt
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr hi))
        have hbbar_zero_ge : ∀ i, dh ≤ i → bbar.coeff i = 0 := by
          intro i hi
          by_cases hb0 : bbar = 0
          · rw [hb0, Polynomial.coeff_zero]
          · have hah_zero_ge : ∀ j, n ≤ j → (abar * hbar).coeff j = 0 := by
              intro j hj
              by_cases ha0 : abar = 0
              · rw [ha0, zero_mul, Polynomial.coeff_zero]
              · have ha_lt : abar.natDegree < dg := by
                  by_contra hge
                  push Not at hge
                  exact Polynomial.leadingCoeff_ne_zero.mpr ha0 (habar_zero_ge _ hge)
                have hprod_lt : (abar * hbar).natDegree < n := by
                  rw [Polynomial.natDegree_mul ha0 hhbar_ne, ← hdh_eq]
                  omega
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hprod_lt hj)
            have hbg_zero_ge : ∀ j, n ≤ j → (bbar * gbar).coeff j = 0 := by
              intro j hj
              have : bbar * gbar = ebar - abar * hbar := eq_sub_of_add_eq' hab_eq
              rw [this, Polynomial.coeff_sub, hebar_zero_ge j hj, hah_zero_ge j hj, sub_self]
            have hbg_lt : (bbar * gbar).natDegree < n := by
              by_contra hge
              push Not at hge
              have hbg_ne : bbar * gbar ≠ 0 := mul_ne_zero hb0 hgbar_monic.ne_zero
              exact Polynomial.leadingCoeff_ne_zero.mpr hbg_ne (hbg_zero_ge _ hge)
            rw [Polynomial.natDegree_mul hb0 hgbar_monic.ne_zero, hgbar_deg] at hbg_lt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        set Δg : Polynomial ℤ :=
          ∑ i ∈ Finset.range dg, Polynomial.C ((abar.coeff i).val : ℤ) * Polynomial.X ^ i
        set Δh : Polynomial ℤ :=
          ∑ i ∈ Finset.range dh, Polynomial.C ((bbar.coeff i).val : ℤ) * Polynomial.X ^ i
        have hΔg_coeff : ∀ i : ℕ,
            Δg.coeff i = if i < dg then ((abar.coeff i).val : ℤ) else 0 :=
          coeff_sum_range_C_mul_X_pow dg (fun i => ((abar.coeff i).val : ℤ))
        have hΔh_coeff : ∀ i : ℕ,
            Δh.coeff i = if i < dh then ((bbar.coeff i).val : ℤ) else 0 :=
          coeff_sum_range_C_mul_X_pow dh (fun i => ((bbar.coeff i).val : ℤ))
        have hΔg_map : Δg.map φ = abar := by
          ext i
          simp only [Polynomial.coeff_map, hΔg_coeff]
          split_ifs with hi
          · simp [φ]
          · simp [habar_zero_ge i (not_lt.mp hi)]
        have hΔh_map : Δh.map φ = bbar := by
          ext i
          simp only [Polynomial.coeff_map, hΔh_coeff]
          split_ifs with hi
          · simp [φ]
          · simp [hbbar_zero_ge i (not_lt.mp hi)]
        set g_next := gm + Polynomial.C pm * Δg
        set h_next := hm_poly + Polynomial.C pm * Δh
        have hnext_can : ∀ (d : ℕ) (q Δ : Polynomial ℤ) (qbar : Polynomial (ZMod p)),
            q.Monic → q.natDegree = d →
            (∀ i : ℕ, 0 ≤ q.coeff i ∧ q.coeff i < pm) →
            (∀ i : ℕ, Δ.coeff i = if i < d then ((qbar.coeff i).val : ℤ) else 0) →
            IsCanonicalMonicLift (p ^ (m + 1)) d (q + Polynomial.C pm * Δ) := by
          intro d q Δ qbar hq_monic hq_deg hq_rng hΔ_coeff
          have hcoeff : ∀ i : ℕ, (q + Polynomial.C pm * Δ).coeff i = q.coeff i + pm * Δ.coeff i :=
            fun i => by simp
          have hgt : ∀ i, d < i → (q + Polynomial.C pm * Δ).coeff i = 0 := by
            intro i hi
            rw [hcoeff, coeff_eq_zero_of_monic_natDegree_gt hq_deg hi, hΔ_coeff,
              ite_eq_right (not_lt_of_gt hi), mul_zero, add_zero]
          have heq_d : (q + Polynomial.C pm * Δ).coeff d = 1 := by
            rw [hcoeff, show q.coeff d = 1 from by rw [← hq_deg]; exact hq_monic.leadingCoeff,
              hΔ_coeff, ite_eq_right (lt_irrefl d), mul_zero, add_zero]
          have hdeg : (q + Polynomial.C pm * Δ).natDegree = d := by
            apply le_antisymm
            · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt
            · exact Polynomial.le_natDegree_of_ne_zero (by rw [heq_d]; decide)
          have hmonic : (q + Polynomial.C pm * Δ).Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, heq_d]
          have hrng : ∀ i : ℕ, 0 ≤ (q + Polynomial.C pm * Δ).coeff i ∧
              (q + Polynomial.C pm * Δ).coeff i < ((p ^ (m + 1) : ℕ) : ℤ) := by
            intro i
            rw [hcoeff, hΔ_coeff]
            rcases hq_rng i with ⟨h0, hlt⟩
            have hpm_pos : (0 : ℤ) < pm := by dsimp only [pm]; exact_mod_cast pow_pos hp.pos m
            have hpm1 : ((p ^ (m + 1) : ℕ) : ℤ) = pm * (p : ℤ) := by rw [pow_succ, Nat.cast_mul]
            split_ifs with hi
            · have hv_lt : ((qbar.coeff i).val : ℤ) ≤ (p : ℤ) - 1 := by
                have := (qbar.coeff i).val_lt; omega
              have hv_0 : (0 : ℤ) ≤ ((qbar.coeff i).val : ℤ) := Int.natCast_nonneg _
              exact ⟨by nlinarith, by rw [hpm1]; nlinarith⟩
            · rw [mul_zero, add_zero, hpm1]
              have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
              exact ⟨h0, by nlinarith⟩
          exact ⟨hmonic, hdeg, hrng⟩
        have hg_next_can : IsCanonicalMonicLift (p ^ (m + 1)) dg g_next :=
          hnext_can dg gm Δg abar hgm_monic hgm_deg hgm_rng hΔg_coeff
        have hh_next_can : IsCanonicalMonicLift (p ^ (m + 1)) dh h_next :=
          hnext_can dh hm_poly Δh bbar hhm_monic hhm_deg hhm_rng hΔh_coeff
        have hp_dvd_pm : (p : ℤ) ∣ pm :=
          Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.succ_ne_zero t))
        have hnext_mod : ∀ (q Δ q₀ : Polynomial ℤ), IsPolyCongrMod p q q₀ →
            IsPolyCongrMod p (q + Polynomial.C pm * Δ) q₀ := by
          intro q Δ q₀ hq_mod
          apply isPolyCongrMod_trans _ hq_mod
          intro i
          simp only [add_sub_cancel_left, Polynomial.coeff_C_mul]
          exact dvd_mul_of_dvd_left hp_dvd_pm _
        have hg_next_mod : IsPolyCongrMod p g_next g₀ := hnext_mod gm Δg g₀ hgm_mod
        have hh_next_mod : IsPolyCongrMod p h_next h₀ := hnext_mod hm_poly Δh h₀ hhm_mod
        have hfac_next : IsPolyCongrMod (p ^ (m + 1)) f (g_next * h_next) := by
          have hrem_map : (ePoly - Δg * hm_poly - gm * Δh).map φ = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
              hΔg_map, hΔh_map, (isPolyCongrMod_iff_map_zmod gm g₀).mp hgm_mod,
              (isPolyCongrMod_iff_map_zmod hm_poly h₀).mp hhm_mod]
            have : ebar - abar * hbar - gbar * bbar = ebar - (abar * hbar + bbar * gbar) := by ring
            rw [this, hab_eq, sub_self]
          have hrem_dvd : IsPolyCongrMod p (ePoly - Δg * hm_poly - gm * Δh) 0 := by
            rw [isPolyCongrMod_iff_map_zmod, Polynomial.map_zero]
            exact hrem_map
          have hexp_eq : f - g_next * h_next =
              Polynomial.C pm * (ePoly - Δg * hm_poly - gm * Δh) -
                Polynomial.C (pm * pm) * (Δg * Δh) := by
            have hsub : f - g_next * h_next =
                (f - gm * hm_poly) - Polynomial.C pm * (Δg * hm_poly + gm * Δh) -
                  Polynomial.C (pm * pm) * (Δg * Δh) := by
              simp only [g_next, h_next, Polynomial.C_mul]
              ring
            rw [hsub, hdiff_eq]
            ring
          intro i
          rw [hexp_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          have hpm1 : ((p ^ (m + 1) : ℕ) : ℤ) = pm * (p : ℤ) := by
            rw [pow_succ, Nat.cast_mul]
          have h1 : ((p ^ (m + 1) : ℕ) : ℤ) ∣
              pm * (ePoly - Δg * hm_poly - gm * Δh).coeff i := by
            rw [hpm1]
            have hi := hrem_dvd i
            rw [sub_zero] at hi
            exact mul_dvd_mul_left pm hi
          have h2 : ((p ^ (m + 1) : ℕ) : ℤ) ∣ pm * pm * (Δg * Δh).coeff i := by
            rw [hpm1]
            exact dvd_mul_of_dvd_left (mul_dvd_mul_left pm hp_dvd_pm) _
          exact dvd_sub h1 h2
        exact ⟨g_next, h_next, hg_next_can, hh_next_can, hg_next_mod, hh_next_mod, hfac_next⟩
  rcases hexist k hk with ⟨gk, hk_poly, hgk_can, hhk_can, hgk_mod, hhk_mod, hfac_k⟩
  refine ⟨(gk, hk_poly), ⟨hgk_can, hhk_can, hgk_mod, hhk_mod, hfac_k⟩, ?_⟩
  rintro ⟨g₂, h₂⟩ ⟨hg₂_can, hh₂_can, hg₂_mod, hh₂_mod, hfac₂⟩
  have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      IsPolyCongrMod (p ^ m) g₂ gk ∧ IsPolyCongrMod (p ^ m) h₂ hk_poly := by
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ihm =>
      cases m with
      | zero =>
        simp only [zero_add, pow_one]
        exact ⟨isPolyCongrMod_trans hg₂_mod (isPolyCongrMod_symm hgk_mod),
          isPolyCongrMod_trans hh₂_mod (isPolyCongrMod_symm hhk_mod)⟩
      | succ t =>
        set m := t + 1
        rcases ihm (by omega) (by omega) with ⟨hgm, hhm⟩
        set pm : ℤ := ((p ^ m : ℕ) : ℤ)
        set uPoly : Polynomial ℤ :=
          ∑ i ∈ Finset.range dg, Polynomial.C ((g₂ - gk).coeff i / pm) * Polynomial.X ^ i
        set wPoly : Polynomial ℤ :=
          ∑ i ∈ Finset.range dh, Polynomial.C ((h₂ - hk_poly).coeff i / pm) * Polynomial.X ^ i
        have hu_coeff : ∀ i : ℕ, uPoly.coeff i = if i < dg then (g₂ - gk).coeff i / pm else 0 :=
          coeff_sum_range_C_mul_X_pow dg (fun i => (g₂ - gk).coeff i / pm)
        have hw_coeff : ∀ i : ℕ,
            wPoly.coeff i = if i < dh then (h₂ - hk_poly).coeff i / pm else 0 :=
          coeff_sum_range_C_mul_X_pow dh (fun i => (h₂ - hk_poly).coeff i / pm)
        have hsub_eq : ∀ (d : ℕ) (q₁ q₂ u : Polynomial ℤ),
            IsCanonicalMonicLift (p ^ k) d q₁ → IsCanonicalMonicLift (p ^ k) d q₂ →
            IsPolyCongrMod (p ^ m) q₁ q₂ →
            (∀ i : ℕ, u.coeff i = if i < d then (q₁ - q₂).coeff i / pm else 0) →
            q₁ - q₂ = Polynomial.C pm * u := by
          intro d q₁ q₂ u hq₁ hq₂ hmod hu
          ext i
          rw [Polynomial.coeff_C_mul, hu]
          split_ifs with hi
          · exact (Int.mul_ediv_cancel' (hmod i)).symm
          · rw [Polynomial.coeff_sub, mul_zero]
            rcases eq_or_lt_of_le (not_lt.mp hi) with rfl | hgt
            · rw [show q₁.coeff d = 1 from by rw [← hq₁.right.left]; exact hq₁.left.leadingCoeff,
                show q₂.coeff d = 1 from by rw [← hq₂.right.left]; exact hq₂.left.leadingCoeff,
                sub_self]
            · rw [coeff_eq_zero_of_monic_natDegree_gt hq₁.right.left hgt,
                coeff_eq_zero_of_monic_natDegree_gt hq₂.right.left hgt, sub_self]
        have hg_sub_eq : g₂ - gk = Polynomial.C pm * uPoly :=
          hsub_eq dg g₂ gk uPoly hg₂_can hgk_can hgm hu_coeff
        have hh_sub_eq : h₂ - hk_poly = Polynomial.C pm * wPoly :=
          hsub_eq dh h₂ hk_poly wPoly hh₂_can hhk_can hhm hw_coeff
        have hprod_congr : IsPolyCongrMod (p ^ (m + 1)) (g₂ * h₂) (gk * hk_poly) := by
          have hdvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
            exact_mod_cast Nat.pow_dvd_pow p hmk
          intro i
          have h1 := dvd_trans hdvd (hfac₂ i)
          have h2 := dvd_trans hdvd (hfac_k i)
          rw [Polynomial.coeff_sub] at h1 h2 ⊢
          have : (g₂ * h₂).coeff i - (gk * hk_poly).coeff i =
              (f.coeff i - (gk * hk_poly).coeff i) - (f.coeff i - (g₂ * h₂).coeff i) := by ring
          rw [this]
          exact dvd_sub h2 h1
        have hprod_expand : g₂ * h₂ - gk * hk_poly =
            Polynomial.C pm * (uPoly * hk_poly + gk * wPoly) +
              Polynomial.C (pm * pm) * (uPoly * wPoly) := by
          have hg2 : g₂ = gk + Polynomial.C pm * uPoly := by rw [← hg_sub_eq]; abel
          have hh2 : h₂ = hk_poly + Polynomial.C pm * wPoly := by rw [← hh_sub_eq]; abel
          rw [hg2, hh2, Polynomial.C_mul]
          ring
        have hlin_dvd : IsPolyCongrMod p (uPoly * hk_poly + gk * wPoly) 0 := by
          intro i
          rw [sub_zero]
          have hi := hprod_congr i
          rw [hprod_expand, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
            at hi
          have hpm1 : ((p ^ (m + 1) : ℕ) : ℤ) = pm * (p : ℤ) := by rw [pow_succ, Nat.cast_mul]
          have hp_dvd_pm : (p : ℤ) ∣ pm :=
            Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.succ_ne_zero t))
          have hquad : ((p ^ (m + 1) : ℕ) : ℤ) ∣ pm * pm * (uPoly * wPoly).coeff i := by
            rw [hpm1]
            exact dvd_mul_of_dvd_left (mul_dvd_mul_left pm hp_dvd_pm) _
          have hfirst : pm * (p : ℤ) ∣ pm * (uPoly * hk_poly + gk * wPoly).coeff i := by
            rw [← hpm1]
            have : pm * (uPoly * hk_poly + gk * wPoly).coeff i =
                (pm * (uPoly * hk_poly + gk * wPoly).coeff i +
                  pm * pm * (uPoly * wPoly).coeff i) -
                pm * pm * (uPoly * wPoly).coeff i := by ring
            rw [this]
            exact dvd_sub hi hquad
          rcases hfirst with ⟨z, hz⟩
          have hpm_ne : pm ≠ 0 := by
            dsimp only [pm]
            exact_mod_cast pow_ne_zero m hp.ne_zero
          refine ⟨z, ?_⟩
          apply mul_left_cancel₀ hpm_ne
          linarith
        have hlin_bar : uPoly.map φ * hbar + gbar * wPoly.map φ = 0 := by
          have h0 := (isPolyCongrMod_iff_map_zmod _ 0).mp hlin_dvd
          rw [Polynomial.map_zero, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
            (isPolyCongrMod_iff_map_zmod hk_poly h₀).mp hhk_mod,
            (isPolyCongrMod_iff_map_zmod gk g₀).mp hgk_mod] at h0
          exact h0
        have hgbar_dvd_u : gbar ∣ uPoly.map φ := by
          have hdvd_mul : gbar ∣ uPoly.map φ * hbar := by
            refine ⟨-wPoly.map φ, ?_⟩
            linear_combination hlin_bar
          exact hcop.dvd_of_dvd_mul_right hdvd_mul
        have hubar_zero : uPoly.map φ = 0 := by
          by_contra hu_ne
          have hle_deg : gbar.natDegree ≤ (uPoly.map φ).natDegree :=
            Polynomial.natDegree_le_of_dvd hgbar_dvd_u hu_ne
          rw [hgbar_deg] at hle_deg
          have hzero : (uPoly.map φ).coeff (uPoly.map φ).natDegree = 0 := by
            rw [Polynomial.coeff_map, hu_coeff, ite_eq_right (not_lt_of_ge hle_deg), map_zero]
          exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne hzero
        have hwbar_zero : wPoly.map φ = 0 := by
          rw [hubar_zero, zero_mul, zero_add] at hlin_bar
          rcases mul_eq_zero.mp hlin_bar with hbad | hw0
          · exact (hgbar_monic.ne_zero hbad).elim
          · exact hw0
        have hu_p : IsPolyCongrMod p uPoly 0 := by
          rw [isPolyCongrMod_iff_map_zmod, Polynomial.map_zero]; exact hubar_zero
        have hw_p : IsPolyCongrMod p wPoly 0 := by
          rw [isPolyCongrMod_iff_map_zmod, Polynomial.map_zero]; exact hwbar_zero
        have hpm1 : ((p ^ (m + 1) : ℕ) : ℤ) = pm * (p : ℤ) := by rw [pow_succ, Nat.cast_mul]
        constructor
        · intro i
          rw [hg_sub_eq, Polynomial.coeff_C_mul, hpm1]
          have hi := hu_p i
          rw [sub_zero] at hi
          exact mul_dvd_mul_left pm hi
        · intro i
          rw [hh_sub_eq, Polynomial.coeff_C_mul, hpm1]
          have hi := hw_p i
          rw [sub_zero] at hi
          exact mul_dvd_mul_left pm hi
  rcases hstep k hk le_rfl with ⟨hg_eq, hh_eq⟩
  have hpk_pos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hcanon_eq : ∀ (d : ℕ) (q₁ q₂ : Polynomial ℤ),
      IsCanonicalMonicLift (p ^ k) d q₁ → IsCanonicalMonicLift (p ^ k) d q₂ →
      IsPolyCongrMod (p ^ k) q₁ q₂ → q₁ = q₂ := by
    intro d q₁ q₂ hq₁ hq₂ hmod
    ext i
    have hi := hmod i
    rw [Polynomial.coeff_sub] at hi
    rcases hq₁.right.right i with ⟨h0a, hlta⟩
    rcases hq₂.right.right i with ⟨h0b, hltb⟩
    exact eq_of_sub_dvd_of_bounds hpk_pos h0a hlta h0b hltb hi
  exact Prod.ext (hcanon_eq dg g₂ gk hg₂_can hgk_can hg_eq)
    (hcanon_eq dh h₂ hk_poly hh₂_can hhk_can hh_eq)

/-! ### 2. D. Hilbert's (1897) explicit norm-residue symbol & global reciprocity formula -/

/-- Computable Euler-criterion quadratic-residue symbol `(a / p) ∈ {-1, 0, 1}` for odd primes
(taking plain `p : ℕ` without `[Fact p.Prime]` and reducing directly via `decide`, agreeing with
Mathlib's `legendreSym p a` for every odd prime `p`). -/
@[expose] def oddPrimeQuadSym (p : ℕ) (a : ℤ) : ℤ :=
  if (p : ℤ) ∣ a then 0
  else if (a : ZMod p) ^ (p / 2) = 1 then 1
  else -1

private theorem oddPrimeQuadSym_eq_legendreSym {p : ℕ} [Fact p.Prime] (a : ℤ) :
    oddPrimeQuadSym p a = legendreSym p a := by
  unfold oddPrimeQuadSym
  by_cases hdvd : (p : ℤ) ∣ a
  · rw [ite_eq_left hdvd]
    have ha0 : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hdvd
    exact ((legendreSym.eq_zero_iff p a).mpr ha0).symm
  · rw [ite_eq_right hdvd]
    have ha0 : (a : ZMod p) ≠ 0 := fun h => hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    by_cases hpow : (a : ZMod p) ^ (p / 2) = 1
    · rw [ite_eq_left hpow]
      have hsq : IsSquare (a : ZMod p) := (ZMod.euler_criterion p ha0).mpr hpow
      exact ((legendreSym.eq_one_iff p ha0).mpr hsq).symm
    · rw [ite_eq_right hpow]
      have hnsq : ¬ IsSquare (a : ZMod p) := fun h => hpow ((ZMod.euler_criterion p ha0).mp h)
      exact ((legendreSym.eq_neg_one_iff p).mpr hnsq).symm

/-- Multiplicativity and quadratic-residue criterion for `oddPrimeQuadSym`. -/
theorem oddPrimeQuadSym_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ) :
    oddPrimeQuadSym p (a * b) = oddPrimeQuadSym p a * oddPrimeQuadSym p b ∧
      (¬ (p : ℤ) ∣ a →
        (oddPrimeQuadSym p a = 1 ∨ oddPrimeQuadSym p a = -1) ∧
        (oddPrimeQuadSym p a = 1 ↔ ∃ x : ℤ, a ≡ x ^ 2 [ZMOD (p : ℤ)])) := by
  have : Fact p.Prime := ⟨hp⟩
  have _ := hp2
  rw [oddPrimeQuadSym_eq_legendreSym, oddPrimeQuadSym_eq_legendreSym,
    oddPrimeQuadSym_eq_legendreSym]
  constructor
  · exact legendreSym.mul p a b
  · intro ha
    have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    refine ⟨legendreSym.eq_one_or_neg_one p ha0, ?_⟩
    rw [legendreSym.eq_one_iff p ha0]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(y.val : ℤ), ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, sq, hy]
    · rintro ⟨x, hx⟩
      refine ⟨(x : ZMod p), ?_⟩
      have hcast : (a : ZMod p) = ((x ^ 2 : ℤ) : ZMod p) :=
        (ZMod.intCast_eq_intCast_iff _ _ p).mpr hx
      simpa [sq] using hcast

private theorem oddPrimeQuadSym_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    oddPrimeQuadSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
    intro h
    have : p ∣ 1 := by simpa using Int.natCast_dvd.mp h
    exact hp.ne_one (Nat.dvd_one.mp this)
  unfold oddPrimeQuadSym
  rw [ite_eq_right hnd]
  have h1ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have h11 : (1 : ZMod p) + 1 = 0 := by linear_combination -h
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using h11
    have hp_dvd_2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hp_dvd_2 with h1 | h2'
    · exact hp.ne_one h1
    · exact hp2 h2'
  rcases Nat.even_or_odd (p / 2) with hev | hodd
  · rw [hev.neg_one_pow, ite_eq_left]
    simpa [Int.cast_neg, Int.cast_one] using hev.neg_one_pow (α := ZMod p)
  · rw [hodd.neg_one_pow, ite_eq_right]
    have hval : ((-1 : ℤ) : ZMod p) ^ (p / 2) = -1 := by
      simpa [Int.cast_neg, Int.cast_one] using hodd.neg_one_pow (α := ZMod p)
    rw [hval]
    exact h1ne

private theorem odd_sq_sub_one_div8 {p : ℕ} (hp : p % 2 = 1) :
    (p ^ 2 - 1) / 8 = 8 * (p / 8) ^ 2 + 2 * (p / 8) * (p % 8) + ((p % 8) ^ 2 - 1) / 8 := by
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  set q := p / 8
  set r := p % 8
  have hp_decomp : p = 8 * q + r := (Nat.div_add_mod p 8).symm
  have hr_sq : 8 * ((r ^ 2 - 1) / 8) + 1 = r ^ 2 := by
    rcases hmod8 with hr | hr | hr | hr <;> rw [hr] <;> decide
  have hsq : p ^ 2 - 1 = 8 * (8 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 8) := by
    have h1 : p ^ 2 = 8 * (8 * q ^ 2 + 2 * q * r) + r ^ 2 := by rw [hp_decomp]; ring
    omega
  rw [hsq, Nat.mul_div_right _ (by decide)]

private theorem oddPrimeQuadSym_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    oddPrimeQuadSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [oddPrimeQuadSym_eq_legendreSym]
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h
    have hd' : p ∣ 2 := Int.natCast_dvd.mp hd
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hd' with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  rw [ZMod.gauss_lemma hp2 h2ne]
  have hp_odd : p % 2 = 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩; omega
  have hset_eq :
      (Finset.Ico 1 (p / 2).succ).filter (fun x : ℕ => p / 2 < ((2 : ℤ) * (x : ZMod p)).val) =
        Finset.Ico (p / 4 + 1) (p / 2 + 1) := by
    have hval : ∀ x : ℕ, x < p / 2 + 1 → ((2 : ℤ) * (x : ZMod p)).val = 2 * x := by
      intro x hx
      have hcast : ((2 : ℤ) * (x : ZMod p)) = ((2 * x : ℕ) : ZMod p) := by push_cast; ring
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hlt⟩
      rw [hval x (by omega)] at hlt
      omega
    · rintro ⟨hx1, hx2⟩
      rw [hval x hx2]
      omega
  rw [hset_eq, Nat.card_Ico]
  rw [neg_one_pow_eq_pow_mod_two, eq_comm, neg_one_pow_eq_pow_mod_two, eq_comm]
  congr 1
  rw [odd_sq_sub_one_div8 hp_odd]
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with hr | hr | hr | hr <;> simp only [hr] <;> omega

private theorem oddPrimeQuadSym_reciprocity {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    oddPrimeQuadSym p q * oddPrimeQuadSym q p = (-1 : ℤ) ^ ((p / 2) * (q / 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_odd : p % 2 = 1 := by rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩; omega
  have hq_odd : q % 2 = 1 := by rcases hq.odd_of_ne_two hq2 with ⟨k, hk⟩; omega
  have hq_ne_p : (q : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
    rcases hq.eq_one_or_self_of_dvd p hd with h1 | heq
    · exact hp.ne_one h1
    · exact hpq heq
  have hp_ne_q : (p : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | heq
    · exact hq.ne_one h1
    · exact hpq heq.symm
  rw [oddPrimeQuadSym_eq_legendreSym, oddPrimeQuadSym_eq_legendreSym,
    ZMod.eisenstein_lemma hp2 hq_odd hq_ne_p, ZMod.eisenstein_lemma hq2 hp_odd hp_ne_q,
    ← pow_add, ZMod.sum_mul_div_add_sum_mul_div_eq_mul p q hq_ne_p]

/-- Computable archimedean Hilbert symbol `(a, b)_∞ ∈ {-1, 1}` (`0 Real`). -/
@[expose] def hilbertSymArch (a b : ℤ) : ℤ :=
  if a < 0 ∧ b < 0 then -1 else 1

/-- Computable `p`-adic Hilbert norm-residue symbol `(a, b)_p ∈ {-1, 1}` for every prime `p`
(including `p = 2`) and all nonzero integers `a, b`, keeping signs inside the prime-free parts
`u = henselIntPrimeFree p a` and `v = henselIntPrimeFree p b`. -/
@[expose] def hilbertSymPrime (p : ℕ) (a b : ℤ) : ℤ :=
  let α := henselNatPrimeExp p a.natAbs
  let β := henselNatPrimeExp p b.natAbs
  let u := henselIntPrimeFree p a
  let v := henselIntPrimeFree p b
  if p = 2 then
    let εu := ((u - 1) / 2) % 2
    let εv := ((v - 1) / 2) % 2
    let ωu := ((u ^ 2 - 1) / 8) % 2
    let ωv := ((v ^ 2 - 1) / 8) % 2
    if (εu * εv + (α : ℤ) * ωv + (β : ℤ) * ωu) % 2 = 0 then 1 else -1
  else
    ((-1 : ℤ) ^ (α * β * (p / 2))) * (oddPrimeQuadSym p u ^ β) * (oddPrimeQuadSym p v ^ α)

/-- Complete algebraic laws of the archimedean Hilbert symbol `hilbertSymArch`. -/
theorem hilbertSymArch_laws {a a₁ a₂ b c : ℤ}
    (ha : a ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (hilbertSymArch a b = 1 ∨ hilbertSymArch a b = -1) ∧
      hilbertSymArch a b = hilbertSymArch b a ∧
      hilbertSymArch (a * c ^ 2) b = hilbertSymArch a b ∧
      hilbertSymArch (a₁ * a₂) b = hilbertSymArch a₁ b * hilbertSymArch a₂ b ∧
      hilbertSymArch a (-a) = 1 ∧
      (a ≠ 1 → hilbertSymArch a (1 - a) = 1) := by
  unfold hilbertSymArch
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> omega
  · have hsign : a * c ^ 2 < 0 ↔ a < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    simp only [hsign]
  · rcases lt_or_gt_of_ne ha₁ with h1 | h1 <;> rcases lt_or_gt_of_ne ha₂ with h2 | h2 <;>
      rcases lt_or_gt_of_ne hb with h3 | h3
    · have : 0 < a₁ * a₂ := mul_pos_of_neg_of_neg h1 h2
      split_ifs <;> omega
    · have : 0 < a₁ * a₂ := mul_pos_of_neg_of_neg h1 h2
      split_ifs <;> omega
    · have : a₁ * a₂ < 0 := mul_neg_of_neg_of_pos h1 h2
      split_ifs <;> omega
    · have : a₁ * a₂ < 0 := mul_neg_of_neg_of_pos h1 h2
      split_ifs <;> omega
    · have : a₁ * a₂ < 0 := mul_neg_of_pos_of_neg h1 h2
      split_ifs <;> omega
    · have : a₁ * a₂ < 0 := mul_neg_of_pos_of_neg h1 h2
      split_ifs <;> omega
    · have : 0 < a₁ * a₂ := mul_pos h1 h2
      split_ifs <;> omega
    · have : 0 < a₁ * a₂ := mul_pos h1 h2
      split_ifs <;> omega
  · rcases lt_or_gt_of_ne ha with h | h <;> exact ite_eq_right (by omega)
  · intro _
    split_ifs <;> omega

private theorem odd_eps2_mod8 {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) :
    ((u - 1) / 2) % 2 = if u % 8 = 1 ∨ u % 8 = 5 then 0 else 1 := by
  omega

private theorem odd_omg2_mod8 {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) :
    ((u ^ 2 - 1) / 8) % 2 = if u % 8 = 1 ∨ u % 8 = 7 then 0 else 1 := by
  set q := u / 8
  set r := u % 8
  have hu_eq : u = 8 * q + r := by omega
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  have hr_sq : 8 * ((r ^ 2 - 1) / 8) = r ^ 2 - 1 := by
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  have hsq : u ^ 2 - 1 = 8 * (8 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 8) := by
    have h1 : u ^ 2 - 1 = 8 * (8 * q ^ 2 + 2 * q * r) + (r ^ 2 - 1) := by
      rw [hu_eq]; ring
    linarith
  rw [hsq, Int.mul_ediv_cancel_left _ (by decide)]
  rcases hr with h | h | h | h <;> rw [h] <;> omega

private theorem odd_mod8_mul_add {f g : ℤ → ℤ}
    (hmod : ∀ u : ℤ, ¬ (2 : ℤ) ∣ u → f u = g (u % 8))
    (hchk : ∀ r₁ ∈ ([1, 3, 5, 7] : List ℤ), ∀ r₂ ∈ ([1, 3, 5, 7] : List ℤ),
      g ((r₁ * r₂) % 8) = (g r₁ + g r₂) % 2)
    {u₁ u₂ : ℤ} (h₁ : ¬ (2 : ℤ) ∣ u₁) (h₂ : ¬ (2 : ℤ) ∣ u₂) :
    f (u₁ * u₂) = (f u₁ + f u₂) % 2 := by
  have hprod : ¬ (2 : ℤ) ∣ u₁ * u₂ := fun h =>
    (int_prime_dvd_mul_of_prime Nat.prime_two h).elim h₁ h₂
  rw [hmod _ hprod, hmod _ h₁, hmod _ h₂, Int.mul_emod u₁ u₂ 8]
  exact hchk (u₁ % 8) (by simp; omega) (u₂ % 8) (by simp; omega)

private theorem odd_eps2_mul {u₁ u₂ : ℤ} (h₁ : ¬ (2 : ℤ) ∣ u₁) (h₂ : ¬ (2 : ℤ) ∣ u₂) :
    ((u₁ * u₂ - 1) / 2) % 2 = (((u₁ - 1) / 2) % 2 + ((u₂ - 1) / 2) % 2) % 2 :=
  odd_mod8_mul_add (g := fun r => if r = 1 ∨ r = 5 then 0 else 1)
    (fun _ h => odd_eps2_mod8 h) (by decide) h₁ h₂

private theorem odd_omg2_mul {u₁ u₂ : ℤ} (h₁ : ¬ (2 : ℤ) ∣ u₁) (h₂ : ¬ (2 : ℤ) ∣ u₂) :
    ((u₁ * u₂) ^ 2 - 1) / 8 % 2 = (((u₁ ^ 2 - 1) / 8) % 2 + ((u₂ ^ 2 - 1) / 8) % 2) % 2 :=
  odd_mod8_mul_add (g := fun r => if r = 1 ∨ r = 7 then 0 else 1)
    (fun _ h => odd_omg2_mod8 h) (by decide) h₁ h₂

private theorem ite_mod2_mul (x y : ℤ) :
    (if (x + y) % 2 = 0 then (1 : ℤ) else -1) =
      (if x % 2 = 0 then 1 else -1) * (if y % 2 = 0 then 1 else -1) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
    · have hxy : (x + y) % 2 = (x % 2 + y % 2) % 2 := Int.add_emod x y 2
      rw [hxy, h1, h2]
      decide

private theorem henselNatPrimeExp_eq_zero_of_not_dvd {p : ℕ} {a : ℤ} (hna : ¬ (p : ℤ) ∣ a) :
    henselNatPrimeExp p a.natAbs = 0 := by
  rw [henselNatPrimeExp_eq]
  exact ite_eq_right (fun h => hna (Int.natCast_dvd.mpr h.right.right))

private theorem henselNatPrimeExp_mul_prime_of_not_dvd {p : ℕ} (hp : p.Prime) {u : ℤ}
    (hnu : ¬ (p : ℤ) ∣ u) :
    henselNatPrimeExp p ((p : ℤ) * u).natAbs = 1 ∧ henselIntPrimeFree p ((p : ℤ) * u) = u := by
  have hu0 : u ≠ 0 := fun h => hnu (by rw [h]; exact dvd_zero _)
  have hexp : henselNatPrimeExp p ((p : ℤ) * u).natAbs = 1 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast,
      henselNatPrimeExp_mul hp hp.ne_zero (Int.natAbs_ne_zero.mpr hu0),
      henselNatPrimeExp_eq_zero_of_not_dvd hnu, add_zero, henselNatPrimeExp_eq,
      ite_eq_left ⟨hp.two_le, hp.pos, dvd_refl p⟩, Nat.div_self hp.pos, henselNatPrimeExp_eq,
      ite_eq_right (fun h => hp.ne_one (Nat.dvd_one.mp h.right.right))]
  refine ⟨hexp, ?_⟩
  simp only [henselIntPrimeFree, hexp, pow_one]
  exact Int.mul_ediv_cancel_left u (by exact_mod_cast hp.ne_zero)

/-- Values in `{-1, 1}`, symmetry, and unramified triviality of `hilbertSymPrime` at all primes. -/
theorem hilbertSymPrime_symm_and_values {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (hilbertSymPrime p a b = 1 ∨ hilbertSymPrime p a b = -1) ∧
      hilbertSymPrime p a b = hilbertSymPrime p b a ∧
      (p ≠ 2 → ¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b → hilbertSymPrime p a b = 1) := by
  rcases henselIntPrimeFree_spec hp ha hb with ⟨_, _, hnd_u, _, _, _⟩
  rcases henselIntPrimeFree_spec hp hb ha with ⟨_, _, hnd_v, _, _, _⟩
  unfold hilbertSymPrime
  dsimp only
  by_cases hp2 : p = 2
  · simp only [ite_eq_left hp2]
    refine ⟨?_, ?_, fun h => (h hp2).elim⟩
    · split_ifs <;> simp
    · congr 1
      have : (((henselIntPrimeFree p a - 1) / 2 % 2) * ((henselIntPrimeFree p b - 1) / 2 % 2) +
          (henselNatPrimeExp p a.natAbs : ℤ) * ((henselIntPrimeFree p b ^ 2 - 1) / 8 % 2) +
          (henselNatPrimeExp p b.natAbs : ℤ) * ((henselIntPrimeFree p a ^ 2 - 1) / 8 % 2)) =
        (((henselIntPrimeFree p b - 1) / 2 % 2) * ((henselIntPrimeFree p a - 1) / 2 % 2) +
          (henselNatPrimeExp p b.natAbs : ℤ) * ((henselIntPrimeFree p a ^ 2 - 1) / 8 % 2) +
          (henselNatPrimeExp p a.natAbs : ℤ) * ((henselIntPrimeFree p b ^ 2 - 1) / 8 % 2)) := by
        ring
      rw [this]
  · simp only [ite_eq_right hp2]
    rcases (oddPrimeQuadSym_spec hp hp2 _ 1).right hnd_u with ⟨hqu, _⟩
    rcases (oddPrimeQuadSym_spec hp hp2 _ 1).right hnd_v with ⟨hqv, _⟩
    refine ⟨?_, ?_, ?_⟩
    · have hpm_pow : ∀ {x : ℤ} (k : ℕ), (x = 1 ∨ x = -1) → x ^ k = 1 ∨ x ^ k = -1 := by
        intro x k hx
        rcases hx with rfl | rfl
        · left; exact one_pow k
        · exact neg_one_pow_eq_or ℤ k
      have hpm_mul : ∀ {x y : ℤ}, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
          x * y = 1 ∨ x * y = -1 := by
        intro x y hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
      exact hpm_mul (hpm_mul (neg_one_pow_eq_or ℤ _) (hpm_pow _ hqu)) (hpm_pow _ hqv)
    · rw [mul_comm (henselNatPrimeExp p a.natAbs) (henselNatPrimeExp p b.natAbs)]
      ring
    · intro _ hna hnb
      simp [henselNatPrimeExp_eq_zero_of_not_dvd hna, henselNatPrimeExp_eq_zero_of_not_dvd hnb]

private theorem hilbertSymPrime_mul_left {p : ℕ} (hp : p.Prime) {a₁ a₂ b : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) :
    hilbertSymPrime p (a₁ * a₂) b = hilbertSymPrime p a₁ b * hilbertSymPrime p a₂ b := by
  rcases henselIntPrimeFree_spec hp ha₁ ha₂ with ⟨_, _, hnd1, _, hexp12, hfree12⟩
  rcases henselIntPrimeFree_spec hp ha₂ hb with ⟨_, _, hnd2, _, _, _⟩
  rcases henselIntPrimeFree_spec hp hb ha₁ with ⟨_, _, hndb, _, _, _⟩
  unfold hilbertSymPrime
  dsimp only
  rw [hexp12, hfree12]
  by_cases hp2 : p = 2
  · subst hp2
    simp only [ite_true]
    rw [odd_eps2_mul hnd1 hnd2, odd_omg2_mul hnd1 hnd2]
    set e1 := (henselIntPrimeFree 2 a₁ - 1) / 2 % 2
    set e2 := (henselIntPrimeFree 2 a₂ - 1) / 2 % 2
    set ev := (henselIntPrimeFree 2 b - 1) / 2 % 2
    set w1 := (henselIntPrimeFree 2 a₁ ^ 2 - 1) / 8 % 2
    set w2 := (henselIntPrimeFree 2 a₂ ^ 2 - 1) / 8 % 2
    set wv := (henselIntPrimeFree 2 b ^ 2 - 1) / 8 % 2
    set α1 : ℤ := (henselNatPrimeExp 2 a₁.natAbs : ℤ)
    set α2 : ℤ := (henselNatPrimeExp 2 a₂.natAbs : ℤ)
    set β : ℤ := (henselNatPrimeExp 2 b.natAbs : ℤ)
    have hcongr :
        ((e1 + e2) % 2 * ev +
            (↑(henselNatPrimeExp 2 a₁.natAbs + henselNatPrimeExp 2 a₂.natAbs) : ℤ) * wv +
            β * ((w1 + w2) % 2)) % 2 =
        ((e1 * ev + α1 * wv + β * w1) + (e2 * ev + α2 * wv + β * w2)) % 2 := by
      push_cast
      have h1 : (e1 + e2) % 2 ≡ e1 + e2 [ZMOD 2] := Int.mod_modEq _ 2
      have h2 : (w1 + w2) % 2 ≡ w1 + w2 [ZMOD 2] := Int.mod_modEq _ 2
      have hc : (e1 + e2) % 2 * ev + (α1 + α2) * wv + β * ((w1 + w2) % 2) ≡
          (e1 + e2) * ev + (α1 + α2) * wv + β * (w1 + w2) [ZMOD 2] :=
        ((h1.mul_right ev).add_right _).add (h2.mul_left β)
      have heq : (e1 + e2) * ev + (α1 + α2) * wv + β * (w1 + w2) =
          (e1 * ev + α1 * wv + β * w1) + (e2 * ev + α2 * wv + β * w2) := by ring
      rw [heq] at hc
      exact hc
    rw [hcongr]
    exact ite_mod2_mul _ _
  · simp only [ite_eq_right hp2]
    rw [(oddPrimeQuadSym_spec hp hp2 _ _).left, mul_pow, pow_add,
      add_mul, add_mul, pow_add]
    ring

/-- **Bimultiplicativity and square invariance of `(a, b)_p`** at every prime `p`
(including `p = 2`). -/
theorem hilbertSymPrime_bimul_and_sq {p : ℕ} (hp : p.Prime) {a a₁ a₂ b b₁ b₂ c : ℤ}
    (ha : a ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hb : b ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hc : c ≠ 0) :
    hilbertSymPrime p (a₁ * a₂) b = hilbertSymPrime p a₁ b * hilbertSymPrime p a₂ b ∧
      hilbertSymPrime p a (b₁ * b₂) = hilbertSymPrime p a b₁ * hilbertSymPrime p a b₂ ∧
      hilbertSymPrime p (a * c ^ 2) b = hilbertSymPrime p a b ∧
      hilbertSymPrime p a (b * c ^ 2) = hilbertSymPrime p a b := by
  have hmulL := hilbertSymPrime_mul_left hp ha₁ ha₂ hb
  have hmulR : hilbertSymPrime p a (b₁ * b₂) = hilbertSymPrime p a b₁ * hilbertSymPrime p a b₂ := by
    rw [(hilbertSymPrime_symm_and_values hp ha (mul_ne_zero hb₁ hb₂)).right.left,
      hilbertSymPrime_mul_left hp hb₁ hb₂ ha,
      (hilbertSymPrime_symm_and_values hp hb₁ ha).right.left,
      (hilbertSymPrime_symm_and_values hp hb₂ ha).right.left]
  have hsqL : hilbertSymPrime p (a * c ^ 2) b = hilbertSymPrime p a b := by
    rw [sq, ← mul_assoc, hilbertSymPrime_mul_left hp (mul_ne_zero ha hc) hc hb,
      hilbertSymPrime_mul_left hp ha hc hb, mul_assoc]
    rcases (hilbertSymPrime_symm_and_values hp hc hb).left with h | h <;> rw [h] <;> ring
  have hsqR : hilbertSymPrime p a (b * c ^ 2) = hilbertSymPrime p a b := by
    rw [(hilbertSymPrime_symm_and_values hp ha
          (mul_ne_zero hb (pow_ne_zero 2 hc))).right.left,
      sq, ← mul_assoc, hilbertSymPrime_mul_left hp (mul_ne_zero hb hc) hc ha,
      hilbertSymPrime_mul_left hp hb hc ha, mul_assoc]
    rcases (hilbertSymPrime_symm_and_values hp hc ha).left with h | h
    · rw [h, mul_one, mul_one, (hilbertSymPrime_symm_and_values hp hb ha).right.left]
    · rw [h]; norm_num; exact (hilbertSymPrime_symm_and_values hp hb ha).right.left
  exact ⟨hmulL, hmulR, hsqL, hsqR⟩

/-- **Steinberg relations `(a, -a)_p = 1` and `(a, 1 - a)_p = 1`** at every prime `p`
(including `p = 2`). -/
theorem hilbertSymPrime_steinberg {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    hilbertSymPrime p a (-a) = 1 ∧ (a ≠ 1 → hilbertSymPrime p a (1 - a) = 1) := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  rcases henselIntPrimeFree_spec hp ha ha with ⟨_, hfac_a, hnd_u, _, _, _⟩
  have hexp_neg : henselNatPrimeExp p (-a).natAbs = henselNatPrimeExp p a.natAbs := by
    rw [Int.natAbs_neg]
  have hfree_neg : henselIntPrimeFree p (-a) = -henselIntPrimeFree p a := by
    have hpow_ne : ((p ^ henselNatPrimeExp p a.natAbs : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast pow_ne_zero _ hp.ne_zero
    have hfac_neg := (henselIntPrimeFree_spec hp hna ha).right.left
    rw [hexp_neg] at hfac_neg
    apply mul_left_cancel₀ hpow_ne
    rw [← hfac_neg, mul_neg, ← hfac_a]
  have hneg_a : hilbertSymPrime p a (-a) = 1 := by
    unfold hilbertSymPrime
    dsimp only
    rw [hexp_neg, hfree_neg]
    set α := henselNatPrimeExp p a.natAbs
    set u := henselIntPrimeFree p a
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left rfl]
      have hnd_nu : ¬ (2 : ℤ) ∣ -u := fun h => hnd_u (dvd_neg.mp h)
      rw [odd_eps2_mod8 hnd_u, odd_eps2_mod8 hnd_nu, odd_omg2_mod8 hnd_u, odd_omg2_mod8 hnd_nu]
      have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
      have hnu8 : (-u) % 8 = (8 - u % 8) % 8 := by omega
      rw [hnu8]
      rcases hu8 with h | h | h | h <;> rw [h] <;> simp <;> omega
    · rw [ite_eq_right hp2]
      have hmul := (oddPrimeQuadSym_spec hp hp2 (-1) u).left
      rw [neg_one_mul] at hmul
      rw [hmul, oddPrimeQuadSym_neg_one hp hp2, mul_pow]
      rcases (oddPrimeQuadSym_spec hp hp2 u 1).right hnd_u with ⟨hq, _⟩
      have hq2 : oddPrimeQuadSym p u ^ α * oddPrimeQuadSym p u ^ α = 1 := by
        rcases hq with h | h
        · rw [h]; simp
        · rw [h, ← pow_add, ← two_mul, Even.neg_one_pow ⟨α, two_mul α⟩]
      have hev : Even (α * α * (p / 2) + α * (p / 2)) := by
        have h1 : α * α * (p / 2) + α * (p / 2) = (α * (α + 1)) * (p / 2) := by ring
        rw [h1]
        exact (Nat.even_mul_succ_self α).mul_right (p / 2)
      calc
        (-1 : ℤ) ^ (α * α * (p / 2)) * oddPrimeQuadSym p u ^ α *
            (((-1 : ℤ) ^ (p / 2)) ^ α * oddPrimeQuadSym p u ^ α) =
          (-1 : ℤ) ^ (α * α * (p / 2) + α * (p / 2)) *
            (oddPrimeQuadSym p u ^ α * oddPrimeQuadSym p u ^ α) := by
          rw [← pow_mul, mul_comm (p / 2) α, pow_add]; ring
        _ = 1 := by rw [hev.neg_one_pow, hq2, mul_one]
  refine ⟨hneg_a, ?_⟩
  intro ha1
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have hcase : ∀ x : ℤ, x ≠ 0 → x ≠ 1 → 1 ≤ henselNatPrimeExp p x.natAbs →
      hilbertSymPrime p x (1 - x) = 1 := by
    intro x hx hx1 hα_ge
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    rcases henselIntPrimeFree_spec hp hx h1x with ⟨_, hfx, hndx, _, _, _⟩
    have hp_dvd_x : (p : ℤ) ∣ x := by
      rw [hfx]
      exact dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) _
    have hnd_1x : ¬ (p : ℤ) ∣ 1 - x := by
      intro hbad
      rcases hp_dvd_x with ⟨w, hw⟩
      rcases hbad with ⟨z, hz⟩
      have hp1 : (p : ℤ) ∣ 1 := ⟨w + z, by linarith⟩
      exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp hp1))
    have hβ0 : henselNatPrimeExp p (1 - x).natAbs = 0 := by
      rw [henselNatPrimeExp_eq]
      exact ite_eq_right (fun h => hnd_1x (Int.natCast_dvd.mpr h.right.right))
    have hv_eq : henselIntPrimeFree p (1 - x) = 1 - x := by
      simp [henselIntPrimeFree, hβ0]
    unfold hilbertSymPrime
    dsimp only
    rw [hβ0, hv_eq]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left rfl]
      set α := henselNatPrimeExp 2 x.natAbs
      set u := henselIntPrimeFree 2 x
      rw [odd_eps2_mod8 hndx, odd_eps2_mod8 hnd_1x, odd_omg2_mod8 hndx, odd_omg2_mod8 hnd_1x]
      have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
      by_cases hα1 : α = 1
      · rw [hα1, pow_one] at hfx
        rw [hα1]
        have h1x_mod8 : (1 - x) % 8 = (1 - 2 * (u % 8)) % 8 := by omega
        rw [h1x_mod8]
        rcases hu8 with h | h | h | h <;> rw [h] <;> decide
      · by_cases hα2 : α = 2
        · rw [hα2] at hfx ⊢
          have h1x_mod8 : (1 - x) % 8 = (1 - 4 * (u % 8)) % 8 := by omega
          rw [h1x_mod8]
          rcases hu8 with h | h | h | h <;> rw [h] <;> decide
        · have h8_dvd_x : (8 : ℤ) ∣ x := by
            rw [hfx]
            have h3 : 3 ≤ α := by omega
            exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.pow_dvd_pow 2 h3) _
          have h1x_mod8 : (1 - x) % 8 = 1 := by omega
          rw [h1x_mod8]
          simp
    · rw [ite_eq_right hp2]
      simp only [mul_zero, zero_mul, pow_zero, mul_one, one_mul]
      have h1x_sq : oddPrimeQuadSym p (1 - x) = 1 := by
        rw [(oddPrimeQuadSym_spec hp hp2 (1 - x) 1).right hnd_1x |>.right]
        refine ⟨1, ?_⟩
        rw [Int.modEq_iff_dvd]
        simpa [sq] using hp_dvd_x
      rw [h1x_sq, one_pow]
  by_cases hα : 1 ≤ henselNatPrimeExp p a.natAbs
  · exact hcase a ha ha1 hα
  · by_cases hβ : 1 ≤ henselNatPrimeExp p (1 - a).natAbs
    · rw [(hilbertSymPrime_symm_and_values hp ha h1a).right.left]
      have hsub : 1 - (1 - a) = a := by ring
      have h1a_ne1 : 1 - a ≠ 1 := by omega
      simpa [hsub] using hcase (1 - a) h1a h1a_ne1 hβ
    · have hα0 : henselNatPrimeExp p a.natAbs = 0 := by omega
      have hβ0 : henselNatPrimeExp p (1 - a).natAbs = 0 := by omega
      have hna_dvd : ¬ (p : ℤ) ∣ a := by
        intro hd
        have hdnat : p ∣ a.natAbs := Int.natCast_dvd.mp hd
        have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
        have : henselNatPrimeExp p a.natAbs = 1 + henselNatPrimeExp p (a.natAbs / p) := by
          rw [henselNatPrimeExp_eq, ite_eq_left ⟨hp.two_le, hpos, hdnat⟩]
        omega
      have hn1a_dvd : ¬ (p : ℤ) ∣ 1 - a := by
        intro hd
        have hdnat : p ∣ (1 - a).natAbs := Int.natCast_dvd.mp hd
        have hpos : 0 < (1 - a).natAbs := Int.natAbs_pos.mpr h1a
        have : henselNatPrimeExp p (1 - a).natAbs =
            1 + henselNatPrimeExp p ((1 - a).natAbs / p) := by
          rw [henselNatPrimeExp_eq, ite_eq_left ⟨hp.two_le, hpos, hdnat⟩]
        omega
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        omega
      exact (hilbertSymPrime_symm_and_values hp ha h1a).right.right hp2 hna_dvd hn1a_dvd

private def HasLocalConic (p : ℕ) (a b : ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ x y z : ℤ,
      ¬ p ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ∧
        ((p ^ k : ℕ) : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - z ^ 2

private theorem hasLocalConic_symm {p : ℕ} {a b : ℤ} :
    HasLocalConic p a b ↔ HasLocalConic p b a := by
  have himp : ∀ a b : ℤ, HasLocalConic p a b → HasLocalConic p b a := by
    intro a b h k hk
    rcases h k hk with ⟨x, y, z, hprim, hdvd⟩
    refine ⟨y, x, z, ?_, ?_⟩
    · rw [Nat.gcd_left_comm]
      exact hprim
    · simpa [add_comm] using hdvd
  exact ⟨himp a b, himp b a⟩

private theorem not_dvd_triple_gcd_iff {p : ℕ} (x y z : ℤ) :
    ¬ p ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ↔
      ¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z := by
  simp only [Nat.dvd_gcd_iff, Int.natCast_dvd]
  tauto

private theorem primitivize_triple {p k : ℕ} (hp : p.Prime) {a b x y z : ℤ} {e : ℕ}
    (he : henselNatPrimeExp p (Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)) ≤ e)
    (hgz : Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ≠ 0)
    (hdvd : ((p ^ (k + 2 * e) : ℕ) : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - z ^ 2) :
    ∃ x' y' z' : ℤ,
      ¬ p ∣ Nat.gcd x'.natAbs (Nat.gcd y'.natAbs z'.natAbs) ∧
        ((p ^ k : ℕ) : ℤ) ∣ a * x' ^ 2 + b * y' ^ 2 - z' ^ 2 := by
  set g := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
  set d := henselNatPrimeExp p g
  rcases henselNatPrimeExp_nat_spec hp g hgz with ⟨hpd_g, hnp_g⟩
  have hpd_x : ((p ^ d : ℕ) : ℤ) ∣ x :=
    Int.natCast_dvd.mpr (dvd_trans hpd_g (Nat.gcd_dvd_left _ _))
  have hpd_y : ((p ^ d : ℕ) : ℤ) ∣ y :=
    Int.natCast_dvd.mpr (dvd_trans hpd_g (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hpd_z : ((p ^ d : ℕ) : ℤ) ∣ z :=
    Int.natCast_dvd.mpr
      (dvd_trans hpd_g (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  rcases hpd_x with ⟨x', hx'⟩
  rcases hpd_y with ⟨y', hy'⟩
  rcases hpd_z with ⟨z', hz'⟩
  refine ⟨x', y', z', ?_, ?_⟩
  · intro hbad
    rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at hbad
    rcases hbad with ⟨hx1, hy1, hz1⟩
    have hpd1_x : p ^ (d + 1) ∣ x.natAbs := by
      rw [hx', Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
      exact Nat.mul_dvd_mul_left _ hx1
    have hpd1_y : p ^ (d + 1) ∣ y.natAbs := by
      rw [hy', Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
      exact Nat.mul_dvd_mul_left _ hy1
    have hpd1_z : p ^ (d + 1) ∣ z.natAbs := by
      rw [hz', Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
      exact Nat.mul_dvd_mul_left _ hz1
    have hpd1_g : p ^ (d + 1) ∣ g := Nat.dvd_gcd hpd1_x (Nat.dvd_gcd hpd1_y hpd1_z)
    rcases hpd1_g with ⟨q, hq⟩
    apply hnp_g
    refine ⟨q, ?_⟩
    have hq' : g = p ^ d * (p * q) := by rw [hq, pow_succ, mul_assoc]
    rw [← Nat.mul_div_right (p * q) (pow_pos hp.pos d), ← hq']
  · have hdvd' : ((p ^ (k + 2 * d) : ℕ) : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - z ^ 2 :=
      dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : k + 2 * d ≤ k + 2 * e)) hdvd
    rw [hx', hy', hz'] at hdvd'
    have hfactor :
        a * (((p ^ d : ℕ) : ℤ) * x') ^ 2 + b * (((p ^ d : ℕ) : ℤ) * y') ^ 2 -
          (((p ^ d : ℕ) : ℤ) * z') ^ 2 =
        ((p ^ (2 * d) : ℕ) : ℤ) * (a * x' ^ 2 + b * y' ^ 2 - z' ^ 2) := by
      have hsq : ((p ^ d : ℕ) : ℤ) ^ 2 = ((p ^ (2 * d) : ℕ) : ℤ) := by
        rw [← Nat.cast_pow, ← pow_mul, mul_comm d 2]
      calc
        a * (((p ^ d : ℕ) : ℤ) * x') ^ 2 + b * (((p ^ d : ℕ) : ℤ) * y') ^ 2 -
            (((p ^ d : ℕ) : ℤ) * z') ^ 2 =
          ((p ^ d : ℕ) : ℤ) ^ 2 * (a * x' ^ 2 + b * y' ^ 2 - z' ^ 2) := by ring
        _ = ((p ^ (2 * d) : ℕ) : ℤ) * (a * x' ^ 2 + b * y' ^ 2 - z' ^ 2) := by rw [hsq]
    rw [hfactor, pow_add, Nat.cast_mul] at hdvd'
    rcases hdvd' with ⟨w, hw⟩
    have hp2d_ne : ((p ^ (2 * d) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
    refine ⟨w, ?_⟩
    apply mul_left_cancel₀ hp2d_ne
    linarith

private theorem henselNatPrimeExp_le_of_dvd {p m n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : m ∣ n) :
    henselNatPrimeExp p m ≤ henselNatPrimeExp p n := by
  by_cases hm : m = 0
  · rw [hm, henselNatPrimeExp_eq]; simp
  · rcases h with ⟨q, rfl⟩
    have hq : q ≠ 0 := fun h0 => hn (by simp [h0])
    rw [henselNatPrimeExp_mul hp hm hq]
    omega

private theorem hasLocalConic_mul_sq_left {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hc : c ≠ 0) :
    HasLocalConic p (a * c ^ 2) b ↔ HasLocalConic p a b := by
  set γ := henselNatPrimeExp p c.natAbs
  constructor
  · intro h k hk
    rcases h (k + 2 * γ) (by omega) with ⟨x, y, z, hprim, hdvd⟩
    have hform : a * (c * x) ^ 2 + b * y ^ 2 - z ^ 2 = a * c ^ 2 * x ^ 2 + b * y ^ 2 - z ^ 2 := by
      ring
    rw [← hform] at hdvd
    set g := Nat.gcd (c * x).natAbs (Nat.gcd y.natAbs z.natAbs)
    have hgz : g ≠ 0 := by
      intro hg0
      have h1 : (c * x).natAbs = 0 := Nat.gcd_eq_zero_iff.mp hg0 |>.left
      have h2 := Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp hg0 |>.right)
      have hx0 : x.natAbs = 0 := by
        rcases mul_eq_zero.mp (by rwa [Int.natAbs_mul] at h1) with hc0 | hx0
        · exact (Int.natAbs_ne_zero.mpr hc hc0).elim
        · exact hx0
      apply hprim
      rw [hx0, h2.left, h2.right]
      simp
    have hle : henselNatPrimeExp p g ≤ γ := by
      rcases (not_dvd_triple_gcd_iff x y z).mp hprim with hnx | hny | hnz
      · have hcx_ne : (c * x).natAbs ≠ 0 :=
          Int.natAbs_ne_zero.mpr (mul_ne_zero hc (fun h0 => hnx (by rw [h0]; exact dvd_zero _)))
        have hle1 : henselNatPrimeExp p g ≤ henselNatPrimeExp p (c * x).natAbs :=
          henselNatPrimeExp_le_of_dvd hp hcx_ne (Nat.gcd_dvd_left _ _)
        have hx0 : henselNatPrimeExp p x.natAbs = 0 := by
          rw [henselNatPrimeExp_eq]
          exact ite_eq_right (fun h => hnx (Int.natCast_dvd.mpr h.right.right))
        rw [Int.natAbs_mul, henselNatPrimeExp_mul hp (Int.natAbs_ne_zero.mpr hc)
          (Int.natAbs_ne_zero.mpr (fun h0 => hnx (by rw [h0]; exact dvd_zero _))), hx0,
          add_zero] at hle1
        exact hle1
      · have hg0 : henselNatPrimeExp p g = 0 := by
          rw [henselNatPrimeExp_eq]
          exact ite_eq_right (fun h => hny (Int.natCast_dvd.mpr
            (dvd_trans h.right.right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))))
        omega
      · have hg0 : henselNatPrimeExp p g = 0 := by
          rw [henselNatPrimeExp_eq]
          exact ite_eq_right (fun h => hnz (Int.natCast_dvd.mpr
            (dvd_trans h.right.right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))))
        omega
    exact primitivize_triple hp hle hgz hdvd
  · intro h k hk
    rcases h k hk with ⟨x, y, z, hprim, hdvd⟩
    have hc_pow : ((p ^ γ : ℕ) : ℤ) ∣ c :=
      Int.natCast_dvd.mpr (henselNatPrimeExp_nat_spec hp c.natAbs (Int.natAbs_ne_zero.mpr hc)).left
    have hc2_pow : ((p ^ (2 * γ) : ℕ) : ℤ) ∣ c ^ 2 := by
      have : ((p ^ (2 * γ) : ℕ) : ℤ) = ((p ^ γ : ℕ) : ℤ) ^ 2 := by
        rw [← Nat.cast_pow, ← pow_mul, mul_comm γ 2]
      rw [this]
      exact pow_dvd_pow_of_dvd hc_pow 2
    have hdvd2 : ((p ^ (k + 2 * γ) : ℕ) : ℤ) ∣
        a * c ^ 2 * x ^ 2 + b * (c * y) ^ 2 - (c * z) ^ 2 := by
      have hform : a * c ^ 2 * x ^ 2 + b * (c * y) ^ 2 - (c * z) ^ 2 =
          c ^ 2 * (a * x ^ 2 + b * y ^ 2 - z ^ 2) := by ring
      rw [hform, pow_add, Nat.cast_mul, mul_comm ((p ^ k : ℕ) : ℤ)]
      exact mul_dvd_mul hc2_pow hdvd
    set g := Nat.gcd x.natAbs (Nat.gcd (c * y).natAbs (c * z).natAbs)
    have hgz : g ≠ 0 := by
      intro hg0
      have hx0 : x.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).left
      rcases Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp hg0).right with ⟨hy0', hz0'⟩
      have hy0 : y.natAbs = 0 := by
        rw [Int.natAbs_mul] at hy0'
        rcases mul_eq_zero.mp hy0' with hc0 | hy0
        · exact (Int.natAbs_ne_zero.mpr hc hc0).elim
        · exact hy0
      have hz0 : z.natAbs = 0 := by
        rw [Int.natAbs_mul] at hz0'
        rcases mul_eq_zero.mp hz0' with hc0 | hz0
        · exact (Int.natAbs_ne_zero.mpr hc hc0).elim
        · exact hz0
      apply hprim
      rw [hx0, hy0, hz0]
      simp
    have hle : henselNatPrimeExp p g ≤ γ := by
      have hle_of : ∀ w : ℤ, ¬ (p : ℤ) ∣ w → g ∣ (c * w).natAbs → henselNatPrimeExp p g ≤ γ := by
        intro w hnw hgdvd
        have hw0 : w ≠ 0 := fun h0 => hnw (by rw [h0]; exact dvd_zero _)
        have hcw_ne : (c * w).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hc hw0)
        have hle1 := henselNatPrimeExp_le_of_dvd hp hcw_ne hgdvd
        rw [Int.natAbs_mul, henselNatPrimeExp_mul hp (Int.natAbs_ne_zero.mpr hc)
          (Int.natAbs_ne_zero.mpr hw0), henselNatPrimeExp_eq_zero_of_not_dvd hnw, add_zero] at hle1
        exact hle1
      rcases (not_dvd_triple_gcd_iff x y z).mp hprim with hnx | hny | hnz
      · have hg0 : henselNatPrimeExp p g = 0 := by
          rw [henselNatPrimeExp_eq]
          exact ite_eq_right (fun h => hnx (Int.natCast_dvd.mpr
            (dvd_trans h.right.right (Nat.gcd_dvd_left _ _))))
        omega
      · exact hle_of y hny (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      · exact hle_of z hnz (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    exact primitivize_triple hp hle hgz hdvd2

private theorem zmod_exists_unit_conic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u v : ZMod p) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ x y : ZMod p, u * x ^ 2 + v * y ^ 2 = 1 := by
  set m := (p + 1) / 2
  have hp_gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
  have hm_lt : m < p := by omega
  have h2m : 2 * m = p + 1 := by
    have hodd : p % 2 = 1 := by
      rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨k, hk⟩; omega
    omega
  set f1 : ℕ → ZMod p := fun i => u * (i : ZMod p) ^ 2
  set f2 : ℕ → ZMod p := fun i => 1 - v * (i : ZMod p) ^ 2
  have hsq_inj : Set.InjOn (fun i : ℕ => (i : ZMod p) ^ 2) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hsub : ((i : ZMod p) - (j : ZMod p)) * ((i : ZMod p) + (j : ZMod p)) = 0 := by
      linear_combination hij
    rcases mul_eq_zero.mp hsub with h1 | h2
    · have heq : (i : ZMod p) = (j : ZMod p) := sub_eq_zero.mp h1
      have hvi := ZMod.val_natCast_of_lt (lt_trans hi hm_lt)
      have hvj := ZMod.val_natCast_of_lt (lt_trans hj hm_lt)
      rw [← hvi, ← hvj, heq]
    · have hcast : ((i + j : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_add] using h2
      have hdvd : p ∣ i + j := (ZMod.natCast_eq_zero_iff (i + j) p).mp hcast
      have hsum_lt : i + j < p := by omega
      have h0 : i + j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsum_lt
      omega
  have hf1_inj : Set.InjOn f1 (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    exact hsq_inj hi hj (mul_left_cancel₀ hu hij)
  have hf2_inj : Set.InjOn f2 (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    have h1 : v * (i : ZMod p) ^ 2 = v * (j : ZMod p) ^ 2 := by
      have := congrArg (fun z => 1 - z) hij
      simpa [f2] using this
    exact hsq_inj hi hj (mul_left_cancel₀ hv h1)
  set S1 := (Finset.range m).image f1
  set S2 := (Finset.range m).image f2
  have hc1 : S1.card = m := by rw [Finset.card_image_of_injOn hf1_inj, Finset.card_range]
  have hc2 : S2.card = m := by rw [Finset.card_image_of_injOn hf2_inj, Finset.card_range]
  have hndisj : ¬ Disjoint S1 S2 := by
    intro hdisj
    have hle := Finset.card_le_univ (S1 ∪ S2)
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, ZMod.card p] at hle
    omega
  rw [Finset.not_disjoint_iff] at hndisj
  rcases hndisj with ⟨w, hw1, hw2⟩
  rcases Finset.mem_image.mp hw1 with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hw2 with ⟨j, _, hj⟩
  refine ⟨(i : ZMod p), (j : ZMod p), ?_⟩
  have : u * (i : ZMod p) ^ 2 = 1 - v * (j : ZMod p) ^ 2 := hj.symm
  linear_combination this

/-- **Exact Local-Conic Solvability Criterion (`iff`) for Hilbert's Symbol.** For every prime `p`
(including `p = 2`) and all nonzero `a, b : ℤ`, `(a, b)_p = 1` iff `a x ^ 2 + b y ^ 2 ≡ z ^ 2`
admits a `p`-primitive solution modulo `p ^ k` for every `k ≥ 1`. -/
theorem hilbertSymPrime_eq_one_iff_local_conic {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSymPrime p a b = 1 ↔
      ∀ k : ℕ, 1 ≤ k →
        ∃ x y z : ℤ,
          ¬ p ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ∧
            ((p ^ k : ℕ) : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - z ^ 2 := by
  change hilbertSymPrime p a b = 1 ↔ HasLocalConic p a b
  rcases henselIntPrimeFree_spec hp ha hb with ⟨_, hfa, hnd_u, _, _, _⟩
  rcases henselIntPrimeFree_spec hp hb ha with ⟨_, hfb, hnd_v, _, _, _⟩
  set α := henselNatPrimeExp p a.natAbs
  set β := henselNatPrimeExp p b.natAbs
  set u := henselIntPrimeFree p a
  set v := henselIntPrimeFree p b
  have hu_ne : u ≠ 0 := fun h0 => hnd_u (by rw [h0]; exact dvd_zero _)
  have hv_ne : v ≠ 0 := fun h0 => hnd_v (by rw [h0]; exact dvd_zero _)
  set r₁ := α % 2
  set r₂ := β % 2
  set a' : ℤ := ((p ^ r₁ : ℕ) : ℤ) * u
  set b' : ℤ := ((p ^ r₂ : ℕ) : ℤ) * v
  have ha'_ne : a' ≠ 0 := mul_ne_zero (by exact_mod_cast pow_ne_zero _ hp.ne_zero) hu_ne
  have hb'_ne : b' ≠ 0 := mul_ne_zero (by exact_mod_cast pow_ne_zero _ hp.ne_zero) hv_ne
  have hsplit_sq : ∀ x : ℤ, x ≠ 0 →
      x = (((p ^ (henselNatPrimeExp p x.natAbs % 2) : ℕ) : ℤ) * henselIntPrimeFree p x) *
        (((p ^ (henselNatPrimeExp p x.natAbs / 2) : ℕ) : ℤ) ^ 2) := by
    intro x hx
    rcases henselIntPrimeFree_spec hp hx hx with ⟨_, hfx, _, _, _, _⟩
    set e := henselNatPrimeExp p x.natAbs
    have hexp : e = e % 2 + (e / 2 + e / 2) := by omega
    calc
      x = ((p ^ e : ℕ) : ℤ) * henselIntPrimeFree p x := hfx
      _ = ((p ^ (e % 2 + (e / 2 + e / 2)) : ℕ) : ℤ) * henselIntPrimeFree p x := by rw [← hexp]
      _ = ((p ^ (e % 2) : ℕ) : ℤ) * ((p ^ (e / 2) : ℕ) : ℤ) ^ 2 * henselIntPrimeFree p x := by
        rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul, sq]
      _ = (((p ^ (e % 2) : ℕ) : ℤ) * henselIntPrimeFree p x) *
            ((p ^ (e / 2) : ℕ) : ℤ) ^ 2 := by ring
  have ha_eq : a = a' * (((p ^ (α / 2) : ℕ) : ℤ) ^ 2) := hsplit_sq a ha
  have hb_eq : b = b' * (((p ^ (β / 2) : ℕ) : ℤ) ^ 2) := hsplit_sq b hb
  have hca_ne : ((p ^ (α / 2) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
  have hcb_ne : ((p ^ (β / 2) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
  have hsym_red : hilbertSymPrime p a b = hilbertSymPrime p a' b' := by
    rw [ha_eq,
      (hilbertSymPrime_bimul_and_sq hp ha'_ne ha'_ne ha'_ne hb hb hb hca_ne).right.right.left,
      hb_eq,
      (hilbertSymPrime_bimul_and_sq hp ha'_ne ha'_ne ha'_ne hb'_ne hb'_ne hb'_ne
        hcb_ne).right.right.right]
  have hloc_red : HasLocalConic p a b ↔ HasLocalConic p a' b' := by
    rw [ha_eq, hasLocalConic_mul_sq_left hp hca_ne, hb_eq, hasLocalConic_symm,
      hasLocalConic_mul_sq_left hp hcb_ne, hasLocalConic_symm]
  rw [hsym_red, hloc_red]
  have hr1 : r₁ = 0 ∨ r₁ = 1 := by omega
  have hr2 : r₂ = 0 ∨ r₂ = 1 := by omega
  have hsq_mod4 : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
    intro t
    have h1 : t ^ 2 % 4 = (t % 4) ^ 2 % 4 := (Int.mod_modEq t 4).symm.pow 2
    rw [h1]
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
      rw [h] <;> decide
  have hsq_mod4_mod2 : ∀ t : ℤ, t ^ 2 % 4 = (t % 2) ^ 2 % 4 := by
    intro t
    have h1 : t ^ 2 % 4 = (t % 4) ^ 2 % 4 := (Int.mod_modEq t 4).symm.pow 2
    have h2 : t % 2 = (t % 4) % 2 := by omega
    rw [h1, h2]
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
      rw [h] <;> decide
  have hodd_sq_mod8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := by
    intro t ht
    have h1 : t ^ 2 % 8 = (t % 8) ^ 2 % 8 := (Int.mod_modEq t 8).symm.pow 2
    rw [h1]
    rcases (by omega : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7) with h | h | h | h <;>
      rw [h] <;> decide
  have hmain_00 : ∀ u₀ v₀ : ℤ, ¬ (p : ℤ) ∣ u₀ → ¬ (p : ℤ) ∣ v₀ →
      (hilbertSymPrime p u₀ v₀ = 1 ↔ HasLocalConic p u₀ v₀) := by
    intro u₀ v₀ hnu hnv
    have hu0 : u₀ ≠ 0 := fun h => hnu (by rw [h]; exact dvd_zero _)
    have hv0 : v₀ ≠ 0 := fun h => hnv (by rw [h]; exact dvd_zero _)
    have hα0 : henselNatPrimeExp p u₀.natAbs = 0 := henselNatPrimeExp_eq_zero_of_not_dvd hnu
    have hβ0 : henselNatPrimeExp p v₀.natAbs = 0 := henselNatPrimeExp_eq_zero_of_not_dvd hnv
    by_cases hp2 : p = 2
    · subst hp2
      have hsym_eq : hilbertSymPrime 2 u₀ v₀ = 1 ↔ u₀ % 4 = 1 ∨ v₀ % 4 = 1 := by
        unfold hilbertSymPrime
        dsimp only
        simp only [hα0, hβ0, henselIntPrimeFree, pow_zero, Nat.cast_one, Int.ediv_one,
          Nat.cast_zero, zero_mul, add_zero, ite_true]
        rw [odd_eps2_mod8 hnu, odd_eps2_mod8 hnv]
        have h1 : u₀ % 8 = 1 ∨ u₀ % 8 = 3 ∨ u₀ % 8 = 5 ∨ u₀ % 8 = 7 := by omega
        have h2 : v₀ % 8 = 1 ∨ v₀ % 8 = 3 ∨ v₀ % 8 = 5 ∨ v₀ % 8 = 7 := by omega
        have hmodu : u₀ % 4 = (u₀ % 8) % 4 := by omega
        have hmodv : v₀ % 4 = (v₀ % 8) % 4 := by omega
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
          · rw [hmodu, hmodv, h1, h2]; decide
      rw [hsym_eq]
      constructor
      · intro hcond k hk
        have hlift : ∀ x₀ y₀ : ℤ, (u₀ * x₀ ^ 2 + v₀ * y₀ ^ 2) % 8 = 1 →
            ∃ x y z : ℤ, ¬ 2 ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ∧
              ((2 ^ k : ℕ) : ℤ) ∣ u₀ * x ^ 2 + v₀ * y ^ 2 - z ^ 2 := by
          intro x₀ y₀ hmod8
          have hodd : ¬ (2 : ℤ) ∣ u₀ * x₀ ^ 2 + v₀ * y₀ ^ 2 := by omega
          rcases (two_sq_modEq_pow_iff hodd).mpr hmod8 k hk with ⟨z, hz⟩
          refine ⟨x₀, y₀, z, ?_, ?_⟩
          · rw [not_dvd_triple_gcd_iff]
            right; right
            have hz1 := int_modEq_of_modEq_pow hk hz
            rw [pow_one, Int.modEq_iff_dvd] at hz1
            intro h2z
            rcases h2z with ⟨w, hw⟩
            rcases hz1 with ⟨q, hq⟩
            exact hodd ⟨2 * w ^ 2 - q, by rw [hw] at hq; ring_nf at hq ⊢; linarith⟩
          · rw [Int.modEq_iff_dvd] at hz
            simpa [neg_sub] using dvd_neg.mpr hz
        have h1 : u₀ % 8 = 1 ∨ u₀ % 8 = 5 ∨ v₀ % 8 = 1 ∨ v₀ % 8 = 5 := by omega
        rcases h1 with h | h | h | h
        · exact hlift 1 0 (by omega)
        · exact hlift 1 2 (by omega)
        · exact hlift 0 1 (by omega)
        · exact hlift 2 1 (by omega)
      · intro hloc
        by_contra hbad
        have hu4 : u₀ % 4 = 3 := by omega
        have hv4 : v₀ % 4 = 3 := by omega
        rcases hloc 2 (by decide) with ⟨x, y, z, hprim, hdvd⟩
        have hmod4 : (u₀ * x ^ 2 + v₀ * y ^ 2 - z ^ 2) % 4 = 0 := by omega
        have hx2 := hsq_mod4_mod2 x
        have hy2 := hsq_mod4_mod2 y
        have hz2 := hsq_mod4_mod2 z
        have heven : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
          have hx1 : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hy1 : y % 2 = 0 ∨ y % 2 = 1 := by omega
          have hz1 : z % 2 = 0 ∨ z % 2 = 1 := by omega
          have hcomb : (u₀ * x ^ 2 + v₀ * y ^ 2 - z ^ 2) % 4 =
              (3 * (x ^ 2 % 4) + 3 * (y ^ 2 % 4) - z ^ 2 % 4) % 4 := by
            have h1 : u₀ * x ^ 2 ≡ 3 * (x ^ 2 % 4) [ZMOD 4] :=
              (show u₀ ≡ 3 [ZMOD 4] from by change u₀ % 4 = 3 % 4; omega).mul
                (Int.mod_modEq _ 4).symm
            have h2 : v₀ * y ^ 2 ≡ 3 * (y ^ 2 % 4) [ZMOD 4] :=
              (show v₀ ≡ 3 [ZMOD 4] from by change v₀ % 4 = 3 % 4; omega).mul
                (Int.mod_modEq _ 4).symm
            exact (h1.add h2).sub (Int.mod_modEq _ 4).symm
          rw [hcomb, hx2, hy2, hz2] at hmod4
          rcases hx1 with hx1 | hx1 <;> rcases hy1 with hy1 | hy1 <;> rcases hz1 with hz1 | hz1 <;>
            · rw [hx1, hy1, hz1] at hmod4; omega
        apply (not_dvd_triple_gcd_iff x y z).mp hprim |> fun h => ?_
        rcases h with h | h | h <;> exact h (by omega)
    · have h1 : hilbertSymPrime p u₀ v₀ = 1 :=
        (hilbertSymPrime_symm_and_values hp hu0 hv0).right.right hp2 hnu hnv
      rw [h1]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      have : Fact p.Prime := ⟨hp⟩
      have hu_z : (u₀ : ZMod p) ≠ 0 := fun h => hnu ((ZMod.intCast_zmod_eq_zero_iff_dvd u₀ p).mp h)
      have hv_z : (v₀ : ZMod p) ≠ 0 := fun h => hnv ((ZMod.intCast_zmod_eq_zero_iff_dvd v₀ p).mp h)
      rcases zmod_exists_unit_conic hp2 (u₀ : ZMod p) (v₀ : ZMod p) hu_z hv_z with ⟨x₀, y₀, hxy⟩
      intro k hk
      set s : ℤ := u₀ * (x₀.val : ℤ) ^ 2 + v₀ * (y₀.val : ℤ) ^ 2
      have hs_mod : s ≡ 1 ^ 2 [ZMOD (p : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa [s] using hxy
      have hnd_s : ¬ (p : ℤ) ∣ s := by
        intro hbad
        rw [Int.modEq_iff_dvd] at hs_mod
        rcases hbad with ⟨w, hw⟩
        rcases hs_mod with ⟨q, hq⟩
        have hp1 : (p : ℤ) ∣ 1 := ⟨w + q, by linear_combination hq + hw⟩
        exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp hp1))
      rcases (oddPrime_sq_modEq_pow_iff hp hp2 hnd_s).mpr ⟨1, hs_mod⟩ k hk with ⟨z, hz⟩
      refine ⟨(x₀.val : ℤ), (y₀.val : ℤ), z, ?_, ?_⟩
      · rw [not_dvd_triple_gcd_iff]
        right; right
        intro hdz
        have hz1 := int_modEq_of_modEq_pow hk hz
        rw [pow_one, Int.modEq_iff_dvd] at hz1
        rcases hdz with ⟨w, hw⟩
        rcases hz1 with ⟨q, hq⟩
        exact hnd_s ⟨w ^ 2 * (p : ℤ) - q, by rw [hw] at hq; linear_combination -hq⟩
      · rw [Int.modEq_iff_dvd] at hz
        simpa [s, neg_sub] using dvd_neg.mpr hz
  have hmain_01 : ∀ u₀ v₀ : ℤ, ¬ (p : ℤ) ∣ u₀ → ¬ (p : ℤ) ∣ v₀ →
      (hilbertSymPrime p u₀ ((p : ℤ) * v₀) = 1 ↔ HasLocalConic p u₀ ((p : ℤ) * v₀)) := by
    intro u₀ v₀ hnu hnv
    have hα0 : henselNatPrimeExp p u₀.natAbs = 0 := henselNatPrimeExp_eq_zero_of_not_dvd hnu
    rcases henselNatPrimeExp_mul_prime_of_not_dvd hp hnv with ⟨hβ1, hfree_pv⟩
    have hfree_u : henselIntPrimeFree p u₀ = u₀ := by simp [henselIntPrimeFree, hα0]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [Nat.cast_ofNat] at hβ1 hfree_pv ⊢
      have hsym_eq : hilbertSymPrime 2 u₀ (2 * v₀) = 1 ↔
          u₀ % 8 = 1 ∨ (u₀ + 2 * v₀) % 8 = 1 := by
        unfold hilbertSymPrime
        dsimp only
        rw [hα0, hβ1, hfree_u, hfree_pv]
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, ite_true]
        rw [odd_eps2_mod8 hnu, odd_eps2_mod8 hnv, odd_omg2_mod8 hnu]
        have h1 : u₀ % 8 = 1 ∨ u₀ % 8 = 3 ∨ u₀ % 8 = 5 ∨ u₀ % 8 = 7 := by omega
        have h2 : v₀ % 8 = 1 ∨ v₀ % 8 = 3 ∨ v₀ % 8 = 5 ∨ v₀ % 8 = 7 := by omega
        have hmod : (u₀ + 2 * v₀) % 8 = (u₀ % 8 + 2 * (v₀ % 8)) % 8 := by omega
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
          · rw [hmod, h1, h2]; decide
      rw [hsym_eq]
      constructor
      · intro hcond k hk
        have hlift : ∀ y₀ : ℤ, (u₀ + 2 * v₀ * y₀ ^ 2) % 8 = 1 →
            ∃ x y z : ℤ, ¬ 2 ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ∧
              ((2 ^ k : ℕ) : ℤ) ∣ u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - z ^ 2 := by
          intro y₀ hmod8
          have hodd : ¬ (2 : ℤ) ∣ u₀ + 2 * v₀ * y₀ ^ 2 := by omega
          rcases (two_sq_modEq_pow_iff hodd).mpr hmod8 k hk with ⟨z, hz⟩
          refine ⟨1, y₀, z, ?_, ?_⟩
          · rw [not_dvd_triple_gcd_iff]; left; decide
          · rw [Int.modEq_iff_dvd] at hz
            have : u₀ * 1 ^ 2 + 2 * v₀ * y₀ ^ 2 - z ^ 2 = -(z ^ 2 - (u₀ + 2 * v₀ * y₀ ^ 2)) := by
              ring
            rw [this]
            exact dvd_neg.mpr hz
        rcases hcond with h1 | h2
        · exact hlift 0 (by omega)
        · exact hlift 1 (by omega)
      · intro hloc
        rcases hloc 3 (by decide) with ⟨x, y, z, hprim, hdvd⟩
        have h8 : (8 : ℤ) ∣ u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - z ^ 2 := by simpa using hdvd
        have hx_odd : x % 2 = 1 := by
          by_contra hx_ev
          have h2x : (2 : ℤ) ∣ x := by omega
          have h2z : (2 : ℤ) ∣ z := by
            have h2z2 : (2 : ℤ) ∣ z ^ 2 := by
              rcases h2x with ⟨w, hw⟩
              rcases h8 with ⟨q, hq⟩
              exact ⟨2 * u₀ * w ^ 2 + v₀ * y ^ 2 - 4 * q, by rw [hw] at hq; linarith⟩
            rcases int_prime_dvd_mul_of_prime Nat.prime_two
                (by simpa [sq] using h2z2) with h | h <;>
              exact h
          have h2y : (2 : ℤ) ∣ y := by
            rcases h2x with ⟨wx, hwx⟩
            rcases h2z with ⟨wz, hwz⟩
            rcases h8 with ⟨q, hq⟩
            have h2vy2 : (2 : ℤ) ∣ v₀ * y ^ 2 :=
              ⟨2 * q - u₀ * wx ^ 2 + wz ^ 2, by
                rw [hwx, hwz] at hq; ring_nf at hq ⊢; linarith⟩
            rcases int_prime_dvd_mul_of_prime Nat.prime_two h2vy2 with hbad | hy2
            · exact (hnv hbad).elim
            · rcases int_prime_dvd_mul_of_prime Nat.prime_two
                  (by simpa [sq] using hy2) with h | h <;>
                exact h
          rcases (not_dvd_triple_gcd_iff x y z).mp hprim with h | h | h
          · exact h h2x
          · exact h h2y
          · exact h h2z
        have hx2 := hodd_sq_mod8 x hx_odd
        have hz_odd : z % 2 = 1 := by
          rcases h8 with ⟨q, hq⟩
          have hz2_odd : z ^ 2 % 2 = 1 := by
            have : z ^ 2 = u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - 8 * q := by linarith
            rw [this]
            have hux : (u₀ * x ^ 2) % 2 = 1 := by
              rw [Int.mul_emod, show x ^ 2 % 2 = 1 by omega]; omega
            have h2v : 2 * v₀ * y ^ 2 = 2 * (v₀ * y ^ 2) := by ring
            rw [h2v]
            omega
          have hz_or : z % 2 = 0 ∨ z % 2 = 1 := by omega
          rcases hz_or with hz | hz
          · have hsq : z ^ 2 % 2 = (z % 2) ^ 2 % 2 := (Int.mod_modEq z 2).symm.pow 2
            rw [hz] at hsq; omega
          · exact hz
        have hz2 := hodd_sq_mod8 z hz_odd
        have hy2 := hsq_mod4 y
        have hmod8 : (u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - z ^ 2) % 8 = 0 := by omega
        have hstep1 : u₀ * x ^ 2 ≡ u₀ [ZMOD 8] := by
          have : x ^ 2 ≡ 1 [ZMOD 8] := by change x ^ 2 % 8 = 1 % 8; omega
          simpa using this.mul_left u₀
        have hstep2 : z ^ 2 ≡ 1 [ZMOD 8] := by change z ^ 2 % 8 = 1 % 8; omega
        rcases hy2 with hy0 | hy1
        · have h2vy : 2 * v₀ * y ^ 2 ≡ 0 [ZMOD 8] := by
            rw [Int.modEq_iff_dvd]
            have h4y : (4 : ℤ) ∣ y ^ 2 := by omega
            rcases h4y with ⟨w, hw⟩
            exact ⟨-v₀ * w, by rw [hw]; ring⟩
          have htot : u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - z ^ 2 ≡ u₀ - 1 [ZMOD 8] := by
            simpa using (hstep1.add h2vy).sub hstep2
          have : (u₀ - 1) % 8 = 0 := by
            have := htot.symm; change (u₀ - 1) % 8 = _ at this; omega
          left; omega
        · have h2vy : 2 * v₀ * y ^ 2 ≡ 2 * v₀ [ZMOD 8] := by
            rw [Int.modEq_iff_dvd]
            have h4y : (4 : ℤ) ∣ 1 - y ^ 2 := by omega
            rcases h4y with ⟨w, hw⟩
            exact ⟨v₀ * w, by linear_combination 2 * v₀ * hw⟩
          have htot : u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - z ^ 2 ≡ u₀ + 2 * v₀ - 1 [ZMOD 8] :=
            (hstep1.add h2vy).sub hstep2
          have : (u₀ + 2 * v₀ - 1) % 8 = 0 := by
            have := htot.symm; change (u₀ + 2 * v₀ - 1) % 8 = _ at this; omega
          right; omega
    · have hsym_eq : hilbertSymPrime p u₀ ((p : ℤ) * v₀) = oddPrimeQuadSym p u₀ := by
        unfold hilbertSymPrime
        dsimp only
        rw [hα0, hβ1, hfree_u, hfree_pv, ite_eq_right hp2]
        simp
      rw [hsym_eq, (oddPrimeQuadSym_spec hp hp2 u₀ 1).right hnu |>.right]
      constructor
      · intro hsq k hk
        rcases (oddPrime_sq_modEq_pow_iff hp hp2 hnu).mpr hsq k hk with ⟨z, hz⟩
        refine ⟨1, 0, z, ?_, ?_⟩
        · rw [not_dvd_triple_gcd_iff]
          left
          intro h
          exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp h))
        · rw [Int.modEq_iff_dvd] at hz
          have : u₀ * 1 ^ 2 + (p : ℤ) * v₀ * 0 ^ 2 - z ^ 2 = -(z ^ 2 - u₀) := by ring
          rw [this]
          exact dvd_neg.mpr hz
      · intro hloc
        rcases hloc 2 (by decide) with ⟨x, y, z, hprim, hdvd⟩
        have hnx : ¬ (p : ℤ) ∣ x := by
          intro hpx
          have hpz : (p : ℤ) ∣ z := by
            have hp1 : (p : ℤ) ∣ u₀ * x ^ 2 + (p : ℤ) * v₀ * y ^ 2 - z ^ 2 :=
              dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by decide))) hdvd
            rcases hpx with ⟨wx, hwx⟩
            rcases hp1 with ⟨q, hq⟩
            have hz2 : (p : ℤ) ∣ z * z :=
              ⟨u₀ * (p : ℤ) * wx ^ 2 + v₀ * y ^ 2 - q, by rw [hwx] at hq; linarith⟩
            rcases int_prime_dvd_mul_of_prime hp hz2 with h | h <;> exact h
          have hpy : (p : ℤ) ∣ y := by
            rcases hpx with ⟨wx, hwx⟩
            rcases hpz with ⟨wz, hwz⟩
            rcases hdvd with ⟨q, hq⟩
            have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            have hvy2 : (p : ℤ) ∣ v₀ * y ^ 2 := by
              refine ⟨q - u₀ * wx ^ 2 + wz ^ 2, ?_⟩
              apply mul_left_cancel₀ hp_ne
              rw [hwx, hwz] at hq
              have hsqp : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by rw [sq, Nat.cast_mul]
              rw [hsqp] at hq
              linarith
            rcases int_prime_dvd_mul_of_prime hp hvy2 with hbad | hy2
            · exact (hnv hbad).elim
            · rcases int_prime_dvd_mul_of_prime hp (by simpa [sq] using hy2) with h | h <;> exact h
          rcases (not_dvd_triple_gcd_iff x y z).mp hprim with h | h | h
          · exact h hpx
          · exact h hpy
          · exact h hpz
        have hinv := int_prime_dvd_one_sub_mul_gcdA hp hnx
        set ix := Int.gcdA x (p : ℤ)
        refine ⟨z * ix, ?_⟩
        rw [Int.modEq_iff_dvd]
        have hp1 : (p : ℤ) ∣ u₀ * x ^ 2 + (p : ℤ) * v₀ * y ^ 2 - z ^ 2 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by decide))) hdvd
        rcases hp1 with ⟨q, hq⟩
        rcases hinv with ⟨s, hs⟩
        refine ⟨(v₀ * y ^ 2 - q) * ix ^ 2 - u₀ * s * (1 + x * ix), ?_⟩
        linear_combination ix ^ 2 * (-hq) - u₀ * (1 + x * ix) * hs
  have hmain_11 : ∀ u₀ v₀ : ℤ, ¬ (p : ℤ) ∣ u₀ → ¬ (p : ℤ) ∣ v₀ →
      (hilbertSymPrime p ((p : ℤ) * u₀) ((p : ℤ) * v₀) = 1 ↔
        HasLocalConic p ((p : ℤ) * u₀) ((p : ℤ) * v₀)) := by
    intro u₀ v₀ hnu hnv
    rcases henselNatPrimeExp_mul_prime_of_not_dvd hp hnu with ⟨hpu_exp, hfree_pu⟩
    rcases henselNatPrimeExp_mul_prime_of_not_dvd hp hnv with ⟨hpv_exp, hfree_pv⟩
    by_cases hp2 : p = 2
    · subst hp2
      simp only [Nat.cast_ofNat] at hpu_exp hpv_exp hfree_pu hfree_pv ⊢
      have hsym_eq : hilbertSymPrime 2 (2 * u₀) (2 * v₀) = 1 ↔
          (u₀ + v₀) % 8 = 0 ∨ (u₀ + v₀) % 8 = 2 := by
        unfold hilbertSymPrime
        dsimp only
        rw [hpu_exp, hpv_exp, hfree_pu, hfree_pv]
        simp only [Nat.cast_one, one_mul, ite_true]
        rw [odd_eps2_mod8 hnu, odd_eps2_mod8 hnv, odd_omg2_mod8 hnu, odd_omg2_mod8 hnv]
        have h1 : u₀ % 8 = 1 ∨ u₀ % 8 = 3 ∨ u₀ % 8 = 5 ∨ u₀ % 8 = 7 := by omega
        have h2 : v₀ % 8 = 1 ∨ v₀ % 8 = 3 ∨ v₀ % 8 = 5 ∨ v₀ % 8 = 7 := by omega
        have hmod : (u₀ + v₀) % 8 = (u₀ % 8 + v₀ % 8) % 8 := by omega
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
          · rw [hmod, h1, h2]; decide
      rw [hsym_eq]
      constructor
      · intro hcond k hk
        have hlift11 : ∀ c : ℤ, (u₀ * (2 * c ^ 2 - v₀)) % 8 = 1 →
            ∃ x y z : ℤ, ¬ 2 ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ∧
              ((2 ^ k : ℕ) : ℤ) ∣ 2 * u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - z ^ 2 := by
          intro c hmod8
          have hodd : ¬ (2 : ℤ) ∣ u₀ * (2 * c ^ 2 - v₀) := by omega
          rcases (two_sq_modEq_pow_iff hodd).mpr hmod8 k hk with ⟨r, hr⟩
          refine ⟨r, u₀, 2 * c * u₀, ?_, ?_⟩
          · rw [not_dvd_triple_gcd_iff]; right; left; exact hnu
          · rw [Int.modEq_iff_dvd] at hr
            rcases hr with ⟨w, hw⟩
            exact ⟨2 * u₀ * w, by linear_combination 2 * u₀ * hw⟩
        have hmod8_of : ∀ c : ℤ, (u₀ * (2 * c ^ 2 - v₀)) % 8 =
            ((u₀ % 8) * (2 * c ^ 2 - v₀ % 8)) % 8 := fun c =>
          (Int.mod_modEq u₀ 8).symm.mul ((Int.ModEq.refl _).sub (Int.mod_modEq v₀ 8).symm)
        have h1 : u₀ % 8 = 1 ∨ u₀ % 8 = 3 ∨ u₀ % 8 = 5 ∨ u₀ % 8 = 7 := by omega
        have h2' : v₀ % 8 = 1 ∨ v₀ % 8 = 3 ∨ v₀ % 8 = 5 ∨ v₀ % 8 = 7 := by omega
        rcases hcond with h0 | h2
        · apply hlift11 0
          rw [hmod8_of 0]
          rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2' with h2' | h2' | h2' | h2' <;>
            · rw [h1, h2']; omega
        · apply hlift11 1
          rw [hmod8_of 1]
          rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2' with h2' | h2' | h2' | h2' <;>
            · rw [h1, h2']; omega
      · intro hloc
        rcases hloc 4 (by decide) with ⟨x, y, z, hprim, hdvd⟩
        have h16 : (16 : ℤ) ∣ 2 * u₀ * x ^ 2 + 2 * v₀ * y ^ 2 - z ^ 2 := by simpa using hdvd
        have h2z : (2 : ℤ) ∣ z := by
          rcases h16 with ⟨q, hq⟩
          have hz2 : (2 : ℤ) ∣ z * z := ⟨u₀ * x ^ 2 + v₀ * y ^ 2 - 8 * q, by linarith⟩
          rcases int_prime_dvd_mul_of_prime Nat.prime_two hz2 with h | h <;> exact h
        rcases h2z with ⟨w, hw⟩
        have h8 : (8 : ℤ) ∣ u₀ * x ^ 2 + v₀ * y ^ 2 - 2 * w ^ 2 := by
          rcases h16 with ⟨q, hq⟩
          exact ⟨q, by rw [hw] at hq; linarith⟩
        have hxy_odd : x % 2 = 1 ∧ y % 2 = 1 := by
          have hpar_contra : ∀ u' v' a' b' : ℤ, ¬ (2 : ℤ) ∣ v' →
              (8 : ℤ) ∣ u' * a' ^ 2 + v' * b' ^ 2 - 2 * w ^ 2 →
              a' % 2 = 0 → b' % 2 = 1 → False := by
            intro u' v' a' b' hnv' h8' ha' hb'
            rcases h8' with ⟨q, hq⟩
            rcases (by omega : (2 : ℤ) ∣ a') with ⟨t, ht⟩
            have hb2 : b' ^ 2 % 2 = 1 := by
              have : b' ^ 2 % 2 = (b' % 2) ^ 2 % 2 := (Int.mod_modEq b' 2).symm.pow 2
              rw [this, hb']; decide
            have hv'b : (v' * b' ^ 2) % 2 = 1 := by rw [Int.mul_emod, hb2]; omega
            have hu'a : (u' * (2 * t) ^ 2) % 2 = 0 := by
              have : u' * (2 * t) ^ 2 = 2 * (2 * u' * t ^ 2) := by ring
              omega
            rw [ht] at hq
            omega
          rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;>
            rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy
          · exfalso
            rcases (not_dvd_triple_gcd_iff x y z).mp hprim with h | h | h
            · exact h (by omega)
            · exact h (by omega)
            · exact h ⟨w, hw⟩
          · exact (hpar_contra u₀ v₀ x y hnv h8 hx hy).elim
          · exact (hpar_contra v₀ u₀ y x hnu
              (by simpa [add_comm (u₀ * x ^ 2)] using h8) hy hx).elim
          · exact ⟨hx, hy⟩
        have hx2 := hodd_sq_mod8 x hxy_odd.left
        have hy2 := hodd_sq_mod8 y hxy_odd.right
        have hw2 : (2 * w ^ 2) % 8 = 0 ∨ (2 * w ^ 2) % 8 = 2 := by
          have h1 := hsq_mod4 w; omega
        have hstep : u₀ * x ^ 2 + v₀ * y ^ 2 - 2 * w ^ 2 ≡ u₀ + v₀ - 2 * w ^ 2 [ZMOD 8] := by
          have h1 : u₀ * x ^ 2 ≡ u₀ [ZMOD 8] := by
            simpa using
              (show x ^ 2 ≡ 1 [ZMOD 8] from by change x ^ 2 % 8 = 1 % 8; omega).mul_left u₀
          have h2 : v₀ * y ^ 2 ≡ v₀ [ZMOD 8] := by
            simpa using
              (show y ^ 2 ≡ 1 [ZMOD 8] from by change y ^ 2 % 8 = 1 % 8; omega).mul_left v₀
          exact (h1.add h2).sub (Int.ModEq.refl _)
        have h0 : (u₀ + v₀ - 2 * w ^ 2) % 8 = 0 := by
          have h8m : (u₀ * x ^ 2 + v₀ * y ^ 2 - 2 * w ^ 2) % 8 = 0 := by omega
          have := hstep.symm
          change (u₀ + v₀ - 2 * w ^ 2) % 8 = _ at this
          omega
        omega
    · have hnd_nuv : ¬ (p : ℤ) ∣ -u₀ * v₀ := by
        intro h
        rcases int_prime_dvd_mul_of_prime hp h with h1 | h2
        · exact hnu (dvd_neg.mp h1)
        · exact hnv h2
      have hsym_eq : hilbertSymPrime p ((p : ℤ) * u₀) ((p : ℤ) * v₀) =
          oddPrimeQuadSym p (-u₀ * v₀) := by
        unfold hilbertSymPrime
        dsimp only
        rw [hpu_exp, hpv_exp, hfree_pu, hfree_pv, ite_eq_right hp2]
        simp only [one_mul, pow_one]
        rw [(oddPrimeQuadSym_spec hp hp2 (-u₀) v₀).left,
          show -u₀ = (-1) * u₀ by ring, (oddPrimeQuadSym_spec hp hp2 (-1) u₀).left,
          oddPrimeQuadSym_neg_one hp hp2]
      rw [hsym_eq, (oddPrimeQuadSym_spec hp hp2 (-u₀ * v₀) 1).right hnd_nuv |>.right]
      constructor
      · intro hsq k hk
        rcases (oddPrime_sq_modEq_pow_iff hp hp2 hnd_nuv).mpr hsq k hk with ⟨r, hr⟩
        refine ⟨r, u₀, 0, ?_, ?_⟩
        · rw [not_dvd_triple_gcd_iff]; right; left; exact hnu
        · rw [Int.modEq_iff_dvd] at hr
          rcases hr with ⟨w, hw⟩
          refine ⟨(p : ℤ) * u₀ * w, ?_⟩
          linear_combination (p : ℤ) * u₀ * hw
      · intro hloc
        rcases hloc 2 (by decide) with ⟨x, y, z, hprim, hdvd⟩
        have hpz : (p : ℤ) ∣ z := by
          have hp1 : (p : ℤ) ∣ (p : ℤ) * u₀ * x ^ 2 + (p : ℤ) * v₀ * y ^ 2 - z ^ 2 :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by decide))) hdvd
          rcases hp1 with ⟨q, hq⟩
          have hz2 : (p : ℤ) ∣ z * z := ⟨u₀ * x ^ 2 + v₀ * y ^ 2 - q, by linarith⟩
          rcases int_prime_dvd_mul_of_prime hp hz2 with h | h <;> exact h
        rcases hpz with ⟨w, hw⟩
        have hp_dvd_sum : (p : ℤ) ∣ u₀ * x ^ 2 + v₀ * y ^ 2 := by
          rcases hdvd with ⟨q, hq⟩
          have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hsqp : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by rw [sq, Nat.cast_mul]
          refine ⟨q + w ^ 2, ?_⟩
          apply mul_left_cancel₀ hp_ne
          rw [hw, hsqp] at hq
          linarith
        have hny : ¬ (p : ℤ) ∣ y := by
          intro hpy
          have hpx : (p : ℤ) ∣ x := by
            rcases hpy with ⟨wy, hwy⟩
            rcases hp_dvd_sum with ⟨q, hq⟩
            have hux2 : (p : ℤ) ∣ u₀ * x ^ 2 :=
              ⟨q - v₀ * (p : ℤ) * wy ^ 2, by rw [hwy] at hq; linarith⟩
            rcases int_prime_dvd_mul_of_prime hp hux2 with hbad | hx2
            · exact (hnu hbad).elim
            · rcases int_prime_dvd_mul_of_prime hp (by simpa [sq] using hx2) with h | h <;> exact h
          rcases (not_dvd_triple_gcd_iff x y z).mp hprim with h | h | h
          · exact h hpx
          · exact h hpy
          · exact h ⟨w, hw⟩
        have hinv := int_prime_dvd_one_sub_mul_gcdA hp hny
        set iy := Int.gcdA y (p : ℤ)
        refine ⟨u₀ * x * iy, ?_⟩
        rw [Int.modEq_iff_dvd]
        rcases hp_dvd_sum with ⟨q, hq⟩
        rcases hinv with ⟨s, hs⟩
        refine ⟨u₀ * q * iy ^ 2 + u₀ * v₀ * s * (1 + y * iy), ?_⟩
        linear_combination u₀ * iy ^ 2 * hq + u₀ * v₀ * (1 + y * iy) * hs
  rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
  · simpa [a', b', h1, h2] using hmain_00 u v hnd_u hnd_v
  · simpa [a', b', h1, h2] using hmain_01 u v hnd_u hnd_v
  · rw [(hilbertSymPrime_symm_and_values hp ha'_ne hb'_ne).right.left, hasLocalConic_symm]
    simpa [a', b', h1, h2] using hmain_01 v u hnd_v hnd_u
  · simpa [a', b', h1, h2] using hmain_11 u v hnd_u hnd_v

private theorem hilbert_prod_S_gen (S : Finset ℕ) (hSprime : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) :
    let P : ℤ → ℤ → ℤ := fun a b => hilbertSymArch a b * ∏ p ∈ S, hilbertSymPrime p a b
    P (-1) (-1) = 1 ∧ P (-1) 2 = 1 ∧ P 2 2 = 1 ∧
      (∀ q ∈ S, q ≠ 2 → P (-1) (q : ℤ) = 1 ∧ P 2 (q : ℤ) = 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ 2 → q ≠ 2 → P (p : ℤ) (q : ℤ) = 1) := by
  intro P
  have hprime_free_self : ∀ q : ℕ, q.Prime →
      henselNatPrimeExp q (q : ℤ).natAbs = 1 ∧ henselIntPrimeFree q (q : ℤ) = 1 := by
    intro q hq
    have h1 : ¬ (q : ℤ) ∣ 1 := fun h => hq.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp h))
    simpa [mul_one] using henselNatPrimeExp_mul_prime_of_not_dvd hq h1
  have hprime_coprime : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro p q hp hq hpq hd
    rcases hq.eq_one_or_self_of_dvd p (Int.natCast_dvd.mp hd) with h1 | heq
    · exact hp.ne_one h1
    · exact hpq heq
  have hP_of_units : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
      (∀ p ∈ S, p ≠ 2 → ¬ (p : ℤ) ∣ a) → (∀ p ∈ S, p ≠ 2 → ¬ (p : ℤ) ∣ b) →
      hilbertSymArch a b * hilbertSymPrime 2 a b = 1 → P a b = 1 := by
    intro a b ha hb hna hnb h2v
    simp only [P]
    rw [Finset.prod_eq_single 2
      (fun p hp hp2 => (hilbertSymPrime_symm_and_values (hSprime p hp) ha hb).right.right hp2
        (hna p hp hp2) (hnb p hp hp2))
      (fun h => (h h2).elim)]
    exact h2v
  have hnd_neg1 : ∀ p ∈ S, p ≠ 2 → ¬ (p : ℤ) ∣ (-1 : ℤ) := fun p hp _ h =>
    (hSprime p hp).ne_one (Nat.dvd_one.mp (by simpa using Int.natCast_dvd.mp h))
  have hnd_two : ∀ p ∈ S, p ≠ 2 → ¬ (p : ℤ) ∣ (2 : ℤ) := fun p hp hp2 =>
    hprime_coprime p 2 (hSprime p hp) Nat.prime_two hp2
  have hP_neg1_neg1 : P (-1) (-1) = 1 :=
    hP_of_units (-1) (-1) (by decide) (by decide) hnd_neg1 hnd_neg1 (by decide)
  have hP_neg1_2 : P (-1) 2 = 1 :=
    hP_of_units (-1) 2 (by decide) (by decide) hnd_neg1 hnd_two (by decide)
  have hP_2_2 : P 2 2 = 1 :=
    hP_of_units 2 2 (by decide) (by decide) hnd_two hnd_two (by decide)
  have hP_neg1_q : ∀ q ∈ S, q ≠ 2 → P (-1) (q : ℤ) = 1 := by
    intro q hqS hq2
    have hq := hSprime q hqS
    simp only [P]
    have harch : hilbertSymArch (-1) (q : ℤ) = 1 := by
      unfold hilbertSymArch; exact ite_eq_right (by omega)
    rw [harch, one_mul, ← Finset.mul_prod_erase S _ h2,
      Finset.prod_eq_single q
        (fun p hp hpq => by
          have hpS := Finset.mem_of_mem_erase hp
          have hp2 := Finset.ne_of_mem_erase hp
          exact (hilbertSymPrime_symm_and_values (hSprime p hpS) (by decide)
            (by exact_mod_cast hq.ne_zero)).right.right hp2 (hnd_neg1 p hpS hp2)
            (hprime_coprime p q (hSprime p hpS) hq hpq))
        (fun h => (h (Finset.mem_erase.mpr ⟨hq2, hqS⟩)).elim)]
    have h2_val : hilbertSymPrime 2 (-1) (q : ℤ) = (-1 : ℤ) ^ (q / 2) := by
      have hnd2_q : ¬ (2 : ℤ) ∣ (q : ℤ) := hprime_coprime 2 q Nat.prime_two hq hq2.symm
      have hq_exp0 := henselNatPrimeExp_eq_zero_of_not_dvd hnd2_q
      have hn1_exp0 : henselNatPrimeExp 2 (-1 : ℤ).natAbs = 0 := by
        rw [henselNatPrimeExp_eq]; decide
      unfold hilbertSymPrime
      dsimp only
      simp only [henselIntPrimeFree, hq_exp0, hn1_exp0, pow_zero, Nat.cast_one, Int.ediv_one,
        Nat.cast_zero, zero_mul, add_zero, ite_true]
      rw [odd_eps2_mod8 hnd2_q]
      have hq8 : (q : ℤ) % 8 = 1 ∨ (q : ℤ) % 8 = 3 ∨ (q : ℤ) % 8 = 5 ∨ (q : ℤ) % 8 = 7 := by omega
      rcases hq8 with h | h | h | h
      · rw [h, Even.neg_one_pow ⟨q / 4, by omega⟩]; decide
      · rw [h, Odd.neg_one_pow ⟨q / 4, by omega⟩]; decide
      · rw [h, Even.neg_one_pow ⟨q / 4, by omega⟩]; decide
      · rw [h, Odd.neg_one_pow ⟨q / 4, by omega⟩]; decide
    have hq_val : hilbertSymPrime q (-1) (q : ℤ) = (-1 : ℤ) ^ (q / 2) := by
      rcases hprime_free_self q hq with ⟨hq1, _⟩
      have hn1_exp0 := henselNatPrimeExp_eq_zero_of_not_dvd (hnd_neg1 q hqS hq2)
      unfold hilbertSymPrime
      dsimp only
      rw [hq1, hn1_exp0, ite_eq_right hq2]
      simp only [henselIntPrimeFree, hn1_exp0, pow_zero, Nat.cast_one, Int.ediv_one, zero_mul,
        pow_one, one_mul, mul_one]
      exact oddPrimeQuadSym_neg_one hq hq2
    rw [h2_val, hq_val, ← pow_add, ← two_mul, Even.neg_one_pow ⟨q / 2, two_mul _⟩]
  have hP_2_q : ∀ q ∈ S, q ≠ 2 → P 2 (q : ℤ) = 1 := by
    intro q hqS hq2
    have hq := hSprime q hqS
    simp only [P]
    have harch : hilbertSymArch 2 (q : ℤ) = 1 := by
      unfold hilbertSymArch; exact ite_eq_right (by omega)
    rw [harch, one_mul, ← Finset.mul_prod_erase S _ h2,
      Finset.prod_eq_single q
        (fun p hp hpq => by
          have hpS := Finset.mem_of_mem_erase hp
          have hp2 := Finset.ne_of_mem_erase hp
          exact (hilbertSymPrime_symm_and_values (hSprime p hpS) (by decide)
            (by exact_mod_cast hq.ne_zero)).right.right hp2 (hnd_two p hpS hp2)
            (hprime_coprime p q (hSprime p hpS) hq hpq))
        (fun h => (h (Finset.mem_erase.mpr ⟨hq2, hqS⟩)).elim)]
    have h2_val : hilbertSymPrime 2 2 (q : ℤ) = (-1 : ℤ) ^ ((q ^ 2 - 1) / 8) := by
      have hnd2_q : ¬ (2 : ℤ) ∣ (q : ℤ) := hprime_coprime 2 q Nat.prime_two hq hq2.symm
      have hq_exp0 := henselNatPrimeExp_eq_zero_of_not_dvd hnd2_q
      rcases hprime_free_self 2 Nat.prime_two with ⟨h21, h2f1⟩
      simp only [Nat.cast_ofNat] at h21 h2f1
      unfold hilbertSymPrime
      dsimp only
      rw [h21, hq_exp0, h2f1]
      simp only [henselIntPrimeFree, hq_exp0, pow_zero, Nat.cast_one, Int.ediv_one, Nat.cast_zero,
        zero_mul, add_zero, one_mul, ite_true]
      rw [odd_omg2_mod8 hnd2_q]
      have hq_odd : q % 2 = 1 := by rcases hq.odd_of_ne_two hq2 with ⟨t, ht⟩; omega
      rw [odd_sq_sub_one_div8 hq_odd, neg_one_pow_eq_pow_mod_two]
      have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
      have hz8 : (q : ℤ) % 8 = ((q % 8 : ℕ) : ℤ) := by omega
      rw [hz8]
      rcases hq8 with h | h | h | h <;> simp only [h]
      · rw [show (8 * (q / 8) ^ 2 + 2 * (q / 8) * 1 + (1 ^ 2 - 1) / 8) % 2 = 0 by omega]; norm_num
      · rw [show (8 * (q / 8) ^ 2 + 2 * (q / 8) * 3 + (3 ^ 2 - 1) / 8) % 2 = 1 by omega]; norm_num
      · rw [show (8 * (q / 8) ^ 2 + 2 * (q / 8) * 5 + (5 ^ 2 - 1) / 8) % 2 = 1 by omega]; norm_num
      · rw [show (8 * (q / 8) ^ 2 + 2 * (q / 8) * 7 + (7 ^ 2 - 1) / 8) % 2 = 0 by omega]; norm_num
    have hq_val : hilbertSymPrime q 2 (q : ℤ) = (-1 : ℤ) ^ ((q ^ 2 - 1) / 8) := by
      rcases hprime_free_self q hq with ⟨hq1, _⟩
      have h2_exp0 := henselNatPrimeExp_eq_zero_of_not_dvd (hnd_two q hqS hq2)
      unfold hilbertSymPrime
      dsimp only
      rw [hq1, h2_exp0, ite_eq_right hq2]
      simp only [henselIntPrimeFree, h2_exp0, pow_zero, Nat.cast_one, Int.ediv_one, zero_mul,
        pow_one, one_mul, mul_one]
      exact oddPrimeQuadSym_two hq hq2
    rw [h2_val, hq_val, ← pow_add, ← two_mul, Even.neg_one_pow ⟨_, two_mul _⟩]
  refine ⟨hP_neg1_neg1, hP_neg1_2, hP_2_2, fun q hqS hq2 => ⟨hP_neg1_q q hqS hq2, hP_2_q q hqS hq2⟩,
    ?_⟩
  intro p hpS q hqS hp2 hq2
  have hp := hSprime p hpS
  have hq := hSprime q hqS
  by_cases hpq : p = q
  · subst hpq
    have hst : ∀ r ∈ S, hilbertSymPrime r (p : ℤ) (p : ℤ) = hilbertSymPrime r (-1) (p : ℤ) := by
      intro r hr
      have hrp := hSprime r hr
      have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hnp : -(p : ℤ) ≠ 0 := neg_ne_zero.mpr hpz
      have hmul := (hilbertSymPrime_bimul_and_sq hrp hpz (by decide : (-1 : ℤ) ≠ 0)
        hnp hpz hpz hpz hpz).left
      rw [show (-1 : ℤ) * (-(p : ℤ)) = (p : ℤ) by ring] at hmul
      rw [hmul, (hilbertSymPrime_symm_and_values hrp hnp hpz).right.left,
        (hilbertSymPrime_steinberg hrp hpz).left, mul_one]
    have harch : hilbertSymArch (p : ℤ) (p : ℤ) = hilbertSymArch (-1) (p : ℤ) := by
      unfold hilbertSymArch; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simpa only [P, harch, Finset.prod_congr rfl hst] using hP_neg1_q p hpS hp2
  · simp only [P]
    have harch : hilbertSymArch (p : ℤ) (q : ℤ) = 1 := by
      unfold hilbertSymArch; exact ite_eq_right (by omega)
    rw [harch, one_mul, ← Finset.mul_prod_erase S _ h2,
      ← Finset.mul_prod_erase (S.erase 2) _ (Finset.mem_erase.mpr ⟨hp2, hpS⟩),
      Finset.prod_eq_single q
        (fun r hr hrq => by
          have hrS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
          have hrp := Finset.ne_of_mem_erase hr
          have hr2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          exact (hilbertSymPrime_symm_and_values (hSprime r hrS) (by exact_mod_cast hp.ne_zero)
            (by exact_mod_cast hq.ne_zero)).right.right hr2
            (hprime_coprime r p (hSprime r hrS) hp hrp)
            (hprime_coprime r q (hSprime r hrS) hq hrq))
        (fun h => (h (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_erase.mpr ⟨hq2, hqS⟩⟩)).elim)]
    have h2_val : hilbertSymPrime 2 (p : ℤ) (q : ℤ) = (-1 : ℤ) ^ ((p / 2) * (q / 2)) := by
      have hnd2_p : ¬ (2 : ℤ) ∣ (p : ℤ) := hprime_coprime 2 p Nat.prime_two hp hp2.symm
      have hnd2_q : ¬ (2 : ℤ) ∣ (q : ℤ) := hprime_coprime 2 q Nat.prime_two hq hq2.symm
      have hp_e0 := henselNatPrimeExp_eq_zero_of_not_dvd hnd2_p
      have hq_e0 := henselNatPrimeExp_eq_zero_of_not_dvd hnd2_q
      unfold hilbertSymPrime
      dsimp only
      simp only [henselIntPrimeFree, hp_e0, hq_e0, pow_zero, Nat.cast_one, Int.ediv_one,
        Nat.cast_zero, zero_mul, add_zero, ite_true]
      rw [odd_eps2_mod8 hnd2_p, odd_eps2_mod8 hnd2_q]
      have hp8 : (p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 3 ∨ (p : ℤ) % 8 = 5 ∨ (p : ℤ) % 8 = 7 := by omega
      have hq8 : (q : ℤ) % 8 = 1 ∨ (q : ℤ) % 8 = 3 ∨ (q : ℤ) % 8 = 5 ∨ (q : ℤ) % 8 = 7 := by omega
      rcases hp8 with h1 | h1 | h1 | h1 <;> rcases hq8 with h2' | h2' | h2' | h2' <;>
        · rw [h1, h2', neg_one_pow_eq_pow_mod_two]
          have hpar : ((p / 2) * (q / 2)) % 2 = ((p / 2 % 2) * (q / 2 % 2)) % 2 := Nat.mul_mod _ _ 2
          rw [hpar]
          have hp2' : p / 2 % 2 = if (p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 5 then 0 else 1 := by
            split_ifs <;> omega
          have hq2' : q / 2 % 2 = if (q : ℤ) % 8 = 1 ∨ (q : ℤ) % 8 = 5 then 0 else 1 := by
            split_ifs <;> omega
          rw [hp2', hq2', h1, h2']
          decide
    have hodd_val : ∀ r s : ℕ, r.Prime → s.Prime → r ≠ 2 → r ≠ s →
        hilbertSymPrime r (r : ℤ) (s : ℤ) = oddPrimeQuadSym r (s : ℤ) := by
      intro r s hr hs hr2 hrs
      rcases hprime_free_self r hr with ⟨hr1, _⟩
      have hs_e0 := henselNatPrimeExp_eq_zero_of_not_dvd (hprime_coprime r s hr hs hrs)
      have hsf : henselIntPrimeFree r (s : ℤ) = (s : ℤ) := by
        simp [henselIntPrimeFree, show henselNatPrimeExp r s = 0 by simpa using hs_e0]
      unfold hilbertSymPrime
      dsimp only
      rw [ite_eq_right hr2, hr1, hs_e0, hsf]
      simp
    have hp_val : hilbertSymPrime p (p : ℤ) (q : ℤ) = oddPrimeQuadSym p (q : ℤ) :=
      hodd_val p q hp hq hp2 hpq
    have hq_val : hilbertSymPrime q (p : ℤ) (q : ℤ) = oddPrimeQuadSym q (p : ℤ) := by
      rw [(hilbertSymPrime_symm_and_values hq (by exact_mod_cast hp.ne_zero)
        (by exact_mod_cast hq.ne_zero)).right.left]
      exact hodd_val q p hq hp hq2 (Ne.symm hpq)
    rw [h2_val, hp_val, hq_val, oddPrimeQuadSym_reciprocity hp hq hp2 hq2 hpq,
      ← pow_add, ← two_mul, Even.neg_one_pow ⟨_, two_mul _⟩]

private theorem prod_hilbertSymPrime_eq_one_or_neg_one (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∏ p ∈ S, hilbertSymPrime p a b) = 1 ∨ (∏ p ∈ S, hilbertSymPrime p a b) = -1 := by
  induction S using Finset.cons_induction with
  | empty => left; simp
  | cons r T hrT ihT =>
    rw [Finset.prod_cons]
    have hrp : r.Prime := hS r (Finset.mem_cons_self r T)
    rcases (hilbertSymPrime_symm_and_values hrp ha hb).left with h1 | h1 <;>
      rcases ihT (fun p hp => hS p (Finset.mem_cons_of_mem hp)) with h2 | h2 <;>
      simp [h1, h2]

private theorem nat_minFac_decomp {n : ℕ} (hn : n ≠ 0) (hn1 : n ≠ 1) :
    n.minFac.Prime ∧ n.minFac ∣ n ∧ n = n.minFac * (n / n.minFac) ∧
      n / n.minFac < n ∧ n / n.minFac ≠ 0 := by
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have heq : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hdvd).symm
  exact ⟨hp, hdvd, heq, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.two_le,
    fun h0 => hn (by rw [heq, h0, mul_zero])⟩

/-- **D. Hilbert's (1897) Global Reciprocity Product Formula (`0 Real`, `0 Padics`).** For all
nonzero `a, b : ℤ` and every finite set of primes `S` containing `2` and all prime divisors of
`a.natAbs` and `b.natAbs`, `(a, b)_∞ * ∏ p ∈ S, (a, b)_p = 1`. -/
theorem hilbert_reciprocity_product_formula {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Finset ℕ) (hSprime : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S)
    (hSa : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p ∈ S)
    (hSb : ∀ p : ℕ, p.Prime → p ∣ b.natAbs → p ∈ S) :
    hilbertSymArch a b * (∏ p ∈ S, hilbertSymPrime p a b) = 1 := by
  set P : ℤ → ℤ → ℤ := fun x y => hilbertSymArch x y * ∏ p ∈ S, hilbertSymPrime p x y
  have hsymm : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → P x y = P y x := by
    intro x y hx hy
    simp only [P]
    rw [(hilbertSymArch_laws hx hx hx hy hx).right.left]
    congr 1
    exact Finset.prod_congr rfl fun p hp =>
      (hilbertSymPrime_symm_and_values (hSprime p hp) hx hy).right.left
  have hmulL : ∀ x₁ x₂ y : ℤ, x₁ ≠ 0 → x₂ ≠ 0 → y ≠ 0 → P (x₁ * x₂) y = P x₁ y * P x₂ y := by
    intro x₁ x₂ y hx₁ hx₂ hy
    simp only [P]
    rw [(hilbertSymArch_laws hx₁ hx₁ hx₂ hy hx₁).right.right.right.left]
    have hprod : ∏ p ∈ S, hilbertSymPrime p (x₁ * x₂) y =
        (∏ p ∈ S, hilbertSymPrime p x₁ y) * (∏ p ∈ S, hilbertSymPrime p x₂ y) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp => hilbertSymPrime_mul_left (hSprime p hp) hx₁ hx₂ hy
    rw [hprod]
    ring
  have hmulR : ∀ x y₁ y₂ : ℤ, x ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 → P x (y₁ * y₂) = P x y₁ * P x y₂ := by
    intro x y₁ y₂ hx hy₁ hy₂
    rw [hsymm x (y₁ * y₂) hx (mul_ne_zero hy₁ hy₂), hmulL y₁ y₂ x hy₁ hy₂ hx,
      hsymm y₁ x hy₁ hx, hsymm y₂ x hy₂ hx]
  rcases hilbert_prod_S_gen S hSprime h2 with ⟨hnn, hn2, h22, hq_gen, hpq_gen⟩
  have hgen : ∀ x y : ℤ,
      (x = -1 ∨ ∃ p ∈ S, x = (p : ℤ)) → (y = -1 ∨ ∃ q ∈ S, y = (q : ℤ)) → P x y = 1 := by
    intro x y hx hy
    rcases hx with rfl | ⟨p, hpS, rfl⟩ <;> rcases hy with rfl | ⟨q, hqS, rfl⟩
    · exact hnn
    · by_cases hq2 : q = 2
      · rw [hq2]; exact hn2
      · exact (hq_gen q hqS hq2).left
    · rw [hsymm (p : ℤ) (-1) (by exact_mod_cast (hSprime p hpS).ne_zero) (by decide)]
      by_cases hp2 : p = 2
      · rw [hp2]; exact hn2
      · exact (hq_gen p hpS hp2).left
    · by_cases hp2 : p = 2
      · rw [hp2]
        by_cases hq2 : q = 2
        · rw [hq2]; exact h22
        · exact (hq_gen q hqS hq2).right
      · by_cases hq2 : q = 2
        · rw [hq2, Nat.cast_ofNat,
            hsymm (p : ℤ) 2 (by exact_mod_cast (hSprime p hpS).ne_zero) (by decide)]
          exact (hq_gen p hpS hp2).right
        · exact hpq_gen p hpS q hqS hp2 hq2
  have hP_val : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → P x y = 1 ∨ P x y = -1 := by
    intro x y hx hy
    rcases (hilbertSymArch_laws hx hx hx hy hx).left with h1 | h1 <;>
      rcases prod_hilbertSymPrime_eq_one_or_neg_one S hSprime hx hy with h2 | h2 <;>
      simp [P, h1, h2]
  have hint_extend : ∀ f : ℤ → ℤ,
      (∀ x₁ x₂ : ℤ, x₁ ≠ 0 → x₂ ≠ 0 → f (x₁ * x₂) = f x₁ * f x₂) →
      (∀ x : ℤ, x ≠ 0 → f x = 1 ∨ f x = -1) →
      f (-1) = 1 → (∀ p ∈ S, f (p : ℤ) = 1) →
      ∀ x : ℤ, x ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ x.natAbs → p ∈ S) → f x = 1 := by
    intro f hmul hval hneg hpr
    have hnat : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) → f (n : ℤ) = 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn hSn
        by_cases hn1 : n = 1
        · subst hn1
          have h11 : f 1 = f 1 * f 1 := by simpa using hmul 1 1 one_ne_zero one_ne_zero
          rcases hval 1 one_ne_zero with h | h
          · exact h
          · rw [h] at h11; norm_num at h11
        · rcases nat_minFac_decomp hn hn1 with ⟨hp, hp_dvd, hm_eq, hm_lt, hm_ne⟩
          set p := n.minFac
          set m := n / p
          have hSm : ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S := fun r hr hrm =>
            hSn r hr (dvd_trans hrm (Nat.div_dvd_of_dvd hp_dvd))
          rw [hm_eq, Nat.cast_mul, hmul (p : ℤ) (m : ℤ) (by exact_mod_cast hp.ne_zero)
            (by exact_mod_cast hm_ne), hpr p (hSn p hp hp_dvd), ih m hm_lt hm_ne hSm, one_mul]
    intro x hx hSx
    by_cases hx0 : 0 ≤ x
    · rw [← Int.natAbs_of_nonneg hx0]
      exact hnat x.natAbs (Int.natAbs_ne_zero.mpr hx) hSx
    · have hxeq : x = (-1) * (x.natAbs : ℤ) := by omega
      rw [hxeq, hmul (-1) (x.natAbs : ℤ) (by decide)
        (by exact_mod_cast Int.natAbs_ne_zero.mpr hx), hneg,
        hnat x.natAbs (Int.natAbs_ne_zero.mpr hx) hSx, one_mul]
  have hint_left : ∀ y : ℤ, (y = -1 ∨ ∃ q ∈ S, y = (q : ℤ)) → P a y = 1 := by
    intro y hy
    have hy_ne : y ≠ 0 := by
      rcases hy with rfl | ⟨q, hqS, rfl⟩
      · decide
      · exact_mod_cast (hSprime q hqS).ne_zero
    exact hint_extend (fun x => P x y) (fun x₁ x₂ hx₁ hx₂ => hmulL x₁ x₂ y hx₁ hx₂ hy_ne)
      (fun x hx => hP_val x y hx hy_ne) (hgen (-1) y (Or.inl rfl) hy)
      (fun p hpS => hgen (p : ℤ) y (Or.inr ⟨p, hpS, rfl⟩) hy) a ha hSa
  exact hint_extend (fun y => P a y) (fun y₁ y₂ hy₁ hy₂ => hmulR a y₁ y₂ ha hy₁ hy₂)
    (fun y hy => hP_val a y ha hy) (hint_left (-1) (Or.inl rfl))
    (fun q hqS => hint_left (q : ℤ) (Or.inr ⟨q, hqS, rfl⟩)) b hb hSb

/-- **Hilbert's Even-Ramification Corollary.** The total number of places `v` (archimedean plus
all finite primes) at which `(a, b)_v = -1` is finite and even. -/
theorem hilbert_ramified_places_even {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Finset ℕ) (hSprime : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S)
    (hSa : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p ∈ S)
    (hSb : ∀ p : ℕ, p.Prime → p ∣ b.natAbs → p ∈ S) :
    (∀ q : ℕ, q.Prime → q ∉ S → hilbertSymPrime q a b = 1) ∧
      Even ((if hilbertSymArch a b = -1 then 1 else 0) +
        (S.filter (fun p => hilbertSymPrime p a b = -1)).card) := by
  constructor
  · intro q hq hqS
    have hq2 : q ≠ 2 := fun h => hqS (h ▸ h2)
    have hna : ¬ (q : ℤ) ∣ a := fun h => hqS (hSa q hq (Int.natCast_dvd.mp h))
    have hnb : ¬ (q : ℤ) ∣ b := fun h => hqS (hSb q hq (Int.natCast_dvd.mp h))
    exact (hilbertSymPrime_symm_and_values hq ha hb).right.right hq2 hna hnb
  · have hprod := hilbert_reciprocity_product_formula ha hb S hSprime h2 hSa hSb
    have hprod_pow : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        ∏ p ∈ T, hilbertSymPrime p a b =
          (-1 : ℤ) ^ (T.filter (fun p => hilbertSymPrime p a b = -1)).card := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons r U hrU ihU =>
        intro hU
        rw [Finset.prod_cons, Finset.filter_cons]
        have hrp := hU r (Finset.mem_cons_self r U)
        have ih := ihU (fun p hp => hU p (Finset.mem_cons_of_mem hp))
        rw [ih]
        rcases (hilbertSymPrime_symm_and_values hrp ha hb).left with h1 | h1
        · have hne : hilbertSymPrime r a b ≠ -1 := by omega
          rw [ite_eq_right hne, h1, one_mul]
        · rw [ite_eq_left h1, h1, Finset.card_cons, pow_succ']
    have harch_pow : hilbertSymArch a b =
        (-1 : ℤ) ^ (if hilbertSymArch a b = -1 then 1 else 0) := by
      rcases (hilbertSymArch_laws ha ha ha hb ha).left with h1 | h1
      · rw [h1, ite_eq_right (by omega : (1 : ℤ) ≠ -1), pow_zero]
      · rw [h1, ite_eq_left rfl, pow_one]
    rw [harch_pow, hprod_pow S hSprime, ← pow_add] at hprod
    rcases Nat.even_or_odd ((if hilbertSymArch a b = -1 then 1 else 0) +
        (S.filter (fun p => hilbertSymPrime p a b = -1)).card) with hev | hodd
    · exact hev
    · rw [hodd.neg_one_pow] at hprod
      omega

/-! ### 3. Global rational conics & Hasse–Witt diagonal quadratic classification over `ℚ` -/

private theorem int_sqfree_decomp {a : ℤ} (ha : a ≠ 0) :
    ∃ a' c : ℤ, a' ≠ 0 ∧ c ≠ 0 ∧ a = a' * c ^ 2 ∧ Squarefree a'.natAbs := by
  suffices h : ∀ n : ℕ, ∀ a : ℤ, a.natAbs = n → a ≠ 0 →
      ∃ a' c : ℤ, a' ≠ 0 ∧ c ≠ 0 ∧ a = a' * c ^ 2 ∧ Squarefree a'.natAbs from
    h a.natAbs a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a hn ha
    by_cases hsf : Squarefree a.natAbs
    · exact ⟨a, 1, ha, one_ne_zero, by ring, hsf⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨d, hd_dvd, hnu⟩
      have hd_ne0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_dvd_iff] at hd_dvd
        exact Int.natAbs_ne_zero.mpr ha hd_dvd
      have hd_ge2 : 2 ≤ d := by
        have hd1 : d ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
        omega
      have hd2_int : ((d : ℤ) ^ 2) ∣ a := by
        rw [sq, ← Nat.cast_mul]
        exact Int.natCast_dvd.mpr hd_dvd
      rcases hd2_int with ⟨a₁, ha₁_eq⟩
      have ha₁_ne : a₁ ≠ 0 := fun h0 => ha (by rw [ha₁_eq, h0, mul_zero])
      have ha₁_lt : a₁.natAbs < n := by
        rw [← hn, ha₁_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hpos : 0 < a₁.natAbs := Int.natAbs_pos.mpr ha₁_ne
        have hd2 : 4 ≤ d ^ 2 := by nlinarith
        nlinarith
      rcases ih a₁.natAbs ha₁_lt a₁ rfl ha₁_ne with ⟨a', c, ha', hc, heq, hsf'⟩
      refine ⟨a', c * (d : ℤ), ha', mul_ne_zero hc (by exact_mod_cast hd_ne0), ?_, hsf'⟩
      rw [ha₁_eq, heq]
      ring

private theorem sqfree_exists_sq_modEq {a : ℤ} {m : ℕ} (hm : Squarefree m) (hm0 : m ≠ 0)
    (hsq : ∀ p : ℕ, p.Prime → p ∣ m → ∃ t : ℤ, a ≡ t ^ 2 [ZMOD (p : ℤ)]) :
    ∃ t : ℤ, (m : ℤ) ∣ t ^ 2 - a ∧ 2 * t.natAbs ≤ m := by
  have hex : ∀ k : ℕ, Squarefree k → k ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ k → ∃ t : ℤ, a ≡ t ^ 2 [ZMOD (p : ℤ)]) →
      ∃ t₀ : ℤ, (k : ℤ) ∣ t₀ ^ 2 - a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hsf hk0 hsqk
      by_cases hk1 : k = 1
      · subst hk1; exact ⟨0, by simp⟩
      · rcases nat_minFac_decomp hk0 hk1 with ⟨hp, hp_dvd, hk_eq, hk'_lt, hk'_ne⟩
        set p := k.minFac
        set k' := k / p
        have hsf' : Squarefree k' := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
        have hnp_k' : ¬ p ∣ k' := by
          intro hbad
          rcases hbad with ⟨q, hq⟩
          have hpp : p * p ∣ k := ⟨q, by rw [hk_eq, hq]; ring⟩
          exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hpp))
        have hcop : Nat.Coprime p k' := hp.coprime_iff_not_dvd.mpr hnp_k'
        rcases ih k' hk'_lt hsf' hk'_ne (fun r hr hrk =>
          hsqk r hr (dvd_trans hrk (Nat.div_dvd_of_dvd hp_dvd))) with ⟨t₁, ht₁⟩
        rcases hsqk p hp hp_dvd with ⟨t₂, ht₂⟩
        rw [Int.modEq_iff_dvd] at ht₂
        set u := Int.gcdA (p : ℤ) (k' : ℤ)
        set v := Int.gcdB (p : ℤ) (k' : ℤ)
        have hbez : (1 : ℤ) = (p : ℤ) * u + (k' : ℤ) * v := by
          have hg := Int.gcd_eq_gcd_ab (p : ℤ) (k' : ℤ)
          have hg1 : Int.gcd (p : ℤ) (k' : ℤ) = 1 := by simpa using hcop
          rw [hg1, Nat.cast_one] at hg
          exact hg
        set t₀ := t₁ * (p : ℤ) * u + t₂ * (k' : ℤ) * v
        have ht0_p : (p : ℤ) ∣ t₀ - t₂ := by
          refine ⟨(t₁ - t₂) * u, ?_⟩
          linear_combination -t₂ * hbez
        have ht0_k' : (k' : ℤ) ∣ t₀ - t₁ := by
          refine ⟨(t₂ - t₁) * v, ?_⟩
          linear_combination -t₁ * hbez
        have hdvd_p : (p : ℤ) ∣ t₀ ^ 2 - a := by
          rcases ht0_p with ⟨w, hw⟩
          rcases ht₂ with ⟨q, hq⟩
          refine ⟨(t₀ + t₂) * w + q, ?_⟩
          linear_combination (t₀ + t₂) * hw + hq
        have hdvd_k' : (k' : ℤ) ∣ t₀ ^ 2 - a := by
          rcases ht0_k' with ⟨w, hw⟩
          rcases ht₁ with ⟨q, hq⟩
          refine ⟨(t₀ + t₁) * w + q, ?_⟩
          linear_combination (t₀ + t₁) * hw + hq
        refine ⟨t₀, ?_⟩
        rw [hk_eq, Nat.cast_mul]
        have hnat : p * k' ∣ (t₀ ^ 2 - a).natAbs :=
          hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hdvd_p) (Int.natCast_dvd.mp hdvd_k')
        exact Int.natCast_dvd.mpr hnat
  rcases hex m hm hm0 hsq with ⟨t₀, ht₀⟩
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  set r := t₀ % (m : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg t₀ (ne_of_gt hm_pos)
  have hrm : r < (m : ℤ) := Int.emod_lt_of_pos t₀ hm_pos
  have hr_mod : r ≡ t₀ [ZMOD (m : ℤ)] := Int.mod_modEq t₀ (m : ℤ)
  set t : ℤ := if 2 * r ≤ (m : ℤ) then r else r - (m : ℤ)
  have ht_mod : t ≡ t₀ [ZMOD (m : ℤ)] := by
    by_cases hle : 2 * r ≤ (m : ℤ)
    · simpa [t, ite_eq_left hle] using hr_mod
    · simp only [t, ite_eq_right hle]
      have hsub : r - (m : ℤ) ≡ r [ZMOD (m : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩
      exact hsub.trans hr_mod
  have ht_dvd : (m : ℤ) ∣ t ^ 2 - a := by
    have hsq_mod := ht_mod.pow 2
    rw [Int.modEq_iff_dvd] at hsq_mod
    rcases hsq_mod with ⟨w, hw⟩
    rcases ht₀ with ⟨q, hq⟩
    exact ⟨q - w, by linarith⟩
  have ht_bound : 2 * t.natAbs ≤ m := by
    by_cases hle : 2 * r ≤ (m : ℤ)
    · simp only [t, ite_eq_left hle]
      omega
    · simp only [t, ite_eq_right hle]
      omega
  exact ⟨t, ht_dvd, ht_bound⟩

private theorem rat_num_mul_nat_cast (q : ℚ) (m : ℕ) :
    ((q.num * (m : ℤ) : ℤ) : ℚ) = ((m * q.den : ℕ) : ℚ) * q := by
  have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hqm : (q.den : ℚ) * q = (q.num : ℚ) := by
    calc
      (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hqd
  calc
    ((q.num * (m : ℤ) : ℤ) : ℚ) = (m : ℚ) * (q.num : ℚ) := by push_cast; ring
    _ = (m : ℚ) * ((q.den : ℚ) * q) := by rw [hqm]
    _ = ((m * q.den : ℕ) : ℚ) * q := by push_cast; ring

private theorem rat_conic_to_local {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsol : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2) :
    hilbertSymArch a b = 1 ∧ ∀ p : ℕ, p.Prime → hilbertSymPrime p a b = 1 := by
  rcases hsol with ⟨x, y, z, hne, heq⟩
  set D : ℕ := x.den * y.den * z.den
  have hD_pos : 0 < D := mul_pos (mul_pos x.den_pos y.den_pos) z.den_pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD_pos
  set X : ℤ := x.num * ((y.den * z.den : ℕ) : ℤ)
  set Y : ℤ := y.num * ((x.den * z.den : ℕ) : ℤ)
  set Z : ℤ := z.num * ((x.den * y.den : ℕ) : ℤ)
  have hX_cast : (X : ℚ) = (D : ℚ) * x := by
    simpa only [X, D, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
      rat_num_mul_nat_cast x (y.den * z.den)
  have hY_cast : (Y : ℚ) = (D : ℚ) * y := by
    simpa only [Y, D, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
      rat_num_mul_nat_cast y (x.den * z.den)
  have hZ_cast : (Z : ℚ) = (D : ℚ) * z := by
    simpa only [Z, D, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
      rat_num_mul_nat_cast z (x.den * y.den)
  have hXYZ_eq : a * X ^ 2 + b * Y ^ 2 = Z ^ 2 := by
    have hq : ((a * X ^ 2 + b * Y ^ 2 : ℤ) : ℚ) = ((Z ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hX_cast, hY_cast, hZ_cast]
      linear_combination (D : ℚ) ^ 2 * heq
    exact_mod_cast hq
  have hXYZ_ne : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
    rcases hne with hx | hy | hz
    · left; intro h0; apply hx
      have : (D : ℚ) * x = 0 := by rw [← hX_cast, h0, Int.cast_zero]
      exact (mul_eq_zero.mp this).resolve_left hD_ne
    · right; left; intro h0; apply hy
      have : (D : ℚ) * y = 0 := by rw [← hY_cast, h0, Int.cast_zero]
      exact (mul_eq_zero.mp this).resolve_left hD_ne
    · right; right; intro h0; apply hz
      have : (D : ℚ) * z = 0 := by rw [← hZ_cast, h0, Int.cast_zero]
      exact (mul_eq_zero.mp this).resolve_left hD_ne
  constructor
  · unfold hilbertSymArch
    apply ite_eq_right
    rintro ⟨ha0, hb0⟩
    have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
    have hY2 : 0 ≤ Y ^ 2 := sq_nonneg Y
    have hZ2 : 0 ≤ Z ^ 2 := sq_nonneg Z
    rcases hXYZ_ne with hX | hY | hZ
    · have : 0 < X ^ 2 := sq_pos_of_ne_zero hX; nlinarith
    · have : 0 < Y ^ 2 := sq_pos_of_ne_zero hY; nlinarith
    · have : 0 < Z ^ 2 := sq_pos_of_ne_zero hZ; nlinarith
  · intro p hp
    rw [hilbertSymPrime_eq_one_iff_local_conic hp ha hb]
    intro k _
    set g := Nat.gcd X.natAbs (Nat.gcd Y.natAbs Z.natAbs)
    have hgz : g ≠ 0 := by
      intro hg0
      have h1 := (Nat.gcd_eq_zero_iff.mp hg0).left
      have h2 := Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp hg0).right
      rcases hXYZ_ne with hX | hY | hZ
      · exact Int.natAbs_ne_zero.mpr hX h1
      · exact Int.natAbs_ne_zero.mpr hY h2.left
      · exact Int.natAbs_ne_zero.mpr hZ h2.right
    have hdvd0 : ((p ^ (k + 2 * henselNatPrimeExp p g) : ℕ) : ℤ) ∣
        a * X ^ 2 + b * Y ^ 2 - Z ^ 2 := by
      rw [hXYZ_eq, sub_self]
      exact dvd_zero _
    exact primitivize_triple hp le_rfl hgz hdvd0

private theorem rat_conic_mul_sq_left {a b c : ℤ} (hc : c ≠ 0) :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      ((a * c ^ 2 : ℤ) : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2) ↔
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2) := by
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨(c : ℚ) * x, y, z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inl (mul_ne_zero hcq hx)
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hz)
    · push_cast at heq
      linear_combination heq
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨x / (c : ℚ), y, z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inl (div_ne_zero hx hcq)
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hz)
    · push_cast
      field_simp [hcq]
      linear_combination heq

private theorem rat_conic_symm {a b : ℤ} :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2) ↔
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (b : ℚ) * x ^ 2 + (a : ℚ) * y ^ 2 = z ^ 2) := by
  have himp : ∀ a b : ℤ,
      (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2) →
      (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (b : ℚ) * x ^ 2 + (a : ℚ) * y ^ 2 = z ^ 2) := by
    rintro a b ⟨x, y, z, hne, heq⟩
    exact ⟨y, x, z, by tauto, by linear_combination heq⟩
  exact ⟨himp a b, himp b a⟩

/-- **Global Hilbert-Symbol Criterion (`iff`) for All Rational Conics `a x ^ 2 + b y ^ 2 = z ^ 2`.**
Holds unconditionally for all nonzero integers `a, b` (without squarefreeness or coprimality). -/
theorem rat_conic_solvable_iff_hilbertSym {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2) ↔
      hilbertSymArch a b = 1 ∧ ∀ p : ℕ, p.Prime → hilbertSymPrime p a b = 1 := by
  refine ⟨rat_conic_to_local ha hb, ?_⟩
  suffices hmain : ∀ N : ℕ, ∀ a b : ℤ,
      a.natAbs + b.natAbs ≤ N → a ≠ 0 → b ≠ 0 →
      Squarefree a.natAbs → Squarefree b.natAbs →
      hilbertSymArch a b = 1 → (∀ p : ℕ, p.Prime → hilbertSymPrime p a b = 1) →
      ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2 by
    rintro ⟨harch, hfin⟩
    rcases int_sqfree_decomp ha with ⟨a', ca, ha', hca, rfl, hsfa⟩
    rcases int_sqfree_decomp hb with ⟨b', cb, hb', hcb, rfl, hsfb⟩
    rw [rat_conic_mul_sq_left hca, rat_conic_symm, rat_conic_mul_sq_left hcb, rat_conic_symm]
    have harch' : hilbertSymArch a' b' = 1 := by
      have h1 := (hilbertSymArch_laws ha' ha' ha'
        (mul_ne_zero hb' (pow_ne_zero 2 hcb)) hca).right.right.left
      have h2 := (hilbertSymArch_laws hb' hb' hb' ha' hcb).right.right.left
      have h3 := (hilbertSymArch_laws ha' ha' ha'
        (mul_ne_zero hb' (pow_ne_zero 2 hcb)) hca).right.left
      have h4 := (hilbertSymArch_laws hb' hb' hb' ha' hcb).right.left
      rw [h1, h3, h2, h4] at harch
      exact harch
    have hfin' : ∀ p : ℕ, p.Prime → hilbertSymPrime p a' b' = 1 := by
      intro p hp
      have h := hfin p hp
      rw [(hilbertSymPrime_bimul_and_sq hp ha' ha' ha' (mul_ne_zero hb' (pow_ne_zero 2 hcb))
        (mul_ne_zero hb' (pow_ne_zero 2 hcb)) (mul_ne_zero hb' (pow_ne_zero 2 hcb))
        hca).right.right.left,
        (hilbertSymPrime_bimul_and_sq hp ha' ha' ha' hb' hb' hb' hcb).right.right.right] at h
      exact h
    exact hmain (a'.natAbs + b'.natAbs) a' b' le_rfl ha' hb' hsfa hsfb harch' hfin'
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hN ha hb hsfa hsfb harch hfin
    have hstep : ∀ a b : ℤ, a.natAbs + b.natAbs ≤ N → a ≠ 0 → b ≠ 0 →
        Squarefree a.natAbs → Squarefree b.natAbs → a.natAbs ≤ b.natAbs →
        hilbertSymArch a b = 1 → (∀ p : ℕ, p.Prime → hilbertSymPrime p a b = 1) →
        ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2 := by
      intro a b hN ha hb hsfa hsfb hle harch hfin
      by_cases ha1 : a = 1
      · subst ha1; exact ⟨1, 0, 1, Or.inl one_ne_zero, by norm_num⟩
      · by_cases hb1 : b = 1
        · subst hb1; exact ⟨0, 1, 1, Or.inr (Or.inl one_ne_zero), by norm_num⟩
        · have hb_ge2 : 2 ≤ b.natAbs := by
            by_contra hlt
            have hb_abs : b.natAbs = 1 := by
              have : 0 < b.natAbs := Int.natAbs_pos.mpr hb; omega
            have ha_abs : a.natAbs = 1 := by
              have : 0 < a.natAbs := Int.natAbs_pos.mpr ha; omega
            have ha_neg1 : a = -1 := by omega
            have hb_neg1 : b = -1 := by omega
            rw [ha_neg1, hb_neg1] at harch
            unfold hilbertSymArch at harch
            norm_num at harch
          have hsq_b : ∀ p : ℕ, p.Prime → p ∣ b.natAbs →
              ∃ t : ℤ, a ≡ t ^ 2 [ZMOD (p : ℤ)] := by
            intro p hp hpb
            by_cases hp2 : p = 2
            · subst hp2
              refine ⟨a, ?_⟩
              rw [Int.modEq_iff_dvd]
              have : a ^ 2 - a = a * (a - 1) := by ring
              rw [this]
              have : a % 2 = 0 ∨ a % 2 = 1 := by omega
              rcases this with h | h
              · exact dvd_mul_of_dvd_left (by omega) _
              · exact dvd_mul_of_dvd_right (by omega) _
            · by_cases hpa : (p : ℤ) ∣ a
              · refine ⟨0, ?_⟩
                rw [Int.modEq_iff_dvd, zero_pow (by decide), zero_sub]
                exact dvd_neg.mpr hpa
              · have hα0 : henselNatPrimeExp p a.natAbs = 0 := by
                  rw [henselNatPrimeExp_eq]
                  exact ite_eq_right (fun h => hpa (Int.natCast_dvd.mpr h.right.right))
                have hβ1 : henselNatPrimeExp p b.natAbs = 1 := by
                  apply henselNatPrimeExp_unique hp (by simpa using hpb)
                  intro hbad
                  rcases hbad with ⟨q, hq⟩
                  have hpp : p * p ∣ b.natAbs := ⟨q, by
                    have h1 := (Nat.mul_div_cancel' hpb).symm
                    have h2 : b.natAbs / p = p * q := by simpa using hq
                    rw [h1, h2]; ring⟩
                  exact hp.ne_one (Nat.isUnit_iff.mp (hsfb p hpp))
                have hfree_a : henselIntPrimeFree p a = a := by simp [henselIntPrimeFree, hα0]
                have hp_sym := hfin p hp
                unfold hilbertSymPrime at hp_sym
                dsimp only at hp_sym
                rw [ite_eq_right hp2, hα0, hβ1, hfree_a] at hp_sym
                simp only [zero_mul, pow_zero, one_mul, pow_one, mul_one] at hp_sym
                exact ((oddPrimeQuadSym_spec hp hp2 a 1).right hpa).right.mp hp_sym
          rcases sqfree_exists_sq_modEq hsfb (Int.natAbs_ne_zero.mpr hb) hsq_b with
            ⟨t, ht_dvd, ht_bound⟩
          have hb_dvd : b ∣ t ^ 2 - a := Int.natAbs_dvd.mp ht_dvd
          rcases hb_dvd with ⟨b', hb'⟩
          by_cases hb'0 : b' = 0
          · rw [hb'0, mul_zero] at hb'
            have ha_sq : a = t ^ 2 := by linarith
            refine ⟨1, 0, (t : ℚ), Or.inl one_ne_zero, ?_⟩
            rw [ha_sq]
            push_cast
            ring
          · have hbb'_sol : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
                (a : ℚ) * x ^ 2 + ((b * b' : ℤ) : ℚ) * y ^ 2 = z ^ 2 := by
              refine ⟨1, 1, (t : ℚ), Or.inl one_ne_zero, ?_⟩
              have : a + b * b' = t ^ 2 := by linarith
              have hq : ((a + b * b' : ℤ) : ℚ) = ((t ^ 2 : ℤ) : ℚ) := by exact_mod_cast this
              push_cast at hq ⊢
              linear_combination hq
            rcases rat_conic_to_local ha (mul_ne_zero hb hb'0) hbb'_sol with ⟨harch_bb', hfin_bb'⟩
            have harch_b' : hilbertSymArch a b' = 1 := by
              have hmul := (hilbertSymArch_laws ha hb hb'0 ha ha).right.right.right.left
              have hs1 := (hilbertSymArch_laws ha ha ha (mul_ne_zero hb hb'0) ha).right.left
              have hs2 := (hilbertSymArch_laws ha ha ha hb ha).right.left
              have hs3 := (hilbertSymArch_laws ha ha ha hb'0 ha).right.left
              rw [hs1, hmul, ← hs2, ← hs3, harch, one_mul] at harch_bb'
              exact harch_bb'
            have hfin_b' : ∀ p : ℕ, p.Prime → hilbertSymPrime p a b' = 1 := by
              intro p hp
              have h := hfin_bb' p hp
              rw [(hilbertSymPrime_bimul_and_sq hp ha ha ha hb hb hb'0 ha).right.left,
                hfin p hp, one_mul] at h
              exact h
            have hb'_lt : b'.natAbs < b.natAbs := by
              have hprod_eq : b.natAbs * b'.natAbs = (t ^ 2 - a).natAbs := by
                rw [← Int.natAbs_mul, ← hb']
              have htri : (t ^ 2 - a).natAbs ≤ t.natAbs ^ 2 + a.natAbs := by
                have h1 := Int.natAbs_add_le (t ^ 2) (-a)
                simpa [sub_eq_add_neg, Int.natAbs_pow, Int.natAbs_neg] using h1
              have h4 : 4 * (t.natAbs ^ 2) ≤ b.natAbs ^ 2 := by
                have hsq := Nat.pow_le_pow_left ht_bound 2
                have : (2 * t.natAbs) ^ 2 = 4 * t.natAbs ^ 2 := by ring
                omega
              have hstrict : 4 * (b.natAbs * b'.natAbs) < 4 * (b.natAbs * b.natAbs) := by
                have hstep1 : 4 * (b.natAbs * b'.natAbs) ≤ b.natAbs ^ 2 + 4 * b.natAbs := by
                  rw [hprod_eq]; nlinarith
                by_cases hb4 : 4 ≤ b.natAbs
                · nlinarith
                · have ht1 : t.natAbs ≤ 1 := by omega
                  have hlt : t.natAbs ^ 2 + a.natAbs < b.natAbs * b.natAbs := by
                    rcases (by omega : b.natAbs = 2 ∨ b.natAbs = 3) with hb_eq | hb_eq <;>
                      nlinarith
                  rw [hprod_eq]; nlinarith
              nlinarith
            rcases int_sqfree_decomp hb'0 with ⟨b'', c', hb'', hc', hb'_fac, hsfb''⟩
            have hb''_le : b''.natAbs ≤ b'.natAbs := by
              rw [hb'_fac, Int.natAbs_mul, Int.natAbs_pow]
              have hc1 : 0 < c'.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hc') 2
              exact Nat.le_mul_of_pos_right _ hc1
            have hsum_lt : a.natAbs + b''.natAbs < N := by omega
            have harch_b'' : hilbertSymArch a b'' = 1 := by
              rw [hb'_fac] at harch_b'
              have h1 := (hilbertSymArch_laws hb'' hb'' hb'' ha hc').right.right.left
              have h2 := (hilbertSymArch_laws ha ha ha (mul_ne_zero hb'' (pow_ne_zero 2 hc'))
                ha).right.left
              have h3 := (hilbertSymArch_laws ha ha ha hb'' ha).right.left
              rw [h2, h1, ← h3] at harch_b'
              exact harch_b'
            have hfin_b'' : ∀ p : ℕ, p.Prime → hilbertSymPrime p a b'' = 1 := by
              intro p hp
              have h := hfin_b' p hp
              rw [hb'_fac,
                (hilbertSymPrime_bimul_and_sq hp ha ha ha hb'' hb'' hb'' hc').right.right.right]
                at h
              exact h
            have hsol_b'' := ih (a.natAbs + b''.natAbs) hsum_lt a b'' le_rfl ha hb'' hsfa hsfb''
              harch_b'' hfin_b''
            have hsol_b' : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
                (a : ℚ) * x ^ 2 + (b' : ℚ) * y ^ 2 = z ^ 2 := by
              rw [hb'_fac, rat_conic_symm, rat_conic_mul_sq_left hc', rat_conic_symm]
              exact hsol_b''
            rcases hsol_b' with ⟨x₁, y₁, z₁, hne₁, heq₁⟩
            by_cases hy₁ : y₁ = 0
            · refine ⟨x₁, 0, z₁, ?_, ?_⟩
              · rcases hne₁ with h | h | h
                · exact Or.inl h
                · exact (h hy₁).elim
                · exact Or.inr (Or.inr h)
              · rw [hy₁] at heq₁
                simpa using heq₁
            · refine ⟨z₁ + (t : ℚ) * x₁, (b' : ℚ) * y₁, (t : ℚ) * z₁ + (a : ℚ) * x₁, ?_, ?_⟩
              · right; left
                exact mul_ne_zero (by exact_mod_cast hb'0) hy₁
              · have hbb'_q : (b : ℚ) * (b' : ℚ) = (t : ℚ) ^ 2 - (a : ℚ) := by
                  have hq : ((b * b' : ℤ) : ℚ) = ((t ^ 2 - a : ℤ) : ℚ) := by
                    exact_mod_cast hb'.symm
                  push_cast at hq
                  exact hq
                have hbrahma :
                    (a : ℚ) * (z₁ + (t : ℚ) * x₁) ^ 2 + (b : ℚ) * ((b' : ℚ) * y₁) ^ 2 -
                      ((t : ℚ) * z₁ + (a : ℚ) * x₁) ^ 2 =
                    ((b : ℚ) * (b' : ℚ) - ((t : ℚ) ^ 2 - (a : ℚ))) * (b' : ℚ) * y₁ ^ 2 +
                      ((t : ℚ) ^ 2 - (a : ℚ)) *
                        ((a : ℚ) * x₁ ^ 2 + (b' : ℚ) * y₁ ^ 2 - z₁ ^ 2) := by
                  ring
                have hzero : (a : ℚ) * (z₁ + (t : ℚ) * x₁) ^ 2 + (b : ℚ) * ((b' : ℚ) * y₁) ^ 2 -
                    ((t : ℚ) * z₁ + (a : ℚ) * x₁) ^ 2 = 0 := by
                  rw [hbrahma, hbb'_q, sub_self, zero_mul, zero_mul, zero_add, heq₁, sub_self,
                    mul_zero]
                exact sub_eq_zero.mp hzero
    rcases le_total a.natAbs b.natAbs with hle | hle
    · exact hstep a b hN ha hb hsfa hsfb hle harch hfin
    · rw [rat_conic_symm]
      have harch_s : hilbertSymArch b a = 1 := by
        rw [(hilbertSymArch_laws hb hb hb ha hb).right.left]; exact harch
      have hfin_s : ∀ p : ℕ, p.Prime → hilbertSymPrime p b a = 1 := fun p hp => by
        rw [(hilbertSymPrime_symm_and_values hp hb ha).right.left]; exact hfin p hp
      exact hstep b a (by omega) hb ha hsfb hsfa hle harch_s hfin_s

/-- **Reciprocity-Reduced Rational Conic Criterion (`iff`).** Solvability at the wild prime `p = 2`
and at all odd primes outside `a * b` follows automatically from Hilbert's product formula. -/
theorem rat_conic_solvable_iff_oddPrime_hilbertSym {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (a : ℚ) * x ^ 2 + (b : ℚ) * y ^ 2 = z ^ 2) ↔
      hilbertSymArch a b = 1 ∧
        ∀ p : ℕ, p.Prime → p ≠ 2 → ((p : ℤ) ∣ a ∨ (p : ℤ) ∣ b) → hilbertSymPrime p a b = 1 := by
  rw [rat_conic_solvable_iff_hilbertSym ha hb]
  constructor
  · rintro ⟨harch, hfin⟩
    exact ⟨harch, fun p hp _ _ => hfin p hp⟩
  · rintro ⟨harch, hodd⟩
    refine ⟨harch, ?_⟩
    set S : Finset ℕ :=
      insert 2 ((Finset.range (a.natAbs + b.natAbs + 1)).filter Nat.Prime)
    have hSprime : ∀ p ∈ S, p.Prime := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_filter] at hp
      rcases hp with rfl | ⟨_, hpr⟩
      · exact Nat.prime_two
      · exact hpr
    have h2S : 2 ∈ S := Finset.mem_insert_self 2 _
    have hSa : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p ∈ S := by
      intro p hp hpa
      have hle : p ≤ a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hpa
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      right
      exact ⟨by omega, hp⟩
    have hSb : ∀ p : ℕ, p.Prime → p ∣ b.natAbs → p ∈ S := by
      intro p hp hpb
      have hle : p ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hpb
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      right
      exact ⟨by omega, hp⟩
    have hnot2 : ∀ p : ℕ, p.Prime → p ≠ 2 → hilbertSymPrime p a b = 1 := by
      intro p hp hp2
      by_cases hd : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b
      · exact hodd p hp hp2 hd
      · push Not at hd
        exact (hilbertSymPrime_symm_and_values hp ha hb).right.right hp2 hd.left hd.right
    have hprod := hilbert_reciprocity_product_formula ha hb S hSprime h2S hSa hSb
    rw [harch, one_mul,
      Finset.prod_eq_single 2 (fun p hp hp2 => hnot2 p (hSprime p hp) hp2)
        (fun h => (h h2S).elim)] at hprod
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2; exact hprod
    · exact hnot2 p hp hp2

/-- Rational `GL_n(ℚ)` congruence `diag(a) ≅_ℚ diag(b)` of diagonal quadratic forms. -/
@[expose] def IsRatDiagCongruent {n : ℕ} (a b : Fin n → ℤ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℚ,
    IsUnit P.det ∧
      P.transpose * Matrix.diagonal (fun i => (a i : ℚ)) * P =
        Matrix.diagonal (fun i => (b i : ℚ))

/-- Computable positive inertia index `#{i | 0 < a i}` of a diagonal form `diag(a)`. -/
@[expose] def diagPosIndex {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => 0 < a i)).card

/-- Computable determinant product `∏ i, a i` of a diagonal form `diag(a)`. -/
@[expose] def diagDetProd {n : ℕ} (a : Fin n → ℤ) : ℤ :=
  ∏ i : Fin n, a i

/-- Computable Hasse–Witt invariant `ε_p(a) = ∏_{i < j} (a_i, a_j)_p ∈ {-1, 1}` at prime `p`. -/
@[expose] def hasseWittPrime {n : ℕ} (p : ℕ) (a : Fin n → ℤ) : ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    hilbertSymPrime p (a i) (a j)

private theorem isRatDiagCongruent_symm {n : ℕ} {a b : Fin n → ℤ} (h : IsRatDiagCongruent a b) :
    IsRatDiagCongruent b a := by
  rcases h with ⟨P, hP, hEq⟩
  have hinv_l : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hinv_r : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hdet_inv : IsUnit P⁻¹.det := by
    have hmul : P⁻¹.det * P.det = 1 := by
      rw [← Matrix.det_mul, hinv_l, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)
  refine ⟨P⁻¹, hdet_inv, ?_⟩
  have h1 : P⁻¹.transpose * (P.transpose * Matrix.diagonal (fun i => (a i : ℚ)) * P) * P⁻¹ =
      P⁻¹.transpose * Matrix.diagonal (fun i => (b i : ℚ)) * P⁻¹ := by
    rw [hEq]
  have h2 : P⁻¹.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv_r, Matrix.transpose_one]
  calc
    P⁻¹.transpose * Matrix.diagonal (fun i => (b i : ℚ)) * P⁻¹ =
        P⁻¹.transpose * (P.transpose * Matrix.diagonal (fun i => (a i : ℚ)) * P) * P⁻¹ := h1.symm
    _ = (P⁻¹.transpose * P.transpose) * Matrix.diagonal (fun i => (a i : ℚ)) * (P * P⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (a i : ℚ)) := by rw [h2, hinv_r, Matrix.one_mul, Matrix.mul_one]

private theorem isRatDiagCongruent_trans {n : ℕ} {a b c : Fin n → ℤ}
    (h1 : IsRatDiagCongruent a b) (h2 : IsRatDiagCongruent b c) : IsRatDiagCongruent a c := by
  rcases h1 with ⟨P, hP, hEq1⟩
  rcases h2 with ⟨Q, hQ, hEq2⟩
  refine ⟨P * Q, by rw [Matrix.det_mul]; exact hP.mul hQ, ?_⟩
  calc
    (P * Q).transpose * Matrix.diagonal (fun i => (a i : ℚ)) * (P * Q) =
        Q.transpose * (P.transpose * Matrix.diagonal (fun i => (a i : ℚ)) * P) * Q := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Q.transpose * Matrix.diagonal (fun i => (b i : ℚ)) * Q := by rw [hEq1]
    _ = Matrix.diagonal (fun i => (c i : ℚ)) := hEq2

private theorem isRatDiagCongruent_det_isSquare {n : ℕ} {a b : Fin n → ℤ}
    (h : IsRatDiagCongruent a b) :
    IsSquare ((diagDetProd a : ℚ) * (diagDetProd b : ℚ)) := by
  rcases h with ⟨P, _, hEq⟩
  have hdet := congrArg Matrix.det hEq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_diagonal] at hdet
  have hda : (diagDetProd a : ℚ) = ∏ i : Fin n, (a i : ℚ) := by
    simp [diagDetProd]
  have hdb : (diagDetProd b : ℚ) = ∏ i : Fin n, (b i : ℚ) := by
    simp [diagDetProd]
  rw [← hda, ← hdb] at hdet
  refine ⟨(diagDetProd a : ℚ) * P.det, ?_⟩
  linear_combination (diagDetProd a : ℚ) * hdet.symm

private theorem quadForm_congr_eval {n : ℕ} {a b : Fin n → ℤ} {P : Matrix (Fin n) (Fin n) ℚ}
    (hEq : P.transpose * Matrix.diagonal (fun i => (a i : ℚ)) * P =
      Matrix.diagonal (fun i => (b i : ℚ))) (w : Fin n → ℚ) :
    ∑ i : Fin n, (a i : ℚ) * (P.mulVec w i) ^ 2 = ∑ i : Fin n, (b i : ℚ) * (w i) ^ 2 := by
  have hdot : dotProduct w ((P.transpose * Matrix.diagonal (fun i => (a i : ℚ)) * P).mulVec w) =
      dotProduct w ((Matrix.diagonal (fun i => (b i : ℚ))).mulVec w) := by
    rw [hEq]
  have hL : dotProduct w ((P.transpose * Matrix.diagonal (fun i => (a i : ℚ)) * P).mulVec w) =
      ∑ i : Fin n, (a i : ℚ) * (P.mulVec w i) ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hR : dotProduct w ((Matrix.diagonal (fun i => (b i : ℚ))).mulVec w) =
      ∑ i : Fin n, (b i : ℚ) * (w i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← hL, ← hR]
  exact hdot

private theorem isRatDiagCongruent_posIndex_le {n : ℕ} {a b : Fin n → ℤ}
    (hb : ∀ i : Fin n, b i ≠ 0) (h : IsRatDiagCongruent a b) :
    diagPosIndex a ≤ diagPosIndex b := by
  rcases h with ⟨P, hP, hEq⟩
  let U : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {v | ∀ i, ¬ (0 < a i) → v i = 0}
      add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c {x} hx i hi => by simp [hx i hi] }
  let W : Submodule ℚ (Fin n → ℚ) :=
    { carrier := {w | ∀ i, 0 < b i → w i = 0}
      add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c {x} hx i hi => by simp [hx i hi] }
  let eU : U ≃ₗ[ℚ] ({i : Fin n // 0 < a i} → ℚ) :=
    { toFun := fun v i => v.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i => if hi : 0 < a i then f ⟨i, hi⟩ else 0,
          fun i hi => dite_eq_right hi⟩
      left_inv := fun v => by
        ext i
        by_cases hi : 0 < a i
        · simp [hi]
        · simp [hi, v.property i hi]
      right_inv := fun f => by
        ext i
        simp [i.property] }
  let eW : W ≃ₗ[ℚ] ({i : Fin n // ¬ (0 < b i)} → ℚ) :=
    { toFun := fun w i => w.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i => if hi : 0 < b i then 0 else f ⟨i, hi⟩,
          fun i hi => dite_eq_left hi⟩
      left_inv := fun w => by
        ext i
        by_cases hi : 0 < b i
        · simp [hi, w.property i hi]
        · simp [hi]
      right_inv := fun f => by
        ext i
        simp [i.property] }
  have hfinU : Module.finrank ℚ U = diagPosIndex a := by
    rw [LinearEquiv.finrank_eq eU, Module.finrank_pi, Fintype.card_subtype]
    rfl
  have hfinW : Module.finrank ℚ W = n - diagPosIndex b := by
    rw [LinearEquiv.finrank_eq eW, Module.finrank_pi, Fintype.card_subtype]
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n => 0 < b i)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    unfold diagPosIndex
    omega
  have hPinj : Function.Injective (Matrix.mulVecLin P) := by
    intro x y hxy
    have h1 := congrArg (Matrix.mulVec P⁻¹) hxy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP,
      Matrix.one_mulVec] at h1
    exact h1
  have hfinPW : Module.finrank ℚ (W.map (Matrix.mulVecLin P)) = n - diagPosIndex b := by
    rw [(Submodule.equivMapOfInjective (Matrix.mulVecLin P) hPinj W).finrank_eq.symm, hfinW]
  by_contra hgt
  push Not at hgt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (W.map (Matrix.mulVecLin P))
  have hle_n : Module.finrank ℚ (U ⊔ W.map (Matrix.mulVecLin P) : Submodule ℚ (Fin n → ℚ)) ≤ n := by
    have h1 := Submodule.finrank_le (U ⊔ W.map (Matrix.mulVecLin P))
    simpa [Module.finrank_pi, Fintype.card_fin] using h1
  have hpos_inf :
      0 < Module.finrank ℚ (U ⊓ W.map (Matrix.mulVecLin P) : Submodule ℚ (Fin n → ℚ)) := by
    have hle_b : diagPosIndex b ≤ n := by
      calc
        diagPosIndex b ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    omega
  have hnt : Nontrivial (U ⊓ W.map (Matrix.mulVecLin P) : Submodule ℚ (Fin n → ℚ)) :=
    Module.nontrivial_of_finrank_pos hpos_inf
  rcases exists_ne (0 : (U ⊓ W.map (Matrix.mulVecLin P) : Submodule ℚ (Fin n → ℚ))) with
    ⟨⟨v, hvU, hvPW⟩, hv_ne0⟩
  have hv_ne : v ≠ 0 := fun h0 => hv_ne0 (Subtype.ext h0)
  rcases hvPW with ⟨w, hwW, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hvU hv_ne
  have heval := quadForm_congr_eval hEq w
  have hpos_L : 0 < ∑ i : Fin n, (a i : ℚ) * (P.mulVec w i) ^ 2 := by
    have hex_i : ∃ i₀ : Fin n, P.mulVec w i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    rcases hex_i with ⟨i₀, hi₀⟩
    have ha_i₀ : 0 < a i₀ := by
      by_contra hle
      exact hi₀ (hvU i₀ hle)
    have hterm_pos : 0 < (a i₀ : ℚ) * (P.mulVec w i₀) ^ 2 :=
      mul_pos (by exact_mod_cast ha_i₀) (sq_pos_of_ne_zero hi₀)
    have hall_nonneg : ∀ i ∈ Finset.univ, 0 ≤ (a i : ℚ) * (P.mulVec w i) ^ 2 := by
      intro i _
      by_cases hai : 0 < a i
      · exact mul_nonneg (by exact_mod_cast le_of_lt hai) (sq_nonneg _)
      · rw [hvU i hai]; simp
    exact Finset.sum_pos' hall_nonneg ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  have hnonpos_R : ∑ i : Fin n, (b i : ℚ) * (w i) ^ 2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hbi : 0 < b i
    · rw [hwW i hbi]; simp
    · have hbi_neg : b i ≤ 0 := by have := hb i; omega
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hbi_neg) (sq_nonneg _)
  linarith

private theorem isRatDiagCongruent_posIndex_eq {n : ℕ} {a b : Fin n → ℤ}
    (ha : ∀ i : Fin n, a i ≠ 0) (hb : ∀ i : Fin n, b i ≠ 0) (h : IsRatDiagCongruent a b) :
    diagPosIndex a = diagPosIndex b :=
  le_antisymm (isRatDiagCongruent_posIndex_le hb h)
    (isRatDiagCongruent_posIndex_le ha (isRatDiagCongruent_symm h))

private theorem hasseWittPrime_fin2 (p : ℕ) (a : Fin 2 → ℤ) :
    hasseWittPrime p a = hilbertSymPrime p (a 0) (a 1) := by
  unfold hasseWittPrime
  rw [Fin.prod_univ_two]
  have h0 : (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j)) = {1} := by decide
  have h1 : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j)) = ∅ := by decide
  rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]

private theorem rat_square_mul_int_hilbertSym {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hsq : IsSquare ((x : ℚ) * (y : ℚ))) :
    (∀ z : ℤ, z ≠ 0 → hilbertSymArch x z = hilbertSymArch y z) ∧
      (∀ p : ℕ, p.Prime → ∀ z : ℤ, z ≠ 0 → hilbertSymPrime p x z = hilbertSymPrime p y z) := by
  rcases hsq with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    have hxy : (x : ℚ) * (y : ℚ) ≠ 0 := mul_ne_zero (by exact_mod_cast hx) (by exact_mod_cast hy)
    exact hxy hr
  set n : ℤ := r.num
  set d : ℤ := (r.den : ℤ)
  have hd_ne : d ≠ 0 := by
    dsimp only [d]
    exact_mod_cast r.den_nz
  have hn_ne : n ≠ 0 := by
    intro h0
    apply hr_ne
    rw [← Rat.num_div_den r, show r.num = 0 from h0]
    simp
  have heq_int : x * (y * d) ^ 2 = y * n ^ 2 := by
    have hq : ((x * y * d ^ 2 : ℤ) : ℚ) = ((n ^ 2 : ℤ) : ℚ) := by
      push_cast
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne
      have hr_eq : (r : ℚ) = (n : ℚ) / (d : ℚ) := (Rat.num_div_den r).symm
      rw [hr, hr_eq]
      field_simp [hdq]
    have hint : x * y * d ^ 2 = n ^ 2 := by exact_mod_cast hq
    linear_combination y * hint
  have hyd_ne : y * d ≠ 0 := mul_ne_zero hy hd_ne
  constructor
  · intro z hz
    have h1 := (hilbertSymArch_laws hx hx hx hz hyd_ne).right.right.left
    have h2 := (hilbertSymArch_laws hy hy hy hz hn_ne).right.right.left
    rw [← h1, heq_int, h2]
  · intro p hp z hz
    have h1 := (hilbertSymPrime_bimul_and_sq hp hx hx hx hz hz hz hyd_ne).right.right.left
    have h2 := (hilbertSymPrime_bimul_and_sq hp hy hy hy hz hz hz hn_ne).right.right.left
    rw [← h1, heq_int, h2]

private theorem rat_binary_diag_of_repr {a b : Fin 2 → ℤ}
    (ha : ∀ i : Fin 2, a i ≠ 0) (hb : ∀ i : Fin 2, b i ≠ 0)
    (hdet : IsSquare ((diagDetProd a : ℚ) * (diagDetProd b : ℚ)))
    (hrepr : ∃ u v : ℚ, (a 0 : ℚ) * u ^ 2 + (a 1 : ℚ) * v ^ 2 = (b 0 : ℚ)) :
    IsRatDiagCongruent a b := by
  rcases hrepr with ⟨u, v, huv⟩
  rcases hdet with ⟨r, hr⟩
  have ha0 : (a 0 : ℚ) ≠ 0 := by exact_mod_cast ha 0
  have ha1 : (a 1 : ℚ) ≠ 0 := by exact_mod_cast ha 1
  have hb0 : (b 0 : ℚ) ≠ 0 := by exact_mod_cast hb 0
  have hb1 : (b 1 : ℚ) ≠ 0 := by exact_mod_cast hb 1
  have hda : (diagDetProd a : ℚ) = (a 0 : ℚ) * (a 1 : ℚ) := by
    simp [diagDetProd, Fin.prod_univ_two]
  have hdb : (diagDetProd b : ℚ) = (b 0 : ℚ) * (b 1 : ℚ) := by
    simp [diagDetProd, Fin.prod_univ_two]
  rw [hda, hdb] at hr
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact mul_ne_zero (mul_ne_zero ha0 ha1) (mul_ne_zero hb0 hb1) hr
  set s : ℚ := r / ((a 0 : ℚ) * (a 1 : ℚ) * (b 0 : ℚ))
  have hs_ne : s ≠ 0 := div_ne_zero hr_ne (mul_ne_zero (mul_ne_zero ha0 ha1) hb0)
  have hs_sq : (a 0 : ℚ) * (a 1 : ℚ) * (b 0 : ℚ) * s ^ 2 = (b 1 : ℚ) := by
    simp only [s]
    field_simp [ha0, ha1, hb0]
    linear_combination -hr
  let P : Matrix (Fin 2) (Fin 2) ℚ := ![![u, -(a 1 : ℚ) * v * s], ![v, (a 0 : ℚ) * u * s]]
  have hPdet : P.det = (b 0 : ℚ) * s := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination s * huv
  refine ⟨P, isUnit_iff_ne_zero.mpr (by rw [hPdet]; exact mul_ne_zero hb0 hs_ne), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [P]
  · linear_combination huv
  · ring
  · ring
  · linear_combination (a 0 : ℚ) * (a 1 : ℚ) * s ^ 2 * huv + hs_sq

/-- **Hasse–Witt Classification (`iff`) of Binary Rational Diagonal Quadratic Forms.** -/
theorem rat_binary_diag_congruent_iff (a b : Fin 2 → ℤ)
    (ha : ∀ i : Fin 2, a i ≠ 0) (hb : ∀ i : Fin 2, b i ≠ 0) :
    IsRatDiagCongruent a b ↔
      IsSquare ((diagDetProd a : ℚ) * (diagDetProd b : ℚ)) ∧
        diagPosIndex a = diagPosIndex b ∧
        ∀ p : ℕ, p.Prime → hasseWittPrime p a = hasseWittPrime p b := by
  have hda : diagDetProd a = a 0 * a 1 := by simp [diagDetProd, Fin.prod_univ_two]
  have hdb : diagDetProd b = b 0 * b 1 := by simp [diagDetProd, Fin.prod_univ_two]
  have ha0 : a 0 ≠ 0 := ha 0
  have ha1 : a 1 ≠ 0 := ha 1
  have hb0 : b 0 ≠ 0 := hb 0
  have hb1 : b 1 ≠ 0 := hb 1
  have hsym_id :
      IsSquare ((diagDetProd a : ℚ) * (diagDetProd b : ℚ)) →
      (hilbertSymArch (a 0 * b 0) (a 1 * b 0) =
        hilbertSymArch (a 0) (a 1) * hilbertSymArch (b 0) (b 1)) ∧
      (∀ p : ℕ, p.Prime →
        hilbertSymPrime p (a 0 * b 0) (a 1 * b 0) =
          hilbertSymPrime p (a 0) (a 1) * hilbertSymPrime p (b 0) (b 1)) := by
    intro hdet
    have hda_ne : diagDetProd a ≠ 0 := by rw [hda]; exact mul_ne_zero ha0 ha1
    have hdb_ne : diagDetProd b ≠ 0 := by rw [hdb]; exact mul_ne_zero hb0 hb1
    rcases rat_square_mul_int_hilbertSym hda_ne hdb_ne hdet with ⟨hsq_arch, hsq_fin⟩
    rw [hda, hdb] at hsq_arch hsq_fin
    constructor
    · have hm1 := (hilbertSymArch_laws ha0 ha0 hb0 (mul_ne_zero ha1 hb0) ha0).right.right.right.left
      have hm2 := (hilbertSymArch_laws ha1 ha1 hb0 ha0 ha0).right.right.right.left
      have hm3 := (hilbertSymArch_laws ha1 ha1 hb0 hb0 ha0).right.right.right.left
      have hm4 := (hilbertSymArch_laws ha0 ha0 ha1 hb0 ha0).right.right.right.left
      have hs1 := (hilbertSymArch_laws ha0 ha0 ha0 (mul_ne_zero ha1 hb0) ha0).right.left
      have hs2 := (hilbertSymArch_laws hb0 hb0 hb0 (mul_ne_zero ha1 hb0) ha0).right.left
      have hs3 := (hilbertSymArch_laws ha1 ha1 ha1 ha0 ha0).right.left
      have hs4 := (hilbertSymArch_laws hb0 hb0 hb0 ha0 ha0).right.left
      have hs5 := (hilbertSymArch_laws ha1 ha1 ha1 hb0 ha0).right.left
      have hs6 := (hilbertSymArch_laws (mul_ne_zero hb0 hb1) (mul_ne_zero hb0 hb1)
        (mul_ne_zero hb0 hb1) hb0 ha0).right.left
      have hsqb := (hilbertSymArch_laws hb1 hb1 hb1 hb0 hb0).right.right.left
      have hb0_sq : hilbertSymArch (b 0) (b 0) ^ 2 = 1 := by
        rcases (hilbertSymArch_laws hb0 hb0 hb0 hb0 hb0).left with h | h <;> rw [h] <;> ring
      calc
        hilbertSymArch (a 0 * b 0) (a 1 * b 0) =
            hilbertSymArch (a 0) (a 1 * b 0) * hilbertSymArch (b 0) (a 1 * b 0) := hm1
        _ = (hilbertSymArch (a 1) (a 0) * hilbertSymArch (b 0) (a 0)) *
            (hilbertSymArch (a 1) (b 0) * hilbertSymArch (b 0) (b 0)) := by
          rw [hs1, hm2, hs2, hm3]
        _ = hilbertSymArch (a 0) (a 1) *
            ((hilbertSymArch (a 0) (b 0) * hilbertSymArch (a 1) (b 0)) *
              hilbertSymArch (b 0) (b 0)) := by
          rw [hs3, hs4]; ring
        _ = hilbertSymArch (a 0) (a 1) *
            (hilbertSymArch (b 0 * b 1) (b 0) * hilbertSymArch (b 0) (b 0)) := by
          rw [← hm4, hsq_arch (b 0) hb0]
        _ = hilbertSymArch (a 0) (a 1) *
            ((hilbertSymArch (b 0) (b 0) * hilbertSymArch (b 1) (b 0)) *
              hilbertSymArch (b 0) (b 0)) := by
          rw [(hilbertSymArch_laws hb0 hb0 hb1 hb0 hb0).right.right.right.left]
        _ = hilbertSymArch (a 0) (a 1) *
            (hilbertSymArch (b 0) (b 0) ^ 2 * hilbertSymArch (b 0) (b 1)) := by
          rw [(hilbertSymArch_laws hb1 hb1 hb1 hb0 hb0).right.left]; ring
        _ = hilbertSymArch (a 0) (a 1) * hilbertSymArch (b 0) (b 1) := by rw [hb0_sq, one_mul]
    · intro p hp
      have hb0_sq : hilbertSymPrime p (b 0) (b 0) ^ 2 = 1 := by
        rcases (hilbertSymPrime_symm_and_values hp hb0 hb0).left with h | h <;> rw [h] <;> ring
      calc
        hilbertSymPrime p (a 0 * b 0) (a 1 * b 0) =
            hilbertSymPrime p (a 0) (a 1 * b 0) * hilbertSymPrime p (b 0) (a 1 * b 0) :=
          (hilbertSymPrime_bimul_and_sq hp ha0 ha0 hb0 (mul_ne_zero ha1 hb0) ha1 hb0 ha0).left
        _ = (hilbertSymPrime p (a 0) (a 1) * hilbertSymPrime p (a 0) (b 0)) *
            (hilbertSymPrime p (b 0) (a 1) * hilbertSymPrime p (b 0) (b 0)) := by
          rw [(hilbertSymPrime_bimul_and_sq hp ha0 ha0 ha0 ha1 ha1 hb0 ha0).right.left,
            (hilbertSymPrime_bimul_and_sq hp hb0 hb0 hb0 ha1 ha1 hb0 ha0).right.left]
        _ = hilbertSymPrime p (a 0) (a 1) *
            ((hilbertSymPrime p (a 0) (b 0) * hilbertSymPrime p (a 1) (b 0)) *
              hilbertSymPrime p (b 0) (b 0)) := by
          rw [(hilbertSymPrime_symm_and_values hp hb0 ha1).right.left]; ring
        _ = hilbertSymPrime p (a 0) (a 1) *
            (hilbertSymPrime p (b 0 * b 1) (b 0) * hilbertSymPrime p (b 0) (b 0)) := by
          rw [← (hilbertSymPrime_bimul_and_sq hp ha0 ha0 ha1 hb0 hb0 hb0 ha0).left,
            hsq_fin p hp (b 0) hb0]
        _ = hilbertSymPrime p (a 0) (a 1) *
            ((hilbertSymPrime p (b 0) (b 0) * hilbertSymPrime p (b 1) (b 0)) *
              hilbertSymPrime p (b 0) (b 0)) := by
          rw [(hilbertSymPrime_bimul_and_sq hp hb0 hb0 hb1 hb0 hb0 hb0 hb0).left]
        _ = hilbertSymPrime p (a 0) (a 1) *
            (hilbertSymPrime p (b 0) (b 0) ^ 2 * hilbertSymPrime p (b 0) (b 1)) := by
          rw [(hilbertSymPrime_symm_and_values hp hb1 hb0).right.left]; ring
        _ = hilbertSymPrime p (a 0) (a 1) * hilbertSymPrime p (b 0) (b 1) := by
          rw [hb0_sq, one_mul]
  constructor
  · intro hcong
    have hdet := isRatDiagCongruent_det_isSquare hcong
    have hpos := isRatDiagCongruent_posIndex_eq ha hb hcong
    refine ⟨hdet, hpos, ?_⟩
    rcases hcong with ⟨P, _, hEq⟩
    have hrepr : (a 0 : ℚ) * (P 0 0) ^ 2 + (a 1 : ℚ) * (P 1 0) ^ 2 = (b 0 : ℚ) := by
      have hev := quadForm_congr_eval hEq ![1, 0]
      simpa [Fin.sum_univ_two, Matrix.mulVec, dotProduct] using hev
    have hconic : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        ((a 0 * b 0 : ℤ) : ℚ) * x ^ 2 + ((a 1 * b 0 : ℤ) : ℚ) * y ^ 2 = z ^ 2 := by
      refine ⟨P 0 0, P 1 0, (b 0 : ℚ), Or.inr (Or.inr (by exact_mod_cast hb0)), ?_⟩
      push_cast
      linear_combination (b 0 : ℚ) * hrepr
    have hloc := (rat_conic_solvable_iff_hilbertSym (mul_ne_zero ha0 hb0)
      (mul_ne_zero ha1 hb0)).mp hconic
    intro p hp
    rw [hasseWittPrime_fin2, hasseWittPrime_fin2]
    have hid := (hsym_id hdet).right p hp
    have h1 := hloc.right p hp
    rw [hid] at h1
    rcases (hilbertSymPrime_symm_and_values hp ha0 ha1).left with hA | hA <;>
      rcases (hilbertSymPrime_symm_and_values hp hb0 hb1).left with hB | hB <;>
      rw [hA, hB] at h1 ⊢ <;> omega
  · rintro ⟨hdet, hpos, hhw⟩
    have harch_eq : hilbertSymArch (a 0) (a 1) = hilbertSymArch (b 0) (b 1) := by
      have hpos_a : diagPosIndex a = (if 0 < a 0 then 1 else 0) + (if 0 < a 1 then 1 else 0) := by
        unfold diagPosIndex
        rw [Finset.card_filter, Fin.sum_univ_two]
      have hpos_b : diagPosIndex b = (if 0 < b 0 then 1 else 0) + (if 0 < b 1 then 1 else 0) := by
        unfold diagPosIndex
        rw [Finset.card_filter, Fin.sum_univ_two]
      rw [hpos_a, hpos_b] at hpos
      unfold hilbertSymArch
      rcases lt_or_gt_of_ne ha0 with ha0' | ha0' <;>
        rcases lt_or_gt_of_ne ha1 with ha1' | ha1' <;>
        rcases lt_or_gt_of_ne hb0 with hb0' | hb0' <;>
        rcases lt_or_gt_of_ne hb1 with hb1' | hb1' <;>
        · split_ifs at hpos ⊢ <;> omega
    have hconic : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        ((a 0 * b 0 : ℤ) : ℚ) * x ^ 2 + ((a 1 * b 0 : ℤ) : ℚ) * y ^ 2 = z ^ 2 := by
      rw [rat_conic_solvable_iff_hilbertSym (mul_ne_zero ha0 hb0) (mul_ne_zero ha1 hb0)]
      constructor
      · rw [(hsym_id hdet).left, harch_eq]
        rcases (hilbertSymArch_laws hb0 hb0 hb0 hb1 hb0).left with h | h <;> rw [h] <;> ring
      · intro p hp
        have hpeq := hhw p hp
        rw [hasseWittPrime_fin2, hasseWittPrime_fin2] at hpeq
        rw [(hsym_id hdet).right p hp, hpeq]
        rcases (hilbertSymPrime_symm_and_values hp hb0 hb1).left with h | h <;> rw [h] <;> ring
    rcases hconic with ⟨x, y, z, hne, heq⟩
    push_cast at heq
    have hrepr : ∃ u v : ℚ, (a 0 : ℚ) * u ^ 2 + (a 1 : ℚ) * v ^ 2 = (b 0 : ℚ) := by
      by_cases hz : z = 0
      · rw [hz, zero_pow (by decide)] at heq
        have hb0q : (b 0 : ℚ) ≠ 0 := by exact_mod_cast hb0
        have ha0q : (a 0 : ℚ) ≠ 0 := by exact_mod_cast ha0
        have hxy0 : (a 0 : ℚ) * x ^ 2 + (a 1 : ℚ) * y ^ 2 = 0 := by
          apply mul_left_cancel₀ hb0q
          linear_combination heq
        have hx_ne : x ≠ 0 := by
          intro hx0
          rw [hx0, zero_pow (by decide), mul_zero, zero_add] at hxy0
          have hy0 : y = 0 := by
            have ha1q : (a 1 : ℚ) ≠ 0 := by exact_mod_cast ha1
            exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hxy0).resolve_left ha1q)
          rcases hne with h | h | h
          · exact h hx0
          · exact h hy0
          · exact h hz
        set c : ℚ := (b 0 : ℚ) / (4 * (a 0 : ℚ) * x ^ 2)
        refine ⟨x * (1 + c), y * (1 - c), ?_⟩
        have h4ax2 : 4 * (a 0 : ℚ) * x ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) ha0q) (pow_ne_zero 2 hx_ne)
        have hcomb : (a 0 : ℚ) * (x * (1 + c)) ^ 2 + (a 1 : ℚ) * (y * (1 - c)) ^ 2 =
            (1 + c ^ 2) * ((a 0 : ℚ) * x ^ 2 + (a 1 : ℚ) * y ^ 2) +
              2 * c * ((a 0 : ℚ) * x ^ 2 - (a 1 : ℚ) * y ^ 2) := by ring
        have hdiff : (a 0 : ℚ) * x ^ 2 - (a 1 : ℚ) * y ^ 2 = 2 * (a 0 : ℚ) * x ^ 2 := by
          linear_combination -hxy0
        rw [hcomb, hxy0, mul_zero, zero_add, hdiff]
        simp only [c]
        field_simp [h4ax2]
        ring
      · refine ⟨(b 0 : ℚ) * x / z, (b 0 : ℚ) * y / z, ?_⟩
        have h1 : (a 0 : ℚ) * ((b 0 : ℚ) * x / z) ^ 2 + (a 1 : ℚ) * ((b 0 : ℚ) * y / z) ^ 2 =
            (b 0 : ℚ) * ((a 0 : ℚ) * (b 0 : ℚ) * x ^ 2 + (a 1 : ℚ) * (b 0 : ℚ) * y ^ 2) /
              z ^ 2 := by
          ring
        rw [h1, heq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]
    exact rat_binary_diag_of_repr ha hb hdet hrepr

private theorem hasseWittPrime_fin3 (p : ℕ) (a : Fin 3 → ℤ) :
    hasseWittPrime p a =
      hilbertSymPrime p (a 0) (a 1) * hilbertSymPrime p (a 0) (a 2) *
        hilbertSymPrime p (a 1) (a 2) := by
  unfold hasseWittPrime
  rw [Fin.prod_univ_three]
  have h0 : (Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j)) = {1, 2} := by decide
  have h1 : (Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j)) = {2} := by decide
  have h2 : (Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j)) = ∅ := by decide
  rw [h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty, mul_one]

private theorem isRatDiagCongruent_fin3_lift_01 {x₀ x₁ y₀ y₁ z : ℤ}
    (h : IsRatDiagCongruent ![x₀, x₁] ![y₀, y₁]) :
    IsRatDiagCongruent ![x₀, x₁, z] ![y₀, y₁, z] := by
  rcases h with ⟨P, hP, hEq⟩
  let Q : Matrix (Fin 3) (Fin 3) ℚ :=
    ![![P 0 0, P 0 1, 0], ![P 1 0, P 1 1, 0], ![0, 0, 1]]
  have hQdet : Q.det = P.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [Q]
  refine ⟨Q, hQdet ▸ hP, ?_⟩
  have h00 := congrArg (fun M => M 0 0) hEq
  have h01 := congrArg (fun M => M 0 1) hEq
  have h10 := congrArg (fun M => M 1 0) hEq
  have h11 := congrArg (fun M => M 1 1) hEq
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    at h00 h01 h10 h11
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Q]
  · linear_combination h00
  · linear_combination h01
  · linear_combination h10
  · linear_combination h11

private theorem isRatDiagCongruent_fin3_of_perm (σ : Fin 3 → Fin 3) (hinv : ∀ i, σ (σ i) = i)
    (hdet : (Matrix.of fun i j : Fin 3 => if i = σ j then (1 : ℚ) else 0).det ≠ 0)
    (a : Fin 3 → ℤ) : IsRatDiagCongruent a (fun i => a (σ i)) := by
  let Q : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => if i = σ j then 1 else 0
  refine ⟨Q, isUnit_iff_ne_zero.mpr hdet, ?_⟩
  ext i j
  have hinj : σ i = σ j ↔ i = j :=
    ⟨fun h => by simpa [hinv] using congrArg σ h, fun h => h ▸ rfl⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Q, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j) (fun k _ hk => by simp [hk])
    (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk => by simp [hk])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, mul_one, one_mul, hinj]

private theorem isRatDiagCongruent_fin3_swap12 (x y z : ℤ) :
    IsRatDiagCongruent ![x, y, z] ![x, z, y] := by
  simpa [show (fun i : Fin 3 => (![x, y, z] : Fin 3 → ℤ) (![0, 2, 1] i)) = ![x, z, y] by
      ext i; fin_cases i <;> rfl] using
    isRatDiagCongruent_fin3_of_perm ![0, 2, 1] (by decide)
      (by rw [Matrix.det_fin_three]; norm_num) ![x, y, z]

private theorem isRatDiagCongruent_fin3_swap02 (x y z : ℤ) :
    IsRatDiagCongruent ![x, y, z] ![z, y, x] := by
  simpa [show (fun i : Fin 3 => (![x, y, z] : Fin 3 → ℤ) (![2, 1, 0] i)) = ![z, y, x] by
      ext i; fin_cases i <;> rfl] using
    isRatDiagCongruent_fin3_of_perm ![2, 1, 0] (by decide)
      (by rw [Matrix.det_fin_three]; norm_num) ![x, y, z]

private theorem hasseWittPrime_fin3_eq_of_01 {p : ℕ} (hp : p.Prime) {x₀ x₁ y₀ y₁ z : ℤ}
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hz : z ≠ 0)
    (h : IsRatDiagCongruent ![x₀, x₁] ![y₀, y₁]) :
    hasseWittPrime p ![x₀, x₁, z] = hasseWittPrime p ![y₀, y₁, z] := by
  have ha : ∀ i : Fin 2, (![x₀, x₁] : Fin 2 → ℤ) i ≠ 0 := by intro i; fin_cases i <;> assumption
  have hb : ∀ i : Fin 2, (![y₀, y₁] : Fin 2 → ℤ) i ≠ 0 := by intro i; fin_cases i <;> assumption
  rcases (rat_binary_diag_congruent_iff ![x₀, x₁] ![y₀, y₁] ha hb).mp h with ⟨hdet, _, hhw⟩
  have hhw_p := hhw p hp
  rw [hasseWittPrime_fin2, hasseWittPrime_fin2] at hhw_p
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hhw_p
  have hdet' : IsSquare (((x₀ * x₁ : ℤ) : ℚ) * ((y₀ * y₁ : ℤ) : ℚ)) := by
    simpa [diagDetProd, Fin.prod_univ_two] using hdet
  have hprod_eq := (rat_square_mul_int_hilbertSym (mul_ne_zero hx₀ hx₁)
    (mul_ne_zero hy₀ hy₁) hdet').right p hp z hz
  rw [hasseWittPrime_fin3, hasseWittPrime_fin3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hm1 := (hilbertSymPrime_bimul_and_sq hp hx₀ hx₀ hx₁ hz hz hz hz).left
  have hm2 := (hilbertSymPrime_bimul_and_sq hp hy₀ hy₀ hy₁ hz hz hz hz).left
  rw [mul_assoc, ← hm1, hprod_eq, hm2, hhw_p, mul_assoc]

private theorem hasseWittPrime_fin3_swap12 {p : ℕ} (hp : p.Prime) {x y z : ℤ}
    (hy : y ≠ 0) (hz : z ≠ 0) :
    hasseWittPrime p ![x, y, z] = hasseWittPrime p ![x, z, y] := by
  rw [hasseWittPrime_fin3, hasseWittPrime_fin3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [(hilbertSymPrime_symm_and_values hp hy hz).right.left]
  ring

private theorem hasseWittPrime_fin3_swap02 {p : ℕ} (hp : p.Prime) {x y z : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    hasseWittPrime p ![x, y, z] = hasseWittPrime p ![z, y, x] := by
  rw [hasseWittPrime_fin3, hasseWittPrime_fin3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [(hilbertSymPrime_symm_and_values hp hx hy).right.left,
    (hilbertSymPrime_symm_and_values hp hx hz).right.left,
    (hilbertSymPrime_symm_and_values hp hy hz).right.left]
  ring

private theorem householder_cancel_fin3 {b₀ c₁ c₂ b₁ b₂ : ℤ}
    (hb₀ : b₀ ≠ 0) (h : IsRatDiagCongruent ![b₀, c₁, c₂] ![b₀, b₁, b₂]) :
    IsRatDiagCongruent ![c₁, c₂] ![b₁, b₂] := by
  rcases h with ⟨Q, hQ, hEq⟩
  set c : Fin 3 → ℤ := ![b₀, c₁, c₂]
  set b : Fin 3 → ℤ := ![b₀, b₁, b₂]
  set e₀ : Fin 3 → ℚ := ![1, 0, 0]
  set v : Fin 3 → ℚ := Q.mulVec e₀
  have hQv : ∑ i : Fin 3, (c i : ℚ) * (v i) ^ 2 = (b₀ : ℚ) := by
    have hev := quadForm_congr_eval hEq e₀
    simpa [c, b, e₀, v, Fin.sum_univ_three] using hev
  have hQe : ∑ i : Fin 3, (c i : ℚ) * (e₀ i) ^ 2 = (b₀ : ℚ) := by
    simp [c, e₀, Fin.sum_univ_three]
  have hsum4 : (∑ i : Fin 3, (c i : ℚ) * (v i - e₀ i) ^ 2) +
      (∑ i : Fin 3, (c i : ℚ) * (v i + e₀ i) ^ 2) = 4 * (b₀ : ℚ) := by
    have h1 : ∀ i : Fin 3,
        (c i : ℚ) * (v i - e₀ i) ^ 2 + (c i : ℚ) * (v i + e₀ i) ^ 2 =
          2 * ((c i : ℚ) * (v i) ^ 2) + 2 * ((c i : ℚ) * (e₀ i) ^ 2) := by
      intro i; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h1 i,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQv, hQe]
    ring
  have hrefl : ∀ (w : Fin 3 → ℚ), (∑ i : Fin 3, (c i : ℚ) * (w i) ^ 2) ≠ 0 →
      ∃ H : Matrix (Fin 3) (Fin 3) ℚ,
        IsUnit H.det ∧
        H.transpose * Matrix.diagonal (fun i => (c i : ℚ)) * H =
          Matrix.diagonal (fun i => (c i : ℚ)) ∧
        ∀ x : Fin 3 → ℚ, H.mulVec x =
          fun i => x i - (2 * (∑ j : Fin 3, (c j : ℚ) * w j * x j) /
            (∑ j : Fin 3, (c j : ℚ) * (w j) ^ 2)) * w i := by
    intro w hqw
    set q := ∑ j : Fin 3, (c j : ℚ) * (w j) ^ 2
    let H : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j => (if i = j then (1 : ℚ) else 0) - 2 * w i * (c j : ℚ) * w j / q
    have hmul : ∀ x : Fin 3 → ℚ, H.mulVec x =
        fun i => x i - (2 * (∑ j : Fin 3, (c j : ℚ) * w j * x j) / q) * w i := by
      intro x
      ext i
      simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, sub_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hHH : H * H = 1 := by
      ext i j
      have hvec := congrFun (hmul (H.mulVec (Pi.single j 1))) i
      have h1 : (H * H).mulVec (Pi.single j 1) i = (H * H) i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← h1, ← Matrix.mulVec_mulVec, hvec]
      have hHcol : ∀ k, H.mulVec (Pi.single j 1) k = H k j := by
        intro k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [hHcol, H, Matrix.of_apply, Matrix.one_apply]
      have hsum : ∑ k : Fin 3, (c k : ℚ) * w k *
          ((if k = j then (1 : ℚ) else 0) - 2 * w k * (c j : ℚ) * w j / q) =
          -(c j : ℚ) * w j := by
        have hterm : ∀ k : Fin 3,
            (c k : ℚ) * w k * ((if k = j then (1 : ℚ) else 0) - 2 * w k * (c j : ℚ) * w j / q) =
            (if k = j then (c k : ℚ) * w k else 0) -
              ((c k : ℚ) * (w k) ^ 2) * (2 * (c j : ℚ) * w j / q) := by
          intro k; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.sum_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        change (c j : ℚ) * w j - q * (2 * (c j : ℚ) * w j / q) = -(c j : ℚ) * w j
        field_simp [hqw]
        ring
      rw [hsum]
      field_simp [hqw]
      ring
    have hdet : IsUnit H.det := by
      have hm : H.det * H.det = 1 := by rw [← Matrix.det_mul, hHH, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hm)
    have hisom : H.transpose * Matrix.diagonal (fun i => (c i : ℚ)) * H =
        Matrix.diagonal (fun i => (c i : ℚ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, H, Matrix.of_apply]
      have hterm : ∀ k : Fin 3,
          ((if k = i then (1 : ℚ) else 0) - 2 * w k * (c i : ℚ) * w i / q) * (c k : ℚ) *
            ((if k = j then (1 : ℚ) else 0) - 2 * w k * (c j : ℚ) * w j / q) =
          (if k = i ∧ k = j then (c k : ℚ) else 0) -
            (if k = i then 2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q else 0) -
            (if k = j then 2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q else 0) +
            ((c k : ℚ) * (w k) ^ 2) * (4 * (c i : ℚ) * w i * (c j : ℚ) * w j / q ^ 2) := by
        intro k
        by_cases hki : k = i
        · subst hki
          by_cases hkj : k = j
          · subst hkj; simp; ring
          · simp [hkj]; ring
        · by_cases hkj : k = j
          · subst hkj; simp [hki]; ring
          · simp [hki, hkj]; ring
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hs1 : ∑ k : Fin 3, (if k = i ∧ k = j then (c k : ℚ) else 0) =
          if i = j then (c i : ℚ) else 0 := by
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> simp [hij]
        · intro k _ hki; simp [hki]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hs2 : ∑ k : Fin 3,
          (if k = i then 2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q else 0) =
          2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q := by
        simp [Finset.sum_ite_eq']
      have hs3 : ∑ k : Fin 3,
          (if k = j then 2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q else 0) =
          2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q := by
        simp [Finset.sum_ite_eq']
      rw [hs1, hs2, hs3]
      change (if i = j then (c i : ℚ) else 0) - 2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q -
        2 * (c i : ℚ) * w i * (c j : ℚ) * w j / q +
        q * (4 * (c i : ℚ) * w i * (c j : ℚ) * w j / q ^ 2) =
        if i = j then (c i : ℚ) else 0
      field_simp [hqw]
      ring
    exact ⟨H, hdet, hisom, hmul⟩
  have hex_H : ∃ H : Matrix (Fin 3) (Fin 3) ℚ,
      IsUnit H.det ∧
      H.transpose * Matrix.diagonal (fun i => (c i : ℚ)) * H =
        Matrix.diagonal (fun i => (c i : ℚ)) ∧
      H.mulVec v = e₀ := by
    by_cases hminus : (∑ i : Fin 3, (c i : ℚ) * (v i - e₀ i) ^ 2) ≠ 0
    · rcases hrefl (fun i => v i - e₀ i) hminus with ⟨H, hHdet, hHisom, hHmul⟩
      refine ⟨H, hHdet, hHisom, ?_⟩
      rw [hHmul v]
      ext i
      have hnum : 2 * ∑ j : Fin 3, (c j : ℚ) * (v j - e₀ j) * v j =
          ∑ j : Fin 3, (c j : ℚ) * (v j - e₀ j) ^ 2 := by
        have h1 : ∀ j : Fin 3,
            2 * ((c j : ℚ) * (v j - e₀ j) * v j) - (c j : ℚ) * (v j - e₀ j) ^ 2 =
              (c j : ℚ) * (v j) ^ 2 - (c j : ℚ) * (e₀ j) ^ 2 := by
          intro j; ring
        have hdiff : 2 * (∑ j : Fin 3, (c j : ℚ) * (v j - e₀ j) * v j) -
            ∑ j : Fin 3, (c j : ℚ) * (v j - e₀ j) ^ 2 = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => h1 j,
            Finset.sum_sub_distrib, hQv, hQe, sub_self]
        linarith
      rw [hnum, div_self hminus, one_mul]
      ring
    · have hplus : (∑ i : Fin 3, (c i : ℚ) * (v i + e₀ i) ^ 2) ≠ 0 := by
        push Not at hminus
        rw [hminus, zero_add] at hsum4
        rw [hsum4]
        exact mul_ne_zero (by norm_num) (by exact_mod_cast hb₀)
      rcases hrefl (fun i => v i + e₀ i) hplus with ⟨H, hHdet, hHisom, hHmul⟩
      refine ⟨-H, ?_, ?_, ?_⟩
      · rw [Matrix.det_neg, Fintype.card_fin]
        simpa using hHdet.neg
      · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        exact hHisom
      · rw [Matrix.neg_mulVec, hHmul v]
        ext i
        simp only [Pi.neg_apply]
        have hnum : 2 * ∑ j : Fin 3, (c j : ℚ) * (v j + e₀ j) * v j =
            ∑ j : Fin 3, (c j : ℚ) * (v j + e₀ j) ^ 2 := by
          have h1 : ∀ j : Fin 3,
              2 * ((c j : ℚ) * (v j + e₀ j) * v j) - (c j : ℚ) * (v j + e₀ j) ^ 2 =
                (c j : ℚ) * (v j) ^ 2 - (c j : ℚ) * (e₀ j) ^ 2 := by
            intro j; ring
          have hdiff : 2 * (∑ j : Fin 3, (c j : ℚ) * (v j + e₀ j) * v j) -
              ∑ j : Fin 3, (c j : ℚ) * (v j + e₀ j) ^ 2 = 0 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => h1 j,
              Finset.sum_sub_distrib, hQv, hQe, sub_self]
          linarith
        rw [hnum, div_self hplus, one_mul]
        ring
  rcases hex_H with ⟨H, hHdet, hHisom, hHv⟩
  set R : Matrix (Fin 3) (Fin 3) ℚ := H * Q
  have hRdet : IsUnit R.det := by rw [Matrix.det_mul]; exact hHdet.mul hQ
  have hReq : R.transpose * Matrix.diagonal (fun i => (c i : ℚ)) * R =
      Matrix.diagonal (fun i => (b i : ℚ)) := by
    calc
      R.transpose * Matrix.diagonal (fun i => (c i : ℚ)) * R =
          Q.transpose * (H.transpose * Matrix.diagonal (fun i => (c i : ℚ)) * H) * Q := by
        simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q.transpose * Matrix.diagonal (fun i => (c i : ℚ)) * Q := by rw [hHisom]
      _ = Matrix.diagonal (fun i => (b i : ℚ)) := hEq
  have hRcol0 : ∀ i : Fin 3, R i 0 = e₀ i := by
    intro i
    have h1 := congrFun hHv i
    have h2 : R.mulVec e₀ i = R i 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₀]
    rw [← h2, ← Matrix.mulVec_mulVec]
    exact h1
  have hRrow0 : ∀ j : Fin 3, j ≠ 0 → R 0 j = 0 := by
    intro j hj
    have h0j := congrArg (fun M => M 0 j) hReq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
      hRcol0, e₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      zero_mul, add_zero, one_mul] at h0j
    rw [ite_eq_right (Ne.symm hj)] at h0j
    have hb0q : (b₀ : ℚ) ≠ 0 := by exact_mod_cast hb₀
    exact (mul_eq_zero.mp (by simpa [c] using h0j)).resolve_left hb0q
  let R' : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => R i.succ j.succ
  have hR'_det : R'.det = R.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    have h00 : R 0 0 = 1 := hRcol0 0
    have h10 : R 1 0 = 0 := hRcol0 1
    have h20 : R 2 0 = 0 := hRcol0 2
    have h01 : R 0 1 = 0 := hRrow0 1 (by decide)
    have h02 : R 0 2 = 0 := hRrow0 2 (by decide)
    simp [R', h00, h10, h20, h01, h02]
  refine ⟨R', hR'_det ▸ hRdet, ?_⟩
  ext i j
  have hij := congrArg (fun M => M i.succ j.succ) hReq
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
    Fin.sum_univ_two] at hij ⊢
  have h01 : R 0 1 = 0 := hRrow0 1 (by decide)
  have h02 : R 0 2 = 0 := hRrow0 2 (by decide)
  fin_cases i <;> fin_cases j <;>
    simp [R', c, b, h01, h02] at hij ⊢ <;>
    linear_combination hij

private theorem rat_ternary_diag_forward (a b : Fin 3 → ℤ)
    (ha : ∀ i : Fin 3, a i ≠ 0) (hb : ∀ i : Fin 3, b i ≠ 0)
    (h : IsRatDiagCongruent a b) :
    IsSquare ((diagDetProd a : ℚ) * (diagDetProd b : ℚ)) ∧
      diagPosIndex a = diagPosIndex b ∧
      ∀ p : ℕ, p.Prime → hasseWittPrime p a = hasseWittPrime p b := by
  refine ⟨isRatDiagCongruent_det_isSquare h, isRatDiagCongruent_posIndex_eq ha hb h, ?_⟩
  have ha_eq : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
  have hb_eq : b = ![b 0, b 1, b 2] := by ext i; fin_cases i <;> rfl
  have hex_c : ∃ c₁ c₂ : ℤ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      IsRatDiagCongruent a ![b 0, c₁, c₂] ∧
      ∀ p : ℕ, p.Prime → hasseWittPrime p a = hasseWittPrime p ![b 0, c₁, c₂] := by
    rcases h with ⟨P, _, hEq⟩
    have hrepr : (a 0 : ℚ) * (P 0 0) ^ 2 + (a 1 : ℚ) * (P 1 0) ^ 2 +
        (a 2 : ℚ) * (P 2 0) ^ 2 = (b 0 : ℚ) := by
      have hev := quadForm_congr_eval hEq ![1, 0, 0]
      simpa [Fin.sum_univ_three, Matrix.mulVec, dotProduct] using hev
    set s : ℚ := (a 0 : ℚ) * (P 0 0) ^ 2 + (a 1 : ℚ) * (P 1 0) ^ 2
    by_cases hs : s ≠ 0
    · set sint : ℤ := s.num * (s.den : ℤ)
      have hsden_ne : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
      have hsnum_ne : s.num ≠ 0 := by
        intro h0
        apply hs
        rw [← Rat.num_div_den s, h0]
        simp
      have hsint_ne : sint ≠ 0 := mul_ne_zero hsnum_ne (by exact_mod_cast s.den_nz)
      have hs_eq : (sint : ℚ) = (s.den : ℚ) ^ 2 * s := by
        simpa [sint, sq] using rat_num_mul_nat_cast s s.den
      set d₁ : ℤ := a 0 * a 1 * sint
      have hd₁_ne : d₁ ≠ 0 := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) hsint_ne
      have hbin1 : IsRatDiagCongruent ![a 0, a 1] ![sint, d₁] := by
        apply rat_binary_diag_of_repr
        · intro i; fin_cases i <;> exact ha _
        · intro i; fin_cases i
          · exact hsint_ne
          · exact hd₁_ne
        · refine ⟨((a 0 * a 1 * sint : ℤ) : ℚ), ?_⟩
          simp [diagDetProd, Fin.prod_univ_two, d₁]; ring
        · refine ⟨(s.den : ℚ) * P 0 0, (s.den : ℚ) * P 1 0, ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hs_eq]
          simp only [s]
          ring
      set d₂ : ℤ := sint * a 2 * b 0
      have hd₂_ne : d₂ ≠ 0 := mul_ne_zero (mul_ne_zero hsint_ne (ha 2)) (hb 0)
      have hbin2 : IsRatDiagCongruent ![sint, a 2] ![b 0, d₂] := by
        apply rat_binary_diag_of_repr
        · intro i; fin_cases i
          · exact hsint_ne
          · exact ha 2
        · intro i; fin_cases i
          · exact hb 0
          · exact hd₂_ne
        · refine ⟨((sint * a 2 * b 0 : ℤ) : ℚ), ?_⟩
          simp [diagDetProd, Fin.prod_univ_two, d₂]; ring
        · refine ⟨1 / (s.den : ℚ), P 2 0, ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hs_eq]
          have h1 : (s.den : ℚ) ^ 2 * s * (1 / (s.den : ℚ)) ^ 2 = s := by
            field_simp [hsden_ne]
          rw [h1]
          exact hrepr
      refine ⟨d₂, d₁, hd₂_ne, hd₁_ne, ?_, ?_⟩
      · rw [ha_eq]
        exact isRatDiagCongruent_trans (isRatDiagCongruent_fin3_lift_01 hbin1)
          (isRatDiagCongruent_trans (isRatDiagCongruent_fin3_swap12 sint d₁ (a 2))
            (isRatDiagCongruent_fin3_lift_01 hbin2))
      · intro p hp
        rw [ha_eq, hasseWittPrime_fin3_eq_of_01 hp (ha 0) (ha 1) hsint_ne hd₁_ne (ha 2) hbin1,
          hasseWittPrime_fin3_swap12 hp hd₁_ne (ha 2),
          hasseWittPrime_fin3_eq_of_01 hp hsint_ne (ha 2) (hb 0) hd₂_ne hd₁_ne hbin2]
    · push Not at hs
      by_cases hp00 : P 0 0 ≠ 0
      · set c : ℚ := (b 0 : ℚ) / (4 * (a 0 : ℚ) * (P 0 0) ^ 2)
        have ha0q : (a 0 : ℚ) ≠ 0 := by exact_mod_cast ha 0
        have h4 : 4 * (a 0 : ℚ) * (P 0 0) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) ha0q) (pow_ne_zero 2 hp00)
        set d₁ : ℤ := a 0 * a 1 * b 0
        have hd₁_ne : d₁ ≠ 0 := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (hb 0)
        have hbin : IsRatDiagCongruent ![a 0, a 1] ![b 0, d₁] := by
          apply rat_binary_diag_of_repr
          · intro i; fin_cases i <;> exact ha _
          · intro i; fin_cases i
            · exact hb 0
            · exact hd₁_ne
          · refine ⟨((a 0 * a 1 * b 0 : ℤ) : ℚ), ?_⟩
            simp [diagDetProd, Fin.prod_univ_two, d₁]; ring
          · refine ⟨P 0 0 * (1 + c), P 1 0 * (1 - c), ?_⟩
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have hcomb : (a 0 : ℚ) * (P 0 0 * (1 + c)) ^ 2 + (a 1 : ℚ) * (P 1 0 * (1 - c)) ^ 2 =
                (1 + c ^ 2) * s + 2 * c * ((a 0 : ℚ) * (P 0 0) ^ 2 - (a 1 : ℚ) * (P 1 0) ^ 2) := by
              simp only [s]; ring
            have hdiff : (a 0 : ℚ) * (P 0 0) ^ 2 - (a 1 : ℚ) * (P 1 0) ^ 2 =
                2 * (a 0 : ℚ) * (P 0 0) ^ 2 := by
              simp only [s] at hs; linear_combination -hs
            rw [hcomb, hs, mul_zero, zero_add, hdiff]
            simp only [c]
            field_simp [h4]
            ring
        refine ⟨d₁, a 2, hd₁_ne, ha 2, ?_, ?_⟩
        · rw [ha_eq]; exact isRatDiagCongruent_fin3_lift_01 hbin
        · intro p hp
          rw [ha_eq]
          exact hasseWittPrime_fin3_eq_of_01 hp (ha 0) (ha 1) (hb 0) hd₁_ne (ha 2) hbin
      · push Not at hp00
        have ha1q : (a 1 : ℚ) ≠ 0 := by exact_mod_cast ha 1
        have hp10 : P 1 0 = 0 := by
          have hs' : (a 1 : ℚ) * (P 1 0) ^ 2 = 0 := by
            simpa [s, hp00] using hs
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hs').resolve_left ha1q)
        have ha2_eq : (a 2 : ℚ) * (P 2 0) ^ 2 = (b 0 : ℚ) := by
          have hs0 : (a 0 : ℚ) * (P 0 0) ^ 2 + (a 1 : ℚ) * (P 1 0) ^ 2 = 0 := hs
          linarith
        have hp20_ne : P 2 0 ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide), mul_zero] at ha2_eq
          exact (by exact_mod_cast hb 0 : (b 0 : ℚ) ≠ 0) ha2_eq.symm
        have hbin_scale : IsRatDiagCongruent ![a 2, a 1] ![b 0, a 1] := by
          let S : Matrix (Fin 2) (Fin 2) ℚ := ![![P 2 0, 0], ![0, 1]]
          refine ⟨S, isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; simp [S, hp20_ne]), ?_⟩
          ext i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [S]
          linear_combination ha2_eq
        refine ⟨a 1, a 0, ha 1, ha 0, ?_, ?_⟩
        · rw [ha_eq]
          exact isRatDiagCongruent_trans (isRatDiagCongruent_fin3_swap02 (a 0) (a 1) (a 2))
            (isRatDiagCongruent_fin3_lift_01 hbin_scale)
        · intro p hp
          rw [ha_eq, hasseWittPrime_fin3_swap02 hp (ha 0) (ha 1) (ha 2)]
          exact hasseWittPrime_fin3_eq_of_01 hp (ha 2) (ha 1) (hb 0) (ha 1) (ha 0) hbin_scale
  rcases hex_c with ⟨c₁, c₂, hc₁, hc₂, h_ac, hhw_ac⟩
  have h_cb : IsRatDiagCongruent ![b 0, c₁, c₂] ![b 0, b 1, b 2] := by
    rw [← hb_eq]
    exact isRatDiagCongruent_trans (isRatDiagCongruent_symm h_ac) h
  have h_2d : IsRatDiagCongruent ![c₁, c₂] ![b 1, b 2] :=
    householder_cancel_fin3 (hb 0) h_cb
  intro p hp
  rw [hhw_ac p hp]
  conv_rhs => rw [hb_eq]
  rw [hasseWittPrime_fin3_swap02 hp (hb 0) hc₁ hc₂,
    hasseWittPrime_fin3_eq_of_01 hp hc₂ hc₁ (hb 2) (hb 1) (hb 0)
      (isRatDiagCongruent_trans (by
        let Sw : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![1, 0]]
        refine ⟨Sw, isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; simp [Sw]), ?_⟩
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [Sw])
      (isRatDiagCongruent_trans h_2d (by
        let Sw : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![1, 0]]
        refine ⟨Sw, isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; simp [Sw]), ?_⟩
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [Sw]))),
    hasseWittPrime_fin3_swap02 hp (hb 2) (hb 1) (hb 0)]

/-! #### Zero-Dirichlet Tate `K₂(ℚ) / 2` Injectivity -/

private def ratUnitToInt (x : ℚˣ) : ℤ := (x : ℚ).num * ((x : ℚ).den : ℤ)

private theorem ratUnitToInt_ne_zero (x : ℚˣ) : ratUnitToInt x ≠ 0 := by
  unfold ratUnitToInt
  have hnum : (x : ℚ).num ≠ 0 := by
    intro h0
    apply x.ne_zero
    rw [← Rat.num_div_den (x : ℚ), h0]
    simp
  exact mul_ne_zero hnum (by exact_mod_cast (x : ℚ).den_nz)

private theorem ratUnitToInt_cast (x : ℚˣ) :
    (ratUnitToInt x : ℚ) = ((x : ℚ).den : ℚ) ^ 2 * (x : ℚ) := by
  have hxd : ((x : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (x : ℚ).den_nz
  have hxm : ((x : ℚ).den : ℚ) * (x : ℚ) = ((x : ℚ).num : ℚ) := by
    calc
      ((x : ℚ).den : ℚ) * (x : ℚ) =
          ((x : ℚ).den : ℚ) * (((x : ℚ).num : ℚ) / ((x : ℚ).den : ℚ)) := by rw [Rat.num_div_den]
      _ = ((x : ℚ).num : ℚ) := mul_div_cancel₀ _ hxd
  calc
    (ratUnitToInt x : ℚ) = ((x : ℚ).den : ℚ) * ((x : ℚ).num : ℚ) := by
      simp only [ratUnitToInt]; push_cast; ring
    _ = ((x : ℚ).den : ℚ) * (((x : ℚ).den : ℚ) * (x : ℚ)) := by rw [hxm]
    _ = ((x : ℚ).den : ℚ) ^ 2 * (x : ℚ) := by ring

private theorem ratUnitToInt_mul_isSquare (x y : ℚˣ) :
    IsSquare ((ratUnitToInt (x * y) : ℚ) * ((ratUnitToInt x * ratUnitToInt y : ℤ) : ℚ)) := by
  refine ⟨((x * y : ℚˣ) : ℚ).den * ((x : ℚ).den * (y : ℚ).den) * (x : ℚ) * (y : ℚ), ?_⟩
  push_cast
  rw [ratUnitToInt_cast (x * y), ratUnitToInt_cast x, ratUnitToInt_cast y, Units.val_mul]
  ring

private def signToZMod2 (s : ℤ) : ZMod 2 := if s = 1 then 0 else 1

private theorem signToZMod2_mul {s₁ s₂ : ℤ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    signToZMod2 (s₁ * s₂) = signToZMod2 s₁ + signToZMod2 s₂ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

private def hilbertRatArchZ2 (p : ℚˣ × ℚˣ) : ZMod 2 :=
  signToZMod2 (hilbertSymArch (ratUnitToInt p.fst) (ratUnitToInt p.snd))

private def hilbertRatPrimeZ2 (q : ℕ) (p : ℚˣ × ℚˣ) : ZMod 2 :=
  signToZMod2 (hilbertSymPrime q (ratUnitToInt p.fst) (ratUnitToInt p.snd))

private noncomputable def steinbergRelSet : Set ((ℚˣ × ℚˣ) →₀ ZMod 2) :=
  {v | (∃ a b : ℚˣ, v = Finsupp.single (a, b) 1 + Finsupp.single (b, a) 1) ∨
    (∃ a₁ a₂ b : ℚˣ, v = Finsupp.single (a₁ * a₂, b) 1 + Finsupp.single (a₁, b) 1 +
      Finsupp.single (a₂, b) 1) ∨
    (∃ a : ℚˣ, v = Finsupp.single (a, -a) 1) ∨
    (∃ (a b : ℚˣ), (a : ℚ) + (b : ℚ) = 1 ∧ v = Finsupp.single (a, b) 1)}

private noncomputable abbrev steinbergRel : Submodule (ZMod 2) ((ℚˣ × ℚˣ) →₀ ZMod 2) :=
  Submodule.span (ZMod 2) steinbergRelSet

private abbrev SteinbergTwo : Type :=
  ((ℚˣ × ℚˣ) →₀ ZMod 2) ⧸ steinbergRel

private noncomputable def steinbergMk (a b : ℚˣ) : SteinbergTwo :=
  Submodule.Quotient.mk (Finsupp.single (a, b) 1)

private theorem steinbergMk_add_self (x : SteinbergTwo) : x + x = 0 := by
  have h2 : (2 : ZMod 2) • x = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_smul]
  simpa [two_smul] using h2

private theorem steinbergMk_symm (a b : ℚˣ) : steinbergMk a b = steinbergMk b a := by
  have hmem : Finsupp.single (a, b) (1 : ZMod 2) + Finsupp.single (b, a) 1 ∈ steinbergRel :=
    Submodule.subset_span (Or.inl ⟨a, b, rfl⟩)
  have hq : steinbergMk a b + steinbergMk b a = 0 := by
    rw [steinbergMk, steinbergMk, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact hmem
  calc
    steinbergMk a b = steinbergMk a b + (steinbergMk b a + steinbergMk b a) := by
      rw [steinbergMk_add_self, add_zero]
    _ = (steinbergMk a b + steinbergMk b a) + steinbergMk b a := by abel
    _ = steinbergMk b a := by rw [hq, zero_add]

private theorem steinbergMk_mul_left (a₁ a₂ b : ℚˣ) :
    steinbergMk (a₁ * a₂) b = steinbergMk a₁ b + steinbergMk a₂ b := by
  have hmem : Finsupp.single (a₁ * a₂, b) (1 : ZMod 2) + Finsupp.single (a₁, b) 1 +
      Finsupp.single (a₂, b) 1 ∈ steinbergRel :=
    Submodule.subset_span (Or.inr (Or.inl ⟨a₁, a₂, b, rfl⟩))
  have hq : steinbergMk (a₁ * a₂) b + steinbergMk a₁ b + steinbergMk a₂ b = 0 := by
    rw [steinbergMk, steinbergMk, steinbergMk, ← Submodule.Quotient.mk_add,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact hmem
  calc
    steinbergMk (a₁ * a₂) b =
        steinbergMk (a₁ * a₂) b + ((steinbergMk a₁ b + steinbergMk a₂ b) +
          (steinbergMk a₁ b + steinbergMk a₂ b)) := by
      rw [steinbergMk_add_self, add_zero]
    _ = (steinbergMk (a₁ * a₂) b + steinbergMk a₁ b + steinbergMk a₂ b) +
        (steinbergMk a₁ b + steinbergMk a₂ b) := by abel
    _ = steinbergMk a₁ b + steinbergMk a₂ b := by rw [hq, zero_add]

private theorem steinbergMk_mul_right (a b₁ b₂ : ℚˣ) :
    steinbergMk a (b₁ * b₂) = steinbergMk a b₁ + steinbergMk a b₂ := by
  rw [steinbergMk_symm, steinbergMk_mul_left, steinbergMk_symm b₁ a, steinbergMk_symm b₂ a]

private theorem steinbergMk_one_left (b : ℚˣ) : steinbergMk 1 b = 0 := by
  have h := steinbergMk_mul_left 1 1 b
  rw [one_mul, steinbergMk_add_self] at h
  exact h

private theorem steinbergMk_inv_left (a b : ℚˣ) : steinbergMk a⁻¹ b = steinbergMk a b := by
  have h := steinbergMk_mul_left a a⁻¹ b
  rw [mul_inv_cancel, steinbergMk_one_left] at h
  calc
    steinbergMk a⁻¹ b = (steinbergMk a b + steinbergMk a b) + steinbergMk a⁻¹ b := by
      rw [steinbergMk_add_self, zero_add]
    _ = steinbergMk a b + (steinbergMk a b + steinbergMk a⁻¹ b) := by abel
    _ = steinbergMk a b := by rw [← h, add_zero]

private theorem steinbergMk_inv_right (a b : ℚˣ) : steinbergMk a b⁻¹ = steinbergMk a b := by
  rw [steinbergMk_symm, steinbergMk_inv_left, steinbergMk_symm]

private theorem steinbergMk_neg_self (a : ℚˣ) : steinbergMk a (-a) = 0 := by
  rw [steinbergMk, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))

private theorem steinbergMk_add_eq_one {a b : ℚˣ} (h : (a : ℚ) + (b : ℚ) = 1) :
    steinbergMk a b = 0 := by
  rw [steinbergMk, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr (Or.inr (Or.inr ⟨a, b, h, rfl⟩)))

private theorem steinbergMk_self (a : ℚˣ) : steinbergMk a a = steinbergMk (-1) a := by
  have h := steinbergMk_neg_self a
  have hna : (-a : ℚˣ) = (-1 : ℚˣ) * a := by ext; simp
  rw [hna, steinbergMk_mul_right, steinbergMk_symm a (-1)] at h
  calc
    steinbergMk a a = (steinbergMk (-1) a + steinbergMk (-1) a) + steinbergMk a a := by
      rw [steinbergMk_add_self, zero_add]
    _ = steinbergMk (-1) a + (steinbergMk (-1) a + steinbergMk a a) := by abel
    _ = steinbergMk (-1) a := by rw [h, add_zero]

private noncomputable def steinbergHilbertArch : SteinbergTwo →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ steinbergRel (Finsupp.linearCombination (ZMod 2) hilbertRatArchZ2) <| by
    rw [Submodule.span_le]
    rintro v (⟨a, b, rfl⟩ | ⟨a₁, a₂, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
        one_smul, hilbertRatArchZ2]
      rw [(hilbertSymArch_laws (ratUnitToInt_ne_zero a) (ratUnitToInt_ne_zero a)
        (ratUnitToInt_ne_zero a) (ratUnitToInt_ne_zero b) (ratUnitToInt_ne_zero a)).right.left]
      have : ∀ z : ZMod 2, z + z = 0 := by decide
      exact this _
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
        one_smul, hilbertRatArchZ2]
      have hsq := (rat_square_mul_int_hilbertSym (ratUnitToInt_ne_zero (a₁ * a₂))
        (mul_ne_zero (ratUnitToInt_ne_zero a₁) (ratUnitToInt_ne_zero a₂))
        (ratUnitToInt_mul_isSquare a₁ a₂)).left (ratUnitToInt b) (ratUnitToInt_ne_zero b)
      rw [hsq, (hilbertSymArch_laws (ratUnitToInt_ne_zero a₁) (ratUnitToInt_ne_zero a₁)
        (ratUnitToInt_ne_zero a₂) (ratUnitToInt_ne_zero b)
        (ratUnitToInt_ne_zero a₁)).right.right.right.left,
        signToZMod2_mul
          (hilbertSymArch_laws (ratUnitToInt_ne_zero a₁) (ratUnitToInt_ne_zero a₁)
            (ratUnitToInt_ne_zero a₁) (ratUnitToInt_ne_zero b) (ratUnitToInt_ne_zero a₁)).left
          (hilbertSymArch_laws (ratUnitToInt_ne_zero a₂) (ratUnitToInt_ne_zero a₂)
            (ratUnitToInt_ne_zero a₂) (ratUnitToInt_ne_zero b) (ratUnitToInt_ne_zero a₂)).left]
      have : ∀ x y : ZMod 2, x + y + x + y = 0 := by decide
      exact this _ _
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single,
        one_smul, hilbertRatArchZ2]
      have hneg : ratUnitToInt (-a) = -ratUnitToInt a := by
        simp [ratUnitToInt, Units.val_neg]
      rw [hneg, (hilbertSymArch_laws (ratUnitToInt_ne_zero a) (ratUnitToInt_ne_zero a)
        (ratUnitToInt_ne_zero a) (ratUnitToInt_ne_zero a)
        (ratUnitToInt_ne_zero a)).right.right.right.right.left]
      decide
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single,
        one_smul, hilbertRatArchZ2]
      have hsol : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
          (ratUnitToInt a : ℚ) * x ^ 2 + (ratUnitToInt b : ℚ) * y ^ 2 = z ^ 2 := by
        refine ⟨1 / ((a : ℚ).den : ℚ), 1 / ((b : ℚ).den : ℚ), 1, Or.inr (Or.inr one_ne_zero), ?_⟩
        rw [ratUnitToInt_cast a, ratUnitToInt_cast b]
        have ha_d : ((a : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (a : ℚ).den_nz
        have hb_d : ((b : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (b : ℚ).den_nz
        have h1 : ((a : ℚ).den : ℚ) ^ 2 * (a : ℚ) * (1 / ((a : ℚ).den : ℚ)) ^ 2 = (a : ℚ) := by
          field_simp [ha_d]
        have h2 : ((b : ℚ).den : ℚ) ^ 2 * (b : ℚ) * (1 / ((b : ℚ).den : ℚ)) ^ 2 = (b : ℚ) := by
          field_simp [hb_d]
        rw [h1, h2, hab, one_pow]
      rw [(rat_conic_to_local (ratUnitToInt_ne_zero a) (ratUnitToInt_ne_zero b) hsol).left]
      decide

private noncomputable def steinbergHilbertPrime {q : ℕ} (hq : q.Prime) :
    SteinbergTwo →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ steinbergRel (Finsupp.linearCombination (ZMod 2) (hilbertRatPrimeZ2 q)) <| by
    rw [Submodule.span_le]
    rintro v (⟨a, b, rfl⟩ | ⟨a₁, a₂, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
        one_smul, hilbertRatPrimeZ2]
      rw [(hilbertSymPrime_symm_and_values hq (ratUnitToInt_ne_zero a)
        (ratUnitToInt_ne_zero b)).right.left]
      have : ∀ z : ZMod 2, z + z = 0 := by decide
      exact this _
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
        one_smul, hilbertRatPrimeZ2]
      have hsq := (rat_square_mul_int_hilbertSym (ratUnitToInt_ne_zero (a₁ * a₂))
        (mul_ne_zero (ratUnitToInt_ne_zero a₁) (ratUnitToInt_ne_zero a₂))
        (ratUnitToInt_mul_isSquare a₁ a₂)).right q hq (ratUnitToInt b) (ratUnitToInt_ne_zero b)
      rw [hsq, hilbertSymPrime_mul_left hq (ratUnitToInt_ne_zero a₁)
        (ratUnitToInt_ne_zero a₂) (ratUnitToInt_ne_zero b),
        signToZMod2_mul
          (hilbertSymPrime_symm_and_values hq (ratUnitToInt_ne_zero a₁)
            (ratUnitToInt_ne_zero b)).left
          (hilbertSymPrime_symm_and_values hq (ratUnitToInt_ne_zero a₂)
            (ratUnitToInt_ne_zero b)).left]
      have : ∀ x y : ZMod 2, x + y + x + y = 0 := by decide
      exact this _ _
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single,
        one_smul, hilbertRatPrimeZ2]
      have hneg : ratUnitToInt (-a) = -ratUnitToInt a := by
        simp [ratUnitToInt, Units.val_neg]
      rw [hneg, (hilbertSymPrime_steinberg hq (ratUnitToInt_ne_zero a)).left]
      decide
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single,
        one_smul, hilbertRatPrimeZ2]
      have hsol : ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
          (ratUnitToInt a : ℚ) * x ^ 2 + (ratUnitToInt b : ℚ) * y ^ 2 = z ^ 2 := by
        refine ⟨1 / ((a : ℚ).den : ℚ), 1 / ((b : ℚ).den : ℚ), 1, Or.inr (Or.inr one_ne_zero), ?_⟩
        rw [ratUnitToInt_cast a, ratUnitToInt_cast b]
        have ha_d : ((a : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (a : ℚ).den_nz
        have hb_d : ((b : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (b : ℚ).den_nz
        have h1 : ((a : ℚ).den : ℚ) ^ 2 * (a : ℚ) * (1 / ((a : ℚ).den : ℚ)) ^ 2 = (a : ℚ) := by
          field_simp [ha_d]
        have h2 : ((b : ℚ).den : ℚ) ^ 2 * (b : ℚ) * (1 / ((b : ℚ).den : ℚ)) ^ 2 = (b : ℚ) := by
          field_simp [hb_d]
        rw [h1, h2, hab, one_pow]
      rw [(rat_conic_to_local (ratUnitToInt_ne_zero a) (ratUnitToInt_ne_zero b) hsol).right q hq]
      decide

private def ratUnitOfInt {a : ℤ} (ha : a ≠ 0) : ℚˣ :=
  Units.mk0 (a : ℚ) (by exact_mod_cast ha)

private def ratUnitOfNatPos (n : ℕ) : ℚˣ :=
  if h : n = 0 then 1 else Units.mk0 (n : ℚ) (by exact_mod_cast h)

private theorem ratUnitOfNatPos_val {n : ℕ} (hn : n ≠ 0) :
    (ratUnitOfNatPos n : ℚ) = (n : ℚ) := by
  simp [ratUnitOfNatPos, dite_eq_right hn]

private theorem ratUnitOfNatPos_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ratUnitOfNatPos (m * n) = ratUnitOfNatPos m * ratUnitOfNatPos n := by
  ext
  rw [Units.val_mul, ratUnitOfNatPos_val (mul_ne_zero hm hn), ratUnitOfNatPos_val hm,
    ratUnitOfNatPos_val hn, Nat.cast_mul]

private def steinbergSpanSet (B : List (ℕ × ℕ)) : Set SteinbergTwo :=
  {v | v = steinbergMk (-1) (-1) ∨
    ∃ gp ∈ B, v = steinbergMk (ratUnitOfNatPos gp.fst) (ratUnitOfNatPos gp.snd)}

private theorem steinberg_nat_mem_span {N : ℕ} {L : Submodule (ZMod 2) SteinbergTwo} {y : ℚˣ}
    (hprime : ∀ p : ℕ, p.Prime → p ≤ N → steinbergMk (ratUnitOfNatPos p) y ∈ L) :
    ∀ n : ℕ, n ≠ 0 → n ≤ N → steinbergMk (ratUnitOfNatPos n) y ∈ L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hnN
    by_cases hn1 : n = 1
    · subst hn1
      have h1 : ratUnitOfNatPos 1 = 1 := by ext; simp [ratUnitOfNatPos]
      rw [h1, steinbergMk_one_left]; exact Submodule.zero_mem _
    · rcases nat_minFac_decomp hn hn1 with ⟨hp, hp_dvd, hm_eq, hm_lt, hm_ne⟩
      have hpN : n.minFac ≤ N := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd) hnN
      rw [hm_eq, ratUnitOfNatPos_mul hp.ne_zero hm_ne, steinbergMk_mul_left]
      exact Submodule.add_mem _ (hprime _ hp hpN)
        (ih (n / n.minFac) hm_lt hm_ne (le_trans (le_of_lt hm_lt) hnN))

private theorem tate_steinberg_span (N : ℕ) :
    ∃ B : List (ℕ × ℕ),
      (∀ gp ∈ B, gp.snd.Prime ∧ gp.snd ≠ 2 ∧ gp.snd ≤ N ∧ 1 ≤ gp.fst ∧ gp.fst < gp.snd ∧
        oddPrimeQuadSym gp.snd (gp.fst : ℤ) = -1) ∧
      B.Pairwise (fun a b => b.snd < a.snd) ∧
      ∀ x y : ℚˣ,
        (x = -1 ∨ ∃ p : ℕ, p.Prime ∧ p ≤ N ∧ x = ratUnitOfNatPos p) →
        (y = -1 ∨ ∃ q : ℕ, q.Prime ∧ q ≤ N ∧ y = ratUnitOfNatPos q) →
        steinbergMk x y ∈ Submodule.span (ZMod 2) (steinbergSpanSet B) := by
  induction N with
  | zero =>
    refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
    intro x y hx hy
    rcases hx with rfl | ⟨p, hp, hp0, _⟩
    · rcases hy with rfl | ⟨q, hq, hq0, _⟩
      · exact Submodule.subset_span (Or.inl rfl)
      · exact (Nat.not_lt_zero _ (lt_of_lt_of_le hq.pos hq0)).elim
    · exact (Nat.not_lt_zero _ (lt_of_lt_of_le hp.pos hp0)).elim
  | succ N ih =>
    rcases ih with ⟨B, hBprop, hBpair, hBmem⟩
    let Lprev : Submodule (ZMod 2) SteinbergTwo :=
      Submodule.span (ZMod 2) (steinbergSpanSet B)
    have hsplit_succ : ∀ z : ℚˣ,
        (z = -1 ∨ ∃ r : ℕ, r.Prime ∧ r ≤ N + 1 ∧ z = ratUnitOfNatPos r) →
        (z = -1 ∨ ∃ r : ℕ, r.Prime ∧ r ≤ N ∧ z = ratUnitOfNatPos r) ∨
          ((N + 1).Prime ∧ z = ratUnitOfNatPos (N + 1)) := by
      intro z hz
      rcases hz with rfl | ⟨r, hr, hrN, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · rcases eq_or_lt_of_le hrN with rfl | hlt
        · exact Or.inr ⟨hr, rfl⟩
        · exact Or.inl (Or.inr ⟨r, hr, Nat.lt_succ_iff.mp hlt, rfl⟩)
    by_cases hprime : (N + 1).Prime
    · by_cases hp2 : N + 1 = 2
      · refine ⟨B, fun gp hgp => by
            rcases hBprop gp hgp with ⟨h1, h2, h3, h4, h5, h6⟩
            exact ⟨h1, h2, Nat.le_succ_of_le h3, h4, h5, h6⟩, hBpair, ?_⟩
        have h_n1_2 : steinbergMk (-1) (ratUnitOfNatPos 2) = 0 := by
          apply steinbergMk_add_eq_one
          rw [Units.val_neg, Units.val_one, ratUnitOfNatPos_val (by decide)]
          norm_num
        have h_2_2 : steinbergMk (ratUnitOfNatPos 2) (ratUnitOfNatPos 2) = 0 := by
          rw [steinbergMk_self, h_n1_2]
        intro x y hx hy
        have hN_le1 : N ≤ 1 := by omega
        rcases hsplit_succ x hx with hx1 | ⟨_, rfl⟩ <;>
          rcases hsplit_succ y hy with hy1 | ⟨_, rfl⟩
        · exact hBmem x y hx1 hy1
        · rcases hx1 with rfl | ⟨p, hp, hpN, rfl⟩
          · rw [hp2, h_n1_2]; exact Submodule.zero_mem _
          · exact (by have := hp.two_le; omega : False).elim
        · rcases hy1 with rfl | ⟨q, hq, hqN, rfl⟩
          · rw [steinbergMk_symm, hp2, h_n1_2]; exact Submodule.zero_mem _
          · exact (by have := hq.two_le; omega : False).elim
        · rw [hp2, h_2_2]; exact Submodule.zero_mem _
      · set p := N + 1
        have : Fact p.Prime := ⟨hprime⟩
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        set g₀ : ℕ := ((g : ZMod p)).val
        have hg₀_pos : 1 ≤ g₀ := by
          have hne0 : (g : ZMod p) ≠ 0 := Units.ne_zero g
          have hval0 : g₀ ≠ 0 := fun h0 => hne0 (by
            have := ZMod.natCast_zmod_val (g : ZMod p)
            rw [show (g : ZMod p).val = 0 from h0, Nat.cast_zero] at this
            exact this.symm)
          omega
        have hg₀_lt : g₀ < p := ZMod.val_lt _
        have hg₀_nsq : oddPrimeQuadSym p (g₀ : ℤ) = -1 := by
          have hnd : ¬ (p : ℤ) ∣ (g₀ : ℤ) := by
            intro hd
            have hnat : p ∣ g₀ := Int.natCast_dvd.mp hd
            exact not_lt_of_ge (Nat.le_of_dvd (by omega) hnat) hg₀_lt
          rcases (oddPrimeQuadSym_spec hprime hp2 (g₀ : ℤ) 1).right hnd with ⟨hval, hiff⟩
          rcases hval with h1 | hm1
          · exfalso
            rcases hiff.mp h1 with ⟨r, hr⟩
            have hcast : ((g : ZMod p)) = (r : ZMod p) ^ 2 := by
              have hc := (ZMod.intCast_eq_intCast_iff (g₀ : ℤ) (r ^ 2) p).mpr hr
              simpa [g₀, ZMod.natCast_zmod_val] using hc
            have hpow : (g : ZMod p) ^ (p / 2) = 1 := by
              rw [hcast, ← pow_mul, mul_comm 2 (p / 2)]
              have hp_odd : 2 * (p / 2) = p - 1 := by
                rcases hprime.odd_of_ne_two hp2 with ⟨t, ht⟩; omega
              rw [mul_comm (p / 2) 2, hp_odd]
              have hr_ne : (r : ZMod p) ≠ 0 := by
                intro h0
                rw [h0, zero_pow (by decide)] at hcast
                exact Units.ne_zero g hcast
              exact ZMod.pow_card_sub_one_eq_one hr_ne
            have hpow_u : g ^ (p / 2) = 1 := Units.ext (by simpa using hpow)
            have hord_dvd : orderOf g ∣ p / 2 := orderOf_dvd_of_pow_eq_one hpow_u
            have hord_eq : orderOf g = Fintype.card (ZMod p)ˣ := by
              rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
            have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
              rw [ZMod.card_units_eq_totient, Nat.totient_prime hprime]
            rw [hord_eq, hcard] at hord_dvd
            have hle : p - 1 ≤ p / 2 := Nat.le_of_dvd (by have := hprime.two_le; omega) hord_dvd
            have := hprime.two_le
            omega
          · exact hm1
        let B' : List (ℕ × ℕ) := (g₀, p) :: B
        let Lcur : Submodule (ZMod 2) SteinbergTwo :=
          Submodule.span (ZMod 2) (steinbergSpanSet B')
        have hLprev_le : Lprev ≤ Lcur := by
          apply Submodule.span_mono
          rintro v (rfl | ⟨gp, hgp, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨gp, List.mem_cons_of_mem _ hgp, rfl⟩
        have hgp_mem : steinbergMk (ratUnitOfNatPos g₀) (ratUnitOfNatPos p) ∈ Lcur :=
          Submodule.subset_span (Or.inr ⟨(g₀, p), List.mem_cons_self, rfl⟩)
        have hnat_lt_Lprev : ∀ m : ℕ, 1 ≤ m → m < p →
            (∀ y : ℚˣ, (y = -1 ∨ ∃ q : ℕ, q.Prime ∧ q ≤ N ∧ y = ratUnitOfNatPos q) →
              steinbergMk (ratUnitOfNatPos m) y ∈ Lprev) := fun m hm1 hmp y hy =>
          steinberg_nat_mem_span (fun r hr hrN => hBmem _ _ (Or.inr ⟨r, hr, hrN, rfl⟩) hy)
            m (by omega) (by omega)
        have hboth_lt_Lprev : ∀ a b : ℕ, 1 ≤ a → a < p → 1 ≤ b → b < p →
            steinbergMk (ratUnitOfNatPos a) (ratUnitOfNatPos b) ∈ Lprev := by
          intro a b ha1 hap hb1 hbp
          rw [steinbergMk_symm]
          exact steinberg_nat_mem_span (N := N)
            (fun r hr hrN => by
              rw [steinbergMk_symm]
              exact hnat_lt_Lprev a ha1 hap (ratUnitOfNatPos r) (Or.inr ⟨r, hr, hrN, rfl⟩))
            b (by omega) (by omega)
        have htate_euclid : ∀ x y : ℕ, 1 ≤ x → x < p → 1 ≤ y → y < p →
            steinbergMk (ratUnitOfNatPos ((x * y) % p)) (ratUnitOfNatPos p) +
              steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
              steinbergMk (ratUnitOfNatPos y) (ratUnitOfNatPos p) ∈ Lprev := by
          intro x y hx1 hxp hy1 hyp
          set z := (x * y) % p
          set k := (x * y) / p
          have hxy_eq : x * y = p * k + z := (Nat.div_add_mod (x * y) p).symm
          have hz_pos : 1 ≤ z := by
            by_contra h0
            have hz0 : z = 0 := by omega
            have hpdvd : p ∣ x * y := Nat.dvd_of_mod_eq_zero hz0
            rcases hprime.dvd_mul.mp hpdvd with hpx | hpy
            · exact not_lt_of_ge (Nat.le_of_dvd (by omega) hpx) hxp
            · exact not_lt_of_ge (Nat.le_of_dvd (by omega) hpy) hyp
          have hz_lt : z < p := Nat.mod_lt _ hprime.pos
          by_cases hk0 : k = 0
          · rw [hk0, mul_zero, zero_add] at hxy_eq
            rw [← hxy_eq, ratUnitOfNatPos_mul (by omega) (by omega), steinbergMk_mul_left]
            have h0 : (steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                steinbergMk (ratUnitOfNatPos y) (ratUnitOfNatPos p)) +
                steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                steinbergMk (ratUnitOfNatPos y) (ratUnitOfNatPos p) = 0 := by
              have h1 := steinbergMk_add_self (steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p))
              have h2 := steinbergMk_add_self (steinbergMk (ratUnitOfNatPos y) (ratUnitOfNatPos p))
              calc
                _ = (steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                      steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p)) +
                    (steinbergMk (ratUnitOfNatPos y) (ratUnitOfNatPos p) +
                      steinbergMk (ratUnitOfNatPos y) (ratUnitOfNatPos p)) := by abel
                _ = 0 := by rw [h1, h2, add_zero]
            rw [h0]
            exact Submodule.zero_mem _
          · have hk_lt : k < p := by
              have hlt : x * y < p * p := Nat.mul_lt_mul'' hxp hyp
              have hpk : p * k < p * p := by omega
              exact Nat.lt_of_mul_lt_mul_left hpk
            set ux := ratUnitOfNatPos x
            set uy := ratUnitOfNatPos y
            set uz := ratUnitOfNatPos z
            set uk := ratUnitOfNatPos k
            set up := ratUnitOfNatPos p
            set r₁ : ℚˣ := ux * uy * (uk * up)⁻¹
            set r₂ : ℚˣ := (-1 : ℚˣ) * uz * (uk * up)⁻¹
            have hr12 : (r₁ : ℚ) + (r₂ : ℚ) = 1 := by
              simp only [r₁, r₂, ux, uy, uz, uk, up, Units.val_mul, Units.val_inv_eq_inv_val,
                Units.val_neg, Units.val_one, ratUnitOfNatPos_val (by omega : x ≠ 0),
                ratUnitOfNatPos_val (by omega : y ≠ 0), ratUnitOfNatPos_val (by omega : z ≠ 0),
                ratUnitOfNatPos_val hk0, ratUnitOfNatPos_val hprime.ne_zero]
              have hkp : (k : ℚ) * (p : ℚ) ≠ 0 :=
                mul_ne_zero (by exact_mod_cast hk0) (by exact_mod_cast hprime.ne_zero)
              have hxy_q : (x : ℚ) * (y : ℚ) - (z : ℚ) = (k : ℚ) * (p : ℚ) := by
                have hq : ((x * y : ℕ) : ℚ) = ((p * k + z : ℕ) : ℚ) := by exact_mod_cast hxy_eq
                push_cast at hq
                linarith
              calc
                (x : ℚ) * (y : ℚ) * ((k : ℚ) * (p : ℚ))⁻¹ +
                    -1 * (z : ℚ) * ((k : ℚ) * (p : ℚ))⁻¹ =
                  ((x : ℚ) * (y : ℚ) - (z : ℚ)) * ((k : ℚ) * (p : ℚ))⁻¹ := by ring
                _ = ((k : ℚ) * (p : ℚ)) * ((k : ℚ) * (p : ℚ))⁻¹ := by rw [hxy_q]
                _ = 1 := mul_inv_cancel₀ hkp
            have hst := steinbergMk_add_eq_one hr12
            have hexp :
                steinbergMk r₁ r₂ =
                  (steinbergMk uz up + steinbergMk ux up + steinbergMk uy up) +
                  (steinbergMk ux (-1) + steinbergMk uy (-1) + steinbergMk ux uz +
                    steinbergMk uy uz + steinbergMk ux uk + steinbergMk uy uk +
                    steinbergMk uk (-1) + steinbergMk uk uz + steinbergMk uk uk) := by
              simp only [r₁, r₂]
              rw [steinbergMk_mul_left, steinbergMk_mul_left, steinbergMk_inv_left,
                steinbergMk_mul_left, steinbergMk_mul_right, steinbergMk_mul_right,
                steinbergMk_inv_right, steinbergMk_mul_right,
                steinbergMk_mul_right, steinbergMk_mul_right, steinbergMk_inv_right,
                steinbergMk_mul_right, steinbergMk_mul_right, steinbergMk_mul_right,
                steinbergMk_inv_right, steinbergMk_mul_right,
                steinbergMk_mul_right, steinbergMk_mul_right, steinbergMk_inv_right,
                steinbergMk_mul_right]
              have hkp_cancel : steinbergMk uk up + steinbergMk up uk = 0 := by
                rw [steinbergMk_symm up uk]; exact steinbergMk_add_self _
              have hp_cancel : steinbergMk up (-1) + steinbergMk up up = 0 := by
                rw [steinbergMk_self up, steinbergMk_symm up (-1)]; exact steinbergMk_add_self _
              have hz_sym : steinbergMk up uz = steinbergMk uz up := steinbergMk_symm up uz
              rw [hz_sym]
              calc
                _ = (steinbergMk uz up + steinbergMk ux up + steinbergMk uy up) +
                    (steinbergMk ux (-1) + steinbergMk uy (-1) + steinbergMk ux uz +
                      steinbergMk uy uz + steinbergMk ux uk + steinbergMk uy uk +
                      steinbergMk uk (-1) + steinbergMk uk uz + steinbergMk uk uk) +
                    (steinbergMk uk up + steinbergMk up uk) +
                    (steinbergMk up (-1) + steinbergMk up up) := by abel
                _ = _ := by rw [hkp_cancel, hp_cancel, add_zero, add_zero]
            rw [hexp] at hst
            have hrem_mem :
                steinbergMk ux (-1) + steinbergMk uy (-1) + steinbergMk ux uz +
                  steinbergMk uy uz + steinbergMk ux uk + steinbergMk uy uk +
                  steinbergMk uk (-1) + steinbergMk uk uz + steinbergMk uk uk ∈ Lprev := by
              refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
              · exact hnat_lt_Lprev x hx1 hxp (-1) (Or.inl rfl)
              · exact hnat_lt_Lprev y hy1 hyp (-1) (Or.inl rfl)
              · exact hboth_lt_Lprev x z hx1 hxp hz_pos hz_lt
              · exact hboth_lt_Lprev y z hy1 hyp hz_pos hz_lt
              · exact hboth_lt_Lprev x k hx1 hxp (Nat.pos_of_ne_zero hk0) hk_lt
              · exact hboth_lt_Lprev y k hy1 hyp (Nat.pos_of_ne_zero hk0) hk_lt
              · exact hnat_lt_Lprev k (Nat.pos_of_ne_zero hk0) hk_lt (-1) (Or.inl rfl)
              · exact hboth_lt_Lprev k z (Nat.pos_of_ne_zero hk0) hk_lt hz_pos hz_lt
              · exact hboth_lt_Lprev k k (Nat.pos_of_ne_zero hk0) hk_lt
                  (Nat.pos_of_ne_zero hk0) hk_lt
            have hEq : steinbergMk uz up + steinbergMk ux up + steinbergMk uy up =
                steinbergMk ux (-1) + steinbergMk uy (-1) + steinbergMk ux uz +
                  steinbergMk uy uz + steinbergMk ux uk + steinbergMk uy uk +
                  steinbergMk uk (-1) + steinbergMk uk uz + steinbergMk uk uk := by
              set A := steinbergMk uz up + steinbergMk ux up + steinbergMk uy up
              set C := steinbergMk ux (-1) + steinbergMk uy (-1) + steinbergMk ux uz +
                  steinbergMk uy uz + steinbergMk ux uk + steinbergMk uy uk +
                  steinbergMk uk (-1) + steinbergMk uk uz + steinbergMk uk uk
              calc
                A = A + (C + C) := by rw [steinbergMk_add_self, add_zero]
                _ = (A + C) + C := by abel
                _ = C := by rw [hst, zero_add]
            simpa only [uz, ux, uy, up] using hEq ▸ hrem_mem
        have hpow_mem : ∀ e : ℕ,
            steinbergMk (ratUnitOfNatPos ((g ^ e : (ZMod p)ˣ) : ZMod p).val)
              (ratUnitOfNatPos p) ∈ Lcur := by
          intro e
          induction e with
          | zero =>
            have hv1 : ((1 : (ZMod p)ˣ) : ZMod p).val = 1 := by
              simp only [Units.val_one]
              exact ZMod.val_one p
            rw [pow_zero, hv1]
            have h1 : ratUnitOfNatPos 1 = 1 := by ext; simp [ratUnitOfNatPos]
            rw [h1, steinbergMk_one_left]
            exact Submodule.zero_mem _
          | succ e ihe =>
            set x := ((g ^ e : (ZMod p)ˣ) : ZMod p).val
            have hx_pos : 1 ≤ x := by
              have hne0 : ((g ^ e : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
              have hx0 : x ≠ 0 := fun h0 => hne0 (by
                have hnat := ZMod.natCast_zmod_val ((g ^ e : (ZMod p)ˣ) : ZMod p)
                rw [show ((g ^ e : (ZMod p)ˣ) : ZMod p).val = 0 from h0, Nat.cast_zero] at hnat
                exact hnat.symm)
              omega
            have hx_lt : x < p := ZMod.val_lt _
            have hval_succ : ((g ^ (e + 1) : (ZMod p)ˣ) : ZMod p).val = (x * g₀) % p := by
              rw [pow_succ, Units.val_mul, ZMod.val_mul]
            rw [hval_succ]
            have heuc := hLprev_le (htate_euclid x g₀ hx_pos hx_lt hg₀_pos hg₀_lt)
            have hsum_mem :
                (steinbergMk (ratUnitOfNatPos ((x * g₀) % p)) (ratUnitOfNatPos p) +
                  steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                  steinbergMk (ratUnitOfNatPos g₀) (ratUnitOfNatPos p)) +
                (steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                  steinbergMk (ratUnitOfNatPos g₀) (ratUnitOfNatPos p)) ∈ Lcur :=
              Submodule.add_mem _ heuc (Submodule.add_mem _ ihe hgp_mem)
            have hsimp :
                (steinbergMk (ratUnitOfNatPos ((x * g₀) % p)) (ratUnitOfNatPos p) +
                  steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                  steinbergMk (ratUnitOfNatPos g₀) (ratUnitOfNatPos p)) +
                (steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                  steinbergMk (ratUnitOfNatPos g₀) (ratUnitOfNatPos p)) =
                steinbergMk (ratUnitOfNatPos ((x * g₀) % p)) (ratUnitOfNatPos p) := by
              calc
                _ = steinbergMk (ratUnitOfNatPos ((x * g₀) % p)) (ratUnitOfNatPos p) +
                    (steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p) +
                      steinbergMk (ratUnitOfNatPos x) (ratUnitOfNatPos p)) +
                    (steinbergMk (ratUnitOfNatPos g₀) (ratUnitOfNatPos p) +
                      steinbergMk (ratUnitOfNatPos g₀) (ratUnitOfNatPos p)) := by abel
                _ = _ := by rw [steinbergMk_add_self, steinbergMk_add_self, add_zero, add_zero]
            rwa [hsimp] at hsum_mem
        have hall_lt_p : ∀ a : ℕ, 1 ≤ a → a < p →
            steinbergMk (ratUnitOfNatPos a) (ratUnitOfNatPos p) ∈ Lcur := by
          intro a ha1 hap
          have ha_ne : (a : ZMod p) ≠ 0 := by
            intro h0
            have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
            exact not_lt_of_ge (Nat.le_of_dvd (by omega) hd) hap
          set ua : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
          rcases hg ua with ⟨k, hk⟩
          have hk_nat : ∃ e : ℕ, g ^ e = ua := by
            have hord_pos : 0 < orderOf g := orderOf_pos g
            refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
            have hmod_nonneg : 0 ≤ k % (orderOf g : ℤ) :=
              Int.emod_nonneg k (by exact_mod_cast ne_of_gt hord_pos)
            have h1 : g ^ (k % (orderOf g : ℤ)) = g ^ k := zpow_mod_orderOf g k
            have h2 : g ^ ((k % (orderOf g : ℤ)).toNat : ℤ) = g ^ (k % (orderOf g : ℤ)) := by
              rw [Int.toNat_of_nonneg hmod_nonneg]
            dsimp only at hk
            rw [← zpow_natCast, h2, h1, hk]
          rcases hk_nat with ⟨e, he⟩
          have hval : ((g ^ e : (ZMod p)ˣ) : ZMod p).val = a := by
            rw [he]
            simpa [ua] using ZMod.val_natCast_of_lt hap
          rw [← hval]
          exact hpow_mem e
        have hpp_mem : steinbergMk (ratUnitOfNatPos p) (ratUnitOfNatPos p) ∈ Lcur := by
          have hp1_pos : 1 ≤ p - 1 := by have := hprime.two_le; omega
          have hp1_lt : p - 1 < p := by have := hprime.two_le; omega
          have hadd : (((ratUnitOfNatPos p)⁻¹ : ℚˣ) : ℚ) +
              ((ratUnitOfNatPos (p - 1) * (ratUnitOfNatPos p)⁻¹ : ℚˣ) : ℚ) = 1 := by
            simp only [Units.val_mul, Units.val_inv_eq_inv_val,
              ratUnitOfNatPos_val hprime.ne_zero, ratUnitOfNatPos_val (by omega : p - 1 ≠ 0)]
            have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
            have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
              rw [Nat.cast_sub (by have := hprime.two_le; omega), Nat.cast_one]
            rw [hsub]
            field_simp [hpq]
            ring
          have hst := steinbergMk_add_eq_one hadd
          rw [steinbergMk_inv_left, steinbergMk_mul_right, steinbergMk_inv_right] at hst
          have heq : steinbergMk (ratUnitOfNatPos p) (ratUnitOfNatPos p) =
              steinbergMk (ratUnitOfNatPos (p - 1)) (ratUnitOfNatPos p) := by
            rw [steinbergMk_symm (ratUnitOfNatPos p) (ratUnitOfNatPos (p - 1))] at hst
            calc
              steinbergMk (ratUnitOfNatPos p) (ratUnitOfNatPos p) =
                  (steinbergMk (ratUnitOfNatPos (p - 1)) (ratUnitOfNatPos p) +
                    steinbergMk (ratUnitOfNatPos (p - 1)) (ratUnitOfNatPos p)) +
                  steinbergMk (ratUnitOfNatPos p) (ratUnitOfNatPos p) := by
                rw [steinbergMk_add_self, zero_add]
              _ = steinbergMk (ratUnitOfNatPos (p - 1)) (ratUnitOfNatPos p) +
                  (steinbergMk (ratUnitOfNatPos (p - 1)) (ratUnitOfNatPos p) +
                    steinbergMk (ratUnitOfNatPos p) (ratUnitOfNatPos p)) := by abel
              _ = steinbergMk (ratUnitOfNatPos (p - 1)) (ratUnitOfNatPos p) := by rw [hst, add_zero]
          rw [heq]
          exact hall_lt_p (p - 1) hp1_pos hp1_lt
        have hn1p_mem : steinbergMk (-1) (ratUnitOfNatPos p) ∈ Lcur := by
          rw [← steinbergMk_self]; exact hpp_mem
        refine ⟨B', ?_, ?_, ?_⟩
        · intro gp hgp
          rcases List.mem_cons.mp hgp with rfl | hmem
          · exact ⟨hprime, hp2, le_rfl, hg₀_pos, hg₀_lt, hg₀_nsq⟩
          · rcases hBprop gp hmem with ⟨h1, h2, h3, h4, h5, h6⟩
            exact ⟨h1, h2, Nat.le_succ_of_le h3, h4, h5, h6⟩
        · refine List.pairwise_cons.mpr ⟨?_, hBpair⟩
          intro gp hgp
          rcases hBprop gp hgp with ⟨_, _, hle, _, _, _⟩
          omega
        · intro x y hx hy
          rcases hsplit_succ x hx with hx1 | ⟨_, rfl⟩ <;>
            rcases hsplit_succ y hy with hy1 | ⟨_, rfl⟩
          · exact hLprev_le (hBmem x y hx1 hy1)
          · rcases hx1 with rfl | ⟨r, hr, hrN, rfl⟩
            · exact hn1p_mem
            · exact hall_lt_p r hr.pos (by omega)
          · rw [steinbergMk_symm]
            rcases hy1 with rfl | ⟨r, hr, hrN, rfl⟩
            · exact hn1p_mem
            · exact hall_lt_p r hr.pos (by omega)
          · exact hpp_mem
    · refine ⟨B, fun gp hgp => by
          rcases hBprop gp hgp with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, Nat.le_succ_of_le h3, h4, h5, h6⟩, hBpair, ?_⟩
      intro x y hx hy
      rcases hsplit_succ x hx with hx' | ⟨hbad, _⟩
      · rcases hsplit_succ y hy with hy' | ⟨hbad, _⟩
        · exact hBmem x y hx' hy'
        · exact (hprime hbad).elim
      · exact (hprime hbad).elim

private theorem steinberg_int_mem_span {N : ℕ} {L : Submodule (ZMod 2) SteinbergTwo}
    (hgen : ∀ x y : ℚˣ,
      (x = -1 ∨ ∃ p : ℕ, p.Prime ∧ p ≤ N ∧ x = ratUnitOfNatPos p) →
      (y = -1 ∨ ∃ q : ℕ, q.Prime ∧ q ≤ N ∧ y = ratUnitOfNatPos q) →
      steinbergMk x y ∈ L)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (haN : a.natAbs ≤ N) (hbN : b.natAbs ≤ N) :
    steinbergMk (ratUnitOfInt ha) (ratUnitOfInt hb) ∈ L := by
  have hint_left : ∀ {x : ℤ} (hx : x ≠ 0) (y : ℚˣ), x.natAbs ≤ N →
      steinbergMk (-1) y ∈ L →
      (∀ p : ℕ, p.Prime → p ≤ N → steinbergMk (ratUnitOfNatPos p) y ∈ L) →
      steinbergMk (ratUnitOfInt hx) y ∈ L := by
    intro x hx y hxN hneg hp_mem
    have hnat := steinberg_nat_mem_span hp_mem x.natAbs (Int.natAbs_ne_zero.mpr hx) hxN
    by_cases hx0 : 0 ≤ x
    · have heq : ratUnitOfInt hx = ratUnitOfNatPos x.natAbs := by
        ext
        rw [ratUnitOfNatPos_val (Int.natAbs_ne_zero.mpr hx)]
        simp only [ratUnitOfInt, Units.val_mk0]
        have hx_nat : x = (x.natAbs : ℤ) := (Int.natAbs_of_nonneg hx0).symm
        rw [← Int.cast_natCast, ← hx_nat]
      rwa [heq]
    · have heq : ratUnitOfInt hx = (-1 : ℚˣ) * ratUnitOfNatPos x.natAbs := by
        ext
        rw [Units.val_mul, Units.val_neg, Units.val_one,
          ratUnitOfNatPos_val (Int.natAbs_ne_zero.mpr hx)]
        simp only [ratUnitOfInt, Units.val_mk0]
        have : x = -(x.natAbs : ℤ) := by omega
        have hq : (x : ℚ) = -((x.natAbs : ℕ) : ℚ) := by exact_mod_cast this
        linarith
      rw [heq, steinbergMk_mul_left]
      exact Submodule.add_mem _ hneg hnat
  have hintL : ∀ y : ℚˣ, (y = -1 ∨ ∃ q : ℕ, q.Prime ∧ q ≤ N ∧ y = ratUnitOfNatPos q) →
      steinbergMk (ratUnitOfInt ha) y ∈ L := fun y hy =>
    hint_left ha y haN (hgen (-1) y (Or.inl rfl) hy)
      (fun p hp hpN => hgen _ _ (Or.inr ⟨p, hp, hpN, rfl⟩) hy)
  rw [steinbergMk_symm]
  exact hint_left hb (ratUnitOfInt ha) hbN
    (by rw [steinbergMk_symm]; exact hintL (-1) (Or.inl rfl))
    (fun q hq hqN => by rw [steinbergMk_symm]; exact hintL _ (Or.inr ⟨q, hq, hqN, rfl⟩))

private theorem tate_steinberg_eq_of_hilbert {α β γ δ : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (harch : hilbertSymArch α β = hilbertSymArch γ δ)
    (hfin : ∀ p : ℕ, p.Prime → hilbertSymPrime p α β = hilbertSymPrime p γ δ) :
    steinbergMk (ratUnitOfInt hα) (ratUnitOfInt hβ) =
      steinbergMk (ratUnitOfInt hγ) (ratUnitOfInt hδ) := by
  set N := max (max α.natAbs β.natAbs) (max γ.natAbs δ.natAbs)
  rcases tate_steinberg_span N with ⟨B, hBprop, hBpair, hBmem⟩
  set u := steinbergMk (ratUnitOfInt hα) (ratUnitOfInt hβ) +
      steinbergMk (ratUnitOfInt hγ) (ratUnitOfInt hδ)
  have hu_mem : u ∈ Submodule.span (ZMod 2) (steinbergSpanSet B) :=
    Submodule.add_mem _
      (steinberg_int_mem_span hBmem hα hβ (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)))
      (steinberg_int_mem_span hBmem hγ hδ (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hratInt : ∀ {a : ℤ} (ha : a ≠ 0), ratUnitToInt (ratUnitOfInt ha) = a := by
    intro a ha
    simp [ratUnitToInt, ratUnitOfInt]
  have hu_arch : steinbergHilbertArch u = 0 := by
    simp only [u, map_add, steinbergHilbertArch, steinbergMk, Submodule.liftQ_apply,
      Finsupp.linearCombination_single, one_smul, hilbertRatArchZ2, hratInt, harch]
    have : ∀ z : ZMod 2, z + z = 0 := by decide
    exact this _
  have hu_prime : ∀ q : ℕ, (hq : q.Prime) → steinbergHilbertPrime hq u = 0 := by
    intro q hq
    simp only [u, map_add, steinbergHilbertPrime, steinbergMk, Submodule.liftQ_apply,
      Finsupp.linearCombination_single, one_smul, hilbertRatPrimeZ2, hratInt, hfin q hq]
    have : ∀ z : ZMod 2, z + z = 0 := by decide
    exact this _
  have hback : ∀ L : List (ℕ × ℕ),
      (∀ gp ∈ L, gp.snd.Prime ∧ gp.snd ≠ 2 ∧ 1 ≤ gp.fst ∧ gp.fst < gp.snd ∧
        oddPrimeQuadSym gp.snd (gp.fst : ℤ) = -1) →
      L.Pairwise (fun a b => b.snd < a.snd) →
      ∀ v : SteinbergTwo,
        v ∈ Submodule.span (ZMod 2) (steinbergSpanSet L) →
        steinbergHilbertArch v = 0 →
        (∀ q : ℕ, (hq : q.Prime) → steinbergHilbertPrime hq v = 0) →
        v = 0 := by
    intro L
    induction L with
    | nil =>
      intro _ _ v hv hv_arch _
      have hset : steinbergSpanSet [] = {steinbergMk (-1) (-1)} := by
        ext z; simp [steinbergSpanSet]
      rw [hset, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      have harch_n1 : steinbergHilbertArch (steinbergMk (-1) (-1)) = 1 := by
        simp only [steinbergHilbertArch, steinbergMk, Submodule.liftQ_apply,
          Finsupp.linearCombination_single, one_smul, hilbertRatArchZ2, ratUnitToInt]
        decide
      rw [map_smul, harch_n1, smul_eq_mul, mul_one] at hv_arch
      rw [hv_arch, zero_smul]
    | cons gp L' ihL =>
      intro hLprop hLpair v hv hv_arch hv_prime
      rcases hLprop gp List.mem_cons_self with ⟨hp, hp2, hg1, hglt, hnsq⟩
      have hspan_eq : steinbergSpanSet (gp :: L') =
          insert (steinbergMk (ratUnitOfNatPos gp.fst) (ratUnitOfNatPos gp.snd))
            (steinbergSpanSet L') := by
        ext z
        simp only [steinbergSpanSet, Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_cons]
        constructor
        · rintro (rfl | ⟨x, rfl | hx, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
        · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
          · exact Or.inr ⟨gp, Or.inl rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x, Or.inr hx, rfl⟩
      rw [hspan_eq, Submodule.mem_span_insert] at hv
      rcases hv with ⟨c, w, hw, rfl⟩
      have hratNat : ∀ {k : ℕ}, k ≠ 0 → ratUnitToInt (ratUnitOfNatPos k) = (k : ℤ) := by
        intro k hk
        unfold ratUnitToInt
        rw [ratUnitOfNatPos_val hk]
        simp
      have hzero_on_rest : ∀ z ∈ steinbergSpanSet L', steinbergHilbertPrime hp z = 0 := by
        rintro z (rfl | ⟨gp', hgp', rfl⟩)
        · simp only [steinbergHilbertPrime, steinbergMk, Submodule.liftQ_apply,
            Finsupp.linearCombination_single, one_smul, hilbertRatPrimeZ2]
          have h1 : ratUnitToInt (-1) = -1 := by decide
          rw [h1, (hilbertSymPrime_symm_and_values hp (by decide) (by decide)).right.right hp2
            (fun h => hp.ne_one (Nat.dvd_one.mp (by simpa using Int.natCast_dvd.mp h)))
            (fun h => hp.ne_one (Nat.dvd_one.mp (by simpa using Int.natCast_dvd.mp h)))]
          decide
        · rcases hLprop gp' (List.mem_cons_of_mem _ hgp') with ⟨_, _, hg'1, hg'lt, _⟩
          have hp'_lt : gp'.snd < gp.snd := (List.pairwise_cons.mp hLpair).left gp' hgp'
          simp only [steinbergHilbertPrime, steinbergMk, Submodule.liftQ_apply,
            Finsupp.linearCombination_single, one_smul, hilbertRatPrimeZ2,
            hratNat (by omega : gp'.fst ≠ 0), hratNat (by omega : gp'.snd ≠ 0)]
          rw [(hilbertSymPrime_symm_and_values hp (by omega) (by omega)).right.right hp2
            (fun h => not_lt_of_ge (Nat.le_of_dvd (by omega) (by simpa using Int.natCast_dvd.mp h))
              (lt_trans hg'lt hp'_lt))
            (fun h => not_lt_of_ge (Nat.le_of_dvd (by omega) (by simpa using Int.natCast_dvd.mp h))
              hp'_lt)]
          decide
      have hw_zero : steinbergHilbertPrime hp w = 0 := by
        have hker : Submodule.span (ZMod 2) (steinbergSpanSet L') ≤
            LinearMap.ker (steinbergHilbertPrime hp) := by
          rw [Submodule.span_le]
          exact hzero_on_rest
        exact hker hw
      have hdiag : steinbergHilbertPrime hp
          (steinbergMk (ratUnitOfNatPos gp.fst) (ratUnitOfNatPos gp.snd)) = 1 := by
        simp only [steinbergHilbertPrime, steinbergMk, Submodule.liftQ_apply,
          Finsupp.linearCombination_single, one_smul, hilbertRatPrimeZ2,
          hratNat (by omega : gp.fst ≠ 0), hratNat (by omega : gp.snd ≠ 0)]
        have hnd_g : ¬ (gp.snd : ℤ) ∣ (gp.fst : ℤ) := fun h =>
          not_lt_of_ge (Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp h)) hglt
        have hg_e0 := henselNatPrimeExp_eq_zero_of_not_dvd hnd_g
        have hp_e1 : henselNatPrimeExp gp.snd (gp.snd : ℤ).natAbs = 1 := by
          have h1 : ¬ (gp.snd : ℤ) ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd.mp h))
          simpa [mul_one] using (henselNatPrimeExp_mul_prime_of_not_dvd hp h1).left
        have hgf : henselIntPrimeFree gp.snd (gp.fst : ℤ) = (gp.fst : ℤ) := by
          simp [henselIntPrimeFree, show henselNatPrimeExp gp.snd gp.fst = 0 by simpa using hg_e0]
        unfold hilbertSymPrime
        dsimp only
        rw [ite_eq_right hp2, hg_e0, hp_e1, hgf]
        simp only [zero_mul, pow_zero, one_mul, pow_one, mul_one, hnsq]
        decide
      have hc0 : c = 0 := by
        have hv' := hv_prime gp.snd hp
        rw [map_add, map_smul, hdiag, hw_zero, add_zero, smul_eq_mul, mul_one] at hv'
        exact hv'
      rw [hc0, zero_smul, zero_add] at hv_arch hv_prime ⊢
      exact ihL (fun x hx => hLprop x (List.mem_cons_of_mem _ hx))
        (List.pairwise_cons.mp hLpair).right w hw hv_arch hv_prime
  have hu0 : u = 0 := hback B
    (fun gp hgp => by
      rcases hBprop gp hgp with ⟨h1, h2, _, h4, h5, h6⟩
      exact ⟨h1, h2, h4, h5, h6⟩)
    hBpair u hu_mem hu_arch hu_prime
  calc
    steinbergMk (ratUnitOfInt hα) (ratUnitOfInt hβ) =
        steinbergMk (ratUnitOfInt hα) (ratUnitOfInt hβ) +
          (steinbergMk (ratUnitOfInt hγ) (ratUnitOfInt hδ) +
            steinbergMk (ratUnitOfInt hγ) (ratUnitOfInt hδ)) := by
      rw [steinbergMk_add_self, add_zero]
    _ = u + steinbergMk (ratUnitOfInt hγ) (ratUnitOfInt hδ) := by simp only [u]; abel
    _ = steinbergMk (ratUnitOfInt hγ) (ratUnitOfInt hδ) := by rw [hu0, zero_add]

/-! #### Quaternion Brauer Map, Wedderburn Cancellation, & Ternary Hasse–Witt Sufficiency -/

open scoped TensorProduct

private abbrev QAlg (α β : ℚ) : Type := QuaternionAlgebra ℚ α 0 β

private def quatLinearEquiv (α β : ℚ) : QAlg α β ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv q := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private theorem finrank_qAlg (α β : ℚ) : Module.finrank ℚ (QAlg α β) = 4 := by
  rw [(quatLinearEquiv α β).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private instance instFiniteDimensionalQAlg (α β : ℚ) : FiniteDimensional ℚ (QAlg α β) :=
  (quatLinearEquiv α β).symm.finiteDimensional

private def matrixMapAlgEquiv {m : ℕ} {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] (e : A ≃ₐ[ℚ] B) :
    Matrix (Fin m) (Fin m) A ≃ₐ[ℚ] Matrix (Fin m) (Fin m) B where
  toFun M := Matrix.of fun i j => e (M i j)
  invFun M := Matrix.of fun i j => e.symm (M i j)
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' M N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
  map_add' M N := by ext i j; simp
  map_smul' r M := by ext i j; simp

private def matrixMatrixAlgEquiv {m n : ℕ} {A : Type*} [Ring A] [Algebra ℚ A] :
    Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) A) ≃ₐ[ℚ]
      Matrix (Fin (m * n)) (Fin (m * n)) A where
  toFun M := Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    M p.fst q.fst p.snd q.snd
  invFun N := Matrix.of fun i₁ j₁ => Matrix.of fun i₂ j₂ =>
    N (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))
  left_inv M := by
    ext i₁ j₁ i₂ j₂
    simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  right_inv N := by
    ext i j
    simp only [Matrix.of_apply]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_mul' M₁ M₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin m × Fin n =>
      M₁ (finProdFinEquiv.symm i).fst p.fst (finProdFinEquiv.symm i).snd p.snd *
        M₂ p.fst (finProdFinEquiv.symm j).fst p.snd (finProdFinEquiv.symm j).snd)
      (fun _ => rfl)).symm
  map_add' M₁ M₂ := by ext i j; rfl
  map_smul' r M := by ext i j; rfl

private noncomputable def matrixTensorAlgEquiv {m : ℕ} {A B : Type*} [Ring A] [Ring B]
    [Algebra ℚ A] [Algebra ℚ B] :
    (Matrix (Fin m) (Fin m) A) ⊗[ℚ] B ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (A ⊗[ℚ] B) := by
  let f : Matrix (Fin m) (Fin m) A →ₐ[ℚ] Matrix (Fin m) (Fin m) (A ⊗[ℚ] B) :=
    { toFun := fun M => Matrix.of fun i j => M i j ⊗ₜ[ℚ] (1 : B)
      map_one' := by
        ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [Algebra.TensorProduct.one_def]
        · simp [hij]
      map_mul' := fun M N => by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_apply, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by ext i j; simp
      map_add' := fun M N => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, TensorProduct.add_tmul]
      commutes' := fun r => by
        ext i j
        simp only [Matrix.of_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul',
            Algebra.TensorProduct.one_def]
        · simp [hij] }
  let g : B →ₐ[ℚ] Matrix (Fin m) (Fin m) (A ⊗[ℚ] B) :=
    { toFun := fun b => Matrix.diagonal (fun _ => (1 : A) ⊗ₜ[ℚ] b)
      map_one' := by
        ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij, Algebra.TensorProduct.one_def]
      map_mul' := fun b₁ b₂ => by
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul]
        by_cases hij : i = j
        · subst hij; simp [Algebra.TensorProduct.tmul_mul_tmul]
        · simp [hij]
      map_zero' := by ext i j; simp [Matrix.diagonal_apply]
      map_add' := fun b₁ b₂ => by
        ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]
        by_cases hij : i = j <;> simp [hij, TensorProduct.tmul_add]
      commutes' := fun r => by
        ext i j
        simp only [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
            Algebra.TensorProduct.one_def]
        · simp [hij] }
  have hcomm : ∀ M b, Commute (f M) (g b) := by
    intro M b
    change f M * g b = g b * f M
    ext i j
    simp only [Matrix.mul_apply, f, g, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let fwd : (Matrix (Fin m) (Fin m) A) ⊗[ℚ] B →ₐ[ℚ] Matrix (Fin m) (Fin m) (A ⊗[ℚ] B) :=
    Algebra.TensorProduct.lift f g hcomm
  let singleLin (i j : Fin m) : A →ₗ[ℚ] Matrix (Fin m) (Fin m) A :=
    { toFun := fun a => Matrix.single i j a
      map_add' := fun a₁ a₂ => by
        ext r c; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp
      map_smul' := fun r a => by
        ext r' c'; simp only [Matrix.smul_apply, Matrix.single_apply, RingHom.id_apply]
        split_ifs <;> simp }
  let inv : Matrix (Fin m) (Fin m) (A ⊗[ℚ] B) → (Matrix (Fin m) (Fin m) A) ⊗[ℚ] B :=
    fun N => ∑ i : Fin m, ∑ j : Fin m, TensorProduct.map (singleLin i j) LinearMap.id (N i j)
  have hleft : ∀ x, inv (fwd x) = x := by
    intro x
    refine TensorProduct.inductionOn x (fun M b => ?_) (fun x y ihx ihy => ?_)
    · simp only [inv, fwd, Algebra.TensorProduct.lift_tmul]
      have hentry : ∀ i j : Fin m, (f M * g b) i j = M i j ⊗ₜ[ℚ] b := by
        intro i j
        simp only [Matrix.mul_apply, f, g, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp only [hentry, TensorProduct.map_tmul, singleLin, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, ← TensorProduct.sum_tmul]
      congr 1
      ext r c
      simp only [Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ c)).elim
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi]
      · intro h; exact (h (Finset.mem_univ r)).elim
    · simp only [map_add, inv, Matrix.add_apply, Finset.sum_add_distrib] at ihx ihy ⊢
      rw [ihx, ihy]
  have hright : ∀ N, fwd (inv N) = N := by
    intro N
    ext r c
    simp only [inv, map_sum, Matrix.sum_apply]
    have hterm : ∀ i j : Fin m,
        fwd (TensorProduct.map (singleLin i j) LinearMap.id (N i j)) r c =
          if r = i ∧ c = j then N i j else 0 := by
      intro i j
      refine TensorProduct.inductionOn (N i j) (fun a b => ?_) (fun t₁ t₂ ih₁ ih₂ => ?_)
      · simp only [TensorProduct.map_tmul, singleLin, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, fwd, Algebra.TensorProduct.lift_tmul, Matrix.mul_apply, f, g,
          AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Matrix.single_apply]
        by_cases hri : r = i <;> by_cases hcj : c = j <;> simp [hri, hcj, eq_comm]
      · simp only [map_add, Matrix.add_apply, ih₁, ih₂]
        split_ifs <;> simp
    simp only [hterm]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ c)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm hi]
    · intro h; exact (h (Finset.mem_univ r)).elim
  exact { fwd with invFun := inv, left_inv := hleft, right_inv := hright }

private def quatSymmAlgEquiv (α β : ℚ) : QAlg α β ≃ₐ[ℚ] QAlg β α := by
  let b1 : QuaternionAlgebra.Basis (QAlg β α) α 0 β :=
    { i := ⟨0, 0, 1, 0⟩
      j := ⟨0, 1, 0, 0⟩
      k := ⟨0, 0, 0, -1⟩
      i_mul_i := by ext <;> simp
      j_mul_j := by ext <;> simp
      i_mul_j := by ext <;> simp
      j_mul_i := by ext <;> simp }
  let b2 : QuaternionAlgebra.Basis (QAlg α β) β 0 α :=
    { i := ⟨0, 0, 1, 0⟩
      j := ⟨0, 1, 0, 0⟩
      k := ⟨0, 0, 0, -1⟩
      i_mul_i := by ext <;> simp
      j_mul_j := by ext <;> simp
      i_mul_j := by ext <;> simp
      j_mul_i := by ext <;> simp }
  exact AlgEquiv.ofAlgHom b1.liftHom b2.liftHom
    (by apply QuaternionAlgebra.hom_ext; all_goals ext <;>
        simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, b1, b2])
    (by apply QuaternionAlgebra.hom_ext; all_goals ext <;>
        simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, b1, b2])

private def quatSplitAlgEquiv {α β u v : ℚ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (huv : α * u ^ 2 + β * v ^ 2 = 1) :
    QAlg α β ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ := by
  let I : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![α * u, α * β * v], ![v, -α * u]]
  let J : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![β * v, -α * β * u], ![-u, -β * v]]
  let K : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -α * β], ![1, 0]]
  let b : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) ℚ) α 0 β :=
    { i := I
      j := J
      k := K
      i_mul_i := by
        ext r c
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        fin_cases r <;> fin_cases c <;> simp [I]
        · linear_combination α * huv
        · ring
        · ring
        · linear_combination α * huv
      j_mul_j := by
        ext r c
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        fin_cases r <;> fin_cases c <;> simp [J]
        · linear_combination β * huv
        · ring
        · ring
        · linear_combination β * huv
      i_mul_j := by
        ext r c
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases r <;> fin_cases c <;> simp [I, J, K]
        · ring
        · linear_combination -α * β * huv
        · linear_combination huv
        · ring
      j_mul_i := by
        ext r c
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        fin_cases r <;> fin_cases c <;> simp [I, J, K]
        · ring
        · linear_combination α * β * huv
        · linear_combination -huv
        · ring }
  let inv : Matrix (Fin 2) (Fin 2) ℚ → QAlg α β := fun M =>
    ⟨(M 0 0 + M 1 1) / 2,
      u * (M 0 0 - M 1 1) / 2 + β * v * (M 1 0 + M 0 1 / (α * β)) / 2,
      v * (M 0 0 - M 1 1) / 2 - α * u * (M 1 0 + M 0 1 / (α * β)) / 2,
      (M 1 0 - M 0 1 / (α * β)) / 2⟩
  have hval : ∀ q, b.liftHom q = q.re • (1 : Matrix (Fin 2) (Fin 2) ℚ) +
      q.imI • I + q.imJ • J + q.imK • K := fun q => by
    simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, b,
      Algebra.algebraMap_eq_smul_one]
  have hentries : ∀ q,
      (b.liftHom q) 0 0 = q.re + q.imI * (α * u) + q.imJ * (β * v) ∧
      (b.liftHom q) 0 1 = q.imI * (α * β * v) - q.imJ * (α * β * u) - q.imK * (α * β) ∧
      (b.liftHom q) 1 0 = q.imI * v - q.imJ * u + q.imK ∧
      (b.liftHom q) 1 1 = q.re - q.imI * (α * u) - q.imJ * (β * v) := by
    intro q
    rw [hval]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [I, J, K, Matrix.add_apply, Matrix.smul_apply] <;> ring
  refine { b.liftHom with invFun := inv, left_inv := ?_, right_inv := ?_ }
  · intro q
    have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
    rcases hentries q with ⟨h00, h01, h10, h11⟩
    change inv (b.liftHom q) = q
    ext
    · simp only [inv, h00, h11]; ring
    · simp only [inv, h00, h01, h10, h11]
      have h : u * (q.re + q.imI * (α * u) + q.imJ * (β * v) -
            (q.re - q.imI * (α * u) - q.imJ * (β * v))) / 2 +
          β * v * (q.imI * v - q.imJ * u + q.imK +
            (q.imI * (α * β * v) - q.imJ * (α * β * u) - q.imK * (α * β)) / (α * β)) / 2 =
          q.imI * (α * u ^ 2 + β * v ^ 2) := by field_simp [hαβ]; ring
      rw [h, huv, mul_one]
    · simp only [inv, h00, h01, h10, h11]
      have h : v * (q.re + q.imI * (α * u) + q.imJ * (β * v) -
            (q.re - q.imI * (α * u) - q.imJ * (β * v))) / 2 -
          α * u * (q.imI * v - q.imJ * u + q.imK +
            (q.imI * (α * β * v) - q.imJ * (α * β * u) - q.imK * (α * β)) / (α * β)) / 2 =
          q.imJ * (α * u ^ 2 + β * v ^ 2) := by field_simp [hαβ]; ring
      rw [h, huv, mul_one]
    · simp only [inv, h01, h10]; field_simp [hαβ]; ring
  · intro M
    have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
    rcases hentries (inv M) with ⟨h00, h01, h10, h11⟩
    change b.liftHom (inv M) = M
    ext r c
    fin_cases r <;> fin_cases c
    · change (b.liftHom (inv M)) 0 0 = M 0 0
      rw [h00]; simp only [inv]
      have h : (M 0 0 + M 1 1) / 2 +
          (u * (M 0 0 - M 1 1) / 2 + β * v * (M 1 0 + M 0 1 / (α * β)) / 2) * (α * u) +
          (v * (M 0 0 - M 1 1) / 2 - α * u * (M 1 0 + M 0 1 / (α * β)) / 2) * (β * v) =
          (M 0 0 + M 1 1) / 2 + (M 0 0 - M 1 1) / 2 * (α * u ^ 2 + β * v ^ 2) := by
        field_simp [hαβ]; ring
      rw [h, huv]; ring
    · change (b.liftHom (inv M)) 0 1 = M 0 1
      rw [h01]; simp only [inv]
      have h : (u * (M 0 0 - M 1 1) / 2 + β * v * (M 1 0 + M 0 1 / (α * β)) / 2) * (α * β * v) -
          (v * (M 0 0 - M 1 1) / 2 - α * u * (M 1 0 + M 0 1 / (α * β)) / 2) * (α * β * u) -
          (M 1 0 - M 0 1 / (α * β)) / 2 * (α * β) =
          (M 0 1 + M 1 0 * (α * β)) / 2 * (α * u ^ 2 + β * v ^ 2) +
            (M 0 1 - M 1 0 * (α * β)) / 2 := by
        field_simp [hαβ]; ring
      rw [h, huv]; ring
    · change (b.liftHom (inv M)) 1 0 = M 1 0
      rw [h10]; simp only [inv]
      have h : (u * (M 0 0 - M 1 1) / 2 + β * v * (M 1 0 + M 0 1 / (α * β)) / 2) * v -
          (v * (M 0 0 - M 1 1) / 2 - α * u * (M 1 0 + M 0 1 / (α * β)) / 2) * u +
          (M 1 0 - M 0 1 / (α * β)) / 2 =
          (M 1 0 + M 0 1 / (α * β)) / 2 * (α * u ^ 2 + β * v ^ 2) +
            (M 1 0 - M 0 1 / (α * β)) / 2 := by
        field_simp [hαβ]; ring
      rw [h, huv]; ring
    · change (b.liftHom (inv M)) 1 1 = M 1 1
      rw [h11]; simp only [inv]
      have h : (M 0 0 + M 1 1) / 2 -
          (u * (M 0 0 - M 1 1) / 2 + β * v * (M 1 0 + M 0 1 / (α * β)) / 2) * (α * u) -
          (v * (M 0 0 - M 1 1) / 2 - α * u * (M 1 0 + M 0 1 / (α * β)) / 2) * (β * v) =
          (M 0 0 + M 1 1) / 2 - (M 0 0 - M 1 1) / 2 * (α * u ^ 2 + β * v ^ 2) := by
        field_simp [hαβ]; ring
      rw [h, huv]; ring

private def quatBimulBasis1 {α₁ α₂ β : ℚ} (hα₂ : α₂ ≠ 0) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β)) α₁ 0 β :=
  let I₃ : QAlg (α₁ * α₂) β := ⟨0, 1, 0, 0⟩
  let J₃ : QAlg (α₁ * α₂) β := ⟨0, 0, 1, 0⟩
  let K₃ : QAlg (α₁ * α₂) β := ⟨0, 0, 0, 1⟩
  let mI : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) := Matrix.of ![![0, α₂⁻¹ • I₃], ![I₃, 0]]
  let mJ : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) := Matrix.of ![![J₃, 0], ![0, J₃]]
  let mK : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) := Matrix.of ![![0, α₂⁻¹ • K₃], ![K₃, 0]]
  { i := mI
    j := mJ
    k := mK
    i_mul_i := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, mI, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add, smul_zero]
      all_goals (ext <;> simp [I₃, hα₂])
    j_mul_j := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, mJ,
        Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add]
      all_goals (ext <;> simp [J₃])
    i_mul_j := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mI, mJ, mK, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add]
      all_goals (ext <;> simp [I₃, J₃, K₃])
    j_mul_i := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, mI, mJ,
        mK, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add, zero_smul, zero_sub]
      all_goals (ext <;> simp [I₃, J₃, K₃]) }

private def quatBimulBasis2 (α₁ α₂ β : ℚ) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β)) α₂ 0 β :=
  let J₃ : QAlg (α₁ * α₂) β := ⟨0, 0, 1, 0⟩
  let mI : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) := Matrix.of ![![0, 1], ![α₂ • 1, 0]]
  let mJ : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) := Matrix.of ![![J₃, 0], ![0, -J₃]]
  let mK : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) := Matrix.of ![![0, -J₃], ![α₂ • J₃, 0]]
  { i := mI
    j := mJ
    k := mK
    i_mul_i := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, mI, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add, smul_zero]
      all_goals (ext <;> simp)
    j_mul_j := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, mJ,
        Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add]
      all_goals (ext <;> simp [J₃])
    i_mul_j := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mI, mJ, mK, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add]
      all_goals (ext <;> simp [J₃])
    j_mul_i := by
      funext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, mI, mJ,
        mK, Matrix.of_apply]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, mul_zero, add_zero, zero_add, zero_smul, zero_sub]
      all_goals (ext <;> simp [J₃]) }

private theorem quatBimul_comm {α₁ α₂ β : ℚ} (hα₂ : α₂ ≠ 0) (q₁ : QAlg α₁ β) (q₂ : QAlg α₂ β) :
    Commute ((quatBimulBasis1 (α₁ := α₁) (β := β) hα₂).liftHom q₁)
      ((quatBimulBasis2 α₁ α₂ β).liftHom q₂) := by
  let b₁ := quatBimulBasis1 (α₁ := α₁) (β := β) hα₂
  let b₂ := quatBimulBasis2 α₁ α₂ β
  have hcomm_gen : Commute b₁.i b₂.i ∧ Commute b₁.i b₂.j ∧
      Commute b₁.j b₂.i ∧ Commute b₁.j b₂.j := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change _ * _ = _ * _
        funext r c; simp only [Matrix.mul_apply, Fin.sum_univ_two, b₁, b₂, quatBimulBasis1,
          quatBimulBasis2, Matrix.of_apply]
        fin_cases r <;> fin_cases c <;>
          simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_mul, mul_zero, add_zero, zero_add] <;>
          (ext <;> simp [hα₂])
  rcases hcomm_gen with ⟨hcomm_ii, hcomm_ij, hcomm_ji, hcomm_jj⟩
  have hcomm_ki : Commute b₁.k b₂.i := by rw [← b₁.i_mul_j]; exact hcomm_ii.mul_left hcomm_ji
  have hcomm_kj : Commute b₁.k b₂.j := by rw [← b₁.i_mul_j]; exact hcomm_ij.mul_left hcomm_jj
  have hcomm_ik : Commute b₁.i b₂.k := by rw [← b₂.i_mul_j]; exact hcomm_ii.mul_right hcomm_ij
  have hcomm_jk : Commute b₁.j b₂.k := by rw [← b₂.i_mul_j]; exact hcomm_ji.mul_right hcomm_jj
  have hcomm_kk : Commute b₁.k b₂.k := by rw [← b₂.i_mul_j]; exact hcomm_ki.mul_right hcomm_kj
  have hq₁ : b₁.liftHom q₁ = q₁.re • (1 : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β)) +
      q₁.imI • b₁.i + q₁.imJ • b₁.j + q₁.imK • b₁.k := by
    simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift,
      Algebra.algebraMap_eq_smul_one]
  have hq₂ : b₂.liftHom q₂ = q₂.re • (1 : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β)) +
      q₂.imI • b₂.i + q₂.imJ • b₂.j + q₂.imK • b₂.k := by
    simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift,
      Algebra.algebraMap_eq_smul_one]
  change Commute (b₁.liftHom q₁) (b₂.liftHom q₂)
  rw [hq₁, hq₂]
  have hcommR : ∀ x : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β),
      Commute x b₂.i → Commute x b₂.j → Commute x b₂.k →
      Commute x (q₂.re • 1 + q₂.imI • b₂.i + q₂.imJ • b₂.j + q₂.imK • b₂.k) := fun x hi hj hk =>
    ((((Commute.one_right x).smul_right q₂.re).add_right (hi.smul_right q₂.imI)).add_right
      (hj.smul_right q₂.imJ)).add_right (hk.smul_right q₂.imK)
  exact ((((hcommR 1 (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)).smul_left
      q₁.re).add_left ((hcommR b₁.i hcomm_ii hcomm_ij hcomm_ik).smul_left q₁.imI)).add_left
    ((hcommR b₁.j hcomm_ji hcomm_jj hcomm_jk).smul_left q₁.imJ)).add_left
    ((hcommR b₁.k hcomm_ki hcomm_kj hcomm_kk).smul_left q₁.imK)

private noncomputable def quatBimulHom {α₁ α₂ β : ℚ} (hα₂ : α₂ ≠ 0) :
    QAlg α₁ β ⊗[ℚ] QAlg α₂ β →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) :=
  Algebra.TensorProduct.lift (quatBimulBasis1 (α₁ := α₁) (β := β) hα₂).liftHom
    (quatBimulBasis2 α₁ α₂ β).liftHom (quatBimul_comm hα₂)

private theorem quatBimulHom_surjective {α₁ α₂ β : ℚ} (hα₂ : α₂ ≠ 0) (hβ : β ≠ 0) :
    Function.Surjective (quatBimulHom (α₁ := α₁) (β := β) hα₂) := by
  let F := quatBimulHom (α₁ := α₁) (β := β) hα₂
  let b₁ := quatBimulBasis1 (α₁ := α₁) (β := β) hα₂
  let b₂ := quatBimulBasis2 α₁ α₂ β
  let I₁ : QAlg α₁ β := ⟨0, 1, 0, 0⟩
  let J₁ : QAlg α₁ β := ⟨0, 0, 1, 0⟩
  let K₁ : QAlg α₁ β := ⟨0, 0, 0, 1⟩
  let I₂ : QAlg α₂ β := ⟨0, 1, 0, 0⟩
  let J₂ : QAlg α₂ β := ⟨0, 0, 1, 0⟩
  let I₃ : QAlg (α₁ * α₂) β := ⟨0, 1, 0, 0⟩
  let J₃ : QAlg (α₁ * α₂) β := ⟨0, 0, 1, 0⟩
  let U : QAlg α₁ β ⊗[ℚ] QAlg α₂ β := β⁻¹ • (J₁ ⊗ₜ[ℚ] J₂)
  let V : QAlg α₁ β ⊗[ℚ] QAlg α₂ β := (1 : QAlg α₁ β) ⊗ₜ[ℚ] I₂
  let E₀₀ : QAlg α₁ β ⊗[ℚ] QAlg α₂ β := (2⁻¹ : ℚ) • (1 + U)
  let E₁₁ : QAlg α₁ β ⊗[ℚ] QAlg α₂ β := (2⁻¹ : ℚ) • (1 - U)
  let E₀₁ : QAlg α₁ β ⊗[ℚ] QAlg α₂ β := E₀₀ * V
  let E₁₀ : QAlg α₁ β ⊗[ℚ] QAlg α₂ β := α₂⁻¹ • (V * E₀₀)
  let b₃ : QuaternionAlgebra.Basis (QAlg α₁ β ⊗[ℚ] QAlg α₂ β) (α₁ * α₂) 0 β :=
    { i := I₁ ⊗ₜ[ℚ] I₂
      j := J₁ ⊗ₜ[ℚ] (1 : QAlg α₂ β)
      k := K₁ ⊗ₜ[ℚ] I₂
      i_mul_i := by
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        have h1 : I₁ * I₁ = α₁ • (1 : QAlg α₁ β) := by ext <;> simp [I₁]
        have h2 : I₂ * I₂ = α₂ • (1 : QAlg α₂ β) := by ext <;> simp [I₂]
        rw [h1, h2, ← TensorProduct.smul_tmul, smul_smul, mul_comm α₂ α₁,
          ← TensorProduct.smul_tmul', Algebra.TensorProduct.one_def, zero_smul, add_zero]
      j_mul_j := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have h1 : J₁ * J₁ = β • (1 : QAlg α₁ β) := by ext <;> simp [J₁]
        rw [h1, ← TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]
      i_mul_j := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have h1 : I₁ * J₁ = K₁ := by ext <;> simp [I₁, J₁, K₁]
        rw [h1]
      j_mul_i := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, zero_smul, zero_sub]
        have h1 : J₁ * I₁ = -K₁ := by ext <;> simp [I₁, J₁, K₁]
        rw [h1, TensorProduct.neg_tmul] }
  have hF_tmul : ∀ q₁ q₂, F (q₁ ⊗ₜ[ℚ] q₂) = b₁.liftHom q₁ * b₂.liftHom q₂ := fun q₁ q₂ =>
    Algebra.TensorProduct.lift_tmul b₁.liftHom b₂.liftHom (quatBimul_comm hα₂) q₁ q₂
  have hb₁_I : b₁.liftHom I₁ = b₁.i := by
    change b₁.lift I₁ = _; simp [QuaternionAlgebra.Basis.lift, I₁]
  have hb₁_J : b₁.liftHom J₁ = b₁.j := by
    change b₁.lift J₁ = _; simp [QuaternionAlgebra.Basis.lift, J₁]
  have hb₂_I : b₂.liftHom I₂ = b₂.i := by
    change b₂.lift I₂ = _; simp [QuaternionAlgebra.Basis.lift, I₂]
  have hb₂_J : b₂.liftHom J₂ = b₂.j := by
    change b₂.lift J₂ = _; simp [QuaternionAlgebra.Basis.lift, J₂]
  have hF_b₃ : ∀ q : QAlg (α₁ * α₂) β, F (b₃.liftHom q) = Matrix.diagonal (fun _ => q) := by
    let diagHom : QAlg (α₁ * α₂) β →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) :=
      { toFun := fun q => Matrix.diagonal (fun _ => q)
        map_one' := by funext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]
        map_mul' := fun x y => by
          funext r c
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul]
          by_cases hrc : r = c <;> simp [hrc]
        map_zero' := by funext r c; simp [Matrix.diagonal_apply]
        map_add' := fun x y => by
          funext r c; simp only [Matrix.add_apply, Matrix.diagonal_apply]
          by_cases hrc : r = c <;> simp [hrc]
        commutes' := fun r => by
          funext i j
          simp only [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
          by_cases hij : i = j <;> simp [hij] }
    have heq : F.comp b₃.liftHom = diagHom := by
      apply QuaternionAlgebra.hom_ext
      · have h1 : F (b₃.liftHom I₃) = b₁.i * b₂.i := by
          have hb3i : b₃.liftHom I₃ = I₁ ⊗ₜ[ℚ] I₂ := by
            change b₃.lift I₃ = _; simp [QuaternionAlgebra.Basis.lift, b₃, I₃]
          rw [hb3i, hF_tmul, hb₁_I, hb₂_I]
        change F (b₃.liftHom I₃) = Matrix.diagonal (fun _ => I₃)
        rw [h1]
        funext r c
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, b₁, b₂,
          quatBimulBasis1, quatBimulBasis2, Matrix.of_apply]
        fin_cases r <;> fin_cases c <;>
          simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_mul, mul_zero, add_zero, zero_add]
        all_goals (ext <;> simp [I₃, hα₂])
      · have h1 : F (b₃.liftHom J₃) = b₁.j := by
          have hb3j : b₃.liftHom J₃ = J₁ ⊗ₜ[ℚ] 1 := by
            change b₃.lift J₃ = _; simp [QuaternionAlgebra.Basis.lift, b₃, J₃]
          rw [hb3j, hF_tmul, hb₁_J, map_one, mul_one]
        change F (b₃.liftHom J₃) = Matrix.diagonal (fun _ => J₃)
        rw [h1]
        funext r c
        simp only [Matrix.diagonal_apply, b₁, quatBimulBasis1, Matrix.of_apply]
        fin_cases r <;> fin_cases c <;>
          simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one]
        all_goals (ext <;> simp [J₃])
    intro q
    exact AlgHom.congr_fun heq q
  have hFU : F U = Matrix.of ![![1, 0], ![0, -1]] := by
    have h1 : F U = β⁻¹ • (b₁.j * b₂.j) := by rw [map_smul, hF_tmul, hb₁_J, hb₂_J]
    rw [h1]
    funext r c
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, b₁, b₂, quatBimulBasis1,
      quatBimulBasis2, Matrix.of_apply]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, mul_zero, add_zero, zero_add, smul_zero]
    all_goals (ext <;> simp [hβ])
  have hFV : F V = Matrix.of ![![0, 1], ![α₂ • 1, 0]] := by
    have h1 : F V = b₂.i := by rw [hF_tmul, map_one, one_mul, hb₂_I]
    rw [h1]; rfl
  have hFE00 : F E₀₀ = Matrix.of ![![1, 0], ![0, 0]] := by
    simp only [E₀₀, map_smul, map_add, map_one, hFU]
    have h2 : (2 : ℚ)⁻¹ + 2⁻¹ = 1 := by norm_num
    funext r c
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one]
    · ext <;> simp [h2]
    · ext <;> simp
    · ext <;> simp
    · ext <;> simp
  have hFE11 : F E₁₁ = Matrix.of ![![0, 0], ![0, 1]] := by
    simp only [E₁₁, map_smul, map_sub, map_one, hFU]
    have h2 : (2 : ℚ)⁻¹ + 2⁻¹ = 1 := by norm_num
    funext r c
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one]
    · ext <;> simp
    · ext <;> simp
    · ext <;> simp
    · ext <;> simp [h2]
  have hFE01 : F E₀₁ = Matrix.of ![![0, 1], ![0, 0]] := by
    simp only [E₀₁, map_mul, hFE00, hFV]
    funext r c
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    fin_cases r <;> fin_cases c <;> simp
  have hFE10 : F E₁₀ = Matrix.of ![![0, 0], ![1, 0]] := by
    simp only [E₁₀, map_smul, map_mul, hFV, hFE00]
    funext r c
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, mul_zero, add_zero]
    all_goals (ext <;> simp [hα₂])
  intro N
  refine ⟨b₃.liftHom (N 0 0) * E₀₀ + b₃.liftHom (N 0 1) * E₀₁ +
      b₃.liftHom (N 1 0) * E₁₀ + b₃.liftHom (N 1 1) * E₁₁, ?_⟩
  simp only [map_add, map_mul]
  rw [hF_b₃, hF_b₃, hF_b₃, hF_b₃, hFE00, hFE01, hFE10, hFE11]
  funext r c
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;> simp

private noncomputable def quatBimulAlgEquiv {α₁ α₂ β : ℚ}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ : β ≠ 0) :
    QAlg α₁ β ⊗[ℚ] QAlg α₂ β ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) := by
  have _ := hα₁
  let F := quatBimulHom (α₁ := α₁) (β := β) hα₂
  have hF_surj : Function.Surjective F := quatBimulHom_surjective hα₂ hβ
  have hfin_M : Module.finrank ℚ (Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β)) = 16 := by
    let eM : Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β) ≃ₗ[ℚ] (Fin 2 × Fin 2 → QAlg (α₁ * α₂) β) :=
      { toFun := fun M p => M p.fst p.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f i j => f (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eM.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, finrank_qAlg]
    norm_num
  let gen : Fin 4 × Fin 4 → QAlg α₁ β ⊗[ℚ] QAlg α₂ β := fun p =>
    (quatLinearEquiv α₁ β).symm (Pi.single p.fst 1) ⊗ₜ[ℚ]
      (quatLinearEquiv α₂ β).symm (Pi.single p.snd 1)
  let genMap : (Fin 4 × Fin 4 → ℚ) →ₗ[ℚ] (QAlg α₁ β ⊗[ℚ] QAlg α₂ β) :=
    { toFun := fun c => ∑ p : Fin 4 × Fin 4, c p • gen p
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hgen_surj : Function.Surjective genMap := by
    intro x
    refine TensorProduct.inductionOn x (fun q₁ q₂ => ?_) (fun x y ⟨cx, hcx⟩ ⟨cy, hcy⟩ =>
      ⟨cx + cy, by rw [map_add, hcx, hcy]⟩)
    refine ⟨fun p => quatLinearEquiv α₁ β q₁ p.fst * quatLinearEquiv α₂ β q₂ p.snd, ?_⟩
    have hq₁ : q₁ = ∑ i : Fin 4, quatLinearEquiv α₁ β q₁ i •
        (quatLinearEquiv α₁ β).symm (Pi.single i 1) := by
      apply (quatLinearEquiv α₁ β).injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext k; simp [Pi.single_apply]
    have hq₂ : q₂ = ∑ j : Fin 4, quatLinearEquiv α₂ β q₂ j •
        (quatLinearEquiv α₂ β).symm (Pi.single j 1) := by
      apply (quatLinearEquiv α₂ β).injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext k; simp [Pi.single_apply]
    simp only [genMap, LinearMap.coe_mk, AddHom.coe_mk, gen]
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [hq₁, hq₂]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul', mul_comm, mul_smul, TensorProduct.smul_tmul]
  have hfin_dom_fd : FiniteDimensional ℚ (QAlg α₁ β ⊗[ℚ] QAlg α₂ β) :=
    Module.Finite.of_surjective genMap hgen_surj
  have hfin_dom_le : Module.finrank ℚ (QAlg α₁ β ⊗[ℚ] QAlg α₂ β) ≤ 16 := by
    have hle := LinearMap.finrank_le_finrank_of_surjective hgen_surj
    simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hle
  have hfin_dom_ge : 16 ≤ Module.finrank ℚ (QAlg α₁ β ⊗[ℚ] QAlg α₂ β) := by
    have hle := LinearMap.finrank_le_finrank_of_surjective (f := F.toLinearMap) hF_surj
    omega
  have hfin_eq : Module.finrank ℚ (QAlg α₁ β ⊗[ℚ] QAlg α₂ β) =
      Module.finrank ℚ (Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β)) := by omega
  have hF_bij : Function.Bijective F := by
    have : FiniteDimensional ℚ (Matrix (Fin 2) (Fin 2) (QAlg (α₁ * α₂) β)) :=
      Module.finite_of_finrank_pos (by omega)
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := F.toLinearMap) hfin_eq).mpr hF_surj, hF_surj⟩
  exact AlgEquiv.ofBijective F hF_bij

private structure RatAlgPkg where
  Carrier : Type
  ring : Ring Carrier
  alg : Algebra ℚ Carrier

private noncomputable def multiQuatPkg : List (ℚˣ × ℚˣ) → RatAlgPkg
  | [] => ⟨ℚ, inferInstance, inferInstance⟩
  | p :: L =>
    let pkg := multiQuatPkg L
    letI : Ring pkg.Carrier := pkg.ring
    letI : Algebra ℚ pkg.Carrier := pkg.alg
    ⟨QAlg (p.fst : ℚ) (p.snd : ℚ) ⊗[ℚ] pkg.Carrier, inferInstance, inferInstance⟩

private abbrev multiQuat (L : List (ℚˣ × ℚˣ)) : Type := (multiQuatPkg L).Carrier

private noncomputable instance instRingMultiQuat (L : List (ℚˣ × ℚˣ)) : Ring (multiQuat L) :=
  (multiQuatPkg L).ring

private noncomputable instance instAlgebraMultiQuat (L : List (ℚˣ × ℚˣ)) :
    Algebra ℚ (multiQuat L) :=
  (multiQuatPkg L).alg

private noncomputable def multiQuatAppendEquiv :
    ∀ L₁ L₂ : List (ℚˣ × ℚˣ),
      multiQuat (L₁ ++ L₂) ≃ₐ[ℚ] multiQuat L₁ ⊗[ℚ] multiQuat L₂
  | [], L₂ => (Algebra.TensorProduct.lid ℚ (multiQuat L₂)).symm
  | _ :: L₁, L₂ =>
    (Algebra.TensorProduct.congr AlgEquiv.refl (multiQuatAppendEquiv L₁ L₂)).trans
      (Algebra.TensorProduct.assoc ℚ ℚ ℚ _ _ _).symm

private def BrauerRel (L₁ L₂ : List (ℚˣ × ℚˣ)) : Prop :=
  ∃ m₁ m₂ : ℕ, 0 < m₁ ∧ 0 < m₂ ∧
    Nonempty (Matrix (Fin m₁) (Fin m₁) (multiQuat L₁) ≃ₐ[ℚ]
      Matrix (Fin m₂) (Fin m₂) (multiQuat L₂))

private theorem brauerRel_refl (L : List (ℚˣ × ℚˣ)) : BrauerRel L L :=
  ⟨1, 1, one_pos, one_pos, ⟨AlgEquiv.refl⟩⟩

private theorem brauerRel_symm {L₁ L₂ : List (ℚˣ × ℚˣ)} (h : BrauerRel L₁ L₂) :
    BrauerRel L₂ L₁ := by
  rcases h with ⟨m₁, m₂, hm₁, hm₂, ⟨e⟩⟩
  exact ⟨m₂, m₁, hm₂, hm₁, ⟨e.symm⟩⟩

private theorem brauerRel_trans {L₁ L₂ L₃ : List (ℚˣ × ℚˣ)}
    (h1 : BrauerRel L₁ L₂) (h2 : BrauerRel L₂ L₃) : BrauerRel L₁ L₃ := by
  rcases h1 with ⟨m₁, m₂, hm₁, hm₂, ⟨e₁⟩⟩
  rcases h2 with ⟨n₁, n₂, hn₁, hn₂, ⟨e₂⟩⟩
  refine ⟨n₁ * m₁, m₂ * n₂, mul_pos hn₁ hm₁, mul_pos hm₂ hn₂, ⟨?_⟩⟩
  have hA := (matrixMatrixAlgEquiv (m := n₁) (n := m₁) (A := multiQuat L₁)).symm.trans
    (matrixMapAlgEquiv e₁)
  let sw : Fin (n₁ * m₂) ≃ Fin (m₂ * n₁) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n₁) (Fin m₂)).trans finProdFinEquiv)
  let eSw : Matrix (Fin (n₁ * m₂)) (Fin (n₁ * m₂)) (multiQuat L₂) ≃ₐ[ℚ]
      Matrix (Fin (m₂ * n₁)) (Fin (m₂ * n₁)) (multiQuat L₂) :=
    { toFun := fun M i j => M (sw.symm i) (sw.symm j)
      invFun := fun N i j => N (sw i) (sw j)
      left_inv := fun M => by ext i j; simp
      right_inv := fun N => by ext i j; simp
      map_mul' := fun M N => by
        ext i j; simp only [Matrix.mul_apply]
        exact (Fintype.sum_equiv sw.symm _ _ (fun _ => rfl)).symm
      map_add' := fun _ _ => by ext i j; rfl
      map_smul' := fun _ _ => by ext i j; rfl }
  have hB : Matrix (Fin n₁) (Fin n₁) (Matrix (Fin m₂) (Fin m₂) (multiQuat L₂)) ≃ₐ[ℚ]
      Matrix (Fin m₂) (Fin m₂) (Matrix (Fin n₁) (Fin n₁) (multiQuat L₂)) :=
    matrixMatrixAlgEquiv.trans (eSw.trans matrixMatrixAlgEquiv.symm)
  exact (hA.trans hB).trans ((matrixMapAlgEquiv e₂).trans matrixMatrixAlgEquiv)

private theorem brauerRel_append_comm (A B : List (ℚˣ × ℚˣ)) : BrauerRel (A ++ B) (B ++ A) :=
  ⟨1, 1, one_pos, one_pos, ⟨matrixMapAlgEquiv ((multiQuatAppendEquiv A B).trans
    ((Algebra.TensorProduct.comm ℚ _ _).trans (multiQuatAppendEquiv B A).symm))⟩⟩

private def matrixFin1AlgEquiv {R : Type*} [Ring R] [Algebra ℚ R] :
    Matrix (Fin 1) (Fin 1) R ≃ₐ[ℚ] R :=
  { toFun := fun M => M 0 0
    invFun := fun q _ _ => q
    left_inv := fun M => by funext i j; fin_cases i; fin_cases j; rfl
    right_inv := fun _ => rfl
    map_mul' := fun M N => by simp [Matrix.mul_apply]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem brauerRel_append_congr {L₁ L₂ R₁ R₂ : List (ℚˣ × ℚˣ)}
    (hL : BrauerRel L₁ L₂) (hR : BrauerRel R₁ R₂) : BrauerRel (L₁ ++ R₁) (L₂ ++ R₂) := by
  have hleft : ∀ A B C : List (ℚˣ × ℚˣ), BrauerRel A B → BrauerRel (A ++ C) (B ++ C) := by
    intro A B C hAB
    rcases hAB with ⟨m₁, m₂, hm₁, hm₂, ⟨e⟩⟩
    refine ⟨m₁, m₂, hm₁, hm₂, ⟨?_⟩⟩
    exact (matrixMapAlgEquiv (multiQuatAppendEquiv A C)).trans
      ((matrixTensorAlgEquiv (m := m₁) (A := multiQuat A) (B := multiQuat C)).symm.trans
        ((Algebra.TensorProduct.congr e AlgEquiv.refl).trans
          ((matrixTensorAlgEquiv (m := m₂) (A := multiQuat B) (B := multiQuat C)).trans
            (matrixMapAlgEquiv (multiQuatAppendEquiv B C).symm))))
  exact brauerRel_trans (hleft L₁ L₂ R₁ hL)
    (brauerRel_trans (brauerRel_append_comm L₂ R₁)
      (brauerRel_trans (hleft R₁ R₂ L₂ hR) (brauerRel_append_comm R₂ L₂)))

private def brauerSetoid : Setoid (List (ℚˣ × ℚˣ)) where
  r := BrauerRel
  iseqv := ⟨brauerRel_refl, brauerRel_symm, brauerRel_trans⟩

private abbrev BrauerGroup : Type := Quotient brauerSetoid

private theorem brauerRel_single_split {α β : ℚˣ} {u v : ℚ}
    (huv : (α : ℚ) * u ^ 2 + (β : ℚ) * v ^ 2 = 1) :
    BrauerRel [(α, β)] [] := by
  refine ⟨1, 2, one_pos, by decide, ⟨?_⟩⟩
  have e1 : multiQuat [(α, β)] ≃ₐ[ℚ] QAlg (α : ℚ) (β : ℚ) :=
    Algebra.TensorProduct.rid ℚ ℚ _
  exact (matrixMapAlgEquiv e1).trans
    (matrixFin1AlgEquiv.trans (quatSplitAlgEquiv α.ne_zero β.ne_zero huv))

private theorem brauerRel_bimul (α₁ α₂ β : ℚˣ) :
    BrauerRel [(α₁, β), (α₂, β)] [(α₁ * α₂, β)] := by
  refine ⟨1, 2, one_pos, by decide, ⟨?_⟩⟩
  have eL : multiQuat [(α₁, β), (α₂, β)] ≃ₐ[ℚ]
      QAlg (α₁ : ℚ) (β : ℚ) ⊗[ℚ] QAlg (α₂ : ℚ) (β : ℚ) :=
    Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.rid ℚ ℚ _)
  have eR : multiQuat [(α₁ * α₂, β)] ≃ₐ[ℚ] QAlg ((α₁ * α₂ : ℚˣ) : ℚ) (β : ℚ) :=
    Algebra.TensorProduct.rid ℚ ℚ _
  exact (matrixMapAlgEquiv eL).trans
    (matrixFin1AlgEquiv.trans ((quatBimulAlgEquiv α₁.ne_zero α₂.ne_zero β.ne_zero).trans
      (matrixMapAlgEquiv eR.symm)))

private theorem brauerRel_self_append (L : List (ℚˣ × ℚˣ)) : BrauerRel (L ++ L) [] := by
  induction L with
  | nil => exact brauerRel_refl []
  | cons p L ih =>
    have hperm : BrauerRel ((p :: L) ++ (p :: L)) (([p, p]) ++ (L ++ L)) := by
      have h1 : (p :: L) ++ (p :: L) = ([p] ++ L) ++ ([p] ++ L) := rfl
      have h2 : ([p, p]) ++ (L ++ L) = ([p] ++ [p]) ++ (L ++ L) := rfl
      rw [h1, h2]
      have hassoc : ∀ A B C : List (ℚˣ × ℚˣ), BrauerRel ((A ++ B) ++ C) (A ++ (B ++ C)) := by
        intro A B C; rw [List.append_assoc]; exact brauerRel_refl _
      exact brauerRel_trans (hassoc [p] L ([p] ++ L))
        (brauerRel_trans (brauerRel_append_congr (brauerRel_refl [p])
          (brauerRel_trans (brauerRel_symm (hassoc L [p] L))
            (brauerRel_trans (brauerRel_append_congr (brauerRel_append_comm L [p])
                (brauerRel_refl L))
              (hassoc [p] L L))))
          (brauerRel_symm (hassoc [p] [p] (L ++ L))))
    have hpp : BrauerRel [p, p] [] := by
      refine brauerRel_trans (brauerRel_bimul p.fst p.fst p.snd) ?_
      refine brauerRel_single_split (u := (p.fst : ℚ)⁻¹) (v := 0) ?_
      rw [Units.val_mul]
      field_simp [p.fst.ne_zero]
      simp
    exact brauerRel_trans hperm (brauerRel_append_congr hpp ih)

private noncomputable instance instAddBrauerGroup : Add BrauerGroup where
  add := Quotient.lift₂ (fun L₁ L₂ => ⟦L₁ ++ L₂⟧) (fun _ _ _ _ h1 h2 =>
    Quotient.sound (brauerRel_append_congr h1 h2))

private instance instZeroBrauerGroup : Zero BrauerGroup where
  zero := ⟦[]⟧

private instance instNegBrauerGroup : Neg BrauerGroup where
  neg := id

private noncomputable instance instAddCommGroupBrauerGroup : AddCommGroup BrauerGroup where
  add := (· + ·)
  zero := 0
  neg := (-·)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun L₁ L₂ L₃ => by
    change ⟦(L₁ ++ L₂) ++ L₃⟧ = ⟦L₁ ++ (L₂ ++ L₃)⟧
    rw [List.append_assoc]
  zero_add a := Quotient.inductionOn a fun L => by change ⟦[] ++ L⟧ = ⟦L⟧; simp
  add_zero a := Quotient.inductionOn a fun L => by change ⟦L ++ []⟧ = ⟦L⟧; simp
  add_comm a b := Quotient.inductionOn₂ a b fun L₁ L₂ =>
    Quotient.sound (brauerRel_append_comm L₁ L₂)
  neg_add_cancel a := Quotient.inductionOn a fun L => Quotient.sound (brauerRel_self_append L)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private noncomputable instance instModuleZMod2BrauerGroup : Module (ZMod 2) BrauerGroup where
  smul c x := if c = 0 then 0 else x
  one_smul x := by change (if (1 : ZMod 2) = 0 then 0 else x) = x; simp
  mul_smul c₁ c₂ x := by
    change (if c₁ * c₂ = 0 then 0 else x) =
      if c₁ = 0 then 0 else if c₂ = 0 then 0 else x
    have hc₁ : c₁ = 0 ∨ c₁ = 1 := by fin_cases c₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hc₂ : c₂ = 0 ∨ c₂ = 1 := by fin_cases c₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> simp
  smul_zero c := by change (if c = 0 then (0 : BrauerGroup) else 0) = 0; simp
  smul_add c x y := by
    change (if c = 0 then (0 : BrauerGroup) else x + y) =
      (if c = 0 then 0 else x) + (if c = 0 then 0 else y)
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hc with rfl | rfl <;> simp
  add_smul c₁ c₂ x := by
    change (if c₁ + c₂ = 0 then (0 : BrauerGroup) else x) =
      (if c₁ = 0 then 0 else x) + (if c₂ = 0 then 0 else x)
    have hc₁ : c₁ = 0 ∨ c₁ = 1 := by fin_cases c₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hc₂ : c₂ = 0 ∨ c₂ = 1 := by fin_cases c₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, ite_eq_left rfl, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
      exact (neg_add_cancel x).symm
  zero_smul x := by change (if (0 : ZMod 2) = 0 then (0 : BrauerGroup) else x) = 0; simp

private noncomputable def steinbergToBrauer : SteinbergTwo →ₗ[ZMod 2] BrauerGroup :=
  Submodule.liftQ steinbergRel
    (Finsupp.linearCombination (ZMod 2) (fun p : ℚˣ × ℚˣ => (⟦[p]⟧ : BrauerGroup))) <| by
    rw [Submodule.span_le]
    rintro v (⟨a, b, rfl⟩ | ⟨a₁, a₂, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
        one_smul]
      have hsym : (⟦[(a, b)]⟧ : BrauerGroup) = ⟦[(b, a)]⟧ := by
        apply Quotient.sound
        refine ⟨1, 1, one_pos, one_pos, ⟨matrixMapAlgEquiv ?_⟩⟩
        exact (Algebra.TensorProduct.rid ℚ ℚ _).trans
          ((quatSymmAlgEquiv (a : ℚ) (b : ℚ)).trans (Algebra.TensorProduct.rid ℚ ℚ _).symm)
      rw [hsym]
      exact neg_add_cancel (⟦[(b, a)]⟧ : BrauerGroup)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
        one_smul]
      have hbm : (⟦[(a₁, b)]⟧ : BrauerGroup) + ⟦[(a₂, b)]⟧ = ⟦[(a₁ * a₂, b)]⟧ :=
        Quotient.sound (brauerRel_bimul a₁ a₂ b)
      rw [add_assoc, hbm]
      exact neg_add_cancel (⟦[(a₁ * a₂, b)]⟧ : BrauerGroup)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
      apply Quotient.sound
      refine brauerRel_single_split (u := ((a : ℚ) + 1) / (2 * (a : ℚ)))
        (v := ((a : ℚ) - 1) / (2 * (a : ℚ))) ?_
      rw [Units.val_neg]
      have ha : (a : ℚ) ≠ 0 := a.ne_zero
      field_simp [ha]
      ring
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
      apply Quotient.sound
      refine brauerRel_single_split (u := 1) (v := 1) ?_
      simpa using hab

private def qnorm {α β : ℚ} (x : QAlg α β) : ℚ :=
  x.re ^ 2 - α * x.imI ^ 2 - β * x.imJ ^ 2 + α * β * x.imK ^ 2

private theorem qnorm_mul_star {α β : ℚ} (x : QAlg α β) :
    x * star x = (qnorm x : QAlg α β) ∧ star x * x = (qnorm x : QAlg α β) := by
  have hcoe : (qnorm x : QAlg α β) = ⟨qnorm x, 0, 0, 0⟩ := rfl
  rw [hcoe]
  constructor <;> (ext <;> simp [qnorm] <;> ring)

private theorem quat_split_of_zero_norm {α β : ℚ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hzero : ∃ x : QAlg α β, x ≠ 0 ∧ qnorm x = 0) :
    Nonempty (QAlg α β ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  rcases hzero with ⟨x, hx_ne, hnx⟩
  have hrel : x.re ^ 2 - α * x.imI ^ 2 = β * (x.imJ ^ 2 - α * x.imK ^ 2) := by
    simp only [qnorm] at hnx; linarith
  set t := x.imJ ^ 2 - α * x.imK ^ 2
  by_cases ht : t = 0
  · have hsplit_of_sq : ∀ u v : ℚ, v ≠ 0 → u ^ 2 - α * v ^ 2 = 0 →
        Nonempty (QAlg α β ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
      intro u v hv hsq
      have hu : u ≠ 0 := by
        intro hu0
        rw [hu0, zero_pow (by decide : 2 ≠ 0), zero_sub, neg_eq_zero] at hsq
        exact mul_ne_zero hα (pow_ne_zero 2 hv) hsq
      refine ⟨quatSplitAlgEquiv hα hβ (u := v / u) (v := 0) ?_⟩
      field_simp [hu]
      linarith
    by_cases hK : x.imK ≠ 0
    · exact hsplit_of_sq x.imJ x.imK hK ht
    · push Not at hK
      have hJ0 : x.imJ = 0 := by
        dsimp only [t] at ht
        rw [hK, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at ht
        exact sq_eq_zero_iff.mp ht
      have hre_sq : x.re ^ 2 - α * x.imI ^ 2 = 0 := by simpa [t, ht] using hrel
      have hI_ne : x.imI ≠ 0 := by
        intro hI0
        have hre0 : x.re = 0 := by
          rw [hI0, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hre_sq
          exact sq_eq_zero_iff.mp hre_sq
        exact hx_ne (by ext <;> simp [hre0, hI0, hJ0, hK])
      exact hsplit_of_sq x.re x.imI hI_ne hre_sq
  · set A := x.re * x.imJ - α * x.imI * x.imK
    set B := x.imI * x.imJ - x.re * x.imK
    have hbrahma : α * B ^ 2 + β * t ^ 2 = A ^ 2 := by
      have hid : A ^ 2 - α * B ^ 2 = (x.re ^ 2 - α * x.imI ^ 2) * (x.imJ ^ 2 - α * x.imK ^ 2) := by
        simp only [A, B]; ring
      rw [hrel] at hid
      change _ = _
      linarith
    by_cases hA : A ≠ 0
    · refine ⟨quatSplitAlgEquiv hα hβ (u := B / A) (v := t / A) ?_⟩
      field_simp [hA]
      exact hbrahma
    · push Not at hA
      rw [hA, zero_pow (by decide)] at hbrahma
      set c : ℚ := 1 / (4 * β * t ^ 2)
      have h4 : 4 * β * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 2 ht)
      refine ⟨quatSplitAlgEquiv hα hβ (u := B * (1 - c)) (v := t * (1 + c)) ?_⟩
      have h1 : α * (B * (1 - c)) ^ 2 + β * (t * (1 + c)) ^ 2 =
          (1 + c ^ 2) * (α * B ^ 2 + β * t ^ 2) + 2 * c * (β * t ^ 2 - α * B ^ 2) := by ring
      have h2 : β * t ^ 2 - α * B ^ 2 = 2 * β * t ^ 2 := by linarith
      rw [h1, hbrahma, mul_zero, zero_add, h2]
      simp only [c]
      field_simp [h4]
      ring

private theorem left_q_subspace_finrank {m : ℕ} {α β : ℚ}
    (hdiv : ∀ q : QAlg α β, q ≠ 0 → qnorm q ≠ 0)
    (R : Submodule ℚ (Fin m → QAlg α β))
    (hclosed : ∀ (q : QAlg α β), ∀ v ∈ R, (fun j => q * v j) ∈ R) :
    ∃ r : ℕ, Module.finrank ℚ R = 4 * r ∧
      (r = 1 → ∃ v ∈ R, v ≠ 0 ∧ ∀ w ∈ R, ∃ q : QAlg α β, w = fun j => q * v j) := by
  suffices h : ∀ d : ℕ, ∀ R : Submodule ℚ (Fin m → QAlg α β),
      Module.finrank ℚ R = d →
      (∀ (q : QAlg α β), ∀ v ∈ R, (fun j => q * v j) ∈ R) →
      ∃ r : ℕ, Module.finrank ℚ R = 4 * r ∧
        (r = 1 → ∃ v ∈ R, v ≠ 0 ∧ ∀ w ∈ R, ∃ q : QAlg α β, w = fun j => q * v j) from
    h (Module.finrank ℚ R) R rfl hclosed
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro R hR hcl
    by_cases hbot : R = ⊥
    · refine ⟨0, by simp [hbot], fun h => by omega⟩
    · have hex : ∃ v ∈ R, v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        exact hall v hv
      rcases hex with ⟨v, hvR, hv_ne⟩
      have hex_j : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      rcases hex_j with ⟨j₀, hj₀⟩
      have hinv : ∀ q : QAlg α β, q ≠ 0 → ∃ q' : QAlg α β, q' * q = 1 ∧ q * q' = 1 := by
        intro q hq
        refine ⟨(qnorm q)⁻¹ • star q, ?_, ?_⟩
        · rw [smul_mul_assoc, (qnorm_mul_star q).right]
          ext <;> simp [QuaternionAlgebra.re_coe, inv_mul_cancel₀ (hdiv q hq)]
        · rw [mul_smul_comm, (qnorm_mul_star q).left]
          ext <;> simp [QuaternionAlgebra.re_coe, inv_mul_cancel₀ (hdiv q hq)]
      rcases hinv (v j₀) hj₀ with ⟨vj_inv, hvj_l, hvj_r⟩
      let mulV : QAlg α β →ₗ[ℚ] (Fin m → QAlg α β) :=
        { toFun := fun q j => q * v j
          map_add' := fun q₁ q₂ => funext fun j => add_mul q₁ q₂ (v j)
          map_smul' := fun c q => funext fun j => by
            simp only [Pi.smul_apply, RingHom.id_apply, smul_mul_assoc] }
      have hmulV_inj : Function.Injective mulV := by
        intro q₁ q₂ hq
        have h1 : q₁ * v j₀ = q₂ * v j₀ := congrFun hq j₀
        have h2 := congrArg (· * vj_inv) h1
        simpa [mul_assoc, hvj_r] using h2
      let Qv : Submodule ℚ (Fin m → QAlg α β) := LinearMap.range mulV
      have hQv_le : Qv ≤ R := by
        rintro _ ⟨q, rfl⟩
        exact hcl q v hvR
      have hfin_Qv : Module.finrank ℚ Qv = 4 := by
        have e : QAlg α β ≃ₗ[ℚ] Qv := LinearEquiv.ofInjective mulV hmulV_inj
        rw [← e.finrank_eq, finrank_qAlg]
      let R' : Submodule ℚ (Fin m → QAlg α β) :=
        { carrier := {w | w ∈ R ∧ w j₀ = 0}
          add_mem' := fun {x y} hx hy => ⟨R.add_mem hx.left hy.left, by simp [hx.right, hy.right]⟩
          zero_mem' := ⟨R.zero_mem, rfl⟩
          smul_mem' := fun c {x} hx => ⟨R.smul_mem c hx.left, by simp [hx.right]⟩ }
      have hR'_cl : ∀ q : QAlg α β, ∀ w ∈ R', (fun j => q * w j) ∈ R' := by
        intro q w hw
        exact ⟨hcl q w hw.left, by simp [hw.right]⟩
      have hinf : Qv ⊓ R' = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨⟨q, rfl⟩, _, h0⟩
        have hq0 : q = 0 := by
          have := congrArg (· * vj_inv) h0
          simpa [mulV, mul_assoc, hvj_r] using this
        simp [hq0]
      have hsup : Qv ⊔ R' = R := by
        apply le_antisymm
        · exact sup_le hQv_le (fun w hw => hw.left)
        · intro w hwR
          set q := w j₀ * vj_inv
          have hsub_mem : w - mulV q ∈ R' := by
            refine ⟨R.sub_mem hwR (hcl q v hvR), ?_⟩
            simp only [Pi.sub_apply, mulV, LinearMap.coe_mk, AddHom.coe_mk, q, mul_assoc, hvj_l,
              mul_one, sub_self]
          have heq : w = mulV q + (w - mulV q) := by abel
          rw [heq]
          exact Submodule.add_mem_sup ⟨q, rfl⟩ hsub_mem
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq Qv R'
      rw [hsup, hinf, finrank_bot, add_zero, hfin_Qv] at hsum
      have hR'_lt : Module.finrank ℚ R' < d := by omega
      rcases ih (Module.finrank ℚ R') hR'_lt R' rfl hR'_cl with ⟨r', hr', _⟩
      refine ⟨r' + 1, by omega, ?_⟩
      intro hr1
      have hr'0 : r' = 0 := by omega
      have hR'_bot : R' = ⊥ := by
        rw [hr'0, mul_zero] at hr'
        exact Submodule.finrank_eq_zero.mp hr'
      refine ⟨v, hvR, hv_ne, ?_⟩
      intro w hwR
      set q := w j₀ * vj_inv
      have hsub_mem : w - mulV q ∈ R' := by
        refine ⟨R.sub_mem hwR (hcl q v hvR), ?_⟩
        simp only [Pi.sub_apply, mulV, LinearMap.coe_mk, AddHom.coe_mk, q, mul_assoc, hvj_l,
          mul_one, sub_self]
      rw [hR'_bot, Submodule.mem_bot] at hsub_mem
      exact ⟨q, sub_eq_zero.mp hsub_mem⟩

private theorem wedderburn_matrix_quat_cancel {m : ℕ} (hm : 0 < m)
    {α β γ δ : ℚ} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (φ : Matrix (Fin m) (Fin m) (QAlg α β) ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (QAlg γ δ)) :
    Nonempty (QAlg α β ≃ₐ[ℚ] QAlg γ δ) := by
  have : NeZero m := ⟨ne_of_gt hm⟩
  have hideal_dim : ∀ {a b : ℚ} (hdiv : ∀ q : QAlg a b, q ≠ 0 → qnorm q ≠ 0)
      (I : Submodule ℚ (Matrix (Fin m) (Fin m) (QAlg a b)))
      (hleft : ∀ A : Matrix (Fin m) (Fin m) (QAlg a b), ∀ X ∈ I, A * X ∈ I),
      ∃ r : ℕ, Module.finrank ℚ I = 4 * m * r ∧
        (r = 1 → ∃ v : Fin m → QAlg a b, v ≠ 0 ∧
          ∀ X : Matrix (Fin m) (Fin m) (QAlg a b),
            X ∈ I ↔ ∀ i : Fin m, ∃ q : QAlg a b, X i = fun j => q * v j) := by
    intro a b hdiv I hleft
    let R : Submodule ℚ (Fin m → QAlg a b) :=
      { carrier := {v | ∃ X ∈ I, X 0 = v}
        add_mem' := fun {u v} ⟨X, hX, hX0⟩ ⟨Y, hY, hY0⟩ =>
          ⟨X + Y, I.add_mem hX hY, funext fun j => by simp [← hX0, ← hY0]⟩
        zero_mem' := ⟨0, I.zero_mem, rfl⟩
        smul_mem' := fun c {v} ⟨X, hX, hX0⟩ =>
          ⟨c • X, I.smul_mem c hX, funext fun j => by simp [← hX0]⟩ }
    have hR_cl : ∀ q : QAlg a b, ∀ v ∈ R, (fun j => q * v j) ∈ R := by
      rintro q v ⟨X, hX, rfl⟩
      refine ⟨Matrix.single 0 0 q * X, hleft _ X hX, ?_⟩
      funext j
      simp [Matrix.mul_apply, Matrix.single_apply]
    have hI_iff : ∀ X : Matrix (Fin m) (Fin m) (QAlg a b), X ∈ I ↔ ∀ i : Fin m, X i ∈ R := by
      intro X
      constructor
      · intro hX i
        refine ⟨Matrix.single 0 i 1 * X, hleft _ X hX, ?_⟩
        funext j
        simp [Matrix.mul_apply, Matrix.single_apply]
      · intro hall
        have hpick : ∀ i : Fin m, ∃ N ∈ I, N 0 = X i := fun i => hall i
        choose N hNI hN0 using hpick
        have hXeq : X = ∑ i : Fin m, Matrix.single i 0 (1 : QAlg a b) * N i := by
          funext i j
          simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single i]
          · simp [hN0 i]
          · intro k _ hki
            refine Finset.sum_eq_zero fun t _ => ?_
            simp [hki]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hXeq]
        exact Submodule.sum_mem I fun i _ => hleft _ _ (hNI i)
    let eI : I ≃ₗ[ℚ] (Fin m → R) :=
      { toFun := fun X i => ⟨X.val i, (hI_iff X.val).mp X.property i⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun i j => (f i).val j, (hI_iff _).mpr fun i => (f i).property⟩
        left_inv := fun X => Subtype.ext (funext fun i => funext fun j => rfl)
        right_inv := fun f => funext fun i => Subtype.ext (funext fun j => rfl) }
    rcases left_q_subspace_finrank hdiv R hR_cl with ⟨r, hr, hr1⟩
    refine ⟨r, ?_, ?_⟩
    · rw [eI.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hr]
      ring
    · intro h1
      rcases hr1 h1 with ⟨v, hvR, hv_ne, hv_span⟩
      refine ⟨v, hv_ne, fun X => ?_⟩
      rw [hI_iff X]
      constructor
      · intro hall i; exact hv_span (X i) (hall i)
      · intro hall i
        rcases hall i with ⟨q, hq⟩
        rw [hq]
        exact hR_cl q v hvR
  have hcol0_map : ∀ {n : ℕ} [NeZero n] {R : Type} [Ring R] [Algebra ℚ R] {a₂ b₂ : ℚ}
      (ψ : Matrix (Fin n) (Fin n) R ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (QAlg a₂ b₂)),
      let I0 : Submodule ℚ (Matrix (Fin n) (Fin n) R) :=
        { carrier := {M | ∀ i j, j ≠ 0 → M i j = 0}
          add_mem' := fun {X Y} hX hY i j hj => by simp [hX i j hj, hY i j hj]
          zero_mem' := fun _ _ _ => rfl
          smul_mem' := fun c {X} hX i j hj => by simp [hX i j hj] }
      let I2 : Submodule ℚ (Matrix (Fin m) (Fin m) (QAlg a₂ b₂)) := I0.map ψ.toLinearMap
      (∀ A : Matrix (Fin m) (Fin m) (QAlg a₂ b₂), ∀ X ∈ I2, A * X ∈ I2) ∧
        Module.finrank ℚ I2 = Module.finrank ℚ (Fin n → R) := by
    intro n _ R _ _ a₂ b₂ ψ I0 I2
    have hfin_I0 : Module.finrank ℚ I0 = Module.finrank ℚ (Fin n → R) := by
      let e0 : I0 ≃ₗ[ℚ] (Fin n → R) :=
        { toFun := fun X i => X.val i 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun f =>
            ⟨fun i j => if j = 0 then f i else 0, fun i j hj => ite_eq_right hj⟩
          left_inv := fun X => Subtype.ext (funext fun i => funext fun j => by
            dsimp only
            by_cases hj : j = 0
            · rw [ite_eq_left hj, hj]
            · rw [ite_eq_right hj]; exact (X.property i j hj).symm)
          right_inv := fun f => funext fun i => by simp }
      exact e0.finrank_eq
    refine ⟨?_, ?_⟩
    · rintro A _ ⟨Y, hY, rfl⟩
      refine ⟨ψ.symm A * Y, ?_, by simp⟩
      intro i j hj
      simp only [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hY k j hj, mul_zero]
    · rw [(Submodule.equivMapOfInjective ψ.toLinearMap ψ.injective I0).finrank_eq.symm, hfin_I0]
  have hsplit_div_absurd : ∀ {a₁ b₁ a₂ b₂ : ℚ},
      (QAlg a₁ b₁ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) →
      (∀ q : QAlg a₂ b₂, q ≠ 0 → qnorm q ≠ 0) →
      (Matrix (Fin m) (Fin m) (QAlg a₁ b₁) ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (QAlg a₂ b₂)) →
      False := by
    intro a₁ b₁ a₂ b₂ e₁ hdiv φ'
    let ψ : Matrix (Fin (m * 2)) (Fin (m * 2)) ℚ ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (QAlg a₂ b₂) :=
      matrixMatrixAlgEquiv.symm.trans ((matrixMapAlgEquiv e₁.symm).trans φ')
    rcases hcol0_map ψ with ⟨hI2_left, hfin_eq⟩
    rcases hideal_dim hdiv _ hI2_left with ⟨r, hr, _⟩
    rw [Module.finrank_pi, Fintype.card_fin] at hfin_eq
    have h1 : m * (4 * r) = m * 2 := by linarith
    have h2' : 4 * r = 2 := Nat.eq_of_mul_eq_mul_left hm h1
    omega
  by_cases h1 : ∃ x : QAlg α β, x ≠ 0 ∧ qnorm x = 0
  · rcases quat_split_of_zero_norm hα hβ h1 with ⟨e₁⟩
    by_cases h2 : ∃ y : QAlg γ δ, y ≠ 0 ∧ qnorm y = 0
    · rcases quat_split_of_zero_norm hγ hδ h2 with ⟨e₂⟩
      exact ⟨e₁.trans e₂.symm⟩
    · push Not at h2
      exact (hsplit_div_absurd e₁ h2 φ).elim
  · push Not at h1
    by_cases h2 : ∃ y : QAlg γ δ, y ≠ 0 ∧ qnorm y = 0
    · rcases quat_split_of_zero_norm hγ hδ h2 with ⟨e₂⟩
      exact (hsplit_div_absurd e₂ h1 φ.symm).elim
    · push Not at h2
      let I1 : Submodule ℚ (Matrix (Fin m) (Fin m) (QAlg α β)) :=
        { carrier := {M | ∀ i j, j ≠ 0 → M i j = 0}
          add_mem' := fun {X Y} hX hY i j hj => by simp [hX i j hj, hY i j hj]
          zero_mem' := fun _ _ _ => rfl
          smul_mem' := fun c {X} hX i j hj => by simp [hX i j hj] }
      let I2 : Submodule ℚ (Matrix (Fin m) (Fin m) (QAlg γ δ)) := I1.map φ.toLinearMap
      rcases hcol0_map φ with ⟨hI2_left, hfin_I2⟩
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        finrank_qAlg, smul_eq_mul] at hfin_I2
      rcases hideal_dim h2 I2 hI2_left with ⟨r, hr, hr1⟩
      have hr_eq1 : r = 1 := by
        have : 4 * m * r = 4 * m * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      rcases hr1 hr_eq1 with ⟨v, hv_ne, hv_iff⟩
      have hex_j : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      rcases hex_j with ⟨j₀, hj₀⟩
      let vj_inv : QAlg γ δ := (qnorm (v j₀))⁻¹ • star (v j₀)
      have hvj_r : v j₀ * vj_inv = 1 := by
        simp only [vj_inv, mul_smul_comm, (qnorm_mul_star (v j₀)).left]
        ext <;> simp [QuaternionAlgebra.re_coe, inv_mul_cancel₀ (h2 (v j₀) hj₀)]
      let Mv : Matrix (Fin m) (Fin m) (QAlg γ δ) := Matrix.of fun i j => if i = 0 then v j else 0
      have hMv_mem : Mv ∈ I2 := (hv_iff Mv).mpr fun i => by
        by_cases hi : i = 0
        · refine ⟨1, ?_⟩; funext j; simp [Mv, hi]
        · refine ⟨0, ?_⟩; funext j; simp [Mv, hi]
      have hsingle00_mul : ∀ {A : Type} [Ring A] (q : A) (X : Matrix (Fin m) (Fin m) A)
          (i j : Fin m),
          (Matrix.single (0 : Fin m) (0 : Fin m) q * X) i j = if i = 0 then q * X 0 j else 0 := by
        intro A _ q X i j
        by_cases hi : i = 0 <;> simp [hi, eq_comm, Matrix.mul_apply, Matrix.single_apply]
      have hmul_single00 : ∀ {A : Type} [Ring A] (X : Matrix (Fin m) (Fin m) A) (q : A)
          (i j : Fin m),
          (X * Matrix.single (0 : Fin m) (0 : Fin m) q) i j = if j = 0 then X i 0 * q else 0 := by
        intro A _ X q i j
        by_cases hj : j = 0 <;> simp [hj, eq_comm, Matrix.mul_apply, Matrix.single_apply]
      have hsingle00_comp : ∀ {A : Type} [Ring A] (q₁ q₂ : A),
          Matrix.single (0 : Fin m) (0 : Fin m) (q₁ * q₂) =
            Matrix.single (0 : Fin m) (0 : Fin m) q₁ *
              Matrix.single (0 : Fin m) (0 : Fin m) q₂ := by
        intro A _ q₁ q₂
        funext i j
        rw [hsingle00_mul, Matrix.single_apply, Matrix.single_apply]
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]
      let f_act : QAlg α β → Matrix (Fin m) (Fin m) (QAlg γ δ) :=
        fun q => φ (φ.symm Mv * Matrix.single 0 0 q)
      have hf_mem : ∀ q, f_act q ∈ I2 := by
        intro q
        rcases hMv_mem with ⟨Y, hY, hYeq⟩
        refine ⟨Y * Matrix.single 0 0 q, ?_, ?_⟩
        · intro i j hj
          rw [hmul_single00, ite_eq_right hj]
        · change φ (Y * Matrix.single 0 0 q) = φ (φ.symm Mv * Matrix.single 0 0 q)
          have hYeq' : φ Y = Mv := hYeq
          rw [← hYeq', AlgEquiv.symm_apply_apply]
      have hf_e00 : ∀ q, Matrix.single 0 0 (1 : QAlg γ δ) * f_act q = f_act q := by
        intro q
        have hMv_e : Matrix.single 0 0 (1 : QAlg γ δ) * Mv = Mv := by
          funext i j
          rw [hsingle00_mul]
          simp only [Mv, Matrix.of_apply, one_mul, ite_true]
        calc
          Matrix.single 0 0 (1 : QAlg γ δ) * f_act q =
              φ (φ.symm (Matrix.single 0 0 (1 : QAlg γ δ) * Mv) * Matrix.single 0 0 q) := by
            simp [f_act, mul_assoc]
          _ = f_act q := by rw [hMv_e]
      let ψFun : QAlg α β → QAlg γ δ := fun q => f_act q 0 j₀ * vj_inv
      have hf_eq : ∀ q, f_act q = Matrix.single 0 0 (ψFun q) * Mv := by
        intro q
        rcases (hv_iff (f_act q)).mp (hf_mem q) 0 with ⟨c, hc⟩
        have hc_eq : c = ψFun q := by
          have h0 := congrFun hc j₀
          have := congrArg (· * vj_inv) h0
          simpa [ψFun, mul_assoc, hvj_r] using this.symm
        rw [← hc_eq]
        funext i j
        have he := congrArg (fun M => M i j) (hf_e00 q)
        rw [hsingle00_mul] at he ⊢
        by_cases hi : i = 0
        · subst hi
          have h0 := congrFun hc j
          simpa [Mv, Matrix.of_apply] using h0
        · rw [ite_eq_right hi] at he ⊢
          exact he.symm
      have hf_one : f_act 1 = Mv := by
        rcases hMv_mem with ⟨Y, hY, hYeq⟩
        have hYe : Y * Matrix.single 0 0 (1 : QAlg α β) = Y := by
          funext i j
          rw [hmul_single00]
          by_cases hj : j = 0
          · subst hj; simp
          · rw [ite_eq_right hj]; exact (hY i j hj).symm
        have hYeq' : φ Y = Mv := hYeq
        simp only [f_act, ← hYeq', AlgEquiv.symm_apply_apply, hYe]
      let ψ : QAlg α β →ₐ[ℚ] QAlg γ δ :=
        { toFun := ψFun
          map_one' := by
            have h0 := congrArg (fun M => M 0 j₀) hf_one
            simp only [Mv, Matrix.of_apply, ite_true] at h0
            simp only [ψFun, h0, hvj_r]
          map_mul' := fun q₁ q₂ => by
            have hmul : f_act (q₁ * q₂) = Matrix.single 0 0 (ψFun q₁ * ψFun q₂) * Mv := by
              calc
                f_act (q₁ * q₂) = φ (φ.symm (f_act q₁) * Matrix.single 0 0 q₂) := by
                  simp only [f_act, hsingle00_comp q₁ q₂, AlgEquiv.symm_apply_apply, mul_assoc]
                _ = φ (φ.symm (Matrix.single 0 0 (ψFun q₁) * Mv) * Matrix.single 0 0 q₂) := by
                  rw [hf_eq q₁]
                _ = Matrix.single 0 0 (ψFun q₁) * f_act q₂ := by
                  simp [f_act, mul_assoc]
                _ = Matrix.single 0 0 (ψFun q₁) * (Matrix.single 0 0 (ψFun q₂) * Mv) := by
                  rw [hf_eq q₂]
                _ = Matrix.single 0 0 (ψFun q₁ * ψFun q₂) * Mv := by
                  rw [← mul_assoc, ← hsingle00_comp]
            have h0 := congrArg (fun M => M 0 j₀) hmul
            rw [hsingle00_mul, ite_eq_left rfl] at h0
            simp only [Mv, Matrix.of_apply, ite_true] at h0
            simp only [ψFun, h0, mul_assoc, hvj_r, mul_one]
          map_zero' := by
            have h0 : Matrix.single (0 : Fin m) (0 : Fin m) (0 : QAlg α β) = 0 := by
              funext i j; simp [Matrix.single_apply]
            simp [ψFun, f_act, h0]
          map_add' := fun q₁ q₂ => by
            have hadd : Matrix.single (0 : Fin m) (0 : Fin m) (q₁ + q₂) =
                Matrix.single 0 0 q₁ + Matrix.single 0 0 q₂ := by
              funext i j; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> simp
            simp [ψFun, f_act, hadd, mul_add, add_mul]
          commutes' := fun r => by
            have hs : Matrix.single (0 : Fin m) (0 : Fin m) (r • (1 : QAlg α β)) =
                r • Matrix.single (0 : Fin m) 0 (1 : QAlg α β) := by
              funext i j; simp only [Matrix.smul_apply, Matrix.single_apply]; split_ifs <;> simp
            have h1 : f_act (algebraMap ℚ (QAlg α β) r) = r • Mv := by
              rw [Algebra.algebraMap_eq_smul_one]
              change φ (φ.symm Mv * Matrix.single 0 0 (r • 1)) = r • Mv
              rw [hs, mul_smul_comm, map_smul]
              exact congrArg (r • ·) hf_one
            have h0 := congrArg (fun M => M 0 j₀) h1
            simp only [Matrix.smul_apply, Mv, Matrix.of_apply, ite_true] at h0
            change f_act (algebraMap ℚ (QAlg α β) r) 0 j₀ * vj_inv =
              algebraMap ℚ (QAlg γ δ) r
            rw [h0, smul_mul_assoc, hvj_r, Algebra.algebraMap_eq_smul_one] }
      have hψ_inj : Function.Injective ψ := by
        intro q₁ q₂ hq
        by_contra hne
        have hdiff_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
        have hinv : ∃ w : QAlg α β, w * (q₁ - q₂) = 1 :=
          ⟨(qnorm (q₁ - q₂))⁻¹ • star (q₁ - q₂), by
            rw [smul_mul_assoc, (qnorm_mul_star _).right]
            ext <;> simp [QuaternionAlgebra.re_coe, inv_mul_cancel₀ (h1 _ hdiff_ne)]⟩
        rcases hinv with ⟨w, hw⟩
        have h0 : ψ (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
        have h10 : (1 : QAlg γ δ) = 0 := by
          calc
            (1 : QAlg γ δ) = ψ 1 := (map_one ψ).symm
            _ = ψ (w * (q₁ - q₂)) := by rw [hw]
            _ = ψ w * ψ (q₁ - q₂) := map_mul ψ _ _
            _ = 0 := by rw [h0, mul_zero]
        have hre := congrArg QuaternionAlgebra.re h10
        norm_num at hre
      have hfin_eq : Module.finrank ℚ (QAlg α β) = Module.finrank ℚ (QAlg γ δ) := by
        rw [finrank_qAlg, finrank_qAlg]
      have hψ_bij : Function.Bijective ψ :=
        ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := ψ.toLinearMap) hfin_eq).mp hψ_inj⟩
      exact ⟨AlgEquiv.ofBijective ψ hψ_bij⟩

private theorem pure_quat_congruent_of_algEquiv {α β γ δ : ℤ}
    (ψ : QAlg (α : ℚ) (β : ℚ) ≃ₐ[ℚ] QAlg (γ : ℚ) (δ : ℚ)) :
    IsRatDiagCongruent ![-α, -β, α * β] ![-γ, -δ, γ * δ] := by
  have hpure_re : ∀ x : QAlg (α : ℚ) (β : ℚ), x.re = 0 → (ψ x).re = 0 := by
    intro x hx
    have hx2 : x ^ 2 = algebraMap ℚ (QAlg (α : ℚ) (β : ℚ))
        ((α : ℚ) * x.imI ^ 2 + (β : ℚ) * x.imJ ^ 2 - (α : ℚ) * (β : ℚ) * x.imK ^ 2) := by
      rw [sq, Algebra.algebraMap_eq_smul_one]
      ext <;> simp [hx] <;> ring
    have hy2 : (ψ x) ^ 2 = algebraMap ℚ (QAlg (γ : ℚ) (δ : ℚ))
        ((α : ℚ) * x.imI ^ 2 + (β : ℚ) * x.imJ ^ 2 - (α : ℚ) * (β : ℚ) * x.imK ^ 2) := by
      rw [← map_pow, hx2, AlgEquiv.commutes]
    by_contra hre
    have himI : (ψ x).imI = 0 := by
      have h := congrArg QuaternionAlgebra.imI hy2
      simp only [sq, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_one, smul_eq_mul, mul_zero] at h
      have h2 : 2 * (ψ x).re * (ψ x).imI = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hre)
    have himJ : (ψ x).imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hy2
      simp only [sq, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imJ_one, smul_eq_mul, mul_zero] at h
      have h2 : 2 * (ψ x).re * (ψ x).imJ = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hre)
    have himK : (ψ x).imK = 0 := by
      have h := congrArg QuaternionAlgebra.imK hy2
      simp only [sq, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.imK_mul,
        QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_one, smul_eq_mul, mul_zero] at h
      have h2 : 2 * (ψ x).re * (ψ x).imK = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hre)
    have hy_scal : ψ x = algebraMap ℚ (QAlg (γ : ℚ) (δ : ℚ)) (ψ x).re := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext <;> simp [himI, himJ, himK]
    have hx_scal : x = algebraMap ℚ (QAlg (α : ℚ) (β : ℚ)) (ψ x).re := by
      apply ψ.injective
      exact hy_scal.trans (AlgEquiv.commutes ψ (ψ x).re).symm
    have hx_re := congrArg QuaternionAlgebra.re hx_scal
    simp only [hx, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.re_one, smul_eq_mul, mul_one] at hx_re
    exact hre hx_re.symm
  let mkPure : ∀ {a b : ℚ}, (Fin 3 → ℚ) → QAlg a b := fun v => ⟨0, v 0, v 1, v 2⟩
  let toVec : ∀ {a b : ℚ}, QAlg a b → (Fin 3 → ℚ) := fun q => ![q.imI, q.imJ, q.imK]
  let P : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => toVec (ψ (mkPure (Pi.single j 1))) i
  have hPmul : ∀ v : Fin 3 → ℚ, P.mulVec v = toVec (ψ (mkPure v)) := by
    intro v
    have hmk : mkPure (a := (α : ℚ)) (b := (β : ℚ)) v =
        v 0 • mkPure (Pi.single 0 1) + v 1 • mkPure (Pi.single 1 1) +
          v 2 • mkPure (Pi.single 2 1) := by
      ext <;> simp [mkPure]
    ext i
    rw [hmk, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [toVec] <;> ring
  have hPinj : Function.Injective P.mulVec := by
    intro v₁ v₂ hv
    rw [hPmul, hPmul] at hv
    have hψeq : ψ (mkPure v₁) = ψ (mkPure v₂) := by
      ext
      · rw [hpure_re _ rfl, hpure_re _ rfl]
      · exact congrFun hv 0
      · exact congrFun hv 1
      · exact congrFun hv 2
    have hmk_eq := ψ.injective hψeq
    ext i
    fin_cases i
    · exact congrArg QuaternionAlgebra.imI hmk_eq
    · exact congrArg QuaternionAlgebra.imJ hmk_eq
    · exact congrArg QuaternionAlgebra.imK hmk_eq
  have hPdet : IsUnit P.det := by
    have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hPinj
    have hsurj : Function.Surjective (Matrix.mulVecLin P) :=
      LinearMap.injective_iff_surjective.mp hPinj
    rcases hsurj (Pi.single 0 1) with ⟨c0, hc0⟩
    rcases hsurj (Pi.single 1 1) with ⟨c1, hc1⟩
    rcases hsurj (Pi.single 2 1) with ⟨c2, hc2⟩
    let Q : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => ![c0, c1, c2] j i
    have hPQ : P * Q = 1 := by
      ext i j
      have hcol : (P * Q) i j = (Matrix.mulVecLin P (![c0, c1, c2] j)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
      rw [hcol]
      fin_cases j
      · simpa [Matrix.one_apply, Pi.single_apply] using congrFun hc0 i
      · simpa [Matrix.one_apply, Pi.single_apply] using congrFun hc1 i
      · simpa [Matrix.one_apply, Pi.single_apply] using congrFun hc2 i
    have hdet1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  have hqf : ∀ v : Fin 3 → ℚ,
      ∑ i : Fin 3, ((![-γ, -δ, γ * δ] i : ℤ) : ℚ) * (P.mulVec v i) ^ 2 =
      ∑ i : Fin 3, ((![-α, -β, α * β] i : ℤ) : ℚ) * (v i) ^ 2 := by
    intro v
    have hre_y : (ψ (mkPure v)).re = 0 := hpure_re _ rfl
    have hsq_x : (mkPure (a := (α : ℚ)) (b := (β : ℚ)) v) ^ 2 =
        algebraMap ℚ (QAlg (α : ℚ) (β : ℚ))
          ((α : ℚ) * (v 0) ^ 2 + (β : ℚ) * (v 1) ^ 2 - (α : ℚ) * (β : ℚ) * (v 2) ^ 2) := by
      rw [sq, Algebra.algebraMap_eq_smul_one]
      ext <;> simp [mkPure] <;> ring
    have hsq_y : (ψ (mkPure v)) ^ 2 =
        algebraMap ℚ (QAlg (γ : ℚ) (δ : ℚ))
          ((γ : ℚ) * (ψ (mkPure v)).imI ^ 2 + (δ : ℚ) * (ψ (mkPure v)).imJ ^ 2 -
            (γ : ℚ) * (δ : ℚ) * (ψ (mkPure v)).imK ^ 2) := by
      rw [sq, Algebra.algebraMap_eq_smul_one]
      ext <;> simp [hre_y] <;> ring
    have heq_sq : (ψ (mkPure v)) ^ 2 =
        algebraMap ℚ (QAlg (γ : ℚ) (δ : ℚ))
          ((α : ℚ) * (v 0) ^ 2 + (β : ℚ) * (v 1) ^ 2 - (α : ℚ) * (β : ℚ) * (v 2) ^ 2) := by
      rw [← map_pow, hsq_x, AlgEquiv.commutes]
    have hre_eq := congrArg QuaternionAlgebra.re (hsq_y.symm.trans heq_sq)
    simp only [Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.re_one, smul_eq_mul, mul_one] at hre_eq
    rw [hPmul v]
    simp only [Fin.sum_univ_three, toVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg, Int.cast_mul]
    linarith
  have hmat : P.transpose * Matrix.diagonal (fun i => ((![-γ, -δ, γ * δ] i : ℤ) : ℚ)) * P =
      Matrix.diagonal (fun i => ((![-α, -β, α * β] i : ℤ) : ℚ)) := by
    set M := P.transpose * Matrix.diagonal (fun i => ((![-γ, -δ, γ * δ] i : ℤ) : ℚ)) * P -
        Matrix.diagonal (fun i => ((![-α, -β, α * β] i : ℤ) : ℚ))
    have hMsym : M.transpose = M := by
      simp only [M, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hMqf : ∀ v : Fin 3 → ℚ, dotProduct v (M.mulVec v) = 0 := by
      intro v
      have h1 : dotProduct v
          ((P.transpose * Matrix.diagonal (fun i => ((![-γ, -δ, γ * δ] i : ℤ) : ℚ)) * P).mulVec v) =
          ∑ i : Fin 3, ((![-γ, -δ, γ * δ] i : ℤ) : ℚ) * (P.mulVec v i) ^ 2 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : dotProduct v
          ((Matrix.diagonal (fun i => ((![-α, -β, α * β] i : ℤ) : ℚ))).mulVec v) =
          ∑ i : Fin 3, ((![-α, -β, α * β] i : ℤ) : ℚ) * (v i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [M, Matrix.sub_mulVec, dotProduct_sub, h1, h2, hqf v, sub_self]
    have hM0 : M = 0 := by
      ext i j
      have hij := hMqf (Pi.single i 1 + Pi.single j 1)
      have hi := hMqf (Pi.single i 1)
      have hj := hMqf (Pi.single j 1)
      have hdot_e : ∀ r c : Fin 3,
          dotProduct (Pi.single r (1 : ℚ)) (M.mulVec (Pi.single c 1)) = M r c := by
        intro r c
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hpol : dotProduct (Pi.single i 1 + Pi.single j 1)
            (M.mulVec (Pi.single i 1 + Pi.single j 1)) =
          M i i + M i j + M j i + M j j := by
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hdot_e, hdot_e, hdot_e, hdot_e]
        ring
      have hMji : M j i = M i j := by
        have := congrArg (fun X => X i j) hMsym
        simpa [Matrix.transpose_apply] using this
      have hi' : M i i = 0 := by simpa [hdot_e] using hi
      have hj' : M j j = 0 := by simpa [hdot_e] using hj
      rw [hpol, hi', hj', hMji] at hij
      simp only [Matrix.zero_apply]
      linarith
    exact sub_eq_zero.mp hM0
  exact isRatDiagCongruent_symm ⟨P, hPdet, hmat⟩

private theorem pure_quat_congruent_of_hilbert {α β γ δ : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (harch : hilbertSymArch α β = hilbertSymArch γ δ)
    (hfin : ∀ p : ℕ, p.Prime → hilbertSymPrime p α β = hilbertSymPrime p γ δ) :
    IsRatDiagCongruent ![-α, -β, α * β] ![-γ, -δ, γ * δ] := by
  have hst := tate_steinberg_eq_of_hilbert hα hβ hγ hδ harch hfin
  have hbr : (⟦[(ratUnitOfInt hα, ratUnitOfInt hβ)]⟧ : BrauerGroup) =
      ⟦[(ratUnitOfInt hγ, ratUnitOfInt hδ)]⟧ := by
    have h := congrArg steinbergToBrauer hst
    simpa [steinbergToBrauer, steinbergMk] using h
  have hrel : BrauerRel [(ratUnitOfInt hα, ratUnitOfInt hβ)]
      [(ratUnitOfInt hγ, ratUnitOfInt hδ)] := Quotient.exact hbr
  rcases hrel with ⟨m₁, m₂, hm₁, hm₂, ⟨e⟩⟩
  have eL : QAlg (α : ℚ) (β : ℚ) ≃ₐ[ℚ] multiQuat [(ratUnitOfInt hα, ratUnitOfInt hβ)] :=
    (Algebra.TensorProduct.rid ℚ ℚ (QAlg (α : ℚ) (β : ℚ))).symm
  have eR : multiQuat [(ratUnitOfInt hγ, ratUnitOfInt hδ)] ≃ₐ[ℚ] QAlg (γ : ℚ) (δ : ℚ) :=
    Algebra.TensorProduct.rid ℚ ℚ (QAlg (γ : ℚ) (δ : ℚ))
  let φ0 : Matrix (Fin m₁) (Fin m₁) (QAlg (α : ℚ) (β : ℚ)) ≃ₐ[ℚ]
      Matrix (Fin m₂) (Fin m₂) (QAlg (γ : ℚ) (δ : ℚ)) :=
    (matrixMapAlgEquiv eL).trans (e.trans (matrixMapAlgEquiv eR))
  have hm_eq : m₁ = m₂ := by
    have hfin_mat : ∀ (k : ℕ) (a b : ℚ),
        Module.finrank ℚ (Matrix (Fin k) (Fin k) (QAlg a b)) = 4 * k ^ 2 := by
      intro k a b
      let e1 : Matrix (Fin k) (Fin k) (QAlg a b) ≃ₗ[ℚ] (Fin k × Fin k → QAlg a b) :=
        { toFun := fun M p => M p.fst p.snd, map_add' := fun _ _ => rfl,
          map_smul' := fun _ _ => rfl, invFun := fun f i j => f (i, j),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [e1.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, finrank_qAlg]
      ring
    have heq := φ0.toLinearEquiv.finrank_eq
    rw [hfin_mat, hfin_mat] at heq
    have hsq : m₁ ^ 2 = m₂ ^ 2 := by omega
    nlinarith
  subst hm_eq
  rcases wedderburn_matrix_quat_cancel hm₁ (by exact_mod_cast hα) (by exact_mod_cast hβ)
      (by exact_mod_cast hγ) (by exact_mod_cast hδ) φ0 with ⟨ψ⟩
  exact pure_quat_congruent_of_algEquiv ψ

/-- **H. Hasse–E. Witt–J.-P. Serre Classification (`iff`) of Ternary Rational Diagonal Quadratic
Forms (`0 Real`, `0` Dirichlet).** Two nondegenerate 3-variable integer diagonal forms are
congruent over `ℚ` iff they have the same determinant square-class in `ℚˣ / (ℚˣ)²`, the same
positive inertia index, and equal Hasse–Witt invariants `ε_p` at every prime `p`. -/
theorem rat_ternary_diag_congruent_iff (a b : Fin 3 → ℤ)
    (ha : ∀ i : Fin 3, a i ≠ 0) (hb : ∀ i : Fin 3, b i ≠ 0) :
    IsRatDiagCongruent a b ↔
      IsSquare ((diagDetProd a : ℚ) * (diagDetProd b : ℚ)) ∧
        diagPosIndex a = diagPosIndex b ∧
        ∀ p : ℕ, p.Prime → hasseWittPrime p a = hasseWittPrime p b := by
  refine ⟨rat_ternary_diag_forward a b ha hb, ?_⟩
  rintro ⟨hdet, hpos, hhw⟩
  set d : ℤ := diagDetProd a
  have hd_eq : d = a 0 * a 1 * a 2 := by simp [d, diagDetProd, Fin.prod_univ_three]
  have hd_ne : d ≠ 0 := by rw [hd_eq]; exact mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)
  set db : ℤ := diagDetProd b
  have hdb_eq : db = b 0 * b 1 * b 2 := by simp [db, diagDetProd, Fin.prod_univ_three]
  have hdb_ne : db ≠ 0 := by rw [hdb_eq]; exact mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)
  set α : ℤ := -d * a 0
  set β : ℤ := -d * a 1
  set γ : ℤ := -d * b 0
  set δ : ℤ := -d * b 1
  have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hd_ne) (ha 0)
  have hβ : β ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hd_ne) (ha 1)
  have hγ : γ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hd_ne) (hb 0)
  have hδ : δ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hd_ne) (hb 1)
  have hn1 : (-1 : ℤ) ≠ 0 := by decide
  have hprime_id : ∀ (p : ℕ), p.Prime → ∀ c : Fin 3 → ℤ, (∀ i, c i ≠ 0) →
      let dc := diagDetProd c
      hilbertSymPrime p (-dc * c 0) (-dc * c 1) =
        hilbertSymPrime p (-1) (-1) * hilbertSymPrime p dc (-1) * hasseWittPrime p c := by
    intro p hp c hc dc
    have hdc_eq : dc = c 0 * c 1 * c 2 := by simp [dc, diagDetProd, Fin.prod_univ_three]
    have hdc : dc ≠ 0 := by rw [hdc_eq]; exact mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (hc 2)
    have hndc : -dc ≠ 0 := neg_ne_zero.mpr hdc
    have hc01 : c 0 * c 1 ≠ 0 := mul_ne_zero (hc 0) (hc 1)
    have hsq_sym : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → hilbertSymPrime p x y ^ 2 = 1 := fun x y hx hy => by
      rcases (hilbertSymPrime_symm_and_values hp hx hy).left with h | h <;> rw [h] <;> ring
    have hself : ∀ x : ℤ, x ≠ 0 → hilbertSymPrime p x x = hilbertSymPrime p x (-1) := fun x hx => by
      have h := (hilbertSymPrime_bimul_and_sq hp hx hx hx (neg_ne_zero.mpr hx) hx hn1 hx).right.left
      rw [show x * (-1) = -x by ring, (hilbertSymPrime_steinberg hp hx).left] at h
      rcases (hilbertSymPrime_symm_and_values hp hx hx).left with h1 | h1 <;>
        rcases (hilbertSymPrime_symm_and_values hp hx hn1).left with h2 | h2 <;>
        rw [h1, h2] at h ⊢ <;> omega
    have h1 := (hilbertSymPrime_bimul_and_sq hp hndc hndc (hc 0) (mul_ne_zero hndc (hc 1)) hndc
      (hc 1) hndc).left
    have h2 := (hilbertSymPrime_bimul_and_sq hp hndc hndc hndc hndc hndc (hc 1) hndc).right.left
    have h3 := (hilbertSymPrime_bimul_and_sq hp (hc 0) (hc 0) (hc 0) hndc hndc (hc 1)
      hndc).right.left
    have hneg_dc_self : hilbertSymPrime p (-dc) (-dc) =
        hilbertSymPrime p (-1) (-1) * hilbertSymPrime p dc (-1) := by
      rw [hself (-dc) hndc, show -dc = (-1) * dc by ring,
        (hilbertSymPrime_bimul_and_sq hp hn1 hn1 hdc hn1 hn1 hn1 hdc).left]
    have hndc_c01 : hilbertSymPrime p (-dc) (c 0 * c 1) =
        hilbertSymPrime p (c 0) (c 2) * hilbertSymPrime p (c 1) (c 2) := by
      have hmul_c : hilbertSymPrime p (-dc) (c 0 * c 1) =
          hilbertSymPrime p (-1) (c 0 * c 1) * hilbertSymPrime p (c 0 * c 1) (c 0 * c 1) *
            hilbertSymPrime p (c 2) (c 0 * c 1) := by
        rw [show -dc = ((-1) * (c 0 * c 1)) * c 2 by rw [hdc_eq]; ring,
          (hilbertSymPrime_bimul_and_sq hp (mul_ne_zero hn1 hc01)
            (mul_ne_zero hn1 hc01) (hc 2) hc01 hc01 hc01 hc01).left,
          (hilbertSymPrime_bimul_and_sq hp hn1 hn1 hc01 hc01 hc01 hc01 hc01).left]
      rw [hmul_c, hself (c 0 * c 1) hc01,
        (hilbertSymPrime_symm_and_values hp hn1 hc01).right.left,
        show hilbertSymPrime p (c 0 * c 1) (-1) * hilbertSymPrime p (c 0 * c 1) (-1) =
          hilbertSymPrime p (c 0 * c 1) (-1) ^ 2 by ring,
        hsq_sym (c 0 * c 1) (-1) hc01 hn1, one_mul,
        (hilbertSymPrime_bimul_and_sq hp (hc 2) (hc 2) (hc 2) (hc 0) (hc 0) (hc 1)
          (hc 2)).right.left,
        (hilbertSymPrime_symm_and_values hp (hc 2) (hc 0)).right.left,
        (hilbertSymPrime_symm_and_values hp (hc 2) (hc 1)).right.left]
    rw [h1, h2, h3, hasseWittPrime_fin3,
      (hilbertSymPrime_symm_and_values hp (hc 0) hndc).right.left]
    calc
      hilbertSymPrime p (-dc) (-dc) * hilbertSymPrime p (-dc) (c 1) *
          (hilbertSymPrime p (-dc) (c 0) * hilbertSymPrime p (c 0) (c 1)) =
        hilbertSymPrime p (-dc) (-dc) *
          (hilbertSymPrime p (-dc) (c 0) * hilbertSymPrime p (-dc) (c 1)) *
          hilbertSymPrime p (c 0) (c 1) := by ring
      _ = hilbertSymPrime p (-dc) (-dc) * hilbertSymPrime p (-dc) (c 0 * c 1) *
          hilbertSymPrime p (c 0) (c 1) := by
        rw [← (hilbertSymPrime_bimul_and_sq hp hndc hndc hndc (hc 0) (hc 0) (hc 1) hndc).right.left]
      _ = hilbertSymPrime p (-1) (-1) * hilbertSymPrime p dc (-1) *
          (hilbertSymPrime p (c 0) (c 1) * hilbertSymPrime p (c 0) (c 2) *
            hilbertSymPrime p (c 1) (c 2)) := by
        rw [hneg_dc_self, hndc_c01]; ring
  have hfin_eq : ∀ p : ℕ, p.Prime → hilbertSymPrime p α β = hilbertSymPrime p γ δ := by
    intro p hp
    have hsq_p := (rat_square_mul_int_hilbertSym hd_ne hdb_ne hdet).right p hp
    have hnd_eq : ∀ z : ℤ, z ≠ 0 → hilbertSymPrime p (-d) z = hilbertSymPrime p (-db) z := by
      intro z hz
      rw [show -d = (-1) * d by ring, show -db = (-1) * db by ring,
        (hilbertSymPrime_bimul_and_sq hp hn1 hn1 hd_ne hz hz hz hd_ne).left,
        (hilbertSymPrime_bimul_and_sq hp hn1 hn1 hdb_ne hz hz hz hdb_ne).left,
        hsq_p z hz]
    have hγδ_swap : hilbertSymPrime p (-d * b 0) (-d * b 1) =
        hilbertSymPrime p (-db * b 0) (-db * b 1) := by
      have hnd : -d ≠ 0 := neg_ne_zero.mpr hd_ne
      have hndb : -db ≠ 0 := neg_ne_zero.mpr hdb_ne
      rw [(hilbertSymPrime_bimul_and_sq hp hnd hnd (hb 0) (mul_ne_zero hnd (hb 1)) hnd (hb 1)
          hnd).left,
        (hilbertSymPrime_bimul_and_sq hp hndb hndb (hb 0) (mul_ne_zero hndb (hb 1)) hndb (hb 1)
          hndb).left,
        (hilbertSymPrime_bimul_and_sq hp hnd hnd hnd hnd hnd (hb 1) hnd).right.left,
        (hilbertSymPrime_bimul_and_sq hp (hb 0) (hb 0) (hb 0) hnd hnd (hb 1) hnd).right.left,
        (hilbertSymPrime_bimul_and_sq hp hndb hndb hndb hndb hndb (hb 1) hndb).right.left,
        (hilbertSymPrime_bimul_and_sq hp (hb 0) (hb 0) (hb 0) hndb hndb (hb 1) hndb).right.left,
        hnd_eq (-d) hnd, (hilbertSymPrime_symm_and_values hp hndb hnd).right.left,
        hnd_eq (-db) hndb, hnd_eq (b 1) (hb 1),
        (hilbertSymPrime_symm_and_values hp (hb 0) hnd).right.left,
        hnd_eq (b 0) (hb 0), (hilbertSymPrime_symm_and_values hp hndb (hb 0)).right.left]
    simp only [α, β, γ, δ]
    rw [hγδ_swap, hprime_id p hp a ha, hprime_id p hp b hb, hsq_p (-1) hn1, hhw p hp]
  have harch_eq : hilbertSymArch α β = hilbertSymArch γ δ := by
    have hdet_pos : 0 < d * db := by
      rcases hdet with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hr
        exact mul_ne_zero (by exact_mod_cast hd_ne) (by exact_mod_cast hdb_ne) hr
      have hq : (0 : ℚ) < ((d * db : ℤ) : ℚ) := by
        push_cast; rw [hr]; exact mul_self_pos.mpr hr_ne
      exact_mod_cast hq
    have hd_sign : (0 < d ↔ 0 < db) ∧ (d < 0 ↔ db < 0) :=
      ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
       ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
    have harch_form : ∀ c : Fin 3 → ℤ, (∀ i, c i ≠ 0) →
        hilbertSymArch (-diagDetProd c * c 0) (-diagDetProd c * c 1) =
          if diagPosIndex c = 0 ∨ diagPosIndex c = 3 then -1 else 1 := by
      intro c hc
      have hdc : diagDetProd c = c 0 * c 1 * c 2 := by simp [diagDetProd, Fin.prod_univ_three]
      have hpc : diagPosIndex c =
          (if 0 < c 0 then 1 else 0) + (if 0 < c 1 then 1 else 0) +
            (if 0 < c 2 then 1 else 0) := by
        unfold diagPosIndex; rw [Finset.card_filter, Fin.sum_univ_three]
      rw [hdc, hpc]
      unfold hilbertSymArch
      have hneg_lt : ∀ x y z : ℤ, x ≠ 0 → (-(x * y * z) * x < 0 ↔ 0 < y * z) := by
        intro x y z hx
        have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
        have heq : -(x * y * z) * x = -(x ^ 2 * (y * z)) := by ring
        rw [heq]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have h0_iff : -(c 0 * c 1 * c 2) * c 0 < 0 ↔ 0 < c 1 * c 2 := hneg_lt (c 0) (c 1) (c 2) (hc 0)
      have h1_iff : -(c 0 * c 1 * c 2) * c 1 < 0 ↔ 0 < c 0 * c 2 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hneg_lt (c 1) (c 0) (c 2) (hc 1)
      simp only [h0_iff, h1_iff]
      rcases lt_or_gt_of_ne (hc 0) with h0 | h0 <;>
        rcases lt_or_gt_of_ne (hc 1) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hc 2) with h2 | h2 <;>
        simp [h0, h1, h2, not_lt_of_gt, mul_pos_iff]
    have hγδ_arch : hilbertSymArch (-d * b 0) (-d * b 1) =
        hilbertSymArch (-db * b 0) (-db * b 1) := by
      unfold hilbertSymArch
      have hs : ∀ x : ℤ, -d * x < 0 ↔ -db * x < 0 := by
        intro x
        rcases lt_or_gt_of_ne hd_ne with hd_lt | hd_gt
        · have hdb_lt : db < 0 := hd_sign.right.mp hd_lt
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        · have hdb_gt : 0 < db := hd_sign.left.mp hd_gt
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      simp only [hs]
    simp only [α, β, γ, δ]
    rw [hγδ_arch, harch_form a ha, harch_form b hb, hpos]
  have hpure := pure_quat_congruent_of_hilbert hα hβ hγ hδ harch_eq hfin_eq
  have ha_red : IsRatDiagCongruent (fun i => d * a i) ![-α, -β, α * β] := by
    let Sa : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, ((a 0 * a 1 : ℤ) : ℚ)]]
    have hdetS : IsUnit Sa.det := by
      rw [Matrix.det_fin_three]
      simp only [Sa, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
        mul_one]
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast mul_ne_zero (ha 0) (ha 1))
    refine ⟨Sa, hdetS, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Sa, α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceFinMk, ite_true, ite_false,
        Int.cast_mul, Int.cast_neg, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one, Fin.reduceEq, zero_ne_one]
    · ring
    · ring
    · rw [hd_eq]; push_cast; ring
  have hb_red : IsRatDiagCongruent (fun i => d * b i) ![-γ, -δ, γ * δ] := by
    rcases hdet with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact mul_ne_zero (by exact_mod_cast hd_ne) (by exact_mod_cast hdb_ne) hr
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne
    set t : ℚ := (d : ℚ) * (b 0 : ℚ) * (b 1 : ℚ) / r
    have ht_ne : t ≠ 0 := div_ne_zero
      (mul_ne_zero (mul_ne_zero hdq (by exact_mod_cast hb 0)) (by exact_mod_cast hb 1)) hr_ne
    let Sb : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, t]]
    have hdetS : IsUnit Sb.det := by
      rw [Matrix.det_fin_three]
      simp only [Sb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
        mul_one]
      exact isUnit_iff_ne_zero.mpr ht_ne
    refine ⟨Sb, hdetS, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Sb, γ, δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceFinMk, ite_true, ite_false,
        Int.cast_mul, Int.cast_neg, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one, Fin.reduceEq, zero_ne_one]
    · ring
    · ring
    · have hrr : (d : ℚ) * (b 0 : ℚ) * (b 1 : ℚ) * (b 2 : ℚ) = r ^ 2 := by
        have : (db : ℚ) = (b 0 : ℚ) * (b 1 : ℚ) * (b 2 : ℚ) := by
          rw [hdb_eq]; push_cast; ring
        change (d : ℚ) * (db : ℚ) = r * r at hr
        rw [this] at hr
        linear_combination hr
      have hcalc : (d : ℚ) * (b 2 : ℚ) * t ^ 2 =
          ((d : ℚ) ^ 2 * (b 0 : ℚ) * (b 1 : ℚ)) *
            ((d : ℚ) * (b 0 : ℚ) * (b 1 : ℚ) * (b 2 : ℚ)) / r ^ 2 := by
        simp only [t]; ring
      have hgoal : t * ((d : ℚ) * (b 2 : ℚ)) * t = (d : ℚ) * (b 2 : ℚ) * t ^ 2 := by ring
      rw [hgoal, hcalc, hrr, mul_div_cancel_right₀ _ (pow_ne_zero 2 hr_ne)]
      ring
  have hscaled : IsRatDiagCongruent (fun i => d * a i) (fun i => d * b i) :=
    isRatDiagCongruent_trans ha_red
      (isRatDiagCongruent_trans hpure (isRatDiagCongruent_symm hb_red))
  rcases hscaled with ⟨P, hP, hEq⟩
  refine ⟨P, hP, ?_⟩
  ext i j
  have hij := congrArg (fun M => M i j) hEq
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne
  apply mul_left_cancel₀ hdq
  have hL : (d : ℚ) * (P.transpose * Matrix.diagonal (fun k => (a k : ℚ)) * P) i j =
      (P.transpose * Matrix.diagonal (fun k => ((d * a k : ℤ) : ℚ)) * P) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Int.cast_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  have hR : (d : ℚ) * Matrix.diagonal (fun k => (b k : ℚ)) i j =
      Matrix.diagonal (fun k => ((d * b k : ℤ) : ℚ)) i j := by
    simp only [Matrix.diagonal_apply, Int.cast_mul]
    split_ifs <;> ring
  rw [hL, hR]
  exact hij

end Cslib.NumberTheory.HenselAndHilbertSymbol
