/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FormalSeries
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Furstenberg
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Basic

import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Christol

/-!
# Fredholm Characteristic Chasm and Transcendental Lacunary Series

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) transcendence proofs via
Christol's `q`-kernel finiteness criterion:

* **Fredholm characteristic chasm:** The Fredholm series `∑_{k ≥ 0} X^(2^k)` satisfies
  `F^2 + F + X = 0` and is algebraic yet irrational over `(ZMod 2)[X]`, whereas it is
  transcendental over `(ZMod 3)[X]` (via an infinite `3`-kernel witness built from Lifting the
  Exponent for `2^(2 * 3^k) ≡ 1 (mod 3^(k+1))`) and hence transcendental over `ℚ[X]` by clearing
  denominators and reducing modulo `3`.
* **Doubly-exponential lacunary series:** `∑_{k ≥ 0} X^(2^(2^k))` is transcendental over
  `(ZMod 2)[X]` via an infinite `2`-kernel witness.
* **Characteristic-two squares series:** `∑_{m ≥ 0} X^(m^2)` is transcendental over `(ZMod 2)[X]`
  via an infinite `2`-kernel witness.

## Main definitions

* `Cslib.RingTheory.ChristolAutomaticSeries.isPowTwo`,
  `Cslib.RingTheory.ChristolAutomaticSeries.fredholmSeries`: Power-of-two indicator and Fredholm
  series `∑ X^(2^k)`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isDoubleExpTwo`,
  `Cslib.RingTheory.ChristolAutomaticSeries.doubleExpSeries`: Doubly-exponential indicator and
  series `∑ X^(2^(2^k))`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isNatSquare`,
  `Cslib.RingTheory.ChristolAutomaticSeries.squaresSeries`: Perfect-square indicator and series
  `∑ X^(m^2)`.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.isPowTwo_eq_true_iff`,
  `Cslib.RingTheory.ChristolAutomaticSeries.isDoubleExpTwo_eq_true_iff`,
  `Cslib.RingTheory.ChristolAutomaticSeries.isNatSquare_eq_true_iff`: Exact specifications of the
  three computable Boolean indicators.
* `Cslib.RingTheory.ChristolAutomaticSeries.fredholmSeries_zmod2_eq`,
  `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_fredholmSeries_zmod2`,
  `Cslib.RingTheory.ChristolAutomaticSeries.not_isRationalSeries_fredholmSeries_zmod2`:
  Characteristic-two quadratic algebraicity and irrationality of the Fredholm series.
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_fredholmSeries_zmod3`,
  `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_fredholmSeries_rat`:
  Transcendence of the Fredholm series over `(ZMod 3)[X]` and `ℚ[X]`.
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_doubleExpSeries`,
  `Cslib.RingTheory.ChristolAutomaticSeries.not_isAlgebraicSeries_squaresSeries`:
  Transcendence of `doubleExpSeries` and `squaresSeries` over `(ZMod 2)[X]`.

## Implementation notes

* All three positive-characteristic transcendence proofs share a single criterion
  `not_isAlgebraicSeries_of_infinite_qKernel_witness`: exhibit a sequence of `q`-kernel slices
  whose first `1`-entry (above a threshold `n0`) occurs at a strictly increasing sequence of
  indices `N k`.
* Rational-to-`ZMod 3` reduction uses `coeff_sum_range_monomial` to clear rational denominators
  and strip common powers of `3` concisely without duplicating `Finset.sum_eq_single` boilerplate.

## References

* G. Mittag-Leffler, *Sur une transcendante remarquable, découverte par M. Fredholm*,
  *C. R. Acad. Sci. Paris* **110** (1890), 627–629 (reprinted in *Acta Math.* **15** (1891),
  279–280; formal power series transcendence of $\sum X^{2^k}$ over $\mathbb{Q}(X)$ follows from
  P. Fatou, *Séries trigonométriques et séries de Taylor*, *Acta Math.* **30** (1906), 335–400,
  and also from the numerical-value transcendence results of A. J. Kempner, *On Transcendental
  Numbers*, *Trans. Amer. Math. Soc.* **17**(4) (1916), 476–482, and K. Mahler, *Arithmetische
  Eigenschaften der Lösungen einer Klasse von Funktionalgleichungen*, *Math. Ann.* **101** (1929),
  342–366).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ChristolAutomaticSeries

open scoped BigOperators

universe u v

/-! ### Computable indicator predicates and lacunary series definitions -/

/-- Computable Boolean predicate recognizing exact powers of two `n = 2^k` (`k ≥ 0`). -/
@[expose] def isPowTwo (n : ℕ) : Bool :=
  decide (n ≠ 0 ∧ 2 ^ Nat.log2 n = n)

/-- Fredholm series `∑_{k ≥ 0} X^(2^k)` over any commutative ring `R`. -/
@[expose] def fredholmSeries (R : Type u) [CommRing R] : FormalSeries R :=
  ⟨fun n => if isPowTwo n then 1 else 0⟩

/-- Computable Boolean predicate recognizing doubly-exponential powers `n = 2^(2^k)` (`k ≥ 0`). -/
@[expose] def isDoubleExpTwo (n : ℕ) : Bool :=
  isPowTwo n && isPowTwo (Nat.log2 n)

/-- Doubly-exponential lacunary series `∑_{k ≥ 0} X^(2^(2^k))` over `ZMod 2`. -/
@[expose] def doubleExpSeries : FormalSeries (ZMod 2) :=
  ⟨fun n => if isDoubleExpTwo n then 1 else 0⟩

/-- Computable Boolean predicate recognizing perfect squares `n = m^2`. -/
@[expose] def isNatSquare (n : ℕ) : Bool :=
  (List.range (n + 1)).any (fun m => m ^ 2 == n)

/-- Characteristic-two squares series `∑_{m ≥ 0} X^(m^2)` over `ZMod 2`. -/
@[expose] def squaresSeries : FormalSeries (ZMod 2) :=
  ⟨fun n => if isNatSquare n then 1 else 0⟩

private theorem log2_two_pow (m : ℕ) : Nat.log2 (2 ^ m) = m := by
  induction m with
  | zero => rfl
  | succ m _ =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hge : 2 ≤ 2 ^ (m + 1) := by
      rw [pow_succ']
      omega
    rw [Nat.log2_eq_iff (by omega), pow_succ']
    exact ⟨Nat.le_refl _, by omega⟩

/-- Exact specification of `isPowTwo`: `isPowTwo n = true` iff `n` is a power of two. -/
theorem isPowTwo_eq_true_iff (n : ℕ) : isPowTwo n = true ↔ ∃ k : ℕ, n = 2 ^ k := by
  dsimp only [isPowTwo]
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨Nat.log2 n, h.symm⟩
  · rintro ⟨k, rfl⟩
    have hpos : 0 < 2 ^ k := pow_pos (by omega) k
    exact ⟨by omega, by rw [log2_two_pow]⟩

/-- Exact specification of `isDoubleExpTwo`: `isDoubleExpTwo n = true` iff `n = 2 ^ (2 ^ k)`. -/
theorem isDoubleExpTwo_eq_true_iff (n : ℕ) :
    isDoubleExpTwo n = true ↔ ∃ k : ℕ, n = 2 ^ (2 ^ k) := by
  dsimp only [isDoubleExpTwo]
  rw [Bool.and_eq_true, isPowTwo_eq_true_iff, isPowTwo_eq_true_iff]
  constructor
  · rintro ⟨⟨m, rfl⟩, ⟨k, hk⟩⟩
    rw [log2_two_pow] at hk
    exact ⟨k, by rw [hk]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨2 ^ k, rfl⟩, ⟨k, ?_⟩⟩
    rw [log2_two_pow]

/-- Exact specification of `isNatSquare`: `isNatSquare n = true` iff `n = m ^ 2`. -/
theorem isNatSquare_eq_true_iff (n : ℕ) : isNatSquare n = true ↔ ∃ m : ℕ, n = m ^ 2 := by
  dsimp only [isNatSquare]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, _, hm⟩
    exact ⟨m, (beq_iff_eq.mp hm).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, List.mem_range.mpr (by nlinarith), beq_iff_eq.mpr rfl⟩

/-! ### Shared arithmetic, base-change, and infinite-kernel transcendence helpers -/

section TranscendenceHelpers

private def mapSeries {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) :
    FormalSeries R →+* FormalSeries S where
  toFun f := ⟨fun n => φ (f.coeff n)⟩
  map_one' := by
    ext n
    change φ (if n = 0 then 1 else 0) = if n = 0 then 1 else 0
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, map_one]
    · simp only [hn, ↓reduceIte, map_zero]
  map_mul' f g := by
    ext n
    change φ (∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)) =
      ∑ i ∈ Finset.range (n + 1), φ (f.coeff i) * φ (g.coeff (n - i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_mul φ _ _
  map_zero' := FormalSeries.ext <| funext fun _ => map_zero φ
  map_add' _ _ := FormalSeries.ext <| funext fun _ => map_add φ _ _

private theorem mapSeries_evalSeriesPoly {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : Polynomial (Polynomial R)) (f : FormalSeries R) :
    mapSeries φ (evalSeriesPoly P f) =
      evalSeriesPoly (P.map (Polynomial.mapRingHom φ)) (mapSeries φ f) := by
  dsimp only [evalSeriesPoly]
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
  have hcomp : (mapSeries φ).comp polyToSeries = polyToSeries.comp (Polynomial.mapRingHom φ) := by
    refine RingHom.ext fun p => FormalSeries.ext (funext fun n => ?_)
    change φ ((polyToSeries p).coeff n) = (polyToSeries (p.map φ)).coeff n
    rw [(polyToSeries_spec (R := R)).coeff, (polyToSeries_spec (R := S)).coeff,
      Polynomial.coeff_map]
  rw [hcomp]

private theorem two_pow_lte_three (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℕ, ¬ 3 ∣ u ∧ 2 ^ (2 * 3 ^ (k - 1)) = 1 + u * 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact ⟨1, by omega, by norm_num⟩
    | succ m' =>
      obtain ⟨u, hu, heq⟩ := ih (Nat.succ_pos m')
      simp only [Nat.add_sub_cancel] at heq
      set a := 3 ^ (m' + 1)
      have ha3 : 3 ∣ a := dvd_pow_self 3 (Nat.succ_ne_zero m')
      have hpow_eq : 2 ^ (2 * 3 ^ (m' + 1)) = (2 ^ (2 * 3 ^ m')) ^ 3 := by
        rw [← pow_mul]
        congr 1
        rw [pow_succ]
        ring
      have hcube : (1 + u * a) ^ 3 = 1 + (u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) * 3 ^ (m' + 2) := by
        have h3a : 3 * a = 3 ^ (m' + 2) := (pow_succ' 3 (m' + 1)).symm
        have ha2_div : (a ^ 2 / 3) * 3 = a ^ 2 :=
          Nat.div_mul_cancel (dvd_trans ha3 (dvd_pow_self a (by norm_num : 2 ≠ 0)))
        calc (1 + u * a) ^ 3
            = 1 + u * (3 * a) + u ^ 2 * a * (3 * a) + u ^ 3 * (a ^ 2 * a) := by ring
          _ = 1 + u * (3 * a) + u ^ 2 * a * (3 * a) + u ^ 3 * ((a ^ 2 / 3) * 3 * a) := by
              rw [ha2_div]
          _ = 1 + (u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) * (3 * a) := by ring
          _ = 1 + (u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) * 3 ^ (m' + 2) := by rw [h3a]
      set u' := u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)
      have h3_div_a2 : 3 ∣ a ^ 2 / 3 := by
        rcases ha3 with ⟨c, hc⟩
        refine ⟨c ^ 2, ?_⟩
        rw [hc]
        have h1 : (3 * c) ^ 2 = 3 * (3 * c ^ 2) := by ring
        rw [h1, Nat.mul_div_right _ (by omega)]
      have hu' : ¬ 3 ∣ u' := fun hdvd => hu <| by
        have hrest : 3 ∣ u ^ 2 * a + u ^ 3 * (a ^ 2 / 3) :=
          dvd_add (dvd_mul_of_dvd_right ha3 _) (dvd_mul_of_dvd_right h3_div_a2 _)
        have hsub : u' = u + (u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) := by ring
        rw [hsub] at hdvd
        exact (Nat.dvd_add_left hrest).mp hdvd
      refine ⟨u', hu', ?_⟩
      change 2 ^ (2 * 3 ^ (m' + 1)) = 1 + u' * 3 ^ (m' + 2)
      rw [hpow_eq, heq, hcube]

private theorem two_pow_mod_three_pow_dvd (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, 2 ^ m % 3 ^ k = 1 → 2 * 3 ^ (k - 1) ∣ m := by
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      intro m hm
      simp only [Nat.sub_self, pow_zero, mul_one] at hm ⊢
      by_contra hodd
      have hmod2 : m % 2 = 1 := by omega
      have hpow : 2 ^ m % 3 = 2 := by
        have hm_eq : m = 2 * (m / 2) + 1 := by omega
        rw [hm_eq, pow_succ, pow_mul]
        have h4 : (2 ^ 2) ^ (m / 2) % 3 = 1 := by
          rw [Nat.pow_mod]
          norm_num
        rw [Nat.mul_mod, h4]
      omega
    | succ j' =>
      intro m hm
      -- Induct down to `3 ^ (j' + 1)`, then lift the quotient divisibility by 3 via LTE.
      have hdiv_step : 3 ^ (j' + 1) ∣ 3 ^ (j' + 2) := pow_dvd_pow 3 (by omega)
      have hm_prev : 2 ^ m % 3 ^ (j' + 1) = 1 := by
        have h1 : 2 ^ m % 3 ^ (j' + 1) = (2 ^ m % 3 ^ (j' + 2)) % 3 ^ (j' + 1) :=
          (Nat.mod_mod_of_dvd (2 ^ m) hdiv_step).symm
        have hlt1 : 1 < 3 ^ (j' + 1) := by
          have : 3 ^ 1 ≤ 3 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [h1, hm, Nat.mod_eq_of_lt hlt1]
      obtain ⟨c, hc⟩ := ih (Nat.succ_pos j') m hm_prev
      simp only [Nat.add_sub_cancel] at hc
      obtain ⟨u, hu, heq⟩ := two_pow_lte_three (j' + 1) (Nat.succ_pos j')
      simp only [Nat.add_sub_cancel] at heq
      have hlin : ∀ t : ℕ, (1 + u * 3 ^ (j' + 1)) ^ t % 3 ^ (j' + 2) =
          (1 + t * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) := by
        intro t
        induction t with
        | zero => simp only [pow_zero, zero_mul, add_zero]
        | succ t iht =>
          rw [pow_succ, Nat.mul_mod, iht, ← Nat.mul_mod]
          have hexp : (1 + t * u * 3 ^ (j' + 1)) * (1 + u * 3 ^ (j' + 1)) =
              1 + (t + 1) * u * 3 ^ (j' + 1) + t * u ^ 2 * (3 ^ (j' + 1)) ^ 2 := by ring
          have hdvd2 : 3 ^ (j' + 2) ∣ t * u ^ 2 * (3 ^ (j' + 1)) ^ 2 := by
            refine dvd_mul_of_dvd_right ?_ _
            rw [← pow_mul]
            exact pow_dvd_pow 3 (by omega)
          rw [hexp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd2, add_zero, Nat.mod_mod]
      have hm_mod : (1 + c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) = 1 := by
        rw [← hlin c, ← heq, ← pow_mul, ← hc, hm]
      have h3_dvd_cu : 3 ^ (j' + 2) ∣ c * u * 3 ^ (j' + 1) := by
        have hlt : 1 < 3 ^ (j' + 2) := by
          have : 3 ^ 1 ≤ 3 ^ (j' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hmod0 : (c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) = 0 := by
          have h1 := hm_mod
          rw [Nat.add_mod, Nat.mod_eq_of_lt hlt] at h1
          have hlt2 := Nat.mod_lt (c * u * 3 ^ (j' + 1)) (by omega : 0 < 3 ^ (j' + 2))
          by_cases hz : (c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) = 0
          · exact hz
          · have hsum_lt : 1 + (c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) ≤ 3 ^ (j' + 2) := by omega
            rcases lt_or_eq_of_le hsum_lt with hlt3 | heq3
            · rw [Nat.mod_eq_of_lt hlt3] at h1
              omega
            · rw [heq3, Nat.mod_self] at h1
              omega
        exact Nat.dvd_of_mod_eq_zero hmod0
      have h3_dvd : 3 ∣ c * u := by
        rcases h3_dvd_cu with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have hpos : 0 < 3 ^ (j' + 1) := pow_pos (by omega) (j' + 1)
        have hmul : c * u * 3 ^ (j' + 1) = (3 * w) * 3 ^ (j' + 1) := by
          rw [hw, pow_succ']
          ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      rcases (Nat.prime_three.dvd_mul.mp h3_dvd).resolve_right hu with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      change m = 2 * 3 ^ (j' + 1) * d
      rw [hc, hd, pow_succ]
      ring

private theorem strip_factor_three :
    ∀ (n : ℕ) (Q : Polynomial (Polynomial ℤ)) (j0 i0 : ℕ),
      ((Q.coeff j0).coeff i0).natAbs = n →
      (Q.coeff j0).coeff i0 ≠ 0 →
      evalSeriesPoly Q (fredholmSeries ℤ) = 0 →
      ∃ Q' : Polynomial (Polynomial ℤ),
        (∃ j i : ℕ, ¬ (3 : ℤ) ∣ (Q'.coeff j).coeff i) ∧
        evalSeriesPoly Q' (fredholmSeries ℤ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q j0 i0 habs hc_ne hQ0
    by_cases hnot : ∃ j i : ℕ, ¬ (3 : ℤ) ∣ (Q.coeff j).coeff i
    · exact ⟨Q, hnot, hQ0⟩
    · push Not at hnot
      -- Divide every coefficient of `Q` by `3` and recurse on the strictly smaller `natAbs`.
      let div3Poly : Polynomial ℤ → Polynomial ℤ := fun p =>
        ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (p.coeff i / 3)
      have hdiv3_mul : ∀ p : Polynomial ℤ, (∀ i, (3 : ℤ) ∣ p.coeff i) →
          Polynomial.C (3 : ℤ) * div3Poly p = p := fun p hp => by
        ext i
        rw [Polynomial.coeff_C_mul]
        dsimp only [div3Poly]
        rw [coeff_sum_range_monomial]
        by_cases hi : i < p.natDegree + 1
        · simp only [hi, ↓reduceIte]
          exact Int.mul_ediv_cancel' (hp i)
        · simp only [hi, ↓reduceIte, mul_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      let Q1 : Polynomial (Polynomial ℤ) :=
        ∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial j (div3Poly (Q.coeff j))
      have hQ_eq : Polynomial.C (Polynomial.C (3 : ℤ)) * Q1 = Q := by
        ext j i
        rw [Polynomial.coeff_C_mul]
        dsimp only [Q1]
        rw [coeff_sum_range_monomial]
        by_cases hj : j < Q.natDegree + 1
        · simp only [hj, ↓reduceIte]
          exact congrArg (fun p => p.coeff i) (hdiv3_mul (Q.coeff j) (hnot j))
        · simp only [hj, ↓reduceIte, mul_zero, Polynomial.coeff_zero]
          have hzero : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, Polynomial.coeff_zero]
      have hQ1_eval : evalSeriesPoly Q1 (fredholmSeries ℤ) = 0 := by
        have h1 :
            polyToSeries (Polynomial.C (3 : ℤ)) * evalSeriesPoly Q1 (fredholmSeries ℤ) = 0 := by
          have h2 := congrArg (fun R => evalSeriesPoly R (fredholmSeries ℤ)) hQ_eq
          dsimp only [evalSeriesPoly] at h2 hQ0 ⊢
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C] at h2
          rw [h2, hQ0]
        have h3_ne : polyToSeries (Polynomial.C (3 : ℤ)) ≠ 0 := fun h0 => by
          have hc := congrArg (fun s => s.coeff 0) h0
          rw [(polyToSeries_spec (R := ℤ)).coeff, Polynomial.coeff_C_zero,
            formalSeries_coeff_zero] at hc
          omega
        exact (mul_eq_zero.mp h1).resolve_left h3_ne
      have hc1_eq : (Q1.coeff j0).coeff i0 = (Q.coeff j0).coeff i0 / 3 := by
        have h3mul := congrArg (fun R => (R.coeff j0).coeff i0) hQ_eq
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at h3mul
        omega
      rcases hnot j0 i0 with ⟨w, hw⟩
      have hw_ne : w ≠ 0 := fun hw0 => hc_ne (by rw [hw, hw0, mul_zero])
      have hc1_ne : (Q1.coeff j0).coeff i0 ≠ 0 := by
        rw [hc1_eq, hw, Int.mul_ediv_cancel_left _ (by omega)]
        exact hw_ne
      have habs_lt : ((Q1.coeff j0).coeff i0).natAbs < n := by
        rw [← habs, hc1_eq, hw, Int.mul_ediv_cancel_left _ (by omega), Int.natAbs_mul]
        have hw_pos : 0 < w.natAbs := Int.natAbs_pos.mpr hw_ne
        have h3abs : (3 : ℤ).natAbs = 3 := rfl
        rw [h3abs]
        omega
      exact ih ((Q1.coeff j0).coeff i0).natAbs habs_lt Q1 j0 i0 rfl hc1_ne hQ1_eval

private theorem two_pow_dvd_consec_even {k a b : ℕ} (hk : 1 ≤ k) (ha : 2 ∣ a) (hb : 2 ∣ b)
    (hdiff : a + 2 = b) (hdvd : 2 ^ (k + 1) ∣ a * b) :
    2 ^ k ∣ a ∨ 2 ^ k ∣ b := by
  rcases ha with ⟨a', rfl⟩
  rcases hb with ⟨b', rfl⟩
  have hdvd' : 2 ^ (k - 1) ∣ a' * b' := by
    rcases hdvd with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hpow : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have : k + 1 = 2 + (k - 1) := by omega
      rw [this, pow_add]
      norm_num
    have hmul : 4 * (a' * b') = 4 * (2 ^ (k - 1) * w) := by
      calc 4 * (a' * b') = 2 * a' * (2 * b') := by ring
        _ = 2 ^ (k + 1) * w := hw
        _ = 4 * (2 ^ (k - 1) * w) := by
            rw [hpow]
            ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) hmul
  have hside : ∀ x y : ℕ, 2 ^ (k - 1) ∣ x * y → x % 2 = 1 → 2 ^ k ∣ 2 * y := fun x y hxy hodd => by
    have hcop : Nat.Coprime (2 ^ (k - 1)) x :=
      Nat.Coprime.pow_left (k - 1) (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
    rcases hcop.dvd_of_dvd_mul_left hxy with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = 1 + (k - 1) := by omega
      conv_lhs => rw [this]
      rw [pow_add, pow_one]
    rw [hw, hpow]
    ring
  by_cases ha_odd : a' % 2 = 1
  · exact Or.inr (hside a' b' hdvd' ha_odd)
  · have hb_odd : b' % 2 = 1 := by omega
    have hdvd_comm : 2 ^ (k - 1) ∣ b' * a' := mul_comm a' b' ▸ hdvd'
    exact Or.inl (hside b' a' hdvd_comm hb_odd)

private theorem not_isAlgebraicSeries_of_infinite_qKernel_witness {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} {n0 : ℕ} (g : ℕ → (ℕ → F)) (N : ℕ → ℕ)
    (hmem : ∀ k : ℕ, g k ∈ seriesQKernel (Fintype.card F) f)
    (hN_ge : ∀ k : ℕ, n0 ≤ N k)
    (hN_strict : StrictMono N)
    (hone : ∀ k : ℕ, g k (N k) = 1)
    (hzero : ∀ k n : ℕ, n0 ≤ n → n < N k → g k n = 0) :
    ¬ IsAlgebraicSeries f := by
  intro halg
  have hiff := christol_four_way_algebraic_iff f
  have hfin : (seriesQKernel (Fintype.card F) f).Finite :=
    hiff.ore_iff_finite_qKernel.mp (hiff.algebraic_iff_ore.mp halg)
  have hinj : Function.Injective g := by
    intro k1 k2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hone k1
      have h0 := hzero k2 (N k1) (hN_ge k1) (hN_strict hlt)
      rw [heq] at h1
      rw [h1] at h0
      exact one_ne_zero h0
    · have h1 := hone k2
      have h0 := hzero k1 (N k2) (hN_ge k2) (hN_strict hgt)
      rw [heq] at h0
      rw [h1] at h0
      exact one_ne_zero h0
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

end TranscendenceHelpers

/-! ### Fredholm characteristic chasm (`ZMod 2` vs. `ZMod 3` and `ℚ`) -/

/-- Exact characteristic-two quadratic equation `F^2 + F + X = 0` for `fredholmSeries (ZMod 2)`. -/
theorem fredholmSeries_zmod2_eq :
    (fredholmSeries (ZMod 2)) ^ 2 + fredholmSeries (ZMod 2) + seriesX = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq :
      (fredholmSeries (ZMod 2)) ^ 2 = seriesDilate 2 (by omega) (fredholmSeries (ZMod 2)) := by
    simpa only [ZMod.card, pow_one] using
      formalSeries_pow_card_pow_eq_dilate (fredholmSeries (ZMod 2)) 1
  rw [hsq]
  ext n
  rw [formalSeries_coeff_add, formalSeries_coeff_add, formalSeries_coeff_zero]
  dsimp only [seriesDilate, fredholmSeries, seriesX]
  match n with
  | 0 =>
    have hp0 : isPowTwo 0 = false := rfl
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div, hp0, Bool.false_eq_true, Nat.zero_ne_one,
      add_zero]
  | 1 =>
    have hnd : ¬ 2 ∣ 1 := by omega
    have hp1 : isPowTwo 1 = true := rfl
    simp only [hnd, ↓reduceIte, hp1, zero_add]
    rfl
  | m + 2 =>
    have hne1 : m + 2 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, add_zero]
    have hiff : (2 ∣ m + 2 ∧ isPowTwo ((m + 2) / 2) = true) ↔ isPowTwo (m + 2) = true := by
      rw [isPowTwo_eq_true_iff, isPowTwo_eq_true_iff]
      constructor
      · rintro ⟨⟨t, ht⟩, ⟨k, hk⟩⟩
        rw [ht, Nat.mul_div_right t (by omega)] at hk
        exact ⟨k + 1, by rw [pow_succ', ht, hk]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
          simp only [pow_zero] at hk
          omega
        | succ k' =>
          rw [pow_succ'] at hk
          refine ⟨⟨2 ^ k', hk⟩, ⟨k', ?_⟩⟩
          rw [hk, Nat.mul_div_right _ (by omega)]
    by_cases h1 : isPowTwo (m + 2) = true
    · obtain ⟨hd, h2⟩ := hiff.mpr h1
      simp only [hd, h1, h2, ↓reduceIte]
      rfl
    · have hnot : ¬ (2 ∣ m + 2 ∧ isPowTwo ((m + 2) / 2) = true) := fun h => h1 (hiff.mp h)
      by_cases hd : 2 ∣ m + 2
      · have h2 : isPowTwo ((m + 2) / 2) = false := by
          cases hval : isPowTwo ((m + 2) / 2)
          · rfl
          · exact False.elim (hnot ⟨hd, hval⟩)
        simp only [hd, h1, h2, Bool.false_eq_true, ↓reduceIte, add_zero]
      · simp only [hd, h1, Bool.false_eq_true, ↓reduceIte, zero_add]

/-- The Fredholm series `∑ X^(2^k)` is algebraic over `(ZMod 2)[X]`. -/
theorem isAlgebraicSeries_fredholmSeries_zmod2 :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries (fredholmSeries (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isAlgebraicSeries_of_trinomial_eq (a := 1) (b := 1) (c := Polynomial.X) (d := 2)
    (le_refl 2) one_ne_zero
    (by simpa only [map_one, one_mul, (polyToSeries_spec (R := ZMod 2)).map_X] using
      fredholmSeries_zmod2_eq)

/-- The Fredholm series `∑ X^(2^k)` is not rational over `(ZMod 2)[X]`. -/
theorem not_isRationalSeries_fredholmSeries_zmod2 :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsRationalSeries (fredholmSeries (ZMod 2)) := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨A, C, hC_ne, hCA⟩
  have hpoly0 : A ^ 2 + A * C + Polynomial.X * C ^ 2 = 0 := by
    apply (polyToSeries_spec (R := ZMod 2)).injective
    rw [map_zero, map_add, map_add, map_pow, map_mul, map_mul, map_pow,
      (polyToSeries_spec (R := ZMod 2)).map_X, ← hCA]
    have hfac :
        (polyToSeries C * fredholmSeries (ZMod 2)) ^ 2 +
            polyToSeries C * fredholmSeries (ZMod 2) * polyToSeries C +
            seriesX * polyToSeries C ^ 2 =
          polyToSeries C ^ 2 *
            ((fredholmSeries (ZMod 2)) ^ 2 + fredholmSeries (ZMod 2) + seriesX) := by ring
    rw [hfac, fredholmSeries_zmod2_eq, mul_zero]
  by_cases hA : A = 0
  · subst hA
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, zero_add] at hpoly0
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hC_ne) hpoly0
  · -- Compare polynomial degrees: `2 deg A`, `deg A + deg C`, and `1 + 2 deg C` have a unique max.
    have hdegA2 : (A ^ 2).natDegree = 2 * A.natDegree := by
      rw [sq, Polynomial.natDegree_mul hA hA]
      omega
    have hdegAC : (A * C).natDegree = A.natDegree + C.natDegree :=
      Polynomial.natDegree_mul hA hC_ne
    have hdegXC2 : (Polynomial.X * C ^ 2).natDegree = 1 + 2 * C.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hC_ne),
        Polynomial.natDegree_X, sq, Polynomial.natDegree_mul hC_ne hC_ne]
      omega
    by_cases hle : A.natDegree ≤ C.natDegree
    · have hlt : (A ^ 2 + A * C).natDegree < (Polynomial.X * C ^ 2).natDegree := by
        have h1 := Polynomial.natDegree_add_le (A ^ 2) (A * C)
        omega
      have hdeg_sum := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
      rw [hpoly0, Polynomial.natDegree_zero, hdegXC2] at hdeg_sum
      omega
    · have hlt : (A * C + Polynomial.X * C ^ 2).natDegree < (A ^ 2).natDegree := by
        have h1 := Polynomial.natDegree_add_le (A * C) (Polynomial.X * C ^ 2)
        omega
      have hrearr : A ^ 2 + A * C + Polynomial.X * C ^ 2 =
          A ^ 2 + (A * C + Polynomial.X * C ^ 2) := add_assoc _ _ _
      have hdeg_sum := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
      rw [← hrearr, hpoly0, Polynomial.natDegree_zero, hdegA2] at hdeg_sum
      omega

/-- The Fredholm series `∑ X^(2^k)` is transcendental over `(ZMod 3)[X]` (by exhibiting an
infinite `3`-kernel via Lifting the Exponent and applying Christol's theorem). -/
theorem not_isAlgebraicSeries_fredholmSeries_zmod3 :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ¬ IsAlgebraicSeries (fredholmSeries (ZMod 3)) := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let g : ℕ → (ℕ → ZMod 3) := fun k n => (fredholmSeries (ZMod 3)).coeff (3 ^ (k + 1) * n + 1)
  let N : ℕ → ℕ := fun k => (2 ^ (2 * 3 ^ k) - 1) / 3 ^ (k + 1)
  have hg_mem :
      ∀ k : ℕ, g k ∈ seriesQKernel (Fintype.card (ZMod 3)) (fredholmSeries (ZMod 3)) := fun k => by
    rw [ZMod.card]
    refine ⟨k + 1, 1, ?_, rfl⟩
    have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Pin `N k` to the exact LTE quotient so `3 ^ (k + 1) * N k + 1 = 2 ^ (2 * 3 ^ k)`.
  have hN_spec : ∀ k : ℕ, 1 ≤ N k ∧ 3 ^ (k + 1) * N k + 1 = 2 ^ (2 * 3 ^ k) := fun k => by
    obtain ⟨u, hu, heq⟩ := two_pow_lte_three (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at heq
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      exact hu (hu0 ▸ dvd_zero 3)
    have hN_eq : N k = u := by
      dsimp only [N]
      have hsub : 2 ^ (2 * 3 ^ k) - 1 = u * 3 ^ (k + 1) := by omega
      rw [hsub, Nat.mul_div_cancel u (pow_pos (by omega) (k + 1))]
    rw [hN_eq]
    exact ⟨hu_pos, by linarith⟩
  have hg_one : ∀ k : ℕ, g k (N k) = 1 := fun k => by
    dsimp only [g, fredholmSeries]
    rw [(hN_spec k).right]
    have hpt : isPowTwo (2 ^ (2 * 3 ^ k)) = true := (isPowTwo_eq_true_iff _).mpr ⟨2 * 3 ^ k, rfl⟩
    simp only [hpt, ↓reduceIte]
  -- Show no smaller positive index `n < N k` hits a power of two modulo `3 ^ (k + 1)`.
  have hg_zero : ∀ k n : ℕ, 1 ≤ n → n < N k → g k n = 0 := fun k n hn1 hnlt => by
    dsimp only [g, fredholmSeries]
    have hnot : isPowTwo (3 ^ (k + 1) * n + 1) = false := by
      cases hval : isPowTwo (3 ^ (k + 1) * n + 1)
      · rfl
      · exfalso
        obtain ⟨m, hm⟩ := (isPowTwo_eq_true_iff _).mp hval
        have hlt1 : 1 < 3 ^ (k + 1) := by
          have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hmod : 2 ^ m % 3 ^ (k + 1) = 1 := by
          rw [← hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
        have hdvd : 2 * 3 ^ k ∣ m := by
          have := two_pow_mod_three_pow_dvd (k + 1) (Nat.succ_pos k) m hmod
          simpa only [Nat.add_sub_cancel] using this
        have hm_pos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero] at hm
          have : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by omega)
          nlinarith
        have hpow_le : 2 ^ (2 * 3 ^ k) ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd hm_pos hdvd)
        rw [← (hN_spec k).right, ← hm] at hpow_le
        have hpos : 0 < 3 ^ (k + 1) := pow_pos (by omega) (k + 1)
        nlinarith
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  have hN_strict : StrictMono N := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h1 := (hN_spec k).right
    have h2 := (hN_spec (k + 1)).right
    have hpos : 1 ≤ N k := (hN_spec k).left
    have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← pow_mul]
      congr 1
      rw [pow_succ]
      ring
    have h3k_pos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by omega)
    have hcub : 3 * 3 ^ (k + 1) * N (k + 1) + 1 = (3 ^ (k + 1) * N k + 1) ^ 3 := by
      rw [← pow_succ', h2, hpow, ← h1]
    set a := 3 ^ (k + 1) * N k
    have ha_pos : 1 ≤ a := Nat.mul_pos h3k_pos hpos
    have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
    rw [hexp] at hcub
    have hgt : 3 * a < 3 * 3 ^ (k + 1) * N (k + 1) := by
      have hsq : 1 ≤ a ^ 2 := by nlinarith
      omega
    have hlt_mul : 3 * 3 ^ (k + 1) * N k < 3 * 3 ^ (k + 1) * N (k + 1) := by
      dsimp only [a] at hgt
      linarith
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  exact not_isAlgebraicSeries_of_infinite_qKernel_witness (n0 := 1) g N hg_mem
    (fun k => (hN_spec k).left) hN_strict hg_one hg_zero

private theorem mapSeries_fredholmSeries_int (R : Type u) [CommRing R] :
    mapSeries (Int.castRingHom R) (fredholmSeries ℤ) = fredholmSeries R := by
  ext n
  dsimp only [mapSeries, fredholmSeries]
  change (Int.castRingHom R) (if isPowTwo n = true then 1 else 0) = _
  split_ifs <;> simp only [map_one, map_zero]

/-- The Fredholm series `∑ X^(2^k)` is transcendental over `ℚ[X]` (by clearing denominators to
`ℤ[X][Y]`, stripping common factors of `3`, and reducing modulo `3`). -/
theorem not_isAlgebraicSeries_fredholmSeries_rat : ¬ IsAlgebraicSeries (fredholmSeries ℚ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rintro ⟨P, hP_ne, hPf⟩
  -- Step 1: Clear all rational denominators in `P ∈ ℚ[X][Y]` to lift to `PZ ∈ ℤ[X][Y]`.
  let D : ℕ :=
    ∏ j ∈ Finset.range (P.natDegree + 1),
      ∏ i ∈ Finset.range ((P.coeff j).natDegree + 1), ((P.coeff j).coeff i).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => ((P.coeff j).coeff i).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  have hden_dvd : ∀ (j i : ℕ), j ≤ P.natDegree → i ≤ (P.coeff j).natDegree →
      ((P.coeff j).coeff i).den ∣ D := fun j i hj hi => by
    have h1 : ((P.coeff j).coeff i).den ∣
        ∏ i' ∈ Finset.range ((P.coeff j).natDegree + 1), ((P.coeff j).coeff i').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have h2 :
        (∏ i' ∈ Finset.range ((P.coeff j).natDegree + 1), ((P.coeff j).coeff i').den) ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact dvd_trans h1 h2
  let liftCoeff : ℕ → ℕ → ℤ := fun j i =>
    ((D / ((P.coeff j).coeff i).den : ℕ) : ℤ) * ((P.coeff j).coeff i).num
  let PZ : Polynomial (Polynomial ℤ) :=
    ∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j
        (∑ i ∈ Finset.range ((P.coeff j).natDegree + 1), Polynomial.monomial i (liftCoeff j i))
  have hPZ_map : PZ.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      Polynomial.C (Polynomial.C (D : ℚ)) * P := by
    ext j i
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    change ((PZ.coeff j).coeff i : ℚ) = (D : ℚ) * (P.coeff j).coeff i
    dsimp only [PZ]
    rw [coeff_sum_range_monomial]
    by_cases hj : j < P.natDegree + 1
    · simp only [hj, ↓reduceIte]
      rw [coeff_sum_range_monomial]
      by_cases hi : i < (P.coeff j).natDegree + 1
      · simp only [hi, ↓reduceIte]
        dsimp only [liftCoeff]
        have hdvd := hden_dvd j i (by omega) (by omega)
        have hq := ((P.coeff j).coeff i).mul_den_eq_num
        have hdiv_cast : ((D / ((P.coeff j).coeff i).den : ℕ) : ℚ) *
            (((P.coeff j).coeff i).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [Int.cast_mul, Int.cast_natCast, ← hq]
        calc ((D / ((P.coeff j).coeff i).den : ℕ) : ℚ) *
              ((P.coeff j).coeff i * (((P.coeff j).coeff i).den : ℚ))
            = ((D / ((P.coeff j).coeff i).den : ℕ) : ℚ) *
                (((P.coeff j).coeff i).den : ℚ) * (P.coeff j).coeff i := by ring
          _ = (D : ℚ) * (P.coeff j).coeff i := by rw [hdiv_cast]
      · simp only [hi, ↓reduceIte, Int.cast_zero]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · simp only [hj, ↓reduceIte, Polynomial.coeff_zero, Int.cast_zero]
      have hzero : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, Polynomial.coeff_zero, mul_zero]
  have hPZ_ne : PZ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hPZ_map
    have hC_ne : Polynomial.C (Polynomial.C (D : ℚ)) ≠ 0 := fun hC0 => by
      have h1 := congrArg (fun R => (R.coeff 0).coeff 0) hC0
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h1
      exact hD_ne h1
    exact mul_ne_zero hC_ne hP_ne hPZ_map.symm
  -- Step 2: Verify `PZ` annihilates `fredholmSeries ℤ`, strip factors of `3`, and reduce mod `3`.
  have hPZ_eval : evalSeriesPoly PZ (fredholmSeries ℤ) = 0 := by
    ext n
    apply Int.cast_injective (α := ℚ)
    rw [formalSeries_coeff_zero, Int.cast_zero]
    have h1 := congrArg (fun s => s.coeff n)
      (mapSeries_evalSeriesPoly (Int.castRingHom ℚ) PZ (fredholmSeries ℤ))
    rw [hPZ_map, mapSeries_fredholmSeries_int ℚ] at h1
    change ((evalSeriesPoly PZ (fredholmSeries ℤ)).coeff n : ℚ) =
      (evalSeriesPoly (Polynomial.C (Polynomial.C (D : ℚ)) * P) (fredholmSeries ℚ)).coeff n
      at h1
    rw [h1]
    dsimp only [evalSeriesPoly] at hPf ⊢
    rw [Polynomial.eval₂_mul, hPf, mul_zero, formalSeries_coeff_zero]
  have hex_nz : ∃ j0 i0 : ℕ, (PZ.coeff j0).coeff i0 ≠ 0 :=
    ⟨PZ.natDegree, (PZ.coeff PZ.natDegree).natDegree,
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPZ_ne)⟩
  rcases hex_nz with ⟨j0, i0, hc_ne⟩
  obtain ⟨Q', ⟨j1, i1, hndvd3⟩, hQ'_eval⟩ :=
    strip_factor_three ((PZ.coeff j0).coeff i0).natAbs PZ j0 i0 rfl hc_ne hPZ_eval
  let P3 : Polynomial (Polynomial (ZMod 3)) :=
    Q'.map (Polynomial.mapRingHom (Int.castRingHom (ZMod 3)))
  have hP3_ne : P3 ≠ 0 := fun h0 => by
    have h1 := congrArg (fun R => (R.coeff j1).coeff i1) h0
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Polynomial.coeff_zero, Polynomial.coeff_zero] at h1
    change (((Q'.coeff j1).coeff i1 : ℤ) : ZMod 3) = 0 at h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact hndvd3 h1
  have hP3_eval : evalSeriesPoly P3 (fredholmSeries (ZMod 3)) = 0 := by
    have h1 := mapSeries_evalSeriesPoly (Int.castRingHom (ZMod 3)) Q' (fredholmSeries ℤ)
    rw [hQ'_eval, map_zero, mapSeries_fredholmSeries_int (ZMod 3)] at h1
    exact h1.symm
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact not_isAlgebraicSeries_fredholmSeries_zmod3 ⟨P3, hP3_ne, hP3_eval⟩

/-! ### Doubly-exponential and squares transcendence over `ZMod 2` -/

/-- The doubly-exponential lacunary series `∑ X^(2^(2^k))` is transcendental over `(ZMod 2)[X]`. -/
theorem not_isAlgebraicSeries_doubleExpSeries :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsAlgebraicSeries doubleExpSeries := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h : ℕ → (ℕ → ZMod 2) := fun m n => doubleExpSeries.coeff (2 ^ (2 ^ (m + 1) + 1) * n + 0)
  let N : ℕ → ℕ := fun m => 2 ^ (2 ^ (m + 1) - 1)
  have hh_mem : ∀ m : ℕ, h m ∈ seriesQKernel (Fintype.card (ZMod 2)) doubleExpSeries := fun m => by
    rw [ZMod.card]
    exact ⟨2 ^ (m + 1) + 1, 0, pow_pos (by omega) _, rfl⟩
  have hprod_eq : ∀ m : ℕ, 2 ^ (2 ^ (m + 1) + 1) * N m = 2 ^ (2 ^ (m + 2)) := fun m => by
    dsimp only [N]
    rw [← pow_add]
    congr 1
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
    have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
    omega
  have hh_one : ∀ m : ℕ, h m (N m) = 1 := fun m => by
    dsimp only [h, doubleExpSeries]
    rw [add_zero, hprod_eq m]
    have ht : isDoubleExpTwo (2 ^ (2 ^ (m + 2))) = true :=
      (isDoubleExpTwo_eq_true_iff _).mpr ⟨m + 2, rfl⟩
    simp only [ht, ↓reduceIte]
  -- Any nonzero multiple `2 ^ (2 ^ (m + 1) + 1) * n` that is doubly exponential forces `n ≥ N m`.
  have hh_zero : ∀ m n : ℕ, 0 ≤ n → n < N m → h m n = 0 := fun m n _ hn => by
    dsimp only [h, doubleExpSeries]
    have hnot : isDoubleExpTwo (2 ^ (2 ^ (m + 1) + 1) * n + 0) = false := by
      cases hval : isDoubleExpTwo (2 ^ (2 ^ (m + 1) + 1) * n + 0)
      · rfl
      · exfalso
        obtain ⟨k, hk⟩ := (isDoubleExpTwo_eq_true_iff _).mp hval
        rw [add_zero] at hk
        have hn_pos : 1 ≤ n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          rw [hn0, mul_zero] at hk
          have : 0 < 2 ^ (2 ^ k) := pow_pos (by omega) _
          omega
        have hpow_gt : 2 ^ (2 ^ (m + 1)) < 2 ^ (2 ^ k) := by
          have h1 : 2 ^ (2 ^ (m + 1)) < 2 ^ (2 ^ (m + 1) + 1) :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          have h2 : 2 ^ (2 ^ (m + 1) + 1) ≤ 2 ^ (2 ^ (m + 1) + 1) * n :=
            Nat.le_mul_of_pos_right _ hn_pos
          omega
        have h2k_gt : 2 ^ (m + 1) < 2 ^ k := by
          by_contra hle
          have h1 : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (m + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hk_ge : m + 2 ≤ k := by
          by_contra hlt
          have h1 : 2 ^ k ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hpow_ge : 2 ^ (2 ^ (m + 2)) ≤ 2 ^ (2 ^ k) :=
          Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hk_ge)
        rw [← hprod_eq m, ← hk] at hpow_ge
        have hle_n : N m ≤ n := Nat.le_of_mul_le_mul_left hpow_ge (pow_pos (by omega) _)
        omega
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  have hN_strict : StrictMono N := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    dsimp only [N]
    refine Nat.pow_lt_pow_right (by omega) ?_
    have h1 : 2 ^ (m + 1) < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
    omega
  exact not_isAlgebraicSeries_of_infinite_qKernel_witness (n0 := 0) h N hh_mem
    (fun _ => Nat.zero_le _) hN_strict hh_one hh_zero

/-- The characteristic-two squares series `∑ X^(m^2)` is transcendental over `(ZMod 2)[X]`. -/
theorem not_isAlgebraicSeries_squaresSeries :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsAlgebraicSeries squaresSeries := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s : ℕ → (ℕ → ZMod 2) := fun t n => squaresSeries.coeff (2 ^ (2 * (t + 2)) * n + 1)
  let N : ℕ → ℕ := fun t => 2 ^ (2 * (t + 2) - 2) - 1
  let M : ℕ → ℕ := fun t => 2 ^ (2 * (t + 2) - 1) - 1
  have hs_mem : ∀ t : ℕ, s t ∈ seriesQKernel (Fintype.card (ZMod 2)) squaresSeries := fun t => by
    rw [ZMod.card]
    refine ⟨2 * (t + 2), 1, ?_, rfl⟩
    have : 2 ^ 1 ≤ 2 ^ (2 * (t + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Verify `2 ^ (2 * (t + 2)) * N t + 1 = (M t) ^ 2` by lifting to `ℤ`.
  have hMN_eq : ∀ t : ℕ, 2 ^ (2 * (t + 2)) * N t + 1 = (M t) ^ 2 := fun t => by
    let a := 2 ^ (2 * (t + 2) - 2)
    have ha_pos : 1 ≤ a := Nat.one_le_pow _ 2 (by omega)
    have hM_eq : M t = 2 * a - 1 := by
      dsimp only [M, a]
      congr 1
      have : 2 * (t + 2) - 1 = (2 * (t + 2) - 2) + 1 := by omega
      rw [this, pow_succ']
    have h4a : 2 ^ (2 * (t + 2)) = 4 * a := by
      dsimp only [a]
      have : 2 * (t + 2) = 2 + (2 * (t + 2) - 2) := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      norm_num
    change 2 ^ (2 * (t + 2)) * (a - 1) + 1 = (M t) ^ 2
    rw [hM_eq, h4a]
    zify [ha_pos, (show 1 ≤ 2 * a by omega)]
    ring
  have hs_one : ∀ t : ℕ, s t (N t) = 1 := fun t => by
    dsimp only [s, squaresSeries]
    rw [hMN_eq t]
    have ht : isNatSquare ((M t) ^ 2) = true := (isNatSquare_eq_true_iff _).mpr ⟨M t, rfl⟩
    simp only [ht, ↓reduceIte]
  -- Any square `m ^ 2 ≡ 1 (mod 2 ^ (2 * (t + 2)))` with `m ≥ 2` satisfies `m ≥ M t`.
  have hs_zero : ∀ t n : ℕ, 1 ≤ n → n < N t → s t n = 0 := fun t n hn1 hnlt => by
    dsimp only [s, squaresSeries]
    have hnot : isNatSquare (2 ^ (2 * (t + 2)) * n + 1) = false := by
      cases hval : isNatSquare (2 ^ (2 * (t + 2)) * n + 1)
      · rfl
      · exfalso
        obtain ⟨m, hm⟩ := (isNatSquare_eq_true_iff _).mp hval
        have hm_ge2 : 2 ≤ m := by
          by_contra hlt
          have hle1 : m ≤ 1 := by omega
          have hsq1 : m ^ 2 ≤ 1 := by nlinarith
          have hpow : 1 ≤ 2 ^ (2 * (t + 2)) := Nat.one_le_pow _ 2 (by omega)
          nlinarith
        have hm_odd : m % 2 = 1 := by
          rcases dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : 2 * (t + 2) ≠ 0)) n with ⟨c, hc⟩
          have hsq_odd : m ^ 2 % 2 = 1 := by
            rw [← hm, hc]
            omega
          by_contra hnotodd
          have hm0 : m % 2 = 0 := by omega
          have hsq0 : m ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hm0]
          omega
        have hdvd_prod : 2 ^ (2 * (t + 2)) ∣ (m - 1) * (m + 1) := by
          refine ⟨n, ?_⟩
          have h1 : (m - 1) * (m + 1) + 1 = m ^ 2 := by
            zify [(show 1 ≤ m by omega)]
            ring
          omega
        have hpow_step : 2 * (t + 2) = (2 * (t + 2) - 1) + 1 := by omega
        rw [hpow_step] at hdvd_prod
        have hcase := two_pow_dvd_consec_even (k := 2 * (t + 2) - 1) (by omega)
          (show 2 ∣ m - 1 by omega) (show 2 ∣ m + 1 by omega) (by omega) hdvd_prod
        have hm_ge_M : M t ≤ m := by
          rcases hcase with hd1 | hd2
          · have hle : 2 ^ (2 * (t + 2) - 1) ≤ m - 1 := Nat.le_of_dvd (by omega) hd1
            dsimp only [M]
            omega
          · have hle : 2 ^ (2 * (t + 2) - 1) ≤ m + 1 := Nat.le_of_dvd (by omega) hd2
            dsimp only [M]
            omega
        have hsq_ge : (M t) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm_ge_M 2
        rw [← hMN_eq t, ← hm] at hsq_ge
        have hpos : 0 < 2 ^ (2 * (t + 2)) := pow_pos (by omega) _
        nlinarith
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  have hN_pos : ∀ t : ℕ, 1 ≤ N t := fun t => by
    dsimp only [N]
    have : 2 ^ 2 ≤ 2 ^ (2 * (t + 2) - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hN_strict : StrictMono N := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    dsimp only [N]
    have hlt : 2 ^ (2 * (t + 2) - 2) < 2 ^ (2 * (t + 1 + 2) - 2) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hge : 1 ≤ 2 ^ (2 * (t + 2) - 2) := Nat.one_le_pow _ 2 (by omega)
    omega
  exact not_isAlgebraicSeries_of_infinite_qKernel_witness (n0 := 1) s N hs_mem hN_pos hN_strict
    hs_one hs_zero

end Cslib.RingTheory.ChristolAutomaticSeries
