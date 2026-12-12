/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolynomialHashSampler
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-degree list approximation of `1hotSUM` (Chen–Tal–Wang, Lemma 5.1, without running times)

The function `1hotSUM : {0,1}^m → 𝔽₂^(m+1)` maps `x` to the indicator vector of its Hamming weight.
[Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026] gives, for `m = O(n^(2.5-ε))`, a family of
polynomials `P_{r,a}` of degree at most `n^(1-ε/6)`, indexed by at most `2^(n^(ε/100))` seeds `r`
and at most `n^(10 log n)` advice strings `a`, such that on every subcube `X` with at most
`n^(2-ε/2)` free coordinates and for every seed `r` some advice `a(X,r)` makes `P_{r,a(X,r)}`
agree with `1hotSUM` on each `x ∈ X` except with probability `2^(-n^(ε/500))` over `r`.

This file assembles the pieces of the proof:

* `listApproxPoly`: the layer recursion `layerPoly` over the layers sampled by the polynomial hash
  (`polyHashLayer`), with the advice coded as a vector in `Fin (K + 1) → Fin (4m + 1)`;
* `dens_listApproxPoly_ne_le`: the explicit error bound for all parameters;
* `eventually_exists_oneHotSum_listApprox`: the parameters of the paper. This is a named step, not
  Lemma 5.1 itself: the lemma also bounds the time to output the polynomials and to compute the
  advice, and these running-time clauses are not formalized here.

The proof uses `2 (⌊log₂ n⌋ + 1) + 1` layers (the paper: `2 log n + 1`), coordinates of the hash
field of size `2^L` with `L = 2 (⌊log₂ n⌋ + 1) + ⌊log₂ m⌋ + 1`, independence `2 ⌊n^(ε/200)⌋₊`, and
advice entries in `[-2m, 2m]` (the paper: `|a_i| ≤ n^2.5`).

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.decodeAdvice`
* `Cslib.Circuits.Boolean.ChenTalWang.encodeAdvice`
* `Cslib.Circuits.Boolean.ChenTalWang.listApproxPoly`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.totalDegree_listApproxPoly_le`
* `Cslib.Circuits.Boolean.ChenTalWang.dens_listApproxPoly_ne_le`
* `Cslib.Circuits.Boolean.ChenTalWang.eventually_exists_oneHotSum_listApprox`

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Filter Cslib.BitString Cslib.BitString.PartialAssignment

variable {F : Type*} [Fintype F] {m : ℕ}

/-- `layerPoly … K` only reads the advice entries `a k` with `k ≤ K`. -/
theorem layerPoly_congr (layer : ℕ → Finset (Fin m)) {a a' : ℕ → ℤ} (w K : ℕ)
    (h : ∀ k ≤ K, a k = a' k) (j s : ℕ) :
    layerPoly layer a w K j s = layerPoly layer a' w K j s := by
  induction j generalizing s with
  | zero => simp only [layerPoly, h K le_rfl]
  | succ j ih => simp only [layerPoly, h (K - (j + 1)) (Nat.sub_le _ _), ih]

/-- Decoding of an advice vector: entry `k ≤ K` is the code `a k ∈ [0, 4m]` shifted to
`[-2m, 2m]`; entries beyond `K` are not read. -/
def decodeAdvice (K : ℕ) (a : Fin (K + 1) → Fin (4 * m + 1)) (k : ℕ) : ℤ :=
  if h : k < K + 1 then ((a ⟨k, h⟩ : ℕ) : ℤ) - 2 * m else 0

/-- The advice vector of the subcube `ρ`: the codes of `subcubeAdvice layer ρ K k`, `k ≤ K`. -/
def encodeAdvice (layer : ℕ → Finset (Fin m)) (ρ : PartialAssignment (Fin m)) (K : ℕ) :
    Fin (K + 1) → Fin (4 * m + 1) := fun k =>
  ⟨(subcubeAdvice layer ρ K k + 2 * m).toNat, by
    have := abs_le.mp (abs_subcubeAdvice_le layer ρ K k)
    omega⟩

theorem decodeAdvice_encodeAdvice (layer : ℕ → Finset (Fin m)) (ρ : PartialAssignment (Fin m))
    (K : ℕ) {k : ℕ} (hk : k ≤ K) :
    decodeAdvice K (encodeAdvice layer ρ K) k = subcubeAdvice layer ρ K k := by
  have := abs_le.mp (abs_subcubeAdvice_le layer ρ K k)
  have hk' : k < K + 1 := by omega
  simp only [decodeAdvice, encodeAdvice, hk', ↓reduceDIte]
  omega

variable [Field F] [DecidableEq F]

/-- The polynomial `P_{c,a}` for output coordinate `s`: the layer recursion over the layers
sampled by the polynomial hash with seed `c`, reading the decoded advice `a`. -/
noncomputable def listApproxPoly (L r K w : ℕ) (hm : m ≤ Fintype.card F) (c : Fin (2 * r) → F)
    (a : Fin (K + 1) → Fin (4 * m + 1)) (s : Fin (m + 1)) : MvPolynomial (Fin m) (ZMod 2) :=
  layerPoly (polyHashLayer L r hm c) (decodeAdvice K a) w K K s

theorem totalDegree_listApproxPoly_le (L r K w : ℕ) (hm : m ≤ Fintype.card F)
    (c : Fin (2 * r) → F) (a : Fin (K + 1) → Fin (4 * m + 1)) (s : Fin (m + 1)) :
    (listApproxPoly L r K w hm c a s).totalDegree ≤ (K + 1) * (2 * w) :=
  totalDegree_layerPoly_le _ _ _ _ _ _

open Classical in
/-- Explicit error bound: with the advice `encodeAdvice … ρ K`, the fraction of seeds `c` for which
`P_{c,a}(x)` differs from `1hotSUM(x)` in some coordinate is at most
`(K + 1) · r · (r² · max(|free ρ|, 1) / (w/3)²)^r`. -/
theorem dens_listApproxPoly_ne_le (L r K : ℕ) (hF : Fintype.card F = 2 ^ L) (hKL : K ≤ L)
    (hr : 1 ≤ r) (hm : m ≤ Fintype.card F) (ρ : PartialAssignment (Fin m)) (x : BitString m)
    (hx : ρ.Agrees x) (w : ℕ) (hw : 0 < w) (hμ : (#ρ.free : ℝ) / 2 ^ K ≤ 2 * w / 3) :
    (dens {c : Fin (2 * r) → F | ∃ s : Fin (m + 1), eval (fun i => bitVal (ZMod 2) (x i))
        (listApproxPoly L r K w hm c (encodeAdvice (polyHashLayer L r hm c) ρ K) s)
          ≠ if weightOn univ x = s then 1 else 0} : ℝ) ≤
      (K + 1) * (r * (r ^ 2 * max (#ρ.free : ℝ) 1 / ((w : ℝ) / 3) ^ 2) ^ r) := by
  refine le_trans ?_ (dens_polyHashLayerPoly_ne_le L r K hF hKL hr hm ρ x hx w hw hμ)
  refine NNRat.cast_le.mpr (dens_le_dens fun c hc => ?_)
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  rwa [listApproxPoly, layerPoly_congr _ w K
    (fun k hk => decodeAdvice_encodeAdvice _ ρ K hk)] at hs

omit [Fintype F] [Field F] [DecidableEq F] in
private theorem exists_field_card (L : ℕ) (hL : L ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Type := GaloisField 2 L
  have : Fintype K := Fintype.ofFinite K
  exact ⟨K, inferInstance, inferInstance, by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 L hL]⟩

/-- The arithmetic behind the error bound of `eventually_exists_oneHotSum_listApprox`: with
`r ≈ n^(ε/200)`, `w ≥ n^(1-ε/6)/(4(K+1))`, `M ≤ n^(2-ε/2)` and `K + 1 ≤ 3 log₂ n`, the ratio
`r² M/(w/3)²` is at most `1/8`, so `(K + 1) · r · (r² M/(w/3)²)^r ≤ 2^(-r) ≤ 2^(-n^(ε/500))`. -/
private theorem listApprox_error_le {ε X ℓ D M : ℝ} {K r w : ℕ} (hX0 : 0 < X) (hℓ3 : 3 ≤ ℓ)
    (hK1 : (K : ℝ) + 1 ≤ 3 * ℓ) (h3 : ℓ ≤ 12⁻¹ * X ^ (ε / 200))
    (h5 : ℓ ≤ 102⁻¹ * X ^ (47 * ε / 600)) (h6 : 1 * X ^ (ε / 500) + 1 ≤ X ^ (ε / 200))
    (hr_le : (r : ℝ) ≤ X ^ (ε / 200)) (hr_gt : X ^ (ε / 200) < r + 1)
    (hD : D = X ^ (1 - ε / 6)) (hw3 : 3 ≤ w) (hw_ge : D / (2 * ((K : ℝ) + 1)) / 2 ≤ w)
    (hM0 : 0 ≤ M) (hM : M ≤ X ^ (2 - ε / 2)) :
    ((K : ℝ) + 1) * (r * ((r : ℝ) ^ 2 * M / ((w : ℝ) / 3) ^ 2) ^ r) ≤
      2 ^ (-X ^ (ε / 500)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  -- the ratio is at most `1/8`
  have hr2 : (r : ℝ) ^ 2 ≤ X ^ (ε / 100) := by
    calc (r : ℝ) ^ 2 ≤ (X ^ (ε / 200)) ^ 2 := pow_le_pow_left₀ (by positivity) hr_le 2
      _ = X ^ (ε / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = X ^ (47 * ε / 600) := ⟨_, rfl⟩
  rw [← hG] at h5
  have hDD : D ^ 2 = X ^ (ε / 100) * X ^ (2 - ε / 2) * (G * G) := by
    rw [hD, hG, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0,
      ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1; push_cast; ring
  have hGK : 1152 * ((K : ℝ) + 1) ^ 2 ≤ G * G := by
    have : 102 * ℓ ≤ G := by linarith
    nlinarith
  have hAB0 : 0 ≤ X ^ (ε / 100) * X ^ (2 - ε / 2) := by positivity
  have hnum : (r : ℝ) ^ 2 * M * (1152 * ((K : ℝ) + 1) ^ 2) ≤ D ^ 2 := by
    rw [hDD]
    exact mul_le_mul (mul_le_mul hr2 hM hM0 (by positivity)) hGK (by positivity) hAB0
  have hY : D / (12 * ((K : ℝ) + 1)) ≤ (w : ℝ) / 3 := by
    have : D / (12 * ((K : ℝ) + 1)) = D / (2 * ((K : ℝ) + 1)) / 2 / 3 := by
      field_simp; ring
    rw [this]; linarith
  have hD0 : 0 ≤ D := by rw [hD]; exact Real.rpow_nonneg hX0.le _
  have hY0 : 0 ≤ D / (12 * ((K : ℝ) + 1)) := div_nonneg hD0 (by positivity)
  have hR : (r : ℝ) ^ 2 * M / ((w : ℝ) / 3) ^ 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    calc (r : ℝ) ^ 2 * M ≤ 1 / 8 * (D / (12 * ((K : ℝ) + 1))) ^ 2 := by
          have h8 : 1 / 8 * (D / (12 * ((K : ℝ) + 1))) ^ 2 =
              D ^ 2 / (1152 * ((K : ℝ) + 1) ^ 2) := by
            field_simp; ring
          rw [h8, le_div_iff₀ (by positivity)]
          exact hnum
      _ ≤ 1 / 8 * ((w : ℝ) / 3) ^ 2 := by gcongr
  have hR0 : 0 ≤ (r : ℝ) ^ 2 * M / ((w : ℝ) / 3) ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hM0) (sq_nonneg _)
  -- the error is at most `(K+1) · r · 8^(-r) ≤ 2^(-r) ≤ 2^(-n^(ε/500))`
  have h2r : (r : ℝ) + 1 ≤ 2 ^ r := by exact_mod_cast r.lt_two_pow_self
  have hK2r : (K : ℝ) + 1 ≤ 2 ^ r := by linarith
  have hr2r : (r : ℝ) ≤ 2 ^ r := by linarith
  have hRr := pow_le_pow_left₀ hR0 hR r
  calc ((K : ℝ) + 1) * (r * ((r : ℝ) ^ 2 * M / ((w : ℝ) / 3) ^ 2) ^ r)
      ≤ ((K : ℝ) + 1) * (r * (1 / 8) ^ r) := by gcongr
    _ ≤ 2 ^ r * (2 ^ r * (1 / 8) ^ r) := by gcongr
    _ = (1 / 2) ^ r := by rw [← mul_pow, ← mul_pow]; norm_num
    _ = 2 ^ (-(r : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
    _ ≤ 2 ^ (-X ^ (ε / 500)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

open Classical in
/-- **Low-degree list approximation of `1hotSUM`, without running times.** This is not
[Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026], which stays open here: the lemma also asserts that
the collection `{P_{r,a}}` can be output in deterministic time `O(2^(n^(1-ε/6)))` and that the
advice `a(X,r)` can be computed in deterministic polynomial time from `X` and `r`; those clauses
are not formalized. What is proved are the remaining clauses with the parameters of the paper
(`log` read as `log₂`): for `0 < ε < 4`, every `C`, all large `n` and every
`m ≤ C · n^(2.5-ε)`, there are a nonempty seed set of size at most `2^(n^(ε/100))`, an advice set
of size at most `n^(10 log₂ n)` and polynomials of degree at most `n^(1-ε/6)` such that, on every
subcube with at most `n^(2-ε/2)` free coordinates, a seed-dependent advice gets every output
coordinate right for all but a `2^(-n^(ε/500))` fraction of the seeds. -/
theorem eventually_exists_oneHotSum_listApprox {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 4) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - ε) →
      ∃ (Seed Advice : Type) (_ : Fintype Seed) (_ : Nonempty Seed) (_ : Fintype Advice)
        (P : Seed → Advice → Fin (m + 1) → MvPolynomial (Fin m) (ZMod 2)),
        (Fintype.card Seed : ℝ) ≤ 2 ^ ((n : ℝ) ^ (ε / 100)) ∧
        (Fintype.card Advice : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        (∀ c a s, ((P c a s).totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6)) ∧
        ∀ ρ : PartialAssignment (Fin m), (#ρ.free : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) →
          ∃ adv : Seed → Advice, ∀ x : BitString m, ρ.Agrees x →
            (dens {c | ∃ s : Fin (m + 1), eval (fun i => bitVal (ZMod 2) (x i)) (P c (adv c) s)
                ≠ if weightOn univ x = s then 1 else 0} : ℝ) ≤ 2 ^ (-(n : ℝ) ^ (ε / 500)) := by
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  have e2 : ∀ᶠ X : ℝ in atTop, 4 * C * X ^ (5 / 2 - ε) + 1 ≤ X ^ ((3 : ℕ) : ℝ) :=
    Real.eventually_mul_rpow_add_le_rpow (by rw [Nat.cast_ofNat]; linarith) (by norm_num) _ _
  have e3 : ∀ᶠ X : ℝ in atTop, Real.logb 2 X ≤ 12⁻¹ * X ^ (ε / 200) :=
    Real.eventually_logb_le_mul_rpow (by norm_num) (by positivity) (by norm_num)
  have e4 : ∀ᶠ X : ℝ in atTop, Real.logb 2 X ≤ 18⁻¹ * X ^ (1 - ε / 6) :=
    Real.eventually_logb_le_mul_rpow (by norm_num) (by linarith) (by norm_num)
  have e5 : ∀ᶠ X : ℝ in atTop, Real.logb 2 X ≤ 102⁻¹ * X ^ (47 * ε / 600) :=
    Real.eventually_logb_le_mul_rpow (by norm_num) (by positivity) (by norm_num)
  have e6 : ∀ᶠ X : ℝ in atTop, 1 * X ^ (ε / 500) + 1 ≤ X ^ (ε / 200) :=
    Real.eventually_mul_rpow_add_le_rpow (by linarith) (by positivity) _ _
  filter_upwards [hT.eventually e2, hT.eventually e3, hT.eventually e4, hT.eventually e5,
    hT.eventually e6, eventually_ge_atTop 8] with n h2 h3 h4 h5 h6 h8 m hmC
  -- the real variable `X = n` and `ℓ = log₂ n`
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = n := ⟨_, rfl⟩
  rw [← hX] at h2 h3 h4 h5 h6 hmC ⊢
  rw [Real.rpow_natCast] at h2
  have hX8 : (8 : ℝ) ≤ X := by rw [hX]; exact_mod_cast h8
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.logb 2 X := ⟨_, rfl⟩
  rw [← hℓ] at h3 h4 h5 ⊢
  have hℓ3 : 3 ≤ ℓ := by
    have h83 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one] <;>
        norm_num
    rw [hℓ, ← h83]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hX8
  -- the number of layers `K + 1`
  have hkℓ : (Nat.log 2 n : ℝ) ≤ ℓ := by
    have := Real.natLog_le_logb n 2
    rw [hℓ, hX]
    exact_mod_cast this
  have hn2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Nat.log 2 n + 1) := ⟨_, rfl⟩
  have hKr : (K : ℝ) = 2 * ((Nat.log 2 n : ℝ) + 1) := by rw [hK]; push_cast; ring
  have hK1 : (K : ℝ) + 1 ≤ 3 * ℓ := by linarith
  -- the field size `2^L`
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4m : 4 * (m : ℝ) + 1 ≤ X ^ 3 := by nlinarith
  have hlogm : (Nat.log 2 m : ℝ) ≤ 3 * ℓ := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp only [h, Nat.log_zero_right, Nat.cast_zero]
      linarith
    · calc (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by exact_mod_cast Real.natLog_le_logb m 2
        _ ≤ Real.logb 2 (X ^ 3) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h) (by linarith)
        _ = 3 * ℓ := by rw [Real.logb_pow, hℓ]; push_cast; ring
  obtain ⟨L, hL⟩ : ∃ L, L = K + Nat.log 2 m + 1 := ⟨_, rfl⟩
  have hLℓ : (L : ℝ) ≤ 6 * ℓ := by
    subst hL
    cast_linarith
  have hmL : m < 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) m).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the independence `2r`
  have hA0 : 0 ≤ X ^ (ε / 200) := Real.rpow_nonneg hX0.le _
  have hA1 : 1 ≤ X ^ (ε / 200) := Real.one_le_rpow hX1 (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊X ^ (ε / 200)⌋₊ := ⟨_, rfl⟩
  have hr_le : (r : ℝ) ≤ X ^ (ε / 200) := by rw [hr]; exact Nat.floor_le hA0
  have hr_gt : X ^ (ε / 200) < r + 1 := by rw [hr]; exact Nat.lt_floor_add_one _
  have hr1 : 1 ≤ r := by rw [hr]; exact (Nat.one_le_floor_iff _).mpr hA1
  -- the window half-width `w`
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = X ^ (1 - ε / 6) := ⟨_, rfl⟩
  rw [← hD] at h4 ⊢
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hy3 : (3 : ℝ) ≤ D / (2 * ((K : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = ⌊D / (2 * ((K : ℝ) + 1))⌋₊ := ⟨_, rfl⟩
  have hw3 : 3 ≤ w := by rw [hw]; exact Nat.le_floor (by exact_mod_cast hy3)
  have hw_le : (w : ℝ) ≤ D / (2 * ((K : ℝ) + 1)) := by
    rw [hw]; exact Nat.floor_le (by linarith)
  have hw_ge : D / (2 * ((K : ℝ) + 1)) / 2 ≤ w := by
    have : D / (2 * ((K : ℝ) + 1)) < w + 1 := by rw [hw]; exact Nat.lt_floor_add_one _
    linarith
  -- the field and the polynomials
  obtain ⟨F, _, _, hF⟩ := exists_field_card L (by omega)
  have hm : m ≤ Fintype.card F := hF ▸ hmL.le
  refine ⟨Fin (2 * r) → F, Fin (K + 1) → Fin (4 * m + 1), inferInstance, inferInstance,
    inferInstance, listApproxPoly L r K w hm, ?_, ?_, ?_, ?_⟩
  · -- seeds: `2^(2rL) ≤ 2^(n^(ε/100))`
    rw [Fintype.card_fun, Fintype.card_fin, hF, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hsq : X ^ (ε / 100) = X ^ (ε / 200) * X ^ (ε / 200) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have h12 : 12 * ℓ ≤ X ^ (ε / 200) := by linarith
    have hℓ0 : 0 ≤ ℓ := by linarith
    push_cast
    rw [hsq]
    nlinarith [mul_nonneg (sub_nonneg.2 hLℓ) (Nat.cast_nonneg (α := ℝ) r),
      mul_nonneg (sub_nonneg.2 hr_le) hℓ0, mul_nonneg (sub_nonneg.2 h12) hA0]
  · -- advice: `(4m+1)^(K+1) ≤ n^(10 log₂ n)`
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    calc ((4 * m + 1 : ℝ)) ^ (K + 1) ≤ (X ^ 3) ^ (K + 1) := pow_le_pow_left₀ (by positivity) h4m _
      _ = X ^ (((3 * (K + 1) : ℕ)) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
      _ ≤ X ^ (10 * ℓ) := Real.rpow_le_rpow_of_exponent_le hX1 (by cast_linarith)
  · -- degree: `(K+1) · 2w ≤ n^(1-ε/6)`
    intro c a s
    refine (Nat.cast_le.mpr (totalDegree_listApproxPoly_le L r K w hm c a s)).trans ?_
    push_cast
    calc ((K : ℝ) + 1) * (2 * w) ≤ ((K : ℝ) + 1) * (2 * (D / (2 * ((K : ℝ) + 1)))) := by gcongr
      _ = D := by field_simp
  · -- error
    intro ρ hρ
    refine ⟨fun c => encodeAdvice (polyHashLayer L r hm c) ρ K, fun x hx => ?_⟩
    have hB1 : 1 ≤ X ^ (2 - ε / 2) := Real.one_le_rpow hX1 (by linarith)
    have hfree2 : (#ρ.free : ℝ) ≤ X ^ 2 := by
      refine hρ.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by cast_linarith)
    have hX2K : X ^ 2 ≤ (2 : ℝ) ^ K := by
      have : X ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by rw [hX]; exact_mod_cast hn2.le
      calc X ^ 2 ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 2 := pow_le_pow_left₀ hX0.le this 2
        _ = (2 : ℝ) ^ K := by rw [← pow_mul, hK, mul_comm]
    have hw3r : (3 : ℝ) ≤ w := by exact_mod_cast hw3
    have hμ : (#ρ.free : ℝ) / 2 ^ K ≤ 2 * w / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos (two_pos (α := ℝ)) K]
    refine (dens_listApproxPoly_ne_le L r K hF (by omega) hr1 hm ρ x hx w (by omega) hμ).trans ?_
    exact listApprox_error_le hX0 hℓ3 hK1 h3 h5 h6 hr_le hr_gt hD hw3 hw_ge
      (le_max_of_le_right zero_le_one) (max_le hρ hB1)

end Cslib.Circuits.Boolean.ChenTalWang
