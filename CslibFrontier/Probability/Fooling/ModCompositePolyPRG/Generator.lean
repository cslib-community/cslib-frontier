/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth
public import CslibFrontier.Probability.PMF
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.ComplexExpect
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-seeded PRG for degree-`d` modular polynomials

Original clean-room formalization of a binary-seeded pseudorandom generator construction after the
public ECCC TR26-251 abstract of Lee, Lovett, Nareddy, and Viola [LeeLovettNareddyViola2026]: for
every modulus `m ≥ 2` (prime or composite), prime alphabet `r ≤ m.minFac` (in particular `r = 2`),
degree `d`, length `n`, and accuracy parameter `K`, constructs a binary-seeded generator

```
  modPolyPRG : BitString (modPolyPRGSeedLen r m d n K) → (Fin n → ZMod r)
```

whose uniform pushforward `(1 / 2) ^ K`-fools `x ↦ ZMod.stdAddChar (P x)` for every
`P ∈ modLowDegree r m (Fin n) d`, with seed length

```
  modPolyPRGSeedLen r m d n K ≤ 2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4),
```

giving `2 ^ (O(d * m ^ 2)) * log(n / ε)` seed bits. Both `smallBiasModGen` and `modPolyPRG` are
defined noncomputably using `Module.finBasisOfFinrankEq` and `Fintype.equivOfCardEq` on
`GaloisField p s` (matching `ViolaLowDegree.violaGen`: machine-level polynomial-time
constructibility / `ComputableInPolyTime` requires explicit finite-field arithmetic and is not
certified here).

## Proof architecture

1. **Binary-seeded small-bias generators over `Fin n → ZMod p`** (`smallBiasModGen`):
   extends the Alon–Goldreich–Håstad–Peralta powering construction to `GaloisField p s` and
   samples the uniform field pair `(x, y) ∈ F × F` from binary bits via modular reduction
   (`Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le_div`), using
   `O(p * (log n + K))` bits for `(1 / 2) ^ K`-bias.
2. **Modulus reduction for PRGs** (`modulus_reduction_foolsPhase`): a complex derivative-graded
   Viola induction shows that adding `d` independent `λ`-biased distributions over `ZMod p` to a
   distribution `Y` that `λ`-fools `modLowDegree p (m / p) ι (d * (p - 1))` yields a
   `(16 * λ ^ (1 / 2 ^ d))`-fooling distribution for `modLowDegree p m ι d`. The additive
   convolution `modSumDist` generalizes `Cslib.BitString.xorDist` (`ViolaLowDegree.lean`,
   specialized to coordinatewise XOR on `ι → Bool` / `ZMod 2`) to arbitrary additive monoids `G`,
   as needed for odd prime alphabets `ι → ZMod p` (`p = m.minFac`) and intermediate alphabets
   `ι → ZMod r`.
3. **Domain reduction for PRGs** (`domain_reduction_foolsPhase`): by the Fourier growth bound
   (`levelOneNorm_modLowDegree_le`), adding `t = p * (2 * m ^ 2 * d + 1)` independent truncated
   uniform draws `truncMod p r ∘ U_j` to a `(1 / 2) ^ (K + 1)`-biased distribution over `ZMod r`
   gives `(1 / 2) ^ (K + 1)` error. A `t`-step hybrid argument replaces each `U_j` with a PRG
   fooling `modLowDegree p m ι (d * (p - 1))`.
4. **Well-founded recursion** (`modPolyPRGSeedLen`, `modPolyPRG`): alternates domain reduction
   (`r < m.minFac ↦ m.minFac`) and modulus reduction (`m ↦ m / m.minFac`), terminating by
   `2 * m + (if r < m.minFac then 1 else 0)`.

## Main definitions

* `Cslib.Probability.ModCompositePolyPRG.IsModSmallBias`: small-bias distributions on
  `ι → ZMod p`.
* `Cslib.Probability.ModCompositePolyPRG.poweringMod`: AGHP powering map over `Fin n → ZMod p`.
* `Cslib.Probability.ModCompositePolyPRG.FoolsPhase`: complex phase fooling on `ι → ZMod r`.
* `Cslib.Probability.ModCompositePolyPRG.smallBiasModGen`: noncomputable binary-seeded small-bias
  generator over `Fin n → ZMod p` (polynomial-time constructibility is not certified here).
* `Cslib.Probability.ModCompositePolyPRG.modSumDist`: independent convolution of `d` distributions
  on an arbitrary additive monoid `G` (generalizing `Cslib.BitString.xorDist` beyond `ZMod 2`).
* `Cslib.Probability.ModCompositePolyPRG.modPolyPRGSeedLen`,
  `Cslib.Probability.ModCompositePolyPRG.modPolyPRG`: recursive binary-seeded PRG (noncomputable;
  polynomial-time constructibility is not certified here).

## Main results

* `Cslib.Probability.ModCompositePolyPRG.isModSmallBias_poweringMod`: small-bias bound for
  `poweringMod`.
* `Cslib.Probability.ModCompositePolyPRG.isModSmallBias_smallBiasModGen`: small-bias guarantee.
* `Cslib.Probability.ModCompositePolyPRG.modulus_reduction_foolsPhase`: modulus reduction for PRGs.
* `Cslib.Probability.ModCompositePolyPRG.domain_reduction_foolsPhase`: domain reduction for PRGs.
* `Cslib.Probability.ModCompositePolyPRG.modPolyPRG_foolsPhase`: PRG fooling theorem.
* `Cslib.Probability.ModCompositePolyPRG.modPolyPRGSeedLen_le`:
  `2 ^ (10 * m ^ 2 * d) * O(log n + K)` seed-length bound.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/

public section

namespace Cslib.Probability.ModCompositePolyPRG

open Finset Cslib.Fourier Cslib.Probability Cslib.Probability.PMF
open Cslib.BitString hiding fourierCoeff
open scoped BigOperators ComplexConjugate Cslib.Probability.PMF

/-! ### 1. Complex expectation difference helpers -/

private theorem norm_sum_pmf_sub_le {α : Type*} [Fintype α] (D : PMF α) (f g : α → ℂ)
    {ε : ℝ} (h : ∀ a, ‖f a - g a‖ ≤ ε) :
    ‖(∑ a : α, ((D a).toReal : ℂ) * f a) - ∑ a : α, ((D a).toReal : ℂ) * g a‖ ≤ ε := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : α, ‖((D a).toReal : ℂ) * f a - ((D a).toReal : ℂ) * g a‖
      ≤ ∑ a : α, (D a).toReal * ε := sum_le_sum fun a _ => by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

private theorem norm_sum_toReal_sub_le_two_mul_dist {α : Type*} [Fintype α]
    (p q : PMF α) (g : α → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1) :
    ‖(∑ a : α, ((p a).toReal : ℂ) * g a) - ∑ a : α, ((q a).toReal : ℂ) * g a‖ ≤
      2 * dist p q := by
  rw [← sum_sub_distrib, Cslib.Probability.PMF.dist_eq]
  have hterm (a : α) :
      ‖((p a).toReal : ℂ) * g a - ((q a).toReal : ℂ) * g a‖ ≤ |(p a).toReal - (q a).toReal| := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg a)
  calc ‖∑ a : α, (((p a).toReal : ℂ) * g a - ((q a).toReal : ℂ) * g a)‖
      ≤ ∑ a : α, |(p a).toReal - (q a).toReal| :=
        (norm_sum_le _ _).trans (sum_le_sum fun a _ => hterm a)
    _ = 2 * ((∑ a : α, |(p a).toReal - (q a).toReal|) / 2) := by ring

/-! ### 2. Small-bias distributions over `ι → ZMod p` and binary-seeded powering -/

/-- A distribution `D` on `ι → ZMod p` is *`lam`-biased* if every nontrivial Fourier character
`zmodPiChar α` (`α ≠ 0`) has expectation of norm at most `lam` under `D`. -/
@[expose] def IsModSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [NeZero p] (lam : ℝ) (D : PMF (ι → ZMod p)) : Prop :=
  ∀ α : ι → ZMod p, α ≠ 0 →
    ‖∑ x : ι → ZMod p, ((D x).toReal : ℂ) * zmodPiChar α x‖ ≤ lam

/-- Monotonicity of `IsModSmallBias` in the bias bound. -/
theorem IsModSmallBias.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] {lam₁ lam₂ : ℝ} {D : PMF (ι → ZMod p)}
    (h : IsModSmallBias p lam₁ D) (hle : lam₁ ≤ lam₂) : IsModSmallBias p lam₂ D :=
  fun α hα => (h α hα).trans hle

/-- The Alon–Goldreich–Håstad–Peralta powering sample space over a field `F` with `ZMod p`-linear
coordinate equivalence `coords : F ≃ₗ[ZMod p] (Fin s → ZMod p)`. -/
@[expose] def poweringMod {p s : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (coords : F ≃ₗ[ZMod p] (Fin s → ZMod p)) (n : ℕ) (seed : F × F) : Fin n → ZMod p :=
  fun i => ∑ j : Fin s, coords (seed.1 ^ (i : ℕ)) j * coords seed.2 j

/-- The `𝔽_p`-powering sample space is `((n - 1) / |F|)`-biased over `Fin n → ZMod p`. -/
theorem isModSmallBias_poweringMod {p s : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (coords : F ≃ₗ[ZMod p] (Fin s → ZMod p)) (n : ℕ) :
    IsModSmallBias p (((n - 1 : ℕ) : ℝ) / Fintype.card F)
      ((PMF.uniformOfFintype (F × F)).map (poweringMod coords n)) := by
  classical
  intro α hα
  have hF_pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF_ne : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  let poly : Polynomial F := ∑ i : Fin n, Polynomial.C (algebraMap (ZMod p) F (α i)) *
    Polynomial.X ^ (i : ℕ)
  have hchi (x y : F) :
      zmodPiChar α (poweringMod coords n (x, y)) =
        zmodPiChar (coords (poly.eval x)) (coords y) := by
    simp only [zmodPiChar_apply, poweringMod]
    congr 1
    have hpoly : poly.eval x = ∑ i : Fin n, α i • x ^ (i : ℕ) := by
      simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Algebra.smul_def]
    rw [hpoly, map_sum]
    simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hinner (x : F) :
      ∑ y : F, zmodPiChar α (poweringMod coords n (x, y)) =
        if poly.eval x = 0 then (Fintype.card F : ℂ) else 0 := by
    simp_rw [hchi x]
    rw [Fintype.sum_equiv coords.toEquiv (fun y => zmodPiChar (coords (poly.eval x)) (coords y))
      (fun w => zmodPiChar (coords (poly.eval x)) w) (fun _ => rfl), sum_zmodPiChar,
      ← Fintype.card_congr coords.toEquiv]
    have hiff : coords (poly.eval x) = 0 ↔ poly.eval x = 0 :=
      map_eq_zero_iff coords coords.injective
    by_cases hx : poly.eval x = 0
    · rw [ite_eq_left (hiff.2 hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.1 hx), ite_eq_right hx]
  simp_rw [hinner]
  have hsum_roots :
      (Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹ *
        ∑ x : F, (if poly.eval x = 0 then (Fintype.card F : ℂ) else 0) =
      (#(univ.filter fun x : F => poly.eval x = 0) : ℂ) / (Fintype.card F : ℂ) := by
    have hite (x : F) : (if poly.eval x = 0 then (Fintype.card F : ℂ) else 0) =
        (Fintype.card F : ℂ) * if poly.eval x = 0 then 1 else 0 := by split_ifs <;> simp
    simp_rw [hite, ← Finset.mul_sum, sum_boole]
    field_simp
  rw [hsum_roots, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ hF_pos.le
  have hαF : (fun i : Fin n => algebraMap (ZMod p) F (α i)) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hα
    exact fun h0 => hi₀ ((algebraMap (ZMod p) F).injective (by simpa using congrFun h0 i₀))
  have hfilt : (univ.filter fun x : F => poly.eval x = 0) =
      univ.filter fun x : F => ∑ i : Fin n, algebraMap (ZMod p) F (α i) * x ^ (i : ℕ) = 0 := by
    ext x
    simp only [poly, mem_filter, mem_univ, true_and, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hfilt]
  exact_mod_cast card_filter_sum_mul_pow_eq_zero_le (F := F) hαF

/-- Extension degree `s` over `𝔽_p` for `(1 / 2) ^ (K + 1)`-biased powering on `n` coordinates. -/
@[expose] def smallBiasExtDeg (n K : ℕ) : ℕ :=
  Nat.clog 2 (n + 1) + K + 1

/-- Binary seed length for `(1 / 2) ^ K`-biased generator on `Fin n → ZMod p`. -/
@[expose] def smallBiasModSeedLen (p n K : ℕ) : ℕ :=
  2 * smallBiasExtDeg n K * Nat.clog 2 (p + 1) + K + 2

/-- Binary-seeded `(1 / 2) ^ K`-biased generator over `Fin n → ZMod p` for prime `p`
(defined noncomputably via `Module.finBasisOfFinrankEq` and `Fintype.equivOfCardEq` on
`GaloisField p s`; polynomial-time constructibility is not certified here). -/
noncomputable def smallBiasModGen (p n K : ℕ) [Fact p.Prime] :
    BitString (smallBiasModSeedLen p n K) → (Fin n → ZMod p) :=
  let s := smallBiasExtDeg n K
  have hs : s ≠ 0 := by simp [s, smallBiasExtDeg]
  let F := GaloisField p s
  letI : Fintype F := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod p) F = s := GaloisField.finrank p hs
  let coords : F ≃ₗ[ZMod p] (Fin s → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) F hrank).equivFun
  let M := Fintype.card (F × F)
  haveI : NeZero M := ⟨Fintype.card_pos.ne'⟩
  let eFF : ZMod M ≃ F × F := Fintype.equivOfCardEq (ZMod.card M)
  let eBit : BitString (smallBiasModSeedLen p n K) ≃ Fin (2 ^ smallBiasModSeedLen p n K) :=
    Fintype.equivFinOfCardEq (by simp)
  fun seed => poweringMod coords n (eFF ((eBit seed).val : ZMod M))

private theorem div_le_half_pow_of_mul_le {a b k : ℕ} (hb : 0 < b) (h : a * 2 ^ k ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hR : (a : ℝ) * (2 : ℝ) ^ k ≤ (b : ℝ) := by exact_mod_cast h
  rw [one_div, inv_pow, div_le_iff₀ hbR, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hR

/-- `smallBiasModGen p n K` produces a `(1 / 2) ^ K`-biased distribution on `Fin n → ZMod p`. -/
theorem isModSmallBias_smallBiasModGen (p n K : ℕ) [Fact p.Prime] :
    IsModSmallBias p ((1 / 2 : ℝ) ^ K)
      ((PMF.uniformOfFintype (BitString (smallBiasModSeedLen p n K))).map
        (smallBiasModGen p n K)) := by
  classical
  let s := smallBiasExtDeg n K
  have hs : s ≠ 0 := by simp [s, smallBiasExtDeg]
  let F := GaloisField p s
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ s := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p s hs]
  let coords : F ≃ₗ[ZMod p] (Fin s → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) F (GaloisField.finrank p hs)).equivFun
  let M := Fintype.card (F × F)
  have hM_eq : M = p ^ (2 * s) := by
    simp only [M, Fintype.card_prod, hcardF, ← pow_add, two_mul]
  have : NeZero M := ⟨Fintype.card_pos.ne'⟩
  let b := smallBiasModSeedLen p n K
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  let eFF : ZMod M ≃ F × F := Fintype.equivOfCardEq (ZMod.card M)
  let eBit : BitString b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq (by simp)
  let Dseed : PMF (F × F) :=
    ((PMF.uniformOfFintype (Fin (2 ^ b))).map fun u : Fin (2 ^ b) => (u.val : ZMod M)).map eFF
  have hmap_eq :
      (PMF.uniformOfFintype (BitString b)).map (smallBiasModGen p n K) =
        Dseed.map (poweringMod coords n) := by
    simp only [Dseed, pmf_norm]
    relabel_uniform eBit
  have hdist_seed : dist Dseed (PMF.uniformOfFintype (F × F)) ≤ (M : ℝ) / (2 : ℝ) ^ b := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eFF]
    exact (Cslib.Probability.PMF.dist_map_le _ _ eFF).trans
      (by simpa using Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le_div (2 ^ b) M)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hM_div : (M : ℝ) / (2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (K + 2) := by
    have hM_le : M * 2 ^ (K + 2) ≤ 2 ^ b := by
      have hp_clog := Nat.le_trans (Nat.le_succ p) (Nat.le_pow_clog (b := 2) (by decide) (p + 1))
      rw [hM_eq]
      calc p ^ (2 * s) * 2 ^ (K + 2)
          ≤ (2 ^ Nat.clog 2 (p + 1)) ^ (2 * s) * 2 ^ (K + 2) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_clog _)
        _ = 2 ^ b := by
            rw [← pow_mul, mul_comm (Nat.clog 2 (p + 1)), ← pow_add]
            exact congrArg (2 ^ ·) (by
              dsimp only [b, smallBiasModSeedLen]
              ring)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      div_le_half_pow_of_mul_le (Nat.two_pow_pos b) hM_le
  have hpow_div : ((n - 1 : ℕ) : ℝ) / Fintype.card F ≤ (1 / 2 : ℝ) ^ (K + 1) := by
    have hn_clog :=
      Nat.le_trans (by omega : n - 1 ≤ n + 1) (Nat.le_pow_clog (b := 2) (by decide) (n + 1))
    have hle : (n - 1) * 2 ^ (K + 1) ≤ Fintype.card F := by
      rw [hcardF]
      calc (n - 1) * 2 ^ (K + 1) ≤ 2 ^ Nat.clog 2 (n + 1) * 2 ^ (K + 1) :=
            Nat.mul_le_mul_right _ hn_clog
        _ = 2 ^ s := by
            rw [← pow_add]
            simp [s, smallBiasExtDeg, add_assoc]
        _ ≤ p ^ s := Nat.pow_le_pow_left hp2 s
    exact div_le_half_pow_of_mul_le Fintype.card_pos hle
  intro α hα
  rw [hmap_eq, sum_map_mul_complex]
  have hdiff := norm_sum_toReal_sub_le_two_mul_dist Dseed (PMF.uniformOfFintype (F × F))
    (fun z => zmodPiChar α (poweringMod coords n z))
    (fun z => (AddChar.norm_apply (zmodPiChar α) _).le)
  have hbase := isModSmallBias_poweringMod coords n α hα
  rw [sum_map_mul_complex] at hbase
  have htri := norm_add_le
    ((∑ a : F × F, ((Dseed a).toReal : ℂ) * zmodPiChar α (poweringMod coords n a)) -
      ∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
        zmodPiChar α (poweringMod coords n a))
    (∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
      zmodPiChar α (poweringMod coords n a))
  rw [sub_add_cancel] at htri
  have hpow_half : (2 : ℝ) * (1 / 2 : ℝ) ^ (K + 2) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ, pow_succ]
    ring
  linarith [htri, hdiff, hdist_seed, hM_div, hbase, hpow_div]

private theorem clog_two_add_one_le {p : ℕ} (hp : 2 ≤ p) : Nat.clog 2 (p + 1) ≤ p := by
  have hle : p + 1 ≤ 2 ^ p := by
    induction p with
    | zero => omega
    | succ k ih =>
      rcases le_or_gt 2 k with hk | hk
      · have := ih hk
        rw [pow_succ]
        omega
      · interval_cases k <;> omega
  exact Nat.clog_le_of_le_pow hle

/-- Seed-length upper bound `smallBiasModSeedLen p n K ≤ 3 * p * (⌈log₂(n + 1)⌉ + K + 2)`. -/
theorem smallBiasModSeedLen_le {p : ℕ} (hp : 2 ≤ p) (n K : ℕ) :
    smallBiasModSeedLen p n K ≤ 3 * p * (Nat.clog 2 (n + 1) + K + 2) := by
  have hc : Nat.clog 2 (p + 1) ≤ p := clog_two_add_one_le hp
  dsimp only [smallBiasModSeedLen, smallBiasExtDeg]
  nlinarith

/-! ### 3. Phase fooling, convolution, and generalized Viola modulus reduction -/

/-- A distribution `D` on `ι → ZMod r` *`ε`-fools* a complex function `F` if its expectation under
`D` is within `ε` of its uniform average. -/
@[expose] def FoolsPhase {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    (D : PMF (ι → ZMod r)) (ε : ℝ) (F : (ι → ZMod r) → ℂ) : Prop :=
  ‖(∑ x : ι → ZMod r, ((D x).toReal : ℂ) * F x) -
    (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x‖ ≤ ε

/-- Monotonicity of `FoolsPhase` in the error bound. -/
theorem FoolsPhase.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    {D : PMF (ι → ZMod r)} {ε₁ ε₂ : ℝ} {F : (ι → ZMod r) → ℂ}
    (h : FoolsPhase D ε₁ F) (hle : ε₁ ≤ ε₂) : FoolsPhase D ε₂ F :=
  h.trans hle

/-- Sum (convolution) of two independent distributions on an additive monoid. -/
noncomputable def modBindAdd {G : Type*} [Add G] (D₁ D₂ : PMF G) : PMF G :=
  D₁.bind fun x => D₂.map (x + ·)

/-- Complex expectation under an independent additive convolution `modBindAdd D₁ D₂`. -/
theorem sum_modBindAdd_mul_complex {G : Type*} [Fintype G] [Add G]
    (D₁ D₂ : PMF G) (f : G → ℂ) :
    ∑ w : G, ((modBindAdd D₁ D₂ w).toReal : ℂ) * f w =
      ∑ x : G, ((D₁ x).toReal : ℂ) * ∑ y : G, ((D₂ y).toReal : ℂ) * f (x + y) := by
  rw [modBindAdd, sum_bind_mul_complex]
  exact sum_congr rfl fun _ _ => by rw [sum_map_mul_complex]

private theorem modBindAdd_assoc {G : Type*} [AddSemigroup G] (D₁ D₂ D₃ : PMF G) :
    modBindAdd D₁ (modBindAdd D₂ D₃) = modBindAdd (modBindAdd D₁ D₂) D₃ := by
  simp only [modBindAdd, pmf_norm]
  refine congrArg (D₁.bind ·) (funext fun x => congrArg (D₂.bind ·) (funext fun y => ?_))
  congr 1
  funext z
  exact (add_assoc x y z).symm

/-- Sum (convolution) of `d` independent distributions on an arbitrary additive monoid `G`.
Unlike `Cslib.BitString.xorDist` (which is specialized to coordinatewise XOR on `ι → Bool` /
`ZMod 2`), this supports convolution over odd prime alphabets `ι → ZMod p` (`p = m.minFac`) and
intermediate alphabets `ι → ZMod r` required for composite-modulus PRGs. -/
noncomputable def modSumDist {G : Type*} [AddZeroClass G] : ∀ {d : ℕ}, (Fin d → PMF G) → PMF G
  | 0, _ => PMF.pure 0
  | _ + 1, X => modBindAdd (X 0) (modSumDist fun i => X i.succ)

/-- The `0`-fold convolution `modSumDist` is the point mass at `0`. -/
@[simp] theorem modSumDist_zero {G : Type*} [AddZeroClass G] (X : Fin 0 → PMF G) :
    modSumDist X = PMF.pure 0 := by rfl

/-- Unfolding `modSumDist` at `d + 1` peels the first summand `X 0`. -/
theorem modSumDist_succ {G : Type*} [AddZeroClass G] {d : ℕ} (X : Fin (d + 1) → PMF G) :
    modSumDist X = modBindAdd (X 0) (modSumDist fun i => X i.succ) := by rfl

private theorem modBindAdd_foolsPhase_of_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] {Z Y : PMF (ι → ZMod r)} {η : ℝ} {F : (ι → ZMod r) → ℂ}
    (hY : ∀ z : ι → ZMod r, FoolsPhase Y η (fun y => F (z + y))) :
    FoolsPhase (modBindAdd Z Y) η F := by
  rw [FoolsPhase, sum_modBindAdd_mul_complex]
  set μ : ℂ := (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ u : ι → ZMod r, F u
  have hμ : μ = ∑ z : ι → ZMod r, ((Z z).toReal : ℂ) * μ := by
    rw [← Finset.sum_mul, sum_toReal_complex, one_mul]
  rw [hμ]
  refine norm_sum_pmf_sub_le Z _ (fun _ => μ) fun z => ?_
  have hshift : (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ u : ι → ZMod r, F (z + u) = μ :=
    congrArg _ (Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ => rfl)
  rw [← hshift]
  exact hY z

/-- Autocorrelation step of Viola's lemma over `ℂ` for any shift- and derivative-closed class. -/
private theorem viola_sq_autocorrelation_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] {Z Y : PMF (ι → ZMod p)} {lam η : ℝ}
    (hZ : IsModSmallBias p lam Z)
    {F : (ι → ZMod p) → ℂ} (hF1 : ∀ x, ‖F x‖ = 1)
    (hY : ∀ z₁ z₂ : ι → ZMod p, FoolsPhase Y η (fun y => F (z₁ + y) * star (F (z₂ + y)))) :
    ‖∑ w : ι → ZMod p, ((modBindAdd Z Y w).toReal : ℂ) * F w‖ ^ 2 ≤
      ‖(Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u‖ ^ 2 + lam ^ 2 + η := by
  let γ : ℂ := ∑ w : ι → ZMod p, ((modBindAdd Z Y w).toReal : ℂ) * F w
  let μ : ℂ := (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u
  let S_Y (z₁ z₂ : ι → ZMod p) : ℂ :=
    ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) * (F (z₁ + y) * star (F (z₂ + y)))
  let S_U (z₁ z₂ : ι → ZMod p) : ℂ :=
    (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F (z₁ + u) * star (F (z₂ + u))
  have hcs : ‖γ‖ ^ 2 ≤ ∑ y : ι → ZMod p,
      (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 := by
    have hγ_swap : γ = ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) *
        ∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y) := by
      dsimp only [γ]
      rw [sum_modBindAdd_mul_complex]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hnorm_le : ‖γ‖ ≤ ∑ y : ι → ZMod p,
        Real.sqrt (Y y).toReal *
          (Real.sqrt (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖) := by
      rw [hγ_swap]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun y _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hcs_real := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι → ZMod p))
      (fun y => Real.sqrt (Y y).toReal)
      (fun y => Real.sqrt (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖)
    simp_rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Cslib.Probability.PMF.sum_toReal,
      one_mul] at hcs_real
    exact (pow_le_pow_left₀ (norm_nonneg γ) hnorm_le 2).trans hcs_real
  have hsqC (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * star w := by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hreal_eq :
      ∑ y : ι → ZMod p, (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 =
        (∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
          S_Y z₁ z₂).re := by
    have hC : ((∑ y : ι → ZMod p, (Y y).toReal *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 : ℝ) : ℂ) =
        ∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_Y z₁ z₂ := by
      push_cast
      simp_rw [hsqC, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun z₂ _ => ?_
      simp_rw [S_Y, Finset.mul_sum]
      exact sum_congr rfl fun y _ => by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        ring
    rw [← hC, Complex.ofReal_re]
  have hplanch (z₁ z₂ : ι → ZMod p) :
      S_U z₁ z₂ = ∑ α : ι → ZMod p, ((‖fourierCoeff F (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) *
        (zmodPiChar α z₁ * star (zmodPiChar α z₂)) := by
    have h1 : S_U z₁ z₂ = 𝔼 u : ι → ZMod p, F (u + z₁) * conj (F (u + z₂)) := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      exact congrArg _ (sum_congr rfl fun u _ => by
        rw [add_comm u z₁, add_comm u z₂, Complex.star_def])
    rw [h1, ← sum_fourierCoeff_mul_conj]
    refine (Fintype.sum_equiv (zmodPiChar (ι := ι) (r := p)).toEquiv
      (fun α => ((‖fourierCoeff F (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) *
        (zmodPiChar α z₁ * star (zmodPiChar α z₂)))
      (fun χ => fourierCoeff (fun u => F (u + z₁)) χ * conj (fourierCoeff (fun u => F (u + z₂)) χ))
      fun α => ?_).symm
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, fourierCoeff_translate, fourierCoeff_translate,
      map_mul, Complex.ofReal_pow, hsqC, Complex.star_def]
    ring
  have hspec_eq :
      (∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
        S_U z₁ z₂).re =
      ∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 := by
    have hC : ∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_U z₁ z₂ =
        ((∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
          ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hplanch, Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext z₁
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      push_cast
      refine sum_congr rfl fun α _ => ?_
      rw [hsqC (∑ z, ((Z z).toReal : ℂ) * zmodPiChar α z), star_sum, Finset.sum_mul_sum,
        Finset.mul_sum]
      refine sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun z₂ _ => by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        ring
    rw [hC, Complex.ofReal_re]
  have hdiff_le :
      (∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_Y z₁ z₂).re -
      (∑ z₁, ((Z z₁).toReal : ℂ) * ∑ z₂, ((Z z₂).toReal : ℂ) * S_U z₁ z₂).re ≤ η := by
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (norm_sum_pmf_sub_le Z _ _ fun z₁ =>
      norm_sum_pmf_sub_le Z _ _ fun z₂ => by simpa only [FoolsPhase, S_Y, S_U] using hY z₁ z₂)
  have hparseval_ub :
      ∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 ≤ ‖μ‖ ^ 2 + lam ^ 2 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ 0)]
    have h0 : ‖fourierCoeff F (zmodPiChar 0)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar 0 z‖ ^ 2 = ‖μ‖ ^ 2 := by
      simp [map_zero, fourierCoeff_eq_inv_mul_sum, sum_toReal_complex, μ]
    have htail : ∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 ≤ lam ^ 2 :=
      calc _ ≤ (∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2) *
            lam ^ 2 := by
            rw [Finset.sum_mul]
            exact sum_le_sum fun α hα => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hZ α (mem_erase.1 hα).1) 2) (sq_nonneg _)
        _ ≤ 1 * lam ^ 2 := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
              (by rw [sum_norm_sq_fourierCoeff_zmodPiChar]; simp [hF1])) (sq_nonneg _)
        _ = lam ^ 2 := one_mul _
    linarith
  linarith [hcs, hreal_eq, hspec_eq, hdiff_le, hparseval_ub]

/-- Random-shift step of Viola's lemma over `ℂ`. -/
private theorem viola_random_shift_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] {D : PMF (ι → ZMod p)} {η : ℝ} {F : (ι → ZMod p) → ℂ}
    (hD : ∀ u : ι → ZMod p, FoolsPhase D η (fun y => F (y + u) * star (F y))) :
    ‖(∑ y : ι → ZMod p, ((D y).toReal : ℂ) * F y) -
        (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u‖ *
      ‖(Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u‖ ≤ η := by
  let γ : ℂ := ∑ y : ι → ZMod p, ((D y).toReal : ℂ) * F y
  let μ : ℂ := (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ u : ι → ZMod p, F u
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → ZMod p) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
      ∑ u : ι → ZMod p, ∑ y : ι → ZMod p, ((D y).toReal : ℂ) * (F (y + u) * star (F y)) =
      star γ * μ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hstar_γ : star γ = ∑ y : ι → ZMod p, ((D y).toReal : ℂ) * star (F y) := by
      simp only [γ, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hstar_γ, Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    have hshift : ∑ u : ι → ZMod p, F (y + u) = ∑ u : ι → ZMod p, F u :=
      Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl
    have hinner : ∑ u : ι → ZMod p, ((D y).toReal : ℂ) * (F (y + u) * star (F y)) =
        ((D y).toReal : ℂ) * star (F y) * ∑ u : ι → ZMod p, F (y + u) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hinner, hshift]
    dsimp only [μ]
    ring
  have h2 : (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
      ∑ u : ι → ZMod p, (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
        ∑ v : ι → ZMod p, F (v + u) * star (F v) = star μ * μ := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift (v : ι → ZMod p) :
        ∑ u : ι → ZMod p, F (v + u) * star (F v) = (∑ u : ι → ZMod p, F u) * star (F v) := by
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (Equiv.addLeft v) _ _ fun _ => rfl
    simp_rw [hshift, ← Finset.mul_sum]
    have hstar_μ : star μ = (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ v : ι → ZMod p, star (F v) := by
      simp only [μ, star_mul', star_inv₀, star_natCast, star_sum, mul_comm]
    rw [hstar_μ]
    dsimp only [μ]
    ring
  have hnorm_eq : ‖γ - μ‖ * ‖μ‖ = ‖star γ * μ - star μ * μ‖ := by
    rw [← norm_star (γ - μ), ← norm_mul, star_sub, sub_mul]
  rw [hnorm_eq, ← h1, ← h2, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
    Complex.norm_natCast]
  calc (Fintype.card (ι → ZMod p) : ℝ)⁻¹ *
        ‖∑ u : ι → ZMod p, ((∑ y : ι → ZMod p, ((D y).toReal : ℂ) * (F (y + u) * star (F y))) -
          (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ v : ι → ZMod p, F (v + u) * star (F v))‖
      ≤ (Fintype.card (ι → ZMod p) : ℝ)⁻¹ * ∑ _u : ι → ZMod p, η :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun u _ => hD u))
          (by positivity)
    _ = η := by rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Threshold combination of autocorrelation and random-shift bounds over `ℂ`. -/
private theorem viola_combine_complex {γ μ : ℂ} {lam ρ : ℝ} (hlam0 : 0 ≤ lam) (hρ0 : 0 ≤ ρ)
    (hlam : lam ≤ ρ) (hsq : ‖γ‖ ^ 2 ≤ ‖μ‖ ^ 2 + lam ^ 2 + 16 * ρ ^ 2)
    (hprod : ‖γ - μ‖ * ‖μ‖ ≤ 16 * ρ ^ 2) :
    ‖γ - μ‖ ≤ 16 * ρ := by
  by_cases hμ : 4 * ρ ≤ ‖μ‖
  · rcases hρ0.eq_or_lt with rfl | hρ_pos
    · have hlam_eq : lam = 0 := le_antisymm hlam hlam0
      subst hlam_eq
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hsq hprod
      rcases mul_eq_zero.1
        (le_antisymm hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))) with hsub | hμ0
      · simp [hsub]
      · have hμ_zero : μ = 0 := norm_eq_zero.1 hμ0
        have hγ_zero : γ = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg γ])
        simp [hγ_zero, hμ_zero]
    · have hm_pos : 0 < ‖μ‖ := lt_of_lt_of_le (by positivity) hμ
      have hdiv : ‖γ - μ‖ ≤ 16 * ρ ^ 2 / ‖μ‖ := (le_div_iff₀ hm_pos).2 hprod
      have hdiv2 : 16 * ρ ^ 2 / ‖μ‖ ≤ 4 * ρ := (div_le_iff₀ hm_pos).2 (by nlinarith)
      linarith
  · push Not at hμ
    have hlam2 : lam ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hlam0 hlam 2
    have hμ2 : ‖μ‖ ^ 2 ≤ (4 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ.le 2
    have hγ_le : ‖γ‖ ≤ 6 * ρ := by nlinarith [norm_nonneg γ]
    linarith [norm_sub_le γ μ]

/-- **Generalized Viola lemma for derivative-graded classes over `ι → ZMod p`**:
if `Y` `(16 * lam)`-fools `ℱ 0` (`0 ≤ lam ≤ 1`) and `S : Fin d → PMF (ι → ZMod p)` are
`lam`-biased, then `modBindAdd (modSumDist S) Y` `(16 * lam ^ ((1 / 2) ^ d))`-fools `ℱ d`. -/
theorem viola_iter_foolsPhase {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p] :
    ∀ (d : ℕ) (ℱ : Fin (d + 1) → Set ((ι → ZMod p) → ℂ)),
      (∀ t (F : (ι → ZMod p) → ℂ), F ∈ ℱ t → ∀ x, ‖F x‖ = 1) →
      (∀ t (F : (ι → ZMod p) → ℂ), F ∈ ℱ t → ∀ z, (fun x => F (z + x)) ∈ ℱ t) →
      (∀ (t : Fin d) (F : (ι → ZMod p) → ℂ), F ∈ ℱ t.succ → ∀ y,
        (fun x => F (x + y) * star (F x)) ∈ ℱ t.castSucc) →
      ∀ (Y : PMF (ι → ZMod p)) (S : Fin d → PMF (ι → ZMod p)) {lam : ℝ},
        0 ≤ lam → lam ≤ 1 →
        (∀ F ∈ ℱ 0, FoolsPhase Y (16 * lam) F) →
        (∀ j : Fin d, IsModSmallBias p lam (S j)) →
        ∀ F ∈ ℱ (Fin.last d), FoolsPhase (modBindAdd (modSumDist S) Y)
          (16 * lam ^ ((1 / 2 : ℝ) ^ d)) F
  | 0, ℱ, _, _, _, Y, S, lam, _, _, hY, _, F, hF => by
    have hbind : modBindAdd (modSumDist S) Y = Y := by
      rw [modSumDist_zero, modBindAdd, PMF.pure_bind]
      simp only [zero_add]
      exact PMF.map_id Y
    rw [hbind, pow_zero, Real.rpow_one]
    exact hY F hF
  | d + 1, ℱ, hnorm, hshift, hderiv, Y, S, lam, hlam0, hlam1, hY, hS, F, hF => by
    let Y' : PMF (ι → ZMod p) := modBindAdd (modSumDist fun j => S j.succ) Y
    have hY' : ∀ G ∈ ℱ (Fin.last d).castSucc, FoolsPhase Y' (16 * lam ^ ((1 / 2 : ℝ) ^ d)) G :=
      viola_iter_foolsPhase d (fun t => ℱ t.castSucc)
        (fun t => hnorm t.castSucc) (fun t => hshift t.castSucc)
        (fun t => hderiv t.castSucc) Y (fun j => S j.succ) hlam0 hlam1 hY (fun j => hS j.succ)
    rw [modSumDist_succ, ← modBindAdd_assoc]
    have hD' : ∀ G ∈ ℱ (Fin.last d).castSucc,
        FoolsPhase (modBindAdd (S 0) Y') (16 * lam ^ ((1 / 2 : ℝ) ^ d)) G :=
      fun G hG => modBindAdd_foolsPhase_of_shift fun z =>
        hY' _ (hshift (Fin.last d).castSucc G hG z)
    have hderiv_pair (z₁ z₂ : ι → ZMod p) :
        (fun y => F (z₁ + y) * star (F (z₂ + y))) ∈ ℱ (Fin.last d).castSucc := by
      have h2 := hshift (Fin.last d).castSucc _ (hderiv (Fin.last d) F hF (z₁ - z₂)) z₂
      convert h2 using 1
      funext y
      rw [show z₂ + y + (z₁ - z₂) = z₁ + y by abel]
    have hsq := viola_sq_autocorrelation_complex (hS 0) (hnorm (Fin.last (d + 1)) F hF)
      (fun z₁ z₂ => hY' _ (hderiv_pair z₁ z₂))
    have hprod := viola_random_shift_complex (D := modBindAdd (S 0) Y') (F := F)
      (fun u => hD' _ (hderiv (Fin.last d) F hF u))
    let ρ : ℝ := lam ^ ((1 / 2 : ℝ) ^ (d + 1))
    have hρ2 : ρ ^ 2 = lam ^ ((1 / 2 : ℝ) ^ d) := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0, pow_succ]
      congr 1
      ring
    have hlamρ : lam ≤ ρ :=
      Real.self_le_rpow_of_le_one hlam0 hlam1 (pow_le_one₀ (by norm_num) (by norm_num))
    rw [← hρ2] at hsq hprod
    exact viola_combine_complex hlam0 (by positivity) hlamρ hsq hprod

/-- **Modulus reduction for PRGs** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for `m = p * m'` (`2 ≤ m`, `p = m.minFac`, `1 ≤ m'`), set `K' = (K + 4) * 2 ^ d`. If `Y`
`((1 / 2) ^ K')`-fools `e_{m'}(modLowDegree p m' ι (d * (p - 1)))` and `S_0, …, S_{d-1}` are
`((1 / 2) ^ K')`-biased on `ι → ZMod p`, then `modBindAdd (modSumDist S) Y`
`((1 / 2) ^ K)`-fools `e_m(modLowDegree p m ι d)`. -/
theorem modulus_reduction_foolsPhase {m p m' : ℕ} [NeZero m] [NeZero p] [NeZero m']
    (hm : 2 ≤ m) (hp : p = m.minFac) (hmp : m = p * m') {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d K : ℕ} {Y : PMF (ι → ZMod p)} {S : Fin d → PMF (ι → ZMod p)}
    (hY : ∀ R ∈ modLowDegree p m' ι (d * (p - 1)),
      FoolsPhase Y ((1 / 2 : ℝ) ^ ((K + 4) * 2 ^ d)) (fun x => ZMod.stdAddChar (R x)))
    (hS : ∀ j : Fin d, IsModSmallBias p ((1 / 2 : ℝ) ^ ((K + 4) * 2 ^ d)) (S j))
    {P : (ι → ZMod p) → ZMod m} (hP : P ∈ modLowDegree p m ι d) :
    FoolsPhase (modBindAdd (modSumDist S) Y) ((1 / 2 : ℝ) ^ K)
      (fun x => ZMod.stdAddChar (P x)) := by
  let lam : ℝ := (1 / 2 : ℝ) ^ ((K + 4) * 2 ^ d)
  let ℱ : Fin (d + 1) → Set ((ι → ZMod p) → ℂ) := fun t =>
    {G | ∃ (k : ℕ) (_ : k + t.val = d) (y : Fin k → ι → ZMod p) (z : ι → ZMod p),
      G = fun x => ZMod.stdAddChar (iterAddDeriv y P (x + z))}
  have hnorm : ∀ t (G : (ι → ZMod p) → ℂ), G ∈ ℱ t → ∀ x, ‖G x‖ = 1 := by
    rintro t _ ⟨_, _, _, _, rfl⟩ x
    exact AddChar.norm_apply (ZMod.stdAddChar (N := m)) _
  have hshift : ∀ t (G : (ι → ZMod p) → ℂ), G ∈ ℱ t → ∀ w, (fun x => G (w + x)) ∈ ℱ t := by
    rintro t _ ⟨k, hk, y, z, rfl⟩ w
    exact ⟨k, hk, y, w + z, funext fun x =>
      congrArg (fun v => ZMod.stdAddChar (iterAddDeriv y P v)) (by abel)⟩
  have hderiv : ∀ (t : Fin d) (G : (ι → ZMod p) → ℂ), G ∈ ℱ t.succ → ∀ v,
      (fun x => G (x + v) * star (G x)) ∈ ℱ t.castSucc := by
    rintro t _ ⟨k, hk, y, z, rfl⟩ v
    have hk' : k + (t.val + 1) = d := by simpa using hk
    refine ⟨k + 1, by simpa using (by omega : k + 1 + t.val = d), Fin.cons v y, z,
      funext fun x => ?_⟩
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    congr 1
    simp only [iterAddDeriv_succ, Fin.cons_zero, Fin.cons_succ, fwdDiff, add_right_comm]
  have hY0 : ∀ G ∈ ℱ 0, FoolsPhase Y (16 * lam) G := by
    rintro _ ⟨k, hk, y, z, rfl⟩
    obtain rfl : k = d := by simpa using hk
    obtain ⟨c, R, hR, hReq⟩ := iterDeriv_eq_const_add_mul_modLowDegree hm hp hmp hP y z
    have hfun : (fun x : ι → ZMod p => (ZMod.stdAddChar (iterAddDeriv y P (x + z)) : ℂ)) =
        fun x => ZMod.stdAddChar c * ZMod.stdAddChar (R x) := funext fun x => by
      rw [hReq, AddChar.map_add_eq_mul, stdAddChar_mul_liftMod hmp]
    rw [hfun, FoolsPhase]
    have hpull :
        (∑ x, ((Y x).toReal : ℂ) * (ZMod.stdAddChar c * ZMod.stdAddChar (R x))) -
          (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ x, (ZMod.stdAddChar c * ZMod.stdAddChar (R x)) =
        ZMod.stdAddChar c *
          ((∑ x, ((Y x).toReal : ℂ) * ZMod.stdAddChar (R x)) -
            (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ x, ZMod.stdAddChar (R x)) := by
      conv_rhs =>
        rw [mul_sub, Finset.mul_sum, ← mul_assoc, mul_comm (ZMod.stdAddChar c), mul_assoc,
          Finset.mul_sum]
      exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => by ring) rfl
    rw [hpull, norm_mul, AddChar.norm_apply, one_mul]
    exact (hY R hR).trans (by
      dsimp only [lam]
      linarith [show (0 : ℝ) ≤ lam by positivity])
  have hres := viola_iter_foolsPhase d ℱ hnorm hshift hderiv Y S (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hY0 hS _
    ⟨0, by simp, Fin.elim0, 0, funext fun x => by rw [iterAddDeriv_zero, add_zero]⟩
  refine hres.mono (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hexp : (((K + 4) * 2 ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ d = (K + 4 : ℕ) := by
    push_cast
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [hexp, Real.rpow_natCast, pow_add]
  norm_num
  ring

/-! ### 4. Domain reduction for PRGs (pseudorandomness plus noise + hybrid) -/

private theorem sum_modBindAdd_zmodPiChar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] (D₁ D₂ : PMF (ι → ZMod r)) (α : ι → ZMod r) :
    ∑ w : ι → ZMod r, ((modBindAdd D₁ D₂ w).toReal : ℂ) * zmodPiChar α w =
      (∑ x : ι → ZMod r, ((D₁ x).toReal : ℂ) * zmodPiChar α x) *
        ∑ y : ι → ZMod r, ((D₂ y).toReal : ℂ) * zmodPiChar α y := by
  rw [sum_modBindAdd_mul_complex, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [AddChar.map_add_eq_mul]
    ring

/-- **Pseudorandomness plus truncated noise**: if `D` is `lam`-biased on `ι → ZMod r`,
`2 ≤ r < p`, `F : (ι → ZMod r) → ℂ` satisfies `levelL1 F k ≤ (2 ^ e) ^ k` for all `k ≥ 1`,
and `t = p * (e + 1)`, then `D` plus `t` independent copies of `truncMod p r ∘ U_p` `lam`-fools
`F`. -/
theorem smallBias_add_truncNoise_foolsPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℕ} [NeZero p] [NeZero r] (hr : 2 ≤ r) (hrp : r < p)
    {D : PMF (ι → ZMod r)} {lam : ℝ} (hlam : 0 ≤ lam) (hD : IsModSmallBias r lam D)
    {F : (ι → ZMod r) → ℂ} {e : ℕ}
    (hFG : ∀ k, 1 ≤ k → levelL1 F k ≤ ((2 : ℝ) ^ e) ^ k) :
    let t := p * (e + 1)
    let U : PMF (ι → ZMod r) :=
      (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)
    FoolsPhase (modBindAdd D (modSumDist fun _ : Fin t => U)) lam F := by
  intro t U
  have hchar_U (α : ι → ZMod r) :
      ∑ y : ι → ZMod r, ((U y).toReal : ℂ) * zmodPiChar α y =
        (((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α) := by
    dsimp only [U]
    rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex]
    have hprod : ∑ u : ι → ZMod p, zmodPiChar α (fun i => truncMod p r (u i)) =
        ∏ i : ι, ∑ a : ZMod p, ZMod.stdAddChar (α i * truncMod p r a) := by
      simp_rw [zmodPiChar_eq_prod]
      exact (Fintype.prod_sum fun i a => ZMod.stdAddChar (α i * truncMod p r a)).symm
    rw [hprod, show (Fintype.card (ι → ZMod p) : ℂ) = (p : ℂ) ^ Fintype.card ι by
        simp [Fintype.card_pi], ← inv_pow, ← card_univ, ← prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_filter_mul_prod_filter_not univ (fun i => α i ≠ 0)]
    have h0 : ∏ i ∈ univ.filter (fun i => ¬α i ≠ 0),
        ((p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (α i * truncMod p r a)) = 1 :=
      prod_eq_one fun i hi => by
        have hαi : α i = 0 := not_not.1 (mem_filter.1 hi).2
        have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
        simp [hαi, ZMod.card, inv_mul_cancel₀ hp_ne]
    rw [h0, mul_one, ← prod_const]
    exact prod_congr rfl fun i hi => by
      rw [sum_stdAddChar_truncMod hrp.le (mem_filter.1 hi).2, div_eq_inv_mul]
  have hchar_sum (s : ℕ) (α : ι → ZMod r) :
      ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin s => U) y).toReal : ℂ) * zmodPiChar α y =
        ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ s := by
    induction s with
    | zero => rw [modSumDist_zero, sum_pure_mul_complex, pow_zero, AddChar.map_zero_eq_one]
    | succ s ih => rw [modSumDist_succ, sum_modBindAdd_zmodPiChar, hchar_U, ih, pow_succ']
  rw [FoolsPhase]
  have hexp_F :
      (∑ x, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x) -
        (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x, F x =
      ∑ α ∈ univ.erase (0 : ι → ZMod r),
        fourierCoeff F (zmodPiChar α) * (∑ w, ((D w).toReal : ℂ) * zmodPiChar α w) *
          ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t := by
    have hswap : ∑ x, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x =
        ∑ α : ι → ZMod r, fourierCoeff F (zmodPiChar α) *
          ((∑ w, ((D w).toReal : ℂ) * zmodPiChar α w) *
            ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t) := by
      conv_lhs =>
        arg 2
        ext x
        rw [← sum_fourierCoeff_mul_zmodPiChar F x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun α _ => ?_
      rw [← hchar_sum t α, ← sum_modBindAdd_zmodPiChar, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hswap, ← Finset.add_sum_erase univ _ (mem_univ 0)]
    have h0 : fourierCoeff F (zmodPiChar 0) *
        ((∑ w, ((D w).toReal : ℂ) * zmodPiChar 0 w) *
          ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp (0 : ι → ZMod r))) ^ t) =
        (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x, F x := by
      simp [map_zero, fourierCoeff_eq_inv_mul_sum, sum_toReal_complex, freqSupp]
    rw [h0, add_sub_cancel_left]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have hrho : (((p - r : ℕ) : ℝ) / p) ^ t ≤ (1 / 2 : ℝ) ^ (e + 1) := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by cast_linarith [hr, hrp]
    have hbase : ((p - r : ℕ) : ℝ) / p ≤ 1 - (1 : ℝ) / p := by
      rw [Nat.cast_sub hrp.le, sub_div, div_self hp_pos.ne']
      gcongr
      exact_mod_cast (by omega : 1 ≤ r)
    have hbern : (1 - (1 : ℝ) / p) ^ p ≤ 1 / 2 := by
      have hge : (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by linarith [div_nonneg zero_le_one hp1_pos.le]
      have h1 := one_add_mul_le_pow hge p
      have h2 : (2 : ℝ) ≤ (1 + 1 / ((p : ℝ) - 1)) ^ p := by
        have : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := (one_le_div hp1_pos).2 (by linarith)
        have : (p : ℝ) * (1 / ((p : ℝ) - 1)) = (p : ℝ) / ((p : ℝ) - 1) := by ring
        linarith
      have hprod : (1 - (1 : ℝ) / p) ^ p * (1 + 1 / ((p : ℝ) - 1)) ^ p = 1 := by
        have hmul : (1 - (1 : ℝ) / p) * (1 + 1 / ((p : ℝ) - 1)) = 1 := by
          field_simp
          ring
        rw [← mul_pow, hmul, one_pow]
      nlinarith [pow_nonneg (sub_nonneg.2 ((div_le_one hp_pos).2
        (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p))) p]
    calc (((p - r : ℕ) : ℝ) / p) ^ t = ((((p - r : ℕ) : ℝ) / p) ^ p) ^ (e + 1) := by
          dsimp only [t]
          rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ (e + 1) := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_left₀ (by positivity) hbase p).trans hbern) (e + 1)
  have hmaps : ∀ α ∈ univ.erase (0 : ι → ZMod r), #(freqSupp α) ∈ Icc 1 (Fintype.card ι) := by
    intro α hα
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (mem_erase.1 hα).1
    exact mem_Icc.2 ⟨card_pos.2 ⟨i, mem_freqSupp.2 hi⟩, (card_le_univ _).trans_eq card_univ⟩
  have hgeom : ∑ k ∈ Icc 1 (Fintype.card ι), (1 / 2 : ℝ) ^ k ≤ 1 := by
    have hsub : Icc 1 (Fintype.card ι) ⊆ (range (Fintype.card ι + 1)).erase 0 := fun k hk =>
      mem_erase.2 ⟨by
        have := (mem_Icc.1 hk).1
        omega,
        mem_range.2 (by
          have := (mem_Icc.1 hk).2
          omega)⟩
    have hsum := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (Fintype.card ι + 1)
    rw [← Finset.add_sum_erase _ _ (mem_range.2 (Nat.succ_pos _)), pow_zero] at hsum
    have hval : ((1 / 2 : ℝ) ^ (Fintype.card ι + 1) - 1) / ((1 / 2 : ℝ) - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (Fintype.card ι + 1) := by ring
    rw [hval] at hsum
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun k => (1 / 2 : ℝ) ^ k) hsub
      fun _ _ _ => by positivity
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Fintype.card ι + 1)]
  rw [hexp_F]
  calc ‖∑ α ∈ univ.erase (0 : ι → ZMod r),
          fourierCoeff F (zmodPiChar α) * (∑ w, ((D w).toReal : ℂ) * zmodPiChar α w) *
            ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t‖
      ≤ ∑ α ∈ univ.erase (0 : ι → ZMod r),
          ‖fourierCoeff F (zmodPiChar α)‖ * lam * ((1 / 2 : ℝ) ^ (e + 1)) ^ #(freqSupp α) :=
        (norm_sum_le _ _).trans (sum_le_sum fun α hα => by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_natCast,
            Complex.norm_natCast, ← pow_mul, mul_comm #(freqSupp α) t, pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hD α (mem_erase.1 hα).1) (norm_nonneg _))
            (pow_le_pow_left₀ (by positivity) hrho _) (by positivity)
            (mul_nonneg (norm_nonneg _) hlam))
    _ = lam * ∑ k ∈ Icc 1 (Fintype.card ι), levelL1 F k * ((1 / 2 : ℝ) ^ (e + 1)) ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        have hfilt : (univ.erase (0 : ι → ZMod r)).filter (fun α => #(freqSupp α) = k) =
            univ.filter (fun α => #(freqSupp α) = k) := by
          ext α
          simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          rintro rfl
          simp [freqSupp] at h
          omega
        rw [hfilt, levelL1_eq_sum]
        conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
        exact sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2]; ring
    _ ≤ lam * ∑ k ∈ Icc 1 (Fintype.card ι), (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
          (mul_le_mul_of_nonneg_right (hFG k (mem_Icc.1 hk).1) (by positivity)).trans_eq (by
            rw [← mul_pow, pow_succ, ← mul_assoc, ← mul_pow]
            norm_num)) hlam
    _ ≤ lam := (mul_le_mul_of_nonneg_left hgeom hlam).trans_eq (mul_one lam)

/-- Hybrid derandomization step replacing `t` independent uniform draws over `ι → ZMod p` by `t`
independent copies of a distribution `X` fooling `modLowDegree p m ι (d * (p - 1))`. -/
private theorem hybrid_truncMod_le {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hp : p = m.minFac) {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {X : PMF (ι → ZMod p)} {η : ℝ} (hη : 0 ≤ η)
    (hX : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)), FoolsPhase X η (fun u => ZMod.stdAddChar (Q u))) :
    ∀ (t : ℕ) (D : PMF (ι → ZMod r)) (P : (ι → ZMod r) → ZMod m),
      P ∈ modLowDegree r m ι d →
      ‖(∑ x : ι → ZMod r,
          ((modBindAdd D
              (modSumDist fun _ : Fin t => X.map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
            ZMod.stdAddChar (P x)) -
        (∑ x : ι → ZMod r,
          ((modBindAdd D (modSumDist fun _ : Fin t =>
            (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
            ZMod.stdAddChar (P x))‖ ≤ t * η
  | 0, _, _, _ => by simp
  | t + 1, D, P, hP => by
    let φX : PMF (ι → ZMod r) := X.map fun u i => truncMod p r (u i)
    let φU : PMF (ι → ZMod r) :=
      (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)
    let A : ℂ := ∑ x, ((modBindAdd D (modSumDist fun _ : Fin (t + 1) => φX) x).toReal : ℂ) *
      ZMod.stdAddChar (P x)
    let B : ℂ := ∑ x,
      ((modBindAdd (modBindAdd D φU) (modSumDist fun _ : Fin t => φX) x).toReal : ℂ) *
      ZMod.stdAddChar (P x)
    let C : ℂ := ∑ x, ((modBindAdd D (modSumDist fun _ : Fin (t + 1) => φU) x).toReal : ℂ) *
      ZMod.stdAddChar (P x)
    have hAB : ‖A - B‖ ≤ η := by
      have hreord (Z : PMF (ι → ZMod p)) :
          ∑ x, ((modBindAdd (modBindAdd D (Z.map fun u i => truncMod p r (u i)))
              (modSumDist fun _ : Fin t => φX) x).toReal : ℂ) * ZMod.stdAddChar (P x) =
          ∑ w, ((D w).toReal : ℂ) * ∑ y, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ∑ u, ((Z u).toReal : ℂ) *
              ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y)) := by
        rw [sum_modBindAdd_mul_complex, sum_modBindAdd_mul_complex]
        refine sum_congr rfl fun w _ => congrArg _ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_map_mul_complex Z (fun u i => truncMod p r (u i))]
        exact sum_congr rfl fun _ _ => by ring
      have hA_eq : A = ∑ w, ((D w).toReal : ℂ) *
          ∑ y, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ∑ u, ((X u).toReal : ℂ) *
              ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y)) := by
        dsimp only [A]
        rw [modSumDist_succ, modBindAdd_assoc]
        exact hreord X
      have hB_eq : B = ∑ w, ((D w).toReal : ℂ) *
          ∑ y, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
              ∑ u : ι → ZMod p, ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y))) := by
        dsimp only [B]
        rw [hreord (PMF.uniformOfFintype (ι → ZMod p))]
        simp_rw [sum_uniformOfFintype_mul_complex]
      rw [hA_eq, hB_eq]
      refine norm_sum_pmf_sub_le D _ _ fun w =>
        norm_sum_pmf_sub_le (modSumDist fun _ : Fin t => φX) _ _ fun y => hX _ ?_
      exact comp_coordwise_mem_modLowDegree (r := r) (m := m) (p := p) hp.le
        (fun i a => w i + truncMod p r a + y i) hP
    have hBC : ‖B - C‖ ≤ t * η := by
      have hC_eq : C = ∑ x,
          ((modBindAdd (modBindAdd D φU) (modSumDist fun _ : Fin t => φU) x).toReal : ℂ) *
            ZMod.stdAddChar (P x) := by
        dsimp only [C]
        rw [modSumDist_succ, modBindAdd_assoc]
      rw [hC_eq]
      exact hybrid_truncMod_le hp hη hX t (modBindAdd D φU) P hP
    have htri : ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
      rw [show A - C = (A - B) + (B - C) by ring]
      exact norm_add_le _ _
    have hcast : ((t + 1 : ℕ) : ℝ) * η = η + (t : ℝ) * η := by
      push_cast
      ring
    linarith

/-- **Domain reduction for PRGs** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for `m ≥ 2`, `p = m.minFac`, `2 ≤ r < p`, degree `d`, and `K : ℕ`, set
`t = p * (2 * m ^ 2 * d + 1)` and `K' = K + 1 + Nat.clog 2 (t + 1)`. If `D` is
`((1 / 2) ^ (K + 1))`-biased on `ι → ZMod r` and `X` `((1 / 2) ^ K')`-fools
`e_m(modLowDegree p m ι (d * (p - 1)))`, then `D` plus `t` independent truncated copies of `X`
`((1 / 2) ^ K)`-fools `e_m(modLowDegree r m ι d)`. -/
theorem domain_reduction_foolsPhase {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hm : 2 ≤ m) (hp : p = m.minFac) (hr : 2 ≤ r) (hrp : r < p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d K : ℕ}
    {D : PMF (ι → ZMod r)} {X : PMF (ι → ZMod p)}
    (hD : IsModSmallBias r ((1 / 2 : ℝ) ^ (K + 1)) D)
    (hX : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)),
      FoolsPhase X ((1 / 2 : ℝ) ^ (K + 1 + Nat.clog 2 (p * (2 * m ^ 2 * d + 1) + 1)))
        (fun u => ZMod.stdAddChar (Q u)))
    {P : (ι → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m ι d) :
    let t := p * (2 * m ^ 2 * d + 1)
    FoolsPhase (modBindAdd D (modSumDist fun _ : Fin t => X.map fun u i => truncMod p r (u i)))
      ((1 / 2 : ℝ) ^ K) (fun x => ZMod.stdAddChar (P x)) := by
  intro t
  have hFG : ∀ k, 1 ≤ k →
      levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k :=
    fun k _ => levelOneNorm_modLowDegree_le hm hr (hp ▸ hrp.le) hP k
  have hnoise := smallBias_add_truncNoise_foolsPhase (p := p) (r := r) hr hrp (by positivity) hD hFG
  have hhyb := hybrid_truncMod_le (m := m) (p := p) (r := r) hp (by positivity) hX t D P hP
  have ht_le : (t : ℝ) * (1 / 2 : ℝ) ^ (K + 1 + Nat.clog 2 (t + 1)) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
    have hclog : (t : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (t + 1) := by
      exact_mod_cast Nat.le_trans (Nat.le_succ t) (Nat.le_pow_clog (b := 2) (by decide) (t + 1))
    rw [pow_add, ← mul_assoc, mul_comm (t : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact hclog
  rw [FoolsPhase] at hnoise ⊢
  have htri := norm_add_le
    ((∑ x, ((modBindAdd D (modSumDist fun _ : Fin t =>
        X.map fun u i => truncMod p r (u i)) x).toReal : ℂ) * ZMod.stdAddChar (P x)) -
      (∑ x, ((modBindAdd D (modSumDist fun _ : Fin t =>
        (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
        ZMod.stdAddChar (P x)))
    ((∑ x, ((modBindAdd D (modSumDist fun _ : Fin t =>
        (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
        ZMod.stdAddChar (P x)) -
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x, ZMod.stdAddChar (P x))
  rw [sub_add_sub_cancel] at htri
  have hsum_half : (1 / 2 : ℝ) ^ (K + 1) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ]
    ring
  linarith [htri, hhyb, ht_le, hnoise]

/-! ### 5. Binary-seeded recursive PRG and `2 ^ (O(d m ^ 2)) * log(n / ε)` seed length -/

private theorem map_uniform_finCongr {a b : ℕ} {α : Type*} (h : a = b) (f : BitString b → α) :
    (PMF.uniformOfFintype (BitString a)).map (fun s => f (s ∘ finCongr h.symm)) =
      (PMF.uniformOfFintype (BitString b)).map f := by
  relabel_uniform (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool))

private theorem map_add_appendEquiv {G : Type*} [Add G] {a b : ℕ}
    (g₁ : BitString a → G) (g₂ : BitString b → G) :
    (PMF.uniformOfFintype (BitString (a + b))).map
      (fun s => g₁ ((Fin.appendEquiv a b).symm s).1 + g₂ ((Fin.appendEquiv a b).symm s).2) =
      modBindAdd ((PMF.uniformOfFintype (BitString a)).map g₁)
        ((PMF.uniformOfFintype (BitString b)).map g₂) := by
  rw [modBindAdd]
  simp only [pmf_norm]
  relabel_uniform (Fin.appendEquiv a b).symm

private theorem map_sum_blocksEquiv {G : Type*} [AddCommMonoid G] {t s : ℕ}
    (g : BitString s → G) :
    (PMF.uniformOfFintype (BitString (t * s))).map
      (fun seed => ∑ j : Fin t, g (blocksEquiv (m := t) (k := s) seed j)) =
      modSumDist (fun _ : Fin t => (PMF.uniformOfFintype (BitString s)).map g) := by
  have hcomp :
      (PMF.uniformOfFintype (BitString (t * s))).map
        (fun seed => ∑ j : Fin t, g (blocksEquiv (m := t) (k := s) seed j)) =
      (PMF.uniformOfFintype (Fin t → BitString s)).map fun f => ∑ j : Fin t, g (f j) := by
    relabel_uniform (blocksEquiv (m := t) (k := s))
  rw [hcomp]
  clear hcomp
  induction t with
  | zero =>
    classical
    ext x
    rw [PMF.map_apply, modSumDist_zero, PMF.pure_apply, tsum_fintype]
    simp [Finset.univ_unique, PMF.uniformOfFintype_apply]
  | succ k ih =>
    have hsplit : PMF.uniformOfFintype (Fin (k + 1) → BitString s) =
        (PMF.uniformOfFintype (BitString s)).bind fun s₀ =>
          (PMF.uniformOfFintype (Fin k → BitString s)).map (Fin.cons s₀) := by
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv
          (Fin.consEquiv fun _ : Fin (k + 1) => BitString s),
        ← PMF.uniformOfFintype_prod, PMF.map_bind]
      refine congrArg _ (funext fun s₀ => ?_)
      rw [PMF.map_comp]
      rfl
    rw [hsplit, modSumDist_succ, modBindAdd]
    simp only [pmf_norm]
    refine congrArg ((PMF.uniformOfFintype (BitString s)).bind ·) (funext fun s₀ => ?_)
    rw [← ih]
    simp only [pmf_norm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Termination measure for the recursive modular-polynomial PRG:
`2 * m + (if r < m.minFac then 1 else 0)`. -/
@[expose] def prgMeasure (r m : ℕ) : ℕ :=
  2 * m + if r < m.minFac then 1 else 0

/-- Binary seed length of the recursive PRG `modPolyPRG r m d n K`. -/
def modPolyPRGSeedLen (r m d n K : ℕ) : ℕ :=
  if h0 : d = 0 ∨ m < 2 then 0
  else if hdom : r < m.minFac then
    let p := m.minFac
    let t := p * (2 * m ^ 2 * d + 1)
    let K' := K + 1 + Nat.clog 2 (t + 1)
    smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K'
  else
    let p := m.minFac
    let m' := m / p
    let K' := (K + 4) * 2 ^ d
    if _hm' : m' ≤ 1 then
      d * smallBiasModSeedLen p n K'
    else
      d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K'
termination_by prgMeasure r m
decreasing_by
  · simp only [prgMeasure, lt_self_iff_false, ↓reduceIte, add_zero, hdom, ↓reduceIte]
    omega
  · have hm2 : 2 ≤ m := by omega
    have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmp : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hp2 : 2 ≤ m.minFac := hp_prime.two_le
    simp only [prgMeasure]
    have hlt : 2 * (m / m.minFac) + 1 < 2 * m := by nlinarith
    split_ifs <;> omega

/-- Binary-seeded PRG `modPolyPRG` fooling `modLowDegree r m (Fin n) d` within `(1 / 2) ^ K`
(original clean-room construction after the abstract of [LeeLovettNareddyViola2026]; defined
noncomputably via `smallBiasModGen`, so polynomial-time constructibility is not certified here). -/
noncomputable def modPolyPRG (r m d n K : ℕ) (hm : 2 ≤ m) (hrp : r.Prime) (hrle : r ≤ m.minFac) :
    BitString (modPolyPRGSeedLen r m d n K) → (Fin n → ZMod r) :=
  if hd : d = 0 then
    fun _ => 0
  else if hdom : r < m.minFac then
    let p := m.minFac
    let t := p * (2 * m ^ 2 * d + 1)
    let K' := K + 1 + Nat.clog 2 (t + 1)
    have hlen : modPolyPRGSeedLen r m d n K =
        smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K' := by
      rw [modPolyPRGSeedLen]
      have h0 : ¬(d = 0 ∨ m < 2) := by omega
      simp only [h0, ↓reduceDIte, hdom, p, t, K']
    haveI : Fact r.Prime := ⟨hrp⟩
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    let genD := smallBiasModGen r n (K + 1)
    let genX := modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl
    fun seed =>
      let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
      genD pair.1 + ∑ j : Fin t, fun i => truncMod p r (genX (blocksEquiv (m := t) pair.2 j) i)
  else
    let p := m.minFac
    let m' := m / p
    let K' := (K + 4) * 2 ^ d
    have hrp_eq : r = p := le_antisymm hrle (not_lt.1 hdom)
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    if hm' : m' ≤ 1 then
      have hlen : modPolyPRGSeedLen r m d n K = d * smallBiasModSeedLen p n K' := by
        rw [modPolyPRGSeedLen]
        have h0 : ¬(d = 0 ∨ m < 2) := by omega
        simp only [h0, ↓reduceDIte, hdom, hm', p, m', K']
      fun seed =>
        let outP : Fin n → ZMod p :=
          ∑ j : Fin d, smallBiasModGen p n K' (blocksEquiv (m := d) (seed ∘ finCongr hlen.symm) j)
        hrp_eq ▸ outP
    else
      have hlen : modPolyPRGSeedLen r m d n K =
          d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K' := by
        rw [modPolyPRGSeedLen]
        have h0 : ¬(d = 0 ∨ m < 2) := by omega
        simp only [h0, ↓reduceDIte, hdom, hm', p, m', K']
      have hm'2 : 2 ≤ m' := by omega
      have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
      have hp_le_m' : p ≤ m'.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
          ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p))
      let genY := modPolyPRG p m' (d * (p - 1)) n K' hm'2 hp_prime hp_le_m'
      fun seed =>
        let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
        let outP : Fin n → ZMod p :=
          (∑ j : Fin d, smallBiasModGen p n K' (blocksEquiv (m := d) pair.1 j)) + genY pair.2
        hrp_eq ▸ outP
termination_by prgMeasure r m
decreasing_by
  · simp only [prgMeasure, lt_self_iff_false, ↓reduceIte, add_zero, hdom, ↓reduceIte]
    omega
  · have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmp : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hp2 : 2 ≤ m.minFac := hp_prime.two_le
    simp only [prgMeasure]
    have hlt : 2 * (m / m.minFac) + 1 < 2 * m := by nlinarith
    split_ifs <;> omega

/-- **PRG correctness (phase fooling)** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for every `m ≥ 2`, prime `r ≤ m.minFac`, degree `d`, length `n`, and accuracy `K`,
`modPolyPRG r m d n K` fools `x ↦ ZMod.stdAddChar (P x)` within `(1 / 2) ^ K` for every
`P ∈ modLowDegree r m (Fin n) d`. -/
theorem modPolyPRG_foolsPhase (r m d n K : ℕ) (hm : 2 ≤ m) (hrp : r.Prime) (hrle : r ≤ m.minFac)
    [NeZero m] [NeZero r] {P : (Fin n → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m (Fin n) d) :
    FoolsPhase
      ((PMF.uniformOfFintype (BitString (modPolyPRGSeedLen r m d n K))).map
        (modPolyPRG r m d n K hm hrp hrle))
      ((1 / 2 : ℝ) ^ K) (fun x => ZMod.stdAddChar (P x)) := by
  have hconst_fools {n' q : ℕ} [NeZero q] (D : PMF (Fin n' → ZMod q)) (ε : ℝ) (hε : 0 ≤ ε)
      (c : ℂ) : FoolsPhase D ε (fun _ => c) := by
    rw [FoolsPhase, ← Finset.sum_mul, sum_toReal_complex, one_mul, sum_const, card_univ,
      nsmul_eq_mul, inv_mul_cancel_left₀
        (by exact_mod_cast Fintype.card_ne_zero (α := Fin n' → ZMod q)),
      sub_self, norm_zero]
    exact hε
  suffices hmain : ∀ M r m d n K (hm : 2 ≤ m) (hrp : r.Prime) (hrle : r ≤ m.minFac)
      [NeZero m] [NeZero r], prgMeasure r m = M →
      ∀ {P : (Fin n → ZMod r) → ZMod m}, P ∈ modLowDegree r m (Fin n) d →
      FoolsPhase
        ((PMF.uniformOfFintype (BitString (modPolyPRGSeedLen r m d n K))).map
          (modPolyPRG r m d n K hm hrp hrle))
        ((1 / 2 : ℝ) ^ K) (fun x => ZMod.stdAddChar (P x)) from
    hmain (prgMeasure r m) r m d n K hm hrp hrle rfl hP
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro r m d n K hm hrp hrle _ _ hM P hP
    rw [modPolyPRG]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceDIte]
      obtain ⟨c, hc⟩ := modLowDegree_zero_const hP
      simpa only [hc] using hconst_fools (q := r) _ ((1 / 2 : ℝ) ^ K) (by positivity)
        (ZMod.stdAddChar c)
    · simp only [hd, ↓reduceDIte]
      by_cases hdom : r < m.minFac
      · simp only [hdom, ↓reduceDIte]
        set p := m.minFac
        set t := p * (2 * m ^ 2 * d + 1)
        set K' := K + 1 + Nat.clog 2 (t + 1)
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have : NeZero p := ⟨hp_prime.ne_zero⟩
        have : Fact r.Prime := ⟨hrp⟩
        have hlen : modPolyPRGSeedLen r m d n K =
            smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K' := by
          rw [modPolyPRGSeedLen]
          simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, hdom, p, t, K']
        rw [map_uniform_finCongr hlen (f := fun s =>
            smallBiasModGen r n (K + 1) ((Fin.appendEquiv _ _).symm s).1 +
              ∑ j : Fin t, fun i => truncMod p r (modPolyPRG p m (d * (p - 1)) n K' hm hp_prime
                le_rfl (blocksEquiv ((Fin.appendEquiv _ _).symm s).2 j) i)),
          map_add_appendEquiv
            (g₁ := smallBiasModGen r n (K + 1))
            (g₂ := fun s => ∑ j : Fin t, fun i => truncMod p r
              (modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl (blocksEquiv s j) i)),
          map_sum_blocksEquiv
            (g := fun s i =>
              truncMod p r (modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl s i))]
        simp_rw [show (fun _ : Fin t => (PMF.uniformOfFintype _).map
            (fun s i => truncMod p r (modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl s i))) =
            fun _ : Fin t => ((PMF.uniformOfFintype _).map
              (modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl)).map
                fun u i => truncMod p r (u i) from funext fun _ => by
                  rw [PMF.map_comp]
                  rfl]
        have hM_lt : prgMeasure p m < M := by
          rw [← hM]
          simp only [prgMeasure, p, lt_self_iff_false, ↓reduceIte, add_zero, hdom]
          omega
        exact domain_reduction_foolsPhase (m := m) (p := p) (r := r) hm rfl hrp.two_le hdom
          (isModSmallBias_smallBiasModGen r n (K + 1))
          (fun Q hQ => ih (prgMeasure p m) hM_lt p m (d * (p - 1)) n K' hm hp_prime le_rfl rfl hQ)
          hP
      · simp only [hdom, ↓reduceDIte]
        obtain rfl : r = m.minFac := le_antisymm hrle (not_lt.1 hdom)
        set m' := m / m.minFac
        set K' := (K + 4) * 2 ^ d
        have : Fact m.minFac.Prime := ⟨hrp⟩
        have hmp : m = m.minFac * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
        have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hrp.pos
        have : NeZero m' := ⟨by omega⟩
        by_cases hm' : m / m.minFac ≤ 1
        · simp only [hm', ↓reduceDIte]
          have hlen : modPolyPRGSeedLen m.minFac m d n K =
              d * smallBiasModSeedLen m.minFac n K' := by
            rw [modPolyPRGSeedLen]
            simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, lt_irrefl, hm', K']
          rw [map_uniform_finCongr hlen (f := fun s =>
              ∑ j : Fin d, smallBiasModGen m.minFac n K' (blocksEquiv s j)),
            map_sum_blocksEquiv]
          have hpure : (modSumDist fun _ : Fin d =>
              (PMF.uniformOfFintype _).map (smallBiasModGen m.minFac n K')) =
              modBindAdd (modSumDist fun _ : Fin d =>
                (PMF.uniformOfFintype _).map (smallBiasModGen m.minFac n K')) (PMF.pure 0) := by
            simp only [modBindAdd, PMF.pure_map, add_zero, PMF.bind_pure]
          rw [hpure]
          have hY : ∀ R ∈ modLowDegree m.minFac m' (Fin n) (d * (m.minFac - 1)),
              FoolsPhase (PMF.pure 0) ((1 / 2 : ℝ) ^ K') (fun x => ZMod.stdAddChar (R x)) := by
            intro R _
            have : Subsingleton (ZMod m') :=
              Fintype.card_le_one_iff_subsingleton.1 (by rw [ZMod.card]; omega)
            have hR0 : ∀ x, R x = 0 := fun x => Subsingleton.elim (R x) 0
            simpa only [hR0] using hconst_fools (q := m.minFac) (PMF.pure 0) ((1 / 2 : ℝ) ^ K')
              (by positivity) (ZMod.stdAddChar (0 : ZMod m'))
          exact modulus_reduction_foolsPhase (m := m) (p := m.minFac) (m' := m') hm rfl hmp hY
            (fun _ => isModSmallBias_smallBiasModGen m.minFac n K') hP
        · simp only [hm', ↓reduceDIte]
          have hm'2 : 2 ≤ m' := by omega
          have hlen : modPolyPRGSeedLen m.minFac m d n K =
              d * smallBiasModSeedLen m.minFac n K' +
                modPolyPRGSeedLen m.minFac m' (d * (m.minFac - 1)) n K' := by
            rw [modPolyPRGSeedLen]
            simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, lt_irrefl, hm', K', m']
          have hp_le_m' : m.minFac ≤ m'.minFac :=
            Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
              ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' m.minFac))
          rw [map_uniform_finCongr hlen (f := fun s =>
              (∑ j : Fin d, smallBiasModGen m.minFac n K'
                (blocksEquiv ((Fin.appendEquiv _ _).symm s).1 j)) +
                modPolyPRG m.minFac m' (d * (m.minFac - 1)) n K' hm'2 hrp hp_le_m'
                  ((Fin.appendEquiv _ _).symm s).2),
            map_add_appendEquiv
              (g₁ := fun s => ∑ j : Fin d, smallBiasModGen m.minFac n K' (blocksEquiv s j))
              (g₂ := modPolyPRG m.minFac m' (d * (m.minFac - 1)) n K' hm'2 hrp hp_le_m'),
            map_sum_blocksEquiv]
          have hM_lt : prgMeasure m.minFac m' < M := by
            rw [← hM]
            have hr2 : 2 ≤ m.minFac := hrp.two_le
            simp only [prgMeasure]
            have hlt : 2 * m' + 1 < 2 * m := by nlinarith
            split_ifs <;> omega
          exact modulus_reduction_foolsPhase (m := m) (p := m.minFac) (m' := m') hm rfl hmp
            (fun R hR => ih (prgMeasure m.minFac m') hM_lt m.minFac m' (d * (m.minFac - 1)) n K'
              hm'2 hrp hp_le_m' rfl hR)
            (fun _ => isModSmallBias_smallBiasModGen m.minFac n K') hP

/-- **Seed-length upper bound (`2 ^ (O(d m ^ 2)) * (log n + K)`)** (original clean-room proof after
the abstract of [LeeLovettNareddyViola2026]):
for every `m ≥ 2`, `2 ≤ r ≤ m.minFac`, `d, n, K : ℕ`,
`modPolyPRGSeedLen r m d n K ≤ 2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4)`. -/
theorem modPolyPRGSeedLen_le :
    ∀ (m : ℕ), 2 ≤ m →
      (∀ (d n K : ℕ),
        modPolyPRGSeedLen m.minFac m d n K ≤
          2 ^ (10 * m * (m / m.minFac) * d) * (Nat.clog 2 (n + 1) + K + 4)) ∧
      (∀ (r : ℕ), 2 ≤ r → r ≤ m.minFac → ∀ (d n K : ℕ),
        modPolyPRGSeedLen r m d n K ≤
          2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    set p := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp2 : 2 ≤ p := hp_prime.two_le
    set m' := m / p
    have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
    have hnat_pow (a : ℕ) : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
    have hpart1 : ∀ d n K,
        modPolyPRGSeedLen p m d n K ≤
          2 ^ (10 * m * m' * d) * (Nat.clog 2 (n + 1) + K + 4) := by
      intro d n K
      rw [modPolyPRGSeedLen]
      by_cases hd : d = 0
      · simp [hd]
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
        simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte,
          show ¬(p < m.minFac) from lt_irrefl p]
        set K' := (K + 4) * 2 ^ d
        have hL_step : Nat.clog 2 (n + 1) + K' + 4 ≤
            2 ^ (d + 1) * (Nat.clog 2 (n + 1) + K + 4) := by
          have h2d : 2 ≤ 2 ^ d :=
            (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hd1)
          dsimp only [K']
          rw [pow_succ']
          nlinarith
        have hsb_term : d * smallBiasModSeedLen p n K' ≤
            2 ^ (2 * d + p + 3) * (Nat.clog 2 (n + 1) + K + 4) := by
          have h3dp : 3 * d * p * 2 ^ (d + 1) ≤ 2 ^ (2 * d + p + 3) :=
            calc 3 * d * p * 2 ^ (d + 1) ≤ 2 ^ 2 * 2 ^ d * 2 ^ p * 2 ^ (d + 1) := by
                  gcongr
                  · norm_num
                  · exact hnat_pow d
                  · exact hnat_pow p
              _ = 2 ^ (2 * d + p + 3) := by
                  rw [← pow_add, ← pow_add, ← pow_add]
                  congr 1
                  omega
          calc d * smallBiasModSeedLen p n K'
              ≤ 3 * d * p * (Nat.clog 2 (n + 1) + K' + 4) := by
                have := smallBiasModSeedLen_le hp2 n K'
                nlinarith
            _ ≤ (3 * d * p * 2 ^ (d + 1)) * (Nat.clog 2 (n + 1) + K + 4) := by
                have := Nat.mul_le_mul_left (3 * d * p) hL_step
                linarith
            _ ≤ 2 ^ (2 * d + p + 3) * (Nat.clog 2 (n + 1) + K + 4) := Nat.mul_le_mul_right _ h3dp
        by_cases hm'1 : m / m.minFac ≤ 1
        · simp only [hm'1, ↓reduceDIte]
          change m' ≤ 1 at hm'1
          refine hsb_term.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
          have hm'_eq : m' = 1 := by omega
          have hpm_eq : m = p := by rw [hmp, hm'_eq, mul_one]
          rw [hpm_eq, hm'_eq, mul_one]
          nlinarith
        · simp only [hm'1, ↓reduceDIte]
          change ¬m' ≤ 1 at hm'1
          have hm'2 : 2 ≤ m' := by omega
          have hp_le_m' : p ≤ m'.minFac :=
            Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
              ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p))
          have hrec := (ih m' (by nlinarith) hm'2).2 p hp2 hp_le_m' (d * (p - 1)) n K'
          have hrec' : modPolyPRGSeedLen p m' (d * (p - 1)) n K' ≤
              2 ^ (10 * m' ^ 2 * (d * (p - 1)) + (d + 1)) * (Nat.clog 2 (n + 1) + K + 4) := by
            calc _ ≤ 2 ^ (10 * m' ^ 2 * (d * (p - 1))) *
                  (2 ^ (d + 1) * (Nat.clog 2 (n + 1) + K + 4)) :=
                hrec.trans (Nat.mul_le_mul_left _ hL_step)
              _ = _ := by rw [← mul_assoc, ← pow_add]
          have hE_pos : 1 ≤ 10 * m * m' * d := Nat.one_le_iff_ne_zero.2 (by positivity)
          have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
          have hmd : 10 * m * d ≤ 10 * m * m' * d := by
            calc 10 * m * d = 10 * d * m := by ring
              _ ≤ 10 * d * (m * m') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right m hm'_pos)
              _ = 10 * m * m' * d := by ring
          have hexp1 : 2 * d + p + 3 ≤ 10 * m * m' * d - 1 := by
            have : 2 * d + p + 4 ≤ 10 * m * m' * d := by nlinarith
            omega
          have hexp2 : 10 * m' ^ 2 * (d * (p - 1)) + (d + 1) ≤ 10 * m * m' * d - 1 := by
            have hsplit : 10 * m * m' * d = 10 * m' ^ 2 * (d * (p - 1)) + 10 * m' ^ 2 * d := by
              have hp_eq : p = (p - 1) + 1 := by omega
              calc 10 * m * m' * d = 10 * ((p - 1) + 1) * m' * m' * d := by
                    rw [hmp, ← hp_eq]
                    ring
                _ = 10 * m' ^ 2 * (d * (p - 1)) + 10 * m' ^ 2 * d := by ring
            have : 40 * d ≤ 10 * m' ^ 2 * d := by
              calc 40 * d = 10 * 4 * d := by ring
                _ ≤ 10 * m' ^ 2 * d := by
                    gcongr
                    nlinarith
            omega
          calc d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K'
              ≤ 2 ^ (10 * m * m' * d - 1) * (Nat.clog 2 (n + 1) + K + 4) +
                  2 ^ (10 * m * m' * d - 1) * (Nat.clog 2 (n + 1) + K + 4) :=
                Nat.add_le_add
                  (hsb_term.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hexp1)))
                  (hrec'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hexp2)))
            _ = (2 * 2 ^ (10 * m * m' * d - 1)) * (Nat.clog 2 (n + 1) + K + 4) := by ring
            _ = 2 ^ (10 * m * m' * d) * (Nat.clog 2 (n + 1) + K + 4) := by
                rw [← pow_succ', Nat.sub_add_cancel hE_pos]
    refine ⟨hpart1, fun r hr hrp d n K => ?_⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [modPolyPRGSeedLen]
      simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rcases eq_or_lt_of_le hrp with rfl | hr_lt
      · refine (hpart1 d n K).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
        rw [sq, ← mul_assoc 10 m m]
        exact Nat.mul_le_mul_right d (Nat.mul_le_mul_left (10 * m) (Nat.div_le_self m p))
      · rw [modPolyPRGSeedLen]
        simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, show r < m.minFac from hr_lt]
        set t := p * (2 * m ^ 2 * d + 1)
        set K' := K + 1 + Nat.clog 2 (t + 1)
        have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
        have ht_ge2 : 2 ≤ t := by
          dsimp only [t]
          nlinarith [show 1 ≤ m ^ 2 * d by nlinarith]
        have ht_ub : t ≤ 3 * p * m ^ 2 * d := by
          have : 1 ≤ m ^ 2 * d := Nat.mul_pos (by nlinarith) hd1
          dsimp only [t]
          nlinarith
        have h6r_le_t2 : 6 * r ≤ t ^ 2 := by
          have : 3 * 3 ≤ t :=
            Nat.mul_le_mul (by omega) (by nlinarith [Nat.mul_pos (by nlinarith : 1 ≤ m ^ 2) hd1])
          have : p ≤ t := Nat.le_mul_of_pos_right p (by omega)
          nlinarith
        have hsb' : smallBiasModSeedLen r n (K + 1) ≤ 6 * r * (Nat.clog 2 (n + 1) + K + 4) := by
          have := smallBiasModSeedLen_le hr n (K + 1)
          nlinarith
        have hL_step : Nat.clog 2 (n + 1) + K' + 4 ≤ 2 * t * (Nat.clog 2 (n + 1) + K + 4) := by
          have hclog_t : Nat.clog 2 (t + 1) ≤ t := clog_two_add_one_le ht_ge2
          dsimp only [K']
          nlinarith
        have hrec' : t * modPolyPRGSeedLen p m (d * (p - 1)) n K' ≤
            (2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) * (Nat.clog 2 (n + 1) + K + 4) := by
          have hrec := (hpart1 (d * (p - 1)) n K').trans (Nat.mul_le_mul_left _ hL_step)
          exact (Nat.mul_le_mul_left t hrec).trans_eq (by ring)
        have h3t2 : 3 * t ^ 2 ≤ 2 ^ (10 * m * m' * d) := by
          have hpow_ub : 3 * t ^ 2 ≤ 2 ^ (5 + 6 * m + 2 * d) :=
            calc 3 * t ^ 2 ≤ 3 * (3 * p * m ^ 2 * d) ^ 2 :=
                  Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ht_ub 2)
              _ = 27 * p ^ 2 * m ^ 4 * d ^ 2 := by ring
              _ ≤ 2 ^ 5 * (2 ^ m) ^ 2 * (2 ^ m) ^ 4 * (2 ^ d) ^ 2 := by
                  gcongr
                  · norm_num
                  · exact hp_le_m.trans (hnat_pow m)
                  · exact hnat_pow m
                  · exact hnat_pow d
              _ = 2 ^ (5 + 6 * m + 2 * d) := by
                  simp only [← pow_mul, ← pow_add]
                  congr 1
                  omega
          have hexp : 5 + 6 * m + 2 * d ≤ 10 * m * m' * d := by
            have hmd : 10 * m * d ≤ 10 * m * m' * d := by
              calc 10 * m * d = 10 * d * m := by ring
                _ ≤ 10 * d * (m * m') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right m hm'_pos)
                _ = 10 * m * m' * d := by ring
            nlinarith
          exact hpow_ub.trans (Nat.pow_le_pow_right two_pos hexp)
        have hsplit : 10 * m ^ 2 * d = 10 * m * m' * (d * (p - 1)) + 10 * m * m' * d := by
          have hp_eq : p = (p - 1) + 1 := by omega
          calc 10 * m ^ 2 * d = 10 * m * (((p - 1) + 1) * m') * d := by
                rw [sq, ← hp_eq, ← hmp]
                ring
            _ = 10 * m * m' * (d * (p - 1)) + 10 * m * m' * d := by ring
        have h6r_le : 6 * r ≤ t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1))) :=
          h6r_le_t2.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        calc smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K'
            ≤ (6 * r + 2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) *
                (Nat.clog 2 (n + 1) + K + 4) := by
              rw [add_mul]
              exact Nat.add_le_add hsb' hrec'
          _ ≤ (3 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) * (Nat.clog 2 (n + 1) + K + 4) :=
              Nat.mul_le_mul_right _ (by linarith)
          _ ≤ (2 ^ (10 * m * m' * d) * 2 ^ (10 * m * m' * (d * (p - 1)))) *
                (Nat.clog 2 (n + 1) + K + 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3t2)
          _ = 2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4) := by
              rw [← pow_add, add_comm, ← hsplit]

end Cslib.Probability.ModCompositePolyPRG
