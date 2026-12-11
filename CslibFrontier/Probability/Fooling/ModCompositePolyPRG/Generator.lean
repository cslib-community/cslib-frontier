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
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-seeded PRG for degree-`d` modular polynomials

Original clean-room formalization of a binary-seeded pseudorandom generator construction after the
public ECCC TR26-251 abstract of Lee, Lovett, Nareddy, and Viola [LeeLovettNareddyViola2026]
(internal paper theorem/lemma/section numbering and constants are not verified against the primary
PDF): for every modulus `m ≥ 2` (prime or composite), prime alphabet `r ≤ m.minFac` (in particular
`r = 2`), degree `d`, length `n`, and accuracy parameter `K`, constructs a binary-seeded generator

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
   `(16 * λ ^ (1 / 2 ^ d))`-fooling distribution for `modLowDegree p m ι d`. Note that the
   additive convolution `modSumDist` generalizes `Cslib.BitString.xorDist` (`ViolaLowDegree.lean`,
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
* `Cslib.Probability.ModCompositePolyPRG.FoolsPhase`: complex phase fooling on `ι → ZMod r`.
* `Cslib.Probability.ModCompositePolyPRG.smallBiasModGen`: noncomputable binary-seeded small-bias
  generator over `Fin n → ZMod p` (polynomial-time constructibility is not certified here).
* `Cslib.Probability.ModCompositePolyPRG.modSumDist`: independent convolution of `d` distributions
  on an arbitrary additive monoid `G` (generalizing `Cslib.BitString.xorDist` beyond `ZMod 2`).
* `Cslib.Probability.ModCompositePolyPRG.modPolyPRGSeedLen`,
  `Cslib.Probability.ModCompositePolyPRG.modPolyPRG`: recursive binary-seeded PRG (noncomputable;
  polynomial-time constructibility is not certified here).

## Main results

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

open Finset Cslib.Fourier Cslib.Probability
open Cslib.BitString hiding fourierCoeff
open scoped BigOperators ComplexConjugate Cslib.Probability.PMF

/-! ### 1. Complex expectation helpers for finite `PMF`s -/

private theorem sum_toReal_complex {α : Type*} [Fintype α] (D : PMF α) :
    ∑ x : α, ((D x).toReal : ℂ) = 1 := by
  exact_mod_cast Cslib.Probability.PMF.sum_toReal D

/-- Complex expectation formula for a mapped finite `PMF`. -/
theorem sum_map_mul_complex {α β : Type*} [Fintype α] [Fintype β]
    (D : PMF α) (f : α → β) (g : β → ℂ) :
    ∑ y : β, ((D.map f y).toReal : ℂ) * g y = ∑ x : α, ((D x).toReal : ℂ) * g (f x) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact Cslib.Probability.PMF.sum_map_mul D f (fun y => (g y).re)
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact Cslib.Probability.PMF.sum_map_mul D f (fun y => (g y).im)

private theorem sum_bind_mul_complex {α β : Type*} [Fintype α] [Fintype β]
    (D : PMF α) (f : α → PMF β) (g : β → ℂ) :
    ∑ y : β, ((D.bind f y).toReal : ℂ) * g y =
      ∑ x : α, ((D x).toReal : ℂ) * ∑ y : β, ((f x y).toReal : ℂ) * g y := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact Cslib.Probability.PMF.sum_bind_mul D f (fun y => (g y).re)
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact Cslib.Probability.PMF.sum_bind_mul D f (fun y => (g y).im)

private theorem sum_uniformOfFintype_mul_complex {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℂ) :
    ∑ x : α, (((PMF.uniformOfFintype α) x).toReal : ℂ) * g x =
      (Fintype.card α : ℂ)⁻¹ * ∑ x : α, g x := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]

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
      ≤ ∑ a : α, ‖((p a).toReal : ℂ) * g a - ((q a).toReal : ℂ) * g a‖ := norm_sum_le _ _
    _ ≤ ∑ a : α, |(p a).toReal - (q a).toReal| := sum_le_sum fun a _ => hterm a
    _ = 2 * ((∑ a : α, |(p a).toReal - (q a).toReal|) / 2) := by ring

/-! ### 2. Small-bias distributions over `ι → ZMod p` and binary-seeded powering -/

/-- A distribution `D` on `ι → ZMod p` is *`lam`-biased* if every nontrivial Fourier character
`zmodPiChar α` (`α ≠ 0`) has expectation of norm at most `lam` under `D`. -/
@[expose] def IsModSmallBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [NeZero p] (lam : ℝ) (D : PMF (ι → ZMod p)) : Prop :=
  ∀ α : ι → ZMod p, α ≠ 0 →
    ‖∑ x : ι → ZMod p, ((D x).toReal : ℂ) * zmodPiChar α x‖ ≤ lam

theorem IsModSmallBias.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] {lam₁ lam₂ : ℝ} {D : PMF (ι → ZMod p)}
    (h : IsModSmallBias p lam₁ D) (hle : lam₁ ≤ lam₂) : IsModSmallBias p lam₂ D :=
  fun α hα => (h α hα).trans hle

/-- The Alon–Goldreich–Håstad–Peralta powering sample space over a finite field `F` of size
`p ^ s`, using an `𝔽_p`-linear coordinate equivalence `coords : F ≃ₗ[ZMod p] (Fin s → ZMod p)`. -/
def poweringMod {p s : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (coords : F ≃ₗ[ZMod p] (Fin s → ZMod p)) (n : ℕ) (seed : F × F) : Fin n → ZMod p :=
  fun i => ∑ j : Fin s, coords (seed.1 ^ (i : ℕ)) j * coords seed.2 j

/-- The `𝔽_p`-powering sample space is `((n - 1) / |F|)`-biased over `Fin n → ZMod p`. -/
theorem isModSmallBias_poweringMod {p s : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F]
    (coords : F ≃ₗ[ZMod p] (Fin s → ZMod p)) (n : ℕ) :
    IsModSmallBias p (((n - 1 : ℕ) : ℝ) / Fintype.card F)
      ((PMF.uniformOfFintype (F × F)).map (poweringMod coords n)) := by
  classical
  intro α hα
  have hF_pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF_ne : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  -- Rewrite `zmodPiChar α (poweringMod coords n (x, y))` as an inner product with `coords y`.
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
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hinner (x : F) :
      ∑ y : F, zmodPiChar α (poweringMod coords n (x, y)) =
        if poly.eval x = 0 then (Fintype.card F : ℂ) else 0 := by
    simp_rw [hchi x]
    rw [Fintype.sum_equiv coords.toEquiv (fun y => zmodPiChar (coords (poly.eval x)) (coords y))
      (fun w => zmodPiChar (coords (poly.eval x)) w) (fun _ => rfl), sum_zmodPiChar]
    have hcard : Fintype.card (Fin s → ZMod p) = Fintype.card F :=
      (Fintype.card_congr coords.toEquiv).symm
    have hiff : coords (poly.eval x) = 0 ↔ poly.eval x = 0 :=
      map_eq_zero_iff coords coords.injective
    rw [hcard]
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
  -- Delegate the root count of `poly` to `card_filter_sum_mul_pow_eq_zero_le`.
  have hαF : (fun i : Fin n => algebraMap (ZMod p) F (α i)) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hα
    intro h0
    exact hi₀ ((algebraMap (ZMod p) F).injective (by simpa using congrFun h0 i₀))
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
  have hM_pos : 0 < M := Fintype.card_pos
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  let eFF : ZMod M ≃ F × F := Fintype.equivOfCardEq (ZMod.card M)
  let eBit : BitString (smallBiasModSeedLen p n K) ≃ Fin (2 ^ smallBiasModSeedLen p n K) :=
    Fintype.equivFinOfCardEq (by simp)
  fun seed => poweringMod coords n (eFF ((eBit seed).val : ZMod M))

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
  have hrank : Module.finrank (ZMod p) F = s := GaloisField.finrank p hs
  let coords : F ≃ₗ[ZMod p] (Fin s → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) F hrank).equivFun
  let M := Fintype.card (F × F)
  have hM_eq : M = p ^ (2 * s) := by
    simp only [M, Fintype.card_prod, hcardF, ← pow_add, two_mul]
  have hM_pos : 0 < M := Fintype.card_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  let b := smallBiasModSeedLen p n K
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  let eFF : ZMod M ≃ F × F := Fintype.equivOfCardEq (ZMod.card M)
  let eBit : BitString b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq (by simp)
  have hgen_eq : smallBiasModGen p n K =
      poweringMod coords n ∘ eFF ∘ (fun u : Fin (2 ^ b) => (u.val : ZMod M)) ∘ eBit := rfl
  -- Bound the statistical distance between the binary-sampled seed in `F × F` and uniform.
  let Dseed : PMF (F × F) :=
    ((PMF.uniformOfFintype (Fin (2 ^ b))).map fun u : Fin (2 ^ b) => (u.val : ZMod M)).map eFF
  have hmap_eq :
      (PMF.uniformOfFintype (BitString b)).map (smallBiasModGen p n K) =
        Dseed.map (poweringMod coords n) := by
    rw [hgen_eq, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv eBit]
  have hdist_seed : dist Dseed (PMF.uniformOfFintype (F × F)) ≤ (M : ℝ) / (2 : ℝ) ^ b := by
    have h1 := Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le_div (2 ^ b) M
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eFF]
    exact (Cslib.Probability.PMF.dist_map_le _ _ eFF).trans (by simpa using h1)
  -- Show `M / 2 ^ b ≤ (1 / 2) ^ (K + 2)` and `(n - 1) / p ^ s ≤ (1 / 2) ^ (K + 1)`.
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hM_div : (M : ℝ) / (2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (K + 2) := by
    have hp_clog : p ≤ 2 ^ Nat.clog 2 (p + 1) :=
      Nat.le_trans (Nat.le_succ p) (Nat.le_pow_clog (by decide) (p + 1))
    have hM_le : M * 2 ^ (K + 2) ≤ 2 ^ b := by
      rw [hM_eq]
      calc p ^ (2 * s) * 2 ^ (K + 2)
          ≤ (2 ^ Nat.clog 2 (p + 1)) ^ (2 * s) * 2 ^ (K + 2) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_clog _)
        _ = 2 ^ (2 * s * Nat.clog 2 (p + 1) + K + 2) := by
            rw [← pow_mul, mul_comm (Nat.clog 2 (p + 1)), ← pow_add, add_assoc]
        _ = 2 ^ b := rfl
    have hM_leR : (M : ℝ) * (2 : ℝ) ^ (K + 2) ≤ (2 : ℝ) ^ b := by exact_mod_cast hM_le
    rw [one_div, inv_pow, div_le_iff₀ (by positivity)]
    calc (M : ℝ) = (M : ℝ) * (2 : ℝ) ^ (K + 2) * ((2 : ℝ) ^ (K + 2))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ (K + 2))⁻¹ := by gcongr
      _ = ((2 : ℝ) ^ (K + 2))⁻¹ * (2 : ℝ) ^ b := by ring
  have hpow_div : ((n - 1 : ℕ) : ℝ) / Fintype.card F ≤ (1 / 2 : ℝ) ^ (K + 1) := by
    have hn_clog : n - 1 ≤ 2 ^ Nat.clog 2 (n + 1) :=
      Nat.le_trans (by omega) (Nat.le_pow_clog (by decide) (n + 1))
    have hle : (n - 1) * 2 ^ (K + 1) ≤ p ^ s := by
      calc (n - 1) * 2 ^ (K + 1)
          ≤ 2 ^ Nat.clog 2 (n + 1) * 2 ^ (K + 1) := Nat.mul_le_mul_right _ hn_clog
        _ = 2 ^ s := by rw [← pow_add]; simp [s, smallBiasExtDeg, add_assoc]
        _ ≤ p ^ s := Nat.pow_le_pow_left hp2 s
    have hleR : ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (K + 1) ≤ (Fintype.card F : ℝ) := by
      rw [hcardF]; exact_mod_cast hle
    rw [one_div, inv_pow, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := F))]
    calc ((n - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (K + 1) * ((2 : ℝ) ^ (K + 1))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (Fintype.card F : ℝ) * ((2 : ℝ) ^ (K + 1))⁻¹ := by gcongr
      _ = ((2 : ℝ) ^ (K + 1))⁻¹ * (Fintype.card F : ℝ) := by ring
  -- Combine via triangle inequality.
  intro α hα
  rw [hmap_eq, sum_map_mul_complex]
  have hdiff := norm_sum_toReal_sub_le_two_mul_dist Dseed (PMF.uniformOfFintype (F × F))
    (fun z => zmodPiChar α (poweringMod coords n z))
    (fun z => (AddChar.norm_apply (zmodPiChar α) _).le)
  have hbase := isModSmallBias_poweringMod coords n α hα
  rw [sum_map_mul_complex] at hbase
  have htri :
      ‖∑ a : F × F, ((Dseed a).toReal : ℂ) * zmodPiChar α (poweringMod coords n a)‖ ≤
        ‖(∑ a : F × F, ((Dseed a).toReal : ℂ) * zmodPiChar α (poweringMod coords n a)) -
          ∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
            zmodPiChar α (poweringMod coords n a)‖ +
        ‖∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
            zmodPiChar α (poweringMod coords n a)‖ := by
    have := norm_add_le
      ((∑ a : F × F, ((Dseed a).toReal : ℂ) * zmodPiChar α (poweringMod coords n a)) -
        ∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
          zmodPiChar α (poweringMod coords n a))
      (∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
        zmodPiChar α (poweringMod coords n a))
    simpa [sub_add_cancel] using this
  have hpow_half : (2 : ℝ) * (1 / 2 : ℝ) ^ (K + 2) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ, pow_succ]
    ring
  linarith [hdiff, hdist_seed, hM_div, hbase, hpow_div]

private theorem clog_two_add_one_le {p : ℕ} (hp : 2 ≤ p) : Nat.clog 2 (p + 1) ≤ p := by
  have hle : p + 1 ≤ 2 ^ p := by
    induction p with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · omega
      · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
        · omega
        · have := ih (by omega)
          rw [pow_succ]
          omega
  exact Nat.clog_le_of_le_pow hle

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

theorem FoolsPhase.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]
    {D : PMF (ι → ZMod r)} {ε₁ ε₂ : ℝ} {F : (ι → ZMod r) → ℂ}
    (h : FoolsPhase D ε₁ F) (hle : ε₁ ≤ ε₂) : FoolsPhase D ε₂ F :=
  h.trans hle

/-- Sum (convolution) of two independent distributions on an additive monoid. -/
noncomputable def modBindAdd {G : Type*} [Add G] (D₁ D₂ : PMF G) : PMF G :=
  D₁.bind fun x => D₂.map (x + ·)

theorem sum_modBindAdd_mul_complex {G : Type*} [Fintype G] [Add G]
    (D₁ D₂ : PMF G) (f : G → ℂ) :
    ∑ w : G, ((modBindAdd D₁ D₂ w).toReal : ℂ) * f w =
      ∑ x : G, ((D₁ x).toReal : ℂ) * ∑ y : G, ((D₂ y).toReal : ℂ) * f (x + y) := by
  rw [modBindAdd, sum_bind_mul_complex]
  exact sum_congr rfl fun x _ => by rw [sum_map_mul_complex]

/-- Sum (convolution) of `d` independent distributions on an arbitrary additive monoid `G`.
Unlike `Cslib.BitString.xorDist` (which is specialized to coordinatewise XOR on `ι → Bool` /
`ZMod 2`), this supports convolution over odd prime alphabets `ι → ZMod p` (`p = m.minFac`) and
intermediate alphabets `ι → ZMod r` required for composite-modulus PRGs. -/
noncomputable def modSumDist {G : Type*} [AddZeroClass G] : ∀ {d : ℕ}, (Fin d → PMF G) → PMF G
  | 0, _ => PMF.pure 0
  | _ + 1, X => modBindAdd (X 0) (modSumDist fun i => X i.succ)

@[simp] theorem modSumDist_zero {G : Type*} [AddZeroClass G] (X : Fin 0 → PMF G) :
    modSumDist X = PMF.pure 0 := by rfl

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
  rw [hμ, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z : ι → ZMod r,
        ‖((Z z).toReal : ℂ) * (∑ y : ι → ZMod r, ((Y y).toReal : ℂ) * F (z + y)) -
          ((Z z).toReal : ℂ) * μ‖
      ≤ ∑ z : ι → ZMod r, (Z z).toReal * η := by
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hshift : (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ u : ι → ZMod r, F (z + u) = μ := by
          dsimp only [μ]
          congr 1
          exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ => rfl
        rw [← hshift]
        exact hY z
    _ = η := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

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
  have hγ_swap : γ = ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) *
      ∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y) := by
    dsimp only [γ]
    rw [sum_modBindAdd_mul_complex]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  -- Cauchy-Schwarz over `y`: `‖γ‖ ^ 2 ≤ ∑ y, (Y y).toReal * ‖∑ z, (Z z).toReal * F (z + y)‖ ^ 2`.
  have hcs : ‖γ‖ ^ 2 ≤ ∑ y : ι → ZMod p,
      (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 := by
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
    have h1 : ∑ y : ι → ZMod p, Real.sqrt (Y y).toReal ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, Cslib.Probability.PMF.sum_toReal]
    have h2 : ∑ y : ι → ZMod p,
        (Real.sqrt (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖) ^ 2 =
        ∑ y : ι → ZMod p,
          (Y y).toReal * ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 := by
      refine sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [h1, one_mul, h2] at hcs_real
    have hsq := pow_le_pow_left₀ (norm_nonneg γ) hnorm_le 2
    exact hsq.trans hcs_real
  -- Expand the RHS as `∑ z₁, ∑ z₂, (Z z₁) (Z z₂) ∑ y, (Y y) F(z₁+y) conj(F(z₂+y))`.
  have hexpand :
      ((∑ y : ι → ZMod p, (Y y).toReal *
          ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
        ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) * (F (z₁ + y) * star (F (z₂ + y))) := by
    have hsq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * star w := by
      rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    simp_rw [hsq]
    have hinner (y : ι → ZMod p) :
        ((Y y).toReal : ℂ) *
          ((∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)) *
            star (∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y))) =
        ∑ z₁ : ι → ZMod p, ∑ z₂ : ι → ZMod p,
          ((Z z₁).toReal : ℂ) * ((Z z₂).toReal : ℂ) *
            (((Y y).toReal : ℂ) * (F (z₁ + y) * star (F (z₂ + y)))) := by
      rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun z₂ _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun z₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun y _ => by ring
  -- Plancherel for the uniform expectation of `F(z₁ + u) * star (F(z₂ + u))`.
  have hplanch (z₁ z₂ : ι → ZMod p) :
      (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
        ∑ u : ι → ZMod p, F (z₁ + u) * star (F (z₂ + u)) =
      ∑ α : ι → ZMod p, ((‖fourierCoeff F (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) *
        (zmodPiChar α z₁ * star (zmodPiChar α z₂)) := by
    have hcard_ne : (Fintype.card (ι → ZMod p) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hsq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hsq]
    have hexp_u (u : ι → ZMod p) :
        F (z₁ + u) * star (F (z₂ + u)) =
          ∑ α : ι → ZMod p, ∑ β : ι → ZMod p,
            (fourierCoeff F (zmodPiChar α) * star (fourierCoeff F (zmodPiChar β)) *
              (zmodPiChar α z₁ * star (zmodPiChar β z₂))) * zmodPiChar (α - β) u := by
      conv_lhs => rw [← sum_fourierCoeff_mul_zmodPiChar F (z₁ + u),
        ← sum_fourierCoeff_mul_zmodPiChar F (z₂ + u)]
      rw [star_sum, Finset.sum_mul_sum]
      refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, star_mul', star_mul', zmodPiChar_sub_left,
        Complex.star_def]
      ring
    simp_rw [hexp_u]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_eq_single α]
    · simp_rw [sub_self, map_zero, AddChar.zero_apply, mul_one, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    · intro β _ hβα
      simp_rw [← Finset.mul_sum, sum_zmodPiChar]
      have hne : α - β ≠ 0 := sub_ne_zero.2 hβα.symm
      rw [ite_eq_right hne, mul_zero, mul_zero]
    · intro hα; exact absurd (mem_univ α) hα
  -- Take real parts and bound via `hY` and `hZ`.
  have hreal_eq :
      ∑ y : ι → ZMod p, (Y y).toReal *
          ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * F (z + y)‖ ^ 2 =
      (∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
        ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) * (F (z₁ + y) * star (F (z₂ + y)))).re := by
    rw [← hexpand, Complex.ofReal_re]
  have hspec_eq :
      (∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
        ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
          ∑ u : ι → ZMod p, F (z₁ + u) * star (F (z₂ + u)))).re =
      ∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 := by
    have hC :
        ∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
          ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
            ∑ u : ι → ZMod p, F (z₁ + u) * star (F (z₂ + u))) =
        ((∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
          ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hplanch]
      have hinner (z₁ : ι → ZMod p) :
          ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
            ∑ α : ι → ZMod p, ((‖fourierCoeff F (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) *
              (zmodPiChar α z₁ * star (zmodPiChar α z₂)) =
          ∑ α : ι → ZMod p, ((‖fourierCoeff F (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) * zmodPiChar α z₁ *
            star (∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) * zmodPiChar α z₂) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun α _ => ?_
        rw [star_sum, Finset.mul_sum]
        refine sum_congr rfl fun z₂ _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        ring
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      push_cast
      refine sum_congr rfl fun α _ => ?_
      have hsq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * star w := by
        rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq (fourierCoeff F (zmodPiChar α)),
        hsq (∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z)]
      conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun z₁ _ => by ring
    rw [hC, Complex.ofReal_re]
  have hdiff_le :
      (∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
        ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) * (F (z₁ + y) * star (F (z₂ + y)))).re -
      (∑ z₁ : ι → ZMod p, ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
        ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
          ∑ u : ι → ZMod p, F (z₁ + u) * star (F (z₂ + u)))).re ≤ η := by
    rw [← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z₁ : ι → ZMod p,
          ‖((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
              ∑ y : ι → ZMod p, ((Y y).toReal : ℂ) * (F (z₁ + y) * star (F (z₂ + y))) -
            ((Z z₁).toReal : ℂ) * ∑ z₂ : ι → ZMod p, ((Z z₂).toReal : ℂ) *
              ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
                ∑ u : ι → ZMod p, F (z₁ + u) * star (F (z₂ + u)))‖
        ≤ ∑ z₁ : ι → ZMod p, (Z z₁).toReal * ∑ z₂ : ι → ZMod p, (Z z₂).toReal * η := by
          refine sum_le_sum fun z₁ _ => ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [← sum_sub_distrib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun z₂ _ => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hY z₁ z₂) ENNReal.toReal_nonneg
      _ = η := by simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hparseval_ub :
      ∑ α : ι → ZMod p, ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 ≤ ‖μ‖ ^ 2 + lam ^ 2 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ 0)]
    have h0 : ‖fourierCoeff F (zmodPiChar 0)‖ ^ 2 *
        ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar 0 z‖ ^ 2 = ‖μ‖ ^ 2 := by
      have hfc0 : fourierCoeff F (zmodPiChar 0) = μ := by
        simp [map_zero, fourierCoeff_eq_inv_mul_sum, μ]
      have hz0 : ∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar 0 z = 1 := by
        simp [map_zero, sum_toReal_complex]
      rw [hfc0, hz0, norm_one, one_pow, mul_one]
    have htail :
        ∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
          ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2 ≤ lam ^ 2 := by
      calc ∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 *
              ‖∑ z : ι → ZMod p, ((Z z).toReal : ℂ) * zmodPiChar α z‖ ^ 2
          ≤ ∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2 * lam ^ 2 := by
            refine sum_le_sum fun α hα => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (norm_nonneg _) (hZ α (mem_erase.1 hα).1) 2
        _ = (∑ α ∈ univ.erase (0 : ι → ZMod p), ‖fourierCoeff F (zmodPiChar α)‖ ^ 2) * lam ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * lam ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ?_
            rw [sum_norm_sq_fourierCoeff_zmodPiChar]
            simp [hF1]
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
      refine sum_congr rfl fun u _ => by ring
    rw [hinner, hshift]
    dsimp only [μ]
    ring
  have h2 : (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
      ∑ u : ι → ZMod p, (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
        ∑ v : ι → ZMod p, F (v + u) * star (F v) =
      star μ * μ := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift (v : ι → ZMod p) :
        ∑ u : ι → ZMod p, F (v + u) * star (F v) = (∑ u : ι → ZMod p, F u) * star (F v) := by
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (Equiv.addLeft v) _ _ fun _ => rfl
    simp_rw [hshift, ← Finset.mul_sum]
    have hstar_μ : star μ = (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ v : ι → ZMod p, star (F v) := by
      simp only [μ, star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
    rw [hstar_μ]
    dsimp only [μ]
    ring
  have hnorm_eq : ‖γ - μ‖ * ‖μ‖ = ‖star γ * μ - star μ * μ‖ := by
    calc ‖γ - μ‖ * ‖μ‖ = ‖star (γ - μ)‖ * ‖μ‖ := by rw [norm_star]
      _ = ‖star (γ - μ) * μ‖ := (norm_mul _ _).symm
      _ = ‖star γ * μ - star μ * μ‖ := by rw [star_sub, sub_mul]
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
      have h0 : ‖γ - μ‖ * ‖μ‖ = 0 := le_antisymm hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rcases mul_eq_zero.1 h0 with hsub | hμ0
      · simp [hsub]
      · have hμ_zero : μ = 0 := norm_eq_zero.1 hμ0
        have hγ_zero : ‖γ‖ = 0 := by nlinarith [norm_nonneg γ]
        have : γ = 0 := norm_eq_zero.1 hγ_zero
        simp [this, hμ_zero]
    · have hm_pos : 0 < ‖μ‖ := lt_of_lt_of_le (by positivity) hμ
      have hdiv : ‖γ - μ‖ ≤ 16 * ρ ^ 2 / ‖μ‖ := (le_div_iff₀ hm_pos).2 hprod
      have hdiv2 : 16 * ρ ^ 2 / ‖μ‖ ≤ 4 * ρ := by
        rw [div_le_iff₀ hm_pos]; nlinarith
      linarith
  · push Not at hμ
    have hlam2 : lam ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hlam0 hlam 2
    have hμ2 : ‖μ‖ ^ 2 ≤ (4 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ.le 2
    have hγ2 : ‖γ‖ ^ 2 ≤ (6 * ρ) ^ 2 := by nlinarith
    have hγ_le : ‖γ‖ ≤ 6 * ρ := by nlinarith [norm_nonneg γ]
    have htri : ‖γ - μ‖ ≤ ‖γ‖ + ‖μ‖ := norm_sub_le γ μ
    linarith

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
      have hfun : ((0 : ι → ZMod p) + ·) = id := funext fun x => zero_add x
      rw [hfun, PMF.map_id]
    rw [hbind, pow_zero, Real.rpow_one]
    exact hY F hF
  | d + 1, ℱ, hnorm, hshift, hderiv, Y, S, lam, hlam0, hlam1, hY, hS, F, hF => by
    let ℱ' : Fin (d + 1) → Set ((ι → ZMod p) → ℂ) := fun t => ℱ t.castSucc
    let Y' : PMF (ι → ZMod p) := modBindAdd (modSumDist fun j => S j.succ) Y
    have hY' : ∀ G ∈ ℱ (Fin.last d).castSucc, FoolsPhase Y' (16 * lam ^ ((1 / 2 : ℝ) ^ d)) G :=
      viola_iter_foolsPhase d ℱ'
        (fun t => hnorm t.castSucc) (fun t => hshift t.castSucc)
        (fun t => hderiv t.castSucc) Y (fun j => S j.succ) hlam0 hlam1 hY
        (fun j => hS j.succ)
    have hassoc : modBindAdd (modSumDist S) Y = modBindAdd (S 0) Y' := by
      simp only [modSumDist_succ, modBindAdd, Y', PMF.bind_bind, PMF.map_bind, PMF.bind_map]
      refine congrArg ((S 0).bind ·) (funext fun x => ?_)
      refine congrArg ((modSumDist fun i => S i.succ).bind ·) (funext fun y => ?_)
      simp only [Function.comp_apply, PMF.map_comp]
      congr 1
      funext z
      simp [add_assoc]
    rw [hassoc]
    have hD' : ∀ G ∈ ℱ (Fin.last d).castSucc,
        FoolsPhase (modBindAdd (S 0) Y') (16 * lam ^ ((1 / 2 : ℝ) ^ d)) G :=
      fun G hG => modBindAdd_foolsPhase_of_shift fun z =>
        hY' _ (hshift (Fin.last d).castSucc G hG z)
    have hderiv_pair (z₁ z₂ : ι → ZMod p) :
        (fun y => F (z₁ + y) * star (F (z₂ + y))) ∈ ℱ (Fin.last d).castSucc := by
      have h1 : (fun x => F (x + (z₁ - z₂)) * star (F x)) ∈ ℱ (Fin.last d).castSucc :=
        hderiv (Fin.last d) F hF (z₁ - z₂)
      have h2 := hshift (Fin.last d).castSucc _ h1 z₂
      convert h2 using 1
      funext y
      have : z₂ + y + (z₁ - z₂) = z₁ + y := by abel
      rw [this]
    have hsq := viola_sq_autocorrelation_complex (hS 0) (hnorm (Fin.last (d + 1)) F hF)
      (fun z₁ z₂ => hY' _ (hderiv_pair z₁ z₂))
    have hprod := viola_random_shift_complex (D := modBindAdd (S 0) Y') (F := F)
      (fun u => hD' _ (hderiv (Fin.last d) F hF u))
    let ρ : ℝ := lam ^ ((1 / 2 : ℝ) ^ (d + 1))
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ2 : ρ ^ 2 = lam ^ ((1 / 2 : ℝ) ^ d) := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0, pow_succ]
      congr 1; ring
    have hlamρ : lam ≤ ρ :=
      Real.self_le_rpow_of_le_one hlam0 hlam1 (pow_le_one₀ (by norm_num) (by norm_num))
    rw [← hρ2] at hsq hprod
    exact viola_combine_complex hlam0 hρ0 hlamρ hsq hprod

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
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- Derivative-graded class `ℱ t`: phases of `k`-th iterated derivatives (`k + t = d`) with shift.
  let ℱ : Fin (d + 1) → Set ((ι → ZMod p) → ℂ) := fun t =>
    {G | ∃ (k : ℕ) (_ : k + t.val = d) (y : Fin k → ι → ZMod p) (z : ι → ZMod p),
      G = fun x => ZMod.stdAddChar (iterAddDeriv y P (x + z))}
  have hnorm : ∀ t (G : (ι → ZMod p) → ℂ), G ∈ ℱ t → ∀ x, ‖G x‖ = 1 := by
    rintro t _ ⟨_, _, _, _, rfl⟩ x
    exact AddChar.norm_apply (ZMod.stdAddChar (N := m)) _
  have hshift : ∀ t (G : (ι → ZMod p) → ℂ), G ∈ ℱ t → ∀ w, (fun x => G (w + x)) ∈ ℱ t := by
    rintro t _ ⟨k, hk, y, z, rfl⟩ w
    refine ⟨k, hk, y, w + z, funext fun x => ?_⟩
    exact congrArg (fun u => (ZMod.stdAddChar (iterAddDeriv y P u) : ℂ)) (by abel)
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
    have hkd : k = d := by simpa using hk
    subst hkd
    obtain ⟨c, R, hR, hReq⟩ := iterDeriv_eq_const_add_mul_modLowDegree hm hp hmp hP y z
    have hfun : (fun x : ι → ZMod p => (ZMod.stdAddChar (iterAddDeriv y P (x + z)) : ℂ)) =
        fun x => ZMod.stdAddChar c * ZMod.stdAddChar (R x) := funext fun x => by
      rw [hReq, AddChar.map_add_eq_mul, stdAddChar_mul_liftMod hmp]
    rw [hfun, FoolsPhase]
    have hpull :
        (∑ x : ι → ZMod p, ((Y x).toReal : ℂ) * (ZMod.stdAddChar c * ZMod.stdAddChar (R x))) -
          (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
            ∑ x : ι → ZMod p, (ZMod.stdAddChar c * ZMod.stdAddChar (R x)) =
        ZMod.stdAddChar c *
          ((∑ x : ι → ZMod p, ((Y x).toReal : ℂ) * ZMod.stdAddChar (R x)) -
            (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ x : ι → ZMod p, ZMod.stdAddChar (R x)) := by
      rw [mul_sub]
      refine congrArg₂ (· - ·) ?_ ?_
      · rw [Finset.mul_sum]
        exact sum_congr rfl fun x _ => by ring
      · rw [← Finset.mul_sum]
        ring
    rw [hpull, norm_mul, AddChar.norm_apply, one_mul]
    exact (hY R hR).trans (by dsimp only [lam]; linarith)
  have hmem_top : (fun x : ι → ZMod p => (ZMod.stdAddChar (P x) : ℂ)) ∈ ℱ (Fin.last d) :=
    ⟨0, by simp, Fin.elim0, 0, funext fun x => by simp [iterAddDeriv_zero]⟩
  have hres := viola_iter_foolsPhase d ℱ hnorm hshift hderiv Y S hlam0 hlam1 hY0 hS _ hmem_top
  refine hres.mono ?_
  have hpow_eq : 16 * lam ^ ((1 / 2 : ℝ) ^ d) = (1 / 2 : ℝ) ^ K := by
    dsimp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (((K + 4) * 2 ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ d = (K + 4 : ℕ) := by
      push_cast
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [hexp, Real.rpow_natCast, pow_add]
    norm_num
    ring
  exact hpow_eq.le

/-! ### 4. Domain reduction for PRGs (pseudorandomness plus noise + hybrid) -/

/-- Elementary Bernoulli inequality: `(1 - 1 / p) ^ p ≤ 1 / 2` for every `p ≥ 2`. -/
private theorem pow_one_sub_inv_le_half {p : ℕ} (hp : 2 ≤ p) :
    (1 - (1 : ℝ) / p) ^ p ≤ 1 / 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hbern : (2 : ℝ) ≤ (1 + 1 / ((p : ℝ) - 1)) ^ p := by
    have hge : (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by linarith [div_nonneg zero_le_one hp1_pos.le]
    have h1 := one_add_mul_le_pow hge p
    have h2 : (2 : ℝ) ≤ 1 + (p : ℝ) * (1 / ((p : ℝ) - 1)) := by
      have : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := (one_le_div hp1_pos).2 (by linarith)
      have hmul : (p : ℝ) * (1 / ((p : ℝ) - 1)) = (p : ℝ) / ((p : ℝ) - 1) := by ring
      linarith
    linarith
  have hprod : (1 - (1 : ℝ) / p) * (1 + 1 / ((p : ℝ) - 1)) = 1 := by
    field_simp
    ring
  have hpow_prod : (1 - (1 : ℝ) / p) ^ p * (1 + 1 / ((p : ℝ) - 1)) ^ p = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hnn : (0 : ℝ) ≤ (1 - (1 : ℝ) / p) ^ p :=
    pow_nonneg (sub_nonneg.2 ((div_le_one hp_pos).2 (by exact_mod_cast (by omega : 1 ≤ p)))) p
  nlinarith

/-- Geometric tail sum `∑ k ∈ Icc 1 N, (1 / 2) ^ k ≤ 1`. -/
private theorem sum_half_pow_Icc_le_one (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 / 2 : ℝ) ^ k ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ k ∈ Icc 1 (N + 1), (1 / 2 : ℝ) ^ k =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ k ∈ Icc 1 N, (1 / 2 : ℝ) ^ k := by
      rcases N with _ | N
      · simp
      · have hIcc : Icc 1 (N + 2) = insert 1 ((Icc 1 (N + 1)).image (· + 1)) := by
          ext k; simp only [mem_Icc, mem_insert, mem_image]
          constructor
          · intro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hgt
            · left; rfl
            · right; exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
        rw [hIcc, sum_insert (by simp), sum_image (fun _ _ _ _ h => by omega)]
        simp only [pow_succ', ← Finset.mul_sum]
        norm_num
    rw [hsplit]
    linarith

/-- **Pseudorandomness plus truncated noise**: if `D` is `lam`-biased on `ι → ZMod r`,
`2 ≤ r < p`, `F : (ι → ZMod r) → ℂ` satisfies `levelOneNorm r F k ≤ (2 ^ e) ^ k` for all `k ≥ 1`,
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
  -- Character expectation of one truncated uniform draw `U` at frequency `α`.
  have hchar_U (α : ι → ZMod r) :
      ∑ y : ι → ZMod r, ((U y).toReal : ℂ) * zmodPiChar α y =
        (((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α) := by
    dsimp only [U]
    rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex]
    have hcard_p : (Fintype.card (ι → ZMod p) : ℂ) = (p : ℂ) ^ Fintype.card ι := by
      simp [Fintype.card_pi]
    have hprod : ∑ u : ι → ZMod p, zmodPiChar α (fun i => truncMod p r (u i)) =
        ∏ i : ι, ∑ a : ZMod p, ZMod.stdAddChar (α i * truncMod p r a) := by
      simp_rw [zmodPiChar_eq_prod]
      exact (Fintype.prod_sum fun i a => ZMod.stdAddChar (α i * truncMod p r a)).symm
    rw [hprod, hcard_p, ← inv_pow, ← card_univ, ← prod_const, ← Finset.prod_mul_distrib]
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => α i ≠ 0)]
    have h0 : ∏ i ∈ univ.filter (fun i => ¬α i ≠ 0),
        ((p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (α i * truncMod p r a)) = 1 := by
      refine prod_eq_one fun i hi => ?_
      have hαi : α i = 0 := not_not.1 (mem_filter.1 hi).2
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
      simp [hαi, ZMod.card, inv_mul_cancel₀ hp_ne]
    rw [h0, mul_one]
    have h1 : ∏ i ∈ univ.filter (fun i => α i ≠ 0),
        ((p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (α i * truncMod p r a)) =
        ∏ _i ∈ freqSupp α, (((p - r : ℕ) : ℂ) / p) := by
      refine prod_congr rfl fun i hi => ?_
      rw [sum_stdAddChar_truncMod hrp.le (mem_filter.1 hi).2, div_eq_inv_mul]
    rw [h1, prod_const]
  -- Character expectation of `modSumDist (fun _ : Fin s => U)` by induction on `s`.
  have hchar_sum (s : ℕ) (α : ι → ZMod r) :
      ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin s => U) y).toReal : ℂ) * zmodPiChar α y =
        ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ s := by
    induction s with
    | zero =>
      rw [modSumDist_zero, pow_zero]
      rw [Finset.sum_eq_single 0]
      · simp [PMF.pure_apply]
      · intro y _ hy; simp [PMF.pure_apply, hy]
      · intro h; exact absurd (mem_univ 0) h
    | succ s ih =>
      rw [modSumDist_succ, sum_modBindAdd_mul_complex, pow_succ']
      have hsplit (x : ι → ZMod r) :
          ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin s => U) y).toReal : ℂ) *
            zmodPiChar α (x + y) =
          zmodPiChar α x *
            ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin s => U) y).toReal : ℂ) *
              zmodPiChar α y := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun y _ => by rw [AddChar.map_add_eq_mul]; ring
      simp_rw [hsplit, ih, ← mul_assoc, ← Finset.sum_mul, hchar_U]
  -- Fourier expansion of the expectation of `F`.
  rw [FoolsPhase]
  have hexp_F :
      (∑ x : ι → ZMod r, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x) -
        (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x =
      ∑ α ∈ univ.erase (0 : ι → ZMod r),
        fourierCoeff F (zmodPiChar α) *
          (∑ w : ι → ZMod r, ((D w).toReal : ℂ) * zmodPiChar α w) *
          ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t := by
    have hF_exp (x : ι → ZMod r) :
        F x = ∑ α : ι → ZMod r, fourierCoeff F (zmodPiChar α) * zmodPiChar α x :=
      (sum_fourierCoeff_mul_zmodPiChar F x).symm
    have hsum_F :
        ∑ x : ι → ZMod r,
          ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x =
        ∑ α : ι → ZMod r,
          ∑ x : ι → ZMod r,
            ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) *
              (fourierCoeff F (zmodPiChar α) * zmodPiChar α x) := by
      calc ∑ x : ι → ZMod r,
            ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x
          = ∑ x : ι → ZMod r,
              ∑ α : ι → ZMod r,
                ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) *
                  (fourierCoeff F (zmodPiChar α) * zmodPiChar α x) :=
            sum_congr rfl fun x _ => by rw [hF_exp x, Finset.mul_sum]
        _ = _ := Finset.sum_comm
    rw [hsum_F]
    have hterm (α : ι → ZMod r) :
        ∑ x : ι → ZMod r,
          ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) *
            (fourierCoeff F (zmodPiChar α) * zmodPiChar α x) =
        fourierCoeff F (zmodPiChar α) *
          (∑ w : ι → ZMod r, ((D w).toReal : ℂ) * zmodPiChar α w) *
          ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t := by
      have hpull :
          ∑ x : ι → ZMod r,
            ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) *
              (fourierCoeff F (zmodPiChar α) * zmodPiChar α x) =
          fourierCoeff F (zmodPiChar α) *
            ∑ x : ι → ZMod r, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) *
              zmodPiChar α x := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x _ => by ring
      rw [hpull, sum_modBindAdd_mul_complex]
      have hinner (w : ι → ZMod r) :
          ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin t => U) y).toReal : ℂ) *
            zmodPiChar α (w + y) =
          zmodPiChar α w * ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t := by
        have : ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin t => U) y).toReal : ℂ) *
            zmodPiChar α (w + y) =
            zmodPiChar α w * ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin t => U) y).toReal : ℂ) *
              zmodPiChar α y := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun y _ => by rw [AddChar.map_add_eq_mul]; ring
        rw [this, hchar_sum t α]
      simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]
      ring
    simp_rw [hterm]
    rw [← Finset.add_sum_erase univ _ (mem_univ 0)]
    have h0 : fourierCoeff F (zmodPiChar 0) *
        (∑ w : ι → ZMod r, ((D w).toReal : ℂ) * zmodPiChar 0 w) *
        ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp (0 : ι → ZMod r))) ^ t =
        (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x := by
      have hfc0 : fourierCoeff F (zmodPiChar 0) =
          (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x := by
        simp [map_zero, fourierCoeff_eq_inv_mul_sum]
      have hsupp0 : #(freqSupp (0 : ι → ZMod r)) = 0 := by simp [freqSupp]
      rw [hfc0, hsupp0]
      simp [map_zero, sum_toReal_complex]
    rw [h0, add_sub_cancel_left]
  rw [hexp_F]
  -- Bound `(((p - r) / p) ^ t) ≤ (1 / 2) ^ (e + 1)`.
  have hrho : (((p - r : ℕ) : ℝ) / p) ^ t ≤ (1 / 2 : ℝ) ^ (e + 1) := by
    have hbase : ((p - r : ℕ) : ℝ) / p ≤ 1 - (1 : ℝ) / p := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
      have hsub : ((p - r : ℕ) : ℝ) = (p : ℝ) - r := Nat.cast_sub hrp.le
      rw [hsub]
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have : ((p : ℝ) - r) / p ≤ ((p : ℝ) - 1) / p :=
        div_le_div_of_nonneg_right (by linarith) hp_pos.le
      have h1 : ((p : ℝ) - 1) / p = 1 - (1 : ℝ) / p := by field_simp
      linarith
    have hnn1 : 0 ≤ (1 - (1 : ℝ) / p) ^ p :=
      pow_nonneg (sub_nonneg.2 ((div_le_one (by exact_mod_cast NeZero.pos p)).2
        (by exact_mod_cast (by omega : 1 ≤ p)))) p
    calc (((p - r : ℕ) : ℝ) / p) ^ t
        = ((((p - r : ℕ) : ℝ) / p) ^ p) ^ (e + 1) := by dsimp only [t]; rw [pow_mul]
      _ ≤ ((1 - (1 : ℝ) / p) ^ p) ^ (e + 1) :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase p) (e + 1)
      _ ≤ (1 / 2 : ℝ) ^ (e + 1) :=
          pow_le_pow_left₀ hnn1 (pow_one_sub_inv_le_half (by omega)) (e + 1)
  -- Group nonzero `α` by `k = #(freqSupp α) ∈ Icc 1 (Fintype.card ι)`.
  have hmaps : ∀ α ∈ univ.erase (0 : ι → ZMod r),
      #(freqSupp α) ∈ Icc 1 (Fintype.card ι) := by
    intro α hα
    rw [mem_Icc]
    refine ⟨?_, (card_le_univ _).trans_eq card_univ⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (mem_erase.1 hα).1
    exact card_pos.2 ⟨i, mem_freqSupp.2 hi⟩
  calc ‖∑ α ∈ univ.erase (0 : ι → ZMod r),
          fourierCoeff F (zmodPiChar α) *
            (∑ w : ι → ZMod r, ((D w).toReal : ℂ) * zmodPiChar α w) *
            ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t‖
      ≤ ∑ α ∈ univ.erase (0 : ι → ZMod r),
          ‖fourierCoeff F (zmodPiChar α)‖ * lam * ((1 / 2 : ℝ) ^ (e + 1)) ^ #(freqSupp α) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun α hα => ?_)
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_natCast,
          Complex.norm_natCast, ← pow_mul, mul_comm #(freqSupp α) t, pow_mul]
        have h1 : ‖fourierCoeff F (zmodPiChar α)‖ *
            ‖∑ w : ι → ZMod r, ((D w).toReal : ℂ) * zmodPiChar α w‖ ≤
            ‖fourierCoeff F (zmodPiChar α)‖ * lam :=
          mul_le_mul_of_nonneg_left (hD α (mem_erase.1 hα).1) (norm_nonneg _)
        exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hrho _) (by positivity)
          (mul_nonneg (norm_nonneg _) hlam)
    _ = ∑ k ∈ Icc 1 (Fintype.card ι),
          ∑ α ∈ (univ.erase (0 : ι → ZMod r)).filter (fun α => #(freqSupp α) = k),
            ‖fourierCoeff F (zmodPiChar α)‖ * lam * ((1 / 2 : ℝ) ^ (e + 1)) ^ #(freqSupp α) := by
        rw [Finset.sum_fiberwise_of_maps_to hmaps]
    _ = lam * ∑ k ∈ Icc 1 (Fintype.card ι), levelL1 F k * ((1 / 2 : ℝ) ^ (e + 1)) ^ k := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        have hfilt : (univ.erase (0 : ι → ZMod r)).filter (fun α => #(freqSupp α) = k) =
            univ.filter (fun α => #(freqSupp α) = k) := by
          ext α
          simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          intro h0
          subst h0
          simp [freqSupp] at h
          omega
        rw [hfilt, levelL1_eq_sum]
        conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun α hα => ?_
        rw [(mem_filter.1 hα).2]; ring
    _ ≤ lam * ∑ k ∈ Icc 1 (Fintype.card ι), (1 / 2 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) hlam
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        calc levelL1 F k * ((1 / 2 : ℝ) ^ (e + 1)) ^ k
            ≤ ((2 : ℝ) ^ e) ^ k * ((1 / 2 : ℝ) ^ (e + 1)) ^ k :=
              mul_le_mul_of_nonneg_right (hFG k hk1) (by positivity)
          _ = ((2 : ℝ) ^ e * (1 / 2 : ℝ) ^ (e + 1)) ^ k := (mul_pow _ _ _).symm
          _ = (1 / 2 : ℝ) ^ k := by
              congr 1
              rw [pow_succ, ← mul_assoc, ← mul_pow]
              norm_num
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left (sum_half_pow_Icc_le_one _) hlam
    _ = lam := mul_one lam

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
  | 0, D, P, _ => by simp
  | t + 1, D, P, hP => by
    let φX : PMF (ι → ZMod r) := X.map fun u i => truncMod p r (u i)
    let φU : PMF (ι → ZMod r) :=
      (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)
    let A : ℂ := ∑ x : ι → ZMod r,
      ((modBindAdd D (modSumDist fun _ : Fin (t + 1) => φX) x).toReal : ℂ) * ZMod.stdAddChar (P x)
    let B : ℂ := ∑ x : ι → ZMod r,
      ((modBindAdd (modBindAdd D φU) (modSumDist fun _ : Fin t => φX) x).toReal : ℂ) *
        ZMod.stdAddChar (P x)
    let C : ℂ := ∑ x : ι → ZMod r,
      ((modBindAdd D (modSumDist fun _ : Fin (t + 1) => φU) x).toReal : ℂ) * ZMod.stdAddChar (P x)
    have hassoc (D₁ D₂ D₃ : PMF (ι → ZMod r)) :
        modBindAdd D₁ (modBindAdd D₂ D₃) = modBindAdd (modBindAdd D₁ D₂) D₃ := by
      simp only [modBindAdd, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
      refine congrArg (D₁.bind ·) (funext fun x => ?_)
      refine congrArg (D₂.bind ·) (funext fun y => ?_)
      simp only [Function.comp_apply, PMF.map_comp]
      congr 1; funext z; simp [add_assoc]
    -- Step 1: `‖A - B‖ ≤ η` (replace the first copy `φX` by `φU`, holding `D` and the tail fixed).
    have hAB : ‖A - B‖ ≤ η := by
      have hreord (Z : PMF (ι → ZMod p)) :
          ∑ x : ι → ZMod r,
              ((modBindAdd (modBindAdd D (Z.map fun u i => truncMod p r (u i)))
                  (modSumDist fun _ : Fin t => φX) x).toReal : ℂ) * ZMod.stdAddChar (P x) =
          ∑ w : ι → ZMod r, ((D w).toReal : ℂ) *
            ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
              ∑ u : ι → ZMod p, ((Z u).toReal : ℂ) *
                ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y)) := by
        rw [sum_modBindAdd_mul_complex, sum_modBindAdd_mul_complex]
        refine sum_congr rfl fun w _ => ?_
        congr 1
        have hswap :
            ∑ x : ι → ZMod r, (((Z.map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
              ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
                ZMod.stdAddChar (P (w + x + y)) =
            ∑ y : ι → ZMod r, ∑ x : ι → ZMod r,
              (((Z.map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
                (((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
                  ZMod.stdAddChar (P (w + x + y))) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        rw [hswap]
        refine sum_congr rfl fun y _ => ?_
        have hpull :
            ∑ x : ι → ZMod r, (((Z.map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
                (((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
                  ZMod.stdAddChar (P (w + x + y))) =
            ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
              ∑ x : ι → ZMod r, (((Z.map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
                ZMod.stdAddChar (P (w + x + y)) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun x _ => by ring
        rw [hpull]
        congr 1
        rw [sum_map_mul_complex]
      have hA_eq : A = ∑ w : ι → ZMod r, ((D w).toReal : ℂ) *
          ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ∑ u : ι → ZMod p, ((X u).toReal : ℂ) *
              ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y)) := by
        dsimp only [A]
        rw [modSumDist_succ, hassoc]
        exact hreord X
      have hB_eq : B = ∑ w : ι → ZMod r, ((D w).toReal : ℂ) *
          ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
              ∑ u : ι → ZMod p, ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y))) := by
        dsimp only [B]
        rw [hreord (PMF.uniformOfFintype (ι → ZMod p))]
        simp_rw [sum_uniformOfFintype_mul_complex]
      rw [hA_eq, hB_eq, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w : ι → ZMod r,
            ‖((D w).toReal : ℂ) * _ - ((D w).toReal : ℂ) * _‖
          ≤ ∑ w : ι → ZMod r, (D w).toReal *
              ∑ y : ι → ZMod r, (modSumDist (fun _ : Fin t => φX) y).toReal * η := by
            refine sum_le_sum fun w _ => ?_
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [← sum_sub_distrib]
            refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hQ : (fun u : ι → ZMod p => P (w + (fun i => truncMod p r (u i)) + y)) ∈
                modLowDegree p m ι (d * (p - 1)) := by
              have hc := comp_coordwise_mem_modLowDegree (r := r) (m := m) (p := p) hp.le
                (fun i a => w i + truncMod p r a + y i) hP
              convert hc using 1
            exact hX _ hQ
        _ = η := by simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    -- Step 2: `‖B - C‖ ≤ t * η` by IH on `t` with outer distribution `modBindAdd D φU`.
    have hBC : ‖B - C‖ ≤ t * η := by
      have hC_eq : C = ∑ x : ι → ZMod r,
          ((modBindAdd (modBindAdd D φU) (modSumDist fun _ : Fin t => φU) x).toReal : ℂ) *
            ZMod.stdAddChar (P x) := by
        dsimp only [C]
        rw [modSumDist_succ, hassoc]
      rw [hC_eq]
      exact hybrid_truncMod_le hp hη hX t (modBindAdd D φU) P hP
    have htri : ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
      have : A - C = (A - B) + (B - C) := by ring
      rw [this]
      exact norm_add_le _ _
    have hcast : ((t + 1 : ℕ) : ℝ) * η = η + (t : ℝ) * η := by push_cast; ring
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
    {ι : Type} [Fintype ι] [DecidableEq ι] {d K : ℕ}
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
      exact_mod_cast Nat.le_trans (Nat.le_succ t) (Nat.le_pow_clog (by decide) (t + 1))
    rw [pow_add, ← mul_assoc, mul_comm (t : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact hclog
  rw [FoolsPhase] at hnoise ⊢
  have htri := norm_add_le
    ((∑ x : ι → ZMod r, ((modBindAdd D (modSumDist fun _ : Fin t =>
        X.map fun u i => truncMod p r (u i)) x).toReal : ℂ) * ZMod.stdAddChar (P x)) -
      (∑ x : ι → ZMod r, ((modBindAdd D (modSumDist fun _ : Fin t =>
        (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
        ZMod.stdAddChar (P x)))
    ((∑ x : ι → ZMod r, ((modBindAdd D (modSumDist fun _ : Fin t =>
        (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
        ZMod.stdAddChar (P x)) -
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, ZMod.stdAddChar (P x))
  rw [sub_add_sub_cancel] at htri
  have hsum_half : (1 / 2 : ℝ) ^ (K + 1) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ]; ring
  linarith [htri, hhyb, ht_le, hnoise]

/-! ### 5. Binary-seeded recursive PRG and `2 ^ (O(d m ^ 2)) * log(n / ε)` seed length -/

private theorem map_add_appendEquiv {G : Type*} [Add G] {a b : ℕ}
    (g₁ : BitString a → G) (g₂ : BitString b → G) :
    (PMF.uniformOfFintype (BitString (a + b))).map
      (fun s => g₁ ((Fin.appendEquiv a b).symm s).1 + g₂ ((Fin.appendEquiv a b).symm s).2) =
      modBindAdd ((PMF.uniformOfFintype (BitString a)).map g₁)
        ((PMF.uniformOfFintype (BitString b)).map g₂) := by
  have hcomp :
      (fun s : BitString (a + b) =>
        g₁ ((Fin.appendEquiv a b).symm s).1 + g₂ ((Fin.appendEquiv a b).symm s).2) =
      (fun p : BitString a × BitString b => g₁ p.1 + g₂ p.2) ∘ (Fin.appendEquiv a b).symm := rfl
  rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, modBindAdd, PMF.map_bind, PMF.bind_map]
  refine congrArg ((PMF.uniformOfFintype (BitString a)).bind ·) (funext fun x => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

private theorem uniformOfFintype_fin_succ {α : Type*} [Fintype α] [Nonempty α] (t : ℕ) :
    PMF.uniformOfFintype (Fin (t + 1) → α) =
      (PMF.uniformOfFintype α).bind fun a₀ =>
        (PMF.uniformOfFintype (Fin t → α)).map (Fin.cons a₀) := by
  classical
  let e : α × (Fin t → α) ≃ (Fin (t + 1) → α) :=
    { toFun p := Fin.cons p.1 p.2
      invFun f := (f 0, Fin.tail f)
      left_inv p := by ext <;> simp [Fin.tail]
      right_inv f := Fin.cons_self_tail f }
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  refine congrArg ((PMF.uniformOfFintype α).bind ·) (funext fun a₀ => ?_)
  rw [PMF.map_comp]
  rfl

private theorem map_sum_blocksEquiv {G : Type*} [AddCommMonoid G] {t s : ℕ}
    (g : BitString s → G) :
    (PMF.uniformOfFintype (BitString (t * s))).map
      (fun seed => ∑ j : Fin t, g (blocksEquiv (m := t) (k := s) seed j)) =
      modSumDist (fun _ : Fin t => (PMF.uniformOfFintype (BitString s)).map g) := by
  have hcomp :
      (fun seed : BitString (t * s) => ∑ j : Fin t, g (blocksEquiv (m := t) (k := s) seed j)) =
      (fun f : Fin t → BitString s => ∑ j : Fin t, g (f j)) ∘ blocksEquiv (m := t) (k := s) := rfl
  rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  have hind : ∀ k : ℕ,
      (PMF.uniformOfFintype (Fin k → BitString s)).map (fun f => ∑ j : Fin k, g (f j)) =
        modSumDist (fun _ : Fin k => (PMF.uniformOfFintype (BitString s)).map g) := by
    intro k
    induction k with
    | zero =>
      ext x
      rw [PMF.map_apply, modSumDist_zero, PMF.pure_apply, tsum_fintype]
      have huniv : (univ : Finset (Fin 0 → BitString s)) = {Fin.elim0} := by
        ext f
        simp only [mem_univ, mem_singleton, true_iff]
        funext i
        exact Fin.elim0 i
      rw [huniv, sum_singleton, Fin.sum_univ_zero, PMF.uniformOfFintype_apply]
      have hcard : Fintype.card (Fin 0 → BitString s) = 1 := by simp
      rw [hcard, Nat.cast_one, inv_one]
    | succ k ih =>
      rw [uniformOfFintype_fin_succ, PMF.map_bind, modSumDist_succ, modBindAdd, PMF.bind_map]
      refine congrArg ((PMF.uniformOfFintype (BitString s)).bind ·) (funext fun s₀ => ?_)
      dsimp only [Function.comp_apply]
      rw [← ih, PMF.map_comp, PMF.map_comp]
      congr 1
      funext f
      simp [Fin.sum_univ_succ]
  exact hind t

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
    let genD : BitString (smallBiasModSeedLen r n (K + 1)) → (Fin n → ZMod r) :=
      smallBiasModGen r n (K + 1)
    let genX : BitString (modPolyPRGSeedLen p m (d * (p - 1)) n K') → (Fin n → ZMod p) :=
      modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl
    fun seed =>
      let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
      genD pair.1 +
        ∑ j : Fin t, fun i => truncMod p r (genX (blocksEquiv (m := t) pair.2 j) i)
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
          ∑ j : Fin d,
            smallBiasModGen p n K' (blocksEquiv (m := d) (seed ∘ finCongr hlen.symm) j)
        hrp_eq ▸ outP
    else
      have hlen : modPolyPRGSeedLen r m d n K =
          d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K' := by
        rw [modPolyPRGSeedLen]
        have h0 : ¬(d = 0 ∨ m < 2) := by omega
        simp only [h0, ↓reduceDIte, hdom, hm', p, m', K']
      have hm'2 : 2 ≤ m' := by omega
      have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
      have hp_le_m' : p ≤ m'.minFac := by
        have hm'_prime : m'.minFac.Prime := Nat.minFac_prime (by omega)
        exact Nat.minFac_le_of_dvd hm'_prime.two_le
          ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p))
      let genY : BitString (modPolyPRGSeedLen p m' (d * (p - 1)) n K') → (Fin n → ZMod p) :=
        modPolyPRG p m' (d * (p - 1)) n K' hm'2 hp_prime hp_le_m'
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
    rw [FoolsPhase]
    have hcard_ne : (Fintype.card (Fin n' → ZMod q) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [← Finset.sum_mul, sum_toReal_complex, one_mul, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hcard_ne, sub_self, norm_zero]
    exact hε
  -- Well-founded induction on `prgMeasure r m`.
  have hmain : ∀ M r m d n K (hm : 2 ≤ m) (hrp : r.Prime) (hrle : r ≤ m.minFac)
      [NeZero m] [NeZero r], prgMeasure r m = M →
      ∀ {P : (Fin n → ZMod r) → ZMod m}, P ∈ modLowDegree r m (Fin n) d →
      FoolsPhase
        ((PMF.uniformOfFintype (BitString (modPolyPRGSeedLen r m d n K))).map
          (modPolyPRG r m d n K hm hrp hrle))
        ((1 / 2 : ℝ) ^ K) (fun x => ZMod.stdAddChar (P x)) := by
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
            have h0 : ¬(d = 0 ∨ m < 2) := by omega
            simp only [h0, ↓reduceDIte, hdom, p, t, K']
          let eLen := Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)
          let g1 := smallBiasModGen r n (K + 1)
          let g2 : BitString (modPolyPRGSeedLen p m (d * (p - 1)) n K') → (Fin n → ZMod r) :=
            fun s i => truncMod p r (modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl s i)
          have hdist :
              (PMF.uniformOfFintype (BitString (modPolyPRGSeedLen r m d n K))).map
                (fun seed =>
                  let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
                  g1 pair.1 + ∑ j : Fin t, g2 (blocksEquiv (m := t) pair.2 j)) =
              modBindAdd ((PMF.uniformOfFintype _).map g1)
                (modSumDist fun _ : Fin t =>
                  ((PMF.uniformOfFintype _).map
                    (modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl)).map
                    fun u i => truncMod p r (u i)) := by
            change (PMF.uniformOfFintype _).map
              ((fun s => g1 ((Fin.appendEquiv _ _).symm s).1 +
                (fun s2 => ∑ j : Fin t, g2 (blocksEquiv (m := t) s2 j))
                  ((Fin.appendEquiv _ _).symm s).2) ∘ eLen) = _
            rw [← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv eLen,
              map_add_appendEquiv g1 (fun s2 => ∑ j : Fin t, g2 (blocksEquiv (m := t) s2 j)),
              map_sum_blocksEquiv g2]
            congr 1
            refine congrArg modSumDist (funext fun _ => ?_)
            rw [PMF.map_comp]
            rfl
          change FoolsPhase
            ((PMF.uniformOfFintype _).map fun seed =>
              let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
              g1 pair.1 + ∑ j : Fin t, g2 (blocksEquiv (m := t) pair.2 j)) _ _
          rw [hdist]
          have hM_lt : prgMeasure p m < M := by
            rw [← hM]
            simp only [prgMeasure, p, lt_self_iff_false, ↓reduceIte, add_zero, hdom]
            omega
          exact domain_reduction_foolsPhase (m := m) (p := p) (r := r) hm rfl hrp.two_le hdom
            (isModSmallBias_smallBiasModGen r n (K + 1))
            (fun Q hQ => ih (prgMeasure p m) hM_lt p m (d * (p - 1)) n K' hm hp_prime le_rfl rfl hQ)
            hP
        · simp only [hdom, ↓reduceDIte]
          have hrp_eq : r = m.minFac := le_antisymm hrle (not_lt.1 hdom)
          subst hrp_eq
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
              have h0 : ¬(d = 0 ∨ m < 2) := by omega
              have hdom' : ¬(m.minFac < m.minFac) := lt_irrefl _
              simp only [h0, ↓reduceDIte, hdom', hm', K']
            let eLen := Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)
            have hdist :
                (PMF.uniformOfFintype (BitString (modPolyPRGSeedLen m.minFac m d n K))).map
                  (fun seed => ∑ j : Fin d,
                    smallBiasModGen m.minFac n K'
                      (blocksEquiv (m := d) (seed ∘ finCongr hlen.symm) j)) =
                modBindAdd
                  (modSumDist fun _ : Fin d =>
                    (PMF.uniformOfFintype _).map (smallBiasModGen m.minFac n K'))
                  (PMF.pure 0) := by
              change (PMF.uniformOfFintype _).map
                ((fun s => ∑ j : Fin d,
                  smallBiasModGen m.minFac n K' (blocksEquiv (m := d) s j)) ∘ eLen) = _
              rw [← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv eLen,
                map_sum_blocksEquiv]
              simp only [modBindAdd, PMF.pure_map, add_zero, PMF.bind_pure]
            change FoolsPhase
              ((PMF.uniformOfFintype _).map fun seed => ∑ j : Fin d,
                smallBiasModGen m.minFac n K'
                  (blocksEquiv (m := d) (seed ∘ finCongr hlen.symm) j)) _ _
            rw [hdist]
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
              have h0 : ¬(d = 0 ∨ m < 2) := by omega
              have hdom' : ¬(m.minFac < m.minFac) := lt_irrefl _
              simp only [h0, ↓reduceDIte, hdom', hm', K', m']
            have hp_le_m' : m.minFac ≤ m'.minFac := by
              have hm'_prime : m'.minFac.Prime := Nat.minFac_prime (by omega)
              exact Nat.minFac_le_of_dvd hm'_prime.two_le
                ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' m.minFac))
            let eLen := Equiv.arrowCongr (finCongr hlen) (Equiv.refl Bool)
            let g1 : BitString (d * smallBiasModSeedLen m.minFac n K') → (Fin n → ZMod m.minFac) :=
              fun s1 => ∑ j : Fin d, smallBiasModGen m.minFac n K' (blocksEquiv (m := d) s1 j)
            let g2 := modPolyPRG m.minFac m' (d * (m.minFac - 1)) n K' hm'2 hrp hp_le_m'
            have hdist :
                (PMF.uniformOfFintype (BitString (modPolyPRGSeedLen m.minFac m d n K))).map
                  (fun seed =>
                    let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
                    g1 pair.1 + g2 pair.2) =
                modBindAdd
                  (modSumDist fun _ : Fin d =>
                    (PMF.uniformOfFintype _).map (smallBiasModGen m.minFac n K'))
                  ((PMF.uniformOfFintype _).map g2) := by
              change (PMF.uniformOfFintype _).map
                ((fun s => g1 ((Fin.appendEquiv _ _).symm s).1 +
                  g2 ((Fin.appendEquiv _ _).symm s).2) ∘ eLen) = _
              rw [← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv eLen,
                map_add_appendEquiv g1 g2]
              congr 1
              exact map_sum_blocksEquiv (smallBiasModGen m.minFac n K')
            change FoolsPhase
              ((PMF.uniformOfFintype _).map fun seed =>
                let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
                g1 pair.1 + g2 pair.2) _ _
            rw [hdist]
            have hM_lt : prgMeasure m.minFac m' < M := by
              rw [← hM]
              have hr2 : 2 ≤ m.minFac := hrp.two_le
              simp only [prgMeasure]
              have hlt : 2 * m' + 1 < 2 * m := by nlinarith
              split_ifs <;> omega
            exact modulus_reduction_foolsPhase (m := m) (p := m.minFac) (m' := m') hm rfl hmp
              (fun R hR =>
                ih (prgMeasure m.minFac m') hM_lt m.minFac m' (d * (m.minFac - 1)) n K'
                  hm'2 hrp hp_le_m' rfl hR)
              (fun _ => isModSmallBias_smallBiasModGen m.minFac n K') hP
  exact hmain (prgMeasure r m) r m d n K hm hrp hrle rfl hP

private theorem seedLen_comp_arith {m p m' d : ℕ} (_hm : 2 ≤ m) (hp : p ≤ m) (hm' : 2 ≤ m')
    (hd : 1 ≤ d) :
    1 ≤ 10 * m * m' * d ∧ 2 * d + p + 3 ≤ 10 * m * m' * d - 1 ∧ d + 2 ≤ 10 * m' ^ 2 * d := by
  have h1 : 20 * d ≤ 10 * m * m' * d := by
    have : 2 ≤ m * m' := by nlinarith
    calc 20 * d = 10 * 2 * d := by ring
      _ ≤ 10 * (m * m') * d := by gcongr
      _ = 10 * m * m' * d := by ring
  have h2 : 10 * m * d ≤ 10 * m * m' * d := by
    have : m ≤ m * m' := Nat.le_mul_of_pos_right m (by omega)
    calc 10 * m * d = (10 * d) * m := by ring
      _ ≤ (10 * d) * (m * m') := Nat.mul_le_mul_left _ this
      _ = 10 * m * m' * d := by ring
  have h3 : 40 * d ≤ 10 * m' ^ 2 * d := by
    have : 4 ≤ m' ^ 2 := by nlinarith
    calc 40 * d = 10 * 4 * d := by ring
      _ ≤ 10 * m' ^ 2 * d := by gcongr
  refine ⟨by omega, ?_, by omega⟩
  have h4 : 2 * d + m + 4 ≤ 10 * m * d := by nlinarith
  omega

private theorem seedLen_dom_t_arith {m p r d : ℕ} (hm : 3 ≤ m) (hp : 3 ≤ p) (hrp : r < p)
    (hd : 1 ≤ d) :
    let t := p * (2 * m ^ 2 * d + 1)
    6 ≤ t ∧ 6 * r ≤ t ^ 2 ∧ t ≤ 3 * p * m ^ 2 * d := by
  intro t
  have hm2d : 1 ≤ m ^ 2 * d := by
    have : 1 ≤ m ^ 2 := by nlinarith
    exact Nat.mul_pos this hd
  have h2m2d : 2 * m ^ 2 * d = 2 * (m ^ 2 * d) := by ring
  have h1 : 3 * 3 ≤ t := Nat.mul_le_mul hp (by rw [h2m2d]; omega)
  have h2 : r ≤ t := by
    have : p ≤ t := Nat.le_mul_of_pos_right p (by omega)
    omega
  have h3 : 6 * r ≤ t ^ 2 := by nlinarith
  have h4 : t ≤ 3 * p * m ^ 2 * d := by
    have : 2 * m ^ 2 * d + 1 ≤ 3 * (m ^ 2 * d) := by rw [h2m2d]; omega
    calc t = p * (2 * m ^ 2 * d + 1) := rfl
      _ ≤ p * (3 * (m ^ 2 * d)) := Nat.mul_le_mul_left p this
      _ = 3 * p * m ^ 2 * d := by ring
  exact ⟨by omega, h3, h4⟩

private theorem seedLen_dom_exp_arith {m m' d : ℕ} (hm : 3 ≤ m) (hm' : 1 ≤ m') (hd : 1 ≤ d) :
    5 + 6 * m + 2 * d ≤ 10 * m * m' * d := by
  have h1 : 10 * m * d ≤ 10 * m * m' * d := by
    have : m ≤ m * m' := Nat.le_mul_of_pos_right m hm'
    calc 10 * m * d = (10 * d) * m := by ring
      _ ≤ (10 * d) * (m * m') := Nat.mul_le_mul_left _ this
      _ = 10 * m * m' * d := by ring
  have h2 : 5 + 6 * m + 2 * d ≤ 10 * m * d := by nlinarith
  exact h2.trans h1

private theorem seedLen_split_arith {m p m' d : ℕ} (hp : 2 ≤ p) (hmp : m = p * m') :
    10 * m ^ 2 * d = 10 * m * m' * (d * (p - 1)) + 10 * m * m' * d := by
  have hp_split : (p - 1) + 1 = p := by omega
  calc 10 * m ^ 2 * d = 10 * (m * (p * m')) * d := by rw [sq, ← hmp]
    _ = 10 * (m * (((p - 1) + 1) * m')) * d := by rw [hp_split]
    _ = 10 * m * m' * (d * (p - 1)) + 10 * m * m' * d := by ring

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
    -- Part 1: alphabet `p = m.minFac`.
    have hpart1 : ∀ d n K,
        modPolyPRGSeedLen p m d n K ≤
          2 ^ (10 * m * m' * d) * (Nat.clog 2 (n + 1) + K + 4) := by
      intro d n K
      rw [modPolyPRGSeedLen]
      by_cases hd : d = 0
      · simp [hd]
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
        have h0 : ¬(d = 0 ∨ m < 2) := by omega
        have hdom : ¬(p < m.minFac) := lt_irrefl p
        simp only [h0, ↓reduceDIte, hdom]
        set K' := (K + 4) * 2 ^ d
        have hsb := smallBiasModSeedLen_le hp2 n K'
        have hL_step : Nat.clog 2 (n + 1) + K' + 4 ≤
            2 ^ (d + 1) * (Nat.clog 2 (n + 1) + K + 4) := by
          have h2d : 2 ≤ 2 ^ d := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
          dsimp only [K']
          rw [pow_succ']
          nlinarith
        have hsb_term : d * smallBiasModSeedLen p n K' ≤
            2 ^ (2 * d + p + 3) * (Nat.clog 2 (n + 1) + K + 4) := by
          have h3dp : 3 * d * p * 2 ^ (d + 1) ≤ 2 ^ (2 * d + p + 3) := by
            have h3 : 3 ≤ 2 ^ 2 := by norm_num
            calc 3 * d * p * 2 ^ (d + 1)
                ≤ 2 ^ 2 * 2 ^ d * 2 ^ p * 2 ^ (d + 1) := by
                  gcongr
                  · exact hnat_pow d
                  · exact hnat_pow p
              _ = 2 ^ (2 * d + p + 3) := by
                  rw [← pow_add, ← pow_add, ← pow_add]
                  congr 1; omega
          calc d * smallBiasModSeedLen p n K'
              ≤ d * (3 * p * (Nat.clog 2 (n + 1) + K' + 2)) := Nat.mul_le_mul_left d hsb
            _ ≤ 3 * d * p * (Nat.clog 2 (n + 1) + K' + 4) := by nlinarith
            _ ≤ 3 * d * p * (2 ^ (d + 1) * (Nat.clog 2 (n + 1) + K + 4)) :=
                Nat.mul_le_mul_left _ hL_step
            _ = (3 * d * p * 2 ^ (d + 1)) * (Nat.clog 2 (n + 1) + K + 4) := by ring
            _ ≤ 2 ^ (2 * d + p + 3) * (Nat.clog 2 (n + 1) + K + 4) :=
                Nat.mul_le_mul_right _ h3dp
        by_cases hm'1 : m' ≤ 1
        · have hm'1' : m / m.minFac ≤ 1 := hm'1
          simp only [hm'1', ↓reduceDIte]
          refine hsb_term.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ?_))
          have hm'_eq : m' = 1 := by omega
          have hpm_eq : m = p := by rw [hmp, hm'_eq, mul_one]
          rw [hpm_eq, hm'_eq, mul_one]
          nlinarith
        · have hm'1' : ¬(m / m.minFac ≤ 1) := hm'1
          simp only [hm'1', ↓reduceDIte]
          have hm'2 : 2 ≤ m' := by omega
          have hm'_lt : m' < m := by nlinarith
          have hp_le_m' : p ≤ m'.minFac := by
            have hm'_prime : m'.minFac.Prime := Nat.minFac_prime (by omega)
            exact Nat.minFac_le_of_dvd hm'_prime.two_le
              ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p))
          have hrec := (ih m' hm'_lt hm'2).2 p hp2 hp_le_m' (d * (p - 1)) n K'
          have hrec' : modPolyPRGSeedLen p m' (d * (p - 1)) n K' ≤
              2 ^ (10 * m' ^ 2 * (d * (p - 1)) + (d + 1)) * (Nat.clog 2 (n + 1) + K + 4) := by
            calc modPolyPRGSeedLen p m' (d * (p - 1)) n K'
                ≤ 2 ^ (10 * m' ^ 2 * (d * (p - 1))) *
                    (2 ^ (d + 1) * (Nat.clog 2 (n + 1) + K + 4)) :=
                  hrec.trans (Nat.mul_le_mul_left _ hL_step)
              _ = 2 ^ (10 * m' ^ 2 * (d * (p - 1)) + (d + 1)) *
                    (Nat.clog 2 (n + 1) + K + 4) := by rw [← mul_assoc, ← pow_add]
          have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
          obtain ⟨hE_pos, hexp1, h10⟩ := seedLen_comp_arith hm hp_le_m hm'2 hd1
          have hexp2 : 10 * m' ^ 2 * (d * (p - 1)) + (d + 1) ≤ 10 * m * m' * d - 1 := by
            have hp_split : (p - 1) + 1 = p := by omega
            have hm_eq : 10 * m * m' * d = 10 * m' ^ 2 * (d * (p - 1)) + 10 * m' ^ 2 * d := by
              calc 10 * m * m' * d = 10 * (p * m') * m' * d := by rw [hmp]
                _ = 10 * (((p - 1) + 1) * m') * m' * d := by rw [hp_split]
                _ = 10 * m' ^ 2 * (d * (p - 1)) + 10 * m' ^ 2 * d := by ring
            omega
          calc d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K'
              ≤ 2 ^ (10 * m * m' * d - 1) * (Nat.clog 2 (n + 1) + K + 4) +
                  2 ^ (10 * m * m' * d - 1) * (Nat.clog 2 (n + 1) + K + 4) :=
                Nat.add_le_add
                  (hsb_term.trans (Nat.mul_le_mul_right _
                    (Nat.pow_le_pow_right (by norm_num) hexp1)))
                  (hrec'.trans (Nat.mul_le_mul_right _
                    (Nat.pow_le_pow_right (by norm_num) hexp2)))
            _ = (2 * 2 ^ (10 * m * m' * d - 1)) * (Nat.clog 2 (n + 1) + K + 4) := by ring
            _ = 2 ^ (10 * m * m' * d) * (Nat.clog 2 (n + 1) + K + 4) := by
                rw [← pow_succ', Nat.sub_add_cancel hE_pos]
    -- Part 2: lift from `p = m.minFac` to any `2 ≤ r ≤ p`.
    refine ⟨hpart1, fun r hr hrp d n K => ?_⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [modPolyPRGSeedLen]; simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rcases eq_or_lt_of_le hrp with rfl | hr_lt
      · refine (hpart1 d n K).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ?_))
        have hm'_le : m' ≤ m := Nat.div_le_self m p
        rw [sq, ← mul_assoc 10 m m]
        gcongr
      · rw [modPolyPRGSeedLen]
        have h0 : ¬(d = 0 ∨ m < 2) := by omega
        have hr_lt' : r < m.minFac := hr_lt
        simp only [h0, ↓reduceDIte, hr_lt']
        set t := p * (2 * m ^ 2 * d + 1)
        set K' := K + 1 + Nat.clog 2 (t + 1)
        have hp3 : 3 ≤ p := by omega
        have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
        have hm3 : 3 ≤ m := by omega
        obtain ⟨ht6, h6t, ht_ub⟩ := seedLen_dom_t_arith hm3 hp3 hr_lt hd1
        have ht_ge2 : 2 ≤ t := by omega
        have hsb := smallBiasModSeedLen_le hr n (K + 1)
        have hsb' : smallBiasModSeedLen r n (K + 1) ≤
            6 * r * (Nat.clog 2 (n + 1) + K + 4) := by
          have h1 : Nat.clog 2 (n + 1) + (K + 1) + 2 ≤ 2 * (Nat.clog 2 (n + 1) + K + 4) := by omega
          calc smallBiasModSeedLen r n (K + 1)
              ≤ 3 * r * (Nat.clog 2 (n + 1) + (K + 1) + 2) := hsb
            _ ≤ 3 * r * (2 * (Nat.clog 2 (n + 1) + K + 4)) := Nat.mul_le_mul_left _ h1
            _ = 6 * r * (Nat.clog 2 (n + 1) + K + 4) := by ring
        have hclog_t : Nat.clog 2 (t + 1) ≤ t := clog_two_add_one_le ht_ge2
        have hL_step : Nat.clog 2 (n + 1) + K' + 4 ≤
            2 * t * (Nat.clog 2 (n + 1) + K + 4) := by
          have h1 : 1 + t ≤ t * (Nat.clog 2 (n + 1) + K + 4) := by
            have : 4 ≤ Nat.clog 2 (n + 1) + K + 4 := by omega
            calc 1 + t ≤ t * 4 := by omega
              _ ≤ t * (Nat.clog 2 (n + 1) + K + 4) := Nat.mul_le_mul_left t this
          have h2 : Nat.clog 2 (n + 1) + K + 4 ≤ t * (Nat.clog 2 (n + 1) + K + 4) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h2t : 2 * t * (Nat.clog 2 (n + 1) + K + 4) =
              t * (Nat.clog 2 (n + 1) + K + 4) + t * (Nat.clog 2 (n + 1) + K + 4) := by ring
          dsimp only [K']
          omega
        have hrec := hpart1 (d * (p - 1)) n K'
        have hrec' : t * modPolyPRGSeedLen p m (d * (p - 1)) n K' ≤
            (2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) * (Nat.clog 2 (n + 1) + K + 4) := by
          calc t * modPolyPRGSeedLen p m (d * (p - 1)) n K'
              ≤ t * (2 ^ (10 * m * m' * (d * (p - 1))) *
                  (2 * t * (Nat.clog 2 (n + 1) + K + 4))) :=
                Nat.mul_le_mul_left t (hrec.trans (Nat.mul_le_mul_left _ hL_step))
            _ = (2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) *
                  (Nat.clog 2 (n + 1) + K + 4) := by ring
        have h6r_le : 6 * r ≤ t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1))) :=
          h6t.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num)))
        have h3t2 : 3 * t ^ 2 ≤ 2 ^ (10 * m * m' * d) := by
          have h3t2_ub : 3 * t ^ 2 ≤ 27 * p ^ 2 * m ^ 4 * d ^ 2 := by
            have hsq := Nat.pow_le_pow_left ht_ub 2
            calc 3 * t ^ 2 ≤ 3 * (3 * p * m ^ 2 * d) ^ 2 := Nat.mul_le_mul_left 3 hsq
              _ = 27 * p ^ 2 * m ^ 4 * d ^ 2 := by ring
          have hpow_ub : 27 * p ^ 2 * m ^ 4 * d ^ 2 ≤ 2 ^ (5 + 6 * m + 2 * d) := by
            have h27 : 27 ≤ 2 ^ 5 := by norm_num
            have hp2_pow : p ^ 2 ≤ 2 ^ (2 * m) := by
              calc p ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hp_le_m 2
                _ ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left (hnat_pow m) 2
                _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
            have hm4_pow : m ^ 4 ≤ 2 ^ (4 * m) := by
              calc m ^ 4 ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_left (hnat_pow m) 4
                _ = 2 ^ (4 * m) := by rw [← pow_mul, mul_comm]
            have hd2_pow : d ^ 2 ≤ 2 ^ (2 * d) := by
              calc d ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left (hnat_pow d) 2
                _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
            calc 27 * p ^ 2 * m ^ 4 * d ^ 2
                ≤ 2 ^ 5 * 2 ^ (2 * m) * 2 ^ (4 * m) * 2 ^ (2 * d) := by gcongr
              _ = 2 ^ (5 + 6 * m + 2 * d) := by
                  rw [← pow_add, ← pow_add, ← pow_add]
                  congr 1; omega
          have hexp : 5 + 6 * m + 2 * d ≤ 10 * m * m' * d :=
            seedLen_dom_exp_arith hm3 hm'_pos hd1
          exact h3t2_ub.trans (hpow_ub.trans (Nat.pow_le_pow_right (by norm_num) hexp))
        have hsplit : 10 * m ^ 2 * d = 10 * m * m' * (d * (p - 1)) + 10 * m * m' * d :=
          seedLen_split_arith hp2 hmp
        calc smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K'
            ≤ (6 * r + 2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) *
                (Nat.clog 2 (n + 1) + K + 4) := by
              have hadd := Nat.add_le_add hsb' hrec'
              rw [← add_mul] at hadd
              exact hadd
          _ ≤ (3 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) * (Nat.clog 2 (n + 1) + K + 4) := by
              refine Nat.mul_le_mul_right _ ?_
              have hadd := Nat.add_le_add_right h6r_le
                (2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1))))
              have hring : t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1))) +
                  2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1))) =
                  3 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1))) := by ring
              exact hadd.trans_eq hring
          _ ≤ (2 ^ (10 * m * m' * d) * 2 ^ (10 * m * m' * (d * (p - 1)))) *
                (Nat.clog 2 (n + 1) + K + 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3t2)
          _ = 2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4) := by
              rw [← pow_add, add_comm, ← hsplit]

end Cslib.Probability.ModCompositePolyPRG
