/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Large-field primal LPN over `ZMod p` and multi-secret batching

Formalizes the large-field Learning Parity with Noise (LPN) assumption over `ZMod p` with
Bernoulli sparse noise `D_r(p)` ([JainLinSahai2021], Definition 2.3, p. 6; background in
[BoyleCouteauGilboaIshaiKohlScholl2019], Section 3.3, Definition 6, p. 15), together with a
uniform strict-PPT dyadic/rational noise sampler and a concrete and sub-exponential multi-secret
batching reduction via `CslibFrontier.Crypto.Computational.SubExp.Hybrid`.

1. **Bernoulli sparse field noise `bernoulliFieldNoise p r hr`:** outputs `0 : ZMod p` with
   probability `1 - r` and a uniform element of `ZMod p` with probability `r`.
2. **Strict-PPT dyadic and rational samplers (`sampleDyadicBernoulli`,
   `sampleBernoulliFieldNoiseNat`, `sampleRationalFieldNoiseNat`):** certified `IsPPTOn` samplers
   whose induced `ZMod p` distributions are within explicit total-variation (`CloseTo`) bounds of
   `bernoulliFieldNoise p r hr` (exact coin law for dyadic rates `a / 2 ^ b`, exact PMF equality
   at `p = 2`, and negligible TV distance for arbitrary real or rational rates).
3. **Sub-exponential primal LPN (`SubExpFieldLPNWithRate`, `SubExpFieldLPN`):** reuses
   `PrimeLWE.realEnsemble` and `PrimeLWE.uniformEnsemble` with `bernoulliFieldNoise`, specialized
   to sparse rate `lpnRate (ℓ κ) δ = (ℓ κ) ^ (-δ)` (`0 < δ < 1`) in `SubExpFieldLPN`.
4. **Multi-secret batching (`circuitIndistinguishableAt_multiSecret`,
   `SubExpFieldLPNWithRate.multiSecret`, `SubExpFieldLPN.multiSecret`):** a `k`-step hybrid
   reduction via `CircuitIndistinguishableAt.hybrid_of_bind_reduction` and
   `exists_multiOutput_circuit_of_computableInPolyTime_aux` transforming single-secret primal LPN
   into `k`-secret matrix-secret LPN `[A * S + E | A]` vs uniform `[U | A]` with explicit De Morgan
   circuit-size overhead and exact factor-`k` advantage loss, preserving sub-exponential security
   for every polynomially bounded batch size `k`.

## Main definitions

* `Cslib.Crypto.FieldLPN.bernoulliFieldNoise`: Bernoulli sparse noise `D_r(p)` over `ZMod p`.
* `Cslib.Crypto.FieldLPN.lpnRate`: sparse error rate `Real.toNNReal ((ℓ : ℝ) ^ (-δ))`.
* `Cslib.Crypto.FieldLPN.sampleDyadicBernoulli`: exact strict-PPT dyadic Bernoulli coin sampler.
* `Cslib.Crypto.FieldLPN.sampleBernoulliFieldNoiseNat`,
  `Cslib.Crypto.FieldLPN.sampleRationalFieldNoiseNat`: strict-PPT dyadic and rational samplers
  approximating `bernoulliFieldNoise`.
* `Cslib.Crypto.FieldLPN.encMatrixMaxLen`: explicit bit-length bound for `PrimeLWE.encMatrix`.
* `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate`, `Cslib.Crypto.FieldLPN.SubExpFieldLPN`:
  sub-exponential primal LPN assumptions over `ZMod (p κ)`.
* `Cslib.Crypto.FieldLPN.multiAugmentedMatrix`, `Cslib.Crypto.FieldLPN.multiPublicMatrix`,
  `Cslib.Crypto.FieldLPN.multiSecretMatrixLaw`, `Cslib.Crypto.FieldLPN.multiRealEnsemble`,
  `Cslib.Crypto.FieldLPN.multiUniformEnsemble`: `k`-secret matrix-secret LPN ensembles.
* `Cslib.Crypto.FieldLPN.batchOverheadArg`: polynomial input-length bound for batching circuits.

## Main results

* `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_zero`, `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_one`,
  `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_apply_zero`,
  `Cslib.Crypto.FieldLPN.bernoulliFieldNoise_apply_of_ne_zero`: noise normalization and masses.
* `Cslib.Crypto.FieldLPN.lpnRate_le_one`, `Cslib.Crypto.FieldLPN.lpnRate_zero`,
  `Cslib.Crypto.FieldLPN.lpnRate_one`, `Cslib.Crypto.FieldLPN.lpnRate_lt_one`: rate bounds.
* `Cslib.Crypto.FieldLPN.eval_sampleDyadicBernoulli_eq_coin`,
  `Cslib.Crypto.FieldLPN.isPPTOn_sampleDyadicBernoulli`,
  `Cslib.Crypto.FieldLPN.isPPTOn_sampleBernoulliFieldNoiseNat`,
  `Cslib.Crypto.FieldLPN.isPPTOn_sampleRationalFieldNoiseNat`,
  `Cslib.Crypto.FieldLPN.closeTo_bernoulliFieldNoise_of_dyadic`,
  `Cslib.Crypto.FieldLPN.eval_sampleBernoulliFieldNoise_dyadic_two`,
  `Cslib.Crypto.FieldLPN.closeTo_bernoulliFieldNoise_of_rational`,
  `Cslib.Crypto.FieldLPN.closeTo_bernoulliFieldNoise_of_real`: PPT and TV-distance bounds.
* `Cslib.Crypto.FieldLPN.length_encMatrix_le`: support-length bound for `PrimeLWE.encMatrix`.
* `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate.nonuniformlyIndistinguishable`,
  `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate.computationallyIndistinguishable`: standard-model
  implications of sub-exponential LPN.
* `Cslib.Crypto.FieldLPN.multiRealEnsemble_one`, `Cslib.Crypto.FieldLPN.multiUniformEnsemble_one`:
  `k = 1` identification with `PrimeLWE.realEnsemble` and `PrimeLWE.uniformEnsemble`.
* `Cslib.Crypto.FieldLPN.circuitIndistinguishableAt_multiSecret`,
  `Cslib.Crypto.FieldLPN.SubExpFieldLPNWithRate.multiSecret`,
  `Cslib.Crypto.FieldLPN.SubExpFieldLPN.multiSecret`: concrete and sub-exponential `k`-secret
  batching reductions.

## Relation to the source

Definition 2.3 of [JainLinSahai2021] (`arXiv:2008.09317v1`, Section 2, p. 6; Theorem 5.5, p. 23)
writes row vectors `(A, s * A + e)` with `A ∈ ZMod p ^ (ℓ × n)`, `s ∈ ZMod p ^ (1 × ℓ)`, and
`e ← D_r(p) ^ (1 × n)`, taking `r = ℓ ^ (-δ)` (`0 < δ < 1`) and `n = ℓ ^ c` (`c > 1`). Reusing
`PrimeLWE.realEnsemble` and `PrimeLWE.uniformEnsemble` transposes `A` to `n × ℓ` and serializes the
augmented matrix `[A *ᵥ s + e | A]` via `PrimeLWE.encMatrix`, which is bijectively equivalent.
Adversaries are non-uniform De Morgan circuits in the integer-root sub-exponential model
`SubExpCircuitIndistinguishable` (`m ^ d ≤ κ`, size `2 ^ m`, advantage `≤ (2 ^ m)⁻¹`), and `p` is
an arbitrary prime schedule rather than bundling an efficient prime generator inside the assumption.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Section 2 (Definition 2.3,
  p. 6) and Section 5 (Theorem 5.5, p. 23).
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, Section 3.3 (Definition 6, p. 15 of HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.FieldLPN

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding
open Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM Filter
open scoped NNReal ENNReal BigOperators _root_.Matrix unitInterval

/-! ### 1. Bernoulli sparse field noise `D_r(p)` -/

/-- Sparse Bernoulli-uniform noise `D_r(p)` over `ZMod p` ([JainLinSahai2021], Definition 2.3,
p. 6): outputs `0` with probability `1 - r`, and a uniformly random element of `ZMod p` with
probability `r`. -/
@[expose] noncomputable def bernoulliFieldNoise (p : ℕ) [NeZero p] (r : ℝ≥0) (hr : r ≤ 1) :
    PMF (ZMod p) :=
  (Probability.PMF.coin ⟨(r : ℝ), r.coe_nonneg, NNReal.coe_le_one.mpr hr⟩).bind fun b =>
    if b then PMF.uniformOfFintype (ZMod p) else PMF.pure 0

/-- At rate `r = 0`, `bernoulliFieldNoise` is the point mass at `0`. -/
@[simp, scoped grind =]
theorem bernoulliFieldNoise_zero (p : ℕ) [NeZero p] :
    bernoulliFieldNoise p 0 zero_le_one = PMF.pure 0 := by
  ext x
  simp [bernoulliFieldNoise, Probability.PMF.coin_apply]

/-- At rate `r = 1`, `bernoulliFieldNoise` is the uniform distribution on `ZMod p`. -/
@[simp, scoped grind =]
theorem bernoulliFieldNoise_one (p : ℕ) [NeZero p] :
    bernoulliFieldNoise p 1 le_rfl = PMF.uniformOfFintype (ZMod p) := by
  ext x
  simp [bernoulliFieldNoise, Probability.PMF.coin_apply]

/-- Real-valued probability mass of `0` under `bernoulliFieldNoise p r hr`: `(1 - r) + r / p`. -/
theorem bernoulliFieldNoise_apply_zero (p : ℕ) [NeZero p] (r : ℝ≥0) (hr : r ≤ 1) :
    (bernoulliFieldNoise p r hr 0).toReal = (1 - (r : ℝ)) + (r : ℝ) / p := by
  have hr1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr (NNReal.coe_le_one.mpr hr)
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [bernoulliFieldNoise, PMF.bind_apply, tsum_bool, Probability.PMF.coin_apply,
    ↓reduceIte, Bool.false_eq_true, PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply_self,
    mul_one]
  ennreal_to_real
  rw [div_eq_mul_inv]

/-- Real-valued probability mass of any nonzero element under `bernoulliFieldNoise p r hr`:
`r / p`. -/
theorem bernoulliFieldNoise_apply_of_ne_zero (p : ℕ) [NeZero p] (r : ℝ≥0) (hr : r ≤ 1)
    {x : ZMod p} (hx : x ≠ 0) :
    (bernoulliFieldNoise p r hr x).toReal = (r : ℝ) / p := by
  simp only [bernoulliFieldNoise, PMF.bind_apply, tsum_bool, Probability.PMF.coin_apply,
    ↓reduceIte, Bool.false_eq_true, PMF.uniformOfFintype_apply, ZMod.card,
    PMF.pure_apply_of_ne _ _ hx, mul_zero, zero_add]
  ennreal_to_real
  rw [div_eq_mul_inv]

/-- Sparse Bernoulli LPN rate `ℓ ^ (-δ)` cast to `ℝ≥0` ([JainLinSahai2021], Definition 2.3,
p. 6). For `ℓ = 0` and `δ > 0`, `Real.zero_rpow` evaluates to `0` (noiseless). -/
@[expose] noncomputable def lpnRate (ℓ : ℕ) (δ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((ℓ : ℝ) ^ (-δ))

/-- For every `ℓ : ℕ` and `δ ≥ 0`, `lpnRate ℓ δ ≤ 1`. -/
theorem lpnRate_le_one (ℓ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : lpnRate ℓ δ ≤ 1 := by
  rw [lpnRate, Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rcases eq_or_lt_of_le hδ with rfl | hδpos
    · simp
    · rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hδpos.ne')]
      norm_num
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hℓ) (neg_nonpos.mpr hδ)

scoped grind_pattern lpnRate_le_one => lpnRate ℓ δ

/-- At dimension `ℓ = 0` and any `δ > 0`, `lpnRate 0 δ = 0`. -/
@[simp, scoped grind =]
theorem lpnRate_zero {δ : ℝ} (hδ : 0 < δ) : lpnRate 0 δ = 0 := by
  simp [lpnRate, Real.zero_rpow (neg_ne_zero.mpr hδ.ne')]

/-- At dimension `ℓ = 1`, `lpnRate 1 δ = 1`. -/
@[simp, scoped grind =]
theorem lpnRate_one (δ : ℝ) : lpnRate 1 δ = 1 := by
  simp [lpnRate]

/-- For `ℓ ≥ 2` and `δ > 0`, `lpnRate ℓ δ < 1`. -/
theorem lpnRate_lt_one {ℓ : ℕ} {δ : ℝ} (hℓ : 2 ≤ ℓ) (hδ : 0 < δ) : lpnRate ℓ δ < 1 := by
  rw [lpnRate, ← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
  have h1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 < ℓ by omega)
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (neg_lt_zero.mpr hδ)

/-! ### 2. Strict-PPT dyadic and rational noise samplers -/

/-- Exact dyadic Bernoulli coin sampler using `coinBits` fair bits: draws a uniform `coinBits`-bit
natural number `x < 2 ^ coinBits` and returns `decide (x < num)`. -/
@[expose] noncomputable def sampleDyadicBernoulli (coinBits num : ℕ) : ProbComp Bool := do
  let x ← sampleBinaryNat coinBits
  return decide (x < num)

/-- When `num ≤ 2 ^ coinBits`, `sampleDyadicBernoulli coinBits num` realizes the exact Bernoulli
coin with probability `num / 2 ^ coinBits` and zero statistical error. -/
theorem eval_sampleDyadicBernoulli_eq_coin {coinBits num : ℕ} (h : num ≤ 2 ^ coinBits) :
    ProbComp.eval (sampleDyadicBernoulli coinBits num) =
      Probability.PMF.coin
        ⟨(num : ℝ) / (2 : ℝ) ^ coinBits, by positivity,
          (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩ := by
  have htrue : ProbComp.eval (sampleDyadicBernoulli coinBits num) true =
      ENNReal.ofReal ((num : ℝ) / (2 : ℝ) ^ coinBits) := by
    simp only [sampleDyadicBernoulli, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleBinaryNat, PMF.bind_map, Function.comp_def]
    change ((PMF.uniformOfFintype (Fin (2 ^ coinBits))).map
        fun x : Fin (2 ^ coinBits) => decide (x.val < num)) true = _
    rw [uniformFin_decide_lt, Nat.min_eq_right h,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  ext b
  cases b
  · have hsum := PMF.tsum_coe (ProbComp.eval (sampleDyadicBernoulli coinBits num))
    rw [tsum_bool, htrue] at hsum
    have hfalse : ProbComp.eval (sampleDyadicBernoulli coinBits num) false =
        1 - ENNReal.ofReal ((num : ℝ) / (2 : ℝ) ^ coinBits) :=
      ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum
    rw [hfalse, Probability.PMF.coin_apply]
    simp only [Bool.false_eq_true, ↓reduceIte,
      ENNReal.ofReal_sub 1 (by positivity : (0 : ℝ) ≤ (num : ℝ) / (2 : ℝ) ^ coinBits),
      ENNReal.ofReal_one]
  · simp [htrue, Probability.PMF.coin_apply]

/-- Strict-PPT sampler approximating `bernoulliFieldNoise p (num / 2 ^ coinBits)`: flips the
exact dyadic coin `sampleDyadicBernoulli coinBits num`, returning an approximately uniform residue
`sampleModNat modWidth p` on `true` and `0` on `false`. -/
@[expose] noncomputable def sampleBernoulliFieldNoiseNat
    (coinBits num modWidth p : ℕ) : ProbComp ℕ := do
  let active ← sampleDyadicBernoulli coinBits num
  if active then sampleModNat modWidth p else pure 0

/-- Strict-PPT sampler approximating `bernoulliFieldNoise p (num / den)` for an arbitrary rational
rate `num / den` (`num ≤ den`, `0 < den`) by rounding to `coinBits`-bit dyadic precision
`a = (num * 2 ^ coinBits) / den` and calling `sampleBernoulliFieldNoiseNat`. When
`den = 2 ^ coinBits`, `a = num` identically. -/
@[expose] noncomputable def sampleRationalFieldNoiseNat
    (coinBits num den modWidth p : ℕ) : ProbComp ℕ :=
  sampleBernoulliFieldNoiseNat coinBits ((num * 2 ^ coinBits) / den) modWidth p

/-- `sampleDyadicBernoulli` is uniform strict PPT for unary `coinBits` and binary `num`. -/
@[program_certificate]
theorem isPPTOn_sampleDyadicBernoulli {α : Type} {input : α ↪ List Bool}
    {coinBits num : α → ℕ}
    (hbits : ComputableInPolyTime coinBits input encUnary)
    (hnum : ComputableInPolyTime num input encNat) :
    IsPPTOn input encBool (fun a => sampleDyadicBernoulli (coinBits a) (num a)) := by
  unfold sampleDyadicBernoulli
  realize_ppt

/-- `sampleBernoulliFieldNoiseNat` is uniform strict PPT for unary `coinBits`, `modWidth` and
binary `num`, `p` (supporting exponentially large prime moduli `p`). -/
@[program_certificate]
theorem isPPTOn_sampleBernoulliFieldNoiseNat {α : Type} {input : α ↪ List Bool}
    {coinBits num modWidth p : α → ℕ}
    (hbits : ComputableInPolyTime coinBits input encUnary)
    (hnum : ComputableInPolyTime num input encNat)
    (hwidth : ComputableInPolyTime modWidth input encUnary)
    (hp : ComputableInPolyTime p input encNat) :
    IsPPTOn input encNat
      (fun a => sampleBernoulliFieldNoiseNat (coinBits a) (num a) (modWidth a) (p a)) := by
  have hmod : IsPPTOn (encProd input encBool) encNat
      (fun q => sampleModNat (modWidth q.1) (p q.1)) :=
    isPPTOn_sampleModNat (by polytime) (by polytime)
  unfold sampleBernoulliFieldNoiseNat
  realize_ppt

/-- `sampleRationalFieldNoiseNat` is uniform strict PPT for unary `coinBits`, `modWidth` and
binary `num`, `den`, `p`. -/
@[program_certificate]
theorem isPPTOn_sampleRationalFieldNoiseNat {α : Type} {input : α ↪ List Bool}
    {coinBits num den modWidth p : α → ℕ}
    (hbits : ComputableInPolyTime coinBits input encUnary)
    (hnum : ComputableInPolyTime num input encNat)
    (hden : ComputableInPolyTime den input encNat)
    (hwidth : ComputableInPolyTime modWidth input encUnary)
    (hp : ComputableInPolyTime p input encNat) :
    IsPPTOn input encNat
      (fun a => sampleRationalFieldNoiseNat (coinBits a) (num a) (den a) (modWidth a) (p a)) := by
  unfold sampleRationalFieldNoiseNat
  realize_ppt

private theorem eval_sampleBernoulliFieldNoiseNat_map {coinBits num modWidth p : ℕ}
    (hnum : num ≤ 2 ^ coinBits) :
    let r : ℝ≥0 := (num : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hnum)
    (ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits num modWidth p)).map
        (Nat.cast : ℕ → ZMod p) =
      (Probability.PMF.coin ⟨(r : ℝ), r.coe_nonneg, NNReal.coe_le_one.mpr hr⟩).bind fun b =>
        if b then (ProbComp.eval (sampleModNat modWidth p)).map (Nat.cast : ℕ → ZMod p)
        else PMF.pure 0 := by
  intro r hr
  simp only [sampleBernoulliFieldNoiseNat, ProbComp.eval_bind, PMF.map_bind,
    eval_sampleDyadicBernoulli_eq_coin hnum]
  refine congrArg₂ PMF.bind (congrArg Probability.PMF.coin (Subtype.ext (by simp [r]))) ?_
  funext b
  cases b <;> simp

private theorem closeTo_coin_of_abs_le {r₁ r₂ : I} {δ : ℝ} (hdiff : |(r₁ : ℝ) - r₂| ≤ δ) :
    CloseTo (Probability.PMF.coin r₁) (Probability.PMF.coin r₂) (ENNReal.ofReal δ) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_bool]
  simp only [Probability.PMF.coin_apply, ↓reduceIte, Bool.false_eq_true]
  rcases le_total (r₁ : ℝ) r₂ with h | h
  · have h1 : ENNReal.ofReal (r₁ : ℝ) - ENNReal.ofReal (r₂ : ℝ) = 0 :=
      tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h)
    rw [h1, add_zero, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr r₂.property.2),
      sub_sub_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal <| by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hdiff
  · have h2 : ENNReal.ofReal (1 - (r₁ : ℝ)) - ENNReal.ofReal (1 - (r₂ : ℝ)) = 0 :=
      tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (by linarith))
    rw [h2, zero_add, ← ENNReal.ofReal_sub _ r₂.property.1]
    exact ENNReal.ofReal_le_ofReal <| by
      rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hdiff

/-- **Exact dyadic coin TV bound:** when `r = num / 2 ^ coinBits` (`num ≤ 2 ^ coinBits`),
`sampleBernoulliFieldNoiseNat` cast into `ZMod p` is within statistical distance `p / 2 ^ modWidth`
of `bernoulliFieldNoise p r hr` (zero coin-rounding error). -/
theorem closeTo_bernoulliFieldNoise_of_dyadic {coinBits num modWidth p : ℕ} [NeZero p]
    (hnum : num ≤ 2 ^ coinBits) :
    let r : ℝ≥0 := (num : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hnum)
    CloseTo
      ((ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits num modWidth p)).map
        (Nat.cast : ℕ → ZMod p))
      (bernoulliFieldNoise p r hr)
      (((p : ℝ≥0) / 2 ^ modWidth : ℝ≥0)) := by
  intro r hr
  have hcoe : (((p : ℝ≥0) / 2 ^ modWidth : ℝ≥0) : ℝ≥0∞) = (p : ℝ≥0∞) / 2 ^ modWidth := by
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  rw [hcoe, eval_sampleBernoulliFieldNoiseNat_map hnum, bernoulliFieldNoise]
  refine CloseTo.bind_right _ fun b _ => ?_
  cases b
  · exact (CloseTo.refl _).mono bot_le
  · exact (closeTo_uniform_sampleModNat modWidth p).symm

/-- **Exact PMF equality for dyadic rates over `ZMod 2`:** when `p = 2`, `1 ≤ modWidth`, and
`num ≤ 2 ^ coinBits`, `sampleBernoulliFieldNoiseNat` realizes `bernoulliFieldNoise 2` with zero
statistical error. -/
theorem eval_sampleBernoulliFieldNoise_dyadic_two {coinBits num modWidth : ℕ}
    (hnum : num ≤ 2 ^ coinBits) (hw : 1 ≤ modWidth) :
    let r : ℝ≥0 := (num : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
    have hr : r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hnum)
    (ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits num modWidth 2)).map
        (Nat.cast : ℕ → ZMod 2) =
      bernoulliFieldNoise 2 r hr := by
  intro r hr
  have hmod2 :
      (ProbComp.eval (sampleModNat modWidth 2)).map (Nat.cast : ℕ → ZMod 2) =
        PMF.uniformOfFintype (ZMod 2) := by
    rw [eval_sampleModNat, PMF.map_comp]
    let φ : ZMod (2 ^ modWidth) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
    have : NeZero (2 ^ modWidth) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
    let e : Fin (2 ^ modWidth) ≃ ZMod (2 ^ modWidth) :=
      { toFun := fun x => (x.val : ZMod (2 ^ modWidth))
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    have hfin :
        (PMF.uniformOfFintype (Fin (2 ^ modWidth))).map
            ((Nat.cast : ℕ → ZMod 2) ∘ fun x : Fin (2 ^ modWidth) => x.val % 2) =
          (PMF.uniformOfFintype (ZMod (2 ^ modWidth))).map φ := by
      relabel_uniform e with x
      simp only [Function.comp_def, ZMod.natCast_mod, φ, e, Equiv.coe_fn_mk, map_natCast]
    rw [hfin]
    exact Probability.PMF.uniformOfFintype_map_addHom φ.toAddMonoidHom (ZMod.ringHom_surjective φ)
  rw [eval_sampleBernoulliFieldNoiseNat_map hnum, bernoulliFieldNoise, hmod2]

/-- **General real-rate TV bound:** rounding any rate `r ≤ 1` to `a = ⌊(r : ℝ) * 2 ^ coinBits⌋₊`
and sampling residues with `modWidth = p.size + prec` yields a distribution within statistical
distance `1 / 2 ^ coinBits + 1 / 2 ^ prec` of `bernoulliFieldNoise p r hr`. -/
theorem closeTo_bernoulliFieldNoise_of_real {coinBits prec p : ℕ} [NeZero p]
    {r : ℝ≥0} (hr : r ≤ 1) :
    CloseTo
      ((ProbComp.eval
        (sampleBernoulliFieldNoiseNat coinBits ⌊(r : ℝ) * (2 : ℝ) ^ coinBits⌋₊
          (p.size + prec) p)).map
        (Nat.cast : ℕ → ZMod p))
      (bernoulliFieldNoise p r hr)
      (((1 : ℝ≥0) / 2 ^ coinBits + 1 / 2 ^ prec : ℝ≥0)) := by
  have hcoe : ((((1 : ℝ≥0) / 2 ^ coinBits + 1 / 2 ^ prec : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 2 ^ coinBits + 1 / 2 ^ prec := by
    rw [ENNReal.coe_add, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
      ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hcoe]
  let a : ℕ := ⌊(r : ℝ) * (2 : ℝ) ^ coinBits⌋₊
  have ha : a ≤ 2 ^ coinBits := by
    refine Nat.floor_le_of_le ?_
    have hr1 : (r : ℝ) ≤ 1 := NNReal.coe_le_one.mpr hr
    calc (r : ℝ) * (2 : ℝ) ^ coinBits ≤ 1 * (2 : ℝ) ^ coinBits :=
          mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ = ((2 ^ coinBits : ℕ) : ℝ) := by
          rw [one_mul]
          norm_cast
  let rA : ℝ≥0 := (a : ℝ≥0) / (2 : ℝ≥0) ^ coinBits
  have hrA : rA ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
  have hstep1 :
      CloseTo
        ((ProbComp.eval (sampleBernoulliFieldNoiseNat coinBits a (p.size + prec) p)).map
          (Nat.cast : ℕ → ZMod p))
        (bernoulliFieldNoise p rA hrA)
        ((1 : ℝ≥0∞) / 2 ^ prec) := by
    rw [eval_sampleBernoulliFieldNoiseNat_map ha, bernoulliFieldNoise]
    refine CloseTo.bind_right _ fun b _ => ?_
    cases b
    · exact (CloseTo.refl _).mono bot_le
    · exact (closeTo_uniform_sampleModNat_residue p prec).symm
  have hdiff : |(rA : ℝ) - r| ≤ 1 / (2 : ℝ) ^ coinBits := by
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ coinBits)
    have hlt := Nat.lt_floor_add_one ((r : ℝ) * (2 : ℝ) ^ coinBits)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ coinBits := by positivity
    have h1 : (rA : ℝ) ≤ r := by
      dsimp only [rA]
      push_cast
      exact (div_le_iff₀ hpos).mpr hfl
    have h2 : (r : ℝ) - rA ≤ 1 / (2 : ℝ) ^ coinBits := by
      dsimp only [rA]
      push_cast
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact h2
  have hstep2 :
      CloseTo (bernoulliFieldNoise p rA hrA) (bernoulliFieldNoise p r hr)
        ((1 : ℝ≥0∞) / 2 ^ coinBits) := by
    have hcoin := closeTo_coin_of_abs_le
      (r₁ := ⟨(rA : ℝ), rA.coe_nonneg, NNReal.coe_le_one.mpr hrA⟩)
      (r₂ := ⟨(r : ℝ), r.coe_nonneg, NNReal.coe_le_one.mpr hr⟩) hdiff
    have h1 : ENNReal.ofReal (1 / (2 : ℝ) ^ coinBits) = (1 : ℝ≥0∞) / 2 ^ coinBits := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h1] at hcoin
    exact hcoin.bind_left _
  rw [add_comm ((1 : ℝ≥0∞) / 2 ^ coinBits)]
  exact hstep1.trans hstep2

/-- **Rational-rate TV bound:** for `num ≤ den` and `0 < den`, `sampleRationalFieldNoiseNat` at
`modWidth = p.size + prec` is within statistical distance `1 / 2 ^ coinBits + 1 / 2 ^ prec` of
`bernoulliFieldNoise p (num / den)`. -/
theorem closeTo_bernoulliFieldNoise_of_rational {coinBits num den prec p : ℕ} [NeZero p]
    (hden : 0 < den) (hnum : num ≤ den) :
    let r : ℝ≥0 := (num : ℝ≥0) / (den : ℝ≥0)
    have hr : r ≤ 1 := (div_le_one (by exact_mod_cast hden)).mpr (by exact_mod_cast hnum)
    CloseTo
      ((ProbComp.eval (sampleRationalFieldNoiseNat coinBits num den (p.size + prec) p)).map
        (Nat.cast : ℕ → ZMod p))
      (bernoulliFieldNoise p r hr)
      (((1 : ℝ≥0) / 2 ^ coinBits + 1 / 2 ^ prec : ℝ≥0)) := by
  intro r hr
  have hfl : (num * 2 ^ coinBits) / den = ⌊(r : ℝ) * (2 : ℝ) ^ coinBits⌋₊ := by
    have hpos : (0 : ℝ) < den := by exact_mod_cast hden
    have heq : (r : ℝ) * (2 : ℝ) ^ coinBits = ((num * 2 ^ coinBits : ℕ) : ℝ) / (den : ℝ) := by
      dsimp only [r]
      push_cast
      ring
    rw [heq]
    symm
    exact (Nat.floor_eq_iff (by positivity)).mpr
      ⟨(le_div_iff₀ hpos).mpr (by exact_mod_cast Nat.div_mul_le_self (num * 2 ^ coinBits) den),
        (div_lt_iff₀ hpos).mpr
          (by exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hden)⟩
  simpa only [sampleRationalFieldNoiseNat, hfl] using
    closeTo_bernoulliFieldNoise_of_real (coinBits := coinBits) (prec := prec) (p := p) hr

/-! ### 3. Matrix encoding length bounds and `SubExpFieldLPN` -/

/-- Explicit upper bound on the encoded bit length of `PrimeLWE.encMatrix rows cols q M`. -/
@[expose] def encMatrixMaxLen (rows cols q : ℕ) : ℕ :=
  rows * (2 * (cols * (2 * (q.size + 1) + 1)) + 1)

private theorem length_encZMod_le {q : ℕ} [NeZero q] (x : ZMod q) :
    (PrimeLWE.encZMod q x).length ≤ q.size + 1 := by
  dsimp only [PrimeLWE.encZMod, Function.Embedding.coeFn_mk]
  rw [length_encIntBin, ZMod.cast_eq_val, Int.natAbs_natCast]
  exact Nat.add_le_add_right (Nat.size_le_size (ZMod.val_lt x).le) 1

/-- Every matrix encoded by `PrimeLWE.encMatrix rows cols q` has bit length at most
`encMatrixMaxLen rows cols q`. -/
theorem length_encMatrix_le {rows cols q : ℕ} [NeZero q]
    (M : Matrix (Fin rows) (Fin cols) (ZMod q)) :
    (PrimeLWE.encMatrix rows cols q M).length ≤ encMatrixMaxLen rows cols q := by
  dsimp only [PrimeLWE.encMatrix, Function.Embedding.coeFn_mk, encMatrixMaxLen]
  refine length_encList_le_mul (encList (PrimeLWE.encZMod q)) (by simp) fun row hrow => ?_
  rw [List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  refine length_encList_le_mul (PrimeLWE.encZMod q) (by simp) fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact length_encZMod_le (M i j)

private theorem length_of_mem_support_realEnsemble_le {ℓ n p : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] (noise : (κ : ℕ) → PMF (ZMod (p κ))) (κ : ℕ) :
    ∀ bs ∈ (PrimeLWE.realEnsemble ℓ n p noise κ).support,
      bs.length ≤ encMatrixMaxLen (n κ) (ℓ κ + 1) (p κ) := by
  intro bs hbs
  obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
  exact length_encMatrix_le M

private theorem length_of_mem_support_uniformEnsemble_le {ℓ n p : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] (κ : ℕ) :
    ∀ bs ∈ (PrimeLWE.uniformEnsemble ℓ n p κ).support,
      bs.length ≤ encMatrixMaxLen (n κ) (ℓ κ + 1) (p κ) := by
  intro bs hbs
  obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
  exact length_encMatrix_le M

/-- **Sub-exponential primal LPN over `ZMod (p κ)` with noise-rate schedule `r`**
([JainLinSahai2021], Definition 2.3, p. 6; background in
[BoyleCouteauGilboaIshaiKohlScholl2019], Section 3.3, Definition 6, p. 15):
for polynomially bounded secret dimension `ℓ`, sample count `n`, prime modulus `p`, and Bernoulli
error rate `r κ ≤ 1`, the encoded primal LPN ensemble `PrimeLWE.realEnsemble ℓ n p` with noise
`bernoulliFieldNoise (p κ) (r κ)` is sub-exponentially indistinguishable against De Morgan circuits
from `PrimeLWE.uniformEnsemble ℓ n p` at some polynomially bounded word width `w`.

Deviations from [JainLinSahai2021] Definition 2.3:
* Transposes `A ∈ ZMod p ^ (ℓ × n)` to `n × ℓ` and serializes `[A *ᵥ s + e | A]` via
  `PrimeLWE.encMatrix` (bijectively equivalent to `(A, s * A + e)`).
* Uses the integer-root De Morgan circuit model `SubExpCircuitIndistinguishable` (`m ^ d ≤ κ`,
  size `2 ^ m`, error `≤ (2 ^ m)⁻¹`).
* Allows an arbitrary prime schedule `p` rather than bundling a PPT prime generator. -/
@[expose] def SubExpFieldLPNWithRate (p ℓ n : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (r : ℕ → ℝ≥0) (hr : ∀ κ, r κ ≤ 1) : Prop :=
  PolynomiallyBounded ℓ ∧ PolynomiallyBounded n ∧
  ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
    SubExpCircuitIndistinguishable w
      (PrimeLWE.realEnsemble ℓ n p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
      (PrimeLWE.uniformEnsemble ℓ n p)

/-- **Sub-exponential primal LPN over `ZMod (p κ)` at sparse rate `ℓ ^ (-δ)`**
([JainLinSahai2021], Definition 2.3, p. 6, and Theorem 5.5, p. 23):
specializes `SubExpFieldLPNWithRate` to `0 < δ < 1` and `r κ = lpnRate (ℓ κ) δ = (ℓ κ) ^ (-δ)`. -/
@[expose] def SubExpFieldLPN (p ℓ n : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))] (δ : ℝ) : Prop :=
  ∃ hpos : 0 < δ, δ < 1 ∧
    SubExpFieldLPNWithRate p ℓ n (fun κ => lpnRate (ℓ κ) δ)
      (fun κ => lpnRate_le_one (ℓ κ) hpos.le)

/-- Forget the sparse-rate formula to view `SubExpFieldLPN` as `SubExpFieldLPNWithRate`. -/
theorem SubExpFieldLPN.toWithRate {p ℓ n : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))] {δ : ℝ}
    (h : SubExpFieldLPN p ℓ n δ) :
    SubExpFieldLPNWithRate p ℓ n (fun κ => lpnRate (ℓ κ) δ)
      (fun κ => lpnRate_le_one (ℓ κ) h.1.le) :=
  h.2.2

/-- `SubExpFieldLPNWithRate` implies non-uniform (`P/poly`) indistinguishability. -/
theorem SubExpFieldLPNWithRate.nonuniformlyIndistinguishable {p ℓ n : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {r : ℕ → ℝ≥0} {hr : ∀ κ, r κ ≤ 1}
    (h : SubExpFieldLPNWithRate p ℓ n r hr) :
    NonuniformlyIndistinguishable
      (PrimeLWE.realEnsemble ℓ n p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
      (PrimeLWE.uniformEnsemble ℓ n p) := by
  obtain ⟨-, -, w, hw, hsec⟩ := h
  exact hsec.nonuniformlyIndistinguishable hw

/-- `SubExpFieldLPNWithRate` implies uniform strict-PPT computational indistinguishability. -/
theorem SubExpFieldLPNWithRate.computationallyIndistinguishable {p ℓ n : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {r : ℕ → ℝ≥0} {hr : ∀ κ, r κ ≤ 1}
    (h : SubExpFieldLPNWithRate p ℓ n r hr) :
    ComputationallyIndistinguishable
      (PrimeLWE.realEnsemble ℓ n p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
      (PrimeLWE.uniformEnsemble ℓ n p) :=
  h.nonuniformlyIndistinguishable.computationallyIndistinguishable

/-! ### 4. Multi-secret / matrix-secret LPN ensembles and hybrid batching reduction -/

/-- The `k`-secret augmented matrix `[B | A]` of shape `n × (k + ℓ)`: columns `0 .. k - 1` hold
`B` and columns `k .. k + ℓ - 1` hold `A`. -/
@[expose] def multiAugmentedMatrix {ℓ n k : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin ℓ) R) (B : Matrix (Fin n) (Fin k) R) :
    Matrix (Fin n) (Fin (k + ℓ)) R :=
  Matrix.of fun i j => Fin.addCases (fun c => B i c) (fun c => A i c) j

/-- Reading a left column `c : Fin k` of `multiAugmentedMatrix A B` returns `B i c`. -/
@[simp, scoped grind =]
theorem multiAugmentedMatrix_left {ℓ n k : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin ℓ) R) (B : Matrix (Fin n) (Fin k) R) (i : Fin n) (c : Fin k) :
    multiAugmentedMatrix A B i (Fin.castAdd ℓ c) = B i c := by
  simp [multiAugmentedMatrix]

/-- Reading a right column `j : Fin ℓ` of `multiAugmentedMatrix A B` returns `A i j`. -/
@[simp, scoped grind =]
theorem multiAugmentedMatrix_right {ℓ n k : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin ℓ) R) (B : Matrix (Fin n) (Fin k) R) (i : Fin n) (j : Fin ℓ) :
    multiAugmentedMatrix A B i (Fin.natAdd k j) = A i j := by
  simp [multiAugmentedMatrix]

private def multiAugmentedMatrixEquiv {ℓ n k : ℕ} {R : Type*} :
    Matrix (Fin n) (Fin ℓ) R × Matrix (Fin n) (Fin k) R ≃ Matrix (Fin n) (Fin (k + ℓ)) R where
  toFun p := multiAugmentedMatrix p.1 p.2
  invFun M := (fun i j => M i (Fin.natAdd k j), fun i c => M i (Fin.castAdd ℓ c))
  left_inv p := by ext i j <;> simp
  right_inv M := by
    ext i j
    refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · exact multiAugmentedMatrix_left _ _ i c
    · exact multiAugmentedMatrix_right _ _ i c

/-- `[B | A]` uniquely determines both `A` and `B`. -/
@[simp]
theorem multiAugmentedMatrix_inj {ℓ n k : ℕ} {R : Type*}
    {A A' : Matrix (Fin n) (Fin ℓ) R} {B B' : Matrix (Fin n) (Fin k) R} :
    multiAugmentedMatrix A B = multiAugmentedMatrix A' B' ↔ A = A' ∧ B = B' := by
  rw [← Prod.mk.injEq]
  exact multiAugmentedMatrixEquiv.injective.eq_iff (a := (A, B)) (b := (A', B'))

/-- The deterministic `k`-secret LPN/LWE public matrix `[A * S + E | A]`. -/
@[expose] def multiPublicMatrix {ℓ n k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin n) (Fin ℓ) R) (S : Matrix (Fin ℓ) (Fin k) R)
    (E : Matrix (Fin n) (Fin k) R) : Matrix (Fin n) (Fin (k + ℓ)) R :=
  multiAugmentedMatrix A (A * S + E)

/-- Left column projection of `multiPublicMatrix`. -/
@[simp, scoped grind =]
theorem multiPublicMatrix_left {ℓ n k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin n) (Fin ℓ) R) (S : Matrix (Fin ℓ) (Fin k) R)
    (E : Matrix (Fin n) (Fin k) R) (i : Fin n) (c : Fin k) :
    multiPublicMatrix A S E i (Fin.castAdd ℓ c) = (A * S + E) i c :=
  multiAugmentedMatrix_left A (A * S + E) i c

/-- Right column projection of `multiPublicMatrix`. -/
@[simp, scoped grind =]
theorem multiPublicMatrix_right {ℓ n k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin n) (Fin ℓ) R) (S : Matrix (Fin ℓ) (Fin k) R)
    (E : Matrix (Fin n) (Fin k) R) (i : Fin n) (j : Fin ℓ) :
    multiPublicMatrix A S E i (Fin.natAdd k j) = A i j :=
  multiAugmentedMatrix_right A (A * S + E) i j

/-- Law of `[A * S + E | A]` for uniform `A ∈ ZMod p ^ (n × ℓ)`, uniform secret matrix
`S ∈ ZMod p ^ (ℓ × k)`, and i.i.d. noise matrix `E ∈ ZMod p ^ (n × k)` drawn from `noise`. -/
@[expose] noncomputable def multiSecretMatrixLaw (ℓ n k p : ℕ) [NeZero p]
    (noise : PMF (ZMod p)) : PMF (Matrix (Fin n) (Fin (k + ℓ)) (ZMod p)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin ℓ) (ZMod p))
  let S ← PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin k) (ZMod p))
  let E ← PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin k => noise
  return multiPublicMatrix A S E

/-- Encoded real `k`-secret batched LPN ensemble. -/
@[expose] noncomputable def multiRealEnsemble (ℓ n k p : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : (κ : ℕ) → PMF (ZMod (p κ))) (κ : ℕ) : PMF (List Bool) :=
  (multiSecretMatrixLaw (ℓ κ) (n κ) (k κ) (p κ) (noise κ)).map
    (PrimeLWE.encMatrix (n κ) (k κ + ℓ κ) (p κ))

/-- Encoded uniform `k`-secret comparison ensemble. -/
@[expose] noncomputable def multiUniformEnsemble (ℓ n k p : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (p κ))] (κ : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype
    (Matrix (Fin (n κ)) (Fin (k κ + ℓ κ)) (ZMod (p κ)))).map
    (PrimeLWE.encMatrix (n κ) (k κ + ℓ κ) (p κ))

private theorem encMatrix_cast_cols {n cols₁ cols₂ q : ℕ} (h : cols₁ = cols₂)
    (M : Matrix (Fin n) (Fin cols₁) (ZMod q)) :
    PrimeLWE.encMatrix n cols₂ q (Matrix.of fun i j => M i (Fin.cast h.symm j)) =
      PrimeLWE.encMatrix n cols₁ q M := by
  subst h
  rfl

/-- At batch size `k = 1`, `multiRealEnsemble` coincides identically with
`PrimeLWE.realEnsemble`. -/
theorem multiRealEnsemble_one (ℓ n p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : (κ : ℕ) → PMF (ZMod (p κ))) (κ : ℕ) :
    multiRealEnsemble ℓ n (fun _ => 1) p noise κ = PrimeLWE.realEnsemble ℓ n p noise κ := by
  dsimp only [multiRealEnsemble, PrimeLWE.realEnsemble, multiSecretMatrixLaw, LWE.publicMatrixLaw]
  let eS : (Fin (ℓ κ) → ZMod (p κ)) ≃ Matrix (Fin (ℓ κ)) (Fin 1) (ZMod (p κ)) :=
    { toFun := fun s => Matrix.of fun i _ => s i
      invFun := fun S i => S i 0
      left_inv := fun _ => rfl
      right_inv := fun S => by
        ext i j
        fin_cases j
        rfl }
  have hE : (PMF.pi fun _ : Fin (n κ) => PMF.pi fun _ : Fin 1 => noise κ) =
      (PMF.pi fun _ : Fin (n κ) => noise κ).map (fun e i (_ : Fin 1) => e i) := by
    let e1 : ZMod (p κ) ≃ (Fin 1 → ZMod (p κ)) :=
      { toFun := fun x _ => x, invFun := fun f => f 0, left_inv := fun _ => rfl,
        right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0] }
    have h1 : (PMF.pi fun _ : Fin 1 => noise κ) = (noise κ).map (fun x (_ : Fin 1) => x) := by
      ext f
      simpa [PMF.pi_apply, e1] using (Probability.PMF.map_equiv_apply (noise κ) e1 f).symm
    simp_rw [h1]
    exact Probability.PMF.pi_map (fun _ : Fin (n κ) => noise κ)
      (fun _ (x : ZMod (p κ)) (_ : Fin 1) => x)
  rw [hE]
  pmf_swap with A
  relabel_uniform ← eS with s
  congr 1 with e : 1
  congr 1
  have hmat :
      multiPublicMatrix A (eS s) (Matrix.of fun i _ => e i) =
        Matrix.of fun i j => LWE.publicMatrix A s e i (Fin.cast (Nat.add_comm 1 (ℓ κ)) j) := by
    ext i j
    rw [Matrix.of_apply]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · obtain rfl : c = 0 := Subsingleton.elim c 0
      have h0 : Fin.cast (Nat.add_comm 1 (ℓ κ)) (Fin.castAdd (ℓ κ) (0 : Fin 1)) = 0 :=
        Fin.ext rfl
      rw [multiPublicMatrix_left, h0]
      simp only [LWE.publicMatrix, Fin.cons_zero, Matrix.add_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, eS]
      rfl
    · have hcast : Fin.cast (Nat.add_comm 1 (ℓ κ)) (Fin.natAdd 1 c) = c.succ := by
        ext
        simp
      rw [multiPublicMatrix_right, hcast]
      simp [LWE.publicMatrix]
  rw [show (fun i (_ : Fin 1) => e i) = Matrix.of fun i _ => e i from rfl, hmat,
    encMatrix_cast_cols (Nat.add_comm (ℓ κ) 1)]

/-- At batch size `k = 1`, `multiUniformEnsemble` coincides identically with
`PrimeLWE.uniformEnsemble`. -/
theorem multiUniformEnsemble_one (ℓ n p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))] (κ : ℕ) :
    multiUniformEnsemble ℓ n (fun _ => 1) p κ = PrimeLWE.uniformEnsemble ℓ n p κ := by
  dsimp only [multiUniformEnsemble, PrimeLWE.uniformEnsemble]
  let e : Matrix (Fin (n κ)) (Fin (ℓ κ + 1)) (ZMod (p κ)) ≃
      Matrix (Fin (n κ)) (Fin (1 + ℓ κ)) (ZMod (p κ)) :=
    { toFun := fun M => Matrix.of fun i j => M i (Fin.cast (Nat.add_comm 1 (ℓ κ)) j)
      invFun := fun M => Matrix.of fun i j => M i (Fin.cast (Nat.add_comm (ℓ κ) 1) j)
      left_inv := fun M => by
        ext i j
        simp
      right_inv := fun M => by
        ext i j
        simp }
  relabel_uniform ← e with M
  exact encMatrix_cast_cols (Nat.add_comm (ℓ κ) 1) M

/-! #### Hybrid column decomposition and polynomial-time reduction wrapper -/

private structure BatchAuxCol (ℓ n p : ℕ) where
  u : Fin n → ZMod p
  s : Fin ℓ → ZMod p
  e : Fin n → ZMod p

private instance instFiniteBatchAuxCol {ℓ n p : ℕ} [NeZero p] :
    Finite (BatchAuxCol ℓ n p) :=
  Finite.of_injective (fun c => (c.u, c.s, c.e)) fun a b h => by
    cases a
    cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

private def colsToMatrix {n k : ℕ} {R : Type*} (cols : Fin k → Fin n → R) :
    Matrix (Fin n) (Fin k) R :=
  Matrix.of fun i c => cols c i

private def colsToMatrixEquiv {m k : ℕ} {R : Type*} :
    (Fin k → Fin m → R) ≃ Matrix (Fin m) (Fin k) R where
  toFun := colsToMatrix
  invFun M c i := M i c
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def batchAuxColLaw (ℓ n p : ℕ) [NeZero p] (noise : PMF (ZMod p)) :
    PMF (BatchAuxCol ℓ n p) :=
  (PMF.uniformOfFintype (Fin n → ZMod p)).bind fun u =>
    (PMF.uniformOfFintype (Fin ℓ → ZMod p)).bind fun s =>
      (PMF.pi fun _ : Fin n => noise).map fun e => BatchAuxCol.mk u s e

private noncomputable def batchAuxLaw (ℓ n k p : ℕ) [NeZero p] (noise : PMF (ZMod p)) :
    PMF (Fin k → BatchAuxCol ℓ n p) :=
  PMF.pi fun _ : Fin k => batchAuxColLaw ℓ n p noise

private def batchColVal {ℓ n k p : ℕ} (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) (t : ℕ) (c : Fin k)
    (col : BatchAuxCol ℓ n p) : Fin n → ZMod p :=
  if c.val < t then col.u else A *ᵥ col.s + col.e

private noncomputable def hybridMatrixLaw (ℓ n k p : ℕ) [NeZero p]
    (noise : PMF (ZMod p)) (t : ℕ) : PMF (Matrix (Fin n) (Fin (k + ℓ)) (ZMod p)) :=
  (PMF.uniformOfFintype (Matrix (Fin n) (Fin ℓ) (ZMod p))).bind fun A =>
    (batchAuxLaw ℓ n k p noise).map fun aux =>
      multiAugmentedMatrix A (colsToMatrix fun c => batchColVal A t c (aux c))

private def embedSingleMatrix {ℓ n k p : ℕ} (t : ℕ)
    (aux : Fin k → BatchAuxCol ℓ n p)
    (P : Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p)) :
    Matrix (Fin n) (Fin (k + ℓ)) (ZMod p) :=
  let A : Matrix (Fin n) (Fin ℓ) (ZMod p) := Matrix.of fun i j => P i j.succ
  let b : Fin n → ZMod p := fun i => P i 0
  multiAugmentedMatrix A (Matrix.of fun i c =>
    if c.val < t then (aux c).u i
    else if c.val = t then b i
    else (A *ᵥ (aux c).s + (aux c).e) i)

private theorem batchAuxColLaw_map_u {ℓ n p : ℕ} [NeZero p] (noise : PMF (ZMod p)) :
    (batchAuxColLaw ℓ n p noise).map BatchAuxCol.u =
      PMF.uniformOfFintype (Fin n → ZMod p) := by
  simp only [batchAuxColLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hinner (u : Fin n → ZMod p) :
      (PMF.pi fun _ : Fin n => noise).map (fun _ => u) = PMF.pure u :=
    PMF.map_const _ u
  simp only [hinner, PMF.bind_const, PMF.bind_pure]

private theorem batchAuxColLaw_map_real {ℓ n p : ℕ} [NeZero p] (noise : PMF (ZMod p))
    (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) :
    (batchAuxColLaw ℓ n p noise).map (fun col => A *ᵥ col.s + col.e) =
      (PMF.uniformOfFintype (Fin ℓ → ZMod p)).bind fun s =>
        (PMF.pi fun _ : Fin n => noise).map fun e => A *ᵥ s + e := by
  simp only [batchAuxColLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

private theorem pi_pi_transpose {m k : ℕ} {α : Type} [Finite α] (μ : PMF α) :
    (PMF.pi fun _ : Fin k => PMF.pi fun _ : Fin m => μ).map
        (fun E : Fin k → Fin m → α => (fun i c => E c i : Fin m → Fin k → α)) =
      PMF.pi fun _ : Fin m => PMF.pi fun _ : Fin k => μ := by
  classical
  let _ := Fintype.ofFinite α
  ext M
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun c i => M i c)]
  · simp only [↓reduceIte, PMF.pi_apply]
    exact Finset.prod_comm
  · intro E _ hE
    have hne : M ≠ fun i c => E c i :=
      fun h => hE (funext₂ fun c i => (congrFun (congrFun h i) c).symm)
    simp [hne]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem batchColVal_of_lt {ℓ n k p : ℕ} {A : Matrix (Fin n) (Fin ℓ) (ZMod p)} {t : ℕ}
    {c : Fin k} (h : c.val < t) : batchColVal A t c = BatchAuxCol.u :=
  funext fun _ => ite_eq_left h

private theorem batchColVal_of_not_lt {ℓ n k p : ℕ} {A : Matrix (Fin n) (Fin ℓ) (ZMod p)} {t : ℕ}
    {c : Fin k} (h : ¬ c.val < t) : batchColVal A t c = fun col => A *ᵥ col.s + col.e :=
  funext fun _ => ite_eq_right h

private theorem uniformOfFintype_map_colsToMatrix {m k p : ℕ} [NeZero p] :
    (PMF.pi fun _ : Fin k => PMF.uniformOfFintype (Fin m → ZMod p)).map colsToMatrix =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (ZMod p)) := by
  rw [PMF.pi_uniformOfFintype]
  exact Probability.PMF.uniformOfFintype_map_equiv colsToMatrixEquiv

private theorem hybridMatrixLaw_eq_pi_cols {ℓ n k p : ℕ} [NeZero p]
    (noise : PMF (ZMod p)) (t : ℕ) :
    hybridMatrixLaw ℓ n k p noise t =
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin ℓ) (ZMod p))).bind fun A =>
        (PMF.pi fun c : Fin k => (batchAuxColLaw ℓ n p noise).map (batchColVal A t c)).map
          (fun cols => multiAugmentedMatrix A (colsToMatrix cols)) := by
  dsimp only [hybridMatrixLaw, batchAuxLaw]
  congr 1 with A : 1
  rw [Probability.PMF.pi_map, PMF.map_comp]
  rfl

private theorem hybridMatrixLaw_zero (ℓ n k p : ℕ) [NeZero p] (noise : PMF (ZMod p)) :
    hybridMatrixLaw ℓ n k p noise 0 = multiSecretMatrixLaw ℓ n k p noise := by
  rw [hybridMatrixLaw_eq_pi_cols]
  dsimp only [multiSecretMatrixLaw]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  congr 1 with A : 1
  simp_rw [fun c : Fin k => batchColVal_of_not_lt (A := A) (Nat.not_lt_zero c.val),
    batchAuxColLaw_map_real, Probability.PMF.pi_bind, Probability.PMF.pi_map]
  rw [← uniformOfFintype_map_colsToMatrix, ← pi_pi_transpose noise]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rfl

private theorem hybridMatrixLaw_end (ℓ n k p : ℕ) [NeZero p] (noise : PMF (ZMod p)) :
    hybridMatrixLaw ℓ n k p noise k =
      PMF.uniformOfFintype (Matrix (Fin n) (Fin (k + ℓ)) (ZMod p)) := by
  rw [hybridMatrixLaw_eq_pi_cols]
  have hinner (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) :
      (PMF.pi fun c : Fin k => (batchAuxColLaw ℓ n p noise).map (batchColVal A k c)).map
          (fun cols => multiAugmentedMatrix A (colsToMatrix cols)) =
        (PMF.uniformOfFintype (Matrix (Fin n) (Fin k) (ZMod p))).map (multiAugmentedMatrix A) := by
    simp_rw [fun c : Fin k => batchColVal_of_lt (A := A) c.isLt, batchAuxColLaw_map_u]
    rw [← uniformOfFintype_map_colsToMatrix, PMF.map_comp]
    rfl
  simp_rw [hinner]
  relabel_uniform multiAugmentedMatrixEquiv

private theorem embedSingleMatrix_augmented {ℓ n k p t : ℕ} (ht : t < k)
    (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) (b : Fin n → ZMod p)
    (aux : Fin k → BatchAuxCol ℓ n p) :
    embedSingleMatrix t aux (LWE.augmentedMatrix A b) =
      multiAugmentedMatrix A (colsToMatrix
        (Function.update (fun c' => batchColVal A t c' (aux c')) ⟨t, ht⟩ b)) := by
  ext i j
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · rw [embedSingleMatrix, multiAugmentedMatrix_left, multiAugmentedMatrix_left,
      colsToMatrix, Matrix.of_apply, Matrix.of_apply]
    by_cases hct : c = ⟨t, ht⟩
    · subst hct
      simp [LWE.augmentedMatrix]
    · have hne : c.val ≠ t := fun h => hct (Fin.ext h)
      simp only [Function.update_of_ne hct, hne, ↓reduceIte, batchColVal]
      split_ifs
      · rfl
      · have hA : (Matrix.of fun i j => LWE.augmentedMatrix A b i j.succ) = A := by
          ext i j
          simp [LWE.augmentedMatrix]
        rw [hA]
  · rw [embedSingleMatrix, multiAugmentedMatrix_right, multiAugmentedMatrix_right,
      Matrix.of_apply]
    simp [LWE.augmentedMatrix]

private theorem bind_batchAuxLaw_embed_colLaw {ℓ n k p t : ℕ} [NeZero p]
    (noise : PMF (ZMod p)) (ht : t < k)
    (colLaw : Matrix (Fin n) (Fin ℓ) (ZMod p) → PMF (Fin n → ZMod p)) :
    ((batchAuxLaw ℓ n k p noise).bind fun aux =>
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin ℓ) (ZMod p))).bind fun A =>
        (colLaw A).map (LWE.augmentedMatrix A)).map (embedSingleMatrix t aux)) =
    (PMF.uniformOfFintype (Matrix (Fin n) (Fin ℓ) (ZMod p))).bind fun A =>
      (PMF.pi (Function.update
        (fun c : Fin k => (batchAuxColLaw ℓ n p noise).map (batchColVal A t c))
        ⟨t, ht⟩ (colLaw A))).map (fun cols => multiAugmentedMatrix A (colsToMatrix cols)) := by
  pmf_swap with A
  have hupd := Probability.PMF.bind_pi_function_update
    (fun c : Fin k => (batchAuxColLaw ℓ n p noise).map (batchColVal A t c)) ⟨t, ht⟩ (colLaw A)
    (fun cols : Fin k → Fin n → ZMod p => PMF.pure (multiAugmentedMatrix A (colsToMatrix cols)))
  change _ = (PMF.pi _).bind fun cols => PMF.pure (multiAugmentedMatrix A (colsToMatrix cols))
  rw [← hupd]
  pmf_swap with b
  dsimp only [batchAuxLaw]
  rw [Probability.PMF.pi_map, PMF.bind_map]
  simp only [Function.comp_def]
  exact congrArg _ (funext fun aux => congrArg PMF.pure (embedSingleMatrix_augmented ht A b aux))

private theorem hybridMatrixLaw_eq_embed_real {ℓ n k p t : ℕ} [NeZero p]
    (noise : PMF (ZMod p)) (ht : t < k) :
    hybridMatrixLaw ℓ n k p noise t =
      (batchAuxLaw ℓ n k p noise).bind fun aux =>
        (LWE.publicMatrixLaw ℓ n noise).map (embedSingleMatrix t aux) := by
  let colLaw (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) : PMF (Fin n → ZMod p) :=
    (PMF.uniformOfFintype (Fin ℓ → ZMod p)).bind fun s =>
      (PMF.pi fun _ : Fin n => noise).map fun e => A *ᵥ s + e
  have hpub : LWE.publicMatrixLaw ℓ n noise =
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin ℓ) (ZMod p))).bind fun A =>
        (colLaw A).map (LWE.augmentedMatrix A) := by
    dsimp only [LWE.publicMatrixLaw, colLaw]
    pmf_swap
  rw [hpub, bind_batchAuxLaw_embed_colLaw noise ht colLaw, hybridMatrixLaw_eq_pi_cols]
  congr 1 with A : 1
  have hcol : (batchAuxColLaw ℓ n p noise).map (batchColVal A t ⟨t, ht⟩) = colLaw A := by
    rw [batchColVal_of_not_lt (lt_irrefl t), batchAuxColLaw_map_real]
  rw [← hcol, Function.update_eq_self]

private theorem hybridMatrixLaw_succ_eq_embed_uniform {ℓ n k p t : ℕ} [NeZero p]
    (noise : PMF (ZMod p)) (ht : t < k) :
    hybridMatrixLaw ℓ n k p noise (t + 1) =
      (batchAuxLaw ℓ n k p noise).bind fun aux =>
        (PMF.uniformOfFintype (Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p))).map
          (embedSingleMatrix t aux) := by
  rw [← LWE.uniformOfFintype_augmentedMatrix,
    bind_batchAuxLaw_embed_colLaw noise ht (fun _ => PMF.uniformOfFintype (Fin n → ZMod p)),
    hybridMatrixLaw_eq_pi_cols]
  congr 1 with A : 1
  congr 2 with c : 1
  by_cases hct : c = ⟨t, ht⟩
  · subst hct
    rw [Function.update_self, batchColVal_of_lt (Nat.lt_succ_self t), batchAuxColLaw_map_u]
  · have hiff : (c.val < t) ↔ (c.val < t + 1) := by
      have hne : c.val ≠ t := fun h => hct (Fin.ext h)
      omega
    rw [Function.update_of_ne hct]
    congr 1 with col
    simp [batchColVal, hiff]

/-! #### Computable word-level batch embedding and circuit synthesis -/

private structure BatchHopAux where
  modulus : ℕ
  secretDim : ℕ
  samples : ℕ
  batchSize : ℕ
  hopIdx : ℕ
  uCols : List (List ℕ)
  sCols : List (List ℕ)
  eCols : List (List ℕ)

private enc_structure encBatchHopAux : BatchHopAux where
  modulus : encNat,
  secretDim : encUnary,
  samples : encUnary,
  batchSize : encUnary,
  hopIdx : encUnary,
  uCols : (encList (encList encNat)),
  sCols : (encList (encList encNat)),
  eCols : (encList (encList encNat))

private def batchEmbedCell (aux : BatchHopAux) (row : List ℕ) (i c : ℕ) : ℕ :=
  if decide (c < aux.hopIdx) then
    (aux.uCols.getD c []).getD i 0 % aux.modulus
  else if c == aux.hopIdx then
    row.getD 0 0 % aux.modulus
  else
    let sCol := aux.sCols.getD c []
    let dot := ((List.range aux.secretDim).map fun j => row.getD (j + 1) 0 * sCol.getD j 0).sum
    (dot + (aux.eCols.getD c []).getD i 0) % aux.modulus

private def batchEmbedRows (aux : BatchHopAux) (rows : List (List ℕ)) : List (List ℕ) :=
  (List.range aux.samples).map fun i =>
    let row := rows.getD i []
    let bCol := (List.range aux.batchSize).map (batchEmbedCell aux row i)
    let aCol := (List.range aux.secretDim).map fun j => row.getD (j + 1) 0 % aux.modulus
    bCol ++ aCol

private def batchEmbedWord (aux : BatchHopAux) (word : List Bool) : List Bool :=
  PrimeLWE.encodeNatRows (batchEmbedRows aux (PrimeLWE.decodeZModRows aux.modulus word))

private def batchHopAuxOf {ℓ n k p : ℕ} (t : ℕ)
    (aux : Fin k → BatchAuxCol ℓ n p) : BatchHopAux where
  modulus := p
  secretDim := ℓ
  samples := n
  batchSize := k
  hopIdx := t
  uCols := List.ofFn fun c : Fin k => List.ofFn fun i : Fin n => ((aux c).u i).val
  sCols := List.ofFn fun c : Fin k => List.ofFn fun j : Fin ℓ => ((aux c).s j).val
  eCols := List.ofFn fun c : Fin k => List.ofFn fun i : Fin n => ((aux c).e i).val

private theorem batchEmbedWord_encMatrix {ℓ n k p : ℕ} [Fact (Nat.Prime p)] (t : ℕ)
    (aux : Fin k → BatchAuxCol ℓ n p)
    (P : Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p)) :
    batchEmbedWord (batchHopAuxOf t aux) (PrimeLWE.encMatrix n (ℓ + 1) p P) =
      PrimeLWE.encMatrix n (k + ℓ) p (embedSingleMatrix t aux P) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  dsimp only [batchEmbedWord, batchHopAuxOf]
  rw [PrimeLWE.decodeZModRows_encMatrix]
  refine PrimeLWE.encodeNatRows_eq_encMatrix _ _ (by simp [batchEmbedRows])
    (fun row hrow => ?_) (fun i j => ?_)
  · simp only [batchEmbedRows, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, -, rfl⟩ := hrow
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨c, -, rfl⟩ | ⟨j, -, rfl⟩
    · dsimp only [batchEmbedCell]
      split_ifs <;> exact Nat.mod_lt _ hp
    · exact Nat.mod_lt _ hp
  · simp only [batchEmbedRows, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · simp only [Fin.val_castAdd]
      rw [List.getElem?_append_left (by simp [c.isLt]), List.getElem?_map,
        List.getElem?_range c.isLt, Option.map_some, Option.getD_some,
        embedSingleMatrix, multiAugmentedMatrix_left, Matrix.of_apply]
      simp only [batchEmbedCell, decide_eq_true_eq, beq_iff_eq]
      by_cases h1 : c.val < t
      · simp [h1, List.getD_eq_getElem?_getD, c.isLt, i.isLt]
      · by_cases h2 : c.val = t
        · simp [h2, List.getD_eq_getElem?_getD, i.isLt]
        · simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_ofFn, c.isLt,
            i.isLt, ↓reduceDIte, Option.getD_some, ZMod.natCast_mod, Nat.cast_add,
            ZMod.natCast_zmod_val, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          congr 1
          rw [Nat.cast_list_sum, List.map_map, ← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun x hx₁ _ => ?_
          have hx : x < ℓ := by simpa using hx₁
          simp [List.getElem_ofFn, hx]
    · simp only [Fin.val_natAdd]
      rw [List.getElem?_append_right (by simp), List.getElem?_map,
        List.length_map, List.length_range, Nat.add_sub_cancel_left,
        List.getElem?_range c.isLt, Option.map_some, Option.getD_some,
        embedSingleMatrix, multiAugmentedMatrix_right, Matrix.of_apply]
      simp [i.isLt, c.isLt]

private theorem computableInPolyTime_batchEmbedFramed :
    ComputableInPolyTime
      (fun p : BatchHopAux × List Bool => delimit (batchEmbedWord p.1 (undelimit p.2)))
      (encProd encBatchHopAux encBits) encBits := by
  have hRows : ComputableInPolyTime
      (fun p : BatchHopAux × List Bool => PrimeLWE.decodeZModRows p.1.modulus (undelimit p.2))
      (encProd encBatchHopAux encBits) (encList (encList encNat)) :=
    PrimeLWE.computableInPolyTime_decodeZModRows
      (encBatchHopAux_modulus_polyTime (ComputableInPolyTime.fst encBatchHopAux encBits))
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encBatchHopAux encBits))
  have hOutRows : ComputableInPolyTime
      (fun p : BatchHopAux × List Bool =>
        batchEmbedRows p.1 (PrimeLWE.decodeZModRows p.1.modulus (undelimit p.2)))
      (encProd encBatchHopAux encBits) (encList (encList encNat)) := by
    unfold batchEmbedRows batchEmbedCell
    polytime
  exact ComputableInPolyTime.delimit.comp (PrimeLWE.computableInPolyTime_encodeNatRows hOutRows)

/-- Explicit polynomial upper bound on the input-length argument passed to the multi-secret
reduction circuit polynomial for dimensions `(ℓ, n, k, p)`. -/
@[expose] def batchOverheadArg (ℓ n k p : ℕ) : ℕ :=
  let tableBound := k * (2 * ((n + ℓ) * (2 * p.size + 1)) + 1)
  32 * (p.size + ℓ + n + k + tableBound + 1) +
    (2 * encMatrixMaxLen n (ℓ + 1) p + 1) +
    (2 * encMatrixMaxLen n (k + ℓ) p + 1)

private theorem length_encNatList_ofFn_le {k rows p : ℕ} [NeZero p]
    (f : Fin k → Fin rows → ZMod p) :
    (encList (encList encNat)
      (List.ofFn fun c : Fin k => List.ofFn fun i : Fin rows => (f c i).val)).length ≤
      k * (2 * (rows * (2 * p.size + 1)) + 1) := by
  refine length_encList_le_mul (encList encNat) (by simp) fun row hrow => ?_
  rw [List.mem_ofFn] at hrow
  obtain ⟨c, rfl⟩ := hrow
  refine length_encList_le_mul encNat (by simp) fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (ZMod.val_lt (f c i)).le

private theorem length_encBatchHopAux_le {ℓ n k p t : ℕ} [NeZero p] (ht : t < k)
    (aux : Fin k → BatchAuxCol ℓ n p) :
    (encBatchHopAux (batchHopAuxOf t aux)).length +
      (2 * encMatrixMaxLen n (ℓ + 1) p + 1) +
      (2 * encMatrixMaxLen n (k + ℓ) p + 1) ≤
      batchOverheadArg ℓ n k p := by
  let T := k * (2 * ((n + ℓ) * (2 * p.size + 1)) + 1)
  have hle {r : ℕ} (hr : r ≤ n + ℓ) (f : Fin k → Fin r → ZMod p) :
      (encList (encList encNat)
        (List.ofFn fun c : Fin k => List.ofFn fun i : Fin r => (f c i).val)).length ≤ T :=
    (length_encNatList_ofFn_le f).trans (by dsimp only [T]; gcongr)
  have hU := hle (Nat.le_add_right n ℓ) fun c i => (aux c).u i
  have hS := hle (Nat.le_add_left ℓ n) fun c j => (aux c).s j
  have hE := hle (Nat.le_add_right n ℓ) fun c i => (aux c).e i
  have hlen : (encBatchHopAux (batchHopAuxOf t aux)).length ≤
      32 * (p.size + ℓ + n + k + T + 1) := by
    simp only [encBatchHopAux_apply, encBatchHopAuxFields, length_encProd,
      Turing.MultiTapeTM.encNat_apply, ← Nat.size_eq_bits_len p,
      encUnary_apply, List.length_replicate, batchHopAuxOf]
    omega
  dsimp only [batchOverheadArg]
  omega

private theorem hybridMatrixLaw_enc_step {ℓ n k p t : ℕ} [Fact (Nat.Prime p)]
    (noise : PMF (ZMod p)) (ht : t < k) :
    (hybridMatrixLaw ℓ n k p noise t).map (PrimeLWE.encMatrix n (k + ℓ) p) =
      (batchAuxLaw ℓ n k p noise).bind (fun aux =>
        ((LWE.publicMatrixLaw ℓ n noise).map (PrimeLWE.encMatrix n (ℓ + 1) p)).map
          (batchEmbedWord (batchHopAuxOf t aux))) ∧
    (hybridMatrixLaw ℓ n k p noise (t + 1)).map (PrimeLWE.encMatrix n (k + ℓ) p) =
      (batchAuxLaw ℓ n k p noise).bind (fun aux =>
        ((PMF.uniformOfFintype (Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p))).map
          (PrimeLWE.encMatrix n (ℓ + 1) p)).map
          (batchEmbedWord (batchHopAuxOf t aux))) := by
  have hlift (μ : PMF (Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p))) :
      ((batchAuxLaw ℓ n k p noise).bind fun aux => μ.map (embedSingleMatrix t aux)).map
          (PrimeLWE.encMatrix n (k + ℓ) p) =
        (batchAuxLaw ℓ n k p noise).bind fun aux =>
          (μ.map (PrimeLWE.encMatrix n (ℓ + 1) p)).map
            (batchEmbedWord (batchHopAuxOf t aux)) := by
    rw [PMF.map_bind]
    congr 1 with aux : 1
    simp only [PMF.map_comp, Function.comp_def, ← batchEmbedWord_encMatrix]
  exact ⟨by rw [hybridMatrixLaw_eq_embed_real noise ht, hlift],
    by rw [hybridMatrixLaw_succ_eq_embed_uniform noise ht, hlift]⟩

/-- **Concrete `k`-secret batching reduction for primal LPN over `ZMod p`:**
there exists a universal monotone polynomially bounded circuit-size overhead schedule `redPoly`
such that for all parameters `(ℓ, n, k, p)` with `p` prime, any noise law `noise : PMF (ZMod p)`,
and any concrete circuit size `sizeBound` and advantage `ε`, single-secret primal LPN security at
width `encMatrixMaxLen n (ℓ + 1) p` and size `sizeBound + redPoly (batchOverheadArg ℓ n k p)`
implies `k`-secret matrix-secret LPN security at width `encMatrixMaxLen n (k + ℓ) p`, size
`sizeBound`, and advantage `k * ε`. -/
theorem circuitIndistinguishableAt_multiSecret :
    ∃ redPoly : ℕ → ℕ, PolynomiallyBounded redPoly ∧ Monotone redPoly ∧
      ∀ {ℓ n k p sizeBound : ℕ} [Fact (Nat.Prime p)] {ε : ℝ≥0} (noise : PMF (ZMod p)),
        CircuitIndistinguishableAt (encMatrixMaxLen n (ℓ + 1) p)
          (sizeBound + redPoly (batchOverheadArg ℓ n k p)) ε
          ((LWE.publicMatrixLaw ℓ n noise).map (PrimeLWE.encMatrix n (ℓ + 1) p))
          ((PMF.uniformOfFintype (Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p))).map
            (PrimeLWE.encMatrix n (ℓ + 1) p)) →
        CircuitIndistinguishableAt (encMatrixMaxLen n (k + ℓ) p) sizeBound (k * ε)
          ((multiSecretMatrixLaw ℓ n k p noise).map (PrimeLWE.encMatrix n (k + ℓ) p))
          ((PMF.uniformOfFintype (Matrix (Fin n) (Fin (k + ℓ)) (ZMod p))).map
            (PrimeLWE.encMatrix n (k + ℓ) p)) := by
  obtain ⟨redPoly, hpoly, hmono, hcirc⟩ :=
    exists_multiOutput_circuit_of_computableInPolyTime_aux computableInPolyTime_batchEmbedFramed
  refine ⟨redPoly, hpoly, hmono, fun {ℓ n k p sizeBound} _ {ε} noise hsingle => ?_⟩
  let w₁ := encMatrixMaxLen n (ℓ + 1) p
  let wk := encMatrixMaxLen n (k + ℓ) p
  let H (t : ℕ) : PMF (List Bool) :=
    (hybridMatrixLaw ℓ n k p noise t).map (PrimeLWE.encMatrix n (k + ℓ) p)
  rw [← congrArg (PMF.map (PrimeLWE.encMatrix n (k + ℓ) p)) (hybridMatrixLaw_zero ℓ n k p noise),
    ← congrArg (PMF.map (PrimeLWE.encMatrix n (k + ℓ) p)) (hybridMatrixLaw_end ℓ n k p noise)]
  refine CircuitIndistinguishableAt.hybrid_of_bind_reduction
    (w := wk) (sizeBound := sizeBound) (redSize := redPoly (batchOverheadArg ℓ n k p)) (ε := ε)
    H k (fun _ => w₁) (fun _ => batchAuxLaw ℓ n k p noise)
    (fun _ _ => (LWE.publicMatrixLaw ℓ n noise).map (PrimeLWE.encMatrix n (ℓ + 1) p))
    (fun _ _ => (PMF.uniformOfFintype _).map (PrimeLWE.encMatrix n (ℓ + 1) p))
    (fun t aux => batchEmbedWord (batchHopAuxOf t aux))
    (fun bs hbs => by
      obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      exact length_encMatrix_le M)
    (fun t ht => hybridMatrixLaw_enc_step noise ht)
    (fun t _ aux _ => by
      have hlen (μ : PMF (Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p))) :
          ∀ bs ∈ (μ.map (PrimeLWE.encMatrix n (ℓ + 1) p)).support,
            (batchEmbedWord (batchHopAuxOf t aux) bs).length ≤ wk := fun bs hbs => by
        obtain ⟨P, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        rw [batchEmbedWord_encMatrix]
        exact length_encMatrix_le _
      exact ⟨hlen _, hlen _⟩)
    (fun t ht aux _ => by
      obtain ⟨R, hRsize, hReval⟩ := hcirc (batchHopAuxOf t aux) (2 * w₁ + 1) (2 * wk + 1)
      refine ⟨R, hRsize.trans (hmono (length_encBatchHopAux_le ht aux)), ?_, ?_⟩
      all_goals
        intro bs hbs
        obtain ⟨P, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        rw [hReval, undelimit_ofFn_toFixedBitString (length_encMatrix_le P)]
        rfl)
    (fun _ _ _ _ => hsingle)

private theorem size_le_width_of_mem_support {ℓ n p : ℕ} [Fact (Nat.Prime p)] {w : ℕ}
    (hn : 1 ≤ n)
    (hsupp : ∀ bs ∈ ((PMF.uniformOfFintype (Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p))).map
      (PrimeLWE.encMatrix n (ℓ + 1) p)).support, bs.length ≤ w) :
    p.size ≤ w := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  let M : Matrix (Fin n) (Fin (ℓ + 1)) (ZMod p) := fun _ _ => ((p - 1 : ℕ) : ZMod p)
  have hle := hsupp _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨M, by simp, rfl⟩)
  have hrow0 : (PrimeLWE.encZMod p (M ⟨0, hn⟩ 0)).length ≤
      (PrimeLWE.encMatrix n (ℓ + 1) p M).length := by
    dsimp only [PrimeLWE.encMatrix, Function.Embedding.coeFn_mk]
    exact (length_le_encList_of_mem (PrimeLWE.encZMod p)
      (List.mem_ofFn.mpr ⟨0, rfl⟩)).trans
      (length_le_encList_of_mem (encList (PrimeLWE.encZMod p))
        (List.mem_ofFn.mpr ⟨⟨0, hn⟩, rfl⟩))
  have hsz : p.size ≤ (p - 1).size + 1 := by
    rw [Nat.size_le]
    have hlt := Nat.lt_size_self (p - 1)
    rw [pow_succ']
    omega
  have hzm : (PrimeLWE.encZMod p (M ⟨0, hn⟩ 0)).length = (p - 1).size + 1 := by
    dsimp only [PrimeLWE.encZMod, Function.Embedding.coeFn_mk, M]
    rw [length_encIntBin, ZMod.cast_eq_val, Int.natAbs_natCast,
      ZMod.val_natCast_of_lt (by omega : p - 1 < p)]
  omega

private theorem circuitIndistinguishableAt_switch_width {w₁ w₂ sizeBound : ℕ} {err : ℝ≥0}
    {X Y : PMF (List Bool)}
    (hX : ∀ bs ∈ X.support, bs.length ≤ w₂) (hY : ∀ bs ∈ Y.support, bs.length ≤ w₂)
    (h : CircuitIndistinguishableAt w₁ (sizeBound + 2) err X Y) :
    CircuitIndistinguishableAt w₂ sizeBound err X Y := by
  rcases le_total w₁ w₂ with hle | hle
  · exact h.of_width_le hle
  · exact (h.mono (Nat.le_add_right sizeBound 2) le_rfl).of_width_ge hle hX hY

private theorem multiRealEnsemble_n_zero {ℓ n k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : (κ : ℕ) → PMF (ZMod (p κ))) {κ : ℕ} (hn : n κ = 0) :
    multiRealEnsemble ℓ n k p noise κ = PMF.pure [] := by
  dsimp only [multiRealEnsemble]
  have hfun : (PrimeLWE.encMatrix (n κ) (k κ + ℓ κ) (p κ) : _ → List Bool) =
      Function.const _ [] := by
    funext M
    simp [PrimeLWE.encMatrix, hn]
  rw [hfun, PMF.map_const]

private theorem multiUniformEnsemble_n_zero {ℓ n k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    {κ : ℕ} (hn : n κ = 0) :
    multiUniformEnsemble ℓ n k p κ = PMF.pure [] := by
  dsimp only [multiUniformEnsemble]
  have hfun : (PrimeLWE.encMatrix (n κ) (k κ + ℓ κ) (p κ) : _ → List Bool) =
      Function.const _ [] := by
    funext M
    simp [PrimeLWE.encMatrix, hn]
  rw [hfun, PMF.map_const]

private theorem multiSecret_polyBounds {p ℓ n k w₁ redPoly : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (hℓ : PolynomiallyBounded ℓ) (hn : PolynomiallyBounded n) (hk : PolynomiallyBounded k)
    (hw₁ : PolynomiallyBounded w₁) (hredPoly : PolynomiallyBounded redPoly)
    (hredMono : Monotone redPoly)
    (hYlen : ∀ κ, ∀ bs ∈ (PrimeLWE.uniformEnsemble ℓ n p κ).support, bs.length ≤ w₁ κ) :
    PolynomiallyBounded (fun κ => if n κ = 0 then 0 else encMatrixMaxLen (n κ) (k κ + ℓ κ) (p κ)) ∧
    PolynomiallyBounded (fun κ =>
      if n κ = 0 then 0 else redPoly (batchOverheadArg (ℓ κ) (n κ) (k κ) (p κ)) + 2) := by
  have hpsize (κ : ℕ) (hpos : 1 ≤ n κ) : (p κ).size ≤ w₁ κ :=
    size_le_width_of_mem_support hpos (hYlen κ)
  refine ⟨PolynomiallyBounded.mono_of_le
      (by fun_prop : PolynomiallyBounded fun κ =>
        n κ * (2 * ((k κ + ℓ κ) * (2 * (w₁ κ + 1) + 1)) + 1)) fun κ => ?_,
    PolynomiallyBounded.mono_of_le
      (PolynomiallyBounded.add
        (hredPoly.comp (by fun_prop : PolynomiallyBounded fun κ =>
          32 * (w₁ κ + ℓ κ + n κ + k κ +
            k κ * (2 * ((n κ + ℓ κ) * (2 * w₁ κ + 1)) + 1) + 1) +
            (2 * (n κ * (2 * ((ℓ κ + 1) * (2 * (w₁ κ + 1) + 1)) + 1)) + 1) +
            (2 * (n κ * (2 * ((k κ + ℓ κ) * (2 * (w₁ κ + 1) + 1)) + 1)) + 1)))
        (PolynomiallyBounded.const 2)) fun κ => ?_⟩
  · split_ifs with h0
    · exact Nat.zero_le _
    · have hp := hpsize κ (Nat.pos_of_ne_zero h0)
      dsimp only [encMatrixMaxLen]
      gcongr
  · split_ifs with h0
    · exact Nat.zero_le _
    · have hp := hpsize κ (Nat.pos_of_ne_zero h0)
      refine Nat.add_le_add_right (hredMono ?_) 2
      dsimp only [batchOverheadArg, encMatrixMaxLen]
      gcongr

private theorem multiSecret_support_le {ℓ n k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : (κ : ℕ) → PMF (ZMod (p κ))) (κ : ℕ) :
    (∀ bs ∈ (multiRealEnsemble ℓ n k p noise κ).support,
      bs.length ≤ if n κ = 0 then 0 else encMatrixMaxLen (n κ) (k κ + ℓ κ) (p κ)) ∧
    (∀ bs ∈ (multiUniformEnsemble ℓ n k p κ).support,
      bs.length ≤ if n κ = 0 then 0 else encMatrixMaxLen (n κ) (k κ + ℓ κ) (p κ)) := by
  refine ⟨fun bs hbs => ?_, fun bs hbs => ?_⟩
  · split_ifs with h0
    · rw [multiRealEnsemble_n_zero _ h0] at hbs
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hbs
      simp [hbs]
    · obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      exact length_encMatrix_le M
  · split_ifs with h0
    · rw [multiUniformEnsemble_n_zero h0] at hbs
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hbs
      simp [hbs]
    · obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      exact length_encMatrix_le M

/-- **Sub-exponential `k`-secret batching reduction for `SubExpFieldLPNWithRate`:**
for every polynomially bounded batch-size schedule `k : ℕ → ℕ`, sub-exponential single-secret
primal LPN over `ZMod (p κ)` implies sub-exponential `k`-secret matrix-secret LPN
`[A * S + E | A]` vs `[U | A]` (losing only `d ↦ d + 1` in the reciprocal sub-exponential
exponent). -/
theorem SubExpFieldLPNWithRate.multiSecret {p ℓ n k : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    {r : ℕ → ℝ≥0} {hr : ∀ κ, r κ ≤ 1}
    (hLPN : SubExpFieldLPNWithRate p ℓ n r hr) (hk : PolynomiallyBounded k) :
    ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
      SubExpCircuitIndistinguishable w
        (multiRealEnsemble ℓ n k p fun κ => bernoulliFieldNoise (p κ) (r κ) (hr κ))
        (multiUniformEnsemble ℓ n k p) := by
  obtain ⟨hℓ, hn, w₁, hw₁, d, hsec⟩ := hLPN
  obtain ⟨redPoly, hredPoly, hredMono, hbatch⟩ := circuitIndistinguishableAt_multiSecret
  let effW (κ : ℕ) : ℕ := if n κ = 0 then 0 else encMatrixMaxLen (n κ) (k κ + ℓ κ) (p κ)
  let overhead (κ : ℕ) : ℕ :=
    if n κ = 0 then 0 else redPoly (batchOverheadArg (ℓ κ) (n κ) (k κ) (p κ)) + 2
  obtain ⟨heffWPoly, hoverPoly⟩ :=
    multiSecret_polyBounds hℓ hn hk hw₁ hredPoly hredMono hsec.2.2.1
  let noise (κ : ℕ) : PMF (ZMod (p κ)) := bernoulliFieldNoise (p κ) (r κ) (hr κ)
  refine ⟨effW, heffWPoly, d + 1, subExp_of_concrete_poly_reduction
    (overhead := overhead) (loss := k) (invScale := fun _ => 0) (sampPoly := fun _ => 0)
    hsec
    (fun κ => (multiSecret_support_le noise κ).1)
    (fun κ => (multiSecret_support_le noise κ).2)
    hoverPoly hk (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 0)
    (Filter.Eventually.of_forall fun κ sizeBound err hind => ?_)⟩
  by_cases h0 : n κ = 0
  · rw [multiRealEnsemble_n_zero _ h0, multiUniformEnsemble_n_zero h0]
    exact CircuitIndistinguishableAt.refl (by simp)
  · have hsingle := circuitIndistinguishableAt_switch_width
      (length_of_mem_support_realEnsemble_le _ κ) (length_of_mem_support_uniformEnsemble_le κ)
      (by simpa only [overhead, h0, ↓reduceIte, ← add_assoc] using hind)
    simpa only [effW, h0, ↓reduceIte, multiRealEnsemble, multiUniformEnsemble,
      Nat.cast_zero, zero_mul, zero_div, add_zero] using
      hbatch (noise κ) hsingle

/-- **Sub-exponential `k`-secret batching reduction for `SubExpFieldLPN`:**
for every polynomially bounded batch-size schedule `k : ℕ → ℕ`, `SubExpFieldLPN p ℓ n δ` implies
sub-exponential `k`-secret matrix-secret LPN over `ZMod (p κ)` at sparse rate `(ℓ κ) ^ (-δ)`. -/
theorem SubExpFieldLPN.multiSecret {p ℓ n k : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))] {δ : ℝ}
    (hLPN : SubExpFieldLPN p ℓ n δ) (hk : PolynomiallyBounded k) :
    ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
      SubExpCircuitIndistinguishable w
        (multiRealEnsemble ℓ n k p fun κ =>
          bernoulliFieldNoise (p κ) (lpnRate (ℓ κ) δ) (lpnRate_le_one (ℓ κ) hLPN.1.le))
        (multiUniformEnsemble ℓ n k p) :=
  hLPN.toWithRate.multiSecret hk

end Cslib.Crypto.FieldLPN
