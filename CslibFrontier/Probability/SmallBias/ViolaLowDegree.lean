/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.SmallBias.Powering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viola (2009): The Sum of `d` Small-Bias Distributions Fools Degree-`d` Polynomials

Formalizes Emanuele Viola's theorem [Viola2009, §1.1, Theorem 2] (author manuscript dated April 15,
2009; journal version *Computational Complexity* 18(2), 209–217, 2009; preliminary version IEEE
CCC 2008): the coordinatewise XOR (`+` on `ι → Bool`) of `d` independent `ε`-biased distributions
(`0 ≤ ε`) fools the `{±1}` sign character `x ↦ signVal (bitEquiv (p x))` of every polynomial
`p ∈ lowDegree (ZMod 2) ι d` within `16 · ε ^ (1 / 2 ^ (d - 1))` (and its `{0, 1}` output
`x ↦ bitVal ℝ (bitEquiv (p x))` within `8 · ε ^ (1 / 2 ^ (d - 1))`).

The proof follows [Viola2009, §2] by induction on `d`:
* Base cases `d = 0` (constant polynomials, error `0`) and `d = 1` (affine characters, error `≤ ε`).
* Small uniform bias (`|𝔼_u (-1)^{p(u)}| < 4 r`, [Viola2009, §2, Lemma 3]): Cauchy–Schwarz passes
  to the autocorrelation of `Z` against `Y`, directional differentiation
  (`Cslib.BitString.add_comp_add_mem_lowDegree`) reduces the degree to `d`, and Plancherel +
  Parseval bound the uniform autocorrelation by `μ² + ε²`.
* Large uniform bias (`4 r ≤ |𝔼_u (-1)^{p(u)}|`, [Viola2009, §2, Lemma 4]): random shift
  `p(x) + p(x + u)` lowers the degree to `d` and bounds `|α μ - μ²| ≤ 16 r²`.

Instantiating each component with the Alon–Goldreich–Håstad–Peralta powering space
`Cslib.BitString.powering` [AlonGoldreichHastadPeralta1992, §5, Construction 3] gives the algebraic
generator `Cslib.BitString.violaGen` of seed length `O(d log n + d 2 ^ (d - 1) log(1 / δ))`
[Viola2009, §1.1].

## Main definitions

* `Cslib.BitString.xorDist`: coordinatewise XOR-convolution of `d` independent distributions on
  `ι → Bool` (with interface lemmas `xorDist_zero`, `xorDist_succ`, and
  `map_sum_uniformOfFintype_eq_xorDist`).
* `Cslib.BitString.violaSmallBiasExp`: powering half-seed parameter
  `O(log n + 2 ^ (d - 1) log(1 / δ))` giving total seed length `2 * d * violaSmallBiasExp n d δ`.
* `Cslib.BitString.violaGen`: algebraic powering-backed generator mapping `2 * d * m` seed bits
  to `n` output bits given an additive field encoding `bits : F ≃+ BitString m`.

## Main results

* `Cslib.BitString.viola_xor_fools_signVal`, `Cslib.BitString.viola_xor_fools_lowDegree`:
  [Viola2009, §1.1, Theorem 2] — XORing `d` independent `ε`-biased distributions (`0 ≤ ε`) fools
  every `p ∈ lowDegree (ZMod 2) ι d` within `16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))` (`signVal`) and
  `8 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))` (`bitVal`).
* `Cslib.BitString.violaGen_fools_signVal`, `Cslib.BitString.violaGen_fools_lowDegree`:
  fooling bounds for the concrete algebraic generator `violaGen` parametrized by
  `bits : F ≃+ BitString m`.
* `Cslib.BitString.exists_violaPRG_fools_lowDegree`: existential corollary witnessing a field of
  size `2 ^ violaSmallBiasExp n d δ` (matching `CslibFrontier.Probability.SmallBias.Powering`, this
  is a statement about distributions; efficient evaluation requires explicit arithmetic in `F`, not
  certified here).

## References

* [E. Viola, *The Sum of `d` Small-Bias Generators Fools Polynomials of Degree `d`*, Computational
  Complexity 18(2), 209–217, 2009][Viola2009]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
-/

public section

namespace Cslib.BitString

open Cslib.Probability
open Finset
open scoped BigOperators

/-! ### 1. XOR-convolution of distributions -/

section XorDist

variable {ι : Type*}

/-- The coordinatewise XOR (`+`) of `d` independent distributions on `ι → Bool`.
For `d = 0`, returns the point mass at `0`. -/
noncomputable def xorDist : ∀ {d : ℕ}, (Fin d → PMF (ι → Bool)) → PMF (ι → Bool)
  | 0, _ => PMF.pure 0
  | _ + 1, X => (X 0).bind fun x => (xorDist fun i => X i.succ).map (x + ·)

@[simp]
theorem xorDist_zero (X : Fin 0 → PMF (ι → Bool)) : xorDist X = PMF.pure 0 := by rfl

theorem xorDist_succ {d : ℕ} (X : Fin (d + 1) → PMF (ι → Bool)) :
    xorDist X = (X 0).bind fun x => (xorDist fun i => X i.succ).map (x + ·) := by rfl

private theorem uniformOfFintype_fin_succ {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (d : ℕ) :
    PMF.uniformOfFintype (Fin (d + 1) → Seed) =
      (PMF.uniformOfFintype Seed).bind fun s₀ =>
        (PMF.uniformOfFintype (Fin d → Seed)).map (Fin.cons s₀) := by
  rw [Probability.PMF.uniformOfFintype_bind_map]
  exact (PMF.uniformOfFintype_map_equiv (Fin.consEquiv fun _ : Fin (d + 1) => Seed)).symm

/-- Pushing the uniform seed product `Fin d → Seed` through a sum of generators `∑ j, g j (s j)`
yields the XOR-convolution `xorDist` of the individual pushforward distributions. -/
theorem map_sum_uniformOfFintype_eq_xorDist {Seed : Type*} [Fintype Seed] [Nonempty Seed] :
    ∀ {d : ℕ} (g : Fin d → Seed → ι → Bool),
      (PMF.uniformOfFintype (Fin d → Seed)).map (fun s => ∑ j, g j (s j)) =
        xorDist fun j => (PMF.uniformOfFintype Seed).map (g j)
  | 0, _ => by
    ext x
    rw [PMF.map_apply, xorDist_zero, PMF.pure_apply, tsum_fintype]
    simp only [Finset.univ_unique, Fin.sum_univ_zero, PMF.uniformOfFintype_apply, Fintype.card_pi]
    split_ifs with hx <;> simp [hx]
  | d + 1, g => by
    have ih := map_sum_uniformOfFintype_eq_xorDist (d := d) (fun i => g i.succ)
    rw [uniformOfFintype_fin_succ d, PMF.map_bind, xorDist_succ, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype Seed).bind ·) ?_
    ext s₀ w
    dsimp only [Function.comp_apply]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    have hfun : (fun s => ∑ j, g j (s j)) ∘ Fin.cons s₀ =
        (g 0 s₀ + ·) ∘ (fun s => ∑ j : Fin d, g j.succ (s j)) := by
      funext t
      dsimp only [Function.comp_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hfun]

end XorDist

/-! ### 2. Sign character helpers and base cases (`d = 0, 1`) -/

section ViolaProof

variable {ι : Type*}

private theorem signVal_bitEquiv_add (a b : ZMod 2) :
    signVal (bitEquiv (a + b)) = signVal (bitEquiv a) * signVal (bitEquiv b) := by
  rw [map_add, Bool.add_eq_xor, signVal_xor]

private theorem signVal_bitEquiv_sq (a : ZMod 2) : signVal (bitEquiv a) ^ 2 = 1 := by
  rw [sq, signVal_mul_self]

private theorem zmod2_lowDegree_zero_const {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι 0) : ∃ c : ZMod 2, ∀ x, p x = c := by
  refine Submodule.span_induction ?_ ⟨0, fun _ => rfl⟩ ?_ ?_ hp
  · rintro _ ⟨S, hS, rfl⟩
    obtain rfl : S = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hS)
    exact ⟨1, fun x => by simp [monomial]⟩
  · rintro f g _ _ ⟨cf, hf⟩ ⟨cg, hg⟩
    exact ⟨cf + cg, fun x => by simp [hf x, hg x]⟩
  · rintro c f _ ⟨cf, hf⟩
    exact ⟨c * cf, fun x => by simp [hf x]⟩

private theorem signVal_zmod2_degOne_eq {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι 1) :
    ∃ (c : ℝ) (S : Finset ι),
      (c = 1 ∨ c = -1) ∧ ∀ x, signVal (bitEquiv (p x)) = c * chi ℝ S x := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨S, hS, rfl⟩
    have hS' : #S ≤ 1 := hS
    rcases (by omega : #S = 0 ∨ #S = 1) with h0 | h1
    · obtain rfl : S = ∅ := card_eq_zero.1 h0
      exact ⟨-1, ∅, Or.inr rfl, fun x => by simp [monomial, bitEquiv]⟩
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      refine ⟨1, {i}, Or.inl rfl, fun x => ?_⟩
      rw [monomial_singleton, chi_singleton]
      cases hx : x i <;> simp [hx, bitEquiv]
  · exact ⟨1, ∅, Or.inl rfl, fun x => by simp [bitEquiv]⟩
  · rintro f g _ _ ⟨cf, Sf, hcf, hf⟩ ⟨cg, Sg, hcg, hg⟩
    refine ⟨cf * cg, symmDiff Sf Sg, ?_, fun x => ?_⟩
    · rcases hcf with rfl | rfl <;> rcases hcg with rfl | rfl <;> simp
    · rw [Pi.add_apply, signVal_bitEquiv_add, hf x, hg x, ← chi_mul_chi]; ring
  · rintro c f _ ⟨cf, Sf, hcf, hf⟩
    have hc : c = 0 ∨ c = 1 := by
      cases h : bitEquiv c
      · exact Or.inl (bitEquiv.injective h)
      · exact Or.inr (bitEquiv.injective h)
    rcases hc with rfl | rfl
    · exact ⟨1, ∅, Or.inl rfl, fun x => by simp [bitEquiv]⟩
    · exact ⟨cf, Sf, hcf, fun x => by simpa using hf x⟩

private theorem viola_base_zero [Fintype ι] [DecidableEq ι] {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι 0) (X : Fin 0 → PMF (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε) :
    Fools (xorDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ (0 - 1))) (fun x => signVal (bitEquiv (p x))) := by
  obtain ⟨c, hc⟩ := zmod2_lowDegree_zero_const hp
  rw [Fools]
  have hpure : ∑ x : ι → Bool, (xorDist X x).toReal * signVal (bitEquiv (p x)) =
      signVal (bitEquiv c) := by
    simp_rw [xorDist_zero, hc, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
  have hexp : (𝔼 u : ι → Bool, signVal (bitEquiv (p u))) = signVal (bitEquiv c) := by
    simp [hc]
  rw [hpure, hexp, sub_self, abs_zero]
  positivity

private theorem viola_base_one [Fintype ι] [DecidableEq ι] {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι 1) {X : Fin 1 → PMF (ι → Bool)} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hX : IsSmallBias ε (X 0)) :
    Fools (xorDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ (1 - 1))) (fun x => signVal (bitEquiv (p x))) := by
  have hdx : xorDist X = X 0 := by
    have hmap (z : ι → Bool) : (PMF.pure (0 : ι → Bool)).map (z + ·) = PMF.pure z := by
      change (PMF.pure (0 : ι → Bool)).bind (PMF.pure ∘ (z + ·)) = PMF.pure z
      rw [PMF.pure_bind]; simp
    simp_rw [xorDist_succ, xorDist_zero, hmap, PMF.bind_pure]
  obtain ⟨c, S, hc, hsign⟩ := signVal_zmod2_degOne_eq hp
  have habs_c : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hbias : ∑ x : ι → Bool, (xorDist X x).toReal * signVal (bitEquiv (p x)) =
      c * bias (X 0) S := by
    rw [hdx, bias, Finset.mul_sum]
    exact sum_congr rfl fun x _ => by rw [hsign x]; ring
  have hexp : (𝔼 u : ι → Bool, signVal (bitEquiv (p u))) = c * 𝔼 u : ι → Bool, chi ℝ S u := by
    simp_rw [hsign, ← mul_expect]
  rw [Fools, hbias, hexp, ← mul_sub, abs_mul, habs_c, one_mul]
  have hdiff : |bias (X 0) S - 𝔼 u : ι → Bool, chi ℝ S u| ≤ ε := by
    by_cases hS : S = ∅
    · subst hS; simp [bias_empty, hε0]
    · rw [expect_chi, ite_eq_right hS, sub_zero]
      exact hX S (ne_empty_iff_nonempty.1 hS)
  refine hdiff.trans ?_
  simp only [Nat.sub_self, pow_zero, Real.rpow_one]
  linarith

/-! ### 3. Inductive step: Viola (2009, §2, Lemmas 3 and 4) -/

private theorem bind_fools_prev [Fintype ι] [DecidableEq ι] {d : ℕ} {Z Y : PMF (ι → Bool)} {η : ℝ}
    (hY : ∀ q ∈ lowDegree (ZMod 2) ι d, Fools Y η (fun x => signVal (bitEquiv (q x))))
    {q : (ι → Bool) → ZMod 2} (hq : q ∈ lowDegree (ZMod 2) ι d) :
    Fools (Z.bind fun z => Y.map (z + ·)) η (fun x => signVal (bitEquiv (q x))) := by
  rw [Fools]
  have hsum : ∑ x : ι → Bool, ((Z.bind fun z => Y.map (z + ·)) x).toReal *
        signVal (bitEquiv (q x)) =
      ∑ z : ι → Bool, (Z z).toReal *
        ∑ y : ι → Bool, (Y y).toReal * signVal (bitEquiv (q (z + y))) := by
    rw [Probability.PMF.sum_bind_mul]
    exact sum_congr rfl fun z _ => by rw [Probability.PMF.sum_map_mul]
  have h1 : (𝔼 u : ι → Bool, signVal (bitEquiv (q u))) =
      ∑ z : ι → Bool, (Z z).toReal * 𝔼 u : ι → Bool, signVal (bitEquiv (q u)) := by
    rw [← sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [hsum, h1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hbound : ∑ z : ι → Bool,
      |(Z z).toReal * (∑ y : ι → Bool, (Y y).toReal * signVal (bitEquiv (q (z + y)))) -
        (Z z).toReal * 𝔼 u : ι → Bool, signVal (bitEquiv (q u))| ≤
      ∑ z : ι → Bool, (Z z).toReal * η := by
    refine sum_le_sum fun z _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hq_shift : (fun y => q (z + y)) = fun y => q (y + z) := funext fun y => by rw [add_comm]
    have hexp_shift : (𝔼 u : ι → Bool, signVal (bitEquiv (q (z + u)))) =
        𝔼 u : ι → Bool, signVal (bitEquiv (q u)) :=
      Fintype.expect_equiv (Equiv.addLeft z) _ _ fun _ => rfl
    rw [← hexp_shift]
    exact hY (fun y => q (z + y)) (hq_shift ▸ comp_add_mem_lowDegree z hq)
  exact hbound.trans_eq (by rw [← sum_mul, Probability.PMF.sum_toReal, one_mul])

/-- Equation (1) of [Viola2009, §2, Lemma 3]: Cauchy–Schwarz bounds the squared expectation of `f`
under `Z + Y` by the expected autocorrelation of `f` under independent copies `Z₁, Z₂` of `Z`. -/
private theorem sq_expect_conv_le_autocorr [Fintype ι] [DecidableEq ι]
    (Z Y : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    (∑ x : ι → Bool, ((Z.bind fun z => Y.map (z + ·)) x).toReal * f x) ^ 2 ≤
      ∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
        ∑ y : ι → Bool, (Y y).toReal * (f (z₁ + y) * f (z₂ + y)) := by
  have hα : ∑ x : ι → Bool, ((Z.bind fun z => Y.map (z + ·)) x).toReal * f x =
      ∑ y : ι → Bool, (Y y).toReal * ∑ z : ι → Bool, (Z z).toReal * f (z + y) := by
    rw [Probability.PMF.sum_bind_mul]
    simp_rw [Probability.PMF.sum_map_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun y : ι → Bool => Real.sqrt (Y y).toReal)
    (fun y : ι → Bool => Real.sqrt (Y y).toReal * ∑ z : ι → Bool, (Z z).toReal * f (z + y))
  have hcs1 : ∑ y : ι → Bool, Real.sqrt (Y y).toReal ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, Probability.PMF.sum_toReal]
  have hcs2 : ∑ y : ι → Bool, Real.sqrt (Y y).toReal *
      (Real.sqrt (Y y).toReal * ∑ z : ι → Bool, (Z z).toReal * f (z + y)) =
      ∑ x : ι → Bool, ((Z.bind fun z => Y.map (z + ·)) x).toReal * f x := by
    rw [hα]
    exact sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hcs3 : ∑ y : ι → Bool,
      (Real.sqrt (Y y).toReal * ∑ z : ι → Bool, (Z z).toReal * f (z + y)) ^ 2 =
      ∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
        ∑ y : ι → Bool, (Y y).toReal * (f (z₁ + y) * f (z₂ + y)) := by
    have hl (y : ι → Bool) :
        (Real.sqrt (Y y).toReal * ∑ z : ι → Bool, (Z z).toReal * f (z + y)) ^ 2 =
        ∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
          ((Y y).toReal * (f (z₁ + y) * f (z₂ + y))) := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq, sum_mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun z₁ _ => ?_
      simp_rw [Finset.mul_sum]
      exact sum_congr rfl fun z₂ _ => by ring
    simp_rw [hl]
    rw [sum_comm]
    refine sum_congr rfl fun z₁ _ => ?_
    simp_rw [← mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun z₂ _ => by simp_rw [← mul_sum]
  rwa [hcs2, hcs1, one_mul, hcs3] at hcs

/-- Equation (2) of [Viola2009, §2, Lemma 3]: for fixed `z₁, z₂`, `y ↦ p(z₁ + y) + p(z₂ + y)` has
degree at most `d`, so `Y` fools its sign within `η`. -/
private theorem autocorr_le_uniform_add [Fintype ι] [DecidableEq ι] {d : ℕ}
    {Y : PMF (ι → Bool)} {η : ℝ}
    (hY : ∀ q ∈ lowDegree (ZMod 2) ι d, Fools Y η (fun x => signVal (bitEquiv (q x))))
    {p : (ι → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) ι (d + 1)) (z₁ z₂ : ι → Bool) :
    ∑ y : ι → Bool, (Y y).toReal *
        (signVal (bitEquiv (p (z₁ + y))) * signVal (bitEquiv (p (z₂ + y)))) ≤
      (𝔼 u : ι → Bool, signVal (bitEquiv (p (z₁ + u))) * signVal (bitEquiv (p (z₂ + u)))) + η := by
  let q : (ι → Bool) → ZMod 2 := fun w => p w + p (w + (z₁ + z₂))
  have hq : q ∈ lowDegree (ZMod 2) ι d :=
    Nat.add_sub_cancel d 1 ▸ add_comp_add_mem_lowDegree (z₁ + z₂) hp
  have hq_shift : (fun y => q (y + z₂)) ∈ lowDegree (ZMod 2) ι d :=
    comp_add_mem_lowDegree z₂ hq
  have hpt (w : ι → Bool) : signVal (bitEquiv (q (w + z₂))) =
      signVal (bitEquiv (p (z₁ + w))) * signVal (bitEquiv (p (z₂ + w))) := by
    have hid : w + z₂ + (z₁ + z₂) = z₁ + w := by
      have hz2 : z₂ + z₂ = 0 := funext fun i => by
        rw [Pi.add_apply, Pi.zero_apply]; cases z₂ i <;> decide
      calc w + z₂ + (z₁ + z₂) = w + (z₂ + z₂) + z₁ := by abel
        _ = z₁ + w := by rw [hz2, add_zero, add_comm]
    dsimp only [q]
    rw [signVal_bitEquiv_add, hid, add_comm w z₂, mul_comm]
  have hbd := (abs_le.1 (hY (fun y => q (y + z₂)) hq_shift)).2
  have hsum : ∑ y : ι → Bool, (Y y).toReal * signVal (bitEquiv (q (y + z₂))) =
      ∑ y : ι → Bool, (Y y).toReal *
        (signVal (bitEquiv (p (z₁ + y))) * signVal (bitEquiv (p (z₂ + y)))) :=
    sum_congr rfl fun y _ => by rw [hpt y]
  have hexp : (𝔼 u : ι → Bool, signVal (bitEquiv (q (u + z₂)))) =
      𝔼 u : ι → Bool, signVal (bitEquiv (p (z₁ + u))) * signVal (bitEquiv (p (z₂ + u))) :=
    Finset.expect_congr rfl fun u _ => hpt u
  linarith

/-- Fourier expansion in Equation (3) of [Viola2009, §2, Lemma 3]: averaging the uniform
autocorrelation of `f` over two independent draws of `Z` equals `∑_S f̂(S)² · bias(Z, S)²`. -/
private theorem expect_autocorr_eq_fourier_bias_sq [Fintype ι] [DecidableEq ι]
    (Z : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    ∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
        (𝔼 u : ι → Bool, f (z₁ + u) * f (z₂ + u)) =
      ∑ S : Finset ι, fourierCoeff f S ^ 2 * bias Z S ^ 2 := by
  have hplanch (z₁ z₂ : ι → Bool) :
      (𝔼 u : ι → Bool, f (z₁ + u) * f (z₂ + u)) =
        ∑ S : Finset ι, fourierCoeff f S ^ 2 * (chi ℝ S z₁ * chi ℝ S z₂) := by
    have hadd : (fun u => f (z₁ + u) * f (z₂ + u)) = fun u => f (u + z₁) * f (u + z₂) :=
      funext fun u => by rw [add_comm z₁ u, add_comm z₂ u]
    rw [congrArg (Finset.univ.expect ·) hadd, expect_mul_eq_sum_fourierCoeff_mul]
    exact sum_congr rfl fun S _ => by rw [fourierCoeff_comp_add, fourierCoeff_comp_add]; ring
  have hinner (z₁ : ι → Bool) :
      ∑ z₂ : ι → Bool, (Z z₂).toReal *
        ∑ S : Finset ι, fourierCoeff f S ^ 2 * (chi ℝ S z₁ * chi ℝ S z₂) =
      ∑ S : Finset ι, fourierCoeff f S ^ 2 * chi ℝ S z₁ * bias Z S := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [bias, Finset.mul_sum]
    exact sum_congr rfl fun z₂ _ => by ring
  simp_rw [hplanch, hinner, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  calc ∑ z₁ : ι → Bool, (Z z₁).toReal * (fourierCoeff f S ^ 2 * chi ℝ S z₁ * bias Z S)
      = (fourierCoeff f S ^ 2 * bias Z S) * ∑ z₁ : ι → Bool, (Z z₁).toReal * chi ℝ S z₁ := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun z₁ _ => by ring
    _ = fourierCoeff f S ^ 2 * bias Z S ^ 2 := by rw [← bias]; ring

/-- Parseval tail bound in Equation (3) of [Viola2009, §2, Lemma 3]: for any `{±1}`-valued `f` and
`ε`-biased `Z`, `∑_S f̂(S)² · bias(Z, S)² ≤ (𝔼 f)² + ε²`. -/
private theorem sum_fourierCoeff_sq_mul_bias_sq_le [Fintype ι] [DecidableEq ι]
    {Z : PMF (ι → Bool)} {ε : ℝ} (hZ : IsSmallBias ε Z) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ^ 2 = 1) :
    ∑ S : Finset ι, fourierCoeff f S ^ 2 * bias Z S ^ 2 ≤ (𝔼 u : ι → Bool, f u) ^ 2 + ε ^ 2 := by
  rw [← Finset.add_sum_erase univ (fun S => fourierCoeff f S ^ 2 * bias Z S ^ 2) (mem_univ ∅)]
  have h0 : fourierCoeff f ∅ ^ 2 * bias Z ∅ ^ 2 = (𝔼 u : ι → Bool, f u) ^ 2 := by
    rw [bias_empty, one_pow, mul_one, fourierCoeff_empty]
  have htail : ∑ S ∈ univ.erase ∅, fourierCoeff f S ^ 2 * bias Z S ^ 2 ≤ ε ^ 2 := by
    have hterm : ∑ S ∈ univ.erase ∅, fourierCoeff f S ^ 2 * bias Z S ^ 2 ≤
        ∑ S ∈ univ.erase ∅, fourierCoeff f S ^ 2 * ε ^ 2 := by
      refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsb := abs_le.1 (hZ S (ne_empty_iff_nonempty.1 (mem_erase.1 hS).1))
      exact sq_le_sq' (by linarith [hsb.1, abs_nonneg (bias Z S)]) hsb.2
    refine hterm.trans ?_
    rw [← sum_mul]
    have hsum_sq : ∑ S ∈ univ.erase ∅, fourierCoeff f S ^ 2 ≤ 1 := by
      refine (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ?_
      rw [← expect_sq_eq_sum_fourierCoeff_sq]
      simp [hf]
    exact mul_le_of_le_one_left (sq_nonneg ε) hsum_sq
  linarith

/-- Squared autocorrelation bound combining Equations (1)–(3) of [Viola2009, §2, Lemma 3]. -/
private theorem viola_sq_autocorrelation [Fintype ι] [DecidableEq ι] {d : ℕ}
    {Z Y : PMF (ι → Bool)} {ε η : ℝ} (hZ : IsSmallBias ε Z)
    (hY : ∀ q ∈ lowDegree (ZMod 2) ι d, Fools Y η (fun x => signVal (bitEquiv (q x))))
    {p : (ι → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) ι (d + 1)) :
    (∑ x : ι → Bool, ((Z.bind fun z => Y.map (z + ·)) x).toReal * signVal (bitEquiv (p x))) ^ 2 ≤
      (𝔼 u : ι → Bool, signVal (bitEquiv (p u))) ^ 2 + ε ^ 2 + η := by
  let f : (ι → Bool) → ℝ := fun x => signVal (bitEquiv (p x))
  have hcs := sq_expect_conv_le_autocorr Z Y f
  have h1 : ∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
        ∑ y : ι → Bool, (Y y).toReal * (f (z₁ + y) * f (z₂ + y)) ≤
      ∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
        ((𝔼 u : ι → Bool, f (z₁ + u) * f (z₂ + u)) + η) :=
    sum_le_sum fun z₁ _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun z₂ _ => mul_le_mul_of_nonneg_left
        (autocorr_le_uniform_add hY hp z₁ z₂) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have hsplit : ∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
        ((𝔼 u : ι → Bool, f (z₁ + u) * f (z₂ + u)) + η) =
      (∑ z₁ : ι → Bool, (Z z₁).toReal * ∑ z₂ : ι → Bool, (Z z₂).toReal *
        (𝔼 u : ι → Bool, f (z₁ + u) * f (z₂ + u))) + η := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
  have hspec := expect_autocorr_eq_fourier_bias_sq Z f
  have hpars := sum_fourierCoeff_sq_mul_bias_sq_le hZ fun x => signVal_bitEquiv_sq (p x)
  linarith

/-- [Viola2009, §2, Lemma 4] in product form: averaging the directional derivative
`x ↦ p(x) + p(x + u)` over uniform `u` bounds `|α μ - μ²| ≤ η`. -/
private theorem viola_random_shift [Fintype ι] [DecidableEq ι] {d : ℕ}
    {D : PMF (ι → Bool)} {η : ℝ}
    (hD : ∀ q ∈ lowDegree (ZMod 2) ι d, Fools D η (fun x => signVal (bitEquiv (q x))))
    {p : (ι → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) ι (d + 1)) :
    |(∑ x : ι → Bool, (D x).toReal * signVal (bitEquiv (p x))) *
        (𝔼 u : ι → Bool, signVal (bitEquiv (p u))) -
      (𝔼 u : ι → Bool, signVal (bitEquiv (p u))) ^ 2| ≤ η := by
  let f : (ι → Bool) → ℝ := fun x => signVal (bitEquiv (p x))
  let α : ℝ := ∑ x : ι → Bool, (D x).toReal * f x
  let μ : ℝ := 𝔼 u : ι → Bool, f u
  let Δ : (ι → Bool) → (ι → Bool) → ZMod 2 := fun u y => p y + p (y + u)
  have hpt (u y : ι → Bool) : signVal (bitEquiv (Δ u y)) = f y * f (y + u) :=
    signVal_bitEquiv_add (p y) (p (y + u))
  have h1 : (𝔼 u : ι → Bool, ∑ y : ι → Bool, (D y).toReal * signVal (bitEquiv (Δ u y))) =
      α * μ := by
    have hrew (u : ι → Bool) :
        ∑ y : ι → Bool, (D y).toReal * signVal (bitEquiv (Δ u y)) =
        ∑ y : ι → Bool, ((D y).toReal * f y) * f (y + u) :=
      sum_congr rfl fun y _ => by rw [hpt u y]; ring
    simp_rw [hrew]
    rw [expect_sum_comm]
    have hshift (y : ι → Bool) : (𝔼 u : ι → Bool, (D y).toReal * f y * f (y + u)) =
        (D y).toReal * f y * μ := by
      rw [← mul_expect]
      exact congrArg _ (Fintype.expect_equiv (Equiv.addLeft y) _ _ fun _ => rfl)
    simp_rw [hshift, ← sum_mul]
    rfl
  have h2 : (𝔼 u : ι → Bool, 𝔼 v : ι → Bool, signVal (bitEquiv (Δ u v))) = μ ^ 2 := by
    simp_rw [hpt]
    rw [expect_comm]
    have hshift (v : ι → Bool) : (𝔼 u : ι → Bool, f v * f (v + u)) = f v * μ := by
      rw [← mul_expect]
      exact congrArg _ (Fintype.expect_equiv (Equiv.addLeft v) _ _ fun _ => rfl)
    simp_rw [hshift, ← expect_mul]
    exact (sq μ).symm
  rw [← h1, ← h2, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  refine (expect_le univ_nonempty fun u _ =>
    hD (Δ u) (Nat.add_sub_cancel d 1 ▸ add_comp_add_mem_lowDegree u hp)).trans ?_
  simp

/-- Threshold split combining Lemmas 3 and 4 of [Viola2009, §2] at `|μ| = 4 r`. -/
private theorem viola_combine_threshold {α μ ε r : ℝ} (hε0 : 0 ≤ ε) (hr0 : 0 ≤ r)
    (hε : ε ≤ r) (hsq : α ^ 2 ≤ μ ^ 2 + ε ^ 2 + 16 * r ^ 2)
    (hprod : |α * μ - μ ^ 2| ≤ 16 * r ^ 2) :
    |α - μ| ≤ 16 * r := by
  by_cases hμ : 4 * r ≤ |μ|
  · by_cases hr_zero : r = 0
    · subst hr_zero
      have hε_eq : ε = 0 := le_antisymm hε hε0
      subst hε_eq
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hsq hprod
      have hprod0 : α * μ - μ ^ 2 = 0 := abs_nonpos_iff.1 hprod
      by_cases hmz : μ = 0
      · subst hmz
        have hα0 : α = 0 := by nlinarith
        simp [hα0]
      · have hsub : α - μ = 0 := (mul_eq_zero.1 (by linarith : (α - μ) * μ = 0)).resolve_right hmz
        simp [hsub]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hm_pos : 0 < |μ| := lt_of_lt_of_le (by positivity) hμ
      have hmul : |α - μ| * |μ| ≤ 16 * r ^ 2 := by
        rwa [← abs_mul, show (α - μ) * μ = α * μ - μ ^ 2 by ring]
      have hdiv : |α - μ| ≤ 16 * r ^ 2 / |μ| := (le_div_iff₀ hm_pos).2 hmul
      have hdiv2 : 16 * r ^ 2 / |μ| ≤ 4 * r := (div_le_iff₀ hm_pos).2 (by nlinarith)
      linarith
  · push Not at hμ
    have hε2 : ε ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hε
    have hμ2 : μ ^ 2 ≤ (4 * r) ^ 2 := by
      rw [← sq_abs μ]
      exact sq_le_sq' (by linarith [abs_nonneg μ]) hμ.le
    have hα2 : α ^ 2 ≤ (6 * r) ^ 2 := by nlinarith
    have hα_abs : |α| ≤ 6 * r := abs_le.2 (abs_le_of_sq_le_sq' hα2 (by positivity))
    calc |α - μ| ≤ |α| + |μ| := abs_sub α μ
      _ ≤ 6 * r + 4 * r := add_le_add hα_abs hμ.le
      _ ≤ 16 * r := by linarith

private theorem viola_inductive_le_one [Fintype ι] [DecidableEq ι] :
    ∀ (d : ℕ) (X : Fin d → PMF (ι → Bool)) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      (∀ j, IsSmallBias ε (X j)) →
      ∀ {p : (ι → Bool) → ZMod 2}, p ∈ lowDegree (ZMod 2) ι d →
        Fools (xorDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) (fun x => signVal (bitEquiv (p x)))
  | 0, X, _, hε0, _, _, _, hp => viola_base_zero hp X hε0
  | 1, X, _, hε0, _, hX, _, hp => viola_base_one hp hε0 (hX 0)
  | d + 2, X, ε, hε0, hε1, hX, _, hp => by
    let Y := xorDist (fun i => X i.succ)
    have hY : ∀ q ∈ lowDegree (ZMod 2) ι (d + 1),
        Fools Y (16 * ε ^ ((1 / 2 : ℝ) ^ d)) (fun x => signVal (bitEquiv (q x))) := fun q hq => by
      simpa only [Nat.add_sub_cancel] using
        viola_inductive_le_one (d + 1) (fun i => X i.succ) hε0 hε1 (fun i => hX i.succ) hq
    have hD : ∀ q ∈ lowDegree (ZMod 2) ι (d + 1),
        Fools (xorDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ d)) (fun x => signVal (bitEquiv (q x))) :=
      fun q hq => by rw [xorDist_succ]; exact bind_fools_prev hY hq
    have hsq := viola_sq_autocorrelation (hZ := hX 0) hY hp
    have hshift := viola_random_shift hD hp
    rw [← xorDist_succ] at hsq
    let r : ℝ := ε ^ ((1 / 2 : ℝ) ^ (d + 1))
    have hr0 : 0 ≤ r := by positivity
    have hr2 : r ^ 2 = ε ^ ((1 / 2 : ℝ) ^ d) := by
      dsimp only [r]
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hε0, pow_succ]
      congr 1; ring
    have hεr : ε ≤ r :=
      Real.self_le_rpow_of_le_one hε0 hε1 (pow_le_one₀ (by norm_num) (by norm_num))
    rw [← hr2] at hsq hshift
    exact viola_combine_threshold hε0 hr0 hεr hsq hshift

/-- **Viola (2009, §1.1, Theorem 2)**: the coordinatewise XOR of `d` independent `ε`-biased
distributions (`0 ≤ ε`) fools the `{±1}` sign character `x ↦ signVal (bitEquiv (p x))` of every
polynomial `p ∈ lowDegree (ZMod 2) ι d` within `16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))` (exact Theorem 2
bound for all `d ≥ 1`; for `d = 0`, `0 - 1 = 0` and degree-`0` polynomials have error `0`). -/
theorem viola_xor_fools_signVal [Fintype ι] [DecidableEq ι] {d : ℕ}
    (X : Fin d → PMF (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j, IsSmallBias ε (X j)) {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι d) :
    Fools (xorDist X) (16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) (fun x => signVal (bitEquiv (p x))) := by
  by_cases hε1 : ε ≤ 1
  · exact viola_inductive_le_one d X hε hε1 hX hp
  · rw [Fools]
    have h1_lt : 1 < ε := not_le.1 hε1
    have hD1 : |∑ x : ι → Bool, (xorDist X x).toReal * signVal (bitEquiv (p x))| ≤ 1 := by
      calc |∑ x : ι → Bool, (xorDist X x).toReal * signVal (bitEquiv (p x))|
          ≤ ∑ x : ι → Bool, |(xorDist X x).toReal * signVal (bitEquiv (p x))| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ x : ι → Bool, (xorDist X x).toReal :=
            sum_congr rfl fun x _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_signVal, mul_one]
        _ = 1 := Probability.PMF.sum_toReal _
    have hU1 : |𝔼 u : ι → Bool, signVal (bitEquiv (p u))| ≤ 1 :=
      (abs_expect_le _ _).trans (by simp [abs_signVal])
    have hdiff := (abs_sub _ _).trans (add_le_add hD1 hU1)
    have hr1 : 1 ≤ ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := Real.one_le_rpow h1_lt.le (by positivity)
    linarith

/-- **Viola (2009) Boolean fooling**: the XOR of `d` independent `ε`-biased distributions
(`0 ≤ ε`) fools the `{0, 1}` output `x ↦ bitVal ℝ (bitEquiv (p x))` of every `ZMod 2`-polynomial
`p ∈ lowDegree (ZMod 2) ι d` within `8 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))`. -/
theorem viola_xor_fools_lowDegree [Fintype ι] [DecidableEq ι] {d : ℕ}
    (X : Fin d → PMF (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j, IsSmallBias ε (X j)) {p : (ι → Bool) → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) ι d) :
    Fools (xorDist X) (8 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => bitVal ℝ (bitEquiv (p x))) := by
  have hsign := viola_xor_fools_signVal X hε hX hp
  rw [Fools] at hsign ⊢
  have hsum : ∑ x : ι → Bool, (xorDist X x).toReal * signVal (bitEquiv (p x)) =
      1 - 2 * ∑ x : ι → Bool, (xorDist X x).toReal * bitVal ℝ (bitEquiv (p x)) := by
    simp_rw [signVal_eq_one_sub_two_mul_bitVal, mul_sub, mul_one, sum_sub_distrib,
      Probability.PMF.sum_toReal, Finset.mul_sum]
    exact congrArg (1 - ·) (sum_congr rfl fun x _ => by ring)
  have hexp : (𝔼 u : ι → Bool, signVal (bitEquiv (p u))) =
      1 - 2 * 𝔼 u : ι → Bool, bitVal ℝ (bitEquiv (p u)) := by
    simp_rw [signVal_eq_one_sub_two_mul_bitVal, expect_sub_distrib, expect_const univ_nonempty,
      ← mul_expect]
  rw [hsum, hexp,
    show (1 - 2 * ∑ x : ι → Bool, (xorDist X x).toReal * bitVal ℝ (bitEquiv (p x))) -
        (1 - 2 * 𝔼 u : ι → Bool, bitVal ℝ (bitEquiv (p u))) =
      -(2 * ((∑ x : ι → Bool, (xorDist X x).toReal * bitVal ℝ (bitEquiv (p x))) -
        𝔼 u : ι → Bool, bitVal ℝ (bitEquiv (p u)))) by ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsign
  linarith

end ViolaProof

/-! ### 4. Algebraic powering-backed generator (`O(d log n + d 2 ^ (d - 1) log(1 / δ))` seed) -/

section PoweringGenerator

/-- Powering half-seed parameter `m` giving `ε ≤ (δ / 16) ^ (2 ^ (d - 1))` for `n`-bit
`ε`-biased generators; total Viola generator seed length is `2 * d * violaSmallBiasExp n d δ`. -/
@[expose] noncomputable def violaSmallBiasExp (n d : ℕ) (δ : ℝ) : ℕ :=
  Nat.clog 2 (n + 1) + 2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1) + 1

private def violaSeedEquiv (d m : ℕ) :
    BitString (2 * d * m) ≃ (Fin d → BitString m × BitString m) :=
  (Equiv.arrowCongr
    ((finCongr (show 2 * d * m = d * (2 * m) by ring)).trans finProdFinEquiv.symm)
    (Equiv.refl Bool)).trans
    ((Equiv.curry (Fin d) (Fin (2 * m)) Bool).trans
      (Equiv.piCongrRight fun _ =>
        (Equiv.arrowCongr
          ((finCongr (two_mul m)).trans finSumFinEquiv.symm)
          (Equiv.refl Bool)).trans
          (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Bool)))

/-- **Algebraic Viola (2009) generator backed by `Cslib.BitString.powering`**: given a finite field
`F` with additive bit-string encoding `bits : F ≃+ BitString m`, maps `d` independent `2 * m`-bit
powering seeds (packed into `BitString (2 * d * m)`) to the coordinatewise XOR of `d`
`powering bits n` outputs [Viola2009, §1.1], [AlonGoldreichHastadPeralta1992, §5, Construction 3].

Matching `Cslib.BitString.powering`, this is the algebraic sample-space construction parametrized
by a field encoding `bits`; efficient evaluation requires explicit arithmetic in `F`, which is not
certified here. -/
@[expose] def violaGen {F : Type*} [Field F] {m : ℕ} (bits : F ≃+ BitString m) (n d : ℕ)
    (s : BitString (2 * d * m)) : BitString n :=
  ∑ j : Fin d,
    powering bits n
      (bits.symm fun i : Fin m => s ⟨2 * j.val * m + i.val, by nlinarith [j.isLt, i.isLt]⟩,
       bits.symm fun i : Fin m => s ⟨(2 * j.val + 1) * m + i.val, by nlinarith [j.isLt, i.isLt]⟩)

private theorem violaSeedEquiv_apply (d m : ℕ) (s : BitString (2 * d * m)) (j : Fin d) :
    violaSeedEquiv d m s j =
      (fun i : Fin m => s ⟨2 * j.val * m + i.val, by nlinarith [j.isLt, i.isLt]⟩,
       fun i : Fin m => s ⟨(2 * j.val + 1) * m + i.val, by nlinarith [j.isLt, i.isLt]⟩) := by
  ext i
  · simp only [violaSeedEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
      Equiv.curry_apply]
    change s _ = s _
    congr 1
    apply Fin.ext
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_left, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_castAdd]
    ring
  · simp only [violaSeedEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
      Equiv.curry_apply]
    change s _ = s _
    congr 1
    apply Fin.ext
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_right, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd]
    ring

private theorem map_violaGen_eq_xorDist {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (bits : F ≃+ BitString m) (n d : ℕ) :
    (PMF.uniformOfFintype (BitString (2 * d * m))).map (violaGen bits n d) =
      xorDist fun _ : Fin d => (PMF.uniformOfFintype (F × F)).map (powering bits n) := by
  have : Nonempty F := ⟨0⟩
  let e : BitString (2 * d * m) ≃ (Fin d → F × F) :=
    (violaSeedEquiv d m).trans
      (Equiv.piCongrRight fun _ => Equiv.prodCongr bits.toEquiv.symm bits.toEquiv.symm)
  have hcomp : violaGen bits n d = (fun s : Fin d → F × F => ∑ j, powering bits n (s j)) ∘ e := by
    funext s
    simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.piCongrRight_apply, violaGen]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.map_apply, violaSeedEquiv_apply]
    rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e,
    map_sum_uniformOfFintype_eq_xorDist]

private theorem isSmallBias_powering_of_addEquiv {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (bits : F ≃+ BitString m) (n : ℕ) :
    IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ m)
      ((PMF.uniformOfFintype (F × F)).map (powering bits n)) := by
  have hcard : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_congr bits.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simpa [hcard] using isSmallBias_powering bits (n := n)

/-- **Algebraic Viola (2009) sign fooling**: for any finite field `F` with additive encoding
`bits : F ≃+ BitString m`, `violaGen bits n d` fools `x ↦ signVal (bitEquiv (p x))` for every
`p ∈ lowDegree (ZMod 2) (Fin n) d` within `16 * ((n - 1) / 2 ^ m) ^ (2 ^ -(d - 1))`. -/
theorem violaGen_fools_signVal {F : Type*} [Field F] {m : ℕ}
    (bits : F ≃+ BitString m) (n d : ℕ) {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools ((PMF.uniformOfFintype _).map (violaGen bits n d))
      (16 * (((n - 1 : ℕ) : ℝ) / 2 ^ m) ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => signVal (bitEquiv (p x))) := by
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  rw [map_violaGen_eq_xorDist]
  exact viola_xor_fools_signVal _ (by positivity)
    (fun _ => isSmallBias_powering_of_addEquiv bits n) hp

/-- **Algebraic Viola (2009) Boolean fooling**: for any finite field `F` with additive encoding
`bits : F ≃+ BitString m`, `violaGen bits n d` fools `x ↦ bitVal ℝ (bitEquiv (p x))` for every
`p ∈ lowDegree (ZMod 2) (Fin n) d` within `8 * ((n - 1) / 2 ^ m) ^ (2 ^ -(d - 1))`. -/
theorem violaGen_fools_lowDegree {F : Type*} [Field F] {m : ℕ}
    (bits : F ≃+ BitString m) (n d : ℕ) {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools ((PMF.uniformOfFintype _).map (violaGen bits n d))
      (8 * (((n - 1 : ℕ) : ℝ) / 2 ^ m) ^ ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => bitVal ℝ (bitEquiv (p x))) := by
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  rw [map_violaGen_eq_xorDist]
  exact viola_xor_fools_lowDegree _ (by positivity)
    (fun _ => isSmallBias_powering_of_addEquiv bits n) hp

private theorem pow_violaSmallBiasExp_ge (n d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ) * (16 / δ) ^ (2 ^ (d - 1)) ≤ (2 : ℝ) ^ violaSmallBiasExp n d δ := by
  have hclog_δ : 16 / δ ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (16 / δ) + 1) := by
    have h1 : 16 / δ ≤ (Nat.ceil (16 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (16 / δ) : ℝ) ≤ (Nat.ceil (16 / δ) + 1 : ℕ) := by
      exact_mod_cast Nat.le_succ _
    have h3 : ((Nat.ceil (16 / δ) + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (16 / δ) + 1) := by
      exact_mod_cast Nat.le_pow_clog (by decide) _
    linarith
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n + 1))
  have h2 : (16 / δ) ^ (2 ^ (d - 1)) ≤
      (2 : ℝ) ^ (2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by
    calc (16 / δ) ^ (2 ^ (d - 1))
        ≤ ((2 : ℝ) ^ Nat.clog 2 (Nat.ceil (16 / δ) + 1)) ^ (2 ^ (d - 1)) :=
          pow_le_pow_left₀ (by positivity) hclog_δ _
      _ = (2 : ℝ) ^ (2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by
          rw [← pow_mul, mul_comm]
  have h3 : (2 : ℝ) ^ (Nat.clog 2 (n + 1) + 2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) ≤
      (2 : ℝ) ^ violaSmallBiasExp n d δ := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _)
  calc (n : ℝ) * (16 / δ) ^ (2 ^ (d - 1))
      ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) *
          (2 : ℝ) ^ (2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by gcongr
    _ = (2 : ℝ) ^ (Nat.clog 2 (n + 1) + 2 ^ (d - 1) * Nat.clog 2 (Nat.ceil (16 / δ) + 1)) := by
        rw [← pow_add]
    _ ≤ (2 : ℝ) ^ violaSmallBiasExp n d δ := h3

private theorem violaSmallBias_bound (n d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    16 * (((n - 1 : ℕ) : ℝ) / 2 ^ violaSmallBiasExp n d δ) ^ ((1 / 2 : ℝ) ^ (d - 1)) ≤ δ := by
  let b := violaSmallBiasExp n d δ
  let ε : ℝ := ((n - 1 : ℕ) : ℝ) / 2 ^ b
  have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hpow_b : (n : ℝ) * (16 / δ) ^ (2 ^ (d - 1)) ≤ (2 : ℝ) ^ b := pow_violaSmallBiasExp_ge n d hδ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hε_ub : ε ≤ (δ / 16) ^ (2 ^ (d - 1)) := by
    calc ε ≤ (n : ℝ) / (2 : ℝ) ^ b := div_le_div_of_nonneg_right hn_le hpos.le
      _ ≤ (δ / 16) ^ (2 ^ (d - 1)) := by
        rw [div_le_iff₀ hpos]
        have hinv : (16 / δ) ^ (2 ^ (d - 1)) * (δ / 16) ^ (2 ^ (d - 1)) = 1 := by
          rw [← mul_pow]; field_simp; exact one_pow _
        calc (n : ℝ) = ((n : ℝ) * (16 / δ) ^ (2 ^ (d - 1))) * (δ / 16) ^ (2 ^ (d - 1)) := by
              linear_combination (n : ℝ) * hinv.symm
          _ ≤ (2 : ℝ) ^ b * (δ / 16) ^ (2 ^ (d - 1)) := by gcongr
          _ = (δ / 16) ^ (2 ^ (d - 1)) * (2 : ℝ) ^ b := by ring
  have hrpow_ub : ε ^ ((1 / 2 : ℝ) ^ (d - 1)) ≤ δ / 16 := by
    calc ε ^ ((1 / 2 : ℝ) ^ (d - 1)) ≤ ((δ / 16) ^ (2 ^ (d - 1))) ^ ((1 / 2 : ℝ) ^ (d - 1)) :=
          Real.rpow_le_rpow (by positivity) hε_ub (by positivity)
      _ = (δ / 16) ^ ((2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_cast
      _ = δ / 16 := by
          have : (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (d - 1) = 1 := by rw [← mul_pow]; norm_num
          rw [this, Real.rpow_one]
  linarith

/-- **Existential powering-backed Viola generator** [Viola2009, §1.1]: for every `n, d : ℕ` and
`δ > 0`, instantiating `violaGen` over a field of size `2 ^ violaSmallBiasExp n d δ` yields a map
`G : BitString (2 * d * violaSmallBiasExp n d δ) → BitString n` (seed length
`O(d log n + d 2 ^ (d - 1) log(1 / δ))`) fooling every `p ∈ lowDegree (ZMod 2) (Fin n) d` within
`δ` (`signVal`) and `δ / 2` (`bitVal`).

Matching `exists_isSmallBias_uniformOfFintype_map` in
`CslibFrontier.Probability.SmallBias.Powering`,
this is a statement about distributions: efficient evaluation requires explicit arithmetic in `F`,
which is not certified here. The substantive formal statements are the distribution-level
`viola_xor_fools_signVal` / `viola_xor_fools_lowDegree` and the concrete algebraic generator
`violaGen` (`violaGen_fools_signVal` / `violaGen_fools_lowDegree`). -/
theorem exists_violaPRG_fools_lowDegree (n d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : BitString (2 * d * violaSmallBiasExp n d δ) → BitString n,
      (∀ p ∈ lowDegree (ZMod 2) (Fin n) d,
        Fools ((PMF.uniformOfFintype _).map G) δ (fun x => signVal (bitEquiv (p x)))) ∧
      (∀ p ∈ lowDegree (ZMod 2) (Fin n) d,
        Fools ((PMF.uniformOfFintype _).map G) (δ / 2)
          (fun x => bitVal ℝ (bitEquiv (p x)))) := by
  have hb : violaSmallBiasExp n d δ ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hb
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  have hbd := violaSmallBias_bound n d hδ
  refine ⟨violaGen bits n d, fun p hp => ?_, fun p hp => ?_⟩
  · exact (violaGen_fools_signVal bits n d hp).mono hbd
  · exact (violaGen_fools_lowDegree bits n d hp).mono (by linarith)

end PoweringGenerator

end Cslib.BitString
