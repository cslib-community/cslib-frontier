/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Multilinearity
import CslibFrontier.Foundations.Data.Code.IndividualDegreeSoundness

/-!
# Polynomial soundness of the multilinearity test

This module proves the soundness theorem of Babai, Fortnow and Lund for the multilinearity test,
both in the general `δ`-approximate form and at `δ = 0`:
if in every direction fewer than an `ε` fraction of the axis-parallel lines fail to be
`δ`-approximately affine, then `f` agrees with a multilinear function outside a
`3 n ^ 2 (ε + δ + 1 / |F|)` fraction of the points, when `|F| ≥ 40 n ^ 2`, `0 ≤ δ ≤ 1 / (400 n ^ 2)`
and `ε ≤ 1 / (800 n ^ 3)` (`Cslib.Code.exists_isMultilinear_hammingDist_lt_of_approx`)
[Babai, Fortnow, Lund, Theorem 5.13][BabaiFortnowLund1991].

A line is `δ`-approximately affine (`Cslib.Code.IsApproxAffine`) when some affine function agrees
with it outside at most `δ |F|` points. At `δ = 0` this coincides with
`Cslib.Code.IsAffineFun`, yielding `Cslib.Code.exists_isMultilinear_hammingDist_lt`
without the `δ` term. For `δ > 0`, BFL's Definition 3.4 / Definition 5.3 uses strict inequality
(`< δ |F|` disagreements), which implies `IsApproxAffine δ`, so their set of `δ`-wrong points
contains `Cslib.Code.wrongPointsApprox f δ i`. Via Markov's inequality on a line-vs-point oracle
(`Cslib.Code.exists_isMultilinear_hammingDist_lt_of_lineOracle`), this bounds the distance from
multilinear when an affine line oracle agrees with `f` with error `< ε * δ / n`.

*Note on citations*: the primary PDF for [BabaiFortnowLund1991] was not re-verified on disk here;
the section/definition/lemma/theorem numbers above follow
`CslibFrontier.Foundations.Data.Code.Multilinearity` (locator not re-verified against primary PDF).

All results here are obtained as the `d = 1` specialization of
`CslibFrontier.Foundations.Data.Code.IndividualDegreeSoundness` via
`Cslib.Code.isPolyDeg_one_iff_isAffineFun` and `Cslib.Code.isIndividualDeg_one_iff_isMultilinear`.

## Main definitions

* `Cslib.Code.IsApproxAffine`: `δ`-approximate affineness on a line (`≤ δ |F|` disagreements).
* `Cslib.Code.wrongPointsApprox`: points whose axis-parallel line is not `δ`-approximately affine.

## Main results

* `Cslib.Code.IsMultilinear.hammingDist_le_of_two_mul_le_approx`,
  `Cslib.Code.IsMultilinear.hammingDist_le_of_two_mul_le`: the self-improvement lemma.
* `Cslib.Code.exists_isMultilinear_hammingDist_lt_of_approx`,
  `Cslib.Code.exists_isMultilinear_hammingDist_lt`: polynomial soundness of the multilinearity test.
* `Cslib.Code.exists_isMultilinear_hammingDist_lt_of_lineOracle`: two-prover `Test0` soundness
  against an affine line oracle and point oracle.

## References

* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*][BabaiFortnowLund1991], Section 5
-/

@[expose] public section

namespace Cslib.Code

open Finset Function
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- A function of one variable is *`δ`-approximately affine* when some affine function agrees with
it outside at most `δ * |F|` points. At `δ = 0` this coincides with `Cslib.Code.IsAffineFun`; for
`δ > 0`, any function satisfying the strict `< δ * |F|` condition of
[Babai, Fortnow, Lund, Definition 3.4][BabaiFortnowLund1991] satisfies `IsApproxAffine δ`. -/
def IsApproxAffine (δ : ℝ) (g : F → F) : Prop :=
  ∃ ℓ : F → F, IsAffineFun ℓ ∧ (#(univ.filter fun t => g t ≠ ℓ t) : ℝ) ≤ δ * Fintype.card F

private theorem isApproxAffine_iff_isApproxPolyDeg_one {δ : ℝ} {g : F → F} :
    IsApproxAffine δ g ↔ IsApproxPolyDeg 1 δ g :=
  exists_congr fun _ => and_congr_left' isPolyDeg_one_iff_isAffineFun.symm

/-- `0`-approximate affineness is exact affineness. -/
@[simp] theorem isApproxAffine_zero {g : F → F} : IsApproxAffine (0 : ℝ) g ↔ IsAffineFun g := by
  rw [isApproxAffine_iff_isApproxPolyDeg_one, isApproxPolyDeg_zero, isPolyDeg_one_iff_isAffineFun]

open Classical in
/-- The points whose axis-parallel line in direction `i` is not `δ`-approximately affine under
`f`. Each `δ`-wrong line contributes all of its `|F|` points
[Babai, Fortnow, Lund, Definition 5.3][BabaiFortnowLund1991]. -/
noncomputable def wrongPointsApprox (f : (Fin n → F) → F) (δ : ℝ) (i : Fin n) :
    Finset (Fin n → F) :=
  {x | ¬IsApproxAffine δ (lineRestrict f x i)}

open Classical in
private theorem wrongPointsApprox_eq_wrongPointsApproxDeg (f : (Fin n → F) → F) (δ : ℝ)
    (i : Fin n) : wrongPointsApprox f δ i = wrongPointsApproxDeg f 1 δ i :=
  Finset.ext fun _ => by
    simp only [wrongPointsApprox, wrongPointsApproxDeg, mem_filter, mem_univ, true_and,
      isApproxAffine_iff_isApproxPolyDeg_one]

/-- At `δ = 0`, `wrongPointsApprox f 0 i` coincides with `wrongPoints f i`. -/
@[simp] theorem wrongPointsApprox_zero (f : (Fin n → F) → F) (i : Fin n) :
    wrongPointsApprox f 0 i = wrongPoints f i :=
  Finset.ext fun _ => by simp [wrongPointsApprox, wrongPoints]

/-- **The self-improvement lemma for `δ`-approximate affineness**: a multilinear function `g`
that agrees with `f` on at least half of the points agrees with it outside at most
`(2 n + 1) (∑ᵢ |Wᵢ| + n δ |F| ^ n) + 2 n ^ 2 |F| ^ (n - 1)` points, where
`Wᵢ = wrongPointsApprox f δ i` [Babai, Fortnow, Lund, Lemma 5.10][BabaiFortnowLund1991]. -/
theorem IsMultilinear.hammingDist_le_of_two_mul_le_approx {f g : (Fin n → F) → F}
    (hg : IsMultilinear g) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : 2 * hammingDist f g ≤ Fintype.card F ^ n) :
    (hammingDist f g : ℝ) ≤ (2 * (n : ℝ) + 1) * (∑ i, (#(wrongPointsApprox f δ i) : ℝ) +
        n * δ * (Fintype.card F : ℝ) ^ n) +
      2 * (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (n - 1) := by
  have hr := (isIndividualDeg_one_iff_isMultilinear.mpr hg).hammingDist_le_of_two_mul_le_approx hδ h
  simpa only [wrongPointsApprox_eq_wrongPointsApproxDeg, Nat.cast_one, mul_one] using hr

/-- **The self-improvement lemma**: a multilinear function `g` that agrees with `f` on at least half
of the points agrees with it outside at most `(2 n + 1) ∑ᵢ |Wᵢ| + 2 n ^ 2 |F| ^ (n - 1)` points,
where `Wᵢ = wrongPoints f i` [Babai, Fortnow, Lund, Lemma 5.10][BabaiFortnowLund1991]. -/
theorem IsMultilinear.hammingDist_le_of_two_mul_le {f g : (Fin n → F) → F} (hg : IsMultilinear g)
    (h : 2 * hammingDist f g ≤ Fintype.card F ^ n) :
    hammingDist f g ≤
      (2 * n + 1) * ∑ i, #(wrongPoints f i) + 2 * n ^ 2 * Fintype.card F ^ (n - 1) := by
  have hr := hg.hammingDist_le_of_two_mul_le_approx (δ := 0) le_rfl h
  simp only [wrongPointsApprox_zero, mul_zero, zero_mul, add_zero] at hr
  exact_mod_cast hr

/-- **Polynomial soundness of the multilinearity test (`δ`-approximate lines)**: if in every
direction fewer than an `ε` fraction of lines fail to be `δ`-approximately affine
(`Cslib.Code.wrongPointsApprox`), `|F| ≥ 40 n ^ 2`, `0 ≤ δ ≤ 1 / (400 n ^ 2)` and
`ε ≤ 1 / (800 n ^ 3)`, then some multilinear function agrees with `f` outside fewer than a
`3 n ^ 2 (ε + δ + 1 / |F|)` fraction of the points
[Babai, Fortnow, Lund, Theorem 5.13][BabaiFortnowLund1991]. -/
theorem exists_isMultilinear_hammingDist_lt_of_approx (f : (Fin n → F) → F) {ε δ : ℝ}
    (hn : 0 < n) (hq : 40 * n ^ 2 ≤ Fintype.card F) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (400 * n ^ 2)) (hε : ε ≤ 1 / (800 * n ^ 3))
    (hW : ∀ i, (#(wrongPointsApprox f δ i) : ℝ) < ε * Fintype.card F ^ n) :
    ∃ g, IsMultilinear g ∧
      (hammingDist f g : ℝ) < 3 * n ^ 2 * (ε + δ + 1 / Fintype.card F) * Fintype.card F ^ n := by
  have _ := hδ0
  obtain ⟨g, hg, hfg⟩ := exists_isIndividualDeg_hammingDist_lt_of_approx (d := 1) f hn
    (by omega) (hδ.trans_eq (by ring)) (hε.trans_eq (by ring))
    (fun i => by simpa only [← wrongPointsApprox_eq_wrongPointsApproxDeg] using hW i)
  exact ⟨g, isIndividualDeg_one_iff_isMultilinear.mp hg, by simpa only [Nat.cast_one] using hfg⟩

/-- **Polynomial soundness of the multilinearity test**, at `δ = 0`: if in every direction fewer
than an `ε` fraction of the lines carry a restriction of `f` that is not affine,
`|F| ≥ 40 n ^ 2` and `ε ≤ 1 / (800 n ^ 3)`, then some multilinear function agrees with `f`
outside fewer than a `3 n ^ 2 (ε + 1 / |F|)` fraction of the points
[Babai, Fortnow, Lund, Theorem 5.13][BabaiFortnowLund1991]. -/
theorem exists_isMultilinear_hammingDist_lt (f : (Fin n → F) → F) {ε : ℝ} (hn : 0 < n)
    (hq : 40 * n ^ 2 ≤ Fintype.card F) (hε : ε ≤ 1 / (800 * n ^ 3))
    (hW : ∀ i, (#(wrongPoints f i) : ℝ) < ε * Fintype.card F ^ n) :
    ∃ g, IsMultilinear g ∧
      (hammingDist f g : ℝ) < 3 * n ^ 2 * (ε + 1 / Fintype.card F) * Fintype.card F ^ n := by
  simpa [add_zero] using exists_isMultilinear_hammingDist_lt_of_approx f (δ := 0) hn hq le_rfl
    (by positivity) hε (fun i => by simpa [wrongPointsApprox_zero] using hW i)

/-- **Two-prover `Test0` soundness**: if a line oracle `L : Fin n → (Fin n → F) → (F → F)`
returning affine functions on canonical axis-parallel lines `update x i 0` agrees with a point
oracle `f` on a uniformly random `(i, x)` with rejection probability `< ε * δ / n`, then every
direction has fewer than an `ε` fraction of `δ`-wrong lines and `f` agrees with a multilinear
function outside a `3 n ^ 2 (ε + δ + 1 / |F|)` fraction of the points
[Babai, Fortnow, Lund, §5][BabaiFortnowLund1991]. -/
theorem exists_isMultilinear_hammingDist_lt_of_lineOracle (f : (Fin n → F) → F)
    (L : Fin n → (Fin n → F) → (F → F)) (hL : ∀ i x, IsAffineFun (L i x))
    {ε δ : ℝ} (hn : 0 < n) (hq : 40 * n ^ 2 ≤ Fintype.card F)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (400 * n ^ 2)) (hε : ε ≤ 1 / (800 * n ^ 3))
    (hrej : (𝔼 i : Fin n, 𝔼 x : Fin n → F,
      if L i (update x i 0) (x i) = f x then (0 : ℝ) else 1) < ε * δ / n) :
    ∃ g, IsMultilinear g ∧
      (hammingDist f g : ℝ) < 3 * n ^ 2 * (ε + δ + 1 / Fintype.card F) * Fintype.card F ^ n := by
  obtain ⟨P, hP, hfg⟩ := exists_restrictDegree_hammingDist_lt_of_lineOracle (d := 1) f L
    (fun i x => isPolyDeg_one_iff_isAffineFun.mpr (hL i x)) hn (by omega) hδ0
    (hδ.trans_eq (by ring)) (hε.trans_eq (by ring)) hrej
  exact ⟨fun x => MvPolynomial.eval x P, isMultilinear_eval_of_mem_restrictDegree hP,
    by simpa only [Nat.cast_one] using hfg⟩

end Cslib.Code
