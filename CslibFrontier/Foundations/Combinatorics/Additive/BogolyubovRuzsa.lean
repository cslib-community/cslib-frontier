/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.LargeSpectrum
public import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.Modeling
public import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.Sifting
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.Energy

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.Additive.BalogSzemerediGowers
import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.AlmostPeriodicity
import CslibFrontier.Foundations.Combinatorics.Additive.RuzsaEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sanders's Quasi-Polynomial Bogolyubov-Ruzsa Theorem and QPFR Corollaries over `𝔽₂^ι`

This module unites Croot-Sisask `L^p` almost-periodicity (`AlmostPeriodicity.lean`), sharp `𝔽₂^ι`
Chang's lemma and subspace smoothing (`LargeSpectrum.lean`), exact-subspace density increment
(`Sifting.lean`), and Ruzsa/Green-Ruzsa order-8 linear Freiman modeling (`Modeling.lean`) to prove
explicit-constant (zero `O(·)`) versions of Sanders's quasi-polynomial Bogolyubov-Ruzsa theorem
and its quasi-polynomial Freiman-Ruzsa (QPFR) and Balog-Szemerédi-Gowers corollaries over
`ι → ZMod 2` and `ι → Bool`:

1. **Sanders approximate Bogolyubov / invariance lemma (`sanders_approximate_bogolyubov_f2`)**:
   for every `A ⊆ ι → ZMod 2` of density at least `α > 0` and every `τ > 0`, there exist a
   subspace `V ≤ ι → ZMod 2` of codimension at most
   `sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (log₂ (2 / α)) ^ 4` and a shift `b : ι → ZMod 2`
   such that `|(b +ᵥ V) ∩ (A + A)| ≥ (1 - τ) |V|` (combining Croot-Sisask + Chang for `α ≤ τ ≤ 1`
   with exact-subspace Chang density increment from `Sifting.lean` for `τ < α`).
2. **Sanders dense quasi-polynomial Bogolyubov-Ruzsa theorem (`sanders_bogolyubov_ruzsa_dense`)**:
   for every `A ⊆ ι → ZMod 2` of density at least `α > 0`, there exists `V ≤ ι → ZMod 2` with
   `subspaceFinset V ⊆ 4 • A` and codimension at most
   `sandersBogolyubovDenseConst * (log₂ (2 / α)) ^ 4` (Sanders 2012, Appendix A, Theorem A.1,
   pp. 25-27).
3. **Sanders small-doubling Bogolyubov-Ruzsa theorem (`sanders_bogolyubov_ruzsa_doubling`)**:
   for every nonempty `A ⊆ ι → ZMod 2` with `|A + A| ≤ K |A|`, there exists `V ≤ ι → ZMod 2` with
   `subspaceFinset V ⊆ 4 • A` and
   `|V| ≥ 2 ^ (-(sandersBogolyubovDoublingConst * (log₂ (2 * K)) ^ 4)) * |A|`
   (Sanders 2012, Theorem 11.1 and Corollary A.2, pp. 23, 26; Lovett 2015, Theorem 1.4, p. 3).
4. **Quasi-polynomial Freiman-Ruzsa (QPFR) corollaries (`sanders_qpfr_coset_cover`,
   `sanders_qpfr_subset_span`)**: covers `A` by at most
   `2 ^ (sandersQPFRConst * (log₂ (2 * K)) ^ 4)` translates of a subspace `V` with `|V| ≤ |A|`,
   and extracts a subset `A₀ ⊆ A` of size at least
   `2 ^ (-(sandersQPFRConst * (log₂ (2 * K)) ^ 4)) * |A|` and shift `s` with
   `|Span(s +ᵥ A₀)| ≤ |A|` (Lovett 2015, Theorem 1.3, p. 3, with the `|V| ≤ |A|` shrinking fix).
5. **BSG + Bogolyubov-Ruzsa high-energy subspace extraction (`exists_subspace_of_high_addEnergy`)**:
   composes `Cslib.balog_szemeredi_gowers_explicit` read-only with
   `sanders_bogolyubov_ruzsa_doubling` to extract a subspace `V ⊆ 4 • A` of size at least
   `2 ^ (-(sandersBSGConst * (log₂ (2 / ξ)) ^ 4)) * |A|` whenever `addEnergy A A ≥ ξ |A|³`.
6. **BitString transport (`sanders_bogolyubov_ruzsa_bool`)**: transports
   `sanders_bogolyubov_ruzsa_dense` to `ι → Bool` via `Cslib.BitString.toZModSpace` and
   `Cslib.BitString.submoduleZModIso`.

## Main definitions

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sandersApproxBogolyubovConst`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sandersBogolyubovDenseConst`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sandersBogolyubovDoublingConst`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sandersQPFRConst`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sandersBSGConst`

## Main results

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_approximate_bogolyubov_f2`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_bogolyubov_ruzsa_dense`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_bogolyubov_ruzsa_doubling`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_qpfr_coset_cover`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_qpfr_subset_span`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.exists_subspace_of_high_addEnergy`
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_bogolyubov_ruzsa_bool`

## References

* [T. Sanders, *On the Bogolyubov-Ruzsa lemma*, Analysis & PDE 5(3):627-655 (2012), Section 10,
  Theorem 11.1, and Appendix A Theorem A.1 / Corollary A.2, pp. 17-27,
  arXiv:1011.0107v2][Sanders2012]
* [S. Lovett, *An Exposition of Sanders' Quasi-Polynomial Freiman-Ruzsa Theorem*, Theory of
  Computing, Graduate Surveys 6:1-14 (2015), Theorems 1.3-1.4 and Sections 3-5][Lovett2015]
* Z. Kelley and R. Meka, *Strong Bounds for 3-Progressions*, Proc. 64th IEEE FOCS (2023),
  Theorem 1.11, p. 4 (arXiv:2302.05537v6).
* [E. Croot and O. Sisask, *A Probabilistic Technique for Finding Almost-Periods of Convolutions*,
  Geom. Funct. Anal. 20(6):1367-1396 (2010)][CrootSisask2010]
* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113(3):399-419 (2002).
* Directly reuses `AlmostPeriodicity.lean`, `LargeSpectrum.lean`, `Sifting.lean`, `Modeling.lean`,
  `RuzsaEntropy.lean`, and `Logb.lean` (Samuel Schlesinger), `BalogSzemerediGowers.lean` (Edward
  Lockhart), and `ZModSpace.lean` / `DotProductOrthogonal.lean` (Christian Reitwiessner and
  Samuel Schlesinger), with transitive reuse of `Subspace.lean` / `LevelWeight.lean` (Vincent
  Liew).
-/

public section

namespace Cslib.Combinatorics.Additive.BogolyubovRuzsa

open Finset Module Cslib.BitString
open scoped BigOperators Pointwise

/-! ### Explicit named constants -/

/-- Explicit constant `2 ^ 18` for `sanders_approximate_bogolyubov_f2`. -/
def sandersApproxBogolyubovConst : ℝ := (2 : ℝ) ^ 18

/-- Defining equation for `sandersApproxBogolyubovConst`. -/
@[scoped grind =]
theorem sandersApproxBogolyubovConst_eq : sandersApproxBogolyubovConst = (2 : ℝ) ^ 18 := by rfl

/-- Explicit constant `2 ^ 22` for `sanders_bogolyubov_ruzsa_dense` and
`sanders_bogolyubov_ruzsa_bool`. -/
def sandersBogolyubovDenseConst : ℝ := (2 : ℝ) ^ 22

/-- Defining equation for `sandersBogolyubovDenseConst`. -/
@[scoped grind =]
theorem sandersBogolyubovDenseConst_eq : sandersBogolyubovDenseConst = (2 : ℝ) ^ 22 := by rfl

/-- Explicit constant `2 ^ 38` for `sanders_bogolyubov_ruzsa_doubling`. -/
def sandersBogolyubovDoublingConst : ℝ := (2 : ℝ) ^ 38

/-- Defining equation for `sandersBogolyubovDoublingConst`. -/
@[scoped grind =]
theorem sandersBogolyubovDoublingConst_eq : sandersBogolyubovDoublingConst = (2 : ℝ) ^ 38 := by rfl

/-- Explicit constant `2 ^ 39` for `sanders_qpfr_coset_cover` and `sanders_qpfr_subset_span`. -/
def sandersQPFRConst : ℝ := (2 : ℝ) ^ 39

/-- Defining equation for `sandersQPFRConst`. -/
@[scoped grind =]
theorem sandersQPFRConst_eq : sandersQPFRConst = (2 : ℝ) ^ 39 := by rfl

/-- Explicit constant `2 ^ 54` for `exists_subspace_of_high_addEnergy`. -/
def sandersBSGConst : ℝ := (2 : ℝ) ^ 54

/-- Defining equation for `sandersBSGConst`. -/
@[scoped grind =]
theorem sandersBSGConst_eq : sandersBSGConst = (2 : ℝ) ^ 54 := by rfl

/-- Shared real-log lower bound: `1 ≤ log₂ (2 / x)` for `0 < x ≤ 1`. -/
private theorem one_le_logb_two_div {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ Real.logb 2 (2 / x) :=
  (Real.logb_self_eq_one one_lt_two).symm.trans_le
    (Real.logb_le_logb_of_le one_lt_two two_pos ((le_div_iff₀ hx).mpr (by linarith)))

/-- Shared real-log comparison: `ln x ≤ log₂ x` for `1 ≤ x`. -/
private theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  exact mul_le_of_le_one_right (Real.log_nonneg hx) (by linarith [Real.log_two_lt_d9])

/-- Shared real-log monotonicity: `ln(α₀⁻¹) ≤ ln(2 / α)` for `0 < α ≤ α₀`. -/
private theorem log_inv_le_log_two_div {α α₀ : ℝ} (hα : 0 < α) (hα₀ : α ≤ α₀) :
    Real.log α₀⁻¹ ≤ Real.log (2 / α) :=
  Real.log_le_log (inv_pos.mpr (hα.trans_le hα₀)) <| by
    rw [inv_eq_one_div]
    exact div_le_div₀ zero_le_two (by norm_num) hα hα₀

/-! ### Subspace Plancherel and correlation helpers for small-error density increment -/

section SubspaceFourierHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Subspace Plancherel identity** on `W ≤ ι → ZMod 2`, obtained by polarizing
`subspace_parseval`. -/
theorem subspace_plancherel (W : Submodule (ZMod 2) (ι → ZMod 2))
    (f g : (ι → ZMod 2) → ℝ) :
    ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
        ∑ r : ι → ZMod 2, fourierCoeffSubspace W f r * fourierCoeffSubspace W g r =
      𝔼 x ∈ subspaceFinset W, f x * g x := by
  have hadd (r : ι → ZMod 2) :
      fourierCoeffSubspace W (fun x => f x + g x) r =
        fourierCoeffSubspace W f r + fourierCoeffSubspace W g r := by
    simp only [fourierCoeffSubspace_apply, add_mul, Finset.expect_add_distrib]
  have hsub (r : ι → ZMod 2) :
      fourierCoeffSubspace W (fun x => f x - g x) r =
        fourierCoeffSubspace W f r - fourierCoeffSubspace W g r := by
    simp only [fourierCoeffSubspace_apply, sub_mul, Finset.expect_sub_distrib]
  have hp := subspace_parseval W (fun x => f x + g x)
  have hm := subspace_parseval W (fun x => f x - g x)
  simp_rw [hadd] at hp
  simp_rw [hsub] at hm
  have hsum : ∑ r : ι → ZMod 2,
      ((fourierCoeffSubspace W f r + fourierCoeffSubspace W g r) ^ 2 -
        (fourierCoeffSubspace W f r - fourierCoeffSubspace W g r) ^ 2) =
      4 * ∑ r : ι → ZMod 2, fourierCoeffSubspace W f r * fourierCoeffSubspace W g r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hexp : 𝔼 x ∈ subspaceFinset W, ((f x + g x) ^ 2 - (f x - g x) ^ 2) =
      4 * 𝔼 x ∈ subspaceFinset W, f x * g x := by
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun _ _ => by ring
  have hdiff : ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
      (4 * ∑ r : ι → ZMod 2, fourierCoeffSubspace W f r * fourierCoeffSubspace W g r) =
      4 * 𝔼 x ∈ subspaceFinset W, f x * g x := by
    rw [← hsum, ← hexp, Finset.sum_sub_distrib, Finset.expect_sub_distrib, mul_sub, hp, hm]
  linarith

/-- Fourier expansion of subspace self-correlation `corrSubspace W f f x` at any `x ∈ W`. -/
theorem corrSubspace_eq_sum_fourierCoeffSubspace (W : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) {x : ι → ZMod 2} (hx : x ∈ W) :
    corrSubspace W f f x =
      ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
        ∑ r : ι → ZMod 2, fourierCoeffSubspace W f r ^ 2 * zmod2Char r x := by
  have hshift (r : ι → ZMod 2) :
      fourierCoeffSubspace W (fun u => f (u + x)) r =
        zmod2Char r x * fourierCoeffSubspace W f r := by
    rw [fourierCoeffSubspace_apply, fourierCoeffSubspace_apply, Finset.mul_expect]
    refine Finset.expect_nbij' (· + x) (· + x)
      (fun u hu => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hu) hx))
      (fun u hu => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hu) hx))
      (fun u _ => by rw [add_assoc, add_self_zmod2, add_zero])
      (fun u _ => by rw [add_assoc, add_self_zmod2, add_zero]) fun u _ => ?_
    rw [zmod2Char_add_right]
    have hsq := zmod2Char_mul_self r x
    calc f (u + x) * zmod2Char r u
        = f (u + x) * (zmod2Char r u * (zmod2Char r x * zmod2Char r x)) := by rw [hsq, mul_one]
      _ = zmod2Char r x * (f (u + x) * (zmod2Char r u * zmod2Char r x)) := by ring
  rw [corrSubspace_apply, ← subspace_plancherel W (fun u => f (u + x)) f]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hshift r]
  ring

/-- Averaging `corrSubspace W f f x` over a subset `B ⊆ W` weights each subspace Fourier square
`f̂_W(r)^2` by the character average `𝔼 x ∈ B, zmod2Char r x`. -/
theorem expect_corrSubspace_eq_sum_fourierCoeffSubspace
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {B : Finset (ι → ZMod 2)}
    (hB : B ⊆ subspaceFinset W) (f : (ι → ZMod 2) → ℝ) :
    𝔼 x ∈ B, corrSubspace W f f x =
      ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
        ∑ r : ι → ZMod 2, fourierCoeffSubspace W f r ^ 2 * (𝔼 x ∈ B, zmod2Char r x) := by
  rw [Finset.expect_congr rfl fun x hx =>
      corrSubspace_eq_sum_fourierCoeffSubspace W f (mem_subspaceFinset.mp (hB hx)),
    ← Finset.mul_expect, Finset.expect_sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_expect]

/-- Variance of `balIndSubspace W A` on `W` equals `α * (1 - α)` (for `A ⊆ W`). -/
theorem expect_balIndSubspace_sq {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {A : Finset (ι → ZMod 2)} (hA : A ⊆ subspaceFinset W) :
    𝔼 x ∈ subspaceFinset W, balIndSubspace W A x ^ 2 =
      densSubspace W A * (1 - densSubspace W A) := by
  set α := densSubspace W A
  have hind : 𝔼 x ∈ subspaceFinset W, (if x ∈ A then (1 : ℝ) else 0) = α := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hA]
    exact (densSubspace_eq W A).symm
  have hsq (x : ι → ZMod 2) :
      balIndSubspace W A x ^ 2 =
        (1 - 2 * α) * (if x ∈ A then (1 : ℝ) else 0) + α ^ 2 := by
    simp only [balIndSubspace_apply]
    split_ifs <;> ring
  simp_rw [hsq, Finset.expect_add_distrib, ← Finset.mul_expect, hind,
    Finset.expect_const (subspaceFinset_nonempty W)]
  ring

/-- Outside `A + A`, the balanced-indicator self-correlation on `W` equals `-(densSubspace W A)^2`.
-/
theorem corrSubspace_balInd_eq_neg_sq_of_not_mem_add
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {A : Finset (ι → ZMod 2)}
    (hA : A ⊆ subspaceFinset W) {x : ι → ZMod 2} (hxW : x ∈ W) (hx : x ∉ A + A) :
    corrSubspace W (balIndSubspace W A) (balIndSubspace W A) x = -(densSubspace W A) ^ 2 := by
  set α := densSubspace W A
  have hind : 𝔼 u ∈ subspaceFinset W, (if u ∈ A then (1 : ℝ) else 0) = α := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hA]
    exact (densSubspace_eq W A).symm
  have hshift : 𝔼 u ∈ subspaceFinset W, (if u + x ∈ A then (1 : ℝ) else 0) = α := by
    rw [← hind]
    exact Finset.expect_nbij' (· + x) (· + x)
      (fun u hu => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hu) hxW))
      (fun u hu => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hu) hxW))
      (fun u _ => by rw [add_assoc, add_self_zmod2, add_zero])
      (fun u _ => by rw [add_assoc, add_self_zmod2, add_zero]) (fun _ _ => rfl)
  have hprod (u : ι → ZMod 2) :
      balIndSubspace W A (u + x) * balIndSubspace W A u =
        -(α * (if u + x ∈ A then (1 : ℝ) else 0)) - α * (if u ∈ A then (1 : ℝ) else 0) + α ^ 2 := by
    simp only [balIndSubspace_apply]
    by_cases h1 : u + x ∈ A <;> by_cases h2 : u ∈ A
    · exfalso
      apply hx
      refine Finset.mem_add.mpr ⟨u + x, h1, u, h2, ?_⟩
      calc (u + x) + u = (u + u) + x := by abel
        _ = x := by rw [add_self_zmod2, zero_add]
    all_goals simp only [h1, h2, ite_true, ite_false]
    all_goals ring
  rw [corrSubspace_apply]
  simp_rw [hprod, Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_neg_distrib,
    ← Finset.mul_expect, hshift, hind, Finset.expect_const (subspaceFinset_nonempty W)]
  ring

/-- **Fourier `L²` mass concentration on a missing-sumset witness `B ⊆ W \ (A + A)`**:
if `A, B ⊆ W` with `B` nonempty and disjoint from `A + A`, then `balIndSubspace W A` puts Fourier
`L²` mass at least `(densSubspace W A)^2 / 2` onto `largeSpecZMod2 B (densSubspace W A / 2)`.
-/
theorem fourier_mass_ge_of_disjoint_add {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {A B : Finset (ι → ZMod 2)} (hA : A ⊆ subspaceFinset W)
    (hB : B ⊆ subspaceFinset W) (hB_ne : B.Nonempty) (hdisj : ∀ x ∈ B, x ∉ A + A) :
    densSubspace W A ^ 2 / 2 ≤ ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
      ∑ r ∈ largeSpecZMod2 B (densSubspace W A / 2),
        fourierCoeffSubspace W (balIndSubspace W A) r ^ 2 := by
  set α' := densSubspace W A
  set Oinv := ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹
  have hOinv_nn : 0 ≤ Oinv := inv_nonneg.mpr (Nat.cast_nonneg _)
  have heq_neg : 𝔼 x ∈ B, corrSubspace W (balIndSubspace W A) (balIndSubspace W A) x = -(α' ^ 2) :=
    (Finset.expect_congr rfl fun x hx =>
      corrSubspace_balInd_eq_neg_sq_of_not_mem_add hA (mem_subspaceFinset.mp (hB hx))
        (hdisj x hx)).trans (Finset.expect_const hB_ne _)
  have hfour := expect_corrSubspace_eq_sum_fourierCoeffSubspace hB (balIndSubspace W A)
  rw [heq_neg] at hfour
  have htot : Oinv * ∑ r : ι → ZMod 2, fourierCoeffSubspace W (balIndSubspace W A) r ^ 2 ≤ α' := by
    rw [subspace_parseval, expect_balIndSubspace_sq hA]
    nlinarith [densSubspace_nonneg W A]
  have hbound : α' ^ 2 ≤ Oinv * ∑ r : ι → ZMod 2,
      fourierCoeffSubspace W (balIndSubspace W A) r ^ 2 * |𝔼 x ∈ B, zmod2Char r x| := by
    have h1 : α' ^ 2 = |-(α' ^ 2)| := by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    rw [h1, hfour, abs_mul, abs_of_nonneg hOinv_nn]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hOinv_nn
    exact Finset.sum_le_sum fun r _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsplit : ∑ r : ι → ZMod 2,
      fourierCoeffSubspace W (balIndSubspace W A) r ^ 2 * |𝔼 x ∈ B, zmod2Char r x| ≤
      (∑ r ∈ largeSpecZMod2 B (α' / 2), fourierCoeffSubspace W (balIndSubspace W A) r ^ 2) +
      (α' / 2) * ∑ r : ι → ZMod 2, fourierCoeffSubspace W (balIndSubspace W A) r ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ largeSpecZMod2 B (α' / 2))]
    refine add_le_add ?_ ?_
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (sq_nonneg _) ?_
      exact (abs_expect_le B _).trans (by simp [Finset.expect_const hB_ne])
    · rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun r hr => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (div_nonneg (densSubspace_nonneg W A) zero_le_two) (sq_nonneg _))
      have hnot : r ∉ largeSpecZMod2 B (α' / 2) := (Finset.mem_filter.mp hr).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (not_le.mp ((mem_largeSpecZMod2_iff_abs_expect hB_ne).not.mp hnot)).le (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsplit hOinv_nn
  rw [mul_add, ← mul_assoc, mul_comm Oinv (α' / 2), mul_assoc] at hmul
  nlinarith [densSubspace_nonneg W A]

/-- **Sharp Chang density-increment step for sparse sumsets inside a subspace `W`**: if a
nonempty `W_A ⊆ W` satisfies `|W ∩ (W_A + W_A)| < (1 - τ) |W|` (`τ > 0`), then there exist a
sub-subspace `W' ≤ W` of relative codimension at most `8 * ln(1 / τ) / densSubspace W W_A ^ 2` and
a shift `a ∈ W` such that `densSubspace W' ((a +ᵥ W_A) ∩ W') ≥ (3 / 2) * densSubspace W W_A`. -/
theorem subspace_density_increment_of_sparse_add {W_A : Finset (ι → ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {τ : ℝ} (hτ : 0 < τ)
    (hWA_sub : W_A ⊆ subspaceFinset W) (hWA_ne : W_A.Nonempty)
    (hsparse : (((subspaceFinset W) ∩ (W_A + W_A)).card : ℝ) <
      (1 - τ) * ((subspaceFinset W).card : ℝ)) :
    ∃ (W' : Submodule (ZMod 2) (ι → ZMod 2)) (a : ι → ZMod 2),
      W' ≤ W ∧ a ∈ W ∧
      ((Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) W' : ℕ) : ℝ) ≤
        8 * Real.log τ⁻¹ / densSubspace W W_A ^ 2 ∧
      (3 / 2 : ℝ) * densSubspace W W_A ≤
        densSubspace W' ((a +ᵥ W_A) ∩ subspaceFinset W') := by
  have hα'_pos : 0 < densSubspace W W_A := densSubspace_pos W hWA_ne
  have hsum_sub : W_A + W_A ⊆ subspaceFinset W := fun z hz => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    exact mem_subspaceFinset.mpr
      (W.add_mem (mem_subspaceFinset.mp (hWA_sub hu)) (mem_subspaceFinset.mp (hWA_sub hv)))
  set B : Finset (ι → ZMod 2) := subspaceFinset W \ (W_A + W_A)
  have hB_card : τ * ((subspaceFinset W).card : ℝ) < (B.card : ℝ) := by
    rw [Finset.inter_eq_right.mpr hsum_sub] at hsparse
    have hcast : (B.card : ℝ) + ((W_A + W_A).card : ℝ) = ((subspaceFinset W).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsum_sub
    linarith
  have hB_ne : B.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_le_of_lt (mul_nonneg hτ.le (Nat.cast_nonneg _)) hB_card
  have hτB : τ < densSubspace W B := by
    rw [densSubspace_eq, lt_div_iff₀ (Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos)]
    exact hB_card
  have hmass := fourier_mass_ge_of_disjoint_add hWA_sub Finset.sdiff_subset hB_ne
    fun x hx => (Finset.mem_sdiff.mp hx).2
  obtain ⟨hW'le, hcodim, a, haW, hinc⟩ := subspace_density_increment_of_large_fourier_mass
    hWA_sub hWA_ne Finset.sdiff_subset hB_ne (half_pos hα'_pos) hmass
  refine ⟨_, a, hW'le, haW, ?_, ?_⟩
  · have hlog_le : Real.log (densSubspace W B)⁻¹ ≤ Real.log τ⁻¹ :=
      Real.log_le_log (inv_pos.mpr (hτ.trans hτB))
        ((inv_le_inv₀ (hτ.trans hτB) hτ).mpr hτB.le)
    refine hcodim.trans ?_
    rw [show 2 * Real.log (densSubspace W B)⁻¹ / (densSubspace W W_A / 2) ^ 2 =
      8 * Real.log (densSubspace W B)⁻¹ / densSubspace W W_A ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · have h32 : densSubspace W W_A + densSubspace W W_A ^ 2 / 2 / densSubspace W W_A =
        (3 / 2 : ℝ) * densSubspace W W_A := by
      field_simp
      ring
    rwa [h32] at hinc

/-- Key real-log inequality for the small-`τ` branch (`0 < τ < α ≤ 1`):
`8 * ln(1 / τ) / α^2 ≤ 16 * log₂(2 / α) / τ^2`. -/
private theorem small_tau_step_codim_bound {α τ : ℝ} (hτ : 0 < τ) (hτα : τ < α) (hα1 : α ≤ 1) :
    8 * Real.log τ⁻¹ / α ^ 2 ≤ 16 * Real.logb 2 (2 / α) / τ ^ 2 := by
  have hα : 0 < α := hτ.trans hτα
  have hL1 : 1 ≤ Real.logb 2 (2 / α) := one_le_logb_two_div hα hα1
  have hlog_alpha : Real.log α⁻¹ ≤ Real.logb 2 (2 / α) :=
    (log_inv_le_log_two_div hα le_rfl).trans
      (log_le_logb_two ((one_le_div hα).mpr (by linarith)))
  have hsplit : Real.log τ⁻¹ = Real.log α⁻¹ + Real.log (α / τ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog_x : Real.log (α / τ) * τ ^ 2 ≤ α ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hα hτ)) (sq_nonneg τ)
    rw [sub_mul, div_mul_eq_mul_div, show α * τ ^ 2 / τ = α * τ by field_simp] at h1
    nlinarith
  have h1 : Real.log α⁻¹ * τ ^ 2 ≤ Real.logb 2 (2 / α) * α ^ 2 :=
    mul_le_mul hlog_alpha (pow_le_pow_left₀ hτ.le hτα.le 2) (sq_nonneg τ) (by linarith)
  rw [div_le_div_iff₀ (sq_pos_of_pos hα) (sq_pos_of_pos hτ), hsplit]
  nlinarith [sq_nonneg α]

/-- Total codimension bound for the small-`τ` Chang density-increment loop (`0 < τ < α ≤ 1`):
`(ln(α₀⁻¹) / ln(3/2)) * ⌊16 log₂(2/α) / τ²⌋ ≤ sandersApproxBogolyubovConst * τ⁻¹² * (log₂(2/α))⁴`.
-/
private theorem small_tau_total_codim_bound {α α₀ τ : ℝ}
    (hα : 0 < α) (hα₀ : α ≤ α₀) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    (Real.log α₀⁻¹ / Real.log (1 + 1 / 2 : ℝ)) *
        ((Nat.floor (16 * Real.logb 2 (2 / α) / τ ^ 2) : ℕ) : ℝ) ≤
      sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (Real.logb 2 (2 / α)) ^ 4 := by
  set L := Real.logb 2 (2 / α)
  have hL1 : 1 ≤ L := one_le_logb_two_div hα hα1
  have hlog32 : Real.log 2 ≤ 2 * Real.log (1 + 1 / 2 : ℝ) := by
    have hsq : Real.log ((1 + 1 / 2 : ℝ) ^ 2) = 2 * Real.log (1 + 1 / 2 : ℝ) := by
      rw [Real.log_pow]
      norm_num
    exact hsq ▸ Real.log_le_log two_pos (by norm_num)
  have hsteps : Real.log α₀⁻¹ / Real.log (1 + 1 / 2 : ℝ) ≤ 2 * L := by
    have hnum := log_inv_le_log_two_div hα hα₀
    rw [div_le_iff₀ (Real.log_pos (by norm_num)), show L = Real.log (2 / α) / Real.log 2 from rfl,
      mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_pos one_lt_two,
      Real.log_nonneg ((one_le_div hα).mpr (by linarith : α ≤ 2))]
  have hprod : (Real.log α₀⁻¹ / Real.log (1 + 1 / 2 : ℝ)) *
      ((Nat.floor (16 * L / τ ^ 2) : ℕ) : ℝ) ≤ 32 * τ⁻¹ ^ 2 * L ^ 2 := by
    refine (mul_le_mul hsteps (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
      (by positivity)).trans_eq ?_
    rw [inv_pow]
    ring
  have hL24 : L ^ 2 ≤ L ^ 4 := by nlinarith [one_le_pow₀ (n := 2) hL1, sq_nonneg L]
  rw [sandersApproxBogolyubovConst_eq]
  refine hprod.trans ?_
  gcongr
  norm_num

/-- **Small-error branch (`0 < τ < α`) of Sanders's approximate Bogolyubov lemma**, via
exact-subspace Chang density increment (`Sifting.lean`), yielding an unshifted subspace
`V ≤ ι → ZMod 2` (`b = 0`) with `|V ∩ (A + A)| ≥ (1 - τ) |V|`. -/
theorem sanders_approximate_bogolyubov_f2_of_lt {A : Finset (ι → ZMod 2)} {α τ : ℝ}
    (hA : α * (2 : ℝ) ^ Fintype.card ι ≤ (A.card : ℝ)) (hτ : 0 < τ) (hτα : τ < α) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2),
      ((Fintype.card ι - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (Real.logb 2 (2 / α)) ^ 4 ∧
      (1 - τ) * ((subspaceFinset V).card : ℝ) ≤
        (((subspaceFinset V) ∩ (A + A)).card : ℝ) := by
  have hα : 0 < α := hτ.trans hτα
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hA_ne : A.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hα h2pos) hA))
  have hα₀_ge : α ≤ densSubspace (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) A := by
    rw [densSubspace_eq, card_subspaceFinset, finrank_top, Module.finrank_fintype_fun_eq_card,
      Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ h2pos]
    exact hA
  have hα1 : α ≤ 1 := hα₀_ge.trans (densSubspace_le_one fun _ _ => by simp)
  set D : ℕ := Nat.floor (16 * Real.logb 2 (2 / α) / τ ^ 2)
  obtain ⟨res⟩ := exists_subspace_density_increment_or_property
    (W₀ := (⊤ : Submodule (ZMod 2) (ι → ZMod 2)))
    (fun _ A' => ∃ c : ι → ZMod 2, A' ⊆ c +ᵥ A)
    (fun W A' => (1 - τ) * ((subspaceFinset W).card : ℝ) ≤
      (((subspaceFinset W) ∩ (A' + A')).card : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 2) D (fun _ _ => by simp) hA_ne
    ⟨0, fun x hx => Finset.mem_vadd_finset.mpr ⟨x, hx, zero_vadd _ _⟩⟩
    fun W A' _ hA'_sub ⟨c, hc⟩ hdens hnotP => by
      have hα'_ge : α ≤ densSubspace W A' := hα₀_ge.trans hdens
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <| by
        have hpos : 0 < densSubspace W A' := hα.trans_le hα'_ge
        rw [densSubspace_eq, div_pos_iff_of_pos_right
          (Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos)] at hpos
        exact hpos
      obtain ⟨W', a, hW'le, -, hcod, hinc⟩ :=
        subspace_density_increment_of_sparse_add hτ hA'_sub hA'_ne (not_le.mp hnotP)
      have hcod_D : Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) W' ≤ D := by
        have hlog_nn : 0 ≤ Real.log τ⁻¹ :=
          Real.log_nonneg ((one_le_inv₀ hτ).mpr (by linarith))
        exact Nat.le_floor (hcod.trans <|
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hα)
            (pow_le_pow_left₀ hα.le hα'_ge 2)).trans (small_tau_step_codim_bound hτ hτα hα1))
      refine ⟨W', (a +ᵥ A') ∩ subspaceFinset W', hW'le, Finset.inter_subset_right,
        ⟨a + c, fun x hx => ?_⟩, hcod_D, by linarith⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hx).1
      obtain ⟨z, hz, rfl⟩ := Finset.mem_vadd_finset.mp (hc hy)
      exact Finset.mem_vadd_finset.mpr ⟨z, hz, by simp [vadd_eq_add, add_assoc]⟩
  refine ⟨res.subspace, ?_, ?_⟩
  · have hres := res.codim_real_le
    rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hres
    exact hres.trans (small_tau_total_codim_bound hα hα₀_ge hα1 hτ)
  · obtain ⟨c, hc⟩ := res.inv
    have hadd_sub : res.subset + res.subset ⊆ A + A :=
      (Finset.add_subset_add hc hc).trans_eq (vadd_add_vadd_zmod2 c A A)
    exact res.prop.trans (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.inter_subset_inter Subset.rfl hadd_sub)))

end SubspaceFourierHelpers

/-! ### Sanders approximate Bogolyubov and dense Bogolyubov-Ruzsa theorems -/

section SandersDense

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In characteristic 2, the coset-intersection count `|(b +ᵥ V) ∩ B|` equals `|V ∩ (b +ᵥ B)|`.
-/
theorem card_vadd_subspace_inter_eq (V : Submodule (ZMod 2) (ι → ZMod 2))
    (B : Finset (ι → ZMod 2)) (b : ι → ZMod 2) :
    ((b +ᵥ subspaceFinset V) ∩ B).card = (subspaceFinset V ∩ (b +ᵥ B)).card := by
  refine Finset.card_bij (fun x _ => b + x) ?_ (fun _ _ _ _ h => add_left_cancel h) ?_
  · intro x hx
    obtain ⟨hxV, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_vadd_finset.mp hxV
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_vadd_finset.mpr ⟨b + v, hxB, rfl⟩⟩
    simpa only [vadd_eq_add, ← add_assoc, add_self_zmod2, zero_add] using hv
  · intro v hv
    obtain ⟨hvV, hvB⟩ := Finset.mem_inter.mp hv
    obtain ⟨u, huB, hbu⟩ := Finset.mem_vadd_finset.mp hvB
    have hbv : b + v = u := by
      rw [← hbu, vadd_eq_add, ← add_assoc, add_self_zmod2, zero_add]
    exact ⟨b + v, Finset.mem_inter.mpr
      ⟨Finset.mem_vadd_finset.mpr ⟨v, hvV, rfl⟩, hbv ▸ huB⟩,
      by rw [← add_assoc, add_self_zmod2, zero_add]⟩

/-- Real-logarithm arithmetic bounding the Chang codimension in the `α ≤ τ ≤ 1` branch by
`sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (log₂ (2 / α)) ^ 4`. -/
private theorem large_tau_codim_bound {α α₀ τ β : ℝ} {t : ℕ}
    (hα : 0 < α) (hα₀ : α ≤ α₀) (hα₀1 : α₀ ≤ 1) (hατ : α ≤ τ) (hτ1 : τ ≤ 1)
    (ht : (t : ℝ) ≤ 3 * Real.logb 2 (2 / α))
    (hβ : (1 / 2 : ℝ) * α₀ ^
      ⌈256 * ((max 1 ⌈Real.log α₀⁻¹⌉₊ : ℕ) : ℝ) * (t : ℝ) ^ 2 / (τ / 2) ^ 2⌉₊ ≤ β) :
    2 * Real.log β⁻¹ / (1 / 2 : ℝ) ^ 2 ≤
      sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (Real.logb 2 (2 / α)) ^ 4 := by
  set L := Real.logb 2 (2 / α)
  set q : ℝ := ((max 1 ⌈Real.log α₀⁻¹⌉₊ : ℕ) : ℝ)
  set r : ℝ := 256 * q * (t : ℝ) ^ 2 / (τ / 2) ^ 2
  have hα₀_pos : 0 < α₀ := hα.trans_le hα₀
  have hτ_pos : 0 < τ := hα.trans_le hατ
  have hL1 : 1 ≤ L := one_le_logb_two_div hα (hα₀.trans hα₀1)
  have hlog_α₀_nn : 0 ≤ Real.log α₀⁻¹ := Real.log_nonneg ((one_le_inv₀ hα₀_pos).mpr hα₀1)
  have hlog_α₀ : Real.log α₀⁻¹ ≤ L :=
    (log_inv_le_log_two_div hα hα₀).trans (log_le_logb_two ((one_le_div hα).mpr (by linarith)))
  have hq_le : q ≤ 2 * L := by
    rw [show q = max 1 (⌈Real.log α₀⁻¹⌉₊ : ℝ) by simp [q]]
    exact max_le (by linarith) ((Nat.ceil_lt_add_one hlog_α₀_nn).le.trans (by linarith))
  have h1le {n : ℕ} : (1 : ℝ) ≤ L ^ n / τ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hτ_pos)).mpr (by nlinarith [one_le_pow₀ (n := n) hL1])
  have hk_le : (⌈r⌉₊ : ℝ) ≤ 18433 * (L ^ 3 / τ ^ 2) := by
    have ht2 : (t : ℝ) ^ 2 ≤ 9 * L ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
    have hr_le : r ≤ 18432 * (L ^ 3 / τ ^ 2) := by
      rw [show r = 1024 * q * (t : ℝ) ^ 2 / τ ^ 2 by ring, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith [mul_le_mul hq_le ht2 (sq_nonneg _) (by positivity)]) (sq_nonneg τ)
    linarith [h1le (n := 3), (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ r)).le]
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h1 : Real.log β⁻¹ ≤ Real.log 2 + (⌈r⌉₊ : ℝ) * Real.log α₀⁻¹ :=
    (Real.log_le_log (inv_pos.mpr hβ_pos) (((inv_le_inv₀ hβ_pos (by positivity)).mpr hβ).trans_eq
      (by rw [mul_inv, inv_div, div_one, ← inv_pow]))).trans_eq
      (by rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow])
  rw [sandersApproxBogolyubovConst_eq, inv_pow,
    show 2 * Real.log β⁻¹ / (1 / 2 : ℝ) ^ 2 = 8 * Real.log β⁻¹ by ring]
  nlinarith [mul_le_mul hk_le hlog_α₀ hlog_α₀_nn (by positivity), Real.log_two_lt_d9, h1le (n := 4),
    show (0 : ℝ) ≤ L ^ 4 / τ ^ 2 by positivity,
    show 18433 * (L ^ 3 / τ ^ 2) * L = 18433 * (L ^ 4 / τ ^ 2) by ring,
    show (2 : ℝ) ^ 18 * (L ^ 4 / τ ^ 2) = (2 : ℝ) ^ 18 * (τ ^ 2)⁻¹ * L ^ 4 by ring]

/-- Large-error branch (`α ≤ τ ≤ 1`) of Sanders's approximate Bogolyubov lemma
(Kelley and Meka 2023, Theorem 1.11, p. 4; [Lovett][Lovett2015], Section 5), combining
`lovett_near_invariant_set` (`AlmostPeriodicity.lean`) with Fourier subspace smoothing and Chang's
lemma (`LargeSpectrum.lean`). -/
private theorem sanders_approximate_bogolyubov_f2_of_le {A : Finset (ι → ZMod 2)} {α τ : ℝ}
    (hα : 0 < α) (hA : α * (2 : ℝ) ^ Fintype.card ι ≤ (A.card : ℝ))
    (hατ : α ≤ τ) (hτ1 : τ ≤ 1) :
    ∃ (V : Submodule (ZMod 2) (ι → ZMod 2)) (b : ι → ZMod 2),
      ((Fintype.card ι - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (Real.logb 2 (2 / α)) ^ 4 ∧
      (1 - τ) * ((subspaceFinset V).card : ℝ) ≤
        (((b +ᵥ subspaceFinset V) ∩ (A + A)).card : ℝ) := by
  have hτ : 0 < τ := hα.trans_le hατ
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hcardG : (Fintype.card (ι → ZMod 2) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by simp [ZMod.card]
  set α₀ : ℝ := (A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι
  have hα₀ : α ≤ α₀ := (le_div_iff₀ h2pos).mpr hA
  have hα₀_pos : 0 < α₀ := hα.trans_le hα₀
  have hα₀1 : α₀ ≤ 1 := (div_le_one h2pos).mpr (hcardG ▸ Nat.cast_le.mpr (Finset.card_le_univ A))
  have hA_ne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by nlinarith))
  set t : ℕ := ⌈Real.logb 2 (2 / (τ * α₀))⌉₊
  have ht_le : (t : ℝ) ≤ 3 * Real.logb 2 (2 / α) := by
    have hL1 := one_le_logb_two_div hα (hα₀.trans hα₀1)
    have harg : 2 / (τ * α₀) ≤ (2 / α) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (mul_pos hτ hα₀_pos) (sq_pos_of_pos hα)]
      nlinarith [mul_le_mul hατ hα₀ hα.le hτ.le]
    have hlog_le := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg).trans_eq
      (by rw [Real.logb_pow, Nat.cast_ofNat])
    linarith [(Nat.ceil_lt_add_one
      (zero_le_one.trans (one_le_logb_two_div (mul_pos hτ hα₀_pos) (by nlinarith)))).le]
  obtain ⟨X, h0X, _, hX_card, hX_near⟩ := lovett_near_invariant_set hα₀_pos
    (by rw [hcardG, div_mul_cancel₀ _ h2pos.ne']) t (half_pos hτ)
  have hhalf_t : (1 / 2 : ℝ) ^ t / α₀ ≤ τ / 2 := by
    rw [div_le_iff₀ hα₀_pos, one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity),
      show (τ / 2 * α₀)⁻¹ = 2 / (τ * α₀) by field_simp, ← Real.rpow_natCast 2 t]
    exact (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _))
  set V := Cslib.BitString.orthogonal
    (Submodule.span (ZMod 2) (largeSpecZMod2 X (1 / 2) : Set (ι → ZMod 2)))
  set ind2A : (ι → ZMod 2) → ℝ := fun x => if x ∈ A + A then 1 else 0
  have hnear_conv : 1 - τ / 2 ≤ 𝔼 a ∈ A, (convSet X)^[t] (convSet A ind2A) a := by
    simp_rw [convSet_iterate_eq_expect_piFinset, convSet_apply]
    rw [Finset.expect_comm]
    refine (Finset.expect_const (Fintype.piFinset_nonempty.mpr fun _ => ⟨0, h0X⟩) _).symm.trans_le
      (Finset.expect_le_expect fun u hu =>
        (hX_near (Finset.mem_nsmul.mpr
          ⟨fun i => ⟨u i, Fintype.mem_piFinset.mp hu i⟩, List.sum_ofFn⟩)).trans_eq <|
          Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
            congrArg ind2A (by abel))
  have hfour : |𝔼 a ∈ A, (convSet X)^[t] (convSet A ind2A) a -
      𝔼 a ∈ A, convSubspace V ((convSet X)^[t] (convSet A ind2A)) a| ≤ (1 / 2 : ℝ) ^ t / α₀ :=
    (expect_conv_subspace_fourier_diff_le hA_ne X V ind2A t (by norm_num) fun r hr => by
      rw [Cslib.BitString.orthogonal_orthogonal]
      exact Submodule.subset_span hr).trans <|
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (Finset.expect_le (Finset.univ_nonempty (α := ι → ZMod 2)) fun x _ => by
          by_cases hx : x ∈ A + A <;> simp [ind2A, hx])) hα₀_pos.le
  obtain ⟨b, hb⟩ := exists_coset_expect_ge_of_expect_convSubspace_ge hA_ne ⟨0, h0X⟩ V ind2A t
    (c := 1 - τ) (by linarith [(abs_le.mp hfour).2])
  rw [← densSubspace_vadd_inter_eq_expect, Finset.inter_comm, densSubspace_eq,
    ← card_vadd_subspace_inter_eq,
    le_div_iff₀ (Nat.cast_pos.mpr (subspaceFinset_nonempty V).card_pos)] at hb
  exact ⟨V, b, (chang_codim_orthogonal_largeSpec_le ⟨0, h0X⟩ (by norm_num)).trans
    (large_tau_codim_bound hα hα₀ hα₀1 hατ hτ1 ht_le
      ((le_div_iff₀ h2pos).mpr (hcardG ▸ hX_card))), hb⟩

/-- **Sanders approximate Bogolyubov / invariance lemma in `𝔽₂^ι`** ([Sanders][Sanders2012],
Section 10 and Appendix A; Kelley and Meka 2023, Theorem 1.11, p. 4): for any
`A ⊆ ι → ZMod 2` of density at least `α > 0` and any `τ > 0`, there exist a subspace
`V ≤ ι → ZMod 2` of codimension at most
`sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (log₂ (2 / α)) ^ 4` and a shift `b : ι → ZMod 2`
such that `|(b +ᵥ V) ∩ (A + A)| ≥ (1 - τ) * |V|`. -/
theorem sanders_approximate_bogolyubov_f2 {A : Finset (ι → ZMod 2)} {α τ : ℝ}
    (hα : 0 < α) (hA : α * (2 : ℝ) ^ Fintype.card ι ≤ (A.card : ℝ)) (hτ : 0 < τ) :
    ∃ (V : Submodule (ZMod 2) (ι → ZMod 2)) (b : ι → ZMod 2),
      ((Fintype.card ι - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (Real.logb 2 (2 / α)) ^ 4 ∧
      (1 - τ) * ((subspaceFinset V).card : ℝ) ≤
        (((b +ᵥ subspaceFinset V) ∩ (A + A)).card : ℝ) := by
  by_cases hτ1 : 1 < τ
  · refine ⟨⊤, 0, ?_, (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)⟩
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Nat.sub_self, Nat.cast_zero,
      sandersApproxBogolyubovConst_eq]
    positivity
  push Not at hτ1
  by_cases hτα : τ < α
  · obtain ⟨V, hcod, hdens⟩ := sanders_approximate_bogolyubov_f2_of_lt hA hτ hτα
    exact ⟨V, 0, hcod, by simpa only [Finset.vadd_finset_def, zero_vadd, Finset.image_id'] using
      hdens⟩
  exact sanders_approximate_bogolyubov_f2_of_le hα hA (not_lt.mp hτα) hτ1

/-- **Sanders's quasi-polynomial Bogolyubov-Ruzsa theorem (dense `𝔽₂^ι` form)**
([Sanders][Sanders2012], Appendix A, Theorem A.1, pp. 25-27): for any `A ⊆ ι → ZMod 2` of density
at least `α > 0`, there exists a subspace `V ≤ ι → ZMod 2` with `subspaceFinset V ⊆ 4 • A` and
`codim(V) ≤ sandersBogolyubovDenseConst * (log₂ (2 / α)) ^ 4`. -/
theorem sanders_bogolyubov_ruzsa_dense {A : Finset (ι → ZMod 2)} {α : ℝ}
    (hα : 0 < α) (hA : α * (2 : ℝ) ^ Fintype.card ι ≤ (A.card : ℝ)) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2),
      subspaceFinset V ⊆ 4 • A ∧
      ((Fintype.card ι - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersBogolyubovDenseConst * (Real.logb 2 (2 / α)) ^ 4 := by
  obtain ⟨V, b, hcod, hdens⟩ :=
    sanders_approximate_bogolyubov_f2 hα hA (τ := 1 / 4) (by norm_num)
  rw [card_vadd_subspace_inter_eq, ← two_nsmul] at hdens
  refine ⟨V, (subspace_subset_four_nsmul_of_coset_density_gt_half V A b (ρ := 1 - 1 / 4)
    (by norm_num) hdens).1, ?_⟩
  refine hcod.trans_eq ?_
  rw [sandersApproxBogolyubovConst_eq, sandersBogolyubovDenseConst_eq]
  ring

end SandersDense

/-! ### Small-doubling Bogolyubov-Ruzsa, QPFR corollaries, BSG extraction, and BitString transport
-/

section SmallDoublingAndCorollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sanders's quasi-polynomial Bogolyubov-Ruzsa theorem (small-doubling `𝔽₂^ι` form)**
([Sanders][Sanders2012], Theorem 11.1, p. 23, and Corollary A.2, p. 26; [Lovett][Lovett2015],
Theorem 1.4, p. 3): if `A ⊆ ι → ZMod 2` is nonempty with `|A + A| ≤ K * |A|`, then there exists a
subspace `V ≤ ι → ZMod 2` with `subspaceFinset V ⊆ 4 • A` and
`|V| ≥ 2 ^ (-(sandersBogolyubovDoublingConst * (log₂ (2 * K)) ^ 4)) * |A|`. -/
theorem sanders_bogolyubov_ruzsa_doubling {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2),
      subspaceFinset V ⊆ 4 • A ∧
      (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4)) * (A.card : ℝ) ≤
        ((subspaceFinset V).card : ℝ) := by
  have hK1 : 1 ≤ K := one_le_doubling_const hA hK
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨M⟩ := exists_minimal_linear_freiman_model hA 8
  set α : ℝ := K ^ (-(16 : ℤ))
  have hα_pos : 0 < α := zpow_pos hKpos _
  have hdens : α * (2 : ℝ) ^ Fintype.card (Fin M.dim) ≤ ((A.image M.hom).card : ℝ) := by
    have h0 := M.density_ge_of_doubling (by omega : 1 ≤ 8) hK
    simpa only [Fintype.card_fin, α, show (-((2 * 8 : ℕ) : ℤ)) = -(16 : ℤ) from rfl] using h0
  obtain ⟨W, hW_sub, hW_cod⟩ := sanders_bogolyubov_ruzsa_dense hα_pos hdens
  obtain ⟨V, hV_sub, hV_fin⟩ :=
    subspace_pullback_of_linear_freiman_8_model M.hom M.injOn_nsmul W hW_sub
  refine ⟨V, hV_sub, ?_⟩
  have hlog_le : Real.logb 2 (2 / α) ≤ 16 * Real.logb 2 (2 * K) := by
    have harg : 2 / α ≤ (2 * K) ^ 16 := by
      rw [show α = (K ^ 16)⁻¹ by simp [α, zpow_neg], div_inv_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 16) (by positivity)
    exact (Real.logb_le_logb_of_le one_lt_two (by positivity) harg).trans_eq <| by
      rw [Real.logb_pow]
      norm_num
  have hcod_K : ((M.dim - Module.finrank (ZMod 2) W : ℕ) : ℝ) ≤
      sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4 := by
    rw [Fintype.card_fin] at hW_cod
    have hnn : 0 ≤ Real.logb 2 (2 / α) := Real.logb_nonneg one_lt_two (by
      rw [show α = (K ^ 16)⁻¹ by simp [α, zpow_neg], div_inv_eq_mul]
      linarith [one_le_pow₀ (n := 16) hK1])
    have hpow4 : (Real.logb 2 (2 / α)) ^ 4 ≤ (16 : ℝ) ^ 4 * (Real.logb 2 (2 * K)) ^ 4 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hnn hlog_le 4
    refine hW_cod.trans ?_
    rw [sandersBogolyubovDenseConst_eq, sandersBogolyubovDoublingConst_eq]
    have hC : (2 : ℝ) ^ 22 * (16 : ℝ) ^ 4 = (2 : ℝ) ^ 38 := by norm_num
    nlinarith
  have hW_fin_le : Module.finrank (ZMod 2) W ≤ M.dim := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le W
  have hA_le_2m : (A.card : ℝ) ≤ (2 : ℝ) ^ M.dim := by
    have h1 : (A.image M.hom).card ≤ 2 ^ M.dim := by
      simpa [ZMod.card] using Finset.card_le_univ (A.image M.hom)
    rw [M.card_image (by omega : 1 ≤ 8)] at h1
    exact_mod_cast h1
  have h2pow : (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4)) *
      (2 : ℝ) ^ M.dim ≤ ((subspaceFinset V).card : ℝ) := by
    rw [card_subspaceFinset, hV_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hexp : (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4)) ≤
        (2 : ℝ) ^ (-((M.dim - Module.finrank (ZMod 2) W : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hcod_K)
    refine (mul_le_mul_of_nonneg_right hexp (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast (2 : ℝ) M.dim, ← Real.rpow_add two_pos, ← Real.rpow_natCast (2 : ℝ)]
    congr 1
    rw [Nat.cast_sub hW_fin_le]
    ring
  exact (mul_le_mul_of_nonneg_left hA_le_2m (by positivity)).trans h2pow

/-- **Bundled Sanders QPFR coset cover and shifted small-span extraction** combining
`sanders_bogolyubov_ruzsa_doubling` with
`exists_coset_cover_and_small_span_of_subspace_in_four_nsmul`. -/
theorem exists_sanders_qpfr_cover_and_span {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    Nonempty (CosetCoverAndSmallSpan A
      ((2 : ℝ) ^ (sandersQPFRConst * (Real.logb 2 (2 * K)) ^ 4))) := by
  have hK1 : 1 ≤ K := one_le_doubling_const hA hK
  have hL1 : 1 ≤ Real.logb 2 (2 * K) :=
    (Real.logb_self_eq_one one_lt_two).symm.trans_le
      (Real.logb_le_logb_of_le one_lt_two two_pos (by linarith))
  obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := sanders_bogolyubov_ruzsa_doubling hA hK
  set c : ℝ := (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos two_pos _
  have hc_le_half : c ≤ 1 / 2 := by
    have hexp : -(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4) ≤ -((1 : ℕ) : ℝ) := by
      have hL4 : 1 ≤ (Real.logb 2 (2 * K)) ^ 4 := one_le_pow₀ hL1
      rw [sandersBogolyubovDoublingConst_eq, Nat.cast_one]
      nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 38 by norm_num]
    simpa only [pow_one] using Real.two_rpow_le_half_pow 1 hexp
  obtain ⟨res⟩ :=
    exists_coset_cover_and_small_span_of_subspace_in_four_nsmul hK hc_pos V₀ hV₀_sub hV₀_card
  have hM_le : K ^ 5 / min c (1 / 2 : ℝ) ≤
      (2 : ℝ) ^ (sandersQPFRConst * (Real.logb 2 (2 * K)) ^ 4) := by
    rw [min_eq_left hc_le_half, div_eq_mul_inv, show c⁻¹ =
        (2 : ℝ) ^ (sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4) by
      rw [← Real.rpow_neg two_pos.le, neg_neg]]
    have hK5 : K ^ 5 ≤ (2 : ℝ) ^ (5 * (Real.logb 2 (2 * K)) ^ 4) := by
      have h1 : K ^ 5 ≤ (2 * K) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have h2 : (2 * K) ^ 5 = (2 : ℝ) ^ (5 * Real.logb 2 (2 * K)) := by
        rw [← Real.rpow_natCast (2 * K) 5,
          show (2 * K : ℝ) = (2 : ℝ) ^ Real.logb 2 (2 * K) from
            (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm,
          ← Real.rpow_mul two_pos.le, mul_comm]
        norm_num
      have h3 : 5 * Real.logb 2 (2 * K) ≤ 5 * (Real.logb 2 (2 * K)) ^ 4 := by
        have hL3 : 1 ≤ (Real.logb 2 (2 * K)) ^ 3 := one_le_pow₀ hL1
        nlinarith [show (Real.logb 2 (2 * K)) ^ 4 =
          Real.logb 2 (2 * K) * (Real.logb 2 (2 * K)) ^ 3 by ring]
      exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le one_le_two h3)
    refine (mul_le_mul_of_nonneg_right hK5 (by positivity)).trans ?_
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [sandersBogolyubovDoublingConst_eq, sandersQPFRConst_eq]
    have hL4 : 0 ≤ (Real.logb 2 (2 * K)) ^ 4 := by positivity
    nlinarith [show (5 : ℝ) + (2 : ℝ) ^ 38 ≤ (2 : ℝ) ^ 39 by norm_num]
  refine ⟨⟨res.subspace, res.translates, res.subset, res.shift, res.subspace_card_le,
    res.translates_subset, res.cover, res.translates_card_le.trans hM_le, res.subset_le,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (div_pos (pow_pos (zero_lt_one.trans_le hK1) 5) (lt_min hc_pos (by norm_num))) hM_le).trans
      res.subset_card_ge, res.span_shift_card_le⟩⟩

/-- **Sanders's quasi-polynomial Freiman-Ruzsa (QPFR) coset-cover theorem**
([Sanders][Sanders2012], Corollary A.2; [Lovett][Lovett2015], Theorem 1.3): if `A ⊆ ι → ZMod 2` is
nonempty with `|A + A| ≤ K * |A|`, then `A` is covered by at most
`2 ^ (sandersQPFRConst * (log₂ (2 * K)) ^ 4)` translates of a subspace `V ≤ ι → ZMod 2` with
`|V| ≤ |A|`. -/
theorem sanders_qpfr_coset_cover {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (V : Submodule (ZMod 2) (ι → ZMod 2)) (T : Finset (ι → ZMod 2)),
      (subspaceFinset V).card ≤ A.card ∧
      A ⊆ T + subspaceFinset V ∧
      (T.card : ℝ) ≤ (2 : ℝ) ^ (sandersQPFRConst * (Real.logb 2 (2 * K)) ^ 4) := by
  obtain ⟨res⟩ := exists_sanders_qpfr_cover_and_span hA hK
  exact ⟨res.subspace, res.translates, res.subspace_card_le, res.cover, res.translates_card_le⟩

/-- **Sanders's quasi-polynomial Freiman-Ruzsa (QPFR) large-subset small-span theorem**
([Lovett][Lovett2015], Theorem 1.3, p. 3, with the `|V| ≤ |A|` shrinking fix; the shift `s` also
resolves the `0 ∉ A` singleton obstruction where `A = {e₀}` has `|Span(A)| = 2 > 1 = |A|`): if
`A ⊆ ι → ZMod 2` is nonempty with `|A + A| ≤ K * |A|`, then there exist `A₀ ⊆ A` and
`s : ι → ZMod 2` such that `|A₀| ≥ 2 ^ (-(sandersQPFRConst * (log₂ (2 * K)) ^ 4)) * |A|` and
`|Span(s +ᵥ A₀)| ≤ |A|`. -/
theorem sanders_qpfr_subset_span {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {K : ℝ} (hK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (A₀ : Finset (ι → ZMod 2)) (s : ι → ZMod 2),
      A₀ ⊆ A ∧
      (2 : ℝ) ^ (-(sandersQPFRConst * (Real.logb 2 (2 * K)) ^ 4)) * (A.card : ℝ) ≤ (A₀.card : ℝ) ∧
      (subspaceFinset
        (Submodule.span (ZMod 2) ((s +ᵥ A₀ : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)))).card ≤
          A.card := by
  obtain ⟨res⟩ := exists_sanders_qpfr_cover_and_span hA hK
  refine ⟨res.subset, res.shift, res.subset_le, ?_, res.span_shift_card_le⟩
  simpa only [Real.rpow_neg two_pos.le, inv_mul_eq_div] using res.subset_card_ge

/-- **BSG + Bogolyubov-Ruzsa high-energy subspace extraction**: composing
`Cslib.balog_szemeredi_gowers_explicit` with `sanders_bogolyubov_ruzsa_doubling`, any nonempty
`A ⊆ ι → ZMod 2` with `addEnergy A A ≥ ξ * |A| ^ 3` (`ξ > 0`) has a subspace `V ≤ ι → ZMod 2`
contained in `4 • A` of size at least
`2 ^ (-(sandersBSGConst * (log₂ (2 / ξ)) ^ 4)) * |A|`. -/
theorem exists_subspace_of_high_addEnergy {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {ξ : ℝ} (hξ : 0 < ξ) (hE : ξ * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ V : Submodule (ZMod 2) (ι → ZMod 2),
      subspaceFinset V ⊆ 4 • A ∧
      (2 : ℝ) ^ (-(sandersBSGConst * (Real.logb 2 (2 / ξ)) ^ 4)) * (A.card : ℝ) ≤
        ((subspaceFinset V).card : ℝ) := by
  have hE_le : Finset.addEnergy A A ≤ A.card ^ 3 := by
    simpa only [min_self, pow_succ, pow_zero, one_mul] using
      Cslib.Combinatorics.Additive.addEnergy_le_card_mul_card_mul_min A A
  have hξ1 : ξ ≤ 1 := le_of_mul_le_mul_right
    (hE.trans (by exact_mod_cast hE_le) |>.trans_eq (one_mul _).symm)
    (pow_pos (Nat.cast_pos.mpr hA.card_pos) 3)
  have hL1 : 1 ≤ Real.logb 2 (2 / ξ) := one_le_logb_two_div hξ hξ1
  obtain ⟨A', hA'_sub, hA'_card, hA'_dbl⟩ := Cslib.balog_szemeredi_gowers_explicit A hξ hE
  rw [finset_sub_eq_add_zmod2] at hA'_dbl
  have hA'_ne : A'.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA'_card))
  set K : ℝ := 16384 * ξ⁻¹ ^ 4
  obtain ⟨V, hV_sub, hV_card⟩ := sanders_bogolyubov_ruzsa_doubling hA'_ne hA'_dbl
  refine ⟨V, hV_sub.trans (Finset.nsmul_subset_nsmul_left hA'_sub), ?_⟩
  have hlogK : Real.logb 2 (2 * K) ≤ 15 * Real.logb 2 (2 / ξ) := by
    have h2K : 2 * K ≤ (2 / ξ) ^ 15 := by
      have hK_eq : 2 * K = (2 : ℝ) ^ 15 * ξ⁻¹ ^ 4 := by
        dsimp only [K]
        ring
      rw [hK_eq, div_pow, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ((one_le_inv₀ hξ).mpr hξ1) (by omega : 4 ≤ 15)) (by positivity)
    exact (Real.logb_le_logb_of_le one_lt_two (by positivity) h2K).trans_eq <| by
      rw [Real.logb_pow]
      norm_num
  have hqtr : (2 : ℝ) ^ (-(2 * (Real.logb 2 (2 / ξ)) ^ 4)) ≤ (1 / 4 : ℝ) * ξ := by
    have h1 : (2 : ℝ) ^ (-(2 * (Real.logb 2 (2 / ξ)) ^ 4)) ≤
        (2 : ℝ) ^ (-(2 * Real.logb 2 (2 / ξ))) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by
        have hL3 : 1 ≤ (Real.logb 2 (2 / ξ)) ^ 3 := one_le_pow₀ hL1
        nlinarith [show (Real.logb 2 (2 / ξ)) ^ 4 =
          Real.logb 2 (2 / ξ) * (Real.logb 2 (2 / ξ)) ^ 3 by ring])
    have h2 : (2 : ℝ) ^ (-(2 * Real.logb 2 (2 / ξ))) = (ξ / 2) ^ 2 := by
      rw [Real.rpow_neg two_pos.le, mul_comm, Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos one_lt_two.ne' (by positivity), Real.rpow_two, ← inv_pow, inv_div]
    exact h1.trans (h2 ▸ by nlinarith)
  have hexp_le : sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4 +
      2 * (Real.logb 2 (2 / ξ)) ^ 4 ≤ sandersBSGConst * (Real.logb 2 (2 / ξ)) ^ 4 := by
    have hK_nn : 0 ≤ Real.logb 2 (2 * K) :=
      Real.logb_nonneg one_lt_two (by linarith [one_le_doubling_const hA'_ne hA'_dbl])
    have hpow4 : (Real.logb 2 (2 * K)) ^ 4 ≤ (15 : ℝ) ^ 4 * (Real.logb 2 (2 / ξ)) ^ 4 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hK_nn hlogK 4
    rw [sandersBogolyubovDoublingConst_eq, sandersBSGConst_eq]
    have hL4 : 0 ≤ (Real.logb 2 (2 / ξ)) ^ 4 := by positivity
    nlinarith [show (2 : ℝ) ^ 38 * (15 : ℝ) ^ 4 + 2 ≤ (2 : ℝ) ^ 54 by norm_num]
  calc (2 : ℝ) ^ (-(sandersBSGConst * (Real.logb 2 (2 / ξ)) ^ 4)) * (A.card : ℝ)
      ≤ (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4 +
            2 * (Real.logb 2 (2 / ξ)) ^ 4)) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hexp_le)) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4)) *
          ((2 : ℝ) ^ (-(2 * (Real.logb 2 (2 / ξ)) ^ 4)) * (A.card : ℝ)) := by
        rw [neg_add, Real.rpow_add two_pos, mul_assoc]
    _ ≤ (2 : ℝ) ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4)) *
          (A'.card : ℝ) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hqtr (Nat.cast_nonneg _)).trans
          hA'_card) (by positivity)
    _ ≤ ((subspaceFinset V).card : ℝ) := hV_card

omit [DecidableEq ι] in
/-- **BitString `(ι → Bool)` transport of Sanders's dense Bogolyubov-Ruzsa theorem**: for any
`A ⊆ ι → Bool` of density at least `α > 0`, there exists a `Bool`-submodule `V ≤ ι → Bool`
contained in `4 • A` with codimension at most `sandersBogolyubovDenseConst * (log₂ (2 / α)) ^ 4`.
-/
theorem sanders_bogolyubov_ruzsa_bool {A : Finset (ι → Bool)} {α : ℝ}
    (hα : 0 < α) (hA : α * (2 : ℝ) ^ Fintype.card ι ≤ (A.card : ℝ)) :
    ∃ V : Submodule Bool (ι → Bool),
      (∀ v ∈ V, v ∈ (4 : ℕ) • A) ∧
      ((Fintype.card ι - Module.finrank Bool V : ℕ) : ℝ) ≤
        sandersBogolyubovDenseConst * (Real.logb 2 (2 / α)) ^ 4 := by
  classical
  let e : (ι → Bool) ↪ (ι → ZMod 2) := (Cslib.BitString.toZModSpace ι).toEquiv.toEmbedding
  have hAz : α * (2 : ℝ) ^ Fintype.card ι ≤ ((A.map e).card : ℝ) := by
    rwa [Finset.card_map]
  obtain ⟨W, hW_sub, hW_cod⟩ := sanders_bogolyubov_ruzsa_dense hα hAz
  let V : Submodule Bool (ι → Bool) := (Cslib.BitString.submoduleZModIso ι).symm W
  have hfin : Module.finrank Bool V = Module.finrank (ZMod 2) W := by
    rw [← finrank_submoduleZModIso, (submoduleZModIso ι).apply_symm_apply]
  refine ⟨V, fun v hv => ?_, hfin ▸ hW_cod⟩
  have hvW : Cslib.BitString.toZModSpace ι v ∈ 4 • (A.map e) :=
    hW_sub (mem_subspaceFinset.mpr ((Cslib.BitString.mem_submoduleZModIso_symm).mp hv))
  let φ : (ι → Bool) →+ (ι → ZMod 2) := (Cslib.BitString.toZModSpace ι).toAddEquiv.toAddMonoidHom
  have hmap_eq : A.map e = A.image φ := by
    ext z
    simp only [Finset.mem_map, Finset.mem_image, e, φ, Equiv.coe_toEmbedding,
      LinearEquiv.coe_toEquiv, AddEquiv.coe_toAddMonoidHom, LinearEquiv.coe_toAddEquiv]
    rfl
  rw [hmap_eq, ← Finset.image_nsmul φ A 4] at hvW
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hvW
  exact ((Cslib.BitString.toZModSpace ι).injective huv) ▸ hu

end SmallDoublingAndCorollaries

/-! ### Non-vacuity and boundary witnesses -/

-- Boundary witness (`n = 0`, `α = 1`): on `Fin 0 → ZMod 2`, `sanders_bogolyubov_ruzsa_dense`
-- produces a subspace `V ⊆ 4 • univ` with codimension `0`.
private example :
    ∃ V : Submodule (ZMod 2) (Fin 0 → ZMod 2),
      subspaceFinset V ⊆ 4 • (Finset.univ : Finset (Fin 0 → ZMod 2)) ∧
      ((Fintype.card (Fin 0) - Module.finrank (ZMod 2) V : ℕ) : ℝ) ≤
        sandersBogolyubovDenseConst * (Real.logb 2 (2 / (1 : ℝ))) ^ 4 :=
  sanders_bogolyubov_ruzsa_dense (A := Finset.univ) (α := 1) one_pos (by simp)

-- Boundary witness (`K = 1`): a singleton `{0} ⊆ Fin 2 → ZMod 2` satisfies
-- `sanders_qpfr_subset_span` with `K = 1`.
private example :
    ∃ (A₀ : Finset (Fin 2 → ZMod 2)) (s : Fin 2 → ZMod 2),
      A₀ ⊆ ({0} : Finset (Fin 2 → ZMod 2)) ∧
      (2 : ℝ) ^ (-(sandersQPFRConst * (Real.logb 2 (2 * (1 : ℝ))) ^ 4)) *
        (({0} : Finset (Fin 2 → ZMod 2)).card : ℝ) ≤ (A₀.card : ℝ) ∧
      (subspaceFinset
        (Submodule.span (ZMod 2) ((s +ᵥ A₀ : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)))).card
          ≤ ({0} : Finset (Fin 2 → ZMod 2)).card :=
  sanders_qpfr_subset_span (A := ({0} : Finset (Fin 2 → ZMod 2))) (Finset.singleton_nonempty 0)
    (K := 1) (by simp)

-- Shifted-span boundary witness (`0 ∉ A`, `K = 1`): on `A = {e₀} ⊆ Fin 2 → ZMod 2`,
-- `sanders_qpfr_subset_span` yields `A₀ = {e₀}` and forces the nonzero shift `s = e₀` so that
-- `|Span(s +ᵥ A₀)| = 1 ≤ |A|` (whereas `|Span(A)| = 2 > 1`).
private example :
    let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
    (0 : Fin 2 → ZMod 2) ∉ ({e₀} : Finset (Fin 2 → ZMod 2)) ∧
    ∃ (A₀ : Finset (Fin 2 → ZMod 2)) (s : Fin 2 → ZMod 2),
      A₀ = {e₀} ∧ s = e₀ ∧
      (2 : ℝ) ^ (-(sandersQPFRConst * (Real.logb 2 (2 * (1 : ℝ))) ^ 4)) *
        (({e₀} : Finset (Fin 2 → ZMod 2)).card : ℝ) ≤ (A₀.card : ℝ) ∧
      (subspaceFinset
        (Submodule.span (ZMod 2) ((s +ᵥ A₀ : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)))).card
          ≤ ({e₀} : Finset (Fin 2 → ZMod 2)).card := by
  intro e₀
  have he₀ : e₀ ≠ 0 := fun h =>
    (one_ne_zero : (1 : ZMod 2) ≠ 0)
      (by simpa only [e₀, Pi.single_eq_same, Pi.zero_apply] using congrFun h 0)
  refine ⟨by simpa only [Finset.mem_singleton] using he₀.symm, ?_⟩
  obtain ⟨A₀, s, hA₀_sub, hA₀_card, hspan⟩ :=
    sanders_qpfr_subset_span (A := ({e₀} : Finset (Fin 2 → ZMod 2)))
      (Finset.singleton_nonempty e₀) (K := 1) (by simp)
  have hA₀_ne : A₀.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA₀_card))
  have hA₀_eq : A₀ = {e₀} :=
    (Finset.subset_singleton_iff.mp hA₀_sub).resolve_left hA₀_ne.ne_empty
  have hs_eq : s = e₀ := by
    have hmem : s + e₀ ∈ Submodule.span (ZMod 2)
        ((s +ᵥ A₀ : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)) :=
      Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_vadd_finset.mpr ⟨e₀, hA₀_eq ▸ Finset.mem_singleton_self e₀, rfl⟩))
    have hbot : Submodule.span (ZMod 2)
        ((s +ᵥ A₀ : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)) = ⊥ := by
      rw [card_subspaceFinset, Finset.card_singleton] at hspan
      have hfr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          ((s +ᵥ A₀ : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2))) = 0 := by
        by_contra hnz
        have h2 : 2 ^ 1 ≤ 2 ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
            ((s +ᵥ A₀ : Finset (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2))) :=
          Nat.pow_le_pow_right two_pos (Nat.pos_of_ne_zero hnz)
        omega
      exact Submodule.finrank_eq_zero.mp hfr
    have h0 : s + e₀ = 0 := (Submodule.mem_bot (ZMod 2)).mp (hbot ▸ hmem)
    calc s = (s + e₀) + e₀ := by rw [add_assoc, add_self_zmod2, add_zero]
      _ = e₀ := by rw [h0, zero_add]
  exact ⟨A₀, s, hA₀_eq, hs_eq, hA₀_card, hspan⟩

-- BitString boundary witness (`α = 1`, `Fin 2 → Bool`) for `sanders_bogolyubov_ruzsa_bool`.
private example :
    ∃ V : Submodule Bool (Fin 2 → Bool),
      (∀ v ∈ V, v ∈ (4 : ℕ) • (Finset.univ : Finset (Fin 2 → Bool))) ∧
      ((Fintype.card (Fin 2) - Module.finrank Bool V : ℕ) : ℝ) ≤
        sandersBogolyubovDenseConst * (Real.logb 2 (2 / (1 : ℝ))) ^ 4 :=
  sanders_bogolyubov_ruzsa_bool (A := Finset.univ) (α := 1) one_pos (by simp; norm_num)

end Cslib.Combinatorics.Additive.BogolyubovRuzsa
