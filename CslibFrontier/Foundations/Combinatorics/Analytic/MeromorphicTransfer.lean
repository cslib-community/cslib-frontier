/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import CslibFrontier.Foundations.Combinatorics.Analytic.Pringsheim
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational and Meromorphic Dominant-Pole Transfer Theorems

This module formalizes rational and meromorphic coefficient-extraction transfer theorems and the
supercritical sequence schema, following Philippe Flajolet and Robert Sedgewick, *Analytic
Combinatorics* (Cambridge University Press, 2009), Chapters IV–V (exact theorem/page locators not
verified against a local copy of the printed text):

* **Negative-binomial pole expansion**
  (`Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_one_div_one_sub_div_pow`):
  `(1 - z / ρ) ^ (-(m + 1)) = ∑ C(n + m, m) * ρ⁻¹ ^ n * z ^ n` on `Metric.eball 0 ‖ρ‖ₑ`.
* **Meromorphic dominant-pole transfer**
  (`Cslib.Combinatorics.Analytic.meromorphic_poles_norm_sub_le`,
  `Cslib.Combinatorics.Analytic.meromorphic_poles_isBigO`,
  `Cslib.Combinatorics.Analytic.meromorphic_pole_order_isBigO`,
  `Cslib.Combinatorics.Analytic.meromorphic_simple_pole_norm_sub_le`,
  `Cslib.Combinatorics.Analytic.meromorphic_simple_pole_isBigO`,
  `Cslib.Combinatorics.Analytic.meromorphic_simple_pole_isEquivalent`):
  subtracting principal parts at poles inside `Metric.ball 0 r` leaves an exponentially decaying
  error `O(r⁻¹ ^ n)` (and exact asymptotic equivalence `~` for a unique simple dominant pole).
* **Quotient transfer and supercritical sequence schema**
  (`Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isBigO`,
  `Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isEquivalent`,
  `Cslib.Combinatorics.Analytic.supercritical_seq_asymptotics_of_ne_one`,
  `Cslib.Combinatorics.Analytic.supercritical_seq_asymptotics`):
  explicit simple-pole asymptotics for `A(z) / B(z)` and for `1 / (1 - G(z))` when `G` has
  nonnegative Taylor coefficients, `G(0) = 0`, `G(ρ) = 1`, and is aperiodic.
* **Classical combinatorial applications**:
  Fibonacci numbers (`Cslib.Combinatorics.Analytic.fib_asymptotics`), surjections / ordered Bell
  numbers (`Cslib.Combinatorics.Analytic.surjection_egf_asymptotics`), and derangements
  (`Cslib.Combinatorics.Analytic.derangement_egf_asymptotics`).

## Main results

* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_one_div_one_sub_div_pow`: Taylor expansion
  of `1 / (1 - z / ρ) ^ (m + 1)` on the disk of radius `‖ρ‖`.
* `Cslib.Combinatorics.Analytic.meromorphic_poles_norm_sub_le`: explicit Cauchy error bound
  `M / r ^ n` after subtracting a finite family of principal parts of arbitrary pole orders.
* `Cslib.Combinatorics.Analytic.meromorphic_poles_isBigO`: `O(r⁻¹ ^ n)` error bound for a finite
  family of dominant poles.
* `Cslib.Combinatorics.Analytic.meromorphic_pole_order_isBigO`: `O(r⁻¹ ^ n)` error bound for a
  higher-order dominant pole at `ρ`.
* `Cslib.Combinatorics.Analytic.meromorphic_simple_pole_norm_sub_le`: explicit `M / r ^ n` bound
  for a simple dominant pole `c / (1 - z / ρ)`.
* `Cslib.Combinatorics.Analytic.meromorphic_simple_pole_isBigO`: `O(r⁻¹ ^ n)` bound for a simple
  dominant pole `c / (1 - z / ρ)`.
* `Cslib.Combinatorics.Analytic.meromorphic_simple_pole_isEquivalent`: asymptotic equivalence
  `p.coeff n ~ c * ρ⁻¹ ^ n` for a simple dominant pole with `c ≠ 0` and `‖ρ‖ < r`.
* `Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isBigO`: `O(r⁻¹ ^ n)` transfer for a
  holomorphic quotient `A / B` with a unique simple zero `ρ` of `B` in `Metric.closedBall 0 r`.
* `Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isEquivalent`: asymptotic equivalence
  for `A / B` at a unique simple zero `ρ` of `B` when `A ρ ≠ 0`.
* `Cslib.Combinatorics.Analytic.ne_one_on_closedBall_of_aperiodic`: Daffodil-type strict
  dominance lemma showing an aperiodic nonnegative power series with `G 0 = 0` and `G ρ = 1`
  never takes value `1` elsewhere on `Metric.closedBall 0 ρ`.
* `Cslib.Combinatorics.Analytic.supercritical_seq_asymptotics_of_ne_one`: supercritical sequence
  transfer for `(1 - G(z))⁻¹` given an explicit zero-free radius `r ∈ (ρ, R')`.
* `Cslib.Combinatorics.Analytic.supercritical_seq_asymptotics`: full aperiodic supercritical
  sequence transfer for `(1 - G(z))⁻¹`, deriving `deriv G ρ ≠ 0` and a zero-free radius
  `r ∈ (ρ, R')` automatically.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesAt_fib`: analytic OGF power series
  `z / (1 - z - z ^ 2) = ∑ Nat.fib n * z ^ n` at `0`.
* `Cslib.Combinatorics.Analytic.fib_asymptotics`: `Nat.fib n = φ ^ n / √5 + O(r⁻¹ ^ n)` for all
  `r ∈ (φ⁻¹, φ)` and `Nat.fib n ~ φ ^ n / √5`.
* `Cslib.Combinatorics.Analytic.surjection_egf_asymptotics`: ordered Bell / surjection EGF
  asymptotics `[z ^ n] (2 - exp z)⁻¹ = (2 * log 2)⁻¹ * (log 2)⁻¹ ^ n + O(r⁻¹ ^ n)` for all
  `r ∈ (log 2, √((log 2) ^ 2 + (2 * π) ^ 2))`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesAt_derangements`: analytic EGF power series
  `exp (-z) / (1 - z) = ∑ (numDerangements n / n!) * z ^ n` at `0`.
* `Cslib.Combinatorics.Analytic.derangement_egf_asymptotics`: super-exponential convergence
  `numDerangements n / n! - exp (-1) = O(r⁻¹ ^ n)` for every `r > 1`.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, Chapters IV–V (exact theorem/page locators not verified against the printed text).
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal Real Nat

namespace Cslib.Combinatorics.Analytic

section PoleExpansion

/-- Negative-binomial power series expansion of `1 / (1 - z / ρ) ^ (m + 1)` centered at `0` on
the open disk of radius `‖ρ‖`. -/
theorem hasFPowerSeriesOnBall_one_div_one_sub_div_pow (m : ℕ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    HasFPowerSeriesOnBall (fun z : ℂ => 1 / (1 - z / ρ) ^ (m + 1))
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n + m).choose m : ℂ) * ρ⁻¹ ^ n)
      0 ‖ρ‖ₑ := by
  have hbase := (Complex.one_div_sub_pow_hasFPowerSeriesOnBall_zero m hρ).const_smul
    (c := ρ ^ (m + 1))
  have hseries : ρ ^ (m + 1) • FormalMultilinearSeries.ofScalars ℂ
        (fun n => (ρ ^ (n + m + 1))⁻¹ * ((m + n).choose m : ℂ)) =
      FormalMultilinearSeries.ofScalars ℂ fun n => ((n + m).choose m : ℂ) * ρ⁻¹ ^ n := by
    ext n
    rw [FormalMultilinearSeries.smul_apply, FormalMultilinearSeries.ofScalars,
      FormalMultilinearSeries.ofScalars, smul_smul, Nat.add_comm m n]
    have hpow : ρ ^ (m + 1) * (ρ ^ (n + m + 1))⁻¹ = ρ⁻¹ ^ n := by
      rw [show n + m + 1 = n + (m + 1) by omega, pow_add ρ n (m + 1), mul_inv, inv_pow]
      field_simp [hρ]
    have hcoeff : ρ ^ (m + 1) * ((ρ ^ (n + m + 1))⁻¹ * ((n + m).choose m : ℂ)) =
        ((n + m).choose m : ℂ) * ρ⁻¹ ^ n := by
      calc
        ρ ^ (m + 1) * ((ρ ^ (n + m + 1))⁻¹ * ((n + m).choose m : ℂ))
            = (ρ ^ (m + 1) * (ρ ^ (n + m + 1))⁻¹) * ((n + m).choose m : ℂ) := by ring
        _ = ((n + m).choose m : ℂ) * ρ⁻¹ ^ n := by rw [hpow, mul_comm]
    rw [hcoeff]
  rw [hseries] at hbase
  refine hbase.congr fun z _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsub : 1 - z / ρ = (ρ - z) / ρ := by field_simp [hρ]
  rw [hsub, div_pow, one_div_div, mul_one_div]

private lemma hasFPowerSeriesAt_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℂ → ℂ} {Q : ι → FormalMultilinearSeries ℂ ℂ ℂ} {x : ℂ}
    (h : ∀ i ∈ s, HasFPowerSeriesAt (F i) (Q i) x) :
    HasFPowerSeriesAt (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, Q i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, constFormalMultilinearSeries_zero] using
      hasFPowerSeriesAt_const (𝕜 := ℂ) (e := x) (c := (0 : ℂ))
  | insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha, Pi.add_def] using h1.add h2

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι)
    (Q : ι → FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (∑ i ∈ s, Q i).coeff n = ∑ i ∈ s, (Q i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (Q a n + (∑ i ∈ t, Q i) n) 1 = _
    rw [add_apply, ← FormalMultilinearSeries.coeff, ← FormalMultilinearSeries.coeff, ih]

private lemma hasFPowerSeriesAt_meromorphic_remainder {ι : Type*} (s : Finset ι)
    {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ι → ℂ} {m : ι → ℕ} {c : ι → ℕ → ℂ}
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hp : HasFPowerSeriesAt f p 0)
    (heq : g =ᶠ[𝓝 0] fun z =>
      f z - ∑ i ∈ s, ∑ j ∈ Finset.range (m i), c i j / (1 - z / ρ i) ^ (j + 1)) :
    ∃ q : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt g q 0 ∧ ∀ n : ℕ,
      q.coeff n = p.coeff n - ∑ i ∈ s,
        (∑ j ∈ Finset.range (m i), c i j * ((n + j).choose j : ℂ)) * (ρ i)⁻¹ ^ n := by
  let Q : ι → FormalMultilinearSeries ℂ ℂ ℂ := fun i =>
    ∑ j ∈ Finset.range (m i),
      c i j • FormalMultilinearSeries.ofScalars ℂ fun n => ((n + j).choose j : ℂ) * (ρ i)⁻¹ ^ n
  have hP : HasFPowerSeriesAt
      (fun z => ∑ i ∈ s, ∑ j ∈ Finset.range (m i), c i j / (1 - z / ρ i) ^ (j + 1))
      (∑ i ∈ s, Q i) 0 := by
    refine hasFPowerSeriesAt_finset_sum s fun i hi => ?_
    refine hasFPowerSeriesAt_finset_sum (Finset.range (m i)) fun j _ => ?_
    have h1 := (hasFPowerSeriesOnBall_one_div_one_sub_div_pow j (hρ i hi)).hasFPowerSeriesAt
    exact (h1.const_smul (c := c i j)).congr (.of_forall fun z => by simp [div_eq_mul_inv])
  refine ⟨p - ∑ i ∈ s, Q i, (hp.sub hP).congr heq.symm, fun n => ?_⟩
  have hsub_coeff : (p - ∑ i ∈ s, Q i).coeff n = p.coeff n - (∑ i ∈ s, Q i).coeff n := by
    change (p n - (∑ i ∈ s, Q i) n) 1 = p n 1 - (∑ i ∈ s, Q i) n 1
    rw [sub_apply]
  rw [hsub_coeff, coeff_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (c i j • FormalMultilinearSeries.ofScalars ℂ
      (fun n => ((n + j).choose j : ℂ) * (ρ i)⁻¹ ^ n) n) 1 = _
  rw [smul_apply, smul_eq_mul, ← FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.coeff_ofScalars, mul_assoc]

end PoleExpansion

section MeromorphicTransfer

/-- **Multi-pole meromorphic transfer (explicit Cauchy bound)**: if subtracting a finite family of
polar principal parts at nonzero poles `ρ i` yields a function extending to `g` satisfying
`DiffContOnCl ℂ g (ball 0 r)` with `‖g z‖ ≤ M` on `sphere 0 r`, then the `n`-th Taylor coefficient
differs from the sum of polar contributions by at most `M / r ^ n`. -/
theorem meromorphic_poles_norm_sub_le {ι : Type*} (s : Finset ι)
    {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ι → ℂ} {m : ι → ℕ} {c : ι → ℕ → ℂ} {r M : ℝ}
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hr : 0 < r) (hp : HasFPowerSeriesAt f p 0)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z =>
      f z - ∑ i ∈ s, ∑ j ∈ Finset.range (m i), c i j / (1 - z / ρ i) ^ (j + 1))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ M) (n : ℕ) :
    ‖p.coeff n - ∑ i ∈ s,
      (∑ j ∈ Finset.range (m i), c i j * ((n + j).choose j : ℂ)) * (ρ i)⁻¹ ^ n‖ ≤
      M / r ^ n := by
  classical
  obtain ⟨q, hq, hcoeff⟩ := hasFPowerSeriesAt_meromorphic_remainder s hρ hp heq
  rw [← hcoeff n]
  exact norm_coeff_le_div_pow hr hg hq hM n

/-- **Multi-pole meromorphic transfer (`IsBigO` form)**: subtracting a finite family of polar
principal parts whose remainder extends to `DiffContOnCl ℂ g (ball 0 r)` gives an `O(r⁻¹ ^ n)`
error bound. -/
theorem meromorphic_poles_isBigO {ι : Type*} (s : Finset ι)
    {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ι → ℂ} {m : ι → ℕ} {c : ι → ℕ → ℂ} {r : ℝ}
    (hρ : ∀ i ∈ s, ρ i ≠ 0) (hr : 0 < r) (hp : HasFPowerSeriesAt f p 0)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z =>
      f z - ∑ i ∈ s, ∑ j ∈ Finset.range (m i), c i j / (1 - z / ρ i) ^ (j + 1)) :
    (fun n : ℕ => p.coeff n - ∑ i ∈ s,
      (∑ j ∈ Finset.range (m i), c i j * ((n + j).choose j : ℂ)) * (ρ i)⁻¹ ^ n) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  classical
  obtain ⟨q, hq, hcoeff⟩ := hasFPowerSeriesAt_meromorphic_remainder s hρ hp heq
  simpa only [hcoeff] using isBigO_coeff_inv_pow hr hg hq

/-- **Higher-order dominant-pole transfer**: if `f(z) - ∑_{j < m} c j / (1 - z / ρ) ^ (j + 1)`
extends to `DiffContOnCl ℂ g (ball 0 r)`, then
`p.coeff n - (∑_{j < m} c j * C(n + j, j)) * ρ⁻¹ ^ n = O(r⁻¹ ^ n)`. -/
theorem meromorphic_pole_order_isBigO {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ℂ} {m : ℕ} {c : ℕ → ℂ} {r : ℝ}
    (hρ : ρ ≠ 0) (hr : 0 < r) (hp : HasFPowerSeriesAt f p 0)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z =>
      f z - ∑ j ∈ Finset.range m, c j / (1 - z / ρ) ^ (j + 1)) :
    (fun n : ℕ => p.coeff n - (∑ j ∈ Finset.range m, c j * ((n + j).choose j : ℂ)) * ρ⁻¹ ^ n)
      =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  simpa only [Finset.sum_singleton] using
    meromorphic_poles_isBigO ({()} : Finset Unit) (ρ := fun _ => ρ) (m := fun _ => m)
      (c := fun _ => c) (fun _ _ => hρ) hr hp hg (by simpa only [Finset.sum_singleton] using heq)

/-- **Simple dominant-pole transfer (explicit Cauchy bound)**: if `f(z) - c / (1 - z / ρ)` extends
to `DiffContOnCl ℂ g (ball 0 r)` with `‖g z‖ ≤ M` on `sphere 0 r`, then
`‖p.coeff n - c * ρ⁻¹ ^ n‖ ≤ M / r ^ n`. -/
theorem meromorphic_simple_pole_norm_sub_le {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ c : ℂ} {r M : ℝ} (hρ : ρ ≠ 0) (hr : 0 < r) (hp : HasFPowerSeriesAt f p 0)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z => f z - c / (1 - z / ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ M) (n : ℕ) :
    ‖p.coeff n - c * ρ⁻¹ ^ n‖ ≤ M / r ^ n := by
  simpa using meromorphic_poles_norm_sub_le ({()} : Finset Unit) (ρ := fun _ => ρ)
    (m := fun _ => 1) (c := fun _ _ => c) (fun _ _ => hρ) hr hp hg (by simpa using heq) hM n

/-- **Simple dominant-pole transfer (`IsBigO` form)**: if `f(z) - c / (1 - z / ρ)` extends to
`DiffContOnCl ℂ g (ball 0 r)`, then `p.coeff n - c * ρ⁻¹ ^ n = O(r⁻¹ ^ n)`. -/
theorem meromorphic_simple_pole_isBigO {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ c : ℂ} {r : ℝ} (hρ : ρ ≠ 0) (hr : 0 < r) (hp : HasFPowerSeriesAt f p 0)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z => f z - c / (1 - z / ρ)) :
    (fun n : ℕ => p.coeff n - c * ρ⁻¹ ^ n) =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  simpa using meromorphic_pole_order_isBigO (m := 1) (c := fun _ => c) hρ hr hp hg
    (by simpa using heq)

/-- **Simple dominant-pole asymptotic equivalence**: if `f(z) - c / (1 - z / ρ)` extends to
`DiffContOnCl ℂ g (ball 0 r)` with `0 < ‖ρ‖ < r` and `c ≠ 0`, then
`p.coeff n ~ c * ρ⁻¹ ^ n`. -/
theorem meromorphic_simple_pole_isEquivalent {f g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ c : ℂ} {r : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0) (hρr : ‖ρ‖ < r)
    (hp : HasFPowerSeriesAt f p 0) (hg : DiffContOnCl ℂ g (ball 0 r))
    (heq : g =ᶠ[𝓝 0] fun z => f z - c / (1 - z / ρ)) :
    (fun n : ℕ => p.coeff n) ~[atTop] fun n : ℕ => c * ρ⁻¹ ^ n := by
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hr : 0 < r := hρ_pos.trans hρr
  have hbig := meromorphic_simple_pole_isBigO hρ hr hp hg heq
  have hlittle : (fun n : ℕ => (r⁻¹ : ℝ) ^ n) =o[atTop] fun n : ℕ => (‖ρ‖⁻¹ : ℝ) ^ n :=
    isLittleO_pow_pow_of_lt_left (inv_nonneg.mpr hr.le) (inv_lt_inv₀ hr hρ_pos |>.mpr hρr)
  have hdom : (fun n : ℕ => (‖ρ‖⁻¹ : ℝ) ^ n) =O[atTop] fun n : ℕ => c * ρ⁻¹ ^ n := by
    refine IsBigO.of_bound ‖c‖⁻¹ (.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_pow, norm_inv,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]
  exact (hbig.trans_isLittleO hlittle).trans_isBigO hdom

end MeromorphicTransfer

section QuotientTransfer

private lemma exists_diffContOnCl_div_sub_simple_pole {A B : ℂ → ℂ} {ρ : ℂ} {r R' : ℝ}
    (hρ : ρ ≠ 0) (hρr : ‖ρ‖ < r) (hrR' : r < R')
    (hA : DifferentiableOn ℂ A (ball 0 R')) (hB : DifferentiableOn ℂ B (ball 0 R'))
    (hBρ : B ρ = 0) (hB'ρ : deriv B ρ ≠ 0)
    (hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ ρ → B z ≠ 0) :
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 r) ∧
      g =ᶠ[𝓝 0] fun z => A z / B z - (-A ρ / (ρ * deriv B ρ)) / (1 - z / ρ) := by
  have hρ_ball : ρ ∈ ball (0 : ℂ) R' := mem_ball_zero_iff.mpr (hρr.trans hrR')
  have hnhds : ball (0 : ℂ) R' ∈ 𝓝 ρ := isOpen_ball.mem_nhds hρ_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R' := closedBall_subset_ball hrR'
  set c : ℂ := -A ρ / (ρ * deriv B ρ)
  set N : ℂ → ℂ := fun z => A z + c * ρ * dslope B ρ z
  have hdB : DifferentiableOn ℂ (dslope B ρ) (ball 0 R') :=
    (Complex.differentiableOn_dslope hnhds).mpr hB
  have hdN : DifferentiableOn ℂ (dslope N ρ) (ball 0 R') :=
    (Complex.differentiableOn_dslope hnhds).mpr (hA.add (hdB.const_mul (c * ρ)))
  have hNρ : N ρ = 0 := by
    simp only [N, dslope_same, c]
    field_simp [hρ, hB'ρ]
    ring
  have hdB_ne : ∀ z ∈ closedBall (0 : ℂ) r, dslope B ρ z ≠ 0 := fun z hz => by
    rcases eq_or_ne z ρ with rfl | hne
    · simpa only [dslope_same] using hB'ρ
    · rw [dslope_of_ne _ hne, slope_def_field, hBρ, sub_zero]
      exact div_ne_zero (hBne z hz hne) (sub_ne_zero.mpr hne)
  have hg_diff : DifferentiableOn ℂ (fun z => dslope N ρ z / dslope B ρ z) (closedBall 0 r) :=
    (hdN.mono hsub).div (hdB.mono hsub) hdB_ne
  refine ⟨fun z => dslope N ρ z / dslope B ρ z,
    hg_diff.diffContOnCl_ball Subset.rfl, ?_⟩
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) ‖ρ‖ := mem_ball_self (norm_pos_iff.mpr hρ)
  filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
  have hzρ : z ≠ ρ := fun h => by
    have := mem_ball_zero_iff.mp hz
    rw [h] at this
    exact lt_irrefl _ this
  have hz_closed : z ∈ closedBall (0 : ℂ) r :=
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans hρr.le)
  have hBz : B z ≠ 0 := hBne z hz_closed hzρ
  have h1z : 1 - z / ρ ≠ 0 := by
    have : 1 - z / ρ = -(z - ρ) / ρ := by
      field_simp [hρ]
      ring
    rw [this]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hzρ)) hρ
  rw [dslope_of_ne _ hzρ, dslope_of_ne _ hzρ, slope_def_field, slope_def_field, hNρ, hBρ,
    sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr hzρ)]
  simp only [N, dslope_of_ne _ hzρ, slope_def_field, hBρ, sub_zero]
  field_simp [hρ, hBz, sub_ne_zero.mpr hzρ, h1z]
  ring

/-- **Quotient meromorphic transfer (`IsBigO` form)**: if `A` and `B` are holomorphic on
`ball 0 R'`, `B` has a unique simple zero at `ρ` inside `closedBall 0 r` (`0 < ‖ρ‖ < r < R'`),
and `p` is the Taylor series of `A / B` at `0`, then
`p.coeff n - (-A ρ / (ρ * deriv B ρ)) * ρ⁻¹ ^ n = O(r⁻¹ ^ n)`. -/
theorem meromorphic_div_simple_pole_isBigO {A B : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ℂ} {r R' : ℝ} (hρ : ρ ≠ 0) (hρr : ‖ρ‖ < r) (hrR' : r < R')
    (hA : DifferentiableOn ℂ A (ball 0 R')) (hB : DifferentiableOn ℂ B (ball 0 R'))
    (hBρ : B ρ = 0) (hB'ρ : deriv B ρ ≠ 0)
    (hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ ρ → B z ≠ 0)
    (hp : HasFPowerSeriesAt (fun z => A z / B z) p 0) :
    (fun n : ℕ => p.coeff n - (-A ρ / (ρ * deriv B ρ)) * ρ⁻¹ ^ n) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  obtain ⟨g, hg, heq⟩ :=
    exists_diffContOnCl_div_sub_simple_pole hρ hρr hrR' hA hB hBρ hB'ρ hBne
  exact meromorphic_simple_pole_isBigO hρ ((norm_pos_iff.mpr hρ).trans hρr) hp hg heq

/-- **Quotient meromorphic transfer (asymptotic equivalence)**: under the hypotheses of
`meromorphic_div_simple_pole_isBigO` together with `A ρ ≠ 0`,
`p.coeff n ~ (-A ρ / (ρ * deriv B ρ)) * ρ⁻¹ ^ n`. -/
theorem meromorphic_div_simple_pole_isEquivalent {A B : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {ρ : ℂ} {r R' : ℝ} (hρ : ρ ≠ 0) (hρr : ‖ρ‖ < r) (hrR' : r < R')
    (hA : DifferentiableOn ℂ A (ball 0 R')) (hB : DifferentiableOn ℂ B (ball 0 R'))
    (hAρ : A ρ ≠ 0) (hBρ : B ρ = 0) (hB'ρ : deriv B ρ ≠ 0)
    (hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ ρ → B z ≠ 0)
    (hp : HasFPowerSeriesAt (fun z => A z / B z) p 0) :
    (fun n : ℕ => p.coeff n) ~[atTop] fun n : ℕ => (-A ρ / (ρ * deriv B ρ)) * ρ⁻¹ ^ n := by
  obtain ⟨g, hg, heq⟩ :=
    exists_diffContOnCl_div_sub_simple_pole hρ hρr hrR' hA hB hBρ hB'ρ hBne
  have hc : -A ρ / (ρ * deriv B ρ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hAρ) (mul_ne_zero hρ hB'ρ)
  exact meromorphic_simple_pole_isEquivalent hρ hc hρr hp hg heq

end QuotientTransfer

section SupercriticalSequence

private lemma exists_pos_coeff_of_nonneg_series {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {R' ρ : ℝ} (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hG0 : G 0 = 0) (hGρ : G (ρ : ℂ) = 1) (hρ : 0 < ρ) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < g n := by
  have hg0 : g 0 = 0 := by
    have h0 := hG.hasFPowerSeriesAt.coeff_zero (fun _ => 0)
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_zero, List.prod_nil,
      smul_eq_mul, mul_one, hG0] at h0
    exact Complex.ofReal_eq_zero.mp h0
  by_contra hnone
  push Not at hnone
  have hall : ∀ n : ℕ, g n = 0 := fun n => by
    rcases n with _ | m
    · exact hg0
    · exact le_antisymm (hnone (m + 1) (Nat.succ_le_succ (Nat.zero_le m))) (hg_nn _)
  have hmem : (ρ : ℂ) ∈ eball (0 : ℂ) (ENNReal.ofReal R') := by
    rw [Metric.eball_ofReal, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact hρR'
  have hsum := hG.hasSum hmem
  rw [zero_add, hGρ] at hsum
  have hzero : HasSum (fun n : ℕ =>
      (FormalMultilinearSeries.ofScalars ℂ fun m => (g m : ℂ)) n fun _ => (ρ : ℂ)) 0 := by
    simp [hall]
  exact one_ne_zero (hsum.unique hzero)

private lemma deriv_ne_zero_of_nonneg_series {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {R' ρ : ℝ} (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hG0 : G 0 = 0) (hGρ : G (ρ : ℂ) = 1) :
    deriv G (ρ : ℂ) ≠ 0 := by
  obtain ⟨n, hn1, hgn⟩ := exists_pos_coeff_of_nonneg_series hg_nn hρR' hG hG0 hGρ hρ
  set pG := FormalMultilinearSeries.ofScalars ℂ (fun m => (g m : ℂ))
  have hρ_lt : ENNReal.ofReal ρ < pG.radius :=
    ((ENNReal.ofReal_lt_ofReal_iff (hρ.trans hρR')).mpr hρR').trans_le hG.r_le
  have hρ_eNorm : (‖(ρ : ℂ)‖₊ : ℝ≥0∞) < ENNReal.ofReal R' := by
    rw [ENNReal.ofReal_eq_coe_nnreal (hρ.trans hρR').le]
    exact ENNReal.coe_lt_coe.mpr (by simpa [Real.nnNorm_of_nonneg hρ.le] using hρR')
  have hchg := hG.changeOrigin hρ_eNorm
  rw [zero_add] at hchg
  have hder : ‖pG.changeOrigin (ρ : ℂ) 1‖ = ‖deriv G (ρ : ℂ)‖ := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef,
      coeff_eq_iteratedDeriv_div_factorial hchg.hasFPowerSeriesAt 1]
    simp
  have hlb := le_norm_changeOrigin_ofScalars hg_nn hρ.le hρ_lt 1 (n - 1)
  rw [Nat.add_sub_of_le hn1, hder] at hlb
  have hpos : (0 : ℝ) < (n.choose (n - 1) : ℝ) * g n * ρ ^ (n - 1) := by
    have hch : 0 < n.choose (n - 1) := Nat.choose_pos (Nat.sub_le n 1)
    positivity
  exact norm_pos_iff.mp (hpos.trans_le hlb)

/-- **Supercritical sequence schema (explicit zero-free radius)**: if `G` has nonnegative Taylor
coefficients on `ball 0 R'`, `G 0 = 0`, `G ρ = 1` for `0 < ρ < r < R'`, and `G z ≠ 1` on
`closedBall 0 r \ {ρ}`, then the coefficients `p.coeff n` of `(1 - G(z))⁻¹` satisfy
`p.coeff n = (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n + O(r⁻¹ ^ n)` and
`p.coeff n ~ (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n`. -/
theorem supercritical_seq_asymptotics_of_ne_one {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R' ρ r : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) (hrR' : r < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hG0 : G 0 = 0) (hGρ : G (ρ : ℂ) = 1)
    (hne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (ρ : ℂ) → G z ≠ 1)
    (hp : HasFPowerSeriesAt (fun z => (1 - G z)⁻¹) p 0) :
    ((fun n : ℕ => p.coeff n - ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ * (ρ : ℂ)⁻¹ ^ n) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n) ∧
    ((fun n : ℕ => p.coeff n) ~[atTop]
      fun n : ℕ => ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ * (ρ : ℂ)⁻¹ ^ n) := by
  have hρR' : ρ < R' := hρr.trans hrR'
  have hG' : deriv G (ρ : ℂ) ≠ 0 := deriv_ne_zero_of_nonneg_series hg_nn hρ hρR' hG hG0 hGρ
  have hG_diff : DifferentiableOn ℂ G (ball 0 R') :=
    Metric.eball_ofReal (x := (0 : ℂ)) ▸ hG.analyticOnNhd.differentiableOn
  have hB_diff : DifferentiableOn ℂ (fun z => 1 - G z) (ball 0 R') :=
    (differentiableOn_const 1).sub hG_diff
  have hBρ : (1 : ℂ) - G (ρ : ℂ) = 0 := sub_eq_zero.mpr hGρ.symm
  have hB'ρ : deriv (fun z => 1 - G z) (ρ : ℂ) = -deriv G (ρ : ℂ) := by
    have hd : DifferentiableAt ℂ G (ρ : ℂ) :=
      hG_diff.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (by simpa [abs_of_pos hρ] using hρR')))
    simpa only [zero_sub] using ((hasDerivAt_const (ρ : ℂ) (1 : ℂ)).fun_sub hd.hasDerivAt).deriv
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hρ_norm : ‖(ρ : ℂ)‖ < r := by simpa [abs_of_pos hρ] using hρr
  have hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (ρ : ℂ) → (1 : ℂ) - G z ≠ 0 := fun z hz hne' =>
    sub_ne_zero.mpr (hne z hz hne').symm
  have hp' : HasFPowerSeriesAt (fun z => (1 : ℂ) / (1 - G z)) p 0 := by
    simpa only [one_div] using hp
  have hconst : -(1 : ℂ) / ((ρ : ℂ) * deriv (fun z => 1 - G z) (ρ : ℂ)) =
      ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ := by
    rw [hB'ρ, mul_neg, neg_div_neg_eq, one_div]
  have hB'ne : deriv (fun z => 1 - G z) (ρ : ℂ) ≠ 0 := hB'ρ ▸ neg_ne_zero.mpr hG'
  refine ⟨?_, ?_⟩
  · simpa only [hconst] using meromorphic_div_simple_pole_isBigO hρ_ne hρ_norm hrR'
      (differentiableOn_const 1) hB_diff hBρ hB'ne hBne hp'
  · simpa only [hconst] using meromorphic_div_simple_pole_isEquivalent hρ_ne hρ_norm hrR'
      (differentiableOn_const 1) hB_diff one_ne_zero hBρ hB'ne hBne hp'

/-- **Aperiodic dominance (Daffodil lemma)**: if `G` has nonnegative Taylor coefficients `g n ≥ 0`
on `Metric.ball 0 R'`, `G 0 = 0`, `G ρ = 1` (`0 < ρ < R'`), and `G` is aperiodic, then `G z ≠ 1`
for every `z ∈ Metric.closedBall 0 ρ` with `z ≠ ρ`. -/
theorem ne_one_on_closedBall_of_aperiodic {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {R' ρ : ℝ} (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hG0 : G 0 = 0) (hGρ : G (ρ : ℂ) = 1)
    (haper : ∀ ζ : ℂ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → ζ ^ n = 1) → ζ = 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) (hzρ : z ≠ (ρ : ℂ)) : G z ≠ 1 := by
  intro hGz
  have hznorm : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
  have hsum_z := Complex.reCLM.hasSum <| hG.hasSum <|
    (Metric.eball_ofReal (x := (0 : ℂ))).symm ▸ mem_ball_zero_iff.mpr (hznorm.trans_lt hρR')
  have hsum_ρ := Complex.reCLM.hasSum <| hG.hasSum (y := (ρ : ℂ)) <|
    (Metric.eball_ofReal (x := (0 : ℂ))).symm ▸
      mem_ball_zero_iff.mpr (by simpa [abs_of_pos hρ] using hρR')
  simp only [zero_add, hGz, hGρ, Complex.reCLM_apply, Complex.one_re,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Complex.ofReal_pow] at hsum_z hsum_ρ
  have hdiff := hsum_ρ.sub hsum_z
  rw [sub_self] at hdiff
  have hterm_nn : ∀ n : ℕ, 0 ≤ g n * ρ ^ n - g n * (z ^ n).re := fun n => by
    have hre : (z ^ n).re ≤ ρ ^ n := (Complex.re_le_norm (z ^ n)).trans
      (norm_pow z n ▸ pow_le_pow_left₀ (norm_nonneg z) hznorm n)
    nlinarith [hg_nn n]
  have hall_zero : ∀ n : ℕ, g n * ρ ^ n - g n * (z ^ n).re = 0 := fun n =>
    le_antisymm (hdiff.tsum_eq ▸ hdiff.summable.le_tsum n fun k _ => hterm_nn k) (hterm_nn n)
  rcases hznorm.lt_or_eq with hlt | heq
  · obtain ⟨n, hn1, hgn⟩ := exists_pos_coeff_of_nonneg_series hg_nn hρR' hG hG0 hGρ hρ
    have hre_lt : (z ^ n).re < ρ ^ n := (Complex.re_le_norm (z ^ n)).trans_lt
      (norm_pow z n ▸ pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega))
    nlinarith [hall_zero n]
  · set ζ : ℂ := z / (ρ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_self hρ.ne']
    have hζ_eq : ζ = 1 := haper ζ hζ_norm fun n hgn => by
      have hre : (z ^ n).re = ρ ^ n := mul_left_cancel₀ hgn (sub_eq_zero.mp (hall_zero n)).symm
      have hζre : (ζ ^ n).re = 1 := by
        rw [div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re, hre,
          div_self (pow_ne_zero n hρ.ne')]
      have h1 : Complex.normSq (ζ ^ n) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_pow, hζ_norm, one_pow, one_pow]
      have hnsq : Complex.normSq (ζ ^ n - 1) = 0 := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, sub_zero] at h1 ⊢
        nlinarith
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hnsq)
    exact hzρ ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hρ.ne')).mp hζ_eq)

private lemma exists_radius_ne_one_of_closedBall_ne_one {G : ℂ → ℂ} {R' ρ : ℝ}
    (hρ : 0 < ρ) (hρR' : ρ < R') (hG_diff : DifferentiableOn ℂ G (ball 0 R'))
    (hGρ : G (ρ : ℂ) = 1) (hG' : deriv G (ρ : ℂ) ≠ 0)
    (hne : ∀ z ∈ closedBall (0 : ℂ) ρ, z ≠ (ρ : ℂ) → G z ≠ 1) :
    ∃ r ∈ Ioo ρ R', ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (ρ : ℂ) → G z ≠ 1 := by
  have hρ_ball : (ρ : ℂ) ∈ ball (0 : ℂ) R' :=
    mem_ball_zero_iff.mpr (by simpa [abs_of_pos hρ] using hρR')
  have hslope := hasDerivAt_iff_tendsto_slope.mp
    (hG_diff.differentiableAt (isOpen_ball.mem_nhds hρ_ball)).hasDerivAt
  have hev_ne : ∀ᶠ z in 𝓝[≠] (ρ : ℂ), G z ≠ 1 :=
    (hslope.eventually_ne hG').mono fun z hz hGz => by simp [slope_def_field, hGz, hGρ] at hz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨ε, hε, hball_ne⟩ := hev_ne
  set U : Set ℂ := { z ∈ ball (0 : ℂ) R' | z = (ρ : ℂ) ∨ G z ≠ 1 }
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun z hz => by
    rcases hz with ⟨hz_ball, rfl | hGz⟩
    · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (ρ : ℂ) hρ_ball
      refine ⟨min ε δ, lt_min hε hδ, fun w hw => ⟨hδ_sub (mem_ball.mpr ((mem_ball.mp hw).trans_le
        (min_le_right _ _))), by_cases Or.inl fun hwρ =>
          Or.inr (hball_ne ((mem_ball.mp hw).trans_le (min_le_left _ _)) hwρ)⟩⟩
    · have hcont := (hG_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).continuousAt
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
        (isOpen_ball.mem_nhds hz_ball) (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hGz))
      exact ⟨δ, hδ, fun w hw => ⟨(hδ_sub hw).1, Or.inr (hδ_sub hw).2⟩⟩
  let r₀ : ℝ := (ρ + R') / 2
  have hr₀_gt : ρ < r₀ := left_lt_add_div_two.mpr hρR'
  have hr₀_lt : r₀ < R' := add_div_two_lt_right.mpr hρR'
  set K : Set ℂ := closedBall (0 : ℂ) r₀ \ U
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨r₀, ⟨hr₀_gt, hr₀_lt⟩, fun z hz hzρ => ?_⟩
    exact (by_contra fun hnot => Set.eq_empty_iff_forall_notMem.mp hK_empty z ⟨hz, hnot⟩ :
      z ∈ U).2.resolve_left hzρ
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
      ((isCompact_closedBall (0 : ℂ) r₀).diff hU_open).exists_isMinOn hK_ne
        continuous_norm.continuousOn
    have hρ_lt_z₀ : ρ < ‖z₀‖ := by_contra fun hle => hz₀K.2
      ⟨mem_ball_zero_iff.mpr ((not_lt.mp hle).trans_lt hρR'),
        by_cases Or.inl fun h => Or.inr (hne z₀ (mem_closedBall_zero_iff.mpr (not_lt.mp hle)) h)⟩
    set r : ℝ := min ((ρ + ‖z₀‖) / 2) r₀
    refine ⟨r, ⟨lt_min (by linarith) hr₀_gt, (min_le_right _ _).trans_lt hr₀_lt⟩,
      fun z hz hzρ => ?_⟩
    have hz_lt : ‖z‖ < ‖z₀‖ :=
      (mem_closedBall_zero_iff.mp hz).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hz_cl : z ∈ closedBall (0 : ℂ) r₀ :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (min_le_right _ _))
    exact (by_contra fun hnot => not_lt_of_ge (hz₀_min ⟨hz_cl, hnot⟩) hz_lt :
      z ∈ U).2.resolve_left hzρ

/-- **Supercritical sequence schema (aperiodic form)**: if `G` is analytic on `ball 0 R'` with
nonnegative Taylor coefficients `g n ≥ 0`, `G 0 = 0`, `G ρ = 1` for `0 < ρ < R'`, and `G` is
aperiodic (no nontrivial unit-modulus `ζ` satisfies `ζ ^ n = 1` for all `n` with `g n ≠ 0`), then
there exists `r ∈ (ρ, R')` such that the Taylor coefficients `p.coeff n` of `(1 - G(z))⁻¹` satisfy
`p.coeff n = (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n + O(r⁻¹ ^ n)` and
`p.coeff n ~ (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n`. -/
theorem supercritical_seq_asymptotics {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R' ρ : ℝ}
    (hρ : 0 < ρ) (hρR' : ρ < R')
    (hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal R'))
    (hG0 : G 0 = 0) (hGρ : G (ρ : ℂ) = 1)
    (haper : ∀ ζ : ℂ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → ζ ^ n = 1) → ζ = 1)
    (hp : HasFPowerSeriesAt (fun z => (1 - G z)⁻¹) p 0) :
    ∃ r ∈ Ioo ρ R',
      ((fun n : ℕ => p.coeff n - ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ * (ρ : ℂ)⁻¹ ^ n) =O[atTop]
        fun n : ℕ => (r⁻¹ : ℝ) ^ n) ∧
      ((fun n : ℕ => p.coeff n) ~[atTop]
        fun n : ℕ => ((ρ : ℂ) * deriv G (ρ : ℂ))⁻¹ * (ρ : ℂ)⁻¹ ^ n) := by
  have hG' : deriv G (ρ : ℂ) ≠ 0 := deriv_ne_zero_of_nonneg_series hg_nn hρ hρR' hG hG0 hGρ
  have hG_diff : DifferentiableOn ℂ G (ball 0 R') :=
    Metric.eball_ofReal (x := (0 : ℂ)) ▸ hG.analyticOnNhd.differentiableOn
  obtain ⟨r, ⟨hρr, hrR'⟩, hne⟩ :=
    exists_radius_ne_one_of_closedBall_ne_one hρ hρR' hG_diff hGρ hG' fun z hz hzρ =>
      ne_one_on_closedBall_of_aperiodic hg_nn hρ hρR' hG hG0 hGρ haper hz hzρ
  exact ⟨r, ⟨hρr, hrR'⟩,
    supercritical_seq_asymptotics_of_ne_one hg_nn hρ hρr hrR' hG hG0 hGρ hne hp⟩

end SupercriticalSequence

section CombinatorialApplications

private lemma fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Nat.fib_add_two, pow_succ, pow_succ]
    rw [pow_succ] at ih1
    omega

/-- Analytic ordinary generating function of the Fibonacci sequence:
`z / (1 - z - z ^ 2) = ∑ Nat.fib n * z ^ n` near `0`. -/
theorem hasFPowerSeriesAt_fib :
    HasFPowerSeriesAt (fun z : ℂ => z / (1 - z - z ^ 2))
      (FormalMultilinearSeries.ofScalars ℂ fun n => (Nat.fib n : ℂ)) 0 := by
  refine ⟨ENNReal.ofReal (1 / 2), ?_, by simp, fun {z} hz => ?_⟩
  · rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    refine (FormalMultilinearSeries.ofScalars ℂ fun n => (Nat.fib n : ℂ)).le_radius_of_bound 1
      (r := ⟨1 / 2, by norm_num⟩) fun n => ?_
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff_ofScalars,
      Complex.norm_natCast]
    change (Nat.fib n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1
    have hle : (Nat.fib n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast fib_le_two_pow n
    calc (Nat.fib n : ℝ) * (1 / 2 : ℝ) ^ n
        ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 := by
        rw [← mul_pow]
        norm_num
  · rw [zero_add]
    have hz_lt : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp (Metric.eball_ofReal (x := (0 : ℂ)) ▸ hz)
    have hs0 : Summable fun n : ℕ => (Nat.fib n : ℂ) * z ^ n :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fib_le_two_pow n) (by positivity))
        (summable_geometric_of_lt_one (by positivity) (by linarith : 2 * ‖z‖ < 1))).of_norm
    have hs1 := (summable_nat_add_iff 1).mpr hs0
    have hs2 := (summable_nat_add_iff 2).mpr hs0
    set S : ℂ := ∑' n : ℕ, (Nat.fib n : ℂ) * z ^ n
    have hS1 : S = ∑' n, (Nat.fib (n + 1) : ℂ) * z ^ (n + 1) := by simpa using hs0.tsum_eq_zero_add
    have hS : S = z + ∑' n, (Nat.fib (n + 2) : ℂ) * z ^ (n + 2) := by
      simpa [hS1] using hs1.tsum_eq_zero_add
    have hzS : z * S = ∑' n, (Nat.fib (n + 1) : ℂ) * z ^ (n + 2) :=
      (congrArg (z * ·) hS1).trans <|
        (hs1.tsum_mul_left (a := z)).symm.trans (tsum_congr fun n => by ring)
    have hz2S : z ^ 2 * S = ∑' n, (Nat.fib n : ℂ) * z ^ (n + 2) :=
      (hs0.tsum_mul_left (a := z ^ 2)).symm.trans (tsum_congr fun n => by ring)
    have hsub1 : Summable fun n : ℕ => (Nat.fib (n + 1) : ℂ) * z ^ (n + 2) := by
      simpa only [pow_succ', mul_left_comm] using hs1.mul_left z
    have hsub2 : Summable fun n : ℕ => (Nat.fib n : ℂ) * z ^ (n + 2) := by
      simpa only [pow_add, mul_assoc] using hs0.mul_right (z ^ 2)
    have htsum_eq : (1 - z - z ^ 2) * S = z := by
      rw [show (1 - z - z ^ 2) * S = S - z * S - z ^ 2 * S by ring, hzS, hz2S, hS,
        add_sub_assoc, add_sub_assoc, ← hs2.tsum_sub hsub1, ← (hs2.sub hsub1).tsum_sub hsub2]
      have hzero : ∀ n : ℕ, (Nat.fib (n + 2) : ℂ) * z ^ (n + 2) -
          (Nat.fib (n + 1) : ℂ) * z ^ (n + 2) - (Nat.fib n : ℂ) * z ^ (n + 2) = 0 := fun n => by
        rw [Nat.fib_add_two, Nat.cast_add]
        ring
      simp [hzero]
    have hden : 1 - z - z ^ 2 ≠ 0 := fun h0 => by
      have h1 : ‖z + z ^ 2‖ = 1 := by rw [show z + z ^ 2 = 1 by linear_combination -h0, norm_one]
      have h2 : ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z‖ ^ 2 := (norm_add_le _ _).trans (by rw [norm_pow])
      nlinarith [norm_nonneg z]
    rw [← eq_div_of_mul_eq hden (mul_comm S _ ▸ htsum_eq)]
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs0.hasSum

/-- **Fibonacci number asymptotics via meromorphic transfer**: for every `r ∈ (φ⁻¹, φ)`,
`Nat.fib n = φ ^ n / √5 + O(r⁻¹ ^ n)` and `Nat.fib n ~ φ ^ n / √5`, where `φ = Real.goldenRatio`.
-/
theorem fib_asymptotics {r : ℝ} (hlo : Real.goldenRatio⁻¹ < r) (hhi : r < Real.goldenRatio) :
    ((fun n : ℕ => (Nat.fib n : ℝ) - Real.goldenRatio ^ n / Real.sqrt 5) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n) ∧
    ((fun n : ℕ => (Nat.fib n : ℝ)) ~[atTop]
      fun n : ℕ => Real.goldenRatio ^ n / Real.sqrt 5) := by
  set gr : ℝ := Real.goldenRatio
  have hgr_pos : 0 < gr := Real.goldenRatio_pos
  have hgr_inv : gr - gr⁻¹ = 1 := by
    field_simp [hgr_pos.ne']
    linarith [Real.goldenRatio_sq]
  set ρ : ℂ := ((gr⁻¹ : ℝ) : ℂ)
  have hρ_ne : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hgr_pos.ne')
  have hρ_norm : ‖ρ‖ < r := by simpa [ρ, abs_of_pos hgr_pos] using hlo
  have hfactor : ∀ z : ℂ, 1 - z - z ^ 2 = (1 - (gr : ℂ) * z) * (1 + (gr⁻¹ : ℂ) * z) := fun z => by
    have h1 : ((gr : ℂ) - (gr⁻¹ : ℂ)) = 1 := by exact_mod_cast hgr_inv
    have h2 : (gr : ℂ) * (gr⁻¹ : ℂ) = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hgr_pos.ne')
    linear_combination z * h1 + z ^ 2 * h2
  have hBρ : (1 : ℂ) - ρ - ρ ^ 2 = 0 := by
    rw [hfactor]
    simp [ρ, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hgr_pos.ne')]
  have hB'ρ : deriv (fun z : ℂ => 1 - z - z ^ 2) ρ = -((Real.sqrt 5 : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun z : ℂ => 1 - z - z ^ 2) (0 - 1 - 2 * ρ) ρ := by
      simpa using ((hasDerivAt_const ρ (1 : ℂ)).fun_sub (hasDerivAt_id ρ)).fun_sub
        (hasDerivAt_pow 2 ρ)
    have h5 : gr * 2 = 1 + Real.sqrt 5 := div_mul_cancel₀ (1 + Real.sqrt 5) two_ne_zero
    have hc : (1 : ℂ) + 2 * ρ = ((Real.sqrt 5 : ℝ) : ℂ) := by
      rw [show ρ = ((gr⁻¹ : ℝ) : ℂ) from rfl]
      exact_mod_cast (by linarith [hgr_inv, h5] : (1 : ℝ) + 2 * gr⁻¹ = Real.sqrt 5)
    rw [hd.deriv]
    linear_combination -hc
  have hBne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ ρ → 1 - z - z ^ 2 ≠ 0 := fun z hz hne => by
    rw [hfactor]
    refine mul_ne_zero (fun h0 => hne <| by
      simpa [ρ] using eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h0).symm) fun h0 => ?_
    have hnorm : ‖(gr⁻¹ : ℂ) * z‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgr_pos] at hnorm
    nlinarith [mem_closedBall_zero_iff.mp hz, inv_mul_cancel₀ hgr_pos.ne', inv_pos.mpr hgr_pos]
  have hB : DifferentiableOn ℂ (fun z : ℂ => 1 - z - z ^ 2) (ball 0 (r + 1)) :=
    ((differentiableOn_const 1).sub differentiableOn_id).sub (differentiable_pow 2).differentiableOn
  have hsqrt5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hB'ne : deriv (fun z : ℂ => 1 - z - z ^ 2) ρ ≠ 0 := hB'ρ ▸ neg_ne_zero.mpr hsqrt5
  have hbig := meromorphic_div_simple_pole_isBigO hρ_ne hρ_norm (lt_add_one r) differentiableOn_id
    hB hBρ hB'ne hBne hasFPowerSeriesAt_fib
  have hequiv := meromorphic_div_simple_pole_isEquivalent hρ_ne hρ_norm (lt_add_one r)
    differentiableOn_id hB hρ_ne hBρ hB'ne hBne hasFPowerSeriesAt_fib
  have hterm : ∀ n : ℕ, (-ρ / (ρ * deriv (fun z : ℂ => 1 - z - z ^ 2) ρ)) * ρ⁻¹ ^ n =
      ((gr ^ n / Real.sqrt 5 : ℝ) : ℂ) := fun n => by
    rw [hB'ρ, show ρ⁻¹ = (gr : ℂ) by simp [ρ]]
    push_cast
    field_simp [hρ_ne, hsqrt5]
  simp only [id_eq, FormalMultilinearSeries.coeff_ofScalars, hterm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub] at hbig hequiv
  refine ⟨by simpa only [isBigO_norm_left, Complex.norm_real] using hbig.norm_left, ?_⟩
  have hlo' := hequiv.isLittleO.norm_left.norm_right
  simpa only [Asymptotics.IsEquivalent, Pi.sub_def, ← Complex.ofReal_sub,
    Complex.norm_real, isLittleO_norm_left, isLittleO_norm_right] using hlo'

/-- **Surjection / ordered Bell EGF asymptotics via the supercritical sequence schema**:
if `p` is the Taylor series of `(2 - Complex.exp z)⁻¹` at `0`, then for every
`r ∈ (Real.log 2, Real.sqrt ((Real.log 2) ^ 2 + (2 * Real.pi) ^ 2))`,
`p.coeff n = (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n + O(r⁻¹ ^ n)` and
`p.coeff n ~ (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n`. -/
theorem surjection_egf_asymptotics {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ}
    (hlo : Real.log 2 < r) (hhi : r < Real.sqrt ((Real.log 2) ^ 2 + (2 * Real.pi) ^ 2))
    (hp : HasFPowerSeriesAt (fun z : ℂ => (2 - Complex.exp z)⁻¹) p 0) :
    ((fun n : ℕ => p.coeff n - (2 * Real.log 2 : ℂ)⁻¹ * (Real.log 2 : ℂ)⁻¹ ^ n) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n) ∧
    ((fun n : ℕ => p.coeff n) ~[atTop]
      fun n : ℕ => (2 * Real.log 2 : ℂ)⁻¹ * (Real.log 2 : ℂ)⁻¹ ^ n) := by
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else (n.factorial : ℝ)⁻¹
  have hg_nn : ∀ n, 0 ≤ g n := fun n => Nat.rec le_rfl (fun _ _ => by positivity) n
  set G : ℂ → ℂ := fun z => Complex.exp z - 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hG : HasFPowerSeriesOnBall G (FormalMultilinearSeries.ofScalars ℂ fun n => (g n : ℂ)) 0
      (ENNReal.ofReal (r + 1)) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (r + 1) := ENNReal.ofReal_pos.mpr (by linarith)
    have hsub := ((NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := ℂ)).mono hpos le_top).sub
      ((hasFPowerSeriesOnBall_const (e := (0 : ℂ)) (c := (1 : ℂ))).mono hpos le_top)
    convert hsub using 1
    · ext z
      exact congrArg (· - 1) (congrFun Complex.exp_eq_exp_ℂ z)
    · ext n
      rcases n with _ | m <;>
        simp [g, NormedSpace.expSeries, FormalMultilinearSeries.ofScalars,
          constFormalMultilinearSeries, smul_eq_mul]
  have hexp_log2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (Real.log 2 : ℂ) → G z ≠ 1 := fun z hz hzρ hGz => by
    have hexp_eq : Complex.exp z = Complex.exp (Real.log 2 : ℂ) :=
      (sub_eq_zero.mp (by linear_combination hGz)).trans hexp_log2.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast
        (sq_abs k ▸ one_le_pow₀ (n := 2) (Int.one_le_abs fun h0 => hzρ (by simp [hk, h0])))
    have hnorm_sq : (Real.log 2) ^ 2 + (2 * Real.pi) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hk, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
        mul_one, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith [mul_pow (k : ℝ) (2 * Real.pi) 2, sq_nonneg (2 * Real.pi)]
    have hlt : r ^ 2 < (Real.log 2) ^ 2 + (2 * Real.pi) ^ 2 :=
      (pow_lt_pow_left₀ hhi (hlog2.trans hlo).le (by norm_num)).trans_eq
        (Real.sq_sqrt (by positivity))
    nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
  have hG' : deriv G (Real.log 2 : ℂ) = 2 := by
    have hd : HasDerivAt G (Complex.exp (Real.log 2 : ℂ)) (Real.log 2 : ℂ) := by
      simpa only [sub_zero] using
        (Complex.hasDerivAt_exp (Real.log 2 : ℂ)).fun_sub (hasDerivAt_const _ (1 : ℂ))
    rw [hd.deriv, hexp_log2]
  have hp' : HasFPowerSeriesAt (fun z : ℂ => (1 - G z)⁻¹) p 0 :=
    hp.congr (.of_forall fun z =>
      congrArg Inv.inv (by ring : 2 - Complex.exp z = 1 - (Complex.exp z - 1)))
  have hGρ : G (Real.log 2 : ℂ) = 1 := by
    simpa only [G, hexp_log2] using (by norm_num : (2 : ℂ) - 1 = 1)
  simpa only [hG', mul_comm (Real.log 2 : ℂ) (2 : ℂ)] using
    supercritical_seq_asymptotics_of_ne_one hg_nn hlog2 hlo (lt_add_one r) hG (by simp [G])
      hGρ hne hp'

/-- Analytic exponential generating function of the derangement numbers:
`exp (-z) / (1 - z) = ∑ (numDerangements n / n!) * z ^ n` near `0`. -/
theorem hasFPowerSeriesAt_derangements :
    HasFPowerSeriesAt (fun z : ℂ => Complex.exp (-z) / (1 - z))
      (FormalMultilinearSeries.ofScalars ℂ fun n => (numDerangements n : ℂ) / n.factorial) 0 := by
  refine ⟨1, ?_, zero_lt_one, fun {z} hz => ?_⟩
  · refine (FormalMultilinearSeries.ofScalars ℂ
      fun n => (numDerangements n : ℂ) / (n.factorial : ℂ)).le_radius_of_bound 1 (r := 1)
      fun n => ?_
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff_ofScalars,
      NNReal.coe_one, one_pow, mul_one, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hle : numDerangements n ≤ n.factorial := by
      calc numDerangements n = Fintype.card (derangements (Fin n)) :=
            card_derangements_fin_eq_numDerangements.symm
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_subtype_le _
        _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    exact (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr (Nat.cast_le.mpr hle)
  · rw [zero_add]
    have hz_lt : ‖z‖ < 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff] at hz
      exact hz
    have hexp_sum : HasSum (fun k : ℕ => (-z) ^ k / (k.factorial : ℂ)) (Complex.exp (-z)) := by
      rw [Complex.exp_eq_exp_ℂ]
      have h := (NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := ℂ)).hasSum
        (mem_eball.mpr (edist_lt_top (-z) 0))
      rw [zero_add] at h
      exact h.congr_fun fun k => by rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, div_eq_inv_mul]
    have hexp_norm : Summable fun k : ℕ => ‖(-z) ^ k / (k.factorial : ℂ)‖ := by
      simpa [norm_div, norm_pow, norm_neg, Complex.norm_natCast] using
        Real.summable_pow_div_factorial ‖z‖
    have hgeom_sum := hasSum_geometric_of_norm_lt_one hz_lt
    have hgeom_norm : Summable fun k : ℕ => ‖z ^ k‖ := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz_lt
    have hprod := hasSum_sum_range_mul_of_summable_norm hexp_norm hgeom_norm
    rw [hexp_sum.tsum_eq, hgeom_sum.tsum_eq, ← div_eq_mul_inv] at hprod
    refine hprod.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hder_sum : (numDerangements n : ℂ) / (n.factorial : ℂ) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
      have hZ : ((numDerangements n : ℤ) : ℂ) = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (((k + 1).ascFactorial (n - k) : ℕ) : ℂ) := by
        simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using
          congrArg (Int.cast (R := ℂ)) (numDerangements_sum n)
      rw [← Int.cast_natCast (numDerangements n), hZ, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfac_eq : (k.factorial : ℂ) * (((k + 1).ascFactorial (n - k) : ℕ) : ℂ) =
          (n.factorial : ℂ) := by
        exact_mod_cast (Nat.add_sub_of_le hkn ▸ Nat.factorial_mul_ascFactorial k (n - k))
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      linear_combination (-1 : ℂ) ^ k * hfac_eq
    rw [hder_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    symm
    rw [neg_eq_neg_one_mul, mul_pow, div_mul_eq_mul_div, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), div_mul_eq_mul_div]

/-- **Derangement asymptotics via meromorphic transfer**: for every `r > 1`, the derangement
probability `numDerangements n / n!` converges super-exponentially to `exp (-1)` with error
`O(r⁻¹ ^ n)`. -/
theorem derangement_egf_asymptotics {r : ℝ} (hr : 1 < r) :
    (fun n : ℕ => (numDerangements n : ℝ) / (n.factorial : ℝ) - Real.exp (-1)) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  have hA : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-z)) (ball 0 (r + 1)) :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
  have hB : DifferentiableOn ℂ (fun z : ℂ => 1 - z) (ball 0 (r + 1)) :=
    (differentiableOn_const 1).sub differentiableOn_id
  have hB' : deriv (fun z : ℂ => 1 - z) (1 : ℂ) = -1 := by
    simp
  have hbig := meromorphic_div_simple_pole_isBigO (ρ := (1 : ℂ)) one_ne_zero (by simpa using hr)
    (lt_add_one r) hA hB (sub_self 1) (hB' ▸ by norm_num)
    (fun z _ hne => sub_ne_zero.mpr hne.symm) hasFPowerSeriesAt_derangements
  have hsimp : (-Complex.exp (-1) / ((1 : ℂ) * deriv (fun z : ℂ => 1 - z) (1 : ℂ))) =
      ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [hB', show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    simp
  simp only [FormalMultilinearSeries.coeff_ofScalars, hsimp, inv_one, one_pow, mul_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub] at hbig
  simpa only [isBigO_norm_left, Complex.norm_real] using hbig.norm_left

end CombinatorialApplications

/-! ### Boundary and non-vacuity checks -/

private example :
    (fun n : ℕ => ((n + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ) * (1 : ℂ)⁻¹ ^ n) =O[atTop]
      fun n : ℕ => ((2 : ℝ)⁻¹) ^ n := by
  have hps : HasFPowerSeriesAt (fun z : ℂ => 1 / (1 - z) ^ 2)
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n + 1 : ℕ) : ℂ)) 0 := by
    simpa [Nat.choose_one_right, add_comm] using
      (hasFPowerSeriesOnBall_one_div_one_sub_div_pow 1 (ρ := (1 : ℂ)) one_ne_zero).hasFPowerSeriesAt
  have h := meromorphic_pole_order_isBigO (ρ := (1 : ℂ)) (m := 2) (r := 2)
    (c := fun j => if j = 1 then (1 : ℂ) else 0) (g := fun _ => (0 : ℂ))
    one_ne_zero (by norm_num) hps (differentiableOn_const 0).diffContOnCl
    (.of_forall fun z => by simp [Finset.sum_range_succ])
  simpa [Finset.sum_range_succ, Nat.choose_one_right, add_comm] using h

private example :
    (fun n : ℕ => (numDerangements n : ℝ) / (n.factorial : ℝ) - Real.exp (-1)) =O[atTop]
      fun n : ℕ => ((2 : ℝ)⁻¹) ^ n :=
  derangement_egf_asymptotics (by norm_num)

private example :
    (fun n : ℕ => (Nat.fib n : ℝ)) ~[atTop]
      fun n : ℕ => Real.goldenRatio ^ n / Real.sqrt 5 :=
  (fib_asymptotics (r := 1) (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
    Real.one_lt_goldenRatio).2

end Cslib.Combinatorics.Analytic
