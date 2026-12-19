/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.FirstOrder.MirrorDescent
public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeWeights
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plotkin–Shmoys–Tardos LP feasibility via Multiplicative Weights

Formalizes the **Plotkin–Shmoys–Tardos (PST)** framework for fractional packing/covering linear
programming feasibility via the Multiplicative Weights Update method ([PlotkinShmoysTardos1995];
[AroraHazanKale2012, §3.3, Theorem 3.2], locator not verified), proved directly as a client of
`CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeWeights` (`mw_regret_le`) and
`CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeUpdate` (`prob`, `adaptiveLoss`,
`adaptiveLoss_eq`).

## Main ideas

Given a convex domain `P ⊆ E` and `m = card ι` concave (in particular affine/linear) constraint
functions `a : ι → E → ℝ`, we wish to decide whether `∃ x ∈ P, ∀ i, 0 ≤ a i x` (up to additive
error `ε`) using a width-bounded oracle that solves a single weighted aggregation
`∃? x ∈ P, 0 ≤ ∑ i, p i * a i x` for any distribution `p` on `ι`:

* **Dual infeasibility certification (`pst_infeasible_of_dual_certificate`)**: whenever no `x ∈ P`
  satisfies `0 ≤ ∑ i, p i * a i x` for a nonnegative weight vector `p`, the system
  `∀ i, 0 ≤ a i x` is strictly infeasible on `P`.
* **Asymmetric-width `O(ρ ℓ log m / ε²)` feasibility (`pst_feasibility_asymmetric`,
  [AroraHazanKale2012, Theorem 3.2])**: when each oracle answer `x t ∈ P` satisfies the
  asymmetric width bound `a i (x t) ∈ [-ℓ, ρ]` (`0 < ℓ ≤ ρ`) and aggregated feasibility against
  the MWU distribution with `η = ε / (4 * ℓ)` (`0 < ε ≤ 2 * ℓ`), after `T ≥ 8 * ρ * ℓ * log m /
  ε ^ 2` rounds (`T > 0`), the uniform average `avgIterate x T ∈ P` satisfies `∀ i, -ε ≤ a i x̄`.
* **Fractional Covering LP (`pst_covering_lp`) and Fractional Packing LP (`pst_packing_lp`)**
  ([PlotkinShmoysTardos1995]; [AroraHazanKale2012, §3.3]): for `0 < b i`, nonnegative constraints
  `c i` with width `c i (x t) ≤ ρ * b i` (`1 ≤ ρ`), and `0 < ε ≤ 1`:
  - Covering (`b i ≤ c i x`): `T ≥ 8 * ρ * log m / ε ^ 2` oracle calls (linear in `ρ`) yield
    `x̄ ∈ P` with `∀ i, (1 - ε) * b i ≤ c i x̄`.
  - Packing (`c i x ≤ b i`): `T ≥ 16 * ρ * log m / ε ^ 2` oracle calls (linear in `ρ`) yield
    `x̄ ∈ P` with `∀ i, c i x̄ ≤ (1 + ε) * b i`.
* **End-to-end adaptive oracle driver (`PSTOutcome`, `pstAdaptiveRun`, `pstAdaptiveRun_spec`)**:
  wires an arbitrary `Option E` oracle directly through `Experts.adaptiveLoss` (`adaptiveLoss_eq`)
  and returns either an exact dual infeasibility certificate `p` or an `ε`-feasible primal average
  `x̄ ∈ P` in `⌈8 * ρ * ℓ * log m / ε ^ 2⌉₊` rounds.

## Main definitions

* `Cslib.Algorithms.Optimization.FirstOrder.PSTOutcome`: dichotomy result returning either an
  approximate primal feasible point `approxFeasible x̄` or a dual infeasibility certificate
  `infeasible p`.
* `Cslib.Algorithms.Optimization.FirstOrder.pstAdaptiveProb`,
  `Cslib.Algorithms.Optimization.FirstOrder.pstAdaptiveIterates`,
  `Cslib.Algorithms.Optimization.FirstOrder.pstAdaptiveRun`: adaptive MWU driver using
  `Experts.adaptiveLoss`.

## Main results

* `Cslib.Algorithms.Optimization.FirstOrder.pst_infeasible_of_dual_certificate`: dual certificate
  soundness.
* `Cslib.Algorithms.Optimization.FirstOrder.pst_feasibility_asymmetric`: general
  `O(ρ ℓ log m / ε²)` feasibility theorem ([AroraHazanKale2012, Theorem 3.2]).
* `Cslib.Algorithms.Optimization.FirstOrder.pst_feasibility_symmetric`: symmetric `[-ρ, ρ]`
  `O(ρ² log m / ε²)` specialization.
* `Cslib.Algorithms.Optimization.FirstOrder.pst_covering_lp`: `O(ρ log m / ε²)` fractional
  covering LP feasibility ([PlotkinShmoysTardos1995]; [AroraHazanKale2012, §3.3]).
* `Cslib.Algorithms.Optimization.FirstOrder.pst_packing_lp`: `O(ρ log m / ε²)` fractional
  packing LP feasibility ([PlotkinShmoysTardos1995]; [AroraHazanKale2012, §3.3]).
* `Cslib.Algorithms.Optimization.FirstOrder.pstAdaptiveRun_spec`: full feasible-vs-infeasible
  dichotomy for the adaptive MWU driver in `⌈8 * ρ * ℓ * log m / ε ^ 2⌉₊` oracle calls.

## References

Exact section, theorem, and equation locators in this module have not been verified against the
primary PDFs (locator not verified).

* [S. A. Plotkin, D. B. Shmoys, É. Tardos, *Fast Approximation Algorithms for Fractional Packing
  and Covering Problems*][PlotkinShmoysTardos1995] (locator not verified)
* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012], §3.3, Theorem 3.2 (locator not verified)
-/

public section

open Finset Real Set
open Cslib.MachineLearning.OnlineLearning.Experts

namespace Cslib.Algorithms.Optimization.FirstOrder

variable {E : Type*}
variable {ι : Type*} [Fintype ι]

/-! ### Dual infeasibility certification and Jensen helpers -/

/-- **Dual infeasibility certificate**: if `p` has nonnegative weights and every `x ∈ P` violates
the aggregated inequality (`∑ i, p i * a i x < 0`), then no `x ∈ P` satisfies `∀ i, 0 ≤ a i x`.
-/
theorem pst_infeasible_of_dual_certificate {P : Set E} {a : ι → E → ℝ} {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hneg : ∀ x ∈ P, ∑ i, p i * a i x < 0) :
    ¬ ∃ x ∈ P, ∀ i, 0 ≤ a i x := by
  rintro ⟨x, hxP, hax⟩
  have hnn : 0 ≤ ∑ i, p i * a i x := sum_nonneg fun i _ => mul_nonneg (hp i) (hax i)
  linarith [hneg x hxP]

/-- If every round `t < T` satisfies the unscaled aggregated oracle inequality
`0 ≤ ∑ j, prob (mwFactor η) (fun s k => g s k / ρ) t j * g t j` with `0 < ρ`, then the total
expected MWU loss over `T` rounds is nonnegative. -/
theorem pst_mwu_sum_nonneg {g : ℕ → ι → ℝ} {ρ η : ℝ} {T : ℕ} (hρ : 0 < ρ)
    (horacle : ∀ t < T, 0 ≤ ∑ j, prob (mwFactor η) (fun s k => g s k / ρ) t j * g t j) :
    0 ≤ ∑ t ∈ range T, ∑ j, prob (mwFactor η) (fun s k => g s k / ρ) t j * (g t j / ρ) := by
  refine sum_nonneg fun t ht => ?_
  have hdiv : ∑ j, prob (mwFactor η) (fun s k => g s k / ρ) t j * (g t j / ρ) =
      (∑ j, prob (mwFactor η) (fun s k => g s k / ρ) t j * g t j) / ρ := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [hdiv]
  exact div_nonneg (horacle t (mem_range.mp ht)) hρ.le

section InnerProduct

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Asymmetric-width and symmetric-width PST feasibility ([AroraHazanKale2012, Theorem 3.2]) -/

/-- Elementary one-sided absolute-value bound: if `-c ≤ u` and `0 ≤ η`, then
`u + η * |u| ≤ (1 + η) * u + 2 * η * c`. -/
private theorem add_mul_abs_le_of_neg_le {u c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (hu : -c ≤ u) :
    u + η * |u| ≤ (1 + η) * u + 2 * η * c := by
  rcases le_total 0 u with h0 | h0
  · rw [abs_of_nonneg h0]
    nlinarith
  · rw [abs_of_nonpos h0]
    nlinarith

/-- Elementary one-sided absolute-value bound for a difference of nonnegative reals:
if `0 ≤ q`, `0 ≤ r`, and `0 ≤ η`, then `(q - r) + η * |q - r| ≤ (1 + η) * q - (1 - η) * r`. -/
private theorem sub_add_mul_abs_le {q r η : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hη : 0 ≤ η) :
    (q - r) + η * |q - r| ≤ (1 + η) * q - (1 - η) * r := by
  have htri : |q - r| ≤ q + r := by
    calc |q - r| ≤ |q| + |r| := abs_sub q r
      _ = q + r := by rw [abs_of_nonneg hq, abs_of_nonneg hr]
  have hmul := mul_le_mul_of_nonneg_left htri hη
  linarith

/-- **Asymmetric-width Plotkin–Shmoys–Tardos LP Feasibility**
([AroraHazanKale2012, §3.3, Theorem 3.2]):
for a convex set `P`, concave constraints `a : ι → E → ℝ`, asymmetric width parameters
`0 < ℓ ≤ ρ`, accuracy `0 < ε ≤ 2 * ℓ`, and horizon `T > 0` with
`8 * ρ * ℓ * log (card ι) ≤ ε ^ 2 * T`:
if every oracle answer `x t ∈ P` (`t < T`) satisfies width `a i (x t) ∈ [-ℓ, ρ]` and aggregated
feasibility against the MWU distribution with learning rate `η = ε / (4 * ℓ)` and rescaled loss
`a j (x s) / ρ`, then `avgIterate x T ∈ P` and `∀ i, -ε ≤ a i (avgIterate x T)`. -/
theorem pst_feasibility_asymmetric {P : Set E} {a : ι → E → ℝ} {x : ℕ → E}
    {ℓ ρ ε : ℝ} {T : ℕ}
    (hP : Convex ℝ P) (ha : ∀ i, ConcaveOn ℝ P (a i))
    (hℓ : 0 < ℓ) (hℓρ : ℓ ≤ ρ) (hε : 0 < ε) (hε' : ε ≤ 2 * ℓ)
    (hT0 : 0 < T) (hT : 8 * ρ * ℓ * log (Fintype.card ι) ≤ ε ^ 2 * (T : ℝ))
    (hx : ∀ t < T, x t ∈ P)
    (hwidth : ∀ t < T, ∀ i, a i (x t) ∈ Icc (-ℓ) ρ)
    (horacle : ∀ t < T,
      0 ≤ ∑ j, prob (mwFactor (ε / (4 * ℓ))) (fun s k => a k (x s) / ρ) t j * a j (x t)) :
    avgIterate x T ∈ P ∧ ∀ i, -ε ≤ a i (avgIterate x T) := by
  have hρ : 0 < ρ := hℓ.trans_le hℓρ
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT0
  refine ⟨avgIterate_mem hP hT0 hx, fun i => ?_⟩
  set η := ε / (4 * ℓ)
  set loss : ℕ → ι → ℝ := fun s k => a k (x s) / ρ
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hη_le : η ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  have hloss_bd : ∀ s < T, ∀ k, |loss s k| ≤ 1 := fun s hs k => abs_le.mpr
    ⟨(le_div_iff₀ hρ).mpr (by linarith [(hwidth s hs k).1]),
      (div_le_iff₀ hρ).mpr (by linarith [(hwidth s hs k).2])⟩
  have hreg := mw_regret_le (ℓ := loss) (T := T) hη_pos hη_le hloss_bd i
  have hnonneg := pst_mwu_sum_nonneg (g := fun s k => a k (x s)) (η := η) hρ horacle
  have hsum_abs :
      ∑ t ∈ range T, loss t i + η * ∑ t ∈ range T, |loss t i| ≤
        (1 + η) * (∑ t ∈ range T, loss t i) + 2 * η * (ℓ / ρ) * (T : ℝ) := by
    have hpt : ∀ t ∈ range T,
        loss t i + η * |loss t i| ≤ (1 + η) * loss t i + 2 * η * (ℓ / ρ) := fun t ht => by
      refine add_mul_abs_le_of_neg_le (div_nonneg hℓ.le hρ.le) hη_pos.le ?_
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (hwidth t (mem_range.mp ht) i).1 hρ.le
    have hs := sum_le_sum hpt
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
    linarith
  have hlog_bd : ρ * (log (Fintype.card ι) / η) / (T : ℝ) ≤ ε / 2 := by
    have heq : ρ * (log (Fintype.card ι) / η) / (T : ℝ) =
        4 * ρ * ℓ * log (Fintype.card ι) / (ε * (T : ℝ)) := by
      dsimp only [η]
      field_simp
    rw [heq, div_le_div_iff₀ (mul_pos hε hTr) zero_lt_two]
    linarith
  have h0 : 0 ≤ (1 + η) * (∑ t ∈ range T, loss t i) + 2 * η * (ℓ / ρ) * (T : ℝ) +
      log (Fintype.card ι) / η := by linarith
  have hmul := mul_le_mul_of_nonneg_left h0 (div_nonneg hρ.le hTr.le)
  have hsimp : (ρ / (T : ℝ)) * ((1 + η) * (∑ t ∈ range T, loss t i) +
      2 * η * (ℓ / ρ) * (T : ℝ) + log (Fintype.card ι) / η) =
      (1 + η) * ((∑ t ∈ range T, a i (x t)) / (T : ℝ)) +
        ε / 2 + ρ * (log (Fintype.card ι) / η) / (T : ℝ) := by
    have hloss_sum : ∑ t ∈ range T, loss t i = (∑ t ∈ range T, a i (x t)) / ρ := by
      simp only [loss, ← sum_div]
    rw [hloss_sum]
    dsimp only [η]
    field_simp
    ring
  have hj := mul_le_mul_of_nonneg_left (avg_le_concaveOn_avgIterate (ha i) hT0 hx)
    (by linarith : 0 ≤ 1 + η)
  rcases le_total 0 (a i (avgIterate x T)) with hge | hlt
  · linarith
  · nlinarith

/-- **Symmetric-width `O(ρ² log m / ε²)` PST Feasibility**:
specialization of `pst_feasibility_asymmetric` when `|a i (x t)| ≤ ρ` (`ℓ = ρ`). -/
theorem pst_feasibility_symmetric {P : Set E} {a : ι → E → ℝ} {x : ℕ → E}
    {ρ ε : ℝ} {T : ℕ}
    (hP : Convex ℝ P) (ha : ∀ i, ConcaveOn ℝ P (a i))
    (hρ : 0 < ρ) (hε : 0 < ε) (hε' : ε ≤ 2 * ρ)
    (hT0 : 0 < T) (hT : 8 * ρ ^ 2 * log (Fintype.card ι) ≤ ε ^ 2 * (T : ℝ))
    (hx : ∀ t < T, x t ∈ P)
    (hwidth : ∀ t < T, ∀ i, |a i (x t)| ≤ ρ)
    (horacle : ∀ t < T,
      0 ≤ ∑ j, prob (mwFactor (ε / (4 * ρ))) (fun s k => a k (x s) / ρ) t j * a j (x t)) :
    avgIterate x T ∈ P ∧ ∀ i, -ε ≤ a i (avgIterate x T) :=
  pst_feasibility_asymmetric hP ha hρ le_rfl hε hε' hT0 (by linarith [sq ρ]) hx
    (fun t ht i => abs_le.mp (hwidth t ht i)) horacle

/-! ### Fractional Covering and Packing LPs in `O(ρ log m / ε²)` calls (linear in `ρ`) -/

/-- **Plotkin–Shmoys–Tardos Fractional Covering LP Feasibility**
([PlotkinShmoysTardos1995]; [AroraHazanKale2012, §3.3]):
for convex `P`, `m = card ι` concave nonnegative covering constraints `c i` with targets `0 < b i`,
width `c i (x t) ≤ ρ * b i` (`1 ≤ ρ`), accuracy `0 < ε ≤ 1`, and horizon `T > 0` with
`8 * ρ * log m ≤ ε ^ 2 * T` (**linear in `ρ`**):
if each oracle point `x t ∈ P` satisfies the aggregated covering inequality
`∑ j, p t j ≤ ∑ j, p t j * (c j (x t) / b j)` under the MWU distribution `p t` with `η = ε / 4`,
then `avgIterate x T ∈ P` and `∀ i, (1 - ε) * b i ≤ c i (avgIterate x T)`. -/
theorem pst_covering_lp {P : Set E} {c : ι → E → ℝ} {b : ι → ℝ} {x : ℕ → E}
    {ρ ε : ℝ} {T : ℕ}
    (hP : Convex ℝ P) (hc : ∀ i, ConcaveOn ℝ P (c i)) (hb : ∀ i, 0 < b i)
    (hρ : 1 ≤ ρ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hT0 : 0 < T) (hT : 8 * ρ * log (Fintype.card ι) ≤ ε ^ 2 * (T : ℝ))
    (hx : ∀ t < T, x t ∈ P)
    (hnonneg : ∀ t < T, ∀ i, 0 ≤ c i (x t))
    (hwidth : ∀ t < T, ∀ i, c i (x t) ≤ ρ * b i)
    (horacle : ∀ t < T,
      0 ≤ ∑ j, prob (mwFactor (ε / 4)) (fun s k => (c k (x s) / b k - 1) / ρ) t j *
        (c j (x t) / b j - 1)) :
    avgIterate x T ∈ P ∧ ∀ i, (1 - ε) * b i ≤ c i (avgIterate x T) := by
  let a : ι → E → ℝ := fun i z => c i z / b i - 1
  have ha : ∀ i, ConcaveOn ℝ P (a i) := fun i => by
    refine ⟨hP, fun u hu v hv α β hα hβ hαβ => ?_⟩
    have hci := (hc i).2 hu hv hα hβ hαβ
    have hbi := hb i
    simp only [a, smul_eq_mul] at hci ⊢
    have hdiv := div_le_div_of_nonneg_right hci hbi.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    nlinarith
  have hbase := pst_feasibility_asymmetric (a := a) (ℓ := 1) (ρ := ρ) (ε := ε) hP ha
    zero_lt_one hρ hε (by linarith) hT0 (by linarith) hx
    (fun t ht i => by
      dsimp only [a]
      refine ⟨?_, ?_⟩
      · have h0 : 0 ≤ c i (x t) / b i := div_nonneg (hnonneg t ht i) (hb i).le
        linarith
      · have h1 : c i (x t) / b i ≤ ρ := (div_le_iff₀ (hb i)).mpr (hwidth t ht i)
        linarith)
    (by simpa only [mul_one] using horacle)
  refine ⟨hbase.1, fun i => ?_⟩
  have hi := hbase.2 i
  dsimp only [a] at hi
  have h1 : 1 - ε ≤ c i (avgIterate x T) / b i := by linarith
  exact (le_div_iff₀ (hb i)).mp h1

/-- **Plotkin–Shmoys–Tardos Fractional Packing LP Feasibility**
([PlotkinShmoysTardos1995]; [AroraHazanKale2012, §3.3]):
for convex `P`, `m = card ι` convex nonnegative packing constraints `c i` with capacities
`0 < b i`, width `c i (x t) ≤ ρ * b i` (`1 ≤ ρ`), accuracy `0 < ε ≤ 1`, and horizon `T > 0` with
`16 * ρ * log m ≤ ε ^ 2 * T` (**linear in `ρ`**):
if each oracle point `x t ∈ P` satisfies the aggregated packing inequality
`∑ j, p t j * (c j (x t) / b j) ≤ ∑ j, p t j` under the MWU distribution `p t` with `η = ε / 4`,
then `avgIterate x T ∈ P` and `∀ i, c i (avgIterate x T) ≤ (1 + ε) * b i`. -/
theorem pst_packing_lp {P : Set E} {c : ι → E → ℝ} {b : ι → ℝ} {x : ℕ → E}
    {ρ ε : ℝ} {T : ℕ}
    (hP : Convex ℝ P) (hc : ∀ i, ConvexOn ℝ P (c i)) (hb : ∀ i, 0 < b i)
    (hρ : 1 ≤ ρ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hT0 : 0 < T) (hT : 16 * ρ * log (Fintype.card ι) ≤ ε ^ 2 * (T : ℝ))
    (hx : ∀ t < T, x t ∈ P)
    (hnonneg : ∀ t < T, ∀ i, 0 ≤ c i (x t))
    (hwidth : ∀ t < T, ∀ i, c i (x t) ≤ ρ * b i)
    (horacle : ∀ t < T,
      0 ≤ ∑ j, prob (mwFactor (ε / 4)) (fun s k => (1 - c k (x s) / b k) / ρ) t j *
        (1 - c j (x t) / b j)) :
    avgIterate x T ∈ P ∧ ∀ i, c i (avgIterate x T) ≤ (1 + ε) * b i := by
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT0
  refine ⟨avgIterate_mem hP hT0 hx, fun i => ?_⟩
  set η := ε / 4
  set loss : ℕ → ι → ℝ := fun s k => (1 - c k (x s) / b k) / ρ
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by
    dsimp only [η]
    linarith
  have hloss_bd : ∀ s < T, ∀ k, |loss s k| ≤ 1 := fun s hs k => by
    have h0 : 0 ≤ c k (x s) / b k := div_nonneg (hnonneg s hs k) (hb k).le
    have h1 : c k (x s) / b k ≤ ρ := (div_le_iff₀ (hb k)).mpr (hwidth s hs k)
    exact abs_le.mpr ⟨(le_div_iff₀ hρpos).mpr (by linarith), (div_le_iff₀ hρpos).mpr (by linarith)⟩
  have hreg := mw_regret_le (ℓ := loss) (T := T) hη_pos hη_le hloss_bd i
  have hnonneg_lhs := pst_mwu_sum_nonneg (g := fun s k => 1 - c k (x s) / b k) (η := η) hρpos
    horacle
  have habs_pt : ∀ t ∈ range T,
      loss t i + η * |loss t i| ≤ (1 + η) * (1 / ρ) - (1 - η) * (c i (x t) / (ρ * b i)) := by
    intro t ht
    have hsplit : loss t i = 1 / ρ - c i (x t) / (ρ * b i) := by
      dsimp only [loss]
      have hbi := (hb i).ne'
      field_simp
    rw [hsplit]
    exact sub_add_mul_abs_le (by positivity)
      (div_nonneg (hnonneg t (mem_range.mp ht) i) (mul_nonneg hρpos.le (hb i).le)) hη_pos.le
  have hsum := sum_le_sum habs_pt
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hlog_bd : ρ * (log (Fintype.card ι) / η) / (T : ℝ) ≤ ε / 4 := by
    have heq : ρ * (log (Fintype.card ι) / η) / (T : ℝ) =
        4 * ρ * log (Fintype.card ι) / (ε * (T : ℝ)) := by
      dsimp only [η]
      field_simp
    rw [heq, div_le_div_iff₀ (mul_pos hε hTr) (by norm_num)]
    linarith
  have h0 : 0 ≤ (T : ℝ) * ((1 + η) * (1 / ρ)) -
      (1 - η) * ∑ t ∈ range T, c i (x t) / (ρ * b i) + log (Fintype.card ι) / η := by linarith
  have hmul := mul_le_mul_of_nonneg_left h0 (div_nonneg hρpos.le hTr.le)
  have hsimp : (ρ / (T : ℝ)) * ((T : ℝ) * ((1 + η) * (1 / ρ)) -
      (1 - η) * ∑ t ∈ range T, c i (x t) / (ρ * b i) + log (Fintype.card ι) / η) =
      (1 + η) - (1 - η) * ((∑ t ∈ range T, c i (x t)) / (T : ℝ) / b i) +
        ρ * (log (Fintype.card ι) / η) / (T : ℝ) := by
    rw [← sum_div]
    have hbi := (hb i).ne'
    field_simp
  have h1m : 0 < 1 - η := by
    dsimp only [η]
    linarith
  have hj_div : c i (avgIterate x T) / b i ≤ (∑ t ∈ range T, c i (x t)) / (T : ℝ) / b i :=
    div_le_div_of_nonneg_right (convexOn_avgIterate_le_avg (hc i) hT0 hx) (hb i).le
  have h2 := mul_le_mul_of_nonneg_left hj_div h1m.le
  have h3 : 1 + η + ε / 4 ≤ (1 - η) * (1 + ε) := by
    dsimp only [η]
    nlinarith
  exact (div_le_iff₀ (hb i)).mp (le_of_mul_le_mul_left (by linarith) h1m)

end InnerProduct

/-! ### Adaptive oracle driver and feasible-vs-infeasible dichotomy -/

/-- Outcome of the adaptive Plotkin–Shmoys–Tardos MWU driver: either an approximate primal
feasible point `approxFeasible x̄`, or a dual infeasibility certificate `infeasible p`. -/
inductive PSTOutcome (E ι : Type*) where
  /-- An `ε`-approximately feasible primal average `x̄ ∈ P`. -/
  | approxFeasible (x : E) : PSTOutcome E ι
  /-- A nonnegative dual weight vector `p : ι → ℝ` certifying infeasibility. -/
  | infeasible (p : ι → ℝ) : PSTOutcome E ι

/-- Adaptive MWU loss sequence induced by an `Option E` oracle on constraints `a` with width `ρ`
and learning rate `η` (returning zero loss if the oracle reports `none`). -/
@[expose] noncomputable def pstAdaptiveLoss (a : ι → E → ℝ) (ρ η : ℝ)
    (oracle : (ι → ℝ) → Option E) : ℕ → ι → ℝ :=
  adaptiveLoss (mwFactor η) fun _ p j =>
    match oracle p with
    | some x => a j x / ρ
    | none => 0

/-- Round-`t` MWU distribution against `pstAdaptiveLoss`. -/
@[expose] noncomputable def pstAdaptiveProb (a : ι → E → ℝ) (ρ η : ℝ)
    (oracle : (ι → ℝ) → Option E) (t : ℕ) : ι → ℝ :=
  prob (mwFactor η) (pstAdaptiveLoss a ρ η oracle) t

/-- Unfolding equation for `pstAdaptiveLoss` via `Experts.adaptiveLoss_eq`. -/
theorem pstAdaptiveLoss_apply (a : ι → E → ℝ) (ρ η : ℝ) (oracle : (ι → ℝ) → Option E)
    (t : ℕ) (k : ι) :
    pstAdaptiveLoss a ρ η oracle t k =
      match oracle (pstAdaptiveProb a ρ η oracle t) with
      | some x => a k x / ρ
      | none => 0 :=
  congrFun (adaptiveLoss_eq (mwFactor η)
    (fun _ p j => match oracle p with | some x => a j x / ρ | none => 0) t) k

/-- At every round `t`, the adaptive MWU weights form a valid probability distribution on `ι` and
every multiplicative update factor is strictly positive, provided the oracle respects the upper
width bound `a i x ≤ ρ` (`0 < ρ`, `0 < η ≤ 1 / 2`). -/
theorem pstAdaptiveProb_spec [Nonempty ι] {a : ι → E → ℝ} {ρ η : ℝ}
    (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2)
    (oracle : (ι → ℝ) → Option E)
    (hupper : ∀ p x, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → oracle p = some x → ∀ i, a i x ≤ ρ)
    (t : ℕ) :
    (∀ i, 0 ≤ pstAdaptiveProb a ρ η oracle t i) ∧
      ∑ i, pstAdaptiveProb a ρ η oracle t i = 1 ∧
      ∀ i, 0 < mwFactor η (pstAdaptiveLoss a ρ η oracle t i) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hφ : ∀ s < t, ∀ i, 0 < mwFactor η (pstAdaptiveLoss a ρ η oracle s i) :=
      fun s hs i => (ih s hs).2.2 i
    have hp_nn : ∀ i, 0 ≤ pstAdaptiveProb a ρ η oracle t i := prob_nonneg hφ
    have hp_sum : ∑ i, pstAdaptiveProb a ρ η oracle t i = 1 := sum_prob hφ
    refine ⟨hp_nn, hp_sum, fun i => ?_⟩
    rw [pstAdaptiveLoss_apply]
    cases hopt : oracle (pstAdaptiveProb a ρ η oracle t) with
    | none => simp [mwFactor_apply]
    | some x =>
      have hle1 : a i x / ρ ≤ 1 := (div_le_one hρ).mpr (hupper _ x hp_nn hp_sum hopt i)
      rw [mwFactor_apply]
      nlinarith

section AdaptiveRun

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Round-`t` primal iterate extracted from `oracle (pstAdaptiveProb ...)`, defaulting to `0` on
infeasible rounds. -/
@[expose] noncomputable def pstAdaptiveIterates (a : ι → E → ℝ) (ρ η : ℝ)
    (oracle : (ι → ℝ) → Option E) (t : ℕ) : E :=
  match oracle (pstAdaptiveProb a ρ η oracle t) with
  | some x => x
  | none => 0

/-- Adaptive Plotkin–Shmoys–Tardos driver over `T` rounds: if any round `t < T` sees
`oracle (p t) = none`, returns `infeasible (p t)`; otherwise returns
`approxFeasible (avgIterate x T)`. -/
@[expose] noncomputable def pstAdaptiveRun (a : ι → E → ℝ) (ρ η : ℝ)
    (oracle : (ι → ℝ) → Option E) (T : ℕ) : PSTOutcome E ι :=
  open Classical in
  if h : ∃ t < T, oracle (pstAdaptiveProb a ρ η oracle t) = none then
    PSTOutcome.infeasible (pstAdaptiveProb a ρ η oracle h.choose)
  else
    PSTOutcome.approxFeasible (avgIterate (pstAdaptiveIterates a ρ η oracle) T)

/-- **End-to-end Plotkin–Shmoys–Tardos adaptive dichotomy**
([PlotkinShmoysTardos1995]; [AroraHazanKale2012, §3.3, Theorem 3.2]):
for `2 ≤ card ι`, convex `P`, concave constraints `a`, width `0 < ℓ ≤ ρ`, accuracy `0 < ε ≤ 2 * ℓ`,
and a sound width-bounded oracle `oracle`:
running `pstAdaptiveRun` for `T = ⌈8 * ρ * ℓ * log (card ι) / ε ^ 2⌉₊` rounds returns either
- `infeasible p` with `∀ i, 0 ≤ p i`, `∑ i, p i = 1`, and `¬ ∃ x ∈ P, ∀ i, 0 ≤ a i x`, or
- `approxFeasible x̄` with `x̄ ∈ P` and `∀ i, -ε ≤ a i x̄`. -/
theorem pstAdaptiveRun_spec [Nonempty ι] {P : Set E} {a : ι → E → ℝ} {ℓ ρ ε : ℝ}
    (hm : 2 ≤ Fintype.card ι) (hP : Convex ℝ P) (ha : ∀ i, ConcaveOn ℝ P (a i))
    (hℓ : 0 < ℓ) (hℓρ : ℓ ≤ ρ) (hε : 0 < ε) (hε' : ε ≤ 2 * ℓ)
    (oracle : (ι → ℝ) → Option E)
    (hsome : ∀ p x, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → oracle p = some x →
      x ∈ P ∧ (∀ i, a i x ∈ Icc (-ℓ) ρ) ∧ 0 ≤ ∑ j, p j * a j x)
    (hnone : ∀ p, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → oracle p = none →
      ∀ x ∈ P, ∑ j, p j * a j x < 0) :
    let T := ⌈8 * ρ * ℓ * log (Fintype.card ι) / ε ^ 2⌉₊
    match pstAdaptiveRun a ρ (ε / (4 * ℓ)) oracle T with
    | PSTOutcome.approxFeasible xbar => xbar ∈ P ∧ ∀ i, -ε ≤ a i xbar
    | PSTOutcome.infeasible p => (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ¬ ∃ x ∈ P, ∀ i, 0 ≤ a i x := by
  classical
  intro T
  have hρ : 0 < ρ := hℓ.trans_le hℓρ
  have hlog : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hm)
  have hT0 : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have hT : 8 * ρ * ℓ * log (Fintype.card ι) ≤ ε ^ 2 * (T : ℝ) := by
    have hc := Nat.le_ceil (8 * ρ * ℓ * log (Fintype.card ι) / ε ^ 2)
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at hc
    linarith
  set η := ε / (4 * ℓ)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hη_le : η ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  have hinv := pstAdaptiveProb_spec (a := a) hρ hη_pos hη_le oracle
    (fun p x hp1 hp2 hopt i => ((hsome p x hp1 hp2 hopt).2.1 i).2)
  dsimp only [pstAdaptiveRun]
  split_ifs with hex
  · set t₀ := hex.choose
    have hpt := hinv t₀
    exact ⟨hpt.1, hpt.2.1,
      pst_infeasible_of_dual_certificate hpt.1 (hnone _ hpt.1 hpt.2.1 hex.choose_spec.2)⟩
  · push Not at hex
    have hsome_all : ∀ t < T, ∃ x, oracle (pstAdaptiveProb a ρ η oracle t) = some x :=
      fun t ht => Option.ne_none_iff_exists'.mp (hex t ht)
    have hloss_eq : ∀ s < T, pstAdaptiveLoss a ρ η oracle s =
        fun k => a k (pstAdaptiveIterates a ρ η oracle s) / ρ := by
      intro s hs
      funext k
      obtain ⟨x, hx⟩ := hsome_all s hs
      rw [pstAdaptiveLoss_apply, pstAdaptiveIterates, hx]
    have hprob_eq : ∀ t < T, pstAdaptiveProb a ρ η oracle t =
        prob (mwFactor η) (fun s k => a k (pstAdaptiveIterates a ρ η oracle s) / ρ) t :=
      fun t ht => prob_congr fun s hs => hloss_eq s (lt_trans hs ht)
    have hx_spec : ∀ t < T,
        pstAdaptiveIterates a ρ η oracle t ∈ P ∧
        (∀ i, a i (pstAdaptiveIterates a ρ η oracle t) ∈ Icc (-ℓ) ρ) ∧
        0 ≤ ∑ j, prob (mwFactor η)
          (fun s k => a k (pstAdaptiveIterates a ρ η oracle s) / ρ) t j *
          a j (pstAdaptiveIterates a ρ η oracle t) := by
      intro t ht
      obtain ⟨x, hx⟩ := hsome_all t ht
      have hpt := hinv t
      have hs := hsome _ x hpt.1 hpt.2.1 hx
      rw [pstAdaptiveIterates, hx, ← hprob_eq t ht]
      exact hs
    exact pst_feasibility_asymmetric hP ha hℓ hℓρ hε hε' hT0 hT
      (fun t ht => (hx_spec t ht).1)
      (fun t ht => (hx_spec t ht).2.1)
      (fun t ht => (hx_spec t ht).2.2)

end AdaptiveRun

end Cslib.Algorithms.Optimization.FirstOrder
