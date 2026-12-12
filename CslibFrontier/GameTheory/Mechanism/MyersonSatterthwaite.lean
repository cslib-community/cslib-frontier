/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.VirtualValue
public import Mathlib.MeasureTheory.Measure.Prod
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Budget deficits in efficient bilateral trade

In bilateral trade, a buyer with private valuation `v_b` and a seller with private cost `v_s`
independently draw their types from distributions `μ_b` on `[a_b, b_b]` and `μ_s` on `[a_s, b_s]`.
A direct-revelation bilateral trade mechanism (`BilateralTrade.Mechanism`) maps reported types
`(v_b, v_s)` to a trade probability `trade v_b v_s` and expected transfers `buyerPayment v_b v_s`
(paid by the buyer) and `sellerPayment v_b v_s` (received by the seller). The buyer's quasilinear
utility is `v_b · q − p_b` and the seller's net utility over retaining the item is `p_s − v_s · q`.

With independent valuation laws whose interval interiors overlap and whose densities are positive
there, every Bayesian incentive-compatible (`IsBIC`), interim individually rational
(`IsInterimIR`), ex-post efficient (`IsExPostEfficient`) mechanism with integrable payments runs a
strict expected deficit. Hence it fails ex-ante weak budget balance (`IsExAnteBudgetBalanced`,
i.e., `E[p_b − p_s] ≥ 0`).

The Myerson–Satterthwaite impossibility result is
[Corollary 1, §3, p. 273][MyersonSatterthwaite1983].
In that result the buyer and seller share a single transfer, so the expected surplus is zero.
This module uses the paper's broker model (§5, pp. 278–279), where the buyer payment is `x₂`, the
seller payment is `x₁`, and their expected difference is the broker's expected profit `U₀`.
Lean assumes product-integrable payments, which give integrable slices almost everywhere, and
uses the totalized integral for each interim payment. The paper works with per-type expected
payments and allocation probabilities in `[0, 1]`. Lean states efficiency on all unequal real
reports. Extending the paper's allocation outside the type intervals by the same efficiency rule
leaves interim utilities on those intervals unchanged. The Lean definition leaves allocation on
ties unrestricted, which does not affect interim utilities under atomless laws.

The proof uses Myerson's one-dimensional utility identity on arbitrary intervals `[a, b]`
(`SingleParameter.IsTruthfulOn.utility_sub_utility_eq_integral`) together with Fubini's
theorem on the upper/lower tails and the layer-cake identity for expected gains from trade:
for any atomless distributions supported on `[a_b, b_b]` and `[a_s, b_s]` with
`max a_b a_s ≤ min b_b b_s`, every BIC, ex-post efficient mechanism with integrable payments
satisfies the exact identity
```
  E[p_b − p_s] + U_b(a_b) + U_s(b_s)
    = − ∫ t in (max a_b a_s, min b_b b_s], μ_b([t, ∞)) · μ_s((−∞, t]) dt.
```
The display after Theorem 3 (p. 279) gives the identity for the paper's continuous positive
densities, with an oriented integral from `a₂` to `b₁` and no intersection hypothesis. In its
notation, `U₂(a₂) = U_b(a_b)` and `U₁(b₁) = U_s(b_s)`. For intersecting type intervals the tail
product equals `(1 - F₂) F₁` and vanishes outside their intersection within `[a₂, b₁]`. The Lean
set-integral identity requires the intervals to overlap or meet at an endpoint.

When the densities are positive on `(a_b, b_b)` and `(a_s, b_s)` and `max a_b a_s < min b_b b_s`,
the integral on the right is strictly positive, so interim individual rationality
(`U_b(a_b) ≥ 0`, `U_s(b_s) ≥ 0`) forces strictly negative expected budget surplus
`E[p_b − p_s] < 0`. For independent `Uniform[0, 1]` types, the deficit is at least `1/6`
(`E[p_b − p_s] ≤ −1/6`).

When a price separates the supports (`b_s ≤ c ≤ a_b`), `BilateralTrade.fixedPrice c` trades at
that price throughout the type intervals and is BIC, interim IR, ex-post efficient, and exactly
budget-balanced (`E[p_b − p_s] = 0`).

## Main definitions

* `BilateralTrade.HasValueDensityOn`: valuation distribution on `[a, b]` with interior-positive
  density `f`.
* `BilateralTrade.Mechanism`: bilateral trade allocation and transfer rules.
* `BilateralTrade.Mechanism.IsBIC`, `IsInterimIR`, `IsExPostEfficient`, `IsExAnteBudgetBalanced`.
* `BilateralTrade.fixedPrice`: efficient trade rule with a fixed transfer `c` on trade.

## Main results

* `BilateralTrade.Mechanism.IsBIC.budget_surplus_eq_of_isExPostEfficient`: exact budget surplus
  identity for atomless overlapping distributions.
* `BilateralTrade.Mechanism.budget_surplus_neg_of_hasValueDensityOn` and
  `BilateralTrade.Mechanism.not_isExAnteBudgetBalanced_of_hasValueDensityOn`: strict expected
  deficit and failure of ex-ante weak budget balance for overlapping positive-density laws.
* `BilateralTrade.Mechanism.budget_surplus_uniform_eq`,
  `BilateralTrade.Mechanism.budget_surplus_uniform_le_neg_one_sixth`,
  `BilateralTrade.Mechanism.not_isExAnteBudgetBalanced_uniform`: explicit `Uniform[0, 1]` deficit
  `−1/6`.
* `BilateralTrade.fixedPrice_isBIC_and_isInterimIR`,
  `BilateralTrade.fixedPrice_isExPostEfficient`, `BilateralTrade.fixedPrice_isExAnteBudgetBalanced`:
  feasibility on supports separated by the price `b_s ≤ c ≤ a_b`.

## References

* [R. B. Myerson, M. A. Satterthwaite, *Efficient mechanisms for bilateral
  trading*][MyersonSatterthwaite1983]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
* [N. Nisan, *Introduction to Mechanism Design (for Computer Scientists)*][Nisan2007]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.BilateralTrade

/-! ### Value distributions on `[a, b]` -/

/-- `μ` is a valuation distribution on `[a, b]` with measurable density `f`, positive on the
open interior `(a, b)`. Generalizes `SingleParameter.HasValueDensity` from `[0, h]` to `[a, b]`. -/
structure HasValueDensityOn (μ : Measure ℝ) (f : ℝ → NNReal) (a b : ℝ) : Prop where
  /-- The density is measurable. -/
  measurable : Measurable f
  /-- `μ` is Lebesgue measure on `[a, b]` weighted by `f`. -/
  eq_withDensity : μ = (volume.restrict (Icc a b)).withDensity fun v => (f v : ENNReal)
  /-- The density is positive on the open interior `(a, b)`. -/
  pos : ∀ v ∈ Ioo a b, 0 < f v

/-- Every `SingleParameter.HasValueDensity μ f h` is a `HasValueDensityOn μ f 0 h`. -/
theorem hasValueDensityOn_of_hasValueDensity {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}
    (hμ : SingleParameter.HasValueDensity μ f h) : HasValueDensityOn μ f 0 h where
  measurable := hμ.measurable
  eq_withDensity := hμ.eq_withDensity
  pos := hμ.pos

namespace HasValueDensityOn

variable {μ : Measure ℝ} {f : ℝ → NNReal} {a b : ℝ}

theorem absolutelyContinuous (hμ : HasValueDensityOn μ f a b) : μ ≪ volume :=
  hμ.eq_withDensity.symm ▸ (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Almost every draw lies in `[a, b]`. -/
theorem ae_mem (hμ : HasValueDensityOn μ f a b) : ∀ᵐ v ∂μ, v ∈ Icc a b :=
  hμ.eq_withDensity.symm ▸
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Icc)

/-- A distribution with a density has no atoms. -/
theorem nullSingletonClass (hμ : HasValueDensityOn μ f a b) : NullSingletonClass μ :=
  ⟨fun x => hμ.absolutelyContinuous (measure_singleton x)⟩

private theorem measure_Ioo_pos (hμ : HasValueDensityOn μ f a b) {c d : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) : 0 < μ (Ioo c d) := by
  rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    (inter_eq_left (s := Ioo c d) (t := Icc a b)).2 fun x hx =>
      ⟨hac.trans hx.1.le, hx.2.le.trans hdb⟩]
  refine (lintegral_pos_iff_support hμ.measurable.coe_nnreal_ennreal).2 ?_
  have hsupp : Ioo c d ⊆ Function.support (fun v => (f v : ENNReal)) := fun v hv =>
    ENNReal.coe_ne_zero.2 (hμ.pos v ⟨hac.trans_lt hv.1, hv.2.trans_le hdb⟩).ne'
  refine (lt_of_lt_of_eq (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)) ?_).trans_le (measure_mono hsupp)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]

/-- Every interior point `t ∈ (a, b)` has strictly positive upper tail `μ([t, ∞)) > 0`. -/
theorem measureReal_Ici_pos [IsFiniteMeasure μ] (hμ : HasValueDensityOn μ f a b)
    {t : ℝ} (ht : t ∈ Ioo a b) : 0 < μ.real (Ici t) :=
  ENNReal.toReal_pos (((hμ.measure_Ioo_pos ht.1.le ht.2 le_rfl).trans_le
    (measure_mono fun _ hx => hx.1.le)).ne') (measure_ne_top μ _)

/-- Every interior point `t ∈ (a, b)` has strictly positive lower tail `μ((−∞, t]) > 0`. -/
theorem measureReal_Iic_pos [IsFiniteMeasure μ] (hμ : HasValueDensityOn μ f a b)
    {t : ℝ} (ht : t ∈ Ioo a b) : 0 < μ.real (Iic t) :=
  ENNReal.toReal_pos (((hμ.measure_Ioo_pos le_rfl ht.1 ht.2.le).trans_le
    (measure_mono fun _ hx => hx.2.le)).ne') (measure_ne_top μ _)

end HasValueDensityOn

/-! ### Bilateral trade mechanisms -/

/-- A direct-revelation **bilateral trade mechanism**: given reported buyer valuation `v_b` and
seller cost `v_s`, it chooses a trade probability `trade v_b v_s`, charges the buyer
`buyerPayment v_b v_s`, and pays the seller `sellerPayment v_b v_s`. -/
structure Mechanism where
  /-- Probability (or quantity) of trade `q(v_b, v_s)`. -/
  trade : ℝ → ℝ → ℝ
  /-- Expected payment from the buyer `p_b(v_b, v_s)`. -/
  buyerPayment : ℝ → ℝ → ℝ
  /-- Expected payment to the seller `p_s(v_b, v_s)`. -/
  sellerPayment : ℝ → ℝ → ℝ

namespace Mechanism

/-- The buyer's interim trade probability `Q_b(v_b) = E_{v_s}[q(v_b, v_s)]`. -/
@[expose] noncomputable def interimBuyerTrade (M : Mechanism) (μ_s : Measure ℝ) (v_b : ℝ) : ℝ :=
  ∫ v_s, M.trade v_b v_s ∂μ_s

/-- The buyer's interim expected payment `P_b(v_b) = E_{v_s}[p_b(v_b, v_s)]`. -/
@[expose] noncomputable def interimBuyerPayment (M : Mechanism) (μ_s : Measure ℝ) (v_b : ℝ) : ℝ :=
  ∫ v_s, M.buyerPayment v_b v_s ∂μ_s

/-- The buyer's interim expected utility `U_b(v_b) = v_b Q_b(v_b) − P_b(v_b)`. -/
@[expose] noncomputable def interimBuyerUtility (M : Mechanism) (μ_s : Measure ℝ) (v_b : ℝ) : ℝ :=
  v_b * M.interimBuyerTrade μ_s v_b - M.interimBuyerPayment μ_s v_b

/-- The seller's interim trade probability `Q_s(v_s) = E_{v_b}[q(v_b, v_s)]`. -/
@[expose] noncomputable def interimSellerTrade (M : Mechanism) (μ_b : Measure ℝ) (v_s : ℝ) : ℝ :=
  ∫ v_b, M.trade v_b v_s ∂μ_b

/-- The seller's interim expected payment received `P_s(v_s) = E_{v_b}[p_s(v_b, v_s)]`. -/
@[expose] noncomputable def interimSellerPayment (M : Mechanism) (μ_b : Measure ℝ) (v_s : ℝ) : ℝ :=
  ∫ v_b, M.sellerPayment v_b v_s ∂μ_b

/-- The seller's interim expected net utility `U_s(v_s) = P_s(v_s) − v_s Q_s(v_s)`. -/
@[expose] noncomputable def interimSellerUtility (M : Mechanism) (μ_b : Measure ℝ) (v_s : ℝ) : ℝ :=
  M.interimSellerPayment μ_b v_s - v_s * M.interimSellerTrade μ_b v_s

/-- **Bayesian incentive compatibility (BIC)** on buyer types `[a_b, b_b]` and seller types
`[a_s, b_s]`: truthful reporting maximizes both agents' interim expected utilities. -/
@[expose] def IsBIC (M : Mechanism) (μ_b μ_s : Measure ℝ) (a_b b_b a_s b_s : ℝ) : Prop :=
  SingleParameter.IsTruthfulOn (M.interimBuyerTrade μ_s) (M.interimBuyerPayment μ_s)
      (Icc a_b b_b) ∧
    ∀ v ∈ Icc a_s b_s, ∀ w ∈ Icc a_s b_s,
      M.interimSellerPayment μ_b w - v * M.interimSellerTrade μ_b w ≤
        M.interimSellerPayment μ_b v - v * M.interimSellerTrade μ_b v

/-- **Interim individual rationality (IR)**: every buyer type in `[a_b, b_b]` and every seller type
in `[a_s, b_s]` obtains nonnegative interim expected utility from truthful participation. -/
@[expose] def IsInterimIR (M : Mechanism) (μ_b μ_s : Measure ℝ) (a_b b_b a_s b_s : ℝ) : Prop :=
  (∀ v_b ∈ Icc a_b b_b, 0 ≤ M.interimBuyerUtility μ_s v_b) ∧
    (∀ v_s ∈ Icc a_s b_s, 0 ≤ M.interimSellerUtility μ_b v_s)

/-- **Ex-post efficiency**: trade takes place with probability `1` whenever `v_s < v_b` and with
probability `0` whenever `v_b < v_s`. Tie-breaking on the diagonal `v_b = v_s` is unrestricted. -/
@[expose] def IsExPostEfficient (M : Mechanism) : Prop :=
  ∀ v_b v_s, (v_s < v_b → M.trade v_b v_s = 1) ∧ (v_b < v_s → M.trade v_b v_s = 0)

/-- **Ex-ante weak budget balance**: the expected budget surplus `E[p_b − p_s]` is nonnegative
(the mechanism does not require an outside subsidy in expectation). -/
@[expose] def IsExAnteBudgetBalanced (M : Mechanism) (μ_b μ_s : Measure ℝ) : Prop :=
  0 ≤ ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2) ∂(μ_b.prod μ_s)

/-! ### Shifted interval payment identities -/

/-- Seller interim utility identity on `[a_s, b_s]`:
`U_s(v) = U_s(b_s) + ∫ t in v..b_s, Q_s(t)`. -/
private theorem IsBIC.interimSellerUtility_eq {M : Mechanism} {μ_b μ_s : Measure ℝ}
    {a_b b_b a_s b_s v : ℝ} (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hv : v ∈ Icc a_s b_s) :
    M.interimSellerUtility μ_b v =
      M.interimSellerUtility μ_b b_s + ∫ t in v..b_s, M.interimSellerTrade μ_b t := by
  have hT : SingleParameter.IsTruthfulOn (fun t => -M.interimSellerTrade μ_b t)
      (fun t => -M.interimSellerPayment μ_b t) (Icc a_s b_s) := fun x hx y hy => by
    linarith [hBIC.2 x hx y hy]
  have hU := hT.utility_sub_utility_eq_integral hv.2 (Icc_subset_Icc_left hv.1)
  simp only [intervalIntegral.integral_neg, interimSellerUtility] at hU ⊢
  linarith

/-- Buyer interim utility identity on `[a_b, b_b]`:
`U_b(v) = U_b(a_b) + ∫ t in a_b..v, Q_b(t)`. -/
private theorem IsBIC.interimBuyerUtility_eq {M : Mechanism} {μ_b μ_s : Measure ℝ}
    {a_b b_b a_s b_s v : ℝ} (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hv : v ∈ Icc a_b b_b) :
    M.interimBuyerUtility μ_s v =
      M.interimBuyerUtility μ_s a_b + ∫ t in a_b..v, M.interimBuyerTrade μ_s t := by
  have hU := hBIC.1.utility_sub_utility_eq_integral hv.1 (Icc_subset_Icc_right hv.2)
  simp only [interimBuyerUtility]
  linarith

/-! ### Exact budget surplus identity and strict deficit -/

/-- Under atomless `μ_s` and ex-post efficiency, the buyer's interim trade probability is
`Q_b(v_b) = μ_s((−∞, v_b])`. -/
private theorem IsExPostEfficient.interimBuyerTrade_eq {M : Mechanism} {μ_s : Measure ℝ}
    [NullSingletonClass μ_s] (heff : M.IsExPostEfficient) (v_b : ℝ) :
    M.interimBuyerTrade μ_s v_b = μ_s.real (Iic v_b) := by
  have hae : (fun v_s => M.trade v_b v_s) =ᵐ[μ_s] (Iic v_b).indicator 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v_b)] with v_s hne
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
    · rw [(heff v_b v_s).1 hlt, indicator_of_mem (s := Iic v_b) hlt.le, Pi.one_apply]
    · rw [(heff v_b v_s).2 hgt, indicator_of_notMem (s := Iic v_b) (not_le.2 hgt)]
  rw [interimBuyerTrade, integral_congr_ae hae, integral_indicator_one measurableSet_Iic]

/-- Under atomless `μ_b` and ex-post efficiency, the seller's interim trade probability is
`Q_s(v_s) = μ_b([v_s, ∞))`. -/
private theorem IsExPostEfficient.interimSellerTrade_eq {M : Mechanism} {μ_b : Measure ℝ}
    [NullSingletonClass μ_b] (heff : M.IsExPostEfficient) (v_s : ℝ) :
    M.interimSellerTrade μ_b v_s = μ_b.real (Ici v_s) := by
  have hae : (fun v_b => M.trade v_b v_s) =ᵐ[μ_b] (Ici v_s).indicator 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v_s)] with v_b hne
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
    · rw [(heff v_b v_s).2 hlt, indicator_of_notMem (s := Ici v_s) (not_le.2 hlt)]
    · rw [(heff v_b v_s).1 hgt, indicator_of_mem (s := Ici v_s) hgt.le, Pi.one_apply]
  rw [interimSellerTrade, integral_congr_ae hae, integral_indicator_one measurableSet_Ici]

private theorem measurable_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable fun t => μ.real (Iic t) :=
  Monotone.measurable fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

private theorem measurable_measureReal_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable fun t => μ.real (Ici t) :=
  Antitone.measurable fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)

private theorem integrableOn_Ioc_of_unit {f : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) (a b : ℝ) : IntegrableOn f (Ioc a b) :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]
    exact h1 t)

private theorem abs_le_max_of_mem_Icc {a b v : ℝ} (hv : v ∈ Icc a b) :
    |v| ≤ max |a| |b| :=
  abs_le.2 ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hv.1],
    hv.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

private theorem integrableOn_Ici_mul_Iic (μ_b μ_s : Measure ℝ)
    [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s] (c d : ℝ) :
    IntegrableOn (fun t => μ_b.real (Ici t) * μ_s.real (Iic t)) (Ioc c d) :=
  integrableOn_Ioc_of_unit
    ((measurable_measureReal_Ici μ_b).mul (measurable_measureReal_Iic μ_s))
    (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun _ => (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
      measureReal_le_one)
    c d

/-- Layer-cake identity for expected gains from trade:
`E[v_b · 1_{v_s ≤ v_b}] − E[v_s · 1_{v_s ≤ v_b}]
  = ∫_{min a_b a_s}^{max b_b b_s} μ_b([t, ∞)) · μ_s((−∞, t]) dt`. -/
private theorem integral_gains_from_trade {μ_b μ_s : Measure ℝ}
    [IsFiniteMeasure μ_b] [IsFiniteMeasure μ_s] {a_b b_b a_s b_s : ℝ}
    (hb : ∀ᵐ v ∂μ_b, v ∈ Icc a_b b_b) (hs : ∀ᵐ v ∂μ_s, v ∈ Icc a_s b_s) :
    (∫ v_b, v_b * μ_s.real (Iic v_b) ∂μ_b) - (∫ v_s, v_s * μ_b.real (Ici v_s) ∂μ_s) =
      ∫ t in Ioc (min a_b a_s) (max b_b b_s), μ_b.real (Ici t) * μ_s.real (Iic t) := by
  set L := min a_b a_s
  set U := max b_b b_s
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hint_S {f : ℝ × ℝ → ℝ} {a b : ℝ} (hf : Measurable f)
      (hsupp : ∀ᵐ p ∂(μ_b.prod μ_s), f p ∈ Icc a b) :
      Integrable (S.indicator f) (μ_b.prod μ_s) :=
    (Integrable.of_bound hf.aestronglyMeasurable (max |a| |b|)
      (hsupp.mono fun _ hp => abs_le_max_of_mem_Icc hp)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have h1int := hint_S measurable_fst
    ((Measure.quasiMeasurePreserving_fst (μ := μ_b) (ν := μ_s)).ae hb)
  have h2int := hint_S measurable_snd
    ((Measure.quasiMeasurePreserving_snd (μ := μ_b) (ν := μ_s)).ae hs)
  have hslice {ν : Measure ℝ} [IsFiniteMeasure ν] {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) :
      ∫ x, A.indicator (fun _ => c) x ∂ν = c * ν.real A := by
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
  have h1eq : ∫ p, S.indicator Prod.fst p ∂(μ_b.prod μ_s) =
      ∫ v_b, v_b * μ_s.real (Iic v_b) ∂μ_b := by
    rw [integral_prod _ h1int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => hslice measurableSet_Iic _)
  have h2eq : ∫ p, S.indicator Prod.snd p ∂(μ_b.prod μ_s) =
      ∫ v_s, v_s * μ_b.real (Ici v_s) ∂μ_s := by
    rw [integral_prod_symm _ h2int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => hslice measurableSet_Ici _)
  have hb' : ∀ᵐ v ∂μ_b, v ∈ Icc L U :=
    hb.mono fun _ h => ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  have hs' : ∀ᵐ v ∂μ_s, v ∈ Icc L U :=
    hs.mono fun _ h => ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  have hFs_int : IntegrableOn (fun t => μ_s.real (Iic t)) (Ioc L U) :=
    Integrable.of_bound (measurable_measureReal_Iic μ_s).aestronglyMeasurable (μ_s.real univ)
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _))
  rw [← h1eq, ← h2eq, ← integral_sub h1int h2int,
    integral_prod (f := fun p => S.indicator Prod.fst p - S.indicator Prod.snd p)
      (h1int.sub h2int),
    ← MeasureTheory.integral_intervalIntegral_eq_integral_measureReal_Ici_mul hb' hFs_int]
  refine integral_congr_ae (hb'.mono fun v_b hv_b => ?_)
  have hIic_inter (c : ℝ) : Iic v_b ∩ Ioc c U = Ioc c v_b :=
    ext fun _ => ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hv_b.2⟩⟩
  have hIic := MeasureTheory.integral_intervalIntegral_eq_integral_measureReal_Iic_mul hs'
    (g := (Iic v_b).indicator 1)
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iic)
  have hR : ∫ t in Ioc L U, μ_s.real (Iic t) * (Iic v_b).indicator 1 t =
      ∫ t in L..v_b, μ_s.real (Iic t) := by
    have hfun : (fun t => μ_s.real (Iic t) * (Iic v_b).indicator 1 t) =
        (Iic v_b).indicator (fun t => μ_s.real (Iic t)) :=
      funext fun t => by by_cases ht : t ≤ v_b <;> simp [ht]
    rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hIic_inter L, intervalIntegral.integral_of_le hv_b.1]
  dsimp only
  rw [← hR, ← hIic]
  refine integral_congr_ae (hs'.mono fun v_s hv_s => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hv_s.2, integral_indicator_one measurableSet_Iic,
    measureReal_def, Measure.restrict_apply measurableSet_Iic, hIic_inter v_s, Real.volume_Ioc]
  by_cases hle : v_s ≤ v_b
  · rw [ENNReal.toReal_ofReal (sub_nonneg.2 hle), indicator_of_mem hle, indicator_of_mem hle]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (le_of_not_ge hle)), ENNReal.toReal_zero,
      indicator_of_notMem hle, indicator_of_notMem hle, sub_self]

/-- Budget-surplus identity extending the display after Theorem 3 in
[§5, p. 279][MyersonSatterthwaite1983] to atomless laws. For independent
atomless laws supported on `[a_b, b_b]` and `[a_s, b_s]` with `max a_b a_s ≤ min b_b b_s`, every
BIC, ex-post efficient mechanism with integrable payments satisfies
`E[p_b − p_s] + U_b(a_b) + U_s(b_s) = − ∫_{max a_b a_s}^{min b_b b_s} μ_b([t, ∞)) μ_s((−∞, t])`. -/
theorem IsBIC.budget_surplus_eq_of_isExPostEfficient {M : Mechanism}
    {μ_b μ_s : Measure ℝ} [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    [NullSingletonClass μ_b] [NullSingletonClass μ_s] {a_b b_b a_s b_s : ℝ}
    (hb_supp : ∀ᵐ v ∂μ_b, v ∈ Icc a_b b_b) (hs_supp : ∀ᵐ v ∂μ_s, v ∈ Icc a_s b_s)
    (hover : max a_b a_s ≤ min b_b b_s)
    (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment) (μ_b.prod μ_s))
    (hps : Integrable (Function.uncurry M.sellerPayment) (μ_b.prod μ_s)) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2) ∂(μ_b.prod μ_s) +
      M.interimBuyerUtility μ_s a_b + M.interimSellerUtility μ_b b_s =
      - ∫ t in Ioc (max a_b a_s) (min b_b b_s), μ_b.real (Ici t) * μ_s.real (Iic t) := by
  have hFs_int : IntegrableOn (fun t => μ_s.real (Iic t)) (Ioc a_b b_b) :=
    integrableOn_Ioc_of_unit (measurable_measureReal_Iic μ_s) (fun _ => measureReal_nonneg)
      (fun _ => measureReal_le_one) a_b b_b
  have hFb_int : IntegrableOn (fun t => μ_b.real (Ici t)) (Ioc a_s b_s) :=
    integrableOn_Ioc_of_unit (measurable_measureReal_Ici μ_b) (fun _ => measureReal_nonneg)
      (fun _ => measureReal_le_one) a_s b_s
  have hint_payment {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b u s : ℝ}
      {P f c d : ℝ → ℝ} (hsupp : ∀ᵐ v ∂ν, v ∈ Icc a b) (hf : Measurable f)
      (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) (hc : AEMeasurable c ν) (hd : AEMeasurable d ν)
      (hcd : ∀ᵐ v ∂ν, c v ∈ Icc a b ∧ d v ∈ Icc a b)
      (hP : ∀ᵐ v ∂ν, P v = v * f v + s * u + s * ∫ t in c v..d v, f t) :
      ∫ v, P v ∂ν = (∫ v, v * f v ∂ν) + s * u + s * ∫ v, (∫ t in c v..d v, f t) ∂ν := by
    have hi1 : Integrable (fun v => v * f v) ν :=
      Integrable.of_bound (measurable_id.mul hf).aestronglyMeasurable (max |a| |b|)
        (hsupp.mono fun v hv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 v)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (h1 v)).trans (abs_le_max_of_mem_Icc hv))
    have hi2 : Integrable (fun v => ∫ t in c v..d v, f t) ν :=
      MeasureTheory.integrable_intervalIntegral hc hd hcd (integrableOn_Ioc_of_unit hf h0 h1 a b)
    rw [integral_congr_ae hP,
      integral_add (f := fun v => v * f v + s * u) (hi1.add (integrable_const _)) (hi2.const_mul s),
      integral_add hi1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul]
  -- Buyer expected payment: E[p_b] = E[v_b 1_{v_s ≤ v_b}] - U_b(a_b) - ∫_{a_b}^{b_b} (1-F_b) F_s
  have hEb : ∫ p, M.buyerPayment p.1 p.2 ∂(μ_b.prod μ_s) =
      (∫ v_b, v_b * μ_s.real (Iic v_b) ∂μ_b) - M.interimBuyerUtility μ_s a_b -
        ∫ t in Ioc a_b b_b, μ_b.real (Ici t) * μ_s.real (Iic t) := by
    have hP := hint_payment (P := M.interimBuyerPayment μ_s) (s := -1)
      (u := M.interimBuyerUtility μ_s a_b) (c := fun _ => a_b) (d := fun v => v) hb_supp
      (measurable_measureReal_Iic μ_s) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
      aemeasurable_const aemeasurable_id
      (hb_supp.mono fun _ hv => ⟨⟨le_rfl, hv.1.trans hv.2⟩, hv⟩)
      (hb_supp.mono fun v_b hv => by
        have hu := hBIC.interimBuyerUtility_eq hv
        rw [interimBuyerUtility, heff.interimBuyerTrade_eq v_b,
          intervalIntegral.integral_congr fun t _ => heff.interimBuyerTrade_eq t] at hu
        linarith)
    rw [MeasureTheory.integral_intervalIntegral_eq_integral_measureReal_Ici_mul hb_supp hFs_int]
      at hP
    rw [integral_prod (f := fun p : ℝ × ℝ => M.buyerPayment p.1 p.2) hpb]
    change ∫ v_b, M.interimBuyerPayment μ_s v_b ∂μ_b = _
    linarith
  -- Seller expected payment: E[p_s] = E[v_s 1_{v_s ≤ v_b}] + U_s(b_s) + ∫_{a_s}^{b_s} F_s (1-F_b)
  have hEs : ∫ p, M.sellerPayment p.1 p.2 ∂(μ_b.prod μ_s) =
      (∫ v_s, v_s * μ_b.real (Ici v_s) ∂μ_s) + M.interimSellerUtility μ_b b_s +
        ∫ t in Ioc a_s b_s, μ_b.real (Ici t) * μ_s.real (Iic t) := by
    have hP := hint_payment (P := M.interimSellerPayment μ_b) (s := 1)
      (u := M.interimSellerUtility μ_b b_s) (c := fun v => v) (d := fun _ => b_s) hs_supp
      (measurable_measureReal_Ici μ_b) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
      aemeasurable_id aemeasurable_const
      (hs_supp.mono fun _ hv => ⟨hv, ⟨hv.1.trans hv.2, le_rfl⟩⟩)
      (hs_supp.mono fun v_s hv => by
        have hu := hBIC.interimSellerUtility_eq hv
        rw [interimSellerUtility, heff.interimSellerTrade_eq v_s,
          intervalIntegral.integral_congr fun t _ => heff.interimSellerTrade_eq t] at hu
        linarith)
    rw [MeasureTheory.integral_intervalIntegral_eq_integral_measureReal_Iic_mul hs_supp hFb_int,
      setIntegral_congr_fun measurableSet_Ioc fun _ _ => mul_comm _ _] at hP
    rw [integral_prod_symm (f := fun p : ℝ × ℝ => M.sellerPayment p.1 p.2) hps]
    change ∫ v_s, M.interimSellerPayment μ_b v_s ∂μ_s = _
    linarith
  -- Combine the three integrals over Ioc (min a_b a_s) (max b_b b_s)
  set L := min a_b a_s
  set U := max b_b b_s
  set g : ℝ → ℝ := fun t => μ_b.real (Ici t) * μ_s.real (Iic t)
  have hg_int : IntegrableOn g (Ioc L U) := integrableOn_Ici_mul_Iic μ_b μ_s L U
  have hI {c d : ℝ} (hsub : Ioc c d ⊆ Ioc L U) :
      ∫ t in Ioc c d, g t = ∫ t in Ioc L U, (Ioc c d).indicator g t := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 hsub]
  have hcomb : (∫ t in Ioc L U, g t) - (∫ t in Ioc a_b b_b, g t) - (∫ t in Ioc a_s b_s, g t) =
      - ∫ t in Ioc (max a_b a_s) (min b_b b_s), g t := by
    rw [hI (Ioc_subset_Ioc (min_le_left a_b a_s) (le_max_left b_b b_s)),
      hI (Ioc_subset_Ioc (min_le_right a_b a_s) (le_max_right b_b b_s)),
      hI (Ioc_subset_Ioc ((min_le_left _ _).trans (le_max_left _ _))
        ((min_le_left _ _).trans (le_max_left _ _))),
      ← integral_sub hg_int (hg_int.indicator measurableSet_Ioc),
      ← integral_sub (f := fun t => g t - (Ioc a_b b_b).indicator g t)
        (hg_int.sub (hg_int.indicator measurableSet_Ioc))
        (hg_int.indicator measurableSet_Ioc), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    by_cases hgt : t ∈ Ioc a_s b_b
    · have hmem : t ∈ Ioc a_b b_b ∨ t ∈ Ioc a_s b_s :=
        (lt_or_ge a_b t).imp (fun h => ⟨h, hgt.2⟩)
          (fun h => ⟨hgt.1, h.trans ((le_max_left _ _).trans (hover.trans (min_le_right _ _)))⟩)
      rw [← Ioc_inter_Ioc]
      simp only [indicator_apply, mem_inter_iff]
      rcases hmem with h1 | h2
      · by_cases h2 : t ∈ Ioc a_s b_s <;> simp [h1, h2]
      · by_cases h1 : t ∈ Ioc a_b b_b <;> simp [h1, h2]
    · have hg0 : g t = 0 := by
        rcases not_and_or.1 hgt with hta | htb
        · have h0 : μ_s (Iic t) = 0 :=
            measure_mono_null (fun v hv => lt_or_eq_of_le (hv.trans (not_lt.1 hta)))
              (measure_union_null (measure_mono_null (s := Iio a_s) (t := {v | v ∉ Icc a_s b_s})
                (fun v hv hv' => not_lt.2 hv'.1 hv) (ae_iff.1 hs_supp)) (measure_singleton a_s))
          simp only [g, measureReal_def, h0, ENNReal.toReal_zero, mul_zero]
        · have h0 : μ_b (Ici t) = 0 :=
            measure_mono_null (t := {v | v ∉ Icc a_b b_b})
              (fun v (hv : t ≤ v) hv' => not_lt.2 hv'.2 ((not_le.1 htb).trans_le hv))
              (ae_iff.1 hb_supp)
          simp only [g, measureReal_def, h0, ENNReal.toReal_zero, zero_mul]
      simp only [indicator_apply, hg0, ite_self, sub_zero, neg_zero]
  rw [integral_sub (f := fun p : ℝ × ℝ => M.buyerPayment p.1 p.2)
    (g := fun p : ℝ × ℝ => M.sellerPayment p.1 p.2) hpb hps, hEb, hEs]
  linarith [integral_gains_from_trade hb_supp hs_supp, hcomb]

/-- The budget-surplus identity forces a strict expected deficit for every BIC, interim IR,
ex-post efficient bilateral trade mechanism with integrable payments when the independent buyer
and seller laws have positive densities on intervals with overlapping interiors. -/
theorem budget_surplus_neg_of_hasValueDensityOn {M : Mechanism}
    {μ_b μ_s : Measure ℝ} [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    {f_b f_s : ℝ → NNReal} {a_b b_b a_s b_s : ℝ}
    (hμ_b : HasValueDensityOn μ_b f_b a_b b_b) (hμ_s : HasValueDensityOn μ_s f_s a_s b_s)
    (hover : max a_b a_s < min b_b b_s)
    (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hIR : M.IsInterimIR μ_b μ_s a_b b_b a_s b_s)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment) (μ_b.prod μ_s))
    (hps : Integrable (Function.uncurry M.sellerPayment) (μ_b.prod μ_s)) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2) ∂(μ_b.prod μ_s) < 0 := by
  have := hμ_b.nullSingletonClass
  have := hμ_s.nullSingletonClass
  have heq := hBIC.budget_surplus_eq_of_isExPostEfficient hμ_b.ae_mem hμ_s.ae_mem hover.le
    heff hpb hps
  have hab : a_b ≤ b_b := (le_max_left a_b a_s).trans (hover.le.trans (min_le_left b_b b_s))
  have has : a_s ≤ b_s := (le_max_right a_b a_s).trans (hover.le.trans (min_le_right b_b b_s))
  set g : ℝ → ℝ := fun t => μ_b.real (Ici t) * μ_s.real (Iic t)
  have hg_pos : 0 < ∫ t in Ioc (max a_b a_s) (min b_b b_s), g t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (integrableOn_Ici_mul_Iic μ_b μ_s (max a_b a_s) (min b_b b_s))]
    have hsub : Ioo (max a_b a_s) (min b_b b_s) ⊆
        Function.support g ∩ Ioc (max a_b a_s) (min b_b b_s) := fun t ht =>
      ⟨(mul_pos (hμ_b.measureReal_Ici_pos
          ⟨(le_max_left a_b a_s).trans_lt ht.1, ht.2.trans_le (min_le_left b_b b_s)⟩)
        (hμ_s.measureReal_Iic_pos
          ⟨(le_max_right a_b a_s).trans_lt ht.1, ht.2.trans_le (min_le_right b_b b_s)⟩)).ne',
        ht.1, ht.2.le⟩
    exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.2 (sub_pos.2 hover)).trans_le (measure_mono hsub)
  linarith [hIR.1 a_b ⟨le_rfl, hab⟩, hIR.2 b_s ⟨has, le_rfl⟩]

/-- As a consequence of the strict expected deficit, no BIC, interim IR, ex-post efficient
bilateral trade mechanism with integrable payments is ex-ante weakly budget-balanced when the
independent buyer and seller laws have positive densities on intervals with overlapping
interiors. -/
theorem not_isExAnteBudgetBalanced_of_hasValueDensityOn {M : Mechanism}
    {μ_b μ_s : Measure ℝ} [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    {f_b f_s : ℝ → NNReal} {a_b b_b a_s b_s : ℝ}
    (hμ_b : HasValueDensityOn μ_b f_b a_b b_b) (hμ_s : HasValueDensityOn μ_s f_s a_s b_s)
    (hover : max a_b a_s < min b_b b_s)
    (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hIR : M.IsInterimIR μ_b μ_s a_b b_b a_s b_s)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment) (μ_b.prod μ_s))
    (hps : Integrable (Function.uncurry M.sellerPayment) (μ_b.prod μ_s)) :
    ¬ M.IsExAnteBudgetBalanced μ_b μ_s :=
  not_le.2 (budget_surplus_neg_of_hasValueDensityOn hμ_b hμ_s hover hBIC hIR heff hpb hps)

/-! ### Explicit `Uniform[0, 1]` calculation (`−1/6` deficit) -/

private theorem unif_isProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private theorem unif_real_Iic {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic t) = t := by
  have hset : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := Set.ext fun _ => by grind [ht.2]
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal ht.1]

private theorem unif_real_Ici {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Ici t) = 1 - t := by
  have hset : Ici t ∩ Icc (0 : ℝ) 1 = Icc t 1 := Set.ext fun _ => by grind [ht.1]
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ici, hset, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht.2)]

/-- For independent `Uniform[0, 1]` buyer and seller valuations, every BIC, ex-post efficient
mechanism with integrable payments satisfies
`E[p_b − p_s] + U_b(0) + U_s(1) = −1/6`. -/
theorem budget_surplus_uniform_eq {M : Mechanism}
    (hBIC : M.IsBIC (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))))
    (hps : Integrable (Function.uncurry M.sellerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1)))) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2)
        ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))) +
      M.interimBuyerUtility (volume.restrict (Icc 0 1)) 0 +
      M.interimSellerUtility (volume.restrict (Icc 0 1)) 1 = -(1 / 6) := by
  have := unif_isProb
  have hdens := hasValueDensityOn_of_hasValueDensity SingleParameter.hasValueDensity_uniform
  have := hdens.nullSingletonClass
  have heq := hBIC.budget_surplus_eq_of_isExPostEfficient hdens.ae_mem hdens.ae_mem
    (by norm_num) heff hpb hps
  simp only [max_self, min_self] at heq
  rw [heq]
  apply congrArg Neg.neg
  trans ∫ t in Ioc (0 : ℝ) 1, (t - t ^ 2)
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [unif_real_Ici (Ioc_subset_Icc_self ht), unif_real_Iic (Ioc_subset_Icc_self ht)]
    ring
  · rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun t : ℝ => t ^ 2)
        (continuous_id.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1),
      integral_id, integral_pow]
    norm_num

/-- For independent `Uniform[0, 1]` types, the budget-surplus identity gives an expected deficit
of at least `1/6` for every BIC, interim IR, ex-post efficient bilateral trade mechanism with
integrable payments. -/
theorem budget_surplus_uniform_le_neg_one_sixth {M : Mechanism}
    (hBIC : M.IsBIC (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (hIR : M.IsInterimIR (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))))
    (hps : Integrable (Function.uncurry M.sellerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1)))) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2)
        ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))) ≤ -(1 / 6) := by
  linarith [budget_surplus_uniform_eq hBIC heff hpb hps,
    hIR.1 0 ⟨le_rfl, zero_le_one⟩, hIR.2 1 ⟨zero_le_one, le_rfl⟩]

/-- On `Uniform[0, 1] × Uniform[0, 1]`, no BIC, interim IR, ex-post efficient bilateral trade
mechanism with integrable payments is ex-ante weakly budget-balanced. -/
theorem not_isExAnteBudgetBalanced_uniform {M : Mechanism}
    (hBIC : M.IsBIC (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (hIR : M.IsInterimIR (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))))
    (hps : Integrable (Function.uncurry M.sellerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1)))) :
    ¬ M.IsExAnteBudgetBalanced (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) :=
  fun hBB => absurd (hBB.trans (budget_surplus_uniform_le_neg_one_sixth hBIC hIR heff hpb hps))
    (by norm_num)

end Mechanism

/-! ### A fixed transfer on price-separated supports -/

/-- Trade occurs whenever the reported cost satisfies `v_s ≤ v_b`, with the buyer paying `c`
directly to the seller. On type intervals separated by `b_s ≤ c ≤ a_b`, this rule agrees with
trading whenever both agents accept price `c`. -/
@[expose] noncomputable def fixedPrice (c : ℝ) : Mechanism where
  trade v_b v_s := if v_s ≤ v_b then 1 else 0
  buyerPayment v_b v_s := if v_s ≤ v_b then c else 0
  sellerPayment v_b v_s := if v_s ≤ v_b then c else 0

theorem fixedPrice_isExPostEfficient (c : ℝ) : (fixedPrice c).IsExPostEfficient :=
  fun _ _ => ⟨fun h => ite_eq_left h.le, fun h => ite_eq_right (not_le.2 h)⟩

theorem fixedPrice_isExAnteBudgetBalanced (c : ℝ) (μ_b μ_s : Measure ℝ) :
    (fixedPrice c).IsExAnteBudgetBalanced μ_b μ_s := by
  simp only [Mechanism.IsExAnteBudgetBalanced, fixedPrice, sub_self, integral_zero, le_refl]

/-- When supports are separated by `c` (`b_s ≤ c ≤ a_b`), `fixedPrice c` always trades on the
support and is BIC and interim IR (as well as ex-post efficient and strictly budget-balanced). -/
theorem fixedPrice_isBIC_and_isInterimIR {μ_b μ_s : Measure ℝ}
    [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    {a_b b_b a_s b_s c : ℝ} (hbc : b_s ≤ c) (hca : c ≤ a_b)
    (hb_supp : ∀ᵐ v ∂μ_b, v ∈ Icc a_b b_b) (hs_supp : ∀ᵐ v ∂μ_s, v ∈ Icc a_s b_s) :
    (fixedPrice c).IsBIC μ_b μ_s a_b b_b a_s b_s ∧
      (fixedPrice c).IsInterimIR μ_b μ_s a_b b_b a_s b_s := by
  have hconst {ν : Measure ℝ} [IsProbabilityMeasure ν] {c₀ : ℝ} {f : ℝ → ℝ}
      (hf : ∀ᵐ x ∂ν, f x = c₀) : ∫ x, f x ∂ν = c₀ := by
    rw [integral_congr_ae hf, integral_const, probReal_univ, one_smul]
  have hQb : ∀ v_b ∈ Icc a_b b_b, (fixedPrice c).interimBuyerTrade μ_s v_b = 1 := fun v_b hv =>
    hconst (hs_supp.mono fun _ hvs => ite_eq_left (hvs.2.trans (hbc.trans (hca.trans hv.1))))
  have hPb : ∀ v_b ∈ Icc a_b b_b, (fixedPrice c).interimBuyerPayment μ_s v_b = c := fun v_b hv =>
    hconst (hs_supp.mono fun _ hvs => ite_eq_left (hvs.2.trans (hbc.trans (hca.trans hv.1))))
  have hQs : ∀ v_s ∈ Icc a_s b_s, (fixedPrice c).interimSellerTrade μ_b v_s = 1 := fun v_s hv =>
    hconst (hb_supp.mono fun _ hvb => ite_eq_left (hv.2.trans (hbc.trans (hca.trans hvb.1))))
  have hPs : ∀ v_s ∈ Icc a_s b_s, (fixedPrice c).interimSellerPayment μ_b v_s = c := fun v_s hv =>
    hconst (hb_supp.mono fun _ hvb => ite_eq_left (hv.2.trans (hbc.trans (hca.trans hvb.1))))
  exact ⟨⟨fun v hv w hw => by rw [hQb v hv, hQb w hw, hPb v hv, hPb w hw],
      fun v hv w hw => by rw [hQs v hv, hQs w hw, hPs v hv, hPs w hw]⟩,
    ⟨fun v hv => by rw [Mechanism.interimBuyerUtility, hQb v hv, hPb v hv]; linarith [hv.1],
      fun v hv => by rw [Mechanism.interimSellerUtility, hQs v hv, hPs v hv]; linarith [hv.2]⟩⟩

end Cslib.GameTheory.BilateralTrade
