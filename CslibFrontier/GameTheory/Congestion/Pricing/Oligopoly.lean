/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.PricedWardrop
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.MonotoneBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oligopoly pricing and tight efficiency bounds in parallel networks

When competing profit-maximizing service providers `s : Provider` own disjoint portfolios of
parallel links (`owner : Link → Provider`), each provider sets per-unit bandwidth prices on its
links anticipating end-user Wardrop routing ([Ozdaglar and Srikant, Section 22.2.4, Eq. (22.26),
p. 583][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Definition 4.1,
p. 8][AcemogluOzdaglar2007MOR]).

Unlike a monopolist—who internalizes congestion across the entire network and extracts `100%` of
the optimal social surplus—oligopolistic providers add a strategic congestion markup on top of their
Pigovian marginal-congestion cost (`price_eq_min_markup`, `price_eq_two_link_markup`,
[OzdaglarSrikant2007], Eq. (22.27), p. 583). Nevertheless, the worst-case efficiency loss is
strictly bounded independent of the number of links and portfolio structure:

1. **Inelastic reservation-utility parallel networks** ([Ozdaglar and Srikant, Theorem 22.3,
   p. 584][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Theorem 5.2,
   p. 20][AcemogluOzdaglar2007MOR]): every pure-strategy Oligopoly Equilibrium achieves at least
   `5 / 6` of the optimal social surplus (`oligopoly_surplus_five_sixths`), and **Example 22.2**
   achieves `5 / 6` exactly for every `I = n + 2 ≥ 2` (`oligopolyTightness_surplus_eq_five_sixths`).
2. **Elastic traffic with concave marginal utility** ([Ozdaglar and Srikant, Theorem 22.4,
   p. 585][OzdaglarSrikant2007]; [Ozdaglar2008]): when aggregate user utility `u` is smooth and
   concave with concave marginal utility `u'`, every pure-strategy Oligopoly Equilibrium on parallel
   links achieves at least `2 / 3` of the optimal elastic social surplus
   (`elastic_oligopoly_surplus_two_thirds`), and this `2 / 3` bound is asymptotically tight even on
   a single link (`elasticTightness_surplus_lt_two_thirds_add`).

## Main definitions

* `Cslib.GameTheory.providerProfit`, `IsOligopolyEquilibrium`, `ZeroLatencySingleton`:
  multi-provider portfolio profit, pure-strategy Oligopoly Equilibrium ([OzdaglarSrikant2007],
  Eq. (22.26), p. 583), and [AcemogluOzdaglar2007MOR] Assumption 4.1 (automatic under injective
  ownership or positive latencies on `(0, ∞)`).
* `Cslib.GameTheory.oligopolyTightnessLatency`, `oligopolyTightnessPrice`, `oligopolyTightnessFlow`:
  `I`-link exact `5 / 6` tightness witness ([OzdaglarSrikant2007], Example 22.2, p. 584).
* `Cslib.GameTheory.SmoothConcaveMarginalUtility`, `IsElasticPricedWardrop`, `elasticSocialSurplus`,
  `IsElasticSocialOptimum`, `IsElasticOligopolyEquilibrium`: elastic-traffic pricing model with
  concave marginal utility ([OzdaglarSrikant2007], Section 22.2.6, pp. 584–585).

## Main results

* `Cslib.GameTheory.IsOligopolyEquilibrium.price_pos_and_flow_pos`,
  `Cslib.GameTheory.IsOligopolyEquilibrium.price_eq_min_markup`,
  `Cslib.GameTheory.IsOligopolyEquilibrium.price_eq_two_link_markup`: interior positivity and
  explicit OE price formulas ([AcemogluOzdaglar2007MOR], Lemma 4.2 and Corollary 4.1, pp. 10–12;
  [OzdaglarSrikant2007], Eq. (22.27), p. 583).
* `Cslib.GameTheory.oligopoly_surplus_five_sixths`,
  `Cslib.GameTheory.oligopoly_surplus_five_sixths_of_injective`,
  `Cslib.GameTheory.oligopoly_efficiency_ge_five_sixths`: tight `5 / 6` social-surplus bound
  ([OzdaglarSrikant2007], Theorem 22.3, p. 584; [AcemogluOzdaglar2007MOR], Theorem 5.2, p. 20).
* `Cslib.GameTheory.oligopolyTightness_isOligopolyEquilibrium`,
  `Cslib.GameTheory.oligopolyTightness_surplus_eq_five_sixths`: checked `I`-link `5 / 6` witness
  ([OzdaglarSrikant2007], Example 22.2, p. 584).
* `Cslib.GameTheory.elastic_oligopoly_surplus_two_thirds`,
  `Cslib.GameTheory.elastic_oligopoly_efficiency_ge_two_thirds`,
  `Cslib.GameTheory.elasticTightness_surplus_lt_two_thirds_add`: tight `2 / 3` elastic-traffic
  bound ([OzdaglarSrikant2007], Theorem 22.4, p. 585; [Ozdaglar2008]).

## References

* [AcemogluOzdaglar2007MOR]
* [Ozdaglar2008]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

section Definitions

variable {Link Provider : Type*}

/-- Portfolio profit `∑ i with owner i = s, p i * x i` of service provider `s` ([Ozdaglar and
Srikant, Section 22.2.4, p. 582][OzdaglarSrikant2007]). -/
@[expose] def providerProfit [Fintype Link] [DecidableEq Provider] (owner : Link → Provider)
    (s : Provider) (p x : Link → ℝ) : ℝ :=
  ∑ i with owner i = s, p i * x i

/-- A pure-strategy **Oligopoly Equilibrium** `(p, x)` on parallel links partitioned among
service providers via `owner : Link → Provider` ([Ozdaglar and Srikant, Section 22.2.4, Eq. (22.26),
p. 583][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Definition 4.1,
p. 8][AcemogluOzdaglar2007MOR]): prices are nonnegative, `x` is a priced Wardrop equilibrium at
`p`, and no provider `s` can increase its portfolio profit by changing prices on its own links. -/
@[expose] def IsOligopolyEquilibrium [Fintype Link] [DecidableEq Provider] (d R : ℝ)
    (latency : Link → ℝ → ℝ) (owner : Link → Provider) (p x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧
    IsPricedWardrop d R latency p x ∧
    ∀ s p' x', (∀ i, 0 ≤ p' i) → (∀ j, owner j ≠ s → p' j = p j) →
      IsPricedWardrop d R latency p' x' →
      providerProfit owner s p' x' ≤ providerProfit owner s p x

/-- Multi-link zero-latency portfolio condition ([Acemoglu and Ozdaglar, Assumption 4.1, p. 10, and
Section 5.1, Footnote 11, p. 13][AcemogluOzdaglar2007MOR]): any link carrying positive flow with
zero latency is the unique link owned by its provider. Automatically satisfied when each provider
owns a single link (`zeroLatencySingleton_of_injective`) or when latencies are positive at positive
flow (`zeroLatencySingleton_of_latency_pos`). -/
@[expose] def ZeroLatencySingleton (latency : Link → ℝ → ℝ) (owner : Link → Provider)
    (x : Link → ℝ) : Prop :=
  ∀ i, 0 < x i → latency i (x i) = 0 → ∀ j, owner j = owner i → j = i

theorem zeroLatencySingleton_of_injective {latency : Link → ℝ → ℝ} {owner : Link → Provider}
    (hinj : Function.Injective owner) (x : Link → ℝ) :
    ZeroLatencySingleton latency owner x :=
  fun _ _ _ _ hj => hinj hj

theorem zeroLatencySingleton_of_latency_pos {latency : Link → ℝ → ℝ}
    (hpos : ∀ i u, 0 < u → 0 < latency i u) (owner : Link → Provider) (x : Link → ℝ) :
    ZeroLatencySingleton latency owner x :=
  fun i hxi hz => False.elim ((hpos i (x i) hxi).ne' hz)

end Definitions

section Helpers

private theorem exists_pos_lt_finset {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ q ∈ S, 0 < f q) : ∃ b > 0, ∀ q ∈ S, b < f q := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · have hm : 0 < S.inf' hne f := (Finset.lt_inf'_iff hne).2 hf
    exact ⟨S.inf' hne f / 2, half_pos hm, fun q hq =>
      (half_lt_self hm).trans_le (Finset.inf'_le f hq)⟩

private theorem SmoothConvexLatencies.latency_le {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : latency i a ≤ latency i b :=
  h.monotoneOn i ha (ha.trans hab) hab

private theorem SmoothConvexLatencies.exists_radius_add_lt {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {xi K : ℝ} (hxi : 0 ≤ xi) (hlt : latency i xi < K) :
    ∃ η₁ > 0, ∀ δ, 0 < δ → δ < η₁ → latency i (xi + δ) < K := by
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff.mp
    ((h.hasDerivAt i xi hxi).continuousAt.eventually (eventually_lt_nhds hlt))
  exact ⟨η₁, hη₁, fun δ hδ0 hδη₁ =>
    hball (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0])⟩

private theorem SmoothConvexLatencies.exists_step_lt {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {xi c K η : ℝ} (hxi : 0 ≤ xi) (hc : 0 < c) (hlt_K : latency i xi < K)
    (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < η ∧ δ < c ∧ latency i (xi + δ) < K := by
  obtain ⟨η₁, hη₁, hlt⟩ := h.exists_radius_add_lt i hxi hlt_K
  let δ : ℝ := min (min η η₁) c / 2
  have hδ0 : 0 < δ := half_pos (lt_min (lt_min hη hη₁) hc)
  have hδlt : δ < min (min η η₁) c := half_lt_self (lt_min (lt_min hη hη₁) hc)
  exact ⟨δ, hδ0, hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    hδlt.trans_le (min_le_right _ _),
    hlt δ hδ0 (hδlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩

private theorem SmoothConvexLatencies.exists_zero_swap_step {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {q : Link} {xi xq K η : ℝ} (hxi : 0 ≤ xi) (hxq : 0 < xq)
    (hlat_q0 : latency q xq = 0) (hlt_K : latency i xi < K) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < η ∧ δ < xq ∧ latency i (xi + δ) < K ∧ latency q (xq - δ) = 0 := by
  obtain ⟨δ, hδ0, hδη, hδxq, hlat_i_lt⟩ := h.exists_step_lt i hxi hxq hlt_K hη
  exact ⟨δ, hδ0, hδη, hδxq, hlat_i_lt, le_antisymm
    ((h.latency_le q (by linarith) (by linarith)).trans hlat_q0.le)
    (h.latency_nonneg q (by linarith))⟩

private theorem le_div_mul_add_of_mul_le {a b c δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (h : a * δ ≤ b * c) : a ≤ b / δ * c + (0 + ε) := by
  rw [div_mul_eq_mul_div, zero_add]
  linarith [(le_div_iff₀ hδ).mpr h]

private theorem div_mul_le_of_mul_le {a b c δ : ℝ} (hδ : 0 < δ) (h : b * c ≤ a * δ) :
    b / δ * c ≤ a := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
  exact h

private theorem exists_pos_le_of_continuousOn_Icc {g : ℝ → ℝ} {r μ : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hcont : ContinuousOn g (Set.Icc 0 r))
    (hg0 : g 0 = 0) (hgr : μ ≤ g r) :
    ∃ s, 0 < s ∧ s ≤ r ∧ g s = μ := by
  obtain ⟨s, hs_Icc, hs_eq⟩ := isPreconnected_Icc.intermediate_value₂ (g := fun _ => μ)
    ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hcont continuousOn_const (by linarith) hgr
  refine ⟨s, lt_of_le_of_ne hs_Icc.1 fun hz => ?_, hs_Icc.2, hs_eq⟩
  subst hz
  linarith

/-- For a smooth convex latency with `latency i 0 = 0` and `0 < x`, `latency i x = 0` if and only
if `latencyDeriv i x = 0`. -/
theorem SmoothConvexLatencies.latency_eq_zero_iff_deriv_eq_zero {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {x : ℝ} (hx : 0 < x) :
    latency i x = 0 ↔ latencyDeriv i x = 0 := by
  constructor
  · intro hz
    have hmul : x * latencyDeriv i x ≤ 0 := by
      refine mul_deriv_le_of_forall_pos_sub hx (h.hasDerivAt i x hx.le) fun η hη => ?_
      let δ : ℝ := min η x / 2
      have hδ0 : 0 < δ := half_pos (lt_min hη hx)
      have hδlt : δ < min η x := half_lt_self (lt_min hη hx)
      have hδx : δ < x := hδlt.trans_le (min_le_right _ _)
      have h0 : latency i (x - δ) = 0 := le_antisymm
        ((h.latency_le i (by linarith) (by linarith)).trans hz.le)
        (h.latency_nonneg i (by linarith))
      exact ⟨δ, hδ0, hδlt.trans_le (min_le_left _ _), hδx, by simp [hz, h0]⟩
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul hx) (h.latencyDeriv_nonneg i hx.le)
  · intro hd0
    have hle := h.latency_le_mul_deriv i hx.le
    rw [hd0, mul_zero] at hle
    exact le_antisymm hle (h.latency_nonneg i hx.le)

/-- Strict decrease on `(0, x)` when `latency i x > 0`: by convexity and `latency i 0 = 0`,
`latency i (x - r) < latency i x` for every `0 < r < x`. -/
theorem SmoothConvexLatencies.latency_sub_lt_of_pos {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {x r : ℝ} (hr0 : 0 < r) (hrx : r < x) (hpos : 0 < latency i x) :
    latency i (x - r) < latency i x := by
  have hx : 0 < x := hr0.trans hrx
  have hconv := (h.convexOn i).2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le)
    (div_nonneg hr0.le hx.le) (show 0 ≤ (x - r) / x from div_nonneg (by linarith) hx.le)
    (by field_simp; ring)
  have hcomb : (r / x) • (0 : ℝ) + ((x - r) / x) • x = x - r := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
  rw [hcomb, h.zero_at_zero i, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
  linarith [mul_lt_mul_of_pos_right ((div_lt_one hx).mpr (show x - r < x by linarith)) hpos]

private theorem sum_lt_of_lt_div_card {ι : Type*} {S : Finset ι} (hne : S.Nonempty)
    {f : ι → ℝ} {B : ℝ} (h : ∀ q ∈ S, f q < B / S.card) : ∑ q ∈ S, f q < B := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  calc ∑ q ∈ S, f q < ∑ _q ∈ S, (B / S.card) := Finset.sum_lt_sum_of_nonempty hne h
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]

/-- For a finite set `S` of active links with positive latency derivatives and any total-step
budget `B > 0`, there is a margin `b > 0` such that every latency drop `μ ∈ (0, b)` is realized
by steps `step q ∈ (0, x q)` with `latency q (x q) - latency q (x q - step q) = μ`, total step
`∑ q ∈ S, step q < B`, and convexity lower bound
`μ * ∑ q ∈ S, (latencyDeriv q (x q))⁻¹ ≤ ∑ q ∈ S, step q`. -/
private theorem SmoothConvexLatencies.exists_sub_steps_of_deriv_pos {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (S : Finset Link) {x : Link → ℝ} (hx : ∀ q ∈ S, 0 < x q)
    (hd : ∀ q ∈ S, 0 < latencyDeriv q (x q)) {B : ℝ} (hB : 0 < B) :
    ∃ b > 0, ∀ μ, 0 < μ → μ < b →
      ∃ step : Link → ℝ,
        (∀ q ∈ S, 0 < step q ∧ step q < x q ∧ latency q (x q) - latency q (x q - step q) = μ) ∧
        ∑ q ∈ S, step q < B ∧
        μ * ∑ q ∈ S, (latencyDeriv q (x q))⁻¹ ≤ ∑ q ∈ S, step q := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ => ⟨0, by simp, by simpa using hB, by simp⟩⟩
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  let rStep : Link → ℝ := fun q => min (x q / 2) (B / S.card)
  have hr_pos : ∀ q ∈ S, 0 < rStep q := fun q hq =>
    lt_min (half_pos (hx q hq)) (div_pos hB hcard)
  have hr_lt : ∀ q ∈ S, rStep q < x q := fun q hq =>
    (min_le_left _ _).trans_lt (half_lt_self (hx q hq))
  obtain ⟨b, hb, hb_lt⟩ := exists_pos_lt_finset S
    (f := fun q => latency q (x q) - latency q (x q - rStep q)) fun q hq => by
      have hlat_pos : 0 < latency q (x q) :=
        (h.latency_nonneg q (hx q hq).le).lt_of_ne fun hz =>
          (hd q hq).ne' ((h.latency_eq_zero_iff_deriv_eq_zero q (hx q hq)).mp hz.symm)
      linarith [h.latency_sub_lt_of_pos q (hr_pos q hq) (hr_lt q hq) hlat_pos]
  refine ⟨b, hb, fun μ hμ0 hμb => ?_⟩
  have hex : ∀ q ∈ S, ∃ t, 0 < t ∧ t < rStep q ∧ latency q (x q) - latency q (x q - t) = μ := by
    intro q hq
    have hμr : μ < latency q (x q) - latency q (x q - rStep q) := hμb.trans (hb_lt q hq)
    have hμl : μ < latency q (x q) := by
      linarith [h.latency_nonneg q (show 0 ≤ x q - rStep q by linarith [hr_lt q hq])]
    obtain ⟨t, ht0, _, hteq, htsmall⟩ := exists_pos_step_sub_eq
      (h.zero_at_zero q) (h.monotoneOn q) (h.continuousOn q) (hx q hq) hμ0 hμl
    exact ⟨t, ht0, htsmall (rStep q) (hr_pos q hq) (hr_lt q hq).le hμr, hteq⟩
  choose! step hstep_pos hstep_lt hstep_eq using hex
  refine ⟨step, fun q hq => ⟨hstep_pos q hq, (hstep_lt q hq).trans (hr_lt q hq), hstep_eq q hq⟩,
    sum_lt_of_lt_div_card hne fun q hq => (hstep_lt q hq).trans_le (min_le_right _ _), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hst_lt : step q < x q := (hstep_lt q hq).trans (hr_lt q hq)
  have hconv := h.add_deriv_mul_le q (hx q hq).le (show 0 ≤ x q - step q by linarith)
  rw [← div_eq_mul_inv, div_le_iff₀ (hd q hq)]
  linarith [hstep_eq q hq]

/-- For a finite set `S` of nonnegative-flow links whose latencies strictly increase above `x q`,
and any total-step budget `B > 0`, there is a margin `b > 0` such that every latency rise
`μ ∈ (0, b)` is realized by positive steps `step q > 0` with
`latency q (x q + step q) - latency q (x q) = μ` and total step `∑ q ∈ S, step q < B`. -/
private theorem SmoothConvexLatencies.exists_add_steps {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (S : Finset Link) {x : Link → ℝ} (hx : ∀ q ∈ S, 0 ≤ x q)
    (hinc : ∀ q ∈ S, ∀ t > 0, latency q (x q) < latency q (x q + t)) {B : ℝ} (hB : 0 < B) :
    ∃ b > 0, ∀ μ, 0 < μ → μ < b →
      ∃ step : Link → ℝ,
        (∀ q ∈ S, 0 < step q ∧ latency q (x q + step q) - latency q (x q) = μ) ∧
        ∑ q ∈ S, step q < B := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ => ⟨0, by simp, by simpa using hB⟩⟩
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  let rStep : ℝ := min 1 (B / S.card)
  have hr_pos : 0 < rStep := lt_min one_pos (div_pos hB hcard)
  obtain ⟨b, hb, hb_lt⟩ := exists_pos_lt_finset S
    (f := fun q => latency q (x q + rStep) - latency q (x q)) fun q hq =>
      sub_pos.2 (hinc q hq rStep hr_pos)
  refine ⟨b, hb, fun μ hμ0 hμb => ?_⟩
  have hex : ∀ q ∈ S, ∃ t, 0 < t ∧ t < rStep ∧ latency q (x q + t) - latency q (x q) = μ := by
    intro q hq
    have hμr : μ < latency q (x q + rStep) - latency q (x q) := hμb.trans (hb_lt q hq)
    have hle1 := h.latency_le q (by linarith [hx q hq])
      (show x q + rStep ≤ x q + 1 by linarith [min_le_left 1 (B / S.card)])
    obtain ⟨t, ht0, _, hteq, htsmall⟩ := exists_pos_step_add_eq
      (h.monotoneOn q) (h.continuousOn q) (hx q hq) hμ0 (by linarith)
    exact ⟨t, ht0, htsmall rStep hr_pos hμr, hteq⟩
  choose! step hstep_pos hstep_lt hstep_eq using hex
  exact ⟨step, fun q hq => ⟨hstep_pos q hq, hstep_eq q hq⟩,
    sum_lt_of_lt_div_card hne fun q hq => (hstep_lt q hq).trans_le (min_le_right _ _)⟩

end Helpers

section PriceCharacterization

variable {Link Provider : Type*} [Fintype Link] [DecidableEq Provider]

/-- At any pure-strategy Oligopoly Equilibrium, every link's price is at least its Pigovian
marginal-congestion cost `x i * latencyDeriv i (x i)`. -/
theorem IsOligopolyEquilibrium.mul_latencyDeriv_le_price {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) (i : Link) :
    x i * latencyDeriv i (x i) ≤ p i :=
  markup_ge_mul_deriv_of_wardrop_bestResponse (fun k => owner k = owner i) rfl hoe.1 hoe.2.1
    (h.monotoneOn i) (h.hasDerivAt i (x i) (hoe.2.1.1.1 i))
    (fun q _ => h.monotoneOn q) (fun q _ => h.continuousOn q)
    (fun p' x' hp'0 hp'comp _ hw' => hoe.2.2 (owner i) p' x' hp'0 hp'comp hw')

private theorem IsOligopolyEquilibrium.providerProfit_pos_of_bound {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hd_pos : 0 < d) {K : ℝ} (hK_pos : 0 < K) (hK_le_R : K ≤ R) {s : Provider}
    (hge_K : ∀ q, owner q ≠ s → K ≤ latency q (x q) + p q) (hs : ∃ k, owner k = s) :
    0 < providerProfit owner s p x := by
  obtain ⟨k₀, hk₀⟩ := hs
  refine lt_of_le_of_ne
    (Finset.sum_nonneg fun k _ => mul_nonneg (hoe.1 k) (hoe.2.1.1.1 k)) fun hzero => ?_
  let p' : Link → ℝ := fun k => if owner k = s then K / 2 else p k
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    simp only [p']; split_ifs <;> [linarith; exact hoe.1 k]
  obtain ⟨x', hw'⟩ :=
    exists_isPricedWardrop (R := R) (fun k => h.continuousOn k) hd_pos.le p'
  obtain ⟨m, hms, hxm⟩ : ∃ m, owner m = s ∧ 0 < x' m := by
    by_contra! hnone
    have hm0 : ∀ m, owner m = s → x' m = 0 := fun m hm => le_antisymm (hnone m hm) (hw'.1.1 m)
    have hcost_k₀ : latency k₀ (x' k₀) + p' k₀ = K / 2 := by
      simp [hm0 k₀ hk₀, h.zero_at_zero k₀, p', hk₀]
    have hsum_d : ∑ k, x' k = d := hw'.2.2.2 ⟨k₀, by linarith⟩
    obtain ⟨q₁, hxq₁⟩ : ∃ q, 0 < x' q := by
      by_contra! hall
      have h0 : ∀ q, x' q = 0 := fun q => le_antisymm (hall q) (hw'.1.1 q)
      simp only [h0, Finset.sum_const_zero] at hsum_d
      linarith
    have hlt_x : ∀ q, 0 < x' q → x' q < x q := fun q hxq => by
      have hqs : owner q ≠ s := fun hqs => by linarith [hm0 q hqs]
      have hward := hw'.2.1 q k₀ hxq
      simp only [hcost_k₀, p', hqs, ↓reduceIte] at hward
      by_contra! hge_x
      linarith [hge_K q hqs, h.latency_le q (hoe.2.1.1.1 q) hge_x]
    have hsum_lt : ∑ k, x' k < ∑ k, x k :=
      Finset.sum_lt_sum (fun k _ => (hw'.1.1 k).eq_or_lt.elim
        (fun h0 => h0 ▸ hoe.2.1.1.1 k) fun hpos => (hlt_x k hpos).le)
        ⟨q₁, Finset.mem_univ q₁, hlt_x q₁ hxq₁⟩
    linarith [hoe.2.1.1.2]
  have hprof_new : 0 < providerProfit owner s p' x' :=
    (show 0 < p' m * x' m by simp only [p', hms, ↓reduceIte]; exact mul_pos (half_pos hK_pos) hxm)
      |>.trans_le (Finset.single_le_sum (fun k _ => mul_nonneg (hp'0 k) (hw'.1.1 k))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hms⟩))
  linarith [hoe.2.2 s p' x' hp'0 (fun q hq => by simp [p', hq]) hw']

/-- **Zero-revenue OE optimality** ([Acemoglu and Ozdaglar, Lemma 5.1,
p. 13][AcemogluOzdaglar2007MOR]): if `p i * x i = 0` on every link at an Oligopoly Equilibrium, then
`x` is a social optimum. -/
theorem IsOligopolyEquilibrium.isSocialOptimum_of_forall_mul_eq_zero {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) (hzero : ∀ i, p i * x i = 0) :
    IsSocialOptimum d R latency x := by
  refine ⟨hoe.2.1.1, fun y hy => ?_⟩
  by_cases hne : Nonempty Link
  · rcases le_or_gt d 0 with hd0 | hd_pos
    · have h0 : ∀ {z : Link → ℝ}, IsFeasiblePricedFlow d z → ∀ i, z i = 0 := fun hz i =>
        le_antisymm ((Finset.single_le_sum (fun k _ => hz.1 k) (Finset.mem_univ i)).trans
          (hz.2.trans hd0)) (hz.1 i)
      simp [socialSurplus, h0 hy, h0 hoe.2.1.1]
    rcases le_or_gt R 0 with hR0 | hR_pos
    · exact (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
        (by linarith [h.latency_nonneg i (hy.1 i)]) (hy.1 i)).trans
        (hoe.2.1.socialSurplus_nonneg hoe.1)
    have hlat_zero : ∀ j, latency j (x j) = 0 := fun j =>
      (h.latency_nonneg j (hoe.2.1.1.1 j)).eq_or_lt.elim Eq.symm fun hpos => by
        obtain ⟨hxj, hdj⟩ := h.deriv_pos_of_latency_pos j (hoe.2.1.1.1 j) hpos
        linarith [mul_pos ((mul_pos hxj hdj).trans_le (hoe.mul_latencyDeriv_le_price h j)) hxj,
          hzero j]
    obtain ⟨j₀, hxj₀⟩ : ∃ j₀, 0 < x j₀ := by
      by_contra! hall
      have hx_all0 : ∀ k, x k = 0 := fun k => le_antisymm (hall k) (hoe.2.1.1.1 k)
      obtain ⟨i₀⟩ := hne
      have hpos_prof := hoe.providerProfit_pos_of_bound h hd_pos hR_pos le_rfl
        (fun q _ => hoe.2.1.le_effectiveCost_of_sum_lt (by simp [hx_all0, hd_pos]) q) ⟨i₀, rfl⟩
      have hprof_old : providerProfit owner (owner i₀) p x = 0 :=
        Finset.sum_eq_zero fun k _ => hzero k
      linarith
    have hpj₀ : p j₀ = 0 := (mul_eq_zero.mp (hzero j₀)).resolve_right hxj₀.ne'
    have hsum_d : ∑ k, x k = d :=
      hoe.2.1.2.2.2 ⟨j₀, by rw [hlat_zero j₀, hpj₀, add_zero]; exact hR_pos⟩
    have hx_surp : socialSurplus R latency x = R * d := by
      simp only [socialSurplus, hlat_zero, sub_zero, ← Finset.mul_sum, hsum_d]
    rw [hx_surp]
    have hle1 : socialSurplus R latency y ≤ R * ∑ i, y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [h.latency_nonneg i (hy.1 i), hy.1 i]
    exact hle1.trans (mul_le_mul_of_nonneg_left hy.2 hR_pos.le)
  · rw [not_nonempty_iff] at hne
    simp [socialSurplus]

/-- **Positive provider profits** ([Acemoglu and Ozdaglar, Lemma 4.2(a),
p. 10][AcemogluOzdaglar2007MOR]): if some link has `0 < p i₀ * x i₀` at an Oligopoly Equilibrium,
every provider owning at least one link earns strictly positive profit. -/
theorem IsOligopolyEquilibrium.providerProfit_pos {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {s : Provider} (hs : ∃ k, owner k = s) :
    0 < providerProfit owner s p x := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hpi₀ : 0 < p i₀ := pos_of_mul_pos_left hi₀ (hoe.2.1.1.1 i₀)
  have hxi₀ : 0 < x i₀ := pos_of_mul_pos_right hi₀ (hoe.1 i₀)
  have hd_pos : 0 < d :=
    (hxi₀.trans_le (Finset.single_le_sum (fun k _ => hoe.2.1.1.1 k) (Finset.mem_univ i₀))).trans_le
      hoe.2.1.1.2
  exact hoe.providerProfit_pos_of_bound h hd_pos
    (by linarith [h.latency_nonneg i₀ hxi₀.le]) (hoe.2.1.2.2.1 i₀ hxi₀)
    (fun q _ => hoe.2.1.2.1 i₀ q hxi₀) hs

/-- Shifting `t ∈ (0, x b)` units of flow from link `b` to another link `a` of the same provider
while holding effective cost at `K = latency b (x b) + p b` cannot increase the two links'
combined revenue. -/
private theorem IsOligopolyEquilibrium.swap_owned_revenue_le {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) {a b : Link} {t : ℝ}
    (hab : owner a = owner b) (hne : a ≠ b) (hxb : 0 < x b) (ht0 : 0 < t) (htxb : t < x b)
    (hlat_a : latency a (x a + t) ≤ latency b (x b) + p b) :
    (latency b (x b) + p b - latency a (x a + t)) * (x a + t) +
      (latency b (x b) + p b - latency b (x b - t)) * (x b - t) ≤
        p a * x a + p b * x b := by
  classical
  let K : ℝ := latency b (x b) + p b
  have hlat_b : latency b (x b - t) ≤ latency b (x b) := h.latency_le b (by linarith) (by linarith)
  let x' : Link → ℝ := Function.update (Function.update x b (x b - t)) a (x a + t)
  let p' : Link → ℝ :=
    Function.update (Function.update p b (K - latency b (x b - t))) a (K - latency a (x a + t))
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    simp only [p', Function.update_apply]; split_ifs <;> linarith [hoe.1 k, hoe.1 b]
  have hp'comp : ∀ q, owner q ≠ owner a → p' q = p q := fun q hq => by
    simp [p', show q ≠ a from fun e => hq (e ▸ rfl), show q ≠ b from fun e => hq (e ▸ hab.symm)]
  have hx'sum : ∑ k, x' k = ∑ k, x k := Fintype.sum_update_sub_add_eq x hne.symm t
  have hcost : ∀ k, K ≤ latency k (x' k) + p' k ∧
      (0 < x' k → latency k (x' k) + p' k = K) := fun k => by
    rcases eq_or_ne k a with rfl | hka
    · simp [x', p']
    rcases eq_or_ne k b with rfl | hkb
    · simp [x', p', hka]
    simp only [x', p', Function.update_of_ne hka, Function.update_of_ne hkb]
    exact ⟨hoe.2.1.2.1 b k hxb, fun hxk => hoe.2.1.effectiveCost_eq_of_pos hxk hxb⟩
  have hw' : IsPricedWardrop d R latency p' x' :=
    ⟨⟨nonneg_update_sub_add hoe.2.1.1.1 ht0.le htxb.le, hx'sum.trans_le hoe.2.1.1.2⟩,
      fun u v hu => ((hcost u).2 hu).trans_le (hcost v).1,
      fun u hu => ((hcost u).2 hu).trans_le (hoe.2.1.2.2.1 b hxb),
      fun ⟨u, hu⟩ => hx'sum.trans (hoe.2.1.2.2.2 ⟨b, by linarith [(hcost u).1]⟩)⟩
  have hbest := hoe.2.2 (owner a) p' x' hp'0 hp'comp hw'
  have ha_mem : a ∈ Finset.univ.filter (fun k => owner k = owner a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hb_mem : b ∈ Finset.univ.filter (fun k => owner k = owner a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
  have hdiff : providerProfit owner (owner a) p' x' - providerProfit owner (owner a) p x =
      (K - latency a (x a + t)) * (x a + t) - p a * x a +
        ((K - latency b (x b - t)) * (x b - t) - p b * x b) := by
    rw [providerProfit, providerProfit, ← Finset.sum_sub_distrib, Finset.sum_eq_add_of_mem a b
      ha_mem hb_mem hne fun k _ hk => by simp [x', p', hk.1, hk.2]]
    simp [x', p', hne.symm]
  linarith

/-- **Interior positivity on every link** ([Acemoglu and Ozdaglar, Lemma 4.2(b),
p. 10][AcemogluOzdaglar2007MOR]): under `ZeroLatencySingleton`, if some link has `0 < p i₀ * x i₀`
at an Oligopoly Equilibrium, then `0 < p j` and `0 < x j` on **every** link `j`. -/
theorem IsOligopolyEquilibrium.price_pos_and_flow_pos {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (j : Link) :
    0 < p j ∧ 0 < x j := by
  have hs_pos : 0 < providerProfit owner (owner j) p x := hoe.providerProfit_pos h hpos ⟨j, rfl⟩
  obtain ⟨m, hms, hm_pos⟩ : ∃ m, owner m = owner j ∧ 0 < p m * x m := by
    by_contra! hnone
    have hz : providerProfit owner (owner j) p x = 0 := Finset.sum_eq_zero fun m hm =>
      le_antisymm (hnone m (Finset.mem_filter.mp hm).2) (mul_nonneg (hoe.1 m) (hoe.2.1.1.1 m))
    linarith
  have hpm : 0 < p m := pos_of_mul_pos_left hm_pos (hoe.2.1.1.1 m)
  have hxm : 0 < x m := pos_of_mul_pos_right hm_pos (hoe.1 m)
  by_cases hjm : j = m
  · subst hjm; exact ⟨hpm, hxm⟩
  have hprod_pos : 0 < p j * x j := by
    refine lt_of_le_of_ne (mul_nonneg (hoe.1 j) (hoe.2.1.1.1 j)) fun hzero_j => ?_
    have hlat_m_pos : 0 < latency m (x m) :=
      (h.latency_nonneg m hxm.le).lt_of_ne fun hz => hjm (hzs m hxm hz.symm j hms.symm)
    have hxj0 : x j = 0 := ((hoe.2.1.1.1 j).eq_or_lt.resolve_right fun hxj_pos => by
      have hpj0 : p j = 0 := (mul_eq_zero.mp hzero_j.symm).resolve_right hxj_pos.ne'
      have heff := hoe.2.1.effectiveCost_eq_of_pos hxj_pos hxm
      obtain ⟨_, hdj_pos⟩ := h.deriv_pos_of_latency_pos j hxj_pos.le (by linarith)
      linarith [(mul_pos hxj_pos hdj_pos).trans_le (hoe.mul_latencyDeriv_le_price h j)]).symm
    obtain ⟨ε, hε0, _, hε_xm, hlat_j_lt⟩ :=
      h.exists_step_lt j le_rfl hxm ((h.zero_at_zero j).trans_lt hlat_m_pos) one_pos
    rw [zero_add] at hlat_j_lt
    have hswap := hoe.swap_owned_revenue_le h hms.symm hjm hxm hε0 hε_xm
      (by rw [hxj0, zero_add]; linarith)
    rw [hxj0, zero_add, mul_zero, zero_add] at hswap
    have hlat_m_le := h.latency_le m (by linarith) (by linarith : x m - ε ≤ x m)
    nlinarith [mul_nonneg (sub_nonneg.2 hlat_m_le) (sub_nonneg.2 hε_xm.le),
      mul_pos hε0 (sub_pos.2 hlat_j_lt)]
  exact ⟨pos_of_mul_pos_left hprod_pos (hoe.2.1.1.1 j),
    pos_of_mul_pos_right hprod_pos (hoe.1 j)⟩

/-- Changing only link `i`'s price to `K - latency i (x i + δ)` under a uniform effective cost `K`
that leaves all other links of `owner i` untouched gives
`p i * δ ≤ (latency i (x i + δ) - latency i (x i)) * (x i + δ)`. -/
private theorem IsOligopolyEquilibrium.inc_revenue_le_of_uniform_cost {d R : ℝ}
    {latency : Link → ℝ → ℝ} {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) {i : Link} {K δ : ℝ}
    (hi_eff : latency i (x i) + p i = K) (hKR : K ≤ R) (hlat_le : latency i (x i + δ) ≤ K)
    (x' : Link → ℝ) (hx'feas : IsFeasiblePricedFlow d x')
    (hx'i : x' i = x i + δ) (hx'own : ∀ m, owner m = owner i → m ≠ i → x' m = x m)
    (hcost_other : ∀ k, k ≠ i → latency k (x' k) + p k = K)
    (hd : K < R → ∑ k, x' k = d) :
    p i * δ ≤ (latency i (x i + δ) - latency i (x i)) * (x i + δ) := by
  classical
  let p' : Link → ℝ := Function.update p i (K - latency i (x i + δ))
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    simp only [p', Function.update_apply]; split_ifs <;> linarith [hoe.1 k]
  have hp'comp : ∀ q, owner q ≠ owner i → p' q = p q := fun q hq =>
    Function.update_of_ne (by rintro rfl; exact hq rfl) _ _
  have hcost : ∀ k, latency k (x' k) + p' k = K := fun k => by
    rcases eq_or_ne k i with rfl | hki
    · simp [p', hx'i]
    · simp only [p', Function.update_of_ne hki]; exact hcost_other k hki
  have hbest := hoe.2.2 (owner i) p' x' hp'0 hp'comp
    (isPricedWardrop_of_effectiveCost_eq hx'feas hcost hKR hd)
  simp only [providerProfit] at hbest
  rw [sum_filter_eq_add_erase (fun k => owner k = owner i) rfl
      (fun m => p' m * x' m) (fun m => p m * x m)
      (fun m hm hmi => by simp [p', hmi, hx'own m hm hmi]),
    sum_filter_eq_add_erase (fun k => owner k = owner i) rfl
      (fun m => p m * x m) (fun m => p m * x m) (fun _ _ _ => rfl)] at hbest
  simp only [p', Function.update_self, hx'i, ← hi_eff] at hbest
  nlinarith

/-- **Partial-demand OE optimality** ([Acemoglu and Ozdaglar, Lemma 5.2(ii),
p. 14][AcemogluOzdaglar2007MOR]): under `ZeroLatencySingleton`, if an Oligopoly Equilibrium routes
strictly less than `d` units of traffic (`∑ i, x i < d`), then `x` is a social optimum. -/
theorem IsOligopolyEquilibrium.isSocialOptimum_of_sum_lt {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x) (hlt : ∑ i, x i < d) :
    IsSocialOptimum d R latency x := by
  classical
  by_cases hpos : ∃ i₀, 0 < p i₀ * x i₀
  · have hmarg_zero : ∀ i, R - latency i (x i) - x i * latencyDeriv i (x i) = 0 := fun i => by
      obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos h hzs hpos i
      have heff_R : latency i (x i) + p i = R := hoe.2.1.effectiveCost_eq_R_of_sum_lt hlt hxi
      have hp_ge : x i * latencyDeriv i (x i) ≤ p i := hoe.mul_latencyDeriv_le_price h i
      have hp_le : p i ≤ x i * latencyDeriv i (x i) + 0 := by
        refine le_mul_deriv_add_of_forall_pos_add (h.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
        obtain ⟨δ, hδ0, hδη, hδ_sum, hlat_lt_R⟩ :=
          h.exists_step_lt i hxi.le (sub_pos.mpr hlt) (by linarith : latency i (x i) < R) hη
        have hmul := hoe.inc_revenue_le_of_uniform_cost heff_R le_rfl hlat_lt_R.le
          (Function.update x i (x i + δ))
          (isFeasiblePricedFlow_update_add hoe.2.1.1 hδ0.le (by linarith))
          (Function.update_self i _ x) (fun m _ hmi => Function.update_of_ne hmi _ x)
          (fun k hki => by
            rw [Function.update_of_ne hki]
            exact hoe.2.1.effectiveCost_eq_R_of_sum_lt hlt
              (hoe.price_pos_and_flow_pos h hzs hpos k).2)
          fun hlt' => (lt_irrefl _ hlt').elim
        exact ⟨δ, hδ0, hδη, le_div_mul_add_of_mul_le hδ0 hε.le hmul⟩
      linarith
    exact h.isSocialOptimum_iff_kkt.mpr
      ⟨hoe.2.1.1, 0, le_rfl, zero_mul _, fun i => (hmarg_zero i).le, fun i _ => hmarg_zero i⟩
  · push Not at hpos
    exact hoe.isSocialOptimum_of_forall_mul_eq_zero h fun i =>
      le_antisymm (hpos i) (mul_nonneg (hoe.1 i) (hoe.2.1.1.1 i))

/-- **Intra-portfolio marginal-cost equalization**: at any positive-revenue Oligopoly Equilibrium
satisfying `ZeroLatencySingleton`, any two links `i` and `j` owned by the same provider equalize
marginal social cost `latency i (x i) + x i * latencyDeriv i (x i)`. -/
theorem IsOligopolyEquilibrium.marginalCost_eq_of_owner_eq {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i j : Link} (hij_own : owner i = owner j) :
    latency i (x i) + x i * latencyDeriv i (x i) =
      latency j (x j) + x j * latencyDeriv j (x j) := by
  have hle : ∀ a b : Link, owner a = owner b →
      latency b (x b) + x b * latencyDeriv b (x b) ≤
        latency a (x a) + x a * latencyDeriv a (x a) := by
    intro a b hab
    by_cases heq : a = b
    · subst heq; exact le_rfl
    obtain ⟨hpa, hxa⟩ := hoe.price_pos_and_flow_pos h hzs hpos a
    obtain ⟨_, hxb⟩ := hoe.price_pos_and_flow_pos h hzs hpos b
    let K : ℝ := latency b (x b) + p b
    have hKa : latency a (x a) + p a = K := hoe.2.1.effectiveCost_eq_of_pos hxa hxb
    obtain ⟨η, hη, hlt_a⟩ := h.exists_radius_add_lt a hxa.le (by linarith : latency a (x a) < K)
    let g : ℝ → ℝ := fun t =>
      -((K - latency a (x a + t)) * (x a + t) + (K - latency b (x b - t)) * (x b - t))
    have hg_deriv : HasDerivAt g
        ((latency a (x a) + x a * latencyDeriv a (x a)) -
          (latency b (x b) + x b * latencyDeriv b (x b))) 0 := by
      have hrev : ∀ k : Link, HasDerivAt (fun u => (K - latency k u) * u)
          (K - latency k (x k) - x k * latencyDeriv k (x k)) (x k) := fun k => by
        convert (((hasDerivAt_const (x k) K).sub (h.hasDerivAt k (x k) (hoe.2.1.1.1 k))).mul
          (hasDerivAt_id' (x k))) using 1
        simp only [Pi.sub_apply]; ring
      convert ((HasDerivAt.comp_const_add (x a) 0 (by simpa using hrev a)).add
        (HasDerivAt.comp_const_sub (x b) 0 (by simpa using hrev b))).neg using 1
      ring
    have h0 : 0 ≤ (latency a (x a) + x a * latencyDeriv a (x a)) -
        (latency b (x b) + x b * latencyDeriv b (x b)) := by
      refine nonneg_of_hasDerivAt_of_forall_pos (lt_min hη hxb) hg_deriv fun t ht0 htm => ?_
      have hswap := hoe.swap_owned_revenue_le h hab heq hxb ht0 (htm.trans_le (min_le_right _ _))
        (hlt_a t ht0 (htm.trans_le (min_le_left _ _))).le
      simp only [g, add_zero, sub_zero, neg_le_neg_iff]
      rw [show K - latency a (x a) = p a by linarith, show K - latency b (x b) = p b by simp [K]]
      exact hswap
    linarith
  exact le_antisymm (hle j i hij_own.symm) (hle i j hij_own)

/-- **Zero-derivative competitor markup bound**: if full demand `d` is routed and some competitor
link `q` (`owner q ≠ owner i`) has `latencyDeriv q (x q) = 0`, then `p i = x i * latencyDeriv i
(x i)`. -/
theorem IsOligopolyEquilibrium.price_eq_mul_deriv_of_comp_deriv_zero {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i q : Link}
    (hq_comp : owner q ≠ owner i) (hq_deriv : latencyDeriv q (x q) = 0) :
    p i = x i * latencyDeriv i (x i) := by
  classical
  refine le_antisymm ?_ (hoe.mul_latencyDeriv_le_price h i)
  obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos h hzs hpos i
  obtain ⟨_, hxq⟩ := hoe.price_pos_and_flow_pos h hzs hpos q
  have hqi : q ≠ i := fun heq => hq_comp (heq ▸ rfl)
  have hlat_q0 : latency q (x q) = 0 := (h.latency_eq_zero_iff_deriv_eq_zero q hxq).mpr hq_deriv
  let K : ℝ := latency i (x i) + p i
  have hKq : latency q (x q) + p q = K := hoe.2.1.effectiveCost_eq_of_pos hxq hxi
  have hp_le : p i ≤ x i * latencyDeriv i (x i) + 0 := by
    refine le_mul_deriv_add_of_forall_pos_add (h.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
    obtain ⟨δ, hδ0, hδη, hδxq, hlat_i_lt, hlat_q_sub⟩ :=
      h.exists_zero_swap_step (K := K) i hxi.le hxq hlat_q0 (by simp only [K]; linarith) hη
    let x' : Link → ℝ := Function.update (Function.update x q (x q - δ)) i (x i + δ)
    have hx'sum : ∑ k, x' k = ∑ k, x k := Fintype.sum_update_sub_add_eq x hqi δ
    have hmul := hoe.inc_revenue_le_of_uniform_cost (K := K) rfl (hoe.2.1.2.2.1 i hxi)
      hlat_i_lt.le x' ⟨nonneg_update_sub_add hoe.2.1.1.1 hδ0.le hδxq.le,
        hx'sum.trans_le hoe.2.1.1.2⟩
      (Function.update_self i _ _)
      (fun m hm hmi => by simp [x', hmi, show m ≠ q from fun e => hq_comp (e ▸ hm)])
      (fun k hki => by
        rcases eq_or_ne k q with rfl | hkq
        · simp only [x', Function.update_of_ne hqi, Function.update_self, hlat_q_sub]; linarith
        · simp only [x', Function.update_of_ne hki, Function.update_of_ne hkq]
          exact hoe.2.1.effectiveCost_eq_of_pos (hoe.price_pos_and_flow_pos h hzs hpos k).2 hxi)
      fun hK => hx'sum.trans (hoe.2.1.2.2.2 ⟨i, hK⟩)
    exact ⟨δ, hδ0, hδη, le_div_mul_add_of_mul_le hδ0 hε.le hmul⟩
  linarith

/-- Shared portfolio-profit inequality under a signed flow redistribution `sStep` across
competitor links `owner q ≠ owner i` that shifts the uniform effective cost `cStar` by `δc`. -/
private theorem IsOligopolyEquilibrium.profit_flowShift_bound {d R : ℝ}
    {latency : Link → ℝ → ℝ} {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hsum_d : ∑ k, x k = d) {i : Link}
    (heff : ∀ k, latency k (x k) + p k = latency i (x i) + p i)
    (δc : ℝ) (sStep : Link → ℝ)
    (hi_le : ∑ q with owner q ≠ owner i, sStep q ≤ x i)
    (hcomp_nn : ∀ q, owner q ≠ owner i → 0 ≤ x q + sStep q)
    (hcomp_lat : ∀ q, owner q ≠ owner i → latency q (x q + sStep q) - latency q (x q) = δc)
    (hcR : latency i (x i) + p i + δc ≤ R)
    (hpi' : 0 ≤ latency i (x i) + p i + δc -
      latency i (x i - ∑ q with owner q ≠ owner i, sStep q))
    (hp_own : ∀ m, owner m = owner i → m ≠ i → 0 ≤ p m + δc) :
    δc * (∑ m with owner m = owner i, x m) +
      (latency i (x i) - latency i (x i - ∑ q with owner q ≠ owner i, sStep q)) *
        (x i - ∑ q with owner q ≠ owner i, sStep q) ≤
      (p i + δc) * ∑ q with owner q ≠ owner i, sStep q := by
  classical
  let ownSet : Finset Link := Finset.univ.filter fun m => owner m = owner i
  let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ owner i
  let Δs : ℝ := ∑ q ∈ compSet, sStep q
  let cStar : ℝ := latency i (x i) + p i
  let x' : Link → ℝ := flowShift i compSet sStep x
  let p' : Link → ℝ := fun k =>
    if k = i then cStar + δc - latency i (x i - Δs)
    else if owner k = owner i then p k + δc else p k
  have hi_not_comp : i ∉ compSet := fun hc => (Finset.mem_filter.mp hc).2 rfl
  have hp'0 : ∀ k, 0 ≤ p' k := fun k => by
    by_cases hki : k = i
    · subst hki; simpa [p', cStar, Δs, compSet] using hpi'
    · by_cases hko : owner k = owner i <;> simp only [p', hki, hko, ↓reduceIte]
      · exact hp_own k hko hki
      · exact hoe.1 k
  have hx'sum : ∑ k, x' k = d := (sum_flowShift_eq hi_not_comp sStep x).trans hsum_d
  have hcost_eq : ∀ k, latency k (x' k) + p' k = cStar + δc := fun k => by
    by_cases hki : k = i
    · subst hki; simp [x', flowShift, Δs, p']
    · by_cases hko : owner k = owner i
      · have hkc : k ∉ compSet := fun hc => (Finset.mem_filter.mp hc).2 hko
        simp only [x', flowShift, p', hki, hkc, hko, ↓reduceIte]; linarith [heff k]
      · have hkc : k ∈ compSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hko⟩
        simp only [x', flowShift, p', hki, hkc, hko, ↓reduceIte]; linarith [heff k, hcomp_lat k hko]
  have hbest := hoe.2.2 (owner i) p' x' hp'0
    (fun q hq => by simp [p', show q ≠ i from fun e => hq (e ▸ rfl), hq])
    (isPricedWardrop_of_effectiveCost_eq ⟨nonneg_flowShift hoe.2.1.1.1 hi_le
      (fun q hq => hcomp_nn q (Finset.mem_filter.mp hq).2), hx'sum.le⟩ hcost_eq hcR fun _ => hx'sum)
  have hi_mem : i ∈ ownSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  change ∑ m ∈ ownSet, p' m * x' m ≤ ∑ m ∈ ownSet, p m * x m at hbest
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ (fun m => p m * x m) hi_mem]
    at hbest
  have hrest : ∑ m ∈ ownSet.erase i, p' m * x' m =
      (∑ m ∈ ownSet.erase i, p m * x m) + δc * ∑ m ∈ ownSet.erase i, x m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    have hmo : owner m = owner i := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
    have hmc : m ∉ compSet := fun hc => (Finset.mem_filter.mp hc).2 hmo
    simp only [p', x', flowShift, hmi, hmo, hmc, ↓reduceIte]; ring
  have hi_prod : p' i * x' i = p i * x i + δc * x i - (p i + δc) * Δs +
      (latency i (x i) - latency i (x i - Δs)) * (x i - Δs) := by
    simp only [p', x', flowShift, Δs, ↓reduceIte, cStar]; ring
  have hXs_split : δc * ∑ m ∈ ownSet, x m = δc * x i + δc * ∑ m ∈ ownSet.erase i, x m := by
    rw [← Finset.add_sum_erase _ _ hi_mem, mul_add]
  change δc * ∑ m ∈ ownSet, x m +
      (latency i (x i) - latency i (x i - Δs)) * (x i - Δs) ≤ (p i + δc) * Δs
  linarith

private theorem firmFlow_and_compInvDerivSum_pos
    {owner : Link → Provider} {x : Link → ℝ} {latencyDeriv : Link → ℝ → ℝ}
    (hx_nn : ∀ m, 0 ≤ x m) {i : Link} (hxi : 0 < x i)
    (hcomp_ne : ∃ q, owner q ≠ owner i)
    (hcomp_pos : ∀ q, owner q ≠ owner i → 0 < latencyDeriv q (x q)) :
    0 < (∑ m ∈ Finset.univ.filter (fun m => owner m = owner i), x m) ∧
      0 < ∑ q ∈ Finset.univ.filter (fun q => owner q ≠ owner i), (latencyDeriv q (x q))⁻¹ := by
  obtain ⟨q₀, hq₀_comp⟩ := hcomp_ne
  exact ⟨hxi.trans_le (Finset.single_le_sum (fun m _ => hx_nn m)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)),
    Finset.sum_pos (fun q hq => inv_pos.mpr (hcomp_pos q (Finset.mem_filter.mp hq).2))
      ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_comp⟩⟩⟩

/-- **Positive-derivative competitor markup upper bound**: when every competitor link `q`
(`owner q ≠ owner i`) has `0 < latencyDeriv q (x q)` and at least one competitor link exists,
`p i ≤ x i * latencyDeriv i (x i) + (∑ m with owner m = owner i, x m) /
(∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹)`. -/
theorem IsOligopolyEquilibrium.price_le_mul_deriv_add_markup {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (hsum : ∑ k, x k = d) {i : Link}
    (hcomp_ne : ∃ q, owner q ≠ owner i)
    (hcomp_pos : ∀ q, owner q ≠ owner i → 0 < latencyDeriv q (x q)) :
    p i ≤ x i * latencyDeriv i (x i) +
      (∑ m with owner m = owner i, x m) /
        (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹) := by
  classical
  let ownSet : Finset Link := Finset.univ.filter fun m => owner m = owner i
  let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ owner i
  obtain ⟨q₀, hq₀_comp⟩ := hcomp_ne
  have hcomp_ne' : compSet.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_comp⟩⟩
  have hall_pos := hoe.price_pos_and_flow_pos h hzs hpos
  obtain ⟨hpi, hxi⟩ := hall_pos i
  let Xs : ℝ := ∑ m ∈ ownSet, x m
  let Sinv : ℝ := ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹
  obtain ⟨hXs_pos, hSinv_pos⟩ :=
    firmFlow_and_compInvDerivSum_pos hoe.2.1.1.1 hxi ⟨q₀, hq₀_comp⟩ hcomp_pos
  refine le_mul_deriv_add_of_forall_pos_add (h.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
  obtain ⟨η₁, hη₁, hlt_i⟩ :=
    h.exists_radius_add_lt i hxi.le (by linarith : latency i (x i) < latency i (x i) + p i / 2)
  obtain ⟨b_sub, hb_sub, hsub⟩ := h.exists_sub_steps_of_deriv_pos compSet
    (fun q _ => (hall_pos q).2) (fun q hq => hcomp_pos q (Finset.mem_filter.mp hq).2)
    (lt_min hη hη₁)
  obtain ⟨b_own, hb_own, hown_lt⟩ := exists_pos_lt_finset ownSet fun m _ => (hall_pos m).1
  let μ : ℝ := min (min b_sub b_own) (min (p i / 4) ε) / 2
  have hμ0 : 0 < μ := half_pos (lt_min (lt_min hb_sub hb_own) (lt_min (by positivity) hε))
  have hμlt : μ < min (min b_sub b_own) (min (p i / 4) ε) :=
    half_lt_self (lt_min (lt_min hb_sub hb_own) (lt_min (by positivity) hε))
  have hμ_sub : μ < b_sub := hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hμ_own : ∀ m ∈ ownSet, μ < p m := fun m hm =>
    (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (hown_lt m hm)
  have hμ_pi4 : μ ≤ p i / 4 := hμlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_ε : μ < ε := hμlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨step, hstep, hΔ_lt, hΔ_ge⟩ := hsub μ hμ0 hμ_sub
  let Δ : ℝ := ∑ q ∈ compSet, step q
  have hΔ0 : 0 < Δ := Finset.sum_pos (fun q hq => (hstep q hq).1) hcomp_ne'
  have hlat_i_inc : latency i (x i + Δ) < latency i (x i) + p i / 2 :=
    hlt_i Δ hΔ0 (hΔ_lt.trans_le (min_le_right _ _))
  have hneg_sum : ∑ q ∈ compSet, (-step q) = -Δ := by simp [Δ, Finset.sum_neg_distrib]
  have hpΔ_raw := hoe.profit_flowShift_bound hsum
    (fun k => hoe.2.1.effectiveCost_eq_of_pos (hall_pos k).2 hxi) (-μ) (fun q => -step q)
    (by change ∑ q ∈ compSet, (-step q) ≤ x i; rw [hneg_sum]; linarith)
    (fun q hq => by linarith [(hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).2.1])
    (fun q hq => by
      rw [← sub_eq_add_neg]
      linarith [(hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).2.2])
    (by linarith [hoe.2.1.2.2.1 i hxi])
    (by
      change 0 ≤ latency i (x i) + p i + -μ - latency i (x i - ∑ q ∈ compSet, (-step q))
      rw [hneg_sum, sub_neg_eq_add]; linarith)
    (fun m hm _ => by linarith [hμ_own m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)])
  change -μ * Xs + (latency i (x i) - latency i (x i - ∑ q ∈ compSet, (-step q))) *
      (x i - ∑ q ∈ compSet, (-step q)) ≤ (p i + -μ) * ∑ q ∈ compSet, (-step q) at hpΔ_raw
  rw [hneg_sum, sub_neg_eq_add] at hpΔ_raw
  have hμXs : μ * Xs ≤ (Xs / Sinv) * Δ := by
    rw [div_mul_eq_mul_div Xs Sinv Δ, le_div_iff₀ hSinv_pos]
    nlinarith [mul_le_mul_of_nonneg_right hΔ_ge hXs_pos.le]
  refine ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), ?_⟩
  rw [div_mul_eq_mul_div]
  have hdiv : p i - (Xs / Sinv + ε) ≤ (latency i (x i + Δ) - latency i (x i)) * (x i + Δ) / Δ :=
    (le_div_iff₀ hΔ0).2 (by nlinarith)
  linarith

/-- **Explicit OE price formula** ([Acemoglu and Ozdaglar, Corollary 4.1,
p. 12][AcemogluOzdaglar2007MOR]; [Ozdaglar and Srikant, Section 22.2.4,
p. 583][OzdaglarSrikant2007]): at any positive-revenue Oligopoly Equilibrium satisfying
`ZeroLatencySingleton` with at least two active providers (`∃ q, owner q ≠ owner i`),
* if `latencyDeriv q (x q) = 0` for some `q` with `owner q ≠ owner i`, then
  `p i = x i * latencyDeriv i (x i)`;
* otherwise,
  `p i = min (R - latency i (x i)) (x i * latencyDeriv i (x i) +
    (∑ m with owner m = owner i, x m) / (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹))`. -/
theorem IsOligopolyEquilibrium.price_eq_min_markup {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i : Link}
    (hcomp_ne : ∃ q, owner q ≠ owner i)
    (hcomp_pos : ∀ q, owner q ≠ owner i → 0 < latencyDeriv q (x q)) :
    p i = min (R - latency i (x i))
      (x i * latencyDeriv i (x i) +
        (∑ m with owner m = owner i, x m) /
          (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹)) := by
  classical
  have hall_pos := hoe.price_pos_and_flow_pos h hzs hpos
  obtain ⟨hpi, hxi⟩ := hall_pos i
  let cStar : ℝ := latency i (x i) + p i
  rcases (hoe.2.1.2.2.1 i hxi).eq_or_lt with hc_eq_R | hc_lt_R
  · have hpR : p i = R - latency i (x i) := by linarith
    rcases hoe.2.1.1.2.lt_or_eq with hlt_d | hsum_d
    · obtain ⟨_, μ, _, hcomp_μ, _, heq_μ⟩ :=
        h.isSocialOptimum_iff_kkt.mp (hoe.isSocialOptimum_of_sum_lt h hzs hlt_d)
      have hμ_zero : μ = 0 := (mul_eq_zero.mp hcomp_μ).resolve_right (by linarith)
      have heq_i := heq_μ i hxi
      rw [hμ_zero] at heq_i
      have hdiv_nn : 0 ≤ (∑ m with owner m = owner i, x m) /
          (∑ q with owner q ≠ owner i, (latencyDeriv q (x q))⁻¹) :=
        div_nonneg (Finset.sum_nonneg fun m _ => hoe.2.1.1.1 m) (Finset.sum_nonneg fun q hq =>
          inv_nonneg.mpr (hcomp_pos q (Finset.mem_filter.mp hq).2).le)
      rw [hpR, min_eq_left (by linarith)]
    · have hub := hoe.price_le_mul_deriv_add_markup h hzs hpos hsum_d hcomp_ne hcomp_pos
      rw [hpR, min_eq_left (by linarith)]
  · have hsum_d : ∑ k, x k = d := hoe.2.1.2.2.2 ⟨i, hc_lt_R⟩
    have hub := hoe.price_le_mul_deriv_add_markup h hzs hpos hsum_d hcomp_ne hcomp_pos
    let ownSet : Finset Link := Finset.univ.filter fun m => owner m = owner i
    let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ owner i
    obtain ⟨q₀, hq₀_comp⟩ := hcomp_ne
    have hcomp_ne' : compSet.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_comp⟩⟩
    let Xs : ℝ := ∑ m ∈ ownSet, x m
    let Sinv : ℝ := ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹
    obtain ⟨hXs_pos, hSinv_pos⟩ :=
      firmFlow_and_compInvDerivSum_pos hoe.2.1.1.1 hxi ⟨q₀, hq₀_comp⟩ hcomp_pos
    have hlb : x i * latencyDeriv i (x i) + Xs / Sinv ≤ p i := by
      by_contra hlt_lb
      let ε : ℝ := (x i * latencyDeriv i (x i) + Xs / Sinv - p i) / 2
      have hε : 0 < ε := by simp only [ε]; linarith
      have hm_le : x i * latencyDeriv i (x i) ≤ p i - Xs / Sinv + ε := by
        refine mul_deriv_le_of_forall_pos_sub hxi (h.hasDerivAt i (x i) hxi.le) fun η hη => ?_
        obtain ⟨b_add, hb_add, hadd⟩ := h.exists_add_steps compSet (fun q _ => hoe.2.1.1.1 q)
          (fun q hq t ht => by
            have hdq := hcomp_pos q (Finset.mem_filter.mp hq).2
            linarith [h.add_deriv_mul_le q (hoe.2.1.1.1 q)
              (show 0 ≤ x q + t by linarith [hoe.2.1.1.1 q]), mul_pos hdq ht]) (lt_min hη hxi)
        let μ : ℝ := min (min (R - cStar) b_add) ε / 2
        have hμ0 : 0 < μ := half_pos (lt_min (lt_min (by linarith) hb_add) hε)
        have hμlt : μ < min (min (R - cStar) b_add) ε :=
          half_lt_self (lt_min (lt_min (by linarith) hb_add) hε)
        obtain ⟨step, hstep, hΔ_lt⟩ :=
          hadd μ hμ0 (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        let Δ : ℝ := ∑ q ∈ compSet, step q
        have hΔ0 : 0 < Δ := Finset.sum_pos (fun q hq => (hstep q hq).1) hcomp_ne'
        have hΔx : Δ < x i := hΔ_lt.trans_le (min_le_right _ _)
        have hΔ_le : Δ ≤ μ * Sinv := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq => ?_
          have hdq := hcomp_pos q (Finset.mem_filter.mp hq).2
          have hconv := h.add_deriv_mul_le q (hoe.2.1.1.1 q)
            (show 0 ≤ x q + step q by linarith [hoe.2.1.1.1 q, (hstep q hq).1])
          rw [← div_eq_mul_inv, le_div_iff₀ hdq]
          linarith [(hstep q hq).2]
        have hpΔ_raw := hoe.profit_flowShift_bound hsum_d
          (fun k => hoe.2.1.effectiveCost_eq_of_pos (hall_pos k).2 hxi) μ step hΔx.le
          (fun q hq => by
            linarith [hoe.2.1.1.1 q, (hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).1])
          (fun q hq => (hstep q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)).2)
          (by linarith [hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))])
          (by
            change 0 ≤ latency i (x i) + p i + μ - latency i (x i - Δ)
            linarith [h.latency_le i (by linarith) (by linarith : x i - Δ ≤ x i)])
          (fun m _ _ => by linarith [hoe.1 m])
        change μ * Xs + (latency i (x i) - latency i (x i - Δ)) * (x i - Δ) ≤ (p i + μ) * Δ
          at hpΔ_raw
        have hμXs : (Xs / Sinv) * Δ ≤ μ * Xs := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hSinv_pos]
          nlinarith [mul_le_mul_of_nonneg_left hΔ_le hXs_pos.le]
        have hμ_ε : μ < ε := hμlt.trans_le (min_le_right _ _)
        exact ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), hΔx,
          div_mul_le_of_mul_le hΔ0 (by nlinarith)⟩
      simp only [ε] at hm_le; linarith
    have heq_p : p i = x i * latencyDeriv i (x i) + Xs / Sinv := le_antisymm hub hlb
    rw [heq_p, min_eq_right (by linarith)]

/-- **Two-link duopoly markup formula** ([Ozdaglar and Srikant, Section 22.2.4, Eq. (22.27),
p. 583][OzdaglarSrikant2007]): in a two-link network where each link is owned by a distinct
provider (`owner = id`), if the equilibrium effective cost is strictly below the reservation
utility `R`, then `p i = x i * (latencyDeriv 0 (x 0) + latencyDeriv 1 (x 1))`. -/
theorem IsOligopolyEquilibrium.price_eq_two_link_markup {d R : ℝ}
    {latency latencyDeriv : Fin 2 → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {p x : Fin 2 → ℝ} (hoe : IsOligopolyEquilibrium d R latency id p x)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i : Fin 2}
    (heff_lt : latency i (x i) + p i < R) :
    p i = x i * (latencyDeriv 0 (x 0) + latencyDeriv 1 (x 1)) := by
  have hzs : ZeroLatencySingleton latency id x :=
    zeroLatencySingleton_of_injective Function.injective_id x
  have hpair : ∀ (a b : Fin 2), a ≠ b → latency a (x a) + p a < R →
      p a = x a * (latencyDeriv a (x a) + latencyDeriv b (x b)) := fun a b hab hlt => by
    rcases (h.latencyDeriv_nonneg b (hoe.2.1.1.1 b)).eq_or_lt with hb0 | hb_pos
    · rw [hoe.price_eq_mul_deriv_of_comp_deriv_zero h hzs hpos hab.symm hb0.symm, ← hb0, add_zero]
    · have hcomp_pos : ∀ r : Fin 2, id r ≠ id a → 0 < latencyDeriv r (x r) := fun r hr => by
        have hrb : r = b := by fin_cases a <;> fin_cases b <;> fin_cases r <;> simp_all
        exact hrb ▸ hb_pos
      have hmin := hoe.price_eq_min_markup h hzs hpos ⟨b, hab.symm⟩ hcomp_pos
      have hne_R : p a ≠ R - latency a (x a) := by linarith
      rcases min_cases (R - latency a (x a))
        (x a * latencyDeriv a (x a) +
          (∑ m with id m = id a, x m) / (∑ r with id r ≠ id a, (latencyDeriv r (x r))⁻¹)) with
        ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd (hmin.trans h1) hne_R
      · rw [h1] at hmin
        rw [hmin]
        fin_cases a <;> fin_cases b <;>
          simp_all [Finset.sum_filter, Fin.sum_univ_two, div_inv_eq_mul] <;> ring
  fin_cases i
  · exact hpair 0 1 (by decide) heff_lt
  · rw [add_comm]; exact hpair 1 0 (by decide) heff_lt

end PriceCharacterization

section FiveSixthsBound

/-!
### Shared weak-duality quadratic envelope and proof of Theorem 22.3 (`5 / 6`)
-/

/-- Per-link weak-duality quadratic upper bound on `m * y - y * latency i y` at reference point
`x ≥ 0` with `l := latency i x`, `d_i := latencyDeriv i x`:
* `0` when `d_i = 0` (which requires `m = 0` when `m ≤ l + x * d_i`), and
* `m * ((x * d_i - l) / d_i) + max 0 (m - (x * d_i - l)) ^ 2 / (4 * d_i)` when `0 < d_i`. -/
private noncomputable def linkSurplusEnvelope (m l t di : ℝ) : ℝ :=
  if di = 0 then 0 else m * ((t - l) / di) + max 0 (m - (t - l)) ^ 2 / (4 * di)

private theorem linkSurplusEnvelope_ge {Link : Type*} {latency latencyDeriv : Link → ℝ → ℝ}
    (h : SmoothConvexLatencies latency latencyDeriv) (i : Link) {x y m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm0 : 0 ≤ m)
    (hm_le : m ≤ latency i x + x * latencyDeriv i x) :
    m * y - y * latency i y ≤
      linkSurplusEnvelope m (latency i x) (x * latencyDeriv i x) (latencyDeriv i x) := by
  rcases (h.latencyDeriv_nonneg i hx).eq_or_lt with hdi0 | hdi_pos
  · have hdi_z : latencyDeriv i x = 0 := hdi0.symm
    have hl0 : latency i x = 0 := le_antisymm
      ((h.latency_le_mul_deriv i hx).trans (by rw [hdi_z, mul_zero])) (h.latency_nonneg i hx)
    have hm_zero : m = 0 :=
      le_antisymm (by rw [hl0, hdi_z, mul_zero, add_zero] at hm_le; exact hm_le) hm0
    simp only [linkSurplusEnvelope, hdi_z, ↓reduceIte, hm_zero, zero_mul, zero_sub]
    linarith [mul_nonneg hy (h.latency_nonneg i hy)]
  · simp only [linkSurplusEnvelope, hdi_pos.ne', ↓reduceIte]
    let l := latency i x
    let di := latencyDeriv i x
    let t := x * di
    let a : ℝ := (t - l) / di
    have hda : di * a = t - l := mul_div_cancel₀ (t - l) hdi_pos.ne'
    change m * y - y * latency i y ≤ m * a + max 0 (m - (t - l)) ^ 2 / (4 * di)
    rcases le_or_gt y a with hya | hay
    · have hyl : 0 ≤ y * latency i y := mul_nonneg hy (h.latency_nonneg i hy)
      have hmy : m * y ≤ m * a := mul_le_mul_of_nonneg_left hya hm0
      have hsq : 0 ≤ max 0 (m - (t - l)) ^ 2 / (4 * di) := by positivity
      linarith
    · let z : ℝ := y - a
      have hlat_ge : di * z ≤ latency i y := by
        have htan := h.add_deriv_mul_le i hx hy
        simp only [z, t] at hda ⊢; nlinarith
      have hy_lat : y * (di * z) ≤ y * latency i y := mul_le_mul_of_nonneg_left hlat_ge hy
      have hquad : m * y - y * (di * z) = m * a + ((m - (t - l)) * z - di * z ^ 2) := by
        have hy_eq : y = a + z := by simp [z]
        rw [hy_eq]; nlinarith [hda]
      have hsq : (m - (t - l)) * z - di * z ^ 2 ≤ max 0 (m - (t - l)) ^ 2 / (4 * di) := by
        have hstep1 : (m - (t - l)) * z ≤ max 0 (m - (t - l)) * z :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_pos.mpr hay).le
        rw [le_div_iff₀ (by positivity : 0 < 4 * di)]
        nlinarith [sq_nonneg (2 * di * z - max 0 (m - (t - l)))]
      linarith

/-- At `m = l + x * di` (`0 ≤ l`), `linkSurplusEnvelope` evaluates identically to `x ^ 2 * di`. -/
private theorem linkSurplusEnvelope_at_min {x l di : ℝ} (hl0 : 0 ≤ l) :
    linkSurplusEnvelope (l + x * di) l (x * di) di = x ^ 2 * di := by
  by_cases hdi : di = 0
  · simp [linkSurplusEnvelope, hdi]
  · simp only [linkSurplusEnvelope, hdi, ↓reduceIte]
    rw [show l + x * di - (x * di - l) = 2 * l by ring, max_eq_right (by linarith)]
    field_simp; ring

/-- The quadratic envelope dominates the reference-point value `m * x - x * l` for `0 ≤ l` and
`0 < di`. -/
private theorem self_le_linkSurplusEnvelope {x l di m : ℝ} (hl0 : 0 ≤ l) (hdi : 0 < di) :
    m * x - x * l ≤ linkSurplusEnvelope m l (x * di) di := by
  simp only [linkSurplusEnvelope, hdi.ne', ↓reduceIte]
  rcases le_or_gt m (x * di - l) with hm_le | hm_gt
  · rw [max_eq_left (by linarith)]
    have : 0 ≤ l * (x * di - m) / di := div_nonneg (mul_nonneg hl0 (by linarith)) hdi.le
    linarith [show m * ((x * di - l) / di) + 0 ^ 2 / (4 * di) - (m * x - x * l) =
      l * (x * di - m) / di by field_simp; ring]
  · rw [max_eq_right (by linarith)]
    have : 0 ≤ (m - x * di - l) ^ 2 / (4 * di) := div_nonneg (sq_nonneg _) (by positivity)
    linarith [show m * ((x * di - l) / di) + (m - (x * di - l)) ^ 2 / (4 * di) - (m * x - x * l) =
      (m - x * di - l) ^ 2 / (4 * di) by field_simp; ring]

private theorem linkSurplusEnvelope_at_min_five_sixths {x l di : ℝ} (_hx : 0 ≤ x) (hl0 : 0 ≤ l)
    (hdi : 0 ≤ di) :
    5 * linkSurplusEnvelope (l + x * di) l (x * di) di ≤
      6 * ((l + x * di) * x - x * l) := by
  rw [linkSurplusEnvelope_at_min hl0]
  nlinarith [mul_nonneg (sq_nonneg x) hdi]

/-- Key per-competitor polynomial inequality for **Theorem 22.3 (`5 / 6`)**: for every link with
`0 ≤ l ≤ t = x * d_q`, `0 < d_q`, `0 ≤ m ≤ l + t ≤ m + dU`, we have
`5 * linkSurplusEnvelope m l t d_q ≤ 6 * (m * x - x * l) + dU ^ 2 / d_q + dU * x`. -/
private theorem linkSurplusEnvelope_competitor_five_sixths {x l di m dU : ℝ}
    (hx : 0 ≤ x) (hl0 : 0 ≤ l) (hdi_pos : 0 < di) (hlt : l ≤ x * di)
    (hm0 : 0 ≤ m) (hmlt : m ≤ l + x * di) (hdU_ge : l + x * di - m ≤ dU) :
    5 * linkSurplusEnvelope m l (x * di) di ≤
      6 * (m * x - x * l) + dU ^ 2 / di + dU * x := by
  let t : ℝ := x * di
  let dU₀ : ℝ := l + t - m
  have hdU_sq : dU₀ ^ 2 / di ≤ dU ^ 2 / di :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hdU_ge 2) hdi_pos.le
  have hdU_x : dU₀ * x ≤ dU * x := mul_le_mul_of_nonneg_right hdU_ge hx
  suffices h0 : 5 * linkSurplusEnvelope m l t di ≤
      6 * (m * x - x * l) + dU₀ ^ 2 / di + dU₀ * x by linarith
  simp only [linkSurplusEnvelope, hdi_pos.ne', ↓reduceIte]
  rw [show x = t / di by simp only [t]; field_simp]
  rcases le_or_gt m (t - l) with hm_le | hm_gt
  · rw [max_eq_left (by linarith)]
    have hid : 6 * (m * (t / di) - t / di * l) + dU₀ ^ 2 / di + dU₀ * (t / di) -
        5 * (m * ((t - l) / di) + 0 ^ 2 / (4 * di)) =
        ((t - l - m) ^ 2 + (t - l) ^ 2 + l * (t - l + m)) / di := by
      simp only [dU₀]; field_simp; ring
    have h3 : 0 ≤ l * (t - l + m) := mul_nonneg hl0 (by linarith)
    have hnn : 0 ≤ ((t - l - m) ^ 2 + (t - l) ^ 2 + l * (t - l + m)) / di :=
      div_nonneg (by nlinarith [sq_nonneg (t - l - m), sq_nonneg (t - l)]) hdi_pos.le
    linarith
  · rw [max_eq_right (by linarith)]
    have hid : 6 * (m * (t / di) - t / di * l) + dU₀ ^ 2 / di + dU₀ * (t / di) -
        5 * (m * ((t - l) / di) + (m - (t - l)) ^ 2 / (4 * di)) =
        ((m + t - l) * (3 * t + l - m)) / (4 * di) := by
      simp only [dU₀]; field_simp; ring
    have hnn : 0 ≤ ((m + t - l) * (3 * t + l - m)) / (4 * di) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

private theorem socialSurplus_eq_add_mul_sum {Link : Type*} [Fintype Link] (R₁ R₂ : ℝ)
    (latency : Link → ℝ → ℝ) (z : Link → ℝ) :
    socialSurplus R₁ latency z = socialSurplus R₂ latency z + (R₁ - R₂) * ∑ k, z k := by
  simp only [socialSurplus, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Acemoglu–Ozdaglar `5 / 6` Oligopoly Efficiency Bound** ([Ozdaglar and Srikant, Theorem 22.3,
p. 584][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Theorem 5.2,
p. 20][AcemogluOzdaglar2007MOR]): for any multi-provider parallel-link network with smooth convex
latencies (`latency i 0 = 0`) and any pure-strategy Oligopoly Equilibrium `(p, x)` satisfying
`ZeroLatencySingleton`, `5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x` for every
feasible flow `y`. -/
theorem oligopoly_surplus_five_sixths {Link Provider : Type*} [Fintype Link] [DecidableEq Provider]
    {d R : ℝ} {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {owner : Link → Provider} {p x y : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hy : IsFeasiblePricedFlow d y) :
    5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x := by
  classical
  by_cases hne : Nonempty Link
  · have of_opt (hopt : IsSocialOptimum d R latency x) :
        5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x := by
      linarith [hopt.2 y hy, hoe.2.1.socialSurplus_nonneg hoe.1]
    by_cases hpos : ∃ i₀, 0 < p i₀ * x i₀
    · rcases hoe.2.1.1.2.lt_or_eq with hlt_d | hsum_d
      · exact of_opt (hoe.isSocialOptimum_of_sum_lt h hzs hlt_d)
      · have hall_pos := hoe.price_pos_and_flow_pos h hzs hpos
        let mc : Link → ℝ := fun k => latency k (x k) + x k * latencyDeriv k (x k)
        obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ mc Finset.univ_nonempty
        let m : ℝ := mc i₀
        let s₀ : Provider := owner i₀
        let cStar : ℝ := latency i₀ (x i₀) + p i₀
        have hcR : cStar ≤ R := hoe.2.1.2.2.1 i₀ (hall_pos i₀).2
        have hm0 : 0 ≤ m := add_nonneg (h.latency_nonneg i₀ (hoe.2.1.1.1 i₀))
          (mul_nonneg (hoe.2.1.1.1 i₀) (h.latencyDeriv_nonneg i₀ (hoe.2.1.1.1 i₀)))
        have heff_all : ∀ k, latency k (x k) + p k = cStar := fun k =>
          hoe.2.1.effectiveCost_eq_of_pos (hall_pos k).2 (hall_pos i₀).2
        have hmc_le_c : ∀ k, mc k ≤ cStar := fun k => by
          rw [← heff_all k]; linarith [hoe.mul_latencyDeriv_le_price h k]
        let dU : ℝ := cStar - m
        have hdU0 : 0 ≤ dU := sub_nonneg.mpr (hmc_le_c i₀)
        have hd_pos : 0 < d := hsum_d ▸ (hall_pos i₀).2.trans_le
          (Finset.single_le_sum (fun k _ => hoe.2.1.1.1 k) (Finset.mem_univ i₀))
        have hy_shift : socialSurplus R latency y ≤
            socialSurplus cStar latency y + (R - cStar) * d := by
          rw [socialSurplus_eq_add_mul_sum R cStar latency y]
          linarith [mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hcR)]
        have hx_shift : socialSurplus R latency x =
            socialSurplus cStar latency x + (R - cStar) * d := by
          rw [socialSurplus_eq_add_mul_sum R cStar latency x, hsum_d]
        suffices hc_bound : 5 * socialSurplus cStar latency y ≤
            6 * socialSurplus cStar latency x by
          linarith [mul_nonneg (sub_nonneg.mpr hcR) hd_pos.le]
        have hbound_of_opt (hopt_c : IsSocialOptimum d cStar latency x) :
            5 * socialSurplus cStar latency y ≤ 6 * socialSurplus cStar latency x := by
          have h0_feas : IsFeasiblePricedFlow d (0 : Link → ℝ) :=
            ⟨fun _ => le_rfl, by simp [hd_pos.le]⟩
          have h0_val : socialSurplus cStar latency (0 : Link → ℝ) = 0 := by simp [socialSurplus]
          linarith [hopt_c.2 y hy, hopt_c.2 0 h0_feas]
        by_cases hcomp_ne : ∃ q, owner q ≠ s₀
        · by_cases hcomp_z : ∃ q, owner q ≠ s₀ ∧ latencyDeriv q (x q) = 0
          · obtain ⟨q, hq_comp, hq_z⟩ := hcomp_z
            have hdU_zero : cStar = m := by
              simp only [cStar, m, mc,
                hoe.price_eq_mul_deriv_of_comp_deriv_zero h hzs hpos hq_comp hq_z]
            have hmc_eq : ∀ k, mc k = cStar := fun k =>
              le_antisymm (hmc_le_c k) (hdU_zero ▸ hi₀_min k (Finset.mem_univ k))
            exact hbound_of_opt (h.isSocialOptimum_iff_kkt.mpr
              ⟨hoe.2.1.1, 0, le_rfl, zero_mul _, fun k => by linarith [hmc_eq k],
                fun k _ => by linarith [hmc_eq k]⟩)
          · push Not at hcomp_z
            have hcomp_pos : ∀ q, owner q ≠ s₀ → 0 < latencyDeriv q (x q) := fun q hq =>
              lt_of_le_of_ne (h.latencyDeriv_nonneg q (hoe.2.1.1.1 q)) (Ne.symm (hcomp_z q hq))
            have hy_env : socialSurplus cStar latency y ≤
                dU * d + ∑ k, linkSurplusEnvelope m (latency k (x k))
                  (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) := by
              rw [socialSurplus_eq_add_mul_sum cStar m latency y]
              have h1 : dU * ∑ k, y k ≤ dU * d := mul_le_mul_of_nonneg_left hy.2 hdU0
              have h2 : socialSurplus m latency y ≤
                  ∑ k, linkSurplusEnvelope m (latency k (x k))
                    (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) :=
                Finset.sum_le_sum fun k _ => by
                  simpa only [sub_mul, mul_comm (latency k (y k))] using
                    linkSurplusEnvelope_ge h k (hoe.2.1.1.1 k) (hy.1 k) hm0
                      (hi₀_min k (Finset.mem_univ k))
              linarith
            have hx_decomp : socialSurplus cStar latency x =
                dU * d + socialSurplus m latency x := by
              rw [socialSurplus_eq_add_mul_sum cStar m latency x, hsum_d]; ring
            let ownSet : Finset Link := Finset.univ.filter fun k => owner k = s₀
            let compSet : Finset Link := Finset.univ.filter fun q => owner q ≠ s₀
            have hub_i₀ :=
              hoe.price_le_mul_deriv_add_markup h hzs hpos hsum_d hcomp_ne hcomp_pos
            have hSinv_pos :=
              (firmFlow_and_compInvDerivSum_pos hoe.2.1.1.1 (hall_pos i₀).2 hcomp_ne hcomp_pos).2
            have hdU_Xs : dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹ ≤ ∑ r ∈ ownSet, x r :=
              (le_div_iff₀ hSinv_pos).mp (by
                simp only [dU, cStar, m, mc, ownSet]
                linarith [hub_i₀])
            have hdU_d_ge : ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) ≤
                dU * d := by
              have hsum1 : dU * (dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹) =
                  ∑ q ∈ compSet, dU ^ 2 / latencyDeriv q (x q) := by
                rw [← mul_assoc, Finset.mul_sum]
                exact Finset.sum_congr rfl fun q _ => by ring
              have hd_split : d = (∑ r ∈ ownSet, x r) + ∑ q ∈ compSet, x q :=
                hsum_d ▸ (Finset.sum_filter_add_sum_filter_not Finset.univ _ x).symm
              rw [hd_split, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
              linarith [mul_le_mul_of_nonneg_left hdU_Xs hdU0]
            have hsum_bound : 5 * ∑ k, linkSurplusEnvelope m (latency k (x k))
                  (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) ≤
                6 * socialSurplus m latency x +
                  ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) := by
              simp only [socialSurplus, compSet, Finset.mul_sum, Finset.sum_filter,
                ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hk : owner k = s₀
              · simp only [hk, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, m, mc]
                rw [(hoe.marginalCost_eq_of_owner_eq h hzs hpos hk).symm]
                simpa only [sub_mul, mul_comm (latency k (x k))] using
                  linkSurplusEnvelope_at_min_five_sixths (hoe.2.1.1.1 k)
                    (h.latency_nonneg k (hoe.2.1.1.1 k)) (h.latencyDeriv_nonneg k (hoe.2.1.1.1 k))
              · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte]
                have h1 := linkSurplusEnvelope_competitor_five_sixths (dU := dU)
                  (hoe.2.1.1.1 k) (h.latency_nonneg k (hoe.2.1.1.1 k)) (hcomp_pos k hk)
                  (h.latency_le_mul_deriv k (hoe.2.1.1.1 k)) hm0
                  (hi₀_min k (Finset.mem_univ k)) (by linarith [hmc_le_c k])
                linarith [show (m - latency k (x k)) * x k =
                  m * x k - x k * latency k (x k) by ring]
            linarith
        · push Not at hcomp_ne
          have hmc_eq : ∀ k, mc k = m := fun k =>
            hoe.marginalCost_eq_of_owner_eq h hzs hpos (hcomp_ne k)
          exact hbound_of_opt (h.isSocialOptimum_iff_kkt.mpr
            ⟨hoe.2.1.1, dU, hdU0, by rw [hsum_d, sub_self, mul_zero],
              fun k => by linarith [hmc_eq k], fun k _ => by linarith [hmc_eq k]⟩)
    · push Not at hpos
      exact of_opt (hoe.isSocialOptimum_of_forall_mul_eq_zero h fun i =>
        le_antisymm (hpos i) (mul_nonneg (hoe.1 i) (hoe.2.1.1.1 i)))
  · rw [not_nonempty_iff] at hne
    simp [socialSurplus]

/-- Single-link-per-provider corollary of **Theorem 22.3** (requiring no `ZeroLatencySingleton`
hypothesis when `Function.Injective owner`). -/
theorem oligopoly_surplus_five_sixths_of_injective {Link Provider : Type*} [Fintype Link]
    [DecidableEq Provider] {d R : ℝ} {latency latencyDeriv : Link → ℝ → ℝ}
    (h : SmoothConvexLatencies latency latencyDeriv) {owner : Link → Provider}
    (hinj : Function.Injective owner) {p x y : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x) (hy : IsFeasiblePricedFlow d y) :
    5 * socialSurplus R latency y ≤ 6 * socialSurplus R latency x :=
  oligopoly_surplus_five_sixths h hoe (zeroLatencySingleton_of_injective hinj x) hy

/-- Ratio form of **Theorem 22.3** ([Ozdaglar and Srikant, Eq. (22.28) and Theorem 22.3,
pp. 583–584][OzdaglarSrikant2007]): `5 / 6 ≤ S(x) / S(xS)` whenever `0 < S(xS)`. -/
theorem oligopoly_efficiency_ge_five_sixths {Link Provider : Type*} [Fintype Link]
    [DecidableEq Provider] {d R : ℝ} {latency latencyDeriv : Link → ℝ → ℝ}
    (h : SmoothConvexLatencies latency latencyDeriv) {owner : Link → Provider} {p x xS : Link → ℝ}
    (hoe : IsOligopolyEquilibrium d R latency owner p x)
    (hzs : ZeroLatencySingleton latency owner x)
    (hopt : IsSocialOptimum d R latency xS) (hpos : 0 < socialSurplus R latency xS) :
    (5 : ℝ) / 6 ≤ socialSurplus R latency x / socialSurplus R latency xS := by
  rw [div_le_div_iff₀ (by positivity) hpos]
  linarith [oligopoly_surplus_five_sixths h hoe hzs hopt.1]

end FiveSixthsBound

section OligopolyTightnessFamily

/-!
### Exact `5 / 6` witness on `I = n + 2` links ([OzdaglarSrikant2007], Example 22.2, p. 584)
-/

private theorem sum_fin_succ_ite {n : ℕ} (a b : ℝ) :
    ∑ i : Fin (n + 2), (if i = 0 then a else b) = a + ((n : ℝ) + 1) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2))), ite_eq_left rfl,
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Latency functions of **Example 22.2** on `Fin (n + 2)` links: `0` on link `0` and
`(3 / 2) * (n + 1) * u` on links `i ≠ 0` ([Ozdaglar and Srikant, Example 22.2,
p. 584][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Example 5.2,
p. 18][AcemogluOzdaglar2007MOR]). -/
@[expose] noncomputable def oligopolyTightnessLatency (n : ℕ) (i : Fin (n + 2)) (u : ℝ) : ℝ :=
  if i = 0 then 0 else (3 / 2) * ((n : ℝ) + 1) * u

/-- Latency derivatives of `oligopolyTightnessLatency`. -/
@[expose] noncomputable def oligopolyTightnessLatencyDeriv (n : ℕ) (i : Fin (n + 2))
    (_ : ℝ) : ℝ :=
  if i = 0 then 0 else (3 / 2) * ((n : ℝ) + 1)

/-- Equilibrium prices `(1, 1 / 2, ..., 1 / 2)` of **Example 22.2**. -/
@[expose] noncomputable def oligopolyTightnessPrice (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then 1 else 1 / 2

/-- Equilibrium flows `(2 / 3, 1 / (3 * (n + 1)), ..., 1 / (3 * (n + 1)))` of **Example 22.2**. -/
@[expose] noncomputable def oligopolyTightnessFlow (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then 2 / 3 else 1 / (3 * ((n : ℝ) + 1))

/-- Socially optimal flow `(1, 0, ..., 0)` of **Example 22.2**. -/
@[expose] def oligopolyTightnessOptFlow (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then 1 else 0

theorem oligopolyTightness_smoothConvex (n : ℕ) :
    SmoothConvexLatencies (oligopolyTightnessLatency n) (oligopolyTightnessLatencyDeriv n) where
  zero_at_zero i := by simp [oligopolyTightnessLatency]
  monotoneOn i a _ b _ hab := by
    by_cases hi : i = 0
    · simp [oligopolyTightnessLatency, hi]
    · simp only [oligopolyTightnessLatency, hi, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left hab (by positivity)
  convexOn i := by
    refine ⟨convex_Ici 0, fun a _ b _ w₁ w₂ _ _ _ => ?_⟩
    by_cases hi : i = 0
    · simp [oligopolyTightnessLatency, hi]
    · simp only [oligopolyTightnessLatency, hi, ↓reduceIte, smul_eq_mul]; linarith
  hasDerivAt i x _ := by
    by_cases hi : i = 0
    · subst hi
      rw [show oligopolyTightnessLatency n 0 = fun _ => 0 from
        funext fun u => by simp [oligopolyTightnessLatency]]
      simpa only [oligopolyTightnessLatencyDeriv, ↓reduceIte] using hasDerivAt_const x (0 : ℝ)
    · rw [show oligopolyTightnessLatency n i = fun u => (3 / 2) * ((n : ℝ) + 1) * u from
        funext fun u => by simp [oligopolyTightnessLatency, hi]]
      simp only [oligopolyTightnessLatencyDeriv, hi, ↓reduceIte]
      convert (hasDerivAt_id' x).const_mul ((3 / 2) * ((n : ℝ) + 1)) using 1; ring

/-- `(oligopolyTightnessPrice n, oligopolyTightnessFlow n)` is a pure-strategy Oligopoly Equilibrium
on `Fin (n + 2)` under single-link ownership `id` ([Ozdaglar and Srikant, Example 22.2,
p. 584][OzdaglarSrikant2007]). -/
theorem oligopolyTightness_isOligopolyEquilibrium (n : ℕ) :
    IsOligopolyEquilibrium 1 1 (oligopolyTightnessLatency n) id
      (oligopolyTightnessPrice n) (oligopolyTightnessFlow n) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : ∑ i : Fin (n + 2), oligopolyTightnessFlow n i = 1 := by
    simp only [oligopolyTightnessFlow, sum_fin_succ_ite]; field_simp; ring
  have heff_one : ∀ i : Fin (n + 2),
      oligopolyTightnessLatency n i (oligopolyTightnessFlow n i) +
        oligopolyTightnessPrice n i = 1 := fun i => by
    by_cases hi : i = 0
    · simp [oligopolyTightnessLatency, oligopolyTightnessPrice, hi]
    · simp only [oligopolyTightnessLatency, oligopolyTightnessFlow, oligopolyTightnessPrice, hi,
        ↓reduceIte]; field_simp; ring
  refine ⟨fun i => by
      by_cases hi : i = 0 <;> simp only [oligopolyTightnessPrice, hi, ↓reduceIte] <;> positivity,
    isPricedWardrop_of_effectiveCost_eq ⟨fun i => by
      by_cases hi : i = 0 <;> simp only [oligopolyTightnessFlow, hi, ↓reduceIte] <;> positivity,
      hsum.le⟩ heff_one le_rfl fun _ => hsum,
    fun s p' x' hp'0 hp'comp hw' => ?_⟩
  simp only [providerProfit, id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_singleton]
  by_cases hs : s = 0
  · subst hs
    simp only [oligopolyTightnessPrice, oligopolyTightnessFlow, ↓reduceIte, one_mul]
    rcases (hw'.1.1 0).eq_or_lt with hx0_z | hx0_pos
    · rw [← hx0_z, mul_zero]; positivity
    have hp'0_le_one : p' 0 ≤ 1 := by
      simpa only [oligopolyTightnessLatency, ↓reduceIte, zero_add] using hw'.2.2.1 0 hx0_pos
    rcases le_or_gt (p' 0) (1 / 2) with hp_le | hp_gt
    · have hx0_le : x' 0 ≤ 1 :=
        (Finset.single_le_sum (fun k _ => hw'.1.1 k) (Finset.mem_univ 0)).trans hw'.1.2
      nlinarith [hp'0 0, hw'.1.1 0]
    · have hj_lb : ∀ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0,
          (2 / (3 * ((n : ℝ) + 1))) * (p' 0 - 1 / 2) ≤ x' j := fun j hj => by
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hward := hw'.2.1 0 j hx0_pos
        have hpj : p' j = 1 / 2 := by rw [hp'comp j hj0]; simp [oligopolyTightnessPrice, hj0]
        simp only [oligopolyTightnessLatency, ↓reduceIte, hj0, hpj, zero_add] at hward
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have hsum_er : (2 / 3) * (p' 0 - 1 / 2) ≤
          ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, x' j := by
        have h1 := Finset.sum_le_sum hj_lb
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        have hl : ((n + 2 - 1 : ℕ) : ℝ) * ((2 / (3 * ((n : ℝ) + 1))) * (p' 0 - 1 / 2)) =
            (2 / 3) * (p' 0 - 1 / 2) := by push_cast; field_simp
        linarith
      have htot_le : x' 0 + ∑ j ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, x' j ≤ 1 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).trans_le hw'.1.2
      linarith [mul_le_mul_of_nonneg_left (by linarith : x' 0 ≤ 4 / 3 - 2 / 3 * p' 0) (hp'0 0),
        sq_nonneg (p' 0 - 1)]
  · rw [show oligopolyTightnessPrice n s * oligopolyTightnessFlow n s = 1 / (6 * ((n : ℝ) + 1)) by
      simp only [oligopolyTightnessPrice, oligopolyTightnessFlow, hs, ↓reduceIte]; field_simp; ring]
    rcases (hw'.1.1 s).eq_or_lt with hxs_z | hxs_pos
    · rw [← hxs_z, mul_zero]; positivity
    have hward_s0 := hw'.2.1 s 0 hxs_pos
    have hp'0_eq : p' 0 = 1 := by rw [hp'comp 0 (Ne.symm hs)]; simp [oligopolyTightnessPrice]
    simp only [oligopolyTightnessLatency, hs, ↓reduceIte, hp'0_eq, zero_add] at hward_s0
    have hxs_ub : x' s ≤ (1 - p' s) * (2 / (3 * ((n : ℝ) + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    have hquad : p' s * ((1 - p' s) * (2 / (3 * ((n : ℝ) + 1)))) =
        1 / (6 * ((n : ℝ) + 1)) - (p' s - 1 / 2) ^ 2 * (2 / (3 * ((n : ℝ) + 1))) := by
      field_simp; ring
    linarith [mul_le_mul_of_nonneg_left hxs_ub (hp'0 s),
      mul_nonneg (sq_nonneg (p' s - 1 / 2)) (by positivity : (0 : ℝ) ≤ 2 / (3 * ((n : ℝ) + 1)))]

/-- `oligopolyTightnessOptFlow n` (`(1, 0, ..., 0)`) is a social optimum with social surplus `1`. -/
theorem oligopolyTightness_isSocialOptimum (n : ℕ) :
    IsSocialOptimum 1 1 (oligopolyTightnessLatency n) (oligopolyTightnessOptFlow n) ∧
      socialSurplus 1 (oligopolyTightnessLatency n) (oligopolyTightnessOptFlow n) = 1 := by
  have hval : socialSurplus 1 (oligopolyTightnessLatency n) (oligopolyTightnessOptFlow n) = 1 := by
    have hterm : ∀ i : Fin (n + 2),
        (1 - oligopolyTightnessLatency n i (oligopolyTightnessOptFlow n i)) *
          oligopolyTightnessOptFlow n i = if i = 0 then 1 else 0 := fun i => by
      by_cases hi : i = 0 <;> simp [oligopolyTightnessLatency, oligopolyTightnessOptFlow, hi]
    simp only [socialSurplus, hterm, sum_fin_succ_ite]; ring
  refine ⟨⟨⟨fun i => by by_cases hi : i = 0 <;> simp [oligopolyTightnessOptFlow, hi],
    by simp only [oligopolyTightnessOptFlow, sum_fin_succ_ite]; norm_num⟩, fun y hy => ?_⟩, hval⟩
  rw [hval]
  exact (Finset.sum_le_sum fun i _ => by
    nlinarith [(oligopolyTightness_smoothConvex n).latency_nonneg i (hy.1 i), hy.1 i]).trans hy.2

/-- Exact social surplus `5 / 6` at the Oligopoly Equilibrium of **Example 22.2** for every `n : ℕ`
([Ozdaglar and Srikant, Example 22.2, p. 584][OzdaglarSrikant2007]). -/
theorem oligopolyTightness_surplus_eq_five_sixths (n : ℕ) :
    socialSurplus 1 (oligopolyTightnessLatency n) (oligopolyTightnessFlow n) =
      (5 / 6) * socialSurplus 1 (oligopolyTightnessLatency n) (oligopolyTightnessOptFlow n) := by
  rw [(oligopolyTightness_isSocialOptimum n).2, mul_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ i : Fin (n + 2),
      (1 - oligopolyTightnessLatency n i (oligopolyTightnessFlow n i)) *
        oligopolyTightnessFlow n i = if i = 0 then 2 / 3 else 1 / (6 * ((n : ℝ) + 1)) := fun i => by
    by_cases hi : i = 0
    · simp [oligopolyTightnessLatency, oligopolyTightnessFlow, hi]
    · simp only [oligopolyTightnessLatency, oligopolyTightnessFlow, hi, ↓reduceIte]
      field_simp; ring
  simp only [socialSurplus, hterm, sum_fin_succ_ite]
  field_simp; ring

end OligopolyTightnessFamily

section ElasticTraffic

/-!
### Elastic traffic with concave marginal utility ([OzdaglarSrikant2007], Section 22.2.6, p. 585)
-/

/-- Regularity bundle for elastic aggregate user utility `u` with concave marginal utility `uDeriv`
and second derivative `uSecondDeriv` on `[0, ∞)` ([Ozdaglar and Srikant, Section 22.2.6,
pp. 584–585][OzdaglarSrikant2007]). Note that global monotonicity `uDeriv ≥ 0` on all of `[0, ∞)` is
intentionally not required, because a nonconstant concave nonincreasing function on `[0, ∞)`
(such as linear inverse demand `u'(X) = 1 - X`) eventually becomes negative for large `X`; at any
active Wardrop flow, `uDeriv (∑ i, x i) ≥ 0` holds automatically from nonnegative latencies and
prices. -/
structure SmoothConcaveMarginalUtility (u uDeriv uSecondDeriv : ℝ → ℝ) : Prop where
  zero_at_zero : u 0 = 0
  concaveOn : ConcaveOn ℝ (Set.Ici 0) u
  concaveOn_deriv : ConcaveOn ℝ (Set.Ici 0) uDeriv
  hasDerivAt : ∀ x, 0 ≤ x → HasDerivAt u (uDeriv x) x
  hasSecondDerivAt : ∀ x, 0 ≤ x → HasDerivAt uDeriv (uSecondDeriv x) x

/-- Priced **Wardrop equilibrium with elastic traffic** ([Ozdaglar and Srikant, Section 22.2.6,
p. 585][OzdaglarSrikant2007]): link flows are nonnegative, active links satisfy
`latency i (x i) + p i = uDeriv (∑ j, x j)`, and all links satisfy
`uDeriv (∑ j, x j) ≤ latency i (x i) + p i`. -/
@[expose] def IsElasticPricedWardrop {Link : Type*} [Fintype Link] (uDeriv : ℝ → ℝ)
    (latency : Link → ℝ → ℝ) (p x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    (∀ i, 0 < x i → latency i (x i) + p i = uDeriv (∑ j, x j)) ∧
    (∀ i, uDeriv (∑ j, x j) ≤ latency i (x i) + p i)

/-- **Elastic social surplus** `u (∑ i, x i) - ∑ i, latency i (x i) * x i` ([Ozdaglar and Srikant,
Section 22.2.6, p. 585][OzdaglarSrikant2007]). -/
@[expose] def elasticSocialSurplus {Link : Type*} [Fintype Link] (u : ℝ → ℝ)
    (latency : Link → ℝ → ℝ) (x : Link → ℝ) : ℝ :=
  u (∑ i, x i) - ∑ i, latency i (x i) * x i

/-- A nonnegative link flow `xS` is an **elastic social optimum** if it maximizes
`elasticSocialSurplus u latency` over all nonnegative flows `y ≥ 0`. -/
@[expose] def IsElasticSocialOptimum {Link : Type*} [Fintype Link] (u : ℝ → ℝ)
    (latency : Link → ℝ → ℝ) (xS : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ xS i) ∧
    ∀ y : Link → ℝ, (∀ i, 0 ≤ y i) →
      elasticSocialSurplus u latency y ≤ elasticSocialSurplus u latency xS

/-- Pure-strategy **Oligopoly Equilibrium with elastic traffic** on parallel links where each link
is owned by an independent profit-maximizing provider ([Ozdaglar and Srikant, Section 22.2.6,
Theorem 22.4, p. 585][OzdaglarSrikant2007]; [Ozdaglar2008]). -/
@[expose] def IsElasticOligopolyEquilibrium {Link : Type*} [Fintype Link] [DecidableEq Link]
    (uDeriv : ℝ → ℝ) (latency : Link → ℝ → ℝ) (p x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧
    IsElasticPricedWardrop uDeriv latency p x ∧
    ∀ i p' x', 0 ≤ p' →
      IsElasticPricedWardrop uDeriv latency (Function.update p i p') x' →
      p' * x' i ≤ p i * x i

namespace SmoothConcaveMarginalUtility

variable {u uDeriv uSecondDeriv : ℝ → ℝ}

theorem continuousOn (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) :
    ContinuousOn u (Set.Ici 0) :=
  fun x hx => (hu.hasDerivAt x hx).continuousAt.continuousWithinAt

theorem continuousOn_deriv (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) :
    ContinuousOn uDeriv (Set.Ici 0) :=
  fun x hx => (hu.hasSecondDerivAt x hx).continuousAt.continuousWithinAt

private theorem concaveOn_le_add_deriv_mul {f f' : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f y ≤ f x + f' x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hc.neg.le_slope_of_hasDerivAt hx hy hxy (hd x hx).neg
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hslope
    simp only [Pi.neg_apply] at hslope; linarith
  · simp
  · have hslope := hc.neg.slope_le_of_hasDerivAt hy hx hyx (hd x hx).neg
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hslope
    simp only [Pi.neg_apply] at hslope; linarith

/-- First-order concavity upper bound `u y ≤ u x + uDeriv x * (y - x)` on `[0, ∞)`. -/
theorem le_add_deriv_mul (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u y ≤ u x + uDeriv x * (y - x) :=
  concaveOn_le_add_deriv_mul hu.concaveOn hu.hasDerivAt hx hy

/-- First-order concavity upper bound `uDeriv y ≤ uDeriv x + uSecondDeriv x * (y - x)` on
`[0, ∞)`. -/
theorem deriv_le_add_secondDeriv_mul (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    uDeriv y ≤ uDeriv x + uSecondDeriv x * (y - x) :=
  concaveOn_le_add_deriv_mul hu.concaveOn_deriv hu.hasSecondDerivAt hx hy

theorem antitoneOn_deriv (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) :
    AntitoneOn uDeriv (Set.Ici 0) := fun a ha b hb hab => hab.eq_or_lt.elim (fun h => h ▸ le_rfl)
  fun hlt => by
    have h1 := hu.le_add_deriv_mul ha hb
    have h2 := hu.le_add_deriv_mul hb ha
    linarith [nonpos_of_mul_nonpos_left (show (uDeriv b - uDeriv a) * (b - a) ≤ 0 by linarith)
      (sub_pos.mpr hlt)]

private theorem deriv_le (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : uDeriv b ≤ uDeriv a :=
  hu.antitoneOn_deriv ha (ha.trans hab) hab

theorem secondDeriv_nonpos (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x : ℝ}
    (hx : 0 ≤ x) : uSecondDeriv x ≤ 0 := by
  have hd : HasDerivAt (fun t => -uDeriv (x + t)) (-uSecondDeriv x) 0 :=
    (HasDerivAt.comp_const_add x 0 (by simpa using hu.hasSecondDerivAt x hx)).neg
  have h0 : 0 ≤ -uSecondDeriv x := nonneg_of_hasDerivAt_of_forall_pos one_pos hd fun t ht0 _ => by
    simpa only [add_zero, neg_le_neg_iff] using hu.deriv_le hx (by linarith)
  linarith

theorem sub_mul_deriv_nonneg (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ u x - uDeriv x * x := by
  have h0 := hu.le_add_deriv_mul hx le_rfl
  rw [hu.zero_at_zero] at h0
  linarith

/-- Second-order concavity upper bound on `u y` via `ConcaveOn` of `u` and `uDeriv`: for `0 ≤ x`
and `0 ≤ y`,
`u y ≤ (u x - uDeriv x * x) + uDeriv x * y + (uSecondDeriv x / 2) * max 0 (y - x) ^ 2`. -/
theorem le_quadratic_upper (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u y ≤ (u x - uDeriv x * x) + uDeriv x * y + (uSecondDeriv x / 2) * max 0 (y - x) ^ 2 := by
  rcases le_or_gt y x with hyx | hxy
  · rw [max_eq_left (by linarith)]; linarith [hu.le_add_deriv_mul hx hy]
  · rw [max_eq_right (by linarith)]
    have hint_u : IntervalIntegrable uDeriv MeasureTheory.volume x y :=
      (hu.continuousOn_deriv.mono fun t ht => by
        rw [Set.uIcc_of_le hxy.le] at ht; exact hx.trans ht.1).intervalIntegrable
    have hftc_u : ∫ t in x..y, uDeriv t = u y - u x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le hxy.le] at ht; exact hu.hasDerivAt t (hx.trans ht.1)) hint_u
    have hint_lin : IntervalIntegrable (fun t => uSecondDeriv x * (t - x))
        MeasureTheory.volume x y :=
      (continuous_const.mul (continuous_id'.sub continuous_const)).intervalIntegrable x y
    have hmono := intervalIntegral.integral_mono_on hxy.le hint_u
      (intervalIntegrable_const.add hint_lin) fun t ht =>
      hu.deriv_le_add_secondDeriv_mul hx (hx.trans ht.1)
    rw [hftc_u, intervalIntegral.integral_add intervalIntegrable_const hint_lin,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable x y)
        intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id] at hmono
    simp only [smul_eq_mul] at hmono
    linarith

/-- Envelope upper bound on `u y - m * y` when `m ≤ uDeriv x` and `U₂ = -uSecondDeriv x > 0`. -/
theorem le_envelope_upper (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x y m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm_le : m ≤ uDeriv x) (hU2_pos : 0 < -uSecondDeriv x) :
    u y - m * y ≤ (u x - uDeriv x * x) + (uDeriv x - m) * x +
      (uDeriv x - m) ^ 2 / (2 * (-uSecondDeriv x)) := by
  have hquad := hu.le_quadratic_upper hx hy
  rcases le_or_gt y x with hyx | hxy
  · rw [max_eq_left (by linarith)] at hquad
    have h1 : (uDeriv x - m) * (y - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (uDeriv x - m) ^ 2 / (2 * (-uSecondDeriv x)) := by positivity
    linarith
  · rw [max_eq_right (by linarith)] at hquad
    have hsq : (uDeriv x - m) * (y - x) + (uSecondDeriv x / 2) * (y - x) ^ 2 ≤
        (uDeriv x - m) ^ 2 / (2 * (-uSecondDeriv x)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (-uSecondDeriv x * (y - x) - (uDeriv x - m))]
    linarith

end SmoothConcaveMarginalUtility

/-- Elastic social surplus is nonnegative at any elastic priced Wardrop equilibrium with
nonnegative prices. -/
theorem IsElasticPricedWardrop.socialSurplus_nonneg {Link : Type*} [Fintype Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
    (hw : IsElasticPricedWardrop uDeriv latency p x) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ elasticSocialSurplus u latency x := by
  have hX0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hw.1 i
  have hdu := hu.sub_mul_deriv_nonneg hX0
  have hid : uDeriv (∑ i, x i) * (∑ i, x i) - ∑ i, latency i (x i) * x i = ∑ i, p i * x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => (hw.1 i).eq_or_lt.elim (fun h0 => by simp [← h0])
      fun hi => by nlinarith [hw.2.1 i hi]
  have hrev : 0 ≤ ∑ i, p i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hw.1 i)
  simp only [elasticSocialSurplus]; linarith

/-- First-order KKT sufficiency for an elastic social optimum: if `x ≥ 0` satisfies
`uDeriv (∑ j, x j) ≤ latency i (x i) + x i * latencyDeriv i (x i)` on all links with equality on
active links (`0 < x i`), then `x` maximizes `elasticSocialSurplus u latency`. -/
theorem isElasticSocialOptimum_of_kkt {Link : Type*} [Fintype Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {x : Link → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hle : ∀ i, uDeriv (∑ j, x j) ≤ latency i (x i) + x i * latencyDeriv i (x i))
    (heq : ∀ i, 0 < x i → latency i (x i) + x i * latencyDeriv i (x i) = uDeriv (∑ j, x j)) :
    IsElasticSocialOptimum u latency x := by
  refine ⟨hx0, fun y hy0 => ?_⟩
  let X : ℝ := ∑ i, x i
  have hu_ub : u (∑ i, y i) ≤ u X + ∑ i, uDeriv X * (y i - x i) := by
    have h1 := hu.le_add_deriv_mul (x := X) (y := ∑ i, y i) (Finset.sum_nonneg fun i _ => hx0 i)
      (Finset.sum_nonneg fun i _ => hy0 i)
    rwa [← Finset.sum_sub_distrib, Finset.mul_sum] at h1
  have hl_lb : ∑ i, (latency i (x i) * x i +
        (latency i (x i) + x i * latencyDeriv i (x i)) * (y i - x i)) ≤
      ∑ i, latency i (y i) * y i :=
    Finset.sum_le_sum fun i _ => by
      nlinarith [mul_le_mul_of_nonneg_right (hl.add_deriv_mul_le i (hx0 i) (hy0 i)) (hy0 i),
        mul_nonneg (hl.latencyDeriv_nonneg i (hx0 i)) (sq_nonneg (y i - x i))]
  have hsum_nonpos : ∑ i, (uDeriv X - latency i (x i) - x i * latencyDeriv i (x i)) *
      (y i - x i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => (hx0 i).eq_or_lt.elim
      (fun h0 => by
        have hi_le := hle i
        rw [← h0] at hi_le ⊢
        rw [sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy0 i))
      fun hi => by rw [show uDeriv X - latency i (x i) - x i * latencyDeriv i (x i) = 0 by
        linarith [heq i hi], zero_mul]
  have hsplit : ∑ i, (uDeriv X - latency i (x i) - x i * latencyDeriv i (x i)) * (y i - x i) =
      (∑ i, uDeriv X * (y i - x i)) -
        ∑ i, (latency i (x i) + x i * latencyDeriv i (x i)) * (y i - x i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_add_distrib] at hl_lb
  simp only [elasticSocialSurplus]; linarith

/-- **Existence of an elastic priced Wardrop equilibrium** at any nonnegative price vector `p'`
whenever an elastic social optimum exists. -/
theorem exists_isElasticPricedWardrop_of_socialOptimum {Link : Type*} [Fintype Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {xS : Link → ℝ} (hopt : IsElasticSocialOptimum u latency xS)
    (p' : Link → ℝ) (hp'0 : ∀ i, 0 ≤ p' i) :
    ∃ x', IsElasticPricedWardrop uDeriv latency p' x' := by
  classical
  by_cases hne : Nonempty Link
  · rcases le_or_gt (uDeriv 0) 0 with hu0_le | hu0_pos
    · refine ⟨0, fun _ => le_rfl, fun _ h => (lt_irrefl 0 h).elim, fun i => ?_⟩
      simp only [Pi.zero_apply, Finset.sum_const_zero, hl.zero_at_zero i, zero_add]
      exact hu0_le.trans (hp'0 i)
    -- Coercivity from hopt: for every link i, ∃ b > 0 with uDeriv b ≤ latency i b.
    have hex_b : ∀ i : Link, ∃ b : ℝ, 0 < b ∧ uDeriv b ≤ latency i b := fun i => by
      by_cases hlat_pos : ∃ t₁ : ℝ, 0 < t₁ ∧ 0 < latency i t₁
      · obtain ⟨t₁, ht₁, hlt₁⟩ := hlat_pos
        have hd₁ : 0 < latencyDeriv i t₁ := (hl.deriv_pos_of_latency_pos i ht₁.le hlt₁).2
        let b : ℝ := t₁ + uDeriv 0 / latencyDeriv i t₁
        have hb_pos : 0 < b := by positivity
        have htan := hl.add_deriv_mul_le i ht₁.le hb_pos.le
        have hmul : latencyDeriv i t₁ * (b - t₁) = uDeriv 0 := by simp only [b]; field_simp; ring
        exact ⟨b, hb_pos, by linarith [hu.deriv_le le_rfl hb_pos.le]⟩
      · push Not at hlat_pos
        have hlat_z : ∀ t, 0 ≤ t → latency i t = 0 := fun t ht =>
          ht.eq_or_lt.elim (fun h0 => h0 ▸ hl.zero_at_zero i)
            fun ht_pos => le_antisymm (hlat_pos t ht_pos) (hl.latency_nonneg i ht)
        by_cases hdec : ∃ c : ℝ, 0 < c ∧ uDeriv c < uDeriv 0
        · obtain ⟨c, hc_pos, huc_lt⟩ := hdec
          have hd2 : 0 < -uSecondDeriv c := by
            nlinarith [hu.deriv_le_add_secondDeriv_mul hc_pos.le le_rfl]
          let b : ℝ := c + uDeriv 0 / (-uSecondDeriv c)
          have hb_pos : 0 < b := by positivity
          have htan := hu.deriv_le_add_secondDeriv_mul hc_pos.le hb_pos.le
          have hmul : uSecondDeriv c * (b - c) = -uDeriv 0 := by
            have hne : uSecondDeriv c ≠ 0 := by linarith
            simp only [b]; field_simp; ring
          exact ⟨b, hb_pos, by rw [hlat_z b hb_pos.le]; linarith⟩
        · exfalso
          push Not at hdec
          let M : ℝ := elasticSocialSurplus u latency xS
          let b : ℝ := (max 0 M + 1) / uDeriv 0
          have hb_pos : 0 < b := div_pos (by positivity) hu0_pos
          have hud_eq : uDeriv b = uDeriv 0 :=
            le_antisymm (hu.deriv_le le_rfl hb_pos.le) (hdec b hb_pos)
          have hu_le_M : u b ≤ M := by
            let y : Link → ℝ := Function.update 0 i b
            have hy0 : ∀ k, 0 ≤ y k := fun k => by by_cases hki : k = i <;> simp [y, hki, hb_pos.le]
            have hsum_y : ∑ k, y k = b := by simp [y, Finset.sum_update_of_mem]
            have hlat_y : ∑ k, latency k (y k) * y k = 0 := Finset.sum_eq_zero fun k _ => by
              by_cases hki : k = i <;> simp [y, hki, hlat_z b hb_pos.le]
            simpa only [M, elasticSocialSurplus, hsum_y, hlat_y, sub_zero] using hopt.2 y hy0
          have hsub := hu.sub_mul_deriv_nonneg hb_pos.le
          rw [hud_eq, mul_div_cancel₀ _ hu0_pos.ne'] at hsub
          linarith [le_max_right 0 M]
    choose b hb using hex_b
    let B : ℝ := (∑ k, b k) + 1
    have hB_pos : 0 < B :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => (hb k).1.le) one_pos
    let effExt : Link → ℝ → ℝ := fun k t => latency k (max 0 t) + p' k
    have heff_cont : ∀ k, Continuous (effExt k) := fun k =>
      ((hl.continuousOn k).comp_continuous (continuous_const.max continuous_id)
        fun s => le_max_left 0 s).add continuous_const
    let termPot : Link → ℝ → ℝ := fun k w => ∫ t in (0 : ℝ)..w, effExt k t
    have hterm_deriv : ∀ k w, HasDerivAt (termPot k) (effExt k w) w := fun k w =>
      intervalIntegral.integral_hasDerivAt_right ((heff_cont k).intervalIntegrable 0 w)
        ((heff_cont k).stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
        (heff_cont k).continuousAt
    let uDerivExt : ℝ → ℝ := fun s => uDeriv (max 0 s)
    have hud_cont : Continuous uDerivExt :=
      hu.continuousOn_deriv.comp_continuous (continuous_const.max continuous_id)
        fun s => le_max_left 0 s
    let uPot : ℝ → ℝ := fun w => ∫ t in (0 : ℝ)..w, uDerivExt t
    have huPot_deriv : ∀ w, HasDerivAt uPot (uDerivExt w) w := fun w =>
      intervalIntegral.integral_hasDerivAt_right (hud_cont.intervalIntegrable 0 w)
        (hud_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w)) hud_cont.continuousAt
    let pot : (Link → ℝ) → ℝ := fun y => (∑ k, termPot k (y k)) - uPot (∑ k, y k)
    have hpot_cont : Continuous pot :=
      (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_iff_continuousAt.mpr fun w => (hterm_deriv k w).continuousAt).comp
          (continuous_apply k)).sub
      ((continuous_iff_continuousAt.mpr fun w => (huPot_deriv w).continuousAt).comp
        (continuous_finsetSum Finset.univ fun k _ => continuous_apply k))
    obtain ⟨x', hx'Feas, hx'min⟩ := (isCompact_feasiblePricedFlows (d := B)).exists_isMinOn
      ⟨0, fun _ => le_rfl, by simp [hB_pos.le]⟩ hpot_cont.continuousOn
    let X : ℝ := ∑ k, x' k
    have heff : ∀ k, effExt k (x' k) = latency k (x' k) + p' k := fun k => by
      simp [effExt, max_eq_right (hx'Feas.1 k)]
    have hud_X : uDerivExt X = uDeriv X := by
      simp [uDerivExt, max_eq_right (show 0 ≤ X from Finset.sum_nonneg fun k _ => hx'Feas.1 k)]
    have hupd_deriv : ∀ (k : Link) (σ : ℝ),
        HasDerivAt (fun t => pot (Function.update x' k (x' k + σ * t)))
          (σ * (latency k (x' k) + p' k - uDeriv X)) 0 := fun k σ => by
      have hterm : HasDerivAt (fun t => termPot k (x' k + σ * t))
          (effExt k (x' k) * σ) 0 := by
        simpa only [mul_zero, add_zero, mul_one, Function.comp_def] using
          (hterm_deriv k (x' k + σ * 0)).comp 0 (((hasDerivAt_id' 0).const_mul σ).const_add (x' k))
      have huP : HasDerivAt (fun t => uPot (X + σ * t)) (uDerivExt X * σ) 0 := by
        simpa only [mul_zero, add_zero, mul_one, Function.comp_def] using
          (huPot_deriv (X + σ * 0)).comp 0 (((hasDerivAt_id' 0).const_mul σ).const_add X)
      simp only [pot, Finset.sum_apply_update_of_mem (Finset.mem_univ k) termPot x',
        sum_update_add_eq x' k]
      convert (hterm.add_const (∑ m ∈ Finset.univ.erase k, termPot m (x' m))).sub huP using 1
      rw [heff k, hud_X]; ring
    have hact_le : ∀ i, 0 < x' i → latency i (x' i) + p' i ≤ uDeriv X := fun i hi => by
      have h0 := nonneg_of_hasDerivAt_of_forall_pos hi (hupd_deriv i (-1)) fun t ht0 hti => by
        simp only [mul_zero, add_zero, Function.update_eq_self]
        refine hx'min ⟨(fun k => by
          simp only [Function.update_apply]; split_ifs <;> linarith [hx'Feas.1 k]), ?_⟩
        rw [sum_update_add_eq]; linarith [hx'Feas.2]
      linarith
    have hswap : ∀ i j, 0 < x' i → latency i (x' i) + p' i ≤ latency j (x' j) + p' j := by
      intro i j hi
      by_cases hij : i = j
      · subst hij; exact le_rfl
      have hsub : HasDerivAt (fun t => termPot i (x' i - t)) (-effExt i (x' i)) 0 := by
        simpa only [sub_zero] using (hterm_deriv i (x' i - 0)).comp_const_sub (x' i) 0
      have hadd : HasDerivAt (fun t => termPot j (x' j + t)) (effExt j (x' j)) 0 := by
        simpa only [add_zero] using (hterm_deriv j (x' j + 0)).comp_const_add (x' j) 0
      have hcurve : HasDerivAt
          (fun t => pot (Function.update (Function.update x' i (x' i - t)) j (x' j + t)))
          ((latency j (x' j) + p' j) - (latency i (x' i) + p' i)) 0 := by
        simp only [pot, Fintype.sum_update_sub_add_eq x' hij,
          Finset.sum_apply_update_of_mem (Finset.mem_univ j) termPot,
          Finset.sum_apply_update_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) termPot x']
        convert ((hadd.add (hsub.add_const
          (∑ k ∈ (Finset.univ.erase j).erase i, termPot k (x' k)))).sub_const (uPot X)) using 1
        rw [heff i, heff j]; ring
      have h0 := nonneg_of_hasDerivAt_of_forall_pos hi hcurve fun t ht0 hti => by
        simp only [sub_zero, add_zero, Function.update_eq_self]
        exact hx'min ⟨nonneg_update_sub_add hx'Feas.1 ht0.le hti.le,
          (Fintype.sum_update_sub_add_eq x' hij t).trans_le hx'Feas.2⟩
      linarith
    have hall_ge : ∀ j, uDeriv X ≤ latency j (x' j) + p' j := by
      rcases hx'Feas.2.lt_or_eq with hlt_B | heq_B
      · intro j
        have h0 := nonneg_of_hasDerivAt_of_forall_pos (sub_pos.mpr hlt_B) (hupd_deriv j 1)
          fun t ht0 htB => by
            simp only [mul_zero, add_zero, one_mul, Function.update_eq_self]
            exact hx'min (isFeasiblePricedFlow_update_add hx'Feas ht0.le (by linarith))
        linarith
      · obtain ⟨i₀, hi₀_gt⟩ : ∃ i₀, b i₀ < x' i₀ := by
          by_contra! hle_all
          have hsum_le : ∑ k, x' k ≤ ∑ k, b k := Finset.sum_le_sum fun k _ => hle_all k
          simp only [B] at heq_B; linarith
        have hbi₀_le_X : b i₀ ≤ X := by
          have h1 := Finset.single_le_sum (fun k _ => (hb k).1.le) (Finset.mem_univ i₀)
          change ∑ k, x' k = B at heq_B
          simp only [B, X] at heq_B ⊢
          linarith
        have hi₀_ge : uDeriv X ≤ latency i₀ (x' i₀) + p' i₀ := by
          linarith [(hb i₀).2, hp'0 i₀, hu.deriv_le (hb i₀).1.le hbi₀_le_X,
            hl.latency_le i₀ (hb i₀).1.le hi₀_gt.le]
        exact fun j => hi₀_ge.trans (hswap i₀ j ((hb i₀).1.trans hi₀_gt))
    exact ⟨x', hx'Feas.1, fun i hi => le_antisymm (hact_le i hi) (hall_ge i), hall_ge⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨0, fun i => hne.elim i, fun i => hne.elim i, fun i => hne.elim i⟩

/-- One perturbation of link `i` in an elastic Oligopoly Equilibrium: if `x'` is nonnegative,
`latency i (x' i) ≤ c`, `uDeriv (∑ k, x' k) = c`, and every other link `k ≠ i` satisfies
`c ≤ latency k (x' k) + p k` with equality when `0 < x' k`, then pricing `i` at
`c - latency i (x' i)` yields an elastic Wardrop equilibrium, so
`(c - latency i (x' i)) * x' i ≤ p i * x i`. -/
private theorem IsElasticOligopolyEquilibrium.revenue_le_of_shift {Link : Type*} [Fintype Link]
    [DecidableEq Link] {uDeriv : ℝ → ℝ} {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
    (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x) {i : Link} {c : ℝ} {x' : Link → ℝ}
    (hx'0 : ∀ k, 0 ≤ x' k) (hc_i : latency i (x' i) ≤ c) (hu_eq : uDeriv (∑ k, x' k) = c)
    (hcomp : ∀ k, k ≠ i → c ≤ latency k (x' k) + p k ∧
      (0 < x' k → latency k (x' k) + p k = c)) :
    (c - latency i (x' i)) * x' i ≤ p i * x i := by
  refine hoe.2.2 i (c - latency i (x' i)) x' (sub_nonneg.mpr hc_i)
    ⟨hx'0, fun k hxk => ?_, fun k => ?_⟩
  all_goals
    rw [hu_eq]
    by_cases hki : k = i
    · subst hki; simp
    simp only [Function.update_of_ne hki]
  · exact (hcomp k hki).2 hxk
  · exact (hcomp k hki).1

/-- **Elastic downward-flow markup bound**: `x i * latencyDeriv i (x i) ≤ p i` at any elastic
Oligopoly Equilibrium. -/
theorem IsElasticOligopolyEquilibrium.mul_latencyDeriv_le_price {Link : Type*} [Fintype Link]
    [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x) (i : Link) :
    x i * latencyDeriv i (x i) ≤ p i := by
  rcases (hoe.2.1.1 i).eq_or_lt with hxi0 | hxi
  · rw [← hxi0, zero_mul]; exact hoe.1 i
  let X : ℝ := ∑ k, x k
  have hX_ge_xi : x i ≤ X := Finset.single_le_sum (fun k _ => hoe.2.1.1 k) (Finset.mem_univ i)
  let cStar : ℝ := uDeriv X
  have hi_eff : latency i (x i) + p i = cStar := hoe.2.1.2.1 i hxi
  have hstay : ∀ k, cStar ≤ latency k (x k) + p k ∧ (0 < x k → latency k (x k) + p k = cStar) :=
    fun k => ⟨hoe.2.1.2.2 k, hoe.2.1.2.1 k⟩
  -- Subcase 1: uDeriv is flat immediately below X.
  by_cases hflat_u : ∃ δ₀, 0 < δ₀ ∧ δ₀ < x i ∧ uDeriv (X - δ₀) = cStar
  · obtain ⟨δ₀, hδ₀, hδ₀x, hud_flat⟩ := hflat_u
    refine mul_deriv_le_of_forall_pos_sub hxi (hl.hasDerivAt i (x i) hxi.le) fun η hη => ?_
    let δ : ℝ := min η δ₀ / 2
    have hδ0 : 0 < δ := half_pos (lt_min hη hδ₀)
    have hδlt : δ < min η δ₀ := half_lt_self (lt_min hη hδ₀)
    have hδ_le_δ₀ : δ ≤ δ₀ := (hδlt.trans_le (min_le_right _ _)).le
    have hδx : δ < x i := hδ_le_δ₀.trans_lt hδ₀x
    have hud_eq : uDeriv (X - δ) = cStar := le_antisymm
      (hud_flat ▸ hu.deriv_le (by linarith) (by linarith)) (hu.deriv_le (by linarith) (by linarith))
    have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar)
      (x' := Function.update x i (x i - δ))
      (fun k => by simp only [Function.update_apply]; split_ifs <;> linarith [hoe.2.1.1 k])
      (by
        simp only [Function.update_self]
        linarith [hl.latency_le i (show 0 ≤ x i - δ by linarith) (show x i - δ ≤ x i by linarith),
          hoe.1 i])
      (by simpa only [X, sub_eq_add_neg, sum_update_add_eq] using hud_eq)
      (fun k hki => by simpa [hki] using hstay k)
    simp only [Function.update_self, ← hi_eff] at hbest
    exact ⟨δ, hδ0, hδlt.trans_le (min_le_left _ _), hδx, div_mul_le_of_mul_le hδ0 (by nlinarith)⟩
  -- Subcase 2: some tied competitor q ≠ i is flat above x q.
  let Q0 : Finset Link := Finset.univ.filter fun q => q ≠ i ∧ latency q (x q) + p q = cStar
  by_cases hflat_q : ∃ q ∈ Q0, ∃ δ₀ > 0, latency q (x q + δ₀) = latency q (x q)
  · obtain ⟨q, hqQ0, δ₀, hδ₀, hlat_flat⟩ := hflat_q
    obtain ⟨hqi, hq_cost⟩ := (Finset.mem_filter.mp hqQ0).2
    refine mul_deriv_le_of_forall_pos_sub hxi (hl.hasDerivAt i (x i) hxi.le) fun η hη => ?_
    let δ : ℝ := min (min η (x i)) δ₀ / 2
    have hδ0 : 0 < δ := half_pos (lt_min (lt_min hη hxi) hδ₀)
    have hδlt : δ < min (min η (x i)) δ₀ := half_lt_self (lt_min (lt_min hη hxi) hδ₀)
    have hδx : δ < x i := hδlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hδδ₀ : δ ≤ δ₀ := (hδlt.trans_le (min_le_right _ _)).le
    have hlat_q : latency q (x q + δ) = latency q (x q) := le_antisymm
      (hlat_flat ▸ hl.latency_le q (by linarith [hoe.2.1.1 q]) (by linarith))
      (hl.latency_le q (hoe.2.1.1 q) (by linarith))
    have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar)
      (x' := Function.update (Function.update x i (x i - δ)) q (x q + δ))
      (nonneg_update_sub_add hoe.2.1.1 hδ0.le hδx.le)
      (by
        simp only [Function.update_of_ne hqi.symm, Function.update_self]
        linarith [hl.latency_le i (show 0 ≤ x i - δ by linarith) (show x i - δ ≤ x i by linarith),
          hoe.1 i])
      (by rw [Fintype.sum_update_sub_add_eq x hqi.symm δ])
      (fun k hki => by
        rcases eq_or_ne k q with rfl | hkq
        · simp only [Function.update_self, hlat_q]; exact ⟨hq_cost.ge, fun _ => hq_cost⟩
        · simpa [hki, hkq] using hstay k)
    simp only [Function.update_of_ne hqi.symm, Function.update_self, ← hi_eff] at hbest
    exact ⟨δ, hδ0, hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hδx,
      div_mul_le_of_mul_le hδ0 (by nlinarith)⟩
  -- Subcase 3: uDeriv strictly increases below X and every q ∈ Q0 strictly increases above x q.
  push Not at hflat_u hflat_q
  refine mul_deriv_le_of_forall_pos_sub hxi (hl.hasDerivAt i (x i) hxi.le) fun η hη => ?_
  let B : ℝ := min η (x i) / 2
  have hB : 0 < B := half_pos (lt_min hη hxi)
  have hB_lt_xi : B < x i := (half_lt_self (lt_min hη hxi)).trans_le (min_le_right _ _)
  have hu_inc : 0 < uDeriv (X - B) - cStar := sub_pos.mpr
    ((hu.deriv_le (by linarith) (by linarith)).lt_of_ne (hflat_u B hB hB_lt_xi).symm)
  obtain ⟨b_Q, hb_Q, hadd⟩ := hl.exists_add_steps Q0 (fun q _ => hoe.2.1.1 q)
    (fun q hq t ht => (hl.latency_le q (hoe.2.1.1 q) (by linarith)).lt_of_ne
      (hflat_q q hq t ht).symm) hB
  let remSet : Finset Link := Finset.univ.filter fun r => r ≠ i ∧ r ∉ Q0
  obtain ⟨b_rem, hb_rem, hrem_lt⟩ := exists_pos_lt_finset remSet
    (f := fun r => latency r (x r) + p r - cStar) fun r hr => sub_pos.mpr <|
      (hoe.2.1.2.2 r).lt_of_ne fun heq => (Finset.mem_filter.mp hr).2.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1, heq.symm⟩)
  let μ : ℝ := min (min (uDeriv (X - B) - cStar) b_Q) b_rem / 2
  have hμ0 : 0 < μ := half_pos (lt_min (lt_min hu_inc hb_Q) hb_rem)
  have hμlt : μ < min (min (uDeriv (X - B) - cStar) b_Q) b_rem :=
    half_lt_self (lt_min (lt_min hu_inc hb_Q) hb_rem)
  have hg_cont : ContinuousOn (fun t => uDeriv (X - t) - cStar) (Set.Icc 0 B) :=
    (hu.continuousOn_deriv.comp (continuous_sub_left X).continuousOn fun t ht =>
      Set.mem_Ici.mpr (by linarith [ht.2, hB_lt_xi, hX_ge_xi])).sub continuousOn_const
  obtain ⟨step0, hstep0_pos, hstep0_le, hud_s0⟩ := exists_pos_le_of_continuousOn_Icc hB hμ0 hg_cont
    (by simp [cStar]) (hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  obtain ⟨step, hstep, hsum_lt⟩ :=
    hadd μ hμ0 (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let Δ : ℝ := step0 + ∑ q ∈ Q0, step q
  have hΔ0 : 0 < Δ :=
    add_pos_of_pos_of_nonneg hstep0_pos (Finset.sum_nonneg fun q hq => (hstep q hq).1.le)
  have hΔ_lt : Δ < min η (x i) := by simp only [Δ, B] at hstep0_le hsum_lt ⊢; linarith
  have hΔx : Δ < x i := hΔ_lt.trans_le (min_le_right _ _)
  let x' : Link → ℝ := fun k =>
    if k = i then x i - Δ else if k ∈ Q0 then x k + step k else x k
  have hi_not_Q0 : i ∉ Q0 := fun hiQ => (Finset.mem_filter.mp hiQ).2.1 rfl
  have hx'sum : ∑ k, x' k = X - step0 := by
    have h1 : ∀ k, x' k = x k + ((if k = i then -Δ else 0) + if k ∈ Q0 then step k else 0) :=
      fun k => by
        by_cases hki : k = i
        · subst hki; simp [x', hi_not_Q0, sub_eq_add_neg]
        · by_cases hkQ : k ∈ Q0 <;> simp [x', hki, hkQ]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_ite_mem, Finset.univ_inter, Δ, X]; ring
  have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar + μ) (x' := x')
    (fun k => by
      simp only [x']; split_ifs with hk1 hk2
      · linarith
      · linarith [hoe.2.1.1 k, (hstep k hk2).1]
      · exact hoe.2.1.1 k)
    (by
      simp only [x', ↓reduceIte]
      linarith [hl.latency_le i (show 0 ≤ x i - Δ by linarith) (show x i - Δ ≤ x i by linarith),
        hoe.1 i])
    (by rw [hx'sum]; linarith)
    (fun k hki => by
      by_cases hkQ : k ∈ Q0
      · have heq : latency k (x' k) + p k = cStar + μ := by
          simp only [x', hki, hkQ, ↓reduceIte]
          linarith [(Finset.mem_filter.mp hkQ).2.2, (hstep k hkQ).2]
        exact ⟨heq.ge, fun _ => heq⟩
      · have hkr : k ∈ remSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkQ⟩
        simp only [x', hki, hkQ, ↓reduceIte]
        exact ⟨by linarith [(hμlt.trans_le (min_le_right _ _)).trans (hrem_lt k hkr)],
          fun hxk => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hoe.2.1.2.1 k hxk⟩)
            hkQ⟩)
  simp only [x', ↓reduceIte, ← hi_eff] at hbest
  exact ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), hΔx,
    div_mul_le_of_mul_le hΔ0 (by nlinarith [mul_nonneg hμ0.le (show 0 ≤ x i - Δ by linarith)])⟩

/-- If `0 < uDeriv (∑ k, x k)` at an elastic Oligopoly Equilibrium (with an elastic social
optimum), every link `j` earns strictly positive revenue `0 < p j * x j`. -/
private theorem IsElasticOligopolyEquilibrium.revenue_pos_of_uDeriv_pos {Link : Type*}
    [Fintype Link] [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hK_pos : 0 < uDeriv (∑ k, x k)) (j : Link) :
    0 < p j * x j := by
  let K : ℝ := uDeriv (∑ k, x k)
  refine lt_of_le_of_ne (mul_nonneg (hoe.1 j) (hoe.2.1.1 j)) fun hzero_j => ?_
  let p' : ℝ := K / 2
  have hp'0 : ∀ k, 0 ≤ Function.update p j p' k := fun k => by
    simp only [Function.update_apply, p']; split_ifs <;> linarith [hoe.1 k]
  obtain ⟨x', hw'⟩ := exists_isElasticPricedWardrop_of_socialOptimum hu hl hopt _ hp'0
  have hxj'_pos : 0 < x' j := by
    by_contra! hle0
    have hxj'0 : x' j = 0 := le_antisymm hle0 (hw'.1 j)
    have hud_le : uDeriv (∑ k, x' k) ≤ K / 2 := by
      simpa only [hxj'0, hl.zero_at_zero j, Function.update_self, p', zero_add] using hw'.2.2 j
    have hX_lt : ∑ k, x k < ∑ k, x' k := by
      by_contra! hge
      linarith [hu.deriv_le (Finset.sum_nonneg fun k _ => hw'.1 k) hge]
    have hle_each : ∀ q, x' q ≤ x q := fun q => (hw'.1 q).eq_or_lt.elim
      (fun h0 => h0 ▸ hoe.2.1.1 q) fun hxq => by
        have hqj : q ≠ j := fun heq => by subst heq; linarith
        have hq_eff := hw'.2.1 q hxq
        simp only [Function.update_of_ne hqj] at hq_eff
        by_contra! hgt_q
        linarith [hoe.2.1.2.2 q, hl.latency_le q (hoe.2.1.1 q) hgt_q.le]
    have hsum_le : ∑ k, x' k ≤ ∑ k, x k := Finset.sum_le_sum fun k _ => hle_each k
    linarith
  have hbest := hoe.2.2 j p' x' (half_pos hK_pos).le hw'
  simp only [p', ← hzero_j] at hbest
  linarith [mul_pos (half_pos hK_pos) hxj'_pos]

/-- **Elastic zero-revenue OE optimality**: if `p i * x i = 0` on every link at an elastic Oligopoly
Equilibrium and an elastic social optimum exists, then `x` is an elastic social optimum. -/
theorem IsElasticOligopolyEquilibrium.isElasticSocialOptimum_of_forall_mul_eq_zero
    {Link : Type*} [Fintype Link] [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS) (hzero : ∀ i, p i * x i = 0) :
    IsElasticSocialOptimum u latency x := by
  by_cases hne : Nonempty Link
  · rcases le_or_gt (uDeriv 0) 0 with hu0_le | hu0_pos
    · refine ⟨hoe.2.1.1, fun y hy0 => ?_⟩
      have hY0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy0 i
      have huY : u (∑ i, y i) ≤ 0 := by
        have h1 := hu.le_add_deriv_mul le_rfl hY0
        rw [hu.zero_at_zero, sub_zero, zero_add] at h1
        exact h1.trans (mul_nonpos_of_nonpos_of_nonneg hu0_le hY0)
      have hlatY : 0 ≤ ∑ i, latency i (y i) * y i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hl.latency_nonneg i (hy0 i)) (hy0 i)
      exact (show elasticSocialSurplus u latency y ≤ 0 by
        simp only [elasticSocialSurplus]; linarith).trans
        (hoe.2.1.socialSurplus_nonneg hu hoe.1)
    have hlat_z : ∀ j, latency j (x j) = 0 := fun j =>
      (hl.latency_nonneg j (hoe.2.1.1 j)).eq_or_lt.elim Eq.symm fun hpos => by
        obtain ⟨hxj, hdj⟩ := hl.deriv_pos_of_latency_pos j (hoe.2.1.1 j) hpos
        linarith [mul_pos ((mul_pos hxj hdj).trans_le (hoe.mul_latencyDeriv_le_price hu hl j)) hxj,
          hzero j]
    have hmul_z : ∀ j, x j * latencyDeriv j (x j) = 0 := fun j =>
      (hoe.2.1.1 j).eq_or_lt.elim (fun h0 => by simp [← h0])
        fun hxj => by rw [(hl.latency_eq_zero_iff_deriv_eq_zero j hxj).mp (hlat_z j), mul_zero]
    obtain ⟨j₀, hxj₀⟩ : ∃ j₀, 0 < x j₀ := by
      by_contra! hall
      have hsum0 : ∑ k, x k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hoe.2.1.1 k)
      obtain ⟨i₀⟩ := hne
      linarith [hoe.revenue_pos_of_uDeriv_pos hu hl hopt (hsum0 ▸ hu0_pos) i₀, hzero i₀]
    have hpj₀ : p j₀ = 0 := (mul_eq_zero.mp (hzero j₀)).resolve_right hxj₀.ne'
    have hud_zero : uDeriv (∑ k, x k) = 0 := by linarith [hoe.2.1.2.1 j₀ hxj₀, hlat_z j₀]
    exact isElasticSocialOptimum_of_kkt hu hl hoe.2.1.1
      (fun i => by rw [hud_zero, hlat_z i, hmul_z i, add_zero])
      (fun i _ => by rw [hud_zero, hlat_z i, hmul_z i, add_zero])
  · rw [not_nonempty_iff] at hne
    exact ⟨hoe.2.1.1, fun y _ => by simp [elasticSocialSurplus]⟩

/-- **Interior positivity for elastic Oligopoly Equilibria**: if some link has `0 < p i₀ * x i₀` and
an elastic social optimum exists, then `0 < p j` and `0 < x j` on **every** link `j`. -/
theorem IsElasticOligopolyEquilibrium.price_pos_and_flow_pos {Link : Type*} [Fintype Link]
    [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (j : Link) :
    0 < p j ∧ 0 < x j := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hpi₀ : 0 < p i₀ := pos_of_mul_pos_left hi₀ (hoe.2.1.1 i₀)
  have hxi₀ : 0 < x i₀ := pos_of_mul_pos_right hi₀ (hoe.1 i₀)
  have hK_pos : 0 < uDeriv (∑ k, x k) := by
    linarith [hoe.2.1.2.1 i₀ hxi₀, hl.latency_nonneg i₀ hxi₀.le]
  have hprod := hoe.revenue_pos_of_uDeriv_pos hu hl hopt hK_pos j
  exact ⟨pos_of_mul_pos_left hprod (hoe.2.1.1 j), pos_of_mul_pos_right hprod (hoe.1 j)⟩

/-- **Elastic zero-derivative competitor markup bound**: if `0 < p k * x k` on some link and some
competitor `q ≠ i` has `latencyDeriv q (x q) = 0`, then `p i = x i * latencyDeriv i (x i)`. -/
theorem IsElasticOligopolyEquilibrium.price_eq_mul_deriv_of_comp_deriv_zero {Link : Type*}
    [Fintype Link] [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i q : Link}
    (hqi : q ≠ i) (hq_deriv : latencyDeriv q (x q) = 0) :
    p i = x i * latencyDeriv i (x i) := by
  refine le_antisymm ?_ (hoe.mul_latencyDeriv_le_price hu hl i)
  have hxpos : ∀ k, 0 < x k := fun k => (hoe.price_pos_and_flow_pos hu hl hopt hpos k).2
  obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos hu hl hopt hpos i
  have hlat_q0 : latency q (x q) = 0 :=
    (hl.latency_eq_zero_iff_deriv_eq_zero q (hxpos q)).mpr hq_deriv
  let K : ℝ := uDeriv (∑ k, x k)
  have hi_eff : latency i (x i) + p i = K := hoe.2.1.2.1 i hxi
  have hq_eff : latency q (x q) + p q = K := hoe.2.1.2.1 q (hxpos q)
  have hp_le : p i ≤ x i * latencyDeriv i (x i) + 0 := by
    refine le_mul_deriv_add_of_forall_pos_add (hl.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
    obtain ⟨δ, hδ0, hδη, hδxq, hlat_i_lt, hlat_q_sub⟩ :=
      hl.exists_zero_swap_step (K := K) i hxi.le (hxpos q) hlat_q0 (by linarith) hη
    have hbest := hoe.revenue_le_of_shift (i := i) (c := K)
      (x' := Function.update (Function.update x q (x q - δ)) i (x i + δ))
      (nonneg_update_sub_add hoe.2.1.1 hδ0.le hδxq.le)
      (by simpa using hlat_i_lt.le)
      (by rw [Fintype.sum_update_sub_add_eq x hqi δ])
      (fun k hki => by
        have heq : latency k (Function.update (Function.update x q (x q - δ)) i (x i + δ) k) +
            p k = K := by
          rcases eq_or_ne k q with rfl | hkq
          · simp only [Function.update_of_ne hqi, Function.update_self, hlat_q_sub]; linarith
          · simp only [Function.update_of_ne hki, Function.update_of_ne hkq]
            exact hoe.2.1.2.1 k (hxpos k)
        exact ⟨heq.ge, fun _ => heq⟩)
    simp only [Function.update_self, ← hi_eff] at hbest
    exact ⟨δ, hδ0, hδη, le_div_mul_add_of_mul_le hδ0 hε.le (by nlinarith)⟩
  linarith

/-- **Elastic positive-derivative competitor markup bound**: when every competitor `q ≠ i` has
`0 < latencyDeriv q (x q)`,
`(p i - x i * latencyDeriv i (x i)) * (1 + (-uSecondDeriv X) * ∑ q ∈ univ.erase i,
(latencyDeriv q (x q))⁻¹) ≤ (-uSecondDeriv X) * x i` (where `X = ∑ k, x k`). -/
theorem IsElasticOligopolyEquilibrium.price_sub_mul_deriv_le_elastic {Link : Type*} [Fintype Link]
    [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (i : Link)
    (hcomp_pos : ∀ q, q ≠ i → 0 < latencyDeriv q (x q)) :
    (p i - x i * latencyDeriv i (x i)) *
      (1 + (-uSecondDeriv (∑ k, x k)) *
        ∑ q ∈ Finset.univ.erase i, (latencyDeriv q (x q))⁻¹) ≤
      (-uSecondDeriv (∑ k, x k)) * x i := by
  obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos hu hl hopt hpos i
  have hxpos : ∀ q, 0 < x q := fun q => (hoe.price_pos_and_flow_pos hu hl hopt hpos q).2
  let X : ℝ := ∑ k, x k
  have hX_pos : 0 < X :=
    hxi.trans_le (Finset.single_le_sum (fun k _ => hoe.2.1.1 k) (Finset.mem_univ i))
  let cStar : ℝ := uDeriv X
  have hi_eff : latency i (x i) + p i = cStar := hoe.2.1.2.1 i hxi
  let U2 : ℝ := -uSecondDeriv X
  have hU2_nn : 0 ≤ U2 := by simp only [U2]; linarith [hu.secondDeriv_nonpos hX_pos.le]
  let compSet : Finset Link := Finset.univ.erase i
  let Sinv : ℝ := ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹
  have hSinv_nn : 0 ≤ Sinv := Finset.sum_nonneg fun q hq =>
    inv_nonneg.mpr (hcomp_pos q (Finset.mem_erase.mp hq).1).le
  have hdenom_pos : 0 < 1 + U2 * Sinv := by positivity
  suffices hub : p i ≤ x i * latencyDeriv i (x i) + (U2 * x i) / (1 + U2 * Sinv) by
    exact (le_div_iff₀ hdenom_pos).mp (by linarith)
  -- Subcase 1: uDeriv is flat immediately above X.
  by_cases hflat_u : ∃ δ₀ > 0, uDeriv (X + δ₀) = cStar
  · obtain ⟨δ₀, hδ₀, hud_flat⟩ := hflat_u
    have hp_le0 : p i ≤ x i * latencyDeriv i (x i) + 0 := by
      refine le_mul_deriv_add_of_forall_pos_add (hl.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
      obtain ⟨δ, hδ0, hδη, hδδ₀, hlat_lt⟩ :=
        hl.exists_step_lt i hxi.le hδ₀ (show latency i (x i) < cStar by linarith) hη
      have hud_eq : uDeriv (X + δ) = cStar := le_antisymm
        (hu.deriv_le hX_pos.le (by linarith)) (hud_flat ▸ hu.deriv_le (by linarith) (by linarith))
      have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar)
        (x' := Function.update x i (x i + δ))
        (fun k => by simp only [Function.update_apply]; split_ifs <;> linarith [hoe.2.1.1 k])
        (by simpa using hlat_lt.le) (by rwa [sum_update_add_eq])
        (fun k hki => by
          simp only [Function.update_of_ne hki]
          exact ⟨hoe.2.1.2.2 k, fun _ => hoe.2.1.2.1 k (hxpos k)⟩)
      simp only [Function.update_self, ← hi_eff] at hbest
      exact ⟨δ, hδ0, hδη, le_div_mul_add_of_mul_le hδ0 hε.le (by nlinarith)⟩
    linarith [div_nonneg (mul_nonneg hU2_nn hxi.le) hdenom_pos.le]
  -- Subcase 2: uDeriv strictly decreases above X.
  push Not at hflat_u
  refine le_mul_deriv_add_of_forall_pos_add (hl.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
  let δ' : ℝ := ε / (2 * x i + 1)
  have hδ'_pos : 0 < δ' := div_pos hε (by positivity)
  have hU2d_pos : 0 < U2 + δ' := by linarith
  have hfrac_close : ((U2 + δ') * x i) / (1 + (U2 + δ') * Sinv) ≤
      (U2 * x i) / (1 + U2 * Sinv) + ε / 2 := by
    have hd1 : 0 < 1 + (U2 + δ') * Sinv := by positivity
    have hdiff : ((U2 + δ') * x i) / (1 + (U2 + δ') * Sinv) -
        (U2 * x i) / (1 + U2 * Sinv) =
        (δ' * x i) / ((1 + (U2 + δ') * Sinv) * (1 + U2 * Sinv)) := by field_simp; ring
    have hle1 : (δ' * x i) / ((1 + (U2 + δ') * Sinv) * (1 + U2 * Sinv)) ≤ δ' * x i :=
      div_le_self (mul_nonneg hδ'_pos.le hxi.le) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (mul_nonneg hU2d_pos.le hSinv_nn))
        (le_add_of_nonneg_right (mul_nonneg hU2_nn hSinv_nn)))
    have hle2 : δ' * x i ≤ ε / 2 := by
      simp only [δ']
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  have hev_u : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      t⁻¹ • (-uDeriv (X + t) - -uDeriv X) < U2 + δ' :=
    (hu.hasSecondDerivAt X hX_pos.le).neg.tendsto_slope_zero_right.eventually
      (eventually_lt_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_u
  obtain ⟨η_u, hη_u, hball_u⟩ := hev_u
  obtain ⟨η₁, hη₁, hlt_i⟩ :=
    hl.exists_radius_add_lt i hxi.le (by linarith : latency i (x i) < latency i (x i) + p i / 2)
  let B : ℝ := min η η₁ / 2
  have hB : 0 < B := half_pos (lt_min hη hη₁)
  let r0 : ℝ := min (η_u / 2) B
  have hr0_pos : 0 < r0 := lt_min (half_pos hη_u) hB
  have hu_drop : 0 < cStar - uDeriv (X + r0) :=
    sub_pos.mpr ((hu.deriv_le hX_pos.le (by linarith)).lt_of_ne (hflat_u r0 hr0_pos))
  obtain ⟨b_sub, hb_sub, hsub⟩ := hl.exists_sub_steps_of_deriv_pos compSet (fun q _ => hxpos q)
    (fun q hq => hcomp_pos q (Finset.mem_erase.mp hq).1) hB
  let μ : ℝ := min (min (cStar - uDeriv (X + r0)) b_sub) (min (p i / 4) (ε / 2)) / 2
  have hμ0 : 0 < μ :=
    half_pos (lt_min (lt_min hu_drop hb_sub) (lt_min (by positivity) (by positivity)))
  have hμlt : μ < min (min (cStar - uDeriv (X + r0)) b_sub) (min (p i / 4) (ε / 2)) :=
    half_lt_self (lt_min (lt_min hu_drop hb_sub) (lt_min (by positivity) (by positivity)))
  have hg_cont : ContinuousOn (fun t => cStar - uDeriv (X + t)) (Set.Icc 0 r0) :=
    continuousOn_const.sub (hu.continuousOn_deriv.comp
      (continuous_const.add continuous_id).continuousOn fun t ht =>
        Set.mem_Ici.mpr (by linarith [ht.1]))
  obtain ⟨step0, hstep0_pos, hstep0_le, hud_s0⟩ := exists_pos_le_of_continuousOn_Icc hr0_pos hμ0
    hg_cont (by simp [cStar]) (hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hstep0_ge : μ * (U2 + δ')⁻¹ ≤ step0 := by
    have hdist : dist step0 0 < η_u := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hstep0_pos]
      exact (hstep0_le.trans (min_le_left _ _)).trans_lt (half_lt_self hη_u)
    have hsl := hball_u hdist hstep0_pos
    have hnum : -uDeriv (X + step0) - -uDeriv X = μ := by simp only [cStar] at hud_s0; linarith
    rw [smul_eq_mul, hnum, inv_mul_lt_iff₀ hstep0_pos] at hsl
    rw [← div_eq_mul_inv, div_le_iff₀ hU2d_pos]; linarith
  obtain ⟨step, hstep, hsum_lt, hsum_ge⟩ :=
    hsub μ hμ0 (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let Δ : ℝ := step0 + ∑ q ∈ compSet, step q
  have hΔ0 : 0 < Δ :=
    add_pos_of_pos_of_nonneg hstep0_pos (Finset.sum_nonneg fun q hq => (hstep q hq).1.le)
  have hΔ_lt : Δ < min η η₁ := by
    have hs0 : step0 ≤ B := hstep0_le.trans (min_le_right _ _)
    simp only [Δ, B] at hs0 hsum_lt ⊢; linarith
  have hlat_i_inc : latency i (x i + Δ) < latency i (x i) + p i / 2 :=
    hlt_i Δ hΔ0 (hΔ_lt.trans_le (min_le_right _ _))
  have hμ_pi4 : μ ≤ p i / 4 := hμlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_ε2 : μ < ε / 2 := hμlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let x' : Link → ℝ := Function.update (fun k => x k - step k) i (x i + Δ)
  have hx'sum : ∑ k, x' k = X + step0 := by
    simp only [x', X, Δ, compSet, Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sdiff_singleton_eq_erase, Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ x (Finset.mem_univ i)]; ring
  have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar - μ) (x' := x')
    (fun k => by
      rcases eq_or_ne k i with rfl | hki
      · simp only [x', Function.update_self]; linarith
      · simp only [x', Function.update_of_ne hki]
        linarith [(hstep k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).2.1])
    (by simp only [x', Function.update_self, ← hi_eff]; linarith)
    (by rw [hx'sum]; linarith)
    (fun k hki => by
      have heq : latency k (x' k) + p k = cStar - μ := by
        simp only [x', Function.update_of_ne hki]
        linarith [hoe.2.1.2.1 k (hxpos k),
          (hstep k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).2.2]
      exact ⟨heq.ge, fun _ => heq⟩)
  simp only [x', Function.update_self, ← hi_eff] at hbest
  have hμxi : μ * x i ≤ (((U2 + δ') * x i) / (1 + (U2 + δ') * Sinv)) * Δ := by
    have hΔ_ge : μ * ((U2 + δ')⁻¹ + Sinv) ≤ Δ := by simp only [Δ]; linarith
    have hid_inv : ((U2 + δ')⁻¹ + Sinv) * (U2 + δ') = 1 + (U2 + δ') * Sinv := by
      field_simp [hU2d_pos.ne']
    rw [div_mul_eq_mul_div ((U2 + δ') * x i),
      le_div_iff₀ (by positivity : 0 < 1 + (U2 + δ') * Sinv), ← hid_inv]
    nlinarith [mul_le_mul_of_nonneg_right hΔ_ge (by positivity : (0 : ℝ) ≤ (U2 + δ') * x i)]
  refine ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), ?_⟩
  rw [div_mul_eq_mul_div]
  have hdiv : p i - ((U2 * x i) / (1 + U2 * Sinv) + ε) ≤
      (latency i (x i + Δ) - latency i (x i)) * (x i + Δ) / Δ :=
    (le_div_iff₀ hΔ0).2 (by nlinarith)
  linarith

private theorem linkSurplusEnvelope_at_min_two_thirds {x l di : ℝ} (_hx : 0 ≤ x) (hl0 : 0 ≤ l)
    (hdi : 0 ≤ di) :
    2 * linkSurplusEnvelope (l + x * di) l (x * di) di ≤
      3 * ((l + x * di) * x - x * l) := by
  rw [linkSurplusEnvelope_at_min hl0]
  nlinarith [mul_nonneg (sq_nonneg x) hdi]

private theorem linkSurplusEnvelope_competitor_two_thirds {x l di m dU : ℝ}
    (hx : 0 ≤ x) (hl0 : 0 ≤ l) (hdi_pos : 0 < di) (hlt : l ≤ x * di)
    (hm0 : 0 ≤ m) (hmlt : m ≤ l + x * di) (hdU_ge : l + x * di - m ≤ dU) :
    2 * linkSurplusEnvelope m l (x * di) di ≤
      3 * (m * x - x * l) + dU ^ 2 / di + dU * x := by
  linarith [linkSurplusEnvelope_competitor_five_sixths hx hl0 hdi_pos hlt hm0 hmlt hdU_ge,
    self_le_linkSurplusEnvelope (x := x) (m := m) hl0 hdi_pos]

/-- **Ozdaglar `2 / 3` Elastic-Traffic Oligopoly Efficiency Bound** ([Ozdaglar and Srikant,
Theorem 22.4, p. 585][OzdaglarSrikant2007]; [Ozdaglar2008]): on any parallel-link network where each
link is owned by an independent provider, if latencies satisfy `SmoothConvexLatencies` and aggregate
user utility `u` satisfies `SmoothConcaveMarginalUtility`, then for every pure-strategy elastic
Oligopoly Equilibrium `(p, x)` and every elastic social optimum `xS`,
`2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x`. -/
theorem elastic_oligopoly_surplus_two_thirds {Link : Type*} [Fintype Link] [DecidableEq Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS) :
    2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x := by
  by_cases hne : Nonempty Link
  · have of_opt (hx_opt : IsElasticSocialOptimum u latency x) :
        2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x := by
      linarith [hx_opt.2 xS hopt.1, hoe.2.1.socialSurplus_nonneg hu hoe.1]
    by_cases hpos : ∃ i₀, 0 < p i₀ * x i₀
    · have hall_pos := hoe.price_pos_and_flow_pos hu hl hopt hpos
      let X : ℝ := ∑ k, x k
      let U1 : ℝ := uDeriv X
      let U2 : ℝ := -uSecondDeriv X
      have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ => hoe.2.1.1 k
      have hU2_nn : 0 ≤ U2 := by simp only [U2]; linarith [hu.secondDeriv_nonpos hX0]
      let mc : Link → ℝ := fun k => latency k (x k) + x k * latencyDeriv k (x k)
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ mc Finset.univ_nonempty
      let m : ℝ := mc i₀
      have hm0 : 0 ≤ m := add_nonneg (hl.latency_nonneg i₀ (hoe.2.1.1 i₀))
        (mul_nonneg (hoe.2.1.1 i₀) (hl.latencyDeriv_nonneg i₀ (hoe.2.1.1 i₀)))
      have heff_all : ∀ k, latency k (x k) + p k = U1 := fun k => hoe.2.1.2.1 k (hall_pos k).2
      have hmc_le : ∀ k, mc k ≤ U1 := fun k => by
        rw [← heff_all k]; linarith [hoe.mul_latencyDeriv_le_price hu hl k]
      let dU : ℝ := U1 - m
      have hdU0 : 0 ≤ dU := sub_nonneg.mpr (hmc_le i₀)
      have of_eq (hdU_z : U1 = m) :
          2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x := by
        have hmc_eq : ∀ k, mc k = U1 := fun k =>
          le_antisymm (hmc_le k) (hdU_z ▸ hi₀_min k (Finset.mem_univ k))
        exact of_opt (isElasticSocialOptimum_of_kkt hu hl hoe.2.1.1
          (fun k => (hmc_eq k).ge) (fun k _ => hmc_eq k))
      by_cases hcomp_z : ∃ q, q ≠ i₀ ∧ latencyDeriv q (x q) = 0
      · obtain ⟨q, hqi₀, hq_z⟩ := hcomp_z
        exact of_eq (by
          simp only [U1, ← heff_all i₀, m, mc,
            hoe.price_eq_mul_deriv_of_comp_deriv_zero hu hl hopt hpos hqi₀ hq_z])
      push Not at hcomp_z
      have hcomp_pos : ∀ q, q ≠ i₀ → 0 < latencyDeriv q (x q) := fun q hq =>
        lt_of_le_of_ne (hl.latencyDeriv_nonneg q (hoe.2.1.1 q)) (Ne.symm (hcomp_z q hq))
      have hmarkup := hoe.price_sub_mul_deriv_le_elastic hu hl hopt hpos i₀ hcomp_pos
      have hdU_eq_diff : dU = p i₀ - x i₀ * latencyDeriv i₀ (x i₀) := by
        simp only [dU, ← heff_all i₀, m, mc]; ring
      rcases hU2_nn.eq_or_lt with hU2_z | hU2_pos
      · change (p i₀ - x i₀ * latencyDeriv i₀ (x i₀)) *
          (1 + U2 * ∑ q ∈ Finset.univ.erase i₀, (latencyDeriv q (x q))⁻¹) ≤ U2 * x i₀ at hmarkup
        rw [← hU2_z, zero_mul, add_zero, zero_mul, ← hdU_eq_diff, mul_one] at hmarkup
        exact of_eq (le_antisymm (sub_nonpos.mp hmarkup) (hmc_le i₀))
      · let Δu : ℝ := u X - U1 * X
        have hΔu_nn : 0 ≤ Δu := hu.sub_mul_deriv_nonneg hX0
        have hsplit (z : Link → ℝ) : elasticSocialSurplus u latency z =
            (u (∑ k, z k) - m * ∑ k, z k) + ∑ k, (m * z k - z k * latency k (z k)) := by
          simp only [elasticSocialSurplus, Finset.mul_sum]
          have h1 : ∑ k, (m * z k - z k * latency k (z k)) =
              (∑ k, m * z k) - ∑ k, latency k (z k) * z k := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
          linarith
        have hxS_env : elasticSocialSurplus u latency xS ≤
            Δu + dU * X + dU ^ 2 / (2 * U2) +
              ∑ k, linkSurplusEnvelope m (latency k (x k))
                (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) := by
          rw [hsplit xS]
          have hYS0 : 0 ≤ ∑ k, xS k := Finset.sum_nonneg fun k _ => hopt.1 k
          have hu_env := hu.le_envelope_upper hX0 hYS0 (hmc_le i₀) hU2_pos
          have hl_env := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
            linkSurplusEnvelope_ge hl k (hoe.2.1.1 k) (hopt.1 k) hm0 (hi₀_min k (Finset.mem_univ k))
          linarith
        have hx_decomp : elasticSocialSurplus u latency x =
            Δu + dU * X + ∑ k, (m * x k - x k * latency k (x k)) := by
          rw [hsplit x]
          simp only [Δu, dU, U1, X]
          ring
        let compSet : Finset Link := Finset.univ.erase i₀
        have hxi₀_lb : dU / U2 + dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹ ≤ x i₀ := by
          change (p i₀ - x i₀ * latencyDeriv i₀ (x i₀)) *
            (1 + U2 * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹) ≤ U2 * x i₀ at hmarkup
          rw [← hdU_eq_diff] at hmarkup
          rw [div_add' _ _ _ hU2_pos.ne', div_le_iff₀ hU2_pos]; linarith
        have hdU_budget : ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) ≤
            dU * X - dU ^ 2 / U2 := by
          have hlhs : dU * (dU / U2 + dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹) =
              dU ^ 2 / U2 + ∑ q ∈ compSet, dU ^ 2 / latencyDeriv q (x q) := by
            rw [mul_add, ← mul_assoc, Finset.mul_sum]
            exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun q _ => by ring)
          have hX_split : X = x i₀ + ∑ q ∈ compSet, x q :=
            (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)).symm
          rw [hX_split, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith [mul_le_mul_of_nonneg_left hxi₀_lb hdU0]
        have hsum_bound : 2 * ∑ k, linkSurplusEnvelope m (latency k (x k))
              (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) ≤
            3 * (∑ k, (m * x k - x k * latency k (x k))) +
              ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) := by
          have hcomp_ite : ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) =
              ∑ k, if k = i₀ then 0 else dU ^ 2 / latencyDeriv k (x k) + dU * x k := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ite_eq_left rfl, zero_add]
            exact Finset.sum_congr rfl fun q hq => (ite_eq_right (Finset.mem_erase.mp hq).1).symm
          rw [hcomp_ite, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k = i₀
          · subst hk; simp only [↓reduceIte, add_zero]
            exact linkSurplusEnvelope_at_min_two_thirds (hoe.2.1.1 k)
              (hl.latency_nonneg k (hoe.2.1.1 k)) (hl.latencyDeriv_nonneg k (hoe.2.1.1 k))
          · simp only [hk, ↓reduceIte]
            linarith [linkSurplusEnvelope_competitor_two_thirds (dU := dU)
              (hoe.2.1.1 k) (hl.latency_nonneg k (hoe.2.1.1 k)) (hcomp_pos k hk)
              (hl.latency_le_mul_deriv k (hoe.2.1.1 k)) hm0 (hi₀_min k (Finset.mem_univ k))
              (by linarith [hmc_le k])]
        have h2U2 : 2 * (dU ^ 2 / (2 * U2)) = dU ^ 2 / U2 := by
          rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
        linarith
    · push Not at hpos
      exact of_opt (hoe.isElasticSocialOptimum_of_forall_mul_eq_zero hu hl hopt fun i =>
        le_antisymm (hpos i) (mul_nonneg (hoe.1 i) (hoe.2.1.1 i)))
  · rw [not_nonempty_iff] at hne
    simp [elasticSocialSurplus, hu.zero_at_zero]

/-- Ratio form of **Theorem 22.4** ([Ozdaglar and Srikant, Theorem 22.4,
p. 585][OzdaglarSrikant2007]): `2 / 3 ≤ S_u(x) / S_u(xS)` when `0 < S_u(xS)`. -/
theorem elastic_oligopoly_efficiency_ge_two_thirds {Link : Type*} [Fintype Link] [DecidableEq Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : 0 < elasticSocialSurplus u latency xS) :
    (2 : ℝ) / 3 ≤ elasticSocialSurplus u latency x / elasticSocialSurplus u latency xS := by
  rw [div_le_div_iff₀ (by positivity) hpos]
  linarith [elastic_oligopoly_surplus_two_thirds hu hl hoe hopt]

end ElasticTraffic

section ElasticTightnessFamily

/-!
### Asymptotic tightness of `2 / 3` for elastic traffic ([OzdaglarSrikant2007], Theorem 22.4)

On a single zero-latency link (`Fin 1`, `latency _ _ = 0`), smoothing `u'(X) = min(1, 2 - X)` over
`[1 - ε, 1]` (`ε = 1 / (n + 2)`) yields a `C^2` utility `elasticTightnessUtility n` satisfying
`SmoothConcaveMarginalUtility` whose unique elastic Oligopoly Equilibrium `(p = 1, x = 1)` achieves
surplus `1 + ε / 2 - ε^2 / 6` while the social optimum `xS = 2` achieves `3 / 2 + ε / 2 - ε^2 / 6`,
approaching `2 / 3` from above as `n → ∞`.
-/

/-- Second derivative `w_n(t)` of `elasticTightnessUtility n`: `0` on `(-∞, 1 - ε]`, linear ramp
`-(t - (1 - ε)) / ε` on `[1 - ε, 1]`, and `-1` on `[1, ∞)` where `ε = 1 / (n + 2)`. -/
@[expose] noncomputable def elasticTightnessUtilitySecondDeriv (n : ℕ) (t : ℝ) : ℝ :=
  max (-1) (min 0 (-(t - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2))))

/-- First derivative `u'_n(x) = (1 + ε / 2) + ∫ t in 0..x, w_n(t)` of
`elasticTightnessUtility n`. -/
noncomputable def elasticTightnessUtilityDeriv (n : ℕ) (x : ℝ) : ℝ :=
  (1 + 1 / (2 * ((n : ℝ) + 2))) +
    ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t

/-- Aggregate utility `u_n(x) = ∫ t in 0..x, u'_n(t)` for the `2 / 3` tightness family. -/
noncomputable def elasticTightnessUtility (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, elasticTightnessUtilityDeriv n t

private theorem continuous_elasticTightnessSecondDeriv (n : ℕ) :
    Continuous (elasticTightnessUtilitySecondDeriv n) := by
  unfold elasticTightnessUtilitySecondDeriv
  exact continuous_const.max
    (continuous_const.min (((continuous_id.sub continuous_const).neg).div_const _))

private theorem antitone_elasticTightnessSecondDeriv (n : ℕ) :
    Antitone (elasticTightnessUtilitySecondDeriv n) := by
  intro a b hab
  simp only [elasticTightnessUtilitySecondDeriv]
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hdiv : -(b - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) ≤
      -(a - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  exact max_le_max le_rfl (min_le_min le_rfl hdiv)

private theorem hasDerivAt_elasticTightnessDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (elasticTightnessUtilityDeriv n) (elasticTightnessUtilitySecondDeriv n x) x := by
  have hc := continuous_elasticTightnessSecondDeriv n
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt
  unfold elasticTightnessUtilityDeriv
  exact hd.const_add (1 + 1 / (2 * ((n : ℝ) + 2)))

private theorem continuous_elasticTightnessDeriv (n : ℕ) :
    Continuous (elasticTightnessUtilityDeriv n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_elasticTightnessDeriv n x).continuousAt

private theorem hasDerivAt_elasticTightnessUtility (n : ℕ) (x : ℝ) :
    HasDerivAt (elasticTightnessUtility n) (elasticTightnessUtilityDeriv n x) x := by
  have hc := continuous_elasticTightnessDeriv n
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt

private theorem concaveOn_of_hasDerivAt_antitone {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hant : Antitone f') :
    ConcaveOn ℝ (Set.Ici 0) f := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hderiv : deriv f = f' := funext fun x => (hd x).deriv
  exact AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn (hderiv ▸ hant.antitoneOn _)

private theorem antitone_elasticTightnessDeriv (n : ℕ) :
    Antitone (elasticTightnessUtilityDeriv n) :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_elasticTightnessDeriv n) fun t => by
    simp only [elasticTightnessUtilitySecondDeriv]
    exact max_le (by norm_num) (min_le_left _ _)

theorem elasticTightness_smoothConcave (n : ℕ) :
    SmoothConcaveMarginalUtility (elasticTightnessUtility n)
      (elasticTightnessUtilityDeriv n) (elasticTightnessUtilitySecondDeriv n) where
  zero_at_zero := by simp [elasticTightnessUtility]
  concaveOn := concaveOn_of_hasDerivAt_antitone (hasDerivAt_elasticTightnessUtility n)
    (antitone_elasticTightnessDeriv n)
  concaveOn_deriv := concaveOn_of_hasDerivAt_antitone (hasDerivAt_elasticTightnessDeriv n)
    (antitone_elasticTightnessSecondDeriv n)
  hasDerivAt x _ := hasDerivAt_elasticTightnessUtility n x
  hasSecondDerivAt x _ := hasDerivAt_elasticTightnessDeriv n x

/-- Closed-form value of `elasticTightnessUtilityDeriv n x` on `[0, 1 - 1 / (n + 2)]`. -/
theorem elasticTightnessDeriv_eq_of_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 - 1 / ((n : ℝ) + 2)) :
    elasticTightnessUtilityDeriv n x = 1 + 1 / (2 * ((n : ℝ) + 2)) := by
  simp only [elasticTightnessUtilityDeriv]
  have hcongr : ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t =
      ∫ _t in (0 : ℝ)..x, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
    rw [Set.uIcc_of_le hx0] at ht
    simp only [elasticTightnessUtilitySecondDeriv]
    have hnn : 0 ≤ -(t - (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) :=
      div_nonneg (by linarith [ht.2]) (by positivity)
    rw [min_eq_left hnn, max_eq_right (by norm_num)]
  simp [hcongr]

/-- Closed-form value of `elasticTightnessUtilityDeriv n x` on `[1 - 1 / (n + 2), 1]`. -/
theorem elasticTightnessDeriv_eq_mid (n : ℕ) {x : ℝ}
    (hx1 : 1 - 1 / ((n : ℝ) + 2) ≤ x) (hx2 : x ≤ 1) :
    elasticTightnessUtilityDeriv n x =
      1 + 1 / (2 * ((n : ℝ) + 2)) -
        (x - (1 - 1 / ((n : ℝ) + 2))) ^ 2 / (2 * (1 / ((n : ℝ) + 2))) := by
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have h1mε : 0 ≤ 1 - ε := by
    have hle : ε ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hc := continuous_elasticTightnessSecondDeriv n
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - ε))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (1 - ε) x)).symm
  have hint1 : ∫ t in (0 : ℝ)..(1 - ε), elasticTightnessUtilitySecondDeriv n t = 0 := by
    have h0 := elasticTightnessDeriv_eq_of_le n h1mε le_rfl
    simp only [elasticTightnessUtilityDeriv] at h0; linarith
  have hint2 : ∫ t in (1 - ε)..x, elasticTightnessUtilitySecondDeriv n t =
      -(x - (1 - ε)) ^ 2 / (2 * ε) := by
    have hcongr : ∫ t in (1 - ε)..x, elasticTightnessUtilitySecondDeriv n t =
        ∫ t in (1 - ε)..x, (-(t - (1 - ε)) / ε) := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx1] at ht
      simp only [elasticTightnessUtilitySecondDeriv]
      change max (-1) (min 0 (-(t - (1 - ε)) / ε)) = -(t - (1 - ε)) / ε
      have hnp : -(t - (1 - ε)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hε.le
      have hge1 : -1 ≤ -(t - (1 - ε)) / ε := by rw [le_div_iff₀ hε]; linarith [ht.2]
      rw [min_eq_right hnp, max_eq_right hge1]
    rw [hcongr, intervalIntegral.integral_div, intervalIntegral.integral_neg,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable (1 - ε) x)
        intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  simp only [elasticTightnessUtilityDeriv]
  change (1 + 1 / (2 * ((n : ℝ) + 2))) +
    ∫ t in (0 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t =
    1 + 1 / (2 * ((n : ℝ) + 2)) - (x - (1 - ε)) ^ 2 / (2 * ε)
  rw [hadj, hint1, hint2]; ring

/-- Closed-form value `2 - x` of `elasticTightnessUtilityDeriv n x` on `[1, ∞)`. -/
theorem elasticTightnessDeriv_eq_of_ge_one (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    elasticTightnessUtilityDeriv n x = 2 - x := by
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have h_at1 : elasticTightnessUtilityDeriv n 1 = 1 := by
    have hm := elasticTightnessDeriv_eq_mid n (by linarith : 1 - ε ≤ 1) le_rfl
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [hm]; field_simp; ring
  have hc := continuous_elasticTightnessSecondDeriv n
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 1 x)).symm
  have hint2 : ∫ t in (1 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t = -(x - 1) := by
    have hcongr : ∫ t in (1 : ℝ)..x, elasticTightnessUtilitySecondDeriv n t =
        ∫ _t in (1 : ℝ)..x, (-1 : ℝ) := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      simp only [elasticTightnessUtilitySecondDeriv]
      change max (-1) (min 0 (-(t - (1 - ε)) / ε)) = -1
      have hle1 : -(t - (1 - ε)) / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith [ht.1]
      rw [min_eq_right (hle1.trans (by norm_num)), max_eq_left hle1]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  simp only [elasticTightnessUtilityDeriv] at h_at1 ⊢
  linarith

private theorem elasticTightnessUtility_one_ge_one (n : ℕ) :
    1 ≤ elasticTightnessUtility n 1 := by
  have hm := (((antitone_elasticTightnessDeriv n).antitoneOn _).intervalIntegral_bounds
    zero_le_one).1
  have h1 := elasticTightnessDeriv_eq_of_ge_one n le_rfl
  simp only [elasticTightnessUtility]; linarith

private theorem elasticTightnessUtility_one_le (n : ℕ) :
    elasticTightnessUtility n 1 ≤ 1 + 1 / (2 * ((n : ℝ) + 2)) := by
  have hm := (((antitone_elasticTightnessDeriv n).antitoneOn _).intervalIntegral_bounds
    zero_le_one).2
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h0 := elasticTightnessDeriv_eq_of_le n le_rfl (by linarith)
  simp only [elasticTightnessUtility]; linarith

/-- Closed-form step `elasticTightnessUtility n 2 = elasticTightnessUtility n 1 + 1 / 2`. -/
theorem elasticTightnessUtility_two_eq (n : ℕ) :
    elasticTightnessUtility n 2 = elasticTightnessUtility n 1 + 1 / 2 := by
  have hc := continuous_elasticTightnessDeriv n
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 1 2)).symm
  have hint12 : ∫ t in (1 : ℝ)..2, elasticTightnessUtilityDeriv n t = 1 / 2 := by
    have hcongr : ∫ t in (1 : ℝ)..2, elasticTightnessUtilityDeriv n t =
        ∫ t in (1 : ℝ)..2, (2 - t) := intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      exact elasticTightnessDeriv_eq_of_ge_one n ht.1
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 1 2), intervalIntegral.integral_const, integral_id]
    norm_num
  simp only [elasticTightnessUtility] at hadj ⊢
  linarith

/-- Zero latency on `Fin 1` for the elastic tightness family. -/
@[expose] def elasticZeroLatency (_ : Fin 1) (_ : ℝ) : ℝ := 0

theorem elasticZeroLatency_smoothConvex :
    SmoothConvexLatencies elasticZeroLatency elasticZeroLatency where
  zero_at_zero _ := rfl
  monotoneOn _ _ _ _ _ _ := le_rfl
  convexOn _ := ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ => by simp [elasticZeroLatency]⟩
  hasDerivAt _ x _ := hasDerivAt_const x 0

/-- `(p = 1, x = 1)` is a pure-strategy elastic Oligopoly Equilibrium for every `n : ℕ`. -/
theorem elasticTightness_isElasticOligopolyEquilibrium (n : ℕ) :
    IsElasticOligopolyEquilibrium (elasticTightnessUtilityDeriv n) elasticZeroLatency
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
  have hu1 : elasticTightnessUtilityDeriv n 1 = 1 := by
    rw [elasticTightnessDeriv_eq_of_ge_one n le_rfl]; norm_num
  refine ⟨fun _ => zero_le_one,
    ⟨fun _ => zero_le_one, fun _ _ => by simp [elasticZeroLatency, hu1],
      fun _ => by simp [elasticZeroLatency, hu1]⟩,
    fun i p' x' _ hw' => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [one_mul]
  rcases (hw'.1 0).eq_or_lt with hx0_z | hx0_pos
  · rw [← hx0_z, mul_zero]; exact zero_le_one
  have heff := hw'.2.1 0 hx0_pos
  simp only [elasticZeroLatency, zero_add, Function.update_self, Fin.sum_univ_one] at heff
  rw [heff]
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε : 0 < ε := by positivity
  have hhalf : 1 / (2 * ((n : ℝ) + 2)) = ε / 2 := by simp only [ε]; field_simp
  rcases le_or_gt (x' 0) (1 - ε) with hle_left | hgt_left
  · rw [elasticTightnessDeriv_eq_of_le n hx0_pos.le hle_left, hhalf]
    nlinarith [mul_le_mul_of_nonneg_left hle_left (by positivity : (0 : ℝ) ≤ 1 + ε / 2),
      sq_nonneg ε]
  · rcases le_or_gt (x' 0) 1 with hle_one | hgt_one
    · rw [elasticTightnessDeriv_eq_mid n hgt_left.le hle_one, hhalf]
      let s : ℝ := 1 - x' 0
      have hx_s : x' 0 = 1 - s := by simp [s]
      rw [hx_s]
      have hid : 2 * ε * (1 - (1 + ε / 2 - (1 - s - (1 - ε)) ^ 2 / (2 * ε)) * (1 - s)) =
          s ^ 2 * (1 + 2 * ε - s) := by field_simp; ring
      nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 + 2 * ε - s by simp only [s]; linarith)]
    · rw [elasticTightnessDeriv_eq_of_ge_one n hgt_one.le]
      nlinarith [sq_nonneg (x' 0 - 1)]

/-- `xS = 2` is an elastic social optimum for `elasticTightnessUtility n`. -/
theorem elasticTightness_isElasticSocialOptimum (n : ℕ) :
    IsElasticSocialOptimum (elasticTightnessUtility n) elasticZeroLatency
      (fun _ : Fin 1 => 2) := by
  have hu2 : elasticTightnessUtilityDeriv n 2 = 0 := by
    rw [elasticTightnessDeriv_eq_of_ge_one n (by norm_num)]; ring
  exact isElasticSocialOptimum_of_kkt (elasticTightness_smoothConcave n)
    elasticZeroLatency_smoothConvex (fun _ => by norm_num)
    (fun _ => by simp [elasticZeroLatency, hu2])
    (fun _ _ => by simp [elasticZeroLatency, hu2])

/-- **Asymptotic tightness of the `2 / 3` elastic-traffic bound** ([Ozdaglar and Srikant,
Theorem 22.4, p. 585][OzdaglarSrikant2007]): for every `δ > 0`, there exists `n : ℕ` whose checked
elastic Oligopoly Equilibrium `(p = 1, x = 1)` has elastic social surplus strictly below
`(2 / 3 + δ)` times the optimal elastic social surplus. -/
theorem elasticTightness_surplus_lt_two_thirds_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ,
      elasticSocialSurplus (elasticTightnessUtility n) elasticZeroLatency (fun _ : Fin 1 => 1) <
        (2 / 3 + δ) *
          elasticSocialSurplus (elasticTightnessUtility n) elasticZeroLatency
            (fun _ : Fin 1 => 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, ?_⟩
  simp only [elasticSocialSurplus, elasticZeroLatency, Fin.sum_univ_one, zero_mul, sub_zero,
    elasticTightnessUtility_two_eq]
  have hgt : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have hu1_ge : 1 ≤ elasticTightnessUtility n 1 := elasticTightnessUtility_one_ge_one n
  have hu1_le : elasticTightnessUtility n 1 ≤ 1 + 1 / (2 * ((n : ℝ) + 2)) :=
    elasticTightnessUtility_one_le n
  have h2 : 1 / (6 * ((n : ℝ) + 2)) < δ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : (1 / 3) * (1 / (2 * ((n : ℝ) + 2))) = 1 / (6 * ((n : ℝ) + 2)) := by
    have : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp; ring
  nlinarith

end ElasticTightnessFamily

end Cslib.GameTheory
