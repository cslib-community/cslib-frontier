/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism.Basic
public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism.NashEquilibrium
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelly's proportional allocation mechanism and the `3/4` efficiency theorem

A single infinitely divisible resource of capacity `C > 0` is shared among a finite set `ι` of
users with utility functions `U_i : [0, ∞) → ℝ` ([RoughgardenTardos2007], §17.2.4, pp. 452–454;
[Johari2007], §21.2, pp. 544–551; [Kelly1997]; [JohariTsitsiklis2004]). Under **Kelly's
proportional allocation mechanism**, each user `i` submits a nonnegative bid `w_i ≥ 0`, the
market-clearing price is `p = (∑_j w_j) / C` ([Johari2007], Eq. (21.4), p. 545), and user `i`
receives allocation `d_i = C · w_i / (∑_j w_j)` (with `d_i = 0` when `∑_j w_j = 0`;
[RoughgardenTardos2007], Eq. (17.1), p. 452) and quasilinear payoff `U_i(d_i) - w_i`
([RoughgardenTardos2007], Eq. (17.2), p. 453; [Johari2007], Eq. (21.11), p. 547).

When users are **price-taking**, a competitive equilibrium `(w, μ)` always exists for admissible
concave strictly increasing utilities (`IsAdmissibleUtility`, [Johari2007], Assumption 1, p. 545)
and maximizes aggregate social welfare `∑_i U_i(d_i)` over feasible allocations `SYSTEM`
([Johari2007], Theorem 21.1, pp. 546–547; [Kelly1997]). When users are **price-anticipating**
([RoughgardenTardos2007], Definition 17.5, p. 453) and `|ι| ≥ 2`, each user's single-variable
payoff is strictly concave and continuously differentiable whenever competing bids are positive
([RoughgardenTardos2007], Exercise 17.4, p. 459), every Nash equilibrium has at least two strictly
positive bids ([RoughgardenTardos2007], Exercise 17.5, p. 459), and the game admits a unique Nash
equilibrium `w`, whose allocation `d` uniquely solves the strictly concave potential problem `GAME`
maximizing `∑_i Û_i(d_i)` where
`Û_i(d_i) = (1 - d_i / C) U_i(d_i) + (1 / C) ∫_0^{d_i} U_i(z) dz` ([Johari2007], Theorem 21.2,
pp. 547–548; [JohariTsitsiklis2004]) and satisfies the corresponding variational inequality
([Johari2007], Corollary 21.3, p. 549).

The headline efficiency theorem of Johari and Tsitsiklis ([JohariTsitsiklis2004]; [Johari2007],
Theorem 21.4, pp. 549–551) shows that if each admissible utility satisfies `U_i(0) ≥ 0`, then every
Nash equilibrium achieves at least `3/4` of the maximum feasible aggregate utility (efficiency loss
at most `1/4`, i.e., price of anarchy at most `4/3`). Moreover, this constant `3/4` is tight: both
the `n`-user fixed-slope family `twoToOneLinearGame n` (`U_0(x) = 2x`, `U_i(x) = x`,
[RoughgardenTardos2007], Example 17.6, pp. 453–454, where user `0` gets allocation `n / (2n - 1)`
and Nash welfare `(3n - 1) / (2n - 1)` against optimal welfare `2`) and the `(n + 1)`-user family
`kellyTightGame n` achieve welfare ratio `3/4 + 1 / (4 (2 n - 1))`, approaching `3/4` arbitrarily
closely as `n → ∞`.

`IsAdmissibleUtility` requires concavity, strict monotonicity, and differentiability within
`[0, ∞)` (i.e., differentiability on `(0, ∞)` with a finite right derivative at `0`). This matches
Assumption 1 of [Johari2007], §21.2, p. 545, because continuity of the derivative on `[0, ∞)` is
automatic for differentiable concave functions (`IsAdmissibleUtility.continuousOn_derivWithin`).

`KellyGame.IsNashEquilibrium` maximizes quasilinear payoffs directly over nonnegative real bids
on `ι → ℝ` rather than wrapping `CostGame ι (fun _ => {t : ℝ // 0 ≤ t})`
(`CslibFrontier.GameTheory.Strategic.Basic`), keeping unilateral deviations and single-variable
convex calculus over `ℝ` subtype-free.

The formalization is organized into `KellyMechanism.Basic` (definitions, simplex KKT lemmas, and
competitive equilibrium without `MeasureTheory`), `KellyMechanism.NashEquilibrium` (`GAME`, payoff
concavity/differentiability, KKT characterization, and existence/uniqueness), and this module
(the `3/4` efficiency theorem and explicit tightness families).

## Main definitions

* `Cslib.GameTheory.IsAdmissibleUtility`: concave, strictly increasing utilities differentiable on
  `[0, ∞)` (Assumption 1 of [Johari2007], §21.2, p. 545).
* `Cslib.GameTheory.KellyGame`: a single-resource divisible allocation instance with fields
  `capacity` and `utility`.
* `Cslib.GameTheory.KellyGame.IsFeasibleAllocation`, `welfare`, `IsSocialOptimum`: the `SYSTEM`
  problem ([Johari2007], Eqs. (21.1)–(21.3), p. 545).
* `Cslib.GameTheory.KellyGame.price`, `allocation`, `payoff`: Kelly's proportional allocation rule.
* `Cslib.GameTheory.KellyGame.IsCompetitiveEquilibrium`: price-taking competitive equilibrium
  ([Johari2007], §21.2.1, p. 546).
* `Cslib.GameTheory.KellyGame.IsNashEquilibrium`: price-anticipating Nash equilibrium
  ([RoughgardenTardos2007], Definition 17.5, p. 453; [Johari2007], §21.2.2, p. 547).
* `Cslib.GameTheory.KellyGame.modifiedUtility`, `modifiedWelfare`, `IsGameOptimum`: the `GAME`
  optimization problem ([Johari2007], Eqs. (21.14)–(21.17), p. 548).
* `Cslib.GameTheory.KellyGame.kellyTightGame`, `Cslib.GameTheory.KellyGame.twoToOneLinearGame`:
  explicit linear tightness families approaching efficiency ratio `3/4` ([RoughgardenTardos2007],
  Example 17.6, pp. 453–454; [Johari2007], Theorem 21.4, pp. 549–551).

## Main results

* `Cslib.GameTheory.IsAdmissibleUtility.continuousOn_derivWithin`: automatic `C¹` continuity of
  admissible concave utilities on `[0, ∞)`.
* `Cslib.GameTheory.KellyGame.IsCompetitiveEquilibrium.isSocialOptimum`: every competitive
  equilibrium maximizes aggregate welfare (First Welfare Theorem).
* `Cslib.GameTheory.KellyGame.exists_isCompetitiveEquilibrium`: existence of a price-taking
  competitive equilibrium solving `SYSTEM` ([Johari2007], Theorem 21.1, pp. 546–547; [Kelly1997]),
  and `existsUnique_isCompetitiveEquilibrium_of_strictConcaveOn` for uniqueness under strict
  concavity.
* `Cslib.GameTheory.KellyGame.strictConcaveOn_payoff`,
  `Cslib.GameTheory.KellyGame.hasDerivWithinAt_payoff`,
  `Cslib.GameTheory.KellyGame.continuousOn_derivWithin_payoff`: strict concavity and continuous
  differentiability of a user's payoff in its own bid when competing bids are positive
  ([RoughgardenTardos2007], §17.2.4, p. 453 and Exercise 17.4, p. 459).
* `Cslib.GameTheory.KellyGame.IsNashEquilibrium.exists_two_pos_bids`: every Nash equilibrium has
  at least two strictly positive bids ([RoughgardenTardos2007], Exercise 17.5, p. 459;
  [Johari2007], Theorem 21.2, p. 548).
* `Cslib.GameTheory.KellyGame.isNashEquilibrium_iff_kkt`: first-order KKT characterization of
  price-anticipating Nash equilibria ([Johari2007], Eqs. (21.18)–(21.19), p. 548).
* `Cslib.GameTheory.KellyGame.existsUnique_isNashEquilibrium`: existence and uniqueness of the
  price-anticipating Nash equilibrium and equivalence with the unique maximizer of `GAME`
  ([Johari2007], Theorem 21.2, pp. 547–548; [JohariTsitsiklis2004]).
* `Cslib.GameTheory.KellyGame.IsNashEquilibrium.variational_inequality`: variational inequality
  characterizing the Nash allocation ([Johari2007], Corollary 21.3, p. 549).
* `Cslib.GameTheory.KellyGame.IsNashEquilibrium.three_fourths_welfare_le`: the Johari–Tsitsiklis
  `3/4` worst-case efficiency guarantee ([JohariTsitsiklis2004]; [Johari2007], Theorem 21.4,
  pp. 549–551).
* `Cslib.GameTheory.KellyGame.twoToOneLinearGame_spec`,
  `Cslib.GameTheory.KellyGame.exists_nash_welfare_lt_three_fourths_add`: exact `n / (2n - 1)`
  equilibrium analysis of Example 17.6 ([RoughgardenTardos2007], pp. 453–454) and tightness of `3/4`
  to within every `ε > 0` on linear utilities ([JohariTsitsiklis2004]; [Johari2007], Theorem 21.4,
  pp. 549–551).

## References

* [Johari2007]
* [JohariTsitsiklis2004]
* [Kelly1997]
* [RoughgardenTardos2007]
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory.KellyGame

/-! ### Johari–Tsitsiklis `3/4` worst-case efficiency theorem (Theorem 21.4) -/

section Efficiency

variable {ι : Type*} [Fintype ι]

/-- Linear core of the Johari–Tsitsiklis `3/4` bound: under the Nash first-order conditions for
nonnegative slopes `α_i`, `3/4 · ∑_i α_i x_i ≤ ∑_i α_i d_i`. -/
private theorem linear_three_fourths_bound [Nonempty ι] {C μ : ℝ} (hC : 0 < C)
    {α d x : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hd0 : ∀ i, 0 ≤ d i) (hsum_d : ∑ i, d i = C)
    (hle : ∀ i, α i * (1 - d i / C) ≤ μ) (heq : ∀ i, 0 < d i → α i * (1 - d i / C) = μ)
    (hx0 : ∀ i, 0 ≤ x i) (hsum_x : ∑ i, x i ≤ C) :
    3 / 4 * ∑ i, α i * x i ≤ ∑ i, α i * d i := by
  classical
  obtain ⟨k, hkmax⟩ := Finite.exists_max α
  have hopt_ub : ∑ i, α i * x i ≤ α k * C :=
    calc ∑ i, α i * x i
        ≤ ∑ i, α k * x i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hkmax i) (hx0 i)
      _ = α k * ∑ i, x i := (Finset.mul_sum ..).symm
      _ ≤ α k * C := mul_le_mul_of_nonneg_left hsum_x (hα k)
  have hterm_ge : ∀ i, μ * d i ≤ α i * d i := fun i => by
    rcases eq_or_lt_of_le (hd0 i) with h0 | hpos
    · rw [← h0, mul_zero, mul_zero]
    · have := heq i hpos
      have : 0 ≤ α i * (d i / C) := mul_nonneg (hα i) (div_nonneg (hd0 i) hC.le)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hd0 i)
  have herase : C - d k = ∑ i ∈ Finset.univ.erase k, d i := by
    linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)]
  have hrest_ge : μ * (C - d k) ≤ ∑ i ∈ Finset.univ.erase k, α i * d i :=
    calc μ * (C - d k)
        = ∑ i ∈ Finset.univ.erase k, μ * d i := by rw [herase, Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.univ.erase k, α i * d i := Finset.sum_le_sum fun i _ => hterm_ge i
  set z := d k / C
  have hdk_eq : d k = C * z := (mul_div_cancel₀ (d k) hC.ne').symm
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr <| (div_le_one hC).mpr <|
    hsum_d ▸ Finset.single_le_sum (fun i _ => hd0 i) (Finset.mem_univ k)
  have hrest_z : α k * C * (1 - z) ^ 2 ≤ μ * (C - d k) := by
    have hC1z : C - d k = C * (1 - z) := by
      rw [hdk_eq]
      ring
    rw [hC1z]
    have := mul_le_mul_of_nonneg_right (hle k) (mul_nonneg hC.le h1z)
    nlinarith
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => α i * d i) (Finset.mem_univ k)
  have hquad : 3 / 4 ≤ z + (1 - z) ^ 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
  calc 3 / 4 * ∑ i, α i * x i
      ≤ 3 / 4 * (α k * C) := by linarith
    _ ≤ (z + (1 - z) ^ 2) * (α k * C) := mul_le_mul_of_nonneg_right hquad (mul_nonneg (hα k) hC.le)
    _ = α k * (C * z) + α k * C * (1 - z) ^ 2 := by ring
    _ ≤ ∑ i, α i * d i := by
      rw [← hdk_eq]
      linarith

/-- **Johari–Tsitsiklis `3/4` worst-case efficiency theorem** ([JohariTsitsiklis2004];
[Johari2007], §21.2, Theorem 21.4): for positive capacity and admissible utilities with
`U_i(0) ≥ 0`, every price-anticipating Nash equilibrium `w` of Kelly's proportional allocation
mechanism achieves at least `3/4` of the aggregate welfare of any feasible allocation `x`. -/
theorem IsNashEquilibrium.three_fourths_welfare_le [DecidableEq ι] {G : KellyGame ι}
    (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    (hU0 : ∀ i, 0 ≤ G.utility i 0) {w : ι → ℝ} (hne : G.IsNashEquilibrium w)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    3 / 4 * G.welfare x ≤ G.welfare (G.allocation w) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [welfare]
  · obtain ⟨hw, _, hle, heq⟩ := (isNashEquilibrium_iff_kkt hC hU).mp hne
    set d := G.allocation w
    set α : ι → ℝ := fun i => derivWithin (G.utility i) (Ici 0) (d i)
    have hd0 : ∀ i, 0 ≤ d i := G.allocation_nonneg hC.le hw
    have hlin := linear_three_fourths_bound hC (fun i => ((hU i).derivWithin_pos (hd0 i)).le)
      hd0 (hne.sum_allocation_eq_capacity hC fun j => (hU j).strictMonoOn)
      hle heq hx.1 hx.2
    have hsum_x : G.welfare x ≤ G.welfare d + ∑ i, α i * x i - ∑ i, α i * d i := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        (hU i).le_add_derivWithin (hd0 i) (hx.1 i)
      simp only [welfare, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h ⊢
      linarith
    have hsum_0 : 0 ≤ G.welfare d - ∑ i, α i * d i := by
      simpa only [welfare, Finset.sum_sub_distrib] using
        Finset.sum_nonneg (s := Finset.univ) (f := fun i => G.utility i (d i) - α i * d i)
          fun i _ => by linarith [(hU i).le_add_derivWithin (hd0 i) le_rfl, hU0 i]
    linarith

end Efficiency

/-! ### Explicit tightness family approaching `3/4` -/

section Tightness

/-- The `(n + 1)`-user linear-utility Kelly game of capacity `1` with `U_0(x) = x` and
`U_i(x) = (n / (2 n - 1)) · x` for `i ≠ 0`. For `n ≥ 2`, its unique Nash equilibrium has welfare
`3/4 + 1 / (4 (2 n - 1))` against optimal welfare `1`. -/
@[expose] noncomputable def kellyTightGame (n : ℕ) : KellyGame (Fin (n + 1)) where
  capacity := 1
  utility := fun i x => if i = 0 then x else ((n : ℝ) / (2 * (n : ℝ) - 1)) * x

/-- The explicit Nash equilibrium bid vector for `kellyTightGame n`: `w_0 = 1/4` and
`w_i = 1 / (4 n)` for `i ≠ 0`. -/
@[expose] noncomputable def kellyTightBid (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then 1 / 4 else 1 / (4 * (n : ℝ))

/-- Every positive-slope linear utility `x ↦ a * x` (`0 < a`) satisfies `IsAdmissibleUtility`. -/
theorem isAdmissibleUtility_linear {a : ℝ} (ha : 0 < a) :
    IsAdmissibleUtility (fun x => a * x) where
  concaveOn := ⟨convex_Ici 0, fun x _ y _ p q _ _ _ => by
    simp only [smul_eq_mul]
    linarith⟩
  strictMonoOn := fun _ _ _ _ hxy => mul_lt_mul_of_pos_left hxy ha
  differentiableOn := (differentiable_id.const_mul a).differentiableOn

/-- Right-sided derivative on `[0, ∞)` of a linear function `t ↦ a * t` at `0 ≤ x`. -/
theorem derivWithin_linear {a x : ℝ} (hx : 0 ≤ x) :
    derivWithin (fun t : ℝ => a * t) (Ici 0) x = a := by
  have hd : HasDerivWithinAt (fun t : ℝ => a * t) a (Ici 0) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).hasDerivWithinAt
  exact hd.derivWithin (uniqueDiffOn_Ici 0 x hx)

/-- Exact equilibrium and efficiency analysis of `kellyTightGame n` for `n ≥ 2`: admissible linear
utilities, unique Nash equilibrium `kellyTightBid n`, optimal welfare `1`, and Nash welfare
`3/4 + 1 / (4 (2 n - 1))`. -/
theorem kellyTightGame_spec {n : ℕ} (hn : 2 ≤ n) :
    (∀ i, IsAdmissibleUtility ((kellyTightGame n).utility i)) ∧
    (∀ i, (kellyTightGame n).utility i 0 = 0) ∧
    (kellyTightGame n).IsNashEquilibrium (kellyTightBid n) ∧
    (kellyTightGame n).IsSocialOptimum (Pi.single (M := fun _ => ℝ) (0 : Fin (n + 1)) 1) ∧
    (kellyTightGame n).welfare (Pi.single (M := fun _ => ℝ) (0 : Fin (n + 1)) 1) = 1 ∧
    (kellyTightGame n).welfare ((kellyTightGame n).allocation (kellyTightBid n)) =
      3 / 4 + 1 / (4 * (2 * (n : ℝ) - 1)) := by
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by cast_linarith
  have hslope_le : (n : ℝ) / (2 * (n : ℝ) - 1) ≤ 1 := (div_le_one h2n1_pos).mpr (by cast_linarith)
  have hu_eq : ∀ i, (kellyTightGame n).utility i =
      fun t => (if i = 0 then 1 else (n : ℝ) / (2 * (n : ℝ) - 1)) * t := fun i =>
    funext fun _ => by
      dsimp only [kellyTightGame]
      split_ifs <;> ring
  have hU : ∀ i, IsAdmissibleUtility ((kellyTightGame n).utility i) := fun i =>
    hu_eq i ▸ isAdmissibleUtility_linear (by split_ifs <;> positivity)
  have hU0 : ∀ i, (kellyTightGame n).utility i 0 = 0 := fun i => by simp [hu_eq i]
  have hcard_erase : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hsum_bid : ∑ j : Fin (n + 1), kellyTightBid n j = 1 / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
      Finset.sum_eq_card_nsmul (b := 1 / (4 * (n : ℝ))) fun j hj => by
        simp [kellyTightBid, Finset.ne_of_mem_erase hj],
      hcard_erase, nsmul_eq_mul]
    simp only [kellyTightBid, ↓reduceIte]
    field_simp
    ring
  have halloc0 : (kellyTightGame n).allocation (kellyTightBid n) 0 = 1 / 2 := by
    rw [KellyGame.allocation, hsum_bid]
    simp only [kellyTightGame, kellyTightBid, ↓reduceIte]
    norm_num
  have halloc_ne : ∀ i : Fin (n + 1), i ≠ 0 →
      (kellyTightGame n).allocation (kellyTightBid n) i = 1 / (2 * (n : ℝ)) := fun i hi => by
    rw [KellyGame.allocation, hsum_bid]
    simp only [kellyTightGame, kellyTightBid, hi, ↓reduceIte]
    field_simp
    ring
  have hne : (kellyTightGame n).IsNashEquilibrium (kellyTightBid n) := by
    rw [isNashEquilibrium_iff_kkt (by simp [kellyTightGame] : 0 < (kellyTightGame n).capacity) hU]
    have herase : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, kellyTightBid n j := fun i => by
      have hlt : kellyTightBid n i < 1 / 2 := by
        dsimp only [kellyTightBid]
        split_ifs
        exacts [by norm_num, one_div_lt_one_div_of_lt zero_lt_two (by linarith)]
      linarith [Finset.add_sum_erase Finset.univ (kellyTightBid n) (Finset.mem_univ i)]
    have hfoc : ∀ i, derivWithin ((kellyTightGame n).utility i) (Ici 0)
        ((kellyTightGame n).allocation (kellyTightBid n) i) *
        (1 - (kellyTightGame n).allocation (kellyTightBid n) i / (kellyTightGame n).capacity) =
        (kellyTightGame n).price (kellyTightBid n) := fun i => by
      rw [show (kellyTightGame n).price (kellyTightBid n) = 1 / 2 from by
        simp only [KellyGame.price, kellyTightGame, hsum_bid, div_one], hu_eq i]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [halloc0, derivWithin_linear (by norm_num)]
        norm_num [kellyTightGame]
      · rw [halloc_ne i hi, derivWithin_linear (by positivity)]
        simp only [kellyTightGame, hi, ↓reduceIte, div_one]
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        rw [div_mul_eq_mul_div, div_eq_iff h2n1_pos.ne']
        field_simp [hn0]
    refine ⟨fun i => ?_, herase, fun i => (hfoc i).le, fun i _ => hfoc i⟩
    dsimp only [kellyTightBid]
    split_ifs <;> positivity
  set opt : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) 1
  have hopt_welfare : (kellyTightGame n).welfare opt = 1 := by
    rw [KellyGame.welfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
      Finset.sum_eq_zero fun i hi => by
        simp only [opt, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), hU0 i]]
    simp [kellyTightGame, opt]
  have hopt : (kellyTightGame n).IsSocialOptimum opt := by
    refine ⟨⟨fun i => by by_cases hi : i = 0 <;> simp [opt, hi],
      by simp [kellyTightGame, opt]⟩, fun x hx => ?_⟩
    rw [hopt_welfare]
    calc (kellyTightGame n).welfare x
        ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => by
          dsimp only [kellyTightGame]
          split_ifs
          exacts [le_rfl, mul_le_of_le_one_left (hx.1 i) hslope_le]
      _ ≤ 1 := hx.2
  have hne_welfare :
      (kellyTightGame n).welfare ((kellyTightGame n).allocation (kellyTightBid n)) =
        3 / 4 + 1 / (4 * (2 * (n : ℝ) - 1)) := by
    rw [KellyGame.welfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
      Finset.sum_eq_card_nsmul (b := (n : ℝ) / (2 * (n : ℝ) - 1) * (1 / (2 * (n : ℝ))))
        fun i hi => by
          rw [halloc_ne i (Finset.ne_of_mem_erase hi)]
          simp [kellyTightGame, Finset.ne_of_mem_erase hi],
      hcard_erase, nsmul_eq_mul, halloc0]
    simp only [kellyTightGame, ↓reduceIte]
    field_simp [h2n1_pos.ne']
    ring
  exact ⟨hU, hU0, hne, hopt, hopt_welfare, hne_welfare⟩

/-- **Tightness of the `3/4` efficiency bound** ([JohariTsitsiklis2004]; [Johari2007], §21.2,
Theorem 21.4): for every `ε > 0`, there exists a finite linear-utility Kelly game whose unique
Nash equilibrium achieves strictly less than `(3/4 + ε)` times the optimal social welfare. -/
theorem exists_nash_welfare_lt_three_fourths_add {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : KellyGame (Fin (n + 1))) (w x : Fin (n + 1) → ℝ),
      0 < G.capacity ∧
      (∀ i, IsAdmissibleUtility (G.utility i)) ∧
      (∀ i, 0 ≤ G.utility i 0) ∧
      G.IsNashEquilibrium w ∧
      G.IsSocialOptimum x ∧
      0 < G.welfare x ∧
      G.welfare (G.allocation w) < (3 / 4 + ε) * G.welfare x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (8 * ε) + 1)
  set n := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  obtain ⟨hU, hU0, hne, hopt, hopt_w, hne_w⟩ := kellyTightGame_spec hn2
  refine ⟨n, kellyTightGame n, kellyTightBid n, Pi.single (M := fun _ => ℝ) 0 1,
    by simp [kellyTightGame], hU, fun i => (hU0 i).ge, hne, hopt, by linarith, ?_⟩
  rw [hopt_w, hne_w, mul_one, add_lt_add_iff_left, div_lt_iff₀ (by cast_linarith only [hn2])]
  have h2 : 1 < ((n : ℝ) - 1) * (8 * ε) :=
    (div_lt_iff₀ (by positivity)).mp (by cast_linarith only [hN, show N ≤ n from le_max_left N 2])
  nlinarith

/-- The `n`-user fixed-slope linear resource allocation game of [RoughgardenTardos2007],
Example 17.6 (pp. 453–454): capacity `1`, user `0` has utility `U_0(x) = 2 * x`, and all other
`n - 1` users have utility `U_i(x) = x`. -/
@[expose] def twoToOneLinearGame (n : ℕ) : KellyGame (Fin n) where
  capacity := 1
  utility := fun i x => if i.val = 0 then 2 * x else x

/-- The unique Nash equilibrium bid vector for `twoToOneLinearGame n` (`n ≥ 2`):
`b_0 = 2 n (n - 1) / (2 n - 1)^2` and `b_i = 2 (n - 1) / (2 n - 1)^2` for `i ≠ 0`
([RoughgardenTardos2007], Example 17.6, pp. 453–454). -/
@[expose] noncomputable def twoToOneLinearBid (n : ℕ) : Fin n → ℝ :=
  fun i =>
    if i.val = 0 then 2 * (n : ℝ) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2
    else 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2

/-- **Exact equilibrium and efficiency analysis of Example 17.6** ([RoughgardenTardos2007],
§17.2.4, pp. 453–454): for `n ≥ 2` users with `C = 1`, `U_0(x) = 2 x`, and `U_i(x) = x` (`i ≠ 0`),
the unique Nash equilibrium `twoToOneLinearBid n` allocates `n / (2n - 1)` to user `0` and
`1 / (2n - 1)` to each remaining user, attaining welfare `(3n - 1) / (2n - 1)` against optimal
welfare `2` (efficiency ratio `3 / 4 + 1 / (4 (2n - 1)) → 3 / 4`). -/
theorem twoToOneLinearGame_spec {n : ℕ} (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    (∀ i, IsAdmissibleUtility ((twoToOneLinearGame n).utility i)) ∧
    (twoToOneLinearGame n).IsNashEquilibrium (twoToOneLinearBid n) ∧
    (∀ w, (twoToOneLinearGame n).IsNashEquilibrium w → w = twoToOneLinearBid n) ∧
    (twoToOneLinearGame n).allocation (twoToOneLinearBid n) i₀ = (n : ℝ) / (2 * (n : ℝ) - 1) ∧
    (∀ i : Fin n, i ≠ i₀ →
      (twoToOneLinearGame n).allocation (twoToOneLinearBid n) i = 1 / (2 * (n : ℝ) - 1)) ∧
    (twoToOneLinearGame n).IsSocialOptimum (Pi.single (M := fun _ => ℝ) i₀ 1) ∧
    (twoToOneLinearGame n).welfare (Pi.single (M := fun _ => ℝ) i₀ 1) = 2 ∧
    (twoToOneLinearGame n).welfare
        ((twoToOneLinearGame n).allocation (twoToOneLinearBid n)) =
      (3 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
  intro i₀
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by cast_linarith
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by cast_linarith
  have hi0_iff (i : Fin n) : i.val = 0 ↔ i = i₀ := by simp [i₀, Fin.ext_iff]
  have hutil (i : Fin n) : (twoToOneLinearGame n).utility i =
      fun x => (if i = i₀ then (2 : ℝ) else 1) * x := funext fun x => by
    simp [twoToOneLinearGame, ← hi0_iff i]
  have hU : ∀ i : Fin n, IsAdmissibleUtility ((twoToOneLinearGame n).utility i) := fun i =>
    hutil i ▸ isAdmissibleUtility_linear (by split_ifs <;> positivity)
  have hcard_cast : ((Finset.univ.erase i₀).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hB : ∑ j : Fin n, twoToOneLinearBid n j = 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_eq_card_nsmul (b := 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2) fun j hj => by
        have hne : j.val ≠ 0 := mt (hi0_iff j).mp (Finset.ne_of_mem_erase hj)
        simp [twoToOneLinearBid, hne],
      nsmul_eq_mul, hcard_cast]
    simp only [twoToOneLinearBid, i₀, ↓reduceIte]
    field_simp [hden.ne']
    ring
  have halloc0 : (twoToOneLinearGame n).allocation (twoToOneLinearBid n) i₀ =
      (n : ℝ) / (2 * (n : ℝ) - 1) := by
    rw [KellyGame.allocation, hB]
    simp only [twoToOneLinearGame, twoToOneLinearBid, i₀, ↓reduceIte, one_mul]
    field_simp [hden.ne', hnm1.ne']
  have halloc_ne : ∀ i : Fin n, i ≠ i₀ →
      (twoToOneLinearGame n).allocation (twoToOneLinearBid n) i = 1 / (2 * (n : ℝ) - 1) := by
    intro i hi
    have hne : i.val ≠ 0 := mt (hi0_iff i).mp hi
    rw [KellyGame.allocation, hB]
    simp only [twoToOneLinearGame, twoToOneLinearBid, hne, ↓reduceIte, one_mul]
    field_simp [hden.ne', hnm1.ne']
  have hne : (twoToOneLinearGame n).IsNashEquilibrium (twoToOneLinearBid n) := by
    rw [isNashEquilibrium_iff_kkt (by simp [twoToOneLinearGame]) hU]
    have her : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, twoToOneLinearBid n j := fun i => by
      have hlt : twoToOneLinearBid n i < ∑ j : Fin n, twoToOneLinearBid n j := by
        rw [hB]
        dsimp only [twoToOneLinearBid]
        split_ifs
        all_goals rw [div_lt_div_iff₀ (pow_pos hden 2) hden]
        all_goals cast_nlinarith
      linarith [Finset.add_sum_erase Finset.univ (twoToOneLinearBid n) (Finset.mem_univ i)]
    have hnn : ∀ i, 0 ≤ twoToOneLinearBid n i := fun i => by
      dsimp only [twoToOneLinearBid]
      split_ifs <;> positivity
    have hfoc : ∀ i,
        derivWithin ((twoToOneLinearGame n).utility i) (Ici 0)
            ((twoToOneLinearGame n).allocation (twoToOneLinearBid n) i) *
          (1 - (twoToOneLinearGame n).allocation (twoToOneLinearBid n) i /
            (twoToOneLinearGame n).capacity) =
          (twoToOneLinearGame n).price (twoToOneLinearBid n) := fun i => by
      rw [show (twoToOneLinearGame n).price (twoToOneLinearBid n) =
          2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) from by
            simp [KellyGame.price, twoToOneLinearGame, hB],
        hutil i,
        derivWithin_linear
          ((twoToOneLinearGame n).allocation_nonneg (by simp [twoToOneLinearGame]) hnn i)]
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [halloc0]
        simp only [twoToOneLinearGame, ↓reduceIte, div_one]
        field_simp [hden.ne']
        ring
      · rw [halloc_ne i hi]
        simp only [twoToOneLinearGame, hi, ↓reduceIte, div_one]
        field_simp [hden.ne']
        ring
    exact ⟨hnn, her, fun i => (hfoc i).le, fun i _ => hfoc i⟩
  have huniq : ∀ w, (twoToOneLinearGame n).IsNashEquilibrium w → w = twoToOneLinearBid n := by
    obtain ⟨wStar, _, hwStar_uniq⟩ :=
      (existsUnique_isNashEquilibrium (G := twoToOneLinearGame n) (by simpa using hn)
        (by simp [twoToOneLinearGame]) hU).1
    intro w hw
    rw [hwStar_uniq w hw, hwStar_uniq _ hne]
  have hopt_w : (twoToOneLinearGame n).welfare (Pi.single (M := fun _ => ℝ) i₀ 1) = 2 := by
    rw [KellyGame.welfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun i hi => by
        have hne_i := Finset.ne_of_mem_erase hi
        simp [twoToOneLinearGame, Pi.single_eq_of_ne hne_i, mt (hi0_iff i).mp hne_i]]
    simp [twoToOneLinearGame, i₀]
  have hopt : (twoToOneLinearGame n).IsSocialOptimum (Pi.single (M := fun _ => ℝ) i₀ 1) := by
    refine ⟨⟨fun i => by by_cases hi : i = i₀ <;> simp [hi],
      by simp [twoToOneLinearGame]⟩, fun x hx => ?_⟩
    rw [hopt_w]
    calc (twoToOneLinearGame n).welfare x
        ≤ ∑ i, 2 * x i := Finset.sum_le_sum fun i _ => by
          dsimp only [twoToOneLinearGame]
          split_ifs <;> linarith [hx.1 i]
      _ = 2 * ∑ i, x i := (Finset.mul_sum ..).symm
      _ ≤ 2 := by linarith [show ∑ i, x i ≤ 1 from hx.2]
  have hne_w : (twoToOneLinearGame n).welfare
      ((twoToOneLinearGame n).allocation (twoToOneLinearBid n)) =
      (3 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
    rw [KellyGame.welfare, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), halloc0,
      Finset.sum_eq_card_nsmul (b := 1 / (2 * (n : ℝ) - 1)) fun i hi => by
        have hne_i := Finset.ne_of_mem_erase hi
        rw [halloc_ne i hne_i]
        simp [twoToOneLinearGame, mt (hi0_iff i).mp hne_i],
      nsmul_eq_mul, hcard_cast]
    simp only [twoToOneLinearGame, i₀, ↓reduceIte]
    field_simp [hden.ne']
    ring
  exact ⟨hU, hne, huniq, halloc0, halloc_ne, hopt, hopt_w, hne_w⟩

end Tightness

end Cslib.GameTheory.KellyGame
