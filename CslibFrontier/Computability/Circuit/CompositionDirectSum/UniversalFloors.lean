/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Threshold.ParkPham
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-cover split bounds and monotone outer-combiner advantage

Original combinatorial and Boolean-analysis lemmas supporting negation-limited lower-bound
pipelines (no circuit or oracle-hybrid model is assumed in this file; cited context is labeled
explicitly below):

* **Exponential–logarithmic endpoint bounds:** `rho_mul_logb_inv_le`, the real constant check
  `1 / (exp 1 * log 2) ≤ 5327 / 10000 < 1` (`inv_exp_one_mul_log_two_le`), and the endpoint
  monotonicity bound `ρ₁ log₂(A / ρ₁) ≤ (1 / 2) log₂(2 A)` on `(0, 1 / 2]` when `exp 1 ≤ 2 A`
  (`endpoint_rho_log_bound`).
* **Combinatorial small-cover split:** packages a cardinality-bounded `p₀`-small cover via the
  canonical `Cslib.Threshold.IsCover` / `Cslib.Threshold.coverCost` / `Cslib.Threshold.IsSmall`
  definitions (`BoundedSmallCover`, bridging to `Cslib.Threshold.IsSmall` via
  `BoundedSmallCover.isSmall`; see `CslibFrontier.Foundations.Combinatorics.Threshold.ParkPham` for
  the Kahn–Kalai / Park–Pham threshold theorem [ParkPham2024, Theorem 1.1] establishing cover
  existence). Given such a cover hypothesis, proves the unconditional cover-split union bound
  `(5 / 4) * Q^(2 w) ≤ (1 / p₀)^s₀` under `(2 w)`-wise `Q`-spreadness
  (`cover_split_bound_of_smallCover`), its base-2 logarithmic corollary
  (`cover_split_logb_of_smallCover`), and the ratio bound `2 w log₂ Q / log₂(2 A) ≤ mEff` assuming
  `s₀ / 2 ≤ mEff * ρ₁` (`cover_ratio_of_smallCover`).
* **Boundary `Δ_g(p) = 1` characterization for `OR_m` and threshold advantage bounds:** `OR_m` is
  the unique monotone combiner (with `g 0^m = false`) attaining the trivial upper cap
  `Δ_g(p) ≤ 1 - p ≤ 1`, which occurs only at the degenerate point `p = 0`
  (`singleWitnessAdv_eq_one_iff`). At fixed `p > 0`, `OR_m` does not maximize `Δ_g(p)` among
  monotone combiners (`singleWitnessAdv_or3_lt_threshold3_2`: at `m = 3, p = 1 / 2`,
  `Δ_{OR_3}(1/2) = 1/8 < 1/4 = Δ_{Thr_2^3}(1/2)`). For every symmetric threshold combiner
  `Thr_k^m` (`2 ≤ k ≤ m`, `0 ≤ p ≤ 1`), `Δ_{Thr_k^m}(p) ≤ (1 - 1 / m)^m < 1 / e`. Conversely,
  pre-planting `k - 1` true coordinates restricts `Thr_k^m` to `OR_{m - k + 1}`.

## Main definitions

* `Cslib.Circuits.CompositionDirectSum.BoundedSmallCover`: hypothesis bundle witnessing a
  cardinality-bounded `p₀`-small cover in terms of canonical `Cslib.Threshold.IsCover` and
  `Cslib.Threshold.coverCost`.
* `Cslib.Circuits.CompositionDirectSum.orFn`, `Cslib.Circuits.CompositionDirectSum.andFn`,
  `Cslib.Circuits.CompositionDirectSum.norFn`, `Cslib.Circuits.CompositionDirectSum.nandFn`:
  canonical Boolean outer combiners.
* `Cslib.Circuits.CompositionDirectSum.pivotalCount`,
  `Cslib.Circuits.CompositionDirectSum.singleWitnessAdv`,
  `Cslib.Circuits.CompositionDirectSum.thresholdPeak`: single-witness pivotal count, product-law
  advantage, and threshold peak value.

## Main results

* `Cslib.Circuits.CompositionDirectSum.rho_mul_logb_inv_le`,
  `Cslib.Circuits.CompositionDirectSum.inv_exp_one_mul_log_two_le`: `ρ * log₂(1 / ρ) ≤ 1 / (e ln 2)`
  and certified real bound `1 / (exp 1 * log 2) ≤ 5327 / 10000 < 1`.
* `Cslib.Circuits.CompositionDirectSum.endpoint_rho_log_bound`: tight endpoint bound
  `ρ₁ log₂(A / ρ₁) ≤ (1 / 2) log₂(2 A)` on `(0, 1 / 2]`.
* `Cslib.Circuits.CompositionDirectSum.BoundedSmallCover.isSmall`,
  `Cslib.Circuits.CompositionDirectSum.cover_split_bound_of_smallCover`,
  `Cslib.Circuits.CompositionDirectSum.cover_split_logb_of_smallCover`,
  `Cslib.Circuits.CompositionDirectSum.cover_ratio_of_smallCover`: bridge to canonical
  `Cslib.Threshold.IsSmall`, combinatorial cover split at `2 w` under `(2 w)`-wise `Q`-spreadness,
  and size-bound ratio consequence.
* `Cslib.Circuits.CompositionDirectSum.singleWitnessAdv_eq_one_iff`: `OR_m` is the unique monotone
  combiner (with `g 0^m = false`) attaining the trivial cap `Δ_g(p) = 1`, which forces `p = 0`.
* `Cslib.Circuits.CompositionDirectSum.singleWitnessAdv_or3_lt_threshold3_2`: counterexample at
  `m = 3, p = 1 / 2` showing `OR_3` does not maximize `Δ_g(p)` at fixed `p > 0`.
* `Cslib.Circuits.CompositionDirectSum.singleWitnessAdv_threshold`,
  `Cslib.Circuits.CompositionDirectSum.thresholdPeak_strict_step`,
  `Cslib.Circuits.CompositionDirectSum.thresholdAdv_le_one_sub_inv_pow`,
  `Cslib.Circuits.CompositionDirectSum.thresholdAdv_lt_inv_exp`: exact threshold advantage formula,
  strict peak antitonicity, and strict `< 1 / e` upper bound for all `2 ≤ k ≤ m`.
* `Cslib.Circuits.CompositionDirectSum.threshold_preplant_restrict_eq_or`: pre-planting `k - 1`
  witnesses restricts `Thr_k^m` to `OR_{m - k + 1}`.

## References

* [J. Park, H. T. Pham, *A proof of the Kahn–Kalai conjecture*][ParkPham2024], Theorem 1.1.
* L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete 56(2):229–237,
  1981.
-/
public section

namespace Cslib.Circuits.CompositionDirectSum

open Finset Cslib

/-! ### Elementary exponential-logarithmic inequalities -/

/-- On `[1, ∞)`, `u ↦ u * exp (-u)` is antitone. -/
theorem mul_exp_neg_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * Real.exp (-b) ≤ a * Real.exp (-a) := by
  have h1 : b - a + 1 ≤ Real.exp (b - a) := Real.add_one_le_exp (b - a)
  have h2 : b ≤ a * Real.exp (b - a) := by
    nlinarith [Real.exp_pos (b - a)]
  have h3 : b * Real.exp (-b) ≤ a * Real.exp (b - a) * Real.exp (-b) :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-b)))
  rw [mul_assoc, ← Real.exp_add] at h3
  simpa [show b - a + -b = -a by ring] using h3

/-- For `0 < ρ`, `ρ * log₂(1 / ρ) ≤ 1 / (e ln 2)`. -/
theorem rho_mul_logb_inv_le {ρ : ℝ} (hρ0 : 0 < ρ) :
    ρ * Real.logb 2 (1 / ρ) ≤ 1 / (Real.exp 1 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.logb 2 (1 / ρ) = (-Real.log ρ) / Real.log 2 := by
    rw [Real.logb, one_div, Real.log_inv]
  rw [hlog]
  have hu := Real.mul_exp_neg_le_exp_neg_one (-Real.log ρ)
  rw [neg_neg, Real.exp_log hρ0, Real.exp_neg] at hu
  have hmul : ρ * (-Real.log ρ) ≤ (Real.exp 1)⁻¹ := by linarith
  calc ρ * ((-Real.log ρ) / Real.log 2)
      = (ρ * (-Real.log ρ)) / Real.log 2 := by ring
    _ ≤ (Real.exp 1)⁻¹ / Real.log 2 := div_le_div_of_nonneg_right hmul (le_of_lt hlog2)
    _ = 1 / (Real.exp 1 * Real.log 2) := by field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hlog2]

/-- Tight endpoint bound for the Park–Pham cover split: when `exp 1 ≤ 2 * A` and
`0 < ρ₁ ≤ 1 / 2`, `ρ₁ * log₂(A / ρ₁) ≤ (1 / 2) * log₂(2 * A)`. -/
theorem endpoint_rho_log_bound {A ρ₁ : ℝ} (hA : Real.exp 1 ≤ 2 * A)
    (hρ0 : 0 < ρ₁) (hρle : ρ₁ ≤ 1 / 2) :
    ρ₁ * Real.logb 2 (A / ρ₁) ≤ (1 / 2 : ℝ) * Real.logb 2 (2 * A) := by
  have hApos : 0 < A := by linarith [Real.exp_pos 1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 1 ≤ Real.log (2 * A) := by
    have := Real.log_le_log (Real.exp_pos 1) hA
    simpa [Real.log_exp] using this
  have hab : Real.log (2 * A) ≤ Real.log (A / ρ₁) := by
    apply Real.log_le_log (by positivity)
    exact (le_div_iff₀ hρ0).mpr (by nlinarith)
  have hant := mul_exp_neg_antitone ha hab
  have he1 : Real.exp (-Real.log (A / ρ₁)) = ρ₁ / A := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have he2 : Real.exp (-Real.log (2 * A)) = 1 / (2 * A) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  rw [he1, he2] at hant
  have hscaled : ρ₁ * Real.log (A / ρ₁) ≤ (1 / 2 : ℝ) * Real.log (2 * A) := by
    have hmul := mul_le_mul_of_nonneg_left hant (le_of_lt hApos)
    have hL : A * (Real.log (A / ρ₁) * (ρ₁ / A)) = ρ₁ * Real.log (A / ρ₁) := by
      field_simp [ne_of_gt hApos]
    have hR : A * (Real.log (2 * A) * (1 / (2 * A))) = (1 / 2 : ℝ) * Real.log (2 * A) := by
      field_simp [ne_of_gt hApos]
    linarith
  simp only [Real.logb]
  calc ρ₁ * (Real.log (A / ρ₁) / Real.log 2)
      = (ρ₁ * Real.log (A / ρ₁)) / Real.log 2 := by ring
    _ ≤ ((1 / 2 : ℝ) * Real.log (2 * A)) / Real.log 2 :=
        div_le_div_of_nonneg_right hscaled (le_of_lt hlog2)
    _ = (1 / 2 : ℝ) * (Real.log (2 * A) / Real.log 2) := by ring

/-- Certified real bound via rational proxies: `(65 / 24 : ℝ) ≤ exp 1`, the 4-term `atanh(1 / 3)`
partial sum is at most `log 2`, and `1 / (exp 1 * log 2) ≤ 5327 / 10000 < 1`. -/
theorem inv_exp_one_mul_log_two_le :
    (65 / 24 : ℝ) ≤ Real.exp 1 ∧
      (∑ k ∈ range 4, (2 : ℝ) / ((2 * k + 1 : ℝ) * (3 : ℝ) ^ (2 * k + 1))) ≤ Real.log 2 ∧
      1 / (Real.exp 1 * Real.log 2) ≤ 5327 / 10000 ∧
      1 / (Real.exp 1 * Real.log 2) < 1 := by
  have he : (65 / 24 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hln : (∑ k ∈ range 4, (2 : ℝ) / ((2 * k + 1 : ℝ) * (3 : ℝ) ^ (2 * k + 1))) ≤
      Real.log 2 := by
    have hsum :
        (∑ k ∈ range 4, (2 : ℝ) / ((2 * k + 1 : ℝ) * (3 : ℝ) ^ (2 * k + 1))) <
          6931471803 / 10000000000 := by
      norm_num [Finset.sum_range_succ]
    linarith [Real.log_two_gt_d9]
  have hrat : (1 : ℝ) / ((65 / 24 : ℝ) *
      (∑ k ∈ range 4, (2 : ℝ) / ((2 * k + 1 : ℝ) * (3 : ℝ) ^ (2 * k + 1)))) ≤ 5327 / 10000 := by
    norm_num [Finset.sum_range_succ]
  have hden_pos : (0 : ℝ) < (65 / 24 : ℝ) *
      (∑ k ∈ range 4, (2 : ℝ) / ((2 * k + 1 : ℝ) * (3 : ℝ) ^ (2 * k + 1))) := by
    norm_num [Finset.sum_range_succ]
  have hprod : (65 / 24 : ℝ) *
      (∑ k ∈ range 4, (2 : ℝ) / ((2 * k + 1 : ℝ) * (3 : ℝ) ^ (2 * k + 1))) ≤
      Real.exp 1 * Real.log 2 :=
    mul_le_mul he hln (by norm_num [Finset.sum_range_succ]) (le_of_lt (Real.exp_pos 1))
  have hle : 1 / (Real.exp 1 * Real.log 2) ≤ 5327 / 10000 :=
    le_trans (one_div_le_one_div_of_le hden_pos hprod) hrat
  exact ⟨he, hln, hle, by linarith⟩

/-! ### Small-cover split lemma (via canonical `Cslib.Threshold.IsCover` / `coverCost`) -/

/-- Hypothesis bundle witnessing a cardinality-bounded `p₀`-small cover of `family` in terms of
canonical `Cslib.Threshold.IsCover` and `Cslib.Threshold.coverCost` (see
`CslibFrontier.Foundations.Combinatorics.Threshold.ParkPham` for the Kahn–Kalai / Park–Pham
threshold theorem [ParkPham2024, Theorem 1.1] proving cover existence). This structure packages a
cover hypothesis on `cover`; it does not assert existence of a cover for an arbitrary `family`, nor
does it restrict the cardinalities of sets in `family`. -/
structure BoundedSmallCover (N s₀ : ℕ) (family : Finset (Finset (Fin N))) (p₀ : ℝ) where
  /-- The covering family `G`. -/
  cover : Finset (Finset (Fin N))
  /-- Every set in `G` has cardinality between `1` and `s₀`. -/
  hCard : ∀ S ∈ cover, 1 ≤ S.card ∧ S.card ≤ s₀
  /-- `cover` covers `family` (`Cslib.Threshold.IsCover`). -/
  hCovers : Cslib.Threshold.IsCover cover family
  /-- The `p₀`-cover cost of `cover` is at most `1 / 2` (`Cslib.Threshold.coverCost`). -/
  hWeight : Cslib.Threshold.coverCost p₀ cover ≤ (1 / 2 : ℝ)

/-- Every `BoundedSmallCover` witnesses canonical `Cslib.Threshold.IsSmall p₀ family`. -/
theorem BoundedSmallCover.isSmall {N s₀ : ℕ} {family : Finset (Finset (Fin N))} {p₀ : ℝ}
    (C : BoundedSmallCover N s₀ family p₀) : Cslib.Threshold.IsSmall p₀ family :=
  ⟨C.cover, C.hCovers, C.hWeight⟩

/-- Concrete non-vacuous proper-cover inhabitant of `BoundedSmallCover` (`N = 4, s₀ = 1`,
`p₀ = 1 / 4`, with `cover = {{0}, {2}} ≠ {{0, 1}, {2, 3}} = family`). -/
noncomputable def exampleBoundedSmallCover :
    BoundedSmallCover 4 1 ({{(0 : Fin 4), 1}, {(2 : Fin 4), 3}} : Finset _) (1 / 4) where
  cover := {{(0 : Fin 4)}, {(2 : Fin 4)}}
  hCard := by
    intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl <;> decide
  hCovers := by
    intro W hW
    simp only [mem_insert, mem_singleton] at hW
    rcases hW with rfl | rfl
    · exact ⟨{(0 : Fin 4)}, by simp, by decide⟩
    · exact ⟨{(2 : Fin 4)}, by simp, by decide⟩
  hWeight := by
    unfold Cslib.Threshold.coverCost
    norm_num [Finset.sum_pair (by decide : ({(0 : Fin 4)} : Finset (Fin 4)) ≠ {(2 : Fin 4)})]

/-- Unconditional combinatorial cover-split bound: splitting a `BoundedSmallCover` `G = G₁ ⊔ G₂` at
cardinality `2 w` under `(2 w)`-wise `Q`-spreadness when `2 ≤ Q * p₀` forces
`(5 / 4) * Q^(2 w) ≤ (1 / p₀)^s₀`. -/
theorem cover_split_bound_of_smallCover {N s₀ w : ℕ} {family : Finset (Finset (Fin N))}
    {μ : Finset (Fin N) → ℝ} {Q p₀ : ℝ}
    (C : BoundedSmallCover N s₀ family p₀)
    (hw : 1 ≤ w) (hμ_nonneg : ∀ W, 0 ≤ μ W)
    (hMass : (7 / 8 : ℝ) ≤ ∑ W ∈ family, μ W)
    (hQ_pos : 0 < Q) (hp0_pos : 0 < p₀) (hp0_le : p₀ ≤ 1)
    (hQp0 : 2 ≤ Q * p₀)
    (hSpread : ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ 2 * w →
      ∑ W ∈ univ.filter (fun W => U ⊆ W), μ W ≤ Q⁻¹ ^ U.card) :
    (5 / 4 : ℝ) * Q ^ (2 * w) ≤ (1 / p₀) ^ s₀ := by
  let G1 := C.cover.filter (fun S => S.card ≤ 2 * w)
  let G2 := C.cover.filter (fun S => 2 * w < S.card)
  have hG_union : G1 ∪ G2 = C.cover := by
    ext S
    simp only [G1, G2, mem_union, mem_filter]
    constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS
      by_cases h : S.card ≤ 2 * w
      · exact Or.inl ⟨hS, h⟩
      · exact Or.inr ⟨hS, by omega⟩
  have hG_disj : Disjoint G1 G2 := by
    rw [Finset.disjoint_filter]
    intro S _ h1 h2
    omega
  -- Union bound over the cover
  have hunion : ∑ W ∈ family, μ W ≤
      ∑ S ∈ C.cover, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W := by
    have hsub : family ⊆ C.cover.biUnion (fun S => univ.filter (fun W => S ⊆ W)) := by
      intro W hW
      rcases C.hCovers W hW with ⟨S, hS, hSW⟩
      exact mem_biUnion.mpr ⟨S, hS, by simp [hSW]⟩
    have hbi : ∀ (s : Finset (Finset (Fin N))),
        ∑ W ∈ s.biUnion (fun S => univ.filter (fun W => S ⊆ W)), μ W ≤
          ∑ S ∈ s, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : ∑ W ∈ (univ.filter (fun W => a ⊆ W)) ∪
            s'.biUnion (fun S => univ.filter (fun W => S ⊆ W)), μ W ≤
            (∑ W ∈ univ.filter (fun W => a ⊆ W), μ W) +
              ∑ W ∈ s'.biUnion (fun S => univ.filter (fun W => S ⊆ W)), μ W := by
          have hui := Finset.sum_union_inter (f := μ)
            (s₁ := univ.filter (fun W => a ⊆ W))
            (s₂ := s'.biUnion (fun S => univ.filter (fun W => S ⊆ W)))
          have hinter : 0 ≤ ∑ W ∈ (univ.filter (fun W => a ⊆ W)) ∩
              s'.biUnion (fun S => univ.filter (fun W => S ⊆ W)), μ W :=
            Finset.sum_nonneg fun W _ => hμ_nonneg W
          linarith
        linarith
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => hμ_nonneg W)
      (hbi C.cover)
  have hsplit : ∑ S ∈ C.cover, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W =
      (∑ S ∈ G1, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W) +
        (∑ S ∈ G2, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W) := by
    rw [← hG_union, Finset.sum_union hG_disj]
  -- Bound G1 via Q^(-|S|) <= (1/2) * p0^|S|
  have hG1 : ∑ S ∈ G1, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W ≤ (1 / 4 : ℝ) := by
    have hterm : ∀ S ∈ G1, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W ≤
        (1 / 2 : ℝ) * p₀ ^ S.card := by
      intro S hS
      have hSm : S ∈ C.cover := (mem_filter.mp hS).1
      have hSle : S.card ≤ 2 * w := (mem_filter.mp hS).2
      have hSge : 1 ≤ S.card := (C.hCard S hSm).1
      have hsp := hSpread S hSge hSle
      have hinv : Q⁻¹ ≤ (1 / 2 : ℝ) * p₀ := by
        have : (2 : ℝ) * Q⁻¹ ≤ p₀ := by
          have := mul_le_mul_of_nonneg_left hQp0 (inv_nonneg.mpr (le_of_lt hQ_pos))
          have hcancel : Q⁻¹ * (Q * p₀) = p₀ := by field_simp [ne_of_gt hQ_pos]
          linarith
        linarith
      have hpow : Q⁻¹ ^ S.card ≤ ((1 / 2 : ℝ) * p₀) ^ S.card :=
        pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hQ_pos)) hinv S.card
      have hhalf : (1 / 2 : ℝ) ^ S.card ≤ (1 / 2 : ℝ) := by
        cases hcard : S.card with
        | zero => omega
        | succ k =>
          rw [pow_succ']
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
      calc ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W
          ≤ Q⁻¹ ^ S.card := hsp
        _ ≤ ((1 / 2 : ℝ) * p₀) ^ S.card := hpow
        _ = (1 / 2 : ℝ) ^ S.card * p₀ ^ S.card := mul_pow _ _ _
        _ ≤ (1 / 2 : ℝ) * p₀ ^ S.card := mul_le_mul_of_nonneg_right hhalf (by positivity)
    calc ∑ S ∈ G1, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W
        ≤ ∑ S ∈ G1, (1 / 2 : ℝ) * p₀ ^ S.card := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * ∑ S ∈ G1, p₀ ^ S.card := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * ∑ S ∈ C.cover, p₀ ^ S.card := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left C.hWeight (by norm_num)
      _ = (1 / 4 : ℝ) := by norm_num
  -- Lower bound G2 mass >= 5/8
  have hG2_lb : (5 / 8 : ℝ) ≤ ∑ S ∈ G2, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W := by
    linarith
  -- Upper bound each term in G2 by Q^(-2w)
  have hG2_ub : ∑ S ∈ G2, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W ≤
      (G2.card : ℝ) * Q⁻¹ ^ (2 * w) := by
    have hterm : ∀ S ∈ G2, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W ≤ Q⁻¹ ^ (2 * w) := by
      intro S hS
      have hgt : 2 * w < S.card := (mem_filter.mp hS).2
      obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq (le_of_lt hgt)
      have hfilt : univ.filter (fun W => S ⊆ W) ⊆ univ.filter (fun W => U ⊆ W) := by
        intro W hW
        simp only [mem_filter, mem_univ, true_and] at hW ⊢
        exact Subset.trans hUS hW
      calc ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W
          ≤ ∑ W ∈ univ.filter (fun W => U ⊆ W), μ W :=
            Finset.sum_le_sum_of_subset_of_nonneg hfilt fun W _ _ => hμ_nonneg W
        _ ≤ Q⁻¹ ^ U.card := hSpread U (by omega) (by omega)
        _ = Q⁻¹ ^ (2 * w) := by rw [hUcard]
    calc ∑ S ∈ G2, ∑ W ∈ univ.filter (fun W => S ⊆ W), μ W
        ≤ ∑ _S ∈ G2, Q⁻¹ ^ (2 * w) := Finset.sum_le_sum hterm
      _ = (G2.card : ℝ) * Q⁻¹ ^ (2 * w) := by simp
  -- Bound |G2| * p0^s0 <= 1/2
  have hG2_card : (G2.card : ℝ) * p₀ ^ s₀ ≤ (1 / 2 : ℝ) := by
    have hterm : ∀ S ∈ G2, p₀ ^ s₀ ≤ p₀ ^ S.card := by
      intro S hS
      have hSle : S.card ≤ s₀ := (C.hCard S (mem_filter.mp hS).1).2
      exact pow_le_pow_of_le_one (le_of_lt hp0_pos) hp0_le hSle
    calc (G2.card : ℝ) * p₀ ^ s₀
        = ∑ _S ∈ G2, p₀ ^ s₀ := by simp
      _ ≤ ∑ S ∈ G2, p₀ ^ S.card := Finset.sum_le_sum hterm
      _ ≤ ∑ S ∈ C.cover, p₀ ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (1 / 2 : ℝ) := C.hWeight
  -- Combine: 5/8 <= (1/2) * p0^(-s0) * Q^(-2w)
  have hcomb : (5 / 8 : ℝ) * (Q ^ (2 * w) * p₀ ^ s₀) ≤ (1 / 2 : ℝ) := by
    have h1 : (5 / 8 : ℝ) * Q ^ (2 * w) ≤ (G2.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (le_trans hG2_lb hG2_ub)
        (pow_nonneg (le_of_lt hQ_pos) (2 * w))
      have hcancel : (G2.card : ℝ) * Q⁻¹ ^ (2 * w) * Q ^ (2 * w) = (G2.card : ℝ) := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hQ_pos), one_pow, mul_one]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hp0_pos) s₀)
    linarith
  have hp0_pow_pos : 0 < p₀ ^ s₀ := pow_pos hp0_pos s₀
  rw [one_div, inv_pow]
  have hle1 : (5 / 4 : ℝ) * Q ^ (2 * w) * p₀ ^ s₀ ≤ 1 := by linarith
  calc (5 / 4 : ℝ) * Q ^ (2 * w)
      = ((5 / 4 : ℝ) * Q ^ (2 * w) * p₀ ^ s₀) * (p₀ ^ s₀)⁻¹ := by
        field_simp [ne_of_gt hp0_pow_pos]
    _ ≤ 1 * (p₀ ^ s₀)⁻¹ := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (le_of_lt hp0_pow_pos))
    _ = (p₀ ^ s₀)⁻¹ := one_mul _

/-- Logarithmic consequence of `cover_split_bound_of_smallCover`:
`2 w log₂ Q ≤ s₀ log₂(A / ρ₁)`. -/
theorem cover_split_logb_of_smallCover {N s₀ w : ℕ} {family : Finset (Finset (Fin N))}
    {μ : Finset (Fin N) → ℝ} {Q A ρ₁ : ℝ}
    (C : BoundedSmallCover N s₀ family (ρ₁ / A))
    (hw : 1 ≤ w) (hμ_nonneg : ∀ W, 0 ≤ μ W)
    (hMass : (7 / 8 : ℝ) ≤ ∑ W ∈ family, μ W)
    (hQ_pos : 0 < Q) (hA_pos : 0 < A) (hρ1_pos : 0 < ρ₁) (hρ1_le_A : ρ₁ ≤ A)
    (hQp0 : 2 ≤ Q * (ρ₁ / A))
    (hSpread : ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ 2 * w →
      ∑ W ∈ univ.filter (fun W => U ⊆ W), μ W ≤ Q⁻¹ ^ U.card) :
    (2 * (w : ℝ)) * Real.logb 2 Q ≤ (s₀ : ℝ) * Real.logb 2 (A / ρ₁) := by
  have hp0_pos : 0 < ρ₁ / A := div_pos hρ1_pos hA_pos
  have hp0_le : ρ₁ / A ≤ 1 := (div_le_one hA_pos).mpr hρ1_le_A
  have hmain := cover_split_bound_of_smallCover C hw hμ_nonneg hMass hQ_pos hp0_pos hp0_le hQp0
    hSpread
  have hweak : Q ^ (2 * w) ≤ (A / ρ₁) ^ s₀ := by
    have hinv : 1 / (ρ₁ / A) = A / ρ₁ := by field_simp [ne_of_gt hA_pos, ne_of_gt hρ1_pos]
    rw [hinv] at hmain
    have hpos : 0 < Q ^ (2 * w) := pow_pos hQ_pos _
    linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hQ_pos _) hweak
  rw [Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  exact hlog

/-- Bridge lemma composing `cover_split_logb_of_smallCover` and `endpoint_rho_log_bound` with the
median-weight size bound `(s₀ : ℝ) / 2 ≤ mEff * ρ₁` (from Markov's inequality): any
`(2 w)`-wise `Q`-spread witness distribution covered by a `BoundedSmallCover` at `p₀ = ρ₁ / A`
satisfies `2 * w * log₂ Q / log₂(2 * A) ≤ mEff`. -/
theorem cover_ratio_of_smallCover {N s₀ w : ℕ} {family : Finset (Finset (Fin N))}
    {μ : Finset (Fin N) → ℝ} {Q A ρ₁ mEff : ℝ}
    (C : BoundedSmallCover N s₀ family (ρ₁ / A))
    (hw : 1 ≤ w) (hμ_nonneg : ∀ W, 0 ≤ μ W)
    (hMass : (7 / 8 : ℝ) ≤ ∑ W ∈ family, μ W)
    (hQ_pos : 0 < Q) (hA_exp : Real.exp 1 ≤ 2 * A)
    (hρ1_pos : 0 < ρ₁) (hρ1_le_half : ρ₁ ≤ 1 / 2)
    (hQp0 : 2 ≤ Q * (ρ₁ / A))
    (hSpread : ∀ U : Finset (Fin N), 1 ≤ U.card → U.card ≤ 2 * w →
      ∑ W ∈ univ.filter (fun W => U ⊆ W), μ W ≤ Q⁻¹ ^ U.card)
    (hmEff_nonneg : 0 ≤ mEff)
    (hSizeBound : (s₀ : ℝ) / 2 ≤ mEff * ρ₁) :
    (2 * (w : ℝ)) * Real.logb 2 Q / Real.logb 2 (2 * A) ≤ mEff := by
  have hA_gt_one : 1 < A := by linarith [Real.exp_one_gt_d9]
  have hA_pos : 0 < A := by linarith
  have hρ1_le_A : ρ₁ ≤ A := by linarith
  have hsplit := cover_split_logb_of_smallCover C hw hμ_nonneg hMass hQ_pos hA_pos hρ1_pos
    hρ1_le_A hQp0 hSpread
  have hlog_nonneg : 0 ≤ Real.logb 2 (A / ρ₁) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hρ1_pos).mpr hρ1_le_A)
  have hlog2A_pos : 0 < Real.logb 2 (2 * A) := Real.logb_pos (by norm_num) (by linarith)
  have hend := endpoint_rho_log_bound hA_exp hρ1_pos hρ1_le_half
  rw [div_le_iff₀ hlog2A_pos]
  calc (2 * (w : ℝ)) * Real.logb 2 Q
      ≤ (s₀ : ℝ) * Real.logb 2 (A / ρ₁) := hsplit
    _ ≤ (2 * mEff * ρ₁) * Real.logb 2 (A / ρ₁) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
    _ = (2 * mEff) * (ρ₁ * Real.logb 2 (A / ρ₁)) := by ring
    _ ≤ (2 * mEff) * ((1 / 2 : ℝ) * Real.logb 2 (2 * A)) :=
        mul_le_mul_of_nonneg_left hend (by linarith)
    _ = mEff * Real.logb 2 (2 * A) := by ring

/-! ### Boundary `Δ = 1` characterization for `OR_m` and monotone outer-combiner advantage -/

/-- `m`-bit Boolean disjunction `OR_m`. -/
@[expose] def orFn (m : ℕ) : BooleanFunction m :=
  fun u => decide (∃ j : Fin m, u j = true)

/-- `m`-bit Boolean conjunction `AND_m`. -/
@[expose] def andFn (m : ℕ) : BooleanFunction m :=
  fun u => decide (∀ j : Fin m, u j = true)

/-- `m`-bit Boolean joint denial `NOR_m = ¬OR_m`. -/
@[expose] def norFn (m : ℕ) : BooleanFunction m :=
  fun u => !(orFn m u)

/-- `m`-bit Boolean Sheffer stroke `NAND_m = ¬AND_m`. -/
@[expose] def nandFn (m : ℕ) : BooleanFunction m :=
  fun u => !(andFn m u)

/-- `orFn m` is monotone. -/
theorem monotone_orFn (m : ℕ) : Monotone (orFn m) := by
  intro u v huv
  rw [Bool.le_iff_imp]
  intro h
  simp only [orFn, decide_eq_true_eq] at h ⊢
  rcases h with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have := huv j
  rw [hj] at this
  exact Bool.eq_true_of_true_le this

/-- `orFn m` equals `Cslib.threshold m 1`. -/
theorem orFn_eq_threshold_one (m : ℕ) : orFn m = Cslib.threshold m 1 := by
  funext u
  simp only [orFn, Cslib.threshold, BitString.weight]
  by_cases h : ∃ j : Fin m, u j = true
  · rcases h with ⟨j, hj⟩
    have hpos : 1 ≤ (univ.filter fun i : Fin m => u i = true).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    simp only [show ∃ i : Fin m, u i = true from ⟨j, hj⟩, decide_true, hpos]
  · have hempty : (univ.filter fun j : Fin m => u j = true) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hj
      exact h ⟨j, hj⟩
    simp [h, hempty]

/-- Upward pivotal count `|{j : u j = false ∧ g (update u j true) = true}|`. -/
@[expose] def pivotalCount {m : ℕ} (g : BooleanFunction m) (u : BitString m) : ℕ :=
  (univ.filter fun j : Fin m => u j = false ∧ g (Function.update u j true) = true).card

/-- Single-witness product-law planting advantage
`Δ_g(p) = (1 / m) * E_{u ~ μ_p^{⊗m}}[piv(g, u) · 1[g(u) = false]]`. -/
@[expose] def singleWitnessAdv {m : ℕ} (g : BooleanFunction m) (p : ℚ) : ℚ :=
  if m = 0 then 0
  else
    ((1 : ℚ) / (m : ℚ)) *
      ∑ u : BitString m,
        if g u = false then
          p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) * (pivotalCount g u : ℚ)
        else 0

/-- For any monotone `g` with `g 0^m = false`, `pivotalCount g 0^m = m` iff `g = orFn m`. -/
theorem pivotalCount_zero_eq_iff_or {m : ℕ} {g : BooleanFunction m}
    (hg : Monotone g) (hg0 : g (fun _ => false) = false) :
    pivotalCount g (fun _ => false) = m ↔ g = orFn m := by
  constructor
  · intro heq
    have hall : ∀ j : Fin m, g (Function.update (fun _ => false) j true) = true := by
      have hcard : (univ.filter fun j : Fin m =>
          (fun _ : Fin m => false) j = false ∧
            g (Function.update (fun _ => false) j true) = true) = univ :=
        Finset.eq_univ_of_card _ (by simpa [pivotalCount] using heq)
      intro j
      have : j ∈ univ.filter (fun j : Fin m =>
          (fun _ : Fin m => false) j = false ∧
            g (Function.update (fun _ => false) j true) = true) := by
        rw [hcard]; exact mem_univ j
      exact (mem_filter.mp this).2.2
    funext u
    by_cases hu : ∃ j : Fin m, u j = true
    · rcases hu with ⟨j, hj⟩
      have hle : Function.update (fun _ : Fin m => false) j true ≤ u := by
        intro i
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      have hgt := hg hle
      rw [hall j] at hgt
      have hgu : g u = true := Bool.eq_true_of_true_le hgt
      simp [orFn, hgu, show ∃ i : Fin m, u i = true from ⟨j, hj⟩]
    · have hu0 : u = fun _ => false := by
        funext j
        cases h : u j
        · rfl
        · exact absurd ⟨j, h⟩ hu
      subst hu0
      simp [orFn, hg0]
  · rintro rfl
    have hfilt : (univ.filter fun j : Fin m =>
        (fun _ : Fin m => false) j = false ∧
          orFn m (Function.update (fun _ => false) j true) = true) = univ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, iff_true, orFn, decide_eq_true_eq]
      exact ⟨j, by simp⟩
    rw [pivotalCount, hfilt, card_univ, Fintype.card_fin]

/-- `pivotalCount g u ≤ m - weight u` for every `g` and `u`. -/
theorem pivotalCount_le_sub_weight {m : ℕ} (g : BooleanFunction m) (u : BitString m) :
    pivotalCount g u ≤ m - BitString.weight u := by
  have hcf : (univ.filter fun j : Fin m => u j = false).card = m - BitString.weight u := by
    simpa using BitString.card_filter_eq_false_eq_card_sub_weight u
  rw [← hcf]
  apply Finset.card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.1

/-- Binomial-weight sum of `(m - weight u)` under `μ_p^{⊗m}` equals `m * (1 - p)`. -/
private theorem sum_prob_mul_sub_weight (m : ℕ) (p : ℚ) :
    ∑ u : BitString m,
        p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) *
          ((m - BitString.weight u : ℕ) : ℚ) =
      (m : ℚ) * (1 - p) := by
  have hby_w :
      ∑ u : BitString m,
          p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) *
            ((m - BitString.weight u : ℕ) : ℚ) =
        ∑ k ∈ range (m + 1),
          ((m.choose k : ℚ) * p ^ k * (1 - p) ^ (m - k) * ((m - k : ℕ) : ℚ)) := by
    have hpart : (univ : Finset (BitString m)) =
        (range (m + 1)).biUnion
          (fun k => univ.filter fun u : BitString m => BitString.weight u = k) := by
      ext u
      simp only [mem_univ, mem_biUnion, mem_range, mem_filter, true_and, true_iff]
      exact ⟨BitString.weight u, Nat.lt_succ_of_le (by simpa using BitString.weight_le u), rfl⟩
    rw [hpart, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      have hcard :
          (univ.filter fun u : BitString m => BitString.weight u = k).card = m.choose k := by
        simpa using BitString.card_filter_weight_eq (ι := Fin m) k
      calc ∑ u ∈ univ.filter (fun u : BitString m => BitString.weight u = k),
              p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) *
                ((m - BitString.weight u : ℕ) : ℚ)
          = ∑ _u ∈ univ.filter (fun u : BitString m => BitString.weight u = k),
              p ^ k * (1 - p) ^ (m - k) * ((m - k : ℕ) : ℚ) := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [(mem_filter.mp hu).2]
        _ = (m.choose k : ℚ) * p ^ k * (1 - p) ^ (m - k) * ((m - k : ℕ) : ℚ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro u _ ha hb
      exact hab (ha.symm.trans hb)
  rw [hby_w]
  cases m with
  | zero => simp
  | succ m' =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ k ∈ range (m' + 1),
        (((m' + 1).choose k : ℚ) * p ^ k * (1 - p) ^ (m' + 1 - k) * ((m' + 1 - k : ℕ) : ℚ)) =
          ((m' + 1 : ℕ) : ℚ) * (1 - p) * ((m'.choose k : ℚ) * p ^ k * (1 - p) ^ (m' - k)) := by
      intro k hk
      have hkle : k ≤ m' := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hchoose : (m' + 1).choose k * (m' + 1 - k) = (m' + 1) * m'.choose k := by
        have hsym := Nat.choose_symm (by omega : k ≤ m' + 1)
        have hsym2 := Nat.choose_symm hkle
        have := Nat.add_one_mul_choose_eq m' (m' - k)
        rw [show m' - k + 1 = m' + 1 - k by omega] at this
        rw [hsym, hsym2] at this
        linarith
      have hchoose_q : ((m' + 1).choose k : ℚ) * ((m' + 1 - k : ℕ) : ℚ) =
          ((m' + 1 : ℕ) : ℚ) * (m'.choose k : ℚ) := by exact_mod_cast hchoose
      have hpow : (1 - p) ^ (m' + 1 - k) = (1 - p) * (1 - p) ^ (m' - k) := by
        rw [show m' + 1 - k = (m' - k) + 1 by omega, pow_succ']
      rw [hpow]
      linear_combination (p ^ k * (1 - p) ^ (m' - k) * (1 - p)) * hchoose_q
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbinom : ∑ k ∈ range (m' + 1), (m'.choose k : ℚ) * p ^ k * (1 - p) ^ (m' - k) = 1 := by
      have h := add_pow p (1 - p) m'
      simp only [add_sub_cancel, one_pow] at h
      calc ∑ k ∈ range (m' + 1), (m'.choose k : ℚ) * p ^ k * (1 - p) ^ (m' - k)
          = ∑ k ∈ range (m' + 1), p ^ k * (1 - p) ^ (m' - k) * (m'.choose k : ℚ) := by
            apply Finset.sum_congr rfl; intro k _; ring
        _ = 1 := h.symm
    rw [hbinom, mul_one]

/-- Universal upper bound `Δ_g(p) ≤ 1 - p` for every Boolean function `g` and `p ∈ [0, 1]`. -/
theorem singleWitnessAdv_le_one_sub {m : ℕ} (hm : 1 ≤ m) (g : BooleanFunction m)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleWitnessAdv g p ≤ 1 - p := by
  have hm0 : m ≠ 0 := by omega
  have hmq : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  simp only [singleWitnessAdv, hm0, ↓reduceIte]
  have hsum :
      ∑ u : BitString m,
          (if g u = false then
            p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) * (pivotalCount g u : ℚ)
          else 0) ≤
        ∑ u : BitString m,
          p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) *
            ((m - BitString.weight u : ℕ) : ℚ) := by
    apply Finset.sum_le_sum
    intro u _
    have hprob : 0 ≤ p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    split_ifs
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pivotalCount_le_sub_weight g u)) hprob
    · exact mul_nonneg hprob (Nat.cast_nonneg _)
  rw [sum_prob_mul_sub_weight] at hsum
  calc ((1 : ℚ) / (m : ℚ)) * _
      ≤ ((1 : ℚ) / (m : ℚ)) * ((m : ℚ) * (1 - p)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 - p := by field_simp [ne_of_gt hmq]

/-- Universal bound `Δ_g(p) ≤ 1` for every `p ∈ [0, 1]`. -/
theorem singleWitnessAdv_le_one {m : ℕ} (g : BooleanFunction m) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : singleWitnessAdv g p ≤ 1 := by
  cases m with
  | zero => simp [singleWitnessAdv]
  | succ m' => linarith [singleWitnessAdv_le_one_sub (by omega : 1 ≤ m' + 1) g hp0 hp1]

/-- Boundary cap characterization: for `m ≥ 1`, monotone `g` with `g 0^m = false`, and `p ∈ [0, 1]`,
`OR_m` is the unique monotone combiner attaining the trivial cap `Δ_g(p) = 1`, which happens only
at `p = 0` (at fixed `p > 0`, `OR_m` does not maximize `Δ_g(p)`; see
`singleWitnessAdv_or3_lt_threshold3_2`). -/
theorem singleWitnessAdv_eq_one_iff {m : ℕ} (hm : 1 ≤ m) {g : BooleanFunction m}
    (hg : Monotone g) (hg0 : g (fun _ => false) = false)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleWitnessAdv g p = 1 ↔ p = 0 ∧ g = orFn m := by
  have hm0 : m ≠ 0 := by omega
  have hmq : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro heq
    have hle := singleWitnessAdv_le_one_sub hm g hp0 hp1
    have hpz : p = 0 := by linarith
    subst hpz
    refine ⟨rfl, ?_⟩
    simp only [singleWitnessAdv, hm0, ↓reduceIte, sub_zero, one_pow, mul_one] at heq
    rw [Finset.sum_eq_single (fun _ : Fin m => false)] at heq
    · have hw0 : BitString.weight (fun _ : Fin m => false) = 0 := by simp [BitString.weight]
      simp only [hg0, ↓reduceIte, hw0, pow_zero, one_mul] at heq
      have hpiv : (pivotalCount g (fun _ => false) : ℚ) = (m : ℚ) := by
        field_simp [ne_of_gt hmq] at heq
        linarith
      exact (pivotalCount_zero_eq_iff_or hg hg0).mp (Nat.cast_injective hpiv)
    · intro u _ hne
      have hwpos : 0 < BitString.weight u := by
        by_contra h0
        push Not at h0
        have : u = fun _ => false := by
          funext j
          cases h : u j
          · rfl
          · have : j ∈ univ.filter (fun i : Fin m => u i = true) := by simp [h]
            have := Finset.card_pos.mpr ⟨j, this⟩
            simp only [BitString.weight] at h0
            omega
        exact hne this
      simp [zero_pow (by omega : BitString.weight u ≠ 0)]
    · intro hnot; exact absurd (mem_univ _) hnot
  · rintro ⟨rfl, rfl⟩
    simp only [singleWitnessAdv, hm0, ↓reduceIte, sub_zero, one_pow, mul_one]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · have hw0 : BitString.weight (fun _ : Fin m => false) = 0 := by simp [BitString.weight]
      have hor0 : orFn m (fun _ => false) = false := by simp [orFn]
      have hpiv := (pivotalCount_zero_eq_iff_or (monotone_orFn m) hor0).mpr rfl
      simp only [hor0, ↓reduceIte, hw0, pow_zero, one_mul, hpiv]
      field_simp [ne_of_gt hmq]
    · intro u _ hne
      have hwpos : 0 < BitString.weight u := by
        by_contra h0
        push Not at h0
        have : u = fun _ => false := by
          funext j
          cases h : u j
          · rfl
          · have : j ∈ univ.filter (fun i : Fin m => u i = true) := by simp [h]
            have := Finset.card_pos.mpr ⟨j, this⟩
            simp only [BitString.weight] at h0
            omega
        exact hne this
      simp [zero_pow (by omega : BitString.weight u ≠ 0)]
    · intro hnot; exact absurd (mem_univ _) hnot

/-! ### Exact closed-form `Thr_k^m` advantage and universal `< 1 / e` theorem -/

/-- Exact single-witness advantage of `Thr_k^m` for `1 ≤ k ≤ m`:
`Δ_{Thr_k^m}(p) = C(m - 1, k - 1) * p^(k - 1) * (1 - p)^(m - k + 1)`. -/
theorem singleWitnessAdv_threshold {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (p : ℚ) :
    singleWitnessAdv (Cslib.threshold m k) p =
      ((m - 1).choose (k - 1) : ℚ) * p ^ (k - 1) * (1 - p) ^ (m - k + 1) := by
  have hm0 : m ≠ 0 := by omega
  have hmq : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  simp only [singleWitnessAdv, hm0, ↓reduceIte]
  have hterm : ∀ u : BitString m,
      (if Cslib.threshold m k u = false then
        p ^ BitString.weight u * (1 - p) ^ (m - BitString.weight u) *
          (pivotalCount (Cslib.threshold m k) u : ℚ)
      else 0) =
      (if BitString.weight u = k - 1 then
        p ^ (k - 1) * (1 - p) ^ (m - k + 1) * ((m - k + 1 : ℕ) : ℚ)
      else 0) := by
    intro u
    by_cases hw : BitString.weight u = k - 1
    · have hlt : BitString.weight u < k := by omega
      have hthr : Cslib.threshold m k u = false := by simp [Cslib.threshold, not_le.mpr hlt]
      have hpiv : pivotalCount (Cslib.threshold m k) u = m - k + 1 := by
        have hfilt : (univ.filter fun j : Fin m =>
            u j = false ∧ Cslib.threshold m k (Function.update u j true) = true) =
            (univ.filter fun j : Fin m => u j = false) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
          intro huj
          simp only [Cslib.threshold, decide_eq_true_eq]
          have hw_upd : BitString.weight (Function.update u j true) = BitString.weight u + 1 := by
            simp only [BitString.weight]
            have : (univ.filter fun i : Fin m => Function.update u j true i = true) =
                insert j (univ.filter fun i : Fin m => u i = true) := by
              ext i
              by_cases hij : i = j <;> simp [hij]
            rw [this, Finset.card_insert_of_notMem (by simp [huj])]
          omega
        have hcf : (univ.filter fun j : Fin m => u j = false).card = m - BitString.weight u := by
          simpa using BitString.card_filter_eq_false_eq_card_sub_weight u
        rw [pivotalCount, hfilt, hcf, hw]
        omega
      simp only [hthr, ↓reduceIte, hw, show m - (k - 1) = m - k + 1 by omega, hpiv]
    · simp only [hw, ↓reduceIte]
      split_ifs with hthr
      · have hlt : BitString.weight u < k := by
          simp only [Cslib.threshold, decide_eq_false_iff_not, not_le] at hthr
          exact hthr
        have hpiv0 : pivotalCount (Cslib.threshold m k) u = 0 := by
          rw [pivotalCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨huj, hupd⟩
          simp only [Cslib.threshold, decide_eq_true_eq] at hupd
          have hw_upd : BitString.weight (Function.update u j true) = BitString.weight u + 1 := by
            simp only [BitString.weight]
            have : (univ.filter fun i : Fin m => Function.update u j true i = true) =
                insert j (univ.filter fun i : Fin m => u i = true) := by
              ext i
              by_cases hij : i = j <;> simp [hij]
            rw [this, Finset.card_insert_of_notMem (by simp [huj])]
          omega
        simp [hpiv0]
      · rfl
  rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.sum_filter]
  have hcard : (univ.filter fun u : BitString m => BitString.weight u = k - 1).card =
      m.choose (k - 1) := by
    simpa using BitString.card_filter_weight_eq (ι := Fin m) (k - 1)
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hchoose : m.choose (k - 1) * (m - k + 1) = m * (m - 1).choose (k - 1) := by
    cases hm' : m with
    | zero => omega
    | succ m' =>
      have hk' : k - 1 ≤ m' := by omega
      have hsym := Nat.choose_symm (by omega : k - 1 ≤ m' + 1)
      have hsym2 := Nat.choose_symm hk'
      have := Nat.add_one_mul_choose_eq m' (m' - (k - 1))
      rw [show m' - (k - 1) + 1 = m' + 1 - (k - 1) by omega] at this
      rw [hsym, hsym2] at this
      rw [show m' + 1 - k + 1 = m' + 1 - (k - 1) by omega, Nat.add_sub_cancel]
      linarith
  have hchoose_q : (m.choose (k - 1) : ℚ) * ((m - k + 1 : ℕ) : ℚ) =
      (m : ℚ) * ((m - 1).choose (k - 1) : ℚ) := by exact_mod_cast hchoose
  field_simp [ne_of_gt hmq]
  linear_combination (p ^ (k - 1) * (1 - p) ^ (m - k + 1)) * hchoose_q

/-- Counterexample at fixed `p > 0`: `OR_3` does not maximize `singleWitnessAdv` among monotone
combiners at `p = 1 / 2`, since `Δ_{OR_3}(1 / 2) = 1 / 8 < 1 / 4 = Δ_{Thr_2^3}(1 / 2)`. -/
theorem singleWitnessAdv_or3_lt_threshold3_2 :
    singleWitnessAdv (orFn 3) (1 / 2) = 1 / 8 ∧
      singleWitnessAdv (Cslib.threshold 3 2) (1 / 2) = 1 / 4 ∧
      singleWitnessAdv (orFn 3) (1 / 2) < singleWitnessAdv (Cslib.threshold 3 2) (1 / 2) := by
  rw [orFn_eq_threshold_one, singleWitnessAdv_threshold (by decide) (by decide),
    singleWitnessAdv_threshold (by decide) (by decide)]
  norm_num

/-- Peak single-witness advantage `M(m, k)` of `Thr_k^m` attained at `p = (k - 1) / m`. -/
@[expose] def thresholdPeak (m k : ℕ) : ℚ :=
  ((m - 1).choose (k - 1) : ℚ) *
    (((k - 1 : ℕ) : ℚ) / (m : ℚ)) ^ (k - 1) *
    (((m - k + 1 : ℕ) : ℚ) / (m : ℚ)) ^ (m - k + 1)

/-- Exact identity `M(m, 2) = (1 - 1 / m)^m` for `m ≥ 2`. -/
theorem thresholdPeak_two_eq {m : ℕ} (hm : 2 ≤ m) :
    thresholdPeak m 2 = (1 - 1 / (m : ℚ)) ^ m := by
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold thresholdPeak
  simp only [show 2 - 1 = 1 by decide, Nat.choose_one_right, pow_one, Nat.cast_one]
  have hsub1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hsub2 : ((m - 2 + 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [show m - 2 + 1 = m - 1 by omega, hsub1]
  rw [hsub1, hsub2, show m - 2 + 1 = m - 1 by omega]
  have hrat : ((m : ℚ) - 1) / (m : ℚ) = 1 - 1 / (m : ℚ) := by field_simp [hmq]
  rw [hrat]
  cases hm' : m with
  | zero => omega
  | succ m' =>
    simp only [Nat.add_sub_cancel, pow_succ']
    have hrat' : (((m' + 1 : ℕ) : ℚ) - 1) * (1 / ((m' + 1 : ℕ) : ℚ)) =
        1 - 1 / ((m' + 1 : ℕ) : ℚ) := by
      have : ((m' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [this]
    linear_combination (1 - 1 / ((m' + 1 : ℕ) : ℚ)) ^ m' * hrat'

/-- AM-GM / exponential bound: for `2 ≤ k ≤ m` and `p ∈ [0, 1]`,
`Δ_{Thr_k^m}(p) ≤ thresholdPeak m k`. -/
theorem thresholdAdv_le_peak {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleWitnessAdv (Cslib.threshold m k) p ≤ thresholdPeak m k := by
  rw [singleWitnessAdv_threshold (by omega) hkm p]
  unfold thresholdPeak
  have hchoose_nn : (0 : ℚ) ≤ ((m - 1).choose (k - 1) : ℚ) := Nat.cast_nonneg _
  suffices h : (p : ℝ) ^ (k - 1) * (1 - (p : ℝ)) ^ (m - k + 1) ≤
      (((k - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (k - 1) *
        (((m - k + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - k + 1) by
    have hq : p ^ (k - 1) * (1 - p) ^ (m - k + 1) ≤
        (((k - 1 : ℕ) : ℚ) / (m : ℚ)) ^ (k - 1) *
          (((m - k + 1 : ℕ) : ℚ) / (m : ℚ)) ^ (m - k + 1) := by
      rw [← Rat.cast_le (K := ℝ)]
      simpa using h
    calc ((m - 1).choose (k - 1) : ℚ) * p ^ (k - 1) * (1 - p) ^ (m - k + 1)
        = ((m - 1).choose (k - 1) : ℚ) * (p ^ (k - 1) * (1 - p) ^ (m - k + 1)) := by ring
      _ ≤ ((m - 1).choose (k - 1) : ℚ) *
            ((((k - 1 : ℕ) : ℚ) / (m : ℚ)) ^ (k - 1) *
              (((m - k + 1 : ℕ) : ℚ) / (m : ℚ)) ^ (m - k + 1)) :=
          mul_le_mul_of_nonneg_left hq hchoose_nn
      _ = _ := by ring
  set a : ℕ := k - 1
  set b : ℕ := m - k + 1
  have hab : a + b = m := by omega
  have ha : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (p : ℝ) / ((a : ℝ) / (m : ℝ)) ≤ Real.exp ((p : ℝ) / ((a : ℝ) / (m : ℝ)) - 1) := by
    linarith [Real.add_one_le_exp ((p : ℝ) / ((a : ℝ) / (m : ℝ)) - 1)]
  have h2 : (1 - (p : ℝ)) / ((b : ℝ) / (m : ℝ)) ≤
      Real.exp ((1 - (p : ℝ)) / ((b : ℝ) / (m : ℝ)) - 1) := by
    linarith [Real.add_one_le_exp ((1 - (p : ℝ)) / ((b : ℝ) / (m : ℝ)) - 1)]
  have hp0r : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
  have hp1r : (0 : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    linarith
  have hp1_pow := pow_le_pow_left₀ (by positivity) h1 a
  have hp2_pow := pow_le_pow_left₀ (by positivity) h2 b
  rw [← Real.exp_natCast_mul] at hp1_pow hp2_pow
  have hmul := mul_le_mul hp1_pow hp2_pow (by positivity) (by positivity)
  rw [← Real.exp_add] at hmul
  have hexp0 :
      (a : ℝ) * ((p : ℝ) / ((a : ℝ) / (m : ℝ)) - 1) +
        (b : ℝ) * ((1 - (p : ℝ)) / ((b : ℝ) / (m : ℝ)) - 1) = 0 := by
    have hab_r : (a : ℝ) + (b : ℝ) = (m : ℝ) := by exact_mod_cast hab
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hm_pos]
    linarith
  rw [hexp0, Real.exp_zero, div_pow (p : ℝ), div_pow (1 - (p : ℝ))] at hmul
  have hden_pos : 0 < ((a : ℝ) / (m : ℝ)) ^ a * ((b : ℝ) / (m : ℝ)) ^ b := by positivity
  rw [div_mul_div_comm, div_le_one hden_pos] at hmul
  exact hmul

/-- Strict antitonicity of threshold peaks: `M(m, k + 1) < M(m, k)` for all `2 ≤ k < m`. -/
theorem thresholdPeak_strict_step {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) :
    thresholdPeak m (k + 1) < thresholdPeak m k := by
  suffices h : (thresholdPeak m (k + 1) : ℝ) < (thresholdPeak m k : ℝ) by exact_mod_cast h
  set r : ℕ := k - 1
  have hr : 1 ≤ r := by omega
  have hmr : 1 ≤ m - r := by omega
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hmr_pos : 0 < ((m - r : ℕ) : ℝ) := Nat.cast_pos.mpr hmr
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose : (m - 1).choose (r + 1) * (r + 1) = (m - 1).choose r * (m - 1 - r) := by
    have := Nat.choose_succ_right_eq (m - 1) r
    linarith
  have hchoose_r : ((m - 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      ((m - 1).choose r : ℝ) * ((m - 1 - r : ℕ) : ℝ) := by exact_mod_cast hchoose
  have hchoose_pos : 0 < ((m - 1).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- (1 + 1/r)^r < exp 1 and (1 - 1/(m-r))^(m-r) < exp(-1)
  have he1 : (1 + 1 / (r : ℝ)) ^ r < Real.exp 1 := by
    have hlt : 1 + 1 / (r : ℝ) < Real.exp (1 / (r : ℝ)) := by
      linarith [Real.add_one_lt_exp (show (1 / (r : ℝ)) ≠ 0 by positivity)]
    have hp := pow_lt_pow_left₀ hlt (by positivity) (by omega : r ≠ 0)
    rw [← Real.exp_natCast_mul] at hp
    have hsimp : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp [ne_of_gt hr_pos]
    rwa [hsimp] at hp
  have he2 : (1 - 1 / ((m - r : ℕ) : ℝ)) ^ (m - r) < Real.exp (-1) := by
    have hlt : 1 - 1 / ((m - r : ℕ) : ℝ) < Real.exp (-1 / ((m - r : ℕ) : ℝ)) := by
      have h0 := Real.add_one_lt_exp (show (-1 / ((m - r : ℕ) : ℝ)) ≠ 0 from
        div_ne_zero (by norm_num) (ne_of_gt hmr_pos))
      have heq : -1 / ((m - r : ℕ) : ℝ) + 1 = 1 - 1 / ((m - r : ℕ) : ℝ) := by ring
      linarith
    have hnn : 0 ≤ 1 - 1 / ((m - r : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m - r : ℕ) : ℝ) := by exact_mod_cast hmr
      have : 1 / ((m - r : ℕ) : ℝ) ≤ 1 := (div_le_one hmr_pos).mpr this
      linarith
    have hp := pow_lt_pow_left₀ hlt hnn (by omega : m - r ≠ 0)
    rw [← Real.exp_natCast_mul] at hp
    have hsimp : ((m - r : ℕ) : ℝ) * (-1 / ((m - r : ℕ) : ℝ)) = -1 := by
      field_simp [ne_of_gt hmr_pos]
    rwa [hsimp] at hp
  have hprod_lt : (1 + 1 / (r : ℝ)) ^ r * (1 - 1 / ((m - r : ℕ) : ℝ)) ^ (m - r) < 1 := by
    calc (1 + 1 / (r : ℝ)) ^ r * (1 - 1 / ((m - r : ℕ) : ℝ)) ^ (m - r)
        < Real.exp 1 * Real.exp (-1) :=
          mul_lt_mul'' he1 he2 (by positivity) (by
            have : (1 : ℝ) ≤ ((m - r : ℕ) : ℝ) := by exact_mod_cast hmr
            have : 1 / ((m - r : ℕ) : ℝ) ≤ 1 := (div_le_one hmr_pos).mpr this
            positivity)
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hpk_pos : 0 < (thresholdPeak m k : ℝ) := by
    unfold thresholdPeak
    have hk_eq : k - 1 = r := rfl
    have hmk_eq : m - k + 1 = m - r := by omega
    rw [hk_eq, hmk_eq]
    push_cast
    positivity
  have hratio_eq : (thresholdPeak m (k + 1) : ℝ) =
      (thresholdPeak m k : ℝ) *
        ((1 + 1 / (r : ℝ)) ^ r * (1 - 1 / ((m - r : ℕ) : ℝ)) ^ (m - r)) := by
    unfold thresholdPeak
    have hk1_eq : k + 1 - 1 = r + 1 := by omega
    have hk_eq : k - 1 = r := rfl
    have hmk1_eq : m - (k + 1) + 1 = m - 1 - r := by omega
    have hmk_eq : m - k + 1 = m - r := by omega
    rw [hk1_eq, hk_eq, hmk1_eq, hmk_eq]
    push_cast
    have hm1r : ((m - 1 - r : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) - 1 := by
      rw [show m - 1 - r = (m - r) - 1 by omega, Nat.cast_sub hmr, Nat.cast_one]
    have h1r : 1 + 1 / (r : ℝ) = ((r + 1 : ℕ) : ℝ) / (r : ℝ) := by
      push_cast; field_simp [ne_of_gt hr_pos]
    have h1mr : 1 - 1 / ((m - r : ℕ) : ℝ) = ((m - 1 - r : ℕ) : ℝ) / ((m - r : ℕ) : ℝ) := by
      rw [hm1r]; field_simp [ne_of_gt hmr_pos]
    rw [h1r, h1mr]
    have hpow_r1 : ((r + 1 : ℝ) / (m : ℝ)) ^ (r + 1) =
        ((r + 1 : ℝ) / (m : ℝ)) * ((r + 1 : ℝ) / (m : ℝ)) ^ r := pow_succ' _ r
    have hpow_mr : (((m - r : ℕ) : ℝ) / (m : ℝ)) ^ (m - r) =
        (((m - r : ℕ) : ℝ) / (m : ℝ)) * (((m - r : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1 - r) := by
      rw [← pow_succ', show (m - 1 - r) + 1 = m - r by omega]
    have hpow_mr_num : ((m - 1 - r : ℕ) : ℝ) ^ (m - r) =
        ((m - 1 - r : ℕ) : ℝ) * ((m - 1 - r : ℕ) : ℝ) ^ (m - 1 - r) := by
      rw [← pow_succ', show (m - 1 - r) + 1 = m - r by omega]
    have hpow_mr_den : ((m - r : ℕ) : ℝ) ^ (m - r) =
        ((m - r : ℕ) : ℝ) * ((m - r : ℕ) : ℝ) ^ (m - 1 - r) := by
      rw [← pow_succ', show (m - 1 - r) + 1 = m - r by omega]
    have hr1_ne : (r + 1 : ℝ) ≠ 0 := by positivity
    have hchoose_r' : ((m - 1).choose (r + 1) : ℝ) * (r + 1 : ℝ) =
        ((m - 1).choose r : ℝ) * ((m - 1 - r : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hchoose_r
    have hch_div : ((m - 1).choose (r + 1) : ℝ) =
        ((m - 1).choose r : ℝ) * ((m - 1 - r : ℕ) : ℝ) / (r + 1 : ℝ) :=
      (eq_div_iff hr1_ne).mpr hchoose_r'
    have hpow_r1_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
    rw [hpow_r1_cast, hpow_r1, hpow_mr, hch_div, div_pow, div_pow, div_pow, div_pow, div_pow,
      div_pow, hpow_mr_num, hpow_mr_den]
    have hmr_pow_ne : ((m - r : ℕ) : ℝ) ^ (m - 1 - r) ≠ 0 := pow_ne_zero _ (ne_of_gt hmr_pos)
    have hr_pow_ne : (r : ℝ) ^ r ≠ 0 := pow_ne_zero _ (ne_of_gt hr_pos)
    have hm_pow_r_ne : (m : ℝ) ^ r ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
    have hm_pow_mr_ne : (m : ℝ) ^ (m - 1 - r) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
    field_simp [ne_of_gt hr_pos, ne_of_gt hmr_pos, ne_of_gt hm_pos, hr1_ne,
      hmr_pow_ne, hr_pow_ne, hm_pow_r_ne, hm_pow_mr_ne]
  rw [hratio_eq]
  nlinarith

/-- For every `2 ≤ k ≤ m`, `thresholdPeak m k ≤ thresholdPeak m 2 = (1 - 1 / m)^m`. -/
theorem thresholdPeak_le_two {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    thresholdPeak m k ≤ (1 - 1 / (m : ℚ)) ^ m := by
  rw [← thresholdPeak_two_eq (by omega : 2 ≤ m)]
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases h2 : k' + 1 = 2
    · rw [h2]
    · exact le_of_lt (lt_of_lt_of_le (thresholdPeak_strict_step (by omega) (by omega))
        (ih (by omega) (by omega)))

/-- Universal threshold bound `Δ_{Thr_k^m}(p) ≤ (1 - 1 / m)^m` for all `2 ≤ k ≤ m`, `p ∈ [0, 1]`. -/
theorem thresholdAdv_le_one_sub_inv_pow {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleWitnessAdv (Cslib.threshold m k) p ≤ (1 - 1 / (m : ℚ)) ^ m :=
  le_trans (thresholdAdv_le_peak hk2 hkm hp0 hp1) (thresholdPeak_le_two hk2 hkm)

/-- Strict inequality `(1 - 1 / m)^m < 1 / e` for every `m ≥ 1`. -/
theorem one_sub_inv_pow_lt_inv_exp {m : ℕ} (hm : 1 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ m < (Real.exp 1)⁻¹ := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlt : 1 - 1 / (m : ℝ) < Real.exp (-1 / (m : ℝ)) := by
    have h0 := Real.add_one_lt_exp (show (-1 / (m : ℝ)) ≠ 0 from
      div_ne_zero (by norm_num) (ne_of_gt hm_pos))
    have heq : -1 / (m : ℝ) + 1 = 1 - 1 / (m : ℝ) := by ring
    linarith
  have hnn : 0 ≤ 1 - 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr this
    linarith
  have hp := pow_lt_pow_left₀ hlt hnn (by omega : m ≠ 0)
  rw [← Real.exp_natCast_mul] at hp
  have hsimp : (m : ℝ) * (-1 / (m : ℝ)) = -1 := by field_simp [ne_of_gt hm_pos]
  rw [hsimp, Real.exp_neg] at hp
  exact hp

/-- Universal strict threshold bound `Δ_{Thr_k^m}(p) < 1 / e` for all `2 ≤ k ≤ m`, `p ∈ [0, 1]`. -/
theorem thresholdAdv_lt_inv_exp {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (singleWitnessAdv (Cslib.threshold m k) p : ℝ) < (Real.exp 1)⁻¹ := by
  have hq := thresholdAdv_le_one_sub_inv_pow hk2 hkm hp0 hp1
  have hle : (singleWitnessAdv (Cslib.threshold m k) p : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ m := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at h
    exact h
  exact lt_of_le_of_lt hle (one_sub_inv_pow_lt_inv_exp (by omega))

/-- Pre-planting `k - 1` true coordinates restricts `Thr_k^m` to `OR_{m - k + 1}` on the remaining
coordinates (losing only `1` bit for odd `m` and balanced majority `k = (m + 1) / 2`). -/
theorem threshold_preplant_restrict_eq_or {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (v : BitString (m - k + 1)) :
    Cslib.threshold m k (fun j : Fin m =>
      if h : j.val < k - 1 then true
      else v ⟨j.val - (k - 1), by omega⟩) = orFn (m - k + 1) v := by
  let u : BitString m := fun j =>
    if h : j.val < k - 1 then true else v ⟨j.val - (k - 1), by omega⟩
  let embShift : Fin (m - k + 1) ↪ Fin m :=
    ⟨fun i => ⟨i.val + (k - 1), by omega⟩, fun a b hab => by
      have hv : a.val + (k - 1) = b.val + (k - 1) := congrArg Fin.val hab
      exact Fin.ext (by omega)⟩
  let embPre : Fin (k - 1) ↪ Fin m :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b hab => Fin.ext (Fin.mk.inj hab)⟩
  have hsplit : BitString.weight u = (k - 1) + BitString.weight v := by
    simp only [BitString.weight]
    have hpart : (univ.filter fun j : Fin m => u j = true) =
        (univ.filter fun j : Fin m => j.val < k - 1) ∪
          ((univ.filter fun i : Fin (m - k + 1) => v i = true).map embShift) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
      by_cases hj : j.val < k - 1
      · simp [u, hj]
      · simp only [u, hj, ↓reduceDIte, false_or]
        constructor
        · intro hv
          refine ⟨⟨j.val - (k - 1), by omega⟩, hv, Fin.ext ?_⟩
          change j.val - (k - 1) + (k - 1) = j.val
          omega
        · rintro ⟨i, hi, hij⟩
          have hval : i.val + (k - 1) = j.val := congrArg Fin.val hij
          have hidx : (⟨j.val - (k - 1), by omega⟩ : Fin (m - k + 1)) = i :=
            Fin.ext (by change j.val - (k - 1) = i.val; omega)
          rwa [hidx]
    have hdisj : Disjoint (univ.filter fun j : Fin m => j.val < k - 1)
        ((univ.filter fun i : Fin (m - k + 1) => v i = true).map embShift) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_filter, mem_univ, true_and] at hj1
      simp only [mem_map] at hj2
      rcases hj2 with ⟨i, _, rfl⟩
      have : i.val + (k - 1) < k - 1 := hj1
      omega
    have hpre : (univ.filter fun j : Fin m => j.val < k - 1).card = k - 1 := by
      have hbij : (univ.filter fun j : Fin m => j.val < k - 1) =
          (univ : Finset (Fin (k - 1))).map embPre := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hbij, Finset.card_map, card_univ, Fintype.card_fin]
    rw [hpart, Finset.card_union_of_disjoint hdisj, hpre, Finset.card_map]
  change Cslib.threshold m k u = orFn (m - k + 1) v
  rw [orFn_eq_threshold_one]
  simp only [Cslib.threshold, hsplit]
  by_cases h1 : 1 ≤ BitString.weight v <;>
    simp [h1, show k ≤ k - 1 + BitString.weight v ↔ 1 ≤ BitString.weight v by omega]

end Cslib.Circuits.CompositionDirectSum
