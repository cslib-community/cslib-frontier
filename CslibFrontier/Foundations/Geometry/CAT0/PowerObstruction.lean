/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawGood
public import CslibFrontier.Foundations.Geometry.CAT0.GridLawBlocks
import CslibFrontier.Foundations.Geometry.CAT0.GridLawIter

/-!
# The graph obstruction on power-realizable tables

**[OpenAI2026HamiltonianPermanent, end of the proof of Lemma 6.3].** Suppose a comparison
`V(d) ≤ C₀ E(d)` between the pair variance and a weighted energy holds for every power-realizable
table and every Euclidean table on a finite set. If random grids in the class have one-coordinate
variance exceeding `4 (C₀ E₀ + κ + Mq / R^{q-2})` with mean energy `E₀` and mean `q`-moment `Mq`,
averaging slices and extracting homogeneous flat grids
(`Cslib.CAT0.GridExtract.exists_decomposition`) produces a profile `d` that is bounded by `R`,
violates the comparison by `κ > 0`, and decomposes as `d² = ρ² + ‖v_b - v_a‖²` with `ρ`
power-realizable. Variance and energy are additive over this
decomposition, so `d` satisfies the comparison: a contradiction
(`Cslib.CAT0.GridLaw.false_of_comparison`).

## Main results

* `Cslib.CAT0.GridLaw.false_of_comparison`, `Cslib.CAT0.GridLaw.false_of_placements`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Topology
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {A : Type*} [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem continuous_profVar : Continuous (profVar : (A → A → ℝ) → ℝ) := by
  have : (profVar : (A → A → ℝ) → ℝ) = fun d : A → A → ℝ =>
      (∑ a, (∑ b, d a b ^ 2) / Fintype.card A) / Fintype.card A := by
    funext d
    simp only [profVar, Finset.expect_eq_sum_div_card, Finset.card_univ]
  rw [this]
  refine Continuous.div_const (continuous_finsetSum _ fun a _ => Continuous.div_const
    (continuous_finsetSum _ fun b _ => ?_) _) _
  exact ((continuous_apply b).comp (continuous_apply a)).pow 2

omit [Nonempty A] in
theorem continuous_profEnergy (w : A → A → ℝ) : Continuous (profEnergy w) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (((continuous_apply b).comp (continuous_apply a)).pow 2)

omit [Nonempty A] in
/-- The set of bounded profiles violating the comparison is closed. -/
theorem isClosed_badProf (w : A → A → ℝ) (C₀ κ R : ℝ) :
    IsClosed {d : A → A → ℝ | (∀ a b, 0 ≤ d a b) ∧ BadProf w C₀ κ R d} := by
  have h1 : IsClosed {d : A → A → ℝ | ∀ a b, 0 ≤ d a b} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le continuous_const ((continuous_apply b).comp (continuous_apply a))
  have h2 : IsClosed {d : A → A → ℝ | C₀ * profEnergy w d + κ ≤ profVar d} :=
    isClosed_le ((continuous_const.mul (continuous_profEnergy w)).add continuous_const)
      continuous_profVar
  have h3 : IsClosed {d : A → A → ℝ | ∀ a b, d a b ≤ R} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le ((continuous_apply b).comp (continuous_apply a)) continuous_const
  have : {d : A → A → ℝ | (∀ a b, 0 ≤ d a b) ∧ BadProf w C₀ κ R d} =
      {d | ∀ a b, 0 ≤ d a b} ∩ ({d | C₀ * profEnergy w d + κ ≤ profVar d} ∩
        {d | ∀ a b, d a b ≤ R}) := by
    ext d; simp [BadProf]
  rw [this]
  exact h1.inter (h2.inter h3)

/-- **The graph obstruction** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]: a comparison
`V ≤ C₀ E` on all power-realizable and all Euclidean tables is incompatible with random grids of
large one-coordinate variance, bounded energy and bounded `q`-moments. -/
theorem false_of_comparison (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) {C₀ κ R q h C E₀ Mq : ℝ}
    (hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (hR : 0 < R) (hq : 2 < q)
    (hp : C₀ * E₀ + κ + Mq / R ^ (q - 2) < h / 4)
    (init : ∀ l n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (L : GridLaw M ι A),
      (∀ ω, l + n ≤ (L.act ω).card) ∧ l * h ≤ L.V l ∧ L.V 1 ≤ C ∧
        L.profE (profEnergy w) ≤ E₀ ∧ L.profE (profMoment q) ≤ Mq)
    (hpow : ∀ ρ : A → A → ℝ, M.PowerRealizable ρ → profVar ρ ≤ C₀ * profEnergy w ρ)
    (heuc : ∀ v : A → EuclideanSpace ℝ (A × A),
      profVar (fun a b => ‖v b - v a‖) ≤ C₀ * profEnergy w fun a b => ‖v b - v a‖) :
    False := by
  have compact : IsCompact {d : A → A → ℝ | (∀ a b, 0 ≤ d a b) ∧ BadProf w C₀ κ R d} := by
    apply (isCompact_Icc (a := 0) (b := fun _ _ => R)).of_isClosed_subset
      (isClosed_badProf w C₀ κ R)
    exact fun d hd => ⟨hd.1, hd.2.2⟩
  obtain ⟨d, ⟨-, hdbad⟩, ρ, v, hρ, hdec⟩ :=
    GridExtract.exists_decomposition compact
      (exists_goodGrid w hw hC₀ hκ.le hR hq hp init)
  have hvar : profVar d = profVar ρ + profVar (fun a b => ‖v b - v a‖) := by
    simp only [profVar, hdec, Finset.expect_add_distrib]
  have hen : profEnergy w d = profEnergy w ρ + profEnergy w (fun a b => ‖v b - v a‖) := by
    simp only [profEnergy, hdec, mul_add, Finset.sum_add_distrib]
  have h1 := hpow ρ hρ
  have h2 := heuc v
  have h3 := hdbad.1
  rw [hvar, hen] at h3
  linarith

/-- **The graph obstruction from placements** [OpenAI2026HamiltonianPermanent, proof of
Lemma 6.3]: a comparison `V ≤ C₀ E` on all power-realizable and all Euclidean tables is
incompatible with placements of `A^p`, for every `p`, in members of the class whose pair variance
is at least `p h`, with bounded one-coordinate variance, energy and `q`-moments. -/
theorem false_of_placements (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b) {C₀ κ R q h C E₀ Mq : ℝ}
    (hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (hR : 0 < R) (hq : 2 < q)
    (hp : C₀ * E₀ + κ + Mq / R ^ (q - 2) < h / 4)
    (place : ∀ p : ℕ, 0 < p → ∃ (Y : Type) (_ : MetricSpace Y) (hY : M.Mem Y)
      (f : (Fin p → A) → Y), (p : ℝ) * h ≤ pv f univ ∧ (single hY f).V 1 ≤ C ∧
        (single hY f).profE (profEnergy w) ≤ E₀ ∧ (single hY f).profE (profMoment q) ≤ Mq)
    (hpow : ∀ ρ : A → A → ℝ, M.PowerRealizable ρ → profVar ρ ≤ C₀ * profEnergy w ρ)
    (heuc : ∀ v : A → EuclideanSpace ℝ (A × A),
      profVar (fun a b => ‖v b - v a‖) ≤ C₀ * profEnergy w fun a b => ‖v b - v a‖) :
    False := by
  refine false_of_comparison (C := C) w hw hC₀ hκ hR hq hp (fun l n => ?_) hpow heuc
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨Y, _, hY, f, -, hV1, hE, hM⟩ := place (n + 1) (by omega)
    refine ⟨Fin (n + 1), inferInstance, inferInstance, single hY f, fun ω => ?_, ?_, hV1, hE, hM⟩
    · change 0 + n ≤ (univ : Finset (Fin (n + 1))).card
      simp
    · simp only [Nat.cast_zero, zero_mul]
      exact (single hY f).V_nonneg 0
  · obtain ⟨Y, _, hY, f, hpv, hV1, hE, hM⟩ := place ((n + 1) * l) (by positivity)
    refine ⟨Fin ((n + 1) * l), inferInstance, inferInstance, single hY f, fun ω => ?_,
      single_V_ge (r := n + 1) hY f (by omega) (by simp) (by exact_mod_cast hpv), hV1, hE, hM⟩
    change l + n ≤ (univ : Finset (Fin ((n + 1) * l))).card
    simp only [Finset.card_univ, Fintype.card_fin]
    nlinarith

end Cslib.CAT0.GridLaw
