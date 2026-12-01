/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Chernoff

/-!
# Hash maps with balanced fibers on prescribed cells

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "Identifying a word from its reports"].**
Let `C_1, …, C_K` be subsets of a finite set `A`, each with at least `μ₀ |B|` elements, and let
`0 ≤ ε ≤ 1`. If `2 K |B| e^{-ε² μ₀ / 3} < 1`, some map `σ : A → B` has every fiber inside every cell
within a factor `1 ± ε` of its mean: `|#{a ∈ C_k : σ a = b} - |C_k| / |B|| < ε |C_k| / |B|`
(`Cslib.Probability.PMF.exists_balanced_hash`). A uniformly random map has this property for one
cell and one value except with probability `2 e^{-ε² |C_k| / (3 |B|)}`, by the multiplicative
Chernoff bound (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`), and a union bound over the
`K |B|` tests leaves a good map. In the paper the cells are the typical report cells and the maps
are the hashes `σ_a` between successive batches.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset MeasureTheory

namespace Cslib.Probability.PMF

/-- **Balanced hash maps exist.** -/
theorem exists_balanced_hash {A B κ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [Nonempty B] [DecidableEq B] [Fintype κ] (cell : κ → Finset A) {ε μ₀ : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (hcell : ∀ k, μ₀ ≤ (cell k).card / Fintype.card B)
    (hunion : Fintype.card κ * Fintype.card B * (2 * Real.exp (-(ε ^ 2 * μ₀ / 3))) < 1) :
    ∃ σ : A → B, ∀ k b, |((univ.filter fun a => a ∈ cell k ∧ σ a = b).card : ℝ) -
      (cell k).card / Fintype.card B| < ε * ((cell k).card / Fintype.card B) := by
  classical
  set N : ℝ := (Fintype.card B : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let p : A → PMF B := fun _ => PMF.uniformOfFintype B
  let score : κ × B → A → B → ℝ := fun kb a x => if a ∈ cell kb.1 ∧ x = kb.2 then 1 else 0
  have hmean (kb : κ × B) : ∑ a, ∑ x, (p a x).toReal * score kb a x = (cell kb.1).card / N := by
    have h1 (a : A) : ∑ x, (p a x).toReal * score kb a x = if a ∈ cell kb.1 then 1 / N else 0 := by
      simp only [p, PMF.uniformOfFintype_apply, score]
      by_cases ha : a ∈ cell kb.1
      · rw [sum_eq_single kb.2]
        · simp [ha, N]
        · intro x _ hx
          simp [hx]
        · exact fun h => absurd (mem_univ _) h
      · simp [ha]
    simp only [h1]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    ring
  have hX (kb : κ × B) (σ : A → B) : ∑ a, score kb a (σ a) =
      ((univ.filter fun a => a ∈ cell kb.1 ∧ σ a = kb.2).card : ℝ) := by
    simp only [score]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  -- the bad events
  let Bad : κ × B → Set (A → B) := fun kb =>
    {σ | ε * ∑ a, ∑ x, (p a x).toReal * score kb a x ≤
      |∑ a, score kb a (σ a) - ∑ a, ∑ x, (p a x).toReal * score kb a x|}
  have hbad (kb : κ × B) :
      (pi p).toOuterMeasure (Bad kb) ≤ ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 * μ₀ / 3))) := by
    have hch := pi_sum_abs_sub_mean_ge_mul p (score kb) (fun a x _ => by
      simp only [score]
      split_ifs <;> norm_num) hε hε₁
    rw [hmean] at hch
    have hle : 2 * Real.exp (-(ε ^ 2 * ((cell kb.1).card / N) / 3)) ≤
        2 * Real.exp (-(ε ^ 2 * μ₀ / 3)) := by
      gcongr
      exact hcell kb.1
    have hfin : (pi p).toOuterMeasure (Bad kb) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← (PMF.toOuterMeasure_apply_eq_one_iff (pi p) Set.univ).2 (Set.subset_univ _)]
      exact measure_mono (Set.subset_univ _)
    rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)]
    refine le_trans (le_of_eq ?_) (hch.trans hle)
    simp only [Bad, hmean]
  have hU : (pi p).toOuterMeasure (⋃ kb, Bad kb) < 1 := by
    refine (measure_iUnion_fintype_le _ _).trans_lt ?_
    calc ∑ kb, (pi p).toOuterMeasure (Bad kb)
        ≤ ∑ _kb : κ × B, ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 * μ₀ / 3))) :=
          sum_le_sum fun kb _ => hbad kb
      _ = ((Fintype.card (κ × B) : ℕ) : ENNReal) *
          ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 * μ₀ / 3))) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal (Fintype.card (κ × B) * (2 * Real.exp (-(ε ^ 2 * μ₀ / 3)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < 1 := by
          rw [← ENNReal.ofReal_one]
          refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
          have : ((Fintype.card (κ × B) : ℕ) : ℝ) * (2 * Real.exp (-(ε ^ 2 * μ₀ / 3))) =
              Fintype.card κ * N * (2 * Real.exp (-(ε ^ 2 * μ₀ / 3))) := by
            rw [Fintype.card_prod]
            push_cast
            ring
          linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ ⋃ kb, Bad kb := by
    by_contra hall
    push Not at hall
    have : (pi p).toOuterMeasure (⋃ kb, Bad kb) = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun σ _ => hall σ
    exact absurd this hU.ne
  refine ⟨σ, fun k b => ?_⟩
  have hkb : σ ∉ Bad (k, b) := fun h => hσ (Set.mem_iUnion.2 ⟨(k, b), h⟩)
  simp only [Bad, Set.mem_ofPred_eq, not_le, hmean, hX] at hkb
  exact hkb

end Cslib.Probability.PMF
