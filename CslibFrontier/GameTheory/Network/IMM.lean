/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Online
public import CslibFrontier.GameTheory.Network.IMM.Parameters
public import CslibFrontier.GameTheory.Network.TriggeringModel.Exploration
import CslibFrontier.GameTheory.Network.IMM.Expectation
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Influence maximization by martingales under the triggering model

A step toward [TangShiXiao2015], Theorem 4, p. 1545. Algorithm 3 keeps the samples
used to estimate the lower bound in Algorithm 2. Our proof controls all eligible
prefixes simultaneously, so it also applies to the prefix selected by the algorithm.

## Main definitions

* `TriggeringModel.imm` runs the online algorithm with fresh triggering draws.

## Main results

* `TriggeringModel.imm_approx_and_expected_work` proves the approximation guarantee
  and bounds the expected scan volume and candidate visits of the same run.
  This count omits threshold arithmetic, indexing and the implementation of
  triggering draws. The machine running time in Theorem 4 remains open.

## References

* [TangShiXiao2015], §§2.2–3.4, Algorithms 1–3, equations (5), (6), (9) and Theorem 4.
-/

public section

namespace Cslib.GameTheory.Network.TriggeringModel

open Cslib.OracleComp Cslib.Probability Finset MeasureTheory Real IMM

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {G : Digraph V} [DecidableRel G.Adj] (M : TriggeringModel G)
  {xs : List V} {k N : ℕ} {ε ℓ : ℝ} {μ : PMF (Finset V)} {O : Finset V}

/-- Algorithm 3 of [TangShiXiao2015], with ties resolved in the order of `xs`.
Each draw opens entire triggering sets on first visit. For accounting we use the
graph's predecessor lists, padding an empty row to one slot as in `cost_rrDraw`. -/
@[expose] noncomputable def imm (xs : List V) (k : ℕ) (ε ℓ : ℝ) : PMF (Result V) :=
  let n := Fintype.card V
  let P := schedule n k ε ℓ
  let incoming := fun v => (G.inNeighbors v).toList
  evalWith M.rrHandler (P.online (rrCost incoming) xs k (rrDraw G) (P.horizon n))

private theorem integral_charges [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (hxs : xs.toFinset = univ) (hn : 2 ≤ Fintype.card V)
    (hk : 0 < k) (hkn : k ≤ Fintype.card V) (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 < ℓ)
    (hO : O.card = k) (hkq : (k : ℝ) ≤ Fintype.card V * hit μ O)
    (hs : ∀ v, hit μ {v} ≤ hit μ O) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    let incoming := fun v => (G.inNeighbors v).toList
    P.horizon n ≤ N →
    (∫ ω, P.charges (rrCost incoming) xs k ω ∂Measure.pi (fun _ : Fin N => μ.toMeasure)) ≤
      66050 * ((n : ℝ) + ∑ v, (G.inDegree v : ℝ)) * (((k : ℝ) + ℓ) * log n / ε ^ 2) := by
  intro n P incoming hN
  let K := ((k : ℝ) + ℓ) * log n / ε ^ 2
  let W := (n : ℝ) + ∑ v, (G.inDegree v : ℝ)
  let ν := Measure.pi (fun _ : Fin N => μ.toMeasure)
  let vol := P.volume (rrCost incoming) xs k (N := N)
  obtain ⟨hK, hR, -, -⟩ := schedule_size hn hk hkn he he' hl
  have hK0 : 0 ≤ K := by change 1 ≤ 2 * K at hK; linarith
  have hw : (rrCost incoming univ : ℝ) ≤ W := by
    have rows : rrCost incoming univ ≤ Fintype.card V + ∑ v, G.inDegree v := by
      rw [rrCost_eq_sum_inDegree incoming (G := G) (by simp [incoming])
        (fun v => (G.inNeighbors v).nodup_toList)]
      calc
        _ ≤ ∑ v, (1 + G.inDegree v) :=
          sum_le_sum fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        _ = _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    unfold W
    exact_mod_cast rows
  have hvol : (∫ ω, vol ω ∂ν) ≤ 33024 * W * K :=
    (integral_volume incoming hxs hn hk hkn he he' hl hO hkq hs hN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hK0)
  have hpoint (ω : Fin N → Finset V) :
      P.charges (rrCost incoming) xs k ω ≤ 2 * vol ω + 2 * K * W := by
    apply add_le_add
    · rw [two_mul]
      apply add_le_add_left
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ => Nat.cast_nonneg _)
    · rw [mul_right_comm]
      exact mul_le_mul ((mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr (P.stop_le xs k ω)) 1) (Nat.cast_nonneg k)).trans hR)
        (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _) (by positivity)
  have hint : Integrable vol ν := Integrable.of_finite
  have hi := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hpoint
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hi
  change _ ≤ 66050 * W * K
  linarith only [hi, hvol]

omit [Nonempty V] [DecidableRel G.Adj] in
private theorem optimal (hkn : k ≤ Fintype.card V) :
    ∃ O : Finset V, O.card = k ∧ ∀ S : Finset V, S.card ≤ k → M.influence S ≤ M.influence O := by
  have hU : k ≤ (univ : Finset V).card := by simpa using hkn
  obtain ⟨S, hs, he⟩ := exists_subset_card_eq hU
  classical
  obtain ⟨O, ho, hm⟩ := exists_max_image (univ.powersetCard k) M.influence
    ⟨S, mem_powersetCard.mpr ⟨hs, he⟩⟩
  refine ⟨O, (mem_powersetCard.mp ho).2, fun T hT => ?_⟩
  obtain ⟨U, hTU, hsU, hU⟩ := exists_subsuperset_card_eq (subset_univ T) hT hU
  exact (M.monotone_influence hTU).trans (hm U (mem_powersetCard.mpr ⟨hsU, hU⟩))

private theorem confidence {n : ℕ} (hn : 2 ≤ n) (hl : 0 < ℓ) :
    exp (-(ℓ * log (2 * n))) ≤ 1 / (n : ℝ) ^ ℓ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [rpow_def_of_pos hn0, one_div, ← exp_neg, mul_comm ℓ]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (log_le_log hn0 (by linarith)) hl.le))

/-- Approximation and expected work for the original sample-reusing IMM algorithm.
On every supported run it selects exactly `k` seeds. With probability at least
`1 - n^(-ℓ)` they achieve a `1 - 1/e - ε` fraction of the best influence.
Work counts padded rows for generation and every selection, plus `n * k` candidate
visits per selection. This proves the probability part of [TangShiXiao2015],
Theorem 4 and gives a scan bound toward its expected running time. -/
theorem imm_approx_and_expected_work (hxs : xs.toFinset = univ) (hn : 2 ≤ Fintype.card V)
    (hk : 0 < k) (hkn : k ≤ Fintype.card V) (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 < ℓ) :
    let n := Fintype.card V
    let law := M.imm xs k ε ℓ
    (∀ out ∈ law.support, out.seeds.card = k ∧ 0 < out.samples ∧
        out.samples ≤ (schedule n k ε ℓ).horizon n) ∧
      1 - 1 / (n : ℝ) ^ ℓ ≤ (law.toOuterMeasure
        {out | ∀ T : Finset V, T.card ≤ k →
          (1 - exp (-1) - ε) * M.influence T ≤ M.influence out.seeds}).toReal ∧
      (∑' out, (law out).toReal * out.cost) ≤
        66050 * ((n : ℝ) + ∑ v, (G.inDegree v : ℝ)) * (((k : ℝ) + ℓ) * log n / ε ^ 2) := by
  intro n
  let P := schedule n k ε ℓ
  obtain ⟨-, -, hb, hf⟩ := schedule_nonneg hn hkn he he' hl
  simp only [imm, Schedule.evalWith_online _ _ _ _ _ _ _ hb, M.evalWith_rrDraw]
  let μ := M.rrLaw
  have hhit (S : Finset V) : M.influence S = n * hit μ S := M.influence_eq_card_mul_rr_hit S
  let : MeasurableSpace (Finset V) := ⊤
  let : MeasurableSingletonClass (Finset V) := ⟨fun _ => trivial⟩
  let N := P.horizon n
  let ν := Measure.pi (fun _ : Fin N => μ.toMeasure)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨O, hO, hmax⟩ := M.optimal hkn
  have hq (S : Finset V) (hS : S.card ≤ k) : hit μ S ≤ hit μ O := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    rw [← hhit, ← hhit]
    exact hmax S hS
  have hbase (S : Finset V) (hS : S.card = k) : (k : ℝ) ≤ Fintype.card V * hit μ S := by
    rw [← hhit, ← hS]
    exact M.card_le_influence S
  refine ⟨?_, ?_, ?_⟩
  · intro out hout
    rw [PMF.support_map] at hout
    obtain ⟨ω, -, rfl⟩ := hout
    rw [Schedule.run_eq]
    exact ⟨card_seeds P hxs hkn ω, lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _),
      P.length_le xs k ω hb hf⟩
  · have fail := measure_failure (N := N) (μ := μ) hxs hn hk hkn he he' hl hO
      (fun S h => hq S h.le) hbase le_rfl
    let E := {ω : Fin N → Finset V | hit μ (P.seeds xs k ω) < (1 - exp (-1) - ε) * hit μ O}
    have good : 1 - 1 / (n : ℝ) ^ ℓ ≤ ν.real Eᶜ := by
      rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      exact sub_le_sub_left (fail.trans (confidence hn hl)) 1
    rw [PMF.toOuterMeasure_map_apply,
      ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
      PMF.toMeasure_pi]
    refine good.trans (measureReal_mono ?_)
    intro ω hω T hT
    rw [Schedule.run_eq]
    rcases le_or_gt (1 - exp (-1) - ε) 0 with hr | hr
    · exact (mul_nonpos_of_nonpos_of_nonneg hr
        ((Nat.cast_nonneg _).trans (M.card_le_influence T))).trans
          ((Nat.cast_nonneg _).trans (M.card_le_influence _))
    refine (mul_le_mul_of_nonneg_left (hmax T hT) hr.le).trans ?_
    rw [hhit O, hhit, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hω) hn0.le
  · rw [PMF.tsum_map_toReal_mul _ (Set.toFinite _), tsum_fintype]
    have hh := integral_charges (G := G) (μ := μ) (N := N) hxs hn hk hkn he he' hl hO
      (hbase O hO) (fun v => hq {v} (by rw [card_singleton]; exact hk)) le_rfl
    rw [← PMF.toMeasure_pi, _root_.PMF.integral_eq_sum] at hh
    simpa only [smul_eq_mul, Schedule.run_eq] using hh

end Cslib.GameTheory.Network.TriggeringModel
