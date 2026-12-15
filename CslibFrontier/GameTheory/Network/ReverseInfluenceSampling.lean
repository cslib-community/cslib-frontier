/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseSampling

/-!
# Reverse influence sampling as an oracle program

In Algorithm 1 of [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3, p. 6,
a completed traversal is retained even if it uses the last of the budget. Draw the
next root only when the budget remains positive. The input rows are padded when
empty as in `rrRow`. The result of the sampling stage is indexed
by an upper bound on the number of draws. Unused coordinates contain the empty set,
which cannot be a reverse sample.

We compare the output law with applying greedy to the random prefix of an independent
tape. The tape occurs only in the analysis. The program requests individual edge
trials with the original real-valued probabilities. Machine time is outside this result.

## Main definitions

* `rrBuild` generates samples until the budget is exhausted.
* `reverseInfluenceSampling` applies greedy selection to the completed samples.

## Main results

* `IndependentCascadeModel.evalWith_reverseInfluenceSampling` identifies the output law
  with greedy selection on the stopped prefix of independent samples.
* `IndependentCascadeModel.reverseInfluenceSampling_approx` gives the probability bound.

## References

* [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3, Algorithm 1 and Theorem 3.1, p. 6.
-/

public section

namespace Cslib.GameTheory.Network

open Cslib.OracleComp Cslib.Probability Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (incoming : V → List V)

/-- Run at most N reverse searches, stopping as soon as the inspection budget R
is spent. Empty entries after the stopping index require no calls. -/
@[expose] noncomputable def rrBuild : (N R : ℕ) →
    ProbOracleComp (fun _ : V × V => Bool) (Fin N → Finset V)
  | 0, _ => pure fun _ => ∅
  | N + 1, R => do
    if R = 0 then return fun _ => ∅
    let Z ← rrDraw incoming
    let tail ← rrBuild N (R - rrCost incoming Z)
    return Fin.cons Z tail

/-- Algorithm 1 with padded inspections and greedy selection in the specified vertex
order. Every completed traversal scans at least one slot. The budget itself
bounds the number of draws. -/
@[expose] noncomputable def reverseInfluenceSampling (R k : ℕ) (xs : List V) :
    ProbOracleComp (fun _ : V × V => Bool) (Finset V) :=
  rrSeeds (rrCost incoming) R k xs <$> rrBuild incoming R R

/-- Every execution returns exactly k vertices, even for adversarial edge replies. -/
theorem card_reverseInfluenceSampling {R k : ℕ} {xs : List V} (hxs : xs.toFinset = univ)
    (hk : k ≤ Fintype.card V) {S : Finset V}
    (hS : S ∈ (reverseInfluenceSampling incoming R k xs).support) :
    S.card = k := by
  obtain ⟨ω, -, rfl⟩ := mem_supportWith_map_iff.mp hS
  exact card_rrSeeds _ _ hxs hk ω

omit [Fintype V] [Nonempty V] [DecidableEq V] in
private theorem prefix_cons {N : ℕ} (R : ℕ) (Z : Finset V) (ω : Fin N → Finset V)
    (i : Fin N) :
    i.succ ∈ rrPrefix (rrCost incoming) R (Fin.cons Z ω) ↔
      i ∈ rrPrefix (rrCost incoming) (R - rrCost incoming Z) ω := by
  have hs : Iio i.succ = insert 0 ((Iio i).map (Fin.succEmb N)) := by
    rw [Fin.map_succEmb_Iio]
    ext j
    cases j using Fin.cases <;> simp
  simp only [rrPrefix, mem_filter, mem_univ, true_and, hs,
    sum_insert (show 0 ∉ (Iio i).map (Fin.succEmb N) by simp), sum_map,
    Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ]
  omega

omit [Fintype V] [Nonempty V] in
/-- The prefix coverage increases by exactly the first sample's hit indicator,
then continues with the reduced budget. This includes the overshooting sample. -/
theorem rrCoverage_prefix_cons {N R : ℕ} (hR : 0 < R) (Z : Finset V)
    (ω : Fin N → Finset V) (S : Finset V) :
    rrCoverage (fun i : ↥(rrPrefix (rrCost incoming) R (Fin.cons Z ω)) =>
      (Fin.cons Z ω : Fin (N + 1) → Finset V) i) S =
      (if (S ∩ Z).Nonempty then 1 else 0) +
        rrCoverage (fun i : ↥(rrPrefix (rrCost incoming) (R - rrCost incoming Z) ω) => ω i) S := by
  have h0 : 0 ∈ rrPrefix (rrCost incoming) R (Fin.cons Z ω) := by
    have he : Iio (0 : Fin (N + 1)) = ∅ := by ext i; simp
    simp [rrPrefix, he, hR]
  rw [rrCoverage_subtype, rrCoverage_subtype]
  rw [← sum_ite_mem_eq, ← sum_ite_mem_eq (rrPrefix (rrCost incoming) (R - rrCost incoming Z) ω),
    Fin.sum_univ_succ]
  simp [h0, prefix_cons]

namespace IndependentCascadeModel

variable {G : Digraph V} (IC : IndependentCascadeModel G)

/-- Exact distribution of the completed searches. Each returned set on the stopped
prefix has its original coordinate, including all repeated sets. -/
theorem evalWith_rrBuild (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hn : ∀ v, (incoming v).Nodup) (N R : ℕ) :
    evalWith IC.rrHandler (rrBuild incoming N R) =
      (PMF.pi (fun _ : Fin N => IC.rrLaw)).map fun ω i =>
        if i ∈ rrPrefix (rrCost incoming) R ω then ω i else ∅ := by
  induction N generalizing R with
  | zero =>
    rw [rrBuild, evalWith_pure]
    rw [← PMF.map_const (PMF.pi (fun _ : Fin 0 => IC.rrLaw))]
    congr 1
  | succ N ih =>
    by_cases hR : R = 0
    · subst R
      simp only [rrBuild, ↓reduceIte, evalWith_pure, rrPrefix, mem_filter, Nat.not_lt_zero,
        and_false]
      exact (PMF.map_const _ _).symm
    simp only [rrBuild, hR, ↓reduceIte, evalWith_bind, IC.evalWith_rrDraw incoming hadj hn,
      ih, evalWith_pure, PMF.pi_fin_succ, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1
    funext Z
    unfold PMF.map
    congr 1
    funext ω
    simp only [Function.comp_apply]
    apply congrArg PMF.pure
    funext i
    cases i using Fin.cases with
    | zero =>
      have h0 : Iio (0 : Fin (N + 1)) = ∅ := by ext j; simp
      simp [rrPrefix, h0, Nat.pos_of_ne_zero hR]
    | succ i => simp [prefix_cons]

/-- Evaluating the online program gives the same set distribution as greedy on the
budget prefix of an independent tape. The program never requests its unused suffix. -/
theorem evalWith_reverseInfluenceSampling (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hn : ∀ v, (incoming v).Nodup) (R k : ℕ) (xs : List V) :
    evalWith IC.rrHandler (reverseInfluenceSampling incoming R k xs) =
      (PMF.pi (fun _ : Fin R => IC.rrLaw)).map (rrSeeds (rrCost incoming) R k xs) := by
  rw [reverseInfluenceSampling, evalWith_map, IC.evalWith_rrBuild incoming hadj hn, PMF.map_comp]
  congr 1
  funext ω
  exact (rrSeeds_eq_of_eqOn_prefix (ω := ω) (cost := rrCost incoming) (R := R)
    (fun i hi => (ite_eq_left hi).symm) k xs).symm

/-- Approximation step of Theorem 3.1 of [BorgsBrautbarChayesLucier2016],
arXiv:1212.0884v5, §3, p. 6, with the padded inspection convention. For 0 ≤ k ≤ n, ε > 0,
and a budget at least 2048 m k ε⁻² log n, the online sampler followed
by greedy achieves the stated guarantee against every feasible set simultaneously.
Here m counts all supplied slots, with one dummy slot per empty row. Extra candidates
are charged even though their trials fail. Machine time is separate. -/
theorem reverseInfluenceSampling_approx [DecidableRel G.Adj]
    (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hrows : ∀ v, (incoming v).Nodup) {k R : ℕ} {xs : List V} (hxs : xs.toFinset = univ)
    (hkn : k ≤ Fintype.card V) {ε : ℝ} (he : 0 < ε)
    (hR : 2048 * (rrCost incoming univ : ℝ) * k * ε⁻¹ ^ 2 * Real.log (Fintype.card V) ≤ R) :
    3 / 5 ≤ ((evalWith IC.rrHandler (reverseInfluenceSampling incoming R k xs)).toOuterMeasure
      {S | S.card = k ∧ ∀ A : Finset V, A.card ≤ k →
        (1 - Real.exp (-1) - ε) * IC.influence A ≤ IC.influence S}).toReal := by
  let : MeasurableSpace (Finset V) := ⊤
  let : MeasurableSingletonClass (Finset V) := ⟨fun _ => trivial⟩
  rw [IC.evalWith_reverseInfluenceSampling incoming hadj hrows, PMF.toOuterMeasure_map_apply,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
    PMF.toMeasure_pi]
  refine (IC.measure_rrSeeds_approx incoming hxs hkn he hR le_rfl).trans
    (MeasureTheory.measureReal_mono ?_)
  exact fun ω hω => ⟨card_rrSeeds _ _ hxs hkn ω, hω⟩

end IndependentCascadeModel

end Cslib.GameTheory.Network
