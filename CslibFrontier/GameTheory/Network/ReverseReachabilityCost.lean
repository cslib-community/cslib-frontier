/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseTrials
import CslibFrontier.GameTheory.Network.ReverseFixedSample
import CslibFrontier.Tactic.SuppCases

/-!
# Edge inspections in reverse reachability sampling

A visited vertex contributes the length of its padded incoming row. A row can include
nonedges, so its length need not be the padded indegree. The expectation bound adapts
the singleton argument of [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3,
Claim 3.3, p. 7, to this representation.

## Main results

* `length_transcript_rrVisit` equates the number of queries with the increase in cost.
* `rrCost_eq_sum_inDegree` recovers padded indegrees for exact rows.
* `IndependentCascadeModel.integral_rrCost_bounds` bounds the mean cost by the full
  slot count times the optimal hit probability.
-/

public section

namespace Cslib.GameTheory.Network

open Finset MeasureTheory

variable {V : Type*} (incoming : V → List V)

/-- Charge one inspection per slot, including the dummy slot of each empty row. -/
@[expose] def rrCost (Z : Finset V) : ℕ := ∑ v ∈ Z, (rrRow incoming v).length

theorem card_le_rrCost (Z : Finset V) : Z.card ≤ rrCost incoming Z := by
  have h (v : V) : 1 ≤ (rrRow incoming v).length := by
    unfold rrRow
    cases incoming v <;> simp
  simpa [rrCost] using sum_le_sum (s := Z) fun v _ => h v

open Cslib.OracleComp Cslib.Algorithms.Lean in
/-- Each newly marked vertex contributes exactly its row length to the query log.
This holds for every supported run, even when the answers are stateful. In particular,
starting with empty marks and log, the final log length is the charge used by RIS. -/
theorem length_transcript_rrVisit {V σ : Type} [DecidableEq V] (incoming : V → List V)
    (oracle : V × V → StateT σ PMF Bool) (k : ℕ) (u : V) (s : DFS.State V)
    {a b : σ} {l r : Transcript (fun _ : V × V => Bool)} {t : DFS.State V}
    (h : (t, b, r) ∈ ((interpret (withTranscript oracle) (rrVisit incoming k u s)).run
      (a, l)).support) :
    r.length + rrCost incoming s.visited = l.length + rrCost incoming t.visited := by
  induction k generalizing u s a b l r t with
  | zero =>
    simp only [rrVisit, run_interpret_pure] at h
    supp_cases h
    rfl
  | succ k ih =>
    by_cases hu : u ∈ s.visited
    · simp only [rrVisit, hu, ↓reduceIte, run_interpret_pure] at h
      supp_cases h
      rfl
    have row (xs : List V) (p q : DFS.State V) (x y : σ)
        (i j : Transcript (fun _ : V × V => Bool))
        (hr : (q, y, j) ∈ ((interpret (withTranscript oracle)
          (xs.foldlM (rrScanStep (rrVisit incoming k) u) p)).run (x, i)).support) :
        j.length + rrCost incoming p.visited =
          i.length + rrCost incoming q.visited + xs.length := by
      induction xs generalizing p x i with
      | nil =>
        simp only [List.foldlM_nil, run_interpret_pure] at hr
        supp_cases hr
        rfl
      | cons v xs rest =>
        simp only [List.foldlM_cons, rrScanStep, run_interpret_bind, run_interpret_query] at hr
        supp_cases hr with ⟨⟨mid, z, seen⟩, ⟨⟨ans, w, log⟩, hfirst, hvisit⟩, htail⟩
        simp only [withTranscript] at hfirst
        supp_cases hfirst with ⟨⟨reply, next⟩, -, rfl, rfl, rfl⟩
        have hv := ih _ _ hvisit
        have ht := rest mid z seen htail
        simp only [List.length_cons] at hv ⊢
        omega
    simp only [rrVisit, hu, ↓reduceIte, run_interpret_bind, run_interpret_pure] at h
    supp_cases h with ⟨⟨mid, z, seen⟩, hrow, rfl, heq⟩
    cases heq
    have hr := row _ _ _ _ _ _ _ hrow
    simp only [rrCost, sum_insert hu] at hr ⊢
    omega

variable [Fintype V]

theorem rrCost_le_univ (Z : Finset V) : rrCost incoming Z ≤ rrCost incoming univ :=
  sum_le_sum_of_subset (subset_univ Z)

/-- For exact, duplicate-free rows the cost depends only on the graph and visited set. -/
theorem rrCost_eq_sum_inDegree {G : Digraph V} [DecidableRel G.Adj]
    (hadj : ∀ v w, w ∈ incoming v ↔ G.Adj w v) (hn : ∀ v, (incoming v).Nodup)
    (Z : Finset V) : rrCost incoming Z = ∑ v ∈ Z, max 1 (G.inDegree v) := by
  classical
  refine sum_congr rfl fun v _ => ?_
  have hv : (incoming v).toFinset = G.inNeighbors v := by
    ext w
    simp [hadj]
  rw [← Digraph.card_inNeighbors, ← hv, List.toFinset_card_of_nodup (hn v), rrRow]
  cases incoming v <;> simp

namespace IndependentCascadeModel

variable [DecidableEq V] [Nonempty V]
  [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
  {G : Digraph V} (IC : IndependentCascadeModel G)

/-- A sampled set contains its root, even when no edge is live. -/
theorem ae_rrLaw_nonempty : ∀ᵐ Z ∂IC.rrLaw.toMeasure, Z.Nonempty := by
  rw [ae_iff_prob_eq_one (measurable_of_countable _),
    PMF.toMeasure_apply_eq_one_iff _ (Set.to_countable _).measurableSet, rrLaw]
  intro Z hZ
  supp_cases hZ with ⟨H, _, u, rfl⟩
  exact ⟨u, mem_liveReachableFrom.mpr .refl⟩

variable [DecidableRel G.Adj]

/-- The expected padded inspection count is between one and the total slot count
times the optimal hit probability. Each vertex contributes its row length exactly
when the singleton seed hits the sample. -/
theorem integral_rrCost_bounds {k : ℕ} (hk : 0 < k) {T : Finset V} (hT : T.card = k)
    (hmax : ∀ S : Finset V, S.card = k → IC.influence S ≤ IC.influence T) :
    1 ≤ (∫ Z, (rrCost incoming Z : ℝ) ∂IC.rrLaw.toMeasure) ∧
      (∫ Z, (rrCost incoming Z : ℝ) ∂IC.rrLaw.toMeasure) ≤
        rrCost incoming univ * (IC.influence T / Fintype.card V) := by
  constructor
  · have h : ∀ᵐ Z ∂IC.rrLaw.toMeasure, (1 : ℝ) ≤ rrCost incoming Z := by
      filter_upwards [IC.ae_rrLaw_nonempty] with Z hZ
      exact_mod_cast Nat.succ_le_of_lt ((card_pos.mpr hZ).trans_le (card_le_rrCost incoming Z))
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) Integrable.of_finite h
  · let d (v : V) := (rrRow incoming v).length
    have hsum (Z : Finset V) : (rrCost incoming Z : ℝ) =
        ∑ v, (d v : ℝ) * (if (({v} : Finset V) ∩ Z).Nonempty then 1 else 0) := by
      simp [Finset.Nonempty, mul_ite, rrCost, d]
    rw [show (fun Z => (rrCost incoming Z : ℝ)) = _ from funext hsum,
      integral_finsetSum _ fun _ _ => Integrable.of_finite, rrCost, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun v _ => ?_
    obtain ⟨S, hv, -, hS⟩ := exists_subsuperset_card_eq (subset_univ ({v} : Finset V))
      (by simpa only [card_singleton] using Nat.succ_le_of_lt hk)
      (hT ▸ card_le_card (subset_univ T))
    rw [integral_const_mul, IC.integral_rrHit]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((IC.monotone_influence hv).trans (hmax S hS))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end IndependentCascadeModel

end Cslib.GameTheory.Network
