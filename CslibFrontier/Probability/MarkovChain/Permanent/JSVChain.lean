/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Conductance
public import CslibFrontier.Probability.MarkovChain.Metropolis
public import CslibFrontier.Probability.MarkovChain.Permanent.BipartiteMatching
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate Jerrum-Sinclair-Vigoda Metropolis Markov chain and annealing infrastructure

Intermediate Markov-chain, approximate-ideal weight, and single-edge annealing infrastructure on
`JSVState n` of `K_{n,n}` supporting follow-up canonical-paths conductance, annealing, and
permanent FPRAS modules (this file does not establish or register the full JSV mixing-time or
permanent FPRAS headline theorems):

* **Target weights and stationary distribution:** unnormalized weights `jsvWeight` and stationary
  distribution `jsvStationary` (built on `stationaryOfWeights`), with the intermediate
  stationary-mass ratio identity `nearMass_div_perfectMass` (ECCC `TR00-079`, Section 3, Eq. (3),
  p. 10).
* **Hole-shift moves, symmetric proposal, and lazy JSV Metropolis chain:** hole shifts
  (`shiftLeft`, `shiftRight`), deterministic single-edge proposal (`jsvProposalStep`, `JSVAdj`,
  `jsvProposal`, cases (i)--(iv), p. 8), and lazy Metropolis chain `jsvChain` with exact
  off-diagonal ergodic flow `min (π M) (π M') / (2 * n^2)`.
* **Approximate-ideal weights and stationary mass bounds:** `IsApproxIdeal` (Eqs. (2), (5)) with
  perfect/near-perfect mass lower bounds and explicit `π_min` / `log (1 / π(M))` bounds.
* **Single-edge annealing stability and telescoping ratio:** `scaleEdge` perturbation bounds on
  `idealWeight`, dyadic rounding preservation `isApproxIdeal_anneal_step`, and the exact
  telescoping permanent ratio `totalPerfectActivity_scaleEdge_div_eq_filter`.

The bibliography key [JerrumSinclairVigoda2004] refers to the journal article (*J. ACM*
51(4):671--697, 2004, DOI `10.1145/1008731.1008738`), whose paywalled journal PDF was not opened.
All sequential section, equation, and page locators in this file (`Section 3`, `Eqs. (1)--(3)` and
`(5)`, `pp. 6--12`) follow the open-access full-proof preprint ECCC Technical Report `TR00-079`
(dated 19 July 2000, published 21 September 2000, 22 pp., SHA-256
`da63ce7399ffd5e2ace4c068bee247f9d487f09c949f97b1afba83c61a2f6028`), whose sequential theorem,
lemma, corollary, and equation numbering matches the STOC 2001 author copy `perm2.pdf` (SHA-256
`86c8b21170e89da3eccead880f5ea2fb44c9853b7b39660d9c4c9ebdd088e9a3`) one-to-one, as documented in
`manual/sources/jsv-permanent.md`.

## Main definitions

* `Cslib.Probability.MarkovChain.Permanent.jsvWeight`, `jsvStationary`: target weights and
  stationary distribution on `JSVState n`.
* `Cslib.Probability.MarkovChain.Permanent.shiftLeft`, `shiftRight`, `jsvProposalStep`, `JSVAdj`,
  `jsvProposal`, `jsvMetropolis`, `jsvChain`: single-edge proposal and lazy Metropolis chain.
* `Cslib.Probability.MarkovChain.Permanent.IsApproxIdeal`, `scaleEdge`: approximate-ideal
  hole-weight invariant and single-edge annealing scaling.

## Main results

* `Cslib.Probability.MarkovChain.Permanent.jsvProposal_symm`, `isReversible_jsvChain`,
  `isStationary_jsvChain`, `jsvChain_mul_apply_toReal_of_adj`, `edgeFlow_jsvChain_singleton`:
  symmetry, detailed balance, stationarity, and exact off-diagonal ergodic flow.
* `Cslib.Probability.MarkovChain.Permanent.nearMass_div_perfectMass`,
  `perfectMass_ge_of_isApproxIdeal_two`, `nearMass_ge_of_isApproxIdeal_two`,
  `jsvStationary_apply_toReal_ge`, `log_inv_jsvStationary_le`: stationary ratio identity and
  mass/`π_min` bounds.
* `Cslib.Probability.MarkovChain.Permanent.idealWeight_scaleEdge_bounds`,
  `isApproxIdeal_anneal_step`, `totalPerfectActivity_scaleEdge_div_eq_filter`,
  `totalPerfectActivity_scaleEdge_div_mem_Icc`: annealing stability and telescoping ratio.

## References

* [M. Jerrum, A. Sinclair, and E. Vigoda, *A Polynomial-Time Approximation Algorithm for the
  Permanent of a Matrix with Nonnegative Entries*][JerrumSinclairVigoda2004], *J. ACM*
  51(4):671--697, 2004 (DOI `10.1145/1008731.1008738`; paywalled journal PDF not opened).
  All sequential locators in this file follow the open-access full-proof preprint ECCC Technical
  Report `TR00-079` (dated 19 July 2000, published 21 September 2000, 22 pp.,
  https://eccc.weizmann.ac.il/report/2000/079/, SHA-256
  `da63ce7399ffd5e2ace4c068bee247f9d487f09c949f97b1afba83c61a2f6028`): Section 3 (pp. 6--12),
  Eqs. (1)--(3) and (5), as documented in `manual/sources/jsv-permanent.md`.
* Builds on `CslibFrontier.Probability.PMF.Event` (Josha Dekker, Devon Tuma, Kexing Ying,
  Samuel Schlesinger, and Renfei Zhou) and Samuel Schlesinger's
  `CslibFrontier.Probability.MarkovChain.Conductance`,
  `CslibFrontier.Probability.MarkovChain.Metropolis`,
  `CslibFrontier.Probability.MarkovChain.Permanent.BipartiteMatching`,
  `CslibFrontier.Probability.PMF.Filter`, `CslibFrontier.Probability.PMF.Pointwise`, and
  `CslibFrontier.Tactic.ENNRealToReal`.
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Finset Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Cslib.Probability.MarkovChain.Permanent

/-! ### Target weights and stationary distribution -/

section Stationary

variable {n : ℕ}

/-- Target unnormalized JSV weight `Λ(M)`: `activity lam M` for perfect matchings and
`w u v * activity lam M` for near-perfect matchings with holes `(u, v)` (ECCC TR00-079, dated
19 July 2000, published 21 September 2000, Section 3, p. 8; full-proof preprint of
[JerrumSinclairVigoda2004]). -/
def jsvWeight (lam w : Fin n → Fin n → ℝ) (M : JSVState n) : ℝ :=
  if h : M.IsNearPerfect then w (M.holeLeft h) (M.holeRight h) * activity lam M else activity lam M

/-- On a perfect matching `M`, `jsvWeight lam w M` reduces to `activity lam M`. -/
@[simp, scoped grind =]
theorem jsvWeight_of_isPerfect (lam w : Fin n → Fin n → ℝ) {M : JSVState n} (h : M.IsPerfect) :
    jsvWeight lam w M = activity lam M := by
  rw [jsvWeight, dite_eq_right (JSVState.not_isNearPerfect_of_isPerfect h)]

/-- On a near-perfect matching `M` with holes `(u, v)`, `jsvWeight lam w M` equals
`w u v * activity lam M`. -/
theorem jsvWeight_of_hasHoles (lam w : Fin n → Fin n → ℝ) {M : JSVState n} {u v : Fin n}
    (h : M.HasHoles u v) :
    jsvWeight lam w M = w u v * activity lam M := by
  rw [jsvWeight, dite_eq_left h.1, M.holeLeft_eq_of_hasHoles h, M.holeRight_eq_of_hasHoles h]

theorem jsvWeight_nonneg {lam w : Fin n → Fin n → ℝ} (hlam : ∀ i j, 0 ≤ lam i j)
    (hw : ∀ i j, 0 ≤ w i j) (M : JSVState n) : 0 ≤ jsvWeight lam w M := by
  unfold jsvWeight
  split_ifs <;> [exact mul_nonneg (hw _ _) (activity_nonneg hlam M); exact activity_nonneg hlam M]

theorem jsvWeight_pos {lam w : Fin n → Fin n → ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 < w i j) (M : JSVState n) : 0 < jsvWeight lam w M := by
  unfold jsvWeight
  split_ifs <;> [exact mul_pos (hw _ _) (activity_pos hlam M); exact activity_pos hlam M]

theorem sum_jsvWeight_perfect (lam w : Fin n → Fin n → ℝ) :
    ∑ M ∈ perfectMatchings n, jsvWeight lam w M = totalPerfectActivity lam := by
  rw [totalPerfectActivity]
  exact Finset.sum_congr rfl fun M hM => jsvWeight_of_isPerfect lam w (mem_perfectMatchings.mp hM)

theorem sum_jsvWeight_nearPerfect (lam w : Fin n → Fin n → ℝ) (u v : Fin n) :
    ∑ M ∈ nearPerfectMatchings n u v, jsvWeight lam w M = w u v * totalNearActivity lam u v := by
  rw [totalNearActivity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M hM =>
    jsvWeight_of_hasHoles lam w (mem_nearPerfectMatchings.mp hM)

theorem sum_jsvWeight_eq (lam w : Fin n → Fin n → ℝ) :
    ∑ M : JSVState n, jsvWeight lam w M =
      totalPerfectActivity lam + ∑ u : Fin n, ∑ v : Fin n, w u v * totalNearActivity lam u v := by
  rw [sum_jsvState, sum_jsvWeight_perfect]
  congr 1
  exact Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => sum_jsvWeight_nearPerfect lam w u v

theorem sum_jsvWeight_pos {lam w : Fin n → Fin n → ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 ≤ w i j) : 0 < ∑ M : JSVState n, jsvWeight lam w M := by
  rw [sum_jsvWeight_eq]
  have h1 := totalPerfectActivity_pos hlam
  have h2 : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, w u v * totalNearActivity lam u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hw u v) (totalNearActivity_nonneg (fun i j => (hlam i j).le) u v)
  linarith

/-- The target stationary distribution `π(M) ∝ jsvWeight lam w M` on `JSVState n`. -/
noncomputable def jsvStationary (lam w : Fin n → Fin n → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 ≤ w i j) : PMF (JSVState n) :=
  stationaryOfWeights (jsvWeight lam w) (jsvWeight_nonneg (fun i j => (hlam i j).le) hw)
    (sum_jsvWeight_pos hlam hw)

theorem jsvStationary_apply_toReal (lam w : Fin n → Fin n → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 ≤ w i j) (M : JSVState n) :
    (jsvStationary lam w hlam hw M).toReal =
      jsvWeight lam w M / ∑ M' : JSVState n, jsvWeight lam w M' :=
  stationaryOfWeights_apply_toReal _ _ _ M

theorem jsvStationary_ne_zero (lam w : Fin n → Fin n → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 < w i j) (M : JSVState n) :
    jsvStationary lam w hlam (fun i j => (hw i j).le) M ≠ 0 :=
  (stationaryOfWeights_ne_zero_iff _ _ _ M).mpr (jsvWeight_pos hlam hw M).ne'

theorem exists_isPerfect_mem_support_jsvStationary (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ M ∈ {M : JSVState n | M.IsPerfect}, M ∈ (jsvStationary lam w hlam hw).support := by
  refine ⟨JSVState.ofPerm 1, JSVState.isPerfect_ofPerm 1, ?_⟩
  rw [PMF.mem_support_iff, jsvStationary, stationaryOfWeights_ne_zero_iff,
    jsvWeight_of_isPerfect lam w (JSVState.isPerfect_ofPerm 1)]
  exact (activity_pos hlam _).ne'

theorem jsvStationary_perfectMass (lam w : Fin n → Fin n → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 ≤ w i j) :
    ∑ M ∈ perfectMatchings n, (jsvStationary lam w hlam hw M).toReal =
      totalPerfectActivity lam / ∑ M' : JSVState n, jsvWeight lam w M' := by
  simp_rw [jsvStationary_apply_toReal]
  rw [← Finset.sum_div, sum_jsvWeight_perfect]

theorem jsvStationary_nearMass (lam w : Fin n → Fin n → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 ≤ w i j) (u v : Fin n) :
    ∑ M ∈ nearPerfectMatchings n u v, (jsvStationary lam w hlam hw M).toReal =
      w u v * totalNearActivity lam u v / ∑ M' : JSVState n, jsvWeight lam w M' := by
  simp_rw [jsvStationary_apply_toReal]
  rw [← Finset.sum_div, sum_jsvWeight_nearPerfect]

/-- Stationary-mass ratio identity `π(ℳ(u, v)) / π(ℳ) = w(u, v) / w*(u, v)` (ECCC TR00-079,
dated 19 July 2000, published 21 September 2000, Section 3, Eq. (3), p. 10; full-proof preprint
of [JerrumSinclairVigoda2004]). -/
theorem nearMass_div_perfectMass (lam w : Fin n → Fin n → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hw : ∀ i j, 0 ≤ w i j) (u v : Fin n) :
    (∑ M ∈ nearPerfectMatchings n u v, (jsvStationary lam w hlam hw M).toReal) /
        (∑ M ∈ perfectMatchings n, (jsvStationary lam w hlam hw M).toReal) =
      w u v / idealWeight lam u v := by
  rw [jsvStationary_nearMass, jsvStationary_perfectMass, idealWeight]
  have hZ := (sum_jsvWeight_pos hlam hw).ne'
  have hP := (totalPerfectActivity_pos hlam).ne'
  have hN := (totalNearActivity_pos hlam u v).ne'
  field_simp

end Stationary

/-! ### Hole-shift moves, symmetric proposal, and lazy JSV Metropolis chain -/

section ProposalAndChain

variable {n : ℕ}

private theorem card_insert_erase_add_one {M : JSVState n} (h : M.IsNearPerfect)
    {e₁ e₂ : Fin n × Fin n} (hmem : e₂ ∈ M.edges) (hnot : e₁ ∉ M.edges.erase e₂) :
    (insert e₁ (M.edges.erase e₂)).card + 1 = n := by
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hmem]
  exact h

/-- Shift the left hole of a near-perfect matching from `u` to `u'` by replacing `(u', v)` with
`(u, v)` (JSV Case (iii), ECCC TR00-079, dated 19 July 2000, published 21 September 2000,
Section 3, p. 8; full-proof preprint of [JerrumSinclairVigoda2004]). -/
def shiftLeft (M : JSVState n) (h : M.IsNearPerfect) {u u' v : Fin n}
    (hu : u ∉ leftVerts M.edges) (hmem : (u', v) ∈ M.edges) : JSVState n where
  edges := insert (u, v) (M.edges.erase (u', v))
  isMatching := (M.isMatching.erase (u', v)).insert
    (fun h' => hu (Finset.image_subset_image (Finset.erase_subset _ _) h'))
    ((M.isMatching.rightVerts_erase hmem).symm ▸ Finset.notMem_erase _ _)
  card_eq := Or.inr <| card_insert_erase_add_one h hmem
    fun hm => hu (mem_leftVerts.mpr ⟨v, Finset.mem_of_mem_erase hm⟩)

/-- Edge set of a left-hole shift `shiftLeft`. -/
@[simp, scoped grind =]
theorem edges_shiftLeft (M : JSVState n) (h : M.IsNearPerfect) {u u' v : Fin n}
    (hu : u ∉ leftVerts M.edges) (hmem : (u', v) ∈ M.edges) :
    (shiftLeft M h hu hmem).edges = insert (u, v) (M.edges.erase (u', v)) := by rfl

theorem hasHoles_shiftLeft (M : JSVState n) (h : M.IsNearPerfect) {u u' v : Fin n}
    (hu : u ∉ leftVerts M.edges) (hmem : (u', v) ∈ M.edges) :
    (shiftLeft M h hu hmem).HasHoles u' (M.holeRight h) := by
  have hne : u ≠ u' := fun heq => hu (mem_leftVerts.mpr ⟨v, heq ▸ hmem⟩)
  have hvr : v ≠ M.holeRight h :=
    fun heq => M.holeRight_notMem h (mem_rightVerts.mpr ⟨u', heq ▸ hmem⟩)
  refine ⟨card_insert_erase_add_one h hmem
      fun hm => hu (mem_leftVerts.mpr ⟨v, Finset.mem_of_mem_erase hm⟩), ?_, ?_⟩
  · rw [edges_shiftLeft, leftVerts_insert, M.isMatching.leftVerts_erase hmem]
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
    exact hne.symm
  · rw [edges_shiftLeft, rightVerts_insert, M.isMatching.rightVerts_erase hmem]
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hvr.symm, fun hm => M.holeRight_notMem h hm.2⟩

/-- Shift the right hole of a near-perfect matching from `v` to `v'` by replacing `(u, v')` with
`(u, v)` (JSV Case (iv), ECCC TR00-079, dated 19 July 2000, published 21 September 2000,
Section 3, p. 8; full-proof preprint of [JerrumSinclairVigoda2004]). -/
def shiftRight (M : JSVState n) (h : M.IsNearPerfect) {u v v' : Fin n}
    (hv : v ∉ rightVerts M.edges) (hmem : (u, v') ∈ M.edges) : JSVState n where
  edges := insert (u, v) (M.edges.erase (u, v'))
  isMatching := (M.isMatching.erase (u, v')).insert
    ((M.isMatching.leftVerts_erase hmem).symm ▸ Finset.notMem_erase _ _)
    (fun h' => hv (Finset.image_subset_image (Finset.erase_subset _ _) h'))
  card_eq := Or.inr <| card_insert_erase_add_one h hmem
    fun hm => hv (mem_rightVerts.mpr ⟨u, Finset.mem_of_mem_erase hm⟩)

/-- Edge set of a right-hole shift `shiftRight`. -/
@[simp, scoped grind =]
theorem edges_shiftRight (M : JSVState n) (h : M.IsNearPerfect) {u v v' : Fin n}
    (hv : v ∉ rightVerts M.edges) (hmem : (u, v') ∈ M.edges) :
    (shiftRight M h hv hmem).edges = insert (u, v) (M.edges.erase (u, v')) := by rfl

theorem hasHoles_shiftRight (M : JSVState n) (h : M.IsNearPerfect) {u v v' : Fin n}
    (hv : v ∉ rightVerts M.edges) (hmem : (u, v') ∈ M.edges) :
    (shiftRight M h hv hmem).HasHoles (M.holeLeft h) v' := by
  have hne : v ≠ v' := fun heq => hv (mem_rightVerts.mpr ⟨u, heq ▸ hmem⟩)
  have hul : u ≠ M.holeLeft h :=
    fun heq => M.holeLeft_notMem h (mem_leftVerts.mpr ⟨v', heq ▸ hmem⟩)
  refine ⟨card_insert_erase_add_one h hmem
      fun hm => hv (mem_rightVerts.mpr ⟨u, Finset.mem_of_mem_erase hm⟩), ?_, ?_⟩
  · rw [edges_shiftRight, leftVerts_insert, M.isMatching.leftVerts_erase hmem]
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨hul.symm, fun hm => M.holeLeft_notMem h hm.2⟩
  · rw [edges_shiftRight, rightVerts_insert, M.isMatching.rightVerts_erase hmem]
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
    exact hne.symm

/-- Deterministic single-edge proposal update on `JSVState n` implementing cases (i)--(iv)
(ECCC TR00-079, dated 19 July 2000, published 21 September 2000, Section 3, p. 8; full-proof
preprint of [JerrumSinclairVigoda2004]). -/
def jsvProposalStep (M : JSVState n) (e : Fin n × Fin n) : JSVState n :=
  if hperf : M.IsPerfect then
    if he : e ∈ M.edges then M.removeEdge hperf he else M
  else
    let hnear : M.IsNearPerfect := M.card_eq.resolve_left hperf
    if hu : e.1 ∉ leftVerts M.edges then
      if hv : e.2 ∉ rightVerts M.edges then
        M.addEdge ⟨hnear, hu, hv⟩
      else
        match hml : matchLeft M.edges e.2 with
        | some _ => shiftLeft M hnear hu (M.isMatching.matchLeft_eq_some_iff.mp hml)
        | none => M
    else
      if hv : e.2 ∉ rightVerts M.edges then
        match hmr : matchRight M.edges e.1 with
        | some _ => shiftRight M hnear hv (M.isMatching.matchRight_eq_some_iff.mp hmr)
        | none => M
      else
        M

theorem jsvProposalStep_remove {M : JSVState n} (hperf : M.IsPerfect) {e : Fin n × Fin n}
    (he : e ∈ M.edges) : jsvProposalStep M e = M.removeEdge hperf he := by
  rw [jsvProposalStep, dite_eq_left hperf, dite_eq_left he]

theorem jsvProposalStep_add {M : JSVState n} {u v : Fin n} (h : M.HasHoles u v) :
    jsvProposalStep M (u, v) = M.addEdge h := by
  have hnp : ¬M.IsPerfect := JSVState.not_isPerfect_of_isNearPerfect h.1
  rw [jsvProposalStep, dite_eq_right hnp, dite_eq_left h.2.1, dite_eq_left h.2.2]

theorem jsvProposalStep_shiftLeft {M : JSVState n} (hnear : M.IsNearPerfect) {u u' v : Fin n}
    (hu : u ∉ leftVerts M.edges) (hmem : (u', v) ∈ M.edges) :
    jsvProposalStep M (u, v) = shiftLeft M hnear hu hmem := by
  have hnp : ¬M.IsPerfect := JSVState.not_isPerfect_of_isNearPerfect hnear
  have hv : v ∈ rightVerts M.edges := mem_rightVerts.mpr ⟨u', hmem⟩
  have hml : matchLeft M.edges v = some u' := M.isMatching.matchLeft_eq_some_iff.mpr hmem
  unfold jsvProposalStep
  rw [dite_eq_right hnp, dite_eq_left hu, dite_eq_right (not_not.mpr hv)]
  split
  · next u'' heq =>
    cases Option.some.inj (heq.symm.trans hml)
    rfl
  · next heq => exact absurd (hml.symm.trans heq) (Option.some_ne_none _)

theorem jsvProposalStep_shiftRight {M : JSVState n} (hnear : M.IsNearPerfect) {u v v' : Fin n}
    (hv : v ∉ rightVerts M.edges) (hmem : (u, v') ∈ M.edges) :
    jsvProposalStep M (u, v) = shiftRight M hnear hv hmem := by
  have hnp : ¬M.IsPerfect := JSVState.not_isPerfect_of_isNearPerfect hnear
  have hu : u ∈ leftVerts M.edges := mem_leftVerts.mpr ⟨v', hmem⟩
  have hmr : matchRight M.edges u = some v' := M.isMatching.matchRight_eq_some_iff.mpr hmem
  unfold jsvProposalStep
  rw [dite_eq_right hnp, dite_eq_right (not_not.mpr hu), dite_eq_left hv]
  split
  · next v'' heq =>
    cases Option.some.inj (heq.symm.trans hmr)
    rfl
  · next heq => exact absurd (hmr.symm.trans heq) (Option.some_ne_none _)

/-- Any non-trivial single-edge proposal move falls into one of the four JSV transition cases. -/
theorem jsvProposalStep_cases {M M' : JSVState n} {e : Fin n × Fin n}
    (hstep : jsvProposalStep M e = M') (hne : M ≠ M') :
    (∃ (hp : M.IsPerfect) (he : e ∈ M.edges), M' = M.removeEdge hp he) ∨
    (∃ (hh : M.HasHoles e.1 e.2), M' = M.addEdge hh) ∨
    (∃ (hn : M.IsNearPerfect) (hu : e.1 ∉ leftVerts M.edges) (u' : Fin n)
      (hm : (u', e.2) ∈ M.edges), M' = shiftLeft M hn hu hm) ∨
    (∃ (hn : M.IsNearPerfect) (hv : e.2 ∉ rightVerts M.edges) (v' : Fin n)
      (hm : (e.1, v') ∈ M.edges), M' = shiftRight M hn hv hm) := by
  unfold jsvProposalStep at hstep
  by_cases hp : M.IsPerfect
  · rw [dite_eq_left hp] at hstep
    by_cases he : e ∈ M.edges
    · rw [dite_eq_left he] at hstep
      exact Or.inl ⟨hp, he, hstep.symm⟩
    · rw [dite_eq_right he] at hstep
      exact absurd hstep hne
  · rw [dite_eq_right hp] at hstep
    by_cases hu : e.1 ∉ leftVerts M.edges
    · rw [dite_eq_left hu] at hstep
      by_cases hv : e.2 ∉ rightVerts M.edges
      · rw [dite_eq_left hv] at hstep
        exact Or.inr (Or.inl ⟨⟨M.card_eq.resolve_left hp, hu, hv⟩, hstep.symm⟩)
      · rw [dite_eq_right hv] at hstep
        split at hstep
        · next u' hml =>
          exact Or.inr (Or.inr (Or.inl ⟨M.card_eq.resolve_left hp, hu, u',
            M.isMatching.matchLeft_eq_some_iff.mp hml, hstep.symm⟩))
        · exact absurd hstep hne
    · rw [dite_eq_right hu] at hstep
      by_cases hv : e.2 ∉ rightVerts M.edges
      · rw [dite_eq_left hv] at hstep
        split at hstep
        · next v' hmr =>
          exact Or.inr (Or.inr (Or.inr ⟨M.card_eq.resolve_left hp, hv, v',
            M.isMatching.matchRight_eq_some_iff.mp hmr, hstep.symm⟩))
        · exact absurd hstep hne
      · rw [dite_eq_right hv] at hstep
        exact absurd hstep hne

/-- Two distinct states `M` and `M'` are JSV-adjacent if some single-edge proposal moves `M` to
`M'`. -/
@[expose] def JSVAdj (M M' : JSVState n) : Prop :=
  M ≠ M' ∧ ∃ e : Fin n × Fin n, jsvProposalStep M e = M'

instance instDecidableJSVAdj (M M' : JSVState n) : Decidable (JSVAdj M M') :=
  inferInstanceAs (Decidable (M ≠ M' ∧ ∃ e : Fin n × Fin n, jsvProposalStep M e = M'))

theorem jsvProposalStep_unique_of_ne {M M' : JSVState n} {e₁ e₂ : Fin n × Fin n}
    (h₁ : jsvProposalStep M e₁ = M') (h₂ : jsvProposalStep M e₂ = M') (hne : M ≠ M') :
    e₁ = e₂ := by
  have hsdiff (e : Fin n × Fin n) (hs : jsvProposalStep M e = M') :
      (M.IsPerfect → M.edges \ M'.edges = {e}) ∧
      (M.IsNearPerfect → M'.edges \ M.edges = {e}) := by
    rcases jsvProposalStep_cases hs hne with
      ⟨hp, he, rfl⟩ | ⟨hh, rfl⟩ | ⟨hn, hu, u', hm, rfl⟩ | ⟨hn, hv, v', hm, rfl⟩
    · refine ⟨fun _ => ?_, fun hn => absurd hn (JSVState.not_isNearPerfect_of_isPerfect hp)⟩
      ext x
      simp only [JSVState.edges_removeEdge, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_singleton, not_and]
      exact ⟨fun h => by_contra fun hne' => h.2 hne' h.1,
        fun h => h.symm ▸ ⟨he, fun h' _ => h' rfl⟩⟩
    · refine ⟨fun hp => absurd hh.1 (JSVState.not_isNearPerfect_of_isPerfect hp), fun _ => ?_⟩
      have hnot : e ∉ M.edges := fun hm => hh.2.1 (mem_leftVerts.mpr ⟨e.2, hm⟩)
      ext x
      simp only [JSVState.edges_addEdge, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1.resolve_right h.2, fun h => h.symm ▸ ⟨Or.inl rfl, hnot⟩⟩
    · refine ⟨fun hp => absurd hn (JSVState.not_isNearPerfect_of_isPerfect hp), fun _ => ?_⟩
      have hnot : e ∉ M.edges := fun hm' => hu (mem_leftVerts.mpr ⟨e.2, hm'⟩)
      ext x
      simp only [edges_shiftLeft, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun h' => h.2 h'.2), fun h => h.symm ▸ ⟨Or.inl rfl, hnot⟩⟩
    · refine ⟨fun hp => absurd hn (JSVState.not_isNearPerfect_of_isPerfect hp), fun _ => ?_⟩
      have hnot : e ∉ M.edges := fun hm' => hv (mem_rightVerts.mpr ⟨e.1, hm'⟩)
      ext x
      simp only [edges_shiftRight, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun h' => h.2 h'.2), fun h => h.symm ▸ ⟨Or.inl rfl, hnot⟩⟩
  rcases M.isPerfect_or_isNearPerfect with hp | hn
  · exact Finset.singleton_injective (((hsdiff e₁ h₁).1 hp).symm.trans ((hsdiff e₂ h₂).1 hp))
  · exact Finset.singleton_injective (((hsdiff e₁ h₁).2 hn).symm.trans ((hsdiff e₂ h₂).2 hn))

private theorem insert_erase_insert_erase {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∉ s.erase a) : insert a ((insert b (s.erase a)).erase b) = s := by
  rw [Finset.erase_insert hb, Finset.insert_erase ha]

theorem jsvAdj_symm {M M' : JSVState n} : JSVAdj M M' ↔ JSVAdj M' M := by
  suffices hdir : ∀ A B : JSVState n, JSVAdj A B → JSVAdj B A from
    ⟨hdir M M', hdir M' M⟩
  rintro A B ⟨hne, e, hstep⟩
  refine ⟨hne.symm, ?_⟩
  rcases jsvProposalStep_cases hstep hne with
    ⟨hp, he, rfl⟩ | ⟨hh, rfl⟩ | ⟨hn, hu, u', hm, rfl⟩ | ⟨hn, hv, v', hm, rfl⟩
  · exact ⟨e, by rw [jsvProposalStep_add (A.hasHoles_removeEdge hp he), A.addEdge_removeEdge hp he]⟩
  · refine ⟨e, ?_⟩
    have hmem : e ∈ (A.addEdge hh).edges :=
      (JSVState.edges_addEdge A hh).symm ▸ Finset.mem_insert_self e A.edges
    rw [jsvProposalStep_remove (A.isPerfect_addEdge hh) hmem, A.removeEdge_addEdge hh]
  · obtain ⟨hn', hu', -⟩ := hasHoles_shiftLeft A hn hu hm
    exact ⟨(u', e.2), (jsvProposalStep_shiftLeft hn' hu' (Finset.mem_insert_self e _)).trans
      (JSVState.ext (insert_erase_insert_erase hm
        fun h => hu (mem_leftVerts.mpr ⟨e.2, Finset.mem_of_mem_erase h⟩)))⟩
  · obtain ⟨hn', -, hv'⟩ := hasHoles_shiftRight A hn hv hm
    exact ⟨(e.1, v'), (jsvProposalStep_shiftRight hn' hv' (Finset.mem_insert_self e _)).trans
      (JSVState.ext (insert_erase_insert_erase hm
        fun h => hv (mem_rightVerts.mpr ⟨e.1, Finset.mem_of_mem_erase h⟩)))⟩

/-- The uniform single-edge proposal chain on `JSVState n` (`n ≥ 1`). -/
noncomputable def jsvProposal (n : ℕ) [NeZero n] : MarkovChain (JSVState n) where
  step M := (PMF.uniformOfFintype (Fin n × Fin n)).map (jsvProposalStep M)

/-- Unfolding of `jsvProposal` at a state `M`. -/
theorem jsvProposal_apply (n : ℕ) [NeZero n] (M : JSVState n) :
    jsvProposal n M = (PMF.uniformOfFintype (Fin n × Fin n)).map (jsvProposalStep M) := by rfl

/-- Off-diagonal transition probability of `jsvProposal`: `1 / n^2` on JSV-adjacent pairs and `0`
otherwise. -/
theorem jsvProposal_apply_of_ne [NeZero n] {M M' : JSVState n} (hne : M ≠ M') :
    jsvProposal n M M' = if JSVAdj M M' then (((n * n : ℕ) : ℝ≥0∞)⁻¹) else 0 := by
  rw [jsvProposal_apply]
  split_ifs with hadj
  · obtain ⟨-, e₀, he₀⟩ := hadj
    rw [map_apply_eq_of_unique _ he₀ fun e _ he => jsvProposalStep_unique_of_ne he he₀ hne,
      PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  · exact map_apply_eq_zero_of_forall_ne _ fun e _ he => hadj ⟨hne, e, he⟩

/-- `jsvProposal` is symmetric across all state pairs. -/
theorem jsvProposal_symm [NeZero n] (M M' : JSVState n) :
    jsvProposal n M M' = jsvProposal n M' M := by
  rcases eq_or_ne M M' with rfl | hne
  · rfl
  · rw [jsvProposal_apply_of_ne hne, jsvProposal_apply_of_ne hne.symm]
    simp only [jsvAdj_symm]

/-- Non-lazy JSV Metropolis Markov chain on `JSVState n`. -/
@[expose] noncomputable def jsvMetropolis [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) : MarkovChain (JSVState n) :=
  metropolis (jsvProposal n) (jsvStationary lam w hlam hw)

/-- Lazy JSV Metropolis Markov chain on `JSVState n` (ECCC TR00-079, dated 19 July 2000,
published 21 September 2000, Section 3, p. 8; full-proof preprint of
[JerrumSinclairVigoda2004]). -/
@[expose] noncomputable def jsvChain [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) : MarkovChain (JSVState n) :=
  (jsvMetropolis lam w hlam hw).lazy

theorem isReversible_jsvMetropolis [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) :
    (jsvMetropolis lam w hlam hw).IsReversible (jsvStationary lam w hlam hw) :=
  isReversible_metropolis _ _

theorem isReversible_jsvChain [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) :
    (jsvChain lam w hlam hw).IsReversible (jsvStationary lam w hlam hw) :=
  (isReversible_jsvMetropolis lam w hlam hw).lazy

theorem isStationary_jsvChain [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) :
    (jsvChain lam w hlam hw).IsStationary (jsvStationary lam w hlam hw) :=
  (isReversible_jsvChain lam w hlam hw).isStationary

theorem jsvMetropolis_mul_apply_toReal_of_adj [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) {M M' : JSVState n}
    (hadj : JSVAdj M M') :
    (jsvStationary lam w hlam hw M).toReal * (jsvMetropolis lam w hlam hw M M').toReal =
      min (jsvStationary lam w hlam hw M).toReal (jsvStationary lam w hlam hw M').toReal /
        (n : ℝ) ^ 2 := by
  set π := jsvStationary lam w hlam hw
  have hne : M ≠ M' := hadj.1
  have hprop : jsvProposal n M M' = ((n * n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [jsvProposal_apply_of_ne hne, ite_eq_left hadj]
  have hprop0 : jsvProposal n M M' ≠ 0 := by
    rw [hprop, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  have hflow : π M * jsvMetropolis lam w hlam hw M M' =
      min (π M) (π M') * ((n * n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [jsvMetropolis, metropolis_apply_of_ne _ _ hne,
      metropolisRatio_of_symm _ _ (jsvProposal_symm M M') hprop0, hprop,
      mul_left_comm (π M), mul_comm ((n * n : ℕ) : ℝ≥0∞)⁻¹]
    congr 1
    rcases eq_or_ne (π M) 0 with h0 | h0
    · simp [h0]
    · rw [mul_min, mul_one, ENNReal.mul_div_cancel h0 (PMF.apply_ne_top π M), min_comm]
  have hreal := congrArg ENNReal.toReal hflow
  ennreal_to_real at hreal
  rw [ENNReal.toReal_min (PMF.apply_ne_top π M) (PMF.apply_ne_top π M'),
    Nat.cast_mul, ← sq, ← div_eq_mul_inv] at hreal
  exact hreal

/-- Exact off-diagonal ergodic flow of the lazy JSV chain:
`π(M) P(M, M') = min(π(M), π(M')) / (2 * n^2)` on JSV-adjacent pairs. -/
theorem jsvChain_mul_apply_toReal_of_adj [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) {M M' : JSVState n}
    (hadj : JSVAdj M M') :
    (jsvStationary lam w hlam hw M).toReal * (jsvChain lam w hlam hw M M').toReal =
      min (jsvStationary lam w hlam hw M).toReal (jsvStationary lam w hlam hw M').toReal /
        (2 * (n : ℝ) ^ 2) := by
  rw [jsvChain, lazy_apply_of_ne _ hadj.1]
  ennreal_to_real
  rw [mul_left_comm, jsvMetropolis_mul_apply_toReal_of_adj lam w hlam hw hadj]
  ring

theorem jsvChain_apply_eq_zero_of_not_adj [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) {M M' : JSVState n}
    (hne : M ≠ M') (hnadj : ¬JSVAdj M M') :
    jsvChain lam w hlam hw M M' = 0 := by
  rw [jsvChain, lazy_apply_of_ne _ hne, jsvMetropolis, metropolis_apply_of_ne _ _ hne,
    jsvProposal_apply_of_ne hne, ite_eq_right hnadj, zero_mul, mul_zero]

theorem edgeFlow_jsvChain_singleton [NeZero n] (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) {M M' : JSVState n}
    (hadj : JSVAdj M M') :
    (jsvChain lam w hlam hw).edgeFlow (jsvStationary lam w hlam hw) {M} {M'} =
      min (jsvStationary lam w hlam hw M).toReal (jsvStationary lam w hlam hw M').toReal /
        (2 * (n : ℝ) ^ 2) := by
  rw [edgeFlow_eq_sum, Finset.sum_singleton, Finset.sum_singleton]
  exact jsvChain_mul_apply_toReal_of_adj lam w hlam hw hadj

end ProposalAndChain

/-! ### Approximate-ideal weights, mass bounds, and `π_min` -/

section ApproxIdeal

variable {n : ℕ} {lam w : Fin n → Fin n → ℝ}

/-- Hole weights `w` approximate the ideal weights `idealWeight lam` within multiplicative factor
`r` when `r⁻¹ * idealWeight lam u v ≤ w u v ≤ r * idealWeight lam u v` for all `u, v` (ECCC
TR00-079, dated 19 July 2000, published 21 September 2000, Section 3, Eqs. (2) and (5), pp. 8 and
11; full-proof preprint of [JerrumSinclairVigoda2004]). -/
@[expose] def IsApproxIdeal (lam w : Fin n → Fin n → ℝ) (r : ℝ) : Prop :=
  ∀ u v : Fin n, r⁻¹ * idealWeight lam u v ≤ w u v ∧ w u v ≤ r * idealWeight lam u v

theorem isApproxIdeal_self (lam : Fin n → Fin n → ℝ) :
    IsApproxIdeal lam (idealWeight lam) 1 := by
  intro u v
  simp

theorem IsApproxIdeal.mono {r₁ r₂ : ℝ} (hlam : ∀ i j, 0 ≤ lam i j) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (h : IsApproxIdeal lam w r₁) : IsApproxIdeal lam w r₂ := by
  intro u v
  have hw_nn := idealWeight_nonneg hlam u v
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hr₁ hle) hw_nn).trans (h u v).1,
    (h u v).2.trans (mul_le_mul_of_nonneg_right hle hw_nn)⟩

theorem IsApproxIdeal.pos {r : ℝ} (hlam : ∀ i j, 0 < lam i j) (hr : 0 < r)
    (h : IsApproxIdeal lam w r) (u v : Fin n) : 0 < w u v :=
  lt_of_lt_of_le (mul_pos (inv_pos.mpr hr) (idealWeight_pos hlam u v)) (h u v).1

theorem sum_jsvWeight_le_of_isApproxIdeal {r : ℝ} (hlam : ∀ i j, 0 < lam i j)
    (h : IsApproxIdeal lam w r) :
    ∑ M : JSVState n, jsvWeight lam w M ≤ (r * (n : ℝ) ^ 2 + 1) * totalPerfectActivity lam := by
  rw [sum_jsvWeight_eq]
  have hsum : ∑ u : Fin n, ∑ v : Fin n, w u v * totalNearActivity lam u v ≤
      r * (n : ℝ) ^ 2 * totalPerfectActivity lam := by
    calc ∑ u : Fin n, ∑ v : Fin n, w u v * totalNearActivity lam u v
        ≤ ∑ u : Fin n, ∑ v : Fin n,
            r * idealWeight lam u v * totalNearActivity lam u v := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_right (h u v).2
            (totalNearActivity_nonneg (fun i j => (hlam i j).le) u v)
      _ = ∑ _u : Fin n, ∑ _v : Fin n, r * totalPerfectActivity lam := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, idealWeight_mul_totalNearActivity hlam u v]
      _ = r * (n : ℝ) ^ 2 * totalPerfectActivity lam := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

theorem perfectMass_ge_of_isApproxIdeal {r : ℝ} (hlam : ∀ i j, 0 < lam i j) (hr : 0 < r)
    (h : IsApproxIdeal lam w r) :
    1 / (r * (n : ℝ) ^ 2 + 1) ≤
      ∑ M ∈ perfectMatchings n,
        (jsvStationary lam w hlam (fun u v => (h.pos hlam hr u v).le) M).toReal := by
  have hw := fun u v => (h.pos hlam hr u v).le
  rw [jsvStationary_perfectMass]
  have hZ := sum_jsvWeight_pos hlam hw
  have hden : 0 < r * (n : ℝ) ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hden hZ, one_mul]
  exact (sum_jsvWeight_le_of_isApproxIdeal hlam h).trans_eq (mul_comm _ _)

/-- Under `IsApproxIdeal lam w 2`, perfect matchings carry stationary mass at least
`1 / (2 * n^2 + 1)` (ECCC TR00-079, dated 19 July 2000, published 21 September 2000, Section 3,
p. 8; full-proof preprint of [JerrumSinclairVigoda2004]). -/
theorem perfectMass_ge_of_isApproxIdeal_two (hlam : ∀ i j, 0 < lam i j)
    (h : IsApproxIdeal lam w 2) :
    1 / (2 * (n : ℝ) ^ 2 + 1) ≤
      ∑ M ∈ perfectMatchings n,
        (jsvStationary lam w hlam (fun u v => (h.pos hlam two_pos u v).le) M).toReal :=
  perfectMass_ge_of_isApproxIdeal hlam two_pos h

theorem nearMass_ge_of_isApproxIdeal {r : ℝ} (hlam : ∀ i j, 0 < lam i j) (hr : 0 < r)
    (h : IsApproxIdeal lam w r) (u v : Fin n) :
    1 / (r * (r * (n : ℝ) ^ 2 + 1)) ≤
      ∑ M ∈ nearPerfectMatchings n u v,
        (jsvStationary lam w hlam (fun i j => (h.pos hlam hr i j).le) M).toReal := by
  have hw := fun i j => (h.pos hlam hr i j).le
  have hpm := perfectMass_ge_of_isApproxIdeal hlam hr h
  have hpm_pos : 0 < ∑ M ∈ perfectMatchings n, (jsvStationary lam w hlam hw M).toReal := by
    rw [jsvStationary_perfectMass]
    exact div_pos (totalPerfectActivity_pos hlam) (sum_jsvWeight_pos hlam hw)
  have hmul : r⁻¹ * (∑ M ∈ perfectMatchings n, (jsvStationary lam w hlam hw M).toReal) ≤
      ∑ M ∈ nearPerfectMatchings n u v, (jsvStationary lam w hlam hw M).toReal := by
    rw [← le_div_iff₀ hpm_pos, nearMass_div_perfectMass lam w hlam hw u v,
      le_div_iff₀ (idealWeight_pos hlam u v)]
    exact (h u v).1
  calc 1 / (r * (r * (n : ℝ) ^ 2 + 1))
      = r⁻¹ * (1 / (r * (n : ℝ) ^ 2 + 1)) := by field_simp
    _ ≤ r⁻¹ * (∑ M ∈ perfectMatchings n, (jsvStationary lam w hlam hw M).toReal) :=
        mul_le_mul_of_nonneg_left hpm (inv_nonneg.mpr hr.le)
    _ ≤ ∑ M ∈ nearPerfectMatchings n u v, (jsvStationary lam w hlam hw M).toReal := hmul

/-- Under `IsApproxIdeal lam w 2`, each hole class `ℳ(u, v)` carries stationary mass at least
`1 / (4 * n^2 + 2)`. -/
theorem nearMass_ge_of_isApproxIdeal_two (hlam : ∀ i j, 0 < lam i j) (h : IsApproxIdeal lam w 2)
    (u v : Fin n) :
    1 / (4 * (n : ℝ) ^ 2 + 2) ≤
      ∑ M ∈ nearPerfectMatchings n u v,
        (jsvStationary lam w hlam (fun i j => (h.pos hlam two_pos i j).le) M).toReal := by
  have h2 : (4 * (n : ℝ) ^ 2 + 2 : ℝ) = 2 * (2 * (n : ℝ) ^ 2 + 1) := by ring
  simpa only [h2] using nearMass_ge_of_isApproxIdeal hlam two_pos h u v

private theorem piMinDenom_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < r * (r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ) := by
  have : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- Explicit `π_min` lower bound on `jsvStationary` for bounded edge activities under
`IsApproxIdeal lam w r` (`1 ≤ r`). -/
theorem jsvStationary_apply_toReal_ge {lam w : Fin n → Fin n → ℝ} {lamMin lamMax r : ℝ}
    (hmin_pos : 0 < lamMin) (hlo : ∀ i j, lamMin ≤ lam i j) (hhi : ∀ i j, lam i j ≤ lamMax)
    (hr : 1 ≤ r) (h : IsApproxIdeal lam w r) (M : JSVState n) :
    (lamMin / lamMax) ^ n / (r * (r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ)) ≤
      (jsvStationary lam w (fun i j => lt_of_lt_of_le hmin_pos (hlo i j))
        (fun i j => (h.pos (fun a b => lt_of_lt_of_le hmin_pos (hlo a b))
          (lt_of_lt_of_le zero_lt_one hr) i j).le) M).toReal := by
  have hlam : ∀ i j, 0 < lam i j := fun i j => lt_of_lt_of_le hmin_pos (hlo i j)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hw : ∀ i j, 0 ≤ w i j := fun i j => (h.pos hlam hr_pos i j).le
  rw [jsvStationary_apply_toReal]
  have hnum : r⁻¹ * lamMin ^ n ≤ jsvWeight lam w M := by
    rcases M.isPerfect_or_isNearPerfect with hp | hn
    · rw [jsvWeight_of_isPerfect lam w hp]
      calc r⁻¹ * lamMin ^ n ≤ 1 * lamMin ^ n :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr) (by positivity)
        _ = lamMin ^ M.edges.card := by rw [one_mul, hp]
        _ ≤ activity lam M := pow_le_activity hmin_pos.le hlo M
    · have hh := M.hasHoles_holeLeft_holeRight hn
      rw [jsvWeight_of_hasHoles lam w hh]
      have hid := le_idealWeight (fun i j => (hlam i j).le) (M.holeLeft hn) (M.holeRight hn)
        (totalNearActivity_pos hlam _ _)
      have hw_lb : r⁻¹ * lamMin ≤ w (M.holeLeft hn) (M.holeRight hn) :=
        (mul_le_mul_of_nonneg_left ((hlo _ _).trans hid) (inv_nonneg.mpr hr_pos.le)).trans (h _ _).1
      calc r⁻¹ * lamMin ^ n = (r⁻¹ * lamMin) * lamMin ^ M.edges.card := by
            rw [show lamMin ^ n = lamMin ^ (M.edges.card + 1) from congrArg (lamMin ^ ·) hn.symm,
              pow_succ', mul_assoc]
        _ ≤ w (M.holeLeft hn) (M.holeRight hn) * activity lam M :=
            mul_le_mul hw_lb (pow_le_activity hmin_pos.le hlo M) (by positivity) (hw _ _)
  have hZ_ub : ∑ M' : JSVState n, jsvWeight lam w M' ≤
      (r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ) * lamMax ^ n := by
    have hP_ub := totalPerfectActivity_le_factorial_mul_pow (fun i j => (hlam i j).le) hhi
    calc ∑ M' : JSVState n, jsvWeight lam w M'
        ≤ (r * (n : ℝ) ^ 2 + 1) * totalPerfectActivity lam :=
          sum_jsvWeight_le_of_isApproxIdeal hlam h
      _ ≤ (r * (n : ℝ) ^ 2 + 1) * ((n.factorial : ℝ) * lamMax ^ n) :=
          mul_le_mul_of_nonneg_left hP_ub (by positivity)
      _ = (r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ) * lamMax ^ n := by ring
  have hZ_pos : 0 < ∑ M' : JSVState n, jsvWeight lam w M' := sum_jsvWeight_pos hlam hw
  set D := r * (r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ)
  have hden_pos : 0 < D := piMinDenom_pos n hr_pos
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [pow_zero, div_le_div_iff₀ hden_pos hZ_pos, one_mul]
    rw [pow_zero, mul_one] at hnum hZ_ub
    calc ∑ M' : JSVState 0, jsvWeight lam w M'
        ≤ (r * ((0 : ℕ) : ℝ) ^ 2 + 1) * ((0 : ℕ).factorial : ℝ) := hZ_ub
      _ = D * r⁻¹ := by
          dsimp only [D]
          field_simp [hr_pos.ne']
      _ ≤ jsvWeight lam w M * D :=
          (mul_le_mul_of_nonneg_left hnum hden_pos.le).trans_eq (mul_comm _ _)
  · have hmax_pos : 0 < lamMax :=
      lt_of_lt_of_le hmin_pos
        ((hlo ⟨0, Nat.pos_of_ne_zero hn0⟩ ⟨0, Nat.pos_of_ne_zero hn0⟩).trans (hhi _ _))
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hZ_pos]
    calc lamMin ^ n * ∑ M' : JSVState n, jsvWeight lam w M'
        ≤ lamMin ^ n * ((r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ) * lamMax ^ n) :=
          mul_le_mul_of_nonneg_left hZ_ub (by positivity)
      _ = lamMax ^ n * D * (r⁻¹ * lamMin ^ n) := by
          dsimp only [D]
          field_simp [hr_pos.ne']
      _ ≤ jsvWeight lam w M * (lamMax ^ n * D) :=
          (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq (mul_comm _ _)

/-- Explicit logarithmic upper bound on `1 / π(M)` for mixing-time bounds from any start state. -/
theorem log_inv_jsvStationary_le {lam w : Fin n → Fin n → ℝ} {lamMin lamMax r : ℝ}
    (hmin_pos : 0 < lamMin) (hlo : ∀ i j, lamMin ≤ lam i j) (hhi : ∀ i j, lam i j ≤ lamMax)
    (hr : 1 ≤ r) (h : IsApproxIdeal lam w r) (M : JSVState n) :
    Real.log (1 / (jsvStationary lam w (fun i j => lt_of_lt_of_le hmin_pos (hlo i j))
        (fun i j => (h.pos (fun a b => lt_of_lt_of_le hmin_pos (hlo a b))
          (lt_of_lt_of_le zero_lt_one hr) i j).le) M).toReal) ≤
      (n : ℝ) * Real.log (lamMax / lamMin) +
        Real.log (r * (r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ)) := by
  have hlam : ∀ i j, 0 < lam i j := fun i j => lt_of_lt_of_le hmin_pos (hlo i j)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hw_pos : ∀ i j, 0 < w i j := fun i j => h.pos hlam hr_pos i j
  have hge := jsvStationary_apply_toReal_ge hmin_pos hlo hhi hr h M
  set p := (jsvStationary lam w hlam (fun i j => (hw_pos i j).le) M).toReal
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [jsvStationary_apply_toReal]
    exact div_pos (jsvWeight_pos hlam hw_pos M)
      (sum_jsvWeight_pos hlam (fun i j => (hw_pos i j).le))
  set C := r * (r * (n : ℝ) ^ 2 + 1) * (n.factorial : ℝ)
  have hC_pos : 0 < C := piMinDenom_pos n hr_pos
  rcases eq_or_ne n 0 with rfl | hn0
  · have h1 : (1 : ℝ) / C ≤ p := by simpa only [pow_zero] using hge
    have hinv : 1 / p ≤ C := by
      rw [div_le_iff₀ hp_pos]
      have := (div_le_iff₀ hC_pos).mp h1
      linarith
    calc Real.log (1 / p) ≤ Real.log C := Real.log_le_log (one_div_pos.mpr hp_pos) hinv
      _ = (0 : ℕ) * Real.log (lamMax / lamMin) + Real.log C := by simp
  · have hmax_pos : 0 < lamMax :=
      lt_of_lt_of_le hmin_pos ((hlo ⟨0, Nat.pos_of_ne_zero hn0⟩ ⟨0, Nat.pos_of_ne_zero hn0⟩).trans
        (hhi _ _))
    have hlb_pos : 0 < (lamMin / lamMax) ^ n / C := by positivity
    have hinv : 1 / p ≤ (lamMax / lamMin) ^ n * C := by
      have h1 := one_div_le_one_div_of_le hlb_pos hge
      refine h1.trans_eq ?_
      rw [one_div_div, div_pow, div_pow]
      field_simp [hmin_pos.ne', hmax_pos.ne']
    calc Real.log (1 / p) ≤ Real.log ((lamMax / lamMin) ^ n * C) :=
          Real.log_le_log (one_div_pos.mpr hp_pos) hinv
      _ = Real.log ((lamMax / lamMin) ^ n) + Real.log C :=
          Real.log_mul (by positivity) hC_pos.ne'
      _ = (n : ℝ) * Real.log (lamMax / lamMin) + Real.log C := by rw [Real.log_pow]

end ApproxIdeal

/-! ### Single-edge annealing stability and telescoping permanent ratio -/

section Annealing

variable {n : ℕ} {lam w : Fin n → Fin n → ℝ}

/-- Edge activities obtained by scaling a single edge `e₀` by `α` while keeping all other edges
unchanged. -/
@[expose] def scaleEdge (lam : Fin n → Fin n → ℝ) (e₀ : Fin n × Fin n) (α : ℝ)
    (i j : Fin n) : ℝ :=
  if (i, j) = e₀ then α * lam i j else lam i j

/-- Evaluating `scaleEdge` at the scaled edge `e₀` multiplies its activity by `α`. -/
@[simp, scoped grind =]
theorem scaleEdge_self (lam : Fin n → Fin n → ℝ) (e₀ : Fin n × Fin n) (α : ℝ) :
    scaleEdge lam e₀ α e₀.1 e₀.2 = α * lam e₀.1 e₀.2 := by
  simp only [scaleEdge, Prod.mk.eta, ite_true]

/-- Evaluating `scaleEdge` away from `e₀` leaves the activity unchanged. -/
@[scoped grind =]
theorem scaleEdge_of_ne (lam : Fin n → Fin n → ℝ) {e₀ : Fin n × Fin n} (α : ℝ)
    {i j : Fin n} (hne : (i, j) ≠ e₀) :
    scaleEdge lam e₀ α i j = lam i j := by
  simp only [scaleEdge, ite_eq_right hne]

theorem scaleEdge_pos (hlam : ∀ i j, 0 < lam i j) (e₀ : Fin n × Fin n) {α : ℝ} (hα : 0 < α)
    (i j : Fin n) : 0 < scaleEdge lam e₀ α i j := by
  unfold scaleEdge
  split_ifs <;> [exact mul_pos hα (hlam i j); exact hlam i j]

theorem activity_scaleEdge_of_mem (lam : Fin n → Fin n → ℝ) (e₀ : Fin n × Fin n) (α : ℝ)
    {M : JSVState n} (he : e₀ ∈ M.edges) :
    activity (scaleEdge lam e₀ α) M = α * activity lam M := by
  rw [activity, activity, ← Finset.mul_prod_erase M.edges _ he,
    ← Finset.mul_prod_erase M.edges _ he, scaleEdge_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun e hmem => scaleEdge_of_ne lam α (Finset.mem_erase.mp hmem).1

theorem activity_scaleEdge_of_notMem (lam : Fin n → Fin n → ℝ) (e₀ : Fin n × Fin n) (α : ℝ)
    {M : JSVState n} (he : e₀ ∉ M.edges) :
    activity (scaleEdge lam e₀ α) M = activity lam M := by
  rw [activity, activity]
  exact Finset.prod_congr rfl fun e hmem => scaleEdge_of_ne lam α fun h => he (h ▸ hmem)

private theorem activity_scaleEdge_bounds (hlam : ∀ i j, 0 ≤ lam i j) (e₀ : Fin n × Fin n)
    {α : ℝ} (hα1 : α ≤ 1) (M : JSVState n) :
    α * activity lam M ≤ activity (scaleEdge lam e₀ α) M ∧
      activity (scaleEdge lam e₀ α) M ≤ activity lam M := by
  by_cases he : e₀ ∈ M.edges
  · rw [activity_scaleEdge_of_mem lam e₀ α he]
    exact ⟨le_rfl, mul_le_of_le_one_left (activity_nonneg hlam M) hα1⟩
  · rw [activity_scaleEdge_of_notMem lam e₀ α he]
    exact ⟨mul_le_of_le_one_left (activity_nonneg hlam M) hα1, le_rfl⟩

private theorem sum_activity_scaleEdge_bounds (hlam : ∀ i j, 0 ≤ lam i j) (e₀ : Fin n × Fin n)
    {α : ℝ} (hα1 : α ≤ 1) (S : Finset (JSVState n)) :
    α * ∑ M ∈ S, activity lam M ≤ ∑ M ∈ S, activity (scaleEdge lam e₀ α) M ∧
      ∑ M ∈ S, activity (scaleEdge lam e₀ α) M ≤ ∑ M ∈ S, activity lam M := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun M _ => (activity_scaleEdge_bounds hlam e₀ hα1 M).1,
    Finset.sum_le_sum fun M _ => (activity_scaleEdge_bounds hlam e₀ hα1 M).2⟩

/-- Scaling a single edge activity by `α ∈ (0, 1]` perturbs every `idealWeight` by at most a factor
of `[α, α⁻¹]`. -/
theorem idealWeight_scaleEdge_bounds (hlam : ∀ i j, 0 < lam i j) (e₀ : Fin n × Fin n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (u v : Fin n) :
    α * idealWeight lam u v ≤ idealWeight (scaleEdge lam e₀ α) u v ∧
      idealWeight (scaleEdge lam e₀ α) u v ≤ α⁻¹ * idealWeight lam u v := by
  have hnn : ∀ i j, 0 ≤ lam i j := fun i j => (hlam i j).le
  obtain ⟨hP_lo, hP_hi⟩ := sum_activity_scaleEdge_bounds hnn e₀ hα1 (perfectMatchings n)
  obtain ⟨hN_lo, hN_hi⟩ := sum_activity_scaleEdge_bounds hnn e₀ hα1 (nearPerfectMatchings n u v)
  have hN_pos := totalNearActivity_pos hlam u v
  have hN'_pos := totalNearActivity_pos (scaleEdge_pos hlam e₀ hα0) u v
  rw [idealWeight, idealWeight]
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc, div_le_div_iff₀ hN_pos hN'_pos]
    calc α * totalPerfectActivity lam * totalNearActivity (scaleEdge lam e₀ α) u v
        ≤ totalPerfectActivity (scaleEdge lam e₀ α) * totalNearActivity (scaleEdge lam e₀ α) u v :=
          mul_le_mul_of_nonneg_right hP_lo hN'_pos.le
      _ ≤ totalPerfectActivity (scaleEdge lam e₀ α) * totalNearActivity lam u v :=
          mul_le_mul_of_nonneg_left hN_hi (totalPerfectActivity_pos (scaleEdge_pos hlam e₀ hα0)).le
  · rw [← mul_div_assoc, div_le_div_iff₀ hN'_pos hN_pos]
    calc totalPerfectActivity (scaleEdge lam e₀ α) * totalNearActivity lam u v
        ≤ totalPerfectActivity lam * totalNearActivity lam u v :=
          mul_le_mul_of_nonneg_right hP_hi hN_pos.le
      _ = α⁻¹ * totalPerfectActivity lam * (α * totalNearActivity lam u v) := by
          field_simp [hα0.ne']
      _ ≤ α⁻¹ * totalPerfectActivity lam * totalNearActivity (scaleEdge lam e₀ α) u v :=
          mul_le_mul_of_nonneg_left hN_lo
            (mul_nonneg (inv_nonneg.mpr hα0.le) (totalPerfectActivity_pos hlam).le)

/-- Scaling one edge activity by `α ∈ (0, 1]` degrades `IsApproxIdeal lam w r` to factor `r / α`. -/
theorem IsApproxIdeal.of_scaleEdge {r α : ℝ} (hlam : ∀ i j, 0 < lam i j) (hr : 0 < r)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (h : IsApproxIdeal lam w r) (e₀ : Fin n × Fin n) :
    IsApproxIdeal (scaleEdge lam e₀ α) w (r / α) := by
  intro u v
  obtain ⟨hlo, hhi⟩ := idealWeight_scaleEdge_bounds hlam e₀ hα0 hα1 u v
  obtain ⟨hw_lo, hw_hi⟩ := h u v
  refine ⟨?_, ?_⟩
  · calc (r / α)⁻¹ * idealWeight (scaleEdge lam e₀ α) u v
        ≤ (r / α)⁻¹ * (α⁻¹ * idealWeight lam u v) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = r⁻¹ * idealWeight lam u v := by field_simp [hr.ne', hα0.ne']
      _ ≤ w u v := hw_lo
  · calc w u v ≤ r * idealWeight lam u v := hw_hi
      _ = (r / α) * (α * idealWeight lam u v) := by field_simp [hα0.ne']
      _ ≤ (r / α) * idealWeight (scaleEdge lam e₀ α) u v :=
          mul_le_mul_of_nonneg_left hlo (by positivity)

/-- Multiplicatively rounding hole weights `w` within factor `r₂` degrades `IsApproxIdeal lam w r₁`
to `IsApproxIdeal lam w' (r₁ * r₂)`. -/
theorem IsApproxIdeal.mul_approx {w' : Fin n → Fin n → ℝ} {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    (h : IsApproxIdeal lam w r₁) (hw' : ∀ u v, r₂⁻¹ * w u v ≤ w' u v ∧ w' u v ≤ r₂ * w u v) :
    IsApproxIdeal lam w' (r₁ * r₂) := by
  intro u v
  refine ⟨?_, ?_⟩
  · calc (r₁ * r₂)⁻¹ * idealWeight lam u v
        = r₂⁻¹ * (r₁⁻¹ * idealWeight lam u v) := by rw [mul_inv, mul_comm r₁⁻¹, mul_assoc]
      _ ≤ r₂⁻¹ * w u v := mul_le_mul_of_nonneg_left (h u v).1 (inv_nonneg.mpr hr₂)
      _ ≤ w' u v := (hw' u v).1
  · calc w' u v ≤ r₂ * w u v := (hw' u v).2
      _ ≤ r₂ * (r₁ * idealWeight lam u v) := mul_le_mul_of_nonneg_left (h u v).2 hr₂
      _ = (r₁ * r₂) * idealWeight lam u v := by ring

/-- Single-step annealing invariant with dyadic rounding: a `6 / 5`-approximate weight table rounded
within factor `17 / 16` preserves `IsApproxIdeal ... 2` after scaling any single edge by
`α ∈ [3 / 4, 1]` (since `(6 / 5) * (17 / 16) / (3 / 4) = 17 / 10 ≤ 2`). -/
theorem isApproxIdeal_anneal_step {w' : Fin n → Fin n → ℝ} {α : ℝ} (hlam : ∀ i j, 0 < lam i j)
    (h : IsApproxIdeal lam w (6 / 5))
    (hw' : ∀ u v, (17 / 16 : ℝ)⁻¹ * w u v ≤ w' u v ∧ w' u v ≤ (17 / 16 : ℝ) * w u v)
    (hα_lo : 3 / 4 ≤ α) (hα_hi : α ≤ 1) (e₀ : Fin n × Fin n) :
    IsApproxIdeal (scaleEdge lam e₀ α) w' 2 := by
  have hα_pos : 0 < α := by linarith
  have hround := h.mul_approx (by norm_num) hw'
  have hscaled := hround.of_scaleEdge hlam (by norm_num) hα_pos hα_hi e₀
  refine hscaled.mono (fun i j => (scaleEdge_pos hlam e₀ hα_pos i j).le) (by positivity) ?_
  rw [div_le_iff₀ hα_pos]
  linarith

/-- Exact linear change in `totalPerfectActivity` under single-edge scaling. -/
theorem totalPerfectActivity_scaleEdge (lam : Fin n → Fin n → ℝ) (e₀ : Fin n × Fin n) (α : ℝ) :
    totalPerfectActivity (scaleEdge lam e₀ α) =
      totalPerfectActivity lam - (1 - α) * (lam e₀.1 e₀.2 * totalNearActivity lam e₀.1 e₀.2) := by
  rw [← sum_activity_perfectMatchings_mem_edge, totalPerfectActivity, totalPerfectActivity]
  rw [← Finset.sum_filter_add_sum_filter_not (perfectMatchings n) (fun M => e₀ ∈ M.edges),
    ← Finset.sum_filter_add_sum_filter_not (perfectMatchings n) (fun M => e₀ ∈ M.edges)
      (f := activity lam)]
  have hmem : ∑ M ∈ (perfectMatchings n).filter (fun M => e₀ ∈ M.edges),
      activity (scaleEdge lam e₀ α) M =
      α * ∑ M ∈ (perfectMatchings n).filter (fun M => e₀ ∈ M.edges), activity lam M := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun M hM =>
      activity_scaleEdge_of_mem lam e₀ α (Finset.mem_filter.mp hM).2
  have hnot : ∑ M ∈ (perfectMatchings n).filter (fun M => e₀ ∉ M.edges),
      activity (scaleEdge lam e₀ α) M =
      ∑ M ∈ (perfectMatchings n).filter (fun M => e₀ ∉ M.edges), activity lam M :=
    Finset.sum_congr rfl fun M hM =>
      activity_scaleEdge_of_notMem lam e₀ α (Finset.mem_filter.mp hM).2
  rw [hmem, hnot]
  ring

/-- Conditional probability that a stationary perfect matching contains `e₀`. -/
theorem toOuterMeasure_filter_perfect_mem_edge (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) (e₀ : Fin n × Fin n) :
    (((jsvStationary lam w hlam hw).filter {M | M.IsPerfect}
        (exists_isPerfect_mem_support_jsvStationary lam w hlam hw)).toOuterMeasure
        {M | e₀ ∈ M.edges}).toReal =
      lam e₀.1 e₀.2 * totalNearActivity lam e₀.1 e₀.2 / totalPerfectActivity lam := by
  set π := jsvStationary lam w hlam hw
  have hmul := congrArg ENNReal.toReal
    (toOuterMeasure_filter_mul_eq_inter π {M | M.IsPerfect} {M | e₀ ∈ M.edges}
      (exists_isPerfect_mem_support_jsvStationary lam w hlam hw))
  rw [ENNReal.toReal_mul] at hmul
  have hmeas (p : JSVState n → Prop) [DecidablePred p] :
      (π.toOuterMeasure {M | p M}).toReal = ∑ M ∈ Finset.univ.filter p, (π M).toReal := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_filter]
    exact Finset.sum_congr rfl fun M _ => by by_cases hp : p M <;> simp [hp]
  have hperf_m : (π.toOuterMeasure {M | M.IsPerfect}).toReal =
      totalPerfectActivity lam / ∑ M', jsvWeight lam w M' := by
    rw [hmeas (fun M => M.IsPerfect)]
    have hfp : Finset.univ.filter (fun M : JSVState n => M.IsPerfect) = perfectMatchings n := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_perfectMatchings]
    rw [hfp]
    exact jsvStationary_perfectMass lam w hlam hw
  have hinter_m : (π.toOuterMeasure ({M | M.IsPerfect} ∩ {M | e₀ ∈ M.edges})).toReal =
      lam e₀.1 e₀.2 * totalNearActivity lam e₀.1 e₀.2 / ∑ M', jsvWeight lam w M' := by
    rw [show ({M : JSVState n | M.IsPerfect} ∩ {M | e₀ ∈ M.edges}) =
      {M | M.IsPerfect ∧ e₀ ∈ M.edges} from rfl, hmeas (fun M => M.IsPerfect ∧ e₀ ∈ M.edges)]
    have hfilt : Finset.univ.filter (fun M : JSVState n => M.IsPerfect ∧ e₀ ∈ M.edges) =
        (perfectMatchings n).filter (fun M => e₀ ∈ M.edges) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_perfectMatchings]
    rw [hfilt]
    dsimp only [π]
    simp_rw [jsvStationary_apply_toReal]
    rw [← Finset.sum_div, ← sum_activity_perfectMatchings_mem_edge]
    congr 1
    exact Finset.sum_congr rfl fun M hM =>
      jsvWeight_of_isPerfect lam w (mem_perfectMatchings.mp (Finset.mem_filter.mp hM).1)
  rw [hperf_m, hinter_m] at hmul
  have hP := (totalPerfectActivity_pos hlam).ne'
  have hZ := (sum_jsvWeight_pos hlam hw).ne'
  have hden : totalPerfectActivity lam / ∑ M', jsvWeight lam w M' ≠ 0 := div_ne_zero hP hZ
  rw [eq_div_iff hP]
  refine mul_right_cancel₀ hden ?_
  rw [mul_right_comm, hmul]
  ring

/-- Single-edge telescoping permanent ratio identity: scaling a single edge `e₀` by `α` multiplies
`totalPerfectActivity` by `1 - (1 - α) * π(e₀ ∈ M | M ∈ ℳ)`. -/
theorem totalPerfectActivity_scaleEdge_div_eq_filter (lam w : Fin n → Fin n → ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ i j, 0 ≤ w i j) (e₀ : Fin n × Fin n) (α : ℝ) :
    totalPerfectActivity (scaleEdge lam e₀ α) / totalPerfectActivity lam =
      1 - (1 - α) * (((jsvStationary lam w hlam hw).filter {M | M.IsPerfect}
        (exists_isPerfect_mem_support_jsvStationary lam w hlam hw)).toOuterMeasure
        {M | e₀ ∈ M.edges}).toReal := by
  rw [totalPerfectActivity_scaleEdge, toOuterMeasure_filter_perfect_mem_edge lam w hlam hw e₀]
  have hP := (totalPerfectActivity_pos hlam).ne'
  field_simp

/-- Range bound for single-edge scaling: for `α ≤ 1`, the permanent ratio lies in `[α, 1]`. -/
theorem totalPerfectActivity_scaleEdge_div_mem_Icc {lam : Fin n → Fin n → ℝ}
    (hlam : ∀ i j, 0 < lam i j) (e₀ : Fin n × Fin n) {α : ℝ} (hα1 : α ≤ 1) :
    α ≤ totalPerfectActivity (scaleEdge lam e₀ α) / totalPerfectActivity lam ∧
      totalPerfectActivity (scaleEdge lam e₀ α) / totalPerfectActivity lam ≤ 1 := by
  have hP := totalPerfectActivity_pos hlam
  obtain ⟨hlo, hhi⟩ := sum_activity_scaleEdge_bounds (fun i j => (hlam i j).le) e₀ hα1
    (perfectMatchings n)
  exact ⟨(le_div_iff₀ hP).mpr hlo, (div_le_one hP).mpr hhi⟩

end Annealing

/-! ### Boundary and non-vacuity witnesses -/

private example :
    let M : JSVState 1 := JSVState.idState 1
    let M' : JSVState 1 := M.removeEdge (JSVState.isPerfect_ofPerm 1)
      ((JSVState.mem_edges_ofPerm 1 0 0).mpr rfl)
    JSVAdj M M' ∧ JSVAdj M' M := by
  intro M M'
  have hne : M ≠ M' := fun h =>
    JSVState.not_isNearPerfect_of_isPerfect (M := M) (JSVState.isPerfect_ofPerm 1)
      (h.symm ▸ ((M.hasHoles_removeEdge _ _).1 : M'.IsNearPerfect))
  have hadj : JSVAdj M M' :=
    ⟨hne, (0, 0), jsvProposalStep_remove (JSVState.isPerfect_ofPerm 1) _⟩
  exact ⟨hadj, jsvAdj_symm.mp hadj⟩

private example :
    let lam : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
    let hlam : ∀ i j : Fin 2, 0 < lam i j := fun _ _ => zero_lt_one
    let w := idealWeight lam
    let hw : ∀ i j : Fin 2, 0 ≤ w i j := fun i j => (idealWeight_pos hlam i j).le
    let M : JSVState 2 := JSVState.idState 2
    let M' : JSVState 2 := M.removeEdge (JSVState.isPerfect_ofPerm 1)
      ((JSVState.mem_edges_ofPerm 1 0 0).mpr rfl)
    0 < (jsvChain lam w hlam hw).edgeFlow (jsvStationary lam w hlam hw) {M} {M'} ∧
      IsApproxIdeal (scaleEdge lam (0, 0) (3 / 4)) w 2 := by
  intro lam hlam w hw M M'
  have hne : M ≠ M' := fun h =>
    JSVState.not_isNearPerfect_of_isPerfect (M := M) (JSVState.isPerfect_ofPerm 1)
      (h.symm ▸ ((M.hasHoles_removeEdge _ _).1 : M'.IsNearPerfect))
  have hadj : JSVAdj M M' :=
    ⟨hne, (0, 0), jsvProposalStep_remove (JSVState.isPerfect_ofPerm 1) _⟩
  refine ⟨?_, ?_⟩
  · rw [edgeFlow_jsvChain_singleton lam w hlam hw hadj]
    have hpos (S : JSVState 2) : 0 < (jsvStationary lam w hlam hw S).toReal := by
      rw [jsvStationary_apply_toReal]
      exact div_pos (jsvWeight_pos hlam (idealWeight_pos hlam) S) (sum_jsvWeight_pos hlam hw)
    exact div_pos (lt_min (hpos M) (hpos M')) (by positivity)
  · exact isApproxIdeal_anneal_step hlam
      ((isApproxIdeal_self lam).mono (fun i j => (hlam i j).le) zero_lt_one (by norm_num))
      (fun u v => ⟨mul_le_of_le_one_left (hw u v) (by norm_num),
        le_mul_of_one_le_left (hw u v) (by norm_num)⟩)
      le_rfl (by norm_num) (0, 0)

end Cslib.Probability.MarkovChain.Permanent
