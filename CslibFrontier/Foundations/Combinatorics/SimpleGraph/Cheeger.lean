/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CslibFrontier.Probability.MarkovChain.Conductance
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized graph Laplacian and discrete Cheeger inequalities

For a finite simple graph `G : SimpleGraph V` (not necessarily regular), this module formalizes
Fan Chung's normalized Laplacian `𝓛_G = T^{-1/2} L T^{-1/2}`, vertex-set volume `vol(S)`,
conductance (Cheeger constant) `h_G`, spectral gap `λ_G = λ_1`, explicit sweep-cut rounding, and
both the general-degree normalized Cheeger inequality ([Chung1997], Chapters 1–2) and the
combinatorial-Laplacian Cheeger inequality ([Chung1997], §2.5; [AlonMilman1985]):

1. **Normalized Laplacian and Rayleigh quotient** ([Chung1997], §1.2, pp. 2–5):
   * `SimpleGraph.degInvSqrtMatrix` (`T^{-1/2}`, with convention `T^{-1}(v, v) = 0` at isolated
     vertices `d_v = 0`) and `SimpleGraph.normLapMatrix` (`𝓛_G = T^{-1/2} L T^{-1/2}`), proved
     symmetric and positive semidefinite with kernel vector `v ↦ √(d_v)` and quadratic form
     `f ⬝ᵥ (L *ᵥ f) = (1 / 2) ∑_{u, v : G.Adj u v} (f u - f v)²`.
   * `SimpleGraph.normSpectralGap` (`λ_G`, [Chung1997], Eq. (1.2), p. 4): infimum of
     `SimpleGraph.normRayleigh` over `f : V → ℝ` with `∑ v, f v * d_v = 0` and
     `0 < ∑ v, f v ^ 2 * d_v` (`0` on edgeless graphs `G = ⊥`; equal to the second eigenvalue
     `λ_1` of `SimpleGraph.normLapMatrix` when `G` has no isolated vertices, whereas isolated
     vertices contribute extra `0` eigenvalues to `normLapMatrix` while `normRayleigh` ignores
     `d_v = 0` coordinates), satisfying `0 ≤ λ_G ≤ 2`, `λ_{K_n} = n / (n - 1)` for `2 ≤ n`
     (Example 1.1, p. 6), and `λ_G ≤ 1` when two positive-degree vertices are nonadjacent
     (Lemma 1.7(iii), p. 7).
2. **Conductance, sweep-cut rounding, and normalized Cheeger inequality** ([Chung1997], §§2.2–2.3,
   pp. 24–28):
   * `SimpleGraph.vol`, `SimpleGraph.totalVol`, `SimpleGraph.setConductance` (`h_G(S)` in Eq. (2.1),
     p. 24), and `SimpleGraph.conductance` (`h_G` in Eq. (2.2), p. 24).
   * **Upper bound** (`SimpleGraph.normSpectralGap_le_two_mul_conductance`, Lemma 2.1, p. 25):
     `λ_G ≤ 2 h_G`.
   * **Sweep-cut rounding** (`SimpleGraph.exists_sweep_cut_le`, proof of Theorems 2.2–2.3,
     pp. 26–28): for every `f` with `∑ v, f v * d_v = 0` and `0 < ∑ v, f v ^ 2 * d_v`, there is an
     explicit threshold cut `S` (`0 < vol S ≤ vol(G) / 2`) satisfying
     `1 - √(1 - h_G(S)²) ≤ R_G(f)` and `h_G(S) ≤ √(2 R_G(f))`.
   * **Lower bounds** (`SimpleGraph.one_sub_sqrt_one_sub_conductance_sq_le_normSpectralGap`,
     Theorem 2.3, p. 27; `SimpleGraph.conductance_sq_div_two_le_normSpectralGap` and
     `SimpleGraph.conductance_sq_div_two_lt_normSpectralGap`, Theorem 2.2, p. 26):
     `h_G² / 2 ≤ 1 - √(1 - h_G²) ≤ λ_G`, with strict inequality `h_G² / 2 < λ_G` whenever
     `0 < h_G` (in particular for every connected graph on at least two vertices).
3. **Combinatorial Laplacian / Fiedler algebraic connectivity** ([Chung1997], §2.5, pp. 34–35;
   [AlonMilman1985]):
   * `SimpleGraph.isoperimetricNum` (`h'_G`) and `SimpleGraph.algConnectivity` (`λ'_1`), with
     `λ'_1 ≤ 2 h'_G` (`algConnectivity_le_two_mul_isoperimetricNum`), explicit cardinality
     sweep-cut rounding (`exists_card_sweep_cut_le`), and `(h'_G)² ≤ 2 Δ λ'_1`
     (`isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity`).

For port-labeled `d`-regular multigraphs (`Cslib.RotationMap`), see
`CslibFrontier.Foundations.Combinatorics.Expander.Cheeger`.

## Main definitions

* `SimpleGraph.vol`, `SimpleGraph.totalVol`: degree-sum volume of a vertex set and of the graph.
* `SimpleGraph.setConductance`, `SimpleGraph.conductance`: cut conductance `h_G(S)` and Cheeger
  constant `h_G`.
* `SimpleGraph.degInvSqrtMatrix`, `SimpleGraph.normLapMatrix`: inverse-square-root degree matrix
  `T^{-1/2}` and normalized Laplacian `𝓛_G = T^{-1/2} L T^{-1/2}`.
* `SimpleGraph.normRayleigh`, `SimpleGraph.normSpectralGap`: normalized Rayleigh quotient and
  spectral gap `λ_G = λ_1`.
* `SimpleGraph.isoperimetricNum`, `SimpleGraph.algConnectivity`: vertex-cardinality isoperimetric
  number `h'_G` and combinatorial-Laplacian algebraic connectivity `λ'_1`.

## Main results

* `SimpleGraph.normLapMatrix_apply`, `SimpleGraph.isSymm_normLapMatrix`,
  `SimpleGraph.posSemidef_normLapMatrix`, `SimpleGraph.normLapMatrix_mulVec_sqrt_degree`:
  matrix properties of `𝓛_G`.
* `SimpleGraph.normSpectralGap_top`, `SimpleGraph.normSpectralGap_le_two`,
  `SimpleGraph.normSpectralGap_le_one_of_ne_top`: exact `K_n` value and general upper bounds.
* `SimpleGraph.normSpectralGap_le_two_mul_conductance`: easy half `λ_G ≤ 2 h_G`
  ([Chung1997], Lemma 2.1).
* `SimpleGraph.exists_sweep_cut_le`: explicit threshold sweep-cut rounding for any vector
  orthogonal to degrees.
* `SimpleGraph.one_sub_sqrt_one_sub_conductance_sq_le_normSpectralGap`: strengthened Cheeger lower
  bound `1 - √(1 - h_G²) ≤ λ_G` ([Chung1997], Theorem 2.3).
* `SimpleGraph.conductance_sq_div_two_le_normSpectralGap`,
  `SimpleGraph.conductance_sq_div_two_lt_normSpectralGap`,
  `SimpleGraph.conductance_sq_div_two_lt_normSpectralGap_of_connected`: Cheeger lower bound
  `h_G² / 2 ≤ λ_G` and strict inequality `h_G² / 2 < λ_G` ([Chung1997], Theorem 2.2).
* `SimpleGraph.algConnectivity_le_two_mul_isoperimetricNum`,
  `SimpleGraph.exists_card_sweep_cut_le`,
  `SimpleGraph.isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity`,
  `SimpleGraph.isoperimetricNum_sq_div_two_mul_maxDegree_le_algConnectivity`: combinatorial
  Laplacian Cheeger inequality ([Chung1997], §2.5; [AlonMilman1985]).
* `SimpleGraph.IsRegularOfDegree.conductance_eq`,
  `SimpleGraph.IsRegularOfDegree.normSpectralGap_eq`: specialization to `d`-regular graphs.

## References

* [F. R. K. Chung, *Spectral Graph Theory*][Chung1997], Chapters 1–2.
* [N. Alon and V. D. Milman, *λ₁, Isoperimetric Inequalities for Graphs, and
  Superconcentrators*][AlonMilman1985].
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Interedge summation helpers -/

section InteredgeSums

omit [Fintype V] in
private theorem card_interedges_comm' (s t : Finset V) :
    #(G.interedges s t) = #(G.interedges t s) :=
  card_bij (fun e _ => e.swap) (fun _ he => G.swap_mem_interedges_iff.2 he)
    (fun _ _ _ _ h => Prod.swap_injective h)
    (fun e he => ⟨e.swap, G.swap_mem_interedges_iff.2 he, e.swap_swap⟩)

private theorem sum_interedges_univ_eq (h : V → V → ℝ) :
    (∑ e ∈ G.interedges univ univ, h e.1 e.2) =
      ∑ u : V, ∑ v : V, if G.Adj u v then h u v else 0 := by
  rw [SimpleGraph.interedges, Rel.interedges, sum_filter, sum_product]

private theorem sum_interedges_univ_fst (g : V → ℝ) :
    (∑ e ∈ G.interedges univ univ, g e.1) = ∑ u : V, g u * G.degree u := by
  rw [sum_interedges_univ_eq G (fun u _ => g u)]
  refine sum_congr rfl fun u _ => ?_
  rw [G.degree_eq_sum_if_adj (R := ℝ) u, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

private theorem sum_interedges_univ_snd (g : V → ℝ) :
    (∑ e ∈ G.interedges univ univ, g e.2) = ∑ v : V, g v * G.degree v := by
  have hswap : (∑ e ∈ G.interedges univ univ, g e.2) =
      ∑ e ∈ G.interedges univ univ, g e.1 := by
    refine sum_bij (fun e _ => e.swap) (fun _ he => G.swap_mem_interedges_iff.2 he)
      (fun _ _ _ _ h => Prod.swap_injective h)
      (fun e he => ⟨e.swap, G.swap_mem_interedges_iff.2 he, e.swap_swap⟩)
      (fun _ _ => rfl)
  rw [hswap, sum_interedges_univ_fst G]

omit [Fintype V] in
private theorem sum_adjWeight_interedges (A B : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) = #(G.interedges A B) := by
  rw [SimpleGraph.interedges, Rel.interedges, card_filter, Nat.cast_sum, sum_product]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> simp

end InteredgeSums

/-! ### Volume and conductance (`h_G`) -/

section Conductance

/-- **Volume** `vol(S)` of a vertex subset `S ⊆ V` ([Chung1997], §2.2, p. 24): sum of the degrees
of the vertices in `S`. -/
@[expose]
def vol (S : Finset V) : ℕ := ∑ v ∈ S, G.degree v

/-- **Total volume** `vol(G) = ∑_{v ∈ V} d_v` ([Chung1997], §1.2, p. 5). -/
@[expose]
def totalVol : ℕ := G.vol univ

@[simp]
theorem vol_empty : G.vol ∅ = 0 := sum_empty

@[simp]
theorem vol_singleton (v : V) : G.vol {v} = G.degree v := sum_singleton _ _

theorem vol_mono {S T : Finset V} (hST : S ⊆ T) : G.vol S ≤ G.vol T :=
  sum_le_sum_of_subset hST

theorem totalVol_eq_two_mul_card_edgeFinset : G.totalVol = 2 * #G.edgeFinset := by
  classical
  exact G.sum_degrees_eq_twice_card_edges

@[simp]
theorem totalVol_eq_zero_iff : G.totalVol = 0 ↔ G = ⊥ := by
  classical
  rw [G.totalVol_eq_two_mul_card_edgeFinset, Nat.mul_eq_zero, or_iff_right (by omega),
    card_eq_zero, edgeFinset_eq_empty]

theorem IsRegularOfDegree.vol_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (S : Finset V) :
    G.vol S = d * #S := by
  simp only [vol, hd.degree_eq, sum_const, smul_eq_mul, Nat.mul_comm]

private theorem degree_eq_zero_of_eq_bot (hbot : G = ⊥) (v : V) : G.degree v = 0 :=
  Nat.eq_zero_of_not_pos ((G.degree_pos_iff_exists_adj v).not.2 fun ⟨_, hw⟩ => by
    rw [hbot] at hw; exact hw)

variable [DecidableEq V]

theorem vol_add_vol_compl (S : Finset V) : G.vol S + G.vol Sᶜ = G.totalVol :=
  sum_add_sum_compl S _

omit [DecidableEq V] in
/-- In any loopless simple graph, every vertex `u` satisfies `2 * d_u ≤ vol(G)`, since each of the
`d_u` neighbors of `u` lies outside `{u}` and has degree at least `1`. -/
theorem two_mul_degree_le_totalVol (u : V) : 2 * G.degree u ≤ G.totalVol := by
  classical
  have hsub : G.neighborFinset u ⊆ ({u} : Finset V)ᶜ := fun w hw => by
    rw [mem_compl, mem_singleton]
    exact (G.ne_of_adj ((G.mem_neighborFinset u w).1 hw)).symm
  have hdeg : G.degree u ≤ G.vol ({u} : Finset V)ᶜ := by
    calc G.degree u
        = ∑ _w ∈ G.neighborFinset u, 1 := by
          simp only [sum_const, card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
      _ ≤ ∑ w ∈ G.neighborFinset u, G.degree w := by
          refine sum_le_sum fun w hw => ?_
          exact (G.degree_pos_iff_exists_adj w).2 ⟨u, ((G.mem_neighborFinset u w).1 hw).symm⟩
      _ ≤ G.vol ({u} : Finset V)ᶜ := G.vol_mono hsub
  have hcompl := G.vol_add_vol_compl {u}
  rw [vol_singleton] at hcompl
  omega

/-- Every edge in `G.interedges S Sᶜ` starts in `S`, so `#(G.interedges S Sᶜ) ≤ vol(S)`. -/
theorem card_interedges_compl_le_vol (S : Finset V) : #(G.interedges S Sᶜ) ≤ G.vol S := by
  have hsub : G.interedges S Sᶜ ⊆ S.biUnion fun u => (G.neighborFinset u).map
      ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    intro ⟨u, v⟩ he
    obtain ⟨hu, _, hadj⟩ := G.mem_interedges_iff.1 he
    exact mem_biUnion.2 ⟨u, hu, mem_map.2 ⟨v, (G.mem_neighborFinset u v).2 hadj, rfl⟩⟩
  calc #(G.interedges S Sᶜ)
      ≤ #(S.biUnion fun u => (G.neighborFinset u).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := card_le_card hsub
    _ ≤ ∑ u ∈ S, #((G.neighborFinset u).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := card_biUnion_le
    _ = G.vol S := by simp only [card_map, card_neighborFinset_eq_degree, vol]

/-- **Set conductance** `h_G(S) = |E(S, Sᶜ)| / min(vol S, vol Sᶜ)` ([Chung1997], §2.2, Eq. (2.1),
p. 24). -/
noncomputable def setConductance (S : Finset V) : ℝ :=
  (#(G.interedges S Sᶜ) : ℝ) / (min (G.vol S) (G.vol Sᶜ) : ℕ)

theorem setConductance_def (S : Finset V) :
    G.setConductance S = (#(G.interedges S Sᶜ) : ℝ) / (min (G.vol S) (G.vol Sᶜ) : ℕ) := by
  rfl

@[simp]
theorem setConductance_compl (S : Finset V) : G.setConductance Sᶜ = G.setConductance S := by
  simp only [setConductance, compl_compl, card_interedges_comm' G Sᶜ S, min_comm]

theorem setConductance_eq_of_two_mul_vol_le {S : Finset V} (hS : 2 * G.vol S ≤ G.totalVol) :
    G.setConductance S = (#(G.interedges S Sᶜ) : ℝ) / G.vol S := by
  have hcompl := G.vol_add_vol_compl S
  rw [setConductance, min_eq_left (by omega)]

/-- **Cheeger constant (conductance)** `h_G` ([Chung1997], §2.2, Eq. (2.2), p. 24): infimum of
`|E(S, Sᶜ)| / vol(S)` over vertex subsets `S` with `0 < vol(S)` and `2 * vol(S) ≤ vol(G)` (`0` on
edgeless graphs `G = ⊥`). Equivalent to `inf_{0 < min(vol S, vol Sᶜ)} h_G(S)` via
`conductance_eq_iInf_setConductance`. -/
noncomputable def conductance : ℝ :=
  ⨅ S : {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol},
    (#(G.interedges S.val S.valᶜ) : ℝ) / G.vol S.val

theorem conductance_def :
    G.conductance =
      ⨅ S : {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol},
        (#(G.interedges S.val S.valᶜ) : ℝ) / G.vol S.val := by
  rfl

theorem conductance_nonneg : 0 ≤ G.conductance := by
  exact Real.iInf_nonneg fun _ => by positivity

theorem conductance_eq_zero_of_eq_bot (hbot : G = ⊥) : G.conductance = 0 := by
  have hempty : IsEmpty {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol} :=
    ⟨fun ⟨S, hpos, _⟩ => by
      simp only [vol, degree_eq_zero_of_eq_bot G hbot, sum_const_zero, lt_irrefl] at hpos⟩
  exact Real.iInf_of_isEmpty _

@[simp]
theorem conductance_bot : (⊥ : SimpleGraph V).conductance = 0 :=
  (⊥ : SimpleGraph V).conductance_eq_zero_of_eq_bot rfl

theorem conductance_mul_vol_le {S : Finset V} (hS : 2 * G.vol S ≤ G.totalVol) :
    G.conductance * G.vol S ≤ #(G.interedges S Sᶜ) := by
  rcases Nat.eq_zero_or_pos (G.vol S) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · have hb : BddBelow (Set.range
        fun S : {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol} =>
          (#(G.interedges S.val S.valᶜ) : ℝ) / G.vol S.val) :=
      ⟨0, Set.forall_mem_range.2 fun _ => by positivity⟩
    rw [← le_div_iff₀ (Nat.cast_pos.2 hpos)]
    exact ciInf_le hb ⟨S, hpos, hS⟩

theorem conductance_le_setConductance {S : Finset V} (hpos : 0 < min (G.vol S) (G.vol Sᶜ)) :
    G.conductance ≤ G.setConductance S := by
  have hcompl := G.vol_add_vol_compl S
  rcases le_total (G.vol S) (G.vol Sᶜ) with hle | hle
  · have h2 : 2 * G.vol S ≤ G.totalVol := by omega
    have hvol_pos : 0 < G.vol S := by omega
    rw [G.setConductance_eq_of_two_mul_vol_le h2, le_div_iff₀ (Nat.cast_pos.2 hvol_pos)]
    exact G.conductance_mul_vol_le h2
  · have h2 : 2 * G.vol Sᶜ ≤ G.totalVol := by omega
    have hvol_pos : 0 < G.vol Sᶜ := by omega
    rw [← G.setConductance_compl S, G.setConductance_eq_of_two_mul_vol_le h2,
      le_div_iff₀ (Nat.cast_pos.2 hvol_pos)]
    exact G.conductance_mul_vol_le h2

omit [DecidableEq V] in
private theorem nonempty_validCut_of_ne_bot (hG : G ≠ ⊥) :
    Nonempty {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol} := by
  classical
  obtain ⟨e, he⟩ := edgeFinset_nonempty.2 hG
  induction e using Sym2.ind with | _ u w =>
  have hu_pos : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨w, mem_edgeFinset.1 he⟩
  exact ⟨⟨{u}, by simpa only [vol_singleton] using hu_pos,
    by simpa only [vol_singleton] using G.two_mul_degree_le_totalVol u⟩⟩

/-- Equivalence with [Chung1997], Eq. (2.2): `h_G = ⨅_{0 < min(vol S, vol Sᶜ)} h_G(S)`. -/
theorem conductance_eq_iInf_setConductance :
    G.conductance =
      ⨅ S : {S : Finset V // 0 < min (G.vol S) (G.vol Sᶜ)}, G.setConductance S.val := by
  by_cases hbot : G = ⊥
  · rw [G.conductance_eq_zero_of_eq_bot hbot]
    have hempty : IsEmpty {S : Finset V // 0 < min (G.vol S) (G.vol Sᶜ)} :=
      ⟨fun ⟨S, hpos⟩ => by
        simp only [vol, degree_eq_zero_of_eq_bot G hbot, sum_const_zero, min_self,
          lt_irrefl] at hpos⟩
    exact (Real.iInf_of_isEmpty _).symm
  · obtain ⟨⟨S₀, hS₀_pos, hS₀_2⟩⟩ := nonempty_validCut_of_ne_bot G hbot
    have hne1 : Nonempty {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol} :=
      ⟨⟨S₀, hS₀_pos, hS₀_2⟩⟩
    have hne2 : Nonempty {S : Finset V // 0 < min (G.vol S) (G.vol Sᶜ)} := by
      have hcompl := G.vol_add_vol_compl S₀
      exact ⟨⟨S₀, by omega⟩⟩
    have hb2 : BddBelow (Set.range fun S : {S : Finset V // 0 < min (G.vol S) (G.vol Sᶜ)} =>
        G.setConductance S.val) :=
      ⟨0, Set.forall_mem_range.2 fun _ => by unfold setConductance; positivity⟩
    refine le_antisymm (le_ciInf fun S => G.conductance_le_setConductance S.property) ?_
    refine le_ciInf fun ⟨S, hpos, h2⟩ => ?_
    have hcompl := G.vol_add_vol_compl S
    have hmin_pos : 0 < min (G.vol S) (G.vol Sᶜ) := by omega
    calc (⨅ T : {T : Finset V // 0 < min (G.vol T) (G.vol Tᶜ)}, G.setConductance T.val)
        ≤ G.setConductance S := ciInf_le hb2 ⟨S, hmin_pos⟩
      _ = (#(G.interedges S Sᶜ) : ℝ) / G.vol S := G.setConductance_eq_of_two_mul_vol_le h2

theorem le_conductance_iff (hG : G ≠ ⊥) {c : ℝ} :
    c ≤ G.conductance ↔
      ∀ S : Finset V, 0 < G.vol S → 2 * G.vol S ≤ G.totalVol →
        c * G.vol S ≤ #(G.interedges S Sᶜ) := by
  have := nonempty_validCut_of_ne_bot G hG
  exact ⟨fun h S _ h2 =>
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (G.conductance_mul_vol_le h2),
    fun h => le_ciInf fun ⟨S, hpos, h2⟩ => (le_div_iff₀ (Nat.cast_pos.2 hpos)).2 (h S hpos h2)⟩

/-- For every finite simple graph, `h_G ≤ 1` (witnessed by a singleton positive-degree vertex when
`G ≠ ⊥`). -/
theorem conductance_le_one : G.conductance ≤ 1 := by
  by_cases hbot : G = ⊥
  · rw [G.conductance_eq_zero_of_eq_bot hbot]
    exact zero_le_one
  · obtain ⟨⟨S, hS_pos, hS_2⟩⟩ := nonempty_validCut_of_ne_bot G hbot
    have hmul := G.conductance_mul_vol_le hS_2
    have hreal : (#(G.interedges S Sᶜ) : ℝ) ≤ G.vol S := by
      exact_mod_cast G.card_interedges_compl_le_vol S
    have hvol_pos : (0 : ℝ) < G.vol S := Nat.cast_pos.2 hS_pos
    exact (le_div_iff₀ hvol_pos).2 (hmul.trans hreal) |>.trans_eq (div_self hvol_pos.ne')

/-- For any connected simple graph on at least two vertices, `2 / vol(G) ≤ h_G`
([Chung1997], §2.3, p. 28). -/
theorem two_div_totalVol_le_conductance [Nontrivial V] (hconn : G.Connected) :
    2 / (G.totalVol : ℝ) ≤ G.conductance := by
  have hne_bot : G ≠ ⊥ := by
    obtain ⟨u, w, huw⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u w
    rcases p with _ | @⟨_, x, _, hadj, _⟩
    · exact absurd rfl huw
    · intro hbot
      rw [hbot] at hadj
      exact hadj
  have htot_pos : (0 : ℝ) < G.totalVol :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.totalVol_eq_zero_iff.not.2 hne_bot))
  refine (G.le_conductance_iff hne_bot).2 fun S hpos h2 => ?_
  obtain ⟨u, huS⟩ := S.nonempty_of_ne_empty
    (by intro h; simp only [h, vol_empty, lt_irrefl] at hpos)
  have hcompl_pos : 0 < G.vol Sᶜ := by
    have h := G.vol_add_vol_compl S
    omega
  obtain ⟨w, hwS⟩ := Sᶜ.nonempty_of_ne_empty
    (by intro h; simp only [h, vol_empty, lt_irrefl] at hcompl_pos)
  obtain ⟨p⟩ := hconn u w
  obtain ⟨d, -, hdS, hdS'⟩ := p.exists_boundary_dart (S : Set V) huS (mem_compl.1 hwS)
  have hmem : (d.fst, d.snd) ∈ G.interedges S Sᶜ :=
    G.mk_mem_interedges_iff.2 ⟨hdS, mem_compl.2 hdS', d.adj⟩
  have hcard1 : (1 : ℝ) ≤ #(G.interedges S Sᶜ) :=
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, hmem⟩)
  have h2' : 2 * (G.vol S : ℝ) ≤ G.totalVol := by exact_mod_cast h2
  rw [div_mul_eq_mul_div, div_le_iff₀ htot_pos]
  nlinarith

/-- On at least two vertices with no isolated vertices, `G` is connected iff `0 < h_G`
([Chung1997], §2.2, p. 24). -/
theorem connected_iff_conductance_pos [Nontrivial V] (hiso : ∀ v, 0 < G.degree v) :
    G.Connected ↔ 0 < G.conductance := by
  refine ⟨fun hconn => ?_, fun hpos => ?_⟩
  · obtain ⟨u, _, _⟩ := exists_pair_ne V
    have htot_pos : (0 : ℝ) < G.totalVol :=
      Nat.cast_pos.2 (lt_of_lt_of_le (hiso u) (G.vol_mono (subset_univ {u}) |>.trans_eq rfl))
    exact lt_of_lt_of_le (div_pos zero_lt_two htot_pos) (G.two_div_totalVol_le_conductance hconn)
  · obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
    refine (G.connected_iff_exists_forall_reachable).2 ⟨u₀, fun w => ?_⟩
    by_contra hnr
    set S : Finset V := univ.filter fun x => G.Reachable u₀ x
    have hu₀S : u₀ ∈ S := mem_filter.2 ⟨mem_univ u₀, Reachable.refl u₀⟩
    have hwS : w ∈ Sᶜ := mem_compl.2 (by simp only [S, mem_filter, mem_univ, true_and]; exact hnr)
    have hvolS : 0 < G.vol S := lt_of_lt_of_le (hiso u₀) (G.vol_mono (singleton_subset_iff.2 hu₀S))
    have hvolSc : 0 < G.vol Sᶜ := lt_of_lt_of_le (hiso w) (G.vol_mono (singleton_subset_iff.2 hwS))
    have hempty_inter : G.interedges S Sᶜ = ∅ := by
      ext ⟨x, y⟩
      simp only [G.mem_interedges_iff, mem_compl, S, mem_filter, mem_univ, true_and,
        notMem_empty, iff_false, not_and]
      intro hx hny hxy
      exact hny (hx.trans ⟨Walk.cons hxy Walk.nil⟩)
    have hsc : G.setConductance S = 0 := by
      simp only [setConductance, hempty_inter, card_empty, Nat.cast_zero, zero_div]
    have hle := G.conductance_le_setConductance (S := S) (by omega)
    linarith

end Conductance

/-! ### Normalized Laplacian `𝓛_G` and normalized spectral gap `λ_G` -/

section NormalizedLaplacian

variable [DecidableEq V]

/-- Inverse-square-root degree matrix `T^{-1/2}` ([Chung1997], §1.2, p. 2), with convention
`T^{-1/2}(v, v) = 0` at isolated vertices `d_v = 0` (since `Real.sqrt 0 = 0` and `0⁻¹ = 0`). -/
noncomputable def degInvSqrtMatrix : Matrix V V ℝ :=
  diagonal fun v => (Real.sqrt (G.degree v))⁻¹

theorem degInvSqrtMatrix_def :
    G.degInvSqrtMatrix = diagonal fun v => (Real.sqrt (G.degree v))⁻¹ := by
  rfl

/-- **Normalized Laplacian matrix** `𝓛_G = T^{-1/2} L T^{-1/2}` ([Chung1997], §1.2, p. 2). -/
noncomputable def normLapMatrix : Matrix V V ℝ :=
  G.degInvSqrtMatrix * G.lapMatrix ℝ * G.degInvSqrtMatrix

theorem normLapMatrix_def :
    G.normLapMatrix = G.degInvSqrtMatrix * G.lapMatrix ℝ * G.degInvSqrtMatrix := by
  rfl

/-- Entrywise formula for `𝓛_G` ([Chung1997], §1.2, p. 2):
`1` on the diagonal when `d_v ≠ 0`, `-1 / √(d_u d_v)` when `G.Adj u v`, and `0` otherwise. -/
theorem normLapMatrix_apply (u v : V) :
    G.normLapMatrix u v =
      if u = v then (if G.degree v = 0 then 0 else 1)
      else if G.Adj u v then -(Real.sqrt (G.degree u * G.degree v))⁻¹
      else 0 := by
  simp only [normLapMatrix, degInvSqrtMatrix, diagonal_mul, mul_diagonal, lapMatrix,
    degMatrix, Matrix.sub_apply, diagonal_apply, adjMatrix_apply]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte, G.loopless.irrefl u, sub_zero]
    rcases Nat.eq_zero_or_pos (G.degree u) with h0 | hpos
    · simp only [h0, ↓reduceIte, Nat.cast_zero, Real.sqrt_zero, _root_.inv_zero, zero_mul]
    · have hne : G.degree u ≠ 0 := hpos.ne'
      have hcast_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hpos
      have hsqrt_ne : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.2 hcast_pos).ne'
      simp only [hne, ↓reduceIte]
      field_simp [hsqrt_ne]
      exact (Real.sq_sqrt hcast_pos.le).symm
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, Real.sqrt_mul (Nat.cast_nonneg _), _root_.mul_inv_rev]
      ring
    · simp only [hadj, ↓reduceIte, sub_zero, mul_zero, zero_mul]

theorem isSymm_degInvSqrtMatrix : G.degInvSqrtMatrix.IsSymm := by
  exact isSymm_diagonal _

theorem isSymm_normLapMatrix : G.normLapMatrix.IsSymm := by
  rw [IsSymm, normLapMatrix, transpose_mul, transpose_mul, G.isSymm_degInvSqrtMatrix.eq,
    (G.isSymm_lapMatrix ℝ).eq, Matrix.mul_assoc]

theorem isHermitian_normLapMatrix : G.normLapMatrix.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_normLapMatrix

/-- `𝓛_G` is positive semidefinite ([Chung1997], §1.2, p. 3). -/
theorem posSemidef_normLapMatrix : G.normLapMatrix.PosSemidef := by
  have hconj : G.degInvSqrtMatrixᴴ = G.degInvSqrtMatrix := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_degInvSqrtMatrix
  rw [normLapMatrix]
  nth_rw 1 [← hconj]
  exact (G.posSemidef_lapMatrix ℝ).conjTranspose_mul_mul_same G.degInvSqrtMatrix

/-- For a `d`-regular graph with `0 < d`, `𝓛_G = I - (1 / d) A` ([Chung1997], §1.2, p. 3). -/
theorem IsRegularOfDegree.normLapMatrix_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) :
    G.normLapMatrix = 1 - (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  ext u v
  rw [G.normLapMatrix_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, adjMatrix_apply, smul_eq_mul]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte, hd.degree_eq u, hd_pos.ne', G.loopless.irrefl u, mul_zero, sub_zero]
  · simp only [huv, ↓reduceIte, hd.degree_eq u, hd.degree_eq v]
    by_cases hadj : G.Adj u v
    · have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      simp only [hadj, ↓reduceIte, ← sq, Real.sqrt_sq hd_nn, mul_one, zero_sub]
    · simp only [hadj, ↓reduceIte, mul_zero, sub_zero]

/-- `T^{1/2} 1 = (v ↦ √(d_v))` lies in the kernel of `𝓛_G` ([Chung1997], §1.2, p. 4). -/
theorem normLapMatrix_mulVec_sqrt_degree :
    G.normLapMatrix *ᵥ (fun v => Real.sqrt (G.degree v)) = 0 := by
  have hproj : G.degInvSqrtMatrix *ᵥ (fun v => Real.sqrt (G.degree v)) =
      fun v => if G.degree v = 0 then 0 else 1 := by
    ext v
    simp only [degInvSqrtMatrix, mulVec_diagonal]
    rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
    · simp only [h0, ↓reduceIte, Nat.cast_zero, Real.sqrt_zero, _root_.inv_zero, mul_zero]
    · simp only [hpos.ne', ↓reduceIte,
        inv_mul_cancel₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hpos)).ne']
  have hlap : G.lapMatrix ℝ *ᵥ (fun v => if G.degree v = 0 then (0 : ℝ) else 1) = 0 := by
    rw [lapMatrix_mulVec_eq_zero_iff_forall_adj]
    intro u v hadj
    have hu : G.degree u ≠ 0 := ((G.degree_pos_iff_exists_adj u).2 ⟨v, hadj⟩).ne'
    have hv : G.degree v ≠ 0 := ((G.degree_pos_iff_exists_adj v).2 ⟨u, hadj.symm⟩).ne'
    simp only [hu, hv, ↓reduceIte]
  rw [normLapMatrix, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hproj, hlap, mulVec_zero]

/-- Combinatorial Dirichlet identity:
`f ⬝ᵥ (L *ᵥ f) = (1 / 2) ∑_{e ∈ interedges univ univ} (f e.1 - f e.2)²`. -/
theorem dotProduct_mulVec_lapMatrix (f : V → ℝ) :
    f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) =
      (∑ e ∈ G.interedges univ univ, (f e.1 - f e.2) ^ 2) / 2 := by
  rw [← toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ f,
    ← sum_interedges_univ_eq G (fun u v => (f u - f v) ^ 2)]

/-- Change-of-variables identity ([Chung1997], Eq. (1.1), p. 3): when `g v = √(d_v) * f v`,
`g ⬝ᵥ (𝓛_G *ᵥ g) = f ⬝ᵥ (L *ᵥ f)`. -/
theorem dotProduct_mulVec_normLapMatrix_mul_sqrt (f : V → ℝ) :
    (fun v => Real.sqrt (G.degree v) * f v) ⬝ᵥ
        (G.normLapMatrix *ᵥ fun v => Real.sqrt (G.degree v) * f v) =
      f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
  set g : V → ℝ := fun v => Real.sqrt (G.degree v) * f v
  set f₀ : V → ℝ := G.degInvSqrtMatrix *ᵥ g
  have hf₀_apply : ∀ v, f₀ v = if G.degree v = 0 then 0 else f v := fun v => by
    simp only [f₀, g, degInvSqrtMatrix, mulVec_diagonal]
    rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
    · simp only [h0, ↓reduceIte, Nat.cast_zero, Real.sqrt_zero, _root_.inv_zero, zero_mul]
    · simp only [hpos.ne', ↓reduceIte,
        inv_mul_cancel_left₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hpos)).ne']
  have hvec : g ᵥ* G.degInvSqrtMatrix = f₀ := by
    ext v
    simp only [f₀, degInvSqrtMatrix, vecMul_diagonal, mulVec_diagonal, mul_comm]
  have hlhs : g ⬝ᵥ (G.normLapMatrix *ᵥ g) = f₀ ⬝ᵥ (G.lapMatrix ℝ *ᵥ f₀) := by
    rw [normLapMatrix, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, hvec, ← mulVec_mulVec]
  rw [hlhs, G.dotProduct_mulVec_lapMatrix, G.dotProduct_mulVec_lapMatrix]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have hadj := (G.mem_interedges_iff.1 he).2.2
  have he1 : G.degree e.1 ≠ 0 := ((G.degree_pos_iff_exists_adj e.1).2 ⟨e.2, hadj⟩).ne'
  have he2 : G.degree e.2 ≠ 0 := ((G.degree_pos_iff_exists_adj e.2).2 ⟨e.1, hadj.symm⟩).ne'
  simp only [hf₀_apply, he1, he2, ↓reduceIte]

/-- **Normalized Rayleigh quotient** `R_G(f) = (f ⬝ᵥ L f) / ∑_v f(v)² d_v`
([Chung1997], Eq. (1.1), p. 3). -/
noncomputable def normRayleigh (f : V → ℝ) : ℝ :=
  (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (∑ v, f v ^ 2 * G.degree v)

theorem normRayleigh_def (f : V → ℝ) :
    G.normRayleigh f = (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (∑ v, f v ^ 2 * G.degree v) := by
  rfl

theorem normRayleigh_nonneg (f : V → ℝ) : 0 ≤ G.normRayleigh f := by
  rw [normRayleigh, G.dotProduct_mulVec_lapMatrix]
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem normRayleigh_le_two (f : V → ℝ) : G.normRayleigh f ≤ 2 := by
  rw [normRayleigh, G.dotProduct_mulVec_lapMatrix]
  set N : ℝ := ∑ v, f v ^ 2 * G.degree v
  have hN_nn : 0 ≤ N := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rcases hN_nn.eq_or_lt with hN | hN
  · rw [← hN, div_zero]
    exact zero_le_two
  · rw [div_le_iff₀ hN, div_le_iff₀ zero_lt_two]
    have hle : (∑ e ∈ G.interedges univ univ, (f e.1 - f e.2) ^ 2) ≤
        2 * ((∑ e ∈ G.interedges univ univ, f e.1 ^ 2) +
          ∑ e ∈ G.interedges univ univ, f e.2 ^ 2) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun e _ => by nlinarith [sq_nonneg (f e.1 + f e.2)]
    rw [sum_interedges_univ_fst G (fun v => f v ^ 2),
      sum_interedges_univ_snd G (fun v => f v ^ 2)] at hle
    simp only [N] at hN ⊢
    linarith

/-- **Normalized spectral gap** `λ_G` ([Chung1997], Eq. (1.2), p. 4): infimum of
`G.normRayleigh f` over `f : V → ℝ` orthogonal to degrees (`∑ v, f v * d_v = 0`) with
`0 < ∑ v, f v ^ 2 * d_v` (`0` on edgeless graphs `G = ⊥`). When `G` has no isolated vertices,
`normSpectralGap` equals the second eigenvalue `λ_1` of `G.normLapMatrix`; isolated vertices
contribute additional `0` eigenvalues to `G.normLapMatrix` while `G.normRayleigh` ignores
`d_v = 0` coordinates. -/
noncomputable def normSpectralGap : ℝ :=
  ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v},
    G.normRayleigh f.val

theorem normSpectralGap_def :
    G.normSpectralGap =
      ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v},
        G.normRayleigh f.val := by
  rfl

theorem normSpectralGap_nonneg : 0 ≤ G.normSpectralGap := by
  exact Real.iInf_nonneg fun f => G.normRayleigh_nonneg f.val

theorem normSpectralGap_eq_zero_of_eq_bot (hbot : G = ⊥) : G.normSpectralGap = 0 := by
  have hempty : IsEmpty
      {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v} :=
    ⟨fun ⟨_, _, hpos⟩ => by
      simp only [degree_eq_zero_of_eq_bot G hbot, Nat.cast_zero, mul_zero, sum_const_zero,
        lt_irrefl] at hpos⟩
  exact Real.iInf_of_isEmpty _

@[simp]
theorem normSpectralGap_bot : (⊥ : SimpleGraph V).normSpectralGap = 0 :=
  (⊥ : SimpleGraph V).normSpectralGap_eq_zero_of_eq_bot rfl

private theorem pair_orthog_sum {a b : V} (hab : a ≠ b) :
    ∑ v, (if v = a then (G.degree b : ℝ) else if v = b then -(G.degree a : ℝ) else 0) *
      G.degree v = 0 := by
  let f : V → ℝ := fun v =>
    if v = a then G.degree b else if v = b then -(G.degree a : ℝ) else 0
  have hsub : ∑ v, f v * G.degree v = ∑ v ∈ ({a, b} : Finset V), f v * G.degree v := by
    refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
    rw [mem_insert, mem_singleton, not_or] at hv
    simp only [f, hv.1, hv.2, ↓reduceIte, zero_mul]
  change ∑ v, f v * G.degree v = 0
  rw [hsub, sum_pair hab]
  simp only [f, hab.symm, ↓reduceIte]
  ring

omit [DecidableEq V] in
private theorem nonempty_orthog_of_ne_bot (hG : G ≠ ⊥) :
    Nonempty {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v} := by
  classical
  obtain ⟨e, he⟩ := edgeFinset_nonempty.2 hG
  induction e using Sym2.ind with | _ u w =>
  have hadj : G.Adj u w := mem_edgeFinset.1 he
  have huw : u ≠ w := G.ne_of_adj hadj
  have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.2 ((G.degree_pos_iff_exists_adj u).2 ⟨w, hadj⟩)
  have hdw : (0 : ℝ) < G.degree w :=
    Nat.cast_pos.2 ((G.degree_pos_iff_exists_adj w).2 ⟨u, hadj.symm⟩)
  let f : V → ℝ := fun v => if v = u then G.degree w else if v = w then -(G.degree u : ℝ) else 0
  have hpos : 0 < ∑ v, f v ^ 2 * G.degree v := by
    have hterm : 0 < f u ^ 2 * G.degree u := by simp only [f, ↓reduceIte]; positivity
    exact lt_of_lt_of_le hterm (single_le_sum (f := fun v => f v ^ 2 * (G.degree v : ℝ))
      (fun v _ => mul_nonneg (sq_nonneg (f v)) (Nat.cast_nonneg _)) (mem_univ u))
  exact ⟨⟨f, pair_orthog_sum G huw, hpos⟩⟩

theorem normSpectralGap_le_normRayleigh {f : V → ℝ}
    (horth : ∑ v, f v * G.degree v = 0) (hpos : 0 < ∑ v, f v ^ 2 * G.degree v) :
    G.normSpectralGap ≤ G.normRayleigh f := by
  have hb : BddBelow (Set.range fun g : {f : V → ℝ //
      ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v} => G.normRayleigh g.val) :=
    ⟨0, Set.forall_mem_range.2 fun g => G.normRayleigh_nonneg g.val⟩
  exact ciInf_le hb ⟨f, horth, hpos⟩

theorem le_normSpectralGap_iff (hG : G ≠ ⊥) {c : ℝ} :
    c ≤ G.normSpectralGap ↔
      ∀ f : V → ℝ, ∑ v, f v * G.degree v = 0 → 0 < ∑ v, f v ^ 2 * G.degree v →
        c ≤ G.normRayleigh f := by
  have := nonempty_orthog_of_ne_bot G hG
  exact ⟨fun hc f hf hpos => hc.trans (G.normSpectralGap_le_normRayleigh hf hpos),
    fun h => le_ciInf fun ⟨f, hf, hpos⟩ => h f hf hpos⟩

/-- `λ_G ≤ 2` for every finite simple graph ([Chung1997], Lemma 1.7(v), p. 7). -/
theorem normSpectralGap_le_two : G.normSpectralGap ≤ 2 := by
  by_cases hbot : G = ⊥
  · rw [G.normSpectralGap_eq_zero_of_eq_bot hbot]
    exact zero_le_two
  · obtain ⟨⟨f, hf, hpos⟩⟩ := nonempty_orthog_of_ne_bot G hbot
    exact (G.normSpectralGap_le_normRayleigh hf hpos).trans (G.normRayleigh_le_two f)

/-- For the complete graph `K_n` (`⊤ : SimpleGraph V`) on `n ≥ 2` vertices,
`λ_{K_n} = n / (n - 1)` ([Chung1997], Example 1.1 & Lemma 1.7(ii), p. 6). -/
theorem normSpectralGap_top (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).normSpectralGap = (Fintype.card V : ℝ) / (Fintype.card V - 1) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have htop_ne : (⊤ : SimpleGraph V) ≠ ⊥ := top_ne_bot
  have hd_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hd_nat : ∀ v : V, ((⊤ : SimpleGraph V).degree v : ℝ) = (Fintype.card V : ℝ) - 1 := by
    intro v
    have hd_eq : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by simp
    rw [hd_eq, Nat.cast_sub (by omega), Nat.cast_one]
  have hray : ∀ f : V → ℝ,
      ∑ v, f v * ((⊤ : SimpleGraph V).degree v : ℝ) = 0 →
      0 < ∑ v, f v ^ 2 * ((⊤ : SimpleGraph V).degree v : ℝ) →
      (⊤ : SimpleGraph V).normRayleigh f = (Fintype.card V : ℝ) / (Fintype.card V - 1) := by
    intro f horth hpos
    simp_rw [hd_nat, ← sum_mul] at horth hpos
    have hsum_f : ∑ v, f v = 0 := (mul_eq_zero.1 horth).resolve_right hd_pos.ne'
    have hsq_pos : 0 < ∑ v, f v ^ 2 := pos_of_mul_pos_left hpos hd_pos.le
    have hlap : f ⬝ᵥ ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ f) =
        (Fintype.card V : ℝ) * ∑ v, f v ^ 2 := by
      have hall : ∀ u v : V,
          (if (⊤ : SimpleGraph V).Adj u v then (f u - f v) ^ 2 else 0) = (f u - f v) ^ 2 := by
        intro u v
        rcases eq_or_ne u v with rfl | huv <;> simp [*]
      rw [(⊤ : SimpleGraph V).dotProduct_mulVec_lapMatrix,
        sum_interedges_univ_eq (⊤ : SimpleGraph V) (fun u v => (f u - f v) ^ 2)]
      simp only [hall]
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_f, mul_zero,
        sum_const, card_univ, nsmul_eq_mul, sub_zero]
      ring
    rw [normRayleigh, hlap]
    simp_rw [hd_nat, ← sum_mul]
    rw [mul_comm (Fintype.card V : ℝ), mul_div_mul_left _ _ hsq_pos.ne']
  obtain ⟨⟨f₀, hf₀, hpos₀⟩⟩ := nonempty_orthog_of_ne_bot (⊤ : SimpleGraph V) htop_ne
  refine le_antisymm ?_ ((le_normSpectralGap_iff _ htop_ne).2 fun f hf hp => (hray f hf hp).ge)
  exact ((⊤ : SimpleGraph V).normSpectralGap_le_normRayleigh hf₀ hpos₀).trans_eq (hray f₀ hf₀ hpos₀)

/-- If `G` contains two distinct nonadjacent positive-degree vertices, then `λ_G ≤ 1`
([Chung1997], Lemma 1.7(iii), p. 7). -/
theorem normSpectralGap_le_one_of_ne_top {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hda : 0 < G.degree a) (hdb : 0 < G.degree b) :
    G.normSpectralGap ≤ 1 := by
  let f : V → ℝ := fun v =>
    if v = a then G.degree b else if v = b then -(G.degree a : ℝ) else 0
  have horth : ∑ v, f v * G.degree v = 0 := pair_orthog_sum G hab
  have hdenom : ∑ v, f v ^ 2 * G.degree v =
      (G.degree b : ℝ) ^ 2 * G.degree a + (G.degree a : ℝ) ^ 2 * G.degree b := by
    have hsub : ∑ v, f v ^ 2 * G.degree v = ∑ v ∈ ({a, b} : Finset V), f v ^ 2 * G.degree v := by
      refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
      rw [mem_insert, mem_singleton, not_or] at hv
      simp only [f, hv.1, hv.2, ↓reduceIte, zero_pow two_ne_zero, zero_mul]
    rw [hsub, sum_pair hab]
    simp only [f, hab.symm, ↓reduceIte]
    ring
  have hda' : (0 : ℝ) < G.degree a := Nat.cast_pos.2 hda
  have hdb' : (0 : ℝ) < G.degree b := Nat.cast_pos.2 hdb
  have hpos : 0 < ∑ v, f v ^ 2 * G.degree v := by rw [hdenom]; positivity
  refine (G.normSpectralGap_le_normRayleigh horth hpos).trans ?_
  rw [normRayleigh, div_le_one hpos, G.dotProduct_mulVec_lapMatrix]
  have hcross : ∀ e ∈ G.interedges univ univ, f e.1 * f e.2 = 0 := by
    intro ⟨x, y⟩ he
    have hadj : G.Adj x y := (G.mem_interedges_iff.1 he).2.2
    have hyx : y ≠ x := (G.ne_of_adj hadj).symm
    rcases eq_or_ne x a with rfl | hxa
    · simp only [f, hyx, show y ≠ b from fun hy => hnadj (hy ▸ hadj), ↓reduceIte, mul_zero]
    rcases eq_or_ne x b with rfl | hxb
    · simp only [f, hxa, hyx, show y ≠ a from fun hy => hnadj (hy ▸ hadj.symm), ↓reduceIte,
        mul_zero]
    · simp only [f, hxa, hxb, ↓reduceIte, zero_mul]
  have hsq : ∀ e ∈ G.interedges univ univ, (f e.1 - f e.2) ^ 2 = f e.1 ^ 2 + f e.2 ^ 2 :=
    fun e he => by nlinarith [hcross e he]
  rw [sum_congr rfl hsq, sum_add_distrib, sum_interedges_univ_fst G (fun v => f v ^ 2),
    sum_interedges_univ_snd G (fun v => f v ^ 2)]
  linarith

end NormalizedLaplacian

/-! ### Normalized Cheeger inequality and sweep-cut rounding -/

section NormalizedCheeger

open Cslib.Probability

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem adjWeight_nonneg (u v : V) :
    0 ≤ if G.Adj u v then (1 : ℝ) else 0 := by
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
private theorem adjWeight_symm (u v : V) :
    (if G.Adj u v then (1 : ℝ) else 0) = if G.Adj v u then 1 else 0 := by
  simp only [G.adj_comm]

omit [DecidableEq V] in
private theorem sum_adjWeight_le {w : V → ℝ} (hw : ∀ u, (G.degree u : ℝ) ≤ w u) (u : V) :
    ∑ v, (if G.Adj u v then (1 : ℝ) else 0) ≤ w u := by
  rw [← G.degree_eq_sum_if_adj (R := ℝ) u]
  exact hw u

private theorem half_sum_adjWeight_sub_sq (f : V → ℝ) :
    (1 / 2) * ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * (f u - f v) ^ 2 =
      f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
  rw [G.dotProduct_mulVec_lapMatrix, sum_interedges_univ_eq G (fun u v => (f u - f v) ^ 2),
    one_div, inv_mul_eq_div]
  congr 1
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring

private theorem weighted_ratio_identities {w : V → ℝ} (hw : ∀ u, (G.degree u : ℝ) ≤ w u)
    (hW : 0 < ∑ u, w u) :
    let c : V → V → ℝ := fun u v => if G.Adj u v then 1 else 0
    let hc_le := G.sum_adjWeight_le hw
    let hw_nn : ∀ u, 0 ≤ w u :=
      fun u => (sum_nonneg fun v _ => G.adjWeight_nonneg u v).trans (hc_le u)
    let P := MarkovChain.ofSymmetricWeights c w G.adjWeight_nonneg hc_le
    let π := MarkovChain.stationaryOfWeights w hw_nn hW
    P.IsReversible π ∧
      (∀ A : Finset V, ∑ v ∈ A, (π v).toReal = (∑ v ∈ A, w v) / ∑ z, w z) ∧
      (∀ A : Finset V, P.edgeFlow π A Aᶜ / ∑ v ∈ A, (π v).toReal =
        (#(G.interedges A Aᶜ) : ℝ) / ∑ v ∈ A, w v) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v = (∑ v, f v * w v) / ∑ z, w z) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v ^ 2 = (∑ v, f v ^ 2 * w v) / ∑ z, w z) ∧
      (∀ f : V → ℝ, P.dirichletForm π f / ∑ v, (π v).toReal * f v ^ 2 =
        (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / ∑ v, f v ^ 2 * w v) := by
  intro c hc_le hw_nn P π
  have hmass : ∀ A : Finset V, ∑ v ∈ A, (π v).toReal = (∑ v ∈ A, w v) / ∑ z, w z := fun A => by
    simp_rw [π, MarkovChain.stationaryOfWeights_apply_toReal, sum_div]
  have hlin : ∀ f : V → ℝ, ∑ v, (π v).toReal * f v = (∑ v, f v * w v) / ∑ z, w z := fun f => by
    simp_rw [π, MarkovChain.stationaryOfWeights_apply_toReal, div_mul_eq_mul_div, ← sum_div,
      mul_comm (w _)]
  refine ⟨MarkovChain.isReversible_ofSymmetricWeights c w G.adjWeight_nonneg G.adjWeight_symm
      hc_le hW,
    hmass, fun A => ?_, hlin, fun f => hlin (fun v => f v ^ 2), fun f => ?_⟩
  · rw [MarkovChain.edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right,
      G.sum_adjWeight_interedges, hmass, div_div_div_cancel_right₀ hW.ne']
  · rw [MarkovChain.dirichletForm_ofSymmetricWeights, G.half_sum_adjWeight_sub_sq,
      hlin (fun v => f v ^ 2), div_div_div_cancel_right₀ hW.ne']

private theorem degWalk_eq_conductance_and_spectralGap (hG : G ≠ ⊥) :
    let c : V → V → ℝ := fun u v => if G.Adj u v then 1 else 0
    let w : V → ℝ := fun u => (G.degree u : ℝ)
    let hc_le := G.sum_adjWeight_le (w := w) fun _ => le_rfl
    have hW : 0 < ∑ u, w u := by
      rw [show ∑ u, w u = (G.totalVol : ℝ) by simp only [w, totalVol, vol, Nat.cast_sum]]
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.totalVol_eq_zero_iff.not.2 hG))
    let P := MarkovChain.ofSymmetricWeights c w G.adjWeight_nonneg hc_le
    let π := MarkovChain.stationaryOfWeights w
      (fun u => (sum_nonneg fun v _ => G.adjWeight_nonneg u v).trans (hc_le u)) hW
    P.IsReversible π ∧ P.conductance π = G.conductance ∧ P.spectralGap π = G.normSpectralGap := by
  intro c w hc_le hW P π
  obtain ⟨hrev, hmass, hcut, hlin, hsq, hray⟩ :=
    G.weighted_ratio_identities (w := w) (fun _ => le_rfl) hW
  have htot_eq : ∑ z : V, w z = G.totalVol := by simp only [w, totalVol, vol, Nat.cast_sum]
  have hvol_eq : ∀ A : Finset V, ∑ v ∈ A, w v = G.vol A := fun A => by
    simp only [w, vol, Nat.cast_sum]
  have hW_pos : (0 : ℝ) < G.totalVol := htot_eq ▸ hW
  have hsupp : π.support.Nontrivial := by
    obtain ⟨e, he⟩ := edgeFinset_nonempty.2 hG
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := mem_edgeFinset.1 he
    refine ⟨u, (PMF.mem_support_iff π u).2 ?_, v, (PMF.mem_support_iff π v).2 ?_, G.ne_of_adj hadj⟩
    · rw [MarkovChain.stationaryOfWeights_ne_zero_iff]
      exact Nat.cast_ne_zero.2 hadj.degree_pos_left.ne'
    · rw [MarkovChain.stationaryOfWeights_ne_zero_iff]
      exact Nat.cast_ne_zero.2 hadj.degree_pos_right.ne'
  have hcond : P.conductance π = G.conductance := by
    refine le_antisymm ?_ ?_
    · refine (G.le_conductance_iff hG).2 fun S hpos h2 => ?_
      have hhalf : (∑ v ∈ S, (π v).toReal) ≤ 1 / 2 := by
        rw [hmass, hvol_eq, htot_eq, div_le_div_iff₀ hW_pos zero_lt_two]
        have : (2 * G.vol S : ℝ) ≤ G.totalVol := by exact_mod_cast h2
        linarith
      have hle := P.conductance_mul_le π hhalf
      rw [MarkovChain.edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right,
        G.sum_adjWeight_interedges, hmass, hvol_eq, htot_eq, mul_div_assoc',
        div_le_div_iff_of_pos_right hW_pos] at hle
      exact hle
    · refine (P.le_conductance_iff hsupp).2 fun S hpos hhalf => ?_
      rw [hmass, hvol_eq, htot_eq] at hpos hhalf ⊢
      have h2 : 2 * G.vol S ≤ G.totalVol := by
        rw [div_le_div_iff₀ hW_pos zero_lt_two] at hhalf
        exact_mod_cast (by linarith : (2 * G.vol S : ℝ) ≤ G.totalVol)
      rw [MarkovChain.edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right,
        G.sum_adjWeight_interedges, htot_eq, mul_div_assoc', div_le_div_iff_of_pos_right hW_pos]
      exact G.conductance_mul_vol_le h2
  have hgap : P.spectralGap π = G.normSpectralGap := by
    refine le_antisymm ?_ ?_
    · refine (G.le_normSpectralGap_iff hG).2 fun f horth hpos => ?_
      have hpoinc := P.spectralGap_mul_le_dirichletForm π f
      have hmean0 : ∑ y, (π y).toReal * f y = 0 := by rw [hlin, horth, zero_div]
      rw [hmean0] at hpoinc
      simp only [sub_zero] at hpoinc
      have hpos' : 0 < ∑ v, (π v).toReal * f v ^ 2 := by
        rw [hsq]; exact div_pos hpos hW
      exact ((le_div_iff₀ hpos').2 hpoinc).trans_eq (hray f)
    · refine (MarkovChain.le_spectralGap_iff_of_support_nontrivial hsupp).2 fun f horth hpos => ?_
      rw [hlin, div_eq_zero_iff] at horth
      have horth' : ∑ v, f v * G.degree v = 0 := horth.resolve_right hW.ne'
      rw [hsq, div_pos_iff_of_pos_right hW] at hpos
      rw [hray f]
      exact G.normSpectralGap_le_normRayleigh horth' hpos
  exact ⟨hrev, hcond, hgap⟩

/-- **Upper bound of Cheeger's inequality** ([Chung1997], §2.3, Lemma 2.1, p. 25):
`λ_G ≤ 2 h_G` for every finite simple graph `G`. -/
theorem normSpectralGap_le_two_mul_conductance :
    G.normSpectralGap ≤ 2 * G.conductance := by
  by_cases hbot : G = ⊥
  · rw [G.normSpectralGap_eq_zero_of_eq_bot hbot, G.conductance_eq_zero_of_eq_bot hbot, mul_zero]
  · obtain ⟨hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hbot
    rw [← hgap, ← hcond]
    exact hrev.spectralGap_le_two_mul_conductance

/-- **Explicit sweep-cut rounding** ([Chung1997], §2.3, proof of Theorems 2.2 and 2.3, pp. 26–28):
for every `f : V → ℝ` with `∑ v, f v * d_v = 0` and `0 < ∑ v, f v ^ 2 * d_v`, there exists an
explicit threshold cut `S` (either `{v | d_v ≠ 0 ∧ t ≤ f v}` or `{v | d_v ≠ 0 ∧ f v ≤ t}`) with
`0 < vol(S)`, `2 * vol(S) ≤ vol(G)`, `1 - √(1 - h_G(S)²) ≤ R_G(f)`, and `h_G(S) ≤ √(2 R_G(f))`. -/
theorem exists_sweep_cut_le {f : V → ℝ} (horth : ∑ v, f v * G.degree v = 0)
    (hpos : 0 < ∑ v, f v ^ 2 * G.degree v) :
    ∃ S : Finset V,
      ((∃ t : ℝ, S = univ.filter fun v => G.degree v ≠ 0 ∧ t ≤ f v) ∨
        ∃ t : ℝ, S = univ.filter fun v => G.degree v ≠ 0 ∧ f v ≤ t) ∧
      0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol ∧
      1 - Real.sqrt (1 - G.setConductance S ^ 2) ≤ G.normRayleigh f ∧
      G.setConductance S ≤ Real.sqrt (2 * G.normRayleigh f) := by
  have hG : G ≠ ⊥ := by
    intro hbot
    simp only [degree_eq_zero_of_eq_bot G hbot, Nat.cast_zero, mul_zero, sum_const_zero,
      lt_irrefl] at hpos
  let w : V → ℝ := fun u => (G.degree u : ℝ)
  have hW : 0 < ∑ u, w u := by
    rw [show ∑ u, w u = (G.totalVol : ℝ) by simp only [w, totalVol, vol, Nat.cast_sum]]
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.totalVol_eq_zero_iff.not.2 hG))
  obtain ⟨hrev, hmass, hcut, hlin, hsq, hray⟩ :=
    G.weighted_ratio_identities (w := w) (fun _ => le_rfl) hW
  obtain ⟨S, hthresh, hS_pos, hS_half, h1, h2⟩ := hrev.exists_sweep_cut_le
    (by rw [hlin, horth, zero_div]) (by rw [hsq]; exact div_pos hpos hW)
  have hW_pos : (0 : ℝ) < G.totalVol := by
    simpa only [w, totalVol, vol, Nat.cast_sum] using hW
  rw [hmass, show ∑ u ∈ S, w u = (G.vol S : ℝ) by simp only [w, vol, Nat.cast_sum],
    show ∑ u, w u = (G.totalVol : ℝ) by simp only [w, totalVol, vol, Nat.cast_sum]]
    at hS_pos hS_half
  rw [div_pos_iff_of_pos_right hW_pos] at hS_pos
  rw [div_le_div_iff₀ hW_pos zero_lt_two] at hS_half
  have hv_pos : 0 < G.vol S := by exact_mod_cast hS_pos
  have hv_2 : 2 * G.vol S ≤ G.totalVol := by
    exact_mod_cast (by linarith : (2 * G.vol S : ℝ) ≤ G.totalVol)
  have hnz : ∀ v : V,
      (MarkovChain.stationaryOfWeights w
        (fun u => (sum_nonneg fun z _ => G.adjWeight_nonneg u z).trans
          (G.sum_adjWeight_le (w := w) (fun _ => le_rfl) u)) hW v ≠ 0) ↔ G.degree v ≠ 0 := by
    intro v
    rw [MarkovChain.stationaryOfWeights_ne_zero_iff]
    exact Nat.cast_ne_zero
  rw [hcut, show ∑ v ∈ S, w v = (G.vol S : ℝ) by simp only [w, vol, Nat.cast_sum],
    ← G.setConductance_eq_of_two_mul_vol_le hv_2, hray, ← normRayleigh] at h1 h2
  refine ⟨S, ?_, hv_pos, hv_2, h1, h2⟩
  rcases hthresh with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl ⟨t, by ext v; simp only [mem_filter, mem_univ, true_and, hnz]⟩
  · exact Or.inr ⟨t, by ext v; simp only [mem_filter, mem_univ, true_and, hnz]⟩

/-- **Strengthened Cheeger lower bound** ([Chung1997], §2.3, Theorem 2.3, p. 27):
`1 - √(1 - h_G²) ≤ λ_G` for every finite simple graph `G`. -/
theorem one_sub_sqrt_one_sub_conductance_sq_le_normSpectralGap :
    1 - Real.sqrt (1 - G.conductance ^ 2) ≤ G.normSpectralGap := by
  by_cases hbot : G = ⊥
  · rw [G.conductance_eq_zero_of_eq_bot hbot, G.normSpectralGap_eq_zero_of_eq_bot hbot]
    simp only [zero_pow two_ne_zero, sub_zero, Real.sqrt_one, sub_self, le_rfl]
  · obtain ⟨hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hbot
    rw [← hcond, ← hgap]
    exact hrev.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap

/-- **Cheeger lower bound** ([Chung1997], §2.3, Theorem 2.2, p. 26):
`h_G² / 2 ≤ λ_G` for every finite simple graph `G`. -/
theorem conductance_sq_div_two_le_normSpectralGap :
    G.conductance ^ 2 / 2 ≤ G.normSpectralGap := by
  by_cases hbot : G = ⊥
  · rw [G.conductance_eq_zero_of_eq_bot hbot, G.normSpectralGap_eq_zero_of_eq_bot hbot]
    norm_num
  · obtain ⟨hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hbot
    rw [← hcond, ← hgap]
    exact hrev.conductance_sq_div_two_le_spectralGap

/-- **Strict Cheeger lower bound** ([Chung1997], §2.3, Theorem 2.2, pp. 26–27):
whenever `0 < h_G`, `h_G² / 2 < λ_G`. -/
theorem conductance_sq_div_two_lt_normSpectralGap (hpos : 0 < G.conductance) :
    G.conductance ^ 2 / 2 < G.normSpectralGap := by
  have hG : G ≠ ⊥ := fun hbot => by
    rw [G.conductance_eq_zero_of_eq_bot hbot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hG
  rw [← hcond] at hpos ⊢
  rw [← hgap]
  exact hrev.conductance_sq_div_two_lt_spectralGap hpos

/-- **Strict Cheeger lower bound for connected graphs** ([Chung1997], §2.3, Theorem 2.2, p. 26):
for any connected graph `G` on at least two vertices, `h_G² / 2 < λ_G`. -/
theorem conductance_sq_div_two_lt_normSpectralGap_of_connected [Nontrivial V]
    (hconn : G.Connected) :
    G.conductance ^ 2 / 2 < G.normSpectralGap := by
  have hiso : ∀ v, 0 < G.degree v := fun v => by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    rcases p with _ | @⟨_, x, _, hadj, _⟩
    · exact absurd rfl hvw.symm
    · exact (G.degree_pos_iff_exists_adj v).2 ⟨x, hadj⟩
  exact G.conductance_sq_div_two_lt_normSpectralGap ((G.connected_iff_conductance_pos hiso).1 hconn)

/-- On at least two vertices with no isolated vertices, `G` is connected iff `0 < λ_G`
([Chung1997], Lemma 1.7(iv), p. 7). -/
theorem connected_iff_normSpectralGap_pos [Nontrivial V] (hiso : ∀ v, 0 < G.degree v) :
    G.Connected ↔ 0 < G.normSpectralGap := by
  rw [G.connected_iff_conductance_pos hiso]
  refine ⟨fun h => lt_of_le_of_lt (by positivity) (G.conductance_sq_div_two_lt_normSpectralGap h),
    fun h => ?_⟩
  have hle := G.normSpectralGap_le_two_mul_conductance
  linarith

end NormalizedCheeger

/-! ### Combinatorial Laplacian (`h'_G` and `λ'_1`, [Chung1997], §2.5; [AlonMilman1985]) -/

section CombinatorialCheeger

variable [DecidableEq V]

/-- **Isoperimetric number (modified Cheeger constant)**
`h'_G = inf_{0 < |S| ≤ |V| / 2} |E(S, Sᶜ)| / |S|` ([Chung1997], §2.5, p. 34; [AlonMilman1985]).
Equals `0` when `|V| ≤ 1`. -/
noncomputable def isoperimetricNum : ℝ :=
  ⨅ S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V},
    (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val

theorem isoperimetricNum_def :
    G.isoperimetricNum =
      ⨅ S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V},
        (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val := by
  rfl

/-- **Algebraic connectivity (Fiedler value)** `λ'_1 = inf_{∑ f = 0, f ≠ 0} (f ⬝ᵥ L f) / (f ⬝ᵥ f)`
([Chung1997], §2.5, p. 34; [AlonMilman1985]). Equals `0` when `|V| ≤ 1`. -/
noncomputable def algConnectivity : ℝ :=
  ⨅ f : {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0},
    (f.val ⬝ᵥ (G.lapMatrix ℝ *ᵥ f.val)) / (f.val ⬝ᵥ f.val)

theorem algConnectivity_def :
    G.algConnectivity =
      ⨅ f : {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0},
        (f.val ⬝ᵥ (G.lapMatrix ℝ *ᵥ f.val)) / (f.val ⬝ᵥ f.val) := by
  rfl

theorem isoperimetricNum_nonneg : 0 ≤ G.isoperimetricNum := by
  exact Real.iInf_nonneg fun _ => by positivity

theorem algConnectivity_nonneg : 0 ≤ G.algConnectivity := by
  exact Real.iInf_nonneg fun ⟨f, _, _⟩ => by
    rw [G.dotProduct_mulVec_lapMatrix]
    exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
      (sum_nonneg fun v _ => mul_self_nonneg (f v))

theorem isoperimetricNum_eq_zero_of_subsingleton [Subsingleton V] : G.isoperimetricNum = 0 := by
  have : IsEmpty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
    ⟨fun ⟨S, hne, h2⟩ => by
      have := Fintype.card_le_one_iff_subsingleton.2 ‹_›
      have := hne.card_pos
      omega⟩
  exact Real.iInf_of_isEmpty _

theorem algConnectivity_eq_zero_of_subsingleton [Subsingleton V] : G.algConnectivity = 0 := by
  have : IsEmpty {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0} :=
    ⟨fun ⟨f, hsum, v, hv⟩ => by
      have hall : univ = ({v} : Finset V) := by ext w; simp [Subsingleton.elim w v]
      rw [hall, sum_singleton] at hsum
      exact hv hsum⟩
  exact Real.iInf_of_isEmpty _

theorem isoperimetricNum_mul_card_le {S : Finset V} (h2 : 2 * #S ≤ Fintype.card V) :
    G.isoperimetricNum * #S ≤ #(G.interedges S Sᶜ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  · have hb : BddBelow (Set.range
        fun S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} =>
          (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val) :=
      ⟨0, Set.forall_mem_range.2 fun _ => by positivity⟩
    rw [← le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)]
    exact ciInf_le hb ⟨S, hne, h2⟩

theorem le_isoperimetricNum_iff [Nontrivial V] {c : ℝ} :
    c ≤ G.isoperimetricNum ↔
      ∀ S : Finset V, S.Nonempty → 2 * #S ≤ Fintype.card V →
        c * #S ≤ #(G.interedges S Sᶜ) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have : Nonempty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
    ⟨⟨{v₀}, singleton_nonempty v₀, by rw [card_singleton, mul_one]; exact Fintype.one_lt_card⟩⟩
  refine ⟨fun h S _ h2 => (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
      (G.isoperimetricNum_mul_card_le h2),
    fun h => ?_⟩
  rw [isoperimetricNum]
  exact le_ciInf fun ⟨S, hne, h2⟩ => (le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)).2 (h S hne h2)

theorem algConnectivity_le_rayleigh {f : V → ℝ} (horth : ∑ v, f v = 0) (hne : ∃ v, f v ≠ 0) :
    G.algConnectivity ≤ (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f) := by
  have hb : BddBelow (Set.range fun g : {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0} =>
      (g.val ⬝ᵥ (G.lapMatrix ℝ *ᵥ g.val)) / (g.val ⬝ᵥ g.val)) :=
    ⟨0, Set.forall_mem_range.2 fun ⟨g, _, _⟩ => by
      rw [G.dotProduct_mulVec_lapMatrix]
      exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
        (sum_nonneg fun v _ => mul_self_nonneg (g v))⟩
  exact ciInf_le hb ⟨f, horth, hne⟩

omit [DecidableEq V] G [DecidableRel G.Adj] in
private theorem nonempty_zeroSum_of_nontrivial [Nontrivial V] :
    Nonempty {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0} := by
  classical
  obtain ⟨u₀, w₀, huw₀⟩ := exists_pair_ne V
  let f₀ : V → ℝ := fun v => if v = u₀ then 1 else if v = w₀ then -1 else 0
  have hf₀_sum : ∑ v, f₀ v = 0 := by
    have hsub : ∑ v, f₀ v = ∑ v ∈ ({u₀, w₀} : Finset V), f₀ v := by
      refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
      rw [mem_insert, mem_singleton, not_or] at hv
      simp only [f₀, hv.1, hv.2, ↓reduceIte]
    rw [hsub, sum_pair huw₀]
    simp only [f₀, huw₀.symm, ↓reduceIte, add_neg_cancel]
  exact ⟨⟨f₀, hf₀_sum, u₀, by simp only [f₀, ↓reduceIte]; exact one_ne_zero⟩⟩

/-- **Combinatorial Cheeger upper bound** ([Chung1997], §2.5, p. 35; [AlonMilman1985]):
`λ'_1 ≤ 2 h'_G` for every finite simple graph `G`. -/
theorem algConnectivity_le_two_mul_isoperimetricNum :
    G.algConnectivity ≤ 2 * G.isoperimetricNum := by
  open Cslib.Probability in
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · simp only [G.algConnectivity_eq_zero_of_subsingleton,
      G.isoperimetricNum_eq_zero_of_subsingleton, mul_zero, le_rfl]
  · rcases Nat.eq_zero_or_pos G.maxDegree with hΔ0 | hΔ
    · have hbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro hadj
        have := (G.degree_pos_iff_exists_adj u).2 ⟨v, hadj⟩
        have := G.degree_le_maxDegree u
        omega
      have halg0 : G.algConnectivity ≤ 0 := by
        obtain ⟨⟨f, horth, hne⟩⟩ := nonempty_zeroSum_of_nontrivial (V := V)
        refine (G.algConnectivity_le_rayleigh horth hne).trans_eq ?_
        rw [G.dotProduct_mulVec_lapMatrix, sum_interedges_univ_eq G (fun u v => (f u - f v) ^ 2)]
        simp [hbot]
      linarith [G.isoperimetricNum_nonneg]
    · let w : V → ℝ := fun _ => (G.maxDegree : ℝ)
      have hΔ_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.2 hΔ
      have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
      have hW_eq : ∑ _z : V, (G.maxDegree : ℝ) = Fintype.card V * G.maxDegree := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      have hW : 0 < ∑ _u : V, (G.maxDegree : ℝ) := hW_eq ▸ mul_pos hcard_pos hΔ_pos
      obtain ⟨hrev, hmass, -, hlin, hsq, hray⟩ :=
        G.weighted_ratio_identities (w := w) (fun u => Nat.cast_le.2 (G.degree_le_maxDegree u)) hW
      have hwA_eq : ∀ A : Finset V, ∑ _v ∈ A, (G.maxDegree : ℝ) = #A * G.maxDegree := fun A => by
        rw [sum_const, nsmul_eq_mul]
      have hsupp : (MarkovChain.stationaryOfWeights w
          (fun u => (sum_nonneg fun z _ => G.adjWeight_nonneg u z).trans
            (G.sum_adjWeight_le (w := w) (fun u => Nat.cast_le.2 (G.degree_le_maxDegree u)) u))
          hW).support.Nontrivial := by
        obtain ⟨a, b, hab⟩ := exists_pair_ne V
        refine ⟨a, (PMF.mem_support_iff _ a).2 ?_, b, (PMF.mem_support_iff _ b).2 ?_, hab⟩ <;>
          rw [MarkovChain.stationaryOfWeights_ne_zero_iff] <;> exact hΔ_pos.ne'
      have hgap_lb : G.algConnectivity / G.maxDegree ≤
          (MarkovChain.ofSymmetricWeights (fun u v => if G.Adj u v then 1 else 0) w
            G.adjWeight_nonneg
            (G.sum_adjWeight_le (w := w)
              fun u => Nat.cast_le.2 (G.degree_le_maxDegree u))).spectralGap
            (MarkovChain.stationaryOfWeights w
              (fun u => (sum_nonneg fun z _ => G.adjWeight_nonneg u z).trans
                (G.sum_adjWeight_le (w := w) (fun u => Nat.cast_le.2 (G.degree_le_maxDegree u)) u))
              hW) := by
        refine (MarkovChain.le_spectralGap_iff_of_support_nontrivial hsupp).2 fun f horth hpos => ?_
        rw [hlin, ← sum_mul, div_eq_zero_iff, mul_eq_zero] at horth
        have horth' : ∑ v, f v = 0 := (horth.resolve_right hW.ne').resolve_right hΔ_pos.ne'
        rw [hsq, ← sum_mul, div_pos_iff_of_pos_right hW, mul_pos_iff_of_pos_right hΔ_pos] at hpos
        have hne : ∃ v, f v ≠ 0 := by
          by_contra! hall
          simp only [hall, zero_pow two_ne_zero, sum_const_zero, lt_irrefl] at hpos
        have hsq_eq : ∑ v, f v ^ 2 * (G.maxDegree : ℝ) = (f ⬝ᵥ f) * G.maxDegree := by
          rw [← sum_mul]; congr 1; exact sum_congr rfl fun _ _ => sq _
        rw [hray f, hsq_eq, ← div_div]
        exact div_le_div_of_nonneg_right (G.algConnectivity_le_rayleigh horth' hne) hΔ_pos.le
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      have : Nonempty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
        ⟨⟨{v₀}, singleton_nonempty v₀, by rw [card_singleton, mul_one]; exact Fintype.one_lt_card⟩⟩
      rw [isoperimetricNum, Real.mul_iInf_of_nonneg zero_le_two]
      refine le_ciInf fun ⟨A, hA_ne, hA_2⟩ => ?_
      have hcut := hrev.spectralGap_mul_le_edgeFlow A
      rw [hmass, hwA_eq, hW_eq, mul_div_mul_right _ _ hΔ_pos.ne',
        MarkovChain.edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right,
        G.sum_adjWeight_interedges, hW_eq] at hcut
      have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.2 hA_ne.card_pos
      have hA_half : (#A : ℝ) / Fintype.card V ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hcard_pos zero_lt_two]
        have : (2 * #A : ℝ) ≤ Fintype.card V := by exact_mod_cast hA_2
        linarith
      have h1 : (G.algConnectivity / G.maxDegree) * ((#A : ℝ) / Fintype.card V * (1 / 2)) ≤
          (#(G.interedges A Aᶜ) : ℝ) / (Fintype.card V * G.maxDegree) := by
        refine le_trans ?_ hcut
        refine mul_le_mul hgap_lb
          (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hA_pos.le hcard_pos.le))
          (by positivity) (MarkovChain.spectralGap_nonneg _ _)
      rw [mul_div_assoc', le_div_iff₀ hA_pos]
      have h2 := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card V * G.maxDegree))
      field_simp [hΔ_pos.ne', hcard_pos.ne'] at h2
      linarith

/-- **Explicit cardinality sweep-cut rounding** ([Chung1997], §2.5, p. 35; [AlonMilman1985]):
for every nonzero `f : V → ℝ` with `∑ v, f v = 0`, there is a sweep threshold cut `S`
(`{v | t ≤ f v}` or `{v | f v ≤ t}`) with `S.Nonempty`, `2 * #S ≤ Fintype.card V`, and
`(#(G.interedges S Sᶜ) / #S : ℝ) ^ 2 ≤ 2 * G.maxDegree * ((f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f))`.
-/
theorem exists_card_sweep_cut_le {f : V → ℝ} (horth : ∑ v, f v = 0) (hne : ∃ v, f v ≠ 0) :
    ∃ S : Finset V,
      ((∃ t : ℝ, S = univ.filter fun v => t ≤ f v) ∨
        ∃ t : ℝ, S = univ.filter fun v => f v ≤ t) ∧
      S.Nonempty ∧ 2 * #S ≤ Fintype.card V ∧
      ((#(G.interedges S Sᶜ) : ℝ) / #S) ^ 2 ≤
        2 * G.maxDegree * ((f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f)) := by
  open Cslib.Probability in
  obtain ⟨v_ne, hv_ne⟩ := hne
  have : Nonempty V := ⟨v_ne⟩
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hnorm_pos : 0 < f ⬝ᵥ f :=
    lt_of_lt_of_le (mul_self_pos.2 hv_ne)
      (single_le_sum (fun v _ => mul_self_nonneg (f v)) (mem_univ v_ne))
  have hsq_dot : ∑ v, f v ^ 2 = f ⬝ᵥ f := sum_congr rfl fun _ _ => sq _
  have hcard_of_ratio (S : Finset V) (h1 : 0 < (#S : ℝ) / Fintype.card V)
      (h2 : (#S : ℝ) / Fintype.card V ≤ 1 / 2) : S.Nonempty ∧ 2 * #S ≤ Fintype.card V := by
    refine ⟨card_pos.1 (by exact_mod_cast (div_pos_iff_of_pos_right hcard_pos).1 h1), ?_⟩
    rw [div_le_div_iff₀ hcard_pos zero_lt_two] at h2
    exact_mod_cast (by linarith : (2 * #S : ℝ) ≤ Fintype.card V)
  rcases Nat.eq_zero_or_pos G.maxDegree with hΔ0 | hΔ
  · let π := PMF.uniformOfFintype V
    have hπ_val : ∀ v : V, (π v).toReal = (Fintype.card V : ℝ)⁻¹ := fun v => by
      simp [π, PMF.uniformOfFintype_apply]
    have hπ_nz : ∀ v : V, π v ≠ 0 := fun v => by simp [π, PMF.uniformOfFintype_apply]
    obtain ⟨S, hthresh, hS_pos, hS_half, -, -⟩ :=
      (MarkovChain.isReversible_one π).exists_sweep_cut_le (f := f)
        (by simp_rw [hπ_val, ← mul_sum, horth, mul_zero])
        (by simp_rw [hπ_val, ← mul_sum, hsq_dot]; exact mul_pos (inv_pos.2 hcard_pos) hnorm_pos)
    simp_rw [hπ_val, sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hS_pos hS_half
    obtain ⟨hS_ne, hS_2⟩ := hcard_of_ratio S hS_pos hS_half
    have hinter0 : G.interedges S Sᶜ = ∅ := by
      ext ⟨u, v⟩
      simp only [G.mem_interedges_iff, notMem_empty, iff_false, not_and]
      intro _ _ hadj
      have := (G.degree_pos_iff_exists_adj u).2 ⟨v, hadj⟩
      have := G.degree_le_maxDegree u
      omega
    refine ⟨S, ?_, hS_ne, hS_2, by simp [hinter0, hΔ0]⟩
    rcases hthresh with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl ⟨t, by ext v; simp only [mem_filter, mem_univ, true_and, hπ_nz, ne_eq,
        not_false_eq_true]⟩
    · exact Or.inr ⟨t, by ext v; simp only [mem_filter, mem_univ, true_and, hπ_nz, ne_eq,
        not_false_eq_true]⟩
  · let w : V → ℝ := fun _ => (G.maxDegree : ℝ)
    have hΔ_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.2 hΔ
    have hW : 0 < ∑ _u : V, (G.maxDegree : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_pos hcard_pos hΔ_pos
    obtain ⟨hrev, hmass, hcut, hlin, hsq, hray⟩ :=
      G.weighted_ratio_identities (w := w) (fun u => Nat.cast_le.2 (G.degree_le_maxDegree u)) hW
    have hW_eq : ∑ _z : V, (G.maxDegree : ℝ) = Fintype.card V * G.maxDegree := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    have hwA_eq : ∀ A : Finset V, ∑ _v ∈ A, (G.maxDegree : ℝ) = #A * G.maxDegree := fun A => by
      rw [sum_const, nsmul_eq_mul]
    have hsq_eq : ∑ v, f v ^ 2 * (G.maxDegree : ℝ) = (f ⬝ᵥ f) * G.maxDegree := by
      rw [← sum_mul, hsq_dot]
    obtain ⟨S, hthresh, hS_pos, hS_half, -, h2⟩ := hrev.exists_sweep_cut_le
      (by rw [hlin, ← sum_mul, horth, zero_mul, zero_div])
      (by rw [hsq, hsq_eq]; exact div_pos (mul_pos hnorm_pos hΔ_pos) hW)
    rw [hmass, hwA_eq, hW_eq, mul_div_mul_right _ _ hΔ_pos.ne'] at hS_pos hS_half
    obtain ⟨hS_ne, hS_2⟩ := hcard_of_ratio S hS_pos hS_half
    rw [hcut, hwA_eq, hray, hsq_eq, ← div_div, ← div_div] at h2
    have hsq_le := pow_le_pow_left₀ (by positivity) h2 2
    rw [Real.sq_sqrt (by
      have hlap_nn : 0 ≤ f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
        rw [G.dotProduct_mulVec_lapMatrix]; positivity
      positivity), div_pow, div_le_iff₀ (sq_pos_of_pos hΔ_pos)] at hsq_le
    have hc_bound : ((#(G.interedges S Sᶜ) : ℝ) / #S) ^ 2 ≤
        2 * G.maxDegree * ((f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f)) := by
      refine hsq_le.trans_eq ?_
      field_simp [hΔ_pos.ne']
    have hnz : ∀ v : V,
        MarkovChain.stationaryOfWeights w
          (fun u => (sum_nonneg fun z _ => G.adjWeight_nonneg u z).trans
            (G.sum_adjWeight_le (w := w) (fun u => Nat.cast_le.2 (G.degree_le_maxDegree u)) u))
          hW v ≠ 0 := fun v => by
      rw [MarkovChain.stationaryOfWeights_ne_zero_iff]; exact hΔ_pos.ne'
    refine ⟨S, ?_, hS_ne, hS_2, hc_bound⟩
    rcases hthresh with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl ⟨t, by ext v; simp only [mem_filter, mem_univ, true_and, hnz, ne_eq,
        not_false_eq_true]⟩
    · exact Or.inr ⟨t, by ext v; simp only [mem_filter, mem_univ, true_and, hnz, ne_eq,
        not_false_eq_true]⟩

/-- **Combinatorial Cheeger lower bound (product form)** ([Chung1997], §2.5, p. 35;
[AlonMilman1985]): `(h'_G)² ≤ 2 Δ λ'_1` for every finite simple graph `G`. -/
theorem isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity :
    G.isoperimetricNum ^ 2 ≤ 2 * G.maxDegree * G.algConnectivity := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · simp only [G.isoperimetricNum_eq_zero_of_subsingleton,
      G.algConnectivity_eq_zero_of_subsingleton, zero_pow two_ne_zero, mul_zero, le_rfl]
  · have := nonempty_zeroSum_of_nontrivial (V := V)
    rw [algConnectivity, Real.mul_iInf_of_nonneg (by positivity)]
    refine le_ciInf fun ⟨f, horth, hne⟩ => ?_
    obtain ⟨S, -, hne_S, h2_S, hc_S⟩ := G.exists_card_sweep_cut_le horth hne
    have hle_iso : G.isoperimetricNum ≤ (#(G.interedges S Sᶜ) : ℝ) / #S :=
      (le_div_iff₀ (Nat.cast_pos.2 hne_S.card_pos)).2 (G.isoperimetricNum_mul_card_le h2_S)
    exact (pow_le_pow_left₀ G.isoperimetricNum_nonneg hle_iso 2).trans hc_S

/-- **Combinatorial Cheeger lower bound (ratio form)** ([Chung1997], §2.5, p. 35; [AlonMilman1985]):
when `0 < G.maxDegree`, `(h'_G)² / (2 Δ) ≤ λ'_1`. -/
theorem isoperimetricNum_sq_div_two_mul_maxDegree_le_algConnectivity (hd : 0 < G.maxDegree) :
    G.isoperimetricNum ^ 2 / (2 * G.maxDegree) ≤ G.algConnectivity :=
  (div_le_iff₀ (by positivity)).2
    (by simpa only [mul_comm (2 * (G.maxDegree : ℝ))] using
      G.isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity)

/-- For a `d`-regular graph with `0 < d`, `h_G = h'_G / d`. -/
theorem IsRegularOfDegree.conductance_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) :
    G.conductance = G.isoperimetricNum / d := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hbot : G = ⊥ := by
      ext u v
      simp only [Subsingleton.elim u v, G.loopless.irrefl, bot_adj]
    rw [G.conductance_eq_zero_of_eq_bot hbot, G.isoperimetricNum_eq_zero_of_subsingleton, zero_div]
  · have htot : G.totalVol = d * Fintype.card V := by
      simpa only [totalVol, card_univ] using hd.vol_eq univ
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨w₀, hvw₀⟩ := (G.degree_pos_iff_exists_adj v₀).1 (hd.degree_eq v₀ ▸ hd_pos)
    have hne_bot : G ≠ ⊥ := fun h => by rw [h] at hvw₀; exact hvw₀
    refine le_antisymm ?_ ((G.le_conductance_iff hne_bot).2 fun S _ h2 => ?_)
    · rw [le_div_iff₀ hd_real]
      refine G.le_isoperimetricNum_iff.2 fun S _ h2 => ?_
      have h := G.conductance_mul_vol_le (S := S)
        (by rw [hd.vol_eq, htot, Nat.mul_left_comm]; exact Nat.mul_le_mul_left d h2)
      rw [hd.vol_eq, Nat.cast_mul] at h
      linarith
    · rw [hd.vol_eq, htot, Nat.mul_left_comm] at h2
      have h := G.isoperimetricNum_mul_card_le (Nat.le_of_mul_le_mul_left h2 hd_pos)
      rw [hd.vol_eq, Nat.cast_mul, div_mul_eq_mul_div, div_le_iff₀ hd_real]
      nlinarith

/-- For a `d`-regular graph with `0 < d`, `λ_G = λ'_1 / d`. -/
theorem IsRegularOfDegree.normSpectralGap_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) :
    G.normSpectralGap = G.algConnectivity / d := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hbot : G = ⊥ := by
      ext u v
      simp only [Subsingleton.elim u v, G.loopless.irrefl, bot_adj]
    rw [G.normSpectralGap_eq_zero_of_eq_bot hbot, G.algConnectivity_eq_zero_of_subsingleton,
      zero_div]
  · have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨w₀, hvw₀⟩ := (G.degree_pos_iff_exists_adj v₀).1 (hd.degree_eq v₀ ▸ hd_pos)
    have hne_bot : G ≠ ⊥ := fun h => by rw [h] at hvw₀; exact hvw₀
    have := nonempty_orthog_of_ne_bot G hne_bot
    have := nonempty_zeroSum_of_nontrivial (V := V)
    have hray : ∀ f : V → ℝ,
        G.normRayleigh f = (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f) / d := fun f => by
      simp only [normRayleigh, hd.degree_eq, ← sum_mul, div_div, dotProduct, sq]
    refine le_antisymm ?_ ((G.le_normSpectralGap_iff hne_bot).2 fun f horth_d hpos_d => ?_)
    · rw [le_div_iff₀ hd_real]
      refine le_ciInf fun ⟨f, horth, v_ne, hv_ne⟩ => ?_
      have hle := G.normSpectralGap_le_normRayleigh (f := f)
        (by simp only [hd.degree_eq, ← sum_mul, horth, zero_mul])
        (by simp only [hd.degree_eq, ← sum_mul]
            exact mul_pos (lt_of_lt_of_le (sq_pos_of_ne_zero hv_ne)
              (single_le_sum (fun v _ => sq_nonneg (f v)) (mem_univ v_ne))) hd_real)
      rwa [hray, le_div_iff₀ hd_real] at hle
    · simp only [hd.degree_eq, ← sum_mul] at horth_d hpos_d
      have horth : ∑ v, f v = 0 := (mul_eq_zero.1 horth_d).resolve_right hd_real.ne'
      have hne : ∃ v, f v ≠ 0 := by
        by_contra! hall
        simp only [hall, zero_pow two_ne_zero, sum_const_zero, zero_mul, lt_irrefl] at hpos_d
      rw [hray]
      exact div_le_div_of_nonneg_right (G.algConnectivity_le_rayleigh horth hne) hd_real.le

end CombinatorialCheeger

end SimpleGraph
