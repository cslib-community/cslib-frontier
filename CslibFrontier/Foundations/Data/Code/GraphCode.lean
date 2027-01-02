/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SecondEigenvalue
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Codes on the edges of a regular graph

Let `G` be an `n`-regular simple graph and let `C` be a linear code of length `n`. The graph code
of `G` and `C` consists of the labellings of the edges of `G` by field elements for which the
labels at every vertex, read in a fixed order, form a word of `C`. Its dimension is bounded below by
counting parity checks, and its minimum distance by the expansion of the graph.

The order of the edges at each vertex is a family of bijections `e u : ι ≃ G.incidenceSet u`. The
definition allows a different local code at every vertex, which includes the codes on bipartite
graphs with one local code for each side. For regular bipartite multigraphs see
`Cslib.BipartiteTanner.submodule`.

## Main definitions

* `Cslib.Code.localWord`: the labels at a vertex.
* `Cslib.Code.graphCode`: the graph code.

## Main results

* `Cslib.Code.two_mul_rate_sub_one_le_rate_graphCode`: [Roth2006], Proposition 13.18.
* `Cslib.Code.le_hammingNorm_of_mem_graphCode_of_isExpander` and
  `Cslib.Code.le_hammingNorm_of_mem_graphCode`: [Roth2006], Proposition 13.19.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset
open Cslib.ForMathlib.SimpleGraph

namespace Cslib.Code

variable {V ι F : Type*} {G : SimpleGraph V}

/-- The labels of the edges at the vertex `u`, in the order given by `e u`. -/
@[expose] def localWord (e : ∀ u, ι ≃ G.incidenceSet u) (x : G.edgeSet → F) (u : V) : ι → F :=
  fun i => x ⟨e u i, (e u i).property.1⟩

/-- The **graph code** of `G` with local code `C u` at the vertex `u`: the edge labellings whose
labels at every vertex form a word of the local code ([Roth2006], §13.6, where all local codes are
equal). -/
@[expose] def graphCode [Semiring F] (e : ∀ u, ι ≃ G.incidenceSet u)
    (C : V → Submodule F (ι → F)) : Submodule F (G.edgeSet → F) where
  carrier := {x | ∀ u, localWord e x u ∈ C u}
  zero_mem' u := (C u).zero_mem
  add_mem' hx hy u := (C u).add_mem (hx u) (hy u)
  smul_mem' c _ hx u := (C u).smul_mem c (hx u)

@[simp]
theorem mem_graphCode [Semiring F] {e : ∀ u, ι ≃ G.incidenceSet u} {C : V → Submodule F (ι → F)}
    {x : G.edgeSet → F} : x ∈ graphCode e C ↔ ∀ u, localWord e x u ∈ C u :=
  Iff.rfl

variable [Fintype ι] [Fintype G.edgeSet]

/-- The number of edges of the graph is half the number of vertices times the degree. -/
private theorem two_mul_card_edgeSet [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (hG : G.IsRegularOfDegree n) :
    2 * Fintype.card G.edgeSet = Fintype.card V * n := by
  have h : ∑ v, G.degree v = 2 * #G.edgeFinset := by
    convert G.sum_degrees_eq_twice_card_edges
  rw [← SimpleGraph.edgeFinset_card, ← h]
  simp [hG.degree_eq]

omit [Fintype G.edgeSet] in
private theorem isRegularOfDegree [Fintype V] [DecidableRel G.Adj] (e : ∀ u, ι ≃ G.incidenceSet u) :
    G.IsRegularOfDegree (Fintype.card ι) := fun u => by
  classical
  rw [← G.card_incidenceSet_eq_degree, Fintype.card_congr (e u)]

/-- **Parity checks of a graph code**: the codimension is at most the sum of the codimensions of the
local codes. -/
theorem card_edgeSet_add_sum_finrank_le [Fintype V] [Field F] (e : ∀ u, ι ≃ G.incidenceSet u)
    (C : V → Submodule F (ι → F)) :
    Fintype.card G.edgeSet + ∑ u, Module.finrank F (C u) ≤
      Module.finrank F (graphCode e C) + Fintype.card V * Fintype.card ι := by
  let φ : (G.edgeSet → F) →ₗ[F] ∀ u, (ι → F) ⧸ C u := LinearMap.pi fun u =>
    (C u).mkQ ∘ₗ LinearMap.funLeft F F fun i => ⟨e u i, (e u i).property.1⟩
  have hker : φ.ker = graphCode e C := by
    ext x
    simp only [φ, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, LinearMap.comp_apply,
      Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_graphCode]
    rfl
  have h₁ := φ.finrank_range_add_finrank_ker
  have h₂ := φ.range.finrank_le
  rw [Module.finrank_pi_fintype] at h₂
  have h₃ : ∑ u, Module.finrank F ((ι → F) ⧸ C u) + ∑ u, Module.finrank F (C u) =
      Fintype.card V * Fintype.card ι := by
    rw [← sum_add_distrib, sum_congr rfl fun u _ => (C u).finrank_quotient_add_finrank]
    simp
  rw [hker, Module.finrank_fintype_fun_eq_card] at h₁
  omega

/-- **[Roth2006], Proposition 13.18**: the graph code of a regular graph with a linear local code of
rate `r` has rate at least `2 r - 1`. -/
theorem two_mul_rate_sub_one_le_rate_graphCode [Field F] [Finite V] [Nonempty V] [Nonempty ι]
    (e : ∀ u, ι ≃ G.incidenceSet u) (C : Submodule F (ι → F)) :
    2 * ((Module.finrank F C : ℝ) / Fintype.card ι) - 1 ≤
      (Module.finrank F (graphCode e fun _ => C) : ℝ) / Fintype.card G.edgeSet := by
  classical
  have := Fintype.ofFinite V
  have h := card_edgeSet_add_sum_finrank_le e fun _ => C
  rw [sum_const, card_univ, smul_eq_mul] at h
  have hE := two_mul_card_edgeSet (isRegularOfDegree e)
  have hV : (0 : ℝ) < Fintype.card V := mod_cast Fintype.card_pos
  have hι : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have hE' : 2 * (Fintype.card G.edgeSet : ℝ) = Fintype.card V * Fintype.card ι := mod_cast hE
  have hN : (0 : ℝ) < Fintype.card G.edgeSet := by nlinarith [mul_pos hV hι]
  have h' : (Fintype.card G.edgeSet : ℝ) + Fintype.card V * Module.finrank F C ≤
      Module.finrank F (graphCode e fun _ => C) + Fintype.card V * Fintype.card ι := mod_cast h
  rw [le_div_iff₀ hN]
  have : 2 * ((Module.finrank F C : ℝ) / Fintype.card ι) * Fintype.card G.edgeSet =
      Fintype.card V * Module.finrank F C := by
    rw [mul_right_comm, hE']; field_simp
  linarith

section Distance

variable [DecidableEq F]

/-- Every nonzero label is counted at the two ends of its edge. -/
theorem sum_hammingNorm_localWord [Fintype V] [Zero F] (e : ∀ u, ι ≃ G.incidenceSet u)
    (x : G.edgeSet → F) :
    ∑ u, hammingNorm (localWord e x u) = 2 * hammingNorm x := by
  classical
  have h₁ (u : V) : hammingNorm (localWord e x u) =
      ∑ a : G.edgeSet, if x a ≠ 0 ∧ u ∈ (a : Sym2 V) then 1 else 0 := by
    rw [hammingNorm, ← card_filter]
    refine card_bij (fun i _ => ⟨e u i, (e u i).property.1⟩) (fun i hi => ?_)
      (fun i _ j _ hij => ?_) fun a ha => ?_
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hi, (e u i).property.2⟩
    · exact (e u).injective (Subtype.ext (congrArg (fun a : G.edgeSet => (a : Sym2 V)) hij))
    · simp only [mem_filter, mem_univ, true_and] at ha
      exact ⟨(e u).symm ⟨a, a.property, ha.2⟩,
        mem_filter.2 ⟨mem_univ _, by simpa [localWord] using ha.1⟩, by simp⟩
  have h₂ (a : G.edgeSet) : #{u | u ∈ (a : Sym2 V)} = 2 := by
    rw [← Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet a.property)]
    congr 1
    ext u
    simp
  simp only [h₁]
  rw [sum_comm, hammingNorm, card_eq_sum_ones, mul_sum, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : x a = 0
  · simp [ha]
  · simp only [ha, ne_eq, not_false_eq_true, true_and, ite_true, mul_one]
    rw [← card_filter, h₂]

/-- **[Roth2006], Proposition 13.19**: let the graph be an `(n, ξ)`-expander with `ξ > 0` and `N`
edges, and let all nonzero words of the local codes have weight at least `θ n`. Then every nonzero
word of the graph code has weight at least `θ (θ + ξ - 1) / ξ * N`. -/
theorem le_hammingNorm_of_mem_graphCode_of_isExpander [Fintype V] [DecidableEq V] [Semiring F]
    [DecidableRel G.Adj]
    (e : ∀ u, ι ≃ G.incidenceSet u) {C : V → Submodule F (ι → F)} {θ ξ : ℝ} (hθ : 0 ≤ θ)
    (hξ : 0 < ξ) (hG : IsExpander G (Fintype.card ι) ξ)
    (hC : ∀ u, ∀ w ∈ C u, w ≠ 0 → θ * Fintype.card ι ≤ hammingNorm w) {x : G.edgeSet → F}
    (hx : x ∈ graphCode e C) (hx₀ : x ≠ 0) :
    θ * (θ + ξ - 1) / ξ * Fintype.card G.edgeSet ≤ hammingNorm x := by
  classical
  let S : Finset V := {u | localWord e x u ≠ 0}
  have hmem (a : G.edgeSet) (ha : x a ≠ 0) (u : V) (hu : u ∈ (a : Sym2 V)) : u ∈ S := by
    refine mem_filter.2 ⟨mem_univ _, fun h => ha ?_⟩
    simpa [localWord] using congrFun h ((e u).symm ⟨a, a.property, hu⟩)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx₀
  obtain ⟨u₀, hu₀⟩ : ∃ u, u ∈ (a : Sym2 V) := ⟨_, Sym2.out_fst_mem _⟩
  have hSne : S.Nonempty := ⟨u₀, hmem a ha u₀ hu₀⟩
  have : Nonempty V := ⟨u₀⟩
  have hι : (0 : ℝ) < Fintype.card ι :=
    mod_cast Fintype.card_pos_iff.2 ⟨(e u₀).symm ⟨a, a.property, hu₀⟩⟩
  have hV : (0 : ℝ) < Fintype.card V := mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < #S := mod_cast hSne.card_pos
  have hE : 2 * (Fintype.card G.edgeSet : ℝ) = Fintype.card V * Fintype.card ι :=
    mod_cast two_mul_card_edgeSet (isRegularOfDegree e)
  have hlow : θ * Fintype.card ι * #S ≤ 2 * hammingNorm x := by
    have h := sum_hammingNorm_localWord e x
    have h' : ∑ u, (hammingNorm (localWord e x u) : ℝ) = 2 * hammingNorm x := mod_cast h
    rw [← h', mul_comm, ← nsmul_eq_mul]
    exact (card_nsmul_le_sum S _ _ fun u hu => hC u _ (hx u) (mem_filter.1 hu).2).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
  have hup : 2 * (hammingNorm x : ℝ) ≤ #(G.interedges S S) := by
    rw [← two_mul_card_filter_edgeFinset_eq S]
    have : hammingNorm x ≤ #{a ∈ G.edgeFinset | ∀ v ∈ a, v ∈ S} := by
      refine card_le_card_of_injOn (fun a => (a : Sym2 V)) (fun a ha => ?_)
        fun _ _ _ _ h => Subtype.ext h
      have ha' := (mem_filter.1 ha).2
      simp only [coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset]
      exact ⟨a.property, hmem a ha'⟩
    exact_mod_cast Nat.mul_le_mul_left 2 this
  have hexp := hG.card_interedges_self_le hSne
  rw [div_le_iff₀ hS] at hexp
  have hσ : θ + ξ - 1 ≤ ξ * (#S / Fintype.card V) := by
    have := (hlow.trans hup).trans hexp
    have h' : θ * (Fintype.card ι * #S) ≤
        (ξ * (#S / Fintype.card V) + 1 - ξ) * (Fintype.card ι * #S) := by linarith
    linarith [le_of_mul_le_mul_right h' (mul_pos hι hS)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hξ]
  calc θ * (θ + ξ - 1) * Fintype.card G.edgeSet
      ≤ θ * (ξ * (#S / Fintype.card V)) * Fintype.card G.edgeSet := by gcongr
    _ = ξ * (θ * Fintype.card ι * #S / 2) := by
        rw [show (Fintype.card G.edgeSet : ℝ) = Fintype.card V * Fintype.card ι / 2 by linarith]
        field_simp
    _ ≤ hammingNorm x * ξ := by nlinarith

/-- **[Roth2006], Proposition 13.19, spectral form**: with `γ` the second adjacency eigenvalue
divided by the degree, every nonzero word of the graph code has weight at least
`θ (θ - γ) / (1 - γ) * N`. -/
theorem le_hammingNorm_of_mem_graphCode [Fintype V] [Semiring F] [DecidableEq V]
    [Nontrivial V] [DecidableRel G.Adj] (e : ∀ u, ι ≃ G.incidenceSet u)
    {C : V → Submodule F (ι → F)} {θ : ℝ}
    (hθ : 0 ≤ θ) (hC : ∀ u, ∀ w ∈ C u, w ≠ 0 → θ * Fintype.card ι ≤ hammingNorm w)
    {x : G.edgeSet → F} (hx : x ∈ graphCode e C) (hx₀ : x ≠ 0) :
    θ * (θ - secondEigenvalueRatio G (Fintype.card ι)) /
      (1 - secondEigenvalueRatio G (Fintype.card ι)) * Fintype.card G.edgeSet ≤
        hammingNorm x := by
  have hG := isRegularOfDegree e
  obtain ⟨a, -⟩ := Function.ne_iff.1 hx₀
  have : Nonempty ι := ⟨(e _).symm ⟨a, a.property, Sym2.out_fst_mem _⟩⟩
  rcases (secondEigenvalueRatio_le_one hG Fintype.card_pos).eq_or_lt with h | h
  · rw [h, sub_self, div_zero, zero_mul]; positivity
  · have := le_hammingNorm_of_mem_graphCode_of_isExpander e hθ (sub_pos.2 h)
      (isExpander_of_le hG Fintype.card_pos le_rfl) hC hx hx₀
    rwa [show θ + (1 - secondEigenvalueRatio G (Fintype.card ι)) - 1 =
      θ - secondEigenvalueRatio G (Fintype.card ι) by ring] at this

end Distance

end Cslib.Code
