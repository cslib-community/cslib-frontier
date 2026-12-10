/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Probability.LocalLemma
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Independent transversals

Let `G` be a graph and let `V i`, for `i` in a finite index type, be pairwise disjoint finite sets
of vertices (the *parts*). An *independent transversal* picks one vertex `f i ∈ V i` from every
part so that no two picked vertices are adjacent.

Alon showed with the Lovász Local Lemma that an independent transversal exists when every part is
large compared with the maximum degree [Alon, Proposition 2.4][Alon1988]. The proof picks one
vertex uniformly and independently from each part, truncated to a common size `s`; for every edge
between two distinct parts, the bad event that both of its ends are picked has probability
`1 / s²`, and it shares a part with at most `2 s Δ - 1` other such events. The symmetric local
lemma for independent coordinates (`Cslib.Probability.PMF.pi_iInter_compl_pos`) then applies as
soon as `s ≥ 2 e Δ`.

## Main results

* `Cslib.Combinatorics.SimpleGraph.exists_independent_transversal`: if every vertex of a part has
  at most `Δ` neighbours in the union of the parts and every part is nonempty with at least
  `2 e Δ` elements, then an independent transversal exists. This is Alon's Proposition 2.4 with
  the constant `2 e` in place of the paper's `25`.
* `Cslib.Combinatorics.SimpleGraph.exists_independent_transversal_of_sum_degree_le`: the same
  conclusion when only the *average* number of neighbours in the union of the parts, over the
  vertices of each part, is at most `M`, and every part is nonempty with at least `22 M` elements.
  This corollary is original to this library and is not a published average-degree theorem: by
  Markov's inequality more than half of every part has at most `2 M` neighbours, and Alon's
  theorem applies to those vertices.
* `Cslib.Combinatorics.SimpleGraph.exists_independent_transversal_of_sum_cross_degree_le`: the
  same for parts that may overlap, counting for every vertex its neighbours in the other parts
  with multiplicity; the chosen vertices are pairwise non-adjacent but may repeat. Also original
  to this library; it reduces to the previous corollary by tagging every vertex with its part.

## References

* [N. Alon, *The linear arboricity of graphs*][Alon1988]
-/

public section

namespace Cslib.Combinatorics.SimpleGraph

open Finset Function

variable {α ι : Type*} [Fintype ι] {G : SimpleGraph α} {V : ι → Finset α}

section Cross

variable {κ : Type*} (G) (g : ι × κ → α)

/-- The graph on `ι × κ` joining `a` and `b` when they lie in different parts and their images
under `g` are adjacent in `G`. -/
private def crossGraph : _root_.SimpleGraph (ι × κ) where
  Adj a b := a.1 ≠ b.1 ∧ G.Adj (g a) (g b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype ι] in
/-- The parts touched by an edge of `crossGraph`. -/
private def parts [DecidableEq ι] (e : Sym2 (ι × κ)) : Finset ι :=
  e.lift ⟨fun a b => {a.1, b.1}, fun _ _ => pair_comm _ _⟩

omit [Fintype ι] in
private theorem parts_mk [DecidableEq ι] (a b : ι × κ) : parts s(a, b) = {a.1, b.1} := rfl

omit [Fintype ι] in
private theorem mem_parts [DecidableEq ι] {e : Sym2 (ι × κ)} {i : ι} :
    i ∈ parts e ↔ ∃ a ∈ e, a.1 = i := by
  induction e using Sym2.ind with
  | mk a b =>
  simp only [parts_mk, Sym2.mem_iff, mem_insert, mem_singleton]
  grind

/-- The event that both ends of `e` are picked by `ω`. -/
private def picked (e : Sym2 (ι × κ)) : Set (ι → κ) := {ω | ∀ a ∈ e, ω a.1 = a.2}

variable {G g}

private theorem degree_crossGraph_le [DecidableEq α] [DecidableRel G.Adj] [Fintype κ]
    [DecidableRel (crossGraph G g).Adj] {Δ : ℕ}
    (hg : Function.Injective g) (hgV : ∀ a, g a ∈ V a.1)
    (hdeg : ∀ i, ∀ v ∈ V i, #{u ∈ univ.biUnion V | G.Adj v u} ≤ Δ) (a : ι × κ) :
    #{b | (crossGraph G g).Adj a b} ≤ Δ := by
  refine le_trans (card_le_card_of_injOn g (fun b hb => ?_) hg.injOn) (hdeg a.1 (g a) (hgV a))
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
  simp only [coe_filter, mem_biUnion, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨⟨b.1, hgV b⟩, hb.2⟩

omit [Fintype ι] in
private theorem dependsOn_picked [DecidableEq ι] (e : Sym2 (ι × κ)) :
    DependsOn (· ∈ picked e) (parts e : Set ι) := fun ω ω' h =>
  propext <| forall₂_congr fun a ha => by rw [h a.1 (mem_coe.2 (mem_parts.2 ⟨a, ha, rfl⟩))]

/-- An edge of `crossGraph` joins two different parts, so both of its ends are picked with
probability `1 / |κ|²`. -/
private theorem toReal_pi_picked [Fintype κ] [Nonempty κ] (e : (crossGraph G g).edgeSet) :
    ((Probability.PMF.pi fun _ : ι => Probability.PMF.uniformOfFintype κ).toOuterMeasure
      (picked e.val)).toReal ≤ ((Fintype.card κ : ℝ) ^ 2)⁻¹ := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk a b =>
  have hab : a.1 ∉ ({b.1} : Set ι) := (SimpleGraph.mem_edgeSet _).1 he |>.1
  have hset : picked s(a, b) = {ω | ω a.1 = a.2} ∩ {ω : ι → κ | ω b.1 = b.2} := by
    ext ω
    simp [picked, Sym2.mem_iff, or_imp, forall_and]
  rw [hset, Probability.PMF.toOuterMeasure_pi_eq_inter _ hab
      (fun _ _ h => propext <| by simp [h b.1 rfl]), Probability.PMF.toOuterMeasure_pi_eq]
  simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, sq, mul_inv, le_refl]

/-- An edge of `crossGraph` shares a part with at most `2 |κ| Δ - 1` other edges when every
vertex has degree at most `Δ`. -/
private theorem card_sharing_le [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [DecidableRel (crossGraph G g).Adj] {Δ : ℕ}
    (hdeg : ∀ a, #{b | (crossGraph G g).Adj a b} ≤ Δ) (e : (crossGraph G g).edgeSet) :
    #{e' : (crossGraph G g).edgeSet | e' ≠ e ∧ ¬Disjoint (parts e.val) (parts e'.val)} ≤
      2 * Fintype.card κ * Δ - 1 := by
  set S : Finset (crossGraph G g).edgeSet :=
    {e' | e' ≠ e ∧ ¬Disjoint (parts e.val) (parts e'.val)}
  -- Every edge sharing a part with `e` is `s(c, d)` for an end `c` in a part of `e`.
  set T : Finset (Sym2 (ι × κ)) := (parts e.val ×ˢ univ).biUnion fun c =>
    image (fun d => s(c, d)) {d | (crossGraph G g).Adj c d}
  obtain ⟨⟨a, b⟩, he⟩ := e
  have hT : #T ≤ 2 * Fintype.card κ * Δ :=
    calc #T ≤ ∑ c ∈ parts s(a, b) ×ˢ univ, Δ :=
          card_biUnion_le.trans (sum_le_sum fun c _ => card_image_le.trans (hdeg c))
      _ ≤ 2 * Fintype.card κ * Δ := by
        rw [sum_const, card_product, parts_mk, card_univ, smul_eq_mul]
        gcongr
        exact card_le_two
  have heT : s(a, b) ∈ T := mem_biUnion.2 ⟨a, mem_product.2 ⟨mem_parts.2
    ⟨a, Sym2.mem_mk_left a b, rfl⟩, mem_univ _⟩, mem_image.2 ⟨b, by simpa using he, rfl⟩⟩
  have hsub : S.map (Function.Embedding.subtype _) ⊆ T.erase s(a, b) := by
    intro z hz
    obtain ⟨⟨z, hz'⟩, hmem, rfl⟩ := mem_map.1 hz
    obtain ⟨hne, hdisj⟩ := (mem_filter.1 hmem).2
    obtain ⟨i, hie, hiz⟩ := not_disjoint_iff.1 hdisj
    obtain ⟨c, hc, rfl⟩ := mem_parts.1 hiz
    change c ∈ z at hc
    refine mem_erase.2 ⟨fun h => hne (Subtype.ext h), mem_biUnion.2 ⟨c, mem_product.2
      ⟨hie, mem_univ _⟩, mem_image.2 ⟨Sym2.Mem.other hc, ?_, Sym2.other_spec hc⟩⟩⟩
    rw [← Sym2.other_spec hc] at hz'
    exact mem_filter.2 ⟨mem_univ _, (SimpleGraph.mem_edgeSet _).1 hz'⟩
  have := card_le_card hsub
  rw [card_map, card_erase_of_mem heT] at this
  omega

end Cross

/-- **Alon's independent transversal theorem** [Alon, Proposition 2.4][Alon1988], with the
constant `2 e` in place of the paper's `25`. Let the parts `V i` be pairwise disjoint and
nonempty, let every vertex of a part have at most `Δ` neighbours in the union of the parts, and let
every part have at least `2 e Δ` elements. Then there is an independent transversal: a choice
`f i ∈ V i` from every part such that `f i` and `f j` are not adjacent for `i ≠ j`.

Alon states this for a graph `H` of maximum degree `d` whose vertex set is partitioned into
`r` parts of size at least `25 d`, concluding that some independent set meets every part. Taking
`H` to be the subgraph of `G` induced on the union of the parts gives the setting here; since
`2 e < 25`, the size requirement is weaker and this theorem implies the paper's. Nonemptiness of
the parts follows from the size bound unless `Δ = 0`, where it is needed.
The proof picks one of the first `⌈2 e Δ⌉` elements of each part uniformly and independently and
applies the symmetric local lemma to the events that both ends of an edge are picked. -/
theorem exists_independent_transversal [DecidableEq α] [DecidableRel G.Adj] {Δ : ℕ}
    (hV : Pairwise (Disjoint on V)) (hne : ∀ i, (V i).Nonempty)
    (hdeg : ∀ i, ∀ v ∈ V i, #{u ∈ univ.biUnion V | G.Adj v u} ≤ Δ)
    (hcard : ∀ i, 2 * Real.exp 1 * Δ ≤ #(V i)) :
    ∃ f : ι → α, (∀ i, f i ∈ V i) ∧ Pairwise fun i j => ¬G.Adj (f i) (f j) := by
  classical
  obtain rfl | hΔ := Nat.eq_zero_or_pos Δ
  · refine ⟨fun i => (hne i).choose, fun i => (hne i).choose_spec, fun i j _ hadj => ?_⟩
    have h := hdeg i _ (hne i).choose_spec
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at h
    exact h (mem_biUnion.2 ⟨j, mem_univ _, (hne j).choose_spec⟩) hadj
  set s := ⌈2 * Real.exp 1 * Δ⌉₊
  have hs : 2 * Real.exp 1 * Δ ≤ s := Nat.le_ceil _
  have hspos : 0 < s := Nat.ceil_pos.2 (by positivity)
  have : Nonempty (Fin s) := ⟨⟨0, hspos⟩⟩
  -- Embed `Fin s` into every part.
  have emb (i : ι) : Fin s ↪ V i :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact Nat.ceil_le.2 (hcard i))).some
  let g (a : ι × Fin s) : α := emb a.1 a.2
  have hgV (a : ι × Fin s) : g a ∈ V a.1 := (emb a.1 a.2).property
  have hg : Function.Injective g := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hV hij) (hgV (i, k)) (h ▸ hgV (j, l))
    exact Prod.ext rfl ((emb i).injective (Subtype.ext h))
  have hlll : Real.exp 1 * ((s : ℝ) ^ 2)⁻¹ * ((2 * s * Δ - 1 : ℕ) + 1) ≤ 1 := by
    have h1 : 1 ≤ 2 * s * Δ := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [← Nat.cast_add_one, Nat.sub_add_cancel h1, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_one (by positivity)]
    cast_nlinarith
  have hpos := Probability.PMF.pi_iInter_compl_pos
    (fun _ : ι => Probability.PMF.uniformOfFintype (Fin s))
    (fun e : (crossGraph G g).edgeSet => picked e.val) (fun e => parts e.val)
    (fun e => dependsOn_picked e.val)
    (d := 2 * s * Δ - 1)
    (fun e => by simpa using card_sharing_le (degree_crossGraph_le hg hgV hdeg) e)
    (q := ((s : ℝ) ^ 2)⁻¹) (fun e => by simpa using toReal_pi_picked e) hlll
  obtain ⟨ω, hω⟩ : (⋂ e : (crossGraph G g).edgeSet, (picked e.val)ᶜ).Nonempty :=
    Set.ne_empty_iff_nonempty.1 fun h => by simp [h] at hpos
  refine ⟨fun i => g (i, ω i), fun i => hgV _, fun i j hij hadj => ?_⟩
  exact Set.mem_iInter.1 hω ⟨s((i, ω i), (j, ω j)), ⟨hij, hadj⟩⟩ (by simp [picked])

/-- **Independent transversals under an average-degree condition.** Let the parts `V i` be
pairwise disjoint and nonempty, and for every part let the number of neighbours in the union of
the parts, summed over the vertices of the part, be at most `M` times its size (the average is at
most `M`). If every part has at least `22 M` elements, there is an independent transversal.

This corollary of `exists_independent_transversal` is original to this library and does not
formalize a published average-degree theorem; the constant `22` comes from the following argument.
By Markov's inequality, more than half of every part has at most `2 M` neighbours in the union, so
these vertices form parts of size more than `11 M ≥ 2 e (2 M)`, to which Alon's theorem applies
with `Δ = 2 M`. -/
theorem exists_independent_transversal_of_sum_degree_le [DecidableEq α] [DecidableRel G.Adj]
    {M : ℕ} (hV : Pairwise (Disjoint on V)) (hne : ∀ i, (V i).Nonempty)
    (hdeg : ∀ i, ∑ v ∈ V i, #{u ∈ univ.biUnion V | G.Adj v u} ≤ M * #(V i))
    (hcard : ∀ i, 22 * M ≤ #(V i)) :
    ∃ f : ι → α, (∀ i, f i ∈ V i) ∧ Pairwise fun i j => ¬G.Adj (f i) (f j) := by
  set deg := fun v => #{u ∈ univ.biUnion V | G.Adj v u}
  set W := fun i => {v ∈ V i | deg v ≤ 2 * M}
  have hWV (i : ι) : W i ⊆ V i := filter_subset _ _
  -- Markov's inequality: fewer than half of the vertices of `V i` have degree above `2 M`.
  have hW (i : ι) : #(V i) < 2 * #(W i) := by
    have hsplit : #(W i) + #{v ∈ V i | ¬deg v ≤ 2 * M} = #(V i) :=
      card_filter_add_card_filter_not _
    have hbad : #{v ∈ V i | ¬deg v ≤ 2 * M} * (2 * M + 1) ≤ M * #(V i) :=
      calc _ = ∑ v ∈ V i with ¬deg v ≤ 2 * M, (2 * M + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ V i with ¬deg v ≤ 2 * M, deg v :=
          sum_le_sum fun v hv => by rw [mem_filter] at hv; omega
        _ ≤ ∑ v ∈ V i, deg v := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ M * #(V i) := hdeg i
    have hpos := (hne i).card_pos
    by_contra h
    have h2b : #(V i) ≤ 2 * #{v ∈ V i | ¬deg v ≤ 2 * M} := by omega
    have := Nat.mul_le_mul_right (2 * M + 1) h2b
    nlinarith
  obtain ⟨f, hf, hadj⟩ := exists_independent_transversal (V := W) (Δ := 2 * M)
    (fun i j hij => (hV hij).mono (hWV i) (hWV j))
    (fun i => card_pos.1 (by have := hW i; omega))
    (fun i v hv => (card_le_card (filter_subset_filter _
      (biUnion_mono fun j _ => hWV j))).trans (mem_filter.1 hv).2)
    (fun i => by cast_nlinarith [hW i, hcard i, Real.exp_one_lt_d9])
  exact ⟨f, fun i => hWV i (hf i), hadj⟩

/-- **Independent transversals of overlapping parts under an average-degree condition.** The parts
`V i` need not be disjoint; a vertex may lie in several parts. For every part, count for each of
its vertices `v` the neighbours of `v` in every *other* part, with multiplicity (a neighbour lying
in two other parts counts twice), and let the sum over the vertices of the part be at most `M`
times its size. If every part is nonempty and has at least `22 M` elements, one vertex `f i ∈ V i`
can be picked from every part so that `f i` and `f j` are not adjacent for `i ≠ j`.

The choices `f i` may repeat: a vertex in two parts can be picked for both (for instance when both
parts are the same singleton and `M = 0`). So `f` is a family of pairwise non-adjacent choices,
and an independent transversal only of the tagged parts `{i} × V i` below. This is the selection
of pairwise agreeing extensions in Claim 77 of Egidy, Glaßer and Pleyer.

This form is original to this library. It is what the conflict-graph argument of Egidy, Glaßer
and Pleyer needs, where degrees are bounded part by part. The proof applies
`exists_independent_transversal_of_sum_degree_le` to the parts `{i} × V i` of
`crossGraph G Prod.snd`, the graph that joins `(i, v)` and `(j, u)` when `i ≠ j` and `G.Adj v u`. -/
theorem exists_independent_transversal_of_sum_cross_degree_le [DecidableEq ι]
    [DecidableRel G.Adj] {M : ℕ} (hne : ∀ i, (V i).Nonempty)
    (hdeg : ∀ i, ∑ v ∈ V i, ∑ j ∈ univ.erase i, #{u ∈ V j | G.Adj v u} ≤ M * #(V i))
    (hcard : ∀ i, 22 * M ≤ #(V i)) :
    ∃ f : ι → α, (∀ i, f i ∈ V i) ∧ Pairwise fun i j => ¬G.Adj (f i) (f j) := by
  classical
  -- Tag every vertex with its part: the parts `{i} × V i` are disjoint, and two tagged vertices
  -- are adjacent when their parts differ and their vertices are adjacent in `G`.
  let H := crossGraph (ι := ι) G (Prod.snd : ι × α → α)
  let tag (i : ι) : α ↪ ι × α := ⟨(i, ·), fun _ _ h => (Prod.ext_iff.1 h).2⟩
  let W (i : ι) : Finset (ι × α) := (V i).map (tag i)
  have hW {i : ι} {a : ι × α} : a ∈ W i ↔ a.1 = i ∧ a.2 ∈ V i := by
    simp only [W, mem_map, tag]
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ ⟨rfl, hv⟩, fun ⟨h1, h2⟩ => ⟨a.2, h2, by subst h1; rfl⟩⟩
  -- The neighbours of `(i, v)` in the tagged parts are the tagged neighbours of `v` in the other
  -- parts.
  have hsub (i : ι) (v : α) : {b ∈ univ.biUnion W | H.Adj (i, v) b} ⊆
      (univ.erase i).biUnion fun j => (V j).filter (G.Adj v) |>.map (tag j) := by
    intro b hb
    simp only [mem_filter, mem_biUnion, mem_univ, true_and] at hb
    obtain ⟨⟨j, hj⟩, hij, hadj⟩ := hb
    obtain ⟨rfl, hb2⟩ := hW.1 hj
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_map, mem_filter]
    exact ⟨b.1, Ne.symm hij, b.2, ⟨hb2, hadj⟩, rfl⟩
  have hdegW (i : ι) : ∑ a ∈ W i, #{b ∈ univ.biUnion W | H.Adj a b} ≤ M * #(W i) := by
    rw [sum_map, card_map]
    refine le_trans (sum_le_sum fun v _ => (card_le_card (hsub i v)).trans card_biUnion_le) ?_
    simpa only [card_map] using hdeg i
  obtain ⟨f, hf, hind⟩ := exists_independent_transversal_of_sum_degree_le (G := H) (V := W)
    (fun i j hij => disjoint_left.2 fun a hi hj => hij ((hW.1 hi).1.symm.trans (hW.1 hj).1))
    (fun i => (hne i).map) hdegW (fun i => by simpa [W] using hcard i)
  refine ⟨fun i => (f i).2, fun i => (hW.1 (hf i)).2, fun i j hij hadj => hind hij ⟨?_, hadj⟩⟩
  rw [(hW.1 (hf i)).1, (hW.1 (hf j)).1]
  exact hij

end Cslib.Combinatorics.SimpleGraph
