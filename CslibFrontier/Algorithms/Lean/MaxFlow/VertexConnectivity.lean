/-
Copyright (c) 2027 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.VertexSeparator
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Recognizing vertex connectivity by neighborhood separators

Deleting two nonadjacent terminals reduces their separation to separation of their neighborhoods.
A common neighbor belongs to both sides and must be deleted, as witnessed by its length-zero walk.

## Main definitions

* `terminalMask`, `neighborMask`: the inputs to `minSeparator` for a pair of terminals.

## Main results

* `isVertexConnected_iff_forall_nonadjacent_minSeparator`: it suffices to compare one minimum
  separator per unordered nonadjacent pair, provided the graph has more than `k` vertices.

## References

This is a direct reduction to the existing vertex-splitting algorithm and vertex-separator
characterization of `IsVertexConnected`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Cslib.ForMathlib.SimpleGraph (IsSeparator IsVertexConnected)

/-- Mark both terminals as already deleted in the separator instance. -/
@[expose] def terminalMask {n : ℕ} (u v : Fin n) : Vector Bool n :=
  Vector.ofFn fun x => decide (x = u ∨ x = v)

/-- Mark the neighbors of `u` as one side of the separator instance. -/
@[expose] def neighborMask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : Vector Bool n :=
  Vector.ofFn fun x => decide (G.Adj u x)

private theorem isVertexSeparator_iff_neighbors {V : Type*} {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (T : Finset V) :
    G.IsVertexSeparator u v T ↔ u ∉ T ∧ v ∉ T ∧
      IsSeparator G (G.neighborSet u) (G.neighborSet v) ({u, v} ∪ ↑T) := by
  constructor
  · intro h
    obtain ⟨hu, hv, h⟩ := SimpleGraph.isVertexSeparator_iff_forall_walk.mp h
    refine ⟨hu, hv, SimpleGraph.isSeparator_iff_forall_isPath.mpr ?_⟩
    intro a ha b hb p _
    have ha' : G.Adj u a := ha
    have hb' : G.Adj v b := hb
    obtain ⟨x, hx, hxT⟩ := h ((p.cons ha').concat hb'.symm)
    rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_cons] at hx
    refine ⟨x, ?_, Or.inr (Finset.mem_coe.mpr hxT)⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact (List.mem_cons.mp hx).resolve_left (fun hxu => hu (hxu ▸ hxT))
    · exact (hv (List.mem_singleton.mp hx ▸ hxT)).elim
  · rintro ⟨hu, hv, h⟩
    refine ⟨hu, hv, ?_⟩
    intro p hpPath
    have hp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
    have ht : ¬ p.tail.Nil := fun hnil => hnadj (hnil.eq ▸ p.adj_snd hp)
    obtain ⟨x, hx, hxUVT⟩ := h.exists_mem_support
      (p.adj_snd hp) (p.tail.adj_penultimate ht).symm p.tail.dropLast
    have hs := p.tail.support_dropLast_concat ht
    have hxt : x ∈ p.tail.support := by
      rw [← hs]
      exact List.mem_append_left _ hx
    have hnd := List.nodup_cons.mp ((p.cons_support_tail hp).symm ▸ hpPath.support_nodup)
    have hnEnd := List.disjoint_of_nodup_append (hs.symm ▸ hnd.2)
    refine ⟨x, ?_, ?_⟩
    · rw [← p.cons_support_tail hp]
      exact List.mem_cons_of_mem _ hxt
    · rcases hxUVT with hxUV | hxT
      · have he : x = u ∨ x = v := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hxUV
        exact (he.elim (fun hxu => hnd.1 (hxu ▸ hxt))
          (fun hxv => hnEnd hx (List.mem_singleton.mpr hxv))).elim
      · exact hxT

private theorem terminalMask_set {n : ℕ} (u v : Fin n) :
    {x | vget (terminalMask u v) x = true} = ({u, v} : Set (Fin n)) := by
  ext x
  simp [terminalMask, vget]

private theorem neighborMask_set {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : {x | vget (neighborMask G u) x = true} = G.neighborSet u := by
  ext x
  simp [neighborMask, vget, SimpleGraph.mem_neighborSet]

private theorem le_minSeparator_length_iff {n k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {u v : Fin n} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    k ≤ (minSeparator G (terminalMask u v) (neighborMask G u) (neighborMask G v)).sep.length ↔
      ∀ T : Finset (Fin n), G.IsVertexSeparator u v T → k ≤ T.card := by
  let Z := terminalMask u v
  let A := neighborMask G u
  let B := neighborMask G v
  let out := minSeparator G Z A B
  change k ≤ out.sep.length ↔ _
  refine ⟨fun hk T hT => hk.trans ?_, fun h => ?_⟩
  · apply minSeparator_length_sep_le
    simpa only [Z, A, B, terminalMask_set, neighborMask_set] using
      ((isVertexSeparator_iff_neighbors hne hnadj T).mp hT).2.2
  · have havoid (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))) : x ∉ out.sep.toFinset := by
      intro hm
      have hfalse := minSeparator_vget_eq_false_of_mem_sep (List.mem_toFinset.mp hm)
      have htrue : vget Z x = true := by
        change x ∈ {y | vget (terminalMask u v) y = true}
        rwa [terminalMask_set]
      exact Bool.noConfusion (hfalse.symm.trans htrue)
    have hsep := minSeparator_isSeparator (G := G) (Z := Z) (A := A) (B := B)
    have hT : G.IsVertexSeparator u v out.sep.toFinset :=
      (isVertexSeparator_iff_neighbors hne hnadj _).mpr
        ⟨havoid u (by simp), havoid v (by simp), by
          simpa only [Z, A, B, terminalMask_set, neighborMask_set, List.coe_toFinset] using hsep⟩
    have hn : out.sep.Nodup := minSeparator_nodup_sep G Z A B
    simpa only [List.toFinset_card_of_nodup hn] using h _ hT

/-- A graph on `Fin n` is `k`-vertex-connected exactly when `k < n` and all unordered
nonadjacent pairs have neighborhood separators of minimum size at least `k`. -/
theorem isVertexConnected_iff_forall_nonadjacent_minSeparator {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    IsVertexConnected G k ↔ k < n ∧ ∀ u v : Fin n, u < v → ¬ G.Adj u v →
      k ≤ (minSeparator G (terminalMask u v) (neighborMask G u) (neighborMask G v)).sep.length := by
  rw [SimpleGraph.isVertexConnected_iff_forall_isVertexSeparator, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, Nat.cast_lt]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h u v huv hnadj
    exact (le_minSeparator_length_iff (ne_of_lt huv) hnadj).mpr (h (ne_of_lt huv))
  · intro h u v hne T hT
    by_cases hadj : G.Adj u v
    · obtain ⟨hu, hv, hnr⟩ := SimpleGraph.isVertexSeparator_iff_not_reachable_induce.mp hT
      have hadj' : (G.induce (T : Set (Fin n))ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
      exact (hnr hadj'.reachable).elim
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact (le_minSeparator_length_iff hne hadj).mp (h u v huv hadj) T hT
    · have hadj' : ¬ G.Adj v u := fun hvu => hadj hvu.symm
      obtain ⟨hu, hv, hw⟩ := SimpleGraph.isVertexSeparator_iff_forall_walk.mp hT
      have hT' : G.IsVertexSeparator v u T := SimpleGraph.isVertexSeparator_iff_forall_walk.mpr
        ⟨hv, hu, fun p => by
          simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hw p.reverse⟩
      exact (le_minSeparator_length_iff hne.symm hadj').mp (h v u hvu hadj') T hT'

end Cslib.Algorithms.Lean.MaxFlow
