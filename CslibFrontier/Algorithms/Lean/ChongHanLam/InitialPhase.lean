/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Phase

/-!
# Chong–Han–Lam threads: the initial lists as a phase

The lists before the first phase store the `k` lightest edges at each vertex
([ChongHanLam2001], §4, Phase 0). One phase on the lists that store every edge gives
their entries, groups and thresholds, so a program can build them with the code of a
phase. The live vertices are not compared: after the phase they are the vertices with an
edge.

## Main results

* `Cslib.Algorithms.ChongHanLam.step_initial`: one phase on the lists that store every
  edge gives the entries, groups and thresholds of the initial lists of length `k`.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §4 and §5.4.
-/

public section

namespace Cslib.Algorithms.ChongHanLam

open Cslib.Multigraph Finset

variable {V E W : Type*} [LinearOrder W]

section InitialPhase

variable {ends : E → Sym2 V} {w : E → W} {S : Finset E} {K k m : ℕ}

private theorem merged_all : merged ends (initial ends w S K) ∅ = ∅ := by
  rw [merged_empty, group_initial]

section

variable (hK : ∀ x e, #(lighterAt ends w S x e) < K)
include hK

private theorem mem_mergedList_all {u : V} {d : E × V} :
    d ∈ mergedList ends (initial ends w S K) ∅ u ↔ d.1 ∈ S ∧ d.2 ∈ ends d.1 ∧ u = d.2 := by
  obtain ⟨e, x⟩ := d
  rw [mem_mergedList, merged_all, joins_empty_iff, mem_darts_initial_of_lt (hK _ _)]
  exact and_assoc

private theorem mergedThreshold_all (u : V) :
    mergedThreshold ends (initial ends w S K) ∅ u = ⊤ := by
  classical
  exact (Finset.inf_eq_top_iff _ _).2 fun d _ => threshold_initial_eq_top (hK d.2)

-- A list of the lists storing every edge has at most as many entries as there are edges.
private theorem card_mergedList_initial_le (u : V) :
    #(mergedList ends (initial ends w S K) ∅ u) ≤ #S :=
  Finset.card_le_card_of_injOn Prod.fst (fun _ hd => ((mem_mergedList_all hK).1 hd).1)
    fun _ ha _ hb hab => Prod.ext hab
      (((mem_mergedList_all hK).1 ha).2.2.symm.trans ((mem_mergedList_all hK).1 hb).2.2)

variable (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) (hpar : Set.InjOn ends S)
include hloop hpar

private theorem mem_cleanedList_all {u : V} {d : E × V} :
    d ∈ cleanedList ends w (initial ends w S K) ∅ m u ↔
      d.1 ∈ S ∧ d.2 ∈ ends d.1 ∧ u = d.2 := by
  rw [mem_cleanedList, mem_mergedList_all hK]
  refine and_iff_left_of_imp fun hd => ?_
  obtain ⟨e, x⟩ := d
  rintro ⟨y, hends, -, -, hcase⟩
  rw [merged_all] at hcase
  simp only [joins_empty_iff] at hcase
  rcases hcase with hj | ⟨e', x', y', hx', -, hends', hj, hj', hlt⟩
  · exact hloop e hd.1 (by rw [hends]; exact Sym2.mk_isDiag_iff.2 hj)
  · obtain rfl : e' = e := hpar (Finset.mem_coe.2 ((mem_darts_initial_of_lt (hK _ _)).1 hx').1)
      (Finset.mem_coe.2 hd.1) (by rw [hends', hends, ← hj, ← hj'])
    exact lt_irrefl _ hlt

open scoped Classical in
private theorem card_lighter_all (e : E) (x : V) :
    #{d' ∈ cleanedList ends w (initial ends w S K) ∅ m x | w d'.1 < w e} =
      #(lighterAt ends w S x e) := by
  refine Finset.card_bij (fun d' _ => d'.1) (fun d' hd' => ?_) (fun a ha b hb hab => ?_)
    fun f hf => ?_
  · obtain ⟨hc, hlt⟩ := Finset.mem_filter.1 hd'
    obtain ⟨hS, hmem, hx⟩ := (mem_cleanedList_all hK hloop hpar).1 hc
    exact mem_lighterAt.2 ⟨hS, hx ▸ hmem, hlt⟩
  · have ha' := ((mem_cleanedList_all hK hloop hpar).1 (Finset.mem_filter.1 ha).1).2.2
    have hb' := ((mem_cleanedList_all hK hloop hpar).1 (Finset.mem_filter.1 hb).1).2.2
    exact Prod.ext hab (ha'.symm.trans hb')
  · obtain ⟨hS, hmem, hlt⟩ := mem_lighterAt.1 hf
    exact ⟨(f, x), Finset.mem_filter.2
      ⟨(mem_cleanedList_all hK hloop hpar).2 ⟨hS, hmem, rfl⟩, hlt⟩, rfl⟩

private theorem mem_truncatedList_all {u : V} {d : E × V} :
    d ∈ truncatedList ends w (initial ends w S K) ∅ m k u ↔
      d.1 ∈ S ∧ d.2 ∈ ends d.1 ∧ u = d.2 ∧ #(lighterAt ends w S u d.1) < k := by
  rw [mem_truncatedList, mem_cleanedList_all hK hloop hpar, card_lighter_all hK hloop hpar]
  simp only [and_assoc]

private theorem newThreshold_all (u : V) :
    newThreshold ends w (initial ends w S K) ∅ m k u = (initial ends w S k).threshold u := by
  classical
  unfold newThreshold
  rw [mergedThreshold_all hK, top_inf_eq, threshold_initial]
  refine le_antisymm (Finset.le_inf fun f hf => ?_) (Finset.le_inf fun d hd => ?_)
  · obtain ⟨hS, hmem, hk⟩ := Finset.mem_filter.1 hf
    exact Finset.inf_le (f := fun d : E × V => (w d.1 : WithTop W)) (b := (f, u))
      (mem_cleanedList_sdiff.2 ⟨(mem_cleanedList_all hK hloop hpar).2 ⟨hS, hmem, rfl⟩,
        fun ht => absurd ((mem_truncatedList_all hK hloop hpar).1 ht).2.2.2 (not_lt.2 hk)⟩)
  · obtain ⟨hc, ht⟩ := mem_cleanedList_sdiff.1 hd
    obtain ⟨hS, hmem, hu⟩ := (mem_cleanedList_all hK hloop hpar).1 hc
    exact Finset.inf_le (Finset.mem_filter.2 ⟨hS, hu ▸ hmem, not_lt.1 fun hlt =>
      ht ((mem_truncatedList_all hK hloop hpar).2 ⟨hS, hmem, hu, hlt⟩)⟩)

end

/-- **The initial lists as a phase.** Start from the lists that store every edge at both
its ends, with no thresholds. A phase that receives no forest edges, has a length test of
at least the number of edges, and cuts the lists to `k` entries gives the entries, the
groups and the thresholds of the initial lists of length `k`, on a graph without loops and
parallel edges. -/
theorem step_initial (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) (hpar : Set.InjOn ends S)
    (hK : ∀ x e, #(lighterAt ends w S x e) < K) (hm : #S ≤ m) :
    (step ends w (initial ends w S K) ∅ m k).darts = (initial ends w S k).darts ∧
      (step ends w (initial ends w S K) ∅ m k).group = ∅ ∧
      (step ends w (initial ends w S K) ∅ m k).threshold =
        (initial ends w S k).threshold := by
  classical
  refine ⟨Finset.ext fun d => ?_, merged_all, funext fun u => newThreshold_all hK hloop hpar u⟩
  obtain ⟨e, x⟩ := d
  rw [mem_darts_step, mem_darts_initial_of_lt (hK _ _), mem_darts_initial,
    mem_truncatedList_all hK hloop hpar, newThreshold_all hK hloop hpar, threshold_initial]
  constructor
  · rintro ⟨⟨hS, hmem⟩, -, ⟨-, -, -, hk⟩, -⟩
    exact ⟨hS, hmem, hk⟩
  · rintro ⟨hS, hmem, hk⟩
    refine ⟨⟨hS, hmem⟩, ⟨⟨(card_mergedList_initial_le hK x).trans hm,
        fun d _ hI => absurd hI (Set.notMem_empty _)⟩,
      (e, x), (mem_cleanedList_all hK hloop hpar).2 ⟨hS, hmem, rfl⟩, ?_⟩,
      ⟨hS, hmem, rfl, hk⟩, ?_⟩
    · rw [mergedThreshold_all hK]
      exact WithTop.coe_lt_top _
    · rw [Finset.lt_inf_iff (WithTop.coe_lt_top _)]
      intro f hf
      obtain ⟨-, -, hfk⟩ := Finset.mem_filter.1 hf
      refine WithTop.coe_lt_coe.2 (lt_of_not_ge fun hle => ?_)
      refine absurd (hfk.trans (Finset.card_le_card fun g hg => ?_)) (not_le.2 hk)
      rw [mem_lighterAt] at hg ⊢
      exact ⟨hg.1, hg.2.1, hg.2.2.trans_le hle⟩

end InitialPhase

end Cslib.Algorithms.ChongHanLam
