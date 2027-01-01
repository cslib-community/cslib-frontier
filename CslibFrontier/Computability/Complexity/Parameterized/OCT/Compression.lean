/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PortCut

/-!
# Deletion masks for Odd Cycle Transversal compression

A proposed compression marks deletions and assigns colors on both sides of a boundary.
Each marked occurrence in either list costs one unit. When each vertex occurs exactly
once, retaining a boundary vertex frees one unit for an interior deletion.

## Main definitions

* `Cslib.Complexity.OCT.Instance` records the vertex lists, edge relations and initial
  coloring of the interior.
* `Cslib.Complexity.OCT.Iterative.Good` checks the shared budget and the coloring on
  surviving edges, including edges within the boundary.

## Main results

* `Cslib.Complexity.OCT.Network.solves_iff_successful` relates compression by one vertex
  to a successful choice of ports when the lists enumerate both parts exactly once.
* `Cslib.Complexity.OCT.Network.restricted` recovers masks with all interior deletions
  confined to a prescribed region.

## References

Adapted from SiliconRaven's
[Compression.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/Compression.lean),
[Iterative.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Iterative.lean)
and [Network.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Network.lean).
-/

public section

namespace Cslib.Complexity.OCT

variable {W H : Type*}

/-- Every edge whose endpoints survive has opposite endpoint colors. -/
@[expose] def ProperOff {V : Type*} (edge : V → V → Prop) (del color : V → Bool) : Prop :=
  ∀ u v, edge u v → del u = false → del v = false → color u ≠ color v

/-- A boundary and a bipartite remainder, with edges between the two parts. -/
structure Instance (W H : Type*) where
  /-- Boundary enumeration used to charge deletions. -/
  w : List W
  /-- Interior enumeration used to charge deletions. -/
  h : List H
  /-- Edges within the boundary. -/
  inside : W → W → Prop
  /-- Edges within the interior. -/
  outside : H → H → Prop
  /-- Edges joining boundary vertices to interior vertices. -/
  cross : W → H → Prop
  /-- Initial two-coloring of the interior. -/
  base : H → Bool
  /-- Every interior edge has distinct endpoint colors. -/
  bipartite : ∀ u v, outside u v → base u ≠ base v

namespace Iterative

/-- A proposed deletion mask and coloring on each side of the compression boundary. -/
structure Assignment (W H : Type*) where
  /-- The boundary vertices marked for deletion. -/
  deleteBoundary : W → Bool
  /-- Colors of boundary vertices, unconstrained at deleted positions. -/
  colorBoundary : W → Bool
  /-- The interior vertices marked for deletion. -/
  deleteInterior : H → Bool
  /-- Colors of interior vertices, unconstrained at deleted positions. -/
  colorInterior : H → Bool

/-- A feasible assignment respects the shared deletion budget and every surviving edge. -/
@[expose] def Good (G : Instance W H) (k : ℕ) (a : Assignment W H) : Prop :=
  G.w.countP a.deleteBoundary + G.h.countP a.deleteInterior ≤ k ∧
    ProperOff G.inside a.deleteBoundary a.colorBoundary ∧
    ProperOff G.outside a.deleteInterior a.colorInterior ∧
    ∀ u v, G.cross u v → a.deleteBoundary u = false → a.deleteInterior v = false →
      a.colorBoundary u ≠ a.colorInterior v

end Iterative

/-- Some deletion and coloring meet the shared budget and all edge constraints. -/
@[expose] def Solves (G : Instance W H) (k : ℕ) : Prop :=
  ∃ a, Iterative.Good G k a

-- Repeated labels are charged twice and missing labels are free.
private example :
    let G : Instance Bool Empty :=
      ⟨[true, true], [], fun _ _ => False, fun _ _ => False, fun _ _ => False,
        fun _ => false, fun _ _ h => h.elim⟩
    let a : Iterative.Assignment Bool Empty := ⟨fun _ => true, id, fun _ => false, fun _ => false⟩
    ¬ Iterative.Good G 1 a ∧ Iterative.Good G 2 a := by
  simp [Iterative.Good, ProperOff]

namespace Network

variable [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]

/-- Both lists enumerate their vertex types exactly once. -/
structure Enumerates (G : Instance W H) : Prop where
  /-- No boundary vertex is repeated. -/
  wnodup : G.w.Nodup
  /-- No interior vertex is repeated. -/
  hnodup : G.h.Nodup
  /-- Every boundary vertex occurs. -/
  wtotal : G.w.toFinset = Finset.univ
  /-- Every interior vertex occurs. -/
  htotal : G.h.toFinset = Finset.univ

private theorem budget (G : Instance W H) (hg : Enumerates G) (d : W → Bool) (x : H → Bool) :
    G.w.countP d + G.h.countP x =
      Fintype.card W - (Finset.univ.filter (fun w => d w = false)).card +
        (Finset.univ.filter (fun v => x v = true)).card := by
  have hw := hg.wnodup.card_eq_countP (P := fun w => d w = true)
  have hh := hg.hnodup.card_eq_countP (P := fun v => x v = true)
  have eq : Finset.univ.filter (fun w => d w = true) =
      Finset.univ \ Finset.univ.filter (fun w => d w = false) := by ext; simp
  rw [hg.wtotal, eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hw
  rw [hg.htotal] at hh
  simpa using congrArg₂ Nat.add hw.symm hh.symm

omit [Fintype H] [DecidableEq W] [DecidableEq H] in
/-- Recover a feasible assignment whose interior deletions all lie in the given region.
For this direction the lists may omit vertices, since omissions can only lower the cost. -/
theorem restricted (G : Instance W H) (nw : G.w.Nodup) (nh : G.h.Nodup) {k : ℕ} {K : Finset W}
    {c : W → Bool} {D J : Finset H} {t : H → Bool}
    (hi : ∀ u v, G.inside u v → u ∈ K → v ∈ K → c u ≠ c v)
    (ho : ∀ u v, G.outside u v → u ∉ D → v ∉ D → t u ≠ t v)
    (hc : ∀ w v, G.cross w v → w ∈ K → v ∉ D → c w ≠ t v)
    (hb : Fintype.card W - K.card + D.card ≤ k) (sub : D ⊆ J) :
    ∃ a, Iterative.Good G k a ∧ ∀ v, v ∉ J → a.deleteInterior v = false := by
  classical
  let d := fun w => decide (w ∉ K)
  let x := fun v => decide (v ∈ D)
  refine ⟨⟨d, c, x, t⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [d, x]
    refine (Nat.add_le_add ?_ ?_).trans hb
    · rw [← nw.card_eq_countP (P := fun w => w ∉ K), ← Finset.card_univ,
        ← Finset.card_sdiff_of_subset (Finset.subset_univ K)]
      exact Finset.card_le_card fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
    · rw [← nh.card_eq_countP (P := fun v => v ∈ D)]
      exact Finset.card_le_card fun _ hv => (Finset.mem_filter.mp hv).2
  · simpa [ProperOff, d] using hi
  · simpa [ProperOff, x] using ho
  · simpa [d, x] using hc
  · exact fun v hv => decide_eq_false (mt (@sub v) hv)

/-- A boundary of size one more than the budget admits compression exactly when
some choice of retained vertices and their colors gives a strictly smaller separator. -/
theorem solves_iff_successful (G : Instance W H) (hg : Enumerates G) {k : ℕ}
    (hm : Fintype.card W = k + 1) :
    Solves G k ↔ ∃ K c, Successful G.inside (portGraph G.outside G.cross G.base) K c := by
  rw [exists_successful_iff G.bipartite]
  constructor
  · rintro ⟨⟨d, c, x, t⟩, hb, hi, ho, hc⟩
    dsimp only at hb hi ho hc
    rw [budget G hg] at hb
    refine ⟨Finset.univ.filter (fun w => d w = false), c,
      Finset.univ.filter (fun v => x v = true), t, by omega, ?_, ?_, ?_⟩
    · simpa [ProperOff] using hi
    · simpa [ProperOff] using ho
    · simpa using hc
  · rintro ⟨K, c, D, t, small, hi, ho, hc⟩
    have := Finset.card_le_univ K
    obtain ⟨a, ha, _⟩ :=
      restricted G hg.wnodup hg.hnodup (k := k) hi ho hc (by omega) (J := D) le_rfl
    exact ⟨a, ha⟩

end Network

end Cslib.Complexity.OCT
