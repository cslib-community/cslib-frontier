/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PortCut
public import CslibFrontier.Foundations.Combinatorics.Digraph.Torso
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Preorder.Finite

/-!
# Closest separators in a reduced OCT port graph

Keep every port and a set of interior vertices supporting a minimum separator for each
choice of active terminals. The directed torso on these vertices preserves successful
boundary choices. A closest minimum separator in this smaller graph then yields a
coloring on the original graph.

## Main definitions

* `Cslib.Complexity.OCT.Canonical` requires a minimum interior separator whose reachable
  side is inclusion-minimal among separators of no greater size.
* `Cslib.Complexity.OCT.CutCover` requires a supported minimum separator for every
  choice of active terminals, allowing ports in the separator.

## Main results

* `Cslib.Complexity.OCT.CutCover.successful_iff` transfers success in both directions.
* `Cslib.Complexity.OCT.CutCover.exists_coloring` lifts a canonical torso separator
  to a coloring after a strict improvement. It assumes a cut cover and gives no size
  bound on the cover.

## References

Adapted from SiliconRaven's
[Network.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Network.lean)
and [Torso.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Torso.lean).
-/

public section

namespace Cslib.Complexity.OCT

open Cslib.ForMathlib.Digraph

variable {W H : Type*} {inside : W → W → Prop} {G : Digraph (PortVertex W H)}
  {K : Finset W} {c : W → Bool}

/-- An interior minimum separator with an inclusion-minimal reachable side.
The comparison includes separators that delete ports. -/
structure Canonical (G : Digraph (PortVertex W H)) (K : Finset W) (c : W → Bool)
    (D : Finset H) : Prop where
  /-- The interior deletion separates the active ports. -/
  cut : G.IsSeparator (sourcePorts K c) (sinkPorts K c) (Sum.inl '' (D : Set H))
  /-- Every separator is at least this large. -/
  minimum : ∀ Y : Finset (PortVertex W H),
    G.IsSeparator (sourcePorts K c) (sinkPorts K c) Y → D.card ≤ Y.card
  /-- No separator at this cost can strictly shrink the reachable side. -/
  closest : ∀ Y : Finset (PortVertex W H), Y.card ≤ D.card →
    G.IsSeparator (sourcePorts K c) (sinkPorts K c) Y →
    (∀ v, ReachAvoiding G (sourcePorts K c) Y v →
      ReachAvoiding G (sourcePorts K c) (Sum.inl '' (D : Set H)) v) →
    ∀ v, ReachAvoiding G (sourcePorts K c) (Sum.inl '' (D : Set H)) v →
      ReachAvoiding G (sourcePorts K c) Y v

/-- Choose an inclusion-minimal reachable side. Only the interior needs to be finite,
since every separator saving a deletion at this choice is an interior separator. -/
private theorem MinimumChoice.exists_canonical [Finite H]
    (h : MinimumChoice inside G K c) (s : PortShape G) :
    ∃ D, Canonical G K c D ∧ D.card + 1 = K.card := by
  classical
  let := Fintype.ofFinite H
  let cuts := {Y : Finset (PortVertex W H) |
    G.IsSeparator (sourcePorts K c) (sinkPorts K c) Y ∧ Y.card < K.card}
  have fin : cuts.Finite := by
    refine (Set.finite_range (fun D : Finset H => D.map
      (Function.Embedding.inl (β := (W × Bool) ⊕ (W × Bool))))).subset ?_
    intro Y hy
    exact ⟨Y.toLeft, (h.tight_interior s hy.1 hy.2).2.symm⟩
  let side (Y : Finset (PortVertex W H)) := {v | ReachAvoiding G (sourcePorts K c) Y v}
  obtain ⟨Y, hy⟩ := fin.exists_minimalFor side cuts h.success.2
  obtain ⟨ht, he⟩ := h.tight_interior s hy.1.1 hy.1.2
  have cut := hy.1.1
  rw [he, Finset.card_map] at ht
  rw [he, Finset.coe_map] at cut
  refine ⟨Y.toLeft, ⟨cut, ?_, ?_⟩, ht⟩
  · intro Z hz
    have := h.cut_bound hz
    omega
  · intro Z hb hz sub
    have eq : (Y : Set (PortVertex W H)) = Sum.inl '' (Y.toLeft : Set H) :=
      (congrArg (fun X : Finset (PortVertex W H) => (X : Set (PortVertex W H))) he).trans
        (Finset.coe_map ..)
    have back := hy.2 (show Z ∈ cuts from ⟨hz, by omega⟩)
    simp only [side, eq] at back
    exact fun v hv => back (fun {u} hu => sub u hu) hv

/-- Retain the indicated interior vertices and all ports. -/
@[expose] def portEmbedding (Z : Finset H) : PortVertex W ↥Z ↪ PortVertex W H :=
  (Function.Embedding.subtype _).sumMap (Function.Embedding.refl _)

variable {Z : Finset H}

/-- In the torso no segment can enter a source port or leave a sink port. -/
theorem PortShape.torso (s : PortShape G) (Z : Finset H) :
    PortShape (Cslib.ForMathlib.Digraph.torso G (portEmbedding Z)) := by
  constructor
  · intro u p hp
    have seg : Segment G (portEmbedding Z) (portEmbedding Z u) (.inr (.inl p)) := hp.2
    cases seg with
    | direct e => exact s.source _ p e
    | step _ _ e => exact s.source _ p e
  · intro p v hp
    have hn {x} (seg : Segment G (portEmbedding Z) (.inr (.inr p)) x) : False := by
      induction seg with
      | direct e => exact s.sink p _ e
      | step _ _ _ ih => exact ih
    exact hn hp.2

/-- Each terminal choice has a minimum separator supported on the retained vertices. -/
@[expose] def CutCover (G : Digraph (PortVertex W H)) (Z : Finset H) : Prop :=
  ∀ K c, ∃ Y : Finset (PortVertex W ↥Z),
    G.IsSeparator (sourcePorts K c) (sinkPorts K c) (Y.map (portEmbedding Z)) ∧
      ∀ X : Finset (PortVertex W H),
        G.IsSeparator (sourcePorts K c) (sinkPorts K c) X → Y.card ≤ X.card

private theorem transfer_cut (Y : Finset (PortVertex W ↥Z)) :
    (torso G (portEmbedding Z)).IsSeparator (sourcePorts K c) (sinkPorts K c) Y ↔
    G.IsSeparator (sourcePorts K c) (sinkPorts K c) (Y.map (portEmbedding Z)) := by
  let e := portEmbedding (W := W) Z
  have hs : sourcePorts K c ⊆ Set.range e := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨.inr (.inl (w, c w)), rfl⟩
  have ht : sinkPorts K c ⊆ Set.range e := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨.inr (.inr (w, !c w)), rfl⟩
  have es : e ⁻¹' (sourcePorts K c) = sourcePorts K c := by
    ext v
    cases v <;> simp [sourcePorts, e, portEmbedding]
  have et : e ⁻¹' (sinkPorts K c) = sinkPorts K c := by
    ext v
    cases v <;> simp [sinkPorts, e, portEmbedding]
  rw [Finset.coe_map]
  simpa only [es, et] using isSeparator_torso_iff (G := G) (D := (Y : Set _)) hs ht

/-- Success in the torso is equivalent to success with all interior vertices present. -/
theorem CutCover.successful_iff (h : CutCover G Z) :
    Successful inside (torso G (portEmbedding Z)) K c ↔ Successful inside G K c := by
  constructor
  · rintro ⟨hi, Y, hy, hb⟩
    exact ⟨hi, Y.map (portEmbedding Z), (transfer_cut Y).mp hy, by simpa using hb⟩
  · rintro ⟨hi, X, hx, hb⟩
    obtain ⟨Y, hy, least⟩ := h K c
    exact ⟨hi, Y, (transfer_cut Y).mpr hy, (least X hx).trans_lt hb⟩

/-- Given a cut cover, an improving boundary choice yields a closest torso separator.
Deleting its image in the original interior admits a compatible coloring. -/
theorem CutCover.exists_coloring {edge : H → H → Prop} {cross : W → H → Prop}
    {base : H → Bool} (h : CutCover (portGraph edge cross base) Z)
    (hb : ∀ u v, edge u v → base u ≠ base v)
    (ok : ∃ K c, Successful inside (portGraph edge cross base) K c) :
    ∃ (K : Finset W) (c : W → Bool) (D : Finset ↥Z),
      MinimumChoice inside (torso (portGraph edge cross base) (portEmbedding Z)) K c ∧
      Canonical (torso (portGraph edge cross base) (portEmbedding Z)) K c D ∧
      D.card + 1 = K.card ∧
      ∃ t : H → Bool, (∀ u v, edge u v → u ∉ D.map (Function.Embedding.subtype _) →
        v ∉ D.map (Function.Embedding.subtype _) → t u ≠ t v) ∧
        ∀ w v, cross w v → w ∈ K → v ∉ D.map (Function.Embedding.subtype _) → c w ≠ t v := by
  obtain ⟨K, c, m⟩ := exists_minimumChoice ok
  have mt : MinimumChoice inside (torso (portGraph edge cross base) (portEmbedding Z)) K c :=
    ⟨h.successful_iff.mpr m.success, fun L d a => m.least L d (h.successful_iff.mp a)⟩
  obtain ⟨D, can, hd⟩ := mt.exists_canonical ((portShape_portGraph ..).torso Z)
  refine ⟨K, c, D, mt, can, hd, ?_⟩
  let L := D.map (Function.Embedding.subtype _)
  apply (portGraph_isSeparator_iff (K := (K : Set W)) (D := (L : Set H))
    (c := c) (edge := edge) (cross := cross) (base := base) (fun u v e _ _ => hb u v e)).mp
  have eq : (D.map .inl).map (portEmbedding (W := W) Z) = L.map .inl := by
    simp only [L, Finset.map_map]
    rfl
  have sep := (transfer_cut (G := portGraph edge cross base) (K := K) (c := c)
    (D.map (Function.Embedding.inl (β := (W × Bool) ⊕ (W × Bool))))).mp
      (by
        rw [Finset.coe_map]
        exact can.cut)
  rw [eq, Finset.coe_map] at sep
  exact sep

end Cslib.Complexity.OCT
