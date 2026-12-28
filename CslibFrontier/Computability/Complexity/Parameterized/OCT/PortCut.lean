/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PortGraph
public import Mathlib.Data.Finset.Sum
import CslibFrontier.Foundations.Combinatorics.Digraph.Separator
import Mathlib.Order.Minimal

/-!
# Deletable ports in Odd Cycle Transversal compression

Keeping a boundary vertex saves one deletion. A strictly smaller separator therefore
improves the solution that deletes the entire boundary. Allowing the separator to delete
ports as well as interior vertices makes no difference to the existence of an improvement.

## Main definitions

* `Cslib.Complexity.OCT.Successful` requires a proper coloring of the retained boundary and
  a separator smaller than that boundary.
* `Cslib.Complexity.OCT.MinimumChoice` minimizes the number of retained vertices among
  successful choices, allowing the coloring to change.

## Main results

* `Cslib.Complexity.OCT.MinimumChoice.tight_interior` shows that every such small separator
  for a minimum choice consists of interior vertices and saves exactly one deletion.
* `Cslib.Complexity.OCT.exists_successful_iff` characterizes an improvement by a coloring
  after fewer interior deletions than retained boundary vertices.

## References

Adapted from SiliconRaven's
[Network.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Network.lean).
-/

public section

namespace Cslib.Complexity.OCT

/-- Interior vertices, followed by source and sink copies of the two labels at each
boundary vertex. -/
abbrev PortVertex (W H : Type*) := H ⊕ (W × Bool) ⊕ (W × Bool)

variable {W H : Type*}

/-- Source ports with the prescribed label at each retained vertex. -/
@[expose] def sourcePorts (K : Finset W) (c : W → Bool) : Set (PortVertex W H) :=
  (fun w => .inr (.inl (w, c w))) '' (K : Set W)

/-- Sink ports with the opposite label at each retained vertex. -/
@[expose] def sinkPorts (K : Finset W) (c : W → Bool) : Set (PortVertex W H) :=
  (fun w => .inr (.inr (w, !c w))) '' (K : Set W)

/-- Source ports have no incoming arcs and sink ports have no outgoing arcs.
Direct arcs from sources to sinks are permitted. -/
structure PortShape (G : Digraph (PortVertex W H)) : Prop where
  /-- No arc enters a source port. -/
  source : ∀ u p, ¬ G.Adj u (.inr (.inl p))
  /-- No arc leaves a sink port. -/
  sink : ∀ p v, ¬ G.Adj (.inr (.inr p)) v

theorem portShape_portGraph (edge : H → H → Prop) (cross : W → H → Prop) (base : H → Bool) :
    PortShape (portGraph edge cross base) := by
  constructor
  · rintro (u | (p | p)) q <;> simp [portGraph]
  · rintro q (u | (p | p)) <;> simp [portGraph]

/-- A proper retained boundary coloring and a strict saving, counting every deleted port. -/
@[expose] def Successful (inside : W → W → Prop) (G : Digraph (PortVertex W H))
    (K : Finset W) (c : W → Bool) : Prop :=
  (∀ u v, inside u v → u ∈ K → v ∈ K → c u ≠ c v) ∧
    ∃ X : Finset (PortVertex W H), G.IsSeparator (sourcePorts K c) (sinkPorts K c) X ∧
      X.card < K.card

/-- A successful choice with the fewest retained boundary vertices. -/
structure MinimumChoice (inside : W → W → Prop) (G : Digraph (PortVertex W H))
    (K : Finset W) (c : W → Bool) : Prop where
  /-- The choice admits a strict saving. -/
  success : Successful inside G K c
  /-- Compare with every retained set and every coloring. -/
  least : ∀ L d, Successful inside G L d → K.card ≤ L.card

variable {inside : W → W → Prop} {G : Digraph (PortVertex W H)} {K : Finset W}
  {c : W → Bool} {X : Finset (PortVertex W H)}

theorem exists_minimumChoice (h : ∃ K c, Successful inside G K c) :
    ∃ K c, MinimumChoice inside G K c := by
  obtain ⟨K, hK⟩ := exists_minimalFor_of_wellFoundedLT
    (fun L => ∃ d, Successful inside G L d) Finset.card h
  obtain ⟨c, hc⟩ := hK.1
  exact ⟨K, c, hc, fun _ d hd => hK.le ⟨d, hd⟩⟩

private theorem restrict_ports (cut : G.IsSeparator (sourcePorts K c) (sinkPorts K c) X)
    {L : Finset W} (sub : L ⊆ K) :
    G.IsSeparator (sourcePorts L c) (sinkPorts L c) X :=
  fun _ ha _ hb => cut (Set.image_mono (Finset.coe_subset.mpr sub) ha)
    (Set.image_mono (Finset.coe_subset.mpr sub) hb)

/-- If a separator saved two deletions, dropping any retained vertex would still save one. -/
theorem MinimumChoice.cut_bound (h : MinimumChoice inside G K c)
    (cut : G.IsSeparator (sourcePorts K c) (sinkPorts K c) X) : K.card ≤ X.card + 1 := by
  classical
  by_contra! bad
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  have := Finset.card_erase_add_one hw
  have lower := h.least (K.erase w) c
    ⟨fun u v e hu hv => h.success.1 u v e (Finset.mem_of_mem_erase hu)
      (Finset.mem_of_mem_erase hv), X, restrict_ports cut (Finset.erase_subset _ _), by omega⟩
  omega

open Cslib.ForMathlib.Digraph in
-- An inactive port can neither start nor end a witness against separation.
private theorem erase_inactive [DecidableEq (PortVertex W H)]
    (cut : G.IsSeparator (sourcePorts K c) (sinkPorts K c) X) (s : PortShape G)
    (p : (W × Bool) ⊕ (W × Bool)) (hs : Sum.inr p ∉ sourcePorts (H := H) K c)
    (ht : Sum.inr p ∉ sinkPorts (H := H) K c) :
    G.IsSeparator (sourcePorts K c) (sinkPorts K c) (X.erase (.inr p)) := by
  let R := ReachAvoiding G (sourcePorts K c) X
  refine Digraph.isSeparator_of_forall_adj (fun v => R v ∨ (v = .inr p ∧ ∀ z, ¬ G.Adj v z)) ?_ ?_ ?_
  · rintro u v e (hu | ⟨_, hn⟩) hv
    · by_cases eq : v = .inr p
      · subst v
        cases p with
        | inl p => exact (s.source u p e).elim
        | inr p => exact .inr ⟨rfl, s.sink p⟩
      exact .inl (.step hu e fun hx => hv (Finset.mem_erase.mpr ⟨eq, hx⟩))
    · exact (hn _ e).elim
  · intro a ha hd
    exact .inl (.start ha fun hx => hd (Finset.mem_erase.mpr ⟨fun he => hs (he ▸ ha), hx⟩))
  · rintro b hb _ (hr | ⟨rfl, _⟩)
    · exact isSeparator_iff_not_reachAvoiding.mp cut b hr hb
    · exact ht hb

/-- A small separator at a minimum choice saves exactly one deletion and contains no ports. -/
theorem MinimumChoice.tight_interior (h : MinimumChoice inside G K c) (s : PortShape G)
    (cut : G.IsSeparator (sourcePorts K c) (sinkPorts K c) X) (small : X.card < K.card) :
    X.card + 1 = K.card ∧ X = X.toLeft.map .inl := by
  classical
  have lower := h.cut_bound cut
  refine ⟨by omega, ?_⟩
  have noport (p : (W × Bool) ⊕ (W × Bool)) : Sum.inr p ∉ X := by
    intro hp
    let w := Sum.elim Prod.fst Prod.fst p
    let L := K.erase w
    have sub : L ⊆ K := Finset.erase_subset _ _
    have hs : Sum.inr p ∉ sourcePorts (H := H) L c := by
      rcases p with ⟨u, b⟩ | ⟨u, b⟩ <;> simp [sourcePorts, L, w]
    have ht : Sum.inr p ∉ sinkPorts (H := H) L c := by
      rcases p with ⟨u, b⟩ | ⟨u, b⟩ <;> simp [sinkPorts, L, w]
    have erased := erase_inactive (restrict_ports cut sub) s p hs ht
    have hc := Finset.card_erase_add_one hp
    by_cases hw : w ∈ K
    · have hl : L.card + 1 = K.card := Finset.card_erase_add_one hw
      have hh := h.least L c
        ⟨fun u v e hu hv => h.success.1 u v e (sub hu) (sub hv), _, erased, by omega⟩
      omega
    · have hl : L = K := Finset.erase_eq_of_notMem hw
      rw [hl] at erased
      have hh := h.cut_bound erased
      omega
  ext v
  cases v <;> simp [noport]

/-- Allowing deletions at ports preserves the existence of a strict improvement over
deleting the entire boundary. The right side counts only interior deletions. -/
theorem exists_successful_iff {edge : H → H → Prop} {cross : W → H → Prop}
    {base : H → Bool} (hb : ∀ u v, edge u v → base u ≠ base v) :
    (∃ K c, Successful inside (portGraph edge cross base) K c) ↔
      ∃ (K : Finset W) (c : W → Bool) (D : Finset H) (t : H → Bool), D.card < K.card ∧
        (∀ u v, inside u v → u ∈ K → v ∈ K → c u ≠ c v) ∧
        (∀ u v, edge u v → u ∉ D → v ∉ D → t u ≠ t v) ∧
        ∀ w v, cross w v → w ∈ K → v ∉ D → c w ≠ t v := by
  have ext (K : Finset W) (c : W → Bool) (D : Finset H) :=
    portGraph_isSeparator_iff (K := (K : Set W)) (D := (D : Set H)) (c := c)
      (cross := cross) (base := base) (edge := edge) (fun u v e _ _ => hb u v e)
  constructor
  · intro h
    obtain ⟨K, c, m⟩ := exists_minimumChoice h
    obtain ⟨X, cut, small⟩ := m.success.2
    obtain ⟨_, eq⟩ := m.tight_interior (portShape_portGraph ..) cut small
    rw [eq, Finset.coe_map] at cut
    obtain ⟨t, ht, hc⟩ := (ext K c X.toLeft).mp cut
    exact ⟨K, c, X.toLeft, t, (Finset.card_toLeft_le.trans_lt small), m.success.1, ht, hc⟩
  · rintro ⟨K, c, D, t, small, hi, ht, hc⟩
    refine ⟨K, c, hi, D.map .inl, ?_, by simpa using small⟩
    rw [Finset.coe_map]
    exact (ext K c D).mpr ⟨t, ht, hc⟩

-- One isolated boundary vertex already permits a saving, even with an empty interior.
private example : ∃ K c, Successful (fun (_ _ : Unit) => False)
    (portGraph (fun (_ _ : Empty) => False) (fun _ _ => False) (fun _ => false)) K c := by
  apply (exists_successful_iff (fun _ _ e => e.elim)).mpr
  exact ⟨{()}, fun _ => false, ∅, fun _ => false, by simp, fun _ _ e => e.elim,
    fun _ _ e => e.elim, fun _ _ e => e.elim⟩

end Cslib.Complexity.OCT
