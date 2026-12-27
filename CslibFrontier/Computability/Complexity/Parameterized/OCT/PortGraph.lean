/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
import CslibFrontier.Foundations.Combinatorics.Digraph.Separator

/-!
# Extending a boundary coloring by separating ports

In Odd Cycle Transversal compression, keep a set of boundary vertices with prescribed
colors. A neighbor in the bipartite interior must flip its base color if it matches the
prescribed color, and keep it otherwise. Each surviving interior component must make a
single choice. A directed path from an active source to an active sink witnesses a conflict.

## Main definitions

* `Cslib.Complexity.OCT.portGraph` gives each boundary vertex two source ports and two
  sink ports. The arcs are independent of the choice of retained vertices and their colors.

## Main results

* `Cslib.Complexity.OCT.portGraph_isSeparator_iff` characterizes colorability of the
  surviving interior subject to the prescribed boundary colors. Edges within the boundary
  are checked separately.

## References

Adapted from SiliconRaven's
[Network.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Network.lean).
-/

public section

namespace Cslib.Complexity.OCT

variable {W H : Type*}

/-- The interior has arcs in both directions along each edge. A boundary incidence at
`v` gives an arc into `v` from the source port labeled by its base color and an arc out
to the sink port with the same label. -/
@[expose] def portGraph (edge : H → H → Prop) (cross : W → H → Prop) (base : H → Bool) :
    Digraph (H ⊕ (W × Bool) ⊕ (W × Bool)) where
  Adj
    | .inl u, .inl v => edge u v ∨ edge v u
    | .inr (.inl (w, b)), .inl v => cross w v ∧ base v = b
    | .inl v, .inr (.inr (w, b)) => cross w v ∧ base v = b
    | _, _ => False

open Cslib.ForMathlib.Digraph in
/-- At each retained vertex activate the source of its prescribed color and the sink of
the opposite color. Deleting only the interior vertices in `D` separates these ports
exactly when a proper coloring of the surviving interior respects every retained incidence.
The base coloring need only be proper on surviving interior edges. -/
theorem portGraph_isSeparator_iff {edge : H → H → Prop} {cross : W → H → Prop}
    {base : H → Bool} {K : Set W} {c : W → Bool} {D : Set H}
    (hb : ∀ u v, edge u v → u ∉ D → v ∉ D → base u ≠ base v) :
    (portGraph edge cross base).IsSeparator
      ((fun w => .inr (.inl (w, c w))) '' K)
      ((fun w => .inr (.inr (w, !c w))) '' K) (Sum.inl '' D) ↔
    ∃ t : H → Bool, (∀ u v, edge u v → u ∉ D → v ∉ D → t u ≠ t v) ∧
      ∀ w v, cross w v → w ∈ K → v ∉ D → c w ≠ t v := by
  classical
  constructor
  · intro h
    let R := ReachAvoiding (portGraph edge cross base)
      ((fun w => .inr (.inl (w, c w))) '' K) (Sum.inl '' D)
    refine ⟨fun v => if R (.inl v) then !base v else base v, ?_, ?_⟩
    · intro u v e hu hv
      have same : R (.inl u) ↔ R (.inl v) :=
        ⟨fun r => .step r (Or.inl e) (by simpa using hv),
         fun r => .step r (Or.inr e) (by simpa using hu)⟩
      by_cases b : R (.inl v) <;> simp [same, b, hb u v e hu hv]
    · intro w v e hw hv
      by_cases b : base v = c w
      · have a : R (.inr (.inl (w, c w))) := .start ⟨w, hw, rfl⟩ (by simp)
        have r : R (.inl v) := .step a ⟨e, b⟩ (by simpa using hv)
        simp [r, b]
      · have nr : ¬ R (.inl v) := fun r =>
          isSeparator_iff_not_reachAvoiding.mp h (.inr (.inr (w, !c w)))
            (.step r ⟨e, Bool.eq_not_of_ne b⟩ (by simp)) ⟨w, hw, rfl⟩
        simpa [nr] using Ne.symm b
  · rintro ⟨t, ht, hc⟩
    let side : H ⊕ (W × Bool) ⊕ (W × Bool) → Prop
      | .inl u => u ∉ D ∧ base u ≠ t u
      | .inr (.inl (w, b)) => w ∈ K ∧ c w = b
      | .inr (.inr (w, b)) => w ∈ K → c w = b
    apply Digraph.isSeparator_of_forall_adj side
    · rintro (u | (⟨w, b⟩ | p)) (v | (q | ⟨w', b'⟩)) e ih hd
      · have hv : v ∉ D := by simpa using hd
        have h₁ : base u ≠ base v := e.elim (fun f => hb u v f ih.1 hv)
          (fun f => (hb v u f hv ih.1).symm)
        have h₂ : t u ≠ t v := e.elim (fun f => ht u v f ih.1 hv)
          (fun f => (ht v u f hv ih.1).symm)
        refine ⟨hv, fun eq => ih.2 ?_⟩
        rw [Bool.eq_not_of_ne h₁, eq, Bool.eq_not_of_ne h₂]
      · exact e.elim
      · intro hw
        exact (Bool.eq_not_of_ne (hc w' u e.1 hw ih.1)).trans
          ((Bool.eq_not_of_ne ih.2).symm.trans e.2)
      · have hv : v ∉ D := by simpa using hd
        exact ⟨hv, (e.2.trans ih.2.symm).symm ▸ hc w v e.1 ih.1 hv⟩
      all_goals exact e.elim
    · rintro _ ⟨w, hw, rfl⟩ _
      exact ⟨hw, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩ _ h
      simpa using h hw

-- One surviving vertex adjacent to both prescribed colors cannot satisfy both demands.
private example :
    ¬ (portGraph (fun (_ _ : Unit) => False) (fun (_ : Bool) _ => True)
      (fun _ => false)).IsSeparator
      ((fun w => .inr (.inl (w, w))) '' Set.univ)
      ((fun w => .inr (.inr (w, !w))) '' Set.univ) (Sum.inl '' ∅) := by
  intro h
  obtain ⟨t, _, hc⟩ := (portGraph_isSeparator_iff (c := id) (fun _ _ e => e.elim)).mp h
  exact hc (t ()) () trivial trivial (by simp) rfl

end Cslib.Complexity.OCT
