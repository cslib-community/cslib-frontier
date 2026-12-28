/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/Digraph/Torso.lean`)

public import CslibFrontier.Foundations.Combinatorics.Digraph.Separator

/-!
# Directed torsos

Retain the vertices in the range of an embedding. Replace each nonempty directed walk
between distinct retained vertices with a single arc if all its internal vertices were
omitted. This preserves separation when the terminals and deleted vertices are retained.

## Main definitions

* `Cslib.ForMathlib.Digraph.Segment` describes a nonempty walk with omitted internal vertices.
* `Cslib.ForMathlib.Digraph.torso` forms the loopless digraph of these shortcuts.

## Main results

* `Cslib.ForMathlib.Digraph.reachAvoiding_torso_iff` transfers reachability from retained
  sources after deleting retained vertices.
* `Cslib.ForMathlib.Digraph.isSeparator_torso_iff` transfers separators in both directions.

## References

Adapted from SiliconRaven's
[OCT/Torso.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Torso.lean).
-/

public section

namespace Cslib.ForMathlib.Digraph

variable {V A : Type*}

/-- A nonempty directed walk whose strictly internal vertices lie outside the range of `e`.
The endpoints may be arbitrary, including equal. -/
inductive Segment (G : Digraph V) (e : A ↪ V) (u : V) : V → Prop
  | direct {v : V} : G.Adj u v → Segment G e u v
  | step {v w : V} : Segment G e u v → v ∉ Set.range e → G.Adj v w → Segment G e u w

/-- The directed torso on the vertices retained by `e` has an arc for each pair of distinct
vertices joined by a segment in `G`. -/
@[expose] def torso (G : Digraph V) (e : A ↪ V) : Digraph A :=
  ⟨fun u v => u ≠ v ∧ Segment G e (e u) (e v)⟩

variable {G : Digraph V} {e : A ↪ V} {S T : Set V} {D : Set A}

private theorem Segment.expand {u v : V} (s : Segment G e u v)
    (h : ReachAvoiding G S (e '' D) u) (hv : v ∉ e '' D) :
    ReachAvoiding G S (e '' D) v := by
  induction s with
  | direct edge => exact .step h edge hv
  | step _ hn edge ih =>
    exact .step (ih fun hm => hn (Set.image_subset_range _ _ hm)) edge hv

/-- From retained sources, reachability of any retained vertex is unchanged by taking
the torso, even after deleting any set of retained vertices. -/
theorem reachAvoiding_torso_iff (hs : S ⊆ Set.range e) (v : A) :
    ReachAvoiding (torso G e) (e ⁻¹' S) D v ↔ ReachAvoiding G S (e '' D) (e v) := by
  constructor
  · intro h
    induction h with
    | start h hd => exact .start h fun ⟨_, hx, he⟩ => hd (e.injective he ▸ hx)
    | step _ he hd ih => exact he.2.expand ih fun ⟨_, hx, he⟩ => hd (e.injective he ▸ hx)
  · intro h
    let R := ReachAvoiding (torso G e) (e ⁻¹' S) D
    -- Remember the most recent retained vertex while traversing an omitted segment.
    let C := fun x => ∃ y, R y ∧ (e y = x ∨ Segment G e (e y) x)
    have land (u : A) (hc : C (e u)) (hu : e u ∉ e '' D) : R u := by
      obtain ⟨y, hy, he | he⟩ := hc
      · exact e.injective he ▸ hy
      · by_cases eq : y = u
        · exact eq ▸ hy
        · exact .step hy ⟨eq, he⟩ fun hd => hu ⟨u, hd, rfl⟩
    have carry {x} (p : ReachAvoiding G S (e '' D) x) : C x ∧ x ∉ e '' D := by
      induction p with
      | start h hd =>
        obtain ⟨u, rfl⟩ := hs h
        exact ⟨⟨u, .start h (fun hu => hd ⟨u, hu, rfl⟩), .inl rfl⟩, hd⟩
      | @step x y _ edge hd ih =>
        refine ⟨?_, hd⟩
        by_cases hx : x ∈ Set.range e
        · obtain ⟨u, rfl⟩ := hx
          exact ⟨u, land u ih.1 ih.2, .inr (.direct edge)⟩
        · obtain ⟨u, hr, he | he⟩ := ih.1
          · exact (hx ⟨u, he⟩).elim
          · exact ⟨u, hr, .inr (.step he hx edge)⟩
    exact land v (carry h).1 (carry h).2

/-- A set of torso vertices separates retained sources and targets exactly when its image
separates them in the original digraph. The separator may include terminals. -/
theorem isSeparator_torso_iff (hs : S ⊆ Set.range e) (ht : T ⊆ Set.range e) :
    (torso G e).IsSeparator (e ⁻¹' S) (e ⁻¹' T) D ↔ G.IsSeparator S T (e '' D) := by
  rw [isSeparator_iff_not_reachAvoiding, isSeparator_iff_not_reachAvoiding]
  constructor
  · intro h v hv hT
    obtain ⟨u, rfl⟩ := ht hT
    exact h u ((reachAvoiding_torso_iff hs u).mpr hv) hT
  · intro h u hu
    exact h (e u) ((reachAvoiding_torso_iff hs u).mp hu)

-- A loop is a nonempty segment, but it contributes no torso arc.
private example :
    let G : Digraph Unit := ⟨fun _ _ => True⟩
    let e := Function.Embedding.refl Unit
    Segment G e () () ∧ ¬ (torso G e).Adj () () :=
  ⟨.direct trivial, fun h => h.1 rfl⟩

end Cslib.ForMathlib.Digraph
