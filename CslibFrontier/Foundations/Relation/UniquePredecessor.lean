/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Relation

/-!
# Directed reachability with unique predecessors

A backward step in an undirected search may leave the set of vertices
reachable from the source. Cutting edges into the source and sinks rules
this out when each vertex with a successor has at most one predecessor.
Every backward step can then undo the last edge of a directed path.

## Main results

* `Relation.reflTransGen_iff_cut_of_unique_predecessor` reduces directed reachability to
  undirected connectivity and a final directed edge.
-/

public section

namespace Relation

/-- Suppose every vertex with an outgoing edge has at most one predecessor.
For `s ≠ t`, a directed path from `s` to `t` exists exactly when some predecessor
of `t` lies in the undirected component of `s` after deleting edges into `s` and
into sinks. The relation may have cycles. -/
theorem reflTransGen_iff_cut_of_unique_predecessor {α : Type*} {R : α → α → Prop}
    (uniq : ∀ ⦃a b c d⦄, R a c → R b c → R c d → a = b) (s t : α) :
    ReflTransGen R s t ↔ t = s ∨
      ∃ p, EqvGen (fun x y => R x y ∧ y ≠ s ∧ ∃ z, R y z) s p ∧ R p t := by
  let cut := fun x y => R x y ∧ y ≠ s ∧ ∃ z, R y z
  have forward {p : α} (h : ReflTransGen R s p) : ∀ z, R p z → EqvGen cut s p := by
    induction h with
    | refl => exact fun _ _ => .refl _
    | @tail x y _ e ih =>
      intro z f
      by_cases hy : y = s
      · subst y
        exact .refl _
      · exact .trans _ x _ (ih y e) (.rel x y ⟨e, hy, z, f⟩)
  have backward {p : α} (h : EqvGen cut s p) : ReflTransGen R s p := by
    rw [← reflTransGen_symmGen] at h
    induction h with
    | refl => exact .refl
    | @tail x y _ e ih =>
      rcases e with e | ⟨e, ne, z, f⟩
      · exact ih.tail e.1
      · obtain h | ⟨w, path, last⟩ := ih.cases_tail
        · exact (ne h).elim
        · exact uniq last e f ▸ path
  constructor
  · intro h
    exact h.cases_tail.imp_right fun ⟨p, path, e⟩ => ⟨p, forward path _ e, e⟩
  · rintro (rfl | ⟨p, h, e⟩)
    · exact .refl
    · exact (backward h).tail e

end Relation
