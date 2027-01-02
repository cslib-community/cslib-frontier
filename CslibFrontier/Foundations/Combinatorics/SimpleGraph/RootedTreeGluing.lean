/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic

/-!
# Attaching rooted trees to a new root

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.glueTrees` joins a fresh vertex to the root of each branch.

## Main results

* `Cslib.ForMathlib.SimpleGraph.glueTrees_isTree` shows that this operation preserves treehood.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

/-- Attach a family of graphs to a fresh root `none` by joining `none` to one designated vertex
in each branch. The remaining edges are exactly the original edges within each branch. -/
@[expose] def glueTrees {C : Type*} {Ic : C → Type*}
    (Tc : ∀ c, SimpleGraph (Ic c)) (rc : ∀ c, Ic c) :
    SimpleGraph (Option (Σ c : C, Ic c)) where
  Adj
    | none, some ⟨c, i⟩ => i = rc c
    | some ⟨c, i⟩, none => i = rc c
    | some ⟨c₁, i₁⟩, some ⟨c₂, i₂⟩ => ∃ h : c₁ = c₂, (Tc c₂).Adj (h ▸ i₁) i₂
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨c₁, i₁⟩) (_ | ⟨c₂, i₂⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, hadj⟩
      exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨c, i⟩) h
    · exact h
    · rcases h with ⟨_, hadj⟩
      exact (Tc c).loopless.irrefl i hadj⟩

/-- Joining the roots of a family of trees to a fresh vertex produces a tree. -/
theorem glueTrees_isTree {C : Type*} {Ic : C → Type*}
    (Tc : ∀ c, SimpleGraph (Ic c)) (rc : ∀ c, Ic c) (hTree : ∀ c, (Tc c).IsTree) :
    (glueTrees Tc rc).IsTree := by
  classical
  let p : Option (Σ c : C, Ic c) → Option (Σ c : C, Ic c)
    | none => none
    | some ⟨c, i⟩ => if i = rc c then none else some ⟨c, (hTree c).parent (rc c) i⟩
  let rk : Option (Σ c : C, Ic c) → ℕ
    | none => 0
    | some ⟨c, i⟩ => ((hTree c).pathTo (rc c) i).length + 1
  have hrk : ∀ x, x ≠ none → rk (p x) < rk x := by
    rintro (_ | ⟨c, i⟩) hx
    · exact (hx rfl).elim
    · dsimp only [p, rk]
      split_ifs with hi
      · exact Nat.succ_pos _
      · exact Nat.add_lt_add_right (Nat.lt_of_succ_le ((hTree c).length_pathTo_parent _ hi).le) 1
  have heq : glueTrees Tc rc = parentGraph p := by
    ext (_ | ⟨c₁, i₁⟩) (_ | ⟨c₂, i₂⟩) <;> rw [parentGraph_adj_of_rank rfl hrk]
    · simp [glueTrees]
    · by_cases hi : i₂ = rc c₂ <;> simp [glueTrees, p, hi]
    · by_cases hi : i₁ = rc c₁ <;> simp [glueTrees, p, hi]
    · by_cases hcc : c₁ = c₂
      · subst hcc
        simp only [glueTrees, exists_true_left, (hTree c₁).adj_iff_parent (rc c₁), p, ne_eq,
          reduceCtorEq, not_false_eq_true, true_and]
        by_cases h1 : i₁ = rc c₁ <;> by_cases h2 : i₂ = rc c₁ <;>
          simp [h1, h2, eq_comm]
      · simp only [glueTrees, hcc, IsEmpty.exists_iff, p, ne_eq, reduceCtorEq, not_false_eq_true,
          true_and, false_iff, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · split_ifs at h
          exact hcc (Sigma.mk.inj (Option.some.inj h)).1
        · split_ifs at h
          exact hcc (Sigma.mk.inj (Option.some.inj h)).1.symm
  exact heq ▸ parentGraph_isTree_of_rank rfl hrk

end Cslib.ForMathlib.SimpleGraph
