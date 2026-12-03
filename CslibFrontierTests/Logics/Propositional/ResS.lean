/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Logics.Propositional.ResS

/-!
# Tests for `Res(s)` Proofs and Branching `s`-Programs

Exercises a full `Res(1)` empty-clause derivation and both directions of the size-preserving
`SearchDAG 1` ↔ `CNF.RefutableInSize` bridge (plus `SearchDAG.restrictBy` and
`SearchDAG.stripTautologies`) on the unsatisfiable two-clause CNF `{x₀}, {¬x₀}`.
-/

open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.ResS

/-- The unsatisfiable two-unit CNF `{x₀} ∧ {¬x₀}` on `Fin 1`. -/
abbrev unitConflict : CNF (Fin 1) :=
  [[(0, true)], [(0, false)]]

/-- Complete 3-line syntactic `Res(1)` refutation of `unitConflict` deriving the empty DNF `[]`
via two initial-clause steps and one `cut` on `J = [(0, true)]`. -/
theorem unitConflict_resSRefutableInSize : ResSRefutableInSize 1 unitConflict 3 := by
  have h₁ : ResSIsProof 1 unitConflict [[[(0, true)]]] :=
    ResSIsProof.nil.mem List.mem_cons_self le_rfl
  have h₂ : ResSIsProof 1 unitConflict [[[(0, false)]], [[(0, true)]]] :=
    h₁.mem (List.mem_cons_of_mem _ List.mem_cons_self) le_rfl
  have h₃ : ResSIsProof 1 unitConflict [[], [[(0, false)]], [[(0, true)]]] :=
    h₂.cut (D₁ := []) (D₂ := []) (J := [(0, true)])
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self le_rfl
  exact ⟨_, h₃, List.mem_cons_self, le_rfl⟩

/-- `Res(1)` soundness witnesses `¬ unitConflict.Satisfiable`. -/
example : ¬ unitConflict.Satisfiable :=
  ResSIsProof.not_satisfiable_of_refutable unitConflict_resSRefutableInSize

/-- Complete 3-line ordinary resolution refutation of `unitConflict`, converted into a 3-vertex
`SearchDAG 1 unitConflict` via `SearchDAG.exists_ofCNFIsProof`, passed through `restrictBy` and
`stripTautologies`, and converted back to `unitConflict.RefutableInSize 3` via
`SearchDAG.toCNFRefutableInSize`. -/
theorem unitConflict_bridge_roundtrip :
    (∃ B : SearchDAG 1 unitConflict, B.size = 3 ∧
      ∀ u, ∀ c ∈ B.stripTautologies.recs u, CNF.isTautClause c = false) ∧
    unitConflict.RefutableInSize 3 := by
  have hp₁ : unitConflict.IsProof [[(0, true)]] :=
    CNF.IsProof.nil.mem List.mem_cons_self
  have hp₂ : unitConflict.IsProof [[(0, false)], [(0, true)]] :=
    hp₁.mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp₃ : unitConflict.IsProof
      ([Clause.resolvent [(0, true)] [(0, false)] 0, [(0, false)], [(0, true)]]) :=
    hp₂.resolvent 0 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  have hres_nil : Clause.resolvent ([(0, true)] : Clause (Fin 1)) [(0, false)] 0 = [] := by decide
  rw [hres_nil] at hp₃
  obtain ⟨B, hB⟩ := SearchDAG.exists_ofCNFIsProof hp₃ List.mem_cons_self
  have hsz : B.size = 3 := hB
  let B' := (B.stripTautologies.restrictBy fun _ => none).stripTautologies
  have hB'_ref : (unitConflict.restrictBy fun _ => none).RefutableInSize 3 := by
    have hsz' : B'.size = 3 := by simp [B', hsz]
    exact hsz' ▸ B'.toCNFRefutableInSize
  have hrestr : (unitConflict.restrictBy fun _ => none) = unitConflict := by decide
  rw [hrestr] at hB'_ref
  exact ⟨⟨B, hsz, B.isTautClause_eq_false_of_mem_stripTautologies⟩, hB'_ref⟩

/-- Direct 3-vertex branching `1`-program for `unitConflict` (querying `x₀` at root `0`, ending
in sinks at vertices `1` and `2`), yielding `unitConflict.RefutableInSize 3` directly through
`SearchDAG.toCNFRefutableInSize` and matching `CNF.refutableInSize_iff_exists_searchDAG`, while
no `2`-line ordinary resolution refutation (and hence no `2`-vertex `SearchDAG 1`) exists. -/
def unitConflictDAG : SearchDAG 1 unitConflict where
  size := 3
  size_pos := by decide
  recs
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [[(0, true)]]
    | ⟨2, _⟩ => [[(0, false)]]
  root_eq := rfl
  clause_length_le u c hc := by
    match u with
    | ⟨0, _⟩ => simp at hc
    | ⟨1, _⟩ | ⟨2, _⟩ => simp_all
  step
    | ⟨0, _⟩ => .newQuery [(0, true)] le_rfl ⟨1, by decide⟩ ⟨2, by decide⟩
        (Fin.lt_def.mpr Nat.zero_lt_one) (Fin.lt_def.mpr (Nat.zero_lt_succ 1))
        (fun c hc => ⟨c, hc, fun l hl => Or.inl hl⟩)
        (fun c hc => ⟨c, hc, fun l hl => Or.inl hl⟩)
    | ⟨1, _⟩ => .sink [(0, false)] (by decide) (by simp [Std.Sat.Literal.negate])
    | ⟨2, _⟩ => .sink [(0, true)] (by decide) (by simp [Std.Sat.Literal.negate])

example : unitConflict.RefutableInSize 3 ∧ ¬ unitConflict.RefutableInSize 2 ∧
    ¬ ∃ B : SearchDAG 1 unitConflict, B.size ≤ 2 := by
  have hnot2 : ¬ unitConflict.RefutableInSize 2 := by
    rintro ⟨ls, hp, hnil, hlen⟩
    have hne : ∀ c ∈ unitConflict, c ≠ [] := by decide
    rcases ls with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
    · cases hnil
    · cases hp with
      | mem _ hc => exact hne c₁ hc (List.mem_singleton.mp hnil).symm
      | resolvent _ _ h₁ => cases h₁
    · cases hp with
      | mem htail hc =>
        rcases List.mem_cons.mp hnil with rfl | hnil
        · exact hne _ hc rfl
        · cases htail with
          | mem _ hc₂ => exact hne c₂ hc₂ (List.mem_singleton.mp hnil).symm
          | resolvent _ _ h₁ => cases h₁
      | resolvent _ htail h₁ h₂ hv₁ hv₂ =>
        obtain rfl := List.mem_singleton.mp h₁
        obtain rfl := List.mem_singleton.mp h₂
        cases htail with
        | mem _ hc =>
          rcases List.mem_cons.mp hc with rfl | hc
          · simp at hv₂
          · obtain rfl := List.mem_singleton.mp hc; simp at hv₁
        | resolvent _ _ h' => cases h'
    · simp at hlen
  exact ⟨unitConflictDAG.toCNFRefutableInSize, hnot2,
    fun h => hnot2 (CNF.refutableInSize_iff_exists_searchDAG.mpr h)⟩

end CslibFrontierTests.Logics.Propositional.ResS
