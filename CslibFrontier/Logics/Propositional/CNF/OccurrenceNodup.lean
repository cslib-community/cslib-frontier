/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount

/-!
# Uniqueness of literal occurrences in CNF formulas

Every entry of `Cslib.Logic.PL.occurrences φ` records both its clause index and its position
within that clause, so all entries are pairwise distinct even when literals or clauses repeat.

## Main results

* `Cslib.Logic.PL.OccurrenceNodup.nodup_occurrences`: `occurrences φ` contains no duplicates.
-/

public section

namespace Cslib.Logic.PL.OccurrenceNodup

private theorem nodup_clauseOccurrences {V : Type*} (n : ℕ) (c : Clause V) :
    (c.zipIdx.map fun l => (⟨n, l.2, l.1⟩ : Occurrence V)).Nodup := by
  refine List.Nodup.of_map Occurrence.pos ?_
  simp only [List.map_map, Function.comp_def, List.zipIdx_map_snd]
  exact List.nodup_range'

private theorem nodup_flatMap_zipIdx {V : Type*} (φ : CNF V) : ∀ n,
    ((φ.zipIdx n).flatMap fun c =>
      c.1.zipIdx.map fun l => (⟨c.2, l.2, l.1⟩ : Occurrence V)).Nodup := by
  induction φ with
  | nil =>
    intro n
    simp
  | cons c φ ih =>
    intro n
    rw [List.zipIdx_cons, List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_clauseOccurrences n c, ih (n + 1), ?_⟩
    intro o ho o' ho' hoo'
    subst hoo'
    rw [List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    rw [List.mem_flatMap] at ho'
    obtain ⟨⟨c', m⟩, hcm, hl⟩ := ho'
    rw [List.mem_map] at hl
    obtain ⟨_, _, hm⟩ := hl
    have hle : n + 1 ≤ m := List.le_snd_of_mem_zipIdx hcm
    have hEq : m = n := congrArg Occurrence.clause hm
    exact Nat.not_succ_le_self n (hEq ▸ hle)

/-- The literal occurrences of a CNF formula are pairwise distinct. -/
theorem nodup_occurrences {V : Type*} (φ : CNF V) : (occurrences φ).Nodup :=
  nodup_flatMap_zipIdx φ 0

end Cslib.Logic.PL.OccurrenceNodup
