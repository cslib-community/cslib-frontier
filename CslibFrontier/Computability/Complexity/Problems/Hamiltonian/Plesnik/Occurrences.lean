/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Formula

/-!
# Clause occurrences in source and target order

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikRouting.lean.
-/

@[expose] public section

namespace Cslib.Complexity.Plesnik.Layout

variable {A B : Type} {n k : ℕ}

/-- A clause index and a literal position within that clause. -/
abbrev Occurrence (F : Formula n) := Fin F.length × Fin 3
/-- All literal occurrences in clause order, then in position order. -/
def occurrences (F : Formula n) : List (Occurrence F) :=
  (List.finRange F.length).flatMap fun j => (List.finRange 3).map fun k => (j, k)

/-- The variable and sign at the specified literal occurrence. -/
def target (F : Formula n) (o : Occurrence F) : Fin n × Bool := F[o.1.val] o.2

/-- The signed variable keys in variable order, with the positive key first for each variable. -/
def buckets (n : Nat) : List (Fin n × Bool) := (List.finRange n).flatMap fun i => [(i, true), (i,
  false)]

/-- List occurrences by signed variable key, preserving their order within each group. -/
def grouped (F : Formula n) := (buckets n).flatMap fun key => (occurrences F).filter (fun o =>
  decide (target F o = key))

theorem bucket_nodup (n : Nat) : (buckets n).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp,?_⟩
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    simp [List.finRange]; omega
  apply nd.imp
  intro i j diff u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [diff]

theorem bucket_all (key : Fin n × Bool) : key ∈ buckets n := by
  obtain ⟨i, b⟩ := key
  exact List.mem_flatMap.mpr ⟨i, List.mem_ofFn.mpr ⟨i, rfl⟩, by cases b <;> simp⟩

private theorem partition_perm [DecidableEq B] (keys : List B) (nd : keys.Nodup)
    (xs : List A) (f : A → B) (valid : ∀ x ∈ xs, f x ∈ keys) :
    (keys.flatMap (fun k => xs.filter (fun x => decide (f x = k)))).Perm xs := by
  induction keys generalizing xs with
  | nil => cases xs with
    | nil => exact List.Perm.nil
    | cons x xs => have := valid x (by simp); contradiction
  | cons k ks ih =>
    let p := fun x => decide (f x = k)
    let rest := xs.filter (fun x => !(p x))
    have keep (j : B) (hj : j ∈ ks) : rest.filter (fun x => decide (f x = j)) = xs.filter (fun x
      => decide (f x = j)) := by
      have neq : j ≠ k := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj)
      rw [show rest = xs.filter (fun x => !(p x)) from rfl, List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases e : f x = j <;> simp [p, e, neq]
    have args : ks.flatMap (fun j => rest.filter (fun x => decide (f x = j))) =
        ks.flatMap (fun j => xs.filter (fun x => decide (f x = j))) :=
      congrArg List.flatten (List.map_congr_left keep)
    have remaining (x : A) (hx : x ∈ rest) : f x ∈ ks := by
      obtain ⟨inside, skip⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (valid x inside)).resolve_left (by simpa [p] using skip)
    have ihResult := ih (List.nodup_cons.mp nd).2 rest remaining
    rw [args] at ihResult
    exact (ihResult.append_left (xs.filter p)).trans (List.filter_append_perm p xs)

theorem grouped_perm (F : Formula n) : (grouped F).Perm (occurrences F) :=
  partition_perm (buckets n) (bucket_nodup _) (occurrences F) (target F) (fun _ _ => bucket_all _)

end Cslib.Complexity.Plesnik.Layout
