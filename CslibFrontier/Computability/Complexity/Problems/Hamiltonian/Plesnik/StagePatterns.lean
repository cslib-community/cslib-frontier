/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Stations
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Gadgets

/-!
# Slot selections on variable and clause stations

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikStagePatterns.lean.
-/

@[expose] public section

namespace Cslib.Complexity.Plesnik

variable {n r : ℕ}

/-- A two-vertex relay with both entry slots and only the `false` exit slot enabled. -/
def doubleStation : Station (Fin 2) where
  entry := 0
  exit := 1
  dest := fun _ _ => 1
  enabled := fun i b => i == 0 || !b

theorem double_iff (p : Fin 2 → Bool) : doubleStation.Uses p ↔ p 1 = false := by
  constructor
  · intro h; have := h.1 1;simpa [doubleStation] using this
  · intro last
    refine ⟨?_,[1], .move ⟨by decide, rfl⟩ .done, by decide, by decide⟩
    intro i
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl <;> simp [doubleStation, last]

namespace ThreeOr

/-- The 24-vertex three-literal clause gadget with entry `0` and exit `17`. -/
def clauseStation : Station (Fin 24) where
  entry := 0
  exit := 17
  dest := fun i b => ((next i)[if b then 1 else 0]?).getD i
  enabled := fun i b => if i = 17 then !b else ((next i)[if b then 1 else 0]?).isSome

/-- The vertex with the literal choice slot for a clause position. -/
def site : Fin 3 → Fin 24 | 0 => 0 | 1 => 8 | _ => 16
/-- The internal successor of a literal site’s `true` slot. -/
def innerEntry : Fin 3 → Fin 24 | 0 => 2 | 1 => 10 | _ => 18

private theorem scan {p : Fin 24 → Bool} {u : Fin 24} {xs : List (Fin 24)}
    (r : Tour.Route (clauseStation.step p) 17 u xs) (i : Fin 3) (found : site i ∈ u :: xs) :
    usesArc (site i) (innerEntry i) (u :: xs) = p (site i) := by
  have different : site i ≠ 17 := (by decide : ∀ i:Fin 3, site i ≠ 17) i
  have value : ∀ (i : Fin 3) (b : Bool), (clauseStation.dest (site i) b == innerEntry i) = b := by
    decide
  have no {u : Fin 24} {xs} (absent : site i ∉ u :: xs) : usesArc (site i) (innerEntry i) (u ::
    xs) = false := by
    induction xs generalizing u with
    | nil => rfl
    | cons v xs ih =>
      have n : u ≠ site i := fun eq => absent (List.mem_cons.mpr (Or.inl eq.symm))
      simp [usesArc, n, ih (fun hm => absent (List.mem_cons_of_mem _ hm))]
  -- The station route checks uniqueness separately, so in repetitions of
  -- the same source the same chosen slot is traversed each time.
  induction r with
  | done => exact (different (List.mem_singleton.mp found)).elim
  | @move a z rest step _ ih =>
    by_cases eq : a = site i
    · subst a
      rcases step with ⟨_, rfl⟩
      simp only [usesArc, beq_self_eq_true, Bool.true_and, value]
      by_cases mem : site i ∈ clauseStation.dest (site i) (p (site i)) :: rest
      · rw [ih mem]; simp
      · rw [no mem];simp
    · simp [usesArc, eq, ih ((List.mem_cons.mp found).resolve_left (Ne.symm eq))]

private theorem count_unique {α} [DecidableEq α] {xs : List α} (nd : xs.Nodup) (x : α) :
    xs.count x = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, next⟩ := List.nodup_cons.mp nd
    by_cases e : a = x
    · subst a; simp [List.count_eq_zero.mpr fresh]
    · simp [e, Ne.symm e, ih next]

private theorem fin_all : ∀ (v : Fin 24), v ∈ List.finRange 24 := by decide
private theorem fin_nd : (List.finRange 24).Nodup := by decide

private theorem extract {p : Fin 24 → Bool} {u : Fin 24} {xs : List (Fin 24)}
    (en : ∀ u, clauseStation.enabled u (p u) = true) (r : Tour.Route (clauseStation.step p) 17 u xs)
    (nd : (u :: xs).Nodup) (seen : List (Fin 24)) (fresh : ∀ x ∈ u :: xs, x ∉ seen) :
    Trace next terminal seen u (u :: xs) := by
  have table : ∀ (u : Fin 24) (b : Bool), u ≠ 17 → clauseStation.enabled u b = true →
      clauseStation.dest u b ∈ next u := by decide
  induction r generalizing seen with
  | done => exact .stop (fresh 17 (by simp)) (by decide)
  | move e _ ih =>
    apply Trace.step (fresh _ (by simp)) (e.2 ▸ table _ _ e.1 (en _))
    apply ih (List.nodup_cons.mp nd).2
    intro x hx h
    rcases List.mem_cons.mp h with rfl|more
    · exact (List.nodup_cons.mp nd).1 hx
    · exact fresh _ (List.mem_cons_of_mem _ hx) more

theorem path_of_pick {p : Fin 24 → Bool} (h : clauseStation.Uses p) :
    ∃ w, Spanning w ∧ ∀ i, bit (entry w) i = p (site i) := by
  obtain ⟨en, xs, r, nd, cov⟩ := h
  change (0 :: xs).Nodup at nd
  change ∀ v, v ∈ 0 :: xs at cov
  have perm : (0 :: xs).Perm (List.finRange 24) := by
    apply List.perm_iff_count.mpr
    intro a
    rw [count_unique nd, count_unique fin_nd, ite_eq_left (cov _), ite_eq_left (fin_all _)]
  refine ⟨0 :: xs, ⟨extract en r nd [] (by simp), perm⟩, fun i => ?_⟩
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · exact scan r 0 (cov _)
  · exact scan r 1 (cov _)
  · exact scan r 2 (cov _)

private def choose (path : List (Fin 24)) (v : Fin 24) :=
  clauseStation.enabled v true && usesArc v (clauseStation.dest v true) path

private def checkRoute (p : Fin 24 → Bool) (u : Fin 24) : List (Fin 24) → Bool
  | [] => u == 17
  | v :: vs => (u != 17 && clauseStation.dest u (p u) == v) && checkRoute p v vs

private theorem checked_route {p : Fin 24 → Bool} {u : Fin 24} {xs : List (Fin 24)}
    (ok : checkRoute p u xs = true) : Tour.Route (clauseStation.step p) 17 u xs := by
  induction xs generalizing u with
  | nil => have e : u = 17 := beq_iff_eq.mp ok;subst u; exact .done
  | cons a xs ih =>
    simp only [checkRoute, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ok
    exact .move ok.1 (ih ok.2)

-- Evaluate the finite station route along each of the twelve clause paths.
private theorem table :
    spanningPaths.all (fun w => let p := choose w
      decide (w.head? = some 0 ∧ checkRoute p 0 w.tail = true ∧ (∀ u,
        clauseStation.enabled u (p u) = true) ∧
        (∀ i, p (site i) = bit (entry w) i))) = true := by decide +kernel

theorem pick_of_path {w} (h : Spanning w) :
    ∃ p, clauseStation.Uses p ∧ ∀ i, p (site i) = bit (entry w) i := by
  obtain ⟨head, ok, en, bits⟩ := of_decide_eq_true (List.all_eq_true.mp table w ((checked_paths
    w).mpr h))
  cases w with
  | nil => contradiction
  | cons x xs =>
    have e : x = 0 := Option.some.inj head
    subst x
    exact ⟨_, ⟨en, xs, checked_route ok, h.2.nodup_iff.mpr fin_nd,
      fun u => h.2.mem_iff.mpr (fin_all u)⟩, bits⟩

end ThreeOr
end Cslib.Complexity.Plesnik
