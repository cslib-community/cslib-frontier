/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Std

/-!
# Checked enumeration of paths through a finite gadget

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikPaths.lean.
-/

@[expose] public section

namespace Cslib.Complexity.Plesnik

variable {A V : Type} {n : ℕ}

/-- A simple directed walk starting at `v`, finishing at a permitted terminal,
    and avoiding every vertex already in `seen`. A permitted terminal can also
    be an interior vertex of a longer walk if the graph allows another arc. -/
inductive Trace {V : Type} (next : V → List V) (terminal : V → Bool) :
    List V → V → List V → Prop
  | stop {seen v} : v ∉ seen → terminal v = true → Trace next terminal seen v [v]
  | step {seen v w tail} : v ∉ seen → w ∈ next v →
      Trace next terminal (v :: seen) w tail → Trace next terminal seen v (v :: tail)

/-- Enumerate traces of bounded length from the start vertex, avoiding vertices already seen. -/
def traces {V : Type} [DecidableEq V] (next : V → List V) (terminal : V → Bool) :
    Nat → List V → V → List (List V)
  | 0, _, _ => []
  | n + 1, seen, v =>
    if v ∈ seen then [] else
    (if terminal v then [[v]] else []) ++
      (next v).flatMap (fun w => (traces next terminal n (v :: seen) w).map (v :: ·))

theorem mem_traces {V : Type} [DecidableEq V] {next : V → List V} {terminal : V → Bool}
    (fuel : Nat) (seen : List V) (v : V) (p : List V) :
    p ∈ traces next terminal fuel seen v ↔ Trace next terminal seen v p ∧ p.length ≤ fuel := by
  induction fuel generalizing seen v p with
  | zero =>
    constructor
    · simp [traces]
    · rintro ⟨h, len⟩; cases h <;> simp at len
  | succ n ih =>
    by_cases visited : v ∈ seen
    · simp only [traces, ite_eq_left visited, List.not_mem_nil, false_iff, not_and]
      intro h; cases h <;> contradiction
    · rw [traces, ite_eq_right visited, List.mem_append]
      constructor
      · rintro (stop|move)
        · cases ends : terminal v
          · simp only [ends, Bool.false_eq_true, ite_false, List.not_mem_nil] at stop
          · simp only [ends, ite_true, List.mem_singleton] at stop
            subst p
            exact ⟨.stop visited ends, by simp⟩
        · obtain ⟨w, edge, added⟩ := List.mem_flatMap.mp move
          obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp added
          obtain ⟨ok, len⟩ := (ih _ _ _).mp ht
          exact ⟨.step visited edge ok, by simp;omega⟩
      · rintro ⟨h, len⟩
        cases h with
        | stop _ finish => exact Or.inl (by simp [finish])
        | step _ edge tail =>
          exact Or.inr (List.mem_flatMap.mpr ⟨_, edge, List.mem_map.mpr
            ⟨_, (ih _ _ _).mpr ⟨tail, by simp at len;omega⟩, rfl⟩⟩)

/-- Test whether the ordered pair `a`, `b` occurs consecutively in the vertex list. -/
def usesArc {V : Type} [DecidableEq V] (a b : V) : List V → Bool
  | x :: y :: tail => (x == a && y == b) || usesArc a b (y :: tail)
  | _ => false

/-- A two-input fragment is covered by the walks entering through its available
    inputs. Inactive inputs contribute the empty list. A detached internal cycle
    cannot be part of a Hamiltonian cycle that also visits outside vertices. -/
structure TwoCover {n : Nat} (next : Fin n → List (Fin n)) (terminal : Fin n → Bool)
    (a b : Fin n) (p q : List (Fin n)) : Prop where
  first : p = [] ∨ Trace next terminal [] a p
  second : q = [] ∨ Trace next terminal [] b q
  cover : (p++q).Perm (List.finRange n)

/-- Enumerate pairs of traces covering all vertices once, allowing either trace to be empty. -/
def twoCovers {n : Nat} (next : Fin n → List (Fin n)) (terminal : Fin n → Bool) (a b : Fin n) :
    List (List (Fin n) × List (Fin n)) :=
  ([] :: traces next terminal n [] a).flatMap fun p =>
    (([] :: traces next terminal n [] b).filter fun q => decide ((p++q).Perm (List.finRange
      n))).map (p,·)

theorem mem_twoCovers {n : Nat} {next : Fin n → List (Fin n)} {terminal : Fin n → Bool}
    {a b : Fin n} {p q : List (Fin n)} :
    (p, q) ∈ twoCovers next terminal a b ↔ TwoCover next terminal a b p q := by
  constructor
  · intro h
    obtain ⟨u, hu, hv⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hv
    cases e
    obtain ⟨hq, perm⟩ := List.mem_filter.mp hv
    exact ⟨(List.mem_cons.mp hu).imp_right (fun z => ((mem_traces _ _ _ _).mp z).1),
      (List.mem_cons.mp hq).imp_right (fun z => ((mem_traces _ _ _ _).mp z).1),
        of_decide_eq_true perm⟩
  · intro h
    have size := h.cover.length_eq
    simp only [List.length_append, List.length_finRange] at size
    apply List.mem_flatMap.mpr
    refine ⟨p,?_, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨?_, decide_eq_true h.cover⟩, rfl⟩⟩
    · exact List.mem_cons.mpr (h.first.imp_right (fun t => (mem_traces _ _ _ _).mpr ⟨t, by omega⟩))
    · exact List.mem_cons.mpr (h.second.imp_right (fun t => (mem_traces _ _ _ _).mpr ⟨t, by omega⟩))

end Cslib.Complexity.Plesnik
