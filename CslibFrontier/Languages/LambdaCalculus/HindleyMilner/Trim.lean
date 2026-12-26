/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Signature

/-!
# Retaining only the reachable part of a signature

Start with the root and repeatedly include both children of every marked
arrow. A strict increase in the size of the marked set can occur fewer
times than there are descriptors. Retain just the final marks and redirect
child indices. The characterization of instances uses only local equations.

## Main results

* `visible_iff` identifies precisely the addresses retained.
* `trim_admits_iff` preserves the root instances of a generically valued table.
* `origin_edges` and `reachable_iff` identify the compact rows and their edges.
* `trim_size_le` bounds the compact table by the size of the original.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Signature

universe u v

variable (s : Signature)

/-- Start at the requested root. Both children become reachable together. -/
inductive Reachable : Fin s.size → Prop
  /-- The queried root. -/
  | root : Reachable s.root
  /-- Both children of a reachable arrow must be retained. -/
  | child {i j k c} : Reachable i → s.edges i = some (j, k) →
      c = j ∨ c = k → Reachable c

private def children (i : Fin s.size) : List (Fin s.size) :=
  match s.edges i with
  | none => []
  | some (j, k) => [j, k]

private def grow (xs : List (Fin s.size)) := (xs ++ xs.flatMap s.children).dedup

private theorem mem_grow {i : Fin s.size} {xs : List (Fin s.size)} :
    i ∈ s.grow xs ↔ i ∈ xs ∨ ∃ j ∈ xs, i ∈ s.children j := by
  simp [grow]

private theorem stable (xs : List (Fin s.size)) (nodup : xs.Nodup)
    (h : (s.grow xs).length ≤ xs.length) :
    ∀ i ∈ xs, ∀ j ∈ s.children i, j ∈ xs := by
  have sub : xs ⊆ s.grow xs := fun _ hi => (s.mem_grow).mpr (.inl hi)
  intro i hi j hj
  by_contra outside
  have inc : j :: xs ⊆ s.grow xs :=
    List.cons_subset.mpr ⟨s.mem_grow.mpr (.inr ⟨_, hi, hj⟩), sub⟩
  have good : (j :: xs).Nodup := List.nodup_cons.mpr ⟨outside, nodup⟩
  have := good.length_le_of_subset inc
  simp only [List.length_cons] at this
  omega

private def visit (xs : List (Fin s.size)) : ℕ → List (Fin s.size)
  | 0 => xs
  | n + 1 =>
    let ys := s.grow xs
    if ys.length ≤ xs.length then xs else visit ys n

private theorem complete (xs : List (Fin s.size)) (uniq : xs.Nodup)
    (root : s.root ∈ xs) (sound : ∀ i ∈ xs, s.Reachable i)
    (n : ℕ) (room : s.size ≤ n + xs.length) :
    let ys := s.visit xs n
    ys.Nodup ∧ s.root ∈ ys ∧ (∀ i ∈ ys, s.Reachable i) ∧
      ∀ i ∈ ys, ∀ j ∈ s.children i, j ∈ ys := by
  induction n generalizing xs with
  | zero =>
    have upper : (s.grow xs).length ≤ s.size := by
      simpa only [List.length_finRange] using
        (show (s.grow xs).Nodup from List.nodup_dedup _).length_le_of_subset
          (l₂ := List.finRange s.size) (fun _ _ => List.mem_finRange _)
    exact ⟨uniq, root, sound, s.stable xs uniq (by omega)⟩
  | succ n ih =>
    simp only [visit]
    split
    · exact ⟨uniq, root, sound, s.stable xs uniq (by assumption)⟩
    · refine ih (s.grow xs) (List.nodup_dedup _) (s.mem_grow.mpr (.inl root)) ?_ (by omega)
      · intro i hi
        rcases s.mem_grow.mp hi with h | ⟨j, hj, h⟩
        · exact sound i h
        cases eq : s.edges j with
        | none => simp [children, eq] at h
        | some pair =>
          obtain ⟨a, b⟩ := pair
          exact .child (sound j hj) eq (by simpa [children, eq] using h)

/-- Boolean representation of the set visited from the root. -/
def mask : Fin s.size → Bool :=
  let xs := s.visit [s.root] s.size
  fun i => xs.contains i

theorem mask_iff (i : Fin s.size) : s.mask i ↔ s.Reachable i := by
  rw [mask, List.contains_iff_mem]
  obtain ⟨_, root, sound, closed⟩ := s.complete [s.root] (by simp) (by simp)
    (by simp [Reachable.root]) s.size (by omega)
  refine ⟨sound i, fun h => ?_⟩
  induction h with
  | root => exact root
  | child _ eq member ih =>
    exact closed _ ih _ (by simpa [children, eq] using member)

/-- Preserve original order. The compact address is the number of earlier marks. -/
@[expose] def visible := (List.finRange s.size).filter s.mask

theorem visible_iff (i : Fin s.size) : i ∈ s.visible ↔ s.Reachable i := by
  simp [visible, mask_iff]

theorem visible_nodup : s.visible.Nodup :=
  (List.nodup_finRange _).filter _

private theorem kept : s.root ∈ s.visible := (s.visible_iff _).mpr .root

private def index (xs : List (Fin s.size)) (root : s.root ∈ xs)
    (i : Fin s.size) : Fin xs.length :=
  if h : i ∈ xs then ⟨xs.idxOf i, List.idxOf_lt_length_iff.mpr h⟩
  else ⟨xs.idxOf s.root, List.idxOf_lt_length_iff.mpr root⟩

private abbrev renumber := s.index s.visible s.kept

private theorem back (i : Fin s.size) (hi : s.Reachable i) :
    s.visible.get (s.renumber i) = i := by
  rw [renumber, index, dite_eq_left ((s.visible_iff _).mpr hi)]
  exact List.idxOf_get _

private def pack {α : Type} {n : ℕ} (f : Fin n → α) : Fin n → α :=
  let data := Array.ofFn f
  fun i => data[i.val]'(by simp [data])

private theorem pack_eq {α : Type} {n : ℕ} (f : Fin n → α) : pack f = f := by
  funext i
  simp [pack]

/-- The compact table has precisely one entry for each reachable descriptor. -/
def trim : Signature :=
  let xs := s.visible
  let addr := s.index xs s.kept
  ⟨xs.length, addr s.root, pack fun i => (s.edges (xs.get i)).map (Prod.map addr addr)⟩

theorem trim_size_eq : s.trim.size = s.visible.length := by unfold trim; rfl

/-- The embedding of the compact table into its original descriptors. -/
def origin : Fin s.trim.size ↪ Fin s.size :=
  ⟨s.visible.get, fun _ _ => s.visible_nodup.get_inj_iff.mp⟩

theorem origin_get (j : Fin s.trim.size) : s.origin j =
    s.visible.get (j.cast s.trim_size_eq) := by rfl

theorem origin_root : s.origin s.trim.root = s.root := s.back _ .root

theorem origin_edges (i : Fin s.trim.size) :
    (s.trim.edges i).map (Prod.map s.origin s.origin) = s.edges (s.origin i) := by
  change (s.trim.edges i).map (Prod.map s.visible.get s.visible.get) = s.edges (s.visible.get i)
  simp only [trim, pack_eq]
  have hi := (s.visible_iff _).mp (List.get_mem _ i)
  cases eq : s.edges (s.visible.get i) with
  | none => rfl
  | some pair =>
    obtain ⟨a, b⟩ := pair
    exact congrArg some (Prod.ext (s.back a (.child hi eq (.inl rfl)))
      (s.back b (.child hi eq (.inr rfl))))

theorem reachable_iff (i : Fin s.size) : s.Reachable i ↔ ∃ j, s.origin j = i := by
  refine ⟨fun h => ⟨s.renumber i, s.back i h⟩, ?_⟩
  rintro ⟨j, rfl⟩
  exact (s.visible_iff _).mp (List.get_mem _ j)

theorem trim_size_le : s.trim.size ≤ s.size := by
  simpa only [List.length_finRange] using! s.visible_nodup.length_le_of_subset
    (l₂ := List.finRange s.size) (fun _ _ => List.mem_finRange _)

variable {s} {Base : Type u} {X : Type v}

/-- A generic valuation of the original table supplies the unreachable vertices
in the reverse direction. It exists on every accepted binary result. -/
theorem trim_admits_iff {τ : Fin s.size → Mono Base (Fin s.size)}
    (h : s.edges.Generic τ) {a : Mono Base X} : s.trim.Admits a ↔ s.Admits a := by
  constructor
  · rintro ⟨σ, valid, eq⟩
    let δ := σ ∘ s.renumber
    refine (admits_iff h).mpr ⟨δ, ?_⟩
    suffices ∀ i, s.Reachable i → (τ i).subst δ = δ i from (this _ .root).trans eq
    intro i hi
    induction size : (τ i).arrowDepth using Nat.strong_induction_on generalizing i with
    | ind d ih =>
      cases edge : s.edges i with
      | none =>
        rw [h.2 _ edge]
        rfl
      | some pair =>
        obtain ⟨j, k⟩ := pair
        have children := valid (s.renumber i) (s.renumber j) (s.renumber k) (by
          simp only [trim, pack_eq, s.back i hi, edge, Option.map_some, Prod.map])
        rw [h.1 i j k edge, Ty.arrowDepth] at size
        rw [h.1 i j k edge, show δ i = .arrow (δ j) (δ k) from children]
        exact congrArg₂ Ty.arrow (ih _ (by omega) j (.child hi edge (.inl rfl)) rfl)
          (ih _ (by omega) k (.child hi edge (.inr rfl)) rfl)
  · rintro ⟨σ, valid, rfl⟩
    refine ⟨σ ∘ s.origin, ?_, congrArg σ s.origin_root⟩
    intro i j k eq
    exact valid _ _ _ (by rw [← s.origin_edges, eq]; rfl)

end Signature

end Cslib.LambdaCalculus.HindleyMilner
