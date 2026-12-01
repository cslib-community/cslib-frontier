/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Procedure

/-!
# Tests for the certificate procedure as a program

A triangle on the vertices `0, 1, 2` with edges `0 = {0, 1}`, `1 = {1, 2}`, `2 = {0, 2}` and a
self-loop `3` at `2`, weighted by their index. The generic parts of Algorithm 1 are the trivial
ones: `γ = 1` (so the root, at level `1`, has `t = 1` block of one round and `r = 8`), every edge
scheduled in round `0`, the estimator answering *find* for every edge, and an exact minimum
spanning forest call answering `msf` at no comparison.

The structural fact checked on `certificate` is that the children are small (§3.6, p. 22): with
`n = 3 < 4` the child of the only round has no vertex, for every oracle (so this run has no
portals or spokes and exercises neither projection nor records).

Separate boundary witnesses below exercise:

* projection records (`Admissible`, `firstInvalid`, `findInvalid`, `admissibilityTest`, and the
  `2 (k + 1)` query bound) on an admissible record and on records failing at indices `0` and `1`;
* preferences, masking and child projection (`Projectable`, `PrefersFind`, `pref`, `maskAction`,
  `Instance.child`) on a state with spokes covering distinct portals, a forest-joined projectable
  edge, a self-loop at a spoked vertex, a shared portal, and a missing spoke;
* `BadRound` (Definition 3.4) on a `t = 2` sequence distinguishing good and bad rounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MSFCertificateProcedure

open Cslib Cslib.Query Cslib.Query.Certificate Cslib.Multigraph Finset

/-- The ends of the four edges. -/
def ends : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(0, 2)
  | 3 => s(2, 2)

/-- Weights: the index of the edge. -/
def w : Fin 4 → ℕ := Fin.val

theorem levelT_pos (d : ℕ+) : 0 < levelT 1 d ^ 2 := by
  have := d.pos
  simp only [levelT, one_mul]
  positivity

/-- The trivial generic parts: every edge in round `0`, every estimate *find*, and `msf` as the
exact call. -/
noncomputable def cfg : Config (Fin 3) (Fin 4) where
  γ := 1
  sched inst _ := ⟨0, levelT_pos inst.level⟩
  est _ _ _ := pure fun _ => .find
  msfSub ends S := pure (msf ends w S)

/-- The root instance: all four edges on the three vertices. -/
abbrev root : Instance (Fin 3) (Fin 4) := Instance.root univ ends univ

theorem root_wellFormed : root.WellFormed :=
  Instance.wellFormed_root fun _ _ _ _ => mem_univ _

/-- The root has a single round. -/
theorem levelT_root : levelT cfg.γ root.level ^ 2 = 1 := by
  simp [cfg, levelT]

/-- **The children are small**: the child of the only round of the root has no vertex, since
`4 · #P ≤ n = 3`. This holds for every oracle. -/
theorem child_vertices_eq_empty (o : {ι : Type} → LEQuery (Fin 4) ι → ι) :
    (child cfg o root 0).vertices = ∅ := by
  have h := four_mul_sum_card_child_vertices_le cfg o root
  rw [levelT_root, sum_range_one] at h
  have h3 : #root.vertices = 3 := by simp
  exact card_eq_zero.1 (by omega)

/-! ### Projection record and admissibility witnesses -/

/-- An admissible two-level record for edge `2` passes `findInvalid` and `admissibilityTest`. -/
example : (findInvalid (2 : Fin 4) [{0}, {1}]).eval (LEQuery.keyOracle w) = none ∧
    (admissibilityTest [{0}, {1}] (2 : Fin 4)).eval (LEQuery.keyOracle w) = true := by
  rw [eval_findInvalid, eval_admissibilityTest]
  have hadm : Admissible w [{0}, {1}] 2 := admissible_iff.2 fun P hP s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> simp [w] at hs ⊢ <;> omega
  exact ⟨firstInvalid_eq_none_iff.2 hadm, by simp [hadm]⟩

/-- A record failing at index `0` stops at index `0` and costs at most `2` comparisons. -/
example : (findInvalid (2 : Fin 4) [{3}, {0}]).eval (LEQuery.keyOracle w) = some 0 ∧
    (admissibilityTest [{3}, {0}] (2 : Fin 4)).eval (LEQuery.keyOracle w) = false ∧
    (findInvalid (2 : Fin 4) [{3}, {0}]).countQueries (LEQuery.keyOracle w) ≤ 2 := by
  have hfi : firstInvalid w [{3}, {0}] 2 = some 0 := by
    rw [firstInvalid_cons]
    simp [w]
  refine ⟨by rw [eval_findInvalid, hfi], ?_, ?_⟩
  · rw [eval_admissibilityTest]
    have hna : ¬Admissible w [{3}, {0}] 2 := fun h => by
      have := firstInvalid_eq_none_iff.2 h
      simp [hfi] at this
    simp [hna]
  · exact countQueries_findInvalid_le_of_eq_some w 2 (by simp) hfi

/-- A record failing at index `1` has an admissible prefix and costs at most `4` comparisons. -/
example : (findInvalid (2 : Fin 4) [{0, 1}, {3}]).eval (LEQuery.keyOracle w) = some 1 ∧
    Admissible w [{0, 1}] (2 : Fin 4) ∧
    (findInvalid (2 : Fin 4) [{0, 1}, {3}]).countQueries (LEQuery.keyOracle w) ≤ 4 := by
  have hfi : firstInvalid w ([{0, 1}] ++ [{3}]) 2 = some 1 := by
    simp [firstInvalid_cons, w]
  have hcard : ∀ P ∈ ([{0, 1}, {3}] : List (Finset (Fin 4))), #P ≤ 2 := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> decide
  refine ⟨by simpa [eval_findInvalid] using hfi, admissible_of_append_eq_some hfi,
    countQueries_findInvalid_le_of_eq_some w 2 hcard (by simpa using hfi)⟩

/-! ### Spokes, projectability, preferences and masking witnesses -/

namespace Spokes

/-- Seven edges on five vertices `0..4`, with portals `{2, 3}` and spokes `0 = {0, 2}`,
`1 = {1, 3}`, `4 = {4, 2}`. -/
def ends : Fin 7 → Sym2 (Fin 5)
  | 0 => s(0, 2)
  | 1 => s(1, 3)
  | 2 => s(0, 1)
  | 3 => s(0, 0)
  | 4 => s(4, 2)
  | 5 => s(0, 4)
  | 6 => s(0, 3)

/-- Weights where edge `2` is lightest (`0`) and the remaining edges are ordered `1..7`. -/
def w : Fin 7 → ℕ
  | 2 => 0
  | e => e.val + 1

/-- Spokes: `0 ↦ 0` (to `2`), `1 ↦ 1` (to `3`), `4 ↦ 4` (to `2`); vertices `2, 3` have no spoke. -/
def spoke : Fin 5 → Option (Fin 7)
  | 0 => some 0
  | 1 => some 1
  | 4 => some 4
  | _ => none

/-- A state with portals `{2, 3}`, spokes `spoke`, and an empty forest. -/
def st : State (Fin 5) (Fin 7) := ⟨univ, ends, {2, 3}, spoke, ∅⟩

theorem proj_zero : st.proj 0 = 2 := by
  rw [State.proj_of_spoke_eq_some (s := 0) rfl]
  exact otherEnd_mk 0 2

theorem proj_one : st.proj 1 = 3 := by
  rw [State.proj_of_spoke_eq_some (s := 1) rfl]
  exact otherEnd_mk 1 3

theorem proj_four : st.proj 4 = 2 := by
  rw [State.proj_of_spoke_eq_some (s := 4) rfl]
  exact otherEnd_mk 4 2

/-- Edge `2 = {0, 1}` is projectable (`π 0 = 2 ≠ 3 = π 1`), prefers *project* on the empty forest,
is kept by `maskAction`, and projects to `{2, 3}` (not a self-loop). -/
example : Projectable st 2 ∧ pref w st 2 = .project ∧
    maskAction st (fun _ => .project) 2 = .project ∧
    ((Instance.root univ ends univ).child st {2}).ends 2 = s(2, 3) := by
  have hp : Projectable st 2 := projectable_iff.2 ⟨fun x hx => by
    simp only [st, ends, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> rfl, by
    simp only [st, ends, Sym2.map_mk, Sym2.mk_isDiag_iff]
    change st.proj 0 ≠ st.proj 1
    rw [proj_zero, proj_one]
    decide⟩
  have hnp : ¬PrefersFind w st 2 := not_prefersFind_of_not_joins hp fun h => by
    have hj := h 0 1 rfl
    simp only [st, coe_empty] at hj
    cases hj with
    | tail _ hstep => exact absurd hstep (by simp)
  refine ⟨hp, pref_eq_project_iff.2 hnp, maskAction_of_projectable hp, ?_⟩
  simp only [Instance.child_ends, st, ends, Sym2.map_mk]
  change s(st.proj 0, st.proj 1) = s(2, 3)
  rw [proj_zero, proj_one]

/-- Adding edge `2` (weight `0 ≤ max (w 0) (w 1)`) to the forest makes the still-projectable edge
`2` prefer *find*. -/
example : Projectable { st with forest := {2} } 2 ∧
    pref w { st with forest := {2} } 2 = .find := by
  have hproj0 : ({ st with forest := {2} } : State (Fin 5) (Fin 7)).proj 0 = 2 := by
    rw [State.proj_of_spoke_eq_some (s := 0) rfl]
    exact otherEnd_mk 0 2
  have hproj1 : ({ st with forest := {2} } : State (Fin 5) (Fin 7)).proj 1 = 3 := by
    rw [State.proj_of_spoke_eq_some (s := 1) rfl]
    exact otherEnd_mk 1 3
  have hp : Projectable { st with forest := {2} } 2 := projectable_iff.2 ⟨fun x hx => by
    simp only [st, ends, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> rfl, by
    simp only [st, ends, Sym2.map_mk, Sym2.mk_isDiag_iff]
    change ({ st with forest := {2} } : State (Fin 5) (Fin 7)).proj 0 ≠
      ({ st with forest := {2} } : State (Fin 5) (Fin 7)).proj 1
    rw [hproj0, hproj1]
    decide⟩
  refine ⟨hp, pref_eq_find_iff.2 ?_⟩
  rw [prefersFind_iff (u := 0) (v := 1) (su := 0) (sv := 1) rfl rfl rfl]
  exact Or.inr (Relation.ReflTransGen.single ⟨2, ⟨by simp, by decide⟩, rfl⟩)

/-- A self-loop (`3 = {0, 0}`), a shared-portal edge (`5 = {0, 4}`), and a missing-spoke edge
(`6 = {0, 3}`) are all non-projectable, prefer *find*, and are forced to *find* by `maskAction`. -/
example :
    (¬Projectable st 3 ∧ pref w st 3 = .find ∧ maskAction st (fun _ => .project) 3 = .find) ∧
    (¬Projectable st 5 ∧ pref w st 5 = .find ∧ maskAction st (fun _ => .project) 5 = .find) ∧
    (¬Projectable st 6 ∧ pref w st 6 = .find ∧ maskAction st (fun _ => .project) 6 = .find) := by
  have h3 : ¬Projectable st 3 := fun h => by
    have := h.not_isDiag
    simp [st, ends] at this
  have h5 : ¬Projectable st 5 := fun h => by
    have := h.not_isDiag
    simp only [st, ends, Sym2.map_mk, Sym2.mk_isDiag_iff] at this
    exact this (proj_zero.trans proj_four.symm)
  have h6 : ¬Projectable st 6 := fun h => by
    have := h.isSome_spoke (x := 3) (by simp [st, ends])
    simp [st, spoke] at this
  refine ⟨⟨h3, pref_eq_find_iff.2 (prefersFind_of_not_projectable h3),
      maskAction_of_not_projectable h3⟩,
    ⟨h5, pref_eq_find_iff.2 (prefersFind_of_not_projectable h5),
      maskAction_of_not_projectable h5⟩,
    ⟨h6, pref_eq_find_iff.2 (prefersFind_of_not_projectable h6),
      maskAction_of_not_projectable h6⟩⟩

end Spokes

/-! ### Bad-round witness (Definition 3.4) -/

/-- For `t = 2` and preferences `project, project, find, find`, round `0` is not bad while rounds
`1`, `2` and `3` are bad. -/
example :
    let a : ℕ → Action := fun i => if i < 2 then .project else .find
    ¬BadRound 2 a 0 ∧ BadRound 2 a 1 ∧ BadRound 2 a 2 ∧ BadRound 2 a 3 := by
  intro a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · have := h 1 (by omega) (by decide)
      simp [a] at this
    · simp [a] at h
  · exact Or.inl ⟨by simp [a], fun j hj hdiv => by omega⟩
  · exact Or.inr ⟨by simp [a], fun j hj hdiv => by omega⟩
  · exact Or.inr ⟨by simp [a], fun j hj hdiv => by omega⟩

end CslibFrontierTests.MSFCertificateProcedure
