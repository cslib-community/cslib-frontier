/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Errors

/-!
# Tests for the histories, schedule and estimator of the certificate procedure

Two witnesses for the derandomized components of the certificate procedure:

1. **Spoke-equals-forest-edge tie boundary** (Lemma 3.10, p. 20): on a 4-vertex path
   `0 -0- 2 -3- 3 -1- 1` with portals `{2, 3}`, spokes `σ(0) = 0`, `σ(1) = 1` and forest
   `F = {0, 1, 3}`, both spokes of the projectable edge `2 = {0, 1}` also lie on its forest path.
   When `w 3` is lighter than the spokes, the path maximum equals the heavier spoke (`0`) and the
   tie goes to *find*; when `w 3` is heavier than both spokes, the edge prefers *project*. Both
   true preference vectors belong to `prefFamily st univ` and differ on edge `2`, witnessing that
   the family is non-singleton (`2 ≤ #(prefFamily st univ)`).
2. **Non-vacuity of `Config.derandomized`**: on a triangle with a self-loop (`n = 3, m = 4`,
   `γ = 1`), the hypotheses of `history_mem_histories`, `log_card_histories_le`, `card_errors_le`
   and `sum_countQueries_estimator_le` hold simultaneously. Here `t = 1`, so every round is bad for
   every edge and the error bound is weaker than `#errors ≤ m`; and `pure (msf ends w S)` reads `w`,
   so it witnesses satisfiability of `ExactMsf` for each `w` rather than being a comparison program
   (tracked in #8325).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MSFCertificateErrors

open Cslib Cslib.Query Cslib.Query.Certificate Cslib.Multigraph Finset

/-! ### Spoke-equals-forest-edge tie boundary -/

namespace TieBoundary

/-- Four vertices `0, 1, 2, 3` with edges `0 = {0, 2}`, `1 = {1, 3}`, `2 = {0, 1}`, `3 = {2, 3}`. -/
def ends : Fin 4 → Sym2 (Fin 4)
  | 0 => s(0, 2)
  | 1 => s(1, 3)
  | 2 => s(0, 1)
  | 3 => s(2, 3)

/-- Spokes: `0 ↦ 0` (to portal `2`), `1 ↦ 1` (to portal `3`). -/
def spoke : Fin 4 → Option (Fin 4)
  | 0 => some 0
  | 1 => some 1
  | _ => none

/-- State with portals `{2, 3}`, spokes `{0, 1}` and acyclic forest `F = {0, 1, 3}` containing
both spokes. -/
def st : State (Fin 4) (Fin 4) := ⟨univ, ends, {2, 3}, spoke, {0, 1, 3}⟩

/-- Weights where bridge `3` is lighter than spoke `0`: `w 3 = 0 < w 1 = 1 < w 0 = 2 < w 2 = 3`. -/
def wFind : Fin 4 → ℕ
  | 3 => 0
  | 1 => 1
  | 0 => 2
  | 2 => 3

/-- Weights with bridge `3` heavier than both spokes: `w 1 = 0 < w 0 = 1 < w 2 = 2 < w 3 = 3`. -/
def wProj : Fin 4 → ℕ
  | 1 => 0
  | 0 => 1
  | 2 => 2
  | 3 => 3

theorem wFind_injective : Function.Injective wFind := by decide

theorem wProj_injective : Function.Injective wProj := by decide

theorem forest_acyclic : IsAcyclic st.ends (st.forest : Set (Fin 4)) := by
  rw [isAcyclic_iff]
  intro e he u v huv hj
  have hmem : e = 0 ∨ e = 1 ∨ e = 3 := by simpa [st] using he
  have step_mem : ∀ {x y : Fin 4},
      Joins st.ends ((st.forest : Set (Fin 4)) \ {e}) x y →
      (e = 0 → (x = 0 ↔ y = 0)) ∧
      (e = 1 → (x = 1 ↔ y = 1)) ∧
      (e = 3 → ((x = 0 ∨ x = 2) ↔ (y = 0 ∨ y = 2))) := by
    intro x y h
    induction h with
    | refl => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    | tail _ hstep ih =>
      obtain ⟨f, ⟨hfF, hfe⟩, hxy⟩ := hstep
      have hfm : f = 0 ∨ f = 1 ∨ f = 3 := by simpa [st] using hfF
      have hne : f ≠ e := by simpa using hfe
      rcases hfm with rfl | rfl | rfl <;>
        simp only [st, ends, Sym2.eq_iff] at hxy <;>
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨fun h0 => by subst h0; simp_all,
               fun h1 => by subst h1; simp_all,
               fun h3 => by subst h3; simp_all⟩
  have hinv := step_mem hj
  rcases hmem with rfl | rfl | rfl <;>
    simp only [st, ends, Sym2.eq_iff] at huv <;>
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp at hinv

theorem pref_wFind : pref wFind st 2 = .find := by
  rw [pref_eq_find_iff, prefersFind_iff (u := 0) (v := 1) (su := 0) (sv := 1) rfl rfl rfl]
  refine Or.inr ?_
  have h02 : Joins st.ends {f | f ∈ st.forest ∧ wFind f ≤ max (wFind 0) (wFind 1)} 0 2 :=
    Joins.of_mem (e := 0) ⟨by simp [st], by decide⟩ rfl
  have h23 : Joins st.ends {f | f ∈ st.forest ∧ wFind f ≤ max (wFind 0) (wFind 1)} 2 3 :=
    Joins.of_mem (e := 3) ⟨by simp [st], by decide⟩ rfl
  have h31 : Joins st.ends {f | f ∈ st.forest ∧ wFind f ≤ max (wFind 0) (wFind 1)} 3 1 :=
    Joins.of_mem (e := 1) ⟨by simp [st], by decide⟩ (by simp [st, ends, Sym2.eq_swap])
  exact h02.trans (h23.trans h31)

theorem pref_wProj : pref wProj st 2 = .project := by
  rw [pref_eq_project_iff, prefersFind_iff (u := 0) (v := 1) (su := 0) (sv := 1) rfl rfl rfl]
  rintro (h | h)
  · have h0 : st.proj 0 = 2 := by
      rw [State.proj_of_spoke_eq_some (s := 0) rfl]
      exact otherEnd_mk 0 2
    have h1 : st.proj 1 = 3 := by
      rw [State.proj_of_spoke_eq_some (s := 1) rfl]
      exact otherEnd_mk 1 3
    rw [h0, h1] at h
    exact absurd h (by decide)
  · have hsep : ∀ {x y : Fin 4},
        Joins st.ends {f | f ∈ st.forest ∧ wProj f ≤ max (wProj 0) (wProj 1)} x y →
        ((x = 0 ∨ x = 2) ↔ (y = 0 ∨ y = 2)) := by
      intro x y hj
      induction hj with
      | refl => exact Iff.rfl
      | tail _ hstep ih =>
        obtain ⟨f, ⟨hfF, hfw⟩, hxy⟩ := hstep
        have hfm : f = 0 ∨ f = 1 ∨ f = 3 := by simpa [st] using hfF
        rcases hfm with rfl | rfl | rfl
        · simp only [st, ends, Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
        · simp only [st, ends, Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
        · exact absurd hfw (by decide)
    have := hsep h
    simp at this

/-- Both outcomes of the spoke-equals-forest-edge tie boundary lie in `prefFamily st univ` and
differ on edge `2`, so `prefFamily st univ` has at least two elements. -/
example : prefVector wFind st univ ∈ prefFamily st univ ∧
    prefVector wProj st univ ∈ prefFamily st univ ∧
    prefVector wFind st univ ≠ prefVector wProj st univ ∧
    2 ≤ #(prefFamily st univ) := by
  have h1 := prefVector_mem_prefFamily wFind_injective forest_acyclic univ
  have h2 := prefVector_mem_prefFamily wProj_injective forest_acyclic univ
  have hne : prefVector wFind st univ ≠ prefVector wProj st univ := by
    intro heq
    have := congrFun heq 2
    rw [prefVector_of_mem (mem_univ 2), prefVector_of_mem (mem_univ 2),
      pref_wFind, pref_wProj] at this
    cases this
  have hcard : 2 ≤ #(prefFamily st univ) := by
    have hsub : ({prefVector wFind st univ, prefVector wProj st univ} : Finset _) ⊆
        prefFamily st univ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (card_pair hne).symm.le.trans (card_le_card hsub)
  exact ⟨h1, h2, hne, hcard⟩

end TieBoundary

/-! ### Non-vacuity of `Config.derandomized` -/

/-- Triangle `0, 1, 2` with self-loop `3` at `2`. -/
def ends : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(0, 2)
  | 3 => s(2, 2)

/-- Weights: the edge index. -/
def w : Fin 4 → ℕ := Fin.val

/-- Root instance on all three vertices and four edges. -/
abbrev root : Instance (Fin 3) (Fin 4) := Instance.root univ ends univ

theorem root_wellFormed : root.WellFormed :=
  Instance.wellFormed_root fun _ _ _ _ => mem_univ _

/-- The derandomized configuration with `γ = 1` and `msf` as the exact call. -/
noncomputable abbrev dcfg : Config (Fin 3) (Fin 4) :=
  Config.derandomized 1 one_pos fun ends S => pure (msf ends w S)

/-- Non-vacuity witness: on the triangle with a self-loop, all hypotheses of
`history_mem_histories`, `log_card_histories_le`, `card_errors_le` and
`sum_countQueries_estimator_le` hold simultaneously. -/
example :
    history dcfg w root ∈ histories dcfg.γ root ∧
    Real.log #(histories 1 root) ≤ 7 * √(4 * 3) ∧
    (#(errors dcfg w root) : ℝ) ≤ 11 * √(4 * 3) + 4 * 4 ∧
    ∑ i ∈ range (levelT dcfg.γ root.level ^ 2),
      ((estimator dcfg.γ root (snapshot dcfg (LEQuery.keyOracle w) root i).state
        (acting dcfg root i)).countQueries (LEQuery.keyOracle w) : ℝ) ≤
      16 * (levelT dcfg.γ root.level : ℝ) ^ 2 * 3 +
        49 * (levelT dcfg.γ root.level : ℝ) ^ 2 * √(4 * 3) := by
  have hw : Function.Injective w := Fin.val_injective
  have hmsf : dcfg.ExactMsf w := fun _ _ => rfl
  refine ⟨history_mem_histories dcfg w hw hmsf root_wellFormed, ?_, ?_, ?_⟩
  · simpa [levelT] using log_card_histories_le 1 root
  · simpa [levelT] using
      card_errors_le 1 one_pos (fun ends S => pure (msf ends w S)) hw hmsf root_wellFormed
  · simpa using sum_countQueries_estimator_le dcfg w hw hmsf root_wellFormed

end CslibFrontierTests.MSFCertificateErrors
