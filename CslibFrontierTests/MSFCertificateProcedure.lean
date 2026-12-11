/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Accounting
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Batch
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Correctness
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Errors
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Procedure
import Mathlib.Tactic.FinCases

/-! # Tests for the MSF certificate procedure, batching, and correctness -/

set_option linter.privateModule false

/-! ## MSFCertificateProcedure.lean -/

section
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
end

/-! ## MSFCertificateAccounting.lean -/

section
namespace CslibFrontierTests.MSFCertificateAccounting

open Cslib Cslib.Query Cslib.Query.Certificate Cslib.Multigraph Finset

/-- The ends of the four edges: triangle `0, 1, 2` and self-loop `3` at `2`. -/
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

/-- Trivial configuration: `γ = 1`, every edge in round `0`, every estimate *find*, and `msf` as
the exact call. -/
noncomputable def cfg : Config (Fin 3) (Fin 4) where
  γ := 1
  sched inst _ := ⟨0, levelT_pos inst.level⟩
  est _ _ _ := pure fun _ => .find
  msfSub ends S := pure (msf ends w S)

/-- Root instance on all three vertices and four edges. -/
abbrev root : Instance (Fin 3) (Fin 4) := Instance.root univ ends univ

theorem hw : Function.Injective w := Fin.val_injective

theorem hmsf : cfg.ExactMsf w := fun _ _ => rfl

theorem hS : ∀ e ∈ (univ : Finset (Fin 4)), ∀ v ∈ ends e, v ∈ (univ : Finset (Fin 3)) :=
  fun _ _ _ _ => mem_univ _

/-- The estimator answers *find* for every edge, so no child has an edge. -/
theorem child_edges_eq_empty (o : {ι : Type} → LEQuery (Fin 4) ι → ι)
    (inst : Instance (Fin 3) (Fin 4)) (i : ℕ) : (child cfg o inst i).edges = ∅ := by
  rw [edges_child]
  refine filter_false_of_mem fun e _ hproj => ?_
  have hp := projectable_of_maskAction_eq_project hproj
  rw [estimate, maskAction_of_projectable hp] at hproj
  simp [cfg] at hproj

/-- Every call is the root or has no edge. -/
theorem eq_root_or_edges_eq_empty (o : {ι : Type} → LEQuery (Fin 4) ι → ι) :
    ∀ c ∈ calls cfg o root, c = root ∨ c.edges = ∅ :=
  forall_mem_calls cfg o (fun c _ _ i => Or.inr (child_edges_eq_empty o c i)) (Or.inl rfl)

/-- **Hypothesis (i)** holds with `A = 0`. -/
theorem errorBound : ErrorBound cfg w root 0 := fun c hc => by
  have hle : (#(errors cfg w c) : ℝ) ≤ #c.edges := by
    exact_mod_cast card_le_card fun e he => (mem_errors.1 he).1
  rcases eq_root_or_edges_eq_empty _ c hc with rfl | h
  · have ht : levelT cfg.γ root.level = 1 := by simp [cfg, levelT]
    rw [ht]
    simp only [zero_mul, zero_add, Nat.cast_one, div_one]
    linarith [(Nat.cast_nonneg (#root.edges) : (0 : ℝ) ≤ _)]
  · rw [h] at hle ⊢
    simp only [card_empty, Nat.cast_zero] at hle ⊢
    simp [hle]

/-- **Hypothesis (ii)** holds with `B = 0`: the estimator makes no comparison. -/
theorem estCostBound : EstCostBound cfg w root 0 := fun c _ _ => by
  simp [estCost, cfg]

/-- **Lemma 3.1** applies to the trivial configuration: its hypotheses are satisfiable. -/
example : ∃ C : ℝ,
    (#((certificate cfg root).eval (LEQuery.keyOracle w)).forest +
        #(unsupported ends w ↑((certificate cfg root).eval (LEQuery.keyOracle w)).forest univ) +
        ((calls cfg (LEQuery.keyOracle w) root).map fun c =>
          ((msfInputs cfg (LEQuery.keyOracle w) c).map fun S' => (#S' : ℝ)).sum).sum ≤
      8 * #(univ : Finset (Fin 4)) / (1 : ℕ) + C * √(#(univ : Finset (Fin 4)) *
        #(univ : Finset (Fin 3)))) := by
  obtain ⟨C, _, h⟩ := certificate_root_accounting 1 le_rfl le_rfl
  exact ⟨C, (h cfg w univ ends univ rfl hw hmsf hS (by simp) errorBound estCostBound).1⟩

/-- **Lemma 3.1** applies to the derandomized configuration (`γ = 1`) on the triangle, in both
the accounting form and the linear exact-subroutine cost form. -/
example : ∃ C C' : ℝ,
    let cfg' := Config.derandomized (V := Fin 3) 1 one_pos fun ends S => pure (msf ends w S)
    (#((certificate cfg' root).eval (LEQuery.keyOracle w)).forest +
        #(unsupported ends w ↑((certificate cfg' root).eval (LEQuery.keyOracle w)).forest univ) +
        ((calls cfg' (LEQuery.keyOracle w) root).map fun c =>
          ((msfInputs cfg' (LEQuery.keyOracle w) c).map fun S' => (#S' : ℝ)).sum).sum ≤
      8 * #(univ : Finset (Fin 4)) / (1 : ℕ) + C * √(#(univ : Finset (Fin 4)) *
        #(univ : Finset (Fin 3)))) ∧
    ((certificate cfg' root).countQueries (LEQuery.keyOracle w) : ℝ) ≤ C' * 4 := by
  obtain ⟨C, _, h1⟩ := certificate_derandomized_accounting 1 one_pos
  obtain ⟨_, C', h2⟩ := countQueries_certificate_derandomized_le 1 one_pos
  refine ⟨C, C', (h1 (fun ends S => pure (msf ends w S)) w univ ends univ hw (fun _ _ => rfl) hS
    (by simp)).1, ?_⟩
  have hcost := (h2 (fun ends S => pure (msf ends w S)) w univ ends univ hw (fun _ _ => rfl) hS
    (by simp)).2 0 le_rfl (fun _ _ _ _ => by simp)
  simpa using hcost

end CslibFrontierTests.MSFCertificateAccounting
end

/-! ## MSFCertificateBatch.lean -/

section
namespace CslibFrontierTests.MSFCertificateBatch

open Cslib Cslib.Query Cslib.Query.Certificate Cslib.Multigraph Finset

/-- The ends of the four edges. -/
def ends : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(0, 1)
  | 2 => s(0, 2)
  | 3 => s(1, 1)

/-- Weights: the index of the edge. -/
def w : Fin 4 → ℕ := Fin.val

/-- Every edge but `2` is admissible. -/
def adm (e : Fin 4) : Prop := e ≠ 2

instance : DecidablePred adm := fun e => inferInstanceAs (Decidable (e ≠ 2))

/-- The admissibility test, answering without comparisons. -/
def test (e : Fin 4) : FreeM (LEQuery (Fin 4)) Bool := pure (decide (adm e))

/-- The exact minimum spanning forest call, answering without comparisons. -/
noncomputable def msfSub (S : Finset (Fin 4)) : FreeM (LEQuery (Fin 4)) (Finset (Fin 4)) :=
  pure (msf ends w S)

/-- The initial state on the three vertices. -/
abbrev st : State (Fin 3) (Fin 4) := State.init univ ends

/-- The run of the batch of all four edges, with `r = 7`. -/
noncomputable abbrev res : BatchResult (Fin 3) (Fin 4) :=
  (batch test msfSub 7 st univ).eval (LEQuery.keyOracle w)

theorem hw : Function.Injective w := Fin.val_injective

theorem htest (e : Fin 4) : (test e).eval (LEQuery.keyOracle w) = decide (adm e) := rfl

theorem hB : ∀ e ∈ (univ : Finset (Fin 4)), ∀ v ∈ st.ends e, v ∈ st.vertices := by
  simp [st]

theorem hmsf :
    (msfSub (st.forest ∪ res.declared)).eval (LEQuery.keyOracle w) =
      msf st.ends w (st.forest ∪ res.declared) := rfl

/-- `|P'| r ≤ 2n` with `r = 7 > 2n = 6` leaves no new portals. -/
theorem newPortals_eq : res.newPortals = ∅ := by
  have h : #res.newPortals * 7 ≤ 2 * #st.vertices := card_newPortals_batch_mul_le _
  have h3 : #st.vertices = 3 := by simp
  exact card_eq_zero.1 (by omega)

/-- So no vertex has a spoke after the batch. -/
theorem spoke_eq_none (v : Fin 3) : res.state.spoke v = none := by
  have hinv : res.state.Invariant w adm :=
    (State.invariant_init univ ends w adm).batch hw htest hB hmsf
  rcases hs : res.state.spoke v with _ | s
  · rfl
  · have := hinv.proj_mem_portals v s hs
    rw [portals_batch, newPortals_eq] at this
    simp at this

/-- Every edge of the batch outside `R'` is supported by the new forest. -/
theorem supported_of_notMem_rejected {e : Fin 4} (he : e ∉ res.rejected) {u v : Fin 3}
    (huv : ends e = s(u, v)) : Supported ends w ↑res.state.forest e := by
  rcases supported_or_spokes_batch (test := test) (msfSub := msfSub) (st := st) hw htest
    (by norm_num) hB hmsf (mem_univ e) he huv with h | ⟨su, -, hsu, -⟩
  · exact h
  · exact absurd ((spoke_eq_none u).symm.trans hsu) (by simp)

/-- Admissible edges are never rejected. -/
theorem notMem_rejected {e : Fin 4} (he : adm e) : e ∉ res.rejected := fun h =>
  not_adm_of_mem_rejected_batch hw htest h he

/-- The heavier of two parallel edges is supported, through the lighter one. -/
example : Supported ends w ↑res.state.forest 1 :=
  supported_of_notMem_rejected (notMem_rejected (by decide)) rfl

/-- The self-loop is supported. -/
example : Supported ends w ↑res.state.forest 3 :=
  supported_of_notMem_rejected (notMem_rejected (by decide)) rfl

/-- The inadmissible edge failed its test or is supported. -/
example : 2 ∈ res.rejected ∨ Supported ends w ↑res.state.forest 2 := by
  by_cases h : (2 : Fin 4) ∈ res.rejected
  · exact Or.inl h
  · exact Or.inr (supported_of_notMem_rejected h rfl)

/-- The comparison bound, with tests free of comparisons (`cs = 0`, `cf = fun _ => 0`). -/
example : ((batch test msfSub 7 st univ).countQueries (LEQuery.keyOracle w) : ℝ) ≤
    408 * #(univ : Finset (Fin 4)) + #st.vertices +
      ((0 : ℕ) : ℝ) * (7 ^ 2 * √(8 * #st.vertices * #(univ : Finset (Fin 4)))) +
      ∑ _e ∈ res.rejected, ((0 : ℕ) : ℝ) +
      (msfSub (st.forest ∪ res.declared)).countQueries (LEQuery.keyOracle w) :=
  countQueries_batch_le (cf := fun _ => 0) hw htest (fun _ _ => le_of_eq rfl)
    (fun _ _ => le_of_eq rfl)

/-! ### A batch with `k = 1`, where vertices get spokes -/

namespace Spokes

/-- The path `2 — 0 — 1 — 3`. -/
def ends : Fin 3 → Sym2 (Fin 4)
  | 0 => s(0, 2)
  | 1 => s(1, 3)
  | 2 => s(0, 1)

/-- Weights: the index of the edge. -/
def w : Fin 3 → ℕ := Fin.val

/-- Every edge is admissible. -/
def adm (_ : Fin 3) : Prop := True

instance : DecidablePred adm := fun _ => inferInstanceAs (Decidable True)

/-- The admissibility test, answering without comparisons. -/
def test (e : Fin 3) : FreeM (LEQuery (Fin 3)) Bool := pure (decide (adm e))

/-- The exact minimum spanning forest call, answering without comparisons. -/
noncomputable def msfSub (S : Finset (Fin 3)) : FreeM (LEQuery (Fin 3)) (Finset (Fin 3)) :=
  pure (msf ends w S)

/-- The initial state on the four vertices. -/
abbrev st : State (Fin 4) (Fin 3) := State.init univ ends

/-- The run of the batch of all three edges, with `r = 1`. -/
noncomputable abbrev res : BatchResult (Fin 4) (Fin 3) :=
  (batch test msfSub 1 st univ).eval (LEQuery.keyOracle w)

theorem hw : Function.Injective w := Fin.val_injective

theorem htest (e : Fin 3) : (test e).eval (LEQuery.keyOracle w) = decide (adm e) := rfl

theorem hB : ∀ e ∈ (univ : Finset (Fin 3)), ∀ v ∈ st.ends e, v ∈ st.vertices := by
  simp [st]

theorem hmsf :
    (msfSub (st.forest ∪ res.declared)).eval (LEQuery.keyOracle w) =
      msf st.ends w (st.forest ∪ res.declared) := rfl

theorem hinv : res.state.Invariant w adm :=
  (State.invariant_init univ ends w adm).batch hw htest hB hmsf

/-- With quota `1`, each end of edge `2` has a lighter edge to another neighbour, so edge `2` is
not declared. -/
theorem two_notMem_declared : (2 : Fin 3) ∉ res.declared := by
  intro h
  obtain ⟨v, hv, hT⟩ := exists_end_card_lt_of_mem_declared_batch hw htest h
  have hv' : v = 0 ∨ v = 1 := by simpa [st, ends] using hv
  rcases hv' with rfl | rfl
  · have := hT {0} (subset_univ _) (by simp [st, ends, adm, w])
      (by rw [coe_singleton]; exact Set.injOn_singleton _ _)
    simp at this
  · have := hT {1} (subset_univ _) (by simp [st, ends, adm, w])
      (by rw [coe_singleton]; exact Set.injOn_singleton _ _)
    simp at this

/-- So edge `2` is not supported by the new forest: no other edge crosses between `{0, 2}` and
`{1, 3}`. -/
theorem two_not_supported : ¬Supported ends w ↑res.state.forest 2 := by
  rw [supported_iff w (show ends 2 = s(0, 1) from rfl)]
  intro hj
  obtain ⟨f, ⟨hfF, -⟩, hcut⟩ := hj.exists_mem_edgeCut (P := {0, 2}) (by simp) (by simp)
  rw [forest_batch, hmsf] at hfF
  have hf2 : f ≠ 2 := by
    rintro rfl
    exact two_notMem_declared (by simpa [st] using msf_subset w hfF)
  obtain ⟨a, b, hab, ha, hb⟩ := Graph.mem_edgeCut_iff.1 hcut
  change ends f = s(a, b) at hab
  fin_cases f
  · simp only [ends, Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ha hb
  · simp only [ends, Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ha hb
  · exact hf2 rfl

/-- Lemma 3.2 gives both ends of edge `2` spokes no heavier than it. -/
theorem spokes : ∃ su sv, res.state.spoke 0 = some su ∧ res.state.spoke 1 = some sv ∧
    max (w su) (w sv) ≤ w 2 :=
  (supported_or_spokes_batch hw htest (by norm_num) hB hmsf (mem_univ 2)
    (fun h => not_adm_of_mem_rejected_batch hw htest h trivial) rfl).resolve_left
    two_not_supported

/-- The spoke of an end of edge `2` is a declared edge at that end other than `2`. -/
theorem spoke_eq {v : Fin 4} {s e : Fin 3} (hs : res.state.spoke v = some s)
    (hother : ∀ f : Fin 3, v ∈ ends f → f = e ∨ f = 2) : s = e := by
  rcases spoke_batch_eq_or_mem_declared hs with h | h
  · simp [st] at h
  · rcases hother s (by simpa [st] using hinv.mem_ends_spoke v s hs) with h' | rfl
    · exact h'
    · exact absurd h two_notMem_declared

/-- Vertex `0` gets the spoke `0`, to the new portal `2`. -/
example : res.state.spoke 0 = some 0 ∧ res.state.proj 0 = 2 ∧ 2 ∈ res.newPortals ∧
    Supported ends w ↑res.state.forest 0 := by
  obtain ⟨su, -, hsu, -⟩ := spokes
  obtain rfl : su = 0 := spoke_eq hsu (by decide)
  have hproj : res.state.proj 0 = 2 := by
    rw [State.proj_of_spoke_eq_some hsu, ends_batch]
    exact otherEnd_mk (v := 0) (x := 2)
  have hport := hinv.proj_mem_portals 0 0 hsu
  rw [hproj, portals_batch] at hport
  exact ⟨hsu, hproj, by simpa [st] using hport, by
    have h := hinv.spoke_supported 0 0 hsu
    rw [ends_batch] at h
    exact h⟩

/-- Vertex `1` gets the spoke `1`, to the new portal `3`. -/
example : res.state.spoke 1 = some 1 ∧ res.state.proj 1 = 3 ∧ 3 ∈ res.newPortals ∧
    Supported ends w ↑res.state.forest 1 := by
  obtain ⟨-, sv, -, hsv, -⟩ := spokes
  obtain rfl : sv = 1 := spoke_eq hsv (by decide)
  have hproj : res.state.proj 1 = 3 := by
    rw [State.proj_of_spoke_eq_some hsv, ends_batch]
    exact otherEnd_mk (v := 1) (x := 3)
  have hport := hinv.proj_mem_portals 1 1 hsv
  rw [hproj, portals_batch] at hport
  exact ⟨hsv, hproj, by simpa [st] using hport, by
    have h := hinv.spoke_supported 1 1 hsv
    rw [ends_batch] at h
    exact h⟩

end Spokes

end CslibFrontierTests.MSFCertificateBatch
end

/-! ## MSFCertificateCorrectness.lean -/

section
namespace CslibFrontierTests.MSFCertificateCorrectness

open Cslib Cslib.Query Cslib.Query.Certificate Cslib.Multigraph Finset

/-- The ends of the four edges: triangle `0, 1, 2` and self-loop `3` at `2`. -/
def ends : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(0, 2)
  | 3 => s(2, 2)

/-- Weights: the index of the edge. -/
def w : Fin 4 → ℕ := Fin.val

theorem levelT_sq_pos {γ : ℕ} (hγ : 0 < γ) (d : ℕ+) : 0 < levelT γ d ^ 2 := by
  have := d.pos
  simp only [levelT]
  positivity

/-- The root instance: all four edges on the three vertices. -/
abbrev root : Instance (Fin 3) (Fin 4) := Instance.root univ ends univ

theorem root_wellFormed : root.WellFormed :=
  Instance.wellFormed_root fun _ _ _ _ => mem_univ _

theorem hw : Function.Injective w := Fin.val_injective

theorem hS : ∀ e ∈ (univ : Finset (Fin 4)), ∀ v ∈ ends e, v ∈ (univ : Finset (Fin 3)) :=
  fun _ _ _ _ => mem_univ _

/-- `γ = 2`, every edge in round `0`, every estimate *find*, and `msf` as the exact call. -/
noncomputable def cfg : Config (Fin 3) (Fin 4) where
  γ := 2
  sched inst _ := ⟨0, levelT_sq_pos Nat.zero_lt_two inst.level⟩
  est _ _ _ := pure fun _ => .find
  msfSub ends S := pure (msf ends w S)

theorem hmsf : cfg.ExactMsf w := fun _ _ => rfl

theorem levelT_root : levelT cfg.γ root.level = 2 := by
  simp [cfg, levelT]

/-- No vertex has a spoke at the start of rounds `0` to `4`: there are no portals. -/
theorem spoke_eq_none {j : ℕ} (hj : j ≤ 4) (v : Fin 3) :
    (snapshot cfg (LEQuery.keyOracle w) root j).state.spoke v = none := by
  rcases hs : (snapshot cfg (LEQuery.keyOracle w) root j).state.spoke v with _ | s
  · rfl
  · have hinv := (invariant_snapshot hw hmsf root_wellFormed j).state
    have hP := card_portals_snapshot_mul_le cfg (LEQuery.keyOracle w) root j
    rw [levelT_root] at hP
    have hr : levelR cfg.γ root.level = 64 := by simp [levelR, levelT, cfg]
    have h3 : #root.vertices = 3 := by simp
    rw [hr, h3] at hP
    have hj2 : j / 2 ≤ 2 := by omega
    have h0 : #(snapshot cfg (LEQuery.keyOracle w) root j).state.portals = 0 := by
      have := Nat.mul_le_mul_left (2 * 3) hj2
      omega
    have := hinv.proj_mem_portals v s hs
    rw [card_eq_zero.1 h0] at this
    simp at this

/-- Every edge prefers *find* at the start of rounds `0` to `4`. -/
theorem prefSeq_eq_find {j : ℕ} (hj : j ≤ 4) (e : Fin 4) : prefSeq cfg w root e j = .find := by
  rw [prefSeq_eq, pref_eq_find_iff]
  refine prefersFind_of_not_projectable fun hp => ?_
  have := hp.isSome_spoke (Sym2.out_fst_mem _)
  rw [spoke_eq_none hj] at this
  simp at this

/-- No edge has an error at the root. -/
theorem not_hasError_root (e : Fin 4) : ¬HasError cfg w root e := by
  have hsched : (cfg.sched root e : ℕ) = 0 := rfl
  rw [hasError_iff, hsched, levelT_root]
  rintro (hbad | hest)
  · rcases hbad with ⟨h, -⟩ | ⟨-, h⟩
    · rw [prefSeq_eq_find (by omega)] at h
      cases h
    · have := h 2 (by norm_num) (by norm_num)
      rw [prefSeq_eq_find (by omega)] at this
      cases this
  · rw [prefSeq_eq] at hest
    refine ne_of_maskAction_ne hest ?_
    rw [← prefSeq_eq, prefSeq_eq_find (by omega)]
    rfl

/-- The children of the root receive no edge. -/
theorem edges_child_root (i : ℕ) : (child cfg (LEQuery.keyOracle w) root i).edges = ∅ := by
  rw [edges_child]
  refine filter_false_of_mem fun e he h => ?_
  have hi : i = 0 := (mem_filter.1 he).2.symm
  subst hi
  have hpref : pref w (snapshot cfg (LEQuery.keyOracle w) root 0).state e = .find := by
    rw [← prefSeq_eq]; exact prefSeq_eq_find (by norm_num) e
  have hne : estimate cfg (LEQuery.keyOracle w) root 0 e ≠
      pref w (snapshot cfg (LEQuery.keyOracle w) root 0).state e := by
    rw [h, hpref]; decide
  exact ne_of_maskAction_ne hne (by rw [hpref]; rfl)

/-- **Lemma 3.7 applies**: no error occurs in any call, so every edge of the triangle and the
self-loop is supported by the returned forest. -/
example (e : Fin 4) :
    Supported ends w
      ↑((certificate cfg root).eval (LEQuery.keyOracle w)).forest e := by
  refine supported_certificate_root_of_forall_not_hasError hw hmsf hS (mem_univ e) ?_
  intro c hc he
  have hS0 : root.edges ≠ ∅ := ne_empty_of_mem (mem_univ (0 : Fin 4))
  rw [calls_eq] at hc
  simp only [hS0, ↓reduceIte, List.mem_cons, List.mem_flatMap, List.mem_range] at hc
  rcases hc with rfl | ⟨i, -, hci⟩
  · exact not_hasError_root e
  · split at hci
    · rw [calls_eq, edges_child_root] at hci
      simp only [↓reduceIte, List.mem_singleton] at hci
      subst hci
      rw [edges_child_root] at he
      simp at he
    · simp at hci

end CslibFrontierTests.MSFCertificateCorrectness
end

/-! ## MSFCertificateErrors.lean -/

section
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
end
