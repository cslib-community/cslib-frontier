/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation

/-!
# Polynomial-time connected-component equality contraction

This module implements deterministic minimum-label propagation `eqRepTable m edges` on vertex set
`{0, …, m - 1}` for an undirected list of equality edges `edges : List (ℕ × ℕ)`. Out-of-range
endpoints (`≥ m`) are ignored, edges are treated symmetrically, and `m` relaxation rounds assign
each vertex `u < m` the minimum vertex in its connected component.

This provides the equality-elimination step used by finite-domain primitive-positive gadget
replacement and core-with-constants reductions ([Chen2006CSP], Proposition 3.9, arXiv v1, p. 8;
[Bodirsky2026], Lemma 17.2 in Section 15.3 and Lemma 17.3 in Section 17.1, arXiv v3 HTML).

## Main definitions

* `Cslib.Complexity.FinCSP.EdgeAdj`: undirected in-range adjacency relation on `{0, …, m - 1}`.
* `Cslib.Complexity.FinCSP.eqRepTable`: deterministic `m`-round minimum-label representative table.

## Main results

* `Cslib.Complexity.FinCSP.edgeAdj_eqvGen_congr`: congruence of any function along connected
  components of `EdgeAdj`.
* `Cslib.Complexity.FinCSP.eqRepTable_length`, `Cslib.Complexity.FinCSP.eqRepTable_getD_lt`,
  `Cslib.Complexity.FinCSP.eqRepTable_getD_eqvGen`: length, range, and connected-component
  invariants of `eqRepTable`.
* `Cslib.Complexity.FinCSP.eqRepTable_getD_eq_iff`: exact soundness and completeness characterizing
  equal representatives by connected components of `EdgeAdj`.
* `Cslib.Complexity.FinCSP.computableInPolyTime_eqRepTable`: native polynomial-time computability
  of `eqRepTable` under unary vertex and edge encodings.
-/

public section

namespace Cslib.Complexity.FinCSP

open Turing.MultiTapeTM

/-- Undirected adjacency relation on `{0, …, m - 1}` induced by an edge list `edges`.
Endpoints `≥ m` are excluded. -/
@[expose] def EdgeAdj (m : ℕ) (edges : List (ℕ × ℕ)) (u w : ℕ) : Prop :=
  u < m ∧ w < m ∧ ((u, w) ∈ edges ∨ (w, u) ∈ edges)

/-- Any function constant across every edge of `EdgeAdj m edges` is constant across every
connected component of `EdgeAdj m edges`. -/
theorem edgeAdj_eqvGen_congr {m : ℕ} {edges : List (ℕ × ℕ)} {α : Type*} (val : ℕ → α)
    (h : ∀ u w, EdgeAdj m edges u w → val u = val w)
    {u w : ℕ} (heqv : Relation.EqvGen (EdgeAdj m edges) u w) :
    val u = val w := by
  induction heqv with
  | rel _ _ hr => exact h _ _ hr
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Connected-component representative table computed by `m` rounds of minimum-label propagation
on `{0, …, m - 1}` along undirected edges `edges` (ignoring endpoints `≥ m`). -/
@[expose] def eqRepTable (m : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  let step (rep : List ℕ) : List ℕ :=
    (List.range rep.length).map fun u ↦
      edges.foldl (fun best e ↦
        if e.1 == u then
          if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
        else if e.2 == u then
          if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
        else best) (rep.getD u 0)
  step^[m] (List.range m)

/-- Single-edge relaxation step used inside `eqStep`. -/
private def relaxEdge (rep : List ℕ) (u best : ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.1 == u then
    if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
  else if e.2 == u then
    if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
  else best

/-- One round of minimum-label propagation for `edges` on `{0, …, rep.length - 1}`. -/
private def eqStep (edges : List (ℕ × ℕ)) (rep : List ℕ) : List ℕ :=
  (List.range rep.length).map fun u ↦ edges.foldl (relaxEdge rep u) (rep.getD u 0)

private theorem relaxEdge_le (rep : List ℕ) (u best : ℕ) (e : ℕ × ℕ) :
    relaxEdge rep u best e ≤ best := by
  unfold relaxEdge
  split_ifs <;> simp

private theorem foldl_relaxEdge_le (rep : List ℕ) (u : ℕ) (es : List (ℕ × ℕ)) (init : ℕ) :
    es.foldl (relaxEdge rep u) init ≤ init := by
  induction es generalizing init with
  | nil => exact le_rfl
  | cons e tl ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (relaxEdge_le rep u init e)

private theorem eqStep_length (edges : List (ℕ × ℕ)) (rep : List ℕ) :
    (eqStep edges rep).length = rep.length := by
  simp [eqStep]

private theorem eqStep_getD_le_init (edges : List (ℕ × ℕ)) (rep : List ℕ) (u : ℕ)
    (hu : u < rep.length) :
    (eqStep edges rep).getD u 0 ≤ rep.getD u 0 := by
  have hlt : u < (eqStep edges rep).length := by simpa [eqStep_length] using hu
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [eqStep, List.getElem_map, List.getElem_range]
  exact foldl_relaxEdge_le rep u edges _

private theorem eqStep_getD_le_neighbor (edges : List (ℕ × ℕ)) (rep : List ℕ) {u w : ℕ}
    (hu : u < rep.length)
    (he : (u, w) ∈ edges ∨ (w, u) ∈ edges) (hw : w < rep.length) :
    (eqStep edges rep).getD u 0 ≤ rep.getD w 0 := by
  have hlt : u < (eqStep edges rep).length := by simpa [eqStep_length] using hu
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [eqStep, List.getElem_map, List.getElem_range]
  have hmem : ∀ (es : List (ℕ × ℕ)) (init : ℕ),
      ((u, w) ∈ es ∨ (w, u) ∈ es) →
      es.foldl (relaxEdge rep u) init ≤ rep.getD w 0 := by
    intro es
    induction es with
    | nil => intro _ h; simp at h
    | cons e tl ih =>
      intro init h
      rw [List.foldl_cons]
      rcases h with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | htl
        · refine (foldl_relaxEdge_le rep u tl _).trans ?_
          simp [relaxEdge, hw]
        · exact ih _ (Or.inl htl)
      · rcases List.mem_cons.mp h2 with rfl | htl
        · refine (foldl_relaxEdge_le rep u tl _).trans ?_
          by_cases hwu : w = u
          · subst hwu; simp [relaxEdge, hw]
          · simp [relaxEdge, beq_false_of_ne hwu, hw]
        · exact ih _ (Or.inr htl)
  exact hmem edges _ he

private theorem eqStep_equiv (m : ℕ) (rep : List ℕ) (edges : List (ℕ × ℕ))
    (hlen : rep.length = m)
    (heq : ∀ k < m, Relation.EqvGen (EdgeAdj m edges) k (rep.getD k 0))
    (hbd : ∀ k < m, rep.getD k 0 < m)
    {u : ℕ} (hu : u < m) :
    Relation.EqvGen (EdgeAdj m edges) u ((eqStep edges rep).getD u 0) ∧
    (eqStep edges rep).getD u 0 < m := by
  have hu' : u < rep.length := hlen.symm ▸ hu
  have hlt : u < (eqStep edges rep).length := by simpa [eqStep_length] using hu'
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [eqStep, List.getElem_map, List.getElem_range]
  have hinv : ∀ (es : List (ℕ × ℕ)) (acc : ℕ),
      (∀ e ∈ es, e ∈ edges) →
      Relation.EqvGen (EdgeAdj m edges) u acc → acc < m →
      Relation.EqvGen (EdgeAdj m edges) u (es.foldl (relaxEdge rep u) acc) ∧
      es.foldl (relaxEdge rep u) acc < m := by
    intro es
    induction es with
    | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
    | cons e tl ih =>
      rcases e with ⟨e1, e2⟩
      intro acc hsub h1 h2
      have heMem : (e1, e2) ∈ edges := hsub (e1, e2) (List.mem_cons_self ..)
      have htlSub : ∀ x ∈ tl, x ∈ edges := fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)
      rw [List.foldl_cons]
      unfold relaxEdge
      split_ifs with h1e h2lt h2e h1lt
      · have he1 : e1 = u := beq_iff_eq.mp h1e
        have he2 : e2 < m := hlen ▸ of_decide_eq_true h2lt
        rcases le_total acc (rep.getD e2 0) with hle | hle
        · rw [min_eq_left hle]; exact ih acc htlSub h1 h2
        · rw [min_eq_right hle]
          have hadj : EdgeAdj m edges u e2 := ⟨hu, he2, Or.inl (he1 ▸ heMem)⟩
          exact ih _ htlSub (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ hadj) (heq e2 he2)) (hbd e2 he2)
      · exact ih acc htlSub h1 h2
      · have he2 : e2 = u := beq_iff_eq.mp h2e
        have he1 : e1 < m := hlen ▸ of_decide_eq_true h1lt
        rcases le_total acc (rep.getD e1 0) with hle | hle
        · rw [min_eq_left hle]; exact ih acc htlSub h1 h2
        · rw [min_eq_right hle]
          have hadj : EdgeAdj m edges u e1 := ⟨hu, he1, Or.inr (he2 ▸ heMem)⟩
          exact ih _ htlSub (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ hadj) (heq e1 he1)) (hbd e1 he1)
      · exact ih acc htlSub h1 h2
      · exact ih acc htlSub h1 h2
  exact hinv edges (rep.getD u 0) (fun _ h ↦ h) (heq u hu) (hbd u hu)

private theorem eqRepTable_iter_props (m : ℕ) (edges : List (ℕ × ℕ)) (t : ℕ) :
    ((eqStep edges)^[t] (List.range m)).length = m ∧
    (∀ u < m, ((eqStep edges)^[t] (List.range m)).getD u 0 < m) ∧
    (∀ u < m, Relation.EqvGen (EdgeAdj m edges) u
      (((eqStep edges)^[t] (List.range m)).getD u 0)) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨by simp, ?_, ?_⟩
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
      exact hu
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
      exact Relation.EqvGen.refl u
  | succ t ih =>
    obtain ⟨hlen, hbd, heqv⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [eqStep_length, hlen], ?_, ?_⟩
    · intro u hu
      exact (eqStep_equiv m ((eqStep edges)^[t] (List.range m)) edges hlen heqv hbd hu).2
    · intro u hu
      exact (eqStep_equiv m ((eqStep edges)^[t] (List.range m)) edges hlen heqv hbd hu).1

private theorem eqRepTable_iter_mono (m : ℕ) (edges : List (ℕ × ℕ)) {u : ℕ} (hu : u < m)
    (t k : ℕ) :
    ((eqStep edges)^[t + k] (List.range m)).getD u 0 ≤
      ((eqStep edges)^[t] (List.range m)).getD u 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    have hlen := (eqRepTable_iter_props m edges (t + k)).1
    exact (eqStep_getD_le_init edges _ u (hlen.symm ▸ hu)).trans ih

/-- Undirected simple graph on `Fin m` induced by the in-range edges of `edges`. -/
private def edgeGraph (m : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem eqRepTable_iter_walk (m : ℕ) (edges : List (ℕ × ℕ)) {u v : Fin m}
    (p : (edgeGraph m edges).Walk u v) :
    ((eqStep edges)^[p.length] (List.range m)).getD u.val 0 ≤ v.val := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.length_nil, Function.iterate_zero, id_eq,
      List.getD_eq_getElem _ _ (by simp), List.getElem_range]
  | @cons u w v hadj p ih =>
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply']
    have hlen := (eqRepTable_iter_props m edges p.length).1
    exact (eqStep_getD_le_neighbor edges _ (hlen.symm ▸ u.isLt) hadj.2
      (hlen.symm ▸ w.isLt)).trans ih

private theorem eqvGen_edgeAdj_lt_iff {m : ℕ} {edges : List (ℕ × ℕ)} {u w : ℕ}
    (heqv : Relation.EqvGen (EdgeAdj m edges) u w) : u < m ↔ w < m := by
  induction heqv with
  | rel _ _ hr => exact ⟨fun _ ↦ hr.2.1, fun _ ↦ hr.1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem eqvGen_edgeAdj_reachable {m : ℕ} {edges : List (ℕ × ℕ)} {u w : ℕ}
    (heqv : Relation.EqvGen (EdgeAdj m edges) u w) (hu : u < m) (hw : w < m) :
    (edgeGraph m edges).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  induction heqv with
  | rel a b hr =>
    by_cases hab : a = b
    · subst hab; exact .rfl
    · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hab (congrArg Fin.val h), hr.2.2⟩
  | refl _ => exact .rfl
  | symm _ _ _ ih => exact (ih hw hu).symm
  | trans _ _ _ hab _ ih₁ ih₂ =>
    have hb := (eqvGen_edgeAdj_lt_iff hab).mp hu
    exact (ih₁ hu hb).trans (ih₂ hb hw)

/-- The representative table `eqRepTable m edges` has length `m`. -/
@[simp] theorem eqRepTable_length (m : ℕ) (edges : List (ℕ × ℕ)) :
    (eqRepTable m edges).length = m :=
  (eqRepTable_iter_props m edges m).1

/-- Every in-range entry of `eqRepTable m edges` is strictly less than `m`. -/
theorem eqRepTable_getD_lt (m : ℕ) (edges : List (ℕ × ℕ)) {u : ℕ} (hu : u < m) :
    (eqRepTable m edges).getD u 0 < m :=
  (eqRepTable_iter_props m edges m).2.1 u hu

/-- Every vertex `u < m` lies in the same connected component of `EdgeAdj m edges` as its
representative in `eqRepTable m edges`. -/
theorem eqRepTable_getD_eqvGen (m : ℕ) (edges : List (ℕ × ℕ)) {u : ℕ} (hu : u < m) :
    Relation.EqvGen (EdgeAdj m edges) u ((eqRepTable m edges).getD u 0) :=
  (eqRepTable_iter_props m edges m).2.2 u hu

/-- After `m` rounds of minimum-label propagation, two vertices `u, w < m` receive the same
representative iff they lie in the same connected component of `edges`. -/
theorem eqRepTable_getD_eq_iff (m : ℕ) (edges : List (ℕ × ℕ)) {u w : ℕ}
    (hu : u < m) (hw : w < m) :
    (eqRepTable m edges).getD u 0 = (eqRepTable m edges).getD w 0 ↔
      Relation.EqvGen (EdgeAdj m edges) u w := by
  constructor
  · intro heq
    have h1 := eqRepTable_getD_eqvGen m edges hu
    have h2 := eqRepTable_getD_eqvGen m edges hw
    rw [heq] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro heqv
    have hle : ∀ a b : ℕ, a < m → b < m → Relation.EqvGen (EdgeAdj m edges) a b →
        (eqRepTable m edges).getD a 0 ≤ (eqRepTable m edges).getD b 0 := by
      intro a b ha hb hab
      have hrb : (eqRepTable m edges).getD b 0 < m := eqRepTable_getD_lt m edges hb
      have hconn : Relation.EqvGen (EdgeAdj m edges) a ((eqRepTable m edges).getD b 0) :=
        Relation.EqvGen.trans _ _ _ hab (eqRepTable_getD_eqvGen m edges hb)
      obtain ⟨p, hp⟩ := (eqvGen_edgeAdj_reachable hconn ha hrb).exists_isPath
      have hlen : p.length ≤ m := (Fintype.card_fin m ▸ hp.length_lt).le
      have hmono := eqRepTable_iter_mono m edges ha p.length (m - p.length)
      rw [Nat.add_sub_cancel' hlen] at hmono
      exact hmono.trans (eqRepTable_iter_walk m edges p)
    exact le_antisymm (hle u w hu hw heqv) (hle w u hw hu (Relation.EqvGen.symm _ _ heqv))

/-- Computing the connected-component representative table `eqRepTable` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_eqRepTable {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {edges : α → List (ℕ × ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun x ↦ eqRepTable (m x) (edges x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List ℕ ↦ eqStep p.1 p.2)
      (encProd (encList (encProd encUnary encUnary)) (encList encUnary))
      (encList encUnary) := by
    unfold eqStep
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    let Par := (List (ℕ × ℕ) × List ℕ) × ℕ
    let encPar : Par ↪ List Bool :=
      encProd (encProd (encList (encProd encUnary encUnary)) (encList encUnary)) encUnary
    have hinner : ComputableInPolyTime
        (fun z : (((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) ↦
          relaxEdge z.1.1.1.2 z.1.1.2 z.1.2 z.2)
        (encProd (encProd encPar encUnary) (encProd encUnary encUnary)) encUnary := by
      unfold relaxEdge
      fun_prop
    exact ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encProd encUnary encUnary) (encL := encList (encProd encUnary encUnary))
      (encB := encUnary) (encP := encPar)
      (step := fun (q : Par) (best : ℕ) (e : ℕ × ℕ) ↦ relaxEdge q.1.2 q.2 best e)
      ComputableInPolyTime.id' (by fun_prop) (by fun_prop) hinner
      (growth := fun _ ↦ 0) (.const 0) (fun q state e _ ↦ by
        simpa [encUnary_apply, List.length_replicate] using relaxEdge_le q.1.2 q.2 state e)
  refine (ComputableInPolyTime.iterateWith_spec
    (encPar := encList (encProd encUnary encUnary)) (encState := encList encUnary)
    hedges hm (ComputableInPolyTime.range.comp hm) hstep
    (fun x _ state ↦ state.length = m x ∧ ∀ k < m x, state.getD k 0 < m x)
    (fun x ↦ ⟨by simp, fun k hk ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa using hk)]
      simpa using hk⟩)
    (fun x _ state _ ⟨hlen, hbd⟩ ↦ ⟨by rw [eqStep_length, hlen], fun k hk ↦
      (eqStep_getD_le_init (edges x) state k (hlen.symm ▸ hk)).trans_lt (hbd k hk)⟩)
    (size := fun x ↦ m x * (2 * m x + 1))
    (hm.polyBounded.mul ((PolyBounded.const 2 |>.mul hm.polyBounded).add (.const 1)))
    (fun x _ state _ ⟨hlen, hbd⟩ ↦ by
      have hle := length_encList_le encUnary state (b := m x) fun a ha ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        have := hbd k (hlen ▸ hk)
        rw [List.getD_eq_getElem _ _ hk] at this
        simpa using this.le
      simpa [hlen] using hle)).1

end Cslib.Complexity.FinCSP
