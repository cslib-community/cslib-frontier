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
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Polynomial-time connected-component equality contraction

This module implements deterministic minimum-label propagation `eqRepTable m edges` on vertex set
`{0, …, m - 1}` for an undirected list of equality edges `edges : List (ℕ × ℕ)`. Out-of-range
endpoints (`≥ m`) are ignored, edges are treated symmetrically, and `m` relaxation rounds assign
each vertex `u < m` the minimum vertex in its connected component.

This provides the equality-elimination step used by finite-domain primitive-positive gadget
replacement and core-with-constants reductions ([Chen2006CSP], Proposition 3.9, arXiv v1, p. 8;
[Bodirsky2026], Lemma 17.2 and Lemma 17.3, arXiv v3 HTML, Section 17).

## Main definitions

* `Cslib.Complexity.FinCSP.EdgeAdj`: undirected in-range adjacency relation on `{0, …, m - 1}`.
* `Cslib.Complexity.FinCSP.eqRepTable`: deterministic `m`-round minimum-label representative table.

## Main results

* `Cslib.Complexity.FinCSP.edgeAdj_eqvGen_congr`: congruence of any function along connected
  components of `EdgeAdj`.
* `Cslib.Complexity.FinCSP.eqRepTable_props`: length, range, equivalence, and monotonicity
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

private theorem eqRepTable_eq_iterate (m : ℕ) (edges : List (ℕ × ℕ)) :
    eqRepTable m edges = (eqStep edges)^[m] (List.range m) :=
  rfl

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
      (((eqStep edges)^[t] (List.range m)).getD u 0)) ∧
    (∀ u < m, ((eqStep edges)^[t] (List.range m)).getD u 0 ≤ u) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
      exact hu
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
      exact Relation.EqvGen.refl u
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
  | succ t ih =>
    obtain ⟨hlen, hbd, heqv, hle⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [eqStep_length, hlen], ?_, ?_, ?_⟩
    · intro u hu
      exact (eqStep_equiv m ((eqStep edges)^[t] (List.range m)) edges hlen heqv hbd hu).2
    · intro u hu
      exact (eqStep_equiv m ((eqStep edges)^[t] (List.range m)) edges hlen heqv hbd hu).1
    · intro u hu
      exact (eqStep_getD_le_init edges _ u (hlen.symm ▸ hu)).trans (hle u hu)

private theorem eqRepTable_iter_path (m : ℕ) (edges : List (ℕ × ℕ)) (t : ℕ) :
    ∀ u w : ℕ, u < m → w < m →
      ∀ (path : List ℕ), path.length ≤ t →
        (∀ x ∈ path, x < m) →
        (match path with
         | [] => u = w
         | p => p.head? = some u ∧ p.getLast? = some w ∧
             ∀ i (hi : i + 1 < p.length), EdgeAdj m edges p[i] p[i + 1]) →
        ((eqStep edges)^[t] (List.range m)).getD u 0 ≤ w := by
  induction t with
  | zero =>
    intro u w hu _ path hplen _ hpath
    have hnil : path = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hplen)
    subst hnil
    dsimp at hpath
    subst hpath
    exact (eqRepTable_iter_props m edges 0).2.2.2 u hu
  | succ t ih =>
    intro u w hu hw path hplen hmem hpath
    cases path with
    | nil =>
      dsimp at hpath
      subst hpath
      exact (eqRepTable_iter_props m edges (t + 1)).2.2.2 u hu
    | cons a rest =>
      cases rest with
      | nil =>
        have hau : a = u := Option.some.inj hpath.1
        have haw : a = w := Option.some.inj hpath.2.1
        subst hau; subst haw
        exact (eqRepTable_iter_props m edges (t + 1)).2.2.2 a hu
      | cons b tl =>
        have hau : a = u := Option.some.inj hpath.1
        rcases hau with rfl
        have hb : b < m := hmem b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hadj : EdgeAdj m edges a b := hpath.2.2 0 (by simp)
        have hlenB : (b :: tl).length ≤ t := by
          simp only [List.length_cons] at hplen ⊢; omega
        have hstepB : ((eqStep edges)^[t] (List.range m)).getD b 0 ≤ w :=
          ih b w hb hw (b :: tl) hlenB
            (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
            ⟨rfl, by simpa using hpath.2.1, fun i hi ↦ hpath.2.2 (i + 1) (by simpa using hi)⟩
        have hprops := eqRepTable_iter_props m edges t
        have hstepU : ((eqStep edges)^[t + 1] (List.range m)).getD a 0 ≤
            ((eqStep edges)^[t] (List.range m)).getD b 0 := by
          rw [Function.iterate_succ_apply']
          exact eqStep_getD_le_neighbor edges _ (hprops.1.symm ▸ hu) hadj.2.2
            (hprops.1.symm ▸ hb)
        exact hstepU.trans hstepB

private theorem exists_short_path_of_eqvGen {m : ℕ} {edges : List (ℕ × ℕ)} {u w : ℕ}
    (hu : u < m) (hw : w < m) (heqv : Relation.EqvGen (EdgeAdj m edges) u w) :
    ∃ path : List ℕ, path.length ≤ m ∧ (∀ x ∈ path, x < m) ∧
      path.head? = some u ∧ path.getLast? = some w ∧
      ∀ i (hi : i + 1 < path.length), EdgeAdj m edges path[i] path[i + 1] := by
  classical
  have hsymm : ∀ x y, EdgeAdj m edges x y → EdgeAdj m edges y x :=
    fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩
  have hrt_all : ∀ a b, Relation.EqvGen (EdgeAdj m edges) a b →
      Relation.ReflTransGen (EdgeAdj m edges) a b := by
    intro a b h
    induction h with
    | rel _ _ hr => exact .single hr
    | refl _ => exact .refl
    | symm _ _ h' ih =>
      clear h'
      induction ih with
      | refl => exact .refl
      | tail _ hstep ih' => exact .head (hsymm _ _ hstep) ih'
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hrt : Relation.ReflTransGen (EdgeAdj m edges) u w := hrt_all u w heqv
  have hexPath_all : ∀ a b, a < m → b < m → Relation.ReflTransGen (EdgeAdj m edges) a b →
      ∃ path : List ℕ, (∀ x ∈ path, x < m) ∧
        path.head? = some a ∧ path.getLast? = some b ∧
        ∀ i (hi : i + 1 < path.length), EdgeAdj m edges path[i] path[i + 1] := by
    intro a b ha hb hrt'
    induction hrt' with
    | refl =>
      exact ⟨[a], fun x hx ↦ by simpa [List.mem_singleton.mp hx] using ha, rfl, rfl,
        fun i hi ↦ by simp at hi⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hmem, hhd, hlast, hstep⟩ := ih hbc.1
      refine ⟨p ++ [c], fun x hx ↦ ?_, ?_, by simp, fun i hi ↦ ?_⟩
      · rcases List.mem_append.mp hx with hp | hc
        · exact hmem x hp
        · simpa [List.mem_singleton.mp hc] using hbc.2.1
      · cases p with
        | nil => simp at hhd
        | cons _ _ => simpa using hhd
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < p.length
        · simpa [List.getElem_append_left (Nat.lt_of_succ_lt hlt),
            List.getElem_append_left hlt] using hstep i hlt
        · have hi' : i < p.length := by omega
          have hpne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlastElem : p[i] = b := by
            have hgb := Option.some.inj (hlast.symm.trans (List.getLast?_eq_some_getLast hpne))
            rw [hgb, List.getLast_eq_getElem]
            congr 1; omega
          simp only [List.getElem_append_left hi', hlastElem]
          have hright : (p ++ [c])[i + 1] = c := by
            rw [List.getElem_append_right (by omega)]
            have : i + 1 - p.length = 0 := by omega
            simp [this]
          simpa [hright] using hbc
  have hexPath := hexPath_all u w hu hw hrt
  let P : ℕ → Prop := fun k ↦ ∃ path : List ℕ, path.length = k ∧ (∀ x ∈ path, x < m) ∧
      path.head? = some u ∧ path.getLast? = some w ∧
      ∀ i (hi : i + 1 < path.length), EdgeAdj m edges path[i] path[i + 1]
  have hexP : ∃ k, P k := by
    obtain ⟨p, h1, h2, h3, h4⟩ := hexPath
    exact ⟨p.length, p, rfl, h1, h2, h3, h4⟩
  obtain ⟨path, hlen, hmem, hhd, hlast, hstep⟩ := Nat.find_spec hexP
  have hcut : ∀ (i j : Fin path.length), i.val < j.val → path[i.val] = path[j.val] → False := by
    intro i j hlt hij
    let p' := path.take i.val ++ path.drop j.val
    have hp'_len : p'.length < path.length := by
      simp only [p', List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left i.isLt.le]
      omega
    have hmem' : ∀ x ∈ p', x < m := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hmem x (List.mem_of_mem_take h1)
      · exact hmem x (List.mem_of_mem_drop h2)
    have hhd' : p'.head? = some u := by
      by_cases hi0 : i.val = 0
      · have h0 : path[0]'(by omega) = u := by
          cases path with
          | nil => simp at hhd
          | cons _ _ => simpa using Option.some.inj hhd
        have hjval : path[j.val] = u := by
          have := hij
          simp only [hi0] at this
          exact this.symm.trans h0
        simp [p', hi0, hjval]
      · have htne : path.take i.val ≠ [] := by
          intro he
          have := congrArg List.length he
          simp only [List.length_take, List.length_nil] at this
          omega
        rw [List.head?_append_of_ne_nil _ htne]
        cases path with
        | nil => simp at hhd
        | cons a tl =>
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          rw [hk, List.take_succ_cons]
          exact hhd
    have hlast' : p'.getLast? = some w := by
      have hdne : path.drop j.val ≠ [] := by
        intro he
        have := congrArg List.length he
        simp only [List.length_drop, List.length_nil] at this
        omega
      rw [List.getLast?_append_of_ne_nil _ hdne, List.getLast?_drop]
      simp [not_le.mpr j.isLt, hlast]
    have hstep' : ∀ r (hr : r + 1 < p'.length), EdgeAdj m edges p'[r] p'[r + 1] := by
      intro r hr
      have htlen : (path.take i.val).length = i.val := List.length_take_of_le i.isLt.le
      by_cases hr1 : r + 1 < i.val
      · have hr0 : r < i.val := by omega
        simp only [p', List.getElem_append_left (htlen.symm ▸ hr0),
          List.getElem_append_left (htlen.symm ▸ hr1), List.getElem_take]
        exact hstep r (by omega)
      · by_cases hr2 : r < i.val
        · have hreq : r + 1 = i.val := by omega
          have h1 : p'[r] = path[r]'(by omega) := by
            simp [p', List.getElem_append_left (htlen.symm ▸ hr2)]
          have h2 : p'[r + 1] = path[j.val] := by
            have hge : (path.take i.val).length ≤ r + 1 := by omega
            change (path.take i.val ++ path.drop j.val)[r + 1] = path[j.val]
            rw [List.getElem_append_right hge, List.getElem_drop]
            congr 1; omega
          rw [h1, h2, ← hij]
          simpa [hreq] using hstep r (by omega)
        · simp only [p', List.getElem_append_right (by omega : (path.take i.val).length ≤ r),
            List.getElem_append_right (by omega : (path.take i.val).length ≤ r + 1),
            List.getElem_drop, htlen]
          have hadd : j.val + (r + 1 - i.val) = (j.val + (r - i.val)) + 1 := by omega
          have hlt2 : j.val + (r - i.val) + 1 < path.length := by
            simp only [p', List.length_append, htlen, List.length_drop] at hr
            omega
          simpa [hadd] using hstep (j.val + (r - i.val)) hlt2
    exact Nat.find_min hexP (hlen ▸ hp'_len) ⟨p', rfl, hmem', hhd', hlast', hstep'⟩
  have hnodup : path.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hcut i j hlt hij
    · exact hcut j i hlt hij.symm
  have hlenLe : path.length ≤ m := by
    have hsub : path.toFinset ⊆ Finset.range m := fun x hx ↦
      Finset.mem_range.mpr (hmem x (List.mem_toFinset.mp hx))
    have hcard : path.length = path.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    exact hcard.le.trans ((Finset.card_le_card hsub).trans (by simp))
  exact ⟨path, hlenLe, hmem, hhd, hlast, hstep⟩

/-- Properties of the connected-component representative table `eqRepTable m edges`:
length `m`, values `< m`, equivalence in `EdgeAdj m edges`, and monotonicity `≤ u`. -/
theorem eqRepTable_props (m : ℕ) (edges : List (ℕ × ℕ)) :
    (eqRepTable m edges).length = m ∧
    (∀ u < m, (eqRepTable m edges).getD u 0 < m) ∧
    (∀ u < m, Relation.EqvGen (EdgeAdj m edges) u ((eqRepTable m edges).getD u 0)) ∧
    (∀ u < m, (eqRepTable m edges).getD u 0 ≤ u) :=
  eqRepTable_iter_props m edges m

/-- After `m` rounds of minimum-label propagation, two vertices `u, w < m` receive the same
representative iff they lie in the same connected component of `edges`. -/
theorem eqRepTable_getD_eq_iff (m : ℕ) (edges : List (ℕ × ℕ)) {u w : ℕ}
    (hu : u < m) (hw : w < m) :
    (eqRepTable m edges).getD u 0 = (eqRepTable m edges).getD w 0 ↔
      Relation.EqvGen (EdgeAdj m edges) u w := by
  have hprops := eqRepTable_props m edges
  constructor
  · intro heq
    have h1 := hprops.2.2.1 u hu
    have h2 := hprops.2.2.1 w hw
    rw [heq] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro heqv
    have hle : ∀ a b : ℕ, a < m → b < m → Relation.EqvGen (EdgeAdj m edges) a b →
        (eqRepTable m edges).getD a 0 ≤ (eqRepTable m edges).getD b 0 := by
      intro a b ha hb hab
      have hrb : (eqRepTable m edges).getD b 0 < m := hprops.2.1 b hb
      have hconn : Relation.EqvGen (EdgeAdj m edges) a ((eqRepTable m edges).getD b 0) :=
        Relation.EqvGen.trans _ _ _ hab (hprops.2.2.1 b hb)
      obtain ⟨path, hlen, hmem, hhd, hlast, hstep⟩ :=
        exists_short_path_of_eqvGen ha hrb hconn
      cases path with
      | nil => simp at hhd
      | cons x xs =>
        exact eqRepTable_iter_path m edges m a ((eqRepTable m edges).getD b 0)
          ha hrb (x :: xs) hlen hmem ⟨hhd, hlast, hstep⟩
    exact le_antisymm (hle u w hu hw heqv) (hle w u hw hu (Relation.EqvGen.symm _ _ heqv))

/-- Computing the connected-component representative table `eqRepTable` is polynomial-time. -/
theorem computableInPolyTime_eqRepTable {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {edges : α → List (ℕ × ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x ↦ eqRepTable (m x) (edges x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List ℕ ↦ eqStep p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) (encList encUnary))
      (encList encUnary) := by
    unfold eqStep
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    let Par := (List (ℕ × ℕ) × List ℕ) × ℕ
    let encPar : Par ↪ List Bool :=
      encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encUnary
    have hinner : ComputableInPolyTime
        (fun z : (((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) ↦
          relaxEdge z.1.1.1.2 z.1.1.2 z.1.2 z.2)
        (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) encUnary := by
      unfold relaxEdge
      fun_prop
    exact ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encPair encUnary encUnary) (encL := encList (encPair encUnary encUnary))
      (encB := encUnary) (encP := encPar)
      (step := fun (q : Par) (best : ℕ) (e : ℕ × ℕ) ↦ relaxEdge q.1.2 q.2 best e)
      ComputableInPolyTime.id' (by fun_prop) (by fun_prop) hinner
      (growth := fun _ ↦ 0) (.const 0) (fun q state e _ ↦ by
        simpa [encUnary_apply, List.length_replicate] using relaxEdge_le q.1.2 q.2 state e)
  refine (ComputableInPolyTime.iterateWith_spec
    (encPar := encList (encPair encUnary encUnary)) (encState := encList encUnary)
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
