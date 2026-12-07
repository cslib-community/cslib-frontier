/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import CslibFrontier.Logics.Propositional.Resolution.Regular
public import CslibFrontier.Logics.Propositional.Tseitin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Treewidth-parameterized regular Resolution upper bounds for Tseitin formulas

Dynamic-programming construction over a `SimpleGraph.NiceTreeDecomposition` building a
**regular** Resolution refutation (`Cslib.Logic.PL.CNF.ResolutionDAG` with `IsRegular`) of any
unsatisfiable Tseitin formula `Cslib.Logic.PL.CNF.tseitinFormula ends χ` after
[ItsyksonSmirnov2026] and [AlekhnovichRazborov2008]:

* For every subtree `T` of a `NiceTreeDecomposition` `N` of `Multigraph.toSimpleGraph ends`, let
  `U_T := T.subtreeVerts \ T.bag` be the forgotten vertices strictly below `T`, and let
  `∂(T) := Multigraph.edgeCut ends U_T` be the boundary edge cut leaving `U_T`.
* Bottom-up along `T`, the construction maintains a regular Resolution DAG prefix whose paths only
  resolve edges strictly internal to `U_T`, together with a derived subclause of
  `Clause.exclude (∂(T)) α` for every wrong-parity assignment `α` on `∂(T)`:
  - `leaf` and `introduce` add zero steps.
  - `join left right` adds zero resolution steps: disjointness of `U_left` and `U_right` forces
    `∂(left)` and `∂(right)` to be disjoint, so any wrong-parity assignment on `∂(left) ∪ ∂(right)`
    already has wrong parity on one child.
  - `forget v child` adds the vertex axioms `parityOnEq (incidence ends v) (χ v)` (at most `2 ^ Δ`
    clauses) and eliminates the shared edges `I = ∂(child) ∩ incidence ends v` by a binary
    resolution tree for each wrong-parity assignment on `∂(child) ∆ incidence ends v`, adding at
    most `2 ^ #(∂(child) ∪ incidence ends v)` resolution steps. Every edge in `∂(child) ∪ inc(v)`
    is incident to `child.bag`, so `#(∂(child) ∪ inc(v)) ≤ (N.width + 1) * Δ`.
* At the root of `N` (`N.bag_root : N.tree.bag = ∅`), `U_root = Finset.univ`, `∂(root) = ∅`, and
  odd total charge forces the unique assignment on `∅` to yield a node deriving `[]` with width
  at most `(N.width + 1) * Δ` and total DAG size at most
  `2 * Fintype.card V * 2 ^ ((N.width + 1) * Δ)`.

### Source → Lean mapping

* **Canonical models:** `Cslib.Logic.PL.CNF.tseitinFormula ends χ` over finite multigraphs
  `ends : E → Sym2 V` (`Cslib.Multigraph.incidence`, `Cslib.Multigraph.toSimpleGraph ends`) with
  odd total charge `parityOn Finset.univ χ = true`; `SimpleGraph.NiceTreeDecomposition` and
  `SimpleGraph.treewidth`; regular Resolution (`CNF.ResolutionDAG` with `IsRegular` /
  `CNF.RegularRefutableInSize`); and general Resolution width (`CNF.RefutableInWidth`).
* **Exact proved constants and degree dependence:** parameterized first by the exact active edge
  boundary `maxForgetBoundary ends N.tree` (size `≤ 2 * |V| * 2 ^ maxForgetBoundary ends N.tree`,
  width `≤ maxForgetBoundary ends N.tree`), specializing via `maxForgetBoundary ≤ (tw(G) + 1) * Δ`
  (where `Δ` bounds non-loop vertex degree `(incidence ends v).card`) to regular DAG size
  `≤ 2 * |V| * 2 ^ ((tw(G) + 1) * Δ)` and clause width `≤ (tw(G) + 1) * Δ`.

## Main definitions

* `Cslib.Logic.PL.Tseitin.forgottenVerts`: vertices strictly forgotten in a `NiceTree` subtree.
* `Cslib.Logic.PL.Tseitin.maxForgetBoundary`: maximum active edge-boundary cardinality across all
  `forget` nodes of a `NiceTree`.

## Main results

* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_and_width_of_niceTreeDecomposition`
* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_niceTreeDecomposition`
* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_treewidth`
* `Cslib.Logic.PL.Tseitin.refutableInWidth_of_treewidth`

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
* [M. Alekhnovich, A. A. Razborov, *Resolution Is Not Automatizable Unless W[P] Is
  Tractable*][AlekhnovichRazborov2008]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset SimpleGraph Cslib.Multigraph

section RegularDAGBuilder

variable {E : Type*} [DecidableEq E]

/-- Growing topologically-ordered Resolution DAG prefix (without a fixed root yet). -/
private structure RegDAGState (φ : CNF E) where
  size : ℕ
  step : (i : Fin size) → DAGStep E i.val
  valid : ∀ i : Fin size, DAGStepValid φ step i

/-- Paths of resolved pivot variables down from node `i` to an axiom leaf in a `RegDAGState`. -/
private inductive StatePath {φ : CNF E} (S : RegDAGState φ) : Fin S.size → List E → Prop
  | mem {i : Fin S.size} {c : Clause E} : S.step i = .mem c → StatePath S i []
  | resolve_left {i : Fin S.size} {v : E} {l r : Fin i.val} {vs : List E} :
      S.step i = .resolve v l r →
      StatePath S ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ vs →
      StatePath S i (v :: vs)
  | resolve_right {i : Fin S.size} {v : E} {l r : Fin i.val} {vs : List E} :
      S.step i = .resolve v l r →
      StatePath S ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ vs →
      StatePath S i (v :: vs)

private def RegDAGState.RegularIn {φ : CNF E} (S : RegDAGState φ) (allowed : Finset E) : Prop :=
  ∀ (i : Fin S.size) (vs : List E), StatePath S i vs → vs.Nodup ∧ ∀ e ∈ vs, e ∈ allowed

private theorem RegDAGState.RegularIn.mono {φ : CNF E} {S : RegDAGState φ}
    {A B : Finset E} (h : S.RegularIn A) (hAB : A ⊆ B) : S.RegularIn B :=
  fun i vs hp => ⟨(h i vs hp).1, fun e he => hAB ((h i vs hp).2 e he)⟩

private def RegDAGState.WidthLe {φ : CNF E} (S : RegDAGState φ) (w : ℕ) : Prop :=
  ∀ i : Fin S.size, (dagClause S.step i).width ≤ w

private theorem RegDAGState.WidthLe.mono {φ : CNF E} {S : RegDAGState φ}
    {w₁ w₂ : ℕ} (h : S.WidthLe w₁) (hw : w₁ ≤ w₂) : S.WidthLe w₂ :=
  fun i => (h i).trans hw

private def RegDAGState.empty (φ : CNF E) : RegDAGState φ where
  size := 0
  step i := Fin.elim0 i
  valid i := Fin.elim0 i

private theorem RegDAGState.empty_regularIn (φ : CNF E) (A : Finset E) :
    (RegDAGState.empty φ).RegularIn A :=
  fun i => Fin.elim0 i

private theorem RegDAGState.empty_widthLe (φ : CNF E) (w : ℕ) :
    (RegDAGState.empty φ).WidthLe w :=
  fun i => Fin.elim0 i

/-- Append one step `last` to `step₀`. -/
private def snocStep {m : ℕ} (step₀ : (i : Fin m) → DAGStep E i.val) (last : DAGStep E m) :
    (i : Fin (m + 1)) → DAGStep E i.val := fun i =>
  if hi : i.val < m then
    step₀ ⟨i.val, hi⟩
  else
    match last with
    | .mem c => .mem c
    | .resolve v l r => .resolve v ⟨l.val, by omega⟩ ⟨r.val, by omega⟩

private theorem dagClause_snocStep_lt {m : ℕ} (step₀ : (i : Fin m) → DAGStep E i.val)
    (last : DAGStep E m) (j : Fin (m + 1)) (hj : j.val < m) :
    dagClause (snocStep step₀ last) j = dagClause step₀ ⟨j.val, hj⟩ :=
  dagClause_eq_of_step_eq_lt (Nat.le_succ m) le_rfl (fun _ hi => dite_eq_left hi) j.val hj

private theorem dagStepValid_snocStep_lt {φ : CNF E} (S : RegDAGState φ) (last : DAGStep E S.size)
    (i : Fin (S.size + 1)) (hi : i.val < S.size) :
    DAGStepValid φ (snocStep S.step last) i :=
  dagStepValid_of_step_eq_lt le_rfl (Nat.le_succ S.size)
    (fun _ hk => by dsimp only [snocStep]; rw [dite_eq_left hk]) hi (S.valid ⟨i.val, hi⟩)

/-- Append an axiom leaf `c ∈ φ` to `S`. -/
private def RegDAGState.snocMem {φ : CNF E} (S : RegDAGState φ) (c : Clause E) (hc : c ∈ φ) :
    RegDAGState φ where
  size := S.size + 1
  step := snocStep S.step (.mem c)
  valid i := by
    by_cases hi : i.val < S.size
    · exact dagStepValid_snocStep_lt S (.mem c) i hi
    · have hs : snocStep S.step (.mem c) i = .mem c := by simp [snocStep, hi]
      simpa [DAGStepValid, hs] using hc

private theorem statePath_of_step_eq_lt {φ : CNF E} {S S' : RegDAGState φ}
    (hstep : ∀ (i : Fin S'.size) (hi : i.val < S.size), S'.step i = S.step ⟨i.val, hi⟩) :
    ∀ (i : Fin S'.size) (vs : List E), StatePath S' i vs →
      ∀ hi : i.val < S.size, StatePath S ⟨i.val, hi⟩ vs := by
  intro i vs hp
  induction hp with
  | @mem j c hm => intro hj; exact .mem ((hstep j hj).symm.trans hm)
  | @resolve_left j v l r vs hm _ ih =>
    intro hj
    exact .resolve_left ((hstep j hj).symm.trans hm) (ih (Nat.lt_trans l.isLt hj))
  | @resolve_right j v l r vs hm _ ih =>
    intro hj
    exact .resolve_right ((hstep j hj).symm.trans hm) (ih (Nat.lt_trans r.isLt hj))

private theorem RegDAGState.snocMem_regularIn {φ : CNF E} {S : RegDAGState φ} {c : Clause E}
    (hc : c ∈ φ) {A : Finset E} (hreg : S.RegularIn A) :
    (S.snocMem c hc).RegularIn A := by
  intro i vs hp
  by_cases hi : i.val < S.size
  · exact hreg ⟨i.val, hi⟩ vs (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) i vs hp hi)
  · have hs : (S.snocMem c hc).step i = .mem c := by simp [RegDAGState.snocMem, snocStep, hi]
    cases hp with
    | mem _ => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
    | resolve_left hm _ => rw [hs] at hm; cases hm
    | resolve_right hm _ => rw [hs] at hm; cases hm

private theorem RegDAGState.snocMem_widthLe {φ : CNF E} {S : RegDAGState φ} {c : Clause E}
    (hc : c ∈ φ) {w : ℕ} (hw : S.WidthLe w) (hcw : c.width ≤ w) :
    (S.snocMem c hc).WidthLe w := by
  intro i
  by_cases hi : i.val < S.size
  · dsimp only [RegDAGState.snocMem]
    rw [dagClause_snocStep_lt _ _ i hi]
    exact hw ⟨i.val, hi⟩
  · have hs : (S.snocMem c hc).step i = .mem c := by simp [RegDAGState.snocMem, snocStep, hi]
    rw [dagClause_mem _ hs]
    exact hcw

/-- Append a valid resolution step `.resolve e l r` to `S`. -/
private def RegDAGState.snocResolve {φ : CNF E} (S : RegDAGState φ) (e : E)
    (l r : Fin S.size) (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) : RegDAGState φ where
  size := S.size + 1
  step := snocStep S.step (.resolve e l r)
  valid i := by
    by_cases hi : i.val < S.size
    · exact dagStepValid_snocStep_lt S (.resolve e l r) i hi
    · have hs : snocStep S.step (.resolve e l r) i =
          .resolve e ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ := by simp [snocStep, hi]
      simp only [DAGStepValid, hs]
      rw [dagClause_snocStep_lt S.step _ _ l.isLt, dagClause_snocStep_lt S.step _ _ r.isLt]
      exact ⟨hl, hr⟩

private theorem statePath_snocResolve_last {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {i : Fin (S.snocResolve e l r hl hr).size}
    (hi : ¬ i.val < S.size) {vs : List E} (hp : StatePath (S.snocResolve e l r hl hr) i vs) :
    ∃ vs', vs = e :: vs' ∧ (StatePath S l vs' ∨ StatePath S r vs') := by
  have hs : (S.snocResolve e l r hl hr).step i =
      .resolve e ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ := by
    simp [RegDAGState.snocResolve, snocStep, hi]
  have hlift : ∀ {k : Fin i.val} {t : Fin S.size} {vs' : List E},
      k.val = t.val →
      StatePath (S.snocResolve e l r hl hr) ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩ vs' →
      StatePath S t vs' := by
    intro k t vs' hkt hp'
    have htmp := statePath_of_step_eq_lt (S := S) (S' := S.snocResolve e l r hl hr)
      (fun _ hj => dite_eq_left hj) _ vs' hp' (hkt ▸ t.isLt)
    have hfin : (⟨k.val, hkt ▸ t.isLt⟩ : Fin S.size) = t := Fin.ext hkt
    exact hfin ▸ htmp
  cases hp with
  | mem hm => rw [hs] at hm; cases hm
  | @resolve_left _ v l' r' vs' hm hp' =>
    rw [hs] at hm
    injection hm with hveq hleq _
    subst hveq
    exact ⟨vs', rfl, Or.inl (hlift (congrArg Fin.val hleq).symm hp')⟩
  | @resolve_right _ v l' r' vs' hm hp' =>
    rw [hs] at hm
    injection hm with hveq _ hreq
    subst hveq
    exact ⟨vs', rfl, Or.inr (hlift (congrArg Fin.val hreq).symm hp')⟩

private theorem RegDAGState.snocResolve_regularIn {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {A : Finset E}
    (hreg : S.RegularIn A) (he : e ∈ A)
    (hlnot : ∀ vs, StatePath S l vs → e ∉ vs)
    (hrnot : ∀ vs, StatePath S r vs → e ∉ vs) :
    (S.snocResolve e l r hl hr).RegularIn A := by
  intro i vs hp
  by_cases hi : i.val < S.size
  · exact hreg ⟨i.val, hi⟩ vs (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) i vs hp hi)
  · obtain ⟨vs', rfl, hch⟩ := statePath_snocResolve_last hl hr hi hp
    have hfinish : ∀ {t : Fin S.size} (hpath : StatePath S t vs'),
        e ∉ vs' → (e :: vs').Nodup ∧ ∀ x ∈ e :: vs', x ∈ A := by
      intro t hpath henot
      obtain ⟨hnd, hsub⟩ := hreg t vs' hpath
      refine ⟨List.nodup_cons.2 ⟨henot, hnd⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact he
      · exact hsub x hx'
    rcases hch with hpath | hpath
    · exact hfinish hpath (hlnot vs' hpath)
    · exact hfinish hpath (hrnot vs' hpath)

private theorem RegDAGState.snocResolve_widthLe {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {w : ℕ} (hw : S.WidthLe w)
    (hresw : ((dagClause S.step l).resolvent (dagClause S.step r) e).width ≤ w) :
    (S.snocResolve e l r hl hr).WidthLe w := by
  intro i
  by_cases hi : i.val < S.size
  · dsimp only [RegDAGState.snocResolve]
    rw [dagClause_snocStep_lt _ _ i hi]
    exact hw ⟨i.val, hi⟩
  · have hs : (S.snocResolve e l r hl hr).step i =
        .resolve e ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ := by
      simp [RegDAGState.snocResolve, snocStep, hi]
    rw [dagClause_resolve _ hs]
    dsimp only [RegDAGState.snocResolve]
    rw [dagClause_snocStep_lt S.step _ _ l.isLt, dagClause_snocStep_lt S.step _ _ r.isLt]
    exact hresw

/-- Disjoint concatenation of two `RegDAGState`s (shifting indices of `S₂` by `S₁.size`). -/
private def appendStep {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) :
    (i : Fin (m₁ + m₂)) → DAGStep E i.val := fun i =>
  if hi : i.val < m₁ then
    s₁ ⟨i.val, hi⟩
  else
    let j : Fin m₂ := ⟨i.val - m₁, by omega⟩
    match s₂ j with
    | .mem c => .mem c
    | .resolve v l r => .resolve v
        ⟨m₁ + l.val, by have := l.isLt; dsimp [j] at this; omega⟩
        ⟨m₁ + r.val, by have := r.isLt; dsimp [j] at this; omega⟩

private theorem dagClause_appendStep_left {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (i : Fin (m₁ + m₂)) (hi : i.val < m₁) :
    dagClause (appendStep s₁ s₂) i = dagClause s₁ ⟨i.val, hi⟩ :=
  dagClause_eq_of_step_eq_lt (Nat.le_add_right m₁ m₂) le_rfl (fun _ hk => dite_eq_left hk) i.val hi

omit [DecidableEq E] in
private theorem appendStep_right_mem {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) {i : Fin (m₁ + m₂)} (hi : ¬ (i.val < m₁))
    {c : Clause E} (h0 : s₂ ⟨i.val - m₁, by omega⟩ = .mem c) :
    appendStep s₁ s₂ i = .mem c := by
  dsimp only [appendStep]
  rw [dite_eq_right hi, h0]

omit [DecidableEq E] in
private theorem appendStep_right_resolve {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) {i : Fin (m₁ + m₂)} (hi : ¬ (i.val < m₁))
    {v : E} {l r : Fin (i.val - m₁)}
    (h0 : s₂ ⟨i.val - m₁, by omega⟩ = .resolve v l r) :
    appendStep s₁ s₂ i =
      .resolve v ⟨m₁ + l.val, by have := l.isLt; omega⟩ ⟨m₁ + r.val, by have := r.isLt; omega⟩ := by
  dsimp only [appendStep]
  rw [dite_eq_right hi, h0]

private theorem dagClause_appendStep_right {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (i : Fin (m₁ + m₂)) :
    ∀ hi : ¬ (i.val < m₁),
      dagClause (appendStep s₁ s₂) i = dagClause s₂ ⟨i.val - m₁, by omega⟩ := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro hi
    cases h0 : s₂ ⟨i.val - m₁, by omega⟩ with
    | mem c =>
      have hs := appendStep_right_mem s₁ s₂ hi h0
      rw [dagClause_mem _ hs, dagClause_mem s₂ h0]
    | resolve v l r =>
      have hs := appendStep_right_resolve s₁ s₂ hi h0
      rw [dagClause_resolve _ hs, dagClause_resolve s₂ h0]
      have hl_lt : m₁ + l.val < i.val := by have := l.isLt; dsimp at this; omega
      have hr_lt : m₁ + r.val < i.val := by have := r.isLt; dsimp at this; omega
      have ihl := ih ⟨m₁ + l.val, Nat.lt_trans hl_lt i.isLt⟩ hl_lt (by dsimp; omega)
      have ihr := ih ⟨m₁ + r.val, Nat.lt_trans hr_lt i.isLt⟩ hr_lt (by dsimp; omega)
      have hfl : (⟨m₁ + l.val - m₁, by omega⟩ : Fin m₂) = ⟨l.val,
          Nat.lt_trans l.isLt (by dsimp; omega)⟩ :=
        Fin.ext (by dsimp; omega)
      have hfr : (⟨m₁ + r.val - m₁, by omega⟩ : Fin m₂) = ⟨r.val,
          Nat.lt_trans r.isLt (by dsimp; omega)⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfl] at ihl
      rw [hfr] at ihr
      exact congrArg₂ (fun x y => x.resolvent y v) ihl ihr

private theorem dagClause_appendStep_right_add {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (j : Fin m₂) :
    dagClause (appendStep s₁ s₂) ⟨m₁ + j.val, by omega⟩ = dagClause s₂ j := by
  rw [dagClause_appendStep_right s₁ s₂ ⟨m₁ + j.val, by omega⟩ (by dsimp; omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

private def RegDAGState.append {φ : CNF E} (S₁ S₂ : RegDAGState φ) : RegDAGState φ where
  size := S₁.size + S₂.size
  step := appendStep S₁.step S₂.step
  valid i := by
    by_cases hi : i.val < S₁.size
    · exact dagStepValid_of_step_eq_lt le_rfl (Nat.le_add_right S₁.size S₂.size)
        (fun _ hk => by dsimp only [appendStep]; rw [dite_eq_left hk]) hi (S₁.valid ⟨i.val, hi⟩)
    · let j : Fin S₂.size := ⟨i.val - S₁.size, by omega⟩
      have hv := S₂.valid j
      cases h0 : S₂.step j with
      | mem c =>
        have hs := appendStep_right_mem S₁.step S₂.step hi h0
        simpa [DAGStepValid, hs, h0] using hv
      | resolve v l r =>
        have hs := appendStep_right_resolve S₁.step S₂.step hi h0
        simp only [DAGStepValid, hs]
        simp only [DAGStepValid, h0] at hv
        rw [dagClause_appendStep_right_add S₁.step S₂.step ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩,
          dagClause_appendStep_right_add S₁.step S₂.step ⟨r.val, Nat.lt_trans r.isLt j.isLt⟩]
        exact hv

private theorem statePath_append_right_spec {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {k : Fin (S₁.append S₂).size} (hk : ¬ (k.val < S₁.size)) :
    let hk2 : k.val - S₁.size < S₂.size := by
      have := k.isLt; change k.val < S₁.size + S₂.size at this; omega
    (∃ c, (S₁.append S₂).step k = .mem c ∧ S₂.step ⟨k.val - S₁.size, hk2⟩ = .mem c) ∨
    (∃ (v : E) (l' r' : Fin (k.val - S₁.size)),
      (S₁.append S₂).step k = .resolve v ⟨S₁.size + l'.val, by have := l'.isLt; omega⟩
        ⟨S₁.size + r'.val, by have := r'.isLt; omega⟩ ∧
      S₂.step ⟨k.val - S₁.size, hk2⟩ = .resolve v l' r') := by
  intro hk2
  cases h0 : S₂.step ⟨k.val - S₁.size, hk2⟩ with
  | mem c => exact Or.inl ⟨c, appendStep_right_mem S₁.step S₂.step hk h0, rfl⟩
  | resolve v l' r' => exact Or.inr ⟨v, l', r', appendStep_right_resolve S₁.step S₂.step hk h0, rfl⟩

private theorem statePath_append_right {φ : CNF E} {S₁ S₂ : RegDAGState φ} :
    ∀ (i : Fin (S₁.append S₂).size) (vs : List E), StatePath (S₁.append S₂) i vs →
      ∀ hi : ¬ (i.val < S₁.size),
        StatePath S₂ ⟨i.val - S₁.size,
            by have := i.isLt; change i.val < S₁.size + S₂.size at this; omega⟩ vs := by
  have hcast : ∀ {k : Fin (S₁.append S₂).size} (hk : ¬ k.val < S₁.size)
      {c : Fin k.val} {c' : Fin (k.val - S₁.size)} {vs : List E},
      c.val = S₁.size + c'.val →
      (∀ h : ¬ c.val < S₁.size, StatePath S₂ ⟨c.val - S₁.size, by
        have := c.isLt; have hklt := k.isLt; change k.val < S₁.size + S₂.size at hklt; omega⟩ vs) →
      StatePath S₂ ⟨c'.val, Nat.lt_trans c'.isLt (by
        have hklt := k.isLt; change k.val < S₁.size + S₂.size at hklt; omega)⟩ vs := by
    intro k hk c c' vs hcv ih
    convert ih (by omega) using 1
    exact Fin.ext (by dsimp; omega)
  intro i vs hp
  induction hp with
  | @mem k c hm =>
    intro hk
    rcases statePath_append_right_spec hk with ⟨d, h1, h2⟩ | ⟨_, _, _, h1, _⟩
    · injection h1.symm.trans hm with hcd; exact .mem (hcd ▸ h2)
    · exact nomatch h1.symm.trans hm
  | @resolve_left k v l r vs hm _ ih =>
    intro hk
    rcases statePath_append_right_spec hk with ⟨_, h1, _⟩ | ⟨w, l', r', h1, h2⟩
    · exact nomatch h1.symm.trans hm
    · injection h1.symm.trans hm with hvw hleq _
      subst hvw
      exact .resolve_left h2 (hcast hk (congrArg Fin.val hleq).symm ih)
  | @resolve_right k v l r vs hm _ ih =>
    intro hk
    rcases statePath_append_right_spec hk with ⟨_, h1, _⟩ | ⟨w, l', r', h1, h2⟩
    · exact nomatch h1.symm.trans hm
    · injection h1.symm.trans hm with hvw _ hreq
      subst hvw
      exact .resolve_right h2 (hcast hk (congrArg Fin.val hreq).symm ih)

private theorem RegDAGState.append_regularIn {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {A₁ A₂ : Finset E} (h₁ : S₁.RegularIn A₁) (h₂ : S₂.RegularIn A₂) :
    (S₁.append S₂).RegularIn (A₁ ∪ A₂) := by
  intro i vs hp
  by_cases hi : i.val < S₁.size
  · obtain ⟨hnd, hsub⟩ := h₁ ⟨i.val, hi⟩ vs
      (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) i vs hp hi)
    exact ⟨hnd, fun e he => Finset.mem_union_left _ (hsub e he)⟩
  · have hi2 : i.val - S₁.size < S₂.size := by
      have := i.isLt
      change i.val < S₁.size + S₂.size at this
      omega
    obtain ⟨hnd, hsub⟩ := h₂ ⟨i.val - S₁.size, hi2⟩ vs (statePath_append_right i vs hp hi)
    exact ⟨hnd, fun e he => Finset.mem_union_right _ (hsub e he)⟩

private theorem RegDAGState.append_widthLe {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {w : ℕ} (h₁ : S₁.WidthLe w) (h₂ : S₂.WidthLe w) : (S₁.append S₂).WidthLe w := by
  intro i
  by_cases hi : i.val < S₁.size
  · dsimp only [RegDAGState.append]
    rw [dagClause_appendStep_left S₁.step S₂.step i hi]
    exact h₁ ⟨i.val, hi⟩
  · dsimp only [RegDAGState.append]
    rw [dagClause_appendStep_right S₁.step S₂.step i hi]
    exact h₂ _

/-- Extension relation between two `RegDAGState`s: `S₂` extends `S₁` on all existing nodes
`< S₁.size`, preserving their clauses and resolution paths. -/
private structure RegDAGState.Extends {φ : CNF E} (S₁ S₂ : RegDAGState φ) : Prop where
  size_le : S₁.size ≤ S₂.size
  clause_eq : ∀ i : Fin S₁.size, dagClause S₂.step ⟨i.val, Nat.lt_of_lt_of_le i.isLt size_le⟩ =
    dagClause S₁.step i
  path_eq : ∀ (i : Fin S₁.size) (vs : List E),
    StatePath S₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt size_le⟩ vs → StatePath S₁ i vs

private theorem RegDAGState.Extends.refl {φ : CNF E} (S : RegDAGState φ) : S.Extends S where
  size_le := le_rfl
  clause_eq _ := rfl
  path_eq _ _ h := h

private theorem RegDAGState.Extends.trans {φ : CNF E} {S₁ S₂ S₃ : RegDAGState φ}
    (h₁₂ : S₁.Extends S₂) (h₂₃ : S₂.Extends S₃) : S₁.Extends S₃ where
  size_le := h₁₂.size_le.trans h₂₃.size_le
  clause_eq i := (h₂₃.clause_eq ⟨i.val,
      Nat.lt_of_lt_of_le i.isLt h₁₂.size_le⟩).trans (h₁₂.clause_eq i)
  path_eq i vs hp := h₁₂.path_eq i vs (h₂₃.path_eq ⟨i.val,
      Nat.lt_of_lt_of_le i.isLt h₁₂.size_le⟩ vs hp)

private theorem RegDAGState.extends_snocMem {φ : CNF E} (S : RegDAGState φ) (c : Clause E)
    (hc : c ∈ φ) : S.Extends (S.snocMem c hc) where
  size_le := Nat.le_succ _
  clause_eq i := dagClause_snocStep_lt S.step (.mem c) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt
  path_eq i vs hp := statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) _ vs hp i.isLt

private theorem RegDAGState.extends_snocResolve {φ : CNF E} (S : RegDAGState φ) (e : E)
    (l r : Fin S.size) (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) : S.Extends (S.snocResolve e l r hl hr) where
  size_le := Nat.le_succ _
  clause_eq i := dagClause_snocStep_lt S.step (.resolve e l r) ⟨i.val,
      Nat.lt_succ_of_lt i.isLt⟩ i.isLt
  path_eq i vs hp := statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) _ vs hp i.isLt

private theorem elim_branch_leaf {φ : CNF E} {avoid : Finset E} {e : E} {rest : List E}
    (he_rest : e ∉ rest) {base : Finset (Literal E)} {S S₁ : RegDAGState φ}
    (hex : S.Extends S₁) {α : E → Bool}
    (hleaf : ∀ β : E → Bool, (∀ x ∉ e :: rest, β x = α x) →
      ∃ i : Fin S.size,
        (∀ l ∈ dagClause S.step i, l ∈ base ∨ ∃ x ∈ e :: rest, l = (x, !β x)) ∧
        (∀ vs, StatePath S i vs → ∀ x ∈ avoid, x ∉ vs))
    (b : Bool) (β : E → Bool) (hβ : ∀ x ∉ rest, β x = Function.update α e b x) :
    ∃ i : Fin S₁.size,
      (∀ l ∈ dagClause S₁.step i,
        l ∈ insert (e, !b) base ∨ ∃ x ∈ rest, l = (x, !β x)) ∧
      (∀ vs, StatePath S₁ i vs → ∀ x ∈ avoid, x ∉ vs) := by
  obtain ⟨j, hjc, hjp⟩ := hleaf β fun x hx => by
    have hxe : x ≠ e := fun h => hx (h ▸ List.mem_cons_self)
    have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem e h)
    rw [hβ x hxr, Function.update_of_ne hxe]
  let j' : Fin S₁.size := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hex.size_le⟩
  refine ⟨j', fun l hl => ?_, fun vs hp x hx => hjp vs (hex.path_eq j vs hp) x hx⟩
  rw [hex.clause_eq j] at hl
  rcases hjc l hl with hb | ⟨x, hx, rfl⟩
  · exact Or.inl (Finset.mem_insert_of_mem hb)
  · rcases List.mem_cons.1 hx with hxe | hxr
    · have hβx : β x = b := by rw [hxe, hβ e he_rest, Function.update_self]
      exact Or.inl (by rw [hβx, hxe]; exact Finset.mem_insert_self _ _)
    · exact Or.inr ⟨x, hxr, rfl⟩

/-- Binary resolution tree eliminating a `Nodup` list `ls` of variables (in `avoid ∩ glob`)
from clauses supported in `base ∪ ls`, adding at most `2 ^ ls.length - 1` resolution steps while
preserving `RegularIn glob` and `WidthLe w`. -/
private theorem exists_elim_list {φ : CNF E} (glob avoid : Finset E) (w : ℕ) :
    ∀ (ls : List E) (base : Finset (Literal E)),
      ls.Nodup →
      (∀ e ∈ ls, e ∈ glob) →
      (∀ e ∈ ls, e ∈ avoid) →
      base.card + ls.length ≤ w →
      ∀ (S : RegDAGState φ) (α : E → Bool),
        S.RegularIn glob →
        S.WidthLe w →
        (∀ β : E → Bool, (∀ e ∉ ls, β e = α e) →
          ∃ i : Fin S.size,
            (∀ l ∈ dagClause S.step i, l ∈ base ∨ ∃ e ∈ ls, l = (e, !β e)) ∧
            (∀ vs, StatePath S i vs → ∀ x ∈ avoid, x ∉ vs)) →
        ∃ (S' : RegDAGState φ) (i : Fin S'.size),
          S.Extends S' ∧
          S'.size + 1 ≤ S.size + 2 ^ ls.length ∧
          S'.RegularIn glob ∧
          S'.WidthLe w ∧
          (∀ l ∈ dagClause S'.step i, l ∈ base) ∧
          (∀ vs, StatePath S' i vs → ∀ x ∈ avoid, x ∈ vs → x ∈ ls) := by
  intro ls
  induction ls with
  | nil =>
    intro base _ _ _ _ S α hreg hw hleaf
    obtain ⟨i, hcl, hp⟩ := hleaf α fun _ _ => rfl
    refine ⟨S, i, RegDAGState.Extends.refl S, by simp, hreg, hw, fun l hl => ?_,
      fun vs hpath x hx hxv => absurd hxv (hp vs hpath x hx)⟩
    rcases hcl l hl with h | ⟨_, h, _⟩
    · exact h
    · cases h
  | cons e rest ih =>
    intro base hnd hglob havoid hwb S α hreg hw hleaf
    rw [List.nodup_cons] at hnd
    have he_glob : e ∈ glob := hglob e List.mem_cons_self
    have he_avoid : e ∈ avoid := havoid e List.mem_cons_self
    have hglob_r : ∀ x ∈ rest, x ∈ glob := fun x hx => hglob x (List.mem_cons_of_mem e hx)
    have havoid_r : ∀ x ∈ rest, x ∈ avoid := fun x hx => havoid x (List.mem_cons_of_mem e hx)
    have hwb_ins : ∀ b : Bool, (insert (e, !b) base).card + rest.length ≤ w := fun b => by
      have := Finset.card_insert_le (e, !b) base
      simp only [List.length_cons] at hwb
      omega
    obtain ⟨S₁, i₀, hex1, hsz1, hreg1, hw1, hcl0, hpath0⟩ :=
      ih (insert (e, true) base) hnd.2 hglob_r havoid_r (hwb_ins false) S
        (Function.update α e false) hreg hw
        (elim_branch_leaf hnd.1 (RegDAGState.Extends.refl S) hleaf false)
    obtain ⟨S₂, i₁, hex2, hsz2, hreg2, hw2, hcl1, hpath1⟩ :=
      ih (insert (e, false) base) hnd.2 hglob_r havoid_r (hwb_ins true) S₁
        (Function.update α e true) hreg1 hw1 (elim_branch_leaf hnd.1 hex1 hleaf true)
    let i₀' : Fin S₂.size := ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt hex2.size_le⟩
    have hcl0' : ∀ l ∈ dagClause S₂.step i₀', l ∈ insert (e, true) base := fun l hl => by
      rw [hex2.clause_eq i₀] at hl; exact hcl0 l hl
    have hpath0' : ∀ vs, StatePath S₂ i₀' vs → ∀ x ∈ avoid, x ∈ vs → x ∈ rest :=
      fun vs hp x hx hxv => hpath0 vs (hex2.path_eq i₀ vs hp) x hx hxv
    have h2pow : 2 ^ (e :: rest).length = 2 ^ rest.length + 2 ^ rest.length := by
      simp [pow_succ, mul_two]
    by_cases he0 : (e, true) ∈ dagClause S₂.step i₀'
    · by_cases he1 : (e, false) ∈ dagClause S₂.step i₁
      · let S₃ := S₂.snocResolve e i₀' i₁ he0 he1
        let i₃ : Fin S₃.size := ⟨S₂.size, Nat.lt_succ_self _⟩
        have hs₃ : S₃.step i₃ = .resolve e ⟨i₀'.val, i₀'.isLt⟩ ⟨i₁.val, i₁.isLt⟩ := by
          simp [S₃, i₃, RegDAGState.snocResolve, snocStep]
        have hcl₃ : dagClause S₃.step i₃ =
            (dagClause S₂.step i₀').resolvent (dagClause S₂.step i₁) e := by
          rw [dagClause_resolve _ hs₃]
          dsimp only [S₃, RegDAGState.snocResolve]
          rw [dagClause_snocStep_lt S₂.step _ _ i₀'.isLt, dagClause_snocStep_lt S₂.step _ _ i₁.isLt]
        have hcl₃_sub : ∀ l ∈ dagClause S₃.step i₃, l ∈ base := by
          intro l hl
          rw [hcl₃] at hl
          rcases Clause.mem_resolvent.1 hl with ⟨hl0, hne⟩ | ⟨hl1, hne⟩
          · exact (Finset.mem_insert.1 (hcl0' l hl0)).resolve_left hne
          · exact (Finset.mem_insert.1 (hcl1 l hl1)).resolve_left hne
        have hwidth₃ : (dagClause S₃.step i₃).width ≤ w :=
          (Finset.card_le_card fun l hl => hcl₃_sub l (List.mem_toFinset.1 hl)).trans (by omega)
        have hreg₃ : S₃.RegularIn glob :=
          S₂.snocResolve_regularIn he0 he1 hreg2 he_glob
            (fun vs hp hev => hnd.1 (hpath0' vs hp e he_avoid hev))
            (fun vs hp hev => hnd.1 (hpath1 vs hp e he_avoid hev))
        have hw₃ : S₃.WidthLe w := S₂.snocResolve_widthLe he0 he1 hw2 (hcl₃ ▸ hwidth₃)
        refine ⟨S₃, i₃, (hex1.trans hex2).trans (S₂.extends_snocResolve e i₀' i₁ he0 he1),
          by change S₂.size + 1 + 1 ≤ _; omega, hreg₃, hw₃, hcl₃_sub, fun vs hp x hx hxv => ?_⟩
        obtain ⟨vs', rfl, hch⟩ := statePath_snocResolve_last he0 he1 (Nat.lt_irrefl _) hp
        rcases List.mem_cons.1 hxv with rfl | hxv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (hch.elim (fun h => hpath0' vs' h x hx hxv')
            (fun h => hpath1 vs' h x hx hxv'))
      · refine ⟨S₂, i₁, hex1.trans hex2, by omega, hreg2, hw2, fun l hl => ?_,
          fun vs hp x hx hxv => List.mem_cons_of_mem e (hpath1 vs hp x hx hxv)⟩
        exact (Finset.mem_insert.1 (hcl1 l hl)).resolve_left fun h => he1 (h ▸ hl)
    · refine ⟨S₂, i₀', hex1.trans hex2, by omega, hreg2, hw2, fun l hl => ?_,
        fun vs hp x hx hxv => List.mem_cons_of_mem e (hpath0' vs hp x hx hxv)⟩
      exact (Finset.mem_insert.1 (hcl0' l hl)).resolve_left fun h => he0 (h ▸ hl)

/-- Append a list of axiom clauses from `φ` to `S`. -/
private theorem exists_add_axioms {φ : CNF E} (glob : Finset E) (w : ℕ) (S : RegDAGState φ)
    (hreg : S.RegularIn glob) (hw : S.WidthLe w) :
    ∀ (cs : List (Clause E)), (∀ c ∈ cs, c ∈ φ) → (∀ c ∈ cs, c.width ≤ w) →
      ∃ S' : RegDAGState φ, S.Extends S' ∧ S'.size = S.size + cs.length ∧
        S'.RegularIn glob ∧ S'.WidthLe w ∧
        ∀ c ∈ cs, ∃ i : Fin S'.size, dagClause S'.step i = c ∧
          ∀ vs, StatePath S' i vs → vs = [] := by
  intro cs
  induction cs with
  | nil =>
    intro _ _
    exact ⟨S, RegDAGState.Extends.refl S, by simp, hreg, hw, fun _ h => by cases h⟩
  | cons c rest ih =>
    intro hmem hcw
    obtain ⟨S₁, hex1, hsz1, hreg1, hw1, hrest⟩ :=
      ih (fun d hd => hmem d (List.mem_cons_of_mem c hd))
        (fun d hd => hcw d (List.mem_cons_of_mem c hd))
    have hc : c ∈ φ := hmem c List.mem_cons_self
    let S₂ := S₁.snocMem c hc
    refine ⟨S₂, hex1.trans (S₁.extends_snocMem c hc),
      by simp [S₂, RegDAGState.snocMem, hsz1]; omega,
      S₁.snocMem_regularIn hc hreg1, S₁.snocMem_widthLe hc hw1 (hcw c List.mem_cons_self),
      fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd'
    · refine ⟨⟨S₁.size, Nat.lt_succ_self _⟩, ?_, fun vs hp => ?_⟩
      · have hs : S₂.step ⟨S₁.size, Nat.lt_succ_self _⟩ = .mem d := by
          simp [S₂, RegDAGState.snocMem, snocStep]
        exact dagClause_mem _ hs
      · have hs : S₂.step ⟨S₁.size, Nat.lt_succ_self _⟩ = .mem d := by
          simp [S₂, RegDAGState.snocMem, snocStep]
        cases hp with
        | mem _ => rfl
        | resolve_left hm _ => rw [hs] at hm; cases hm
        | resolve_right hm _ => rw [hs] at hm; cases hm
    · obtain ⟨i, hci, hpi⟩ := hrest d hd'
      let i' : Fin S₂.size := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      exact ⟨i', (S₁.extends_snocMem c hc).clause_eq i |>.trans hci,
        fun vs hp => hpi vs ((S₁.extends_snocMem c hc).path_eq i vs hp)⟩

end RegularDAGBuilder

/-! ### 2. Nice tree decomposition invariants and bottom-up DP refutation -/

section NiceTreeVerts

variable {V : Type*} [DecidableEq V]

/-- Vertices strictly forgotten inside subtree `T`: vertices occurring in `T` but not in `T.bag`. -/
@[expose] def forgottenVerts (T : NiceTree V) : Finset V :=
  T.subtreeVerts \ T.bag

/-- Subtree separation invariant: every neighbor of a vertex in `forgottenVerts T` lies in
`T.subtreeVerts`, and every edge inside `T.subtreeVerts` is covered by `T`. -/
private def SubtreeValid (G : SimpleGraph V) (T : NiceTree V) : Prop :=
  T.LocalValid ∧
    (∀ u ∈ forgottenVerts T, ∀ v : V, G.Adj u v → v ∈ T.subtreeVerts) ∧
    (∀ u v : V, G.Adj u v → u ∈ T.subtreeVerts → v ∈ T.subtreeVerts → T.CoversFinset {u, v})

private theorem subtreeValid_of_niceTreeDecomposition {G : SimpleGraph V}
    (N : G.NiceTreeDecomposition) : SubtreeValid G N.tree :=
  ⟨N.localValid, fun _ _ v _ => N.exists_mem_bag v, fun _ _ huv _ _ => N.exists_adj_mem_bag huv⟩

private theorem forgottenVerts_leaf : forgottenVerts (.leaf : NiceTree V) = ∅ := by
  simp [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag]

private theorem forgottenVerts_introduce {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) :
    forgottenVerts (.introduce v child) = forgottenVerts child := by
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h1, h2⟩
    · exact absurd (Or.inl rfl) h2
    · exact ⟨h1, fun hb => h2 (Or.inr hb)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inr h1, ?_⟩
    rintro (rfl | hb)
    · exact hv h1
    · exact h2 hb

private theorem forgottenVerts_forget {v : V} {child : NiceTree V} (hv : v ∈ child.bag) :
    forgottenVerts (.forget v child) = insert v (forgottenVerts child) := by
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hsub, hnot⟩
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hsub, fun hb => hnot ⟨hxv, hb⟩⟩
  · rintro (rfl | ⟨hsub, hnot⟩)
    · exact ⟨child.bag_subset_subtreeVerts hv, fun h => h.1 rfl⟩
    · exact ⟨hsub, fun h => hnot h.2⟩

private theorem notMem_forgottenVerts_of_mem_bag {v : V} {T : NiceTree V} (hv : v ∈ T.bag) :
    v ∉ forgottenVerts T := fun h => (Finset.mem_sdiff.1 h).2 hv

private theorem forgottenVerts_join {left right : NiceTree V}
    (hbag : left.bag = right.bag) :
    forgottenVerts (.join left right) = forgottenVerts left ∪ forgottenVerts right := by
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_union]
  rw [← hbag]
  tauto

private theorem disjoint_forgottenVerts_join {left right : NiceTree V}
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts) :
    Disjoint (forgottenVerts left) (forgottenVerts right) :=
  hdisj.mono_right Finset.sdiff_subset

private theorem subtreeValid_introduce {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (.introduce v child)) : SubtreeValid G child := by
  obtain ⟨⟨hvsub, hloc⟩, hclosed, hcov⟩ := h
  refine ⟨hloc, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hu' : u ∈ forgottenVerts (.introduce v child) := by
      rwa [forgottenVerts_introduce hvsub]
    have hw := hclosed u hu' w huw
    simp only [NiceTree.subtreeVerts, Finset.mem_insert] at hw
    rcases hw with rfl | hwc
    · have hpair := hcov u w huw (Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hu).1)
        (Finset.mem_insert_self w _)
      rcases hpair with hbag | hch
      · have hubag := hbag (Finset.mem_insert_self u _)
        rcases Finset.mem_insert.1 hubag with rfl | hb
        · exact absurd (Finset.mem_sdiff.1 hu).1 hvsub
        · exact absurd hb (Finset.mem_sdiff.1 hu).2
      · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hch
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))) hvsub
    · exact hwc
  · rcases hcov a b hab (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) with hbag | hch
    · refine NiceTree.coversFinset_of_subset_bag fun z hz => ?_
      rcases Finset.mem_insert.1 (hbag hz) with rfl | hzb
      · rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact absurd ha hvsub
        · exact absurd (Finset.mem_singleton.1 hz' ▸ hb) hvsub
      · exact hzb
    · exact hch

private theorem subtreeValid_forget {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (.forget v child)) : SubtreeValid G child := by
  obtain ⟨⟨hvbag, hloc⟩, hclosed, hcov⟩ := h
  refine ⟨hloc, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hu' : u ∈ forgottenVerts (.forget v child) := by
      rw [forgottenVerts_forget hvbag]; exact Finset.mem_insert_of_mem hu
    exact hclosed u hu' w huw
  · rcases hcov a b hab ha hb with hbag | hch
    · exact NiceTree.coversFinset_of_subset_bag (hbag.trans (Finset.erase_subset v _))
    · exact hch

private theorem subtreeValid_join_left {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G left := by
  obtain ⟨⟨hbag, hdisj, hlocL, _⟩, hclosed, hcov⟩ := h
  refine ⟨hlocL, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hu' : u ∈ forgottenVerts (.join left right) := by
      rw [forgottenVerts_join hbag]; exact Finset.mem_union_left _ hu
    have hw := hclosed u hu' w huw
    rcases hcov u w huw (Finset.mem_union_left _ (Finset.mem_sdiff.1 hu).1) hw with hb | hcL | hcR
    · exact absurd (hb (Finset.mem_insert_self u _)) (Finset.mem_sdiff.1 hu).2
    · exact NiceTree.coversFinset_subset_subtreeVerts hcL
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hcR (Finset.mem_insert_self u _))
        (Finset.disjoint_left.1 hdisj hu)
  · rcases hcov a b hab (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) with
      hbag' | hcL | hcR
    · exact NiceTree.coversFinset_of_subset_bag hbag'
    · exact hcL
    · refine NiceTree.coversFinset_of_subset_bag fun z hz => by_contra fun hzbag => ?_
      have hzL : z ∈ left.subtreeVerts := by
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact ha
        · exact Finset.mem_singleton.1 hz' ▸ hb
      exact Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.2 ⟨hzL, hzbag⟩)
        (NiceTree.coversFinset_subset_subtreeVerts hcR hz)

private theorem subtreeValid_join_symm {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G (.join right left) := by
  obtain ⟨⟨hbag, hdisj, hlocL, hlocR⟩, hclosed, hcov⟩ := h
  have hsub_comm : (NiceTree.join right left).subtreeVerts =
      (NiceTree.join left right).subtreeVerts := Finset.union_comm _ _
  have hfg_comm : forgottenVerts (.join right left) = forgottenVerts (.join left right) := by
    rw [forgottenVerts_join hbag.symm, forgottenVerts_join hbag, Finset.union_comm]
  refine ⟨⟨hbag.symm, NiceTree.disjoint_join_right hbag hdisj, hlocR, hlocL⟩,
    fun u hu w huw => hsub_comm ▸ hclosed u (hfg_comm ▸ hu) w huw, fun a b hab ha hb => ?_⟩
  rcases hcov a b hab (hsub_comm ▸ ha) (hsub_comm ▸ hb) with hb' | hcL | hcR
  · exact Or.inl (hbag ▸ hb')
  · exact Or.inr (Or.inr hcL)
  · exact Or.inr (Or.inl hcR)

private theorem subtreeValid_join_right {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G right :=
  subtreeValid_join_left (subtreeValid_join_symm h)

end NiceTreeVerts

section NiceTreeDP

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Edges with both distinct endpoints inside `forgottenVerts T`. -/
private def internalEdges (ends : E → Sym2 V) (T : NiceTree V) : Finset E :=
  Finset.univ.filter fun e =>
    ∃ a ∈ forgottenVerts T, ∃ b ∈ forgottenVerts T, a ≠ b ∧ ends e = s(a, b)

/-- Maximum active edge-boundary cardinality `#(edgeCut ends (forgottenVerts child) ∪ inc v)`
across all `forget v child` nodes of a `NiceTree`. -/
@[expose] def maxForgetBoundary (ends : E → Sym2 V) : NiceTree V → ℕ
  | .leaf => 0
  | .introduce _ child => maxForgetBoundary ends child
  | .forget v child =>
      max ((edgeCut ends (forgottenVerts child) ∪ incidence ends v).card)
        (maxForgetBoundary ends child)
  | .join left right => max (maxForgetBoundary ends left) (maxForgetBoundary ends right)

/-- Every edge leaving `forgottenVerts T` is incident to a vertex in `T.bag`. -/
private theorem edgeCut_forgottenVerts_subset_biUnion_bag {ends : E → Sym2 V} {T : NiceTree V}
    (hT : SubtreeValid (toSimpleGraph ends) T) :
    edgeCut ends (forgottenVerts T) ⊆ T.bag.biUnion (incidence ends) := by
  intro e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  have hne : a ≠ b := fun h => Finset.mem_compl.1 hb (h ▸ ha)
  have hadj : (toSimpleGraph ends).Adj a b :=
    (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, hab⟩, hne⟩
  have hb_sub : b ∈ T.subtreeVerts := hT.2.1 a ha b hadj
  have hb_bag : b ∈ T.bag := by
    by_contra hnot
    exact Finset.mem_compl.1 hb (Finset.mem_sdiff.2 ⟨hb_sub, hnot⟩)
  exact Finset.mem_biUnion.2 ⟨b, hb_bag, (mem_incidence_of_ends_eq hab).2 ⟨Or.inr rfl, hne⟩⟩

/-- `maxForgetBoundary ends T` is bounded by `(T.width + 1) * Δ` when every vertex has at most `Δ`
non-loop incident edges. -/
private theorem maxForgetBoundary_le {ends : E → Sym2 V} {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) {T : NiceTree V}
    (hT : SubtreeValid (toSimpleGraph ends) T) :
    maxForgetBoundary ends T ≤ (T.width + 1) * Δ := by
  have hmax : ∀ T' : NiceTree V, SubtreeValid (toSimpleGraph ends) T' →
      maxForgetBoundary ends T' ≤ T'.maxBagCard * Δ := by
    intro T'
    induction T' with
    | leaf => intro _; simp [maxForgetBoundary]
    | introduce v child ih =>
      intro h'
      have hch := ih (subtreeValid_introduce h')
      have hle : child.maxBagCard ≤ (NiceTree.introduce v child).maxBagCard :=
        le_max_right _ _
      exact hch.trans (Nat.mul_le_mul_right Δ hle)
    | forget v child ih =>
      intro h'
      have hchv := subtreeValid_forget h'
      have hch := ih hchv
      have hle_ch : child.maxBagCard ≤ (NiceTree.forget v child).maxBagCard := le_max_right _ _
      have hsub : edgeCut ends (forgottenVerts child) ∪ incidence ends v ⊆
          child.bag.biUnion (incidence ends) :=
        Finset.union_subset (edgeCut_forgottenVerts_subset_biUnion_bag hchv)
          (Finset.subset_biUnion_of_mem (incidence ends) h'.1.1)
      have hcard : (edgeCut ends (forgottenVerts child) ∪ incidence ends v).card ≤
          child.bag.card * Δ := by
        calc (edgeCut ends (forgottenVerts child) ∪ incidence ends v).card
            ≤ (child.bag.biUnion (incidence ends)).card := Finset.card_le_card hsub
          _ ≤ ∑ u ∈ child.bag, (incidence ends u).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ child.bag, Δ := Finset.sum_le_sum fun u _ => hΔ u
          _ = child.bag.card * Δ := by simp
      have hbag_le : child.bag.card ≤ child.maxBagCard := child.card_bag_le_maxBagCard
      simp only [maxForgetBoundary]
      exact max_le (hcard.trans (Nat.mul_le_mul_right Δ (hbag_le.trans hle_ch)))
        (hch.trans (Nat.mul_le_mul_right Δ hle_ch))
    | join left right ihL ihR =>
      intro h'
      have hL := ihL (subtreeValid_join_left h')
      have hR := ihR (subtreeValid_join_right h')
      have hleL : left.maxBagCard ≤ (NiceTree.join left right).maxBagCard :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hleR : right.maxBagCard ≤ (NiceTree.join left right).maxBagCard :=
        (le_max_right _ _).trans (le_max_right _ _)
      simp only [maxForgetBoundary]
      exact max_le (hL.trans (Nat.mul_le_mul_right Δ hleL))
        (hR.trans (Nat.mul_le_mul_right Δ hleR))
  refine (hmax T hT).trans (Nat.mul_le_mul_right Δ ?_)
  dsimp only [NiceTree.width]
  omega

private theorem exists_regDAGState_join (ends : E → Sym2 V) (χ : V → Bool) (B : ℕ)
    {left right : NiceTree V} (hT : SubtreeValid (toSimpleGraph ends) (.join left right))
    {SL SR : RegDAGState (CNF.tseitinFormula ends χ)}
    (hszL : SL.size ≤ 2 * (forgottenVerts left).card * 2 ^ B)
    (hregL : SL.RegularIn (internalEdges ends left)) (hwL : SL.WidthLe B)
    (htabL : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts left)) α ≠ parityOn (forgottenVerts left) χ →
        ∃ i : Fin SL.size,
          ∀ l ∈ dagClause SL.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts left)) α)
    (hszR : SR.size ≤ 2 * (forgottenVerts right).card * 2 ^ B)
    (hregR : SR.RegularIn (internalEdges ends right)) (hwR : SR.WidthLe B)
    (htabR : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts right)) α ≠ parityOn (forgottenVerts right) χ →
        ∃ i : Fin SR.size,
          ∀ l ∈ dagClause SR.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts right)) α) :
    ∃ S : RegDAGState (CNF.tseitinFormula ends χ),
      S.size ≤ 2 * (forgottenVerts (.join left right)).card * 2 ^ B ∧
      S.RegularIn (internalEdges ends (.join left right)) ∧
      S.WidthLe B ∧
      ∀ α : E → Bool,
        parityOn (edgeCut ends (forgottenVerts (.join left right))) α ≠
          parityOn (forgottenVerts (.join left right)) χ →
          ∃ i : Fin S.size,
            ∀ l ∈ dagClause S.step i,
              l ∈ Clause.exclude (edgeCut ends (forgottenVerts (.join left right))) α := by
  obtain ⟨hbag, hdisj, -, -⟩ := hT.1
  have hUdisj : Disjoint (forgottenVerts left) (forgottenVerts right) :=
    disjoint_forgottenVerts_join hdisj
  have hUeq : forgottenVerts (.join left right) = forgottenVerts left ∪ forgottenVerts right :=
    forgottenVerts_join hbag
  have hcut_disj : Disjoint (edgeCut ends (forgottenVerts left))
      (edgeCut ends (forgottenVerts right)) := by
    rw [Finset.disjoint_left]
    intro e heL heR
    obtain ⟨a, haL, b, hbNotL, hab⟩ := mem_edgeCut.1 heL
    have hne : a ≠ b := fun h => Finset.mem_compl.1 hbNotL (h ▸ haL)
    have hadj : (toSimpleGraph ends).Adj a b :=
      (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, hab⟩, hne⟩
    have hbLsub : b ∈ left.subtreeVerts := (subtreeValid_join_left hT).2.1 a haL b hadj
    rw [mem_edgeCut_of_ends_eq hab] at heR
    have haNotR : a ∉ forgottenVerts right := Finset.disjoint_left.1 hUdisj haL
    have hbR : b ∈ forgottenVerts right := by tauto
    exact Finset.disjoint_left.1 (NiceTree.disjoint_join_right hbag hdisj) hbR hbLsub
  have hcut_eq : edgeCut ends (forgottenVerts (.join left right)) =
      edgeCut ends (forgottenVerts left) ∪ edgeCut ends (forgottenVerts right) := by
    have hsd : forgottenVerts left ∪ forgottenVerts right =
        symmDiff (forgottenVerts left) (forgottenVerts right) := by
      ext x; simp only [Finset.mem_union, Finset.mem_symmDiff]
      exact ⟨fun h => h.elim (fun h1 => Or.inl ⟨h1, Finset.disjoint_left.1 hUdisj h1⟩)
          (fun h2 => Or.inr ⟨h2, Finset.disjoint_right.1 hUdisj h2⟩),
        fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)⟩
    rw [hUeq, hsd, edgeCut_symmDiff]
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_union]
    exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1),
      fun h => h.elim (fun h1 => Or.inl ⟨h1, Finset.disjoint_left.1 hcut_disj h1⟩)
        (fun h2 => Or.inr ⟨h2, Finset.disjoint_right.1 hcut_disj h2⟩)⟩
  have hint_sub : internalEdges ends left ∪ internalEdges ends right ⊆
      internalEdges ends (.join left right) := by
    intro e he
    rcases Finset.mem_union.1 he with hL | hR
    · obtain ⟨-, a, ha, b, hb, hne, hab⟩ := Finset.mem_filter.1 hL
      exact Finset.mem_filter.2 ⟨Finset.mem_univ e, a, hUeq ▸ Finset.mem_union_left _ ha,
        b, hUeq ▸ Finset.mem_union_left _ hb, hne, hab⟩
    · obtain ⟨-, a, ha, b, hb, hne, hab⟩ := Finset.mem_filter.1 hR
      exact Finset.mem_filter.2 ⟨Finset.mem_univ e, a, hUeq ▸ Finset.mem_union_right _ ha,
        b, hUeq ▸ Finset.mem_union_right _ hb, hne, hab⟩
  refine ⟨SL.append SR, ?_, (SL.append_regularIn hregL hregR).mono hint_sub,
    SL.append_widthLe hwL hwR, fun α hne => ?_⟩
  · change SL.size + SR.size ≤ _
    rw [hUeq, Finset.card_union_of_disjoint hUdisj]
    nlinarith
  · rw [hcut_eq, hUeq, parityOn_union hcut_disj, parityOn_union hUdisj] at hne
    by_cases hL : parityOn (edgeCut ends (forgottenVerts left)) α ≠
        parityOn (forgottenVerts left) χ
    · obtain ⟨i, hi⟩ := htabL α hL
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, fun l hl => ?_⟩
      dsimp only [RegDAGState.append] at hl
      rw [dagClause_appendStep_left SL.step SR.step _ i.isLt] at hl
      have hmem := Clause.mem_exclude.1 (hi l hl)
      exact Clause.mem_exclude.2 ⟨hcut_eq ▸ Finset.mem_union_left _ hmem.1, hmem.2⟩
    · push Not at hL
      have hR : parityOn (edgeCut ends (forgottenVerts right)) α ≠
          parityOn (forgottenVerts right) χ := fun hR' => hne (by rw [hL, hR'])
      obtain ⟨j, hj⟩ := htabR α hR
      refine ⟨⟨SL.size + j.val, Nat.add_lt_add_left j.isLt SL.size⟩, fun l hl => ?_⟩
      dsimp only [RegDAGState.append] at hl
      rw [dagClause_appendStep_right_add SL.step SR.step j] at hl
      have hmem := Clause.mem_exclude.1 (hj l hl)
      exact Clause.mem_exclude.2 ⟨hcut_eq ▸ Finset.mem_union_right _ hmem.1, hmem.2⟩

private theorem exists_forget_leaf_node (ends : E → Sym2 V) (χ : V → Bool)
    {v : V} {child : NiceTree V} (hvbag : v ∈ child.bag)
    {S₀ S₁ : RegDAGState (CNF.tseitinFormula ends χ)} (hex1 : S₀.Extends S₁)
    (hreg₀ : S₀.RegularIn (internalEdges ends child))
    (htab₀ : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts child)) α ≠ parityOn (forgottenVerts child) χ →
        ∃ i : Fin S₀.size,
          ∀ l ∈ dagClause S₀.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts child)) α)
    (hax_nodes : ∀ c ∈ CNF.parityOnEq (incidence ends v) (χ v),
      ∃ i : Fin S₁.size, dagClause S₁.step i = c ∧ ∀ vs, StatePath S₁ i vs → vs = [])
    (β : E → Bool)
    (hne : parityOn (symmDiff (edgeCut ends (forgottenVerts child)) (incidence ends v)) β ≠
      parityOn (forgottenVerts (.forget v child)) χ) :
    let A := edgeCut ends (forgottenVerts child)
    let C := incidence ends v
    let I := A ∩ C
    let D := symmDiff A C
    ∃ i : Fin S₁.size,
      (∀ l ∈ dagClause S₁.step i, l ∈ Clause.exclude D β ∨ ∃ e ∈ I.toList, l = (e, !β e)) ∧
      (∀ vs, StatePath S₁ i vs → ∀ x ∈ I, x ∉ vs) := by
  intro A C I D
  have hvNotU : v ∉ forgottenVerts child := notMem_forgottenVerts_of_mem_bag hvbag
  have hUeq : forgottenVerts (.forget v child) = insert v (forgottenVerts child) :=
    forgottenVerts_forget hvbag
  have hI_disj_int : Disjoint I (internalEdges ends child) := by
    rw [Finset.disjoint_left]
    intro e heI heInt
    obtain ⟨heA, _⟩ := Finset.mem_inter.1 heI
    obtain ⟨-, a, ha, b, hb, _, hab⟩ := Finset.mem_filter.1 heInt
    rw [mem_edgeCut_of_ends_eq hab] at heA
    exact heA.1 ha hb
  have hpar_D : parityOn D β = (parityOn A β ^^ parityOn C β) := parityOn_symmDiff A C β
  have hpar_U : parityOn (forgottenVerts (.forget v child)) χ =
      (χ v ^^ parityOn (forgottenVerts child) χ) := by
    rw [hUeq, parityOn_insert hvNotU]
  rw [hpar_D, hpar_U] at hne
  by_cases hA : parityOn A β ≠ parityOn (forgottenVerts child) χ
  · obtain ⟨i₀, hi₀⟩ := htab₀ β hA
    let i₁ : Fin S₁.size := ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt hex1.size_le⟩
    refine ⟨i₁, fun l hl => ?_, fun vs hp x hx hxv => ?_⟩
    · rw [hex1.clause_eq i₀] at hl
      have hmem := Clause.mem_exclude.1 (hi₀ l hl)
      by_cases hlC : l.1 ∈ C
      · exact Or.inr ⟨l.1, Finset.mem_toList.2 (Finset.mem_inter.2 ⟨hmem.1, hlC⟩),
          Prod.ext rfl hmem.2⟩
      · exact Or.inl (Clause.mem_exclude.2
          ⟨Finset.mem_symmDiff.2 (Or.inl ⟨hmem.1, hlC⟩), hmem.2⟩)
    · exact Finset.disjoint_left.1 hI_disj_int hx ((hreg₀ i₀ vs (hex1.path_eq i₀ vs hp)).2 x hxv)
  · push Not at hA
    have hC : parityOn C β ≠ χ v := fun hC' => hne (by rw [hA, hC', Bool.xor_comm])
    let Sβ : Finset E := C.filter fun e => β e = true
    have hSβ_mem : Clause.exclude C (fun e => decide (e ∈ Sβ)) ∈ CNF.parityOnEq C (χ v) := by
      simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_powerset]
      refine ⟨Sβ, ⟨Finset.filter_subset _ _, ?_⟩, rfl⟩
      have hcongr : parityOn C (fun e => decide (e ∈ Sβ)) = parityOn C β :=
        parityOn_congr fun e he => by simp [Sβ, he]
      rwa [hcongr]
    obtain ⟨i₁, hcl₁, hp₁⟩ := hax_nodes _ hSβ_mem
    refine ⟨i₁, fun l hl => ?_, fun vs hp x _ hxv => by rw [hp₁ vs hp] at hxv; cases hxv⟩
    rw [hcl₁] at hl
    have hmem := Clause.mem_exclude.1 hl
    have hval : decide (l.1 ∈ Sβ) = β l.1 := by simp [Sβ, hmem.1]
    rw [hval] at hmem
    by_cases hlA : l.1 ∈ A
    · exact Or.inr ⟨l.1, Finset.mem_toList.2 (Finset.mem_inter.2 ⟨hlA, hmem.1⟩),
        Prod.ext rfl hmem.2⟩
    · exact Or.inl (Clause.mem_exclude.2
        ⟨Finset.mem_symmDiff.2 (Or.inr ⟨hmem.1, hlA⟩), hmem.2⟩)

omit [Fintype E] in
private theorem exists_elim_badD_list {φ : CNF E} (glob D I : Finset E) (B : ℕ)
    (target : Bool) (hD_disj_I : Disjoint D I) (hI_sub : I ⊆ glob) (hcard_DI : D.card + I.card ≤ B)
    (S₁ : RegDAGState φ) (hreg1 : S₁.RegularIn glob) (hw1 : S₁.WidthLe B)
    (hleaf_any : ∀ β : E → Bool, parityOn D β ≠ target →
      ∃ i : Fin S₁.size,
        (∀ l ∈ dagClause S₁.step i, l ∈ Clause.exclude D β ∨ ∃ e ∈ I.toList, l = (e, !β e)) ∧
        (∀ vs, StatePath S₁ i vs → ∀ x ∈ I, x ∉ vs)) :
    ∀ (Ks : List (Finset E)), (∀ K ∈ Ks, parityOn D (fun e => decide (e ∈ K)) ≠ target) →
      ∃ S₂ : RegDAGState φ,
        S₁.Extends S₂ ∧
        S₂.size ≤ S₁.size + Ks.length * 2 ^ I.card ∧
        S₂.RegularIn glob ∧
        S₂.WidthLe B ∧
        ∀ K ∈ Ks, ∃ i : Fin S₂.size,
          ∀ l ∈ dagClause S₂.step i, l ∈ Clause.exclude D (fun e => decide (e ∈ K)) := by
  intro Ks
  induction Ks with
  | nil =>
    intro _
    exact ⟨S₁, RegDAGState.Extends.refl S₁, by simp, hreg1, hw1, fun _ h => by cases h⟩
  | cons K rest ihK =>
    intro hKs
    obtain ⟨Sa, hexa, hsza, hrega, hwa, hta⟩ :=
      ihK fun K' hK' => hKs K' (List.mem_cons_of_mem K hK')
    let αK : E → Bool := fun e => decide (e ∈ K)
    let baseK : Finset (Literal E) := (Clause.exclude D αK).toFinset
    have hbase_card : baseK.card ≤ D.card :=
      (List.toFinset_card_le _).trans (Clause.length_exclude D αK).le
    have hwbK : baseK.card + I.toList.length ≤ B := by
      rw [Finset.length_toList]; omega
    obtain ⟨Sb, iK, hexb, hszb, hregb, hwb, hclK, -⟩ :=
      exists_elim_list glob I B I.toList baseK I.nodup_toList
        (fun e he => hI_sub (Finset.mem_toList.1 he))
        (fun e he => Finset.mem_toList.1 he)
        hwbK Sa αK hrega hwa (fun β hβ => by
          have hβD : parityOn D β = parityOn D αK :=
            parityOn_congr fun e heD => hβ e fun heI =>
              Finset.disjoint_left.1 hD_disj_I heD (Finset.mem_toList.1 heI)
          obtain ⟨j, hjc, hjp⟩ := hleaf_any β (hβD ▸ hKs K List.mem_cons_self)
          let j' : Fin Sa.size := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hexa.size_le⟩
          refine ⟨j', fun l hl => ?_, fun vs hp x hx => hjp vs (hexa.path_eq j vs hp) x hx⟩
          rw [hexa.clause_eq j] at hl
          rcases hjc l hl with hd | hi
          · left
            have hm := Clause.mem_exclude.1 hd
            have heq : β l.1 = αK l.1 := hβ l.1 fun heI =>
              Finset.disjoint_left.1 hD_disj_I hm.1 (Finset.mem_toList.1 heI)
            exact List.mem_toFinset.2 (Clause.mem_exclude.2 ⟨hm.1, heq ▸ hm.2⟩)
          · exact Or.inr hi)
    refine ⟨Sb, hexa.trans hexb, ?_, hregb, hwb, fun K' hK' => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, one_mul, Finset.length_toList] at hszb ⊢
      omega
    · rcases List.mem_cons.1 hK' with rfl | hK'r
      · exact ⟨iK, fun l hl => List.mem_toFinset.1 (hclK l hl)⟩
      · obtain ⟨j, hj⟩ := hta K' hK'r
        refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hexb.size_le⟩, fun l hl => ?_⟩
        rw [hexb.clause_eq j] at hl
        exact hj l hl

private theorem exists_regDAGState_forget (ends : E → Sym2 V) (χ : V → Bool) (B : ℕ)
    {v : V} {child : NiceTree V} (hvbag : v ∈ child.bag)
    (hB_here : (edgeCut ends (forgottenVerts child) ∪ incidence ends v).card ≤ B)
    {S₀ : RegDAGState (CNF.tseitinFormula ends χ)}
    (hsz₀ : S₀.size ≤ 2 * (forgottenVerts child).card * 2 ^ B)
    (hreg₀ : S₀.RegularIn (internalEdges ends child)) (hw₀ : S₀.WidthLe B)
    (htab₀ : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts child)) α ≠ parityOn (forgottenVerts child) χ →
        ∃ i : Fin S₀.size,
          ∀ l ∈ dagClause S₀.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts child)) α) :
    ∃ S : RegDAGState (CNF.tseitinFormula ends χ),
      S.size ≤ 2 * (forgottenVerts (.forget v child)).card * 2 ^ B ∧
      S.RegularIn (internalEdges ends (.forget v child)) ∧
      S.WidthLe B ∧
      ∀ α : E → Bool,
        parityOn (edgeCut ends (forgottenVerts (.forget v child))) α ≠
          parityOn (forgottenVerts (.forget v child)) χ →
          ∃ i : Fin S.size,
            ∀ l ∈ dagClause S.step i,
              l ∈ Clause.exclude (edgeCut ends (forgottenVerts (.forget v child))) α := by
  have hvNotU : v ∉ forgottenVerts child := notMem_forgottenVerts_of_mem_bag hvbag
  have hUeq : forgottenVerts (.forget v child) = insert v (forgottenVerts child) :=
    forgottenVerts_forget hvbag
  let A : Finset E := edgeCut ends (forgottenVerts child)
  let C : Finset E := incidence ends v
  let I : Finset E := A ∩ C
  let D : Finset E := symmDiff A C
  have hD_eq : edgeCut ends (forgottenVerts (.forget v child)) = D := by
    have hsd : insert v (forgottenVerts child) = symmDiff (forgottenVerts child) {v} := by
      ext x; by_cases hxv : x = v <;> simp [Finset.mem_symmDiff, hxv, hvNotU]
    rw [hUeq, hsd, edgeCut_symmDiff, edgeCut_singleton]
  have hD_disj_I : Disjoint D I := by
    rw [Finset.disjoint_left]
    intro e heD heI
    obtain ⟨heA, heC⟩ := Finset.mem_inter.1 heI
    rcases Finset.mem_symmDiff.1 heD with ⟨_, h⟩ | ⟨_, h⟩
    · exact h heC
    · exact h heA
  have hcard_DI : D.card + I.card = (A ∪ C).card := by
    rw [← Finset.card_union_of_disjoint hD_disj_I]
    congr 1; ext e; simp [D, I]
  have hint_sub : internalEdges ends child ⊆ internalEdges ends (.forget v child) := by
    intro e he
    obtain ⟨-, a, ha, b, hb, hne, hab⟩ := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ e, a, hUeq ▸ Finset.mem_insert_of_mem ha,
      b, hUeq ▸ Finset.mem_insert_of_mem hb, hne, hab⟩
  have hI_sub : I ⊆ internalEdges ends (.forget v child) := by
    intro e he
    obtain ⟨heA, heC⟩ := Finset.mem_inter.1 he
    obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 heA
    rw [mem_incidence_of_ends_eq hab] at heC
    rcases heC.1 with rfl | rfl
    · exact absurd ha hvNotU
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ e, a, hUeq ▸ Finset.mem_insert_of_mem ha,
        v, hUeq ▸ Finset.mem_insert_self v _, heC.2, hab⟩
  obtain ⟨S₁, hex1, hsz1, hreg1, hw1, hax_nodes⟩ :=
    exists_add_axioms (internalEdges ends (.forget v child)) B S₀
      (hreg₀.mono hint_sub) hw₀ (CNF.parityOnEq C (χ v))
      (fun _ hc => CNF.mem_tseitinFormula.2 ⟨v, hc⟩)
      (fun c hc => (List.toFinset_card_le c).trans <|
        (CNF.length_of_mem_parityOnEq hc).trans_le <|
          (Finset.card_le_card Finset.subset_union_right).trans hB_here)
  let badD : Finset (Finset E) :=
    D.powerset.filter fun K =>
      parityOn D (fun e => decide (e ∈ K)) ≠ parityOn (forgottenVerts (.forget v child)) χ
  have hbadD_card : badD.card ≤ 2 ^ D.card := by
    rw [← Finset.card_powerset]; exact Finset.card_filter_le _ _
  obtain ⟨S₂, _, hsz₂, hreg₂, hw₂, htab₂⟩ :=
    exists_elim_badD_list (internalEdges ends (.forget v child)) D I B
      (parityOn (forgottenVerts (.forget v child)) χ) hD_disj_I hI_sub (hcard_DI.trans_le hB_here)
      S₁ hreg1 hw1 (exists_forget_leaf_node ends χ hvbag hex1 hreg₀ htab₀ hax_nodes)
      badD.toList (fun _ hK => (Finset.mem_filter.1 (Finset.mem_toList.1 hK)).2)
  refine ⟨S₂, ?_, hreg₂, hw₂, fun α hne => ?_⟩
  · have hC_le : (CNF.parityOnEq C (χ v)).length ≤ 2 ^ B :=
      (CNF.length_parityOnEq_le C (χ v)).trans
        (Nat.pow_le_pow_right two_pos
          ((Finset.card_le_card Finset.subset_union_right).trans hB_here))
    have hDI_le : badD.card * 2 ^ I.card ≤ 2 ^ B := by
      calc badD.card * 2 ^ I.card
          ≤ 2 ^ D.card * 2 ^ I.card := Nat.mul_le_mul_right _ hbadD_card
        _ = 2 ^ (D.card + I.card) := (pow_add 2 _ _).symm
        _ = 2 ^ (A ∪ C).card := by rw [hcard_DI]
        _ ≤ 2 ^ B := Nat.pow_le_pow_right two_pos hB_here
    rw [hUeq, Finset.card_insert_of_notMem hvNotU]
    rw [Finset.length_toList] at hsz₂
    calc S₂.size ≤ S₀.size + (CNF.parityOnEq C (χ v)).length + badD.card * 2 ^ I.card := by omega
      _ ≤ 2 * (forgottenVerts child).card * 2 ^ B + 2 ^ B + 2 ^ B := by omega
      _ = 2 * ((forgottenVerts child).card + 1) * 2 ^ B := by ring
  · let Kα : Finset E := D.filter fun e => α e = true
    have hKα_mem : Kα ∈ badD.toList := by
      rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      have hcongr : parityOn D (fun e => decide (e ∈ Kα)) = parityOn D α :=
        parityOn_congr fun e he => by simp [Kα, he]
      rw [hcongr, ← hD_eq]
      exact hne
    obtain ⟨i, hi⟩ := htab₂ Kα hKα_mem
    refine ⟨i, fun l hl => ?_⟩
    have hm := Clause.mem_exclude.1 (hi l hl)
    have hval : decide (l.1 ∈ Kα) = α l.1 := by simp [Kα, hm.1]
    exact Clause.mem_exclude.2 ⟨hD_eq.symm ▸ hm.1, hval ▸ hm.2⟩

/-- Bottom-up dynamic programming along `T : NiceTree V`: builds a regular Resolution DAG prefix
of size at most `2 * #(forgottenVerts T) * 2 ^ B` and clause width at most `B` (for
`maxForgetBoundary ends T ≤ B`) deriving a subclause of
`Clause.exclude (edgeCut ends (forgottenVerts T)) α` for every wrong-parity assignment `α`. -/
private theorem exists_regDAGState_of_niceTree (ends : E → Sym2 V) (χ : V → Bool) (B : ℕ) :
    ∀ (T : NiceTree V), SubtreeValid (toSimpleGraph ends) T → maxForgetBoundary ends T ≤ B →
      ∃ S : RegDAGState (CNF.tseitinFormula ends χ),
        S.size ≤ 2 * (forgottenVerts T).card * 2 ^ B ∧
        S.RegularIn (internalEdges ends T) ∧
        S.WidthLe B ∧
        ∀ α : E → Bool,
          parityOn (edgeCut ends (forgottenVerts T)) α ≠ parityOn (forgottenVerts T) χ →
            ∃ i : Fin S.size,
              ∀ l ∈ dagClause S.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts T)) α := by
  intro T
  induction T with
  | leaf =>
    intro _ _
    refine ⟨RegDAGState.empty _, by simp [RegDAGState.empty],
      RegDAGState.empty_regularIn _ _, RegDAGState.empty_widthLe _ _, fun α hne => ?_⟩
    simp [forgottenVerts_leaf, parityOn] at hne
  | introduce v child ih =>
    intro hT hB
    obtain ⟨S, hsz, hreg, hw, htab⟩ := ih (subtreeValid_introduce hT) hB
    have hf : forgottenVerts (.introduce v child) = forgottenVerts child :=
      forgottenVerts_introduce hT.1.1
    have hint : internalEdges ends (.introduce v child) = internalEdges ends child := by
      simp [internalEdges, hf]
    exact ⟨S, by rwa [hf], by rwa [hint], hw, by simpa only [hf] using htab⟩
  | join left right ihL ihR =>
    intro hT hB
    obtain ⟨SL, hszL, hregL, hwL, htabL⟩ :=
      ihL (subtreeValid_join_left hT) ((le_max_left _ _).trans hB)
    obtain ⟨SR, hszR, hregR, hwR, htabR⟩ :=
      ihR (subtreeValid_join_right hT) ((le_max_right _ _).trans hB)
    exact exists_regDAGState_join ends χ B hT hszL hregL hwL htabL hszR hregR hwR htabR
  | forget v child ih =>
    intro hT hB
    obtain ⟨S₀, hsz₀, hreg₀, hw₀, htab₀⟩ :=
      ih (subtreeValid_forget hT) ((le_max_right _ _).trans hB)
    exact exists_regDAGState_forget ends χ B hT.1.1 ((le_max_left _ _).trans hB)
      hsz₀ hreg₀ hw₀ htab₀

omit [Fintype E] in
/-- Convert a `RegDAGState` with a node deriving `[]` into a regular `CNF.ResolutionDAG`. -/
private theorem regularRefutableInSize_of_state {φ : CNF E} {S : RegDAGState φ}
    {A : Finset E} (hreg : S.RegularIn A) {root : Fin S.size}
    (hroot : dagClause S.step root = []) :
    φ.RegularRefutableInSize S.size := by
  let P : CNF.ResolutionDAG φ :=
    { size := S.size
      step := S.step
      valid := S.valid
      root := root
      root_eq_nil := hroot }
  have hpath : ∀ (i : Fin P.size) (vs : List E), P.DAGPath i vs → StatePath S i vs := by
    intro i vs hp
    induction hp with
    | mem hm => exact .mem hm
    | resolve_left hm _ ih => exact .resolve_left hm ih
    | resolve_right hm _ ih => exact .resolve_right hm ih
  exact ⟨P, fun vs hp => (hreg root vs (hpath root vs hp)).1, le_rfl⟩

omit [Fintype E] in
/-- Convert a `RegDAGState` with width bound `w` and node deriving `[]` into `RefutableInWidth`. -/
private theorem refutableInWidth_of_state {φ : CNF E} {S : RegDAGState φ} {w : ℕ}
    (hw : S.WidthLe w) {root : Fin S.size} (hroot : dagClause S.step root = []) :
    φ.RefutableInWidth w := by
  -- Build prefix list directly by induction on `k ≤ S.size`.
  have hpref : ∀ (k : ℕ) (hk : k ≤ S.size),
      ∃ ls : List (Clause E), φ.IsProof ls ∧
        (∀ c ∈ ls, c.width ≤ w) ∧
        ∀ j : Fin S.size, j.val < k → dagClause S.step j ∈ ls := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], .nil, by simp, fun _ hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ls, hpf, hlsW, hmem⟩ := ih (Nat.le_of_lt hk)
      let ik : Fin S.size := ⟨k, hk⟩
      have hvalid := S.valid ik
      have hpf' : φ.IsProof (dagClause S.step ik :: ls) := by
        cases hstep : S.step ik with
        | mem c =>
          simp only [DAGStepValid, hstep] at hvalid
          rw [dagClause_mem _ hstep]
          exact hpf.mem hvalid
        | resolve v l r =>
          simp only [DAGStepValid, hstep] at hvalid
          rw [dagClause_resolve _ hstep]
          exact hpf.resolvent v (hmem ⟨l.val, Nat.lt_trans l.isLt hk⟩ l.isLt)
            (hmem ⟨r.val, Nat.lt_trans r.isLt hk⟩ r.isLt) hvalid.1 hvalid.2
      refine ⟨dagClause S.step ik :: ls, hpf', List.forall_mem_cons.2 ⟨hw ik, hlsW⟩, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
      · exact List.mem_cons_of_mem _ (hmem j hlt)
      · exact (Fin.ext heq : j = ik) ▸ List.mem_cons_self
  obtain ⟨ls, hpf, hlsW, hmem⟩ := hpref S.size le_rfl
  exact ⟨ls, hpf, hroot ▸ hmem root root.isLt, hlsW⟩

/-- **Regular Resolution upper bound from any `NiceTreeDecomposition`** (sharper edge-boundary
parameterization): every odd-charge Tseitin formula admits a regular Resolution refutation of
size at most `2 * |V| * 2 ^ maxForgetBoundary ends N.tree` and width at most
`maxForgetBoundary ends N.tree`. -/
theorem regularRefutableInSize_and_width_of_niceTreeDecomposition {ends : E → Sym2 V}
    {χ : V → Bool} (hodd : parityOn Finset.univ χ = true)
    (N : (toSimpleGraph ends).NiceTreeDecomposition) :
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card V * 2 ^ maxForgetBoundary ends N.tree) ∧
    (CNF.tseitinFormula ends χ).RefutableInWidth (maxForgetBoundary ends N.tree) := by
  obtain ⟨S, hsz, hreg, hw, htab⟩ :=
    exists_regDAGState_of_niceTree ends χ (maxForgetBoundary ends N.tree) N.tree
      (subtreeValid_of_niceTreeDecomposition N) le_rfl
  have hUuniv : forgottenVerts N.tree = Finset.univ := by
    ext v
    simp [forgottenVerts, N.bag_root, N.exists_mem_bag v]
  have hcut_empty : edgeCut ends (forgottenVerts N.tree) = ∅ := by
    rw [hUuniv]
    ext e
    simp [mem_edgeCut]
  have hne : parityOn (edgeCut ends (forgottenVerts N.tree)) (fun _ => false) ≠
      parityOn (forgottenVerts N.tree) χ := by
    rw [hcut_empty, hUuniv, hodd]
    simp [parityOn]
  obtain ⟨root, hroot⟩ := htab (fun _ => false) hne
  have hnil : dagClause S.step root = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro l hl
    have hm := Clause.mem_exclude.1 (hroot l hl)
    rw [hcut_empty] at hm
    exact Finset.notMem_empty l.1 hm.1
  have hsz_le : S.size ≤ 2 * Fintype.card V * 2 ^ maxForgetBoundary ends N.tree := by
    simpa [hUuniv] using hsz
  exact ⟨(regularRefutableInSize_of_state hreg hnil).mono hsz_le,
    refutableInWidth_of_state hw hnil⟩

/-- **Regular Resolution upper bound from any `NiceTreeDecomposition`** in terms of `N.width` and
maximum non-loop vertex degree `Δ`. -/
theorem regularRefutableInSize_of_niceTreeDecomposition {ends : E → Sym2 V} {χ : V → Bool}
    (hodd : parityOn Finset.univ χ = true) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (N : (toSimpleGraph ends).NiceTreeDecomposition) :
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card V * 2 ^ ((N.width + 1) * Δ)) := by
  have hB : maxForgetBoundary ends N.tree ≤ (N.width + 1) * Δ :=
    maxForgetBoundary_le hΔ (subtreeValid_of_niceTreeDecomposition N)
  refine (regularRefutableInSize_and_width_of_niceTreeDecomposition hodd N).1.mono ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hB)

/-- **Treewidth-parameterized regular Resolution upper bound** after
[ItsyksonSmirnov2026] and [AlekhnovichRazborov2008] for every odd-charge Tseitin formula
on a finite multigraph with maximum non-loop degree `Δ`:
`RegularRefutableInSize (CNF.tseitinFormula ends χ) (2 * |V| * 2 ^ ((tw(G) + 1) * Δ))`. -/
theorem regularRefutableInSize_of_treewidth {ends : E → Sym2 V} {χ : V → Bool}
    (hodd : parityOn Finset.univ χ = true) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) :
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card V * 2 ^ (((toSimpleGraph ends).treewidth + 1) * Δ)) := by
  obtain ⟨_, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := toSimpleGraph ends)
  obtain ⟨N, hNw, -⟩ := D.exists_niceTreeDecomposition
  refine (regularRefutableInSize_of_niceTreeDecomposition hodd hΔ N).mono ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right Δ (by omega)))

/-- **Treewidth-parameterized Resolution width upper bound** after
[ItsyksonSmirnov2026]: every odd-charge Tseitin formula on a
finite multigraph with maximum non-loop degree `Δ` is
refutable in width at most `(tw(G) + 1) * Δ`. -/
theorem refutableInWidth_of_treewidth {ends : E → Sym2 V} {χ : V → Bool}
    (hodd : parityOn Finset.univ χ = true) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) :
    (CNF.tseitinFormula ends χ).RefutableInWidth
      (((toSimpleGraph ends).treewidth + 1) * Δ) := by
  obtain ⟨_, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := toSimpleGraph ends)
  obtain ⟨N, hNw, -⟩ := D.exists_niceTreeDecomposition
  have hB : maxForgetBoundary ends N.tree ≤ (N.width + 1) * Δ :=
    maxForgetBoundary_le hΔ (subtreeValid_of_niceTreeDecomposition N)
  exact (regularRefutableInSize_and_width_of_niceTreeDecomposition hodd N).2.mono
    (hB.trans (Nat.mul_le_mul_right Δ (by omega)))

end NiceTreeDP

end Cslib.Logic.PL.Tseitin
