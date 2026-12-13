/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Group.End
import Mathlib.Order.Interval.Finset.Nat

/-!
# Towers of coverings and routes

A *tower* (`Cslib.CoveringTower.Tower h b D J r`) has levels `j ≤ J` of chambers `X j` with
typed edges `Ed j` and vertices `V j i` of every type `i : Fin h`. Every chamber sits at one
vertex of every type, at one of `b` places (`Fl`), and the edges of the other types are the near
pairs (`Nr`) at the vertices of type `i`. Maps `X j → X (j + 1)` (with the induced maps on
edges and vertices) and the hosts of the vertices connect the levels. The parameter `D` is not a
pointwise fibre size of the chamber map: it is the ratio `|X j| = D · |X (j + 1)|` of the chamber
counts (`card_X`) and a bound on the number of edges over every edge of the next level
(`fibre`). *Routes* (`Cslib.CoveringTower.Routes`) are walks
between all pairs of chambers of level `0`, of bounded length and bounded use of every edge.

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], modules `Nc.Tow.Defs`, `Nc.Tow.Rank`, and
`Nc.Tow.Path`.

## Main definitions

* `Cslib.CoveringTower.Tower`: the interface.
* `Cslib.CoveringTower.Tower.Walk`: walks along edges.
* `Cslib.CoveringTower.Tower.nodeAt`: the chamber after `s` steps.
* `Cslib.CoveringTower.Routes`: routes of length at most `m` using every edge at most `Uu` times.
* `Cslib.CoveringTower.Routes.path`, `Routes.pn`, `Routes.pl`: a route through a middle chamber,
  its chambers and its length.
* `Cslib.CoveringTower.rk`: the rank of an element within its key class.

## Main results

* `Cslib.CoveringTower.rk_lt`, `Cslib.CoveringTower.injOn_rk`: ranks are below the class size and
  injective on every class.
* `Cslib.CoveringTower.Tower.walk_append`, `Cslib.CoveringTower.Tower.walk_reverse`: walk
  concatenation and reversal.
* `Cslib.CoveringTower.Routes.exists_edge`: every step of a route is an edge between successive
  chambers.
-/

public section

namespace Cslib.CoveringTower

open Finset

/-- A tower of coverings with `J` steps and `h` types; `b` places at a vertex, chamber-count
ratio and edge-fibre bound `D` between levels, and `r` edges of every type per chamber on
average (`card_ed`) and at most `r` at every chamber (`deg`). -/
structure Tower (h b D J r : ℕ) where
  /-- chambers -/
  X : ℕ → Type
  /-- typed edges -/
  Ed : ℕ → Type
  /-- vertices of type `i` -/
  V : ℕ → Fin h → Type
  /-- the chambers at a vertex -/
  Fl : Type
  /-- the near pairs at a vertex -/
  Nr : Type
  [fX : ∀ j, Fintype (X j)]
  [dX : ∀ j, DecidableEq (X j)]
  [fE : ∀ j, Fintype (Ed j)]
  [dE : ∀ j, DecidableEq (Ed j)]
  [fV : ∀ j i, Fintype (V j i)]
  [dV : ∀ j i, DecidableEq (V j i)]
  [fF : Fintype Fl]
  [dF : DecidableEq Fl]
  [fN : Fintype Nr]
  [dN' : DecidableEq Nr]
  /-- the ends of an edge -/
  e0 : ∀ {j}, Ed j → X j
  /-- the ends of an edge -/
  e1 : ∀ {j}, Ed j → X j
  e_ne : ∀ {j} (e : Ed j), e0 e ≠ e1 e
  /-- the type of an edge -/
  ty : ∀ {j}, Ed j → Fin h
  card_ed : ∀ j ≤ J, ∀ i, 2 * (univ.filter fun e : Ed j => ty e = i).card = r * Fintype.card (X j)
  deg : ∀ j ≤ J, ∀ (c : X j) i,
      (univ.filter fun e : Ed j => ty e = i ∧ (e0 e = c ∨ e1 e = c)).card ≤ r
  /-- the vertex of a chamber -/
  vx : ∀ {j} i, X j → V j i
  /-- the place of a chamber at its vertex -/
  co : ∀ {j}, Fin h → X j → Fl
  vx_co : ∀ {j}, j ≤ J → ∀ i, Function.Bijective fun c : X j => (vx i c, co i c)
  card_fl : Fintype.card Fl = b
  /-- the ends of a near pair -/
  cN : Nr → Fl
  /-- the ends of a near pair -/
  dN : Nr → Fl
  n_ne : ∀ ν, cN ν ≠ dN ν
  /-- the edges of types other than `i` are the near pairs at the vertices of type `i` -/
  nr : ∀ {j}, j ≤ J → ∀ i, {e : Ed j // ty e ≠ i} ≃ V j i × Nr
  nr_vx0 : ∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}), vx i (e0 e.val) = (nr hj i e).1
  nr_vx1 : ∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}), vx i (e1 e.val) = (nr hj i e).1
  nr_co : ∀ {j} (hj : j ≤ J) i (e : {e : Ed j // ty e ≠ i}),
    s(co i (e0 e.val), co i (e1 e.val)) = s(cN (nr hj i e).2, dN (nr hj i e).2)
  /-- the covering -/
  π : ∀ {j}, X j → X (j + 1)
  /-- the covering on edges -/
  πE : ∀ {j}, Ed j → Ed (j + 1)
  /-- the covering on vertices -/
  πV : ∀ {j} {i}, V j i → V (j + 1) i
  π_ends : ∀ {j}, j < J → ∀ e : Ed j, s(e0 (πE e), e1 (πE e)) = s(π (e0 e), π (e1 e))
  π_ty : ∀ {j}, j < J → ∀ e : Ed j, ty (πE e) = ty e
  card_X : ∀ j < J, Fintype.card (X j) = D * Fintype.card (X (j + 1))
  fibre : ∀ {j}, j < J → ∀ ē : Ed (j + 1), (univ.filter fun e : Ed j => πE e = ē).card ≤ D
  π_vx : ∀ {j}, j < J → ∀ i (c : X j), vx i (π c) = πV (vx i c)
  π_co : ∀ {j}, j < J → ∀ i (c : X j), co i (π c) = co i c
  /-- hosts -/
  host : ∀ {j} i, V j i → X (j + 1)
  host_inj : ∀ {j}, j < J → ∀ i, Function.Injective (host i : V j i → X (j + 1))
  host_vx : ∀ {j}, j < J → ∀ i (v : V j i), vx i (host i v) = πV v

attribute [instance] Tower.fX Tower.dX Tower.fE Tower.dE Tower.fV Tower.dV Tower.fF Tower.dF
    Tower.fN Tower.dN'

namespace Tower

variable {h b D J r : ℕ} (T : Tower h b D J r)

/-- The other end of an edge. -/
@[expose] def step {j : ℕ} (e : T.Ed j) (c : T.X j) : T.X j := if T.e0 e = c then T.e1 e else T.e0 e

/-- The list of edges is a walk from `c` to `c'`. -/
@[expose] def Walk {j : ℕ} : T.X j → List (T.Ed j) → T.X j → Prop
  | c, [], c' => c = c'
  | c, e :: l, c' => (T.e0 e = c ∨ T.e1 e = c) ∧ Walk (T.step e c) l c'

end Tower

/-- Routes: a walk from every chamber of `X 0` to every other one, at most `m` steps, in which
every edge is used at
most `Uu` times in all. -/
structure Routes {h b D J r : ℕ} (T : Tower h b D J r) (m Uu : ℕ) where
  /-- the route -/
  rt : T.X 0 → T.X 0 → List (T.Ed 0)
  walk : ∀ c c', T.Walk c (rt c c') c'
  len : ∀ c c', (rt c c').length ≤ m
  use : ∀ e : T.Ed 0, ∑ c, ∑ c', (rt c c').count e ≤ Uu

/-! ### Ranks within key classes -/

section Rank

variable {U κ : Type*} [DecidableEq κ] (idx : U → ℕ) (key : U → κ)

/-- The rank of an element among those with the same key. -/
def rk (F : Finset U) (u : U) : ℕ := (F.filter fun v => key v = key u ∧ idx v < idx u).card

variable {idx key}

/-- The rank of `u` is the number of elements of `F` with its key and a smaller index. -/
theorem rk_eq (F : Finset U) (u : U) :
    rk idx key F u = (F.filter fun v => key v = key u ∧ idx v < idx u).card := by
  rw [rk]

theorem rk_congr {F F' : Finset U} {u : U} (h : ∀ v, key v = key u → (v ∈ F ↔ v ∈ F')) :
    rk idx key F u = rk idx key F' u := by
  rw [rk_eq, rk_eq]
  refine congrArg card (ext fun v => ?_)
  simp only [mem_filter, and_congr_left_iff]
  exact fun ⟨h2, _⟩ => h v h2

theorem rk_lt {F : Finset U} {u : U} (hu : u ∈ F) : rk idx key F u <
    (F.filter fun v => key v = key u).card := by
  refine card_lt_card ((ssubset_iff_of_subset fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩).mpr ?_)
  exact ⟨u, mem_filter.mpr ⟨hu, rfl⟩, fun h => lt_irrefl _ (mem_filter.mp h).2.2⟩

theorem rk_lt_rk {F : Finset U} {u v : U} (hu : u ∈ F) (huv : key u = key v) (h : idx u < idx v) :
    rk idx key F u < rk idx key F v := by
  refine card_lt_card ?_
  rw [ssubset_iff_of_subset]
  · exact ⟨u, mem_filter.mpr ⟨hu, huv, h⟩, fun h => lt_irrefl _ (mem_filter.mp h).2.2⟩
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨h1, h2.trans huv, h3.trans h⟩

theorem rk_inj (hidx : Function.Injective idx) {F : Finset U} {u v : U} (hu : u ∈ F) (hv : v ∈ F)
    (huv : key u = key v) (h : rk idx key F u = rk idx key F v) : u = v := by
  rcases lt_trichotomy (idx u) (idx v) with h1 | h1 | h1
  · have := rk_lt_rk hu huv h1
    omega
  · exact hidx h1
  · have := rk_lt_rk hv huv.symm h1
    omega

/-- The rank is injective on every key fiber. -/
theorem injOn_rk (hidx : Function.Injective idx) (F : Finset U) (k : κ) :
    Set.InjOn (rk idx key F) (F.filter fun u => key u = k) := by
  intro u hu v hv h
  have hu' := mem_filter.1 (mem_coe.1 hu)
  have hv' := mem_filter.1 (mem_coe.1 hv)
  exact rk_inj hidx hu'.1 hv'.1 (hu'.2.trans hv'.2.symm) h

theorem card_rk_le (hidx : Function.Injective idx) (F : Finset U) (k : κ) (a b : ℕ) :
    (F.filter fun u => key u = k ∧ a ≤ rk idx key F u ∧ rk idx key F u < b).card ≤ b - a := by
  rw [← Nat.card_Ico]
  refine card_le_card_of_injOn (rk idx key F) ?_ ?_
  · intro u hu
    have := (mem_filter.1 (mem_coe.1 hu)).2
    exact mem_coe.2 (mem_Ico.2 this.2)
  · refine (injOn_rk (key := key) hidx F k).mono fun u hu => ?_
    have hu' := mem_filter.1 (mem_coe.1 hu)
    exact mem_coe.2 (mem_filter.2 ⟨hu'.1, hu'.2.1⟩)

/-- Every rank occurs. -/
theorem exists_rk (hidx : Function.Injective idx) (F : Finset U) (k : κ) {w : ℕ}
    (hw : w < (F.filter fun u => key u = k).card) : ∃ u ∈ F, key u = k ∧ rk idx key F u = w := by
  have hinj := injOn_rk (key := key) hidx F k
  have himg : (F.filter fun u => key u = k).image (rk idx key F) =
      range (F.filter fun u => key u = k).card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro ρ hρ
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hρ
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      exact mem_range.2 (h2 ▸ rk_lt h1)
    · rw [card_range, card_image_of_injOn hinj]
  obtain ⟨u, hu, rfl⟩ := mem_image.1 (himg ▸ mem_range.2 hw)
  exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2, rfl⟩

end Rank

/-! ### Walks and routes in a tower -/

namespace Tower

variable {h b D J r : ℕ} {T : Tower h b D J r} {j : ℕ}

theorem step_ends (e : T.Ed j) {c : T.X j} (hc : T.e0 e = c ∨ T.e1 e = c) :
    s(T.e0 e, T.e1 e) = s(c, T.step e c) := by
  unfold step
  by_cases h0 : T.e0 e = c
  · rw [ite_eq_left h0, h0]
  · rw [ite_eq_right h0, hc.resolve_left h0, Sym2.eq_swap]

theorem step_ne (e : T.Ed j) {c : T.X j} (hc : T.e0 e = c ∨ T.e1 e = c) : c ≠ T.step e c := by
  intro heq
  have h1 := step_ends e hc
  rw [← heq, Sym2.eq_iff] at h1
  rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> exact T.e_ne e (h2.trans h3.symm)

theorem step_mem (e : T.Ed j) {c : T.X j} (hc : T.e0 e = c ∨ T.e1 e = c) :
    T.e0 e = T.step e c ∨ T.e1 e = T.step e c := by
  rcases Sym2.eq_iff.mp (step_ends e hc) with ⟨_, h3⟩ | ⟨h2, _⟩
  exacts [Or.inr h3, Or.inl h2]

theorem step_step (e : T.Ed j) {c : T.X j} (hc : T.e0 e = c ∨ T.e1 e = c) : T.step e (T.step e c) =
    c := by
  have h2 := step_ends e (step_mem e hc)
  rw [step_ends e hc, Sym2.eq_iff] at h2
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, _⟩
  exacts [h4.symm.trans h3.symm, h3.symm]

/-- The chamber after `s` steps. -/
def nodeAt (c : T.X j) (l : List (T.Ed j)) (s : ℕ) : T.X j :=
    (l.take s).foldl (fun c e => T.step e c) c

theorem nodeAt_cons (c : T.X j) (e : T.Ed j) (l : List (T.Ed j)) (s : ℕ) :
    nodeAt c (e :: l) (s + 1) = nodeAt (T.step e c) l s := by rfl

theorem walk_end {c c' : T.X j} {l : List (T.Ed j)} (hw : T.Walk c l c') : nodeAt c l l.length =
    c' := by
  induction l generalizing c with
  | nil => exact hw
  | cons e l ih =>
    rw [List.length_cons, nodeAt_cons]
    exact ih hw.2

theorem walk_step {c c' : T.X j} {l : List (T.Ed j)} (hw : T.Walk c l c') {s : ℕ} {e : T.Ed j}
    (he : l[s]? = some e) : (T.e0 e = nodeAt c l s ∨ T.e1 e = nodeAt c l s) ∧
      nodeAt c l (s + 1) = T.step e (nodeAt c l s) := by
  induction l generalizing c s with
  | nil => simp at he
  | cons e' l ih =>
    cases s with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      exact he ▸ ⟨hw.1, rfl⟩
    | succ s =>
      rw [nodeAt_cons, nodeAt_cons]
      exact ih hw.2 (by simpa using he)

theorem walk_append {c c' c'' : T.X j} {l l' : List (T.Ed j)} (h1 : T.Walk c l c')
    (h2 : T.Walk c' l' c'') :
    T.Walk c (l ++ l') c'' := by
  induction l generalizing c with
  | nil => exact h1 ▸ h2
  | cons e l ih => exact ⟨h1.1, ih h1.2⟩

theorem walk_reverse {c c' : T.X j} {l : List (T.Ed j)} (h1 : T.Walk c l c') : T.Walk c' l.reverse
    c := by
  induction l generalizing c with
  | nil => exact h1.symm
  | cons e l ih =>
    rw [List.reverse_cons]
    refine walk_append (ih h1.2) ⟨step_mem e h1.1, ?_⟩
    exact step_step e h1.1

end Tower

namespace Routes

variable {h b D J r : ℕ} {T : Tower h b D J r} {m Uu : ℕ} (R : Routes T m Uu)

/-- The path from `c` to `c'` by way of `γ`. -/
def path (c c' γ : T.X 0) : List (T.Ed 0) := R.rt c γ ++ (R.rt c' γ).reverse

/-- The path from `c` to `c'` by way of `γ` is the route from `c` to `γ` followed by the reversed
route from `c'` to `γ`. -/
theorem path_def (c c' γ : T.X 0) : R.path c c' γ = R.rt c γ ++ (R.rt c' γ).reverse := by
  rw [path]

theorem path_walk (c c' γ : T.X 0) : T.Walk c (R.path c c' γ) c' :=
  Tower.walk_append (R.walk c γ) (Tower.walk_reverse (R.walk c' γ))

theorem length_path (c c' γ : T.X 0) : (R.path c c' γ).length ≤ 2 * m := by
  rw [path, List.length_append, List.length_reverse]
  have := R.len c γ
  have := R.len c' γ
  omega

theorem exists_end (c c' γ : T.X 0) : ∃ s, Tower.nodeAt c (R.path c c' γ) s = c' :=
  ⟨_, Tower.walk_end (R.path_walk c c' γ)⟩

/-- The number of steps until the end is reached for the first time. -/
def pl (c c' γ : T.X 0) : ℕ := Nat.find (R.exists_end c c' γ)

/-- The chamber after `s` steps. -/
def pn (c c' γ : T.X 0) (s : ℕ) : T.X 0 := Tower.nodeAt c (R.path c c' γ) s

/-- A route is at its first chamber after no steps. -/
theorem pn_zero (c c' γ : T.X 0) : R.pn c c' γ 0 = c := by rfl

theorem pn_pl (c c' γ : T.X 0) : R.pn c c' γ (R.pl c c' γ) = c' :=
    Nat.find_spec (R.exists_end c c' γ)

theorem pn_ne (c c' γ : T.X 0) {s : ℕ} (hs : s < R.pl c c' γ) : R.pn c c' γ s ≠ c' :=
  Nat.find_min (R.exists_end c c' γ) hs

theorem pl_le (c c' γ : T.X 0) : R.pl c c' γ ≤ (R.path c c' γ).length :=
  Nat.find_min' _ (Tower.walk_end (R.path_walk c c' γ))

theorem pl_pos {c c' : T.X 0} (hne : c ≠ c') (γ : T.X 0) : 0 < R.pl c c' γ := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have := R.pn_pl c c' γ
  rw [h0] at this
  exact hne this

/-- The edge of step `s`. -/
theorem exists_edge (c c' γ : T.X 0) {s : ℕ} (hs : s < R.pl c c' γ) :
    ∃ e, (R.path c c' γ)[s]? = some e ∧ s(T.e0 e, T.e1 e) = s(R.pn c c' γ s, R.pn c c' γ (s + 1)) ∧
      R.pn c c' γ s ≠ R.pn c c' γ (s + 1) := by
  have hlt : s < (R.path c c' γ).length := lt_of_lt_of_le hs (R.pl_le c c' γ)
  obtain ⟨h1, h2⟩ := Tower.walk_step (R.path_walk c c' γ) (List.getElem?_eq_getElem hlt)
  refine ⟨(R.path c c' γ)[s], List.getElem?_eq_getElem hlt, ?_, ?_⟩ <;> unfold pn <;> rw [h2]
  exacts [Tower.step_ends _ h1, Tower.step_ne _ h1]

end Routes

end Cslib.CoveringTower
