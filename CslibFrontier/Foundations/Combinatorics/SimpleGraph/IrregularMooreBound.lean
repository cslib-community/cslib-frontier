/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/SimpleGraph/Girth.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Moore Bound for Irregular Graphs

For a `d`-regular finite simple graph of girth `g`, expanding a breadth-first tree of depth
`⌊(g - 1) / 2⌋` around a vertex (for odd `g = 2r + 1`) or an edge (for even `g = 2r`) gives the
classical Moore lower bound `SimpleGraph.mooreBound d g` on the number of vertices:
* `mooreBound d (2 * r + 1) = 1 + d * ∑ i ∈ range r, (d - 1) ^ i`,
* `mooreBound d (2 * r) = 2 * ∑ i ∈ range r, (d - 1) ^ i`.

Alon, Hoory, and Linial [AlonHooryLinial2002, Theorem 1] proved that the same lower bound holds for
arbitrary (possibly irregular) finite simple graphs of average degree at least `d ≥ 2`, resolving a
problem of Bollobás (*Extremal Graph Theory*, p. 163, Problem 10). The proof deletes vertices of
degree at most `1` without decreasing the average degree or the extended girth, runs the stationary
non-returning random walk on `G.Dart`, lower-bounds the normalized `l`-step walk counts via the
uniform log-sum inequality (`Real.sum_mul_log_div_card_le`) and convexity of `x ↦ x log (x - 1)` on
`[2, ∞)`, and injects short non-returning walks from a fixed dart into the vertex set whenever no
cycle of length less than `g` exists.

## Main definitions

* `SimpleGraph.mooreBound`: the odd- and even-girth Moore function `n₀(d, g)` for `d : ℝ` and
  `g : ℕ` [AlonHooryLinial2002, p. 1].

## Main results

* `SimpleGraph.mooreBound_two_mul_add_one`, `SimpleGraph.mooreBound_two_mul`: odd- and even-girth
  formulas for `SimpleGraph.mooreBound`.
* `SimpleGraph.mooreBound_le_card_of_le_egirth`: **Alon–Hoory–Linial irregular Moore bound**
  [AlonHooryLinial2002, Theorem 1] — if `2 ≤ d`, `d ≤ (∑ v, G.degree v) / |V|`, and
  `(g : ℕ∞) ≤ G.egirth`, then `mooreBound d g ≤ |V|`.
* `SimpleGraph.mooreBound_girth_le_card`: direct `G.girth` form `mooreBound d G.girth ≤ |V|` for any
  finite simple graph of average degree at least `d ≥ 2` (which necessarily contains a cycle).

## References

* [N. Alon, S. Hoory, N. Linial, *The Moore Bound for Irregular Graphs*][AlonHooryLinial2002]
-/

public section

namespace SimpleGraph

open Finset

/-! ### The Moore bound function -/

/-- The Moore bound `n₀(d, g)` for average degree `d : ℝ` and girth `g : ℕ`
[Alon, Hoory, and Linial, p. 1][AlonHooryLinial2002]:
`1 + d * ∑ i ∈ range r, (d - 1) ^ i` for `g = 2 * r + 1`, and
`2 * ∑ i ∈ range r, (d - 1) ^ i` for `g = 2 * r`. -/
@[expose] def mooreBound (d : ℝ) (g : ℕ) : ℝ :=
  if g % 2 = 1 then
    1 + d * ∑ i ∈ range (g / 2), (d - 1) ^ i
  else
    2 * ∑ i ∈ range (g / 2), (d - 1) ^ i

@[simp] theorem mooreBound_two_mul_add_one (d : ℝ) (r : ℕ) :
    mooreBound d (2 * r + 1) = 1 + d * ∑ i ∈ range r, (d - 1) ^ i := by
  simp [mooreBound, Nat.add_mod, show (2 * r + 1) / 2 = r by omega]

@[simp] theorem mooreBound_two_mul (d : ℝ) (r : ℕ) :
    mooreBound d (2 * r) = 2 * ∑ i ∈ range r, (d - 1) ^ i := by
  simp [mooreBound]

private theorem mooreBound_two_mul_add_one_eq_add_sums (d : ℝ) (r : ℕ) :
    mooreBound d (2 * r + 1) =
      (∑ i ∈ range (r + 1), (d - 1) ^ i) + ∑ i ∈ range r, (d - 1) ^ i := by
  rw [mooreBound_two_mul_add_one, sum_range_succ', pow_zero, add_comm _ (1 : ℝ), add_assoc,
    ← sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

/-! ### Convexity of `x ↦ x * log (x - 1)` on `[2, ∞)` -/

private theorem hasDerivAt_log_sub_one {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => Real.log (y - 1)) (x - 1)⁻¹ x := by
  simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).log (sub_pos.mpr hx).ne'

private theorem convexOn_mul_log_sub_one :
    ConvexOn ℝ (Set.Ici (2 : ℝ)) fun x => x * Real.log (x - 1) := by
  let f' (x : ℝ) : ℝ := Real.log (x - 1) + 1 + (x - 1)⁻¹
  have hcont : ContinuousOn (fun x : ℝ => x * Real.log (x - 1)) (Set.Ici 2) :=
    continuousOn_id.mul ((continuousOn_id.sub continuousOn_const).log
      fun x (hx : 2 ≤ x) => show x - 1 ≠ 0 by linarith)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 2) hcont
    (f' := f') (f'' := fun x => (x - 2) / (x - 1) ^ 2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · have hx1 : 1 < x := by linarith [show 2 < x by simpa [interior_Ici] using hx]
    have hsub : x - 1 ≠ 0 := (sub_pos.mpr hx1).ne'
    refine (((hasDerivAt_id x).mul (hasDerivAt_log_sub_one hx1)).congr_deriv ?_).hasDerivWithinAt
    simp only [f', id]; field_simp [hsub]; ring
  · have hx1 : 1 < x := by linarith [show 2 < x by simpa [interior_Ici] using hx]
    have hsub : x - 1 ≠ 0 := (sub_pos.mpr hx1).ne'
    have hinv : HasDerivAt (fun y : ℝ => (y - 1)⁻¹) (-1 / (x - 1) ^ 2) x :=
      ((hasDerivAt_id x).sub_const (1 : ℝ)).fun_inv hsub
    refine ((((hasDerivAt_log_sub_one hx1).add_const 1).add hinv).congr_deriv ?_).hasDerivWithinAt
    field_simp [hsub]; ring
  · have hx2 : 2 < x := by simpa [interior_Ici] using hx
    exact div_nonneg (by linarith) (sq_nonneg _)

/-- Jensen consequence for degrees `≥ 2`: if `2 ≤ d ≤ (∑ v, deg v) / |V|`, then
`log (d - 1) ≤ (∑ v, deg v * log (deg v - 1)) / ∑ v, deg v`. -/
private theorem log_sub_one_le_weighted_log {V : Type*} [Fintype V] [Nonempty V]
    {deg : V → ℕ} (hmin : ∀ v, 2 ≤ deg v) {d : ℝ} (hd : 2 ≤ d)
    (havg : d ≤ (∑ v, (deg v : ℝ)) / Fintype.card V) :
    Real.log (d - 1) ≤ (∑ v, (deg v : ℝ) * Real.log ((deg v : ℝ) - 1)) / ∑ v, (deg v : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set dbar : ℝ := (∑ v, (deg v : ℝ)) / Fintype.card V
  have hdbar : 2 ≤ dbar := hd.trans havg
  have hsum_eq : ∑ v, (deg v : ℝ) = dbar * Fintype.card V := (div_mul_cancel₀ _ hn.ne').symm
  have hsum_pos : (0 : ℝ) < ∑ v, (deg v : ℝ) := by nlinarith
  have hj := convexOn_mul_log_sub_one.map_sum_le (t := univ)
    (w := fun _ : V => (Fintype.card V : ℝ)⁻¹) (p := fun v => (deg v : ℝ))
    (fun _ _ => by positivity) (by simp [hn.ne'])
    (fun v _ => show (2 : ℝ) ≤ deg v by exact_mod_cast hmin v)
  simp only [smul_eq_mul, ← mul_sum] at hj
  rw [show (Fintype.card V : ℝ)⁻¹ * ∑ v, (deg v : ℝ) = dbar from inv_mul_eq_div _ _] at hj
  have hlog : Real.log (dbar - 1) ≤
      (∑ v, (deg v : ℝ) * Real.log ((deg v : ℝ) - 1)) / ∑ v, (deg v : ℝ) := by
    rw [le_div_iff₀ hsum_pos, hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hj hn.le
    rw [← mul_assoc (Fintype.card V : ℝ) (Fintype.card V : ℝ)⁻¹, mul_inv_cancel₀ hn.ne',
      one_mul] at hmul
    linarith
  exact (Real.log_le_log (by linarith) (by linarith)).trans hlog

/-! ### Short non-returning walks and uniqueness below the girth -/

section NonReturningWalks

variable {V : Type*} {G : SimpleGraph V}

/-- A walk whose consecutive darts never immediately backtrack and whose length is strictly less
than `G.egirth` is a simple path. -/
private theorem isPath_of_isChain_darts_of_lt_egirth :
    ∀ {u v : V} {p : G.Walk u v},
      p.darts.IsChain (fun d₁ d₂ => d₂.snd ≠ d₁.fst) →
      (p.length : ℕ∞) < G.egirth → p.IsPath
  | _, _, .nil, _, _ => .nil
  | u, _, .cons (v := v) h q, hnb, hlt => by
    classical
    have hq_lt : (q.length : ℕ∞) < G.egirth :=
      (Nat.cast_lt.mpr (Nat.lt_succ_self q.length)).trans hlt
    have hq : q.IsPath := isPath_of_isChain_darts_of_lt_egirth hnb.tail hq_lt
    refine Walk.IsPath.cons hq fun hu => ?_
    let r : G.Walk v u := q.takeUntil u hu
    have hr : r.IsPath := hq.takeUntil hu
    have hnot_edge : s(u, v) ∉ r.edges := by
      rcases hr_eq : r with _ | @⟨_, x, _, h', r'⟩
      · exact (G.ne_of_adj h rfl).elim
      · have hxu : x ≠ u := by
          have hq_eq : q = (Walk.cons h' r').append (q.dropUntil u hu) := by
            rw [← hr_eq]; exact (Walk.take_spec q hu).symm
          rw [Walk.darts_cons, hq_eq, Walk.cons_append, Walk.darts_cons] at hnb
          exact (List.isChain_cons_cons.mp hnb).left
        rw [hr_eq] at hr
        simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
        refine ⟨⟨fun ⟨huv, _⟩ => G.ne_of_adj h huv, fun ⟨hux, _⟩ => hxu hux.symm⟩, fun hmem => ?_⟩
        exact ((Walk.cons_isPath_iff _ _).mp hr).right (Walk.snd_mem_support_of_mem_edges r' hmem)
    have hcyc : (Walk.cons h r).IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hr, hnot_edge⟩
    have hlen : ((Walk.cons h r).length : ℕ∞) ≤ (q.length + 1 : ℕ) :=
      Nat.cast_le.mpr (Nat.succ_le_succ (q.length_takeUntil_le_length hu))
    have hge : G.egirth ≤ (Walk.cons h r).length := by
      rw [egirth]; exact iInf₂_le_of_le u (Walk.cons h r) (iInf_le_of_le hcyc le_rfl)
    exact hge.not_gt (hlen.trans_lt hlt)

/-- Two non-returning walks between the same endpoints of combined length `< G.egirth` are equal. -/
private theorem walk_eq_of_isChain_darts_of_add_lt_egirth {u v : V} {p₁ p₂ : G.Walk u v}
    (h₁ : p₁.darts.IsChain fun d₁ d₂ => d₂.snd ≠ d₁.fst)
    (h₂ : p₂.darts.IsChain fun d₁ d₂ => d₂.snd ≠ d₁.fst)
    (hlt : ((p₁.length + p₂.length : ℕ) : ℕ∞) < G.egirth) :
    p₁ = p₂ := by
  have hp₁ := isPath_of_isChain_darts_of_lt_egirth h₁
    ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans_lt hlt)
  have hp₂ := isPath_of_isChain_darts_of_lt_egirth h₂
    ((Nat.cast_le.mpr (Nat.le_add_left _ _)).trans_lt hlt)
  by_contra hne
  obtain ⟨a, _, _, c, hc, hclen⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hne
  have hge : G.egirth ≤ c.length := by
    rw [egirth]; exact iInf₂_le_of_le a c (iInf_le_of_le hc le_rfl)
  exact hge.not_gt ((Nat.cast_le.mpr hclen).trans_lt hlt)

/-- A non-returning walk of `l + 1` darts `(e₀, …, eₗ)` in `G` (length `l` in the directed line
graph of [AlonHooryLinial2002, p. 2]). -/
private abbrev DWalk (G : SimpleGraph V) (l : ℕ) : Type _ :=
  {f : Fin (l + 1) → G.Dart //
    ∀ i : Fin l, (f i.castSucc).snd = (f i.succ).fst ∧ (f i.succ).snd ≠ (f i.castSucc).fst}

private def dwalkFirst {l : ℕ} (w : DWalk G l) : G.Dart := w.val 0

private def dwalkLast {l : ℕ} (w : DWalk G l) : G.Dart := w.val (Fin.last l)

/-- Valid one-step non-returning dart extensions after `d : G.Dart`. -/
private abbrev NextDart (G : SimpleGraph V) (d : G.Dart) : Type _ :=
  {e : G.Dart // d.snd = e.fst ∧ e.snd ≠ d.fst}

/-- Decomposes an `(l + 1)`-step dart walk into its `l`-step prefix and final dart. -/
private def dwalkSnocEquiv (G : SimpleGraph V) (l : ℕ) :
    DWalk G (l + 1) ≃ Σ w : DWalk G l, NextDart G (dwalkLast w) where
  toFun w :=
    ⟨⟨Fin.init w.val, fun i => by simpa [Fin.init] using w.prop i.castSucc⟩,
      ⟨w.val (Fin.last (l + 1)), by simpa [dwalkLast, Fin.init] using w.prop (Fin.last l)⟩⟩
  invFun p :=
    ⟨Fin.snoc p.fst.val p.snd.val, fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [dwalkLast, Fin.snoc_castSucc, Fin.snoc_last] using p.snd.prop
      · simpa [Fin.snoc_castSucc, ← Fin.castSucc_succ] using p.fst.prop j⟩
  left_inv w := Subtype.ext (Fin.snoc_init_self w.val)
  right_inv := fun ⟨w, e⟩ => by
    have hw : Fin.init (Fin.snoc (α := fun _ => G.Dart) w.val e.val) = w.val :=
      funext fun i => by simp [Fin.init, Fin.snoc_castSucc]
    refine Sigma.ext (Subtype.ext hw) ?_
    refine (Subtype.heq_iff_coe_eq fun _ => ?_).mpr (by simp [Fin.snoc_last])
    simp [hw]

/-- Tail vertex walk `(e₁, …, eₗ)` from `(dwalkFirst w).snd` to `(dwalkLast w).snd`
(length `l`). -/
private def dwalkTail : ∀ {l : ℕ} (w : DWalk G l), G.Walk (dwalkFirst w).snd (dwalkLast w).snd
  | 0, _ => .nil
  | l + 1, w =>
    let p := dwalkSnocEquiv G l w
    (dwalkTail p.fst).concat (p.snd.prop.left.symm ▸ p.snd.val.adj)

/-- Full vertex walk `(e₀, …, eₗ)` from `(dwalkFirst w).fst` to `(dwalkLast w).snd`. -/
private def dwalkToWalk {l : ℕ} (w : DWalk G l) : G.Walk (dwalkFirst w).fst (dwalkLast w).snd :=
  .cons (dwalkFirst w).adj (dwalkTail w)

private theorem darts_dwalkTail :
    ∀ {l : ℕ} (w : DWalk G l), (dwalkTail w).darts = List.ofFn fun i : Fin l => w.val i.succ
  | 0, _ => rfl
  | l + 1, w => by
    let p := dwalkSnocEquiv G l w
    have hadj : ∀ {y : V} (h : G.Adj y (dwalkLast w).snd), p.snd.val.fst = y →
        (⟨(y, (dwalkLast w).snd), h⟩ : G.Dart) = p.snd.val := by
      rintro _ _ rfl; rfl
    change ((dwalkTail p.fst).concat (p.snd.prop.left.symm ▸ p.snd.val.adj)).darts = _
    rw [Walk.darts_concat, darts_dwalkTail p.fst, hadj _ p.snd.prop.left.symm, List.ofFn_succ']
    simp [p, dwalkSnocEquiv, Fin.init]

private theorem darts_dwalkToWalk {l : ℕ} (w : DWalk G l) :
    (dwalkToWalk w).darts = List.ofFn w.val := by
  rw [dwalkToWalk, Walk.darts_cons, darts_dwalkTail, List.ofFn_succ]; rfl

private theorem isChain_dwalkToWalk {l : ℕ} (w : DWalk G l) :
    (dwalkToWalk w).darts.IsChain fun d₁ d₂ => d₂.snd ≠ d₁.fst := by
  rw [darts_dwalkToWalk, List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_ofFn, List.getElem_ofFn] at hi ⊢
  exact (w.prop ⟨i, by omega⟩).right

private theorem isChain_dwalkTail {l : ℕ} (w : DWalk G l) :
    (dwalkTail w).darts.IsChain fun d₁ d₂ => d₂.snd ≠ d₁.fst :=
  (isChain_dwalkToWalk w).tail

private theorem length_dwalkTail {l : ℕ} (w : DWalk G l) : (dwalkTail w).length = l := by
  rw [← Walk.length_darts, darts_dwalkTail, List.length_ofFn]

private theorem length_dwalkToWalk {l : ℕ} (w : DWalk G l) : (dwalkToWalk w).length = l + 1 := by
  simp [dwalkToWalk, length_dwalkTail]

private theorem eq_of_darts_dwalkTail_eq {l : ℕ} {w₁ w₂ : DWalk G l}
    (hf : dwalkFirst w₁ = dwalkFirst w₂) (hd : (dwalkTail w₁).darts = (dwalkTail w₂).darts) :
    w₁ = w₂ := by
  refine Subtype.ext (List.ofFn_injective ?_)
  rw [← darts_dwalkToWalk, ← darts_dwalkToWalk, dwalkToWalk, dwalkToWalk, Walk.darts_cons,
    Walk.darts_cons, hd, show (⟨_, (dwalkFirst w₁).adj⟩ : G.Dart) = dwalkFirst w₁ from rfl,
    show (⟨_, (dwalkFirst w₂).adj⟩ : G.Dart) = dwalkFirst w₂ from rfl, hf]

private theorem darts_dwalkTail_ne_darts_dwalkToWalk {l₁ l₂ : ℕ} {e : G.Dart}
    {w₁ : DWalk G l₁} {w₂ : DWalk G l₂}
    (h₁ : dwalkFirst w₁ = e) (h₂ : dwalkFirst w₂ = e.symm) :
    (dwalkTail w₁).darts ≠ (dwalkToWalk w₂).darts := by
  rw [darts_dwalkTail, darts_dwalkToWalk]
  rcases l₁ with _ | l₁
  · simp
  · intro heq
    have h0 : w₁.val 1 = w₂.val 0 := by
      have hh := congrArg List.head? heq
      simpa [List.ofFn_succ] using hh
    have hne : (w₁.val 1).snd ≠ (dwalkFirst w₁).fst := (w₁.prop 0).right
    exact hne (by rw [h0, show w₂.val 0 = dwalkFirst w₂ from rfl, h₂, h₁]; rfl)

/-- Auxiliary transport pulling a walk endpoint equality onto `.darts` equality when the combined
length is below `G.egirth`. -/
private theorem darts_eq_of_end_eq_of_lt_egirth {u v₁ v₂ : V} {p₁ : G.Walk u v₁}
    {p₂ : G.Walk u v₂} (hv : v₁ = v₂)
    (h₁ : p₁.darts.IsChain fun d₁ d₂ => d₂.snd ≠ d₁.fst)
    (h₂ : p₂.darts.IsChain fun d₁ d₂ => d₂.snd ≠ d₁.fst)
    (hlt : ((p₁.length + p₂.length : ℕ) : ℕ∞) < G.egirth) :
    p₁.darts = p₂.darts := by
  subst hv
  exact congrArg Walk.darts (walk_eq_of_isChain_darts_of_add_lt_egirth h₁ h₂ hlt)

private theorem cast_walk {u₁ u₂ v : V} (hu : u₁ = u₂) (p : G.Walk u₁ v) :
    (hu ▸ p : G.Walk u₂ v).darts = p.darts ∧ (hu ▸ p : G.Walk u₂ v).length = p.length := by
  subst hu; exact ⟨rfl, rfl⟩

/-- Unified vertex-injection bound covering both parities of `g`
([AlonHooryLinial2002, matrices `C` and `D`, pp. 3–4]): for `a ≤ b ≤ a + 1` with
`(a + b : ℕ∞) ≤ G.egirth`, `(∑ i ∈ range b, |DWalk G i|) + (∑ i ∈ range a, |DWalk G i|) ≤
|G.Dart| * |V|`. Taking `(a, b) = (r, r + 1)` gives odd `g = 2r + 1`; taking `(a, b) = (r, r)`
gives even `g = 2r`. -/
private theorem sum_card_dwalk_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {a b : ℕ}
    (hab : a ≤ b) (hba : b ≤ a + 1) (hg : ((a + b : ℕ) : ℕ∞) ≤ G.egirth) :
    (∑ i ∈ range b, Fintype.card (DWalk G i)) + (∑ i ∈ range a, Fintype.card (DWalk G i)) ≤
      Fintype.card G.Dart * Fintype.card V := by
  have hfiber (e : G.Dart) :
      Fintype.card ((Σ i : Fin b, {w : DWalk G i.val // dwalkFirst w = e}) ⊕
        (Σ i : Fin a, {w : DWalk G i.val // dwalkFirst w = e.symm})) ≤ Fintype.card V := by
    refine Fintype.card_le_of_injective
      (Sum.elim (fun s => (dwalkLast s.snd.val).snd) (fun s => (dwalkLast s.snd.val).snd)) ?_
    have htail_eq {m : ℕ} {i₁ i₂ : Fin m} {d : G.Dart}
        {w₁ : {w : DWalk G i₁.val // dwalkFirst w = d}}
        {w₂ : {w : DWalk G i₂.val // dwalkFirst w = d}}
        (hm : 2 * m ≤ a + b + 1)
        (hz : (dwalkLast w₁.val).snd = (dwalkLast w₂.val).snd) :
        (⟨i₁, w₁⟩ : Σ i : Fin m, {w : DWalk G i.val // dwalkFirst w = d}) = ⟨i₂, w₂⟩ := by
      obtain ⟨hd₁, hl₁⟩ := cast_walk (congrArg (fun x : G.Dart => x.snd) w₁.prop) (dwalkTail w₁.val)
      obtain ⟨hd₂, hl₂⟩ := cast_walk (congrArg (fun x : G.Dart => x.snd) w₂.prop) (dwalkTail w₂.val)
      have hdeq : (dwalkTail w₁.val).darts = (dwalkTail w₂.val).darts := by
        rw [← hd₁, ← hd₂]
        refine darts_eq_of_end_eq_of_lt_egirth hz (hd₁.symm ▸ isChain_dwalkTail w₁.val)
          (hd₂.symm ▸ isChain_dwalkTail w₂.val) ((Nat.cast_lt.mpr ?_).trans_le hg)
        rw [hl₁, hl₂, length_dwalkTail, length_dwalkTail]; omega
      have hi : i₁ = i₂ := Fin.ext <| by
        have := congrArg List.length hdeq
        rwa [Walk.length_darts, Walk.length_darts, length_dwalkTail, length_dwalkTail] at this
      subst hi
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext
        (eq_of_darts_dwalkTail_eq (w₁.prop.trans w₂.prop.symm) hdeq)))
    have hcross {i₁ : Fin b} {i₂ : Fin a}
        {w₁ : {w : DWalk G i₁.val // dwalkFirst w = e}}
        {w₂ : {w : DWalk G i₂.val // dwalkFirst w = e.symm}}
        (hz : (dwalkLast w₁.val).snd = (dwalkLast w₂.val).snd) : False := by
      have hs₂ : (dwalkFirst w₂.val).fst = e.snd := by rw [w₂.prop]; rfl
      obtain ⟨hd₁, hl₁⟩ := cast_walk (congrArg (fun x : G.Dart => x.snd) w₁.prop) (dwalkTail w₁.val)
      obtain ⟨hd₂, hl₂⟩ := cast_walk hs₂ (dwalkToWalk w₂.val)
      have hdeq : (dwalkTail w₁.val).darts = (dwalkToWalk w₂.val).darts := by
        rw [← hd₁, ← hd₂]
        refine darts_eq_of_end_eq_of_lt_egirth hz (hd₁.symm ▸ isChain_dwalkTail w₁.val)
          (hd₂.symm ▸ isChain_dwalkToWalk w₂.val) ((Nat.cast_lt.mpr ?_).trans_le hg)
        rw [hl₁, hl₂, length_dwalkTail, length_dwalkToWalk]; omega
      exact darts_dwalkTail_ne_darts_dwalkToWalk w₁.prop w₂.prop hdeq
    rintro (⟨i₁, w₁⟩ | ⟨i₁, w₁⟩) (⟨i₂, w₂⟩ | ⟨i₂, w₂⟩) hz
    · exact congrArg Sum.inl (htail_eq (by omega) hz)
    · exact (hcross hz).elim
    · exact (hcross hz.symm).elim
    · exact congrArg Sum.inr (htail_eq (by omega) hz)
  have hpart (m : ℕ) (φ : G.Dart ≃ G.Dart) :
      (∑ e : G.Dart, ∑ i : Fin m, Fintype.card {w : DWalk G i.val // dwalkFirst w = φ e}) =
        ∑ i ∈ range m, Fintype.card (DWalk G i) := by
    rw [sum_comm, Fin.sum_univ_eq_sum_range fun i =>
      ∑ e : G.Dart, Fintype.card {w : DWalk G i // dwalkFirst w = φ e}]
    refine sum_congr rfl fun i _ => ?_
    rw [Equiv.sum_comp φ fun d => Fintype.card {w : DWalk G i // dwalkFirst w = d},
      ← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv dwalkFirst)
  have hsum := sum_le_sum (s := (univ : Finset G.Dart)) fun e _ => hfiber e
  simp only [Fintype.card_sum, Fintype.card_sigma, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul] at hsum
  have h1 := hpart b (.refl G.Dart)
  have h2 := hpart a Dart.symm_involutive.toPerm
  simp only [Equiv.refl_apply, Function.Involutive.coe_toPerm] at h1 h2
  rw [← h1, ← h2]
  exact hsum

end NonReturningWalks

/-! ### Stationary non-returning random walk and entropy lower bound on `|DWalk G l|` -/

section StationaryEntropy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem card_nextDart (d : G.Dart) : Fintype.card (NextDart G d) = G.degree d.snd - 1 := by
  let e : NextDart G d ≃ {u : V // u ∈ (G.neighborFinset d.snd).erase d.fst} :=
    { toFun := fun ⟨x, hx1, hx2⟩ => ⟨x.snd, mem_erase.mpr ⟨hx2,
        (G.mem_neighborFinset _ _).mpr (hx1.symm ▸ x.adj)⟩⟩
      invFun := fun u => ⟨⟨(d.snd, u.val), (G.mem_neighborFinset _ _).mp (mem_of_mem_erase u.prop)⟩,
        rfl, (mem_erase.mp u.prop).left⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ha, _⟩ => by dsimp at ha; subst ha; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe,
    card_erase_of_mem ((G.mem_neighborFinset _ _).mpr d.adj.symm), card_neighborFinset_eq_degree]

private theorem cast_card_nextDart (hmin : ∀ v, 2 ≤ G.degree v) (d : G.Dart) :
    (Fintype.card (NextDart G d) : ℝ) = (G.degree d.snd : ℝ) - 1 := by
  have hd : 1 ≤ G.degree d.snd := (by decide : 1 ≤ 2).trans (hmin d.snd)
  rw [card_nextDart, Nat.cast_sub hd, Nat.cast_one]

/-- Stationary probability of an `l`-step non-returning dart walk starting uniformly on `G.Dart`. -/
private noncomputable def dwalkProb : ∀ {l : ℕ}, DWalk G l → ℝ
  | 0, _ => (Fintype.card G.Dart : ℝ)⁻¹
  | l + 1, w =>
    let p := dwalkSnocEquiv G l w
    dwalkProb p.fst * ((G.degree (dwalkLast p.fst).snd : ℝ) - 1)⁻¹

omit [DecidableEq V] in
private theorem dwalkProb_pos (hmin : ∀ v, 2 ≤ G.degree v) (hD : 0 < Fintype.card G.Dart) :
    ∀ {l : ℕ} (w : DWalk G l), 0 < dwalkProb w
  | 0, _ => inv_pos.mpr (Nat.cast_pos.mpr hD)
  | l + 1, w => by
    let p := dwalkSnocEquiv G l w
    have hdeg : (1 : ℝ) ≤ (G.degree (dwalkLast p.fst).snd : ℝ) - 1 := by
      have : (2 : ℝ) ≤ G.degree (dwalkLast p.fst).snd := by exact_mod_cast hmin _
      linarith
    exact mul_pos (dwalkProb_pos hmin hD p.fst) (inv_pos.mpr (by linarith))

private def dwalkZeroEquiv (G : SimpleGraph V) : DWalk G 0 ≃ G.Dart where
  toFun w := w.val 0
  invFun e := ⟨fun _ => e, fun i => Fin.elim0 i⟩
  left_inv w := Subtype.ext (funext fun i => by fin_cases i; rfl)
  right_inv _ := rfl

/-- Stationarity: the total `dwalkProb` of `l`-step walks ending at any dart `f` is `|G.Dart|⁻¹`. -/
private theorem sum_dwalkProb_last (hmin : ∀ v, 2 ≤ G.degree v) :
    ∀ (l : ℕ) (f : G.Dart),
      (∑ w : DWalk G l with dwalkLast w = f, dwalkProb w) = (Fintype.card G.Dart : ℝ)⁻¹
  | 0, f => by
    rw [sum_filter]
    refine (Fintype.sum_equiv (dwalkZeroEquiv G) _
      (fun e => if e = f then (Fintype.card G.Dart : ℝ)⁻¹ else 0) (fun _ => rfl)).trans ?_
    simp
  | l + 1, f => by
    have hdeg : (G.degree f.fst : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ G.degree f.fst := by exact_mod_cast hmin f.fst
      linarith
    have hstep : (∑ w : DWalk G (l + 1) with dwalkLast w = f, dwalkProb w) =
        ∑ w : DWalk G l, if (dwalkLast w).snd = f.fst ∧ f.snd ≠ (dwalkLast w).fst then
          dwalkProb w * ((G.degree f.fst : ℝ) - 1)⁻¹ else 0 := by
      rw [sum_filter]
      refine (Fintype.sum_equiv (dwalkSnocEquiv G l) _
        (fun p => if p.snd.val = f then
          dwalkProb p.fst * ((G.degree (dwalkLast p.fst).snd : ℝ) - 1)⁻¹ else 0)
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun w _ => ?_
      split_ifs with h
      · rw [sum_eq_single (⟨f, h⟩ : NextDart G (dwalkLast w))
          (fun b _ hb => ite_eq_right_iff.mpr fun hbf => (hb (Subtype.ext hbf)).elim)
          (fun hf => (hf (mem_univ _)).elim)]
        dsimp only
        rw [ite_eq_left_iff.mpr fun hne => (hne rfl).elim, h.left]
      · exact sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun hbf =>
          (h (by rw [← hbf]; exact b.prop)).elim
    rw [hstep]
    let P (e : G.Dart) : Prop := e.snd = f.fst ∧ f.snd ≠ e.fst
    have hfib : (∑ w : DWalk G l, if P (dwalkLast w) then
          dwalkProb w * ((G.degree f.fst : ℝ) - 1)⁻¹ else 0) =
        ∑ e : G.Dart with P e,
          (Fintype.card G.Dart : ℝ)⁻¹ * ((G.degree f.fst : ℝ) - 1)⁻¹ := by
      rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := dwalkLast)
        (fun _ hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).right⟩)]
      refine sum_congr rfl fun e he => ?_
      have hfset : univ.filter (fun w : DWalk G l => P (dwalkLast w) ∧ dwalkLast w = e) =
          univ.filter (fun w : DWalk G l => dwalkLast w = e) := by
        ext w; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl; exact (mem_filter.mp he).right
      rw [filter_filter, hfset, ← sum_mul, sum_dwalkProb_last hmin l e]
    have hcard : (#({e : G.Dart | P e} : Finset _) : ℝ) = (G.degree f.fst : ℝ) - 1 := by
      have hfs : (Fintype.card (NextDart G f.symm) : ℝ) = (G.degree f.fst : ℝ) - 1 :=
        cast_card_nextDart hmin f.symm
      rw [← hfs, ← Fintype.card_coe]
      exact congrArg Nat.cast (Fintype.card_congr
        { toFun := fun e => ⟨e.val.symm, (mem_filter.mp e.prop).right.left.symm,
            (mem_filter.mp e.prop).right.right.symm⟩
          invFun := fun x => ⟨x.val.symm,
            mem_filter.mpr ⟨mem_univ _, x.prop.left.symm, x.prop.right.symm⟩⟩
          left_inv := fun e => Subtype.ext e.val.symm_symm
          right_inv := fun x => Subtype.ext x.val.symm_symm })
    rw [hfib, sum_const, nsmul_eq_mul, hcard]
    field_simp [hdeg]

private theorem sum_dwalkProb (hmin : ∀ v, 2 ≤ G.degree v) (hD : 0 < Fintype.card G.Dart)
    (l : ℕ) : ∑ w : DWalk G l, dwalkProb w = 1 := by
  rw [← sum_fiberwise (s := univ) (g := dwalkLast)]
  simp_rw [sum_dwalkProb_last hmin l]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD.ne')]

/-- Exact negative entropy of `dwalkProb` at step `l`. -/
private theorem sum_dwalkProb_mul_log (hmin : ∀ v, 2 ≤ G.degree v)
    (hD : 0 < Fintype.card G.Dart) :
    ∀ l : ℕ, (∑ w : DWalk G l, dwalkProb w * Real.log (dwalkProb w)) =
      -Real.log (Fintype.card G.Dart) -
        (l : ℝ) * ((∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) /
          Fintype.card G.Dart)
  | 0 => by
    have hD0 : (Fintype.card G.Dart : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    simp only [dwalkProb, Real.log_inv, sum_const, card_univ, nsmul_eq_mul, Nat.cast_zero,
      zero_mul, sub_zero, mul_neg, ← mul_assoc, Fintype.card_congr (dwalkZeroEquiv G),
      mul_inv_cancel₀ hD0, one_mul]
  | l + 1 => by
    have hdeg_pos (v : V) : (0 : ℝ) < (G.degree v : ℝ) - 1 := by
      have : (2 : ℝ) ≤ G.degree v := by exact_mod_cast hmin v
      linarith
    have heqv := Fintype.sum_equiv (dwalkSnocEquiv G l)
      (fun w : DWalk G (l + 1) => dwalkProb w * Real.log (dwalkProb w))
      (fun p => (dwalkProb p.fst * ((G.degree (dwalkLast p.fst).snd : ℝ) - 1)⁻¹) *
        Real.log (dwalkProb p.fst * ((G.degree (dwalkLast p.fst).snd : ℝ) - 1)⁻¹))
      (fun _ => rfl)
    rw [heqv, Fintype.sum_sigma]
    have hinner (w : DWalk G l) :
        (∑ _ : NextDart G (dwalkLast w),
          (dwalkProb w * ((G.degree (dwalkLast w).snd : ℝ) - 1)⁻¹) *
            Real.log (dwalkProb w * ((G.degree (dwalkLast w).snd : ℝ) - 1)⁻¹)) =
          dwalkProb w * Real.log (dwalkProb w) -
            dwalkProb w * Real.log ((G.degree (dwalkLast w).snd : ℝ) - 1) := by
      rw [sum_const, card_univ, nsmul_eq_mul, cast_card_nextDart hmin (dwalkLast w),
        Real.log_mul (dwalkProb_pos hmin hD w).ne' (inv_ne_zero (hdeg_pos _).ne'), Real.log_inv]
      have hne := (hdeg_pos (dwalkLast w).snd).ne'
      field_simp [hne]
      ring
    simp_rw [hinner, sum_sub_distrib, sum_dwalkProb_mul_log hmin hD l]
    have hstep : (∑ w : DWalk G l, dwalkProb w * Real.log ((G.degree (dwalkLast w).snd : ℝ) - 1)) =
        (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / Fintype.card G.Dart := by
      rw [← sum_fiberwise (s := univ) (g := dwalkLast)]
      have hdart (e : G.Dart) :
          (∑ w : DWalk G l with dwalkLast w = e,
            dwalkProb w * Real.log ((G.degree (dwalkLast w).snd : ℝ) - 1)) =
            (Fintype.card G.Dart : ℝ)⁻¹ * Real.log ((G.degree e.snd : ℝ) - 1) := by
        rw [sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).right], ← sum_mul,
          sum_dwalkProb_last hmin l e]
      simp_rw [hdart, ← mul_sum, inv_mul_eq_div]
      congr 1
      rw [← sum_fiberwise (s := univ) (g := fun e : G.Dart => e.snd)]
      refine sum_congr rfl fun v _ => ?_
      have hcv : #{e : G.Dart | e.snd = v} = G.degree v := by
        rw [← G.dart_fst_fiber_card_eq_degree v]
        exact card_bij (fun e _ => e.symm) (fun e he => by simpa using he)
          (fun _ _ _ _ h => Dart.symm_involutive.injective h)
          (fun e he => ⟨e.symm, by simpa using he, e.symm_symm⟩)
      rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).right], sum_const, nsmul_eq_mul, hcv]
    rw [hstep, Nat.cast_succ]
    ring

/-- Walk-count lower bound `|G.Dart| * (d - 1) ^ l ≤ |DWalk G l|` for minimum degree `≥ 2` and
average degree `≥ d ≥ 2` ([AlonHooryLinial2002, p. 3]). -/
private theorem card_dart_mul_pow_le_card_dwalk [Nonempty V] (hmin : ∀ v, 2 ≤ G.degree v)
    {d : ℝ} (hd : 2 ≤ d) (havg : d ≤ (∑ v : V, (G.degree v : ℝ)) / Fintype.card V) (l : ℕ) :
    (Fintype.card G.Dart : ℝ) * (d - 1) ^ l ≤ Fintype.card (DWalk G l) := by
  have hD_eq : Fintype.card G.Dart = ∑ v : V, G.degree v := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun e : G.Dart => e.fst)
      (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun v _ => G.dart_fst_fiber_card_eq_degree v
  have ⟨v₀⟩ := ‹Nonempty V›
  have hD : 0 < Fintype.card G.Dart := by
    rw [hD_eq]
    exact lt_of_lt_of_le (by have := hmin v₀; omega)
      (single_le_sum (fun v _ => Nat.zero_le (G.degree v)) (mem_univ v₀))
  have hD_pos : (0 : ℝ) < Fintype.card G.Dart := Nat.cast_pos.mpr hD
  have hW_pos : (0 : ℝ) < Fintype.card (DWalk G l) := Nat.cast_pos.mpr <|
    Nat.pos_of_ne_zero fun h0 => by
      have : IsEmpty (DWalk G l) := Fintype.card_eq_zero_iff.mp h0
      have hs := sum_dwalkProb hmin hD l
      simp at hs
  have hgibbs := Real.sum_mul_log_div_card_le (univ : Finset (DWalk G l))
    fun w _ => (dwalkProb_pos hmin hD w).le
  rw [sum_dwalkProb hmin hD l, one_mul, card_univ, one_div, Real.log_inv,
    sum_dwalkProb_mul_log hmin hD l] at hgibbs
  have hj := log_sub_one_le_weighted_log hmin hd havg
  rw [show (∑ v : V, (G.degree v : ℝ)) = Fintype.card G.Dart by exact_mod_cast hD_eq.symm] at hj
  have hd1 : 0 < d - 1 := by linarith
  have hpow_pos : 0 < (d - 1) ^ l := pow_pos hd1 l
  have hlog : Real.log ((Fintype.card G.Dart : ℝ) * (d - 1) ^ l) ≤
      Real.log (Fintype.card (DWalk G l)) := by
    rw [Real.log_mul hD_pos.ne' hpow_pos.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg l)]
  exact (Real.log_le_log_iff (mul_pos hD_pos hpow_pos) hW_pos).mp hlog

omit [DecidableEq V] in
/-- Minimum-degree-`2` case of Theorem 1 (both odd and even `g`, all `d ≥ 2`). -/
private theorem mooreBound_le_card_of_minDegree_ge_two [Nonempty V]
    (hmin : ∀ v, 2 ≤ G.degree v) {d : ℝ} {g : ℕ} (hd : 2 ≤ d)
    (havg : d ≤ (∑ v : V, (G.degree v : ℝ)) / Fintype.card V) (hg : (g : ℕ∞) ≤ G.egirth) :
    mooreBound d g ≤ Fintype.card V := by
  classical
  have ⟨v₀⟩ := ‹Nonempty V›
  have hD_pos : (0 : ℝ) < Fintype.card G.Dart := Nat.cast_pos.mpr <| by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hmin v₀))
    exact Fintype.card_pos_iff.mpr ⟨⟨(v₀, u), (G.mem_neighborFinset _ _).mp hu⟩⟩
  have hcombine (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a + 1) (hgab : a + b = g) :
      (∑ i ∈ range b, (d - 1) ^ i) + (∑ i ∈ range a, (d - 1) ^ i) ≤ Fintype.card V := by
    refine le_of_mul_le_mul_left ?_ hD_pos
    rw [mul_add, mul_sum, mul_sum]
    refine (add_le_add
      (sum_le_sum fun i _ => card_dart_mul_pow_le_card_dwalk hmin hd havg i)
      (sum_le_sum fun i _ => card_dart_mul_pow_le_card_dwalk hmin hd havg i)).trans ?_
    exact_mod_cast sum_card_dwalk_le (G := G) hab hba (hgab ▸ hg)
  rcases Nat.even_or_odd' g with ⟨r, rfl | rfl⟩
  · have h := hcombine r r le_rfl (Nat.le_succ r) (two_mul r).symm
    rwa [mooreBound_two_mul, two_mul]
  · rw [mooreBound_two_mul_add_one_eq_add_sums]
    exact hcombine r (r + 1) (Nat.le_succ r) le_rfl (by omega)

end StationaryEntropy

/-! ### Vertex peeling and Alon–Hoory–Linial Theorem 1 -/

/-- Deleting a vertex `u` reduces `∑ v, G.degree v` by `2 * G.degree u`. -/
private theorem sum_degree_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (G.induce {x : V | x ≠ u}).Adj] :
    (∑ v : {x : V // x ≠ u}, (G.induce {x : V | x ≠ u}).degree v) + 2 * G.degree u =
      ∑ v : V, G.degree v := by
  let G' : SimpleGraph {x : V // x ≠ u} := G.induce {x : V | x ≠ u}
  rw [show (∑ v : {x : V // x ≠ u}, (G.induce {x : V | x ≠ u}).degree v) = 2 * #G'.edgeFinset from
    sum_degrees_eq_twice_card_edges G', sum_degrees_eq_twice_card_edges G, ← mul_add]
  refine congrArg (2 * ·) ?_
  have hpart : #G.edgeFinset =
      #{e ∈ G.edgeFinset | u ∉ e} + #{e ∈ G.edgeFinset | u ∈ e} := by
    rw [add_comm, card_filter_add_card_filter_not]
  have hkeep : #G'.edgeFinset = #{e ∈ G.edgeFinset | u ∉ e} :=
    card_bij (fun e _ => e.map Subtype.val)
      (fun e he => by
        rcases e with ⟨a, b⟩
        have hab : G.Adj a.val b.val := G'.mem_edgeFinset.mp he
        exact mem_filter.mpr ⟨G.mem_edgeFinset.mpr hab, by simp [Ne.symm a.prop, Ne.symm b.prop]⟩)
      (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
      (fun e he => by
        rcases e with ⟨a, b⟩
        obtain ⟨hab, hnu⟩ := mem_filter.mp he
        simp only [Sym2.mem_iff, not_or] at hnu
        have hab' : G'.Adj ⟨a, Ne.symm hnu.left⟩ ⟨b, Ne.symm hnu.right⟩ := G.mem_edgeFinset.mp hab
        exact ⟨s(⟨a, Ne.symm hnu.left⟩, ⟨b, Ne.symm hnu.right⟩), G'.mem_edgeFinset.mpr hab', rfl⟩)
  rw [hpart, hkeep, ← G.card_incidenceFinset_eq_degree u]
  refine congrArg (fun s : Finset (Sym2 V) => #{e ∈ G.edgeFinset | u ∉ e} + #s) ?_
  ext e
  simp [mem_incidenceFinset, incidenceSet, mem_edgeFinset]

/-- **Alon–Hoory–Linial irregular Moore bound**
[Alon, Hoory, and Linial, Theorem 1][AlonHooryLinial2002]: every finite simple graph `G` of average
degree at least `d ≥ 2` and extended girth at least `g` has at least `mooreBound d g` vertices.
Covers both odd (`g = 2r + 1`) and even (`g = 2r`) girth and all real `d ≥ 2` (including
`d = 2`). -/
theorem mooreBound_le_card_of_le_egirth {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} {g : ℕ} (hd : 2 ≤ d)
    (havg : d ≤ (∑ v : V, (G.degree v : ℝ)) / Fintype.card V) (hg : (g : ℕ∞) ≤ G.egirth) :
    mooreBound d g ≤ Fintype.card V := by
  classical
  have key : ∀ (n : ℕ) {W : Type _} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → d ≤ (∑ v : W, (H.degree v : ℝ)) / Fintype.card W →
      (g : ℕ∞) ≤ H.egirth → mooreBound d g ≤ Fintype.card W := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hcard hHavg hHg
      have hn_pos : 0 < Fintype.card W := Nat.pos_of_ne_zero fun h0 => by
        simp [h0] at hHavg; linarith
      have : Nonempty W := Fintype.card_pos_iff.mp hn_pos
      by_cases hmin : ∀ v : W, 2 ≤ H.degree v
      · exact mooreBound_le_card_of_minDegree_ge_two hmin hd hHavg hHg
      · push Not at hmin
        obtain ⟨u, hu⟩ := hmin
        let W' := {x : W // x ≠ u}
        let H' : SimpleGraph W' := H.induce {x : W | x ≠ u}
        have hcard' : Fintype.card W' = n - 1 := by
          simp [W', Fintype.card_subtype_compl, hcard]
        have hsum : (∑ v : W', (H'.degree v : ℝ)) =
            (∑ v : W, (H.degree v : ℝ)) - 2 * (H.degree u : ℝ) := by
          have hcast : (∑ v : W', (H'.degree v : ℝ)) + 2 * (H.degree u : ℝ) =
              ∑ v : W, (H.degree v : ℝ) := by exact_mod_cast sum_degree_induce_ne H u
          linarith
        have hsum_ge : d * Fintype.card W ≤ ∑ v : W, (H.degree v : ℝ) :=
          (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hHavg
        have hdu : (H.degree u : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hu
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : Fintype.card W = 1 := by omega
          have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hn1.le
          have h0 : ∑ v : W, (H.degree v : ℝ) = 0 := sum_eq_zero fun v _ => by simp [degree]
          rw [hn1, Nat.cast_one, mul_one, h0] at hsum_ge
          linarith
        have hcard'_cast : (Fintype.card W' : ℝ) = (Fintype.card W : ℝ) - 1 := by
          rw [hcard', hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hW'_pos : (0 : ℝ) < Fintype.card W' := by
          rw [hcard'_cast, hcard]
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          linarith
        have havg' : d ≤ (∑ v : W', (H'.degree v : ℝ)) / Fintype.card W' := by
          rw [le_div_iff₀ hW'_pos, hsum, hcard'_cast]; linarith
        have hg' : (g : ℕ∞) ≤ H'.egirth :=
          hHg.trans (IsContained.egirth_le ⟨(Embedding.induce {x : W | x ≠ u}).toCopy⟩)
        exact (ih (n - 1) (by omega) H' hcard' havg' hg').trans (Nat.cast_le.mpr (by omega))
  exact key (Fintype.card V) G rfl havg hg

/-- **Alon–Hoory–Linial irregular Moore bound** in terms of `SimpleGraph.girth`
[Alon, Hoory, and Linial, Theorem 1][AlonHooryLinial2002]: every finite simple graph `G` of average
degree at least `d ≥ 2` satisfies `mooreBound d G.girth ≤ Fintype.card V` (in particular, `G` is
not acyclic). -/
theorem mooreBound_girth_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : 2 ≤ d)
    (havg : d ≤ (∑ v : V, (G.degree v : ℝ)) / Fintype.card V) :
    mooreBound d G.girth ≤ Fintype.card V := by
  have hne_top : G.egirth ≠ ⊤ := fun htop => by
    have h := mooreBound_le_card_of_le_egirth G hd havg
      (g := 2 * (Fintype.card V + 1)) (htop ▸ le_top)
    have hge : (Fintype.card V + 1 : ℝ) ≤ ∑ i ∈ range (Fintype.card V + 1), (d - 1) ^ i := by
      simpa using sum_le_sum fun i (_ : i ∈ range (Fintype.card V + 1)) =>
        one_le_pow₀ (by linarith : (1 : ℝ) ≤ d - 1) (n := i)
    rw [mooreBound_two_mul] at h
    linarith
  exact mooreBound_le_card_of_le_egirth G hd havg
    (by rw [girth, ENat.natCast_toNat hne_top])

end SimpleGraph
