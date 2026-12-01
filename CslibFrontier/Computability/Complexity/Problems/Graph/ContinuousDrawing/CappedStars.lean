/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.OriginalFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Finite embeddings of stars capped by circles

A finite star of proper arms from a circle's center can be completed to an
embedded graph by subdividing the circle at the arm endpoints.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric Set

private theorem exists_numbered_embedding {V E : Type*} [Finite V] [Finite E]
    (x : V → ℂ) (ends : E → Bool → V)
    (p : ∀ e, Path (x (ends e false)) (x (ends e true)))
    (hx : Function.Injective x)
    (hsimple : ∀ e, InjOn (p e) (Ioo 0 1))
    (hvertex : ∀ e t, t ∈ Ioo 0 1 → ∀ v, p e t ≠ x v)
    (hedge : ∀ e f, e ≠ f → ∀ t u, t ∈ Ioo 0 1 → u ∈ Ioo 0 1 → p e t ≠ p f u) :
    ∃ G : Graph, ∃ D : ContinuousDrawing G, D.IsEmbedding ∧
      (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
      G.edges.length = Nat.card E ∧ D.support = range x ∪ ⋃ e, range (p e) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let ev := Fintype.equivFin V
  let ee := Fintype.equivFin E
  let G : Graph := ⟨List.range (Fintype.card V), List.ofFn fun i =>
    ((ev (ends (ee.symm i) false)).val, (ev (ends (ee.symm i) true)).val)⟩
  have hlen : G.edges.length = Fintype.card E := List.length_ofFn
  let edge (i : Fin G.edges.length) : E := ee.symm (Fin.cast hlen i)
  let vertex (v : ℕ) : ℂ := if hv : v < Fintype.card V then x (ev.symm ⟨v, hv⟩) else 0
  have hends (i : Fin G.edges.length) (b : Bool) :
      G.edgeEndpoint i b = (ev (ends (edge i) b)).val := by
    rw [Graph.edgeEndpoint, List.getD_eq_getElem _ _ i.isLt]
    cases b <;> simp [G, edge, List.getElem_ofFn, Fin.cast]
  have hpoint (v : V) : vertex (ev v).val = x v := by
    simp [vertex, (ev v).isLt]
  have hdecl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by
    intro v hv
    obtain ⟨xy, hxy, hv⟩ := List.mem_flatMap.mp hv
    change xy ∈ List.ofFn _ at hxy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact List.mem_range.mpr (ev (ends (ee.symm i) false)).isLt
    · exact List.mem_range.mpr (ev (ends (ee.symm i) true)).isLt
  let D : ContinuousDrawing G := ⟨vertex, fun i =>
    (p (edge i)).cast (by rw [hends, hpoint]) (by rw [hends, hpoint])⟩
  have hpath (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Icc 0 1) :
      (D.route e).extend t = p (edge e) ⟨t, ht⟩ :=
    (D.route e).extend_apply ht
  refine ⟨G, D, ⟨?_, ?_, ?_, ?_⟩, hdecl, hlen.trans (Nat.card_eq_fintype_card).symm, ?_⟩
  · intro a ha b hb heq
    have hea : a < Fintype.card V := List.mem_range.mp ha
    have heb : b < Fintype.card V := List.mem_range.mp hb
    change vertex a = vertex b at heq
    simp only [vertex, dite_eq_left hea, dite_eq_left heb] at heq
    exact congrArg Fin.val (ev.symm.injective (hx heq))
  · intro e a ha b hb heq
    rw [hpath e (Ioo_subset_Icc_self ha), hpath e (Ioo_subset_Icc_self hb)] at heq
    exact congrArg Subtype.val (hsimple (edge e) ha hb heq)
  · intro e t ht v hv heq
    have hv' : v < Fintype.card V := List.mem_range.mp hv
    rw [hpath e (Ioo_subset_Icc_self ht)] at heq
    change p (edge e) _ = vertex v at heq
    rw [show vertex v = x (ev.symm ⟨v, hv'⟩) from dite_eq_left hv'] at heq
    exact hvertex (edge e) _ ht _ heq
  · intro e f hef t u ht hu heq
    rw [hpath e (Ioo_subset_Icc_self ht), hpath f (Ioo_subset_Icc_self hu)] at heq
    have hne : edge e ≠ edge f := fun he => hef
      ((Fin.cast_injective hlen) (ee.symm.injective he))
    exact hedge (edge e) (edge f) hne _ _ ht hu heq
  · ext z
    constructor
    · rintro (⟨v, hv, rfl⟩ | hz)
      · have hv' : v < Fintype.card V := List.mem_range.mp hv
        refine Or.inl ⟨ev.symm ⟨v, hv'⟩, ?_⟩
        change x (ev.symm ⟨v, hv'⟩) = vertex v
        simp [vertex, hv']
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hz
        exact Or.inr (mem_iUnion.mpr ⟨edge i, ⟨t, ht⟩, (hpath i ht).symm⟩)
    · rintro (⟨v, rfl⟩ | hz)
      · exact Or.inl ⟨(ev v).val, List.mem_range.mpr (ev v).isLt, hpoint v⟩
      · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp hz
        let i := Fin.cast hlen.symm (ee e)
        have hi : edge i = e := by simp [edge, i]
        exact Or.inr (mem_iUnion.mpr ⟨i, t, t.property, (hpath i t.property).trans
          (by rw [hi])⟩)

private theorem exists_circle_breakpoints {ι : Type*} [Finite ι]
    {c : ℂ} {r : ℝ} (hr : 0 < r) (x : ι → ℂ) (hx : ∀ d, x d ∈ sphere c r) :
    ∃ (n : ℕ) (_ : 0 < n) (θ : Fin (n + 1) → ℝ),
      StrictMono θ ∧ θ 0 = 0 ∧ θ (Fin.last n) = 2 * Real.pi ∧
      ∀ d, ∃ i : Fin n, circleMap c r (θ i.castSucc) = x d := by
  classical
  let := Fintype.ofFinite ι
  have hlift (d : ι) : ∃ a ∈ Ioc (0 : ℝ) (2 * Real.pi), circleMap c r a = x d := by
    have h := hx d
    rwa [← abs_of_pos hr, ← image_circleMap_Ioc] at h
  choose α hα hαeval using hlift
  let A := insert 0 (insert (2 * Real.pi) (Finset.univ.image α))
  have ha₀ : 0 ∈ A := Finset.mem_insert_self _ _
  have ha₁ : 2 * Real.pi ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : 0 < A.card := Finset.card_pos.mpr ⟨0, ha₀⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let θ : Fin (n + 1) ↪o ℝ := A.orderEmbOfFin hn
  have hA {a : ℝ} (h : a ∈ A) : a ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨le_rfl, Real.two_pi_pos.le⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨Real.two_pi_pos.le, le_rfl⟩
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hα d).1.le, (hα d).2⟩
  have hrange : range θ = A := Finset.range_orderEmbOfFin A hn
  obtain ⟨i, hi⟩ := show 0 ∈ range θ by rw [hrange]; exact ha₀
  obtain ⟨j, hj⟩ := show 2 * Real.pi ∈ range θ by rw [hrange]; exact ha₁
  have hθ₀ : θ 0 = 0 := le_antisymm
    ((θ.monotone (Fin.zero_le i)).trans_eq hi) (hA (Finset.orderEmbOfFin_mem A hn 0)).1
  have hθ₁ : θ (Fin.last n) = 2 * Real.pi := le_antisymm
    (hA (Finset.orderEmbOfFin_mem A hn _)).2 (hj.symm.trans_le (θ.monotone (Fin.le_last j)))
  have hn₀ : 0 < n := by
    by_contra! h
    have he : Fin.last n = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    exact Real.two_pi_pos.ne' (hθ₁.symm.trans ((congrArg θ he).trans hθ₀))
  refine ⟨n, hn₀, θ, θ.strictMono, hθ₀, hθ₁, fun d => ?_⟩
  have hm : α d ∈ range θ := by
    rw [hrange]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨d, Finset.mem_univ _, rfl⟩))
  obtain ⟨i, hi⟩ := hm
  by_cases h : i.val < n
  · exact ⟨⟨i.val, h⟩, (congrArg (circleMap c r) hi).trans (hαeval d)⟩
  · have he : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
    refine ⟨⟨0, hn₀⟩, ?_⟩
    have h0 : (⟨0, hn₀⟩ : Fin n).castSucc = 0 := rfl
    rw [h0, hθ₀, ← periodic_circleMap c r 0, zero_add, ← hθ₁, ← he, hi, hαeval]

private theorem mem_consecutive_interval {n : ℕ} (hn : 0 < n) {θ : Fin (n + 1) → ℝ}
    (hθ : Monotone θ) {a : ℝ} (ha : a ∈ Icc (θ 0) (θ (Fin.last n))) :
    ∃ i : Fin n, a ∈ Icc (θ i.castSucc) (θ i.succ) := by
  classical
  have ex : ∃ k : ℕ, ∃ hk : k < n + 1, a ≤ θ ⟨k, hk⟩ :=
    ⟨n, Nat.lt_succ_self n, ha.2⟩
  obtain ⟨hk, hka⟩ := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    have hzero : (⟨Nat.find ex, hk⟩ : Fin (n + 1)) = 0 := Fin.ext he
    refine ⟨⟨0, hn⟩, ha.1, ?_⟩
    exact (hzero ▸ hka).trans (hθ (Fin.zero_le _))
  | succ k =>
    have hkn : k < n := by omega
    refine ⟨⟨k, hkn⟩, ?_, ?_⟩
    · exact le_of_not_gt (fun hlt => Nat.find_min ex (by omega : k < Nat.find ex)
        ⟨Nat.lt_succ_of_lt hkn, hlt.le⟩)
    · have hs : (⟨Nat.find ex, hk⟩ : Fin (n + 1)) = (⟨k, hkn⟩ : Fin n).succ := Fin.ext he
      exact hs ▸ hka

/-- A star of finitely many proper, disjoint arms inside a disk and the boundary
circle together form a finite embedded graph. Boundary vertices include every
arm endpoint. This construction also works with no arms or with one arm. -/
theorem exists_embedding_of_capped_star {ι : Type*} [Finite ι] {c : ℂ} {r : ℝ}
    (hr : 0 < r) (x : ι → ℂ) (p : ∀ d, Path c (x d))
    (hs : ∀ d, x d ∈ sphere c r) (hi : ∀ d, Function.Injective (p d))
    (hinside : ∀ d (t : unitInterval), t ≠ 1 → p d t ∈ ball c r)
    (hmeet : ∀ d e, d ≠ e → ∀ t u, p d t = p e u → p d t = c) :
    ∃ G : Graph, ∃ D : ContinuousDrawing G, D.IsEmbedding ∧
      (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ G.edges ≠ [] ∧
      D.support = insert c (⋃ d, range (p d)) ∪ sphere c r := by
  classical
  obtain ⟨n, hn, θ, hθ, hθ₀, hθ₁, hx⟩ := exists_circle_breakpoints hr x hs
  choose j hj using hx
  let point (i : Fin n) := circleMap c r (θ i.castSucc)
  let next (i : Fin n) := if h : i.val + 1 < n then (⟨i.val + 1, h⟩ : Fin n) else ⟨0, hn⟩
  have hθmem (i : Fin (n + 1)) : θ i ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨hθ₀ ▸ hθ.monotone (Fin.zero_le i), hθ₁ ▸ hθ.monotone (Fin.le_last i)⟩
  have hpoint (i : Fin n) : θ i.castSucc ∈ Ico 0 (2 * Real.pi) :=
    ⟨(hθmem _).1, (hθ (show i.castSucc < Fin.last n from i.isLt)).trans_eq hθ₁⟩
  have hcirc : InjOn (circleMap c r) (Ico 0 (2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' hr.ne' (by rw [sub_zero])
  have hcp (i : Fin n) : point i ∈ sphere c r := by
    rw [← abs_of_pos hr, ← range_circleMap]
    exact mem_range_self _
  have hnext (i : Fin n) : circleMap c r (θ i.succ) = point (next i) := by
    by_cases h : i.val + 1 < n
    · simp only [next, dite_eq_left h, point]
      rfl
    · have hev : i.succ = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      have hz : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
      simp only [next, dite_eq_right h, point, hz, hev, hθ₁, hθ₀]
      exact (zero_add (2 * Real.pi) ▸ periodic_circleMap c r 0)
  let time (i : Fin n) : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (θ i.castSucc) (θ i.succ)
  have hstep (i : Fin n) : θ i.castSucc < θ i.succ := hθ Fin.castSucc_lt_succ
  have htime (i : Fin n) : StrictMono (time i : ℝ → ℝ) := fun _ _ h =>
    (lineMap_lt_lineMap_iff_of_lt' (hstep i)).mpr h
  have ht₀ (i : Fin n) : time i 0 = θ i.castSucc := AffineMap.lineMap_apply_zero _ _
  have ht₁ (i : Fin n) : time i 1 = θ i.succ := AffineMap.lineMap_apply_one _ _
  have htime_in (i : Fin n) {t : unitInterval} (ht : t ∈ Ioo 0 1) :
      time i t ∈ Ioo (θ i.castSucc) (θ i.succ) :=
    ⟨(ht₀ i).symm.trans_lt (htime i (show (0 : ℝ) < t from ht.1)),
      (htime i (show (t : ℝ) < 1 from ht.2)).trans_eq (ht₁ i)⟩
  have htime_half (i : Fin n) {t : unitInterval} (ht : t ∈ Ioo 0 1) :
      time i t ∈ Ico 0 (2 * Real.pi) :=
    ⟨(hθmem _).1.trans (htime_in i ht).1.le, (htime_in i ht).2.trans_le (hθmem _).2⟩
  let rim (i : Fin n) : Path (point i) (point (next i)) := {
    toFun := fun t => circleMap c r (time i t)
    continuous_toFun := by
      dsimp [circleMap]
      fun_prop
    source' := by change circleMap c r (time i 0) = point i; rw [ht₀]
    target' := by change circleMap c r (time i 1) = point (next i); rw [ht₁, hnext] }
  have hrim (i : Fin n) (t : unitInterval) : rim i t ∈ sphere c r := by
    rw [← abs_of_pos hr, ← range_circleMap]
    exact mem_range_self (time i t)
  have hcball : c ∈ ball c r := mem_ball_self hr
  have hseparate {a : ℂ} (h : a ∈ ball c r) (h' : a ∈ sphere c r) : False :=
    (mem_ball.mp h).ne (mem_sphere.mp h')
  have hgap {i k : Fin n} (hle : i < k) : θ i.succ ≤ θ k.castSucc :=
    hθ.monotone (show i.succ ≤ k.castSucc from hle)
  have hvertices (i k : Fin n) (h : point i = point k) : i = k := by
    have he := hθ.injective (hcirc (hpoint i) (hpoint k) h)
    exact Fin.castSucc_injective _ he
  have hnovertex (i k : Fin n) (t : unitInterval) (ht : t ∈ Ioo 0 1) :
      rim i t ≠ point k := by
    intro he
    have h := hcirc (htime_half i ht) (hpoint k) he
    rcases lt_or_ge i k with hlt | hle
    · exact ((htime_in i ht).2.trans_le (hgap hlt)).ne h
    · exact ((hθ.monotone (show k.castSucc ≤ i.castSucc from hle)).trans_lt
        (htime_in i ht).1).ne' h
  let vertex : Unit ⊕ Fin n → ℂ := Sum.elim (fun _ => c) point
  let ends : ι ⊕ Fin n → Bool → Unit ⊕ Fin n :=
    Sum.elim (fun d b => if b then .inr (j d) else .inl ())
      (fun i b => .inr (if b then next i else i))
  let route (e : ι ⊕ Fin n) : Path (vertex (ends e false)) (vertex (ends e true)) :=
    match e with
    | .inl d => (p d).cast rfl (hj d)
    | .inr i => rim i
  have hroute (d : ι) (t : unitInterval) : route (.inl d) t = p d t := rfl
  have htne {t : unitInterval} (ht : t ∈ Ioo 0 1) : t ≠ 1 := ht.2.ne
  have hvinj : Function.Injective vertex := by
    intro a b he
    cases a with
    | inl u =>
      cases b with
      | inl v => rfl
      | inr i =>
        change c = point i at he
        exact (hseparate hcball (he.symm ▸ hcp i)).elim
    | inr i =>
      cases b with
      | inl u =>
        change point i = c at he
        exact (hseparate hcball (he ▸ hcp i)).elim
      | inr j => exact congrArg Sum.inr (hvertices i j he)
  have hsimple (e : ι ⊕ Fin n) : InjOn (route e) (Ioo 0 1) := by
    rcases e with d | i
    · exact (hi d).injOn
    intro t ht u hu h
    exact Subtype.ext ((htime i).injective (hcirc (htime_half i ht) (htime_half i hu) h))
  have hvertex (e : ι ⊕ Fin n) (t : unitInterval) (ht : t ∈ Ioo 0 1) (v : Unit ⊕ Fin n) :
      route e t ≠ vertex v := by
    rcases e with d | i <;> rcases v with v | k
    · intro h
      exact ht.1.ne' (hi d (h.trans (p d).source.symm))
    · intro h
      exact hseparate (hinside d t (htne ht)) (h.symm ▸ hcp k)
    · intro h
      change rim i t = c at h
      exact hseparate hcball (h ▸ hrim i t)
    · exact hnovertex i k t ht
  have hrim_disj {i k : Fin n} (hik : i < k) {t u : unitInterval}
      (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : rim i t ≠ rim k u := by
    intro h
    have he := hcirc (htime_half i ht) (htime_half k hu) h
    exact ((htime_in i ht).2.trans_le (hgap hik) |>.trans (htime_in k hu).1).ne he
  have hedge (e f : ι ⊕ Fin n) (hef : e ≠ f) (t u : unitInterval)
      (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : route e t ≠ route f u := by
    rcases e with d | i <;> rcases f with e | k
    · intro he
      exact ht.1.ne' (hi d ((hmeet d e (fun h => hef (congrArg Sum.inl h)) t u he).trans
        (p d).source.symm))
    · intro he
      exact hseparate (hinside d t (htne ht)) (he.symm ▸ hrim k u)
    · intro he
      exact hseparate (hinside e u (htne hu)) (he ▸ hrim i t)
    · rcases lt_or_gt_of_ne (fun h => hef (congrArg Sum.inr h)) with hlt | hgt
      · exact hrim_disj hlt ht hu
      · exact fun he => hrim_disj hgt hu ht he.symm
  obtain ⟨G, D, hD, hdecl, hlen, hsupport⟩ :=
    exists_numbered_embedding vertex ends route hvinj hsimple hvertex hedge
  have hE : G.edges ≠ [] := by
    intro h
    have : Nonempty (ι ⊕ Fin n) := ⟨.inr ⟨0, hn⟩⟩
    exact (Nat.card_pos (α := ι ⊕ Fin n)).ne' (hlen.symm.trans (congrArg List.length h))
  refine ⟨G, D, hD, hdecl, hE, hsupport.trans ?_⟩
  ext z
  constructor
  · rintro (⟨v, rfl⟩ | hz)
    · rcases v with v | j
      · exact Or.inl (mem_insert _ _)
      · exact Or.inr (hcp j)
    · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp hz
      rcases e with d | i
      · exact Or.inl (mem_insert_of_mem _ (mem_iUnion.mpr ⟨d, mem_range_self t⟩))
      · exact Or.inr (hrim i t)
  · rintro (hz | hz)
    · rcases hz with rfl | hz
      · exact Or.inl ⟨.inl (), rfl⟩
      · obtain ⟨d, t, rfl⟩ := mem_iUnion.mp hz
        exact Or.inr (mem_iUnion.mpr ⟨.inl d, t, hroute d t⟩)
    · rw [← abs_of_pos hr, ← image_circleMap_Ioc] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      have ha' : a ∈ Icc (θ 0) (θ (Fin.last n)) := by
        rw [hθ₀, hθ₁]
        exact Ioc_subset_Icc_self ha
      obtain ⟨i, hi⟩ := mem_consecutive_interval hn hθ.monotone ha'
      have hpos : 0 < θ i.succ - θ i.castSucc := sub_pos.mpr (hstep i)
      let t : unitInterval := ⟨(a - θ i.castSucc) / (θ i.succ - θ i.castSucc),
        div_nonneg (sub_nonneg.mpr hi.1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hi.2 _)⟩
      have ht : time i t = a := by
        simp only [time, AffineMap.lineMap_apply_ring', t, div_mul_cancel₀ _ hpos.ne',
          sub_add_cancel]
      exact Or.inr (mem_iUnion.mpr ⟨.inr i, t, congrArg (circleMap c r) ht⟩)

/-- In a sufficiently small ball about an embedded vertex, only finitely many
components of the drawing complement meet a suitably smaller concentric ball.
Finiteness follows by enclosing the cropped incident arms with the outer circle. -/
theorem IsEmbedding.exists_finite_local_components {G : Graph} {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R, ∃ δ ∈ Ioc 0 r,
      Finite {C : Set ℂ | ∃ z ∈ ball (D.vertex v) δ \ D.support,
        connectedComponentIn (ball (D.vertex v) r \ D.support) z = C} := by
  obtain ⟨R, hR, hcrop⟩ := h.exists_cropped_vertex_star hG hv
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨δ, x, p, hδ, hs, hinj, hinside, hmeet, hjoin⟩ := hcrop r hr
  obtain ⟨H, Q, hQ, hH, hE, hsupport⟩ :=
    exists_embedding_of_capped_star hr.1 x p hs hinj hinside hmeet
  obtain ⟨_, _, face, _, _, _, _, _, _, hsurj, _, _, _, _⟩ :=
    hQ.exists_face_map_complement hH hE zero_lt_one (ι := Fin 0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  let Comp := {C : Set ℂ | ∃ z ∉ Q.support, connectedComponentIn Q.supportᶜ z = C}
  have : Finite Comp := Finite.of_surjective face hsurj
  let U := ball (D.vertex v) r \ D.support
  let Local := {C : Set ℂ | ∃ z ∈ ball (D.vertex v) δ \ D.support,
    connectedComponentIn U z = C}
  choose rep hrep hcomp using fun C : Local => C.property
  have horiginal (C : Local) : rep C ∈ U :=
    ⟨ball_subset_ball hδ.2 (hrep C).1, (hrep C).2⟩
  have hf (C C' : Local) : JoinedIn U (rep C) (rep C') ↔
      JoinedIn Q.supportᶜ (rep C) (rep C') := by
    rw [hsupport]
    exact (hjoin _ (hrep C).1 _ (hrep C').1).trans
      (joinedIn_ball_sdiff_iff_compl_union_sphere (horiginal C).1)
  have hrepQ (C : Local) : rep C ∉ Q.support :=
    ((hf C C).mp (.refl (horiginal C))).source_mem
  let f (C : Local) : Comp := ⟨_, rep C, hrepQ C, rfl⟩
  refine ⟨δ, hδ, Finite.of_injective f fun C C' he => ?_⟩
  have hj := (Q.isCompact_support.isClosed.isOpen_compl.joinedIn_iff_connectedComponentIn_eq
    (hrepQ C) (hrepQ C')).mpr (congrArg Subtype.val he)
  exact Subtype.ext ((hcomp C).symm.trans
    (((hf C C').mpr hj).connectedComponentIn_eq.trans (hcomp C')))

end Cslib.Complexity.Graph.ContinuousDrawing
