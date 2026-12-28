/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Combinatorics/SimpleGraph/LineGraph)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Coloring disjoint edges by orthogonality

Suppose disjoint edges of a graph have orthogonal, nonzero representatives in a space
with an anisotropic bilinear form and symmetric orthogonality. Then one can color the edges
so that disjoint edges have different colors, using at most the dimension of the space.
A family of orthogonal vectors perpendicular to all representatives lowers this bound.

The proof projects away one edge direction while coloring a star. If no such projection
is possible, each edge lies in a triangle of parallel representatives. The edges
nonorthogonal to any representative then form one color class. Taking a maximal orthogonal
family of representatives produces enough such classes to cover every edge.

## Main results

* `exists_colorable_compl_lineGraph_of_orthogonal` gives the coloring in terms of
  the dimension and the cardinality of the additional orthogonal family.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open Finset

variable {𝕜 E β : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable {S : Finset β} {G : SimpleGraph β} {B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜}
variable {A : Finset E} {R : β → β → E}

/-- Orthogonal directions already reserved for additional vectors or star colors. -/
private structure Frame (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (A : Finset E) : Prop where
  nz : ∀ x ∈ A, B x x ≠ 0
  perp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → B x y = 0

private theorem Frame.add [DecidableEq E] (hb : B.IsRefl) (a : Frame B A) (x : E) (hx : B x x ≠ 0)
    (h : ∀ y ∈ A, B x y = 0) :
    Frame B (insert x A) ∧ (insert x A).card = A.card + 1 := by
  have nx : x ∉ A := fun H => hx (h x H)
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem nx⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    · exact a.nz _ hy
  · intro y hy z hz ne
    rcases mem_insert.mp hy with rfl | hyp <;> rcases mem_insert.mp hz with rfl | hz
    · contradiction
    · exact h _ hz
    · exact hb _ _ (h _ hyp)
    · exact a.perp _ hyp _ hz ne

/-- Edge representatives on the remaining vertices, perpendicular to the reserved directions. -/
private structure Rep (G : SimpleGraph β) (S : Finset β) (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜)
    (A : Finset E) (R : β → β → E) : Prop where
  sym : ∀ x y, R x y = R y x
  nz : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → R x y ≠ 0
  old : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ z ∈ A, B (R x y) z = 0
  far : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ z ∈ S, ∀ w ∈ S, G.Adj z w →
    x ≠ z → x ≠ w → y ≠ z → y ≠ w → B (R x y) (R z w) = 0

private noncomputable def cut (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (u v : E) :=
  v - (B v u / B u u) • u

private theorem cut_self {u v : E} (hu : B u u ≠ 0) :
    B (cut B u v) u = 0 := by
  rw [cut, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ hu, sub_self]

private theorem cut_perp {u v w : E} (h : B v w = 0) (hw : B u w = 0) :
    B (cut B u v) w = 0 := by
  rw [cut, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw, h, smul_zero, sub_zero]

private theorem transfer {u v : E} (hv : v ≠ 0) (h : cut B u v = 0) (w : E) :
    B v w = 0 ↔ B u w = 0 := by
  let t := B v u / B u u
  have he : v = t • u := sub_eq_zero.mp h
  have ht : t ≠ 0 := fun e => hv (he.trans (by rw [e, zero_smul]))
  conv_lhs => rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_eq_zero.trans (or_iff_right ht)

/-- Removing the star of `i` frees the direction of `ij` whenever the other edges
incident to `j` survive projection. Edges disjoint from `ij` stay unchanged. -/
private theorem project [DecidableEq β] [DecidableEq E]
    (hb : B.IsRefl) (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (h : Rep G S B A R) {i j : β} (hi : i ∈ S) (hj : j ∈ S) (e : G.Adj i j)
    (good : ∀ k ∈ S, k ≠ i → G.Adj j k → cut B (R i j) (R j k) ≠ 0) :
    Rep G (S.erase i) B (insert (R i j) A) (fun x y => cut B (R i j) (R x y)) := by
  have zero {x y : β} (hx : x ∈ S.erase i) (hy : y ∈ S.erase i) (g : G.Adj x y)
      (nx : j ≠ x) (ny : j ≠ y) : B (R i j) (R x y) = 0 :=
    h.far _ hi _ hj e _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 g
      (mem_erase.mp hx).1.symm (mem_erase.mp hy).1.symm nx ny
  have same {x y : β} (hx : x ∈ S.erase i) (hy : y ∈ S.erase i) (g : G.Adj x y)
      (nx : j ≠ x) (ny : j ≠ y) : cut B (R i j) (R x y) = R x y := by
    rw [cut, hb _ _ (zero hx hy g nx ny), zero_div, zero_smul, sub_zero]
  constructor
  · intro x y
    rw [h.sym x y]
  · intro x hx y hy g
    rcases eq_or_ne j x with rfl | nx
    · exact good y (mem_erase.mp hy).2 (mem_erase.mp hy).1 g
    rcases eq_or_ne j y with rfl | ny
    · rw [h.sym x]
      exact good x (mem_erase.mp hx).2 (mem_erase.mp hx).1 g.symm
    rw [same hx hy g nx ny]
    exact h.nz x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 g
  · intro x hx y hy g w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact cut_self (hn _ (h.nz _ hi _ hj e))
    · exact cut_perp (h.old _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 g _ hw)
        (h.old _ hi _ hj e _ hw)
  · intro x hx y hy g z hz w hw f xz xw yz yw
    have a := h.far _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 g
      _ (mem_erase.mp hz).2 _ (mem_erase.mp hw).2 f xz xw yz yw
    by_cases he : j ≠ z ∧ j ≠ w
    · rw [same hz hw f he.1 he.2]
      exact cut_perp a (zero hz hw f he.1 he.2)
    · have nx : j ≠ x := by grind
      have ny : j ≠ y := by grind
      rw [same hx hy g nx ny]
      exact hb _ _ (cut_perp (hb _ _ a) (zero hx hy g nx ny))

private theorem exists_maximal_packing {γ : Type*} (U : Finset γ) (conf : γ → γ → Prop)
    (hs : ∀ x y, conf x y → conf y x) :
    ∃ B ⊆ U, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬conf x y) ∧
      ∀ x ∈ U, x ∉ B → ∃ y ∈ B, conf x y := by
  classical
  let good := fun W : Finset γ => ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬conf x y
  obtain ⟨B, hB, hm⟩ := exists_max_image (U.powerset.filter good) Finset.card
    ⟨∅, by simp [good]⟩
  obtain ⟨hbu, hbg⟩ := mem_filter.mp hB
  refine ⟨B, mem_powerset.mp hbu, hbg, ?_⟩
  intro x hx hn
  by_contra! he
  have g : good (insert x B) := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | hap <;> rcases mem_insert.mp hb with rfl | hb
    · contradiction
    · exact he _ hb
    · exact fun h => he _ hap (hs _ _ h)
    · exact hbg _ hap _ hb ne
  have t := hm (insert x B) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hbu)), g⟩)
  rw [card_insert_of_notMem hn] at t
  omega

private theorem capacity [Module.Finite 𝕜 E] {γ : Type*}
    (hb : B.IsRefl) (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (a : Frame B A) (T : Finset γ) (v : γ → E) (nz : ∀ i ∈ T, v i ≠ 0)
    (old : ∀ i ∈ T, ∀ z ∈ A, B (v i) z = 0)
    (pair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → B (v i) (v j) = 0) :
    A.card + T.card ≤ Module.finrank 𝕜 E := by
  let f : A ⊕ T → E := Sum.elim Subtype.val (fun i => v i.val)
  have h : LinearIndependent 𝕜 f := by
    refine LinearMap.linearIndependent_of_isOrthoᵢ
      (B := B) ?_ ?_
    · rw [LinearMap.isOrthoᵢ_def]
      intro i j e
      change B (f i) (f j) = 0
      rcases i with i | i <;> rcases j with j | j
      · exact a.perp _ i.property _ j.property (fun h => e (congrArg Sum.inl (Subtype.ext h)))
      · exact hb _ _ (old _ j.property _ i.property)
      · exact old _ i.property _ j.property
      · exact pair _ i.property _ j.property (fun h => e (congrArg Sum.inr (Subtype.ext h)))
    · rintro (i | i)
      · exact a.nz _ i.property
      · exact hn _ (nz _ i.property)
  simpa using h.fintype_card_le_finrank

private def Stuck (G : SimpleGraph β) (S : Finset β) (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜)
    (R : β → β → E) :=
  ∀ i ∈ S, ∀ j ∈ S, G.Adj i j →
    ∃ k ∈ S, k ≠ i ∧ G.Adj j k ∧ cut B (R i j) (R j k) = 0

private def Meeting (C : Finset (β × β)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

private def EdgeCover (G : SimpleGraph β) (S : Finset β) (Γ : Finset (Finset (β × β))) : Prop :=
  (∀ C ∈ Γ, Meeting C) ∧
    (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ∃ C ∈ Γ, (i, j) ∈ C)

/-- If neither endpoint can be removed, the parallel edges witnessing this failure form
a triangle with the original edge. An edge nonorthogonal to its representative must hit
all three sides of that triangle, so any two such edges meet. -/
private theorem meeting_of_stuck (hb : B.IsRefl) (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (h : Rep G S B A R) (hs : Stuck G S B R) {x y} (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y)
    (C : Finset (β × β)) (hc : ∀ q ∈ C, q.1 ∈ S ∧ q.2 ∈ S ∧ G.Adj q.1 q.2 ∧
      B (R x y) (R q.1 q.2) ≠ 0) : Meeting C := by
  obtain ⟨z, hz, zx, yz, ez⟩ := hs x hx y hy e
  obtain ⟨w, hw, wy, xw, ew⟩ := hs y hy x hx e.symm
  rw [h.sym y x] at ew
  have tr := transfer (h.nz _ hy _ hz yz) ez
  have tr' := transfer (h.nz _ hx _ hw xw) ew
  have wz : w = z := by
    by_contra ne
    have u := h.far _ hy _ hz yz _ hx _ hw xw e.ne.symm wy.symm zx (Ne.symm ne)
    have v := (tr _).mp u
    exact hn _ (h.nz x hx y hy e) ((tr' _).mp (hb _ _ v))
  subst w
  have hits (q : β × β) (hq : q ∈ C) :
      (x = q.1 ∨ x = q.2 ∨ y = q.1 ∨ y = q.2) ∧
      (z = q.1 ∨ z = q.2 ∨ y = q.1 ∨ y = q.2) ∧
      (x = q.1 ∨ x = q.2 ∨ z = q.1 ∨ z = q.2) := by
    obtain ⟨hu, hv, uv, hconf⟩ := hc q hq
    refine ⟨?_, ?_, ?_⟩
    · by_contra! ⟨x₁, x₂, y₁, y₂⟩
      exact hconf (h.far _ hx _ hy e _ hu _ hv uv x₁ x₂ y₁ y₂)
    · by_contra! ⟨x₁, x₂, y₁, y₂⟩
      exact hconf ((tr _).mp (h.far _ hy _ hz yz _ hu _ hv uv y₁ y₂ x₁ x₂))
    · by_contra! ⟨x₁, x₂, y₁, y₂⟩
      exact hconf ((tr' _).mp (h.far _ hx _ hz xw _ hu _ hv uv x₁ x₂ y₁ y₂))
  intro q hq r hr
  have u := hits q hq
  have v := hits r hr
  grind only

private theorem terminal_cover [Module.Finite 𝕜 E] {S : Finset β} {A : Finset E}
    {R : β → β → E} (hb : B.IsRefl) (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (a : Frame B A) (h : Rep G S B A R) (hs : Stuck G S B R) :
    ∃ Γ, EdgeCover G S Γ ∧ A.card + Γ.card ≤ Module.finrank 𝕜 E := by
  classical
  let U := (S ×ˢ S).filter fun p => G.Adj p.1 p.2
  let V (p : β × β) := R p.1 p.2
  let conf (p q : β × β) := B (V p) (V q) ≠ 0
  have sym (p q : β × β) (he : conf p q) : conf q p :=
    fun h => he (hb _ _ h)
  have inU {p : β × β} (hp : p ∈ U) :
      p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 := by simpa [U, and_assoc] using hp
  have nz (p) (hp : p ∈ U) : V p ≠ 0 := by
    obtain ⟨hx, hy, e⟩ := inU hp
    exact h.nz _ hx _ hy e
  let cluster (p : β × β) := U.filter (conf p)
  obtain ⟨P, hp, hpair, hcover⟩ := exists_maximal_packing U conf sym
  have bound := capacity hb hn a P V (fun i hi => nz _ (hp hi)) (by
    intro i hi
    obtain ⟨hx, hy, e⟩ := inU (hp hi)
    exact h.old _ hx _ hy e) (fun i hi j hj ne => not_ne_iff.mp (hpair i hi j hj ne))
  refine ⟨P.image cluster, ⟨?_, ?_⟩, (Nat.add_le_add_left card_image_le _).trans bound⟩
  · intro C hC
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hC
    obtain ⟨hx, hy, e⟩ := inU (hp hp')
    apply meeting_of_stuck hb hn h hs hx hy e
    intro q hq
    obtain ⟨hu, hv, f⟩ := inU (mem_filter.mp hq).1
    exact ⟨hu, hv, f, (mem_filter.mp hq).2⟩
  · intro x hx y hy e
    have u : (x, y) ∈ U := mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, e⟩
    by_cases m : (x, y) ∈ P
    · exact ⟨_, mem_image_of_mem cluster m, mem_filter.mpr ⟨u, hn _ (nz _ u)⟩⟩
    obtain ⟨p, hp', he⟩ := hcover _ u m
    exact ⟨_, mem_image_of_mem cluster hp', mem_filter.mpr ⟨u, sym _ _ he⟩⟩

private theorem exists_cover [Module.Finite 𝕜 E] {S : Finset β} {A : Finset E}
    {R : β → β → E} (hb : B.IsRefl) (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (a : Frame B A) (h : Rep G S B A R) :
    ∃ Γ, EdgeCover G S Γ ∧ A.card + Γ.card ≤ Module.finrank 𝕜 E := by
  classical
  by_cases hs : Stuck G S B R
  · exact terminal_cover hb hn a h hs
  · unfold Stuck at hs
    push Not at hs
    obtain ⟨i, hi, j, hj, e, good⟩ := hs
    obtain ⟨a', e'⟩ := a.add hb _ (hn _ (h.nz _ hi _ hj e)) (h.old _ hi _ hj e)
    have he : (S.erase i).card < S.card := card_erase_lt_of_mem hi
    obtain ⟨Γ, ⟨meet, cover⟩, bound⟩ := exists_cover hb hn a' (project hb hn h hi hj e good)
    let star := (S ×ˢ S).filter fun p => p.1 = i ∨ p.2 = i
    refine ⟨insert star Γ, ⟨?_, ?_⟩, ?_⟩
    · intro C hC
      rcases mem_insert.mp hC with hc | hc
      · subst C
        intro p hp q hq
        have t := (mem_filter.mp hp).2
        have u := (mem_filter.mp hq).2
        grind only
      · exact meet C hc
    · intro x hx y hy f
      by_cases hx' : x = i ∨ y = i
      · exact ⟨star, mem_insert_self .., mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hx'⟩⟩
      obtain ⟨C, hC, t⟩ := cover x (mem_erase.mpr ⟨fun eq => hx' (.inl eq), hx⟩)
        y (mem_erase.mpr ⟨fun eq => hx' (.inr eq), hy⟩) f
      exact ⟨C, mem_insert_of_mem hC, t⟩
    · have v := card_insert_le star Γ
      omega
termination_by S.card


private theorem color_of_cover [Fintype β] {Γ : Finset (Finset (β × β))}
    (h : EdgeCover G univ Γ) : G.lineGraphᶜ.Colorable Γ.card := by
  have pick (e : G.edgeSet) :
      ∃ C : Γ, ∃ i j : β, s(i, j) = e.val ∧ (i, j) ∈ C.val := by
    obtain ⟨⟨i, j⟩, he⟩ := e
    obtain ⟨C, hC, m⟩ := h.2 i (mem_univ _) j (mem_univ _) he
    exact ⟨⟨C, hC⟩, i, j, rfl, m⟩
  choose col i j he hm using pick
  suffices Nonempty (G.lineGraphᶜ.Coloring Γ) by
    obtain ⟨c⟩ := this
    simpa using c.colorable
  refine ⟨.mk col ?_⟩
  intro e f adj eq
  apply adj.2
  apply _root_.SimpleGraph.lineGraph_adj_iff_exists.mpr
  refine ⟨adj.1, ?_⟩
  rw [← he e, ← he f]
  have hf := hm f
  rw [← eq] at hf
  have t := h.1 _ (col e).property _ (hm e) _ hf
  simp only [Sym2.mem_iff]
  rcases t with h | h | h | h
  · exact ⟨_, .inl rfl, .inl h⟩
  · exact ⟨_, .inl rfl, .inr h⟩
  · exact ⟨_, .inr rfl, .inl h⟩
  · exact ⟨_, .inr rfl, .inr h⟩

/-- Nonzero edge vectors orthogonal on disjoint edges give a coloring of the complement
of the line graph. Every additional nonzero orthogonal direction perpendicular to the
edge vectors saves one color. The form must be anisotropic with symmetric orthogonality. -/
theorem exists_colorable_compl_lineGraph_of_orthogonal [Finite β] [Module.Finite 𝕜 E]
    {δ : Type*} (G : SimpleGraph β) (B : E →ₗ[𝕜] E →ₗ[𝕜] 𝕜)
    (hb : B.IsRefl) (hn : ∀ u, u ≠ 0 → B u u ≠ 0)
    (w : δ → E) (wn : ∀ i, w i ≠ 0) (wo : B.IsOrthoᵢ w)
    (R : G.edgeSet → E) (nz : ∀ e, R e ≠ 0)
    (old : ∀ e t, B (R e) (w t) = 0)
    (far : ∀ e f, G.lineGraphᶜ.Adj e f → B (R e) (R f) = 0) :
    ∃ n, G.lineGraphᶜ.Colorable n ∧ Nat.card δ + n ≤ Module.finrank 𝕜 E := by
  classical
  let := Fintype.ofFinite β
  have hw := LinearMap.linearIndependent_of_isOrthoᵢ wo (fun i => hn _ (wn i))
  let := hw.finite
  let := Fintype.ofFinite δ
  let A := univ.image w
  have frame : Frame B A := by
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hn _ (wn i)
    · intro x hx y hy ne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      exact wo (fun h => ne (congrArg w h))
  let r (p : Sym2 β) := if h : p ∈ G.edgeSet then R ⟨p, h⟩ else 0
  have hr {i j} (e : G.Adj i j) : r s(i, j) = R ⟨s(i, j), e⟩ := dite_eq_left e
  have rep : Rep G univ B A (fun x y => r s(x, y)) := by
    constructor
    · intro i j
      rw [Sym2.eq_swap]
    · intro i _ j _ e
      rw [hr e]
      exact nz _
    · intro i _ j _ e z hz
      obtain ⟨t, _, rfl⟩ := mem_image.mp hz
      rw [hr e]
      exact old _ _
    · intro i _ j _ e k _ l _ f ik il jk jl
      rw [hr e, hr f]
      refine far _ _ ⟨?_, ?_⟩
      · simp [Subtype.ext_iff, ik, il]
      · simp only [_root_.SimpleGraph.lineGraph_adj_iff_exists, Sym2.mem_iff]
        grind only
  obtain ⟨Γ, hΓ, hcard⟩ := exists_cover hb hn frame rep
  refine ⟨_, color_of_cover hΓ, ?_⟩
  simpa [A, card_image_of_injective _ hw.injective, Nat.card_eq_fintype_card] using hcard

end Cslib.ForMathlib.SimpleGraph
