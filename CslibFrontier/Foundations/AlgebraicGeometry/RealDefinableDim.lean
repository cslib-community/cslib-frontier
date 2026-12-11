/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.RealDefinable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Coordinate-projection dimension for subsets of `α → ℝ`

We define `Cslib.DimGE A d` ("`A ⊆ (α → ℝ)` has dimension at least `d`") via the existence of an
injective coordinate projection `σ : Fin d → α` whose image `{v ∘ σ | v ∈ A} ⊆ (Fin d → ℝ)` has
nonempty interior, and `Cslib.DimLT A d := ¬ DimGE A d`. For semialgebraic / first-order
real-definable sets this coincides with standard semialgebraic dimension
([BochnakCosteRoy1998], §2.8; [Coste2002], §3.2).

All results in this module are proved **unconditionally** without cell decomposition or
Tarski–Seidenberg, including full edge-case coverage for `α = PEmpty`, `Fin 0`, `A = ∅`, and
`d = 0`. In particular:

* `DimGE A 0 ↔ A.Nonempty` and `DimLT A 0 ↔ A = ∅`.
* `DimGE A (Fintype.card α) ↔ (interior A).Nonempty` and
  `DimLT A (Fintype.card α) ↔ interior A = ∅` (including when `α` is empty).
* For any real-definable `E ⊆ (α ⊕ β → ℝ)` with finite `β`, the large-fiber locus
  `{x | DimGE {y | Sum.elim x y ∈ E} e}` is unconditionally real-definable.

## Main definitions

* `Cslib.DimGE A d`: `A ⊆ (α → ℝ)` projects with nonempty interior onto some `d` distinct
  coordinates.
* `Cslib.DimLT A d`: negation of `DimGE A d`.

## Main results

* `Cslib.dimGE_zero_iff`, `Cslib.dimLT_zero_iff`, `Cslib.dimLT_empty`.
* `Cslib.DimGE.mono`, `Cslib.DimGE.anti_dim`, `Cslib.DimLT.mono`, `Cslib.DimLT.mono_dim`.
* `Cslib.dimGE_card_iff`, `Cslib.dimLT_card_iff`: equivalence with nonempty/empty interior at full
  ambient dimension `Fintype.card α`.
* `Cslib.dimGE_comp_equiv_iff`, `Cslib.DimLT.image_comp_of_injective`, `Cslib.DimGE.prod_sum`.
* `Cslib.dimLT_card_union_of_isClosed`: union of a closed empty-interior set with any
  empty-interior set has empty interior.
* `Cslib.dimLT_of_finite`: every finite subset of `α → ℝ` satisfies `DimLT A 1`.
* `Cslib.IsRealDefinable.setOf_dimGE_fiber`: unconditional real-definability of the locus where
  fibers have dimension at least `e`.

## References

* [J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998]
* [M. Coste, *An Introduction to Semialgebraic Geometry*][Coste2002]
-/

public section

namespace Cslib

universe u v

/-- A subset `A ⊆ (α → ℝ)` has **dimension at least `d`** if some injective coordinate selection
`σ : Fin d → α` projects `A` to a set with nonempty interior in `Fin d → ℝ`. -/
def DimGE {α : Type u} (A : Set (α → ℝ)) (d : ℕ) : Prop :=
  ∃ σ : Fin d → α, Function.Injective σ ∧
    (interior ((fun v : α → ℝ => v ∘ σ) '' A)).Nonempty

/-- A subset `A ⊆ (α → ℝ)` has **dimension strictly less than `d`**. -/
def DimLT {α : Type u} (A : Set (α → ℝ)) (d : ℕ) : Prop :=
  ¬ DimGE A d

theorem dimGE_iff {α : Type u} {A : Set (α → ℝ)} {d : ℕ} :
    DimGE A d ↔ ∃ σ : Fin d → α, Function.Injective σ ∧
      (interior ((fun v : α → ℝ => v ∘ σ) '' A)).Nonempty := Iff.rfl

theorem dimLT_iff {α : Type u} {A : Set (α → ℝ)} {d : ℕ} :
    DimLT A d ↔ ¬ DimGE A d := Iff.rfl

theorem not_dimGE_iff {α : Type u} {A : Set (α → ℝ)} {d : ℕ} :
    ¬ DimGE A d ↔ DimLT A d := Iff.rfl

theorem not_dimLT_iff {α : Type u} {A : Set (α → ℝ)} {d : ℕ} :
    ¬ DimLT A d ↔ DimGE A d := Classical.not_not

/-- Dimension at least `0` is equivalent to nonemptiness (for every `α`, including empty `α`). -/
theorem dimGE_zero_iff {α : Type u} {A : Set (α → ℝ)} :
    DimGE A 0 ↔ A.Nonempty := by
  constructor
  · rintro ⟨σ, -, ⟨w, hw⟩⟩
    obtain ⟨v, hv, _⟩ := interior_subset hw
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨Fin.elim0, fun i => i.elim0, ⟨v ∘ Fin.elim0, ?_⟩⟩
    have himg : (fun u : α → ℝ => u ∘ Fin.elim0) '' A = Set.univ := by
      ext w
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨v, hv, funext fun i => i.elim0⟩
    rw [himg, interior_univ]
    trivial

/-- Dimension strictly less than `0` is equivalent to being empty. -/
theorem dimLT_zero_iff {α : Type u} {A : Set (α → ℝ)} :
    DimLT A 0 ↔ A = ∅ := by
  rw [dimLT_iff, dimGE_zero_iff, Set.not_nonempty_iff_eq_empty]

/-- The empty set has dimension strictly less than every natural number `d` (including `d = 0`). -/
theorem dimLT_empty {α : Type u} (d : ℕ) : DimLT (∅ : Set (α → ℝ)) d := by
  rintro ⟨σ, -, hne⟩
  simp only [Set.image_empty, interior_empty, Set.not_nonempty_empty] at hne

namespace DimGE

variable {α : Type u} {β : Type v}

theorem mono {A B : Set (α → ℝ)} {d : ℕ} (hAB : A ⊆ B) (h : DimGE A d) : DimGE B d := by
  rcases h with ⟨σ, hσ, hne⟩
  exact ⟨σ, hσ, hne.mono (interior_mono (Set.image_mono hAB))⟩

theorem nonempty {A : Set (α → ℝ)} {d : ℕ} (h : DimGE A d) : A.Nonempty := by
  rcases h with ⟨σ, -, ⟨w, hw⟩⟩
  obtain ⟨v, hv, _⟩ := interior_subset hw
  exact ⟨v, hv⟩

/-- If `A` has dimension at least `d₂` and `d₁ ≤ d₂`, then `A` has dimension at least `d₁`. -/
theorem anti_dim {A : Set (α → ℝ)} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : DimGE A d₂) :
    DimGE A d₁ := by
  rcases h with ⟨σ, hσ, ⟨w₀, hw₀⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₀)
  refine ⟨σ ∘ Fin.castLE hle, hσ.comp (Fin.castLE_injective hle), ⟨w₀ ∘ Fin.castLE hle, ?_⟩⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun u hu => ?_⟩
  let w : Fin d₂ → ℝ := fun i => if hi : i.val < d₁ then u ⟨i.val, hi⟩ else w₀ i
  have hw_ball : w ∈ Metric.ball w₀ r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    simp only [w]
    split_ifs with hi
    · rw [Metric.mem_ball, dist_pi_lt_iff hr] at hu
      exact hu ⟨i.val, hi⟩
    · rw [dist_self]
      exact hr
  obtain ⟨v, hvA, hvw⟩ := hball hw_ball
  refine ⟨v, hvA, ?_⟩
  funext j
  have hj := congrFun hvw (Fin.castLE hle j)
  simp only [Function.comp_apply, w, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta] at hj ⊢
  exact hj

theorem le_card [Fintype α] {A : Set (α → ℝ)} {d : ℕ} (h : DimGE A d) :
    d ≤ Fintype.card α := by
  rcases h with ⟨σ, hσ, -⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective σ hσ

theorem union_left {A B : Set (α → ℝ)} {d : ℕ} (h : DimGE A d) : DimGE (A ∪ B) d :=
  h.mono Set.subset_union_left

theorem union_right {A B : Set (α → ℝ)} {d : ℕ} (h : DimGE B d) : DimGE (A ∪ B) d :=
  h.mono Set.subset_union_right

/-- Cartesian product (on `α ⊕ β → ℝ`) adds lower bounds on dimension unconditionally. -/
theorem prod_sum {A : Set (α → ℝ)} {B : Set (β → ℝ)} {d₁ d₂ : ℕ}
    (hA : DimGE A d₁) (hB : DimGE B d₂) :
    DimGE {z : α ⊕ β → ℝ | z ∘ Sum.inl ∈ A ∧ z ∘ Sum.inr ∈ B} (d₁ + d₂) := by
  rcases hA with ⟨σ₁, hσ₁, ⟨w₁, hw₁⟩⟩
  rcases hB with ⟨σ₂, hσ₂, ⟨w₂, hw₂⟩⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₁)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₂)
  let σ : Fin (d₁ + d₂) → α ⊕ β :=
    Fin.addCases (fun i => Sum.inl (σ₁ i)) (fun j => Sum.inr (σ₂ j))
  have hσ : Function.Injective σ := by
    intro i j hij
    refine Fin.addCases (motive := fun i => ∀ j, σ i = σ j → i = j)
      (fun i₁ => Fin.addCases
        (fun j₁ h => by
          simp only [σ, Fin.addCases_left, Sum.inl.injEq] at h
          exact congrArg (Fin.castAdd d₂) (hσ₁ h))
        (fun j₂ h => by
          simp only [σ, Fin.addCases_left, Fin.addCases_right, reduceCtorEq] at h))
      (fun i₂ => Fin.addCases
        (fun j₁ h => by
          simp only [σ, Fin.addCases_right, Fin.addCases_left, reduceCtorEq] at h)
        (fun j₂ h => by
          simp only [σ, Fin.addCases_right, Sum.inr.injEq] at h
          exact congrArg (Fin.natAdd d₁) (hσ₂ h)))
      i j hij
  let w₀ : Fin (d₁ + d₂) → ℝ := Fin.addCases w₁ w₂
  refine ⟨σ, hσ, ⟨w₀, ?_⟩⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u hu => ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (lt_min hr₁ hr₂)] at hu
  have hu₁ : (fun i : Fin d₁ => u (Fin.castAdd d₂ i)) ∈ Metric.ball w₁ r₁ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr₁]
    intro i
    have hi := lt_of_lt_of_le (hu (Fin.castAdd d₂ i)) (min_le_left _ _)
    simpa only [w₀, Fin.addCases_left] using hi
  have hu₂ : (fun j : Fin d₂ => u (Fin.natAdd d₁ j)) ∈ Metric.ball w₂ r₂ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr₂]
    intro j
    have hj := lt_of_lt_of_le (hu (Fin.natAdd d₁ j)) (min_le_right _ _)
    simpa only [w₀, Fin.addCases_right] using hj
  obtain ⟨v₁, hv₁A, hv₁eq⟩ := hball₁ hu₁
  obtain ⟨v₂, hv₂B, hv₂eq⟩ := hball₂ hu₂
  refine ⟨Sum.elim v₁ v₂, ⟨by simpa only [Sum.elim_comp_inl] using hv₁A,
    by simpa only [Sum.elim_comp_inr] using hv₂B⟩, ?_⟩
  funext k
  refine Fin.addCases (motive := fun k => Sum.elim v₁ v₂ (σ k) = u k)
    (fun i => by
      simp only [σ, Fin.addCases_left, Sum.elim_inl]
      exact congrFun hv₁eq i)
    (fun j => by
      simp only [σ, Fin.addCases_right, Sum.elim_inr]
      exact congrFun hv₂eq j)
    k

/-- Injective coordinate projection never increases dimension (contrapositive form). -/
theorem of_image_comp_injective {A : Set (α → ℝ)} {d : ℕ}
    (f : β → α) (hf : Function.Injective f)
    (h : DimGE ((fun v : α → ℝ => v ∘ f) '' A) d) : DimGE A d := by
  rcases h with ⟨σ, hσ, hne⟩
  refine ⟨f ∘ σ, hf.comp hσ, ?_⟩
  simpa only [Set.image_image, Function.comp_def] using hne

end DimGE

namespace DimLT

variable {α : Type u} {β : Type v}

theorem mono {A B : Set (α → ℝ)} {d : ℕ} (hAB : A ⊆ B) (h : DimLT B d) : DimLT A d :=
  fun hA => h (hA.mono hAB)

theorem mono_dim {A : Set (α → ℝ)} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : DimLT A d₁) :
    DimLT A d₂ :=
  fun h2 => h (h2.anti_dim hle)

theorem left_of_union {A B : Set (α → ℝ)} {d : ℕ} (h : DimLT (A ∪ B) d) : DimLT A d :=
  h.mono Set.subset_union_left

theorem right_of_union {A B : Set (α → ℝ)} {d : ℕ} (h : DimLT (A ∪ B) d) : DimLT B d :=
  h.mono Set.subset_union_right

theorem image_comp_of_injective {A : Set (α → ℝ)} {d : ℕ}
    (f : β → α) (hf : Function.Injective f) (h : DimLT A d) :
    DimLT ((fun v : α → ℝ => v ∘ f) '' A) d :=
  fun h' => h (h'.of_image_comp_injective f hf)

end DimLT

theorem dimLT_of_card_lt {α : Type u} [Fintype α] {A : Set (α → ℝ)} {d : ℕ}
    (h : Fintype.card α < d) : DimLT A d :=
  fun hge => not_le_of_gt h hge.le_card

theorem dimLT_card_succ {α : Type u} [Fintype α] (A : Set (α → ℝ)) :
    DimLT A (Fintype.card α + 1) :=
  dimLT_of_card_lt (Nat.lt_succ_self _)

/-- Coordinate reindexing by an equivalence `α ≃ β` preserves `DimGE`. -/
theorem dimGE_comp_equiv_iff {α : Type u} {β : Type v} (e : α ≃ β)
    {A : Set (α → ℝ)} {d : ℕ} :
    DimGE ((fun v : β → ℝ => v ∘ e) ⁻¹' A) d ↔ DimGE A d := by
  constructor
  · rintro ⟨σ, hσ, hne⟩
    refine ⟨e.symm ∘ σ, e.symm.injective.comp hσ, ?_⟩
    convert hne using 2
    ext w
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨u, huA, rfl⟩
      refine ⟨u ∘ e.symm, ?_, rfl⟩
      convert huA using 1
      funext a
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    · rintro ⟨v, hvA, rfl⟩
      refine ⟨v ∘ e, hvA, ?_⟩
      funext i
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
  · rintro ⟨σ, hσ, hne⟩
    refine ⟨e ∘ σ, e.injective.comp hσ, ?_⟩
    convert hne using 2
    ext w
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨v, hvA, rfl⟩
      exact ⟨v ∘ e, hvA, rfl⟩
    · rintro ⟨u, huA, rfl⟩
      refine ⟨u ∘ e.symm, ?_, ?_⟩
      · convert huA using 1
        funext a
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      · funext i
        simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Coordinate reindexing by an equivalence `α ≃ β` preserves `DimLT`. -/
theorem dimLT_comp_equiv_iff {α : Type u} {β : Type v} (e : α ≃ β)
    {A : Set (α → ℝ)} {d : ℕ} :
    DimLT ((fun v : β → ℝ => v ∘ e) ⁻¹' A) d ↔ DimLT A d :=
  not_congr (dimGE_comp_equiv_iff e)

/-- Homeomorphism `(α → ℝ) ≃ₜ (β → ℝ)` induced by an equivalence `e : β ≃ α`. -/
private def piCompHomeomorph {α : Type u} {β : Type v} (e : β ≃ α) :
    (α → ℝ) ≃ₜ (β → ℝ) where
  toFun v := v ∘ e
  invFun w := w ∘ e.symm
  left_inv v := by
    funext a
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv w := by
    funext b
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  continuous_toFun := continuous_pi fun b => continuous_apply (e b)
  continuous_invFun := continuous_pi fun a => continuous_apply (e.symm a)

/-- Full ambient dimension characterization: for any finite `α` (including `PEmpty` / `Fin 0`),
`DimGE A (Fintype.card α)` holds if and only if `A` has nonempty interior. -/
theorem dimGE_card_iff {α : Type u} [Fintype α] {A : Set (α → ℝ)} :
    DimGE A (Fintype.card α) ↔ (interior A).Nonempty := by
  constructor
  · rintro ⟨σ, hσ, hne⟩
    have hbij : Function.Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ, by simp only [Fintype.card_fin]⟩
    let ψ := piCompHomeomorph (Equiv.ofBijective σ hbij)
    have himg : (fun v : α → ℝ => v ∘ σ) '' A = ψ '' A := rfl
    rw [himg, ← ψ.image_interior] at hne
    exact hne.of_image
  · intro hne
    let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    let ψ := piCompHomeomorph e
    refine ⟨e, e.injective, ?_⟩
    have himg : (fun v : α → ℝ => v ∘ e) '' A = ψ '' A := rfl
    rw [himg, ← ψ.image_interior]
    exact hne.image ψ

/-- For any finite `α` (including `PEmpty` / `Fin 0`), `DimLT A (Fintype.card α)` holds if and
only if `interior A = ∅`. -/
theorem dimLT_card_iff {α : Type u} [Fintype α] {A : Set (α → ℝ)} :
    DimLT A (Fintype.card α) ↔ interior A = ∅ := by
  rw [dimLT_iff, dimGE_card_iff, Set.not_nonempty_iff_eq_empty]

theorem dimGE_of_isOpen {α : Type u} [Fintype α] {A : Set (α → ℝ)}
    (hO : IsOpen A) (hne : A.Nonempty) : DimGE A (Fintype.card α) :=
  dimGE_card_iff.mpr (by rwa [hO.interior_eq])

theorem dimGE_ball {α : Type u} [Fintype α] (c : α → ℝ) {r : ℝ} (hr : 0 < r) :
    DimGE (Metric.ball c r) (Fintype.card α) :=
  dimGE_of_isOpen Metric.isOpen_ball ⟨c, Metric.mem_ball_self hr⟩

theorem dimGE_closedBall {α : Type u} [Fintype α] (c : α → ℝ) {r : ℝ} (hr : 0 < r) :
    DimGE (Metric.closedBall c r) (Fintype.card α) :=
  (dimGE_ball c hr).mono Metric.ball_subset_closedBall

/-- Elementary topological union lemma: if `A` is closed with empty interior and `B` has empty
interior, then `A ∪ B` has empty interior. -/
theorem dimLT_card_union_of_isClosed {α : Type u} [Fintype α] {A B : Set (α → ℝ)}
    (hAclosed : IsClosed A) (hA : DimLT A (Fintype.card α)) (hB : DimLT B (Fintype.card α)) :
    DimLT (A ∪ B) (Fintype.card α) := by
  rw [dimLT_card_iff] at hA hB ⊢
  rw [← Set.not_nonempty_iff_eq_empty]
  intro hne
  let U := interior (A ∪ B)
  have hUopen : IsOpen U := isOpen_interior
  have hUdiff : (U \ A).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hsub : U ⊆ interior A := interior_maximal hempty hUopen
    rw [hA] at hsub
    exact hne.not_subset_empty hsub
  have hsubB : U \ A ⊆ B := fun x ⟨hxU, hxA⟩ =>
    (interior_subset hxU).resolve_left hxA
  have hsubIntB : U \ A ⊆ interior B := interior_maximal hsubB (hUopen.sdiff hAclosed)
  rw [hB] at hsubIntB
  exact hUdiff.not_subset_empty hsubIntB

/-- Every finite subset of `α → ℝ` has dimension strictly less than `1`. -/
theorem dimLT_of_finite {α : Type u} {A : Set (α → ℝ)} (hA : A.Finite) : DimLT A 1 := by
  rintro ⟨σ, -, ⟨w₀, hw₀⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₀)
  have hfin : ((fun v : α → ℝ => v ∘ σ) '' A).Finite := hA.image _
  have hball_fin : (Metric.ball w₀ r).Finite := hfin.subset hball
  have hinf : (Metric.ball w₀ r).Infinite := by
    let emb : ℝ → (Fin 1 → ℝ) := fun t _ => w₀ 0 + t
    have hinj : Function.Injective emb := fun t₁ t₂ h => by
      have h0 := congrFun h 0
      simp only [emb] at h0
      linarith
    have hsub : emb '' Set.Ioo (-r) r ⊆ Metric.ball w₀ r := by
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      rw [Subsingleton.elim i 0]
      simp only [emb, Real.dist_eq, add_sub_cancel_left]
      exact abs_lt.mpr ⟨ht1, ht2⟩
    exact ((Set.Ioo_infinite (by linarith : -r < r)).image (hinj.injOn)).mono hsub
  exact hinf hball_fin

theorem dimLT_singleton {α : Type u} (x : α → ℝ) : DimLT ({x} : Set (α → ℝ)) 1 :=
  dimLT_of_finite (Set.finite_singleton x)

/-- 1D characterization on `Unit → ℝ`: `DimGE` at dimension `1` is nonempty interior in `ℝ`. -/
theorem dimGE_unit_one_iff {S : Set ℝ} :
    DimGE {x : Unit → ℝ | x () ∈ S} 1 ↔ (interior S).Nonempty := by
  have hcard : Fintype.card Unit = 1 := Fintype.card_unit
  rw [← hcard, dimGE_card_iff]
  let ψ : (Unit → ℝ) ≃ₜ ℝ := Homeomorph.funUnique Unit ℝ
  have hpre : {x : Unit → ℝ | x () ∈ S} = ψ ⁻¹' S := rfl
  rw [hpre, ← ψ.preimage_interior]
  exact ⟨fun ⟨x, hx⟩ => ⟨ψ x, hx⟩, fun ⟨t, ht⟩ => ⟨ψ.symm t, by simpa only [Set.mem_preimage,
    Homeomorph.apply_symm_apply] using ht⟩⟩

/-- 1D characterization on `Unit → ℝ`: `DimLT` at dimension `1` is empty interior in `ℝ`. -/
theorem dimLT_unit_one_iff {S : Set ℝ} :
    DimLT {x : Unit → ℝ | x () ∈ S} 1 ↔ interior S = ∅ := by
  rw [dimLT_iff, dimGE_unit_one_iff, Set.not_nonempty_iff_eq_empty]

/-! ### Unconditional first-order definability of fiber-dimension loci -/

/-- For any real-definable set `E ⊆ (α ⊕ β → ℝ)` with finite `β` and any `e : ℕ`, the locus
`{x : α → ℝ | DimGE {y : β → ℝ | Sum.elim x y ∈ E} e}` is **unconditionally** real-definable.

Because `Fin e → β` is finite, `DimGE` on the fiber `E_x` expands into a finite disjunction over
injective projections `σ : Fin e → β` of a first-order open-ball formula. -/
theorem IsRealDefinable.setOf_dimGE_fiber {α : Type u} {β : Type v} [Finite β]
    {E : Set (α ⊕ β → ℝ)} (hE : IsRealDefinable E) (e : ℕ) :
    IsRealDefinable {x : α → ℝ | DimGE {y : β → ℝ | Sum.elim x y ∈ E} e} := by
  have := Fintype.ofFinite β
  have h_one (σ : Fin e → β) : IsRealDefinable {x : α → ℝ |
      (_root_.interior ((fun y : β → ℝ => y ∘ σ) '' {y : β → ℝ | Sum.elim x y ∈ E})).Nonempty} := by
    let B := Option (α ⊕ Fin e)
    let eMap : α ⊕ β → (B ⊕ Fin e) ⊕ β :=
      Sum.elim (fun a => Sum.inl (Sum.inl (some (Sum.inl a)))) Sum.inr
    have hE_y := hE.preimage_comp eMap
    have hproj_y := IsRealDefinable.iInter fun i : Fin e =>
      IsRealDefinable.setOf_eq (α := (B ⊕ Fin e) ⊕ β)
        (MvPolynomial.X (Sum.inr (σ i))) (MvPolynomial.X (Sum.inl (Sum.inr i)))
    have hex_y := IsRealDefinable.exists_sum (hE_y.inter hproj_y)
    have hu_ball := IsRealDefinable.iInter fun i : Fin e =>
      (IsRealDefinable.setOf_lt (-MvPolynomial.X (Sum.inl none : B ⊕ Fin e))
        (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl (some (Sum.inr i))))).inter
      (IsRealDefinable.setOf_lt
        (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl (some (Sum.inr i))))
        (MvPolynomial.X (Sum.inl none)))
    have hfor_u := IsRealDefinable.forall_sum (hu_ball.imp hex_y)
    have hex_r := IsRealDefinable.exists_option
      ((IsRealDefinable.setOf_pos (MvPolynomial.X (none : B))).inter hfor_u)
    refine (IsRealDefinable.exists_sum hex_r).congr fun x => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Sum.elim_inl, Sum.elim_inr, Option.elim'_none, map_neg, map_sub, MvPolynomial.eval_X]
    constructor
    · rintro ⟨c, r, hr, hball⟩
      refine ⟨c, ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r, hr, fun u hu => ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hr] at hu
      have hu' : ∀ i : Fin e, -r < u i - c i ∧ u i - c i < r := fun i => by
        have hi := hu i
        rw [Real.dist_eq, abs_lt] at hi
        exact hi
      obtain ⟨y, hyE, hyproj⟩ := hball u hu'
      have hcomp : Sum.elim (Sum.elim (Option.elim' r (Sum.elim x c)) u) y ∘ eMap =
          Sum.elim x y := by
        funext ab; cases ab <;> rfl
      rw [hcomp] at hyE
      exact ⟨y, hyE, funext hyproj⟩
    · rintro ⟨c, hc⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
      refine ⟨c, r, hr, fun u hu => ?_⟩
      have hu_mem : u ∈ Metric.ball c r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        rw [Real.dist_eq, abs_lt]
        exact hu i
      obtain ⟨y, hyE, hyproj⟩ := hball hu_mem
      refine ⟨y, ?_, fun i => congrFun hyproj i⟩
      have hcomp : Sum.elim (Sum.elim (Option.elim' r (Sum.elim x c)) u) y ∘ eMap =
          Sum.elim x y := by
        funext ab; cases ab <;> rfl
      rw [hcomp]
      exact hyE
  have h_union : IsRealDefinable (⋃ σ : {σ : Fin e → β // Function.Injective σ},
      {x : α → ℝ | (_root_.interior ((fun y : β → ℝ => y ∘ σ.val) ''
        {y : β → ℝ | Sum.elim x y ∈ E})).Nonempty}) :=
    IsRealDefinable.iUnion fun σ => h_one σ.val
  refine h_union.congr fun x => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, exists_prop, DimGE]

/-- 1D specialization: for any real-definable `E ⊆ (Option α → ℝ)`, the locus where the 1D fiber
`{y : ℝ | Option.elim' y x ∈ E}` has nonempty interior is unconditionally real-definable. -/
theorem IsRealDefinable.setOf_interior_fiber_option_nonempty {α : Type u}
    {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    IsRealDefinable {x : α → ℝ | (_root_.interior {y : ℝ | Option.elim' y x ∈ E}).Nonempty} := by
  let e : Option α → α ⊕ Unit := Option.elim' (Sum.inr ()) Sum.inl
  have hE' : IsRealDefinable ((fun z : α ⊕ Unit → ℝ => z ∘ e) ⁻¹' E) := hE.preimage_comp e
  refine (hE'.setOf_dimGE_fiber 1).congr fun x => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have hfib : {y : Unit → ℝ | Sum.elim x y ∘ e ∈ E} =
      {y : Unit → ℝ | y () ∈ {t : ℝ | Option.elim' t x ∈ E}} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    have hcomp : Sum.elim x y ∘ e = Option.elim' (y ()) x := by
      funext o; cases o <;> rfl
    rw [hcomp]
  rw [hfib, dimGE_unit_one_iff]

end Cslib
