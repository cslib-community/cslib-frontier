/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.RealDefinableDim
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Semialgebraic / real-definable geometry facts `(S2)–(S8)` and derived helpers

Property `(S1)` (first-order closure under Boolean operations, polynomial preimages, and
finite-block existential/universal projections) and the full-dimension interior characterization
`DimGE A (Fintype.card α) ↔ (interior A).Nonempty` are proved unconditionally in
`CslibFrontier/Foundations/AlgebraicGeometry/RealDefinable.lean` and
`CslibFrontier/Foundations/AlgebraicGeometry/RealDefinableDim.lean`, as is the real-definability of
Fréchet critical-value sets (`IsRealDefinableFunOn.criticalValues`) and fiber-dimension loci
(`IsRealDefinable.setOf_dimGE_fiber`).

This module packages the remaining deep results of real algebraic / o-minimal geometry
`(S2)–(S8)` ([BochnakCosteRoy1998], Chapters 2, 8, 9; [Coste2002], Chapters 2–3) as an explicit
hypothesis bundle `Cslib.RealDefinableFacts : Prop`, with 12 fields carefully checked on
empty coordinate types (`PEmpty`, `Fin 0`), empty sets (`∅`), and dimension `0`:

* `(S2)` `definable_choice`: global real-definable sections of definable relations.
* `(S3a)` `ominimal`: 1D definable sets are finite unions of points and open intervals.
* `(S3b)` `monotone_1d`: 1D definable functions on `(0, δ)` are continuous and monotone/constant on
  some `(0, δ')`.
* `(S4a)` `dimLT_closure`: taking closures preserves `DimLT _ d`.
* `(S4b)` `dimLT_closure_diff`: boundary `closure A \ A` drops dimension strictly.
* `(S4c)` `fiber_dim_ge`, `fiber_dim_le`: fiber-dimension additivity in both directions.
* `(S5)` `finite_fiber_graphs`: local finite-fiber decomposition into ordered continuous definable
  sheets over an open ball.
* `(S6)` `sard`: classical Sard empty-interior conclusion for `C¹` definable maps `O → (α → ℝ)`.
* `(S7)` `puiseux`: Puiseux asymptotic expansion at `0⁺` with zero-or-nonzero leading term.
* `(S8a)` `dimLT_image`: definable maps do not increase dimension.
* `(S8c)` `analytic_outside_dimLT`: real-analyticity outside a lower-dimensional definable locus.

Every derived theorem in this module explicitly takes `(hF : RealDefinableFacts)` as a hypothesis
and does not claim unconditional cell decomposition or Tarski–Seidenberg quantifier elimination.

## Main definitions

* `Cslib.RealDefinableFacts`: hypothesis structure packaging `(S2)–(S8)`.

## Main results (all conditional on `RealDefinableFacts`)

* `Cslib.RealDefinableFacts.dimLT_union`, `dimLT_biUnion`, `dimLT_iUnion`,
  `exists_ball_subset_of_biUnion_cover`: finite unions preserve `DimLT`, derived from
  `dimLT_closure`.
* `Cslib.RealDefinableFacts.dimGE_image_of_injOn`: injective definable maps preserve dimension
  `(S8b)`, derived from `dimLT_image`.
* `Cslib.RealDefinableFacts.finite_of_interior_eq_empty_1d`, `finite_of_dimLT_one`,
  `exists_Ioo_subset_or_disjoint`: 1D finiteness and initial-interval dichotomy from `ominimal`.
* `Cslib.RealDefinableFacts.monotone_right_at`, `exists_tendsto_nhdsWithin_Ioi_of_bdd`,
  `exists_tendsto_nhdsWithin_Ioi_at_of_bdd`: 1D right-hand limit existence from `monotone_1d`.
* `Cslib.RealDefinableFacts.exists_open_dense_analytic`, `exists_ball_analyticOnNhd`,
  `exists_ball_contDiffOn`, `exists_ball_continuousOn`, `exists_ball_pos_lower_bound`,
  `exists_ball_analyticOnNhd_fun`: open-ball analyticity, smoothness, and positive lower bounds.
* `Cslib.RealDefinableFacts.exists_ball_finite_fiber_analytic_graphs`: local finite-fiber
  decomposition into ordered real-analytic sheets over an open ball.
* `Cslib.RealDefinableFacts.definable_choice_option`, `fiber_dim_option_ge`: scalar/`Option`
  specializations.

## References

* [J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998]
* [M. Coste, *An Introduction to Semialgebraic Geometry*][Coste2002]
-/

public section

namespace Cslib

open Filter Topology

/-- Hypothesis bundle packaging the classical theorems `(S2)–(S8)` of semialgebraic / first-order
real-definable geometry ([BochnakCosteRoy1998], Chapters 2, 8, 9; [Coste2002], Chapters 2–3).

All fields are stated to remain mathematically valid on degenerate cases (`α = PEmpty`, `Fin 0`,
`A = ∅`, `O = ∅`, `d = 0`, `a ≡ 0`). Property `(S1)`, full-dimension interior equivalence,
definability of fiber-dimension loci, and definability of critical-value sets are proved
unconditionally in `RealDefinable.lean` and `RealDefinableDim.lean`. -/
structure RealDefinableFacts : Prop where
  /-- **(S2) Definable choice** ([BochnakCosteRoy1998], Prop. 2.9.10; [Coste2002], Thm. 3.13):
  every real-definable relation `E ⊆ (α ⊕ β → ℝ)` admits a globally real-definable section. -/
  definable_choice :
    ∀ {α β : Type} [Finite α] [Finite β] {E : Set (α ⊕ β → ℝ)},
      IsRealDefinable E →
      ∃ s : (α → ℝ) → (β → ℝ), IsRealDefinableFunOn Set.univ s ∧
        ∀ x, (∃ y, Sum.elim x y ∈ E) → Sum.elim x (s x) ∈ E
  /-- **(S3a) O-minimality in dimension 1** ([BochnakCosteRoy1998], Prop. 2.1.7; [Coste2002],
  Prop. 2.6): every real-definable subset of `ℝ` is a finite union of points and open intervals. -/
  ominimal :
    ∀ {S : Set ℝ}, IsRealDefinable {x : Unit → ℝ | x () ∈ S} →
      ∃ (P : Finset ℝ) (I : Finset (Set ℝ)),
        (∀ J ∈ I, IsOpen J ∧ Set.OrdConnected J) ∧
        S = (P : Set ℝ) ∪ ⋃ J ∈ I, J
  /-- **(S3b) 1D monotonicity** ([Coste2002], Thm. 3.19): any real-definable function on `(0, δ)`
  restricts to some `(0, δ')` where it is continuous and constant, strictly increasing, or
  strictly decreasing. -/
  monotone_1d :
    ∀ {g : ℝ → ℝ} {δ : ℝ}, 0 < δ →
      IsRealDefinableOn {x : Unit → ℝ | 0 < x () ∧ x () < δ} (fun x => g (x ())) →
      ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ContinuousOn g (Set.Ioo 0 δ') ∧
        ((∃ c : ℝ, ∀ t ∈ Set.Ioo 0 δ', g t = c) ∨
          StrictMonoOn g (Set.Ioo 0 δ') ∨
          StrictAntiOn g (Set.Ioo 0 δ'))
  /-- **(S4a) Dimension of closure** ([BochnakCosteRoy1998], Prop. 2.8.2; [Coste2002],
  Prop. 3.16): closure preserves `DimLT _ d` for real-definable sets. -/
  dimLT_closure :
    ∀ {α : Type} [Finite α] {A : Set (α → ℝ)} {d : ℕ},
      IsRealDefinable A → DimLT A d → DimLT (closure A) d
  /-- **(S4b) Dimension drop on boundary** ([BochnakCosteRoy1998], Prop. 2.8.13; [Coste2002],
  Prop. 3.16): `closure A \ A` has strictly smaller dimension than `A`. -/
  dimLT_closure_diff :
    ∀ {α : Type} [Finite α] {A : Set (α → ℝ)} {d : ℕ},
      IsRealDefinable A → DimLT A (d + 1) → DimLT (closure A \ A) d
  /-- **(S4c, lower bound) Fiber-dimension additivity** ([BochnakCosteRoy1998], Thm. 2.8.8;
  [Coste2002], Thm. 3.18). -/
  fiber_dim_ge :
    ∀ {α β : Type} [Finite α] [Finite β] {E : Set (α ⊕ β → ℝ)} {d e : ℕ},
      IsRealDefinable E →
      DimGE {x : α → ℝ | DimGE {y : β → ℝ | Sum.elim x y ∈ E} e} d →
      DimGE E (d + e)
  /-- **(S4c, upper bound) Fiber-dimension additivity** ([BochnakCosteRoy1998], Thm. 2.8.8;
  [Coste2002], Thm. 3.18). -/
  fiber_dim_le :
    ∀ {α β : Type} [Finite α] [Finite β] {E : Set (α ⊕ β → ℝ)} {d : ℕ},
      IsRealDefinable E → DimGE E d →
      ∃ e : ℕ, e ≤ d ∧ DimGE {x : α → ℝ | DimGE {y : β → ℝ | Sum.elim x y ∈ E} e} (d - e)
  /-- **(S5) Finite-fiber cell decomposition** ([BochnakCosteRoy1998], §2.3; [Coste2002],
  Thm. 2.13): over some open ball inside `V`, a real-definable set with finite nonempty 1D fibers
  is the union of graphs of ordered continuous real-definable functions. -/
  finite_fiber_graphs :
    ∀ {α : Type} [Fintype α] {E : Set (Option α → ℝ)} {V : Set (α → ℝ)},
      IsRealDefinable E → IsOpen V → V.Nonempty →
      (∀ x ∈ V, {y : ℝ | Option.elim' y x ∈ E}.Nonempty ∧
        {y : ℝ | Option.elim' y x ∈ E}.Finite) →
      ∃ (x₀ : α → ℝ) (r : ℝ) (q : ℕ) (lam : Fin q → (α → ℝ) → ℝ),
        0 < r ∧ Metric.ball x₀ r ⊆ V ∧ 0 < q ∧
        (∀ j, IsRealDefinableOn (Metric.ball x₀ r) (lam j)) ∧
        (∀ j, ContinuousOn (lam j) (Metric.ball x₀ r)) ∧
        (∀ j₁ j₂ : Fin q, j₁ < j₂ → ∀ x ∈ Metric.ball x₀ r, lam j₁ x < lam j₂ x) ∧
        (∀ x ∈ Metric.ball x₀ r, ∀ y : ℝ, Option.elim' y x ∈ E ↔ ∃ j : Fin q, y = lam j x)
  /-- **(S6) Semialgebraic / classical Sard theorem (empty interior only)**
  ([BochnakCosteRoy1998], Thm. 9.6.2): critical values of a `C¹` real-definable map
  `Φ : O → (α → ℝ)` have dimension strictly less than `Fintype.card α`. -/
  sard :
    ∀ {α : Type} [Fintype α] {O : Set (α → ℝ)} {Φ : (α → ℝ) → (α → ℝ)},
      IsOpen O → IsRealDefinableFunOn O Φ → ContDiffOn ℝ 1 Φ O →
      DimLT {y : α → ℝ | ∃ x ∈ O, Φ x = y ∧ ¬ Function.Surjective (fderiv ℝ Φ x)}
        (Fintype.card α)
  /-- **(S7) Puiseux asymptotic expansion** ([BochnakCosteRoy1998], Thm. 2.5.5; [Coste2002]):
  every real-definable function on `(0, δ)` has a Puiseux expansion at `0⁺`, either vanishing near
  `0⁺` or having nonzero leading coefficient `c 0 ≠ 0`. -/
  puiseux :
    ∀ {a : ℝ → ℝ} {δ : ℝ}, 0 < δ →
      IsRealDefinableOn {x : Unit → ℝ | 0 < x () ∧ x () < δ} (fun x => a (x ())) →
      ∃ (M : ℕ) (j₀ : ℤ) (c : ℕ → ℝ), 0 < M ∧
        ((∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Ioo 0 η, a t = 0) ∨ c 0 ≠ 0) ∧
        ∀ J : ℕ, ∃ (C η : ℝ), 0 < η ∧
          ∀ s : ℝ, 0 < s → s < η →
            |a (s ^ M) - ∑ i ∈ Finset.range J, c i * s ^ (j₀ + (i : ℤ))| ≤
              C * s ^ (j₀ + (J : ℤ))
  /-- **(S8a) Real-definable maps do not increase dimension** ([BochnakCosteRoy1998], Thm. 2.8.8;
  [Coste2002], Thm. 3.18). -/
  dimLT_image :
    ∀ {α β : Type} [Finite α] [Finite β] {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} {d : ℕ},
      IsRealDefinableFunOn D g → DimLT D d → DimLT (g '' D) d
  /-- **(S8c) Generic real-analyticity (Nash locus)** ([BochnakCosteRoy1998], §2.9 & §8.1;
  [Coste2002], §3): every real-definable scalar function on an open `O ⊆ (α → ℝ)` is
  real-analytic outside a real-definable set `Z ⊆ O` of dimension `< Fintype.card α`. -/
  analytic_outside_dimLT :
    ∀ {α : Type} [Fintype α] {O : Set (α → ℝ)} {g : (α → ℝ) → ℝ},
      IsOpen O → IsRealDefinableOn O g →
      ∃ Z : Set (α → ℝ), Z ⊆ O ∧ IsRealDefinable Z ∧ DimLT Z (Fintype.card α) ∧
        AnalyticOnNhd ℝ g (O \ Z)

namespace RealDefinableFacts

/-! ### Scalar definable choice and `Option` fiber dimension -/

/-- Conditional on `RealDefinableFacts`: scalar definable choice on `E ⊆ (Option α → ℝ)`. -/
theorem definable_choice_option (hF : RealDefinableFacts) {α : Type} [Finite α]
    {E : Set (Option α → ℝ)} (hE : IsRealDefinable E) :
    ∃ s : (α → ℝ) → ℝ, IsRealDefinableOn Set.univ s ∧
      ∀ x, (∃ y : ℝ, Option.elim' y x ∈ E) → Option.elim' (s x) x ∈ E := by
  let e : Option α → α ⊕ Unit := Option.elim' (Sum.inr ()) Sum.inl
  have hE' : IsRealDefinable ((fun z : α ⊕ Unit → ℝ => z ∘ e) ⁻¹' E) := hE.preimage_comp e
  obtain ⟨s', hs', hsec⟩ := hF.definable_choice hE'
  refine ⟨fun x => s' x (), isRealDefinableOn_iff_funOn.mpr ?_, fun x ⟨y, hy⟩ => ?_⟩
  · refine hs'.congr fun x _ => ?_
    funext u
    cases u
    rfl
  · have hmem : ∃ u : Unit → ℝ, Sum.elim x u ∘ e ∈ E := by
      refine ⟨fun _ => y, ?_⟩
      have hcomp : Sum.elim x (fun _ : Unit => y) ∘ e = Option.elim' y x := by
        funext o; cases o <;> rfl
      rw [hcomp]
      exact hy
    have hres := hsec x hmem
    have hcomp : Sum.elim x (s' x) ∘ e = Option.elim' (s' x ()) x := by
      funext o; cases o <;> rfl
    simpa only [Set.mem_preimage, hcomp] using hres

/-- Conditional on `RealDefinableFacts`: `Option α` specialization of `fiber_dim_ge`. -/
theorem fiber_dim_option_ge (hF : RealDefinableFacts) {α : Type} [Finite α]
    {E : Set (Option α → ℝ)} {d e : ℕ} (hE : IsRealDefinable E)
    (hdim : DimGE {x : α → ℝ | DimGE {y : Unit → ℝ | Option.elim' (y ()) x ∈ E} e} d) :
    DimGE E (d + e) := by
  let eqv : Option α ≃ α ⊕ Unit :=
    { toFun := Option.elim' (Sum.inr ()) Sum.inl
      invFun := Sum.elim some (fun _ => none)
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by cases s with | inl a => rfl | inr u => cases u; rfl }
  have hE' : IsRealDefinable ((fun z : α ⊕ Unit → ℝ => z ∘ eqv) ⁻¹' E) := hE.preimage_comp eqv
  have hdim' : DimGE {x : α → ℝ |
      DimGE {y : Unit → ℝ | Sum.elim x y ∈ (fun z : α ⊕ Unit → ℝ => z ∘ eqv) ⁻¹' E} e} d := by
    refine hdim.mono fun x hx => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hx ⊢
    refine hx.mono fun y hy => ?_
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hcomp : Sum.elim x y ∘ eqv = Option.elim' (y ()) x := by
      funext o; cases o <;> rfl
    rwa [hcomp]
  exact (dimGE_comp_equiv_iff eqv).mp (hF.fiber_dim_ge hE' hdim')

/-! ### 1D finiteness, initial-interval dichotomy, and right-hand limits -/

/-- Conditional on `RealDefinableFacts`: a 1D real-definable subset of `ℝ` with empty interior is
finite. -/
theorem finite_of_interior_eq_empty_1d (hF : RealDefinableFacts) {S : Set ℝ}
    (hS : IsRealDefinable {x : Unit → ℝ | x () ∈ S}) (hint : interior S = ∅) :
    S.Finite := by
  obtain ⟨P, I, hI, hEq⟩ := hF.ominimal hS
  have hJempty : ∀ J ∈ I, J = ∅ := fun J hJ => by
    have hsub : J ⊆ S := fun x hx => by
      rw [hEq]
      exact Or.inr (Set.mem_biUnion hJ hx)
    have hsubInt : J ⊆ interior S := interior_maximal hsub (hI J hJ).1
    rw [hint] at hsubInt
    exact Set.subset_empty_iff.mp hsubInt
  have hSeq : S = (P : Set ℝ) := by
    rw [hEq]
    ext t
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (ht | ⟨J, hJ, htJ⟩)
      · exact ht
      · rw [hJempty J hJ] at htJ
        exact htJ.elim
    · exact Or.inl
  rw [hSeq]
  exact P.finite_toSet

/-- Conditional on `RealDefinableFacts`: every real-definable `A ⊆ (α → ℝ)` with `DimLT A 1` is
finite. -/
theorem finite_of_dimLT_one (hF : RealDefinableFacts) {α : Type} [Finite α]
    {A : Set (α → ℝ)} (hA : IsRealDefinable A) (hdim : DimLT A 1) :
    A.Finite := by
  have := Fintype.ofFinite α
  have hcoord (i : α) : ((fun x : α → ℝ => x i) '' A).Finite := by
    let proj : Set (Unit → ℝ) := (fun x : α → ℝ => x ∘ fun (_ : Unit) => i) '' A
    have hproj_def : IsRealDefinable proj := hA.image_comp (fun _ : Unit => i)
    have hproj_dim : DimLT proj 1 :=
      hdim.image_comp_of_injective (fun _ : Unit => i) (fun u v _ => Subsingleton.elim u v)
    have hproj_eq : proj = {y : Unit → ℝ | y () ∈ (fun x : α → ℝ => x i) '' A} := by
      ext y
      simp only [proj, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hxA, rfl⟩
        exact ⟨x, hxA, rfl⟩
      · rintro ⟨x, hxA, hxi⟩
        exact ⟨x, hxA, funext fun u => by cases u; exact hxi⟩
    rw [hproj_eq] at hproj_def hproj_dim
    exact hF.finite_of_interior_eq_empty_1d hproj_def (dimLT_unit_one_iff.mp hproj_dim)
  have hpi : (Set.univ.pi fun i : α => (fun x : α → ℝ => x i) '' A).Finite :=
    Set.Finite.pi hcoord
  refine hpi.subset fun x hxA i _ => ⟨x, hxA, rfl⟩

/-- Conditional on `RealDefinableFacts`: for any 1D real-definable `S : Set ℝ` and any `a : ℝ`,
either `S` contains a right neighborhood `(a, a + e)` or `S` is disjoint from some `(a, a + e)`. -/
theorem exists_Ioo_subset_or_disjoint (hF : RealDefinableFacts) {S : Set ℝ}
    (hS : IsRealDefinable {x : Unit → ℝ | x () ∈ S}) (a : ℝ) :
    (∃ e : ℝ, 0 < e ∧ Set.Ioo a (a + e) ⊆ S) ∨
      (∃ e : ℝ, 0 < e ∧ Disjoint (Set.Ioo a (a + e)) S) := by
  classical
  obtain ⟨P, I, hI, hEq⟩ := hF.ominimal hS
  by_cases hhit : ∃ J ∈ I, (∃ y ∈ J, a < y) ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ J, a < x ∧ x < a + ε
  · left
    obtain ⟨J, hJI, ⟨y, hyJ, hay⟩, hnear⟩ := hhit
    refine ⟨y - a, sub_pos.mpr hay, fun z ⟨haz, hzy⟩ => ?_⟩
    have hzy' : z < y := by linarith
    obtain ⟨x, hxJ, hax, hxz⟩ := hnear (z - a) (sub_pos.mpr haz)
    have hxz' : x ≤ z := by linarith
    have hzJ : z ∈ J := (hI J hJI).2.out hxJ hyJ ⟨hxz', hzy'.le⟩
    rw [hEq]
    exact Or.inr (Set.mem_biUnion hJI hzJ)
  · right
    push Not at hhit
    have hP : ∃ eP : ℝ, 0 < eP ∧ Disjoint (Set.Ioo a (a + eP)) (P : Set ℝ) := by
      let Pgt := P.filter (fun p => a < p)
      by_cases hne : Pgt.Nonempty
      · let m := Pgt.min' hne
        have hm : m ∈ Pgt := Finset.min'_mem Pgt hne
        have hma : a < m := (Finset.mem_filter.mp hm).2
        refine ⟨m - a, sub_pos.mpr hma, Set.disjoint_left.mpr fun t ⟨hat, htm⟩ htP => ?_⟩
        have htPgt : t ∈ Pgt := Finset.mem_filter.mpr ⟨htP, hat⟩
        have hle : m ≤ t := Finset.min'_le Pgt t htPgt
        linarith
      · refine ⟨1, zero_lt_one, Set.disjoint_left.mpr fun t ⟨hat, _⟩ htP => ?_⟩
        have htPgt : t ∈ Pgt := Finset.mem_filter.mpr ⟨htP, hat⟩
        exact hne ⟨t, htPgt⟩
    have hJdisj : ∀ J ∈ I, ∃ eJ : ℝ, 0 < eJ ∧ Disjoint (Set.Ioo a (a + eJ)) J := by
      intro J hJI
      by_cases hgt : ∃ y ∈ J, a < y
      · obtain ⟨ε, hε, hno⟩ := hhit J hJI hgt
        refine ⟨ε, hε, Set.disjoint_left.mpr fun t ⟨hat, htε⟩ htJ => ?_⟩
        exact not_lt_of_ge (hno t htJ hat) htε
      · push Not at hgt
        refine ⟨1, zero_lt_one, Set.disjoint_left.mpr fun t ⟨hat, _⟩ htJ => ?_⟩
        exact not_lt_of_ge (hgt t htJ) hat
    choose eJ heJ using hJdisj
    let vals : Finset ℝ := I.attach.image (fun j => eJ j.val j.property)
    obtain ⟨eP, heP, hPdisj⟩ := hP
    let eAll : Finset ℝ := insert eP vals
    have heAll_ne : eAll.Nonempty := ⟨eP, Finset.mem_insert_self eP vals⟩
    let e := eAll.min' heAll_ne
    have he_pos : 0 < e := by
      have hm := Finset.min'_mem eAll heAll_ne
      rcases Finset.mem_insert.mp hm with hm_eq | hm'
      · change 0 < eAll.min' heAll_ne
        rw [hm_eq]
        exact heP
      · obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hm'
        change 0 < eAll.min' heAll_ne
        rw [← hj_eq]
        exact (heJ j.val j.property).1
    refine ⟨e, he_pos, ?_⟩
    rw [hEq, Set.disjoint_union_right]
    refine ⟨?_, Set.disjoint_iUnion₂_right.mpr fun J hJI => ?_⟩
    · have hle : e ≤ eP := Finset.min'_le eAll eP (Finset.mem_insert_self eP vals)
      exact hPdisj.mono_left (Set.Ioo_subset_Ioo_right (by linarith))
    · have hmem : eJ J hJI ∈ eAll :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨J, hJI⟩, Finset.mem_attach _ _, rfl⟩)
      have hle : e ≤ eJ J hJI := Finset.min'_le eAll _ hmem
      exact (heJ J hJI).2.mono_left (Set.Ioo_subset_Ioo_right (by linarith))

/-- Shift a 1D real-definable function on `(a, a + δ)` to `(0, δ)`. -/
private theorem shift_Ioo_definable {g : ℝ → ℝ} {a δ : ℝ}
    (hg : IsRealDefinableOn {x : Unit → ℝ | a < x () ∧ x () < a + δ} (fun x => g (x ()))) :
    IsRealDefinableOn {x : Unit → ℝ | 0 < x () ∧ x () < δ}
      (fun x => (fun t => g (a + t)) (x ())) := by
  let shift : (Unit → ℝ) → (Unit → ℝ) := fun x _ => a + x ()
  have hD0 : IsRealDefinable {x : Unit → ℝ | 0 < x () ∧ x () < δ} :=
    ((IsRealDefinable.setOf_pos (MvPolynomial.X ())).inter
      (IsRealDefinable.setOf_lt (MvPolynomial.X ()) (MvPolynomial.C δ))).congr fun x => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hshift : IsRealDefinableFunOn {x : Unit → ℝ | 0 < x () ∧ x () < δ} shift :=
    (IsRealDefinableFunOn.eval_mvPolynomial hD0
      (fun _ => MvPolynomial.C a + MvPolynomial.X ())).congr fun x _ => by
      funext u; cases u
      simp only [shift, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact hg.comp_fun hshift fun x ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩

/-- Conditional on `RealDefinableFacts`: shifted 1D monotonicity at any base point `a : ℝ`. -/
theorem monotone_right_at (hF : RealDefinableFacts) {g : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hg : IsRealDefinableOn {x : Unit → ℝ | a < x () ∧ x () < a + δ} (fun x => g (x ()))) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ContinuousOn g (Set.Ioo a (a + δ')) ∧
      ((∃ c : ℝ, ∀ t ∈ Set.Ioo a (a + δ'), g t = c) ∨
        StrictMonoOn g (Set.Ioo a (a + δ')) ∨
        StrictAntiOn g (Set.Ioo a (a + δ'))) := by
  obtain ⟨δ', hδ', hδle, hcont, hmono⟩ :=
    hF.monotone_1d (g := fun t => g (a + t)) hδ (shift_Ioo_definable hg)
  refine ⟨δ', hδ', hδle, ?_, ?_⟩
  · have hcont' : ContinuousOn (fun t : ℝ => g (a + (t - a))) (Set.Ioo a (a + δ')) :=
      hcont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    exact hcont'.congr fun t _ => by simp only [add_sub_cancel]
  · rcases hmono with ⟨c, hc⟩ | hinc | hdec
    · exact Or.inl ⟨c, fun t ⟨h1, h2⟩ => by
        simpa only [add_sub_cancel] using hc (t - a) ⟨by linarith, by linarith⟩⟩
    · refine Or.inr (Or.inl fun t₁ ⟨h1a, h1b⟩ t₂ ⟨h2a, h2b⟩ hlt => ?_)
      simpa only [add_sub_cancel] using
        hinc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : t₁ - a < t₂ - a)
    · refine Or.inr (Or.inr fun t₁ ⟨h1a, h1b⟩ t₂ ⟨h2a, h2b⟩ hlt => ?_)
      simpa only [add_sub_cancel] using
        hdec ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : t₁ - a < t₂ - a)

/-- Conditional on `RealDefinableFacts`: any bounded real-definable function on `(0, δ)` has a
finite right-hand limit at `0⁺`. -/
theorem exists_tendsto_nhdsWithin_Ioi_of_bdd (hF : RealDefinableFacts) {g : ℝ → ℝ} {δ M : ℝ}
    (hδ : 0 < δ)
    (hg : IsRealDefinableOn {x : Unit → ℝ | 0 < x () ∧ x () < δ} (fun x => g (x ())))
    (hbdd : ∀ t ∈ Set.Ioo 0 δ, |g t| ≤ M) :
    ∃ L : ℝ, Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  obtain ⟨δ', hδ', hδle, _, hmono⟩ := hF.monotone_1d hδ hg
  have hsub : Set.Ioo 0 δ' ⊆ Set.Ioo 0 δ := Set.Ioo_subset_Ioo_right hδle
  rcases hmono with ⟨c, hc⟩ | hinc | hdec
  · refine ⟨c, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨δ', hδ', fun t htpos htlt => ?_⟩
    rw [Set.mem_Ioi] at htpos
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos] at htlt
    rw [hc t ⟨htpos, htlt⟩, dist_self]
    exact hε
  · let S : Set ℝ := g '' Set.Ioo 0 δ'
    have hSne : S.Nonempty := ⟨g (δ' / 2), δ' / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hSbdd : BddBelow S := ⟨-M, by
      rintro _ ⟨t, ht, rfl⟩
      exact (abs_le.mp (hbdd t (hsub ht))).1⟩
    refine ⟨sInf S, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨y, ⟨t₀, ⟨ht₀0, ht₀δ⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hSne (by linarith : sInf S < sInf S + ε)
    refine ⟨t₀, ht₀0, fun t htpos htlt => ?_⟩
    rw [Set.mem_Ioi] at htpos
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos] at htlt
    have htmem : t ∈ Set.Ioo 0 δ' := ⟨htpos, lt_trans htlt ht₀δ⟩
    have hle1 : sInf S ≤ g t := csInf_le hSbdd ⟨t, htmem, rfl⟩
    have hle2 : g t < g t₀ := hinc htmem ⟨ht₀0, ht₀δ⟩ htlt
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  · let S : Set ℝ := g '' Set.Ioo 0 δ'
    have hSne : S.Nonempty := ⟨g (δ' / 2), δ' / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hSbdd : BddAbove S := ⟨M, by
      rintro _ ⟨t, ht, rfl⟩
      exact (abs_le.mp (hbdd t (hsub ht))).2⟩
    refine ⟨sSup S, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨y, ⟨t₀, ⟨ht₀0, ht₀δ⟩, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup hSne (by linarith : sSup S - ε < sSup S)
    refine ⟨t₀, ht₀0, fun t htpos htlt => ?_⟩
    rw [Set.mem_Ioi] at htpos
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos] at htlt
    have htmem : t ∈ Set.Ioo 0 δ' := ⟨htpos, lt_trans htlt ht₀δ⟩
    have hle1 : g t ≤ sSup S := le_csSup hSbdd ⟨t, htmem, rfl⟩
    have hle2 : g t₀ < g t := hdec htmem ⟨ht₀0, ht₀δ⟩ htlt
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith

/-- Conditional on `RealDefinableFacts`: any bounded real-definable function on `(a, a + δ)` has a
finite right-hand limit at `a⁺`. -/
theorem exists_tendsto_nhdsWithin_Ioi_at_of_bdd (hF : RealDefinableFacts) {g : ℝ → ℝ} {a δ M : ℝ}
    (hδ : 0 < δ)
    (hg : IsRealDefinableOn {x : Unit → ℝ | a < x () ∧ x () < a + δ} (fun x => g (x ())))
    (hbdd : ∀ t ∈ Set.Ioo a (a + δ), |g t| ≤ M) :
    ∃ L : ℝ, Filter.Tendsto g (nhdsWithin a (Set.Ioi a)) (nhds L) := by
  obtain ⟨L, hL⟩ := hF.exists_tendsto_nhdsWithin_Ioi_of_bdd (g := fun t => g (a + t)) hδ
    (shift_Ioo_definable hg) fun t ⟨h1, h2⟩ => hbdd (a + t) ⟨by linarith, by linarith⟩
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hL ⊢
  intro ε hε
  obtain ⟨η, hη, hbody⟩ := hL ε hε
  refine ⟨η, hη, fun t htgt htlt => ?_⟩
  rw [Set.mem_Ioi] at htgt
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htgt)] at htlt
  have hsub_pos : 0 < t - a := sub_pos.mpr htgt
  have hres := hbody hsub_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hsub_pos])
  simpa only [add_sub_cancel] using hres

/-! ### Finite unions and injective-image dimension laws -/

/-- Conditional on `RealDefinableFacts`: the union of a real-definable set `A` of dimension `< d`
with any set `B` of dimension `< d` has dimension `< d` (derived from `dimLT_closure` and
elementary topology). -/
theorem dimLT_union (hF : RealDefinableFacts) {α : Type} [Finite α]
    {A B : Set (α → ℝ)} {d : ℕ}
    (hAdef : IsRealDefinable A) (hA : DimLT A d) (hB : DimLT B d) :
    DimLT (A ∪ B) d := by
  rw [dimLT_iff, dimGE_iff]
  rintro ⟨σ, hσ, hne⟩
  let A' : Set (Fin d → ℝ) := (fun v : α → ℝ => v ∘ σ) '' A
  let B' : Set (Fin d → ℝ) := (fun v : α → ℝ => v ∘ σ) '' B
  have hA'def : IsRealDefinable A' := hAdef.image_comp σ
  have hA'lt : DimLT A' (Fintype.card (Fin d)) := by
    rw [Fintype.card_fin]
    exact hA.image_comp_of_injective σ hσ
  have hB'lt : DimLT B' (Fintype.card (Fin d)) := by
    rw [Fintype.card_fin]
    exact hB.image_comp_of_injective σ hσ
  have hA'cl : DimLT (closure A') (Fintype.card (Fin d)) := hF.dimLT_closure hA'def hA'lt
  have hunion : DimLT (closure A' ∪ B') (Fintype.card (Fin d)) :=
    dimLT_card_union_of_isClosed isClosed_closure hA'cl hB'lt
  have hsub : (fun v : α → ℝ => v ∘ σ) '' (A ∪ B) ⊆ closure A' ∪ B' := by
    rw [Set.image_union]
    exact Set.union_subset_union subset_closure subset_rfl
  exact dimLT_iff.mp hunion (dimGE_card_iff.mpr (hne.mono (interior_mono hsub)))

/-- Conditional on `RealDefinableFacts`: finite `Finset`-indexed unions of real-definable sets
preserve `DimLT _ d`. -/
theorem dimLT_biUnion (hF : RealDefinableFacts) {α : Type} [Finite α]
    {ι : Type*} {I : Finset ι} {s : ι → Set (α → ℝ)} {d : ℕ}
    (hdef : ∀ i ∈ I, IsRealDefinable (s i)) (hdim : ∀ i ∈ I, DimLT (s i) d) :
    DimLT (⋃ i ∈ I, s i) d := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using dimLT_empty d
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact hF.dimLT_union
      (hdef i (Finset.mem_insert_self i I))
      (hdim i (Finset.mem_insert_self i I))
      (ih (fun j hj => hdef j (Finset.mem_insert_of_mem hj))
        (fun j hj => hdim j (Finset.mem_insert_of_mem hj)))

/-- Conditional on `RealDefinableFacts`: unions over a `Finite` index type of real-definable sets
preserve `DimLT _ d`. -/
theorem dimLT_iUnion (hF : RealDefinableFacts) {α : Type} [Finite α]
    {ι : Type*} [Finite ι] {s : ι → Set (α → ℝ)} {d : ℕ}
    (hdef : ∀ i, IsRealDefinable (s i)) (hdim : ∀ i, DimLT (s i) d) :
    DimLT (⋃ i, s i) d := by
  have := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, Set.iUnion_true] using
    hF.dimLT_biUnion (I := Finset.univ) (fun i _ => hdef i) (fun i _ => hdim i)

/-- Conditional on `RealDefinableFacts`: if finitely many real-definable sets cover a nonempty open
set `U ⊆ (α → ℝ)`, then one of them contains an open ball `Metric.ball x₀ r ⊆ U` (`0 < r`). -/
theorem exists_ball_subset_of_biUnion_cover (hF : RealDefinableFacts) {α : Type} [Fintype α]
    {ι : Type*} {I : Finset ι} {s : ι → Set (α → ℝ)} {U : Set (α → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hdef : ∀ i ∈ I, IsRealDefinable (s i))
    (hcov : U ⊆ ⋃ i ∈ I, s i) :
    ∃ i ∈ I, ∃ (x₀ : α → ℝ) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ U ∧ Metric.ball x₀ r ⊆ s i := by
  obtain ⟨c, hcU⟩ := hUne
  obtain ⟨ρ, hρ, hBsub⟩ := Metric.isOpen_iff.mp hUopen c hcU
  let B := Metric.ball c ρ
  have hBdef : IsRealDefinable B := isRealDefinable_ball c ρ
  have hBdim : DimGE B (Fintype.card α) := dimGE_ball c hρ
  have hBcov : B ⊆ ⋃ i ∈ I, (B ∩ s i) := fun x hxB => by
    obtain ⟨i, hiI, hxs⟩ := Set.mem_iUnion₂.mp (hcov (hBsub hxB))
    exact Set.mem_iUnion₂.mpr ⟨i, hiI, hxB, hxs⟩
  by_contra hnone
  push Not at hnone
  have hallLT : ∀ i ∈ I, DimLT (B ∩ s i) (Fintype.card α) := fun i hiI => by
    rw [dimLT_card_iff, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x₀, hx₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have h1 : Metric.ball x₀ r ⊆ U := hball.trans (Set.inter_subset_left.trans hBsub)
    have h2 : Metric.ball x₀ r ⊆ s i := hball.trans Set.inter_subset_right
    exact hnone i hiI x₀ r hr h1 h2
  have hunionLT := hF.dimLT_biUnion (fun i hiI => hBdef.inter (hdef i hiI)) hallLT
  exact dimLT_iff.mp (hunionLT.mono hBcov) hBdim

/-- Conditional on `RealDefinableFacts`: injective real-definable maps preserve dimension
`(S8b)`, derived from `dimLT_image` and definability of the inverse graph. -/
theorem dimGE_image_of_injOn (hF : RealDefinableFacts) {α β : Type} [Finite α] [Finite β]
    {D : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)} {d : ℕ}
    (hg : IsRealDefinableFunOn D g) (hinj : Set.InjOn g D) (hdim : DimGE D d) :
    DimGE (g '' D) d := by
  obtain ⟨h, hhdef, hleft, hhspec⟩ := hg.exists_inv_of_injOn hinj
  have himg : h '' (g '' D) = D := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hhspec y hy).1
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, hleft x hx⟩
  by_contra hlt
  have hDlt : DimLT D d := himg ▸ hF.dimLT_image hhdef (dimLT_iff.mpr hlt)
  exact dimLT_iff.mp hDlt hdim

/-! ### Generic analyticity, smoothness, continuity, and finite-fiber analytic sheets -/

/-- Conditional on `RealDefinableFacts`: on any open real-definable `O ⊆ (α → ℝ)`, a
real-definable scalar function `g` is real-analytic on an open real-definable `U ⊆ O` whose
complement `O \ U` has dimension `< Fintype.card α`. -/
theorem exists_open_dense_analytic (hF : RealDefinableFacts) {α : Type} [Fintype α]
    {O : Set (α → ℝ)} {g : (α → ℝ) → ℝ}
    (hO : IsOpen O) (hg : IsRealDefinableOn O g) :
    ∃ U : Set (α → ℝ), U ⊆ O ∧ IsOpen U ∧ IsRealDefinable U ∧
      DimLT (O \ U) (Fintype.card α) ∧ AnalyticOnNhd ℝ g U := by
  obtain ⟨Z, hZO, hZdef, hZdim, hZan⟩ := hF.analytic_outside_dimLT hO hg
  let U := O \ closure Z
  refine ⟨U, Set.sdiff_subset, hO.sdiff isClosed_closure, hg.dom.diff hZdef.closure, ?_, ?_⟩
  · have hsub : O \ U ⊆ closure Z := fun x ⟨hxO, hxU⟩ => by
      by_contra hnc
      exact hxU ⟨hxO, hnc⟩
    exact (hF.dimLT_closure hZdef hZdim).mono hsub
  · exact hZan.mono fun x ⟨hxO, hnc⟩ => ⟨hxO, fun hxZ => hnc (subset_closure hxZ)⟩

/-- Extract an open ball inside `V ∩ U` whenever `V ⊆ O` is nonempty open, `U` is open, and
`O \ U` has dimension `< Fintype.card α`. -/
private theorem exists_ball_inter_of_dimLT_sdiff {α : Type} [Fintype α]
    {O V U : Set (α → ℝ)} (hVopen : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ O)
    (hUopen : IsOpen U) (hOUdim : DimLT (O \ U) (Fintype.card α)) :
    ∃ (x₀ : α → ℝ) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ V ∧ Metric.ball x₀ r ⊆ U := by
  have hne : (V ∩ U).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hVsub : V ⊆ O \ U := fun x hxV => ⟨hVO hxV, fun hxU => by
      have : x ∈ V ∩ U := ⟨hxV, hxU⟩
      rw [hempty] at this
      exact this⟩
    exact dimLT_iff.mp (hOUdim.mono hVsub) (dimGE_of_isOpen hVopen hVne)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hVopen.inter hUopen) x₀ hx₀
  exact ⟨x₀, r, hr, hball.trans Set.inter_subset_left, hball.trans Set.inter_subset_right⟩

/-- Conditional on `RealDefinableFacts`: every real-definable scalar function on an open `O` is
real-analytic on some open ball `Metric.ball x₀ r ⊆ V` inside any nonempty open `V ⊆ O`. -/
theorem exists_ball_analyticOnNhd (hF : RealDefinableFacts) {α : Type} [Fintype α]
    {O V : Set (α → ℝ)} {g : (α → ℝ) → ℝ}
    (hO : IsOpen O) (hVopen : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ O)
    (hg : IsRealDefinableOn O g) :
    ∃ (x₀ : α → ℝ) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ V ∧
      AnalyticOnNhd ℝ g (Metric.ball x₀ r) := by
  obtain ⟨U, _, hUopen, _, hOUdim, hUan⟩ := hF.exists_open_dense_analytic hO hg
  obtain ⟨x₀, r, hr, hsubV, hsubU⟩ :=
    exists_ball_inter_of_dimLT_sdiff hVopen hVne hVO hUopen hOUdim
  exact ⟨x₀, r, hr, hsubV, hUan.mono hsubU⟩

/-- Conditional on `RealDefinableFacts`: `C^∞` (`ContDiffOn ℝ ⊤`) ball extraction for a scalar
real-definable function. -/
theorem exists_ball_contDiffOn (hF : RealDefinableFacts) {α : Type} [Fintype α]
    {O V : Set (α → ℝ)} {g : (α → ℝ) → ℝ}
    (hO : IsOpen O) (hVopen : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ O)
    (hg : IsRealDefinableOn O g) :
    ∃ (x₀ : α → ℝ) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball x₀ r) := by
  obtain ⟨x₀, r, hr, hsub, han⟩ := hF.exists_ball_analyticOnNhd hO hVopen hVne hVO hg
  exact ⟨x₀, r, hr, hsub, han.contDiffOn_of_completeSpace.of_le le_top⟩

/-- Conditional on `RealDefinableFacts`: continuity ball extraction for a scalar real-definable
function. -/
theorem exists_ball_continuousOn (hF : RealDefinableFacts) {α : Type} [Fintype α]
    {O V : Set (α → ℝ)} {g : (α → ℝ) → ℝ}
    (hO : IsOpen O) (hVopen : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ O)
    (hg : IsRealDefinableOn O g) :
    ∃ (x₀ : α → ℝ) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ V ∧
      ContinuousOn g (Metric.ball x₀ r) := by
  obtain ⟨x₀, r, hr, hsub, han⟩ := hF.exists_ball_analyticOnNhd hO hVopen hVne hVO hg
  exact ⟨x₀, r, hr, hsub, han.continuousOn⟩

/-- Conditional on `RealDefinableFacts`: a strictly positive real-definable function on a nonempty
open `V ⊆ O` is bounded below by a positive constant on some open ball `Metric.ball x₀ r ⊆ V`. -/
theorem exists_ball_pos_lower_bound (hF : RealDefinableFacts) {α : Type} [Fintype α]
    {O V : Set (α → ℝ)} {g : (α → ℝ) → ℝ}
    (hO : IsOpen O) (hVopen : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ O)
    (hg : IsRealDefinableOn O g) (hpos : ∀ x ∈ V, 0 < g x) :
    ∃ (x₀ : α → ℝ) (r ε : ℝ), 0 < r ∧ 0 < ε ∧ Metric.ball x₀ r ⊆ V ∧
      ∀ x ∈ Metric.ball x₀ r, ε ≤ g x := by
  obtain ⟨x₀, r₁, hr₁, hsub₁, hcont⟩ := hF.exists_ball_continuousOn hO hVopen hVne hVO hg
  have hx₀V : x₀ ∈ V := hsub₁ (Metric.mem_ball_self hr₁)
  have hgx₀ : 0 < g x₀ := hpos x₀ hx₀V
  have hcontAt : ContinuousAt g x₀ :=
    (hcont x₀ (Metric.mem_ball_self hr₁)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  obtain ⟨r₂, hr₂, hclose⟩ := Metric.continuousAt_iff.mp hcontAt (g x₀ / 2) (half_pos hgx₀)
  refine ⟨x₀, min r₁ r₂, g x₀ / 2, lt_min hr₁ hr₂, half_pos hgx₀,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁, fun x hx => ?_⟩
  have hlt := hclose (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hlt
  linarith

/-- Conditional on `RealDefinableFacts`: vector-valued real-analytic ball extraction for
`g : (α → ℝ) → (β → ℝ)` with finite `β`. -/
theorem exists_ball_analyticOnNhd_fun (hF : RealDefinableFacts) {α β : Type}
    [Fintype α] [Fintype β] {O V : Set (α → ℝ)} {g : (α → ℝ) → (β → ℝ)}
    (hO : IsOpen O) (hVopen : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ O)
    (hg : IsRealDefinableFunOn O g) :
    ∃ (x₀ : α → ℝ) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ V ∧
      AnalyticOnNhd ℝ g (Metric.ball x₀ r) := by
  have hcoords := (IsRealDefinableFunOn.iff_forall_coord.mp hg).2
  have hU_each : ∀ b : β, ∃ U : Set (α → ℝ), U ⊆ O ∧ IsOpen U ∧ IsRealDefinable U ∧
      DimLT (O \ U) (Fintype.card α) ∧ AnalyticOnNhd ℝ (fun x => g x b) U :=
    fun b => hF.exists_open_dense_analytic hO (hcoords b)
  choose U hUO hUopen hUdef hUdim hUan using hU_each
  let Uall : Set (α → ℝ) := ⋂ b : β, U b
  have hUall_open : IsOpen Uall := isOpen_iInter_of_finite hUopen
  have hOUall_dim : DimLT (O \ Uall) (Fintype.card α) := by
    have heq : O \ Uall = ⋃ b : β, (O \ U b) := by
      ext x
      simp only [Uall, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, not_forall]
      exact ⟨fun ⟨hxO, ⟨b, hnb⟩⟩ => ⟨b, hxO, hnb⟩, fun ⟨b, hxO, hnb⟩ => ⟨hxO, b, hnb⟩⟩
    rw [heq]
    exact hF.dimLT_iUnion (fun b => hg.dom.diff (hUdef b)) hUdim
  obtain ⟨x₀, r, hr, hsubV, hsubU⟩ :=
    exists_ball_inter_of_dimLT_sdiff hVopen hVne hVO hUall_open hOUall_dim
  refine ⟨x₀, r, hr, hsubV, fun x hx => ?_⟩
  exact AnalyticAt.pi fun b => hUan b x (Set.mem_iInter.mp (hsubU hx) b)

/-- Conditional on `RealDefinableFacts`: local finite-fiber decomposition into ordered
**real-analytic** definable sheets over an open ball `Metric.ball x₀ r ⊆ V` (combining `(S5)` and
`(S8c)`). -/
theorem exists_ball_finite_fiber_analytic_graphs (hF : RealDefinableFacts) {α : Type} [Fintype α]
    {E : Set (Option α → ℝ)} {V : Set (α → ℝ)}
    (hE : IsRealDefinable E) (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hfib : ∀ x ∈ V, {y : ℝ | Option.elim' y x ∈ E}.Nonempty ∧
      {y : ℝ | Option.elim' y x ∈ E}.Finite) :
    ∃ (x₀ : α → ℝ) (r : ℝ) (q : ℕ) (lam : Fin q → (α → ℝ) → ℝ),
      0 < r ∧ Metric.ball x₀ r ⊆ V ∧ 0 < q ∧
      (∀ j, IsRealDefinableOn (Metric.ball x₀ r) (lam j)) ∧
      (∀ j, AnalyticOnNhd ℝ (lam j) (Metric.ball x₀ r)) ∧
      (∀ j₁ j₂ : Fin q, j₁ < j₂ → ∀ x ∈ Metric.ball x₀ r, lam j₁ x < lam j₂ x) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y : ℝ, Option.elim' y x ∈ E ↔ ∃ j : Fin q, y = lam j x) := by
  obtain ⟨x₁, r₁, q, lam, hr₁, hsub₁, hq, hdef, -, hord, hchar⟩ :=
    hF.finite_fiber_graphs hE hVopen hVne hfib
  have hfun : IsRealDefinableFunOn (Metric.ball x₁ r₁) (fun x (j : Fin q) => lam j x) :=
    IsRealDefinableFunOn.iff_forall_coord.mpr ⟨isRealDefinable_ball x₁ r₁, hdef⟩
  obtain ⟨x₀, r, hr, hsub, han⟩ :=
    hF.exists_ball_analyticOnNhd_fun Metric.isOpen_ball Metric.isOpen_ball
      ⟨x₁, Metric.mem_ball_self hr₁⟩ subset_rfl hfun
  refine ⟨x₀, r, q, lam, hr, hsub.trans hsub₁, hq,
    fun j => (hdef j).mono (isRealDefinable_ball x₀ r) hsub,
    fun j x hx => (analyticAt_pi_iff.mp (han x hx)) j,
    fun j₁ j₂ hlt x hx => hord j₁ j₂ hlt x (hsub hx),
    fun x hx y => hchar x (hsub hx) y⟩

end RealDefinableFacts

end Cslib
