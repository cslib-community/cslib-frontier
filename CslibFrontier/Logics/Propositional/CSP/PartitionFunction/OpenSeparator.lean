/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction.Properties
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SeparatorFactor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Open-variable separator factorization for weighted and relational CSPs

This module provides the open-variable analogue of
`Cslib.Logic.PL.CSP.partitionFunctionOn_separator`
(`CslibFrontier/Logics/Propositional/CSP/PartitionFunction/Properties.lean`):

* `Cslib.Logic.PL.CSP.openPartitionFunctionOn`: weighted partition function of `F : CSP Rel V`
  over `declared` with variables in `openVars` pinned to `α : openVars → D` and the remaining
  variables `declared \ openVars` summed out.
* `Cslib.Logic.PL.CSP.OpenSatisfiable`: relational satisfiability extending a fixed open-variable
  assignment `α : openVars → D`.
* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_separator`: when `F₁` and `F₂` share only separator
  variables `B` (with disjoint exterior open sets `X`, `Y` and disjoint closed interior sets
  `d₁`, `d₂`), the open-variable partition function of `F₁ ++ F₂` factors across `B → D` as
  `F(x, y) = ∑ s : B → D, L(x, s) * R(s, y)` over any semiring.
* `Cslib.Logic.PL.CSP.sum_openPartitionFunctionOn_separator`: closing the exterior variables
  `X` and `Y` recovers both `(F₁ ++ F₂).partitionFunctionOn wt declared` and the scalar
  `partitionFunctionOn_separator` calculation.
* `Cslib.Logic.PL.CSP.openSatisfiable_separator`: relational separator factorization
  `OpenSatisfiable (F₁ ++ F₂) (x, y) ↔ ∃ s : B → D, OpenSatisfiable F₁ (x, s) ∧ ...`,
  yielding the communication cover bound `≤ |D| ^ |B|` (`coverNumberFun_openSatisfiable_le`).
* `Cslib.Logic.PL.CSP.rank_openPartitionFunctionOn_le` and
  `Cslib.Logic.PL.CSP.hasNonnegFactorization_openPartitionFunctionOn`: ordinary matrix rank and
  nonnegative factorization bounds with inner budget `|D| ^ |B|` (`1` when `B = ∅`).

## Main definitions

* `Cslib.Logic.PL.CSP.openPartitionFunctionOn`: open-variable weighted partition function.
* `Cslib.Logic.PL.CSP.OpenSatisfiable`: open-variable relational satisfiability predicate.

## Main results

* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_separator`: open-variable separator factorization.
* `Cslib.Logic.PL.CSP.sum_openPartitionFunctionOn_separator`: closing exterior variables recovers
  `partitionFunctionOn_separator`.
* `Cslib.Logic.PL.CSP.openSatisfiable_separator`: relational open-variable separator factorization.
* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_ne_zero_iff_openSatisfiable`: `0`/`1`-weight bridge.
* `Cslib.Logic.PL.CSP.rank_openPartitionFunctionOn_le`: matrix rank bound across a CSP separator.
* `Cslib.Logic.PL.CSP.hasNonnegFactorization_openPartitionFunctionOn`: nonnegative factorization
  across a CSP separator.
* `Cslib.Logic.PL.CSP.coverNumberFun_openSatisfiable_le`: rectangle cover bound across a CSP
  separator.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel V D R : Type*}

/-- Open-variable weighted partition function of `F` over `declared`, pinning `openVars` to
`α : openVars → D` and summing over `declared \ openVars`. -/
@[expose] def openPartitionFunctionOn [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) : R :=
  (F.restrictOn openVars
      fun v => if h : v ∈ openVars then α ⟨v, h⟩ else default).partitionFunctionOn
    (pinnedWeight wt) (declared \ openVars)

/-- Open-variable relational satisfiability of `F` over `declared`, extending a fixed assignment
`α : openVars → D` on `openVars` (and `default` outside `declared`). -/
@[expose] def OpenSatisfiable [DecidableEq V] [Inhabited D]
    (sem : Rel → List D → Prop) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) : Prop :=
  ∃ τ : (declared \ openVars : Finset V) → D,
    ∀ c ∈ F, sem c.rel (c.scope.map fun v =>
      if h : v ∈ openVars then α ⟨v, h⟩
      else if h' : v ∈ declared \ openVars then τ ⟨v, h'⟩
      else default)

/-- Unfold `openPartitionFunctionOn` as a direct sum over assignments to `declared \ openVars`. -/
theorem openPartitionFunctionOn_eq_sum [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) :
    F.openPartitionFunctionOn wt declared openVars α =
      ∑ τ : (declared \ openVars : Finset V) → D,
        F.weight wt fun v =>
          if h : v ∈ openVars then α ⟨v, h⟩
          else if h' : v ∈ declared \ openVars then τ ⟨v, h'⟩
          else default := by
  unfold openPartitionFunctionOn partitionFunctionOn
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [weight_restrictOn]
  exact weight_congr fun v _ => by by_cases hv : v ∈ openVars <;> simp [hv]

private lemma openPartitionFunctionOn_restrictOn_aux [Semiring R] [DecidableEq V] [Fintype D]
    [Inhabited D] (wt : Rel → List D → R) {F : CSP Rel V} {S X B d : Finset V}
    (hXS : X ⊆ S) (hB : Disjoint B S) (hd : Disjoint (S ∪ B) d)
    (hF : F.vars.toFinset ⊆ X ∪ B ∪ d) (α : V → D) (x : X → D)
    (hα : ∀ (v : V) (hv : v ∈ X), α v = x ⟨v, hv⟩) (s : B → D) :
    ((F.restrictOn S α).restrictOn B
        fun v => if h : v ∈ B then s ⟨v, h⟩ else default).partitionFunctionOn
      (pinnedWeight (pinnedWeight wt)) d =
      F.openPartitionFunctionOn wt (X ∪ B ∪ d) (X ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) (hB.symm.mono_left hXS) (x, s)) := by
  have hXBd : Disjoint (X ∪ B) d :=
    hd.mono_left (Finset.union_subset_union_left hXS)
  have hsdiff : (X ∪ B ∪ d) \ (X ∪ B) = d := Finset.union_sdiff_cancel_left hXBd
  rw [openPartitionFunctionOn, hsdiff]
  unfold partitionFunctionOn
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [weight_restrictOn, weight_restrictOn, weight_restrictOn]
  refine weight_congr fun v hv => ?_
  have hvmem := hF (List.mem_toFinset.mpr hv)
  by_cases hvB : v ∈ B
  · have hvS : v ∉ S := Finset.disjoint_left.mp hB hvB
    have hvXB : v ∈ X ∪ B := Finset.mem_union_right X hvB
    simp [hvB, hvS, hvXB, Equiv.piFinsetUnion_right]
  · by_cases hvX : v ∈ X
    · have hvS : v ∈ S := hXS hvX
      have hvXB : v ∈ X ∪ B := Finset.mem_union_left B hvX
      simp [hvS, hvXB, Equiv.piFinsetUnion_left, hvX, hα v hvX]
    · have hvd : v ∈ d := by
        simp only [Finset.mem_union] at hvmem
        tauto
      have hvS : v ∉ S := fun h =>
        Finset.disjoint_left.mp (hd.mono_left Finset.subset_union_left) h hvd
      have hvXB : v ∉ X ∪ B := by simp [hvX, hvB]
      simp [hvB, hvS, hvXB, hvd]

/-- **Open-variable separator factorization for CSPs.** Let `X, Y` be disjoint open variable sets,
`B ⊆ declared \ (X ∪ Y)` be a separator, and `d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B` be a disjoint
split of the remaining closed variables with `F₁.vars ⊆ X ∪ B ∪ d₁` and `F₂.vars ⊆ Y ∪ B ∪ d₂`.
Keeping `x : X → D` and `y : Y → D` free, the open-variable partition function of `F₁ ++ F₂`
factors across `B → D` over any semiring. -/
theorem openPartitionFunctionOn_separator [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂)
    (x : X → D) (y : Y → D) :
    let hXB : Disjoint X B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
    let hYB : Disjoint Y B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
    openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
        (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) =
      ∑ s : B → D,
        openPartitionFunctionOn wt F₁ (X ∪ B ∪ d₁) (X ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) *
        openPartitionFunctionOn wt F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)) := by
  intro hXB hYB
  have hBdisj : Disjoint B (X ∪ Y) := (Finset.disjoint_sdiff.mono_right hB).symm
  have hd₁ : Disjoint (X ∪ Y ∪ B) d₁ := Finset.disjoint_left.mpr fun v hv hvd₁ => by
    have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_left d₂ hvd₁
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
    tauto
  have hd₂ : Disjoint (X ∪ Y ∪ B) d₂ := Finset.disjoint_left.mpr fun v hv hvd₂ => by
    have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_right d₁ hvd₂
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
    tauto
  rw [openPartitionFunctionOn, restrictOn_append]
  rw [partitionFunctionOn_separator (pinnedWeight wt) hB hpart hdisj
    (by
      rw [vars_restrictOn]
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv
      have hvm := h₁ hv.1.1
      simp only [Finset.mem_union] at hvm
      tauto)
    (by
      rw [vars_restrictOn]
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv
      have hvm := h₂ hv.1.1
      simp only [Finset.mem_union] at hvm
      tauto)]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  have hleft := openPartitionFunctionOn_restrictOn_aux wt Finset.subset_union_left hBdisj hd₁ h₁
    (fun v => if h : v ∈ X ∪ Y then Equiv.piFinsetUnion (fun _ => D) hXY (x, y) ⟨v, h⟩ else default)
    x (fun v hv => by simp [Finset.mem_union_left Y hv, Equiv.piFinsetUnion_left, hv]) s
  have hright := openPartitionFunctionOn_restrictOn_aux wt Finset.subset_union_right hBdisj hd₂ h₂
    (fun v => if h : v ∈ X ∪ Y then Equiv.piFinsetUnion (fun _ => D) hXY (x, y) ⟨v, h⟩ else default)
    y (fun v hv => by simp [Finset.mem_union_right X hv, Equiv.piFinsetUnion_right, hv]) s
  rw [hleft, hright]

private lemma sum_openPartitionFunctionOn_left [Semiring R] [DecidableEq V] [Fintype D]
    [Inhabited D] (wt : Rel → List D → R) (F : CSP Rel V) {X B d : Finset V}
    (hXB : Disjoint X B) (hXd : Disjoint X d) (hBd : Disjoint B d) (s : B → D) :
    (∑ x : X → D,
        F.openPartitionFunctionOn wt (X ∪ B ∪ d) (X ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hXB (x, s))) =
      (F.restrictOn B fun v => if h : v ∈ B then s ⟨v, h⟩ else default).partitionFunctionOn
        (pinnedWeight wt) (X ∪ d) := by
  have hXBd : Disjoint (X ∪ B) d := Finset.disjoint_union_left.mpr ⟨hXd, hBd⟩
  have hsdiff : (X ∪ B ∪ d) \ (X ∪ B) = d := Finset.union_sdiff_cancel_left hXBd
  simp_rw [openPartitionFunctionOn, hsdiff]
  unfold partitionFunctionOn
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.piFinsetUnion (fun _ => D) hXd)
  rintro ⟨x, τ⟩
  rw [weight_restrictOn, weight_restrictOn]
  refine weight_congr fun v _ => ?_
  by_cases hvB : v ∈ B
  · have hvXB : v ∈ X ∪ B := Finset.mem_union_right X hvB
    simp [hvB, hvXB, Equiv.piFinsetUnion_right]
  · by_cases hvX : v ∈ X
    · have hvXB : v ∈ X ∪ B := Finset.mem_union_left B hvX
      have hvXd : v ∈ X ∪ d := Finset.mem_union_left d hvX
      simp [hvB, hvX, hvXB, hvXd, Equiv.piFinsetUnion_left]
    · by_cases hvd : v ∈ d
      · have hvXB : v ∉ X ∪ B := by simp [hvX, hvB]
        have hvXd : v ∈ X ∪ d := Finset.mem_union_right X hvd
        simp [hvB, hvd, hvXB, hvXd, Equiv.piFinsetUnion_right]
      · have hvXB : v ∉ X ∪ B := by simp [hvX, hvB]
        have hvXd : v ∉ X ∪ d := by simp [hvX, hvd]
        simp [hvB, hvXB, hvXd, hvd]

/-- **Closing exterior variables recovers `partitionFunctionOn_separator`.** Summing the
open-variable factorization over `x : X → D` and `y : Y → D` yields both
`partitionFunctionOn wt (F₁ ++ F₂) declared` and the exact scalar separator sum of
`partitionFunctionOn_separator` on `X ∪ d₁` and `Y ∪ d₂`. -/
theorem sum_openPartitionFunctionOn_separator [Semiring R] [DecidableEq V] [Fintype D]
    [Inhabited D] (wt : Rel → List D → R) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hopen : X ∪ Y ⊆ declared) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    (F₁ ++ F₂).partitionFunctionOn wt declared =
      ∑ x : X → D, ∑ y : Y → D,
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) ∧
    (∑ x : X → D, ∑ y : Y → D,
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))) =
      ∑ s : B → D,
        let ext : V → D := fun v => if h : v ∈ B then s ⟨v, h⟩ else default
        (F₁.restrictOn B ext).partitionFunctionOn (pinnedWeight wt) (X ∪ d₁) *
          (F₂.restrictOn B ext).partitionFunctionOn (pinnedWeight wt) (Y ∪ d₂) := by
  have hclose : (F₁ ++ F₂).partitionFunctionOn wt declared =
      ∑ x : X → D, ∑ y : Y → D,
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) := by
    rw [partitionFunctionOn_eq_sum_restrictOn wt (F₁ ++ F₂) hopen,
      ← (Equiv.piFinsetUnion (fun _ => D) hXY).sum_comp, Fintype.sum_prod_type]
    rfl
  refine ⟨hclose, ?_⟩
  have hXB : Disjoint X B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
  have hYB : Disjoint Y B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
  have hd₁ : Disjoint (X ∪ Y ∪ B) d₁ := Finset.disjoint_left.mpr fun v hv hvd₁ => by
    have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_left d₂ hvd₁
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
    tauto
  have hd₂ : Disjoint (X ∪ Y ∪ B) d₂ := Finset.disjoint_left.mpr fun v hv hvd₂ => by
    have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_right d₁ hvd₂
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
    tauto
  simp_rw [openPartitionFunctionOn_separator wt hXY hB hpart hdisj h₁ h₂]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul_sum,
    sum_openPartitionFunctionOn_left wt F₁ hXB
      (hd₁.mono_left (Finset.subset_union_left.trans Finset.subset_union_left))
      (hd₁.mono_left Finset.subset_union_right) s,
    sum_openPartitionFunctionOn_left wt F₂ hYB
      (hd₂.mono_left (Finset.subset_union_right.trans Finset.subset_union_left))
      (hd₂.mono_left Finset.subset_union_right) s]

private lemma assign_agree_side [DecidableEq V] [Inhabited D] {X Y B d₁ d₂ declared : Finset V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B)
    (hXB : Disjoint X B) (hs₁ : (X ∪ B ∪ d₁) \ (X ∪ B) = d₁)
    (x : X → D) (y : Y → D) (h : (i : ↥(B ∪ (d₁ ∪ d₂))) → D)
    {v : V} (hv : v ∈ X ∪ B ∪ d₁) :
    (if h₁ : v ∈ X ∪ Y then Equiv.piFinsetUnion (fun _ => D) hXY (x, y) ⟨v, h₁⟩
      else if h₂ : v ∈ declared \ (X ∪ Y) then
        h ⟨v, by rwa [hpart, Finset.union_sdiff_of_subset hB]⟩
      else default) =
    (if h₁ : v ∈ X ∪ B then
        Equiv.piFinsetUnion (fun _ => D) hXB
          (x, fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩) ⟨v, h₁⟩
      else if h₂ : v ∈ (X ∪ B ∪ d₁) \ (X ∪ B) then
        h ⟨v, Finset.mem_union_right _ (Finset.mem_union_left _ (hs₁ ▸ h₂))⟩
      else default) := by
  have hBdisj : Disjoint B (X ∪ Y) := (Finset.disjoint_sdiff.mono_right hB).symm
  by_cases hvX : v ∈ X
  · have hvXY : v ∈ X ∪ Y := Finset.mem_union_left Y hvX
    have hvXB : v ∈ X ∪ B := Finset.mem_union_left B hvX
    simp [hvX, hvXY, hvXB, Equiv.piFinsetUnion_left]
  · by_cases hvB : v ∈ B
    · have hvXY : v ∉ X ∪ Y := Finset.disjoint_left.mp hBdisj hvB
      have hvXB : v ∈ X ∪ B := Finset.mem_union_right X hvB
      have hvs : v ∈ declared \ (X ∪ Y) := hB hvB
      simp [hvB, hvXY, hvXB, hvs, Equiv.piFinsetUnion_right]
    · have hvd : v ∈ d₁ := by
        simp only [Finset.mem_union] at hv
        tauto
      have hvs : v ∈ declared \ (X ∪ Y) :=
        Finset.sdiff_subset (hpart ▸ Finset.mem_union_left d₂ hvd)
      have hvXY : v ∉ X ∪ Y := (Finset.mem_sdiff.mp hvs).2
      have hvXB : v ∉ X ∪ B := by simp [hvX, hvB]
      simp [hvXY, hvXB, hvs, hvd]

private lemma assign_agree_right [DecidableEq V] [Inhabited D] {X Y B d₁ d₂ declared : Finset V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B)
    (hYB : Disjoint Y B) (hs₂ : (Y ∪ B ∪ d₂) \ (Y ∪ B) = d₂)
    (x : X → D) (y : Y → D) (h : (i : ↥(B ∪ (d₁ ∪ d₂))) → D)
    {v : V} (hv : v ∈ Y ∪ B ∪ d₂) :
    (if h₁ : v ∈ X ∪ Y then Equiv.piFinsetUnion (fun _ => D) hXY (x, y) ⟨v, h₁⟩
      else if h₂ : v ∈ declared \ (X ∪ Y) then
        h ⟨v, by rwa [hpart, Finset.union_sdiff_of_subset hB]⟩
      else default) =
    (if h₁ : v ∈ Y ∪ B then
        Equiv.piFinsetUnion (fun _ => D) hYB
          (y, fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩) ⟨v, h₁⟩
      else if h₂ : v ∈ (Y ∪ B ∪ d₂) \ (Y ∪ B) then
        h ⟨v, Finset.mem_union_right _ (Finset.mem_union_right _ (hs₂ ▸ h₂))⟩
      else default) := by
  have hBdisj : Disjoint B (X ∪ Y) := (Finset.disjoint_sdiff.mono_right hB).symm
  by_cases hvY : v ∈ Y
  · have hvXY : v ∈ X ∪ Y := Finset.mem_union_right X hvY
    have hvYB : v ∈ Y ∪ B := Finset.mem_union_left B hvY
    simp [hvY, hvXY, hvYB, Equiv.piFinsetUnion_left, Equiv.piFinsetUnion_right]
  · by_cases hvB : v ∈ B
    · have hvXY : v ∉ X ∪ Y := Finset.disjoint_left.mp hBdisj hvB
      have hvYB : v ∈ Y ∪ B := Finset.mem_union_right Y hvB
      have hvs : v ∈ declared \ (X ∪ Y) := hB hvB
      simp [hvB, hvXY, hvYB, hvs, Equiv.piFinsetUnion_right]
    · have hvd : v ∈ d₂ := by
        simp only [Finset.mem_union] at hv
        tauto
      have hvs : v ∈ declared \ (X ∪ Y) :=
        Finset.sdiff_subset (hpart ▸ Finset.mem_union_right d₁ hvd)
      have hvXY : v ∉ X ∪ Y := (Finset.mem_sdiff.mp hvs).2
      have hvYB : v ∉ Y ∪ B := by simp [hvY, hvB]
      simp [hvXY, hvYB, hvs, hvd]

/-- **Relational open-variable separator factorization for CSPs.** -/
theorem openSatisfiable_separator [DecidableEq V] [Inhabited D]
    (sem : Rel → List D → Prop) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂)
    (x : X → D) (y : Y → D) :
    let hXB : Disjoint X B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
    let hYB : Disjoint Y B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
    OpenSatisfiable sem (F₁ ++ F₂) declared (X ∪ Y)
        (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) ↔
      ∃ s : B → D,
        OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) ∧
        OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)) := by
  intro hXB hYB
  have hBI : Disjoint B (d₁ ∪ d₂) := by
    rw [hpart]
    exact disjoint_sdiff_self_right
  have hdom : B ∪ (d₁ ∪ d₂) = declared \ (X ∪ Y) := by
    rw [hpart, Finset.union_sdiff_of_subset hB]
  have hs₁ : (X ∪ B ∪ d₁) \ (X ∪ B) = d₁ := Finset.union_sdiff_cancel_left <|
    Finset.disjoint_left.mpr fun v hv hvd₁ => by
      have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_left d₂ hvd₁
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
      tauto
  have hs₂ : (Y ∪ B ∪ d₂) \ (Y ∪ B) = d₂ := Finset.union_sdiff_cancel_left <|
    Finset.disjoint_left.mpr fun v hv hvd₂ => by
      have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_right d₁ hvd₂
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
      tauto
  let P₁ (x : X → D) (s : B → D) (u₁ : d₁ → D) : Prop :=
    ∀ c ∈ F₁, sem c.rel (c.scope.map fun v =>
      if h₁ : v ∈ X ∪ B then Equiv.piFinsetUnion (fun _ => D) hXB (x, s) ⟨v, h₁⟩
      else if h₂ : v ∈ (X ∪ B ∪ d₁) \ (X ∪ B) then u₁ ⟨v, by simpa only [hs₁] using h₂⟩
      else default)
  let P₂ (s : B → D) (y : Y → D) (u₂ : d₂ → D) : Prop :=
    ∀ c ∈ F₂, sem c.rel (c.scope.map fun v =>
      if h₁ : v ∈ Y ∪ B then Equiv.piFinsetUnion (fun _ => D) hYB (y, s) ⟨v, h₁⟩
      else if h₂ : v ∈ (Y ∪ B ∪ d₂) \ (Y ∪ B) then u₂ ⟨v, by simpa only [hs₂] using h₂⟩
      else default)
  have heq₁ (s : B → D) : OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) ↔ ∃ u₁, P₁ x s u₁ :=
    ⟨fun ⟨τ, hτ⟩ => ⟨fun i => τ ⟨i.val, by simpa only [hs₁] using i.property⟩, hτ⟩,
      fun ⟨u₁, hu₁⟩ => ⟨fun i => u₁ ⟨i.val, by simpa only [hs₁] using i.property⟩, hu₁⟩⟩
  have heq₂ (s : B → D) : OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)) ↔ ∃ u₂, P₂ s y u₂ :=
    ⟨fun ⟨τ, hτ⟩ => ⟨fun i => τ ⟨i.val, by simpa only [hs₂] using i.property⟩, hτ⟩,
      fun ⟨u₂, hu₂⟩ => ⟨fun i => u₂ ⟨i.val, by simpa only [hs₂] using i.property⟩, hu₂⟩⟩
  simp_rw [heq₁, heq₂,
    ← Cslib.ForMathlib.Matrix.exists_separator_factor (fun _ => D) hdisj hBI P₁ P₂ x y]
  refine ⟨fun ⟨τ, hτ⟩ => ⟨fun i => τ ⟨i.val, by simpa only [hdom] using i.property⟩,
      fun c hc => ?_, fun c hc => ?_⟩,
    fun ⟨h, hl, hr⟩ => ⟨fun i => h ⟨i.val, by simpa only [hdom] using i.property⟩,
      fun c hc => ?_⟩⟩
  · have hmap := fun (v : V) (hv : v ∈ c.scope) => assign_agree_side hXY hB hpart hXB hs₁ x y
      (fun i => τ ⟨i.val, by simpa only [hdom] using i.property⟩)
      (h₁ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)))
    simpa only [List.map_congr_left hmap] using hτ c (List.mem_append_left F₂ hc)
  · have hmap := fun (v : V) (hv : v ∈ c.scope) => assign_agree_right hXY hB hpart hYB hs₂ x y
      (fun i => τ ⟨i.val, by simpa only [hdom] using i.property⟩)
      (h₂ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)))
    simpa only [List.map_congr_left hmap] using hτ c (List.mem_append_right F₁ hc)
  · rcases List.mem_append.mp hc with hc₁ | hc₂
    · have hmap := fun (v : V) (hv : v ∈ c.scope) => assign_agree_side hXY hB hpart hXB hs₁ x y h
        (h₁ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc₁, hv⟩)))
      simpa only [List.map_congr_left hmap] using hl c hc₁
    · have hmap := fun (v : V) (hv : v ∈ c.scope) => assign_agree_right hXY hB hpart hYB hs₂ x y h
        (h₂ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc₂, hv⟩)))
      simpa only [List.map_congr_left hmap] using hr c hc₂

/-- Under `0`/`1` natural weights, `openPartitionFunctionOn` is nonzero iff `OpenSatisfiable`. -/
theorem openPartitionFunctionOn_ne_zero_iff_openSatisfiable [DecidableEq V] [Fintype D]
    [Inhabited D] (sem : Rel → List D → Bool) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) :
    F.openPartitionFunctionOn (fun r w => if sem r w then (1 : ℕ) else 0) declared openVars α ≠ 0 ↔
      OpenSatisfiable (fun r w => sem r w = true) F declared openVars α := by
  rw [openPartitionFunctionOn_eq_sum]
  simp only [ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall,
    weight, List.prod_eq_zero_iff, List.mem_map, OpenSatisfiable]
  refine exists_congr fun τ => ?_
  constructor
  · intro h c hc
    by_contra hf
    exact h ⟨c, hc, by rw [ite_eq_right hf]⟩
  · rintro h ⟨c, hc, hc0⟩
    simp only [h c hc, ↓reduceIte, one_ne_zero] at hc0

/-- **Matrix rank bound for an open-variable CSP table across separator `B`.** -/
theorem rank_openPartitionFunctionOn_le [CommSemiring R] [StrongRankCondition R] [DecidableEq V]
    [Fintype D] [Inhabited D] (wt : Rel → List D → R) {X Y B d₁ d₂ declared : Finset V}
    {F₁ F₂ : CSP Rel V} (hXY : Disjoint X Y)
    (hB : B ⊆ declared \ (X ∪ Y)) (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B)
    (hdisj : Disjoint d₁ d₂) (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁)
    (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    (Matrix.of fun (x : X → D) (y : Y → D) =>
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))).rank ≤
      Fintype.card D ^ B.card := by
  have hcard : Fintype.card (B → D) = Fintype.card D ^ B.card := by simp
  rw [← hcard]
  exact Cslib.ForMathlib.Matrix.rank_le_card_of_eq_sum_mul _ _ fun x y =>
    openPartitionFunctionOn_separator wt hXY hB hpart hdisj h₁ h₂ x y

/-- **Nonnegative factorization for an open-variable CSP table with nonnegative weights.** -/
theorem hasNonnegFactorization_openPartitionFunctionOn [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [DecidableEq V] [Fintype D] [Inhabited D] (wt : Rel → List D → R)
    (hwt : ∀ r w, 0 ≤ wt r w) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    (Matrix.of fun (x : X → D) (y : Y → D) =>
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))).HasNonnegFactorization (B → D) := by
  have hXB : Disjoint X B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
  have hYB : Disjoint Y B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
  have hwt_nonneg : ∀ (F : CSP Rel V) (g : V → D), 0 ≤ F.weight wt g := fun F g => by
    induction F with
    | nil => simp [weight]
    | cons c cs ih =>
      rw [weight, List.map_cons, List.prod_cons]
      exact mul_nonneg (hwt _ _) ih
  have hnonneg : ∀ (F : CSP Rel V) (dec ov : Finset V) (α : ov → D),
      0 ≤ F.openPartitionFunctionOn wt dec ov α := fun F dec ov α => by
    rw [openPartitionFunctionOn_eq_sum]
    exact Finset.sum_nonneg fun τ _ => hwt_nonneg F _
  refine ⟨Matrix.of fun x s => openPartitionFunctionOn wt F₁ (X ∪ B ∪ d₁) (X ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)),
    Matrix.of fun s y => openPartitionFunctionOn wt F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)),
    fun x s => hnonneg _ _ _ _, fun s y => hnonneg _ _ _ _, Matrix.ext fun x y => by
      simpa only [Matrix.mul_apply, Matrix.of_apply] using
        (openPartitionFunctionOn_separator wt hXY hB hpart hdisj h₁ h₂ x y).symm⟩

open Classical in
/-- **Rectangle cover bound for relational open-variable CSP satisfiability across separator `B`.**
-/
theorem coverNumberFun_openSatisfiable_le [DecidableEq V] [Fintype D] [Inhabited D]
    (sem : Rel → List D → Prop) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    Communication.Nondeterministic.coverNumberFun true
        (fun (x : X → D) (y : Y → D) =>
          decide (OpenSatisfiable sem (F₁ ++ F₂) declared (X ∪ Y)
            (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))))
        Set.univ Set.univ ≤
      (Fintype.card D ^ B.card : ℕ) := by
  have hXB : Disjoint X B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
  have hYB : Disjoint Y B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
  have hcard : Fintype.card (B → D) = Fintype.card D ^ B.card := by simp
  rw [← hcard]
  exact Communication.Nondeterministic.coverNumberFun_le_card_of_rectangularFibers
    (S := B → D)
    (fun x y s =>
      OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) ∧
      OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)))
    (fun s => ⟨{x | OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hXB (x, s))},
      {y | OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hYB (y, s))},
      fun _ _ _ _ => Iff.rfl⟩)
    fun x _ y _ => by
      simpa only [decide_eq_true_eq] using
        openSatisfiable_separator sem hXY hB hpart hdisj h₁ h₂ x y

end Cslib.Logic.PL.CSP
