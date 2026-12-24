/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistBoxCriterion
public import CslibFrontier.Languages.Electrical.NetlistParameterBox
import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCompleteness
import CslibFrontier.Languages.Electrical.NetlistBoxCompleteness

/-!
# Which declarations have a certificate over their parameters

`Cslib.Electrical.Text.ParameterBoxCert` certifies that a circuit is stable for all admitted values
of the parameters of a tolerance declaration. This module states what such a certificate proves for
**real** parameter values, and when one exists.

A parameter `i` with the value `θ i` gives the element that it sets the value `k * θ i`, with the
coefficient `k` of the declaration (`Text.ToleranceDecl.realValue`). For a well-formed netlist, a
certificate is accepted **if and only if** (`Text.ParameterBoxCert.exists_check_iff`)

1. the range of every parameter has `lo ≤ hi`;
2. every declared branch is a resistor, capacitor or inductor whose values over the range of its
   parameter are positive; and
3. for all real parameter values in the ranges the modified nodal equations with these element
   values are stable from every differential state
   (`Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState`).

For `Text.NetlistBoxCert` the corresponding criterion (`Text.NetlistBoxCert.exists_check_iff`) asks
for stability at all values of the **elements** in their ranges, each on its own. If every parameter
sets one element, the second and the third condition are the same there. If a parameter sets
several, the third condition here is weaker.

## The argument

Every leaf is a certificate for the ranges of the elements over a part of the parameter box, so a
certificate proves stability there. Conversely, the element values that the parameters give form a
compact set, and stability is open with one radius for a compact set
(`ValueRangeCert.exists_forall_abs_sub_lt_isStableWith`). Over a small enough part of the parameter
box all element values in their ranges, independent ones included, are within this radius, so the
criterion for `ValueRangeCert` gives a certificate for the leaf. The reduction is that of the
instance at the lower ends of the ranges; it exists because this instance is stable.

## Limits

* There is no bound on the number of leaves, and none is computed.
* The third condition is about all real parameter values, not only the rational ones of an instance.
* Parameters cannot set sources or controlled sources.

## Main definitions

* `Cslib.Electrical.Text.ToleranceDecl.AdmitsReal`, `Cslib.Electrical.Text.ToleranceDecl.realValue`:
  real parameter values in the ranges, and the element values that they give.

## Main results

* `Cslib.Electrical.Text.ParameterBoxCert.exists_stable_of_check_real`: stability for all real
  parameter values, with one pair of constants.
* `Cslib.Electrical.Text.ParameterBoxCert.exists_check_iff`: the criterion.
-/

public section

open Set Cslib.LinearAlgebra
open Cslib.LinearAlgebra.BoxGain (BoxTree)
open Cslib.ForMathlib.DescriptorSystem (IsStableFromEveryState)

namespace Cslib.Electrical

namespace Netlist

/-- The equations with real values depend only on the values of the listed branches. -/
theorem mnaWithValues_congr {c : Netlist} {bs : List ℕ} {v w : ℕ → ℝ} (h : ∀ b ∈ bs, v b = w b) :
    c.mnaWithValues bs v = c.mnaWithValues bs w := by
  have hE : c.eEntryWithValues bs v = c.eEntryWithValues bs w := by
    funext r j
    simp only [eEntryWithValues]
    split_ifs with hc
    · rw [h _ hc.2.1]
    · rfl
  have hF : c.fEntryWithValues bs v = c.fEntryWithValues bs w := by
    funext r j
    simp only [fEntryWithValues]
    split_ifs with hc
    · rw [h _ hc.2.1]
    · rfl
  rw [mnaWithValues, mnaWithValues, hE, hF]

end Netlist

namespace Text

namespace ToleranceDecl

/-- The real parameter values `θ i` lie in the declared ranges. -/
@[expose] def AdmitsReal (D : ToleranceDecl) (θ : ℕ → ℝ) : Prop :=
  ∀ i < D.length, (D.lowerEnd i : ℝ) ≤ θ i ∧ θ i ≤ D.upperEnd i

/-- The value that the real parameter values `θ` give to branch `b` of `P`: the coefficient times
the value of the parameter that sets it, and `0` for a branch that no parameter sets. -/
@[expose] noncomputable def realValue (D : ToleranceDecl) (P : ParsedNetlist) (θ : ℕ → ℝ) (b : ℕ) :
    ℝ :=
  (P.branchNames[b]?.bind D.setterOf).elim 0 fun s => s.2 * θ s.1

variable {D : ToleranceDecl} {P : ParsedNetlist}

/-- Real parameter values in a box give the elements values in their ranges over that box. -/
theorem realValue_mem {a b : ℕ → ℚ} {θ : ℕ → ℝ} (h : ∀ i < D.length, (a i : ℝ) ≤ θ i ∧ θ i ≤ b i)
    {r : ValueRange} (hr : r ∈ (D.onBox a b).valueRanges P) :
    (r.lo : ℝ) ≤ D.realValue P θ r.branch ∧ D.realValue P θ r.branch ≤ r.hi := by
  obtain ⟨-, s, hs, hlo, hhi⟩ := mem_valueRanges_onBox.1 hr
  obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
  rw [realValue, hs, hlo, hhi]
  push_cast
  exact mul_mem_uIcc _ (h _ (lt_length_of_setterOf hn))

private theorem continuous_realValue : Continuous (D.realValue P) := by
  refine continuous_pi fun b => ?_
  unfold realValue
  cases P.branchNames[b]?.bind D.setterOf with
  | none => exact continuous_const
  | some s => exact continuous_const.mul (continuous_apply s.1)

end ToleranceDecl

namespace ParameterBoxCert

variable {cert : ParameterBoxCert} {D : ToleranceDecl} {P : ParsedNetlist}

/-- **Stability for all real parameter values.** If `cert` is accepted for the netlist `P` and the
declaration `D`, there are `M` and `α > 0` such that for all real parameter values in the declared
ranges the modified nodal equations of `P` with the values that they give are stable from every
differential state with these constants. -/
theorem exists_stable_of_check_real (h : cert.check D P = true) :
    ∃ M α : ℝ, 0 < α ∧ ∀ θ, D.AdmitsReal θ → IsStableFromEveryState
      (P.netlist.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)) M α := by
  have ht := h
  simp only [check, Bool.and_eq_true] at ht
  obtain ⟨⟨-, hr⟩, ht⟩ := ht
  have hrs := (ValueRangeCert.checkReduction_iff.1 hr).2.1.2
  have hrs' := fun r hr => ToleranceDecl.isSome_value?_of_substitute
    (ToleranceDecl.mem_valueRanges.1 hr).1 (hrs r hr).2.1
  have hvar := ToleranceDecl.variesTo_netlist D P cert.centre hrs'
  let T := fun θ => P.netlist.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)
  obtain ⟨M, α, hα, H⟩ := BoxTree.exists_uniform (Q := fun M α x => ∀ θ, D.AdmitsReal θ →
      (∀ i < D.length, θ i = x i) → IsStableFromEveryState (T θ) M α)
    (fun hM' hM hβ hQ θ hθ hx => (hQ θ hθ hx).mono hM' hM hβ)
    (fun t a b hab => by
      have hc := check_leaf h hab
      obtain ⟨M, α, hα, H⟩ := ValueRangeCert.exists_stable_of_check_real hc
      refine ⟨M, α, hα, fun x hx θ hθ hxθ => ?_⟩
      have hv := fun r (hr : r ∈ (D.onBox a b).valueRanges P) =>
        ToleranceDecl.realValue_mem (θ := θ) (fun i hi => by simpa only [hxθ i hi] using hx i) hr
      rw [ValueRangeCert.check, Bool.and_eq_true] at hc
      have hpos := (ValueRangeCert.checkReduction_iff.1 hc.1).2.1.2
      have := (ValueRangeCert.isStableWith_iff hc.1 fun r hr =>
        ((Rat.cast_pos.2 (hpos r hr).2.2.1).trans_le (hv r hr).1).ne').1 (H _ hv)
      rw [ToleranceDecl.map_branch_valueRanges_onBox] at this
      exact (hvar.isStableFromEveryState_iff (List.forall_mem_map.2 hrs') _).1 this)
    cert.lyap ht
  refine ⟨M, α, hα, fun θ hθ => H (fun i => if i < D.length then θ i else 0) (fun i => ?_) θ hθ
    fun i hi => (ite_eq_left hi).symm⟩
  by_cases hi : i < D.length
  · simpa only [hi, ↓reduceIte] using hθ i hi
  · simp [hi, ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd, List.getD_eq_getElem?_getD]

/-- One positive `ε` keeps the multiples by finitely many factors small. -/
private theorem exists_rat_pos_forall_mul_lt {α : Type*} (l : List α) (f : α → ℚ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε : ℚ, 0 < ε ∧ ∀ x ∈ l, |(f x : ℝ)| * ε < δ := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons x l ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := ih
    obtain ⟨ε₂, hε₂, h₂⟩ := exists_rat_btwn (show 0 < δ / (|(f x : ℝ)| + 1) by positivity)
    rw [lt_div_iff₀ (by positivity)] at h₂
    refine ⟨min ε₁ ε₂, lt_min hε₁ (Rat.cast_pos.1 hε₂), List.forall_mem_cons.2 ⟨?_, fun y hy => ?_⟩⟩
    · have : ((min ε₁ ε₂ : ℚ) : ℝ) ≤ ε₂ := Rat.cast_le.2 (min_le_right _ _)
      nlinarith [abs_nonneg (f x : ℝ)]
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (h₁ y hy)
      exact Rat.cast_le.2 (min_le_left _ _)

/-- A tree over the parameters exists for a reduction, if the circuit is stable for all real
parameter values: near one of them the values of the elements are near those of a stable circuit. -/
private theorem exists_tree {cert : ValueRangeCert} {c : Netlist}
    (hr : cert.checkReduction c (D.valueRanges P) = true) (hbox : D.lowerEnd ≤ D.upperEnd)
    (hs : ∀ θ, D.AdmitsReal θ → ∃ M α : ℝ, 0 < α ∧ IsStableFromEveryState
      (c.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)) M α) :
    ∃ t : BoxTree (BoxTree BoxLyapunovCert),
      t.check (checkLeaf cert.dec cert.real D P c) D.lowerEnd D.upperEnd = true := by
  obtain ⟨-, hrs, -⟩ := ValueRangeCert.checkReduction_iff.1 hr
  have hval : ∀ θ, D.AdmitsReal θ → ∀ r ∈ D.valueRanges P, 0 < D.realValue P θ r.branch :=
    fun θ hθ r hr => (Rat.cast_pos.2 (hrs.2 r hr).2.2.1).trans_le (ToleranceDecl.realValue_mem hθ
      (by rwa [ToleranceDecl.onBox_lowerEnd_upperEnd])).1
  -- one radius for all parameter values
  obtain ⟨δ, hδ, hopen⟩ := ValueRangeCert.exists_forall_abs_sub_lt_isStableWith hr
    ((isCompact_Icc (a := fun i => (D.lowerEnd i : ℝ)) (b := fun i => (D.upperEnd i : ℝ))).image
      (ToleranceDecl.continuous_realValue (D := D) (P := P))) (by
      rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨M, α, hα, H⟩ := hs θ fun i _ => ⟨hθ.1 i, hθ.2 i⟩
      exact ⟨M, α, hα, (ValueRangeCert.isStableWith_iff hr fun r hr =>
        (hval θ (fun i _ => ⟨hθ.1 i, hθ.2 i⟩) r hr).ne').2 H⟩)
  obtain ⟨ε, hε, hεδ⟩ := exists_rat_pos_forall_mul_lt (D.valueRanges P)
    (fun r => (P.branchNames[r.branch]?.bind D.setterOf).elim 0 Prod.snd) hδ
  refine exists_boxTree_check (m := D.length) hε hbox fun a b ha hab hb hw => ?_
  have hpos : ∀ r ∈ (D.onBox a b).valueRanges P, 0 < r.lo := fun r hr => by
    obtain ⟨hb', s, hs, hlo, -⟩ := ToleranceDecl.mem_valueRanges_onBox.1 hr
    have h0 := (hrs.2 ⟨r.branch, min (s.2 * D.lowerEnd s.1) (s.2 * D.upperEnd s.1),
      max (s.2 * D.lowerEnd s.1) (s.2 * D.upperEnd s.1)⟩ (ToleranceDecl.mem_valueRanges.2
      ⟨hb', s, hs, rfl, rfl⟩)).2.2.1
    rw [hlo]
    exact lt_min
      (h0.trans_le (ToleranceDecl.mul_mem_uIcc s.2 ⟨ha _, (hab _).trans (hb _)⟩).1)
      (h0.trans_le (ToleranceDecl.mul_mem_uIcc s.2 ⟨(ha _).trans (hab _), hb _⟩).1)
  have hr' := checkReduction_onBox hr hpos
  obtain ⟨t, ht⟩ := (ValueRangeCert.exists_check_iff hr').2 fun w hw' => by
    rw [ToleranceDecl.map_branch_valueRanges_onBox]
    refine hopen _ (mem_image_of_mem _ (x := fun i => (a i : ℝ)) ?_) w fun r hr => ?_
    · exact ⟨fun i => Rat.cast_le.2 (ha i), fun i => Rat.cast_le.2 ((hab i).trans (hb i))⟩
    · obtain ⟨hb', s, hs, -⟩ := ToleranceDecl.mem_valueRanges.1 hr
      obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
      have h1 := hw' ⟨r.branch, min (s.2 * a s.1) (s.2 * b s.1),
        max (s.2 * a s.1) (s.2 * b s.1)⟩ (ToleranceDecl.mem_valueRanges_onBox.2
        ⟨hb', s, hs, rfl, rfl⟩)
      push_cast at h1
      have h2 := abs_sub_left_of_mem_uIcc h1
      have h3 := hεδ r hr
      have h4 := hw _ (ToleranceDecl.lt_length_of_setterOf hn)
      rw [hs, Option.elim_some] at h3
      rw [ToleranceDecl.realValue, hs]
      refine (h2.trans ?_).trans_lt h3
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (Rat.cast_le.2 (hab _)))]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4.le) (abs_nonneg _)
  refine ⟨t, ?_⟩
  rw [ValueRangeCert.check, Bool.and_eq_true] at ht
  rw [checkLeaf, Bool.and_eq_true]
  exact ⟨by simpa using hpos, ht.2⟩

/-- **When a certificate exists.** For a well-formed netlist, some certificate over the parameters
is accepted if and only if

1. the range of every parameter has `lo ≤ hi`;
2. every declared branch is a resistor, capacitor or inductor whose values over the range of its
   parameter are positive; and
3. for **all real parameter values** in the declared ranges the modified nodal equations with the
   values that they give are stable from every differential state. -/
theorem exists_check_iff (hP : P.netlist.check = true) :
    (∃ cert : ParameterBoxCert, cert.check D P = true) ↔
      (∀ t ∈ D, t.lo ≤ t.hi) ∧
      (∀ r ∈ D.valueRanges P, (P.netlist.branch r.branch).elem.value?.isSome ∧ 0 < r.lo) ∧
      ∀ θ, D.AdmitsReal θ → ∃ M α : ℝ, 0 < α ∧ IsStableFromEveryState
        (P.netlist.mnaWithValues ((D.valueRanges P).map (·.branch)) (D.realValue P θ)) M α := by
  constructor
  · rintro ⟨cert, h⟩
    obtain ⟨M, α, hα, H⟩ := exists_stable_of_check_real h
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hrs := (ValueRangeCert.checkReduction_iff.1 h.1.2).2.1.2
    exact ⟨h.1.1, fun r hr => ⟨ToleranceDecl.isSome_value?_of_substitute
      (ToleranceDecl.mem_valueRanges.1 hr).1 (hrs r hr).2.1, (hrs r hr).2.2.1⟩,
      fun θ hθ => ⟨M, α, hα, H θ hθ⟩⟩
  · rintro ⟨hlo, hrs, hs⟩
    have hbox : D.lowerEnd ≤ D.upperEnd := fun i => by
      by_cases hi : i < D.length
      · simpa [ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd, List.getD_eq_getElem?_getD, hi]
          using hlo _ (List.getElem_mem hi)
      · simp [ToleranceDecl.lowerEnd, ToleranceDecl.upperEnd, List.getD_eq_getElem?_getD,
          not_lt.1 hi]
    -- the centre: all parameters at their lower ends
    obtain ⟨hc, hrs', hval⟩ := ToleranceDecl.substitute_lo hP hrs
    have hvar := ToleranceDecl.variesTo_netlist D P (D.map (·.lo)) fun r hr => (hrs r hr).1
    have hs' := fun θ hθ => (hs θ hθ).imp fun M h => h.imp fun α h =>
      And.intro h.1 ((hvar.isStableFromEveryState_iff
        (List.forall_mem_map.2 fun r hr => (hrs r hr).1) (D.realValue P θ)).2 h.2)
    obtain ⟨_, _, -, H⟩ := hs' (fun i => D.lowerEnd i) fun i _ =>
      ⟨le_rfl, Rat.cast_le.2 (hbox i)⟩
    have hvalue : ∀ b ∈ (D.valueRanges P).map (·.branch), D.realValue P (fun i => D.lowerEnd i) b =
        (D.substitute (D.map (·.lo)) P).netlist.value b := List.forall_mem_map.2 fun r hr => by
      obtain ⟨-, s, hs, -⟩ := ToleranceDecl.mem_valueRanges.1 hr
      obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hs
      rw [(hval r hr).1, ToleranceDecl.bind_valueOf, ToleranceDecl.realValue, hs]
      simp [ToleranceDecl.lowerEnd, List.getD_eq_getElem?_getD,
        ToleranceDecl.lt_length_of_setterOf hn]
    rw [Netlist.mnaWithValues_congr hvalue, Netlist.mnaWithValues_value] at H
    obtain ⟨cert, hr⟩ := ValueRangeCert.exists_checkReduction hc hrs' H.hasIndexLEOne
    obtain ⟨t, ht⟩ := exists_tree hr hbox hs'
    refine ⟨⟨D.map (·.lo), cert.dec, cert.real, t⟩, ?_⟩
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨hlo, hr⟩, ht⟩

end ParameterBoxCert

end Text

end Cslib.Electrical
