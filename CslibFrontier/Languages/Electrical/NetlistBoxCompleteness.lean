/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCompleteness
public import CslibFrontier.Languages.Electrical.NetlistBoxStability

/-!
# Completeness of circuit box certificates under subdivision, for a given reduction

The circuit form of `CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCompleteness`. Fix a netlist,
ranges for some of its element values, and an accepted reduction at the centre
(`Cslib.Electrical.ValueRangeCert.checkReduction`). Then
`Cslib.Electrical.ValueRangeCert.lyap` can be chosen, as a finite subdivision, so that the
certificate is accepted **exactly when** at all real values in the ranges the reduced loop is
solvable and Hurwitz (`Cslib.Electrical.ValueRangeCert.exists_check_iff`). For a tolerance
declaration whose parameters each set one element, `Text.NetlistBoxCert.check` is this check for
the centre and `ToleranceDecl.valueRanges`.

## Limits

* The reduction is a hypothesis. That every netlist whose centre has index at most one has an
  accepted `Cslib.LinearAlgebra.SparseDecouplingCert` is not proved here.
* The right-hand side is stated for the reduced loop `ValueRangeCert.loop`, not for the trajectories
  of the circuit. By `ValueRangeCert.exists_stable_of_check_real` it implies stability of the
  circuit at all values; the converse, that a circuit that is stable and solvable from every
  differential state has a solvable reduced loop, is not proved here.
* There is no bound on the number of sub-boxes.
-/

public section

open Set Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib (ParametricLoop)
open Cslib.ForMathlib.Matrix (IsHurwitz)

namespace Cslib.Electrical.ValueRangeCert

variable {cert : ValueRangeCert} {c : Netlist} {rs : List ValueRange}

/-- The reduced system of the centre with the kinds of the varying elements: closed by the gains
`value - v`, it is the circuit with the values `v`. -/
@[expose] noncomputable def loop (cert : ValueRangeCert) (c : Netlist) (rs : List ValueRange) :
    ParametricLoop (Fin cert.dec.k) (Fin rs.length) :=
  { (cert.system c rs).toSystem with
    rate := fun k => (c.branch (rs.getD k default).branch).elem.isReactive }

/-- **Soundness and completeness of the subdivision, for a given reduction.** If the reduction is
accepted, some tree of certificates is accepted exactly when, for all real values `v` in the ranges,
the algebraic loop of the reduced system is solvable and its closed loop is Hurwitz. -/
theorem exists_check_iff (hr : cert.checkReduction c rs = true) :
    (∃ t, { cert with lyap := t }.check c rs = true) ↔
      ∀ v : Fin rs.length → ℝ,
        (∀ k, ((rs.get k).lo : ℝ) ≤ v k ∧ v k ≤ (rs.get k).hi) →
        ∃ hu, IsHurwitz
          ((cert.loop c rs).closedLoop (fun k => (c.value (rs.get k).branch : ℝ) - v k) hu).A := by
  have hrs : ∀ r ∈ rs, r.lo ≤ r.hi := by
    have := hr
    simp only [checkReduction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact fun r hr => (this.1.1.1.2 r hr).2
  have hget : ∀ k : Fin rs.length, rs.getD k default = rs.get k := fun k => by
    simp [List.getD_eq_getElem?_getD]
  have hgain : ∀ k : Fin rs.length, (c.gainRanges rs).getD k default =
      ⟨(c.branch (rs.get k).branch).elem.isReactive, c.value (rs.get k).branch - (rs.get k).hi,
        c.value (rs.get k).branch - (rs.get k).lo⟩ := fun k => by
    simp [Netlist.gainRanges, List.getD_eq_getElem?_getD]
  have hbox : (fun k => ((c.gainRanges rs).getD k default).lo) ≤
      fun k => ((c.gainRanges rs).getD k default).hi := fun k => by
    by_cases hk : k < rs.length
    · have := hgain ⟨k, hk⟩
      simp only at this
      simp only [this]
      linarith [hrs _ (List.get_mem rs ⟨k, hk⟩)]
    · have : (c.gainRanges rs).getD k default = default := by
        simp [Netlist.gainRanges, List.getD_eq_getElem?_getD, not_lt.1 hk]
      simp only [this]
      exact le_rfl
  have hiff := BoxLyapunovCert.exists_boxTree_check_iff (G := cert.system c rs)
    (rate := fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate) hbox
  have hloop : ({ (cert.system c rs).toSystem with
      rate := fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate } :
      ParametricLoop _ _) = cert.loop c rs := by
    simp only [loop, hgain, hget]
  rw [hloop] at hiff
  have hch : ∀ t, { cert with lyap := t }.check c rs = t.check
      (fun d a b => d.check (cert.system c rs) (BoxLyapunovCert.boxRanges
        (fun k : Fin rs.length => ((c.gainRanges rs).getD k default).rate) a b))
      (fun k => ((c.gainRanges rs).getD k default).lo)
      fun k => ((c.gainRanges rs).getD k default).hi := fun t => by
    have : { cert with lyap := t }.checkReduction c rs = true := hr
    rw [check, this, Bool.true_and]
    rfl
  simp only [hch]
  refine hiff.trans ⟨fun H v hv => H _ fun k => ?_, fun H h hh => ?_⟩
  · simp only [hgain]
    push_cast
    exact ⟨by linarith [(hv k).2], by linarith [(hv k).1]⟩
  · have := H (fun k => (c.value (rs.get k).branch : ℝ) - h k) fun k => by
      have := hh k
      simp only [hgain] at this
      push_cast at this
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    simpa only [sub_sub_cancel] using this

end Cslib.Electrical.ValueRangeCert
