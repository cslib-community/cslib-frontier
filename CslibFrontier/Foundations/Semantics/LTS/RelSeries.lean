/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Order.RelSeries

/-!
# Relation series and labelled traces

A relation series of an LTS's unlabelled steps has a multistep transition with one label per step.
A multistep transition in turn gives an unlabelled relation series of the same length.
Several labels can connect the same two states, so a series provides a choice of labels.

## Main results

* `Cslib.LTS.exists_mTr_of_relSeries`: choose a label for each step of a relation series.
* `Cslib.LTS.MTr.exists_relSeries`: forget the labels while retaining the endpoints and length.
-/

public section

namespace Cslib.LTS

variable {State Label : Type*} {lts : LTS State Label}

/-- Label the steps of an unlabelled relation series, preserving its endpoints and length. -/
theorem exists_mTr_of_relSeries (p : RelSeries {(s, t) | lts.UnlabelledTr s t}) :
    ∃ labels, lts.MTr p.head labels p.last ∧ labels.length = p.length := by
  induction p using RelSeries.inductionOn' with
  | singleton s => exact ⟨[], .refl, rfl⟩
  | snoc p t h ih =>
    rw [RelSeries.head_snoc, RelSeries.last_snoc, RelSeries.snoc_length]
    obtain ⟨label, hstep⟩ := h
    obtain ⟨labels, hr, hlen⟩ := ih
    exact ⟨labels ++ [label], hr.stepR lts hstep, by simp [hlen]⟩

/-- A labelled multistep transition yields a relation series with the same endpoints and length. -/
theorem MTr.exists_relSeries {s t : State} {labels : List Label} (h : lts.MTr s labels t) :
    ∃ p : RelSeries {(s, t) | lts.UnlabelledTr s t},
      p.head = s ∧ p.last = t ∧ p.length = labels.length := by
  induction h with
  | refl => exact ⟨RelSeries.singleton _ _, rfl, rfl, rfl⟩
  | @stepL s label next labels t hstep _ ih =>
    obtain ⟨p, rfl, hlast, hlen⟩ := ih
    have hs : (s, p.head) ∈ {(s, t) | lts.UnlabelledTr s t} := ⟨label, hstep⟩
    exact ⟨p.cons s hs, rfl, by rwa [RelSeries.last_cons],
      by simp only [RelSeries.cons_length, List.length_cons, hlen]⟩

end Cslib.LTS
