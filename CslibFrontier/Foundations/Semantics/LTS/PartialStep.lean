/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Trace replay with partial steps

For a labelled step function returning `Option`, folding the function over a trace succeeds
exactly when the corresponding labelled multistep relation holds.

## Main results

* `Cslib.LTS.foldlM_eq_some_iff_mTr`: successful replay is equivalent to a labelled
  multistep execution in the graph of the partial step function.
-/

namespace Cslib.LTS

/-- Folding a partial step function over a trace gives the multistep relation of its graph. -/
public theorem foldlM_eq_some_iff_mTr {State Label : Type*}
    (step : State → Label → Option State) (start finish : State) (labels : List Label) :
    labels.foldlM step start = some finish ↔
      (⟨fun s a t => step s a = some t⟩ : LTS State Label).MTr start labels finish := by
  induction labels generalizing start with
  | nil => simp [MTr.nil_iff]
  | cons label labels ih =>
    change (step start label).bind (labels.foldlM step) = some finish ↔ _
    simp only [Option.bind_eq_some_iff, MTr.cons_iff]
    exact exists_congr fun next => and_congr_right fun _ => ih next

end Cslib.LTS
