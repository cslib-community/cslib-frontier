/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Formula

/-!
# Weighted depth of formula substitution

Substituting formulas of weighted depth at most `c` for the inputs of a formula `F` raises its
weighted depth (`Formula.depthWith`) by at most `c` (`Cslib.Circuits.Formula.depthWith_bind_le`).

## Main results

* `Cslib.Circuits.Formula.depthWith_bind_le`: weighted depth bound under `Formula.bind`.
-/

public section

namespace Cslib.Circuits.Formula

variable {σ : Signature} {n m : ℕ}

/-- Substituting formulas of weighted depth at most `c` for the inputs raises the weighted depth by
at most `c`. -/
theorem depthWith_bind_le {cost : σ.Op → ℕ} {s : Fin n → Formula σ m} {c : ℕ}
    (hs : ∀ i, (s i).depthWith cost ≤ c) (F : Formula σ n) :
    (F.bind s).depthWith cost ≤ F.depthWith cost + c := by
  induction F with
  | input i => simpa using hs i
  | gate op args ih =>
    rw [gate_bind, depthWith_gate, depthWith_gate]
    have : (Finset.univ.sup fun j => ((args j).bind s).depthWith cost) ≤
        (Finset.univ.sup fun j => (args j).depthWith cost) + c :=
      Finset.sup_le fun j _ => (ih j).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j)) c)
    omega

end Cslib.Circuits.Formula
