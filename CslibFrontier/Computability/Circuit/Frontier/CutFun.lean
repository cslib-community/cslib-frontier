/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Prod

/-!
# Boolean communication function across a coordinate cut

Defines the Boolean indicator function `Cslib.Circuits.Frontier.cutFun` of an input set
`T ⊆ (ι → U)` across a coordinate cut `X : Set ι`, gluing `p : X → U` and `q : ↥Xᶜ → U` via
`Equiv.piEquivPiSubtypeProd`.

This module is **definitions only** (together with the `@[simp]` evaluation lemma
`Cslib.Circuits.Frontier.cutFun_eq_true_iff`), shared by
`CslibFrontier/Computability/Circuit/Frontier/Correlation/RealRank.lean` and
`CslibFrontier/Computability/Circuit/Frontier/SeparatorBounds.lean` without pulling in correlation,
real-rank, or network dependencies.

## Main definitions

* `Cslib.Circuits.Frontier.cutFun`: Boolean communication function of `T ⊆ (ι → U)` across a
  coordinate cut `X : Set ι`.
-/

public section

namespace Cslib.Circuits.Frontier

variable {ι U : Type*}

/-- Boolean communication function of `T ⊆ (ι → U)` across the coordinate cut `X : Set ι`,
gluing `p : X → U` and `q : ↥Xᶜ → U` via `Equiv.piEquivPiSubtypeProd`. -/
noncomputable def cutFun (T : Set (ι → U)) (X : Set ι) (p : X → U) (q : ↥Xᶜ → U) : Bool :=
  letI := Classical.propDecidable
  decide ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U).symm (p, q) ∈ T)

open Classical in
/-- The value at a pair of partial inputs tests membership of the glued input. -/
@[simp] theorem cutFun_eq_true_iff (T : Set (ι → U)) (X : Set ι) (p : X → U) (q : ↥Xᶜ → U) :
    cutFun T X p q = true ↔
      (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U).symm (p, q) ∈ T := by
  simp only [cutFun, decide_eq_true_eq]

end Cslib.Circuits.Frontier
