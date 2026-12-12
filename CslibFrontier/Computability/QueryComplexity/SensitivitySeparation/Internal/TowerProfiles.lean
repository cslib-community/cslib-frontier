/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Tower
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveJointZero
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveOne
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveZero

/-!
# Superquadratic sensitivity separation: tower profiles

Fixes the initial number `D` of predicate indices and records, for each level `n` of the tower
(which has `D - n` indices left), the side and joint sensitivity profiles on each output side.
Combining the four one-step recurrences (`RecursiveOne`, `RecursiveZero`, `RecursiveJointZero`)
for a regular tournament with a good labeling yields the level-to-level recurrences of these
profiles.

## Main definitions

* `towerSide`: side sensitivity of the tower family at level `n`.
* `towerJoint`: joint sensitivity of the tower family at level `n`.

## Main results

* `towerSide_eq`, `towerJoint_eq`: unfolding equations for `towerSide` and `towerJoint`.
* `towerSide_zero`, `towerJoint_zero`: level-`0` profiles agree with the base family.
* `tower_four_recurrences`: the four linear recurrences relating the profiles at levels `n + 1` and
  `n`.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (files
  lean/OAI/Combinatorics/Sensitivity/Recursive.lean and
  lean/OAI/Combinatorics/Sensitivity/TowerProfiles.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation

noncomputable section

namespace Internal

/-- For a regular tournament `T` on `2 * M ^ 2 + 1` vertices, a good labeling `A` with `0 < r` and a
nested family `F`, the next-level family `P` satisfies the four linear profile recurrences. -/
private theorem recursive_four_recurrences {M r h : ℕ} {I : Type} [Fintype I]
    (T : RegularTournament M) (A : GoodLabeling T.toTournament r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r) :
    let P := recursiveFamily T.toTournament A.label F
    (sideSensitivity P true ≤ M ^ 2 * sideSensitivity F false + r * sideSensitivity F true) ∧
    (jointSensitivity P true ≤ M ^ 2 * jointSensitivity F false + r * sideSensitivity F true) ∧
    (sideSensitivity P false ≤ 15 * sideSensitivity F false + sideSensitivity F true +
      3 * jointSensitivity F true) ∧
    (jointSensitivity P false ≤ 15 * sideSensitivity F false + 3 * jointSensitivity F true) :=
  ⟨recursive_side_one T.toTournament A.label F (M ^ 2) T.outdegree,
    recursive_joint_one T.toTournament A.label F hF (M ^ 2) T.outdegree,
    recursive_side_zero T.toTournament A F hF hr,
    recursive_joint_zero T.toTournament A F hF hr⟩

/-- Maximum sensitivity on a given output side at a recursive tower level. -/
def towerSide {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D n : ℕ) (b : Bool) : ℕ :=
  sideSensitivity (towerFamily T label base n (D - n)) b

/-- Maximum joint sensitivity on a given output side at a recursive tower level. -/
def towerJoint {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D n : ℕ) (b : Bool) : ℕ :=
  jointSensitivity (towerFamily T label base n (D - n)) b

/-- `towerSide` is the side sensitivity of the tower family at level `n`. -/
theorem towerSide_eq {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D n : ℕ) (b : Bool) :
    towerSide T label base D n b = sideSensitivity (towerFamily T label base n (D - n)) b := by
  rfl

/-- `towerJoint` is the joint sensitivity of the tower family at level `n`. -/
theorem towerJoint_eq {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D n : ℕ) (b : Bool) :
    towerJoint T label base D n b = jointSensitivity (towerFamily T label base n (D - n)) b := by
  rfl

/-- At level `0`, the side profile is the side sensitivity of `base D`. -/
@[simp] theorem towerSide_zero {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D : ℕ) (b : Bool) : towerSide T label base D 0 b = sideSensitivity (base D) b := by
  simp only [towerSide, Nat.sub_zero, towerFamily_zero_level]
  rfl

/-- At level `0`, the joint profile is the joint sensitivity of `base D`. -/
@[simp] theorem towerJoint_zero {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D : ℕ) (b : Bool) : towerJoint T label base D 0 b = jointSensitivity (base D) b := by
  simp only [towerJoint, Nat.sub_zero, towerFamily_zero_level]
  rfl

/-- For a regular tournament on `2 * M ^ 2 + 1` vertices with a good labeling, `0 < r`, `n < D` and
a nested base family `base D`, writing `s b`, `j b` for `towerSide`, `towerJoint` at level `n` and
`s' b`, `j' b` for the same profiles at level `n + 1`, we have
`s' true ≤ M ^ 2 * s false + r * s true`, `j' true ≤ M ^ 2 * j false + r * s true`,
`s' false ≤ 15 * s false + s true + 3 * j true` and `j' false ≤ 15 * s false + 3 * j true`. -/
theorem tower_four_recurrences {M r : ℕ} {I : Type} [Fintype I]
    (T : RegularTournament M) (A : GoodLabeling T.toTournament r)
    (base : (h : ℕ) → Fin h → (I → Bool) → Bool)
    (D n : ℕ) (hn : n < D) (hr : 0 < r) (hbase : NestedFamily (base D)) :
    (towerSide T.toTournament A.label base D (n + 1) true ≤
      M ^ 2 * towerSide T.toTournament A.label base D n false +
      r * towerSide T.toTournament A.label base D n true) ∧
    (towerJoint T.toTournament A.label base D (n + 1) true ≤
      M ^ 2 * towerJoint T.toTournament A.label base D n false +
      r * towerSide T.toTournament A.label base D n true) ∧
    (towerSide T.toTournament A.label base D (n + 1) false ≤
      15 * towerSide T.toTournament A.label base D n false +
      towerSide T.toTournament A.label base D n true +
      3 * towerJoint T.toTournament A.label base D n true) ∧
    (towerJoint T.toTournament A.label base D (n + 1) false ≤
      15 * towerSide T.toTournament A.label base D n false +
      3 * towerJoint T.toTournament A.label base D n true) := by
  have he : (D - (n + 1) + 1) + n = D := by omega
  have hcount : D - (n + 1) + 1 = D - n := by omega
  have hf : NestedFamily (towerFamily T.toTournament A.label base n (D - (n + 1) + 1)) := by
    apply towerFamily_nested
    rwa [he]
  unfold towerSide towerJoint
  rw [← hcount, towerFamily_succ]
  exact recursive_four_recurrences T A _ hf hr

end Internal

end

end Cslib.QueryComplexity.SensitivitySeparation
