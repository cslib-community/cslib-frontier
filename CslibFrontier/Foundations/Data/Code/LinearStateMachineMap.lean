/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearStateMachine

/-!
# Linear maps between linear state machines

A pair of matrices maps the states and the tags of one linear state machine to those of another.
If the pair respects the transitions and the labels, it sends paths to paths with the same labels.
A change of basis is such a map. So are the inclusion of an invariant space of states and the
quotient by a space of states with zero output.

## Main definitions

* `Cslib.Code.LinearStateMachine.IsHom`: the four matrix identities for such a map.

## Main results

* `Cslib.Code.LinearStateMachine.IsHom.state_vecMul` and
  `Cslib.Code.LinearStateMachine.IsHom.output_vecMul`: the image of a path and its labels.
* `Cslib.Code.LinearStateMachine.IsHom.response_eq`: the response matrices differ by the map of
  the tags.
* `Cslib.Code.LinearStateMachine.isHom_conj`: a change of basis for the states and the tags.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 14.8, p. 504][Roth2006]
-/

public section

open Matrix PowerSeries

namespace Cslib.Code.LinearStateMachine

variable {F : Type*} {k k' n m m' : ℕ}

/-- The maps `s ↦ sX` on states and `u ↦ uY` on tags send each edge of `G` to an edge of `H` with
the same label. -/
structure IsHom [Semiring F] (G : LinearStateMachine F k n m) (H : LinearStateMachine F k' n m')
    (X : Matrix (Fin m) (Fin m') F) (Y : Matrix (Fin k) (Fin k') F) : Prop where
  /-- The state part of a transition. -/
  P_mul : G.P * X = X * H.P
  /-- The tag part of a transition. -/
  B_mul : G.B * X = Y * H.B
  /-- The state part of a label. -/
  Q_eq : G.Q = X * H.Q
  /-- The tag part of a label. -/
  D_eq : G.D = Y * H.D

namespace IsHom

section

variable [Semiring F] {G : LinearStateMachine F k n m} {H : LinearStateMachine F k' n m'}
  {X : Matrix (Fin m) (Fin m') F} {Y : Matrix (Fin k) (Fin k') F}

/-- The map sends the states of a path to the states of its image. -/
theorem state_vecMul (h : G.IsHom H X Y) (s : Fin m → F) (u : ℕ → Fin k → F) (t : ℕ) :
    H.state (s ᵥ* X) (fun i => u i ᵥ* Y) t = G.state s u t ᵥ* X := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [state, nextState, ih, vecMul_vecMul, add_vecMul, h.P_mul, h.B_mul]

/-- A path and its image have the same labels. -/
theorem output_vecMul (h : G.IsHom H X Y) (s : Fin m → F) (u : ℕ → Fin k → F) (t : ℕ) :
    H.output (s ᵥ* X) (fun i => u i ᵥ* Y) t = G.output s u t := by
  rw [output, output, h.state_vecMul, label, label, h.Q_eq, h.D_eq, vecMul_vecMul, vecMul_vecMul]

end

variable [CommRing F] {G : LinearStateMachine F k n m} {H : LinearStateMachine F k' n m'}
  {X : Matrix (Fin m) (Fin m') F} {Y : Matrix (Fin k) (Fin k') F}

/-- The response of the source is the response of the target after the map of the tags. -/
theorem response_eq (h : G.IsHom H X Y) : G.response = Y.map C * H.response := by
  refine Matrix.ext_of_single_vecMul fun i => ?_
  obtain ⟨u, hu⟩ := series_surjective (F := F) (Pi.single i 1)
  have e : G.output 0 u = H.output 0 fun t => u t ᵥ* Y := by
    funext t
    rw [← h.output_vecMul, zero_vecMul]
  rw [← hu, ← G.series_output_zero, e, series_output_zero, series_vecMul, vecMul_vecMul]

/-- A map that fixes the tags preserves the response matrix. -/
theorem response_eq_of_one {H : LinearStateMachine F k n m'} (h : G.IsHom H X 1) :
    G.response = H.response := by
  rw [h.response_eq, Matrix.map_one _ (map_zero C) (map_one C), Matrix.one_mul]

end IsHom

/-- [Roth2006], Problem 14.8, p. 504. Nonsingular matrices `X` and `Y` rename the states `s` of the
machine with matrices `X P X⁻¹`, `Y B X⁻¹`, `X Q` and `Y D` as the states `sX` of `G`, and the tags
`u` as the tags `uY`. For nonsingular `Y` both renamings are bijective. The identities need only
that `X` is nonsingular. -/
theorem isHom_conj [CommRing F] (G : LinearStateMachine F k n m) {X : Matrix (Fin m) (Fin m) F}
    (hX : IsUnit X.det) (Y : Matrix (Fin k) (Fin k) F) :
    (⟨X * G.P * X⁻¹, Y * G.B * X⁻¹, X * G.Q, Y * G.D⟩ : LinearStateMachine F k n m).IsHom
      G X Y where
  P_mul := nonsing_inv_mul_cancel_right _ _ hX
  B_mul := nonsing_inv_mul_cancel_right _ _ hX
  Q_eq := rfl
  D_eq := rfl

end Cslib.Code.LinearStateMachine
