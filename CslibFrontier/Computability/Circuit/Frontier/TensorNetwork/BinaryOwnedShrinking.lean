/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalExpansion

/-!
# Evaluate a selected shrinking term through its numbered ownership fiber

The evaluator reconstructs the original numbered arguments from their half-wires.
It passes the original factor read through the actual relocation fiber and
evaluates the installed party maps on their chosen shared and private arguments.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {K : Type*} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)

/-- Present the old numbered network on the physical darts of the selected term. -/
@[expose] def inputNetwork : step.geometry.InputNetwork K :=
  step.inputNumbering.network N

variable [CommSemiring K]
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- Arguments of an original coefficient on the numbered darts before this step. -/
@[expose] def originalArguments
    (u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v})
    (a : step.geometry.OldArgs (step.inputNetwork N).width u.val) :
    (e : Arc n (2 ^ j) (shrinkBits j r)) → BitString (N.width e) :=
  let input := step.inputNumbering
  (Equiv.piCongrLeft' _ input.edges).symm
    (step.geometry.oldAssignment (step.inputNetwork N).width u.val a)

variable {N} in
/-- The incident numbered arguments used at one position in a packed term. -/
@[expose] def packedArguments
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (e : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) (step.outputNumbering.nodes.symm v)) :
    BitString (step.geometry.paddedWidth term.width e.val) :=
  ((Equiv.piCongrLeft' (fun e => BitString (term.network.width e))
    step.outputNumbering.edges).symm bits) e.val

open scoped Classical in
/-- Evaluate the selected numbered term with callbacks to its actual old owners. -/
@[expose] noncomputable def termEvaluation
    (old : {u // step.place u = v} → ((e : Arc n (2 ^ j) (shrinkBits j r)) →
      BitString (N.width e)) → K)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) : K :=
  letI := fiberEnumeration (G := step.geometry) (w := (step.inputNetwork N).width) step.layout
    (step.outputNumbering.nodes.symm v)
  ∑ a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v),
    ∑ y : step.geometry.LocalPrivateFields step.layout term.width
      (step.outputNumbering.nodes.symm v),
    (∏ u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v},
        old ((step.fiberEquiv v).symm u) (step.originalArguments N v u (a u))) *
      ∏ m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v),
        partyMaps term.order (step.inputNetwork N).width term.width term.entry (extendArgs a)
          m.motif m.party (step.geometry.localMapInput term.width term.kept_pos
            (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) _
            (step.packedArguments term v bits) y m)

/-- With the original tensors as callbacks the numbered evaluation gives the output entry. -/
theorem termEvaluation_eq
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    step.termEvaluation N term v (fun u => N.tensor u.val) bits =
      (step.outputNumbering.network term.network).tensor v bits := by
  unfold termEvaluation
  let physical := step.outputNumbering.nodes.symm v
  have hOld (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout physical)
      (u : {u // step.geometry.relocate step.layout u = physical}) :
      N.tensor ((step.fiberEquiv v).symm u).val (step.originalArguments N v u (a u)) =
        step.geometry.inputTensor (step.inputNetwork N) u.val (a u) := rfl
  have physicalTensor : (step.outputNumbering.network term.network).tensor v bits =
      packedTensor term.order (step.inputNetwork N).width term.width
        term.kept_pos _ (step.geometry.inputTensor (step.inputNetwork N)) term.entry
        physical (step.packedArguments term v bits) := rfl
  rw [physicalTensor, packedTensor_eq_sum_localMaps]
  refine Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr (by ext; simp only [Finset.mem_univ]) fun y _ => ?_
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun u _ => hOld a u)
    (Finset.prod_congr (by ext; simp only [Finset.mem_univ]) fun _ _ => rfl)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
