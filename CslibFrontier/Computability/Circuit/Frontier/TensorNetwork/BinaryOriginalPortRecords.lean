/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Tracking original half-ports through prepared contractions

Each original slot has a physical key whose stored word agrees with the corresponding
dart in the reconstructed assignment. Composing a contraction transports the keys
through the record transfer, without any disjointness assumption on the slots.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-- An outgoing slot reads its dart and an incoming slot reads its inverse-routed dart. -/
def Level.halfArc {n degree bits : ℕ} (A : Level n degree bits)
    (v : NumberedPosition n bits) (slot : Fin degree ⊕ Fin degree) : Arc n degree bits :=
  slot.elim (fun i => ((v.1, i), v.2)) (fun i => A.route.symm ((v.1, i), v.2))

variable {n degree bits : ℕ} {K W F : Type} [CommSemiring K]
  {A : Level n degree bits} {N : A.Network K}
  {src dst : F → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition n bits → W} {records : RecordFamily W}

/-- One physical prepared key for each original half-port, carrying the
exact width and word read by that original occurrence. -/
structure OriginalPortRecords
    (eval : PreparedContraction N M place records.Address) where
  /-- The terminal key of this original outgoing or incoming slot. -/
  key : ∀ v, {u // place u = v} → Fin degree ⊕ Fin degree → records.Address v
  /-- The key reads the corresponding word of the same callback on every hidden choice. -/
  read_at : ∀ v h edgeBits u i,
    eval.prepare v h edgeBits (key v u i) =
      some ⟨N.width (A.halfArc u.val i), eval.oldAssignment v h edgeBits u (A.halfArc u.val i)⟩

namespace OriginalPortRecords

/-- Transport the selected records along equality of the numbered output network. -/
def castNetwork {a : PreparedContraction N M place records.Address}
    (ports : OriginalPortRecords a) {M' : WidthNetwork src dst K} (eq : M = M') :
    OriginalPortRecords (eq ▸ a : PreparedContraction N M' place records.Address) := by
  subst M'
  exact ports

variable {U H : Type} [Finite W] {outSrc outDst : H → U} {T : WidthNetwork outSrc outDst K}
  {last : W → U} {final : RecordFamily U}

/-- Lift every original key through the actual record transfer, keeping the
word read by the composed callback. -/
def append
    {a : PreparedContraction N M place records.Address}
    (initial : OriginalPortRecords a)
    (b : PreparedContraction M T last final.Address)
    (transfer : RecordTransfer records final last) :
    OriginalPortRecords (a.append b transfer.embedAt transfer.recover) where
  key v u i :=
    let owned := PreparedContraction.composeFiber place last v u
    transfer.embedAt v owned.1 (initial.key owned.1.val owned.2 i)
  read_at v h edgeBits u i := by
    simp only [PreparedContraction.append]
    rw [transfer.recover_embedAt]
    let owned := PreparedContraction.composeFiber place last v u
    exact initial.read_at owned.1.val (h.2 owned.1)
      (b.oldAssignment v h.1 edgeBits owned.1) owned.2 i

end OriginalPortRecords

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
