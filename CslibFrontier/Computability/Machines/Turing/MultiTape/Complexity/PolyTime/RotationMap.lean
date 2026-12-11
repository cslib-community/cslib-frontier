/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.Combinatorics.Expander.AffinePlane
public import CslibFrontier.Foundations.Combinatorics.Expander.Contraction
public import CslibFrontier.Foundations.Combinatorics.Expander.Zigzag
public import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Compositional certificates for graph rotations

Tensor and zig-zag rotations are straight-line programs calling their constituent rotations.
Their certificates charge the complete vertex and edge-label encodings, including copying and
intermediate pairs. The affine-plane rotation similarly composes multiplication and subtraction.

The structure wrappers `RotationMap.tensor`, `RotationMap.zigzag`, `RotationMap.affinePlane`,
`RotationMap.contract` and `RotationMap.reindex` are reducible. Thus `fun_prop` sees the distinct
certified rotation programs beneath their `.rot` projections, including in larger compositions.
Default `simp` also exposes the corresponding `tensorRot`, `zigzagRot`, `affinePlaneRot`,
`contractRot` and `reindexRot` forms; the `rot_*` equations remain available for `rw` and
applicable explicit `simp only` proofs.

These rules certify a rotation call. They do not enumerate a graph or certify an unbounded
recursive tower. In particular, a certificate for a fixed finite base is not a uniform efficiency
theorem for a varying field size or tower depth.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.rotationMap_tensor`: tensor rotations.
* `Turing.MultiTapeTM.ComputableInPolyTime.rotationMap_zigzag`: zig-zag rotations.
* `Turing.MultiTapeTM.ComputableInPolyTime.rotationMap_affinePlane`: arithmetic rotations.
* `Turing.MultiTapeTM.ComputableInPolyTime.rotationMap_contract`: contraction through
  efficiently encoded and decoded slots, including the unused-slot branch.
* `Turing.MultiTapeTM.ComputableInPolyTime.rotationMap_reindex`: change the vertex encoding
  using efficient forward and inverse maps.

## References

* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib

variable {V D W E : Type} {vertex : V ↪ List Bool} {label : D ↪ List Bool}
  {otherVertex : W ↪ List Bool} {otherLabel : E ↪ List Bool}

/-- A tensor rotation makes two certified calls and rearranges their complete encoded results. -/
@[fun_prop]
theorem rotationMap_tensor {G : RotationMap V D} {H : RotationMap W E}
    (hG : ComputableInPolyTime G.rot (encProd vertex label) (encProd vertex label))
    (hH : ComputableInPolyTime H.rot
      (encProd otherVertex otherLabel) (encProd otherVertex otherLabel)) :
    ComputableInPolyTime (G.tensor H).rot
      (encProd (encProd vertex otherVertex) (encProd label otherLabel))
      (encProd (encProd vertex otherVertex) (encProd label otherLabel)) := by
  unfold RotationMap.tensor RotationMap.tensorRot Function.uncurry
  fun_prop

/-- A zig-zag rotation makes two small-graph calls and one large-graph call, retaining labels. -/
@[fun_prop]
theorem rotationMap_zigzag {G : RotationMap V D} {H : RotationMap D E}
    (hG : ComputableInPolyTime G.rot (encProd vertex label) (encProd vertex label))
    (hH : ComputableInPolyTime H.rot
      (encProd label otherLabel) (encProd label otherLabel)) :
    ComputableInPolyTime (G.zigzag H).rot
      (encProd (encProd vertex label) (encProd otherLabel otherLabel))
      (encProd (encProd vertex label) (encProd otherLabel otherLabel)) := by
  unfold RotationMap.zigzag RotationMap.zigzagRot Function.uncurry
  fun_prop

/-- Field multiplication and subtraction suffice to certify the affine-plane rotation. -/
@[fun_prop]
theorem rotationMap_affinePlane {K : Type} [Field K] {encode : K ↪ List Bool}
    (hmul : ComputableInPolyTime (fun p : K × K => p.1 * p.2)
      (encProd encode encode) encode)
    (hsub : ComputableInPolyTime (fun p : K × K => p.1 - p.2)
      (encProd encode encode) encode) :
    ComputableInPolyTime (RotationMap.affinePlane K).rot
      (encProd (encProd encode encode) encode) (encProd (encProd encode encode) encode) := by
  unfold RotationMap.affinePlane RotationMap.affinePlaneRot Function.uncurry
  fun_prop

/-- Contraction charges slot decoding, the occupied-slot rotation and re-encoding, and the
unused-slot fallback, with all complete vertex and label encodings. -/
@[fun_prop]
theorem rotationMap_contract {I : Type} {slot : I ↪ List Bool}
    {encode : V → W × I} {decode : W × I → Option V}
    {rotate : V × D → V × D}
    (hencode : ComputableInPolyTime encode vertex (encProd otherVertex slot))
    (hdecode : ComputableInPolyTime decode
      (encProd otherVertex slot) (encSilentOption vertex))
    (hrotate : ComputableInPolyTime rotate (encProd vertex label) (encProd vertex label)) :
    ComputableInPolyTime (RotationMap.contractRot encode decode rotate)
      (encProd otherVertex (encProd slot label))
      (encProd otherVertex (encProd slot label)) := by
  unfold RotationMap.contractRot RotationMap.contractDart Function.uncurry
  fun_prop

/-- Vertex renaming charges the forward and backward maps and the complete rotation. -/
@[fun_prop]
theorem rotationMap_reindex {forward : V → W} {backward : W → V}
    {rotate : V × D → V × D}
    (hrotate : ComputableInPolyTime rotate (encProd vertex label) (encProd vertex label))
    (hforward : ComputableInPolyTime forward vertex otherVertex)
    (hbackward : ComputableInPolyTime backward otherVertex vertex) :
    ComputableInPolyTime (RotationMap.reindexRot forward backward rotate)
      (encProd otherVertex label) (encProd otherVertex label) := by
  unfold RotationMap.reindexRot
  fun_prop

end Turing.MultiTapeTM.ComputableInPolyTime
