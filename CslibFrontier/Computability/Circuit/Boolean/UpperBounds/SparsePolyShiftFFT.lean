/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.Basic
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.TaylorShift
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.GaoMateer
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.HypercubeEval
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.SubspaceFFT
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.CantorFFT

/-!
# Explicit `B₂` (XOR-linear) circuits for polynomial Taylor shift and Cantor/Gao–Mateer additive FFT

Umbrella module re-exporting pure-XOR Boolean circuits over the canonical full binary basis `B₂`
(`Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`), with every gate a
genuine two-input XOR gate (`SemiCircuit.binaryB2Cost = size`):

* `CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.Basic`: pure-XOR
  `B₂` gate and linear-map primitives (`xorGate`, `xorLinearMapCircuit`, `fieldVecLiftB2`),
  power-of-two half-index embeddings (`finLo`, `finHi`), and polynomial / `BinaryField w` vector
  encodings (`polyOfBitsFin`, `polyOfFieldVec`, `encodeFieldVec`, `decodeFieldVec`).
* `CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.TaylorShift`:
  divide-and-conquer polynomial Taylor shift `p(X) ↦ p(X + 1)` over `ZMod 2` for power-of-two
  degrees (`taylorShiftB2`, exact size `k * 2 ^ (k - 1)`, depth `≤ k`, self-inverse) and arbitrary
  degrees (`taylorShiftGeneralB2`, size `≤ n * Nat.log 2 n`, depth `≤ Nat.clog 2 n`).
* `CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.GaoMateer`:
  Gao–Mateer base-`(X² + X)` Taylor splitting (`gaoMateerSplitB2`, exact size `k * 2 ^ k`,
  depth `≤ 2 * k`) and full monomial-to-Cantor-basis conversion (`monomialToCantorB2`,
  `4 * size = k * (k - 1) * 2 ^ k`, depth `≤ k * (k - 1)`).
* `CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.HypercubeEval`:
  Boolean-cube multilinear evaluation over `ZMod 2` (`hypercubePolyEval`, `hypercubeEvalB2`, exact
  size `k * 2 ^ (k - 1)`, depth `≤ k`, self-inverse).
* `CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.SubspaceFFT`:
  binary-tree subspace-vanishing additive FFT (`subspaceAdditiveFftB2`), exact inverse
  interpolation (`subspaceAdditiveIfftB2`), and full-field evaluation (`fullFieldAdditiveFftB2`)
  over `BinaryField w`.
* `CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.CantorFFT`: Cantor
  Artin–Schreier tower basis predicate (`IsCantorBasis`), infinite-family basis existence on
  `BinaryField (2 ^ m)`, and end-to-end monomial-input Cantor/Gao–Mateer additive FFT
  (`cantorAdditiveFftMonomialB2`).

## Implementation notes

* All submodules share the `Cslib.Circuits.Boolean.SparsePolyShiftFFT` namespace so downstream
  importers of `SparsePolyShiftFFT` see the exact same public API without namespace changes.
* Internal circuit stages (`xorTreeCircuit`, `taylorShiftStepB2`, `gaoMateerReduceStepB2`,
  `hypercubeStepB2`, `singleButterflyB2`, `pairLayerB2`) remain `private` to their defining
  submodules.

## References

* [Cantor1989]
* [GaoMateer2010]
* [LinChungHan2014]
* [vonZurGathenGerhard2013]
-/
