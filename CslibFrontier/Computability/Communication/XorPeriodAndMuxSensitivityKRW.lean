/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW.XorComposeBounds
public import CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW.MuxSensitivityLeafBound
public import CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW.ParityFormulaSize

/-!
# XOR-KRW Composition Cardinality, Multiplexor Sensitivity Leaf Bounds, and Parity-3 Formula Size

Umbrella module re-exporting three independent quantitative bounds in the Karchmer–Raz–Wigderson
(KRW) communication and De Morgan formula complexity program [KarchmerRazWigderson1995],
[Meir2020], [MihajlinSmal2021], [Khrapchenko1971b], [Yablonskii1954]:

* `CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW.XorComposeBounds`:
  sharp `2 ^ (2 ^ m - 1)` XOR-composition image cardinality bounds
  (`two_pow_two_pow_pred_le_card_xorComposeFn`, `card_xorComposeFn_two_block_xor_firstBit`),
  diagonal-tiling leaf lower bound `2 ^ (n - 1) ≤ minLeafCount (urXorFuncCompose n g)`, and
  constructive upper bound `CC(urXorFuncCompose n id) ≤ n + Nat.clog 2 n + 1`.
* `CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW.MuxSensitivityLeafBound`:
  sensitivity-product protocol-leaf lower bound
  `s(f, w) * formulaSize g ≤ minLeafCount (KWMuxCompose f n)`.
* `CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW.ParityFormulaSize`:
  exact De Morgan formula size `formulaSize (parity 3) = 10` and Yablonskii's strict
  submultiplicativity witness `formulaSize (parity 9) ≤ 88` (with no communication-protocol
  dependency).

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [O. Meir, *Toward Better Depth Lower Bounds: Two Results on the Multiplexor Relation*][Meir2020]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
* [S. V. Yablonskii, *Realization of a linear function in the class of π-schemes*][Yablonskii1954]
-/
