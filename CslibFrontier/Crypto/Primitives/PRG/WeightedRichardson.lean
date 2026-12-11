/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Basic
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.CayleyTower
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Construction
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.ErrorReduction

/-!
# Weighted pseudorandom generators and Richardson–INW error reduction

Umbrella module re-exporting the weighted pseudorandom generator (WPRG) interface, signed
matrix-product INW expander mixing over Boolean-cube Cayley towers, the concrete Richardson–INW
WPRG construction, and the algebraic/non-uniform black-box error-reduction and Nisan–Richardson
instantiations.

## Module layout

* `CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Basic`: `WeightedPRG`, ROBP interval
  execution (`runInterval`, `subProgram`, `padProgram`), transition matrices (`stepMatrix`,
  `WeightedPRG.intervalMatrix`), and the sharp `2 * δ` row-`ℓ₁` subinterval fooling theorem
  (`WeightedPRG.sum_abs_intervalMatrix_sub_le`).
* `CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.CayleyTower`: ordered `Fin n` matrix
  products (`finMatProd`), `d`-level Boolean-cube Cayley expander towers (`CayleyTower`,
  `cayleyTowerEval`), recursive signed matrix-product INW mixing
  (`sum_abs_cayleyTowerProd_sub_le`), and small-bias tower existence (`exists_cayleyTower`).
* `CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Construction`: concrete Richardson–INW
  generator (`WeightedPRG.richardsonINW`), exact row-`ℓ₁` error bound
  (`WeightedPRG.sum_abs_intervalMatrix_richardsonINW_sub_le`), and `L₁`-weight bound
  (`WeightedPRG.l1Weight_richardsonINW_le`).
* `CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.ErrorReduction`: parameter schedule,
  `IsRichardsonINWReduction`, black-box Richardson–INW error reduction
  (`exists_richardsonINW_error_reduction`), and the algebraic/non-uniform Nisan + Richardson–INW
  WPRG core (`nisanBaseWPRG`, `exists_nisanRichardson_wprg`; logspace-uniform evaluation tracked in
  `#13351`).

## Implementation notes

This umbrella module contains only `public import`s so downstream clients importing
`CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson` continue to receive the full public API
while each mathematical layer compiles independently.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [M. Braverman, G. Cohen, S. Garg, *Pseudorandom Pseudo-Distributions with Near-Optimal Error
  for Read-Once Branching Programs*][BravermanCohenGarg2020]
* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
* [W. M. Hoza, *Recent Progress on Derandomizing Space-Bounded Computation*][Hoza2022]
* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [E. Pyne and S. Vadhan, *Pseudodistributions That Beat All Pseudorandom
  Generators*][PyneVadhan2021]
-/
