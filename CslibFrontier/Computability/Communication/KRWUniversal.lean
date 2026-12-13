/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KRWUniversal.Compose
public import CslibFrontier.Computability.Communication.KRWUniversal.DirectSum

/-!
# Consistency-Promised KRW Universal-Relation Composition and Direct Sum of Universal Relations

Umbrella module re-exporting both multi-level universal-relation developments:

* `CslibFrontier.Computability.Communication.KRWUniversal.Compose`: consistency-promised KRW
  compositions (`KRWIterUniversalRel`, `KRWUniversalCompose`, `KWUniversalCompose`), exact De
  Morgan formula-depth reductions for `blockCompose` and `iterBlockCompose`, matching constructive
  sequential upper bounds, the constant-block slice boundary witness, and elementary outer/inner
  embeddings.
* `CslibFrontier.Computability.Communication.KRWUniversal.DirectSum`: `k`-fold direct sum
  `DirectSumUniversalRel ns` of independent universal relations, its Kronecker rank/tiling lower
  bound (`ns.sum - ns.length ≤ CC(DirectSumUniversalRel ns)`), and matching constructive upper
  bound.

For the unconditional `KW_f ⋄_{KRW} U_n` (`log₂ L(f) + n - O(log m)`) and `U_m ⋄_{KRW} U_n`
(`m + n - O(log m)`) composition lower bounds of [EdmondsImpagliazzoRudichSgall2001] /
[HastadWigderson1993] / [GavinskyMeirWeinsteinWigderson2017], see
`CslibFrontier.Computability.Communication.UniversalCompositionEIRSGMWW`.

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication Complexity Towards Lower
  Bounds on Circuit Depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward Better Formula Lower Bounds: The
  Composition of a Function and a Universal Relation*][GavinskyMeirWeinsteinWigderson2017]
* [O. Meir, *The Direct Sum of Universal Relations*][Meir2017]
* [A. Kozachinskiy, *Comment on Meir's Paper "The Direct Sum of Universal
  Relations"*][Kozachinskiy2017]
-/
