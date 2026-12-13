/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Asymmetric.Protocol
public import CslibFrontier.Computability.Communication.Asymmetric.CellProbe
public import CslibFrontier.Computability.Communication.Asymmetric.Richness
public import CslibFrontier.Computability.Communication.Asymmetric.RoundElim
public import CslibFrontier.Computability.Communication.Asymmetric.Predecessor

/-!
# Asymmetric communication, Richness Lemma, Round Elimination, and static cell-probe lower bounds

Root umbrella module re-exporting the asymmetric communication complexity framework of
[Miltersen, Nisan, Safra and Wigderson][MiltersenNisanSafraWigderson1998], the information-theoretic
distributional round elimination lemma and predecessor lower bound of
[Sen and Venkatesh][SenVenkatesh2008], and the compilation from static cell-probe data structures
(`Cslib.CellProbe.Mem`, `Cslib.CellProbe.ProbeTree`):

1. **Asymmetric bit budgets and alternating protocols** (`Asymmetric.Protocol`):
   `Protocol.aliceBits`, `Protocol.bobBits`, `AsymProto`, `PublicCoinAsym`, compilation to
   `Protocol` and `RoundProtocol`, and Yao's averaging principle.
2. **Static cell-probe compilation** (`Asymmetric.CellProbe`): `StaticCellProbe`,
   `StaticCellProbe.toAsymProto`, and `StaticCellProbe.toProtocol`.
3. **Richness Lemma and lower bounds** (`Asymmetric.Richness`): `IsRich`,
   `Protocol.richness_lemma`, `PublicCoin.oneSided_richness_lemma`, and asymmetric / static
   cell-probe lower bounds for `indexFun`, `asymDisj`, and `partialMatch`.
4. **Round Elimination Lemmas** (`Asymmetric.RoundElim`): `aliceElimPrefix`, `bobElim`,
   `aliceElimDist`, `bobElimDist`, `det_round_elim_alice_prefix`, `det_round_elim_bob`,
   `dist_round_elim_alice_prefix`, and `dist_round_elim_bob`.
5. **Predecessor lower bounds** (`Asymmetric.Predecessor`): `colorPred`,
   `colorPred_publicCoin_lower_bound`, `colorPred_staticCellProbe_lower_bound`, and
   `colorPred_det_lower_bound`.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
* [P. Sen, S. Venkatesh, *Lower Bounds for Predecessor Searching in the Cell Probe
  Model*][SenVenkatesh2008]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
-/
