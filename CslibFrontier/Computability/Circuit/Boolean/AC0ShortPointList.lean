/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.MassTransfer
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound

/-!
# Short Point Lists for CNFs and Stronger Constant-Depth Circuit Hardness

Umbrella module re-exporting the Li–Zhong (`TR26-261` / `arXiv:2610.27127`) formalization:

* `CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition`: width-`b` CNF
  closure `widthClosure` and short point-list partition (`exists_pointList_partition`,
  `exists_pointList_partition_eps`).
* `CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.MassTransfer`: width-`b` CNF
  mass `cnfMass`, Chukhin's random-restriction mass transfer lemma
  (`expect_cnfMass_restrict_le_one`, `expect_cnfMass_restrict_le_one_of_le`), and shallow-wire CNF
  conversion (`exists_cnf_of_wire_depth_le`).
* `CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness`: Goldreich–Tal
  trilinear function `goldreichTal` and simultaneous exponential correlation hardness against all
  width-`b` CNFs (`exists_bad_z_widthCNF_le`).
* `CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound`: depth-`d` `AC⁰` size
  lower bound `2 ^ (c_d * (n * log n) ^ (1 / (d - 1)))` for every constant depth `d ≥ 3`
  (`exists_two_rpow_le_size_goldreichTal_depthWith`,
  `exists_two_rpow_le_size_goldreichTal_depth`, `goldreichTal_notMem_AC0`).

## References

* [N. Chukhin, *Breaking the Parity Barrier for Constant-Depth Circuits*][Chukhin2026]
* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/
