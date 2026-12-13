/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 6 for matched-pair Gaussian majorant

Shard 6 of 8: subdivision proofs for 4 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 68 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox6b0` ..
  `midBox6b3`: intermediate sub-boxes for shard 6.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_6_0` ..
  `midCert_6_3`: the intermediate sub-boxes of shard 6 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, (-2536963), (-1392578)⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.split 4, .ext .unit 3 1 10 1 3 5 14942 0 10949, .ext .unit 3 1 5 1 3 5 15411 0 9744]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-1392578), (-248194)⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.split 4, .split 5, .split 0, .split 5, .ext .corr 2 1 10 1 3 10 14473 0 10457,
     .ext .corr 2 1 10 1 3 10 14473 0 10457, .split 5, .ext .unit 3 1 10 1 3 10 12905 0 11623,
     .split 1, .ext .corr 3 1 10 1 3 10 12905 0 12107, .ext .corr 3 2 10 1 3 10 13186 0 11118,
     .split 3, .split 0, .split 5, .ext .det 2 1 10 1 2 10 14160 0 10318, .split 1,
     .ext .det 2 1 10 1 2 10 14160 0 10747, .ext .det 2 2 10 1 2 10 14160 0 9869, .split 5,
     .ext .det 3 1 10 1 2 10 12748 0 11435, .split 1, .ext .det 3 1 10 1 2 10 12748 0 11910,
     .ext .det 3 2 10 1 2 10 13030 0 10940, .split 0, .split 5,
     .ext .det 2 1 5 1 3 10 14942 0 10702, .split 1, .ext .det 2 1 5 1 3 10 14942 0 11151, .split 3,
     .int .det 2 2 5 1 3 10 12890 0 10104, .ext .det 2 2 5 1 3 10 14942 0 10395, .split 5,
     .ext .det 3 1 5 1 3 10 13140 0 11957, .split 3, .ext .det 3 1 5 1 3 10 13140 0 11770,
     .ext .det 3 1 5 1 3 10 13140 0 12191, .split 5, .split 4, .split 3, .split 0,
     .ext .corr 2 1 10 1 2 5 14629 0 9556, .ext .unit 3 1 10 1 2 5 12983 0 10607, .clamp,
     .ext .corr 3 1 5 1 3 10 14942 0 10454, .ext .unit 3 1 5 1 2 5 15098 0 9488, .split 3, .split 5,
     .split 0, .ext .corr 2 1 5 1 2 5 15098 0 9240, .ext .corr 3 1 5 1 2 5 13217 0 10265, .split 1,
     .ext .det 3 1 5 1 2 5 15098 0 10207, .split 0, .ext .det 2 2 5 1 2 5 12968 0 8745,
     .ext .det 3 2 5 1 2 5 13499 0 9718, .split 4, .split 5, .ext .det 3 1 5 1 3 10 13140 0 10454,
     .ext .det 3 1 5 1 2 10 14629 0 10454, .clamp, .ext .det 3 1 5 1 2 10 14629 0 9733]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 2500250, 5000500, (-1392578), (-248194)⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.split 4, .split 5, .split 0, .split 3, .split 5, .ext .corr 2 1 5 2 3 5 12910 0 10208,
     .ext .corr 2 1 5 2 3 5 12910 0 10208, .split 5, .ext .corr 2 1 5 1 10 5 15695 0 10632,
     .split 1, .ext .corr 2 1 5 1 10 10 12751 0 11087, .ext .corr 2 2 5 1 10 10 13032 0 10158,
     .split 1, .split 5, .ext .corr 3 1 5 1 3 5 13374 0 12014, .split 3,
     .ext .corr 3 1 5 2 3 5 13441 0 11797, .ext .corr 3 1 5 1 10 10 13282 0 12404, .split 5,
     .ext .unit 3 2 5 1 3 5 13655 0 11015, .ext .corr 3 2 5 1 3 5 0 0 11015, .split 3, .split 0,
     .split 5, .ext .det 2 1 5 2 3 5 12910 0 10208, .split 4, .ext .det 2 1 5 2 3 5 12910 0 10432,
     .ext .det 2 1 5 2 3 5 12910 0 9954, .split 5, .ext .det 3 1 5 2 3 5 13441 0 11319,
     .ext .det 3 1 5 2 3 5 11337 0 11319, .split 0, .split 5, .split 1,
     .ext .det 2 1 5 1 3 10 12609 0 11087, .ext .det 2 2 5 1 3 10 12890 0 10158, .split 5,
     .ext .det 2 1 5 1 3 10 12609 0 10632, .split 4, .ext .det 2 1 5 2 3 10 12676 0 10865,
     .ext .det 2 1 13 1 3 10 13007 0 10368, .split 1, .split 5,
     .ext .det 3 1 5 1 3 10 13140 0 12404, .ext .det 3 1 5 1 3 10 11337 0 12404,
     .ext .det 3 2 5 1 3 10 0 0 11365, .split 0, .split 5, .split 5,
     .ext .unit 2 1 5 1 3 5 15411 0 9127, .split 3, .split 1, .ext .corr 2 1 5 1 3 5 12843 0 9471,
     .ext .corr 2 2 5 1 3 5 15411 0 8485, .split 4, .ext .corr 2 1 13 1 3 5 13242 0 9739,
     .ext .corr 2 1 13 1 3 5 13242 0 8948, .split 3, .split 5, .split 1,
     .ext .det 2 1 5 1 2 5 12687 0 9471, .ext .corr 2 2 5 1 2 5 15098 0 8485, .split 1,
     .ext .det 2 1 5 1 2 5 12687 0 9471, .ext .det 2 2 5 1 2 5 12968 0 8485, .split 4, .split 5,
     .ext .det 2 1 13 1 3 5 13242 0 9739, .ext .det 2 1 13 1 3 5 13242 0 9739, .split 2,
     .ext .det 2 1 13 1 3 5 13242 0 9023, .ext .det 2 1 13 1 3 5 13242 0 8867, .split 1, .split 5,
     .split 4, .split 3, .ext .corr 3 1 5 1 3 5 13374 0 10901, .ext .corr 3 1 5 1 3 5 13374 0 11461,
     .ext .unit 3 1 5 1 3 5 13374 0 10302, .split 2, .split 0, .split 3,
     .ext .det 3 1 5 1 2 5 13217 0 10303, .ext .det 3 1 13 1 3 5 0 0 10790,
     .ext .corr 3 1 5 1 2 5 0 0 11128, .ext .corr 3 1 13 1 3 5 0 0 10653,
     .ext .unit 3 2 5 1 3 5 0 0 9612]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 86248624,
   0, 1250124, 2500250, 3750374, (-248194), 896446⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.split 5, .split 0, .split 1, .split 4, .split 4, .split 1,
     .int .det 2 1 10 2 2 10 7147 7147 11232, .int .det 2 1 10 2 2 10 7147 7147 10821,
     .int .det 2 1 10 2 2 10 7147 7147 10847, .split 4, .int .det 2 1 5 2 2 10 7381 7381 10641,
     .int .det 2 1 5 1 2 10 7314 7314 10410, .split 4, .split 2, .split 3, .split 0,
     .int .det 0 2 10 2 2 10 6302 6302 9839, .int .det 2 2 10 2 2 10 6283 6283 10305, .split 5,
     .int .det 2 2 10 1 2 10 7080 7080 10151, .int .det 2 2 10 2 2 10 0 14293 10151, .split 3,
     .int .det 2 2 10 2 2 10 6283 6283 10023, .split 4, .int .det 2 2 5 2 3 10 6479 6479 10211,
     .int .det 2 2 5 2 2 10 6400 6400 10010, .split 3, .split 2,
     .int .det 2 2 10 2 2 10 6283 6283 9635, .int .det 2 2 5 2 2 10 6400 6400 9570, .split 4,
     .split 2, .int .det 2 2 5 1 2 10 6367 6367 9836, .int .det 2 2 5 2 2 10 6400 6400 9781,
     .int .det 2 2 5 1 2 10 6367 6367 9559, .split 4, .split 0, .split 3,
     .int .det 3 1 10 2 2 10 6408 6408 11293, .split 4, .int .det 3 1 10 2 2 10 6408 6408 11505,
     .int .det 3 1 5 2 2 10 6525 6525 11304, .split 1, .int .det 3 1 10 2 2 10 6408 6408 12479,
     .ext .det 3 2 10 2 2 10 0 0 11497, .split 1, .split 0, .split 2,
     .int .det 3 1 5 1 2 10 6491 6491 11383, .int .det 3 1 5 2 2 10 6525 6525 11321,
     .int .det 3 1 5 2 2 10 6525 6525 12020, .split 2, .split 0,
     .int .det 3 2 5 1 2 10 6632 6632 10423, .ext .det 3 2 5 1 2 10 0 0 11037,
     .ext .det 3 2 5 2 2 10 0 0 10650, .split 0, .split 5, .split 4,
     .int .det 2 1 5 2 2 10 0 12519 10518, .ext .det 2 1 5 2 2 10 0 14763 10092,
     .ext .corr 2 1 5 2 2 10 0 14763 10318, .split 5, .split 4,
     .ext .det 3 1 5 2 2 10 0 13050 11653, .ext .det 3 1 5 2 2 10 0 13050 11190, .split 1,
     .ext .corr 3 1 5 2 2 10 0 13050 11910, .ext .corr 3 2 5 2 2 10 0 13331 10940]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 84998500, 86248624,
   1250124, 2500250, 2500250, 3750374, (-248194), 896446⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.split 5, .split 1, .split 4, .split 3, .split 1, .split 0, .clamp,
     .int .det 0 1 5 1 3 10 7471 7471 11149, .int .det 2 1 5 1 3 10 7471 7471 11704, .split 2,
     .clamp, .int .det 2 1 5 1 2 3 7172 7172 11002, .split 5, .split 0,
     .int .det 0 1 5 1 3 10 6323 6323 10719, .int .det 2 1 5 1 3 10 6304 6304 11253,
     .int .det 2 1 5 2 3 10 0 15075 10977, .split 5, .split 1,
     .int .det 2 1 5 1 3 3 7329 7329 11752, .int .det 2 1 5 1 3 3 7329 7329 11310, .split 1,
     .int .det 2 1 5 1 3 3 0 14657 11752, .int .det 2 1 5 1 3 3 0 14657 11310, .split 3, .split 4,
     .int .det 2 1 5 1 2 10 7314 7314 10899, .int .det 2 1 5 1 2 10 7314 7314 10662, .split 5,
     .split 2, .ext .det 2 1 5 1 3 10 7471 7471 11115, .int .det 2 1 5 1 3 10 7471 7471 11083,
     .split 3, .int .det 2 1 5 1 2 10 0 14629 11008, .int .det 2 1 5 1 3 3 0 14657 11200, .split 4,
     .split 3, .split 2, .split 5, .split 0, .int .det 0 2 5 1 3 10 6464 6464 10089,
     .int .det 2 2 5 1 3 10 6445 6445 10591, .split 0, .int .det 0 2 5 1 2 3 0 14344 10089,
     .int .det 2 2 5 1 2 3 0 12591 10591, .split 5, .int .det 2 2 5 1 3 10 6445 6445 10302,
     .split 0, .int .det 0 2 5 2 3 10 0 12995 10060, .int .det 2 2 5 2 3 10 0 12957 10562, .split 2,
     .split 5, .split 0, .int .det 0 2 5 1 3 3 6393 6393 10359,
     .int .det 2 2 5 1 3 3 6374 6374 10902, .split 0, .int .det 0 2 5 1 3 3 0 14657 10359,
     .int .det 2 2 5 1 3 3 0 12748 10902, .split 5, .split 0,
     .int .det 0 2 5 1 3 10 6464 6464 10344, .int .det 2 2 5 1 3 10 6445 6445 10889, .split 3,
     .int .det 2 2 5 1 3 3 0 12748 10518, .int .det 2 2 5 1 3 3 0 12748 10704, .split 3, .split 5,
     .split 2, .int .det 2 2 5 1 2 10 6367 6367 9890, .int .det 2 2 5 1 3 10 6445 6445 9837,
     .split 4, .int .det 2 2 5 1 2 10 0 14629 9988, .int .det 2 2 5 1 2 10 0 12734 9733, .split 2,
     .split 5, .int .det 2 2 5 1 3 10 6445 6445 10167, .int .det 2 2 5 1 2 3 0 14344 10167,
     .split 5, .split 0, .int .det 0 2 5 1 3 10 6464 6464 9874,
     .ext .det 2 2 5 1 3 10 6445 6445 10399, .split 4, .int .det 2 2 5 1 3 10 0 12890 10258,
     .int .det 2 2 13 1 3 10 0 13288 9988, .split 1, .split 2, .schur false, .split 1, .clamp,
     .ext .det 2 1 5 1 3 10 0 14942 11355, .split 5, .split 4, .ext .det 2 1 5 2 3 3 0 14791 11123,
     .ext .det 2 1 5 1 2 10 0 14629 10677, .clamp, .ext .corr 2 1 5 2 2 3 0 14478 10914, .split 5,
     .split 4, .split 3, .ext .det 2 2 5 2 2 3 0 14478 10317, .int .det 2 2 5 1 3 3 0 14657 10614,
     .split 5, .ext .det 2 2 5 1 2 10 0 14629 9991, .ext .corr 2 2 5 1 2 10 0 14629 9991, .split 4,
     .ext .corr 2 2 5 2 2 3 0 14478 10450, .ext .corr 2 2 5 1 2 3 0 14344 9991]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 84998500, 86248624,
   1250124, 2500250, 2500250, 3750374, (-248194), 896446⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.split 5, .split 1, .split 4, .split 3, .split 0, .split 5,
     .int .det 3 1 5 1 3 10 6570 6570 12120, .int .det 3 1 5 1 3 10 0 13140 12120, .split 2,
     .int .det 3 1 5 1 2 3 6420 6420 12879, .ext .det 3 1 5 2 3 10 5669 5669 12858, .split 0,
     .split 5, .split 2, .int .det 3 1 5 1 3 3 6499 6499 12534,
     .int .det 3 1 5 1 3 10 6570 6570 12532, .split 2, .int .det 3 1 5 1 3 3 0 12997 12534,
     .int .det 3 1 5 1 3 3 0 12997 12532, .split 2, .int .det 3 1 5 1 3 3 6499 6499 13361,
     .int .det 3 1 5 1 3 3 0 0 13365, .split 3, .split 0, .split 2,
     .int .det 3 1 5 1 2 10 6491 6491 11694, .int .det 3 1 5 1 2 10 6491 6491 11646,
     .int .det 3 1 5 1 2 10 6491 6491 12396, .split 0, .split 5,
     .int .det 3 1 5 1 3 10 6570 6570 12068, .split 2, .ext .det 3 1 5 1 2 3 0 14344 12082,
     .int .det 3 1 5 1 3 10 0 13140 12054, .split 2, .int .det 3 1 5 1 2 3 6420 6420 12883,
     .int .det 3 1 5 1 3 10 0 0 12860, .split 2, .split 0, .split 4, .split 3, .split 2,
     .int .det 3 2 5 1 2 3 6561 6561 11180, .int .det 3 2 5 1 3 10 0 0 11167, .split 3,
     .int .det 3 2 5 1 3 3 6639 6639 11432, .int .det 3 2 5 1 3 3 6639 6639 11656, .split 3,
     .int .det 3 2 5 1 2 10 6632 6632 10703, .split 3, .int .det 3 2 5 1 2 10 6632 6632 10951,
     .int .det 3 2 5 1 3 3 6639 6639 11165, .split 4, .ext .det 3 2 5 1 3 3 0 0 12057,
     .ext .det 3 2 5 1 2 10 0 0 11553, .split 0, .ext .det 3 2 5 1 3 10 0 0 11080,
     .ext .det 3 2 5 1 3 10 0 0 11791, .split 1, .split 5, .split 4, .split 5,
     .ext .det 3 1 5 1 3 3 0 12997 12678, .ext .corr 3 1 5 1 3 3 0 12997 12678, .split 3,
     .ext .det 3 1 5 1 2 10 0 12983 12017, .split 0, .ext .corr 3 1 5 1 2 3 0 12841 12068,
     .ext .corr 3 1 5 1 2 3 0 12841 12872, .split 4, .ext .corr 3 1 5 2 2 3 0 14478 12678, .split 0,
     .ext .corr 3 1 5 1 2 3 0 12841 11848, .ext .corr 3 1 5 1 2 3 0 12841 12607, .split 5, .split 4,
     .split 3, .ext .det 3 2 5 2 2 3 0 13189 11490, .split 2, .ext .corr 3 2 5 1 3 3 0 13279 11901,
     .int .corr 3 2 5 1 3 3 0 13279 11894, .split 3, .ext .corr 3 2 5 1 2 10 0 13264 10995,
     .split 0, .ext .corr 3 2 5 1 2 3 0 14344 11034, .ext .corr 3 2 5 1 2 3 0 13122 11769, .split 4,
     .split 0, .ext .corr 3 2 5 2 2 3 0 13189 11327, .ext .corr 3 2 5 2 2 3 0 13189 12049, .split 0,
     .ext .corr 3 2 5 1 2 3 0 14344 10836, .ext .corr 3 2 5 1 2 3 0 13122 11532]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 3750374, 5000500, (-248194), 896446⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.split 3, .split 5, .split 1, .split 4, .int .det 2 1 5 1 2 10 7314 7314 10013,
     .ext .det 2 1 5 1 1 5 7482 7482 9376, .split 4, .split 4, .split 2,
     .ext .det 2 2 5 1 2 10 7314 7314 9269, .int .det 2 2 5 1 2 10 6367 6367 9183,
     .ext .det 2 2 5 1 2 10 7314 7314 8914, .split 2, .ext .det 2 2 5 1 1 5 6451 6451 8442,
     .ext .det 2 2 5 1 2 5 6484 6484 8304, .split 5, .split 4, .ext .det 2 1 5 1 2 10 0 14629 9556,
     .ext .corr 2 1 5 1 1 10 0 14495 8889, .split 1, .ext .corr 2 1 5 1 1 10 0 14495 9711,
     .ext .corr 2 2 5 1 1 10 0 14495 8745, .split 5, .split 1, .split 4, .split 3, .split 3,
     .int .det 2 1 5 1 2 10 7314 7314 10199, .int .det 2 1 5 1 2 10 7314 7314 10319, .split 5,
     .ext .det 2 1 5 1 2 10 7314 7314 10555, .split 3, .int .det 2 1 13 1 2 10 0 15425 10468,
     .int .det 2 1 13 1 2 10 0 15425 10651, .split 3, .split 4,
     .ext .det 2 1 5 1 2 10 7314 7314 9779, .ext .det 2 1 13 1 2 10 7712 7712 9417, .clamp,
     .split 3, .ext .det 2 1 13 1 2 10 0 15425 9802, .clamp, .ext .det 2 1 13 1 2 10 0 12850 9973,
     .split 4, .split 5, .split 3, .int .det 2 2 5 1 2 10 7314 7314 9291, .split 1,
     .ext .det 2 2 5 1 2 10 7314 7314 9817, .int .det 2 2 5 1 2 10 7314 7314 9293, .split 3,
     .split 3, .ext .det 2 2 5 1 2 10 0 14629 9241, .int .det 2 2 5 1 2 10 0 14629 9348, .split 2,
     .split 0, .ext .det 0 2 5 1 2 10 0 14629 9354, .int .det 2 2 5 1 2 10 0 14629 9854, .split 5,
     .split 0, .ext .det 0 2 13 1 2 10 0 13170 9279, .ext .det 2 2 13 1 2 10 0 13132 9779,
     .ext .det 2 2 13 1 2 10 0 13132 9519, .split 3, .split 2, .clamp,
     .ext .det 2 2 5 1 2 10 0 14629 8638, .split 5, .ext .det 2 2 13 1 2 10 6566 6566 8507,
     .split 0, .ext .det 0 2 13 1 2 10 0 13170 8298, .ext .det 2 2 13 1 2 10 0 13132 8731, .clamp,
     .split 5, .split 3, .ext .det 2 2 13 1 2 10 0 15425 8749, .clamp, .empty,
     .ext .corr 2 2 13 1 2 10 0 15425 8821, .split 1, .split 2, .schur false, .split 1, .clamp,
     .ext .corr 2 1 13 1 2 10 0 15425 10267, .split 5, .split 4,
     .ext .corr 2 1 13 1 2 10 0 15425 10115, .ext .corr 2 1 13 1 2 10 0 15425 9418, .clamp,
     .split 3, .ext .corr 2 1 13 1 2 10 0 15425 9656, .clamp, .ext .corr 2 1 6 1 2 10 0 15425 9945,
     .split 4, .split 5, .split 3, .ext .corr 2 2 5 1 2 10 0 14629 9291, .split 3,
     .ext .corr 2 2 13 1 2 10 0 15425 9481, .ext .corr 2 2 13 1 2 10 0 15425 9643, .split 1,
     .ext .corr 2 2 13 1 2 10 0 15425 9665, .ext .corr 2 2 13 1 2 10 0 15425 9150, .split 5,
     .split 3, .ext .corr 2 2 13 1 2 10 0 15425 8575, .split 2, .clamp, .empty,
     .ext .corr 2 2 13 1 2 10 0 15425 8758, .ext .unit 2 2 13 1 2 10 0 15425 8685]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 3750374, 5000500, (-248194), 896446⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 4, .split 1, .int .det 3 1 5 1 2 10 6491 6491 11264,
     .ext .det 3 2 5 1 2 10 6632 6632 10241, .int .det 3 1 5 1 2 10 6491 6491 10440, .split 2,
     .ext .det 3 1 5 1 1 5 6575 6575 9952, .ext .det 3 1 5 1 2 5 6609 6609 9812, .split 1, .split 5,
     .ext .corr 3 1 5 1 1 10 0 14495 10784, .ext .corr 3 1 5 1 1 10 0 12916 10784, .split 5,
     .split 4, .ext .corr 3 2 5 1 2 10 0 13264 10076, .ext .corr 3 2 5 1 1 10 0 13197 9317,
     .split 0, .ext .corr 3 2 5 1 1 10 0 14495 9446, .ext .corr 3 2 5 1 1 10 0 13197 10013,
     .split 5, .split 1, .split 4, .split 3, .split 0, .split 2,
     .int .det 3 1 5 1 2 10 6491 6491 11146, .int .det 3 1 5 1 2 10 6491 6491 11066,
     .int .det 3 1 5 1 2 10 6491 6491 11803, .split 2, .clamp, .split 0,
     .int .det 3 1 5 1 2 10 0 12983 11516, .ext .det 3 1 5 1 2 10 0 12983 12285, .split 5,
     .ext .det 3 1 13 1 3 10 6769 6769 11822, .split 4, .int .det 3 1 13 1 2 10 0 13381 11988,
     .ext .det 3 1 13 1 2 10 0 13381 11646, .split 3, .split 2, .clamp,
     .ext .det 3 1 5 1 2 10 7314 7314 10787, .split 0, .ext .det 3 1 13 1 2 10 6691 6691 10349,
     .ext .det 3 1 13 1 2 10 0 0 11008, .clamp, .split 2, .clamp, .empty, .split 5,
     .ext .det 3 1 13 1 2 10 0 13381 11060, .ext .corr 3 1 13 1 2 10 0 13381 11060, .split 2,
     .split 4, .split 0, .split 3, .int .det 3 2 5 1 2 10 6632 6632 10109, .clamp, .split 1,
     .ext .det 3 2 5 1 2 10 0 13264 10718, .ext .det 3 2 5 1 2 10 0 0 10153,
     .ext .det 3 2 5 1 2 10 0 0 10919, .split 3, .split 0, .ext .det 3 2 5 1 2 10 6632 6632 9369,
     .ext .det 3 2 5 1 2 10 0 0 9965, .clamp, .empty, .split 4, .ext .det 3 2 13 1 2 10 0 0 10490,
     .ext .corr 3 2 13 1 2 10 0 0 9671, .split 1, .split 5, .split 4, .split 3,
     .ext .corr 3 1 5 1 2 10 0 12983 11440, .split 2, .ext .corr 3 1 13 1 2 10 0 13381 11882,
     .ext .corr 3 1 13 1 2 10 0 13381 11822, .split 5, .ext .corr 3 1 13 1 2 10 0 15425 10900,
     .ext .corr 3 1 13 1 2 10 0 15425 10900, .split 3, .split 0,
     .ext .corr 3 1 13 1 2 10 0 13381 10778, .ext .corr 3 1 13 1 2 10 0 13381 11457,
     .ext .unit 3 1 13 1 2 10 0 15425 11503, .split 4, .split 5, .split 3, .split 2,
     .ext .corr 3 2 5 1 2 10 0 13264 10412, .ext .corr 3 2 13 1 2 10 0 0 10323, .split 5,
     .ext .corr 3 2 13 1 2 10 0 13662 10737, .ext .corr 3 2 13 1 2 10 0 13662 10737, .split 3,
     .ext .corr 3 2 13 1 2 10 0 13662 10369, .ext .unit 3 2 13 1 2 10 0 13662 10737, .split 5,
     .split 3, .split 2, .ext .corr 3 2 13 1 2 10 0 13662 9654, .ext .corr 3 2 13 1 2 10 0 0 9517,
     .split 2, .clamp, .empty, .split 0, .ext .corr 3 2 13 1 2 10 0 13662 9551,
     .ext .unit 3 2 13 1 2 10 0 0 10206, .ext .unit 3 2 13 1 2 10 0 13662 9739]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 86248624, 87498750,
   0, 1250124, 2500250, 3750374, (-248194), 896446⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.split 5, .split 1, .split 4, .split 3, .split 2, .int .det 2 1 5 2 2 10 6260 6260 10841,
     .int .det 2 1 5 3 3 5 0 0 10792, .split 2, .split 0, .int .det 0 1 5 2 3 10 6357 6357 10697,
     .int .det 2 1 5 2 3 10 6338 6338 11212, .int .det 2 1 5 2 3 10 6338 6338 10902, .split 3,
     .int .det 2 1 5 2 2 5 6377 6377 10358, .split 2, .int .det 2 1 5 2 2 10 6260 6260 10495,
     .int .det 2 1 5 2 3 5 6455 6455 10424, .split 2, .split 4, .int .det 2 2 5 2 3 10 0 0 10012,
     .ext .det 2 2 5 2 2 5 0 0 9531, .ext .det 2 2 5 2 3 5 0 0 9723, .split 1, .split 5, .split 2,
     .ext .det 2 1 5 2 2 10 0 14763 10669, .ext .det 2 1 5 2 3 10 0 12676 10610,
     .ext .corr 2 1 5 2 2 10 0 14763 10640, .split 2, .split 5, .split 0,
     .ext .det 0 2 5 2 2 10 0 12838 9565, .ext .det 2 2 5 2 2 10 0 0 10024,
     .ext .corr 2 2 5 2 2 10 0 12801 9787, .ext .corr 2 2 5 2 2 10 0 0 9723]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 2500250, 3750374, (-248194), 896446⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.split 1, .split 5, .split 4, .split 3, .split 2, .split 5, .split 0,
     .int .det 0 1 5 2 3 10 6357 6357 10902, .int .det 2 1 5 2 3 10 6338 6338 11447, .split 0,
     .int .det 0 1 5 2 3 10 0 12714 10902, .int .det 2 1 5 2 3 10 0 12676 11447, .split 4,
     .int .det 2 1 5 2 3 10 6338 6338 11237, .int .det 2 1 5 2 3 10 6338 6338 11022, .split 2,
     .split 5, .split 0, .int .det 0 1 5 1 3 10 6323 6323 11233,
     .int .det 2 1 5 1 3 10 6304 6304 11829, .split 0, .split 1,
     .int .det 0 1 5 2 3 10 0 12714 11449, .int .det 0 1 5 2 3 10 0 12714 11013,
     .int .det 2 1 5 2 3 10 0 12676 11829, .split 0, .split 1, .split 2, .split 3,
     .int .det 0 1 13 2 3 10 6556 6556 11338, .int .det 0 1 13 2 3 10 6556 6556 11555,
     .ext .det 0 1 13 2 10 10 0 0 11435, .ext .det 0 1 13 2 3 10 0 0 10999,
     .ext .det 2 1 13 2 3 10 0 0 11822, .split 3, .split 2, .split 4,
     .int .det 2 1 5 2 3 10 6338 6338 10831, .int .det 2 1 5 1 3 10 6304 6304 10573, .split 0,
     .split 4, .int .det 0 1 13 2 3 10 6556 6556 10521, .int .det 0 1 13 2 3 10 6556 6556 10251,
     .ext .det 2 1 13 2 3 10 0 0 10918, .split 2, .split 5, .split 3,
     .int .det 2 1 13 1 3 10 6504 6504 10947, .int .det 2 1 13 1 3 10 6504 6504 11155, .split 4,
     .int .det 2 1 13 1 3 10 0 13007 11175, .int .det 2 1 13 1 3 10 0 13007 10909, .split 0,
     .split 2, .split 4, .int .det 0 1 13 2 3 10 6556 6556 10870,
     .int .det 0 1 13 1 3 10 6522 6522 10596, .ext .det 0 1 13 2 3 10 0 0 10714,
     .ext .det 2 1 13 2 3 10 0 0 11305, .split 5, .split 4, .split 3,
     .int .det 2 1 5 2 3 10 0 12676 11150, .split 5, .ext .det 2 1 13 2 3 10 0 13074 11515,
     .ext .det 2 1 13 2 3 10 0 13074 11515, .split 3, .split 2,
     .ext .det 2 1 13 2 3 10 0 13074 10706, .ext .det 2 1 13 2 3 10 0 13074 10645, .split 5,
     .split 2, .ext .det 2 1 13 1 3 10 0 13007 11046, .ext .det 2 1 13 2 3 10 0 13074 11005,
     .split 2, .ext .corr 2 1 13 1 3 10 0 13007 11046, .ext .corr 2 1 13 2 3 10 0 13074 11005,
     .split 4, .split 3, .ext .corr 2 1 13 2 3 10 0 13074 11150, .split 2,
     .ext .corr 2 1 13 2 3 3 0 12932 11520, .ext .corr 2 1 13 2 3 10 0 13074 11510, .split 3,
     .ext .corr 2 1 13 2 3 10 0 13074 10676, .split 3, .ext .corr 2 1 13 2 3 10 0 15872 10924,
     .ext .corr 2 1 13 2 3 10 0 15872 11139, .split 2, .split 5, .split 1, .split 0, .split 2,
     .split 1, .split 0, .split 2, .split 4, .int .det 0 2 5 2 3 10 0 0 10389,
     .int .det 0 2 5 1 3 10 0 0 9927, .ext .det 0 2 5 1 3 10 0 0 10163,
     .ext .det 0 2 5 1 3 10 0 0 10414, .ext .det 0 2 5 1 3 10 0 0 10059,
     .ext .det 0 2 5 2 3 10 0 0 10155, .ext .det 2 2 5 2 3 10 0 0 10690,
     .ext .det 2 2 5 2 3 10 0 0 9934, .split 5, .split 4, .split 3,
     .ext .det 2 2 5 2 3 10 0 12957 10270, .split 0, .int .det 0 2 13 2 3 10 0 13393 10327,
     .ext .det 2 2 13 2 3 10 0 0 10875, .split 0, .split 5, .ext .det 0 2 13 2 3 10 0 13393 9671,
     .ext .corr 0 2 13 2 3 10 0 13393 9671, .ext .corr 2 2 13 2 3 10 0 0 10173, .split 4, .split 0,
     .ext .corr 0 2 13 2 3 10 0 13393 10162, .ext .corr 2 2 13 2 3 10 0 13355 10684, .split 5,
     .ext .corr 2 2 13 2 3 10 0 13355 9913, .ext .corr 2 2 13 2 3 10 0 13355 9913, .split 1,
     .split 0, .split 4, .ext .corr 0 2 13 2 3 10 0 0 10363, .split 3,
     .ext .corr 0 2 13 2 3 10 0 0 9712, .ext .corr 0 2 13 2 3 10 0 0 10021,
     .ext .corr 2 2 13 2 3 10 0 0 10649, .ext .corr 2 2 13 2 3 10 0 0 9889]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 2500250, 3750374, (-248194), 896446⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.split 1, .split 3, .split 2, .split 5, .ext .det 3 1 5 2 2 10 0 0 11828, .split 5,
     .ext .det 3 1 5 2 2 10 0 13050 11828, .ext .corr 3 1 5 2 2 10 0 13050 11828,
     .ext .corr 3 1 5 2 3 5 0 0 11765, .split 2, .split 5, .split 0, .split 4,
     .ext .det 3 1 5 2 3 10 0 0 12282, .split 1, .ext .det 3 1 13 1 3 10 0 0 12027,
     .ext .det 3 1 13 1 3 10 0 0 11536, .ext .det 3 1 5 2 3 10 0 0 12825, .split 0, .split 5,
     .split 3, .ext .det 3 1 5 2 3 10 0 13207 11852, .split 4,
     .ext .det 3 1 13 2 3 10 0 13605 12530, .ext .corr 3 1 13 1 3 10 0 13538 12023, .split 4,
     .ext .corr 3 1 13 2 3 10 0 13605 12282, .ext .corr 3 1 13 2 3 10 0 13605 11784, .split 4,
     .ext .corr 3 1 13 2 3 10 0 0 13071, .split 1, .ext .corr 3 1 13 2 3 10 0 0 12805,
     .ext .corr 3 1 13 2 3 10 0 0 12283, .split 4, .ext .corr 3 1 13 2 3 10 0 0 12643, .split 0,
     .ext .corr 3 1 13 2 3 10 0 0 11734, .ext .corr 3 1 13 2 3 10 0 0 12500, .split 3,
     .ext .corr 3 2 5 2 2 10 0 0 10819, .split 4, .ext .corr 3 2 13 2 3 10 0 0 11630,
     .ext .unit 3 2 13 2 3 10 0 0 11065]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨95710000, 96425000, 94280000, 94995000, 86248624, 87498750,
   0, 2500250, 3750374, 5000500, (-248194), 896446⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 4, .int .det 2 1 5 2 2 5 6377 6377 9972,
     .int .det 2 1 5 2 2 5 6377 6377 9648, .split 2, .ext .det 2 1 13 1 2 5 6542 6542 9167,
     .ext .det 2 1 13 2 2 5 0 0 9005, .split 5, .split 4, .ext .det 2 1 13 2 2 5 0 13152 9814,
     .ext .corr 2 1 13 2 2 5 0 13152 9089, .split 4, .ext .corr 2 1 13 2 2 5 0 13152 9814,
     .ext .corr 2 1 13 2 2 5 0 13152 9089, .split 5, .split 4, .split 3, .split 2, .split 4,
     .int .det 2 1 13 1 3 10 6504 6504 10284, .int .det 2 1 13 1 2 10 6425 6425 9962, .split 5,
     .ext .det 2 1 13 1 3 5 6621 6621 10027, .split 0, .ext .det 0 1 13 2 3 5 0 13346 9784,
     .ext .det 2 1 13 2 3 5 0 0 10288, .split 2, .split 5, .split 0,
     .ext .det 0 1 13 1 3 10 6522 6522 10184, .ext .det 2 1 13 1 3 10 6504 6504 10736, .split 5,
     .split 0, .ext .det 0 1 13 1 3 10 0 13045 10184, .ext .det 2 1 13 1 3 10 0 13007 10736,
     .ext .det 2 1 13 1 3 10 0 13007 10449, .split 0, .split 1, .split 5,
     .ext .det 0 1 13 1 3 10 6522 6522 10336, .split 2, .ext .det 0 1 13 1 3 10 0 13045 10357,
     .ext .det 0 1 13 1 3 10 0 0 10314, .ext .det 0 1 13 1 3 10 0 0 9858,
     .ext .det 2 1 13 1 3 10 0 0 10653, .split 3, .split 5, .ext .det 2 1 13 1 2 5 6542 6542 9334,
     .split 2, .ext .det 2 1 13 1 2 5 0 13085 9408, .split 0, .ext .det 0 1 13 1 2 5 0 13123 9025,
     .ext .det 2 1 13 1 2 5 0 0 9501, .split 5, .split 2, .ext .det 2 1 13 1 3 10 6504 6504 9707,
     .ext .det 2 1 13 1 3 5 6621 6621 9567, .split 2, .split 5,
     .ext .det 2 1 13 1 2 10 0 15425 9707, .ext .corr 2 1 13 1 2 10 0 12850 9707, .split 1,
     .split 4, .ext .det 2 1 13 1 3 5 0 13242 10038, .ext .corr 2 1 13 1 3 5 0 13242 9602,
     .ext .corr 2 1 13 1 3 5 0 0 9302, .split 4, .split 5, .split 3, .split 5,
     .ext .det 2 1 13 2 2 10 0 12917 10079, .ext .corr 2 1 13 2 2 10 0 12917 10079, .split 5,
     .split 2, .ext .corr 2 1 13 1 3 10 0 13007 10449, .ext .corr 2 1 13 1 3 10 0 13007 10366,
     .ext .corr 2 1 13 1 3 10 0 15738 10409, .split 3, .ext .corr 2 1 13 2 2 10 0 15559 10079,
     .split 4, .ext .corr 2 1 13 1 3 10 0 15738 10576, .ext .corr 2 1 13 1 3 10 0 15738 10232,
     .split 5, .split 3, .split 2, .ext .corr 2 1 13 1 2 10 0 12850 9408,
     .ext .corr 2 1 13 1 2 5 0 13085 9254, .split 5, .split 0,
     .ext .corr 0 1 13 1 2 10 0 15425 9388, .ext .corr 2 1 13 1 2 10 0 15425 9910,
     .ext .corr 2 1 13 1 2 10 0 15425 9640, .split 3, .ext .corr 2 1 13 1 2 10 0 15425 9334,
     .ext .unit 2 1 13 1 2 10 0 15425 9640]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95710000, 86248624, 87498750,
   0, 2500250, 3750374, 5000500, (-248194), 896446⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.split 2, .split 3, .split 5, .split 1, .ext .det 2 2 5 2 2 5 0 0 8812,
     .ext .det 2 2 5 2 2 5 0 0 8292, .split 4, .split 5, .ext .det 2 2 5 2 2 5 0 13035 8919,
     .ext .corr 2 2 13 2 2 10 0 13199 8919, .split 5, .ext .corr 2 2 13 2 2 5 0 13433 8148,
     .ext .corr 2 2 13 2 2 5 0 13433 8148, .split 5, .split 1, .split 0, .split 4, .split 3,
     .ext .det 0 2 13 1 2 10 0 0 9176, .split 2, .ext .det 0 2 13 1 3 10 0 0 9472,
     .ext .det 0 2 13 1 3 10 0 0 9428, .split 3, .ext .det 0 2 13 1 2 5 0 0 8418, .split 2,
     .ext .det 0 2 13 1 2 10 0 0 8706, .ext .corr 0 2 13 1 3 10 0 0 8634,
     .ext .corr 2 2 13 1 2 10 0 0 9413, .ext .corr 2 2 13 1 2 10 0 0 8623, .split 4, .split 5,
     .split 1, .split 3, .ext .corr 2 2 13 1 2 10 0 13132 9403, .split 0,
     .ext .corr 0 2 13 1 3 10 0 13326 9450, .ext .corr 2 2 13 1 3 10 0 0 9964,
     .ext .corr 2 2 13 1 2 10 0 0 9011, .split 3, .ext .corr 2 2 13 2 2 10 0 13199 9149,
     .ext .unit 2 2 13 1 2 10 0 15425 9434, .split 5, .split 3, .split 0,
     .ext .corr 0 2 13 1 2 10 0 13170 8150, .ext .corr 2 2 13 1 2 10 0 0 8580, .split 4,
     .ext .corr 2 2 13 1 2 10 0 15425 8840, .ext .corr 2 2 13 1 2 10 0 15425 8382,
     .ext .unit 2 2 13 1 2 10 0 13132 8474, .split 1, .split 3, .ext .corr 2 2 13 2 2 5 0 0 8668,
     .split 4, .split 3, .ext .corr 2 2 13 2 3 5 0 0 9295, .split 0,
     .ext .corr 0 2 13 1 3 10 0 0 9356, .ext .corr 2 2 13 1 3 10 0 0 9871,
     .ext .unit 2 2 13 1 2 5 0 0 8591, .ext .unit 2 2 13 2 2 5 0 0 8265]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 3750374, 5000500, (-248194), 896446⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 1, .split 2, .split 3, .split 5, .ext .det 3 1 5 2 2 5 0 0 10599, .split 5, .split 0,
     .ext .corr 3 1 13 2 2 5 0 13683 10303, .ext .corr 3 1 13 2 2 5 0 0 10921,
     .ext .corr 3 1 13 2 2 5 0 13683 10599, .split 0, .split 5, .split 3,
     .ext .det 3 1 13 1 2 5 0 0 10615, .split 4, .ext .det 3 1 13 1 3 10 0 0 11384,
     .ext .corr 3 1 13 1 2 10 0 0 10590, .split 4, .split 5, .split 1,
     .ext .corr 3 1 13 1 2 10 0 13381 11412, .ext .corr 3 1 13 1 2 10 0 0 10898,
     .ext .corr 3 1 13 1 2 10 0 13381 11158, .split 5, .split 1,
     .ext .corr 3 1 13 1 2 10 0 13381 10649, .ext .corr 3 1 13 1 2 10 0 0 10103,
     .ext .unit 3 1 13 1 2 10 0 13381 10380, .split 4, .split 3, .ext .corr 3 1 13 1 2 10 0 0 11671,
     .ext .unit 3 1 13 1 3 10 0 0 12159, .ext .unit 3 1 13 1 2 10 0 0 11068, .split 3,
     .ext .corr 3 1 13 2 2 5 0 0 10456, .split 4, .split 0, .ext .unit 3 1 13 2 3 10 0 0 11065,
     .ext .unit 3 1 13 2 3 10 0 0 11796, .ext .unit 3 1 13 1 2 5 0 0 10557, .split 3,
     .ext .unit 3 2 13 2 2 5 0 0 9442, .ext .unit 3 2 13 1 2 10 0 0 9918]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, 896446, 2041087⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 4, .split 5, .split 2, .split 5, .split 0, .split 3,
     .ext .corr 2 1 5 2 2 10 0 14763 10318, .split 1, .schur false,
     .ext .unit 2 2 5 2 2 3 0 14478 10234, .split 3, .ext .corr 3 1 5 2 2 10 0 13050 11435,
     .split 1, .ext .unit 3 1 5 2 2 3 0 14478 12458, .ext .unit 3 2 5 2 2 3 0 13189 11435,
     .ext .unit 3 1 5 2 2 3 0 14478 10995, .split 0, .split 3, .split 5, .split 1,
     .ext .corr 2 1 5 3 2 10 0 12676 10640, .ext .corr 2 2 5 3 2 10 0 15076 9756,
     .ext .unit 2 1 13 3 2 10 0 13074 10208, .split 5, .split 1, .split 4, .split 0,
     .ext .corr 0 1 13 2 3 10 0 13112 11039, .ext .corr 2 1 13 2 3 10 0 13074 11608, .split 3,
     .ext .corr 2 1 13 2 2 10 0 12917 10676, .ext .unit 2 1 13 2 3 10 0 15872 11026, .split 4,
     .split 5, .ext .corr 2 2 13 2 3 10 0 13355 10400, .ext .corr 2 2 13 2 3 10 0 13355 10400,
     .split 2, .ext .unit 2 2 13 2 2 10 0 13199 9913, .ext .unit 2 2 13 2 3 10 0 13355 9852,
     .ext .unit 2 1 13 2 3 10 0 15872 10632, .split 5, .split 3, .split 1,
     .ext .corr 3 1 5 3 2 10 0 13207 11797, .ext .unit 3 2 5 3 2 10 0 0 10819, .split 4, .split 2,
     .ext .unit 3 1 13 2 3 3 0 13462 12160, .ext .unit 3 1 13 2 3 10 0 13605 12141,
     .ext .unit 3 1 13 2 3 10 0 13605 11606, .ext .unit 3 1 13 2 2 10 0 13448 11525,
     .ext .unit 3 1 13 2 2 3 0 13306 10949, .split 5, .split 2, .split 3,
     .ext .unit 3 1 5 2 1 10 0 14629 9714, .ext .unit 3 1 13 1 2 10 0 15425 10113, .split 4,
     .split 5, .split 0, .split 3, .ext .unit 2 1 13 2 2 5 0 16028 9350,
     .ext .unit 2 1 13 2 2 10 0 15559 9739, .ext .unit 3 1 13 2 2 10 0 13448 10578,
     .ext .unit 3 1 13 2 2 10 0 13448 9992, .ext .unit 3 1 13 2 2 10 0 15559 9191,
     .ext .unit 3 1 13 2 1 10 0 15425 9744]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, (-2536180), (-1392174)⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.split 4, .split 0, .ext .unit 1 3 10 1 3 5 14942 0 7152, .ext .unit 2 3 10 1 3 5 13421 0 7719,
     .ext .unit 1 3 5 1 3 5 15411 0 6110]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-1392174), (-248168)⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.split 4, .split 5, .split 1, .split 0, .clamp, .ext .corr 1 2 10 1 3 10 14473 0 7660,
     .split 5, .ext .corr 2 2 10 1 3 10 14473 0 8261, .ext .corr 2 2 10 1 3 10 14473 0 8261,
     .split 5, .ext .unit 1 3 10 1 3 10 12905 0 6972, .split 3,
     .ext .corr 1 3 10 1 3 10 12905 0 6901, .split 0, .ext .corr 1 3 5 1 3 10 13140 0 6832,
     .ext .corr 2 3 5 1 3 10 13421 0 7391, .split 1, .split 3, .split 5,
     .ext .det 1 2 10 1 2 10 14160 0 7862, .split 0, .ext .det 1 2 10 1 2 10 14160 0 7585,
     .ext .det 2 2 10 1 2 10 14160 0 8170, .split 5, .ext .det 1 2 5 1 3 10 14942 0 8088, .split 0,
     .ext .det 1 2 5 1 3 10 14942 0 7789, .split 4, .int .det 2 2 5 1 3 10 12890 0 8641,
     .ext .det 2 2 5 1 3 10 12890 0 8173, .split 3, .split 5, .split 0,
     .ext .det 1 3 10 1 2 10 12748 0 6656, .ext .corr 2 3 10 1 2 10 13030 0 7173, .split 0,
     .ext .det 1 3 10 1 2 10 14160 0 6656, .ext .det 2 3 10 1 2 10 13030 0 7173, .split 5, .split 0,
     .ext .det 1 3 5 1 3 10 13140 0 6832, .ext .det 2 3 5 1 3 10 13421 0 7391, .split 4, .split 0,
     .ext .det 1 3 5 1 3 10 13140 0 7064, .ext .det 2 3 5 1 3 10 13421 0 7636,
     .ext .det 1 3 5 1 3 10 13140 0 6823, .split 1, .split 5, .split 0, .clamp,
     .ext .corr 1 2 5 1 2 5 15098 0 6538, .split 4, .ext .unit 2 2 5 1 2 5 15098 0 7430,
     .ext .unit 2 2 5 1 2 5 15098 0 6679, .split 3, .split 5, .split 0,
     .ext .corr 1 2 5 1 2 5 15098 0 6474, .ext .corr 2 2 5 1 2 5 15098 0 6999, .split 0,
     .ext .det 1 2 5 1 2 5 15098 0 6474, .ext .det 2 2 5 1 2 5 15098 0 6999, .split 4, .split 0,
     .ext .det 1 2 5 1 2 10 14629 0 6988, .ext .det 2 2 5 1 2 10 14629 0 7574, .clamp,
     .ext .det 1 2 5 1 2 10 12452 0 6521, .split 3, .split 5, .ext .unit 1 3 5 1 2 5 13217 0 5587,
     .split 4, .split 5, .ext .corr 1 3 5 1 2 5 13217 0 5986, .ext .det 1 3 5 1 2 5 13217 0 5986,
     .split 5, .split 0, .ext .unit 1 3 5 1 2 5 15098 0 4921, .ext .unit 2 3 5 1 2 5 13499 0 5349,
     .split 0, .ext .corr 1 3 5 1 2 5 15098 0 4921, .ext .corr 2 3 5 1 2 5 13499 0 5349, .split 4,
     .split 2, .clamp, .ext .det 1 3 5 1 2 10 12983 0 6207, .splitAt 5 (-749146),
     .ext .unit 1 3 5 1 3 10 13140 0 6099, .split 0, .ext .det 1 3 5 1 3 10 13140 0 5860,
     .ext .det 2 3 5 1 3 10 0 0 6365, .clamp, .split 0, .ext .det 1 3 5 1 2 10 12983 0 5051,
     .ext .det 2 3 5 1 2 10 13264 0 5511]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 86248624, 87498750,
   0, 2500250, 2500250, 5000500, (-1392174), (-248168)⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.split 4, .split 1, .split 5, .split 3, .split 5, .split 0,
     .ext .corr 1 2 5 2 3 5 12910 0 7471, .ext .corr 2 2 5 2 3 5 13192 0 8051, .split 0,
     .ext .corr 1 2 5 2 3 5 12910 0 7471, .ext .corr 2 2 5 2 3 5 13192 0 8051, .split 0, .split 4,
     .ext .corr 1 2 5 1 10 10 15226 0 7928, .ext .corr 1 2 5 1 3 5 15411 0 7429, .split 5,
     .ext .corr 2 2 5 1 10 5 13267 0 8328, .ext .corr 2 2 5 1 10 10 13032 0 8328, .split 3,
     .split 5, .split 0, .ext .det 1 2 5 2 3 5 12910 0 7471, .ext .det 2 2 5 2 3 5 13192 0 8051,
     .split 4, .ext .det 1 2 5 2 3 5 12910 0 7978, .ext .det 1 2 5 2 3 5 12910 0 7481, .split 5,
     .split 0, .ext .det 1 2 5 1 3 10 12609 0 7695, .ext .det 2 2 5 1 3 10 12890 0 8328, .split 4,
     .split 2, .ext .det 1 2 5 1 3 10 12609 0 8251, .ext .det 1 2 5 2 10 10 12818 0 8213, .split 0,
     .ext .det 1 2 13 1 3 10 13007 0 7429, .ext .det 2 2 13 1 3 10 13288 0 8047, .split 0, .split 5,
     .split 3, .split 5, .ext .unit 1 3 5 2 3 5 13441 0 6529, .ext .corr 1 3 5 2 3 5 13441 0 6529,
     .split 5, .ext .unit 1 3 5 1 10 5 13516 0 6721, .ext .corr 1 3 5 1 10 10 13282 0 6721,
     .split 2, .split 1, .split 5, .ext .det 1 3 5 1 3 10 13140 0 6882, .split 3,
     .ext .det 1 3 5 2 3 5 0 0 6810, .ext .det 1 3 5 1 3 10 0 0 7006,
     .ext .det 1 3 5 2 3 10 0 0 6373, .ext .corr 1 3 5 2 3 5 0 0 6563, .split 2, .split 3,
     .ext .unit 2 3 5 2 3 5 0 0 7077, .ext .unit 2 3 5 1 3 10 0 0 7310,
     .ext .unit 2 3 5 2 3 5 0 0 7092, .split 1, .split 3, .split 5, .split 4, .split 5,
     .ext .unit 1 2 5 1 3 5 12843 0 6839, .ext .corr 1 2 5 1 3 5 12843 0 6839,
     .ext .unit 1 2 5 1 2 13 13085 0 6003, .split 4, .split 5, .ext .corr 1 2 5 1 3 5 12843 0 6839,
     .ext .det 1 2 5 2 2 5 12754 0 6839, .split 5, .split 0, .ext .corr 1 2 5 1 2 5 12687 0 5767,
     .ext .corr 2 2 5 1 2 5 12968 0 6263, .ext .det 1 2 13 1 2 5 13085 0 6003, .split 5, .split 4,
     .split 5, .ext .unit 1 2 5 1 3 5 12843 0 7058, .ext .corr 1 2 13 1 3 5 13242 0 7058, .split 0,
     .ext .unit 1 2 13 1 3 5 16207 0 5940, .ext .unit 2 2 13 1 3 5 13523 0 6478, .split 4, .split 5,
     .ext .det 1 2 13 1 3 5 13242 0 7058, .ext .det 1 2 13 1 3 5 13242 0 7058, .split 5,
     .ext .det 1 2 13 1 3 5 13242 0 6195, .ext .det 1 2 13 1 3 5 13242 0 6195, .split 0, .split 2,
     .split 1, .split 5, .split 3, .ext .unit 1 3 5 1 2 5 13217 0 5449,
     .ext .unit 1 3 5 1 3 5 13374 0 5605, .split 3, .split 4, .ext .det 1 3 5 1 2 5 13217 0 5864,
     .ext .corr 1 3 5 1 2 5 11337 0 4965, .split 4, .ext .det 1 3 13 1 3 5 0 0 6032,
     .ext .corr 1 3 13 1 3 5 0 0 5107, .split 3, .ext .unit 1 3 5 1 2 5 0 0 4817,
     .ext .unit 1 3 13 1 3 5 0 0 4954, .split 4, .ext .unit 1 3 5 1 3 5 0 0 5494,
     .ext .unit 1 3 13 1 3 5 0 0 4440, .ext .unit 2 3 5 1 3 5 0 0 5562]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 84998500, 86248624,
   0, 1250124, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.split 5, .split 0, .split 4, .split 4, .split 0, .int .det 1 2 10 2 2 10 7147 7147 7746,
     .int .det 1 2 10 2 2 10 7147 7147 8016, .int .det 1 2 10 2 2 10 7147 7147 7689, .split 4,
     .int .det 1 2 5 2 2 10 7381 7381 7475, .int .det 1 2 5 1 2 10 7314 7314 7231, .split 4,
     .split 2, .split 3, .split 0, .int .det 2 2 10 2 2 10 7147 7147 8219,
     .int .det 2 2 10 2 2 10 7147 7147 8549, .split 5, .int .det 2 2 10 1 2 10 7080 7080 8440,
     .int .det 2 2 10 2 2 10 0 14293 8440, .split 3, .int .det 2 2 10 2 2 10 6283 6283 8337,
     .split 4, .int .det 2 2 5 2 3 10 6479 6479 8500, .int .det 2 2 5 2 2 10 6400 6400 8295,
     .split 2, .split 4, .int .det 2 2 10 1 2 10 7080 7080 8081,
     .int .det 2 2 5 1 2 10 6367 6367 7832, .split 4, .int .det 2 2 5 2 2 10 6400 6400 8022,
     .int .det 2 2 5 2 2 10 6400 6400 7758, .split 5, .split 0, .ext .det 1 2 5 2 2 10 0 14763 7585,
     .split 4, .ext .det 2 2 5 2 2 10 0 12801 8382, .ext .det 2 2 5 2 2 10 0 12801 7928, .split 0,
     .ext .corr 1 2 5 2 2 10 0 14763 7585, .ext .corr 2 2 5 2 2 10 0 14763 8170]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 84998500, 86248624,
   1250124, 2500250, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.split 5, .split 0, .split 4, .split 3, .split 0, .split 1, .clamp,
     .int .det 1 0 5 1 3 10 7471 7471 7996, .int .det 1 2 5 1 3 10 7471 7471 7568, .split 5,
     .split 2, .int .det 1 2 5 1 3 10 7471 7471 8082, .int .det 1 2 5 1 3 10 7471 7471 8049,
     .int .det 1 2 5 1 3 10 0 14942 8066, .split 5, .split 0, .int .det 1 2 5 1 3 3 7329 7329 7941,
     .int .det 1 2 5 1 3 3 7329 7329 8239, .split 3, .int .det 1 2 5 1 3 3 0 14657 8039,
     .int .det 1 2 5 1 3 3 0 14657 8137, .split 3, .split 4, .int .det 1 2 5 1 2 10 7314 7314 7605,
     .int .det 1 2 5 1 2 10 7314 7314 7357, .split 5, .split 0,
     .ext .det 1 2 5 1 3 10 7471 7471 7500, .int .det 1 2 5 1 3 10 7471 7471 7786, .split 4,
     .int .det 1 2 5 1 3 3 0 14657 7762, .int .det 1 2 5 1 2 10 0 14629 7509, .split 4, .split 3,
     .split 2, .split 5, .split 0, .int .det 2 2 5 1 3 10 7471 7471 8395,
     .int .det 2 2 5 1 3 10 6445 6445 8746, .split 0, .int .det 2 2 5 1 2 3 0 14344 8395,
     .int .det 2 2 5 1 2 3 0 14344 8746, .split 5, .split 0, .int .det 2 2 5 1 3 10 6445 6445 8361,
     .int .det 2 2 5 1 3 10 6445 6445 8712, .split 1, .int .det 2 0 5 2 3 10 0 12995 8763,
     .int .det 2 2 5 2 3 10 0 12957 8294, .split 2, .split 5, .split 1,
     .int .det 2 0 5 1 3 3 6393 6393 9001, .int .det 2 2 5 1 3 3 6374 6374 8522, .split 1,
     .int .det 2 0 5 1 3 3 0 14657 9001, .int .det 2 2 5 1 3 3 0 12748 8522, .split 5, .split 1,
     .int .det 2 0 5 1 3 10 6464 6464 8978, .int .det 2 2 5 1 3 10 6445 6445 8496, .split 4,
     .int .det 2 2 5 1 3 3 0 12748 8843, .int .det 2 2 5 1 3 3 0 12748 8630, .split 3, .split 5,
     .split 2, .int .det 2 2 5 1 2 10 6367 6367 8115, .int .det 2 2 5 1 3 10 6445 6445 8056,
     .split 4, .int .det 2 2 5 1 2 10 0 14629 8213, .int .det 2 2 5 1 2 10 0 14629 7951, .split 2,
     .split 5, .split 0, .ext .det 2 2 5 1 3 10 7471 7471 8130,
     .int .det 2 2 5 1 3 10 6445 6445 8489, .split 0, .int .det 2 2 5 1 2 3 0 14344 8130,
     .int .det 2 2 5 1 2 3 0 14344 8489, .split 5, .split 0, .int .det 2 2 5 1 3 10 6445 6445 8079,
     .int .det 2 2 5 1 3 10 6445 6445 8438, .split 4, .int .det 2 2 5 1 3 10 0 12890 8387, .split 0,
     .int .det 2 2 13 1 3 10 0 13288 7938, .int .det 2 2 13 1 3 10 0 13288 8293, .split 0, .split 2,
     .schur false, .split 0, .clamp, .ext .det 1 2 5 1 3 10 0 14942 7630, .split 1, .clamp,
     .ext .det 1 0 5 1 3 10 0 14942 8139, .splitAt 5 600376, .split 4,
     .ext .det 1 2 5 2 3 3 0 12534 7901, .ext .corr 1 2 5 1 2 10 0 14629 7428, .clamp, .split 3,
     .ext .corr 1 2 5 2 2 10 0 12519 7605, .clamp, .ext .corr 1 2 13 1 3 3 0 15454 7771, .split 5,
     .split 4, .split 3, .ext .det 2 2 5 2 2 3 0 14478 8549, .int .det 2 2 5 1 3 3 0 14657 8753,
     .split 3, .int .det 2 2 5 1 2 10 0 14629 8086, .split 1, .ext .corr 2 0 5 1 2 3 0 14344 8528,
     .ext .corr 2 2 5 1 2 3 0 14344 8023, .split 4, .ext .corr 2 2 5 2 2 3 0 14478 8641, .split 0,
     .ext .corr 2 2 5 1 2 3 0 14344 8005, .ext .corr 2 2 5 1 2 3 0 14344 8351]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 84998500, 86248624,
   0, 1250124, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 5, .split 4, .split 0, .split 1, .split 4, .split 2,
     .int .det 1 3 10 2 2 10 6408 6408 7236, .int .det 1 3 10 2 2 10 6408 6408 7198,
     .int .det 1 3 10 2 2 10 6408 6408 7013, .split 2, .int .det 1 3 10 2 2 10 6408 6408 6659,
     .ext .det 1 3 5 2 2 10 0 0 6613, .split 2, .split 1, .split 0,
     .int .det 2 3 10 2 2 10 6548 6548 7539, .ext .det 2 3 10 2 2 10 0 0 7844,
     .ext .det 2 3 10 2 2 10 0 0 7171, .ext .det 2 3 5 2 2 10 0 0 7388, .split 0, .split 1,
     .split 4, .int .det 1 3 5 2 2 10 6525 6525 6780, .int .det 1 3 5 1 2 10 6491 6491 6513,
     .split 2, .ext .det 1 3 5 1 2 10 6491 6491 6171, .ext .det 1 3 5 2 2 10 0 0 6096, .split 2,
     .split 4, .int .det 2 3 10 1 2 10 6515 6515 7074, .int .det 2 3 5 1 2 10 6632 6632 6790,
     .ext .det 2 3 5 2 2 10 0 0 6862, .split 5, .split 4, .split 0,
     .ext .det 1 3 5 2 2 10 0 13050 6882, .ext .det 2 3 5 2 2 10 0 13331 7411, .split 1,
     .ext .det 1 3 5 2 2 10 0 13050 6897, .ext .corr 1 3 5 2 2 10 0 13050 6364, .split 4,
     .ext .corr 1 3 5 2 2 10 0 13050 7133, .split 0, .ext .corr 1 3 5 2 2 10 0 13050 6398,
     .ext .corr 2 3 5 2 2 10 0 13331 6900]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 84998500, 86248624,
   1250124, 2500250, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.split 5, .split 0, .split 4, .split 3, .split 1, .split 4, .split 2,
     .int .det 1 3 5 1 3 3 6499 6499 7357, .int .det 1 3 5 2 3 10 6603 6603 7325, .split 2,
     .int .det 1 3 5 1 2 10 6491 6491 7155, .int .det 1 3 5 1 3 10 6570 6570 7112, .split 2,
     .int .det 1 3 5 1 2 3 6420 6420 6770, .ext .det 1 3 5 2 3 10 5669 5669 6729, .split 1,
     .split 5, .split 2, .int .det 1 3 5 1 3 3 6499 6499 7404,
     .int .det 1 3 5 1 3 10 6570 6570 7373, .split 2, .int .det 1 3 5 1 3 3 0 12997 7404,
     .int .det 1 3 5 1 3 3 0 12997 7373, .split 4, .int .det 1 3 5 1 3 3 6499 6499 6995,
     .int .det 1 3 5 1 3 3 6499 6499 6770, .split 1, .split 3, .split 5,
     .int .det 1 3 5 1 2 10 6491 6491 6765, .split 2, .ext .det 1 3 5 1 2 10 0 12983 6796,
     .ext .det 1 3 5 1 2 10 0 12983 6731, .split 5, .split 2, .ext .det 1 3 5 1 3 10 6570 6570 6932,
     .ext .det 1 3 5 1 3 10 6570 6570 6873, .split 4, .int .det 1 3 5 1 3 3 0 12997 7037,
     .ext .det 1 3 5 1 2 10 0 14629 6760, .split 2, .split 3, .int .det 1 3 5 1 2 10 6491 6491 6273,
     .split 4, .ext .det 1 3 5 1 3 3 6499 6499 6537, .ext .det 1 3 5 1 2 10 6491 6491 6248,
     .split 3, .ext .det 1 3 5 1 2 10 0 0 6203, .split 2, .ext .det 1 3 5 1 3 10 5669 5669 6349,
     .ext .det 1 3 5 1 3 10 0 0 6314, .split 2, .split 1, .split 4, .split 0, .split 3, .split 2,
     .int .det 2 3 5 1 2 3 6561 6561 7688, .int .det 2 3 5 1 3 10 0 0 7670, .split 3,
     .int .det 2 3 5 1 3 3 6639 6639 7800, .int .det 2 3 5 1 3 3 6639 6639 7902,
     .int .det 2 3 5 1 3 3 0 0 8086, .split 3, .split 0, .int .det 2 3 5 1 2 10 6632 6632 7196,
     .ext .det 2 3 5 1 2 10 0 0 7502, .split 4, .int .det 2 3 5 1 3 3 6639 6639 7651,
     .int .det 2 3 5 1 2 10 6632 6632 7366, .split 4, .ext .det 2 3 5 1 3 3 0 0 7383,
     .ext .det 2 3 5 1 2 10 0 0 6852, .split 1, .ext .det 2 3 5 1 3 10 0 0 7637,
     .ext .det 2 3 5 1 3 10 0 0 7084, .split 0, .split 5, .split 4, .split 5, .split 2,
     .ext .det 1 3 5 1 2 3 0 12841 7082, .ext .det 1 3 5 2 3 3 0 13064 7045,
     .ext .corr 1 3 5 1 3 3 0 12997 7064, .split 5, .split 1, .ext .det 1 3 5 1 2 10 0 12983 6827,
     .ext .corr 1 3 5 1 2 10 0 12983 6296, .ext .corr 1 3 5 1 2 10 0 14629 6567, .split 4, .split 0,
     .ext .corr 1 3 5 2 2 3 0 14478 6939, .ext .corr 1 3 5 2 2 3 0 14478 7195, .split 1,
     .ext .corr 1 3 5 1 2 3 0 14344 6827, .ext .corr 1 3 5 1 2 3 0 12841 6296, .split 5, .split 4,
     .split 3, .int .corr 2 3 5 2 2 3 0 13189 7557, .split 1, .ext .corr 2 3 5 1 3 3 0 13279 8000,
     .ext .corr 2 3 5 1 3 3 0 13279 7458, .split 1, .split 5, .ext .corr 2 3 5 1 2 10 0 13264 7390,
     .ext .corr 2 3 5 1 2 10 0 13264 7390, .split 2, .ext .corr 2 3 5 1 2 3 0 13122 6852,
     .ext .corr 2 3 5 1 2 10 0 0 6783, .split 4, .split 1, .ext .corr 2 3 5 2 2 3 0 13189 7899,
     .ext .corr 2 3 5 2 2 3 0 13189 7364, .split 1, .ext .corr 2 3 5 1 2 3 0 14344 7390,
     .ext .unit 2 3 5 1 2 3 0 13122 6819]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 4, .ext .det 1 2 5 1 2 10 7314 7314 6956,
     .ext .det 1 2 5 1 2 10 7314 7314 6645, .ext .det 1 2 5 1 1 5 7482 7482 6099, .split 1, .clamp,
     .ext .det 1 0 5 1 1 10 0 14495 6721, .split 2, .clamp, .ext .det 1 2 5 1 1 10 0 12385 6277,
     .split 0, .clamp, .ext .corr 1 2 5 1 2 10 0 14629 6043, .split 5, .split 4,
     .ext .det 1 2 5 2 2 10 0 12519 6630, .ext .corr 1 2 5 1 1 5 0 12620 5862,
     .ext .corr 1 2 5 2 1 10 0 14629 6271, .split 5, .split 4, .split 5, .split 3,
     .ext .det 1 2 5 1 2 10 7314 7314 6924, .ext .det 1 2 5 1 2 10 7314 7314 7067, .split 3,
     .split 0, .ext .det 1 2 5 1 2 10 0 14629 6799, .ext .det 1 2 5 1 2 10 0 14629 7055, .split 4,
     .ext .det 1 2 13 1 2 10 0 15425 7223, .ext .det 1 2 13 1 2 10 0 15425 6900, .split 3, .split 4,
     .ext .det 1 2 5 1 2 10 7314 7314 6402, .split 0, .ext .det 1 2 13 1 2 10 7712 7712 5880,
     .ext .det 1 2 13 1 2 10 7712 7712 6115, .clamp, .split 4, .split 0,
     .ext .corr 1 2 13 1 2 10 7712 7712 6409, .ext .corr 1 2 13 1 2 10 0 15425 6667, .clamp,
     .ext .corr 1 2 13 1 2 10 0 12850 6119, .split 2, .schur false, .split 4, .split 5, .split 3,
     .ext .corr 1 2 13 1 2 10 0 15425 6876, .ext .corr 1 2 13 1 2 10 0 15425 7022, .clamp,
     .ext .corr 1 2 13 1 2 10 0 15425 6942, .split 1, .clamp, .ext .corr 1 0 13 1 2 10 0 15425 6462,
     .split 0, .clamp, .ext .corr 1 2 13 1 2 10 0 15425 5792, .split 3, .split 1, .clamp,
     .ext .corr 1 2 13 1 2 10 0 12850 6113, .ext .unit 1 2 13 1 2 10 0 15425 5821,
     .ext .unit 1 2 13 1 2 10 0 15425 6100]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 4, .split 2, .ext .det 2 2 5 1 2 10 7314 7314 7550,
     .int .det 2 2 5 1 2 10 6367 6367 7459, .int .det 2 2 5 1 2 10 7314 7314 7178, .split 4,
     .ext .det 2 2 5 1 2 5 7549 7549 6808, .ext .det 2 2 5 1 1 5 7482 7482 6387, .split 4, .split 5,
     .ext .corr 2 2 5 1 2 10 0 14629 7347, .ext .corr 2 2 5 2 1 10 0 12734 7347, .split 5,
     .ext .corr 2 2 5 1 1 10 0 14495 6605, .ext .unit 2 2 5 1 1 10 0 14495 6605, .split 5, .split 4,
     .split 5, .split 5, .ext .det 2 2 5 1 2 10 14629 0 7574, .split 4, .split 3,
     .ext .det 2 2 5 1 2 10 7314 7314 7655, .ext .det 2 2 5 1 2 10 7314 7314 7838, .split 2,
     .ext .det 2 2 5 1 2 10 7314 7314 7450, .ext .det 2 2 13 1 2 10 6566 6566 7347, .split 3,
     .split 4, .int .det 2 2 5 1 2 10 0 14629 7655, .ext .det 2 2 5 1 2 10 0 14629 7321, .split 2,
     .split 3, .ext .det 2 2 5 1 2 10 0 14629 7664, .clamp, .ext .det 2 2 13 1 2 10 0 13132 7770,
     .split 5, .split 0, .ext .det 2 2 13 1 2 10 0 13132 7462, .ext .det 2 2 13 1 2 10 0 13132 7802,
     .split 0, .ext .det 2 2 13 1 2 10 0 13132 7462, .ext .det 2 2 13 1 2 10 0 13132 7802, .split 3,
     .split 5, .ext .det 2 2 5 1 2 10 7314 7314 6736, .split 5,
     .ext .det 2 2 13 1 2 10 0 15425 6736, .ext .corr 2 2 13 1 2 10 0 15425 6736, .clamp, .split 4,
     .split 5, .ext .det 2 2 13 1 2 10 0 15425 7109, .ext .corr 2 2 13 1 2 10 0 15425 7109, .clamp,
     .ext .corr 2 2 13 1 2 10 0 13132 6670, .split 4, .split 5, .split 3,
     .ext .corr 2 2 5 1 2 10 0 14629 7493, .split 4, .ext .corr 2 2 13 1 2 10 0 15425 7838,
     .ext .corr 2 2 13 1 2 10 0 15425 7496, .split 3, .ext .corr 2 2 13 1 2 10 0 15425 7493,
     .ext .unit 2 2 13 1 2 10 0 15425 7672, .split 5, .split 3, .split 4,
     .ext .corr 2 2 13 1 2 10 0 13132 6944, .ext .corr 2 2 13 1 2 10 0 15425 6515, .split 4,
     .ext .corr 2 2 13 1 2 10 0 15425 7109, .ext .unit 2 2 13 1 2 10 0 15425 6670,
     .ext .unit 2 2 13 1 2 10 0 15425 6808]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 84998500, 86248624,
   0, 1250124, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 5, .split 4, .split 1, .split 5, .ext .det 1 3 5 1 2 10 6491 6491 6272, .split 0,
     .ext .det 1 3 5 1 2 10 0 12983 6041, .ext .det 2 3 5 1 2 10 0 13264 6529, .split 4,
     .ext .det 1 3 5 1 2 10 6491 6491 5873, .ext .det 1 3 5 1 2 10 6491 6491 5483, .split 1,
     .split 4, .ext .det 1 3 5 1 2 5 6609 6609 5680, .split 0, .ext .det 1 3 5 1 1 5 6575 6575 5000,
     .ext .det 2 3 5 1 1 5 6716 6716 5437, .split 0, .split 4, .ext .det 1 3 5 1 2 5 6609 6609 4830,
     .ext .corr 1 3 5 1 1 5 6575 6575 4304, .ext .corr 2 3 5 1 1 5 0 0 4985, .split 4, .split 5,
     .split 1, .ext .corr 1 3 5 1 2 10 0 12983 6272, .ext .corr 1 3 5 1 2 10 0 12983 5685, .split 0,
     .ext .corr 1 3 5 2 1 10 0 14629 5763, .ext .unit 2 3 5 2 1 10 0 13264 6232, .split 5, .split 1,
     .split 0, .ext .corr 1 3 5 1 1 10 0 12916 5240, .ext .corr 2 3 5 1 1 10 0 13197 5689, .split 2,
     .ext .unit 1 3 5 1 1 10 0 12916 4863, .ext .unit 1 3 5 1 1 5 0 13151 4674,
     .ext .unit 1 3 5 1 1 10 0 12916 5124]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 84998500, 86248624,
   1250124, 2500250, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.split 0, .split 4, .split 5, .split 5, .split 5, .ext .det 1 3 5 1 2 10 12983 0 5916,
     .split 3, .ext .det 1 3 5 1 2 10 7314 7314 5862, .split 4,
     .ext .det 1 3 5 1 2 10 6491 6491 6163, .ext .det 1 3 13 1 2 10 6691 6691 5786, .split 1,
     .split 3, .split 2, .ext .det 1 3 5 1 2 10 0 12983 6195, .ext .det 1 3 5 1 2 10 0 12983 6091,
     .split 5, .split 2, .ext .det 1 3 5 1 2 10 6491 6491 6318,
     .ext .det 1 3 13 1 2 10 0 13381 6219, .ext .corr 1 3 13 1 2 10 0 13381 6270, .split 2,
     .split 4, .ext .det 1 3 5 1 2 10 0 12983 5853, .ext .corr 1 3 5 1 2 10 0 12983 5475, .split 4,
     .ext .corr 1 3 13 1 2 10 0 11337 5753, .ext .corr 1 3 13 1 2 10 0 11337 5347, .split 5,
     .split 1, .split 4, .ext .corr 1 3 13 1 2 10 0 15425 6373,
     .ext .corr 1 3 13 1 2 10 0 15425 6017, .split 4, .ext .corr 1 3 13 1 2 10 0 13381 5804,
     .split 2, .ext .corr 1 3 13 1 2 10 0 13381 5475, .ext .corr 1 3 13 1 2 10 0 13381 5347,
     .ext .unit 1 3 13 1 2 10 0 15425 5916, .split 5, .split 1, .split 3, .split 2, .clamp,
     .ext .corr 1 3 5 1 2 10 0 14629 5409, .split 4, .ext .det 1 3 13 1 2 10 6691 6691 5481,
     .ext .corr 1 3 13 1 2 10 6691 6691 4991, .clamp, .split 4, .split 2, .clamp, .empty,
     .ext .corr 1 3 13 1 2 10 0 13381 5596, .clamp, .ext .corr 1 3 13 1 2 10 0 13381 5190, .split 2,
     .clamp, .split 3, .split 0, .ext .corr 1 3 5 1 2 10 7314 7314 4652,
     .ext .corr 1 3 5 1 2 10 0 12983 4845, .clamp, .empty, .split 1, .split 4,
     .ext .corr 1 3 13 1 2 10 0 0 5046, .ext .corr 1 3 13 1 2 10 0 0 4501,
     .ext .unit 1 3 13 1 2 10 0 0 4413, .split 1, .split 3, .split 0,
     .ext .unit 1 3 13 1 2 10 0 15425 5227, .ext .unit 1 3 13 1 2 10 0 15425 5439,
     .ext .unit 1 3 13 1 2 10 0 15425 5439, .ext .unit 1 3 13 1 2 10 0 15425 4699, .split 2,
     .split 4, .split 5, .split 1, .split 5, .ext .det 2 3 5 1 2 10 6632 6632 6779, .split 5,
     .ext .det 2 3 5 1 2 10 0 13264 6779, .ext .corr 2 3 5 1 2 10 0 13264 6779, .split 3,
     .ext .det 2 3 5 1 2 10 0 0 6094, .clamp, .ext .corr 2 3 5 1 2 10 0 0 6232, .split 5, .split 1,
     .split 3, .ext .corr 2 3 5 1 2 10 0 13264 6709, .ext .corr 2 3 13 1 2 10 0 13662 6863,
     .split 0, .ext .corr 2 3 5 1 2 10 0 13264 6024, .ext .corr 2 3 5 1 2 10 0 0 6296,
     .ext .unit 2 3 13 1 2 10 0 13662 6475, .clamp, .split 3, .split 5, .split 4, .split 1,
     .ext .corr 2 3 5 1 2 10 0 13264 6111, .ext .corr 2 3 5 1 2 10 0 0 5432, .clamp,
     .ext .corr 2 3 13 1 2 10 0 13662 5278, .ext .unit 2 3 13 1 1 10 0 13595 5540, .clamp,
     .ext .unit 2 3 13 1 2 10 0 13662 5666, .split 1, .split 0, .split 4, .split 5,
     .ext .det 2 3 13 1 2 10 0 0 6532, .split 5, .split 3, .ext .corr 2 3 13 1 2 10 0 0 6464,
     .ext .corr 2 3 13 1 2 10 0 0 6614, .ext .unit 2 3 13 1 2 10 0 13662 6532, .split 3, .split 5,
     .ext .corr 2 3 13 1 2 10 0 0 5587, .ext .unit 2 3 13 1 2 10 0 0 5587,
     .ext .unit 2 3 13 1 2 10 0 0 5717, .ext .unit 2 3 13 1 2 10 0 0 6402,
     .ext .unit 2 3 13 1 2 10 0 0 5579]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 86248624, 87498750,
   0, 1250124, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.split 5, .split 0, .split 4, .split 2, .split 3, .split 0,
     .int .det 1 2 5 2 2 10 6260 6260 7572, .int .det 1 2 5 2 2 10 6260 6260 7837, .split 4,
     .int .det 1 2 5 2 3 10 6338 6338 7855, .int .det 1 2 5 2 3 10 6338 6338 7649, .split 4,
     .int .det 1 2 5 2 3 10 6338 6338 7776, .int .det 1 2 5 2 3 5 6455 6455 7558, .split 2,
     .split 4, .int .det 1 2 5 2 2 10 6260 6260 7381, .int .det 1 2 5 2 2 5 6377 6377 7115,
     .split 4, .int .det 1 2 5 2 3 5 6455 6455 7309, .int .det 1 2 5 2 3 5 6455 6455 7024, .split 2,
     .split 4, .int .det 2 2 5 2 3 10 0 0 8315, .ext .det 2 2 5 2 2 5 0 0 7820,
     .ext .det 2 2 5 2 3 5 0 0 8017, .split 0, .split 5, .split 4,
     .ext .det 1 2 5 2 3 10 0 12676 7697, .split 2, .ext .det 1 2 5 2 2 10 0 12519 7252,
     .ext .det 1 2 5 2 2 5 0 12754 7171, .split 4, .ext .corr 1 2 5 3 2 10 0 12676 7697,
     .ext .corr 1 2 5 2 2 10 0 12519 7213, .split 2, .split 5, .split 1,
     .ext .det 2 0 5 2 2 10 0 12838 8316, .ext .det 2 2 5 2 2 10 0 0 7844, .split 0,
     .ext .corr 2 2 5 2 2 10 0 12801 7926, .ext .corr 2 2 5 2 2 10 0 12801 8250,
     .ext .corr 2 2 5 2 2 10 0 0 8017]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 86248624, 87498750,
   1250124, 2500250, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.split 5, .split 4, .split 3, .split 2, .split 4, .split 1,
     .int .det 1 0 5 2 3 10 6357 6357 8181, .int .det 1 2 5 2 3 10 6338 6338 7748, .split 0,
     .int .det 1 2 5 2 3 10 7538 7538 7623, .int .det 1 2 5 2 3 10 6338 6338 7902, .split 1,
     .split 4, .int .det 1 0 5 2 3 10 6357 6357 8146, .int .det 1 0 5 2 3 10 6357 6357 7929,
     .ext .det 1 2 5 2 3 10 0 0 7600, .split 2, .split 4, .split 5,
     .int .det 1 2 5 2 3 10 6338 6338 8146, .int .det 1 2 5 2 3 10 0 12676 8146, .split 1, .split 0,
     .int .det 1 0 5 1 3 10 7471 7471 8009, .int .det 1 0 5 1 3 10 6323 6323 8313,
     .int .det 1 2 5 1 3 10 6304 6304 7702, .split 1, .split 0, .split 2, .split 4,
     .int .det 1 0 13 2 3 10 6556 6556 8196, .int .det 1 0 13 2 3 10 6556 6556 7981,
     .ext .det 1 0 13 2 10 10 0 0 8075, .ext .det 1 0 13 2 3 10 0 0 8392,
     .ext .det 1 2 13 2 3 10 0 0 7780, .split 2, .split 3, .split 4, .split 0,
     .int .det 1 2 5 2 3 10 7538 7538 7387, .int .det 1 2 5 2 3 10 6338 6338 7660, .split 0,
     .int .det 1 2 5 1 3 10 7471 7471 7119, .int .det 1 2 5 1 3 10 6304 6304 7385, .split 5,
     .split 4, .int .det 1 2 13 1 3 10 6504 6504 7689, .int .det 1 2 13 1 3 10 6504 6504 7411,
     .split 5, .split 4, .int .det 1 2 13 1 3 10 0 13007 7689, .ext .det 1 2 13 1 3 10 0 13007 7411,
     .ext .det 1 2 13 1 3 10 0 13007 7555, .split 1, .split 0, .split 2, .split 3, .split 3,
     .int .det 1 0 13 2 3 10 6556 6556 7396, .int .det 1 0 13 2 3 10 6556 6556 7465, .split 4,
     .int .det 1 0 13 2 3 10 6556 6556 7734, .int .det 1 0 13 1 3 10 6522 6522 7453,
     .ext .det 1 0 13 2 3 10 0 0 7468, .ext .det 1 0 13 2 3 10 0 0 7771,
     .ext .det 1 2 13 2 3 10 0 0 7152, .split 4, .split 5, .split 3, .split 2,
     .ext .det 1 2 5 2 3 10 0 12676 7867, .ext .det 1 2 13 2 3 10 0 13074 7824, .split 4,
     .int .det 1 2 13 2 3 10 0 13074 8134, .split 2, .ext .det 1 2 13 2 3 10 0 13074 7933,
     .int .det 1 2 13 2 3 10 0 13074 7893, .split 3, .ext .corr 1 2 13 2 3 10 0 13074 7846,
     .split 1, .ext .corr 1 0 13 2 3 10 0 13112 8250, .ext .corr 1 2 13 2 3 10 0 13074 7798,
     .split 5, .split 3, .split 5, .ext .det 1 2 13 2 3 10 0 13074 7353,
     .ext .corr 1 2 13 2 3 10 0 13074 7353, .split 2, .split 4,
     .int .corr 1 2 13 2 3 10 0 13074 7689, .ext .corr 1 2 13 1 3 10 0 15738 7411, .split 5,
     .split 0, .ext .det 1 2 13 2 3 10 0 13074 7349, .ext .det 1 2 13 2 3 10 0 13074 7635,
     .ext .corr 1 2 13 2 3 10 0 13074 7488, .split 3, .split 2,
     .ext .corr 1 2 13 2 2 10 0 12917 7389, .ext .corr 1 2 13 2 3 10 0 13074 7314, .split 5,
     .ext .corr 1 2 13 2 3 10 0 15872 7522, .ext .corr 1 2 13 2 3 10 0 15872 7522]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 86248624, 87498750,
   1250124, 2500250, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.split 2, .split 5, .split 1, .split 0, .split 2, .split 1, .split 0, .split 2, .split 4,
     .int .det 2 0 5 2 3 10 0 0 8686, .int .det 2 0 5 1 3 10 0 0 8216,
     .ext .det 2 0 5 1 3 10 0 0 8454, .ext .det 2 0 5 1 3 10 0 0 8634,
     .ext .det 2 0 5 1 3 10 0 0 8313, .ext .det 2 0 5 2 3 10 0 0 8406,
     .ext .det 2 0 5 2 3 10 0 0 8783, .ext .det 2 2 5 2 3 10 0 0 8105, .split 5, .split 4, .split 3,
     .ext .det 2 2 5 2 3 10 0 12957 8494, .split 1, .int .det 2 0 13 2 3 10 0 13393 8953,
     .ext .corr 2 2 13 2 3 10 0 0 8467, .split 1, .split 5, .ext .det 2 0 13 2 3 10 0 13393 8330,
     .ext .corr 2 0 13 2 3 10 0 13393 8330, .ext .corr 2 2 13 2 3 10 0 0 7825, .split 4, .split 1,
     .ext .corr 2 0 13 2 3 10 0 13393 8828, .ext .corr 2 2 13 2 3 10 0 13355 8350, .split 3,
     .ext .corr 2 2 13 2 2 10 0 13199 7989, .split 1, .ext .corr 2 0 13 2 3 10 0 13393 8448,
     .ext .corr 2 2 13 2 3 10 0 13355 7935, .split 1, .split 0, .split 4,
     .ext .corr 2 0 13 2 3 10 0 0 8612, .split 3, .ext .corr 2 0 13 2 3 10 0 0 7993,
     .ext .corr 2 0 13 2 3 10 0 0 8205, .ext .corr 2 0 13 2 3 10 0 0 8732,
     .ext .corr 2 2 13 2 3 10 0 0 8050]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 86248624, 87498750,
   0, 2500250, 2500250, 3750374, (-248168), 896084⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.split 0, .split 3, .split 2, .split 5, .ext .det 1 3 5 2 2 10 0 0 6564, .split 1, .split 5,
     .ext .det 1 3 5 2 2 10 0 13050 6810, .ext .corr 1 3 5 2 2 10 0 13050 6810,
     .ext .corr 1 3 5 2 2 10 0 0 6307, .ext .corr 1 3 5 2 3 5 0 0 6492, .split 2, .split 5,
     .split 1, .split 4, .ext .det 1 3 5 2 3 10 0 0 7251, .split 0,
     .ext .det 1 3 13 1 3 10 0 0 6602, .ext .det 1 3 13 1 3 10 0 0 6854,
     .ext .det 1 3 5 2 3 10 0 0 6487, .split 1, .split 5, .split 4, .split 0,
     .ext .det 1 3 5 2 3 10 0 13207 7122, .ext .det 1 3 5 2 3 10 0 0 7387, .split 3,
     .ext .corr 1 3 13 2 3 10 0 13605 6658, .ext .corr 1 3 13 1 3 10 0 13538 6806, .split 4,
     .ext .corr 1 3 13 2 3 10 0 13605 7251, .split 0, .ext .corr 1 3 13 2 3 10 0 13605 6602,
     .ext .corr 1 3 13 2 3 10 0 13605 6854, .split 0, .split 4, .ext .corr 1 3 13 2 3 10 0 0 6629,
     .split 3, .ext .corr 1 3 13 2 2 10 0 0 6013, .ext .corr 1 3 13 2 3 10 0 0 6141,
     .ext .unit 1 3 13 2 3 10 0 0 6610, .split 1, .split 4, .ext .corr 1 3 13 2 3 10 0 0 7207,
     .split 0, .ext .corr 1 3 13 2 3 10 0 0 6522, .ext .corr 1 3 13 2 3 10 0 0 6774,
     .ext .unit 1 3 13 2 3 10 0 0 6421, .split 3, .ext .corr 2 3 5 2 2 10 0 0 7041, .split 4,
     .ext .corr 2 3 13 2 3 10 0 0 7555, .ext .unit 2 3 13 2 3 10 0 0 6961]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 86248624, 87498750,
   0, 1250124, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.split 5, .split 4, .split 0, .split 2, .split 4, .ext .det 1 2 5 2 2 5 6377 6377 6812,
     .ext .det 1 2 5 2 2 5 6377 6377 6468, .split 4, .ext .det 1 2 5 2 2 5 6377 6377 6700,
     .ext .det 1 2 13 2 2 5 6576 6576 6329, .split 2, .ext .det 2 2 5 2 2 5 0 0 7182,
     .ext .det 2 2 13 2 2 5 0 0 7054, .split 0, .split 2, .split 1,
     .ext .det 1 0 13 1 2 5 6561 6561 6128, .ext .det 1 2 13 1 2 5 6542 6542 5577, .split 1,
     .ext .det 1 0 13 2 2 5 6595 6595 5945, .ext .det 1 2 13 2 2 5 0 0 5378, .split 2,
     .ext .det 2 2 13 1 2 5 0 0 6357, .ext .det 2 2 13 2 2 5 0 0 6162, .split 4, .split 5, .split 3,
     .ext .det 1 2 5 2 2 5 0 12754 6819, .split 5, .ext .det 1 2 13 2 2 5 0 13152 6872,
     .ext .corr 1 2 13 2 2 5 0 13152 6872, .split 1, .ext .corr 1 0 13 2 2 5 0 13190 7089, .split 0,
     .ext .corr 1 2 13 2 2 5 0 13152 6333, .ext .corr 2 2 13 2 2 5 0 13433 6851, .split 0, .split 5,
     .split 4, .ext .corr 1 2 13 2 2 5 0 13152 5994, .split 2, .ext .corr 1 2 13 2 2 5 0 13152 5626,
     .ext .corr 1 2 13 2 2 5 0 13152 5413, .split 2, .ext .unit 1 2 13 2 2 5 0 16028 5859,
     .ext .unit 1 2 13 2 2 5 0 13152 5668, .split 2, .split 5, .split 0,
     .ext .corr 2 2 13 2 2 5 0 13433 6223, .ext .corr 2 2 13 2 2 5 0 0 6499,
     .ext .unit 2 2 13 2 2 5 0 13433 6357, .ext .unit 2 2 13 2 2 5 0 0 6162]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 86248624, 87498750,
   1250124, 2500250, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.split 5, .split 4, .split 2, .split 3, .split 5, .split 0,
     .ext .det 1 2 13 1 3 10 6504 6504 6647, .ext .det 1 2 13 1 3 10 6504 6504 6901, .split 4,
     .int .det 1 2 13 1 2 10 0 12850 6940, .ext .det 1 2 13 1 2 10 0 12850 6590, .split 5, .split 1,
     .ext .det 1 0 13 1 3 10 6522 6522 7175, .ext .det 1 2 13 1 3 10 6504 6504 6661, .split 1,
     .split 4, .ext .det 1 0 13 1 3 10 0 13045 7343, .ext .det 1 0 13 1 3 10 0 13045 6996, .split 4,
     .ext .det 1 2 13 1 3 10 0 13007 6841, .ext .det 1 2 13 1 3 10 0 13007 6470, .split 1, .split 0,
     .split 2, .split 5, .ext .det 1 0 13 1 3 5 5176 5176 6873, .split 4,
     .ext .det 1 0 13 1 3 10 0 13045 7047, .ext .det 1 0 13 1 3 10 0 13045 6688,
     .ext .det 1 0 13 1 3 5 0 0 6813, .ext .det 1 0 13 1 3 5 0 0 7113,
     .ext .det 1 2 13 1 3 5 0 0 6459, .split 2, .split 1, .split 3, .split 4,
     .ext .det 1 0 13 1 2 5 6561 6561 6457, .ext .det 1 0 13 1 2 5 6561 6561 6017, .split 5,
     .ext .det 1 0 13 1 3 10 6522 6522 6385, .split 4, .ext .corr 1 0 13 1 2 10 0 12888 6602,
     .ext .corr 1 0 13 1 2 10 0 12888 6152, .split 5, .split 3,
     .ext .det 1 2 13 1 2 5 6542 6542 5682, .ext .det 1 2 13 1 3 10 6504 6504 5809, .split 3,
     .split 0, .ext .corr 1 2 13 1 2 5 0 13085 5570, .ext .corr 1 2 13 1 2 5 0 0 5798, .split 4,
     .ext .corr 1 2 13 1 2 10 0 12850 6045, .ext .corr 1 2 13 1 2 10 0 12850 5554, .split 1,
     .split 0, .split 2, .split 5, .ext .det 1 0 13 1 3 5 0 0 6054, .split 4,
     .ext .corr 1 0 13 1 3 5 0 13279 6280, .ext .corr 1 0 13 1 2 5 0 13123 5811,
     .ext .corr 1 0 13 1 3 5 0 0 5958, .ext .corr 1 0 13 1 3 5 0 0 6257, .split 0,
     .ext .corr 1 2 13 1 3 5 0 0 5429, .ext .corr 1 2 13 1 3 5 0 0 5662, .split 4, .split 5,
     .split 3, .split 5, .split 2, .ext .det 1 2 13 1 2 10 0 12850 6771,
     .ext .corr 1 2 13 2 3 5 0 13309 6651, .ext .corr 1 2 13 2 2 10 0 15559 6713, .split 2,
     .split 4, .ext .corr 1 2 13 1 3 10 0 15738 7096, .ext .corr 1 2 13 1 2 10 0 15425 6738,
     .split 1, .split 4, .ext .corr 1 0 13 2 3 10 0 13112 7247,
     .ext .corr 1 0 13 1 3 10 0 13045 6872, .split 2, .ext .corr 1 2 13 1 3 10 0 13007 6574,
     .ext .corr 1 2 13 2 3 10 0 0 6510, .split 3, .split 4, .ext .corr 1 2 13 2 2 10 0 15559 6888,
     .ext .corr 1 2 13 2 2 10 0 15559 6525, .split 4, .split 0,
     .ext .corr 1 2 13 1 3 10 0 15738 6914, .ext .corr 1 2 13 1 3 10 0 15738 7188,
     .ext .unit 1 2 13 1 3 10 0 15738 6676, .split 2, .split 5, .split 3, .split 1,
     .ext .corr 1 0 13 1 2 10 0 12888 6244, .ext .corr 1 2 13 1 2 10 0 12850 5682, .split 4,
     .split 0, .ext .corr 1 2 13 1 2 10 0 15425 6205, .ext .corr 1 2 13 1 2 10 0 15425 6461,
     .ext .unit 1 2 13 1 2 10 0 15425 5861, .ext .unit 1 2 13 1 2 10 0 15425 6030, .split 5,
     .split 1, .split 3, .split 0, .ext .corr 1 0 13 1 2 5 0 13123 5945,
     .ext .corr 1 0 13 1 2 5 0 0 6188, .split 4, .ext .corr 1 0 13 1 3 10 0 13045 6445,
     .ext .unit 1 0 13 1 2 5 0 13123 5954, .split 4, .split 3, .ext .corr 1 2 13 2 2 5 0 0 5737,
     .ext .corr 1 2 13 1 3 10 0 0 5873, .ext .unit 1 2 13 1 2 5 0 0 5266, .split 0,
     .ext .unit 1 2 13 1 2 10 0 15425 5725, .ext .unit 1 2 13 1 2 10 0 12850 5967]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 86248624, 87498750,
   1250124, 2500250, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.split 2, .split 1, .split 5, .split 0, .split 4, .split 3, .ext .det 2 0 13 1 2 10 0 0 7443,
     .split 2, .ext .det 2 0 13 1 3 10 0 0 7654, .ext .det 2 0 13 1 3 10 0 0 7603, .split 3,
     .ext .det 2 0 13 1 2 5 0 0 6641, .split 2, .ext .corr 2 0 13 1 2 10 0 0 6848,
     .ext .corr 2 0 13 1 3 10 0 0 6765, .ext .corr 2 0 13 1 2 10 0 0 7472, .split 4, .split 5,
     .split 3, .ext .corr 2 0 13 1 2 10 0 13170 7601, .split 0,
     .ext .corr 2 0 13 1 3 10 0 13326 7629, .ext .corr 2 0 13 1 3 10 0 0 7979, .split 3,
     .ext .corr 2 0 13 2 2 10 0 13237 7601, .ext .unit 2 0 13 1 2 10 0 15425 7798, .split 5,
     .split 3, .ext .corr 2 0 13 1 2 10 0 13170 6788, .split 4,
     .ext .corr 2 0 13 1 2 10 0 13170 7193, .ext .corr 2 0 13 1 2 10 0 13170 6719,
     .ext .unit 2 0 13 1 2 10 0 13170 6867, .split 4, .split 5, .ext .det 2 2 13 1 3 10 0 0 7145,
     .split 5, .ext .corr 2 2 13 1 2 10 0 0 7145, .split 3, .ext .corr 2 2 13 2 2 10 0 13199 7063,
     .ext .unit 2 2 13 1 2 10 0 13132 7245, .ext .unit 2 2 13 1 2 10 0 0 6258, .split 4, .split 2,
     .split 3, .ext .corr 2 2 13 2 3 10 0 0 7247, .ext .unit 2 2 13 1 3 10 0 0 7442,
     .ext .unit 2 2 13 2 3 10 0 0 7270, .ext .unit 2 2 13 1 2 5 0 0 6379]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 86248624, 87498750,
   0, 2500250, 3750374, 5000500, (-248168), 896084⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 0, .split 2, .split 1, .split 3, .split 4, .split 5, .ext .det 1 3 5 2 2 5 0 0 5864,
     .split 4, .ext .corr 1 3 5 2 2 10 0 13050 6050, .ext .corr 1 3 13 2 2 5 0 11337 5664, .split 5,
     .ext .det 1 3 13 1 2 5 0 0 4965, .split 4, .ext .unit 1 3 13 2 2 5 0 11337 5217,
     .ext .unit 1 3 13 2 2 5 0 0 4690, .split 4, .split 5, .split 4,
     .ext .det 1 3 13 1 3 10 0 0 6224, .ext .corr 1 3 13 1 3 10 0 0 5827, .split 5, .split 4,
     .ext .corr 1 3 13 1 2 10 0 13381 6224, .ext .corr 1 3 13 1 2 10 0 13381 5827,
     .ext .unit 1 3 13 1 2 10 0 13381 6032, .split 2, .split 5, .split 3,
     .ext .corr 1 3 13 1 2 5 0 0 5107, .ext .corr 1 3 13 1 2 10 0 0 5218,
     .ext .unit 1 3 13 1 2 10 0 11337 5157, .ext .unit 1 3 13 1 2 10 0 0 5056, .split 3,
     .ext .unit 1 3 13 2 2 5 0 0 4817, .split 3, .ext .unit 1 3 13 1 2 10 0 0 4905,
     .ext .unit 1 3 13 1 2 10 0 0 5013, .split 4, .ext .unit 1 3 13 2 2 5 0 0 5494,
     .ext .unit 1 3 13 2 2 5 0 0 4440, .split 3, .ext .unit 2 3 13 2 2 5 0 0 5494,
     .ext .unit 2 3 13 1 2 10 0 0 5680]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, 896084, 2040338⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.split 4, .split 5, .split 2, .split 5, .split 1, .split 3,
     .ext .corr 1 2 5 2 2 10 0 14763 7862, .split 0, .schur false,
     .ext .unit 2 2 5 2 2 3 0 14478 8422, .split 4, .split 0, .ext .unit 1 3 5 2 2 3 0 14478 6949,
     .ext .unit 2 3 5 2 2 3 0 14478 7493, .ext .unit 1 3 5 2 2 10 0 13050 6704,
     .ext .unit 1 3 5 2 2 3 0 14478 7474, .split 1, .split 3, .split 5, .split 0,
     .ext .corr 1 2 5 3 2 10 0 15076 7471, .split 1, .ext .corr 2 0 5 3 2 10 0 12995 8285,
     .ext .corr 2 2 5 3 2 10 0 12957 7811, .ext .unit 1 2 13 3 2 10 0 13074 7746, .split 5,
     .split 0, .split 4, .split 1, .ext .corr 1 0 13 2 3 10 0 13112 8147,
     .ext .corr 1 2 13 2 3 10 0 13074 7702, .split 0, .ext .unit 1 2 13 2 3 10 0 15872 7294,
     .ext .unit 1 2 13 2 3 10 0 15872 7571, .split 4, .split 3,
     .ext .corr 2 2 13 2 3 10 0 13355 8473, .split 2, .ext .corr 2 2 13 2 3 3 0 13213 8713,
     .ext .unit 2 2 13 2 3 10 0 13355 8683, .split 2, .ext .unit 2 2 13 2 2 10 0 13199 8081,
     .ext .unit 2 2 13 2 3 10 0 13355 8010, .ext .unit 1 2 13 2 3 10 0 15872 7994, .split 5,
     .split 3, .split 4, .ext .corr 1 3 5 3 2 10 0 13207 7032,
     .ext .unit 1 3 13 2 2 10 0 13448 6472, .split 4, .split 2,
     .ext .unit 1 3 13 2 3 3 0 13462 7275, .ext .unit 1 3 13 2 3 10 0 13605 7229,
     .ext .unit 1 3 13 2 3 10 0 13605 6675, .ext .unit 1 3 13 2 2 10 0 13448 6849,
     .ext .unit 1 3 13 2 2 3 0 15274 7420, .split 5, .split 2, .split 4, .split 0,
     .ext .unit 1 3 13 1 2 10 0 15425 6367, .ext .unit 2 3 13 1 2 10 0 15425 6889,
     .ext .unit 1 3 13 1 1 10 0 15291 5824, .split 1, .split 4, .split 3,
     .ext .unit 1 2 13 2 2 10 0 15559 6839, .ext .unit 1 2 13 2 2 10 0 15559 7058,
     .ext .unit 1 2 13 2 2 10 0 15559 6073, .split 3, .ext .unit 1 3 13 2 2 5 0 13683 5263,
     .ext .unit 1 3 13 2 2 10 0 13448 5428, .ext .unit 1 3 13 2 1 10 0 15425 6110]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-2242254), (-212760)⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.split 5, .split 1, .ext .unit 3 2 10 1 3 5 14942 0 8910, .ext .unit 3 3 10 1 3 5 13952 0 7679,
     .split 1, .split 0, .split 4, .split 5, .split 5, .ext .corr 2 2 10 1 3 10 14473 0 9023,
     .ext .corr 2 2 10 1 3 10 14473 0 9023, .split 3, .split 5,
     .ext .det 2 2 10 1 2 10 12499 0 8906, .ext .det 2 2 10 1 2 10 14160 0 8906, .split 2, .split 4,
     .split 0, .int .det 0 2 5 1 3 10 12928 0 9251, .int .det 2 2 5 1 3 10 12890 0 9723,
     .int .det 2 2 5 1 3 10 12890 0 8990, .ext .det 2 2 5 1 3 10 0 0 9209, .split 5, .split 4,
     .split 3, .ext .corr 2 2 5 1 2 5 12968 0 8028, .ext .corr 2 2 5 1 3 10 12890 0 8320,
     .ext .unit 2 2 5 1 2 5 15098 0 7332, .split 3, .split 5, .ext .corr 2 2 5 1 2 5 12968 0 7657,
     .ext .det 2 2 5 1 2 5 12968 0 7657, .split 2, .clamp, .ext .det 2 2 5 1 2 10 14629 0 7993,
     .ext .det 2 2 5 1 2 10 0 0 7874, .split 2, .split 0, .split 4, .split 5, .split 3,
     .ext .corr 3 2 10 1 2 10 13030 0 9632, .ext .corr 3 2 5 1 3 10 13421 0 10028,
     .ext .det 3 2 10 1 2 10 0 0 9775, .split 3, .split 5, .ext .unit 3 2 5 1 2 5 13499 0 8343,
     .ext .corr 3 2 5 1 2 5 0 0 8343, .clamp, .ext .det 3 2 5 1 2 10 0 0 8686,
     .ext .unit 3 2 5 1 2 10 0 0 9761, .ext .unit 3 2 5 1 3 10 0 0 9382, .split 0, .split 2,
     .split 1, .split 4, .split 5, .split 3, .ext .corr 2 3 10 1 2 10 13030 0 8137,
     .ext .corr 2 3 5 1 3 10 13421 0 8422, .ext .det 2 3 10 1 2 10 0 0 8240, .split 5,
     .ext .unit 2 3 5 1 2 5 13499 0 6881, .ext .corr 2 3 5 1 2 10 0 0 6881,
     .ext .unit 2 3 5 1 2 10 0 0 7017, .ext .unit 2 3 5 1 3 10 0 0 7245,
     .ext .unit 3 3 5 1 2 10 0 0 8129]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨95710000, 96425000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-212760), 799084⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.split 4, .split 3, .split 5, .split 2, .split 4, .split 4, .split 1,
     .int .det 2 0 10 2 2 10 6302 6302 9496, .ext .det 2 2 10 2 2 10 0 0 9005,
     .int .det 2 2 10 2 2 10 6283 6283 9047, .split 4, .int .det 2 2 10 1 2 10 6250 6250 8811,
     .int .det 2 2 5 1 2 10 6367 6367 8544, .ext .det 2 2 5 2 2 10 0 0 8877, .split 5, .split 4,
     .ext .det 2 2 5 2 2 10 0 12801 9133, .ext .det 2 2 5 2 2 10 0 12801 8648,
     .ext .corr 2 2 5 2 2 10 0 14763 8906, .split 5, .split 2, .split 4, .split 3, .split 5,
     .int .det 2 2 5 1 3 10 6445 6445 9363, .split 0, .int .det 0 2 5 1 2 3 0 12629 9143,
     .int .det 2 2 5 1 2 3 0 0 9599, .split 5, .int .det 2 2 5 1 3 3 6374 6374 9621, .split 0,
     .int .det 0 2 5 1 3 3 0 12786 9384, .int .det 2 2 5 1 3 3 0 0 9876, .split 3, .split 4,
     .int .det 2 2 5 1 2 10 6367 6367 9012, .int .det 2 2 5 1 2 10 6367 6367 8739, .split 5,
     .int .det 2 2 5 1 3 10 6445 6445 9124, .split 0, .int .det 0 2 5 1 2 3 0 14344 8898,
     .int .det 2 2 5 1 2 3 0 0 9369, .split 3, .ext .det 2 2 5 1 3 10 0 0 9091,
     .ext .det 2 2 5 1 3 10 0 0 9354, .split 5, .split 4, .split 3,
     .ext .det 2 2 5 2 2 3 0 14478 9347, .split 2, .ext .det 2 2 5 1 3 3 0 14657 9621,
     .int .corr 2 2 5 1 3 3 0 12748 9600, .split 3, .int .corr 2 2 5 1 2 10 0 14629 8850, .split 5,
     .ext .corr 2 2 5 1 2 3 0 14344 9100, .ext .corr 2 2 5 1 2 3 0 12591 9100, .split 4, .split 1,
     .ext .corr 2 0 5 2 2 3 0 14478 9720, .ext .corr 2 2 5 2 2 3 0 14478 9203, .split 4,
     .ext .corr 2 2 5 1 2 3 0 14344 9100, .ext .corr 2 2 5 1 2 10 0 14629 8816, .split 3, .split 5,
     .split 2, .split 4, .split 0, .int .det 0 2 5 1 2 10 6386 6386 7891,
     .ext .det 2 2 5 1 2 10 0 0 8279, .ext .det 2 2 5 1 1 5 6451 6451 7312,
     .ext .det 2 2 5 1 2 5 0 0 7591, .split 4, .split 5, .ext .corr 2 2 5 1 2 10 0 14629 8028,
     .ext .corr 2 2 5 2 1 10 0 12734 8028, .split 5, .ext .corr 2 2 5 1 1 5 0 14964 7237,
     .ext .unit 2 2 5 1 1 10 0 14495 7237, .split 2, .split 5, .split 4, .split 3, .split 4,
     .int .det 2 2 5 1 2 10 6367 6367 8431, .int .det 2 2 5 1 2 10 6367 6367 8085, .clamp, .split 4,
     .int .det 2 2 5 1 2 10 0 14629 8664, .clamp, .empty, .clamp, .split 3, .split 1,
     .ext .det 2 0 5 1 2 10 0 12771 7785, .ext .corr 2 2 5 1 2 10 0 0 7161, .clamp, .empty,
     .split 4, .split 5, .split 5, .ext .corr 2 2 5 1 2 10 0 14629 8365,
     .ext .corr 2 2 5 1 2 10 0 14629 8365, .split 3, .ext .corr 2 2 5 1 2 10 0 12734 8263,
     .ext .unit 2 2 13 1 2 3 0 15140 8491, .split 3, .split 5,
     .ext .corr 2 2 13 1 2 10 0 15425 7480, .ext .unit 2 2 13 1 1 10 0 13065 7480, .clamp,
     .ext .unit 2 2 13 1 2 10 0 13132 7686, .split 1, .split 0, .split 4, .split 5,
     .ext .det 0 0 13 1 2 10 0 0 8347, .split 5, .split 3, .ext .corr 0 0 13 1 2 10 0 0 8244,
     .ext .corr 0 0 13 1 2 10 0 0 8473, .ext .corr 0 0 13 1 2 10 0 13207 8347, .split 5,
     .ext .corr 0 0 13 1 2 10 0 0 7543, .split 5, .split 3, .ext .corr 0 0 13 1 2 10 0 0 7450,
     .ext .corr 0 0 6 1 2 10 0 0 7657, .ext .unit 0 0 13 1 2 10 0 13207 7543,
     .ext .unit 2 0 13 1 2 10 0 0 8394, .ext .unit 2 2 13 1 2 10 0 0 7562]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨95710000, 96425000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, 799084, 1810930⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.split 5, .split 4, .split 5, .split 3, .ext .corr 2 2 5 2 2 10 0 14763 8906, .split 4,
     .ext .corr 2 2 5 2 2 3 0 14478 9465, .ext .unit 2 2 13 1 2 3 0 15140 8962,
     .ext .unit 2 2 5 2 2 3 0 14478 9023, .split 3, .ext .unit 2 2 5 2 1 10 0 12734 7657,
     .ext .unit 2 2 13 1 2 10 0 13132 7935, .ext .unit 2 2 13 2 2 3 0 13056 8467]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨96425000, 97140000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-212760), 1814824⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.split 2, .split 4, .split 1, .split 0, .splitAt 5 742528, .split 3,
     .ext .det 3 0 5 2 2 10 0 0 9901, .split 3, .ext .corr 3 0 5 1 2 10 0 0 10163,
     .ext .corr 3 0 5 1 3 3 0 0 10491, .split 3, .ext .unit 3 0 5 2 2 10 0 13369 9901,
     .ext .unit 3 0 5 1 2 3 0 13160 10310, .ext .unit 3 0 5 2 2 3 0 0 10656,
     .ext .unit 3 2 5 2 2 3 0 0 9769, .split 1, .split 0, .split 2, .split 4, .splitAt 5 652088,
     .ext .corr 3 0 5 1 2 4 0 0 9176, .ext .unit 3 0 5 1 1 10 0 13235 9176,
     .ext .unit 3 0 5 1 1 10 0 0 8390, .ext .unit 3 0 5 1 2 10 0 0 8747,
     .ext .unit 3 0 5 1 1 4 0 0 9321, .ext .unit 3 2 5 1 1 4 0 0 8388,
     .ext .unit 3 2 5 2 2 10 0 0 9382]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨95710000, 97140000, 96425000, 97140000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-212760), 1816330⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.split 0, .split 2, .split 4, .split 1, .split 0, .splitAt 5 742342, .split 3,
     .ext .corr 0 3 5 2 2 10 0 0 7952, .split 4, .ext .corr 0 3 5 1 3 3 0 0 8463,
     .ext .corr 0 3 5 1 2 10 0 0 7941, .split 3, .ext .unit 0 3 5 2 2 10 0 13369 7952,
     .ext .unit 0 3 5 1 2 3 0 13160 8219, .ext .unit 2 3 5 2 2 3 0 0 8446,
     .ext .unit 2 3 5 2 2 3 0 0 7656, .split 4, .split 5, .split 3,
     .ext .corr 2 3 5 1 2 10 0 0 6879, .split 1, .ext .unit 2 3 5 1 2 10 0 0 7450,
     .ext .unit 2 3 5 1 2 10 0 0 6772, .ext .unit 2 3 5 1 1 10 0 13197 6966,
     .ext .unit 2 3 13 1 1 10 0 0 6048, .ext .unit 2 3 5 2 2 10 0 0 7245, .clamp,
     .ext .unit 3 3 5 1 2 10 0 0 8129]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 86248624, 87498750,
   0, 2500250, 2500250, 5000500, (-2513896), 2022231⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.split 1, .split 0, .split 2, .split 4, .split 4, .split 3, .ext .unit 2 2 5 2 3 10 0 0 9063,
     .split 3, .ext .unit 2 2 5 2 3 10 0 0 9292, .ext .unit 2 2 5 1 3 10 0 0 9576,
     .ext .unit 2 2 5 2 3 10 0 0 8656, .ext .unit 2 2 13 1 2 5 0 0 7552,
     .ext .unit 2 2 11 2 3 5 0 0 8229, .ext .unit 3 2 5 2 3 5 0 0 9234,
     .ext .unit 3 3 5 2 3 5 0 0 7462]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 1250124, 2500250, 3750374, (-194308), 1014664⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 4, .split 3, .split 2,
     .int .det 1 1 5 3 3 5 6393 6393 9157, .int .det 1 1 5 3 3 5 6393 6393 9098, .split 2, .split 4,
     .int .det 1 1 5 3 3 5 6393 6393 9329, .int .det 1 1 13 2 3 5 6514 6514 9129, .split 4,
     .int .det 1 1 13 3 10 5 6663 6663 9281, .int .det 1 1 13 3 3 5 6592 6592 9066, .split 2,
     .split 3, .int .det 1 1 5 3 3 5 6393 6393 8705, .split 4,
     .int .det 1 1 13 2 3 5 6514 6514 8901, .int .det 1 1 13 2 3 5 6514 6514 8644, .split 3,
     .int .det 1 1 13 3 3 5 6592 6592 8612, .split 4, .split 0,
     .int .det 1 1 13 3 3 5 6592 6592 8668, .int .det 1 1 13 3 3 5 6592 6592 8982, .split 1,
     .int .det 1 1 13 2 3 5 6514 6514 8734, .int .det 1 1 13 2 3 5 6514 6514 8350, .split 2,
     .split 4, .split 5, .split 0, .int .det 2 1 5 3 3 5 6533 6533 9699,
     .ext .det 2 1 5 3 3 5 0 0 10093, .int .det 2 1 5 3 3 5 0 13067 9890, .split 3,
     .int .det 2 1 5 3 3 5 6533 6533 9381, .split 4, .int .det 2 1 13 2 3 5 6654 6654 9600,
     .int .det 2 1 13 2 3 5 6654 6654 9329, .ext .det 2 1 13 3 3 5 0 0 9592, .split 0, .split 2,
     .split 4, .split 1, .split 4, .int .det 1 2 5 3 3 5 6533 6533 8731,
     .int .det 1 2 5 3 3 5 6533 6533 8521, .int .det 1 2 5 3 3 5 0 0 8238, .split 1, .split 5,
     .split 2, .ext .det 1 2 5 2 3 5 6455 6455 8173, .ext .det 1 2 13 2 3 5 0 0 8129,
     .ext .det 1 2 13 2 3 5 0 13309 8151, .ext .det 1 2 13 2 3 5 0 0 7740, .split 0,
     .ext .det 1 2 13 3 3 5 0 0 7990, .ext .det 1 2 13 3 3 5 0 0 8277,
     .ext .det 2 2 13 3 3 5 0 0 8808, .split 1, .split 0, .split 5, .split 4,
     .ext .det 1 1 13 3 3 5 0 13184 9157, .split 2, .ext .det 1 1 13 3 3 5 0 13184 8732,
     .ext .det 1 1 13 3 3 5 0 13184 8640, .split 4, .ext .det 1 1 13 3 3 5 0 13184 9157,
     .ext .corr 1 1 13 3 3 5 0 13184 8687, .split 5, .split 4, .ext .det 2 1 13 3 3 5 0 13465 9862,
     .split 2, .ext .det 2 1 13 3 3 5 0 13465 9414, .ext .det 2 1 13 3 3 5 0 13465 9319, .split 4,
     .ext .corr 2 1 13 3 3 5 0 13465 9862, .ext .corr 2 1 13 3 3 5 0 13465 9368, .split 0, .split 5,
     .split 4, .ext .det 1 2 13 3 3 5 0 13465 8407, .split 2, .ext .det 1 2 13 3 3 5 0 13465 7948,
     .ext .det 1 2 13 3 3 5 0 13465 7850, .split 4, .ext .corr 1 2 13 3 3 5 0 13465 8407,
     .ext .corr 1 2 13 3 3 5 0 13465 7901, .split 2, .split 1, .split 5,
     .ext .det 2 2 13 3 3 5 0 0 9059, .ext .corr 2 2 13 3 3 5 0 13746 9059,
     .ext .corr 2 2 13 3 3 5 0 0 8629, .ext .corr 2 2 13 3 3 5 0 0 8767]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 2500250, 3750374, (-194308), 410178⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.split 4, .split 2, .split 3, .split 5, .split 4, .int .det 1 1 13 2 10 10 6467 6467 9486,
     .int .det 1 1 13 2 3 10 6396 6396 9282, .split 4, .int .det 1 1 13 2 3 10 0 12793 9486,
     .int .det 1 1 13 2 3 10 0 12793 9282, .split 5, .split 4, .split 2,
     .int .det 1 1 13 2 10 10 6467 6467 9741, .int .det 1 1 13 2 10 10 6467 6467 9732, .split 3,
     .int .det 1 1 13 2 10 10 6467 6467 9457, .int .det 1 1 13 2 10 10 6467 6467 9606, .split 4,
     .split 0, .int .det 1 1 13 2 10 10 0 12935 9560, .int .det 1 1 13 2 10 10 0 12935 9924,
     .split 3, .int .det 1 1 13 2 10 10 0 12935 9457, .int .det 1 1 13 2 10 10 0 12935 9606,
     .split 3, .split 5, .split 4, .int .det 1 1 13 3 10 5 6663 6663 9448, .split 0,
     .int .det 1 1 13 2 10 5 6585 6585 9066, .int .det 1 1 13 2 10 5 6585 6585 9401, .split 4,
     .int .det 1 1 13 3 10 5 0 13326 9448, .int .det 1 1 13 3 10 5 0 13326 9230, .split 5, .split 4,
     .split 3, .int .det 1 1 13 2 10 10 6467 6467 9639, .split 0,
     .int .det 1 1 13 2 10 10 6467 6467 9620, .int .det 1 1 13 2 10 10 6467 6467 9996, .split 3,
     .int .det 1 1 13 2 10 5 6585 6585 9416, .split 2, .int .det 1 1 13 2 10 10 6467 6467 9584,
     .int .det 1 1 13 2 10 10 6467 6467 9567, .split 5, .split 4, .split 0,
     .int .det 1 1 13 2 10 10 0 12935 9538, .int .det 1 1 13 2 10 10 0 12935 9905, .split 3,
     .ext .det 1 1 13 2 10 10 0 12935 9416, .int .det 1 1 13 2 10 10 0 12935 9575, .split 4,
     .ext .det 1 1 13 2 10 10 0 12935 9717, .ext .det 1 1 13 2 10 10 0 12935 9492, .split 2,
     .split 3, .split 5, .split 4, .int .det 1 1 13 2 3 5 6514 6514 9051, .split 0,
     .int .det 1 1 13 2 3 5 6514 6514 8632, .int .det 1 1 13 2 3 5 6514 6514 8955, .split 4,
     .int .det 1 1 13 2 3 5 0 13027 9051, .split 0, .ext .det 1 1 13 2 3 5 0 13027 8632,
     .ext .det 1 1 13 2 3 5 0 13027 8955, .split 5, .split 4, .split 3,
     .int .det 1 1 13 2 10 10 6467 6467 9221, .split 0, .int .det 1 1 13 2 10 10 6467 6467 9191,
     .int .det 1 1 13 2 10 10 6467 6467 9552, .split 3, .int .det 1 1 13 2 3 5 6514 6514 8955,
     .split 2, .int .det 1 1 13 2 3 10 6396 6396 9112, .int .det 1 1 13 2 10 10 6467 6467 9079,
     .split 5, .split 4, .split 0, .ext .det 1 1 13 2 3 10 0 15872 9119,
     .ext .det 1 1 13 2 3 10 0 12793 9472, .split 0, .ext .det 1 1 13 2 3 10 0 15872 8854,
     .ext .det 1 1 13 2 3 10 0 12793 9200, .split 0, .ext .det 1 1 13 2 3 10 0 15872 8990,
     .ext .det 1 1 13 2 3 10 0 15872 9340, .split 3, .split 5, .split 4, .split 2,
     .int .det 1 1 13 2 10 5 6585 6585 8999, .int .det 1 1 13 2 10 5 6585 6585 8961, .split 2,
     .ext .det 1 1 13 2 3 5 6514 6514 8722, .ext .det 1 1 13 2 10 5 6585 6585 8672, .split 5,
     .split 4, .ext .det 1 1 13 2 3 5 0 13027 8980, .ext .det 1 1 13 2 3 5 0 13027 8698,
     .ext .det 1 1 13 2 3 5 0 13027 8843, .split 5, .split 4, .split 3, .split 1,
     .int .det 1 1 13 2 10 5 6585 6585 9356, .int .det 1 1 13 2 10 5 6585 6585 8963, .split 2,
     .int .det 1 1 13 2 10 10 6467 6467 9330, .split 1, .int .det 1 1 13 2 10 5 6585 6585 9502,
     .ext .det 1 1 13 2 10 5 0 0 9100, .split 2, .split 3, .ext .det 1 1 13 2 10 5 6585 6585 8895,
     .ext .det 1 1 13 2 10 5 6585 6585 9043, .split 3, .ext .det 1 1 13 2 10 5 6585 6585 8850,
     .split 0, .ext .det 1 1 13 2 10 5 6585 6585 8830, .ext .det 1 1 13 2 10 5 0 0 9187, .split 5,
     .split 4, .split 2, .ext .det 1 1 13 2 10 10 0 12935 9250, .split 0,
     .ext .det 1 1 13 2 10 5 0 13170 9047, .ext .det 1 1 13 2 10 5 0 0 9402, .split 2,
     .ext .det 1 1 13 2 10 5 0 13170 8965, .ext .det 1 1 13 2 10 5 0 13170 8923, .split 4, .split 0,
     .ext .det 1 1 13 2 10 10 0 12935 9063, .ext .det 1 1 13 2 10 10 0 12935 9417, .split 0,
     .ext .det 1 1 13 2 10 5 0 13170 8776, .ext .det 1 1 13 2 10 5 0 13170 9123]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 2500250, 3750374, (-194308), 410178⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.split 2, .split 4, .split 3, .split 5, .split 4, .int .det 2 1 13 2 10 10 6608 6608 10243,
     .int .det 2 1 13 2 3 10 6537 6537 10028, .split 3, .int .det 2 1 13 2 3 10 0 13074 10081,
     .int .det 2 1 13 2 3 10 0 13074 10204, .split 5, .split 0, .split 1, .split 4,
     .int .det 2 1 13 2 10 10 6608 6608 10531, .int .det 2 1 13 2 10 10 6608 6608 10316,
     .int .det 2 1 13 2 10 10 0 0 10022, .int .det 2 1 13 2 10 10 0 0 10684, .split 5, .split 3,
     .int .det 2 1 13 2 10 10 0 13216 10358, .int .det 2 1 13 2 10 10 0 13216 10547,
     .ext .det 2 1 13 2 10 10 0 13216 10448, .split 3, .split 5, .split 4,
     .int .det 2 1 13 2 3 5 6654 6654 9784, .int .det 2 1 13 2 3 5 6654 6654 9509, .split 4,
     .int .det 2 1 13 2 3 5 0 13309 9784, .ext .det 2 1 13 2 3 5 0 13309 9509, .split 5, .split 0,
     .split 1, .split 4, .int .det 2 1 6 2 10 10 6608 6608 10072, .split 2,
     .ext .det 2 1 13 2 3 10 6537 6537 9814, .ext .det 2 1 13 2 10 5 0 0 9780,
     .ext .det 2 1 13 2 10 10 0 0 9518, .ext .det 2 1 13 2 10 10 0 0 10172, .split 5, .split 4,
     .ext .det 2 1 13 2 3 10 0 13074 10082, .ext .det 2 1 13 2 3 10 0 13074 9798, .split 0,
     .ext .det 2 1 13 2 3 10 0 13074 9731, .ext .det 2 1 13 2 3 10 0 13074 10172, .split 1,
     .split 0, .split 2, .split 4, .ext .det 2 1 13 2 10 10 0 0 10237, .split 3,
     .ext .det 2 1 13 2 3 5 0 0 9596, .ext .det 2 1 13 2 10 5 0 0 9894,
     .ext .det 2 1 13 2 10 5 0 0 9972, .ext .det 2 1 13 2 10 5 0 0 10426,
     .ext .det 2 1 13 2 10 5 0 0 9783]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94280000, 95710000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 2500250, 3750374, 410178, 1014664⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.split 0, .split 4, .split 5, .split 2, .split 3, .ext .det 1 1 13 2 3 10 0 12793 9387,
     .split 3, .ext .det 1 1 13 2 3 10 0 15872 9564, .ext .det 1 1 13 2 10 10 0 16157 9715,
     .split 3, .split 0, .ext .det 1 1 13 3 10 10 0 13092 9178,
     .ext .det 1 1 13 3 10 10 0 13092 9516, .split 5, .split 0,
     .ext .det 1 1 13 2 10 10 0 12935 9431, .ext .det 1 1 13 2 10 10 0 12935 9795, .split 0,
     .ext .det 1 1 13 2 10 10 0 12935 9431, .ext .det 1 1 13 2 10 10 0 12935 9795, .split 3,
     .ext .corr 1 1 13 3 3 10 0 16185 9366, .split 5, .ext .corr 1 1 13 2 10 10 0 16157 9622,
     .ext .corr 1 1 13 2 3 10 0 15872 9622, .split 5, .split 3, .split 2,
     .ext .det 1 1 13 2 3 10 0 15872 8924, .split 5, .ext .det 1 1 13 2 3 5 0 13027 8843,
     .ext .det 1 1 13 2 3 5 0 13027 8843, .split 2, .split 4, .ext .det 1 1 13 2 3 10 0 15872 9290,
     .ext .corr 1 1 13 2 3 10 0 15872 9022, .split 5, .split 4,
     .ext .det 1 1 13 2 10 10 0 12935 9235, .split 0, .ext .det 1 1 13 2 3 5 0 13027 8776,
     .ext .det 1 1 13 2 3 5 0 13027 9123, .split 4, .ext .corr 1 1 13 2 10 10 0 12935 9235,
     .split 0, .ext .corr 1 1 14 2 3 10 0 13540 8776, .ext .corr 1 1 14 2 3 10 0 13540 9123,
     .split 3, .split 0, .ext .corr 1 1 13 2 3 10 0 15872 8726,
     .ext .corr 1 1 13 2 3 10 0 15872 9052, .split 4, .ext .corr 1 1 13 2 3 10 0 15872 9264,
     .split 0, .ext .corr 1 1 13 2 3 10 0 15872 8816, .ext .corr 1 1 13 2 3 10 0 15872 9163,
     .split 4, .split 5, .split 3, .split 5, .ext .det 2 1 13 3 3 10 0 13231 10118,
     .ext .det 2 1 13 3 3 10 0 13231 10118, .split 2, .split 5,
     .ext .det 2 1 13 2 10 10 0 13216 10448, .ext .det 2 1 13 2 3 10 0 13074 10448, .split 0,
     .split 5, .ext .det 2 1 13 2 10 10 0 13216 10203, .ext .det 2 1 13 2 10 10 0 13216 10203,
     .ext .corr 2 1 13 2 10 10 0 0 10664, .split 3, .split 2,
     .ext .corr 2 1 13 3 3 10 0 13231 10139, .ext .corr 2 1 13 3 3 10 0 13231 10096, .split 5,
     .split 2, .ext .corr 2 1 13 2 3 10 0 13074 10448, .ext .corr 2 1 13 3 10 10 0 13373 10426,
     .ext .corr 2 1 13 2 3 10 0 15872 10437, .split 5, .split 3, .split 2, .split 0,
     .ext .det 2 1 13 2 3 10 0 13074 9453, .ext .det 2 1 13 2 3 10 0 13074 9860, .split 4,
     .ext .det 2 1 13 3 3 5 0 13465 9714, .ext .corr 2 1 13 2 3 5 0 13309 9417, .split 2, .split 5,
     .split 0, .ext .det 2 1 13 2 3 10 0 13074 9731, .ext .det 2 1 13 2 3 10 0 13074 10172,
     .split 0, .ext .corr 2 1 13 2 3 10 0 13074 9731, .ext .corr 2 1 13 2 3 10 0 13074 10172,
     .split 0, .split 1, .split 5, .ext .det 2 1 13 2 10 10 0 13216 9878,
     .ext .corr 2 1 13 2 3 10 0 13074 9878, .ext .corr 2 1 13 2 10 10 0 0 9453,
     .ext .corr 2 1 13 2 10 10 0 0 10112, .split 3, .split 5, .ext .corr 2 1 13 2 3 10 0 13074 9612,
     .ext .corr 2 1 13 2 3 10 0 13074 9612, .split 5, .split 4,
     .ext .corr 2 1 13 2 3 10 0 15872 10058, .ext .corr 2 1 13 2 3 10 0 15872 9763, .split 1,
     .ext .corr 2 1 13 2 3 10 0 15872 10129, .ext .corr 2 1 13 2 3 10 0 15872 9697]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 87498750, 88748874,
   1250124, 2500250, 2500250, 3750374, (-194308), 1014664⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.split 5, .split 2, .split 4, .split 3, .split 1, .split 5, .split 4,
     .int .det 1 2 13 2 10 10 6608 6608 8920, .int .det 1 2 13 2 3 10 6537 6537 8706, .split 2,
     .int .det 1 2 13 2 3 10 0 13074 8828, .int .det 1 2 13 2 3 10 0 13074 8805, .split 2,
     .int .det 1 2 13 2 3 10 0 0 8427, .ext .det 1 2 13 2 10 10 0 0 8403, .split 5, .split 1,
     .split 0, .split 4, .int .det 1 2 13 2 10 10 6608 6608 8986,
     .int .det 1 2 13 2 10 10 6608 6608 8769, .int .det 1 2 13 2 10 10 0 0 9221,
     .int .det 1 2 13 2 10 10 0 0 8632, .split 5, .split 3, .int .det 1 2 13 2 10 10 0 13216 8777,
     .int .det 1 2 13 2 10 10 0 13216 8913, .ext .det 1 2 13 2 10 10 0 13216 8842, .split 3,
     .split 5, .split 1, .split 4, .int .det 1 2 13 2 3 5 6654 6654 8462,
     .ext .det 1 2 13 2 3 5 6654 6654 8186, .ext .det 1 2 13 2 3 5 0 0 7906, .split 4,
     .int .det 1 2 13 2 3 5 0 13309 8257, .split 0, .ext .det 1 2 13 2 3 5 0 13309 7831,
     .ext .det 1 2 13 2 3 5 0 13309 8126, .split 5, .split 1, .split 0, .split 4, .split 2,
     .ext .det 1 2 13 2 10 10 6608 6608 8536, .ext .det 1 2 13 2 10 10 0 0 8507, .split 2,
     .ext .det 1 2 13 2 3 10 6537 6537 8261, .ext .det 1 2 13 2 10 5 0 0 8221,
     .ext .det 1 2 13 2 10 10 0 0 8713, .ext .det 1 2 13 2 10 10 0 0 8110, .split 5, .split 4,
     .ext .det 1 2 13 2 3 10 0 13074 8471, .ext .det 1 2 13 2 3 10 0 13074 8181, .split 1,
     .ext .det 1 2 13 2 3 10 0 13074 8545, .ext .det 1 2 13 2 3 10 0 13074 8110, .split 1, .split 0,
     .split 2, .split 4, .ext .det 1 2 13 2 10 10 0 0 8729, .split 3,
     .ext .det 1 2 13 2 3 5 0 0 8116, .ext .det 1 2 13 2 10 5 0 0 8332,
     .ext .det 1 2 13 2 10 5 0 0 8455, .ext .det 1 2 13 2 10 5 0 0 8794,
     .ext .det 1 2 13 2 10 5 0 0 8209, .split 4, .split 5, .split 3, .split 5,
     .ext .det 1 2 13 3 3 10 0 13231 8594, .ext .det 1 2 13 3 3 10 0 13231 8594, .split 2, .split 5,
     .ext .det 1 2 13 2 10 10 0 13216 8842, .ext .corr 1 2 13 2 3 10 0 13074 8842, .split 1,
     .split 5, .ext .det 1 2 13 2 10 10 0 13216 9013, .ext .det 1 2 13 2 10 10 0 13216 9013,
     .ext .corr 1 2 13 2 10 10 0 0 8595, .split 3, .split 2, .ext .corr 1 2 13 3 3 10 0 13231 8618,
     .ext .corr 1 2 13 3 3 10 0 13231 8569, .split 5, .split 2,
     .ext .corr 1 2 13 2 3 10 0 13074 8842, .ext .corr 1 2 13 3 10 10 0 13373 8807,
     .ext .corr 1 2 13 2 3 10 0 15872 8825, .split 5, .split 2, .split 3, .split 1,
     .ext .det 1 2 13 2 3 10 0 13074 8328, .ext .corr 1 2 13 2 3 10 0 13074 7906, .split 5,
     .split 1, .ext .det 1 2 13 2 3 10 0 13074 8545, .ext .corr 1 2 13 2 3 10 0 13074 8110,
     .split 0, .ext .corr 1 2 13 2 3 10 0 13074 8175, .ext .corr 1 2 13 2 3 10 0 13074 8495,
     .split 1, .split 0, .split 3, .ext .det 1 2 13 2 3 5 0 13309 8093, .split 5, .split 2,
     .ext .det 1 2 13 2 3 10 0 13074 8332, .ext .det 1 2 13 2 10 5 0 0 8292,
     .ext .corr 1 2 13 2 3 10 0 13074 8312, .ext .corr 1 2 13 2 3 5 0 0 8507,
     .ext .corr 1 2 13 2 3 5 0 0 7912, .split 3, .split 2, .ext .corr 1 2 13 2 3 10 0 15872 8120,
     .split 1, .ext .corr 1 2 13 3 3 5 0 13465 8242, .ext .corr 1 2 13 3 3 5 0 13465 7816, .split 2,
     .split 3, .ext .corr 1 2 13 2 3 10 0 15872 8270, .ext .corr 1 2 13 2 3 10 0 15872 8397,
     .split 4, .split 1, .ext .corr 1 2 13 2 3 10 0 13074 8621,
     .ext .corr 1 2 13 2 3 10 0 13074 8187, .split 5, .ext .corr 1 2 14 2 3 10 0 13821 8092,
     .ext .corr 1 2 14 2 3 10 0 13821 8092]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 87498750, 88748874,
   1250124, 2500250, 2500250, 3750374, (-194308), 1014664⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.split 2, .split 5, .split 4, .ext .det 2 2 13 2 10 10 0 0 9435,
     .ext .det 2 2 6 2 3 5 0 0 8902, .split 1, .split 0, .split 4, .split 5, .split 3,
     .ext .det 2 2 13 2 3 10 0 0 9332, .ext .det 2 2 13 2 10 10 0 0 9602,
     .ext .corr 2 2 13 2 3 10 0 13355 9453, .split 5, .split 3, .ext .det 2 2 13 2 3 10 0 0 8824,
     .ext .corr 2 2 13 2 3 10 0 0 9079, .split 3, .ext .corr 2 2 13 2 3 10 0 13355 8824,
     .ext .corr 2 2 13 2 3 10 0 13355 9079, .split 4, .ext .corr 2 2 13 2 3 10 0 0 9864,
     .ext .corr 2 2 13 2 3 10 0 0 9334, .split 4, .ext .corr 2 2 13 2 3 10 0 0 9213, .split 0,
     .ext .corr 2 2 13 2 3 10 0 0 8487, .ext .corr 2 2 13 2 3 10 0 0 8863, .split 4,
     .ext .corr 2 2 13 3 10 10 0 0 9394, .split 0, .ext .corr 2 2 13 2 3 5 0 0 8633,
     .ext .corr 2 2 13 2 3 5 0 0 9019]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 1250124, 3750374, 5000500, (-194308), 1014664⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 4, .split 2, .split 5, .split 0,
     .ext .det 1 1 13 2 3 5 6514 6514 8011, .ext .det 1 1 13 2 3 5 6514 6514 8305,
     .ext .det 1 1 13 2 3 5 0 13027 8154, .split 3, .ext .det 1 1 13 3 3 13 6791 6791 7989,
     .split 5, .ext .det 1 1 13 2 3 5 6514 6514 8059, .split 0, .ext .det 1 1 13 2 3 5 0 13027 7914,
     .ext .det 1 1 13 2 3 5 0 13027 8211, .split 2, .split 5,
     .ext .det 1 1 13 2 2 13 6634 6634 7425, .ext .det 1 1 13 2 2 5 0 12871 7425, .split 5,
     .ext .det 1 1 13 2 3 13 6713 6713 7218, .split 1, .ext .det 1 1 13 2 3 13 0 13425 7433,
     .ext .det 1 1 13 2 3 13 0 13425 6996, .split 2, .split 4, .split 5,
     .ext .det 2 1 13 2 3 5 6654 6654 8808, .ext .det 2 1 13 2 3 5 0 13309 8808, .split 4,
     .ext .det 2 1 13 2 2 5 6576 6576 8252, .ext .det 2 1 13 2 2 13 6775 6775 7822, .split 1,
     .ext .det 2 1 13 2 3 13 0 0 8494, .ext .det 2 1 13 2 3 13 0 0 8049, .split 0, .split 2,
     .split 4, .split 5, .ext .det 1 2 13 2 3 5 6654 6654 7320, .split 0,
     .ext .det 1 2 13 2 3 5 0 13309 7189, .ext .det 1 2 13 2 3 5 0 0 7458, .split 1, .split 2,
     .ext .det 1 2 13 2 2 5 6576 6576 6801, .ext .det 1 2 13 2 2 13 0 0 6699,
     .ext .det 1 2 6 2 2 5 0 0 6262, .split 4, .ext .det 1 2 6 2 3 5 0 0 7170,
     .ext .det 1 2 13 2 3 13 0 0 6283, .split 2, .ext .det 2 2 13 2 2 5 0 0 7519,
     .ext .det 2 2 13 2 3 13 0 0 7329, .split 0, .split 1, .split 4, .split 5, .split 2,
     .ext .det 1 1 13 2 2 5 0 12871 8154, .ext .det 1 1 13 3 3 5 0 13184 8015,
     .ext .corr 1 1 13 3 2 5 0 16341 8087, .split 5, .split 4, .ext .corr 1 1 13 2 2 5 0 16028 7534,
     .ext .corr 1 1 13 2 2 13 0 16824 7104, .ext .corr 1 1 13 2 2 5 0 16028 7326, .split 4,
     .split 5, .split 5, .ext .det 1 2 13 2 3 5 0 13309 7248, .ext .corr 1 2 13 2 2 5 0 13152 7248,
     .split 4, .ext .corr 1 2 13 3 2 5 0 13309 7427, .ext .corr 1 2 13 3 2 5 0 13309 7057, .split 5,
     .split 2, .split 1, .ext .corr 1 2 13 2 2 5 0 13152 6751, .ext .corr 1 2 13 2 2 5 0 13152 6262,
     .split 1, .ext .corr 1 2 13 2 2 13 0 13550 6530, .ext .corr 1 2 13 2 2 13 0 0 6026, .split 4,
     .ext .corr 1 2 13 2 2 5 0 16028 6635, .ext .unit 1 2 13 2 2 5 0 16028 6152, .split 1, .split 4,
     .split 5, .split 2, .ext .det 2 1 13 2 2 5 0 13152 8808, .ext .corr 2 1 13 3 3 5 0 13465 8665,
     .split 2, .ext .corr 2 1 13 2 2 5 0 13152 8808, .ext .corr 2 1 13 3 3 5 0 13465 8665, .split 5,
     .split 4, .ext .corr 2 1 13 2 2 5 0 13152 8160, .ext .corr 2 1 13 2 2 13 0 13550 7711,
     .split 4, .ext .corr 2 1 13 2 2 5 0 13152 8160, .ext .corr 2 1 13 2 2 5 0 16028 7711, .split 2,
     .split 1, .split 0, .split 2, .split 4, .ext .corr 2 2 13 2 2 5 0 0 8017,
     .ext .corr 2 2 13 2 2 5 0 0 7221, .ext .corr 2 2 13 2 2 5 0 0 7558,
     .ext .corr 2 2 13 2 2 5 0 0 7930, .ext .unit 2 2 13 2 2 5 0 0 7268,
     .ext .unit 2 2 13 3 2 5 0 0 7329]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 3750374, 4375436, (-194308), 410178⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.split 2, .split 3, .split 5, .split 4, .split 0, .ext .det 1 1 6 2 3 5 6514 6514 8341,
     .ext .det 1 1 6 2 3 5 6514 6514 8657, .ext .det 1 1 13 2 3 5 6514 6514 8164, .split 4,
     .split 0, .ext .det 1 1 13 2 3 5 0 13027 8341, .ext .det 1 1 13 2 3 5 0 13027 8657,
     .ext .det 1 1 13 2 3 5 0 13027 8164, .split 5, .split 4, .split 2, .split 0,
     .ext .det 1 1 13 1 3 5 6480 6480 8578, .ext .det 1 1 13 1 3 5 6480 6480 8917, .split 1,
     .ext .det 1 1 13 2 3 5 6514 6514 8900, .ext .det 1 1 13 2 3 5 6514 6514 8486, .split 2,
     .ext .det 1 1 13 1 3 5 6480 6480 8410, .split 0, .ext .det 1 1 13 1 3 5 6480 6480 8188,
     .ext .det 1 1 13 1 3 5 6480 6480 8518, .split 5, .split 4, .split 0,
     .ext .det 1 1 13 2 3 5 0 13027 8555, .ext .det 1 1 13 2 3 5 0 13027 8893, .split 0,
     .ext .det 1 1 13 2 3 5 0 13027 8219, .ext .det 1 1 13 2 3 5 0 13027 8549, .split 3,
     .ext .det 1 1 13 2 3 5 0 13027 8491, .ext .det 1 1 13 2 3 10 0 15872 8625, .split 3, .split 5,
     .split 4, .split 2, .ext .det 1 1 13 2 3 5 6514 6514 8409,
     .ext .det 1 1 13 2 3 5 6514 6514 8346, .ext .det 1 1 13 2 3 5 6514 6514 8018, .split 5,
     .split 2, .ext .det 1 1 13 2 3 5 0 13027 8238, .ext .det 1 1 13 2 3 5 0 13027 8168, .split 0,
     .ext .det 1 1 13 2 3 5 0 13027 8052, .ext .det 1 1 13 2 3 5 0 13027 8364, .split 5, .split 4,
     .split 2, .split 3, .ext .det 1 1 13 2 3 5 6514 6514 8576,
     .ext .det 1 1 13 2 10 5 6585 6585 8719, .split 3, .ext .det 1 1 13 2 10 5 6585 6585 8518,
     .split 0, .ext .det 1 1 13 2 10 5 6585 6585 8496, .ext .det 1 1 13 2 10 5 0 0 8844, .split 3,
     .split 0, .ext .det 1 1 13 2 3 5 6514 6514 8022, .ext .det 1 1 13 2 3 5 6514 6514 8347,
     .split 2, .ext .det 1 1 13 2 3 5 6514 6514 8353, .ext .det 1 1 14 2 10 5 6958 6958 8283,
     .split 4, .split 5, .split 3, .ext .det 1 1 13 2 3 5 0 13027 8547, .split 0,
     .ext .det 1 1 14 2 10 5 0 13916 8523, .ext .det 1 1 14 2 10 5 0 13916 8871, .split 1,
     .ext .det 1 1 14 2 3 5 0 13774 8823, .ext .det 1 1 14 2 3 5 0 13774 8405, .split 5, .split 2,
     .ext .det 1 1 14 2 3 5 0 13774 8282, .split 0, .ext .det 1 1 14 2 3 5 0 13774 8048,
     .ext .det 1 1 14 2 3 5 0 0 8379, .split 3, .ext .det 1 1 14 2 3 5 0 13774 8180, .split 0,
     .ext .det 1 1 14 2 3 5 0 13774 8154, .ext .corr 1 1 14 2 3 5 0 13774 8493]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 4375436, 5000500, (-194308), 410178⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.split 2, .split 3, .split 5, .split 0, .ext .det 1 1 13 1 3 5 8104 8104 7444,
     .ext .det 1 1 13 1 3 5 6480 6480 7740, .split 4, .ext .det 1 1 13 2 3 5 0 13027 7792,
     .ext .det 1 1 13 2 3 5 0 16341 7372, .split 5, .split 4, .split 1,
     .ext .det 1 1 13 1 3 5 8104 8104 8216, .ext .det 1 1 13 1 3 5 6480 6480 7773, .split 1,
     .ext .det 1 1 13 1 3 5 6480 6480 7796, .ext .det 1 1 13 1 3 5 6480 6480 7331, .split 4,
     .split 5, .ext .det 1 1 13 1 3 5 0 16207 7998, .ext .corr 1 1 14 1 3 5 0 13707 7998, .split 5,
     .split 0, .ext .det 1 1 14 1 3 5 0 13707 7415, .ext .corr 1 1 14 1 3 5 0 13707 7727,
     .ext .corr 1 1 14 1 3 5 0 13707 7567, .split 3, .split 5, .split 4,
     .ext .det 1 1 13 2 3 5 6514 6514 7612, .ext .det 1 1 13 2 3 5 6514 6514 7150, .split 4,
     .split 1, .ext .det 1 1 13 2 3 5 0 13027 7827, .ext .det 1 1 13 2 3 5 0 13027 7389, .split 5,
     .ext .det 1 1 14 2 3 5 0 13774 7150, .ext .corr 1 1 14 2 3 5 0 13774 7150, .split 5, .split 4,
     .split 3, .split 0, .ext .det 1 1 14 2 3 5 6887 6887 7612,
     .ext .det 1 1 14 2 3 5 6887 6887 7927, .split 2, .ext .det 1 1 14 1 3 5 6854 6854 7941,
     .ext .det 1 1 14 2 3 5 6887 6887 7850, .split 3, .ext .det 1 1 14 1 3 5 6854 6854 7294,
     .split 4, .ext .det 1 1 14 1 3 5 6854 6854 7544, .ext .det 1 1 14 1 3 5 6854 6854 7288,
     .split 4, .split 5, .split 2, .ext .det 1 1 14 2 3 5 0 13774 7873, .split 0,
     .ext .det 1 1 14 2 3 5 0 13774 7624, .ext .det 1 1 14 2 3 5 0 0 7946, .split 2,
     .ext .corr 1 1 14 2 3 5 0 13774 7873, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 7624,
     .ext .corr 1 1 14 2 3 5 0 13774 7946, .split 1, .split 5, .split 2,
     .ext .det 1 1 14 1 3 5 0 13707 7644, .ext .corr 1 1 14 2 3 5 0 13774 7530, .split 0,
     .ext .corr 1 1 14 2 3 5 0 13774 7432, .ext .corr 1 1 14 2 3 5 0 13774 7752, .split 0, .split 2,
     .ext .corr 1 1 14 1 3 5 0 13707 7022, .ext .corr 1 1 14 2 3 5 0 0 6901,
     .ext .corr 1 1 14 2 3 5 0 0 7267]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 3750374, 5000500, 410178, 1014664⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.split 4, .split 5, .split 2, .split 3, .split 0, .clamp, .ext .det 1 1 13 2 3 5 0 16341 8182,
     .ext .corr 1 1 13 2 3 5 0 16341 8494, .split 4, .ext .corr 1 1 13 2 3 10 0 15872 8720,
     .ext .corr 1 1 13 2 3 5 0 16341 8380, .split 3, .split 5, .split 0,
     .ext .det 1 1 13 2 3 5 0 13027 8052, .ext .det 1 1 13 2 3 5 0 13027 8364,
     .ext .corr 1 1 13 2 3 5 0 16341 8204, .split 4, .split 5, .split 1,
     .ext .corr 1 1 14 2 3 5 0 13774 8823, .ext .corr 1 1 14 2 3 5 0 13774 8405,
     .ext .corr 1 1 14 2 3 5 0 13774 8616, .split 5, .split 1, .ext .corr 1 1 14 2 3 5 0 13774 8460,
     .ext .corr 1 1 14 2 3 5 0 13774 8026, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 8085,
     .ext .corr 1 1 14 2 3 5 0 13774 8416, .split 3, .split 4, .ext .corr 1 1 13 2 3 5 0 16341 8439,
     .ext .corr 1 1 13 2 3 5 0 16341 8094, .split 2, .split 0, .schur false,
     .ext .corr 1 1 14 2 3 10 0 17366 8726, .split 4, .split 3,
     .ext .corr 1 1 14 2 3 5 0 13774 8547, .ext .corr 1 1 14 2 3 10 0 17366 8692, .split 5,
     .ext .corr 1 1 14 2 3 5 0 17835 8246, .ext .corr 1 1 14 2 3 5 0 17835 8246, .split 2, .split 5,
     .split 3, .ext .corr 1 1 13 2 3 5 0 16341 7588, .split 4, .split 0, .clamp,
     .ext .corr 1 1 14 2 3 5 0 13774 7841, .ext .corr 1 1 14 2 3 5 0 17835 8163,
     .ext .corr 1 1 14 1 3 5 0 17701 7567, .split 3, .ext .corr 1 1 14 2 2 5 0 17522 7588,
     .ext .unit 1 1 14 2 3 5 0 17835 7789, .split 3, .split 5, .split 4, .split 0,
     .ext .corr 1 1 14 2 3 5 0 13774 7465, .ext .corr 1 1 14 2 3 5 0 13774 7765, .split 1,
     .ext .corr 1 1 14 2 3 5 0 13774 7377, .ext .corr 1 1 14 2 3 5 0 13774 6915, .split 4,
     .ext .corr 1 1 14 2 3 5 0 17835 7612, .ext .unit 1 1 14 2 3 5 0 13774 7150, .split 5, .split 4,
     .split 5, .split 1, .ext .corr 1 1 14 2 3 5 0 13774 8051, .ext .corr 1 1 14 2 3 5 0 13774 7598,
     .split 0, .ext .corr 1 1 14 2 3 5 0 17835 7671, .ext .corr 1 1 14 2 3 5 0 13774 7993, .split 5,
     .split 1, .ext .corr 1 1 14 2 3 5 0 13774 7588, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 6963,
     .ext .corr 1 1 14 2 3 5 0 13774 7267, .split 1, .ext .corr 1 1 14 2 3 5 0 13774 7588,
     .ext .corr 1 1 14 2 3 5 0 13774 7111, .split 4, .ext .unit 1 1 14 2 3 5 0 17835 7828,
     .ext .unit 1 1 14 2 3 5 0 13774 7353]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88123812,
   1250124, 2500250, 3750374, 5000500, (-194308), 1014664⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.split 5, .split 4, .split 3, .split 5, .split 2, .ext .det 2 1 6 2 3 5 6654 6654 9059,
     .ext .det 2 1 13 2 3 5 0 0 8998, .split 4, .ext .det 2 1 13 2 3 5 0 13309 9199,
     .ext .det 2 1 13 2 3 5 0 13309 8850, .split 5, .split 1, .split 4, .split 0,
     .ext .det 2 1 13 2 3 5 6654 6654 9488, .ext .det 2 1 13 2 3 5 0 0 9924,
     .ext .det 2 1 13 1 3 5 6621 6621 9347, .ext .det 2 1 13 1 3 5 0 0 9075, .split 5, .split 4,
     .ext .det 2 1 13 2 3 5 0 13309 9479, .ext .det 2 1 13 2 3 5 0 13309 9120, .split 4,
     .ext .det 2 1 13 2 3 10 0 13074 9479, .ext .corr 2 1 13 2 3 5 0 13309 9120, .split 3, .split 5,
     .ext .det 2 1 13 1 3 5 6621 6621 8246, .split 4, .ext .det 2 1 13 2 3 5 0 13309 8459,
     .ext .corr 2 1 13 2 3 5 0 13309 8019, .split 5, .split 1, .split 2,
     .ext .det 2 1 13 1 3 5 6621 6621 8779, .ext .det 2 1 13 1 3 5 0 0 8694,
     .ext .det 2 1 13 1 3 5 0 0 8249, .split 4, .split 5, .split 0,
     .ext .det 2 1 13 1 3 5 0 13242 8521, .ext .det 2 1 13 1 3 5 0 0 8925,
     .ext .corr 2 1 14 1 3 5 0 13988 8717, .split 5, .split 0, .ext .corr 2 1 14 1 3 5 0 13988 8074,
     .ext .corr 2 1 14 1 3 5 0 0 8465, .ext .corr 2 1 14 1 3 5 0 13988 8263, .split 4, .split 5,
     .split 3, .split 4, .ext .corr 2 1 13 2 3 5 0 13309 9199, .ext .corr 2 1 13 2 3 5 0 13309 8850,
     .split 5, .split 4, .ext .corr 2 1 13 2 3 10 0 13074 9479,
     .ext .corr 2 1 13 2 3 5 0 13309 9120, .split 0, .ext .corr 2 1 13 2 3 10 0 13074 9100,
     .ext .corr 2 1 13 2 3 10 0 13074 9522, .split 3, .ext .corr 2 1 13 2 3 5 0 16341 9029,
     .split 4, .ext .corr 2 1 13 2 3 10 0 15872 9479, .split 0,
     .ext .corr 2 1 14 2 3 10 0 13821 8918, .ext .corr 2 1 14 2 3 10 0 13821 9334, .split 3,
     .split 5, .split 4, .ext .corr 2 1 13 2 3 5 0 13309 8459, .ext .corr 2 1 13 2 2 5 0 13152 8019,
     .split 0, .ext .corr 2 1 14 2 2 5 0 17522 8068, .ext .unit 2 1 14 2 2 5 0 13899 8435, .split 5,
     .split 4, .split 5, .ext .corr 2 1 14 2 3 5 0 14055 8717, .ext .corr 2 1 14 2 3 5 0 14055 8717,
     .split 5, .ext .corr 2 1 14 1 3 5 0 13988 8263, .ext .corr 2 1 14 1 3 5 0 13988 8263, .split 0,
     .ext .unit 2 1 14 2 3 5 0 14055 8304, .ext .unit 2 1 14 2 3 5 0 14055 8702]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88123812, 88748874,
   1250124, 2500250, 3750374, 5000500, (-194308), 1014664⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.split 4, .split 5, .split 3, .ext .det 2 1 13 2 3 5 0 0 8898, .split 2, .split 4,
     .ext .det 2 1 13 2 3 5 0 0 9405, .ext .corr 2 1 13 2 3 5 0 0 9023,
     .ext .corr 2 1 14 2 10 5 0 0 9157, .split 3, .split 5, .split 4,
     .ext .corr 2 1 13 2 3 5 0 13309 9081, .split 0, .ext .corr 2 1 13 2 3 5 0 13309 8518,
     .ext .corr 2 1 13 2 3 5 0 0 8900, .split 4, .ext .corr 2 1 13 2 3 5 0 13309 9081,
     .ext .corr 2 1 14 2 3 5 0 14055 8703, .split 5, .split 0, .split 1, .split 2, .split 3,
     .ext .corr 2 1 14 2 3 5 0 14055 9156, .ext .corr 2 1 14 2 3 5 0 14055 9326,
     .ext .corr 2 1 14 2 3 5 0 0 9175, .ext .corr 2 1 14 2 3 5 0 0 8756, .split 1,
     .ext .corr 2 1 14 2 3 5 0 0 9639, .ext .corr 2 1 14 2 3 5 0 0 9169, .split 4, .split 5,
     .ext .corr 2 1 14 2 3 5 0 14055 9378, .ext .corr 2 1 14 2 3 10 0 13821 9378, .split 3,
     .split 0, .ext .corr 2 1 14 2 3 5 0 14055 8708, .ext .corr 2 1 14 2 3 5 0 0 9114,
     .ext .unit 2 1 14 2 3 5 0 14055 9079, .split 1, .split 5, .split 3,
     .ext .det 2 1 13 2 3 5 0 0 8280, .split 2, .split 3, .ext .corr 2 1 14 2 3 5 0 0 8524,
     .ext .corr 2 1 14 1 3 5 0 0 8688, .ext .corr 2 1 14 2 3 5 0 0 8501, .split 0, .split 5,
     .split 3, .split 2, .ext .corr 2 1 14 2 3 5 0 14055 8151, .ext .corr 2 1 14 2 3 5 0 0 8044,
     .split 4, .split 2, .ext .corr 2 1 14 2 3 5 0 14055 8632, .ext .corr 2 1 14 2 3 5 0 0 8542,
     .split 2, .ext .corr 2 1 14 2 3 5 0 14055 8163, .ext .corr 2 1 14 2 3 5 0 0 8050, .split 4,
     .split 3, .ext .corr 2 1 14 2 3 5 0 14055 8324, .ext .unit 2 1 14 2 3 5 0 14055 8588,
     .ext .unit 2 1 14 2 3 5 0 14055 7970, .split 2, .split 3, .ext .corr 2 1 14 2 3 5 0 0 8526,
     .ext .unit 2 1 14 2 3 5 0 0 8812, .ext .unit 2 1 14 2 3 5 0 0 8548, .split 5,
     .ext .corr 2 1 14 2 3 5 0 0 7912, .split 2, .split 3, .ext .unit 2 1 14 2 3 5 0 0 7854,
     .ext .unit 2 1 14 2 3 5 0 0 8105, .ext .unit 2 1 14 2 3 5 0 0 7856]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 87498750, 88123812,
   1250124, 2500250, 3750374, 5000500, (-194308), 1014664⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 5, .split 4, .split 3, .split 5, .split 4, .ext .det 1 2 6 2 3 5 6654 6654 7654,
     .ext .det 1 2 13 2 3 5 6654 6654 7291, .split 5, .ext .det 1 2 13 2 3 5 0 13309 7478,
     .ext .det 1 2 13 2 3 5 0 13309 7478, .split 5, .split 1, .split 4, .split 0,
     .ext .det 1 2 13 2 3 5 6654 6654 7924, .ext .det 1 2 13 2 3 5 0 0 8240,
     .ext .det 1 2 13 1 3 5 6621 6621 7715, .ext .det 1 2 13 1 3 5 0 0 7435, .split 4, .split 5,
     .ext .det 1 2 13 2 3 5 0 13309 7852, .ext .det 1 2 13 2 3 10 0 13074 7852, .split 5, .split 0,
     .ext .det 1 2 13 2 3 5 0 13309 7334, .ext .det 1 2 13 2 3 5 0 0 7634,
     .ext .corr 1 2 13 2 3 5 0 13309 7480, .split 1, .split 3, .split 5,
     .ext .det 1 2 13 1 3 5 6621 6621 6898, .split 4, .ext .det 1 2 13 2 3 5 0 13309 7118,
     .ext .corr 1 2 13 2 3 5 0 13309 6662, .split 5, .split 4,
     .ext .det 1 2 13 1 3 5 6621 6621 7304, .ext .det 1 2 13 1 3 5 6621 6621 6836, .split 4,
     .split 5, .ext .det 1 2 13 1 3 5 0 13242 7304, .ext .corr 1 2 14 1 3 5 0 13988 7304, .split 4,
     .ext .corr 1 2 14 1 3 5 0 13988 6959, .ext .corr 1 2 14 1 3 5 0 13988 6709, .split 0, .split 2,
     .split 1, .split 3, .ext .det 1 2 13 1 3 5 0 0 6448, .split 3,
     .ext .corr 1 2 13 1 3 5 0 0 6561, .ext .corr 1 2 13 1 3 5 0 0 6657,
     .ext .corr 1 2 13 1 3 5 0 0 6262, .ext .corr 1 2 13 1 3 5 0 0 6287,
     .ext .corr 1 2 13 1 3 5 0 0 6607, .split 4, .split 5, .split 3, .split 4,
     .ext .corr 1 2 13 2 3 5 0 13309 7654, .ext .corr 1 2 13 2 3 5 0 13309 7291, .split 5, .split 4,
     .ext .corr 1 2 13 2 3 10 0 13074 7852, .ext .corr 1 2 13 2 3 5 0 13309 7480, .split 0,
     .ext .corr 1 2 13 2 3 10 0 15872 7524, .ext .corr 1 2 13 2 3 10 0 15872 7828, .split 3,
     .split 0, .ext .corr 1 2 13 2 3 5 0 16341 7340, .ext .corr 1 2 13 2 3 5 0 16341 7624, .split 4,
     .ext .corr 1 2 13 2 3 10 0 15872 7852, .ext .unit 1 2 14 2 3 10 0 17366 7480, .split 3,
     .split 5, .split 4, .ext .corr 1 2 13 2 3 5 0 13309 6879, .split 0,
     .ext .corr 1 2 13 2 2 5 0 13152 6281, .ext .corr 1 2 13 2 2 5 0 13152 6542,
     .ext .unit 1 2 14 2 2 5 0 17522 6652, .split 5, .split 4, .split 5, .split 0,
     .ext .corr 1 2 14 2 3 5 0 14055 6916, .ext .corr 1 2 14 2 3 5 0 14055 7206,
     .ext .corr 1 2 14 2 3 5 0 14055 7057, .split 1, .split 0, .ext .corr 1 2 14 1 3 5 0 13988 6696,
     .ext .corr 1 2 14 1 3 5 0 13988 6983, .ext .unit 1 2 14 1 3 5 0 13988 6302,
     .ext .unit 1 2 14 2 3 5 0 14055 6824]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 88123812, 88748874,
   1250124, 2500250, 3750374, 5000500, (-194308), 1014664⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 4, .split 5, .split 1, .split 3, .ext .det 1 2 13 2 3 5 0 0 7562, .split 2, .split 0,
     .ext .det 1 2 13 2 3 5 0 0 7655, .ext .corr 1 2 13 2 3 5 0 0 7967,
     .ext .corr 1 2 14 2 10 5 0 0 7737, .ext .corr 1 2 13 2 3 5 0 0 7189, .split 1, .split 3,
     .split 5, .split 2, .ext .corr 1 2 13 2 3 5 0 13309 7599, .ext .corr 1 2 13 2 3 5 0 0 7523,
     .split 4, .ext .corr 1 2 13 2 3 5 0 13309 7748, .ext .corr 1 2 14 2 3 5 0 14055 7363, .split 5,
     .split 0, .split 2, .split 4, .ext .corr 1 2 14 2 3 5 0 14055 7840,
     .ext .corr 1 2 14 2 3 5 0 14055 7458, .ext .corr 1 2 14 2 3 5 0 0 7585,
     .ext .corr 1 2 14 2 3 5 0 0 7933, .split 4, .split 0, .ext .corr 1 2 14 2 3 5 0 14055 7810,
     .ext .corr 1 2 14 2 3 5 0 14055 8127, .split 0, .ext .corr 1 2 14 2 3 5 0 14055 7419,
     .ext .unit 1 2 14 2 3 5 0 14055 7726, .split 2, .split 5, .ext .corr 1 2 13 2 3 5 0 0 7227,
     .split 3, .ext .corr 1 2 13 2 3 5 0 0 7140, .split 3, .ext .unit 1 2 14 2 3 5 0 14055 7278,
     .ext .unit 1 2 14 2 3 10 0 0 7396, .ext .unit 1 2 14 2 3 5 0 0 7150, .split 1, .split 0,
     .split 5, .split 3, .ext .corr 1 2 13 2 3 5 0 0 6548, .split 4,
     .ext .corr 1 2 14 2 3 5 0 0 6972, .ext .corr 1 2 14 1 3 5 0 0 6460, .split 2, .split 5,
     .split 3, .split 0, .ext .corr 1 2 14 2 3 5 0 14055 6541, .ext .corr 1 2 14 2 3 5 0 0 6671,
     .split 4, .ext .corr 1 2 14 2 3 5 0 14055 7022, .ext .corr 1 2 14 2 3 5 0 14055 6523, .split 3,
     .ext .unit 1 2 14 2 3 5 0 14055 6606, .ext .unit 1 2 14 2 3 5 0 14055 6781, .split 4, .split 3,
     .ext .corr 1 2 14 2 3 5 0 0 6734, .ext .unit 1 2 14 2 3 5 0 0 6920,
     .ext .unit 1 2 14 2 3 5 0 0 6299, .split 2, .split 3, .split 5,
     .ext .corr 1 2 13 2 3 5 0 0 6879, .ext .unit 1 2 14 2 3 5 0 0 6879,
     .ext .unit 1 2 14 2 3 5 0 0 7074, .ext .unit 1 2 14 2 3 5 0 0 6849, .split 3, .split 5,
     .ext .corr 1 2 13 2 3 5 0 0 6165, .ext .unit 1 2 14 2 3 5 0 0 6165,
     .ext .unit 1 2 14 2 3 5 0 0 6335]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 87498750, 88748874,
   1250124, 2500250, 3750374, 5000500, (-194308), 1014664⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.split 2, .split 1, .split 0, .split 4, .split 5, .ext .det 2 2 13 2 3 5 0 0 8279, .split 5,
     .split 4, .ext .corr 2 2 13 2 3 5 0 0 8459, .ext .corr 2 2 13 2 3 5 0 0 8088, .split 4,
     .ext .corr 2 2 13 2 3 10 0 13355 8459, .split 3, .ext .corr 2 2 13 2 3 5 0 13590 7985,
     .ext .corr 2 2 14 2 3 10 0 14102 8215, .split 2, .split 5, .ext .corr 2 2 13 1 3 5 0 0 7485,
     .split 5, .split 4, .ext .corr 2 2 13 2 3 5 0 0 7711, .ext .corr 2 2 14 1 3 5 0 0 7244,
     .ext .unit 2 2 14 2 2 5 0 14180 7485, .ext .unit 2 2 14 2 3 5 0 0 7386, .split 4,
     .ext .unit 2 2 13 2 3 5 0 0 8654, .ext .unit 2 2 13 2 3 5 0 0 7787, .split 4,
     .ext .unit 2 2 13 2 3 5 0 0 7968, .ext .unit 2 2 13 2 3 5 0 0 7062, .split 4,
     .ext .unit 2 2 13 2 3 5 0 0 8078, .ext .unit 2 2 14 2 3 5 0 0 7116]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, 1014664, 2223638⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.split 4, .split 5, .split 3, .split 0, .split 5, .split 1,
     .ext .corr 1 1 13 3 3 5 0 16654 8937, .split 4, .ext .corr 1 2 13 3 3 10 0 13231 8407,
     .ext .corr 1 2 13 3 3 5 0 13465 7901, .ext .unit 1 1 13 3 3 10 0 16185 8563, .split 1,
     .split 5, .split 2, .ext .corr 2 1 13 3 3 10 0 13231 9667,
     .ext .corr 2 1 13 3 3 5 0 13465 9592, .ext .unit 2 1 13 3 3 10 0 16185 9631, .split 5,
     .split 4, .ext .corr 2 2 13 3 3 10 0 13512 9057, .ext .corr 2 2 13 3 3 5 0 13746 8525,
     .ext .unit 2 2 13 3 3 10 0 13512 8808, .split 0, .split 4, .splitAt 5 1315612, .split 1,
     .split 3, .ext .corr 1 1 13 3 3 10 0 12949 9366, .ext .corr 1 1 13 3 3 10 0 16185 9622,
     .split 3, .ext .corr 1 2 13 3 3 10 0 13231 8594, .split 4,
     .ext .corr 1 2 13 3 3 10 0 16185 8937, .ext .corr 1 2 13 3 3 4 0 16185 8705,
     .ext .unit 1 1 13 3 3 10 0 16185 9097, .split 5, .split 5, .split 3,
     .ext .corr 1 1 13 3 3 10 0 16185 8491, .split 1, .ext .corr 1 1 14 2 3 10 0 17366 9129,
     .split 4, .ext .corr 1 2 13 2 3 10 0 15872 8440, .ext .unit 1 2 14 2 3 10 0 17366 8138,
     .ext .unit 1 1 13 2 3 10 0 15872 8594, .ext .unit 1 1 14 3 3 10 0 17679 8594, .split 1,
     .splitAt 5 1315612, .split 4, .split 3, .ext .corr 2 1 13 3 3 10 0 13231 10118, .split 3,
     .ext .corr 2 1 13 3 3 4 0 16185 10345, .ext .corr 2 1 13 3 3 10 0 16185 10540, .split 5,
     .split 4, .ext .corr 2 1 13 2 3 10 0 15872 9888, .ext .corr 2 1 13 2 3 10 0 15872 9598,
     .ext .unit 2 1 13 2 3 10 0 15872 9747, .ext .unit 2 1 13 3 3 10 0 16185 10020, .split 5,
     .split 4, .split 3, .split 2, .ext .corr 2 2 13 3 3 10 0 13512 9311,
     .ext .corr 2 2 13 3 3 10 0 0 9262, .split 2, .ext .unit 2 2 13 2 3 10 0 13355 9588,
     .ext .unit 2 2 13 3 10 10 0 0 9558, .split 2, .ext .unit 2 2 13 2 3 10 0 15872 8902, .split 3,
     .ext .unit 2 2 13 3 3 10 0 0 8696, .ext .unit 2 2 14 2 3 10 0 0 8974,
     .ext .unit 2 2 13 3 3 10 0 13512 9157, .ext .unit 1 1 13 3 3 10 0 16185 8998, .split 3,
     .split 5, .split 4, .split 0, .ext .unit 1 1 13 3 2 5 0 16341 7679, .split 1,
     .ext .unit 2 1 13 3 2 5 0 16341 8739, .ext .unit 2 2 13 3 2 5 0 13590 7841,
     .ext .unit 1 1 13 3 2 5 0 16341 7158, .ext .unit 1 1 14 3 2 5 0 13774 7592, .split 5, .split 4,
     .split 0, .split 3, .ext .unit 1 1 13 2 3 5 0 16341 7812,
     .ext .unit 1 1 14 2 3 10 0 17366 8065, .split 5, .split 1, .split 2,
     .ext .unit 2 1 14 2 3 10 0 17366 9152, .split 3, .ext .unit 2 1 14 2 3 5 0 14055 8898,
     .ext .unit 2 1 14 2 3 10 0 13821 9189, .split 2, .ext .unit 2 2 14 2 3 10 0 14102 8218,
     .ext .unit 2 2 14 2 3 5 0 0 8078, .ext .unit 2 1 14 2 3 10 0 13821 8634, .split 3,
     .ext .unit 1 1 14 2 2 5 0 17522 7330, .ext .unit 1 1 14 2 3 5 0 17835 7542,
     .ext .unit 1 1 14 2 2 10 0 17053 7875]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94280000, 95710000, 97140000, 98570000, 84998500, 87498750,
   0, 5000500, 0, 2500250, (-2830936), 2145000⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .split 1, .split 5, .split 5, .ext .unit 1 3 3 1 10 10 12905 0 6972,
     .split 0, .split 5, .split 3, .ext .corr 1 3 10 2 3 10 12972 0 6665, .clamp,
     .ext .corr 1 3 10 1 3 3 12763 0 6589, .split 5, .ext .det 1 3 10 2 3 3 12830 0 6728, .split 3,
     .ext .det 1 3 10 2 3 3 12830 0 6665, .clamp, .ext .det 1 3 10 2 3 3 12830 0 6589, .split 4,
     .clamp, .ext .corr 2 3 3 2 3 3 0 0 7315, .split 1, .split 3, .ext .corr 2 3 10 2 3 10 0 0 7182,
     .ext .corr 2 3 10 1 3 3 0 0 7398, .ext .corr 2 3 10 2 3 10 0 0 6695, .split 5, .split 0,
     .split 4, .clamp, .split 5, .ext .det 1 3 10 3 3 3 5669 5669 6806,
     .ext .corr 1 3 10 3 3 3 0 12986 6806, .split 5, .split 1, .split 2, .split 3,
     .ext .det 1 3 10 2 2 3 5669 5669 6686, .split 3, .int .det 1 3 10 2 3 3 5669 5669 6797, .clamp,
     .ext .det 1 3 5 1 3 3 5669 5669 6771, .ext .det 1 3 10 2 3 3 0 0 6732,
     .ext .det 1 3 10 2 3 3 0 0 6215, .split 3, .split 1, .ext .corr 1 3 10 2 2 3 0 12673 6677,
     .ext .corr 1 3 10 2 2 3 0 12673 6156, .split 5, .split 2, .ext .corr 1 3 5 2 3 3 0 13064 6595,
     .ext .corr 1 3 5 2 3 3 0 0 6583, .ext .corr 1 3 5 2 3 3 0 13064 6589, .split 4, .clamp,
     .ext .corr 2 3 10 3 3 3 0 0 7315, .split 3, .ext .corr 2 3 10 2 2 3 0 0 6908, .split 1,
     .split 3, .ext .corr 2 3 5 2 3 3 0 0 7321, .clamp, .ext .corr 2 3 5 2 3 3 0 0 7318,
     .ext .corr 2 3 5 2 3 3 0 0 6821, .split 0, .ext .unit 1 3 5 3 3 3 0 13221 6728,
     .ext .unit 2 3 5 3 3 3 0 13502 7243, .ext .unit 1 4 4 2 3 3 0 0 5826, .split 1,
     .ext .unit 1 3 10 3 4 10 0 0 6961, .ext .unit 1 4 10 3 4 10 0 0 5810]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨94280000, 95710000, 97140000, 97855000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-2255266), (-212744)⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.split 5, .ext .unit 1 3 10 1 3 5 13140 0 5151, .split 4, .split 0, .split 5, .split 4,
     .split 3, .ext .unit 1 3 10 1 3 10 12905 0 5839, .ext .corr 1 3 5 1 3 10 13140 0 5991,
     .ext .unit 1 3 5 1 3 10 13140 0 5317, .split 3, .split 5,
     .ext .corr 1 3 10 1 2 10 12748 0 5574, .ext .det 1 3 10 1 2 10 12748 0 5574, .split 5,
     .ext .corr 1 3 5 1 3 10 13140 0 5719, .ext .det 1 3 5 1 3 10 13140 0 5719, .split 2, .split 5,
     .split 3, .ext .unit 2 3 10 1 2 10 13030 0 6047, .ext .unit 2 3 5 1 3 10 13421 0 6223,
     .ext .corr 2 3 10 1 2 10 0 0 6111, .ext .unit 2 3 5 1 3 10 0 0 6045, .split 0, .split 2,
     .split 5, .ext .unit 1 3 5 1 2 5 13217 0 4104, .split 4, .split 1, .split 3,
     .ext .corr 1 3 5 1 2 10 12983 0 4899, .clamp, .ext .det 1 3 5 1 2 10 0 0 5024,
     .ext .corr 1 3 5 1 2 10 0 0 4215, .split 3, .ext .unit 1 3 5 1 2 5 11337 0 3469, .clamp,
     .empty, .split 4, .ext .unit 1 3 5 1 2 5 0 0 4455, .ext .unit 1 3 5 1 2 5 0 0 3250, .split 3,
     .ext .unit 2 3 5 1 2 5 0 0 4338, .ext .unit 2 3 5 1 2 10 0 0 4468]
    (by decide +kernel)

private def leafBox_59 : BoxI :=
  ⟨94280000, 95710000, 97140000, 97855000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-212744), 1829778⟩

private theorem leafCert_59 : Certified leafBox_59 :=
  .of_steps []
    [.split 0, .split 4, .splitAt 5 805008, .split 2, .split 3, .split 5, .split 1,
     .ext .det 1 3 10 2 2 10 5669 5669 5894, .ext .det 1 3 10 2 2 10 0 0 5303, .split 1, .split 4,
     .ext .corr 1 3 5 2 2 10 0 13050 6140, .ext .corr 1 3 5 2 2 10 0 13050 5610, .split 4,
     .ext .corr 1 3 5 2 2 10 0 0 5573, .ext .corr 1 3 5 2 2 10 0 0 4987, .split 5, .split 1,
     .split 4, .int .det 1 3 5 1 3 3 5669 5669 6297, .split 0,
     .ext .det 1 3 5 1 2 10 5669 5669 5649, .ext .det 1 3 5 1 2 10 0 0 5864,
     .ext .det 1 3 5 1 2 3 0 0 5437, .split 4, .split 5, .ext .corr 1 3 5 1 2 3 0 12841 6013,
     .ext .corr 1 3 5 1 2 3 0 12841 6013, .split 1, .split 5, .ext .corr 1 3 5 1 2 3 0 12841 5753,
     .ext .corr 1 3 5 1 2 3 0 12841 5753, .ext .unit 1 3 5 1 2 3 0 12841 5113, .split 1, .split 0,
     .split 3, .ext .corr 1 3 5 2 2 10 0 0 5730, .split 4, .ext .corr 1 3 5 2 3 3 0 0 6143,
     .split 1, .ext .corr 1 3 5 1 2 10 0 0 5722, .ext .corr 1 3 5 1 2 10 0 0 5420,
     .ext .unit 1 3 5 2 2 10 0 0 5997, .ext .unit 1 3 5 2 2 10 0 0 5284, .split 3,
     .ext .unit 1 3 5 2 2 10 0 13050 5574, .ext .unit 1 3 13 2 2 3 0 13306 5719, .split 5, .split 2,
     .split 1, .split 4, .splitAt 5 264976, .split 3, .ext .det 1 3 5 1 2 10 0 0 4899, .split 3,
     .ext .det 1 3 5 1 2 10 6491 6491 4980, .clamp, .ext .corr 1 3 5 1 2 10 5669 5669 5078,
     .split 4, .split 3, .ext .corr 1 3 5 1 1 10 0 12916 5098, .ext .unit 1 3 5 1 2 10 0 12983 5228,
     .ext .unit 1 3 5 1 2 10 0 12983 4728, .split 4, .splitAt 5 264976, .split 3,
     .ext .det 1 3 5 1 1 10 0 0 4193, .clamp, .ext .corr 1 3 13 1 2 10 5669 5669 4300,
     .ext .unit 1 3 5 1 1 10 0 12916 4233, .ext .unit 1 3 5 1 1 10 5669 5669 3627, .split 4,
     .ext .unit 1 3 5 1 2 10 0 0 4215, .ext .unit 1 3 5 1 2 10 0 0 2990, .split 4, .split 3,
     .ext .unit 1 3 5 1 2 10 0 0 4412, .ext .unit 1 3 13 1 2 10 0 0 4530,
     .ext .unit 1 3 13 1 2 10 0 0 3250, .ext .unit 1 3 13 1 1 10 0 15291 4016, .split 2, .split 4,
     .splitAt 5 747970, .split 4, .split 3, .ext .corr 2 3 10 2 2 10 0 0 6318,
     .ext .corr 2 3 5 1 3 3 0 0 6503, .ext .unit 2 3 5 1 2 10 0 0 5793,
     .ext .unit 2 3 5 2 2 3 0 13189 6111, .ext .unit 2 3 5 1 1 4 0 0 4476,
     .ext .unit 2 3 5 2 2 10 0 0 5313]
    (by decide +kernel)

private def leafBox_60 : BoxI :=
  ⟨94280000, 95710000, 97855000, 98570000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-2265200), 1839543⟩

private theorem leafCert_60 : Certified leafBox_60 :=
  .of_steps []
    [.split 4, .ext .unit 1 4 5 1 2 4 0 0 4431, .split 2, .ext .unit 1 4 5 1 2 10 0 0 2006,
     .ext .unit 1 4 5 1 2 5 0 0 1579]
    (by decide +kernel)

private def leafBox_61 : BoxI :=
  ⟨94280000, 95710000, 97140000, 98570000, 86248624, 87498750,
   0, 2500250, 2500250, 5000500, (-2536940), 2021309⟩

private theorem leafCert_61 : Certified leafBox_61 :=
  .of_steps []
    [.split 1, .split 4, .ext .unit 1 3 5 2 3 10 0 0 5694, .ext .unit 1 3 13 1 2 5 0 0 3756,
     .ext .unit 1 4 5 2 3 5 0 0 3108]
    (by decide +kernel)

private def leafBox_62 : BoxI :=
  ⟨94280000, 95710000, 97140000, 98570000, 84998500, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2830936), 2021309⟩

private theorem leafCert_62 : Certified leafBox_62 :=
  .of_steps []
    [.split 2, .split 3, .split 1, .split 4, .split 0, .splitAt 5 143244, .split 2, .split 4,
     .clamp, .ext .det 1 3 5 1 3 3 6499 6499 6243, .clamp, .split 3,
     .ext .corr 1 3 5 1 3 3 0 12997 5651, .clamp, .empty, .split 4, .clamp,
     .ext .corr 1 3 5 1 3 3 0 0 6209, .clamp, .ext .corr 1 3 13 1 3 3 0 0 5678, .split 5, .split 2,
     .split 3, .split 1, .splitAt 5 491580, .split 4, .ext .corr 1 3 5 1 3 3 0 12997 6539, .split 0,
     .ext .corr 1 3 13 1 3 3 0 13395 5858, .ext .corr 1 3 13 1 3 3 0 0 6097, .split 0,
     .ext .unit 1 3 13 1 3 3 0 13395 6157, .ext .unit 1 3 13 1 3 3 0 13395 6404, .split 4, .split 5,
     .ext .corr 1 3 5 1 3 3 0 0 5932, .ext .unit 1 3 5 1 3 3 0 12997 5932,
     .ext .unit 1 3 13 1 3 3 0 0 5308, .clamp, .ext .unit 1 3 13 1 3 3 0 13395 5858, .split 3,
     .split 4, .split 5, .ext .corr 1 3 13 1 3 3 0 0 6209, .ext .unit 1 3 13 1 3 3 0 13395 6209,
     .ext .unit 1 3 13 1 3 3 0 0 5579, .clamp, .ext .unit 1 3 13 1 3 3 0 0 5795,
     .ext .unit 1 3 13 1 3 3 0 13395 6047, .split 4, .clamp, .ext .unit 2 3 5 1 3 3 0 0 6776,
     .ext .unit 2 3 13 1 3 3 0 0 6251, .clamp, .split 2, .clamp,
     .ext .unit 1 3 13 1 2 3 0 13239 4615, .ext .unit 1 3 13 1 2 3 0 0 4433,
     .ext .unit 1 4 13 1 3 3 0 0 4780, .clamp, .empty, .split 1, .split 4, .clamp,
     .ext .unit 1 3 13 1 10 10 0 0 6207, .split 5, .ext .unit 1 3 13 1 10 10 0 0 4311,
     .ext .unit 1 3 14 1 3 10 0 0 4311, .ext .unit 1 4 13 1 4 10 0 0 3559]
    (by decide +kernel)

private def leafBox_63 : BoxI :=
  ⟨95710000, 97140000, 97140000, 98570000, 84998500, 87498750,
   0, 5000500, 0, 5000500, (-2830936), 2145000⟩

private theorem leafCert_63 : Certified leafBox_63 :=
  .of_steps []
    [.clamp, .split 4, .clamp, .ext .unit 3 4 4 2 3 3 0 0 7642, .split 2, .split 3,
     .ext .unit 3 4 5 1 2 10 0 0 5327, .ext .unit 3 4 13 1 3 3 0 0 6362,
     .ext .unit 3 4 11 1 3 10 0 0 5352]
    (by decide +kernel)

private def leafBox_64 : BoxI :=
  ⟨94280000, 97140000, 98570000, 100000000, 84998500, 87498750,
   0, 5000500, 0, 5000500, (-2830936), 2145000⟩

private theorem leafCert_64 : Certified leafBox_64 :=
  .of_steps []
    [.clamp, .split 4, .ext .unit 2 5 4 2 3 3 0 0 3736, .ext .unit 2 5 11 1 3 10 0 0 4093]
    (by decide +kernel)

private def leafBox_65 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 87498750, 89999000,
   0, 5000500, 0, 5000500, (-2830936), 2145000⟩

private theorem leafCert_65 : Certified leafBox_65 :=
  .of_steps []
    [.split 4, .clamp, .ext .unit 2 4 5 3 4 10 0 0 5530, .split 0, .split 1, .split 4, .clamp,
     .ext .unit 1 4 13 2 4 5 0 0 4774, .clamp, .split 3, .ext .unit 1 4 13 2 3 11 0 0 5144,
     .split 3, .ext .unit 1 4 14 1 10 5 0 0 5432, .ext .unit 1 4 14 1 5 5 0 0 5870,
     .ext .unit 1 5 13 2 4 5 0 0 3848, .ext .unit 3 4 13 2 4 5 0 0 7322]
    (by decide +kernel)

private def leafBox_66 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 84998500, 89999000,
   0, 5000500, 5000500, 10001000, (-2830936), 2145000⟩

private theorem leafCert_66 : Certified leafBox_66 :=
  .of_steps []
    [.clamp, .split 4, .split 1, .split 4, .split 2, .split 0, .split 2, .split 3, .split 1,
     .split 3, .ext .unit 1 3 13 1 1 5 5669 5669 3861, .clamp,
     .ext .unit 1 3 13 1 1 10 0 11337 3903, .ext .unit 1 4 13 1 1 5 0 0 1666, .clamp, .empty,
     .ext .unit 1 4 13 1 3 5 0 0 3485, .ext .unit 3 4 13 1 2 5 0 0 4670, .split 2,
     .ext .unit 2 4 14 1 3 5 0 0 3090, .ext .unit 2 4 14 1 4 13 0 0 2210, .gram, .gram, .gram]
    (by decide +kernel)

private def leafBox_67 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 84998500, 89999000,
   5000500, 10001000, 0, 10001000, (-2830936), 2145000⟩

private theorem leafCert_67 : Certified leafBox_67 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .gram]
    (by decide +kernel)

private def localSubs : List { c : BoxI // Certified c } :=
  [⟨leafBox_0, leafCert_0⟩, ⟨leafBox_1, leafCert_1⟩, ⟨leafBox_2, leafCert_2⟩,
   ⟨leafBox_3, leafCert_3⟩, ⟨leafBox_4, leafCert_4⟩, ⟨leafBox_5, leafCert_5⟩,
   ⟨leafBox_6, leafCert_6⟩, ⟨leafBox_7, leafCert_7⟩, ⟨leafBox_8, leafCert_8⟩,
   ⟨leafBox_9, leafCert_9⟩, ⟨leafBox_10, leafCert_10⟩, ⟨leafBox_11, leafCert_11⟩,
   ⟨leafBox_12, leafCert_12⟩, ⟨leafBox_13, leafCert_13⟩, ⟨leafBox_14, leafCert_14⟩,
   ⟨leafBox_15, leafCert_15⟩, ⟨leafBox_16, leafCert_16⟩, ⟨leafBox_17, leafCert_17⟩,
   ⟨leafBox_18, leafCert_18⟩, ⟨leafBox_19, leafCert_19⟩, ⟨leafBox_20, leafCert_20⟩,
   ⟨leafBox_21, leafCert_21⟩, ⟨leafBox_22, leafCert_22⟩, ⟨leafBox_23, leafCert_23⟩,
   ⟨leafBox_24, leafCert_24⟩, ⟨leafBox_25, leafCert_25⟩, ⟨leafBox_26, leafCert_26⟩,
   ⟨leafBox_27, leafCert_27⟩, ⟨leafBox_28, leafCert_28⟩, ⟨leafBox_29, leafCert_29⟩,
   ⟨leafBox_30, leafCert_30⟩, ⟨leafBox_31, leafCert_31⟩, ⟨leafBox_32, leafCert_32⟩,
   ⟨leafBox_33, leafCert_33⟩, ⟨leafBox_34, leafCert_34⟩, ⟨leafBox_35, leafCert_35⟩,
   ⟨leafBox_36, leafCert_36⟩, ⟨leafBox_37, leafCert_37⟩, ⟨leafBox_38, leafCert_38⟩,
   ⟨leafBox_39, leafCert_39⟩, ⟨leafBox_40, leafCert_40⟩, ⟨leafBox_41, leafCert_41⟩,
   ⟨leafBox_42, leafCert_42⟩, ⟨leafBox_43, leafCert_43⟩, ⟨leafBox_44, leafCert_44⟩,
   ⟨leafBox_45, leafCert_45⟩, ⟨leafBox_46, leafCert_46⟩, ⟨leafBox_47, leafCert_47⟩,
   ⟨leafBox_48, leafCert_48⟩, ⟨leafBox_49, leafCert_49⟩, ⟨leafBox_50, leafCert_50⟩,
   ⟨leafBox_51, leafCert_51⟩, ⟨leafBox_52, leafCert_52⟩, ⟨leafBox_53, leafCert_53⟩,
   ⟨leafBox_54, leafCert_54⟩, ⟨leafBox_55, leafCert_55⟩, ⟨leafBox_56, leafCert_56⟩,
   ⟨leafBox_57, leafCert_57⟩, ⟨leafBox_58, leafCert_58⟩, ⟨leafBox_59, leafCert_59⟩,
   ⟨leafBox_60, leafCert_60⟩, ⟨leafBox_61, leafCert_61⟩, ⟨leafBox_62, leafCert_62⟩,
   ⟨leafBox_63, leafCert_63⟩, ⟨leafBox_64, leafCert_64⟩, ⟨leafBox_65, leafCert_65⟩,
   ⟨leafBox_66, leafCert_66⟩, ⟨leafBox_67, leafCert_67⟩]

/-- Certified intermediate sub-box 6.0 of the 6D Gram domain. -/
@[expose] def midBox6b0 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, (-2557557), 2041889⟩

theorem midCert_6_0 : Certified midBox6b0 :=
  .of_steps localSubs
    [.clamp, .splitAt 5 (-248194), .clamp, .splitAt 5 (-1392578), .sub 0, .splitAt 2 86248624,
     .sub 1, .sub 2, .clamp, .split 5, .splitAt 2 86248624, .splitAt 4 3750374, .splitAt 3 1250124,
     .sub 3, .split 0, .sub 4, .sub 5, .split 0, .sub 6, .sub 7, .splitAt 4 3750374, .split 0,
     .splitAt 3 1250124, .sub 8, .sub 9, .sub 10, .split 0, .split 1, .sub 11, .sub 12, .sub 13,
     .sub 14]
    (by decide +kernel)

/-- Certified intermediate sub-box 6.1 of the 6D Gram domain. -/
@[expose] def midBox6b1 : BoxI :=
  ⟨94280000, 97140000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, (-2560916), 2045068⟩

theorem midCert_6_1 : Certified midBox6b1 :=
  .of_steps localSubs
    [.clamp, .split 0, .clamp, .splitAt 5 (-248168), .clamp, .split 5, .sub 15, .splitAt 2 86248624,
     .sub 16, .sub 17, .clamp, .splitAt 5 896084, .splitAt 2 86248624, .splitAt 4 3750374, .split 1,
     .splitAt 3 1250124, .sub 18, .sub 19, .splitAt 3 1250124, .sub 20, .sub 21, .split 1, .split 0,
     .sub 22, .sub 23, .splitAt 3 1250124, .sub 24, .sub 25, .splitAt 4 3750374, .split 1,
     .splitAt 3 1250124, .sub 26, .split 0, .sub 27, .sub 28, .sub 29, .split 1, .splitAt 3 1250124,
     .sub 30, .split 0, .sub 31, .sub 32, .sub 33, .sub 34, .clamp, .splitAt 2 86248624, .clamp,
     .split 5, .sub 35, .clamp, .split 1, .clamp, .split 0, .clamp, .splitAt 5 799084, .sub 36,
     .sub 37, .sub 38, .sub 39, .sub 40]
    (by decide +kernel)

/-- Certified intermediate sub-box 6.2 of the 6D Gram domain. -/
@[expose] def midBox6b2 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-194308), 2441878⟩

theorem midCert_6_2 : Certified midBox6b2 :=
  .of_steps localSubs
    [.clamp, .splitAt 5 1014664, .splitAt 4 3750374, .splitAt 3 1250124, .sub 41, .split 1,
     .split 5, .split 0, .sub 42, .sub 43, .sub 44, .split 0, .sub 45, .sub 46, .splitAt 3 1250124,
     .sub 47, .split 1, .split 0, .split 5, .splitAt 4 4375436, .sub 48, .sub 49, .sub 50, .split 2,
     .sub 51, .sub 52, .split 0, .split 2, .sub 53, .sub 54, .sub 55, .sub 56]
    (by decide +kernel)

/-- Certified intermediate sub-box 6.3 of the 6D Gram domain. -/
@[expose] def midBox6b3 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 84998500, 89999000,
   0, 10001000, 0, 10001000, (-2830936), 2661415⟩

theorem midCert_6_3 : Certified midBox6b3 :=
  .of_steps localSubs
    [.clamp, .split 3, .split 4, .split 2, .split 1, .split 0, .split 4, .sub 57, .clamp, .split 3,
     .clamp, .splitAt 2 86248624, .clamp, .split 1, .clamp, .split 5, .sub 58, .sub 59, .sub 60,
     .sub 61, .sub 62, .sub 63, .sub 64, .sub 65, .sub 66, .sub 67]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
