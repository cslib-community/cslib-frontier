/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 1 for matched-pair Gaussian majorant

Shard 1 of 8: subdivision proofs for 6 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 72 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox1b0` ..
  `midBox1b5`: intermediate sub-boxes for shard 1.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_1_0` ..
  `midCert_1_5`: the intermediate sub-boxes of shard 1 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-2383901), (-1254326)⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.split 0, .split 3, .ext .unit 2 1 3 2 10 10 14607 0 11170, .clamp,
     .ext .unit 2 1 10 1 10 10 14757 0 11392, .ext .unit 3 1 4 2 10 10 13114 0 12577]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-1254326), (-124754)⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.split 5, .split 0, .split 2, .split 5, .ext .corr 2 1 10 2 10 10 14891 0 11326,
     .ext .det 2 1 10 2 3 3 14322 0 11326, .split 4, .clamp,
     .ext .corr 2 1 10 3 10 10 12740 0 11294, .split 5, .split 1,
     .ext .corr 2 1 10 2 10 10 12584 0 11525, .ext .corr 2 2 10 2 10 10 12865 0 10675, .split 1,
     .ext .det 2 1 10 2 10 10 12584 0 11525, .ext .det 2 2 10 2 10 10 12865 0 10675, .split 4,
     .clamp, .split 2, .ext .corr 3 1 3 2 10 10 12972 0 12496,
     .ext .corr 3 1 10 3 10 10 13271 0 12499, .split 3, .split 5,
     .ext .corr 3 1 10 2 3 10 12972 0 12137, .ext .corr 3 1 10 2 3 10 12972 0 12137, .split 5,
     .ext .corr 3 1 10 1 10 10 13047 0 12721, .split 2, .ext .corr 3 1 10 1 3 3 12763 0 12708,
     .ext .corr 3 1 5 2 10 10 13349 0 12735, .split 2, .split 0, .split 1, .split 5,
     .ext .det 2 1 10 2 3 3 14322 0 11735, .split 5, .ext .det 2 1 10 2 3 3 14322 0 11735, .split 4,
     .clamp, .int .det 2 1 10 3 3 3 14635 0 11692, .split 3, .split 4,
     .int .det 2 1 10 2 3 10 14607 0 11492, .int .det 2 1 10 2 3 10 14607 0 11259, .split 3,
     .int .det 2 1 10 2 3 3 14322 0 11661, .clamp, .ext .det 2 1 5 1 3 3 14657 0 11868, .split 5,
     .ext .det 2 2 10 2 3 3 14322 0 10902, .split 4, .clamp, .split 2, .split 0,
     .int .det 0 2 3 2 3 3 14037 0 10637, .int .det 2 2 3 2 3 3 12438 0 11137,
     .int .det 2 2 10 3 3 3 12737 0 10879, .split 3, .split 5,
     .ext .det 2 2 10 2 3 10 12723 0 10553, .split 4, .int .det 2 2 10 2 3 10 12723 0 10666,
     .int .det 2 2 10 2 3 10 12723 0 10418, .split 3, .split 4,
     .int .det 2 2 10 2 3 3 14322 0 10920, .int .det 2 2 10 2 3 3 12580 0 10666, .clamp,
     .int .det 2 2 5 1 3 3 12748 0 10972, .split 4, .clamp, .split 5,
     .ext .det 3 1 3 2 3 3 12687 0 12496, .split 3, .int .det 3 1 3 3 3 3 12844 0 12447, .clamp,
     .int .det 3 1 10 2 3 3 12830 0 12527, .split 5, .split 1,
     .ext .det 3 1 10 2 3 10 12972 0 12813, .ext .det 3 2 10 2 3 10 13253 0 11874, .split 3,
     .split 5, .ext .det 3 1 10 2 3 10 12972 0 12153, .split 4,
     .int .det 3 1 10 2 3 10 12972 0 12272, .int .det 3 1 10 2 3 10 12972 0 12011, .split 3,
     .split 4, .int .det 3 1 10 2 3 3 12830 0 12631, .int .det 3 1 10 2 3 3 12830 0 12362, .clamp,
     .int .det 3 1 5 1 3 3 12997 0 12804, .split 0, .split 4, .clamp, .split 5,
     .ext .det 2 1 10 3 10 10 12740 0 11294, .split 3, .int .det 2 1 10 3 10 10 12740 0 11252,
     .clamp, .int .det 2 1 10 3 10 10 12740 0 11309, .split 3, .split 5,
     .ext .det 2 1 10 2 3 10 12441 0 10944, .split 5, .ext .det 2 1 10 2 3 10 12441 0 10944,
     .split 4, .int .det 2 1 10 3 3 10 12598 0 11065, .int .det 2 1 5 2 3 10 12676 0 10798,
     .split 5, .split 1, .ext .det 2 1 5 2 10 10 12818 0 11830,
     .ext .det 2 2 5 2 10 10 13099 0 10952, .split 3, .split 4, .split 1,
     .int .det 2 1 5 2 10 10 12818 0 11780, .int .det 2 2 5 2 10 10 0 0 10925,
     .int .det 2 1 5 2 3 10 12676 0 11087, .clamp, .split 1, .int .det 2 1 5 2 10 10 12818 0 11891,
     .int .det 2 2 5 2 10 10 0 0 10984, .split 1, .split 5, .ext .det 3 1 10 2 10 10 11337 0 13039,
     .split 5, .ext .det 3 1 10 2 10 10 11337 0 13039, .ext .det 3 1 10 3 10 10 0 0 13039,
     .ext .det 3 2 10 2 10 10 0 0 12109]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 84998500, 86248624,
   0, 1250124, 0, 1250124, (-124754), 440106⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.split 1, .split 5, .split 3, .split 1, .int .det 2 1 3 3 3 3 7175 7175 11847, .split 2,
     .int .det 2 1 3 3 3 3 7175 7175 11456, .split 4, .split 0,
     .int .det 0 1 3 3 3 3 7175 7175 11231, .int .det 2 1 3 3 3 3 6157 6157 11755, .split 0,
     .split 2, .int .det 0 1 10 3 3 3 7318 7318 11155, .int .det 0 1 10 3 3 10 6318 6318 11154,
     .int .det 2 1 10 3 3 3 6228 6228 11675, .clamp, .split 1,
     .int .det 2 1 10 2 3 3 7161 7161 11906, .split 4, .clamp,
     .int .det 2 1 10 2 3 3 7161 7161 11501, .split 3, .int .det 2 1 10 2 3 3 7161 7161 11443,
     .int .det 2 1 10 2 3 3 7161 7161 11520, .int .det 2 1 10 3 3 3 0 14635 11692, .split 5,
     .split 4, .clamp, .split 2, .split 0, .split 1, .int .det 0 2 3 3 3 3 7175 7175 10836,
     .split 2, .split 0, .int .det 0 2 3 3 3 3 7175 7175 10315, .split 3, .split 1,
     .int .det 0 2 3 3 3 3 7175 7175 10639, .int .det 0 2 3 3 3 3 6316 6316 10428, .clamp,
     .int .det 0 2 3 3 3 3 6316 6316 10543, .split 3, .int .det 0 2 3 3 3 3 6316 6316 10419, .clamp,
     .int .det 0 2 3 3 3 3 6316 6316 10428, .split 0, .split 3,
     .int .det 2 2 3 3 3 3 6297 6297 10990, .clamp, .int .det 2 2 3 3 3 3 6297 6297 11002,
     .int .det 2 2 3 3 3 3 6297 6297 11265, .split 0, .int .det 0 2 3 3 3 3 6316 6316 10634,
     .int .det 2 2 3 3 3 3 6297 6297 11130, .split 2, .split 3, .split 1, .split 1,
     .int .det 2 2 3 2 3 3 7019 7019 11106, .split 0, .int .det 0 2 3 2 3 3 7019 7019 10659,
     .split 2, .int .det 2 2 3 2 3 3 7019 7019 11158, .int .det 2 2 10 3 3 3 6368 6368 11156,
     .split 0, .split 2, .split 4, .split 0, .int .det 0 2 3 2 3 3 7019 7019 10265,
     .int .det 0 2 3 2 3 3 7019 7019 10491, .int .det 0 2 3 2 3 3 7019 7019 10318, .split 4,
     .split 0, .int .det 0 2 3 3 3 3 6316 6316 10264, .int .det 0 2 3 3 3 3 6316 6316 10490,
     .int .det 0 2 10 2 3 3 6309 6309 10315, .split 4, .int .det 2 2 3 3 3 3 6297 6297 10860,
     .int .det 2 2 10 2 3 3 6290 6290 10799, .split 0, .split 1, .split 3,
     .int .det 0 2 10 2 3 3 7161 7161 10819, .int .det 0 2 10 2 3 3 7161 7161 10856, .split 3,
     .split 2, .split 4, .int .det 0 2 10 2 3 3 7161 7161 10431,
     .int .det 0 2 10 2 3 3 7161 7161 10373, .split 4, .int .det 0 2 10 2 3 3 6309 6309 10431,
     .int .det 0 2 10 2 3 3 6309 6309 10371, .clamp, .split 2,
     .int .det 0 2 10 2 3 3 7161 7161 10436, .int .det 0 2 10 2 3 3 6309 6309 10437, .split 3,
     .split 4, .split 1, .int .det 2 2 10 2 3 3 6290 6290 11357,
     .int .det 2 2 10 2 3 3 6290 6290 10923, .int .det 2 2 10 2 3 3 6290 6290 11082, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 11157, .split 3, .split 0, .split 3,
     .int .det 0 2 10 3 3 10 6459 6459 10545, .int .det 0 2 10 3 3 3 6387 6387 10567,
     .int .det 2 2 10 3 3 3 6368 6368 11046, .split 0, .split 3, .split 1,
     .int .det 0 2 10 3 3 3 6387 6387 10818, .int .det 0 2 10 3 3 3 6387 6387 10403, .clamp,
     .int .det 0 2 10 2 3 3 6309 6309 10649, .int .det 2 2 10 2 3 3 6290 6290 11150, .split 2,
     .int .det 2 2 10 3 3 3 0 12737 10878, .ext .det 2 2 10 3 3 3 0 12737 10879]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 86248624, 87498750,
   0, 1250124, 0, 1250124, (-124754), 440106⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.split 1, .split 5, .split 4, .clamp, .split 2, .int .det 2 1 10 3 3 3 6228 6228 11681,
     .ext .det 2 1 10 3 10 10 5138 5138 11681, .split 2, .split 3, .split 0,
     .int .det 0 1 10 3 3 10 6318 6318 11344, .int .det 2 1 10 3 3 10 6299 6299 11874, .split 0,
     .split 1, .int .det 0 1 10 3 3 3 6247 6247 11642, .int .det 0 1 10 3 3 3 6247 6247 11254,
     .int .det 2 1 10 3 3 3 6228 6228 11994, .split 0, .int .det 0 1 10 3 10 10 5176 5176 11381,
     .ext .det 2 1 10 3 10 10 0 0 11917, .int .det 2 1 10 3 3 3 0 12456 11693, .split 5, .split 2,
     .int .det 2 2 10 3 3 3 0 0 10879, .ext .det 2 2 10 3 10 10 0 0 10880,
     .ext .det 2 2 10 3 3 3 0 12737 10879]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 1250124, 0, 1250124, (-124754), 440106⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.split 2, .split 1, .split 5, .split 0, .split 4, .clamp,
     .int .det 3 1 3 3 3 3 6422 6422 12572, .split 3, .split 2,
     .int .det 3 1 3 2 3 3 6344 6344 12493, .int .det 3 1 10 3 3 3 6493 6493 12490, .split 1,
     .int .det 3 1 10 2 3 3 6415 6415 12832, .split 2, .int .det 3 1 10 2 3 3 6415 6415 12403,
     .ext .det 3 1 10 2 3 3 5669 5669 12406, .split 2, .int .det 3 1 3 2 3 3 6344 6344 13317,
     .ext .det 3 1 10 3 3 3 0 0 13318, .ext .det 3 1 10 3 3 3 0 12986 12938, .split 2, .split 0,
     .split 5, .split 4, .clamp, .int .det 3 2 3 3 3 3 6563 6563 11702, .split 3,
     .int .det 3 2 3 2 3 3 6484 6484 11619, .split 1, .int .det 3 2 10 2 3 3 6556 6556 11961,
     .ext .det 3 2 10 2 3 3 0 0 11502, .ext .det 3 2 10 3 3 3 0 13268 11714,
     .ext .det 3 2 10 3 3 3 0 0 12391, .ext .det 3 2 10 3 3 3 0 0 12039,
     .ext .det 3 1 10 3 10 10 0 0 12499]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 1250124, 0, 1250124, 440106, 1004966⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.split 5, .split 0, .ext .det 2 1 10 3 3 3 0 12456 11293, .ext .det 3 1 10 3 3 3 0 12986 12498,
     .split 2, .ext .corr 3 1 10 3 3 3 0 12986 11849, .ext .corr 3 1 10 3 3 3 0 12986 11851]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨95710000, 96425000, 94280000, 94995000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, (-124754), 440106⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 1, .split 3, .int .det 2 1 10 2 3 10 7303 7303 11650,
     .int .det 2 1 10 2 3 3 7161 7161 11755, .split 3, .split 4,
     .int .det 2 1 10 2 3 3 7161 7161 11315, .int .det 2 1 10 2 3 10 7303 7303 11202, .split 3,
     .split 0, .int .det 0 1 10 2 3 3 7161 7161 11066, .int .det 2 1 10 2 3 3 7161 7161 11590,
     .int .det 2 1 10 2 3 3 7161 7161 11395, .split 1, .int .det 2 1 10 2 2 10 7147 7147 11459,
     .split 3, .int .det 2 1 10 2 2 10 7147 7147 11018, .split 4,
     .int .det 2 1 10 2 3 10 7303 7303 11184, .int .det 2 1 10 2 3 10 7303 7303 11043, .split 1,
     .ext .det 2 1 10 2 2 3 0 14009 11584, .int .det 2 1 10 2 2 3 0 14009 11183, .split 3, .split 5,
     .split 4, .split 4, .clamp, .int .det 2 1 10 2 3 3 7161 7161 11751, .split 1,
     .int .det 2 1 10 2 3 3 7161 7161 11922, .int .det 2 1 10 2 3 3 7161 7161 11510, .split 1,
     .int .det 2 1 5 2 3 3 7396 7396 11738, .split 4, .int .det 2 1 10 2 3 3 7161 7161 11390,
     .int .det 2 1 5 2 3 3 7396 7396 11247, .split 1, .ext .det 2 1 5 2 3 3 0 14791 11866,
     .int .det 2 1 5 2 3 3 0 14791 11453, .clamp, .split 5, .split 4, .clamp,
     .int .det 2 1 5 2 3 3 7396 7396 11839, .split 2, .int .det 2 1 5 1 3 3 7329 7329 11790,
     .int .det 2 1 5 1 3 3 7329 7329 11796, .int .det 2 1 5 2 3 3 0 14791 11868]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95710000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, (-124754), 440106⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 2, .split 3, .split 1, .split 0,
     .int .det 0 2 10 2 2 3 7004 7004 10608, .int .det 2 2 10 2 2 3 7004 7004 11105, .split 0,
     .split 4, .split 2, .int .det 0 2 10 2 2 3 7004 7004 10240,
     .int .det 0 2 10 2 3 3 6309 6309 10236, .int .det 0 2 10 2 2 10 6302 6302 10138, .split 3,
     .int .det 2 2 10 2 2 10 6283 6283 10659, .int .det 2 2 10 2 3 3 6290 6290 10683, .split 0,
     .split 1, .split 3, .int .det 0 2 10 2 3 3 7161 7161 10666,
     .int .det 0 2 10 2 3 3 7161 7161 10733, .split 4, .split 2,
     .int .det 0 2 10 2 3 3 7161 7161 10323, .int .det 0 2 10 2 3 3 6309 6309 10321, .split 2,
     .int .det 0 2 10 2 3 3 7161 7161 10224, .int .det 0 2 10 2 3 3 6309 6309 10219, .split 4,
     .split 1, .int .det 2 2 10 2 3 3 7161 7161 11253, .int .det 2 2 10 2 3 3 6290 6290 10813,
     .int .det 2 2 10 2 3 3 6290 6290 10933, .split 3, .split 4,
     .int .det 2 2 10 3 3 10 6440 6440 10675, .int .det 2 2 10 2 3 10 6361 6361 10570, .split 0,
     .split 3, .int .det 0 2 10 2 3 10 6380 6380 10449, .int .det 0 2 10 2 3 3 6309 6309 10517,
     .int .det 2 2 10 2 3 3 6290 6290 10980, .split 2, .split 3, .split 0, .split 1,
     .int .det 0 2 10 2 2 10 7147 7147 10375, .int .det 0 2 10 2 2 10 6302 6302 9949,
     .int .det 2 2 10 2 2 10 6283 6283 10642, .split 1, .int .det 2 2 10 2 2 3 7004 7004 10702,
     .split 0, .split 2, .int .det 0 2 10 2 2 3 7004 7004 10036,
     .int .det 0 2 10 2 3 10 6380 6380 10026, .int .det 2 2 10 2 2 3 6212 6212 10511, .split 3,
     .int .det 2 2 10 2 2 10 6283 6283 10371, .split 4, .int .det 2 2 10 2 3 10 6361 6361 10538,
     .int .det 2 2 10 2 3 10 6361 6361 10387, .split 4, .split 2,
     .ext .det 2 2 10 2 2 3 0 14009 10671, .int .det 2 2 10 2 3 3 0 12580 10661,
     .int .det 2 2 10 2 2 10 0 14293 10418, .split 3, .split 5, .split 4, .split 2, .split 3,
     .split 0, .split 4, .split 1, .int .det 0 2 10 2 3 3 6309 6309 10870,
     .int .det 0 2 10 2 3 3 6309 6309 10444, .int .det 0 2 10 2 3 3 6309 6309 10559,
     .int .det 2 2 10 2 3 3 6290 6290 11129, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10929,
     .split 4, .clamp, .int .det 2 2 10 2 3 3 6290 6290 10911, .split 0,
     .int .det 0 2 10 2 3 3 6309 6309 10612, .int .det 2 2 10 2 3 3 6290 6290 11136, .split 2,
     .split 4, .split 3, .int .det 2 2 10 2 3 3 6290 6290 10685,
     .int .det 2 2 10 2 3 3 6290 6290 10805, .int .det 2 2 10 1 3 3 7094 7094 10595, .split 4,
     .split 0, .int .det 0 2 5 2 3 3 6426 6426 10484, .int .det 2 2 5 2 3 3 6407 6407 11003,
     .int .det 2 2 5 2 3 10 6479 6479 10580, .split 4, .int .det 2 2 10 2 3 3 0 14322 10920,
     .split 2, .int .det 2 2 5 2 3 3 0 12815 10671, .int .det 2 2 5 2 3 3 0 12815 10660, .clamp,
     .split 5, .split 3, .split 2, .split 0, .int .det 0 2 5 1 3 3 6393 6393 10621,
     .int .det 2 2 5 1 3 3 6374 6374 11166, .int .det 2 2 5 2 3 3 6407 6407 10884, .clamp,
     .int .det 2 2 5 1 3 3 6374 6374 10989, .split 2, .int .det 2 2 5 1 3 3 0 12748 10970,
     .int .det 2 2 5 2 3 3 0 12815 10975]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, 440106, 1004966⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.split 1, .splitAt 5 663854, .ext .det 2 1 5 2 3 3 0 14791 11540, .clamp,
     .ext .corr 2 1 5 2 3 3 0 14791 11540, .split 3, .split 5, .ext .det 2 2 10 2 2 3 0 12424 10553,
     .ext .corr 2 2 10 2 2 3 0 12424 10553, .split 5, .split 3, .ext .det 2 2 5 2 3 3 0 14791 10804,
     .clamp, .ext .det 2 2 5 2 3 3 0 14791 10972, .ext .corr 2 2 5 2 3 3 0 14791 10943]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, (-124754), 1004966⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.split 5, .split 3, .split 1, .split 5, .split 4, .split 0, .split 3,
     .int .det 3 1 10 2 3 10 6486 6486 12330, .split 3, .int .det 3 1 10 2 3 3 6415 6415 12412,
     .int .det 3 1 10 2 3 3 6415 6415 12509, .int .det 3 1 10 2 3 3 6415 6415 13094, .split 0,
     .split 3, .int .det 3 1 10 2 2 10 6408 6408 12083, .split 2,
     .int .det 3 1 10 2 2 3 6337 6337 12216, .int .det 3 1 10 2 3 10 6486 6486 12198,
     .int .det 3 1 10 2 2 10 6408 6408 12834, .split 4, .int .det 3 1 10 2 3 3 0 12830 12720,
     .int .det 3 1 10 2 2 10 0 12815 12467, .split 2, .split 0, .split 5, .split 4, .split 3,
     .int .det 3 2 10 2 2 3 6477 6477 11451, .int .det 3 2 10 2 3 3 6556 6556 11564,
     .int .det 3 2 10 2 2 10 6548 6548 11235, .ext .det 3 2 10 2 2 3 0 12954 11375,
     .ext .det 3 2 10 2 2 3 0 0 12035, .ext .det 3 2 10 2 3 10 0 0 11675, .split 3, .split 1,
     .split 5, .split 4, .split 0, .split 3, .int .det 3 1 10 2 3 3 6415 6415 12642,
     .int .det 3 1 10 2 3 3 6415 6415 12758, .int .det 3 1 10 2 3 3 6415 6415 13503, .split 0,
     .split 2, .int .det 3 1 10 2 3 3 6415 6415 12471, .int .det 3 1 5 2 3 3 6532 6532 12466,
     .int .det 3 1 5 2 3 3 6532 6532 13235, .split 4, .int .det 3 1 10 2 3 3 0 12830 13096,
     .int .det 3 1 5 2 3 3 0 13064 12835, .split 2, .split 5, .split 0, .split 4,
     .int .det 3 2 10 2 3 3 6556 6556 11801, .int .det 3 2 10 2 3 3 6556 6556 11537,
     .ext .det 3 2 10 2 3 3 0 0 12397, .int .det 3 2 10 2 3 3 0 13111 12023,
     .ext .det 3 2 5 2 3 3 0 0 12023, .clamp, .split 5, .split 1, .split 0, .split 2,
     .int .det 3 1 5 1 3 3 6499 6499 12884, .int .det 3 1 5 2 3 3 6532 6532 12902,
     .int .det 3 1 5 1 3 3 6499 6499 13743, .split 2, .split 0,
     .int .det 3 2 5 1 3 3 6639 6639 11913, .ext .det 3 2 5 1 3 3 0 0 12695,
     .ext .det 3 2 5 2 3 3 0 0 12300, .split 0, .int .det 3 1 5 2 3 3 0 13064 12415,
     .int .det 3 1 5 2 3 3 0 13064 13233, .split 3, .split 5, .ext .det 3 1 10 2 2 3 0 12673 12153,
     .ext .corr 3 1 10 2 2 3 0 12673 12153, .split 5, .split 4, .clamp,
     .ext .det 3 1 5 2 3 3 0 13064 12631, .split 3, .ext .det 3 1 5 2 3 3 0 13064 12362, .split 1,
     .ext .corr 3 1 5 2 3 3 0 13064 13298, .ext .corr 3 2 5 2 3 3 0 13346 12292, .split 0,
     .ext .corr 3 1 5 2 3 3 0 13064 12335, .ext .corr 3 1 5 2 3 3 0 13064 13116]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 1250124, 2500250, (-124754), 1004966⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.split 5, .split 3, .split 1, .split 4, .split 5, .split 2, .split 3,
     .int .det 2 1 10 3 3 10 6299 6299 11436, .split 0, .split 1,
     .int .det 0 1 10 2 3 10 6240 6240 11481, .int .det 0 1 10 2 3 10 6240 6240 11088,
     .int .det 2 1 10 2 3 10 6221 6221 11825, .split 3, .int .det 2 1 10 3 3 10 6299 6299 11422,
     .int .det 2 1 5 3 3 10 5138 5138 11539, .int .det 2 1 5 3 3 10 0 12832 11471, .split 5,
     .split 2, .split 3, .int .det 2 1 10 2 3 10 6221 6221 11184, .split 0,
     .int .det 0 1 5 2 3 10 6357 6357 11037, .int .det 2 1 5 2 3 10 6338 6338 11566, .split 0,
     .int .det 0 1 5 3 3 10 5176 5176 10948, .ext .det 2 1 5 3 3 10 0 0 11467,
     .int .det 2 1 5 3 3 10 0 12832 11212, .split 2, .split 1, .split 0, .split 4,
     .int .det 0 2 10 3 3 10 0 0 10620, .int .det 0 2 5 2 3 10 0 0 10361,
     .ext .det 2 2 10 3 3 10 0 0 10999, .ext .det 2 2 10 3 3 10 0 0 10309,
     .ext .det 2 2 5 3 3 10 0 0 10508, .split 1, .split 4, .clamp, .split 5, .split 2, .split 0,
     .split 3, .int .det 0 1 5 2 3 10 6357 6357 11437, .int .det 0 1 5 2 3 3 6286 6286 11521,
     .int .det 2 1 5 2 3 3 6267 6267 12073, .split 0, .int .det 0 1 5 2 10 10 5176 5176 11508,
     .ext .det 2 1 5 2 10 10 0 0 12080, .int .det 2 1 5 2 3 3 0 12534 11780, .split 3, .split 5,
     .split 2, .split 3, .int .det 2 1 5 2 3 10 6338 6338 11450,
     .int .det 2 1 5 2 3 10 6338 6338 11596, .split 0, .int .det 0 1 5 2 3 10 6357 6357 11239,
     .ext .det 2 1 5 2 3 10 0 0 11800, .split 2, .int .det 2 1 5 2 3 10 0 12676 11519,
     .ext .det 2 1 5 2 3 10 0 12676 11509, .split 5, .split 3, .split 2,
     .int .det 2 1 5 2 3 10 6338 6338 11779, .int .det 2 1 5 2 10 10 6409 6409 11785, .clamp,
     .split 2, .int .det 2 1 5 2 3 3 6267 6267 11920, .int .det 2 1 13 2 10 10 0 0 11936, .split 3,
     .int .det 2 1 5 2 3 10 0 12676 11782, .clamp, .int .det 2 1 13 2 3 3 0 12932 11928, .split 2,
     .split 0, .split 1, .split 4, .clamp, .int .det 0 2 5 2 3 3 0 0 10884, .split 3,
     .int .det 0 2 5 2 3 10 0 0 10618, .split 2, .int .det 0 2 5 2 3 3 0 0 10935,
     .ext .det 0 2 5 2 3 3 0 0 10937, .ext .det 0 2 5 2 3 3 0 0 10463,
     .ext .det 2 2 5 2 3 3 0 0 11232, .ext .det 2 2 5 2 10 10 0 0 10954, .split 3, .split 5,
     .ext .det 2 1 5 3 3 10 0 12832 10944, .ext .corr 2 1 5 3 3 10 0 12832 10944, .split 1,
     .split 5, .split 3, .int .det 2 1 5 2 3 10 0 12676 11659, .clamp, .split 2,
     .ext .det 2 1 5 2 3 3 0 12534 11885, .ext .det 2 1 13 2 10 10 0 13216 11898, .split 3,
     .ext .corr 2 1 5 3 3 3 0 12690 11659, .clamp, .ext .corr 2 1 13 2 3 3 0 12932 11891, .split 2,
     .split 5, .split 3, .ext .det 2 2 5 2 3 3 0 12815 10799, .clamp,
     .int .corr 2 2 5 2 3 3 0 12815 10981, .split 0, .ext .corr 0 2 5 2 3 3 0 12853 10687,
     .ext .corr 2 2 5 2 3 3 0 12815 11232, .split 3, .ext .corr 2 2 5 3 3 10 0 0 10794, .clamp,
     .split 0, .ext .corr 0 2 13 2 3 3 0 0 10714, .ext .corr 2 2 13 2 3 3 0 0 11283]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 1250124, 2500250, (-124754), 1004966⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.split 1, .split 2, .split 5, .split 3, .ext .det 3 1 10 3 3 10 0 0 12580, .split 3, .split 0,
     .int .det 3 1 5 2 3 10 0 0 12610, .ext .det 3 1 5 2 3 10 0 0 13389, .clamp,
     .int .det 3 1 5 2 3 3 0 0 13332, .split 3, .split 5, .ext .det 3 1 5 3 3 10 0 13363 12580,
     .ext .corr 3 1 5 3 3 10 0 13363 12580, .split 5, .split 0, .ext .det 3 1 5 2 3 3 0 13064 12818,
     .ext .corr 3 1 5 2 3 3 0 0 13637, .ext .corr 3 1 5 2 3 3 0 13064 13209, .split 0, .split 3,
     .ext .det 3 1 5 3 3 10 0 0 12221, .ext .corr 3 1 5 2 10 10 0 0 12834,
     .ext .corr 3 1 5 3 3 10 0 0 13191, .split 2, .ext .corr 3 2 5 2 3 10 0 0 11862,
     .ext .corr 3 2 5 3 3 10 0 0 11853]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 0, 2500250, 1004966, 2134687⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.split 5, .split 2, .split 5, .split 4, .clamp, .ext .corr 3 1 10 3 3 3 0 12986 11849,
     .split 0, .ext .corr 2 1 5 2 2 3 0 14478 11125, .split 1, .ext .corr 3 1 5 2 2 3 0 14478 12813,
     .ext .unit 3 2 5 2 2 3 0 14478 11874, .ext .unit 3 1 5 3 3 3 0 15104 11900, .split 4, .clamp,
     .split 0, .ext .corr 2 1 5 10 3 3 0 12832 11294, .ext .corr 3 1 5 10 3 3 0 13363 12499,
     .split 0, .split 5, .split 3, .ext .corr 2 1 5 3 3 10 0 12832 10944, .split 1,
     .ext .corr 2 1 5 3 3 3 0 15104 11830, .split 0, .ext .corr 0 2 5 3 3 3 0 13009 10689,
     .ext .corr 2 2 5 3 3 3 0 12971 11235, .ext .unit 2 1 5 3 3 3 0 15104 11108, .split 3,
     .ext .unit 3 1 5 3 3 10 0 13363 12118, .split 3, .ext .unit 3 1 5 3 3 3 0 13221 12513,
     .ext .unit 3 1 13 2 3 3 0 13462 12845, .ext .unit 3 1 5 3 3 3 0 13221 11904]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 84998500, 86248624,
   0, 2500250, 0, 2500250, (-2122045), (-107028)⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 5, .split 3, .ext .unit 3 3 3 2 3 10 14322 0 9859, .clamp,
     .ext .unit 3 3 10 1 10 10 13859 0 10000, .split 0, .split 1, .split 5, .split 5,
     .ext .corr 2 2 10 2 10 10 12865 0 10000, .ext .det 2 2 10 2 3 3 14322 0 10000, .split 4,
     .clamp, .split 5, .ext .det 2 2 3 2 3 3 12438 0 10000, .split 3,
     .int .det 2 2 3 3 3 3 12595 0 9968, .clamp, .int .det 2 2 10 2 3 3 12580 0 10000, .split 2,
     .split 5, .ext .det 2 2 10 2 3 3 12580 0 9782, .split 3, .split 4,
     .int .det 2 2 10 2 3 3 12580 0 9776, .int .det 2 2 10 2 2 10 12566 0 9515, .split 4, .clamp,
     .int .det 2 2 10 2 3 3 12580 0 10000, .split 0, .int .det 0 2 10 1 3 3 12551 0 9618,
     .int .det 2 2 10 1 3 3 0 0 10105, .split 3, .ext .det 2 2 10 2 3 10 0 0 9640,
     .ext .det 2 2 5 2 3 3 0 0 10000, .split 1, .split 4, .clamp, .ext .corr 2 3 3 2 3 3 0 0 9287,
     .split 5, .split 5, .ext .corr 2 3 10 1 3 10 13186 0 9027,
     .ext .corr 2 3 10 2 3 10 13253 0 9027, .ext .det 2 3 10 2 3 10 0 0 9027,
     .ext .corr 2 3 10 2 3 3 0 0 8745, .split 1, .split 0, .split 4, .clamp,
     .ext .corr 3 2 3 2 3 3 0 0 10768, .split 5, .split 5, .ext .corr 3 2 10 1 3 10 13186 0 10552,
     .ext .corr 3 2 10 2 3 10 13253 0 10552, .ext .det 3 2 10 2 3 10 0 0 10552,
     .ext .corr 3 2 10 2 3 3 0 0 11436, .ext .corr 3 3 10 2 3 3 0 0 10000]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 84998500, 86248624,
   0, 2500250, 0, 2500250, (-107028), 900422⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 0, .split 1, .split 4, .clamp, .split 5, .split 2, .split 5, .split 0, .split 1,
     .split 4, .splitAt 3 312530, .split 2, .int .det 0 0 3 3 3 3 6335 6335 9993,
     .int .det 0 0 3 3 3 3 6335 6335 9992, .clamp, .int .det 0 0 3 3 3 3 6335 6335 10000, .split 3,
     .split 2, .split 4, .split 0, .int .det 0 0 3 3 3 3 6335 6335 9841,
     .int .det 0 0 3 3 3 3 6335 6335 10058, .int .det 0 0 3 2 3 3 6257 6257 9887,
     .int .det 0 0 10 3 3 3 6406 6406 9918, .split 4, .clamp,
     .int .det 0 0 10 2 3 3 6328 6328 10000, .split 3, .int .det 0 0 10 2 3 3 6328 6328 9939,
     .int .det 0 0 10 2 3 3 6328 6328 10000, .ext .det 0 2 3 3 3 3 0 0 9552,
     .ext .det 2 2 3 3 3 3 0 0 10237, .ext .det 2 2 10 3 3 3 0 12737 10000,
     .ext .det 2 2 10 3 3 3 0 0 10000, .split 2, .ext .det 2 2 10 3 3 3 0 12737 10000,
     .ext .det 2 2 10 3 3 3 0 12737 10000, .split 5, .split 2, .split 3, .split 5, .split 4,
     .split 1, .split 0, .split 3, .split 3, .int .det 0 0 10 2 2 10 6321 6321 9748,
     .int .det 0 0 10 2 3 3 6328 6328 9768, .split 4, .int .det 0 0 10 2 3 3 6328 6328 9884,
     .int .det 0 0 10 2 3 3 6328 6328 9780, .ext .det 2 0 10 2 3 3 0 0 10246,
     .ext .det 2 2 10 2 3 3 0 0 9540, .split 3, .int .det 2 2 10 2 2 10 6283 6283 9485, .split 4,
     .int .det 2 2 10 2 3 3 6290 6290 9640, .int .det 2 2 10 2 2 10 6283 6283 9484, .split 4,
     .int .det 2 2 10 2 3 3 0 12580 9776, .int .det 2 2 10 2 2 10 0 12566 9515, .split 3, .split 5,
     .split 1, .split 0, .split 4, .split 3, .int .det 0 0 10 2 3 3 6328 6328 9950,
     .int .det 0 0 10 2 3 3 6328 6328 10000, .split 2, .int .det 0 0 10 1 3 3 6295 6295 9746,
     .int .det 0 0 10 2 3 3 0 0 9739, .int .det 2 0 10 2 3 3 0 0 10370,
     .int .det 2 2 10 2 3 3 0 0 9632, .split 4, .int .det 2 2 10 2 3 3 0 12580 10000,
     .int .det 2 2 5 2 3 3 0 12815 9732, .clamp, .split 5, .split 3,
     .int .det 2 2 5 1 3 3 6374 6374 9922, .int .det 2 2 5 1 3 3 6374 6374 10000,
     .int .det 2 2 5 1 3 3 0 12748 10000, .split 3, .ext .det 2 2 10 2 3 10 0 0 9640, .split 3,
     .ext .det 2 2 5 2 3 3 0 0 9872, .ext .det 2 2 5 2 3 3 0 0 10000, .split 3, .split 5,
     .ext .det 2 2 10 2 2 3 0 12424 9649, .ext .corr 2 2 10 2 2 3 0 12424 9649, .split 5, .split 3,
     .int .det 2 2 5 2 3 3 0 12815 9875, .clamp, .int .det 2 2 5 2 3 3 0 12815 10000, .split 3,
     .ext .corr 2 2 5 2 3 3 0 12815 9875, .clamp, .ext .corr 2 2 5 2 3 3 0 12815 10000, .split 4,
     .clamp, .ext .det 2 3 10 3 3 3 0 0 9037, .split 2, .split 1, .split 0, .split 3,
     .ext .det 0 3 10 2 2 3 0 0 8721, .split 3, .int .corr 0 3 10 2 3 3 0 0 8910, .clamp,
     .ext .corr 0 3 5 1 3 3 0 0 8983, .ext .corr 2 3 10 2 3 3 0 0 9255,
     .ext .corr 2 3 10 2 3 3 0 0 8499, .ext .corr 2 3 5 2 3 3 0 0 8757, .split 1, .split 4, .clamp,
     .ext .det 3 2 10 3 3 3 0 0 11066, .split 2, .split 0, .split 1, .split 3,
     .ext .det 3 0 10 2 2 3 0 0 10654, .split 3, .int .corr 3 0 10 2 3 3 0 0 10937, .clamp,
     .ext .corr 3 0 5 1 3 3 0 0 11132, .ext .corr 3 2 10 2 3 3 0 0 10295,
     .ext .corr 3 2 10 2 3 3 0 0 11189, .ext .corr 3 2 5 2 3 3 0 0 10850,
     .ext .corr 3 3 10 2 3 3 0 0 10000]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 84998500, 86248624,
   0, 2500250, 0, 2500250, 900422, 1907873⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.split 5, .split 5, .split 4, .clamp, .ext .corr 3 3 10 3 3 3 0 13798 10000, .split 3,
     .split 0, .ext .corr 2 3 10 3 2 3 0 14322 9164, .ext .unit 3 3 10 3 2 3 0 13642 10147,
     .split 3, .split 1, .split 0, .ext .corr 2 2 5 2 3 3 0 12815 9875,
     .ext .corr 3 2 5 2 3 3 0 13346 10989, .ext .unit 3 3 5 2 3 3 0 13876 9311, .clamp,
     .ext .unit 3 3 5 2 3 3 0 14791 10000, .ext .unit 3 3 5 3 3 3 0 15104 10000,
     .ext .unit 3 3 5 3 2 2 0 13720 10000]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 86248624, 87498750,
   0, 2500250, 0, 2500250, (-2366864), 2126091⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.split 1, .split 0, .split 2, .split 0, .split 1, .split 2, .split 0, .clamp, .split 4, .clamp,
     .ext .corr 0 0 10 3 3 3 0 0 9892, .split 1, .clamp, .split 3, .clamp,
     .ext .corr 0 0 10 2 3 10 0 0 9647, .split 3, .clamp, .split 4, .clamp,
     .ext .corr 0 0 5 2 3 3 0 0 10000, .ext .corr 0 0 5 2 3 10 0 0 9724, .clamp,
     .ext .unit 0 0 5 2 3 3 0 0 10000, .ext .unit 0 0 5 2 3 10 0 0 9547,
     .ext .unit 0 0 10 2 3 3 0 0 10115, .ext .unit 0 0 10 3 4 10 0 0 10000,
     .ext .unit 0 2 10 2 3 10 0 0 9538, .ext .unit 2 2 10 2 3 10 0 0 10245,
     .ext .unit 2 2 5 3 4 10 0 0 10000, .ext .unit 3 2 10 3 4 10 0 0 11104,
     .ext .unit 3 3 10 3 4 10 0 0 9464]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2500250), (-374324)⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .ext .unit 3 1 5 1 10 10 15226 0 12396, .clamp, .empty, .split 2,
     .split 4, .split 4, .clamp, .split 5, .ext .corr 3 1 5 1 10 10 15226 0 12239, .split 0,
     .ext .det 2 1 5 1 3 3 12467 0 11544, .ext .det 3 1 5 1 3 3 12997 0 13074, .clamp,
     .ext .det 3 1 5 1 3 3 14657 0 12093, .clamp, .empty, .split 4, .split 0, .split 5, .split 3,
     .split 1, .ext .corr 2 1 5 1 10 10 15226 0 11822, .ext .corr 2 2 5 1 10 10 15226 0 10817,
     .clamp, .ext .corr 2 1 13 1 10 10 13149 0 11781, .split 4, .clamp,
     .ext .det 2 1 13 1 10 10 13149 0 11578, .split 2, .ext .det 2 1 13 1 10 10 13149 0 11376,
     .ext .det 2 1 13 1 10 10 13149 0 11383, .split 1, .split 5, .split 3,
     .ext .corr 3 1 5 1 10 10 13282 0 13440, .clamp, .ext .corr 3 1 13 1 10 10 13680 0 14289,
     .split 5, .ext .det 3 1 13 1 10 10 13680 0 13963, .ext .det 3 1 13 1 10 10 11337 0 13963,
     .split 2, .ext .unit 3 2 13 1 10 10 0 0 12736, .ext .unit 3 2 13 1 10 10 0 0 12789, .clamp,
     .split 0, .split 2, .clamp, .ext .det 2 1 13 1 3 10 13007 0 10315, .split 4, .split 5,
     .ext .corr 2 1 13 1 10 10 13149 0 10665, .ext .det 2 1 13 1 10 10 13149 0 10665, .clamp,
     .ext .det 2 1 13 1 3 10 13007 0 9762, .split 2, .clamp, .ext .det 3 1 13 1 3 10 13538 0 11840,
     .split 1, .ext .corr 3 1 13 1 10 10 0 0 12444, .ext .unit 3 2 13 1 10 10 0 0 11101, .clamp,
     .empty]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 84998500, 86248624,
   2500250, 3750374, 2500250, 3750374, (-374324), 578284⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.split 1, .split 3, .split 5, .split 4, .split 3, .int .det 2 1 5 1 3 3 7329 7329 11879,
     .clamp, .ext .det 2 1 5 1 3 3 7329 7329 12065, .split 1, .int .det 2 1 5 1 3 3 7329 7329 11804,
     .split 3, .ext .det 2 1 5 1 3 3 7329 7329 11194, .int .det 2 1 13 1 3 3 7727 7727 11466,
     .split 2, .clamp, .split 1, .schur false, .clamp, .ext .det 2 1 5 1 3 3 0 14657 11565,
     .split 5, .split 4, .split 0, .ext .det 0 1 13 1 3 3 0 15454 11707,
     .int .det 2 1 13 1 3 3 0 12865 12376, .split 3, .ext .det 2 1 13 1 3 3 0 15454 11425,
     .ext .det 2 1 13 1 3 3 0 15454 11713, .split 4, .ext .det 2 1 13 1 3 3 0 15454 12028,
     .ext .corr 2 1 13 1 3 3 0 15454 11563, .splitAt 4 3437842, .clamp, .split 5,
     .ext .det 2 1 13 1 3 3 0 15454 12177, .ext .corr 2 1 13 1 3 3 0 15454 12177, .clamp,
     .ext .corr 2 1 13 1 3 3 0 15454 12104, .split 3, .split 5, .split 4, .split 4, .clamp,
     .int .det 2 2 5 1 3 3 6374 6374 11029, .split 2, .int .det 2 2 5 1 3 3 6374 6374 10939,
     .int .det 2 2 5 1 3 3 6374 6374 10943, .split 2, .clamp, .ext .det 2 2 5 1 3 3 0 14657 10575,
     .split 4, .int .det 2 2 13 1 3 3 6573 6573 10694, .int .det 2 2 13 1 3 10 6644 6644 10412,
     .split 4, .split 5, .split 3, .int .det 2 2 5 1 3 3 0 14657 10926, .clamp,
     .int .det 2 2 13 1 3 3 0 13146 11077, .split 0, .ext .corr 0 2 5 1 3 3 0 14657 10758,
     .ext .corr 2 2 5 1 3 3 0 14657 11370, .split 5, .split 2, .split 3,
     .ext .det 2 2 5 1 3 3 0 14657 10458, .clamp, .ext .det 2 2 13 1 3 3 0 13146 10702, .split 3,
     .int .det 2 2 13 1 3 3 0 13146 10434, .split 0, .int .det 0 2 13 1 3 3 0 13184 10398,
     .ext .det 2 2 13 1 3 3 0 13146 11011, .split 3, .ext .corr 2 2 13 1 3 3 0 15454 10447,
     .ext .corr 2 2 13 1 3 3 0 15454 10697, .clamp, .split 2, .clamp, .empty, .split 3, .split 4,
     .split 5, .split 0, .ext .det 0 2 13 1 3 3 0 13184 10823, .ext .det 2 2 13 1 3 3 0 13146 11496,
     .ext .corr 2 2 13 1 3 3 0 13146 11145, .clamp, .ext .corr 2 2 13 1 3 3 0 13146 10851, .clamp,
     .empty]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 84998500, 86248624,
   2500250, 3750374, 2500250, 3750374, (-374324), 578284⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.split 3, .split 1, .split 5, .split 4, .split 3, .split 2,
     .int .det 3 1 5 1 3 3 6499 6499 13400, .int .det 3 1 5 1 3 3 6499 6499 13430, .clamp,
     .int .det 3 1 5 1 3 3 6499 6499 13715, .split 2, .clamp, .ext .det 3 1 5 1 3 3 0 12997 13104,
     .split 3, .int .det 3 1 13 1 3 10 6769 6769 12920, .clamp,
     .int .det 3 1 13 1 3 3 6698 6698 13334, .split 4, .split 5, .split 3,
     .int .det 3 1 5 1 3 3 0 12997 13415, .clamp, .int .det 3 1 13 1 3 3 0 13395 13715, .split 0,
     .ext .corr 3 1 5 1 3 3 0 12997 13156, .ext .corr 3 1 5 1 3 3 0 12997 14119, .split 5, .split 0,
     .split 3, .ext .det 3 1 13 1 3 3 0 13395 12495, .int .det 3 1 13 1 3 3 0 13395 12858, .split 2,
     .ext .det 3 1 13 1 3 3 0 13395 13591, .ext .corr 3 1 13 1 3 3 0 13395 13610, .split 0,
     .ext .corr 3 1 13 1 3 3 0 13395 12668, .ext .corr 3 1 13 1 3 3 0 13395 13601, .split 2,
     .split 5, .split 4, .split 0, .int .det 3 2 5 1 3 3 6639 6639 12085,
     .ext .det 3 2 5 1 3 3 0 0 12962, .clamp, .ext .det 3 2 5 1 3 3 0 13279 11976, .split 5,
     .split 4, .split 0, .ext .det 3 2 5 1 3 3 0 13279 12085, .ext .det 3 2 5 1 3 3 0 0 12962,
     .split 0, .int .det 3 2 13 1 3 3 0 13677 11576, .ext .corr 3 2 13 1 3 3 0 0 12421, .split 4,
     .ext .corr 3 2 5 1 3 3 0 13279 12501, .split 0, .ext .corr 3 2 13 1 3 3 0 13677 11576,
     .ext .corr 3 2 13 1 3 3 0 13677 12421, .split 0, .split 1, .split 2, .split 4,
     .ext .det 3 2 5 1 3 3 0 0 12375, .ext .corr 3 2 13 1 3 3 0 0 11854,
     .ext .corr 3 2 13 1 3 3 0 0 12137, .ext .corr 3 2 13 1 3 3 0 0 11570,
     .ext .corr 3 2 13 1 3 3 0 0 12729, .clamp, .split 2, .clamp, .empty, .split 3, .split 1,
     .split 4, .split 5, .split 0, .ext .det 3 1 13 1 3 3 0 13395 13471,
     .ext .det 3 1 13 1 3 3 0 0 14580, .ext .corr 3 1 13 1 3 3 0 13395 13993, .clamp,
     .ext .corr 3 1 13 1 3 3 0 13395 13686, .split 0, .ext .corr 3 2 13 1 3 3 0 0 12154,
     .ext .corr 3 2 13 1 3 3 0 0 13152, .clamp, .empty]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 86248624,
   2500250, 3750374, 2500250, 3750374, 578284, 1530892⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 5, .split 0, .split 3, .split 5, .split 1, .ext .corr 2 1 13 1 3 3 0 15454 11805,
     .split 4, .ext .corr 2 2 13 1 3 3 0 15454 11052, .ext .corr 2 2 13 1 3 3 0 15454 10566,
     .ext .unit 2 1 13 1 3 3 0 15454 11324, .clamp, .split 1, .ext .unit 2 1 13 1 3 3 0 15454 12242,
     .ext .unit 2 2 13 1 3 3 0 15454 11171, .split 3, .split 5, .split 1, .split 4,
     .ext .corr 3 1 13 1 3 3 0 13395 13612, .ext .corr 3 1 13 1 3 3 0 15454 13110, .split 4,
     .split 2, .ext .corr 3 2 5 1 3 3 0 13279 12501, .ext .corr 3 2 13 1 3 3 0 13677 12530,
     .split 2, .ext .unit 3 2 13 1 2 3 0 13520 11976, .ext .unit 3 2 13 1 3 3 0 13677 11974,
     .ext .unit 3 1 13 1 3 3 0 13395 12830, .clamp, .ext .unit 3 1 13 1 3 3 0 13395 13494,
     .ext .unit 3 1 13 1 3 3 0 15454 12361]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 86248624,
   2500250, 3750374, 3750374, 5000500, (-374324), 1532796⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.clamp, .split 3, .split 2, .clamp, .ext .unit 3 1 13 1 2 3 0 15140 10799, .split 4,
     .splitAt 5 642392, .split 0, .split 1, .split 5, .split 5, .split 0,
     .ext .det 0 1 13 1 3 10 0 15738 10680, .ext .det 2 1 13 1 3 10 0 13007 11301,
     .ext .corr 2 1 13 1 3 10 0 15738 10978, .ext .corr 2 1 13 1 3 10 0 15738 10978, .split 4,
     .split 3, .split 5, .split 0, .ext .det 0 2 13 1 3 10 0 13326 9713,
     .ext .det 2 2 13 1 3 10 0 13288 10265, .ext .corr 2 2 13 1 3 10 0 13288 9978, .clamp,
     .ext .corr 2 2 13 1 3 3 0 15454 10225, .clamp, .ext .corr 2 2 13 1 2 10 0 15425 9742, .split 1,
     .split 5, .split 3, .split 4, .int .det 3 1 13 1 3 10 0 13538 12453, .clamp,
     .ext .corr 3 1 13 1 2 10 0 13381 12097, .clamp, .ext .corr 3 1 13 1 3 10 0 13538 12673,
     .split 0, .ext .corr 3 1 13 1 3 10 0 13538 12040, .ext .corr 3 1 13 1 3 10 0 13538 12940,
     .split 2, .split 2, .clamp, .ext .unit 3 2 13 1 2 3 0 13520 11288,
     .ext .unit 3 2 13 1 3 10 0 0 11277, .ext .unit 3 2 13 1 3 10 0 0 11259,
     .ext .unit 3 1 13 1 2 3 0 15140 11108, .clamp, .ext .unit 3 1 13 1 2 10 0 13381 10314, .clamp,
     .ext .unit 3 1 13 1 2 3 0 15140 11469]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨95710000, 96425000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-374324), 667230⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.split 4, .clamp, .split 5, .split 2, .split 3, .split 0,
     .int .det 0 1 13 1 3 10 6522 6522 11584, .int .det 2 1 13 1 3 10 6504 6504 12238, .clamp,
     .int .det 2 1 13 1 10 10 6575 6575 12104, .split 3, .split 0,
     .int .det 0 1 13 2 10 10 5176 5176 11595, .ext .det 2 1 13 2 10 10 0 0 12258, .clamp,
     .int .det 2 1 13 1 10 10 6575 6575 12134, .split 5, .split 4, .clamp,
     .int .det 2 1 13 2 10 10 0 13216 12013, .split 2, .split 0,
     .ext .det 0 1 13 1 3 3 0 12903 11615, .ext .det 2 1 13 1 3 3 0 12865 12288, .split 0,
     .ext .det 0 1 6 2 10 10 0 13254 11628, .ext .det 2 1 6 2 10 10 0 0 12312, .split 3, .split 2,
     .ext .corr 2 1 13 2 3 3 0 12932 11898, .ext .corr 2 1 13 2 3 10 0 13074 11913, .clamp,
     .ext .corr 2 1 13 1 3 3 0 15454 12118, .split 5, .split 3, .split 2, .split 5,
     .ext .det 2 1 13 1 3 10 13007 0 11555, .split 3, .split 0,
     .int .det 0 1 13 1 3 10 6522 6522 11105, .ext .det 2 1 13 1 3 10 6504 6504 11738, .split 4,
     .int .det 2 1 13 1 3 10 6504 6504 11853, .ext .det 2 1 13 1 3 10 6504 6504 11570, .split 0,
     .split 2, .split 3, .ext .det 0 1 13 1 3 10 6522 6522 11089,
     .ext .det 0 1 13 1 10 10 6594 6594 11387, .ext .det 0 1 13 1 10 10 0 0 11225,
     .ext .det 2 1 13 1 10 10 0 0 11892, .split 2, .split 3, .split 4,
     .int .det 2 1 13 1 10 10 6575 6575 12229, .split 0, .ext .det 0 1 13 1 3 10 6522 6522 11585,
     .ext .det 2 1 13 1 3 10 6504 6504 12323, .clamp, .ext .det 2 1 13 1 3 3 0 12865 12385,
     .split 0, .split 3, .split 2, .ext .det 0 1 13 1 10 10 6594 6594 11749,
     .ext .det 0 1 13 1 10 10 0 0 11761, .clamp, .ext .det 0 1 13 1 10 10 6594 6594 12041,
     .ext .det 2 1 13 1 10 10 0 0 12773, .split 3, .split 5, .split 2, .split 5, .split 0,
     .ext .det 0 1 13 1 3 10 0 13045 11241, .ext .det 2 1 13 1 3 10 0 13007 11896, .split 0,
     .ext .det 0 1 13 1 3 10 0 13045 11241, .ext .det 2 1 13 1 3 10 0 13007 11896, .split 0,
     .split 5, .ext .det 0 1 13 1 3 10 0 13045 11228, .ext .det 0 1 13 1 3 10 0 13045 11228,
     .ext .corr 2 1 13 1 3 10 0 0 11892, .split 2, .split 0, .ext .corr 0 1 13 1 3 10 0 15738 11241,
     .ext .corr 2 1 13 1 3 10 0 13007 11896, .split 0, .split 3,
     .ext .corr 0 1 13 2 3 10 0 13112 11084, .ext .corr 0 1 13 1 3 10 0 13045 11387, .split 1,
     .ext .corr 2 1 13 1 3 10 0 13007 12145, .ext .corr 2 1 13 1 3 10 0 0 11634, .split 5, .split 2,
     .split 3, .split 5, .ext .det 2 1 13 1 3 3 0 12865 12087,
     .ext .corr 2 1 13 1 3 3 0 12865 12087, .clamp, .ext .corr 2 1 13 1 3 3 0 15454 12385, .split 0,
     .split 3, .split 2, .ext .corr 0 1 13 1 10 10 0 13187 11749,
     .ext .corr 0 1 13 1 10 10 0 0 11761, .clamp, .ext .corr 0 1 13 1 10 10 0 13187 12041, .split 1,
     .ext .corr 2 1 13 1 10 10 0 0 13051, .ext .corr 2 1 13 1 10 10 0 0 12491, .split 3, .split 5,
     .split 2, .ext .corr 2 1 13 1 3 3 0 12865 12087, .ext .corr 2 1 13 1 3 10 0 13007 12119,
     .ext .corr 2 1 13 1 3 3 0 15454 12102, .clamp, .split 0, .ext .corr 0 1 13 1 3 3 0 15454 12017,
     .ext .corr 2 1 13 1 3 3 0 15454 12849]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-374324), 667230⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.split 2, .split 4, .clamp, .split 0, .split 5, .int .det 0 2 13 1 10 10 0 0 10770, .split 1,
     .split 5, .int .det 0 2 13 1 3 3 0 13184 11016, .ext .corr 0 2 13 1 3 3 0 13184 11016,
     .ext .corr 0 2 13 1 3 3 0 0 10519, .ext .corr 2 2 13 1 3 3 0 0 11393, .split 0, .split 1,
     .split 5, .split 3, .ext .det 0 2 13 1 3 10 0 0 10506, .ext .det 0 2 13 1 10 10 0 0 11138,
     .split 3, .split 5, .split 3, .ext .det 0 2 13 1 3 10 0 13326 10381,
     .ext .det 0 2 6 1 3 10 0 13326 10642, .ext .corr 0 2 13 1 3 10 0 13326 10506, .split 5,
     .split 3, .ext .corr 0 2 13 1 3 3 0 13184 10957, .clamp, .ext .corr 0 2 13 1 3 3 0 0 11177,
     .split 2, .ext .corr 0 2 13 1 3 3 0 13184 11132, .ext .corr 0 2 13 1 3 3 0 13184 11143,
     .split 3, .ext .corr 0 2 13 1 3 10 0 0 9988, .split 2, .clamp,
     .ext .corr 0 2 13 1 3 3 0 0 10580, .ext .corr 0 2 13 1 3 3 0 0 10585, .split 1, .split 3,
     .ext .corr 2 2 13 1 3 10 0 0 11118, .split 5, .ext .det 2 2 13 1 10 10 0 0 11868,
     .ext .corr 2 2 13 1 3 3 0 0 11868, .ext .corr 2 2 13 1 3 10 0 0 10889, .split 3, .split 4,
     .ext .corr 2 2 13 2 10 10 0 0 11082, .ext .corr 2 2 13 1 3 10 0 0 10513, .clamp,
     .ext .unit 2 2 13 1 10 10 0 0 11228]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-374324), 667230⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 1, .split 2, .split 0, .split 3, .split 5, .ext .det 3 1 13 1 3 10 0 0 12962, .split 1,
     .split 5, .split 4, .ext .det 3 1 13 1 3 3 0 0 13471, .ext .corr 3 1 13 1 3 10 0 11337 12944,
     .split 4, .ext .corr 3 1 13 1 3 3 0 13395 13471, .ext .corr 3 1 13 1 3 10 0 13538 12944,
     .split 4, .ext .corr 3 1 13 1 3 3 0 0 12951, .ext .corr 3 1 13 1 3 10 0 0 12407, .clamp,
     .split 1, .split 5, .ext .det 3 1 13 1 10 10 0 0 13964, .split 5, .split 2,
     .ext .corr 3 1 13 1 3 3 0 0 13942, .ext .corr 3 1 13 1 3 3 0 0 13987,
     .ext .corr 3 1 13 1 3 3 0 13395 13964, .ext .corr 3 1 13 1 3 3 0 0 13373, .split 3,
     .ext .corr 3 1 13 1 3 10 0 0 13934, .ext .unit 3 1 13 1 3 3 0 0 14878, .split 4, .clamp,
     .ext .corr 3 1 13 2 10 10 0 0 13736, .split 3, .ext .corr 3 1 13 1 3 10 0 0 13146,
     .ext .unit 3 1 13 1 10 10 0 0 14346, .split 2, .ext .unit 3 2 13 1 3 3 0 0 12736,
     .ext .unit 3 2 13 1 10 10 0 0 12789]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, 667230, 1708784⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.split 5, .split 0, .split 3, .split 1, .split 5, .split 4, .split 3,
     .ext .corr 2 1 13 2 3 3 0 15587 11905, .clamp, .ext .corr 2 1 13 2 3 3 0 12932 12118, .split 5,
     .ext .corr 2 1 13 1 3 10 0 15738 11551, .ext .corr 2 1 13 1 3 10 0 15738 11551,
     .ext .unit 2 1 13 2 3 3 0 15587 11822, .split 5, .split 4, .split 3, .split 2,
     .ext .corr 2 2 13 2 3 3 0 13213 10932, .ext .corr 2 2 13 2 3 3 0 0 10936, .clamp,
     .ext .corr 2 2 13 2 3 3 0 15587 11105, .split 2, .ext .unit 2 2 13 1 3 3 0 15454 10537,
     .split 2, .ext .unit 2 2 13 2 3 10 0 13355 10519, .ext .unit 2 2 13 2 3 10 0 0 10507,
     .ext .unit 2 2 13 2 3 3 0 15587 10817, .clamp, .split 1, .ext .unit 2 1 13 1 3 3 0 15454 12326,
     .ext .unit 2 2 13 1 3 3 0 15454 11215, .split 1, .split 3, .split 3, .split 4, .split 5,
     .ext .corr 3 1 13 2 3 3 0 13462 13481, .ext .unit 3 1 13 2 3 3 0 13462 13481,
     .ext .unit 3 1 13 2 3 10 0 13605 12921, .clamp, .ext .unit 3 1 13 2 3 3 0 13462 13537, .clamp,
     .ext .unit 3 1 13 1 3 3 0 13395 14289, .ext .unit 3 2 13 2 3 3 0 0 12761,
     .ext .unit 3 1 13 2 3 3 0 15587 12436]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨95710000, 96425000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 3750374, 4375436, (-374324), 540550⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.split 3, .split 5, .split 5, .ext .det 2 1 13 1 3 10 13007 0 10905, .split 2, .split 4,
     .split 0, .ext .det 0 1 6 1 3 10 6522 6522 10796, .ext .det 2 1 6 1 3 10 6504 6504 11430,
     .ext .det 2 1 13 1 3 10 6504 6504 10752, .split 0, .split 2,
     .ext .det 0 1 13 1 3 10 6522 6522 10588, .ext .det 0 1 13 1 3 10 0 0 10557,
     .ext .det 2 1 13 1 3 10 0 0 11206, .split 5, .split 2, .split 5, .split 0,
     .ext .det 0 1 13 1 3 10 0 13045 10630, .ext .det 2 1 13 1 3 10 0 13007 11257, .split 0,
     .ext .corr 0 1 13 1 3 10 0 13045 10630, .ext .corr 2 1 13 1 3 10 0 13007 11257, .split 0,
     .split 2, .split 3, .ext .det 0 1 13 1 3 10 0 13045 10454,
     .ext .corr 0 1 13 1 3 10 0 13045 10735, .ext .corr 0 1 13 1 3 10 0 0 10557,
     .ext .corr 2 1 13 1 3 10 0 0 11206, .split 2, .split 3, .ext .corr 2 1 13 1 3 10 0 15738 10793,
     .ext .corr 2 1 13 1 3 10 0 15738 11083, .split 0, .split 4,
     .ext .corr 0 1 13 1 3 10 0 13045 10751, .ext .corr 0 1 13 1 3 10 0 13045 10384, .split 1,
     .ext .corr 2 1 13 1 3 10 0 13007 11471, .ext .corr 2 1 13 1 3 10 0 0 10936, .split 5, .split 2,
     .clamp, .split 3, .ext .det 2 1 13 1 3 10 0 13007 11434, .clamp, .empty, .split 0, .split 2,
     .split 3, .ext .det 0 1 13 1 3 10 6522 6522 11075, .clamp,
     .ext .corr 0 1 13 1 3 10 6522 6522 11490, .ext .corr 0 1 13 1 10 10 0 0 11266,
     .ext .corr 2 1 13 1 10 10 0 0 12036, .split 5, .split 2, .split 3, .split 4,
     .ext .corr 2 1 13 1 3 10 0 15738 11611, .clamp, .empty, .clamp, .empty, .split 0, .split 1,
     .split 2, .split 3, .ext .corr 0 1 13 1 3 10 0 13045 11339,
     .ext .corr 0 1 14 1 3 10 0 13792 11766, .split 0, .ext .corr 0 1 14 1 3 10 0 0 11363,
     .ext .corr 0 1 14 1 3 10 0 0 11723, .split 2, .ext .corr 0 1 13 1 3 10 0 0 10997,
     .ext .corr 0 1 14 1 3 10 0 0 10988, .split 1, .ext .corr 2 1 14 1 3 10 0 0 12326,
     .ext .corr 2 1 14 1 3 10 0 0 11740, .split 2, .split 3, .ext .corr 2 1 13 1 3 10 0 15738 11434,
     .clamp, .split 0, .ext .corr 0 1 13 1 3 10 0 15738 11486,
     .ext .corr 2 1 13 1 3 10 0 13007 12278, .split 3, .split 4, .split 0,
     .ext .corr 0 1 13 1 3 10 0 13045 11255, .ext .corr 2 1 13 1 3 10 0 0 11991, .split 0,
     .ext .corr 0 1 14 1 3 10 0 13792 10872, .ext .corr 2 1 14 1 3 10 0 0 11588, .split 4, .split 0,
     .ext .corr 0 1 14 1 3 10 0 13792 11685, .ext .corr 2 1 14 1 3 10 0 0 12509,
     .ext .unit 2 1 14 1 3 10 0 13754 11668]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨95710000, 96425000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 4375436, 5000500, (-374324), 540550⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .split 4, .split 5, .split 5,
     .ext .det 2 1 13 1 3 10 0 13007 10364, .ext .corr 2 1 13 1 3 10 0 13007 10364,
     .ext .corr 2 1 13 1 3 10 0 15738 10364, .clamp, .ext .corr 2 1 13 1 3 10 0 15738 9932, .clamp,
     .empty, .split 3, .split 0, .split 1, .split 5, .split 2,
     .ext .det 0 1 13 1 3 10 6522 6522 10049, .ext .det 0 1 13 1 3 5 0 0 9988, .split 5, .split 2,
     .ext .corr 0 1 13 1 3 10 0 13045 10049, .ext .corr 0 1 14 1 3 10 0 0 9988, .split 4,
     .ext .corr 0 1 14 1 3 10 0 13792 10237, .ext .corr 0 1 14 1 3 10 0 13792 9789, .split 2,
     .clamp, .split 1, .ext .corr 0 1 13 1 3 10 0 0 9648, .ext .corr 0 1 13 1 3 10 0 0 9373,
     .ext .corr 0 1 14 1 3 10 0 0 9445, .split 1, .split 2, .clamp,
     .ext .corr 2 1 13 1 3 10 0 0 10659, .ext .corr 2 1 14 1 3 10 0 0 10601,
     .ext .unit 2 1 13 1 3 10 0 0 10059, .clamp, .split 4, .split 2, .clamp,
     .ext .unit 2 1 14 1 3 10 0 13754 10996, .split 3, .split 5, .ext .corr 2 1 14 1 3 10 0 0 10756,
     .ext .unit 2 1 14 1 3 10 0 13754 10756, .ext .unit 2 1 14 1 3 10 0 0 11201, .clamp,
     .ext .unit 2 1 14 1 3 10 0 13754 10481]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, (-374324), 540550⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.split 2, .split 0, .split 1, .split 4, .split 3, .split 2, .splitAt 5 114010,
     .ext .det 0 2 13 1 3 4 0 0 9874, .split 5, .ext .corr 0 2 13 1 3 10 0 13326 9874,
     .ext .corr 0 2 13 1 3 10 0 13326 9874, .ext .corr 0 2 13 1 3 10 0 0 9842, .clamp, .split 2,
     .clamp, .ext .corr 0 2 13 1 3 10 0 13326 10458, .ext .corr 0 2 13 1 3 10 0 0 10444, .clamp,
     .split 3, .split 2, .clamp, .ext .corr 0 2 13 1 3 10 0 13326 9076,
     .ext .corr 0 2 13 1 3 10 0 0 9013, .clamp, .empty, .split 4, .split 3,
     .ext .corr 0 2 13 1 3 10 0 0 9311, .ext .unit 0 2 13 1 3 10 0 0 9865,
     .ext .unit 0 2 13 1 3 10 0 0 8680, .split 4, .split 3, .ext .corr 2 2 13 1 3 10 0 0 10155,
     .ext .unit 2 2 13 1 3 10 0 0 10836, .ext .unit 2 2 13 1 3 10 0 0 9563, .split 4, .split 3,
     .ext .corr 2 2 13 1 3 10 0 0 9787, .ext .unit 2 2 13 1 3 10 0 0 10453,
     .ext .unit 2 2 14 1 3 10 0 0 9136]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, 540550, 1455426⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.split 5, .split 1, .split 4, .split 3, .split 4, .split 5, .split 0,
     .ext .corr 0 1 13 1 3 10 0 15738 10774, .ext .corr 2 1 13 1 3 10 0 15738 11412,
     .ext .unit 2 1 13 1 3 10 0 13007 11080, .ext .unit 2 1 13 1 3 10 0 15738 10719, .split 2,
     .ext .unit 2 1 14 1 3 3 0 16947 11638, .split 0, .ext .unit 0 1 14 1 3 10 0 13792 11269,
     .ext .unit 2 1 14 1 3 10 0 13754 12036, .split 3, .split 2,
     .ext .unit 2 1 14 1 2 10 0 13597 10154, .ext .unit 2 1 14 1 3 10 0 13754 10038,
     .ext .unit 2 1 14 1 3 10 0 13754 10776, .split 2, .split 4, .split 3,
     .ext .unit 2 2 13 1 3 10 0 15738 9860, .ext .unit 2 2 14 1 3 3 0 13893 10484,
     .ext .unit 2 2 14 1 3 10 0 14035 9265, .split 4, .split 3, .ext .unit 2 2 14 1 3 10 0 0 9787,
     .ext .unit 2 2 14 1 3 10 0 0 10453, .ext .unit 2 2 14 1 3 10 0 0 9136,
     .ext .unit 2 1 14 1 3 10 0 17232 10279]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, (-374324), 1471260⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.split 1, .split 2, .split 0, .splitAt 5 484182, .split 1, .split 3, .split 2, .clamp,
     .split 4, .split 3, .ext .corr 3 1 13 1 3 10 0 0 12108, .clamp,
     .ext .corr 3 1 13 1 3 10 0 0 12492, .clamp, .ext .corr 3 1 13 1 3 10 0 0 11484,
     .ext .corr 3 1 13 1 3 10 0 0 11878, .split 2, .clamp, .split 4,
     .ext .corr 3 1 13 1 3 10 0 13538 13241, .clamp, .empty, .ext .unit 3 1 13 1 3 10 0 0 12831,
     .split 3, .ext .corr 3 1 13 1 3 10 0 0 11317, .ext .unit 3 1 13 1 3 10 0 0 12197, .split 4,
     .split 3, .ext .unit 3 1 13 1 3 10 0 13538 12004, .ext .unit 3 1 14 1 3 3 0 14142 12944,
     .ext .unit 3 1 14 1 3 10 0 14285 11558, .split 4, .ext .unit 3 1 13 1 3 10 0 0 13438,
     .ext .unit 3 1 14 1 3 10 0 0 12512, .split 3, .ext .unit 3 1 13 1 3 10 0 0 11961,
     .ext .unit 3 1 14 1 3 10 0 0 13053, .ext .unit 3 2 13 1 3 10 0 0 11136]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   3750374, 5000500, 2500250, 5000500, (-374324), 1751485⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 4, .split 2, .clamp,
     .ext .unit 3 1 14 1 3 3 0 14142 13093, .split 0, .split 1, .split 4, .clamp, .split 2, .clamp,
     .ext .unit 2 1 14 1 3 3 0 13612 12640, .split 2, .split 2, .clamp,
     .ext .unit 2 1 14 1 10 10 0 13896 12667, .ext .unit 2 1 14 1 10 10 0 0 12678,
     .ext .unit 2 1 14 1 10 10 0 0 12696, .clamp, .ext .unit 2 1 14 1 3 10 0 13754 12569,
     .ext .unit 2 2 14 1 10 10 0 0 11465, .ext .unit 3 1 14 1 10 10 0 0 14615, .clamp,
     .ext .unit 3 1 14 1 3 3 0 14142 12963]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨95710000, 97140000, 95710000, 96425000, 84998500, 86248624,
   2500250, 3750374, 2500250, 5000500, (-1250124), 1534261⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.split 0, .split 4, .split 5, .split 2, .clamp, .split 3, .split 5,
     .ext .det 2 2 5 1 3 3 12748 0 9758, .split 4, .split 3, .int .det 2 2 5 1 3 3 6374 6374 9892,
     .clamp, .ext .det 2 2 5 1 3 3 6374 6374 10000, .clamp, .split 0,
     .int .det 0 2 5 1 3 3 0 12786 9232, .ext .det 2 2 5 1 3 3 0 0 9758, .clamp, .empty, .split 3,
     .split 2, .clamp, .ext .det 2 2 5 1 3 3 0 0 9748, .ext .corr 2 2 5 1 3 10 0 0 9740, .clamp,
     .ext .corr 2 2 13 1 3 3 0 0 10000, .split 5, .split 4, .clamp, .split 5, .split 5, .split 2,
     .ext .det 2 2 5 1 3 3 0 14657 10000, .ext .det 2 2 13 1 3 3 0 0 10000, .split 0,
     .ext .corr 0 2 5 1 3 3 0 14657 9735, .ext .corr 2 2 5 1 3 3 0 12748 10288, .split 5, .split 2,
     .ext .corr 2 2 5 1 3 3 0 12748 10000, .ext .corr 2 2 13 1 3 3 0 13146 10000,
     .ext .corr 2 2 13 1 3 3 0 13146 10000, .splitAt 5 480734, .split 3, .split 2, .split 4,
     .split 3, .int .corr 2 2 5 1 3 3 0 12748 9521, .clamp, .ext .corr 2 2 13 1 3 3 0 13146 9739,
     .clamp, .ext .corr 2 2 13 1 3 3 0 13146 9334, .split 1, .split 0,
     .ext .corr 0 0 13 1 3 3 0 0 9478, .ext .corr 2 0 13 1 3 3 0 0 10024,
     .ext .corr 2 2 13 1 3 3 0 0 9158, .split 2, .clamp, .empty, .split 4, .clamp,
     .ext .corr 2 2 13 1 3 3 0 0 10000, .clamp, .ext .corr 2 2 13 1 3 3 0 13146 9831, .split 3,
     .split 5, .split 3, .ext .corr 2 2 13 1 3 3 0 13146 9364, .ext .corr 2 2 13 1 3 3 0 15454 9584,
     .ext .unit 2 2 13 1 3 3 0 15454 9469, .ext .unit 2 2 13 1 3 3 0 15454 10000,
     .ext .unit 2 2 13 1 3 3 0 15454 10000, .clamp, .split 2, .clamp,
     .ext .unit 2 2 13 1 2 3 0 12989 8641, .split 4, .split 2, .clamp, .split 2, .clamp,
     .ext .unit 2 2 13 1 2 3 0 15140 9006, .split 3, .split 3, .ext .unit 2 2 13 1 2 3 0 0 8662,
     .ext .unit 2 2 13 1 2 3 0 0 8871, .ext .unit 2 2 13 1 3 3 0 0 9264,
     .ext .unit 2 2 13 1 3 3 0 0 8965, .clamp, .ext .unit 2 2 13 1 2 10 0 13132 8061, .split 2,
     .clamp, .split 4, .split 3, .split 5, .ext .corr 3 2 5 1 3 3 0 0 11046, .split 0, .split 1,
     .split 2, .split 4, .split 5, .ext .corr 3 0 5 1 3 3 0 0 11232,
     .ext .unit 3 0 13 1 2 2 0 13401 11232, .ext .unit 3 0 13 1 2 3 0 0 10697,
     .ext .unit 3 0 13 1 3 3 0 0 10981, .ext .unit 3 2 13 1 3 3 0 0 10367,
     .ext .unit 3 2 13 1 3 3 0 0 11454, .clamp, .ext .unit 3 2 13 1 3 3 0 0 11496, .clamp,
     .ext .unit 3 2 13 1 2 3 0 0 9878, .ext .unit 3 2 13 1 3 3 0 0 10705]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨95710000, 97140000, 96425000, 97140000, 84998500, 86248624,
   2500250, 3750374, 2500250, 5000500, (-1250124), 1534261⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 0, .split 2, .clamp, .split 4, .split 3, .split 5, .ext .corr 2 3 5 1 3 3 0 0 8568,
     .split 1, .split 0, .split 4, .split 5, .split 2, .ext .corr 0 3 5 1 3 3 0 0 8903,
     .ext .corr 0 3 5 1 3 3 0 0 8898, .ext .unit 0 3 13 1 3 3 0 13715 8900,
     .ext .unit 0 3 13 1 2 3 0 0 8351, .ext .unit 2 3 13 1 3 3 0 0 9135,
     .ext .unit 2 3 13 1 3 3 0 0 8244, .clamp, .ext .unit 2 3 13 1 3 3 0 0 8699, .clamp,
     .ext .unit 2 3 13 1 2 3 0 0 7216, .ext .unit 2 3 13 1 3 3 0 0 8037,
     .ext .unit 3 3 13 1 3 3 0 0 9219]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 84998500, 86248624,
   3750374, 5000500, 2500250, 5000500, (-1250124), 1534861⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 86248624, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2500250), 1686184⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.split 3, .split 1, .split 0, .split 4, .split 4, .clamp, .ext .unit 2 2 13 1 10 10 0 0 10000,
     .ext .unit 2 2 6 1 10 10 0 0 9670, .ext .unit 2 2 13 1 3 10 0 0 8387,
     .ext .unit 3 2 13 1 4 10 0 0 10666, .ext .unit 3 3 13 1 4 10 0 0 8460, .clamp,
     .ext .unit 3 3 14 1 3 3 0 0 10000]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-2806789), (-284722)⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.split 0, .split 5, .split 4, .ext .unit 2 1 5 2 10 13 13451 0 10237,
     .ext .unit 2 1 5 1 10 13 13384 0 8814, .split 1, .split 4, .split 5, .split 3, .split 5,
     .ext .corr 2 1 5 2 10 13 13451 0 10504, .ext .corr 2 1 5 2 10 5 13053 0 10504, .split 5,
     .split 2, .ext .corr 2 1 5 1 10 5 12986 0 11027, .ext .corr 2 1 13 2 10 5 13451 0 10979,
     .split 2, .ext .corr 2 1 5 2 10 5 13053 0 11027, .ext .corr 2 1 13 2 10 5 0 0 10979, .split 3,
     .ext .det 2 1 5 2 3 5 0 0 10504, .split 2, .ext .det 2 1 13 2 10 5 0 0 11027,
     .ext .det 2 1 13 2 10 5 0 0 10979, .split 2, .split 5, .split 5,
     .ext .unit 2 1 13 1 3 13 13640 0 9399, .split 3, .ext .corr 2 1 5 2 3 13 13309 0 9246,
     .ext .corr 2 1 13 1 3 5 13242 0 9672, .split 3, .split 0, .ext .det 0 1 13 2 3 13 0 0 9028,
     .ext .corr 2 1 13 2 3 13 0 0 9479, .ext .det 2 1 13 1 3 5 0 0 9672, .split 4,
     .ext .unit 2 1 13 2 3 13 0 0 9647, .ext .unit 2 1 13 2 3 13 0 0 8751, .split 4, .split 3,
     .ext .unit 2 2 5 2 3 5 0 0 9611, .ext .unit 2 2 13 2 10 5 0 0 10058,
     .ext .unit 2 2 13 2 3 13 0 0 8282, .split 4, .ext .unit 3 1 5 2 10 5 0 0 11400,
     .ext .unit 3 1 13 1 3 13 0 0 9856]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-284722), 2236892⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.split 1, .split 4, .splitAt 5 968642, .split 3, .split 2, .split 5,
     .ext .det 2 1 5 3 3 5 0 0 10542, .split 5, .ext .det 2 1 13 3 3 5 0 0 10542,
     .ext .corr 2 1 13 3 3 5 0 13465 10542, .ext .corr 2 1 13 3 3 5 0 0 10464, .split 2, .split 5,
     .ext .det 2 1 13 2 3 10 0 0 11027, .split 0, .split 1, .split 4, .split 5,
     .ext .det 0 1 13 2 3 10 0 0 11214, .ext .corr 0 1 13 2 3 10 0 13112 11214, .split 5,
     .ext .corr 0 1 13 2 3 10 0 0 10702, .split 3, .ext .corr 0 1 13 2 3 10 0 0 10539,
     .ext .corr 0 1 13 2 3 10 0 13112 10904, .split 3, .ext .corr 0 1 13 2 3 10 0 0 10375,
     .ext .corr 0 1 13 2 3 10 0 0 10730, .split 1, .ext .corr 2 1 13 2 3 10 0 0 11548,
     .ext .corr 2 1 13 2 3 10 0 0 11085, .split 4, .ext .corr 2 1 13 3 10 10 0 0 11247,
     .ext .corr 2 1 13 2 3 5 0 0 10675, .split 5, .split 3, .split 5, .split 2,
     .ext .corr 2 1 13 3 3 10 0 13231 10542, .ext .corr 2 1 13 3 3 5 0 0 10464,
     .ext .unit 2 1 13 3 3 10 0 13231 10504, .split 5, .split 2, .split 4, .split 0,
     .ext .corr 0 1 13 3 3 10 0 13268 11000, .ext .corr 2 1 13 3 3 10 0 13231 11573, .split 3,
     .ext .corr 2 1 13 2 3 10 0 13074 10575, .ext .unit 2 1 13 2 3 10 0 13074 10957, .split 2,
     .split 3, .ext .unit 2 1 13 3 3 10 0 0 10809, .ext .unit 2 1 13 3 3 10 0 0 11220,
     .ext .unit 2 1 13 3 3 10 0 0 10966, .ext .unit 2 1 13 3 3 10 0 13231 11004,
     .ext .unit 2 1 13 3 3 10 0 13231 10683, .split 2, .clamp, .split 3, .split 0, .split 5,
     .split 4, .ext .corr 0 1 13 2 3 5 0 0 9403, .ext .corr 0 1 13 2 2 5 0 0 8606, .split 4,
     .ext .unit 0 1 13 3 2 5 0 13346 9403, .ext .unit 0 1 13 2 2 5 0 13190 8606,
     .ext .unit 2 1 13 2 2 5 0 0 9479, .split 0, .split 1, .splitAt 5 724796, .split 5,
     .ext .det 0 1 13 1 3 5 0 0 9667, .split 4, .split 3, .ext .corr 0 1 13 2 3 5 0 0 9899,
     .ext .corr 0 1 13 2 3 10 0 0 10242, .split 2, .split 3, .ext .corr 0 1 13 2 2 5 0 0 9141,
     .ext .corr 0 1 14 1 3 5 0 0 9453, .ext .corr 0 1 14 2 3 5 0 0 9191, .split 5, .split 4,
     .splitAt 5 977154, .split 3, .ext .corr 0 1 13 2 3 5 0 13346 9899,
     .ext .corr 0 1 14 2 3 10 0 13859 10242, .ext .unit 0 1 14 2 3 10 0 13859 10052,
     .ext .unit 0 1 14 2 2 5 0 13937 9236, .ext .unit 0 1 14 2 2 10 0 13702 9667, .split 4,
     .ext .unit 0 1 13 2 3 5 0 0 9578, .ext .unit 0 1 14 2 3 5 0 0 8726, .split 4,
     .ext .unit 2 1 13 2 3 5 0 0 10344, .ext .unit 2 1 14 2 3 5 0 0 9479, .split 3,
     .ext .unit 2 1 13 3 2 5 0 0 9066, .clamp, .split 4, .ext .unit 2 1 14 2 3 5 0 0 9947,
     .ext .unit 2 1 14 2 3 5 0 0 9022, .split 4, .split 3, .ext .unit 2 2 13 3 3 5 0 0 9611,
     .splitAt 5 852040, .ext .corr 2 2 13 2 10 10 0 0 10058, .ext .unit 2 2 13 3 3 10 0 0 10058,
     .ext .unit 2 2 13 2 3 5 0 0 8282]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-284722), 2236892⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.split 4, .split 1, .ext .unit 3 1 13 3 3 10 0 0 11895, .ext .unit 3 2 13 3 3 10 0 0 10883,
     .ext .unit 3 1 13 2 3 5 0 0 9856]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 2500250, 5000500, (-2830936), 2349892⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.clamp, .split 2, .split 4, .ext .unit 3 1 13 3 4 5 0 0 10654,
     .ext .unit 3 1 13 2 3 13 0 0 8982, .ext .unit 3 1 13 3 4 13 0 0 9760]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3750374, 2500250, 3125312, (-378908), 799146⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.clamp, .split 5, .split 2, .split 0, .split 1, .split 3, .split 4,
     .ext .det 1 1 13 2 10 10 0 0 10000, .ext .det 1 1 13 2 10 5 0 0 9760, .clamp,
     .ext .det 1 1 13 2 10 10 0 0 10000, .ext .det 1 1 13 2 10 10 0 0 9598,
     .ext .det 1 1 13 2 10 10 0 0 10211, .ext .det 1 1 13 2 5 5 0 0 10000, .split 0, .split 5,
     .split 1, .split 4, .clamp, .split 2, .ext .det 1 1 13 2 10 10 0 12935 10000,
     .ext .det 1 1 14 3 10 10 0 0 10000, .split 2, .split 5, .split 0,
     .ext .det 1 1 14 2 10 10 0 13682 9778, .ext .det 1 1 14 2 10 10 0 0 9974,
     .ext .det 1 1 14 2 10 10 0 13682 9875, .split 3, .ext .det 1 1 14 2 10 10 0 0 9749,
     .ext .det 1 1 14 2 10 10 0 0 10000, .split 2, .ext .det 1 1 14 2 10 10 0 0 9598,
     .ext .det 1 1 14 2 10 10 0 0 9595, .split 4, .clamp, .split 5,
     .ext .det 1 1 14 3 10 10 0 13839 9805, .ext .corr 1 1 14 3 10 10 0 13839 9805, .split 3,
     .split 5, .ext .det 1 1 14 2 10 10 0 13682 9556, .ext .corr 1 1 14 3 10 10 0 13839 9556,
     .split 5, .split 1, .ext .corr 1 1 14 2 10 10 0 13682 10000,
     .ext .corr 1 1 14 2 10 10 0 13682 9585, .ext .corr 1 1 14 2 10 10 0 13682 9795, .split 1,
     .split 2, .split 4, .clamp, .ext .corr 1 1 13 3 10 10 0 0 10409, .split 5,
     .ext .det 1 1 14 2 10 10 0 0 10290, .split 3, .ext .corr 1 1 14 2 10 10 0 0 10162,
     .ext .corr 1 1 14 2 10 10 0 0 10430, .split 0, .ext .corr 1 1 14 3 10 10 0 0 10312,
     .ext .corr 1 1 14 3 10 10 0 0 10537, .ext .corr 1 1 14 2 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3750374, 3125312, 3750374, (-378908), 210118⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.split 3, .split 1, .split 0, .split 2, .split 1, .split 0, .split 4, .split 3,
     .ext .det 1 1 13 2 10 5 0 0 9493, .split 5, .ext .det 1 1 14 2 10 5 0 0 9723,
     .ext .det 1 1 14 2 10 10 0 0 9723, .split 3, .ext .det 1 1 14 2 10 5 0 0 9187,
     .ext .det 1 1 14 2 10 5 0 0 9410, .split 3, .ext .det 1 1 14 2 10 5 0 0 9532,
     .ext .det 1 1 14 2 10 5 0 0 9771, .split 3, .ext .det 1 1 14 2 10 5 0 0 9234,
     .ext .det 1 1 14 2 10 5 0 0 9460, .split 1, .ext .det 1 1 14 2 10 5 0 0 9523,
     .ext .det 1 1 14 2 10 5 0 0 9315, .ext .det 1 1 14 2 10 5 0 0 9838, .split 0,
     .ext .det 1 1 14 2 10 5 0 0 9011, .ext .det 1 1 14 2 10 5 0 0 9399, .split 0, .split 1,
     .split 2, .split 4, .clamp, .split 2, .ext .det 1 1 14 2 10 10 0 0 10000,
     .ext .det 1 1 14 2 10 10 0 0 10000, .split 5, .ext .det 1 1 14 2 10 5 0 0 9829, .split 1,
     .split 0, .split 3, .ext .det 1 1 14 2 10 10 0 0 9678, .split 2,
     .ext .det 1 1 14 2 10 10 0 0 10000, .ext .det 1 1 14 2 10 10 0 0 10000,
     .ext .det 1 1 7 2 10 10 0 0 10053, .ext .det 1 1 7 2 10 10 0 0 9716, .split 3,
     .ext .det 1 1 14 2 10 5 0 0 9834, .clamp, .ext .corr 1 1 14 2 5 5 0 0 10000, .split 2,
     .ext .corr 1 1 14 2 10 10 0 0 9548, .ext .corr 1 1 7 2 5 5 0 0 9541, .split 2, .split 1,
     .ext .corr 1 1 14 2 10 10 0 0 10474, .ext .corr 1 1 14 2 10 10 0 0 10000,
     .ext .corr 1 1 7 2 5 5 0 0 10243]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3125312, 3125312, 3750374, 210118, 799146⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.split 1, .split 0, .split 5, .split 2, .split 4, .split 5, .split 1,
     .ext .det 1 1 14 2 10 10 0 13682 9699, .ext .det 1 1 14 2 10 10 0 0 9496, .split 0,
     .ext .det 1 1 14 2 10 10 0 13682 9503, .ext .det 1 1 14 2 10 10 0 13682 9695, .split 5,
     .split 3, .ext .det 1 1 14 2 10 5 0 13916 9176, .ext .det 1 1 14 2 10 10 0 13682 9402,
     .split 3, .ext .det 1 1 14 2 10 5 0 13916 9176, .ext .corr 1 1 14 2 10 10 0 13682 9402,
     .split 4, .split 3, .ext .det 1 1 14 2 10 5 0 0 9463, .ext .det 1 1 14 2 10 10 0 0 9706,
     .split 3, .ext .det 1 1 14 2 10 5 0 0 9138, .split 0, .ext .corr 1 1 14 2 10 5 0 0 9276,
     .ext .corr 1 1 14 2 10 5 0 0 9472, .split 4, .split 3, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 9487, .ext .corr 1 1 14 2 10 10 0 13682 9463, .split 5,
     .ext .corr 1 1 14 2 10 10 0 13682 9713, .ext .corr 1 1 14 2 10 10 0 13682 9713, .split 3,
     .split 5, .ext .corr 1 1 14 2 10 5 0 13916 9157, .ext .corr 1 1 14 2 10 5 0 13916 9157,
     .split 5, .split 2, .ext .corr 1 1 14 2 10 10 0 13682 9402,
     .ext .corr 1 1 14 2 10 5 0 13916 9373, .ext .corr 1 1 14 2 10 10 0 13682 9387, .split 2,
     .split 5, .split 3, .ext .det 1 1 14 2 10 5 0 0 9727, .ext .corr 1 1 14 2 10 10 0 0 9984,
     .split 4, .split 3, .ext .corr 1 1 14 2 10 10 0 0 9881,
     .ext .corr 1 1 14 2 10 10 0 13682 10142, .split 3, .ext .corr 1 1 14 2 10 10 0 0 9563,
     .ext .corr 1 1 14 2 10 10 0 13682 9815, .split 3, .ext .corr 1 1 14 2 10 5 0 0 9699,
     .ext .corr 1 1 14 2 10 10 0 0 9967, .split 0, .split 2, .split 5, .split 3,
     .ext .det 1 1 14 2 10 5 0 0 8923, .ext .corr 1 1 14 2 10 10 0 0 9139, .split 4, .split 3,
     .ext .corr 1 1 14 2 10 10 0 0 9078, .ext .corr 1 1 14 2 10 10 0 13682 9298, .split 3,
     .ext .corr 1 1 14 2 10 10 0 0 8757, .ext .corr 1 1 14 2 10 10 0 13682 8969, .split 4,
     .ext .corr 1 1 14 2 10 10 0 0 9160, .ext .corr 1 1 14 2 10 5 0 0 8820, .split 2,
     .ext .corr 1 1 14 2 10 10 0 0 9412, .ext .corr 1 1 14 2 10 5 0 0 9385]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   3125312, 3750374, 3125312, 3750374, 210118, 799146⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.split 0, .split 1, .split 5, .split 4, .clamp, .split 2, .split 5,
     .ext .det 1 1 14 2 10 10 0 13682 10000, .ext .corr 1 1 14 2 10 10 0 13682 10000, .split 0,
     .ext .corr 1 1 14 2 10 10 0 0 9893, .ext .corr 1 1 14 2 10 10 0 0 10110, .split 2, .split 3,
     .split 5, .split 0, .ext .det 1 1 14 2 10 10 0 13682 9569, .ext .corr 1 1 14 2 10 10 0 0 9780,
     .ext .corr 1 1 14 2 10 10 0 13682 9673, .split 5, .split 0,
     .ext .corr 1 1 14 2 10 10 0 13682 9887, .ext .corr 1 1 14 2 10 10 0 0 10117,
     .ext .corr 1 1 14 2 10 10 0 13682 10000, .split 1, .split 0, .split 3,
     .ext .corr 1 1 14 2 10 10 0 0 9661, .split 2, .ext .corr 1 1 14 2 10 10 0 0 10000,
     .ext .corr 1 1 14 2 10 10 0 0 10000, .ext .corr 1 1 14 2 10 10 0 0 10047,
     .ext .corr 1 1 14 2 10 10 0 0 9705, .split 4, .clamp, .split 5, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 10000, .ext .corr 1 1 14 2 10 10 0 13682 10000,
     .ext .corr 1 1 14 2 10 10 0 13682 10000, .split 3, .split 5, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 9673, .ext .corr 1 1 14 2 10 10 0 13682 9656, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 9673, .ext .corr 1 1 14 2 10 10 0 13682 9656, .split 5,
     .split 3, .split 2, .ext .corr 1 1 14 2 10 10 0 13682 9912,
     .ext .corr 1 1 14 2 10 10 0 13682 9908, .clamp, .ext .corr 1 1 14 2 10 10 0 13682 10000,
     .split 3, .ext .corr 1 1 14 2 10 10 0 17651 9910, .clamp,
     .ext .corr 1 1 14 2 10 10 0 13682 10000, .split 2, .split 4, .clamp, .split 5,
     .ext .corr 1 1 14 2 10 10 0 0 9562, .ext .corr 1 1 14 2 10 10 0 13682 9562, .split 5, .split 0,
     .ext .corr 1 1 14 2 10 10 0 0 9267, .ext .corr 1 1 14 2 10 10 0 0 9477, .split 3, .split 0,
     .ext .corr 1 1 14 2 10 10 0 13682 9125, .ext .corr 1 1 14 2 10 10 0 0 9326, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 9533, .ext .corr 1 1 14 2 10 10 0 0 9530, .split 3, .split 4,
     .ext .corr 1 1 14 2 10 10 0 0 9557, .ext .corr 1 1 14 2 10 10 0 0 9202, .clamp,
     .ext .unit 1 1 14 2 10 10 0 0 9524, .split 1, .split 2, .split 4, .clamp, .split 5,
     .ext .corr 1 1 14 2 10 10 0 0 10458, .ext .corr 1 1 14 2 10 10 0 13682 10458, .split 5,
     .split 0, .ext .corr 1 1 14 2 10 10 0 0 10174, .ext .corr 1 1 14 2 10 10 0 0 10424, .split 3,
     .split 0, .ext .corr 1 1 14 2 10 10 0 13682 10003, .ext .corr 1 1 14 2 10 10 0 0 10242,
     .split 2, .ext .corr 1 1 14 2 10 10 0 13682 10490, .ext .corr 1 1 14 2 10 10 0 0 10494,
     .split 3, .split 4, .ext .corr 1 1 14 2 10 10 0 0 10464, .ext .corr 1 1 14 2 10 10 0 0 10109,
     .clamp, .ext .unit 1 1 14 2 10 10 0 0 10500, .split 3, .split 2,
     .ext .corr 1 1 14 2 10 10 0 0 9831, .ext .corr 1 1 14 2 10 10 0 0 9823, .clamp,
     .ext .unit 1 1 14 2 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   2500250, 3750374, 2500250, 3750374, (-378908), 799146⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.split 4, .clamp, .split 5, .ext .det 1 1 14 2 5 5 0 0 10000, .split 0, .split 1, .split 2,
     .split 3, .split 4, .ext .corr 1 1 14 3 10 10 0 0 10000, .ext .corr 1 1 14 3 10 5 0 0 9737,
     .clamp, .ext .corr 1 1 14 3 10 10 0 0 10000, .ext .corr 1 1 14 3 5 5 0 0 10000,
     .ext .corr 1 1 14 3 10 10 0 0 9589, .split 1, .ext .corr 1 1 14 3 10 10 0 0 10429,
     .ext .corr 1 1 14 3 10 10 0 0 10000, .split 3, .split 5, .split 2,
     .ext .det 1 1 14 2 10 5 0 0 9373, .ext .det 1 1 7 2 5 5 0 0 9341, .split 1, .split 0, .split 2,
     .split 4, .split 3, .ext .corr 1 1 14 3 10 5 0 0 9437, .split 0,
     .ext .corr 1 1 14 2 10 5 0 0 9592, .ext .corr 1 1 14 2 10 5 0 0 9794, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 9095, .split 2, .ext .corr 1 1 14 2 10 5 0 0 9349,
     .ext .corr 1 1 14 2 10 5 0 0 9332, .split 4, .ext .corr 1 1 14 3 10 5 0 0 9535, .split 0,
     .ext .corr 1 1 14 2 10 5 0 0 9075, .ext .corr 1 1 14 2 10 5 0 0 9268, .split 2,
     .ext .corr 1 1 14 2 10 5 0 0 9801, .ext .corr 1 1 14 3 10 5 0 0 9773, .split 2, .split 0,
     .ext .corr 1 1 14 2 10 5 0 0 8962, .ext .corr 1 1 14 2 10 5 0 0 9355,
     .ext .corr 1 1 14 3 10 5 0 0 9117, .split 0, .split 1, .split 5, .split 2, .split 0,
     .ext .corr 1 1 14 2 5 5 0 0 9888, .ext .corr 1 1 14 2 5 5 0 0 10116,
     .ext .corr 1 1 14 2 5 5 0 0 10000, .split 4, .clamp, .split 2, .split 2,
     .ext .corr 1 1 14 2 10 10 0 0 10000, .ext .corr 1 1 14 2 10 10 0 0 10000,
     .ext .corr 1 1 14 2 5 5 0 0 10000, .split 2, .split 3, .split 2, .split 1,
     .ext .corr 1 1 14 2 10 10 0 0 9755, .ext .corr 1 1 14 2 10 10 0 0 9529,
     .ext .corr 1 1 14 2 10 5 0 0 9633, .split 0, .split 1, .split 4, .clamp,
     .ext .corr 1 1 14 2 10 10 0 0 10000, .split 2, .ext .corr 1 1 14 2 10 10 0 0 9901,
     .ext .corr 1 1 16 2 10 10 0 0 9898, .ext .corr 1 1 14 2 10 10 0 0 9765,
     .ext .corr 1 1 14 2 10 10 0 0 10121, .split 5, .ext .corr 1 1 14 2 5 5 0 0 9799, .split 0,
     .split 3, .ext .corr 1 1 16 2 10 5 0 0 9509, .split 1, .ext .corr 1 1 16 2 10 10 0 0 10000,
     .shep 5 1 1 14 2 10 10, .ext .unit 1 1 16 2 10 5 0 0 9915, .split 2, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 9370, .ext .unit 1 1 14 2 5 5 0 0 9516,
     .ext .unit 1 1 14 2 5 5 0 0 9526, .split 2, .split 4, .clamp,
     .ext .corr 1 1 14 2 5 5 0 0 10237, .ext .unit 1 1 14 2 10 5 0 0 10047,
     .ext .unit 1 1 14 2 5 5 0 0 10251]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89999000,
   2500250, 3750374, 2500250, 3125312, 799146, 1977184⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.clamp, .split 5, .split 2, .split 5, .split 4, .clamp, .split 0,
     .ext .corr 1 1 14 3 10 10 0 13839 9805, .ext .corr 1 1 14 3 10 10 0 13839 10207, .split 3,
     .split 5, .ext .corr 1 1 14 3 10 10 0 13839 9748, .ext .corr 1 1 14 3 10 10 0 13839 9748,
     .split 5, .split 0, .ext .corr 1 1 14 2 10 10 0 13682 9795,
     .ext .corr 1 1 14 2 10 10 0 13682 10218, .ext .corr 1 1 14 3 10 10 0 13839 10000, .split 4,
     .clamp, .ext .corr 1 1 14 3 10 10 0 13839 10000, .split 3, .split 0,
     .ext .corr 1 1 14 3 10 10 0 13839 9556, .ext .unit 1 1 14 3 10 10 0 13839 9952,
     .ext .unit 1 1 14 3 10 10 0 13839 10000, .split 0, .split 1, .split 5, .split 4, .clamp,
     .split 2, .ext .corr 1 1 14 3 10 10 0 13839 10000, .ext .corr 1 1 14 3 10 10 0 0 10000,
     .split 2, .split 3, .ext .corr 1 1 14 3 10 10 0 13839 9737,
     .ext .corr 1 1 14 3 10 10 0 13839 10000, .split 3, .ext .corr 1 1 14 3 10 10 0 0 9724,
     .ext .corr 1 1 14 3 10 10 0 0 10000, .split 4, .clamp, .ext .corr 1 1 14 3 10 10 0 13839 10000,
     .split 5, .split 3, .ext .corr 1 1 14 3 10 10 0 13839 9731,
     .ext .corr 1 1 14 3 10 10 0 13839 10000, .ext .unit 1 1 14 3 10 10 0 17964 9859, .split 2,
     .split 4, .clamp, .ext .corr 1 1 14 3 10 10 0 0 9601, .split 3,
     .ext .corr 1 1 14 3 10 10 0 0 9331, .ext .unit 1 1 14 3 10 10 0 0 9579,
     .ext .unit 1 1 14 3 10 10 0 0 9587, .split 2, .split 3, .split 5,
     .ext .corr 1 1 14 3 10 10 0 0 10077, .split 1, .ext .corr 1 1 14 3 10 10 0 13839 10285,
     .ext .unit 1 1 14 3 10 10 0 0 9866, .clamp, .ext .unit 1 1 14 3 10 10 0 0 10222,
     .ext .unit 1 1 14 3 10 10 0 0 10217, .split 4, .clamp, .ext .unit 1 1 14 3 10 10 0 13839 10000,
     .ext .unit 1 1 14 3 10 10 0 17964 9862]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3750374, 3125312, 3750374, 799146, 1822351⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.split 5, .split 3, .splitAt 5 1027690, .split 4, .split 3, .split 1,
     .ext .corr 1 1 14 2 10 10 0 13682 9667, .ext .corr 1 1 14 2 10 10 0 13682 9249, .split 1,
     .split 0, .ext .corr 1 1 14 2 10 10 0 13682 9713, .ext .corr 1 1 14 2 10 10 0 13682 10138,
     .split 0, .ext .corr 1 1 14 2 10 10 0 13682 9289, .ext .corr 1 1 14 2 10 10 0 0 9696, .split 3,
     .split 2, .ext .corr 1 1 14 2 10 10 0 13682 9153, .split 0,
     .ext .corr 1 1 14 2 10 10 0 13682 8928, .ext .corr 1 1 14 2 10 10 0 13682 9309, .split 1,
     .split 5, .ext .corr 1 1 14 2 10 10 0 17651 9589, .ext .corr 1 1 14 2 10 10 0 17651 9589,
     .split 2, .ext .corr 1 1 14 2 10 10 0 13682 9161, .ext .unit 1 1 14 2 10 10 0 13682 9129,
     .split 4, .split 2, .ext .unit 1 1 14 2 10 10 0 17651 9586, .split 3,
     .ext .unit 1 1 14 3 10 10 0 13839 9448, .ext .unit 1 1 14 3 10 10 0 13839 9698,
     .ext .unit 1 1 14 2 10 10 0 17651 9246, .split 3, .split 5, .split 4, .split 0, .split 1,
     .ext .corr 1 1 14 2 10 10 0 17651 10000, .split 2, .ext .corr 1 1 14 2 10 10 0 13682 9562,
     .ext .corr 1 1 14 2 10 10 0 13682 9557, .split 1, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 10458, .ext .corr 1 1 14 2 10 10 0 13682 10464,
     .ext .unit 1 1 14 2 10 10 0 0 10000, .split 2, .ext .unit 1 1 14 2 10 10 0 13682 9663,
     .split 2, .ext .unit 1 1 14 2 10 10 0 13682 9650, .ext .unit 1 1 14 2 10 10 0 13682 9641,
     .ext .unit 1 1 14 2 10 10 0 17651 9833, .clamp, .split 0,
     .ext .unit 1 1 14 2 10 10 0 17651 9766, .ext .unit 1 1 14 2 10 10 0 13682 10250, .split 0,
     .ext .unit 1 1 14 2 10 10 0 17651 9474, .ext .unit 1 1 14 2 10 10 0 17651 9901]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   2500250, 3750374, 3125312, 3750374, 799146, 1822351⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.split 3, .splitAt 5 1282480, .split 1, .split 0, .split 2, .split 5, .split 4, .split 3,
     .ext .corr 1 1 14 3 10 10 0 13839 9437, .split 0, .ext .corr 1 1 14 3 10 10 0 13839 9592,
     .ext .corr 1 1 14 3 10 10 0 0 9794, .split 3, .ext .corr 1 1 14 3 10 5 0 14073 9095, .split 4,
     .ext .corr 1 1 14 2 10 10 0 13682 9432, .ext .corr 1 1 14 2 10 5 0 13916 9245, .split 4,
     .split 3, .ext .corr 1 1 14 3 4 10 0 13839 9437, .ext .unit 1 1 14 3 10 10 0 13839 9692,
     .ext .unit 1 1 14 3 10 10 0 13839 9212, .split 1, .split 0, .split 2, .split 4, .split 5,
     .ext .corr 1 1 14 3 10 5 0 0 9547, .split 3, .ext .corr 1 1 14 3 10 10 0 0 9423,
     .ext .corr 1 1 14 3 10 10 0 0 9684, .split 5, .ext .corr 1 1 14 3 10 5 0 0 9192, .split 3,
     .ext .unit 1 1 14 3 10 5 0 0 9072, .ext .unit 1 1 16 3 10 10 0 0 9323, .split 4, .split 3,
     .ext .corr 1 1 14 3 10 5 0 0 9408, .ext .unit 1 1 14 3 10 10 0 0 9675,
     .ext .unit 1 1 14 3 10 5 0 0 9048, .split 2, .split 3, .ext .unit 1 1 14 3 10 5 0 0 9444,
     .ext .unit 1 1 14 3 10 10 0 0 9714, .ext .unit 1 1 14 3 10 5 0 0 9556, .split 2, .split 3,
     .ext .unit 1 1 14 3 10 5 0 0 9139, .ext .unit 1 1 14 3 10 10 0 0 9394,
     .ext .unit 1 1 14 3 10 5 0 0 9243, .split 2, .split 4, .split 3,
     .ext .corr 1 1 14 3 10 10 0 0 9837, .ext .unit 1 1 14 3 10 10 0 0 10122,
     .ext .unit 1 1 14 3 10 5 0 0 9618, .ext .unit 1 1 14 3 10 5 0 0 9773, .split 2, .split 4,
     .split 3, .ext .unit 1 1 14 3 10 10 0 0 9207, .ext .unit 1 1 14 3 10 10 0 0 9461,
     .ext .unit 1 1 14 3 10 5 0 0 8965, .ext .unit 1 1 14 3 10 5 0 0 9117, .split 3,
     .ext .unit 1 1 16 3 10 10 0 15594 9233, .ext .unit 1 1 16 3 10 10 0 15594 9495, .clamp,
     .split 5, .split 3, .split 2, .split 1, .split 0, .split 4, .split 5, .split 0,
     .ext .corr 1 1 14 2 10 10 0 13682 9891, .ext .corr 1 1 14 2 10 10 0 0 10112,
     .ext .unit 1 1 14 2 10 10 0 13682 10000, .split 4, .split 5,
     .ext .corr 1 1 14 2 10 10 0 13682 9733, .ext .unit 1 1 16 2 10 10 0 15437 9733,
     .ext .unit 1 1 16 2 10 10 0 15437 9540, .ext .unit 1 1 14 2 10 10 0 0 10290,
     .ext .unit 1 1 14 2 10 10 0 0 9585, .split 1, .split 0, .split 1, .split 0, .split 4, .split 5,
     .ext .corr 1 1 16 3 10 10 0 0 10000, .split 2, .ext .unit 1 1 16 3 10 10 0 0 10000,
     .ext .unit 1 1 16 3 10 10 0 0 10000, .split 2, .ext .unit 1 1 16 2 10 10 0 0 9628,
     .ext .unit 1 1 16 2 10 10 0 0 9617, .ext .unit 1 1 16 3 10 10 0 0 10041,
     .ext .unit 1 1 16 3 10 10 0 0 9701, .ext .unit 1 1 16 3 10 10 0 0 10287,
     .ext .unit 1 1 16 3 10 10 0 0 9571, .clamp, .split 2, .split 2,
     .ext .unit 1 1 16 2 10 10 0 15437 10000, .ext .unit 1 1 16 2 10 10 0 0 10000,
     .shep 5 1 1 16 2 10 10, .split 3, .ext .unit 1 1 16 3 10 10 0 15594 9814,
     .ext .unit 1 1 16 2 10 10 0 15437 10000]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 88748874, 89999000,
   2500250, 3750374, 2500250, 3750374, (-378908), 1991474⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .split 1, .split 5, .split 0, .split 4,
     .ext .corr 1 2 14 2 10 10 0 0 9177, .split 2, .ext .corr 1 2 14 2 10 5 0 0 8587,
     .ext .corr 1 2 14 2 10 5 0 0 8553, .ext .corr 1 2 14 2 10 10 0 0 9273, .splitAt 5 1311068,
     .split 0, .split 4, .split 2, .split 5, .ext .corr 1 2 14 3 10 10 0 0 9180, .split 0,
     .ext .corr 1 2 14 3 10 10 0 14120 9091, .ext .corr 1 2 14 3 10 10 0 0 9272,
     .ext .unit 1 2 14 3 10 10 0 0 9173, .split 2, .split 4, .split 3,
     .ext .unit 1 2 14 2 10 10 0 0 8652, .ext .unit 1 2 14 2 10 10 0 0 8859,
     .ext .unit 1 2 14 2 10 10 0 0 8413, .ext .unit 1 2 14 2 10 10 0 0 8553, .split 4,
     .ext .unit 1 2 14 3 10 10 0 0 9563, .ext .unit 1 2 14 2 10 10 0 0 8940,
     .ext .unit 1 2 14 3 10 10 0 14120 9078, .split 4, .ext .unit 1 2 14 3 10 10 0 0 8918,
     .ext .unit 1 2 14 2 10 10 0 0 8279, .clamp, .split 2, .split 3, .split 5,
     .ext .corr 1 2 14 2 10 10 0 0 8893, .ext .unit 1 2 14 2 10 10 0 0 8893, .clamp,
     .ext .unit 1 2 14 2 10 10 0 0 9000, .ext .unit 1 2 14 2 10 10 0 0 9022, .split 3, .split 4,
     .split 5, .ext .corr 1 2 14 3 5 5 0 0 9128, .ext .unit 1 2 14 3 10 10 0 0 9128,
     .ext .unit 1 2 14 3 10 5 0 0 8438, .clamp, .ext .unit 1 2 14 2 10 10 0 0 8999]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 88748874, 89999000,
   2500250, 3750374, 2500250, 3750374, (-378908), 2003207⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.split 1, .split 2, .split 3, .splitAt 5 751372, .split 0, .split 1, .split 4,
     .ext .corr 2 1 14 2 10 10 0 0 10897, .split 2, .ext .corr 2 1 14 2 10 5 0 0 10306,
     .ext .corr 2 1 14 2 10 5 0 0 10286, .ext .corr 2 1 14 2 10 10 0 0 10167,
     .ext .corr 2 1 14 2 10 10 0 0 10917, .splitAt 5 1316506, .split 0, .split 1, .split 4,
     .split 2, .split 5, .ext .corr 2 1 14 3 10 10 0 0 10893, .split 0,
     .ext .corr 2 1 14 3 10 10 0 14120 10769, .ext .unit 2 1 14 3 10 10 0 0 11022,
     .ext .unit 2 1 14 3 10 10 0 0 10901, .split 2, .split 4, .split 5,
     .ext .corr 2 1 14 2 10 10 0 0 10467, .ext .unit 2 1 14 2 10 10 0 13963 10467,
     .ext .unit 2 1 14 2 10 10 0 0 10134, .ext .unit 2 1 14 2 10 10 0 0 10286, .split 4,
     .ext .unit 2 1 14 3 10 10 0 0 10457, .ext .unit 2 1 14 2 10 10 0 0 9837,
     .ext .unit 2 1 14 3 10 10 0 0 10917, .ext .unit 2 1 14 3 10 10 0 14120 10646, .clamp, .split 2,
     .split 3, .split 5, .ext .corr 2 1 14 2 10 10 0 0 10852, .ext .unit 2 1 14 2 10 10 0 0 10852,
     .clamp, .ext .unit 2 1 14 2 10 10 0 0 11111, .ext .unit 2 1 14 2 10 10 0 0 11083, .split 3,
     .split 4, .split 5, .ext .corr 2 1 14 3 5 5 0 0 10955, .ext .unit 2 1 14 3 10 10 0 0 10955,
     .ext .unit 2 1 14 3 10 5 0 0 10273, .clamp, .ext .unit 2 1 14 2 10 10 0 0 11113, .split 2,
     .ext .unit 2 2 14 2 10 10 0 0 10000, .ext .unit 2 2 14 3 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3125312, 3750374, 4375436, (-378908), 581484⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.split 1, .split 0, .split 5, .split 2, .split 1, .split 2, .split 4,
     .ext .det 1 1 14 2 10 5 0 0 9047, .ext .det 1 1 14 2 10 5 0 0 8654,
     .ext .det 1 1 14 2 10 5 0 0 8828, .ext .det 1 1 14 2 10 5 0 0 8624, .split 0,
     .ext .det 1 1 14 2 10 5 0 0 8581, .ext .det 1 1 14 2 10 5 0 0 8764, .split 2, .split 5,
     .split 4, .split 3, .split 0, .ext .det 1 1 14 2 10 5 0 13916 8737,
     .ext .det 1 1 14 2 10 5 0 0 8916, .split 5, .ext .det 1 1 14 2 10 5 0 13916 9042,
     .ext .det 1 1 14 2 10 5 0 13916 9042, .split 1, .split 0, .split 3,
     .ext .det 1 1 7 2 10 5 0 13916 8450, .split 2, .ext .corr 1 1 14 2 10 5 0 13916 8671,
     .ext .corr 1 1 14 2 10 5 0 0 8639, .ext .corr 1 1 14 2 10 5 0 0 8729,
     .ext .corr 1 1 14 2 10 5 0 0 8415, .split 4, .split 3, .ext .corr 1 1 14 2 10 5 0 13916 8825,
     .split 0, .ext .corr 1 1 14 2 10 5 0 13916 8948, .ext .corr 1 1 14 2 10 5 0 13916 9138,
     .split 3, .ext .corr 1 1 14 2 10 5 0 13916 8428, .split 0,
     .ext .corr 1 1 14 2 10 5 0 13916 8544, .ext .corr 1 1 14 2 10 5 0 13916 8729, .split 4,
     .split 1, .split 2, .split 3, .ext .corr 1 1 14 2 10 5 0 0 8889,
     .ext .corr 1 1 14 2 10 5 0 0 9116, .ext .corr 1 1 14 2 10 5 0 0 8971,
     .ext .corr 1 1 14 2 10 5 0 0 8767, .split 3, .split 2, .ext .corr 1 1 14 2 10 5 0 0 8371,
     .ext .corr 1 1 14 2 10 5 0 0 8331, .split 2, .split 1, .ext .corr 1 1 14 2 10 5 0 0 8697,
     .ext .corr 1 1 14 2 10 5 0 0 8469, .ext .corr 1 1 14 2 10 5 0 0 8547, .split 5,
     .ext .det 1 1 14 2 10 5 0 0 9090, .split 2, .split 1, .split 4,
     .ext .corr 1 1 14 2 10 5 0 0 9430, .ext .corr 1 1 14 2 10 5 0 0 9022,
     .ext .corr 1 1 14 2 10 5 0 0 9005, .split 0, .ext .corr 1 1 14 2 10 5 0 0 8958,
     .ext .corr 1 1 14 2 10 5 0 0 9163, .split 0, .split 2, .split 5,
     .ext .det 1 1 14 2 10 5 0 0 8287, .split 1, .split 4, .ext .corr 1 1 14 2 10 5 0 0 8601,
     .ext .corr 1 1 14 2 10 5 0 0 8188, .ext .corr 1 1 14 2 10 5 0 0 8172, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 8121, .ext .corr 1 1 14 2 10 5 0 0 8327, .split 2,
     .ext .corr 1 1 14 2 10 5 0 0 8654, .ext .corr 1 1 14 2 10 5 0 0 8589]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94637500, 88748874, 89373936,
   3125312, 3750374, 3750374, 4375436, (-378908), 581484⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.split 0, .split 5, .split 2, .split 4, .split 3, .ext .det 1 1 14 2 10 5 0 0 9303, .split 2,
     .ext .det 1 1 14 1 10 5 0 0 9622, .ext .det 1 1 14 1 10 5 0 0 9612, .split 1, .split 3,
     .ext .det 1 1 14 1 10 5 0 0 9001, .split 2, .ext .corr 1 1 14 1 10 5 0 0 9317,
     .ext .corr 1 1 14 1 10 5 0 0 9296, .ext .corr 1 1 14 1 10 5 0 0 8907, .split 4,
     .ext .corr 1 1 14 2 10 5 0 0 9423, .split 0, .ext .corr 1 1 14 1 10 5 0 0 8871,
     .ext .corr 1 1 14 1 10 5 0 0 9082, .split 2, .split 5, .split 4, .split 3, .split 5, .split 0,
     .ext .det 1 1 14 2 10 5 0 13916 9202, .ext .det 1 1 14 2 10 5 0 0 9407,
     .ext .corr 1 1 14 2 10 10 0 13682 9303, .split 1, .split 5, .split 0,
     .ext .corr 1 1 14 2 10 10 0 13682 9623, .ext .corr 1 1 14 2 10 10 0 0 9850,
     .ext .corr 1 1 14 2 10 10 0 13682 9735, .ext .corr 1 1 14 2 10 10 0 0 9499, .split 3, .split 5,
     .split 1, .ext .corr 1 1 14 2 10 5 0 13916 9001, .ext .corr 1 1 14 2 10 5 0 0 8767,
     .ext .corr 1 1 14 2 10 5 0 13916 8884, .split 1, .split 2, .split 3,
     .ext .corr 1 1 14 1 10 5 0 0 9236, .ext .corr 1 1 14 1 10 10 0 13615 9402,
     .ext .corr 1 1 14 1 10 5 0 0 9296, .ext .corr 1 1 14 1 10 5 0 0 9062, .split 4, .split 3,
     .split 3, .ext .corr 1 1 14 2 4 10 0 13682 9233, .ext .corr 1 1 14 2 10 10 0 13682 9376,
     .split 5, .ext .corr 1 1 14 2 10 10 0 13682 9617, .ext .corr 1 1 14 2 10 10 0 13682 9617,
     .split 3, .split 4, .ext .corr 1 1 14 2 10 5 0 13916 8994,
     .ext .corr 1 1 14 2 10 5 0 13916 8772, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9078, .ext .corr 1 1 14 1 10 10 0 13615 9296, .split 0,
     .ext .corr 1 1 14 2 4 10 0 13682 9078, .ext .corr 1 1 14 2 4 10 0 13682 9296, .split 4,
     .split 3, .split 2, .split 4, .ext .corr 1 1 14 2 10 5 0 0 9377,
     .ext .corr 1 1 14 2 10 5 0 0 9172, .ext .corr 1 1 14 2 10 5 0 0 9257, .split 1, .split 2,
     .split 4, .ext .corr 1 1 14 2 10 10 0 0 9824, .ext .corr 1 1 14 2 10 10 0 0 9614,
     .ext .corr 1 1 14 2 10 5 0 0 9711, .ext .corr 1 1 14 2 10 10 0 0 9476, .split 3, .split 1,
     .split 2, .split 4, .ext .corr 1 1 14 2 10 5 0 0 9071, .ext .corr 1 1 14 2 10 5 0 0 8842,
     .ext .corr 1 1 14 2 10 5 0 0 8928, .ext .corr 1 1 14 2 10 5 0 0 8706, .split 5, .split 2,
     .ext .corr 1 1 14 2 10 5 0 0 9151, .ext .corr 1 1 16 2 10 5 0 0 9127, .split 2, .split 1,
     .split 5, .split 0, .ext .corr 1 1 16 2 10 5 0 0 9165, .ext .corr 1 1 16 2 10 5 0 0 9388,
     .ext .corr 1 1 16 2 10 10 0 15437 9274, .ext .corr 1 1 16 2 10 5 0 0 9027, .split 3,
     .ext .corr 1 1 16 2 10 5 0 0 9042, .ext .unit 1 1 16 2 10 5 0 0 9217, .split 2, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 9697, .split 4, .split 3, .ext .corr 1 1 14 2 10 10 0 0 9740,
     .split 0, .ext .corr 1 1 14 2 10 10 0 0 9971, .ext .corr 1 1 14 2 10 10 0 0 10227, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 9309, .split 2, .ext .corr 1 1 14 1 10 10 0 0 9660,
     .ext .unit 1 1 14 1 10 5 0 0 9641, .split 5, .ext .corr 1 1 14 2 10 5 0 0 9662, .split 4,
     .ext .corr 1 1 14 2 10 5 0 0 9886, .ext .unit 1 1 14 2 10 5 0 0 9424]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94280000, 94995000, 94637500, 94995000, 88748874, 89373936,
   3125312, 3750374, 3750374, 4375436, (-378908), 581484⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.split 0, .split 2, .split 5, .ext .corr 1 1 14 1 10 5 0 0 8767, .split 4, .split 3,
     .ext .corr 1 1 14 2 10 10 0 0 8840, .split 0, .ext .corr 1 1 14 2 10 10 0 0 9030,
     .ext .corr 1 1 14 2 10 10 0 0 9243, .split 3, .ext .corr 1 1 14 2 10 5 0 0 8405, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 8685, .ext .unit 1 1 14 2 10 10 0 0 8685, .split 4, .split 5,
     .ext .corr 1 1 14 2 10 5 0 0 8944, .ext .corr 1 1 14 2 10 5 0 0 8944,
     .ext .unit 1 1 14 2 10 5 0 0 8477, .split 2, .ext .unit 1 1 14 1 10 5 0 0 9195,
     .ext .unit 1 1 14 2 10 5 0 0 9152]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94637500, 88748874, 89373936,
   2500250, 3125312, 4375436, 5000500, (-378908), 581484⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 0, .split 5, .split 2, .split 4, .split 3, .ext .det 1 1 14 2 10 5 0 0 7979,
     .ext .det 1 1 14 1 10 5 0 0 8175, .split 3, .ext .corr 1 1 14 1 10 5 0 0 7467,
     .ext .corr 1 1 14 1 10 5 0 0 7651, .split 4, .ext .corr 1 1 14 2 10 5 0 0 7973,
     .ext .corr 1 1 14 1 10 5 0 0 7424, .split 2, .split 4, .split 5, .split 1, .split 3,
     .ext .corr 1 1 14 2 10 5 0 13916 8092, .split 2, .ext .corr 1 1 14 2 10 5 0 0 8314,
     .ext .corr 1 1 14 2 10 5 0 0 8269, .ext .corr 1 1 14 2 10 5 0 0 7956, .split 3,
     .ext .corr 1 1 14 2 3 5 0 13774 7979, .split 1, .ext .corr 1 1 14 2 10 5 0 13916 8292,
     .ext .corr 1 1 14 2 10 5 0 13916 8056, .split 5, .split 1, .split 3,
     .ext .corr 1 1 14 2 3 5 0 13774 7587, .split 2, .ext .corr 1 1 14 1 10 5 0 0 7804,
     .ext .corr 1 1 14 1 10 5 0 0 7744, .ext .corr 1 1 14 1 10 5 0 0 7432, .split 3, .split 0,
     .ext .corr 1 1 14 2 3 5 0 13774 7387, .ext .corr 1 1 14 2 3 5 0 13774 7550, .split 3,
     .ext .corr 1 1 14 2 3 5 0 13774 7602, .ext .unit 1 1 14 1 10 5 0 13849 7702, .split 4,
     .split 3, .split 2, .ext .corr 1 1 14 2 10 5 0 0 7903, .ext .corr 1 1 14 2 10 5 0 0 7849,
     .split 2, .split 3, .ext .corr 1 1 14 2 10 5 0 0 8050, .ext .corr 1 1 14 2 10 5 0 0 8160,
     .ext .corr 1 1 14 2 10 5 0 0 8053, .split 1, .split 0, .split 5,
     .ext .corr 1 1 14 2 10 5 0 0 7463, .split 3, .ext .corr 1 1 14 2 3 5 0 0 7374, .split 4,
     .ext .corr 1 1 16 2 10 5 0 0 7705, .ext .unit 1 1 16 2 10 5 0 0 7412,
     .ext .unit 1 1 14 2 10 5 0 0 7635, .ext .unit 1 1 14 2 10 5 0 0 7298, .split 2, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 8185, .split 4, .split 3, .ext .corr 1 1 14 2 10 5 0 0 8336,
     .ext .corr 1 1 14 2 10 5 0 0 8556, .split 3, .ext .corr 1 1 14 2 3 5 0 0 7813,
     .ext .unit 1 1 14 1 10 5 0 0 8019, .split 4, .ext .corr 1 1 14 2 10 5 0 0 8343,
     .ext .unit 1 1 14 2 10 5 0 0 7782]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94637500, 88748874, 89373936,
   3125312, 3750374, 4375436, 5000500, (-378908), 581484⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 0, .split 2, .split 4, .split 5, .split 1, .split 3, .ext .corr 1 1 14 1 10 5 0 0 8532,
     .split 2, .ext .corr 1 1 14 1 10 5 0 0 8839, .ext .corr 1 1 14 1 10 5 0 0 8804,
     .ext .corr 1 1 14 1 10 5 0 0 8421, .split 5, .split 3, .split 2, .split 4,
     .ext .corr 1 1 14 1 10 5 0 0 8553, .ext .corr 1 1 14 1 10 5 0 0 8305,
     .ext .corr 1 1 14 1 10 5 0 0 8390, .split 1, .split 0, .split 2, .split 1,
     .ext .corr 1 1 14 1 10 5 0 13849 8795, .ext .corr 1 1 14 1 10 5 0 0 8672, .split 1,
     .ext .corr 1 1 16 1 10 5 0 0 8761, .ext .corr 1 1 16 1 10 5 0 0 8636,
     .ext .corr 1 1 14 1 4 5 0 0 8930, .split 0, .ext .corr 1 1 14 1 4 5 0 0 8465,
     .ext .corr 1 1 14 1 4 5 0 0 8673, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 5 0 13849 8315, .ext .corr 1 1 14 1 10 5 0 13849 8509,
     .ext .corr 1 1 14 2 10 5 0 13916 8411, .split 4, .split 2,
     .ext .corr 1 1 16 1 10 10 0 15370 8839, .ext .unit 1 1 16 1 10 5 0 15605 8807,
     .ext .unit 1 1 16 1 10 5 0 15605 8563, .split 5, .split 3, .split 1,
     .ext .corr 1 1 14 1 10 5 0 0 7999, .ext .corr 1 1 14 1 10 5 0 0 7742, .split 2,
     .ext .corr 1 1 14 1 10 5 0 0 8164, .ext .corr 1 1 14 1 10 5 0 0 8111, .split 5, .split 3,
     .split 1, .split 4, .ext .corr 1 1 14 1 10 5 0 13849 8139, .split 2,
     .ext .corr 1 1 14 1 10 5 0 0 7885, .ext .corr 1 1 16 1 10 5 0 0 7824,
     .ext .corr 1 1 14 1 10 5 0 0 7742, .split 2, .split 5, .split 1,
     .ext .corr 1 1 16 1 10 5 0 15605 8296, .ext .corr 1 1 16 1 10 5 0 0 8030,
     .ext .unit 1 1 16 1 10 5 0 15605 8164, .split 4, .ext .corr 1 1 16 1 10 5 0 0 8260,
     .ext .unit 1 1 16 1 10 5 0 0 7957, .split 3, .split 2, .ext .unit 1 1 16 1 10 5 0 15605 7900,
     .ext .unit 1 1 16 1 10 5 0 15605 7843, .ext .unit 1 1 16 1 10 5 0 15605 8138, .split 4,
     .split 5, .split 3, .ext .corr 1 1 14 1 10 5 0 0 8324, .ext .corr 1 1 14 1 10 5 0 0 8620,
     .split 3, .split 5, .split 0, .ext .corr 1 1 14 2 4 5 0 0 8227,
     .ext .corr 1 1 14 2 4 5 0 0 8423, .split 1, .split 2, .split 4,
     .ext .corr 1 1 16 2 10 5 0 0 8597, .ext .corr 1 1 16 2 10 5 0 0 8337,
     .ext .unit 1 1 16 2 10 5 0 0 8424, .ext .unit 1 1 16 2 10 5 0 0 8198, .split 2, .split 4,
     .split 5, .ext .corr 1 1 16 1 10 5 0 0 8774, .ext .unit 1 1 16 2 10 5 0 0 8774,
     .ext .unit 1 1 16 1 10 5 0 0 8501, .ext .unit 1 1 16 1 10 5 0 0 8600, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 7750, .split 2, .split 5, .ext .corr 1 1 16 1 10 5 0 0 7782,
     .ext .unit 1 1 16 1 10 5 0 0 7782, .ext .unit 1 1 16 1 10 5 0 0 7718, .split 2, .split 5,
     .ext .corr 1 1 16 1 10 5 0 0 8055, .ext .unit 1 1 16 1 10 5 0 0 8055,
     .ext .unit 1 1 16 1 10 5 0 0 7996, .split 2, .split 4, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 8822, .ext .unit 1 1 14 1 10 5 0 0 8822,
     .ext .unit 1 1 14 1 10 5 0 0 9146, .ext .unit 1 1 14 1 10 5 0 0 8413, .split 4,
     .ext .unit 1 1 14 1 10 5 0 0 8899, .ext .unit 1 1 16 1 10 5 0 0 8300]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨94280000, 94995000, 94637500, 94995000, 88748874, 89373936,
   2500250, 3750374, 4375436, 5000500, (-378908), 581484⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.split 3, .split 0, .split 2, .split 5, .ext .corr 1 1 14 1 10 5 0 0 7332, .split 4, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 7509, .ext .corr 1 1 14 2 10 5 0 0 7691,
     .ext .unit 1 1 14 2 3 5 0 0 7050, .split 5, .ext .corr 1 1 14 2 10 5 0 0 7209,
     .ext .unit 1 1 14 2 10 5 0 0 7209, .ext .unit 1 1 14 2 10 5 0 0 7617, .split 0, .split 2,
     .split 4, .split 3, .split 5, .ext .corr 1 1 14 1 10 5 0 0 7909,
     .ext .unit 1 1 14 1 10 5 0 0 7909, .ext .unit 1 1 14 1 10 5 0 0 8173,
     .ext .unit 1 1 14 1 10 5 0 0 7457, .ext .unit 1 1 14 1 10 5 0 0 7943,
     .ext .unit 1 1 14 1 10 5 0 0 8104]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3750374, 3750374, 4375436, 581484, 1541842⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 5, .split 1, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 2 10 5 0 13916 8798, .ext .corr 1 1 14 2 10 5 0 13916 9176,
     .ext .corr 1 1 14 2 10 5 0 13916 8982, .split 2, .split 0,
     .ext .corr 1 1 14 2 10 10 0 13682 9042, .ext .corr 1 1 14 2 10 10 0 13682 9446, .split 0,
     .split 1, .ext .corr 1 1 14 2 10 5 0 13916 9104, .ext .corr 1 1 14 2 10 5 0 13916 8883,
     .ext .corr 1 1 14 2 10 5 0 0 9401, .split 0, .split 2, .split 3,
     .ext .corr 1 1 14 2 10 5 0 13916 8393, .ext .corr 1 1 14 2 10 10 0 13682 8596,
     .ext .corr 1 1 14 2 10 5 0 0 8432, .ext .corr 1 1 14 2 10 5 0 0 8835, .split 3, .split 5,
     .split 0, .ext .corr 1 1 14 2 10 5 0 18120 8583, .ext .corr 1 1 14 2 10 5 0 13916 8953,
     .ext .unit 1 1 14 2 10 5 0 13916 8763, .split 0, .ext .unit 1 1 14 2 10 10 0 17651 8797,
     .ext .unit 1 1 14 2 10 10 0 13682 9193, .split 5, .split 2, .split 3, .split 1,
     .ext .corr 1 1 14 2 10 5 0 13916 8607, .ext .corr 1 1 14 2 10 5 0 13916 8150, .split 1,
     .split 0, .ext .corr 1 1 14 2 10 5 0 13916 8635, .ext .corr 1 1 14 2 10 5 0 13916 9028,
     .ext .unit 1 1 14 2 10 5 0 13916 8354, .split 1, .split 0, .split 3, .split 0,
     .ext .corr 1 1 14 2 10 5 0 13916 8265, .ext .corr 1 1 14 2 10 5 0 0 8440, .split 4,
     .ext .corr 1 1 14 2 10 5 0 13916 8678, .ext .corr 1 1 14 2 10 5 0 13916 8450,
     .ext .unit 1 1 14 2 10 5 0 0 8836, .ext .unit 1 1 14 2 10 5 0 0 8168, .split 2,
     .ext .unit 1 1 14 2 3 5 0 13774 8482, .ext .unit 1 1 14 2 10 5 0 13916 8407,
     .ext .unit 1 1 14 2 3 10 0 17366 8665, .splitAt 5 966004, .split 4, .split 1, .split 5,
     .split 3, .split 0, .split 5, .split 2, .ext .corr 1 1 14 2 10 10 0 13682 9303,
     .ext .corr 1 1 14 2 10 10 0 13682 9267, .ext .corr 1 1 14 2 10 10 0 17651 9285, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 9740, .ext .corr 1 1 14 2 10 10 0 0 9708, .split 2, .split 0,
     .ext .corr 1 1 14 2 10 10 0 17651 9617, .ext .unit 1 1 14 2 10 10 0 13682 10097, .split 0,
     .split 4, .split 1, .ext .corr 1 1 16 2 10 10 0 15437 9821,
     .ext .corr 1 1 16 2 10 10 0 15437 9582, .ext .unit 1 1 16 2 10 10 0 15437 9488,
     .ext .unit 1 1 16 2 10 10 0 0 10083, .split 3, .ext .unit 1 1 14 2 10 10 0 17651 9498,
     .ext .unit 1 1 16 2 10 10 0 15437 9841, .split 0, .split 2, .split 3, .split 2,
     .ext .unit 1 1 14 2 10 10 0 13682 8850, .ext .unit 1 1 14 2 10 10 0 0 8830,
     .ext .unit 1 1 14 2 10 10 0 13682 9135, .ext .unit 1 1 14 2 10 10 0 0 8798,
     .ext .unit 1 1 14 2 10 10 0 0 9400, .split 3, .split 5, .split 2, .split 2,
     .ext .unit 1 1 14 2 10 10 0 13682 8863, .ext .unit 1 1 14 2 10 10 0 13682 8834, .split 4,
     .split 2, .ext .unit 1 1 14 2 10 5 0 13916 8921, .ext .unit 1 1 16 2 4 5 0 15672 8892,
     .ext .unit 1 1 16 2 10 5 0 15672 8664, .ext .unit 1 1 16 2 10 10 0 15437 8819, .split 2,
     .ext .unit 1 1 16 2 10 10 0 15437 9157, .split 0, .ext .unit 1 1 16 2 10 10 0 15437 8888,
     .ext .unit 1 1 16 2 10 10 0 0 9348, .split 2, .ext .unit 1 1 16 2 10 10 0 15437 9222,
     .ext .unit 1 1 16 2 10 10 0 15437 9180]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3750374, 4375436, 5000500, 581484, 1541842⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.split 3, .splitAt 5 965402, .split 4, .split 5, .split 2, .split 3, .split 1,
     .ext .corr 1 1 14 2 3 5 0 13774 8153, .ext .unit 1 1 14 2 3 5 0 13774 7674,
     .ext .unit 1 1 14 2 10 5 0 13916 8117, .split 1, .split 0, .split 3, .split 0,
     .ext .corr 1 1 14 2 10 5 0 13916 7793, .ext .corr 1 1 14 2 10 5 0 0 7963, .split 1,
     .ext .unit 1 1 16 2 10 5 0 15672 8198, .ext .unit 1 1 16 2 10 5 0 0 7959,
     .ext .unit 1 1 14 2 10 5 0 0 8343, .ext .unit 1 1 14 2 10 5 0 0 7659, .split 0,
     .ext .unit 1 1 14 2 3 5 0 17835 7787, .ext .unit 1 1 14 2 3 5 0 13774 8147, .split 2,
     .ext .unit 1 1 16 2 3 5 0 15530 7475, .split 3, .ext .unit 1 1 16 2 3 5 0 15530 7249,
     .ext .unit 1 1 16 2 3 5 0 15530 7440, .ext .unit 1 1 16 2 3 5 0 15530 7695, .splitAt 5 861514,
     .split 4, .split 2, .ext .unit 1 1 16 2 10 5 0 15672 8497, .split 3,
     .ext .unit 1 1 16 2 10 5 0 15672 8268, .ext .unit 1 1 16 2 10 5 0 15672 8571, .split 2,
     .ext .unit 1 1 16 1 10 5 0 15605 7927, .ext .unit 1 1 16 2 10 5 0 15672 7806,
     .ext .unit 1 1 16 2 10 5 0 15672 8172]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   2500250, 3125312, 3750374, 4375436, (-378908), 1579889⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.split 1, .split 0, .split 2, .splitAt 5 561474, .split 5, .ext .det 1 1 14 2 10 5 0 0 8602,
     .split 4, .split 0, .ext .corr 1 1 14 2 10 5 0 0 8727, .ext .corr 1 1 14 2 10 5 0 0 8913,
     .split 3, .ext .corr 1 1 14 2 10 5 0 0 8266, .ext .corr 1 1 14 2 10 5 0 0 8489,
     .splitAt 5 1031656, .split 1, .split 0, .split 2, .split 4, .split 5, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 8740, .ext .corr 1 1 14 2 10 5 0 0 8970, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 8740, .ext .corr 1 1 14 2 10 5 0 13916 8970, .split 5, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 8312, .ext .corr 1 1 16 2 10 5 0 0 8530,
     .ext .unit 1 1 14 2 10 5 0 13916 8312, .split 4, .split 3, .ext .corr 1 1 14 2 10 5 0 0 8708,
     .split 1, .ext .corr 1 1 14 2 10 5 0 0 8997, .ext .unit 1 1 14 2 10 5 0 0 8887, .split 3,
     .ext .unit 1 1 14 2 10 5 0 0 8267, .ext .unit 1 1 16 2 10 5 0 0 8490, .split 2, .split 4,
     .split 3, .ext .corr 1 1 14 2 10 5 0 0 8922, .ext .unit 1 1 14 2 10 5 0 0 9165,
     .ext .unit 1 1 14 2 10 5 0 0 8599, .split 3, .ext .unit 1 1 14 2 10 5 0 0 8675,
     .ext .unit 1 1 16 2 10 5 0 0 8917, .split 2, .split 4, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 8615, .ext .unit 1 1 14 2 10 5 0 0 8843,
     .ext .unit 1 1 14 2 10 5 0 0 8279, .ext .unit 1 1 14 2 10 5 0 0 8471, .split 3,
     .ext .unit 1 1 16 2 10 5 0 15672 8493, .ext .unit 1 1 16 2 10 5 0 15672 8722, .clamp, .split 5,
     .split 4, .ext .corr 1 1 14 2 10 5 0 0 8754, .split 5, .ext .corr 1 1 14 2 10 5 0 0 8281,
     .ext .corr 1 1 14 2 10 5 0 0 8281, .split 4, .split 5, .split 1, .split 0, .split 3,
     .ext .corr 1 1 14 3 10 5 0 0 8656, .split 5, .ext .corr 1 1 16 2 10 5 0 0 8898,
     .ext .unit 1 1 16 2 10 5 0 0 8898, .ext .unit 1 1 16 2 10 5 0 0 8962,
     .ext .unit 1 1 16 2 10 5 0 0 8642, .ext .unit 1 1 16 3 10 5 0 15829 8754, .split 3,
     .ext .unit 1 1 16 2 10 5 0 0 8170, .ext .unit 1 1 16 2 10 5 0 0 8402, .split 2, .split 4,
     .ext .unit 1 1 14 2 10 5 0 0 9214, .ext .unit 1 1 14 2 10 5 0 0 8756,
     .ext .unit 1 1 14 2 10 5 0 0 8919, .split 2, .split 3, .ext .unit 1 1 14 2 10 5 0 0 8217,
     .ext .unit 1 1 14 2 10 5 0 0 8443, .ext .unit 1 1 14 2 10 5 0 0 8242]
    (by decide +kernel)

private def leafBox_59 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   3125312, 3750374, 3750374, 4375436, (-378908), 1579889⟩

private theorem leafCert_59 : Certified leafBox_59 :=
  .of_steps []
    [.clamp, .split 5, .split 1, .split 0, .split 2, .split 4, .split 3,
     .ext .corr 1 1 14 2 10 5 0 0 9226, .split 2, .ext .corr 1 1 14 2 10 5 0 0 9579,
     .ext .corr 1 1 14 2 10 5 0 0 9567, .split 5, .ext .corr 1 1 14 2 10 5 0 0 8915, .split 3,
     .split 2, .ext .corr 1 1 14 2 10 5 0 0 8776, .ext .corr 1 1 16 2 10 5 0 0 8741, .split 4,
     .ext .corr 1 1 16 2 10 5 0 0 9215, .ext .unit 1 1 16 2 10 5 0 0 8957, .split 5,
     .ext .corr 1 1 14 2 5 5 0 0 9110, .split 4, .split 3, .ext .corr 1 1 16 2 10 5 0 0 9181,
     .ext .corr 1 1 16 2 10 5 0 0 9547, .split 3, .ext .corr 1 1 16 2 10 5 0 0 8684,
     .shep 5 1 1 14 2 10 5, .split 2, .split 0, .ext .unit 1 1 14 2 10 5 0 0 9502,
     .ext .unit 1 1 14 2 10 5 0 0 9749, .ext .unit 1 1 16 2 10 5 0 0 9580, .split 2, .split 0,
     .ext .unit 1 1 14 2 10 5 0 0 8664, .ext .unit 1 1 14 2 10 5 0 0 9103,
     .ext .unit 1 1 16 2 10 5 0 0 8819, .split 1, .split 2, .split 0, .splitAt 5 895194, .split 4,
     .split 3, .split 1, .split 0, .split 2, .split 4, .ext .corr 1 1 14 2 10 5 0 0 9353, .split 5,
     .ext .corr 1 1 16 2 10 5 0 0 9140, .ext .corr 1 1 16 2 10 5 0 0 9140, .split 5,
     .ext .corr 1 1 16 2 10 5 0 0 9227, .ext .unit 1 1 16 2 10 5 0 0 9227,
     .ext .unit 1 1 16 2 10 5 0 0 9450, .ext .unit 1 1 16 2 10 5 0 0 9109, .split 2, .split 3,
     .ext .unit 1 1 16 2 10 10 0 0 9487, .ext .unit 1 1 16 2 10 10 0 0 9676,
     .ext .unit 1 1 16 2 10 10 0 0 9567, .split 3, .split 2, .split 0,
     .ext .unit 1 1 16 2 10 5 0 0 8676, .ext .unit 1 1 16 2 10 5 0 0 8879,
     .ext .unit 1 1 16 2 10 5 0 0 8741, .ext .unit 1 1 16 2 10 5 0 0 9088, .split 3,
     .ext .unit 1 1 16 2 10 10 0 15437 9000, .ext .unit 1 1 16 2 10 10 0 15437 9338,
     .ext .unit 1 1 16 2 10 10 0 0 9624, .split 0, .split 4, .split 3, .split 5,
     .ext .unit 1 1 16 2 10 5 0 0 9181, .shep 5 1 1 16 2 10 10, .clamp, .shep 5 1 1 16 2 10 10,
     .split 5, .shep 5 1 1 16 2 10 10, .shep 5 1 1 16 2 10 10, .ext .unit 1 1 16 2 10 5 0 0 9580,
     .clamp, .split 2, .ext .unit 1 1 16 2 10 10 0 0 8876, .ext .unit 1 1 16 2 10 5 0 0 8819]
    (by decide +kernel)

private def leafBox_60 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   2500250, 3750374, 4375436, 5000500, (-378908), 1581127⟩

private theorem leafCert_60 : Certified leafBox_60 :=
  .of_steps []
    [.split 3, .split 1, .splitAt 5 490638, .split 0, .split 2, .split 5,
     .ext .corr 1 1 14 2 10 5 0 0 7580, .split 4, .split 2, .ext .corr 1 1 14 2 10 5 0 0 7891,
     .ext .corr 1 1 14 2 10 5 0 0 7833, .split 3, .ext .corr 1 1 16 2 10 5 0 0 7185,
     .ext .unit 1 1 16 2 10 5 0 0 7378, .split 4, .split 0, .ext .corr 1 1 14 2 10 5 0 0 7650,
     .ext .unit 1 1 14 2 10 5 0 0 7828, .ext .unit 1 1 16 2 4 13 0 0 7111, .split 2,
     .ext .unit 1 1 14 2 10 5 0 0 7947, .ext .unit 1 1 16 2 10 5 0 0 7805, .split 2, .split 0,
     .splitAt 5 890828, .split 4, .split 2, .split 3, .ext .unit 1 1 16 2 10 5 0 0 7792,
     .ext .unit 1 1 16 2 10 5 0 0 8000, .ext .unit 1 1 16 2 10 5 0 0 7833, .split 1,
     .ext .unit 1 1 16 2 10 5 0 0 7403, .ext .unit 1 1 16 2 10 5 0 0 7148,
     .ext .unit 1 1 16 2 3 5 0 15530 7580, .ext .unit 1 1 16 2 10 5 0 0 7947, .split 4,
     .ext .unit 1 1 16 2 10 5 0 0 7920, .ext .unit 1 1 16 2 10 5 0 0 7287, .split 2,
     .ext .unit 1 1 14 2 10 5 0 0 7239, .ext .unit 1 1 16 2 10 5 0 0 7085, .clamp, .split 2,
     .split 1, .split 0, .split 4, .split 3, .split 5, .split 5, .ext .corr 1 1 14 1 10 5 0 0 8226,
     .ext .corr 1 1 16 2 10 5 0 0 8226, .ext .unit 1 1 16 2 10 5 0 0 8226, .split 2,
     .ext .unit 1 1 16 2 10 5 0 0 8557, .ext .unit 1 1 16 2 10 5 0 0 8512, .split 3,
     .ext .unit 1 1 16 2 10 5 0 0 7613, .ext .unit 1 1 16 1 10 5 0 0 7899,
     .ext .unit 1 1 16 2 10 5 0 0 8504, .ext .unit 1 1 16 2 10 5 0 0 7720, .split 4, .split 3,
     .ext .unit 1 1 16 2 10 5 0 0 8052, .ext .unit 1 1 16 2 10 5 0 0 8383,
     .ext .unit 1 1 16 2 10 5 0 0 7512]
    (by decide +kernel)

private def leafBox_61 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88748874, 89999000,
   2500250, 3750374, 3750374, 5000500, (-378908), 1672111⟩

private theorem leafCert_61 : Certified leafBox_61 :=
  .of_steps []
    [.clamp, .split 2, .split 0, .split 1, .split 4, .split 3, .split 2, .split 5,
     .ext .corr 2 1 14 2 10 5 0 0 9553, .ext .unit 2 1 14 2 10 10 0 0 9553,
     .ext .unit 2 1 14 2 10 5 0 0 9496, .split 2, .ext .unit 2 1 14 2 10 10 0 0 10213,
     .ext .unit 2 1 14 2 10 5 0 0 10185, .split 3, .split 2, .ext .unit 2 1 14 2 3 5 0 0 8592,
     .ext .unit 2 1 14 2 10 5 0 0 8482, .ext .unit 2 1 14 1 10 5 0 0 9143, .split 4,
     .ext .unit 2 1 14 2 10 5 0 0 9321, .ext .unit 2 1 16 2 10 5 0 0 8255, .clamp, .split 4,
     .ext .unit 2 1 14 2 10 5 0 0 10107, .ext .unit 2 1 16 2 10 5 0 0 9029, .split 4, .split 3,
     .ext .unit 2 1 14 2 10 5 0 0 9389, .ext .unit 2 1 16 2 10 5 0 0 10156, .split 3,
     .ext .unit 2 1 16 2 10 5 0 0 8238, .ext .unit 2 1 16 2 10 5 0 0 8912]
    (by decide +kernel)

private def leafBox_62 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 88748874, 89999000,
   2500250, 3750374, 3750374, 5000500, (-378908), 1690464⟩

private theorem leafCert_62 : Certified leafBox_62 :=
  .of_steps []
    [.clamp, .split 0, .split 2, .split 1, .split 4, .split 0, .split 2, .split 3, .split 5,
     .ext .corr 1 2 14 2 10 5 0 0 7817, .ext .unit 1 2 14 2 10 10 0 0 7817,
     .ext .unit 1 2 14 2 10 10 0 0 8263, .ext .unit 1 2 14 2 10 5 0 0 7952,
     .ext .unit 1 2 14 2 10 5 0 0 8362, .clamp, .split 2, .ext .unit 1 2 14 2 10 5 0 0 7154,
     .ext .unit 1 2 16 2 10 5 0 0 7025, .split 4, .ext .unit 1 2 14 2 10 5 0 0 7640,
     .ext .unit 1 2 16 2 10 5 0 0 6491, .split 4, .split 3, .ext .unit 1 2 14 2 10 5 0 0 7528,
     .ext .unit 1 2 16 2 10 5 0 0 8028, .split 3, .ext .unit 1 2 16 2 10 5 0 0 6301,
     .ext .unit 1 2 16 2 10 5 0 0 6720, .split 2, .ext .unit 2 2 14 2 10 5 0 0 8192,
     .ext .unit 2 2 16 2 10 5 0 0 7983]
    (by decide +kernel)

private def leafBox_63 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   3750374, 4375436, 3750374, 4375436, (-378908), 381526⟩

private theorem leafCert_63 : Certified leafBox_63 :=
  .of_steps []
    [.split 0, .split 1, .split 2, .split 4, .clamp, .split 5, .split 0,
     .ext .det 1 1 14 1 10 10 0 0 9878, .ext .det 1 1 14 1 10 10 0 0 10127, .split 5, .split 2,
     .split 0, .ext .corr 1 1 14 1 10 10 0 0 9878, .ext .corr 1 1 14 1 10 10 0 0 10126,
     .ext .corr 1 1 14 1 10 10 0 0 10000, .split 3, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9778, .ext .corr 1 1 14 1 10 10 0 0 10020, .clamp,
     .ext .corr 1 1 14 1 10 10 0 13615 10000, .split 5, .split 0, .split 3,
     .ext .corr 1 1 14 1 10 5 0 0 9432, .split 1, .ext .corr 1 1 14 1 10 10 0 0 10000,
     .ext .corr 1 1 14 1 10 10 0 0 9730, .ext .corr 1 1 14 1 10 10 0 0 9894, .split 3, .split 1,
     .split 0, .split 5, .split 2, .ext .corr 1 1 14 1 10 10 0 0 9564,
     .ext .corr 1 1 14 1 10 10 0 0 9552, .split 5, .ext .corr 1 1 14 1 10 10 0 13615 9558, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 9564, .ext .corr 1 1 16 1 10 10 0 15370 9552, .split 2,
     .ext .corr 1 1 14 1 10 10 0 0 9808, .ext .corr 1 1 16 1 10 10 0 0 9798, .split 2,
     .ext .corr 1 1 14 1 10 10 0 0 9428, .ext .corr 1 1 16 1 10 10 0 0 9414, .split 5, .split 4,
     .clamp, .ext .corr 1 1 14 1 10 10 0 0 10000, .split 2, .split 0,
     .ext .corr 1 1 16 1 10 10 0 0 9743, .ext .corr 1 1 16 1 10 10 0 0 10012,
     .shep 5 1 1 14 1 10 10, .split 4, .clamp, .ext .corr 1 1 16 1 10 10 0 15370 10000, .split 2,
     .ext .unit 1 1 16 1 10 10 0 15370 9875, .shep 5 1 1 16 1 10 10, .split 4, .splitAt 3 3906638,
     .split 5, .ext .corr 1 1 14 1 5 5 0 0 9891, .ext .corr 1 1 14 2 10 10 0 0 9891, .clamp,
     .ext .corr 1 1 14 1 10 10 0 0 10000, .split 5, .split 3, .ext .corr 1 1 14 1 10 5 0 0 9524,
     .ext .corr 1 1 16 1 5 5 0 0 10000, .split 3, .split 1, .split 2, .split 4,
     .ext .corr 1 1 16 1 10 10 0 0 9782, .ext .corr 1 1 16 1 10 5 0 0 9535,
     .ext .corr 1 1 16 1 10 5 0 0 9648, .ext .corr 1 1 16 1 10 5 0 0 9392, .split 5,
     .shep 5 1 1 14 1 10 10, .shep 5 1 1 16 1 10 10, .split 2, .split 4, .clamp,
     .ext .corr 1 1 14 1 10 10 0 0 9492, .split 3, .ext .corr 1 1 14 1 10 10 0 0 9025,
     .ext .unit 1 1 16 1 10 10 0 0 9442, .split 3, .ext .unit 1 1 14 1 10 5 0 0 9242, .clamp,
     .shep 5 1 1 14 1 10 10, .split 1, .split 2, .split 4, .clamp,
     .ext .corr 1 1 14 1 10 10 0 0 10535, .split 3, .ext .corr 1 1 14 1 10 10 0 0 10069,
     .ext .unit 1 1 16 1 10 10 0 0 10591, .split 3, .ext .unit 1 1 14 1 10 5 0 0 10308, .clamp,
     .shep 5 1 1 14 1 10 10, .ext .unit 1 1 14 1 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_64 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   3750374, 4375436, 3750374, 4375436, 381526, 1141961⟩

private theorem leafCert_64 : Certified leafBox_64 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 2, .split 5, .split 0, .split 4, .clamp,
     .ext .corr 1 1 14 2 10 10 0 13682 9754, .split 1, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9771, .ext .corr 1 1 14 1 10 10 0 13615 10018,
     .ext .unit 1 1 14 1 10 10 0 0 9381, .split 2, .ext .unit 1 1 14 1 10 10 0 0 10269,
     .ext .unit 1 1 14 2 10 10 0 0 10271, .ext .unit 1 1 16 2 10 10 0 15437 10000, .split 0,
     .split 1, .split 3, .split 5, .split 2, .split 0, .ext .corr 1 1 16 2 10 10 0 15437 9772,
     .ext .corr 1 1 16 2 10 10 0 0 10018, .ext .corr 1 1 16 2 10 10 0 0 9890,
     .ext .unit 1 1 16 2 10 10 0 15437 9891, .clamp, .split 2, .ext .unit 1 1 16 2 10 10 0 0 10000,
     .shep 5 1 1 16 1 10 10, .ext .unit 1 1 16 2 10 10 0 0 9482,
     .ext .unit 1 1 16 2 10 10 0 0 10276, .split 2, .split 1, .split 0, .split 4, .split 2,
     .ext .unit 1 1 16 1 10 10 0 15370 9673, .ext .unit 1 1 16 1 10 10 0 15370 9663,
     .ext .unit 1 1 16 1 10 10 0 15370 9429, .ext .unit 1 1 16 1 10 10 0 0 10069,
     .ext .unit 1 1 16 1 10 10 0 0 9262, .split 2, .split 4, .split 3,
     .ext .unit 1 1 16 2 10 10 0 0 9534, .shep 5 1 1 16 1 10 10, .ext .unit 1 1 16 1 10 10 0 0 9382,
     .shep 5 1 1 16 1 10 10, .split 2, .ext .unit 1 1 16 2 10 10 0 15437 9774,
     .ext .unit 1 1 16 2 10 10 0 15437 9761, .clamp, .split 2,
     .ext .unit 1 1 16 1 10 10 0 15370 10000, .shep 5 1 1 16 1 10 10]
    (by decide +kernel)

private def leafBox_65 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   3750374, 4375436, 4375436, 5000500, (-378908), 1142327⟩

private theorem leafCert_65 : Certified leafBox_65 :=
  .of_steps []
    [.clamp, .split 1, .split 2, .split 0, .splitAt 5 223864, .split 4, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 9041, .split 2, .split 4, .ext .corr 1 1 14 1 10 5 0 0 9186,
     .split 0, .ext .corr 1 1 16 1 10 5 0 0 8806, .ext .corr 1 1 16 1 10 5 0 0 9036, .split 4,
     .ext .corr 1 1 16 1 10 5 0 0 9163, .ext .corr 1 1 16 1 10 5 0 0 8887, .split 5, .split 2,
     .ext .corr 1 1 16 1 10 5 0 0 9475, .ext .corr 1 1 16 1 10 5 0 0 9458, .split 2, .split 1,
     .split 0, .split 3, .ext .corr 1 1 16 1 10 10 0 0 9373, .ext .corr 1 1 16 1 10 10 0 0 9603,
     .ext .corr 1 1 16 1 10 10 0 0 9751, .ext .unit 1 1 16 1 10 10 0 0 9333, .split 3,
     .shep 5 1 1 14 1 10 10, .shep 5 1 1 16 1 10 10, .split 3, .split 2, .split 5,
     .ext .corr 1 1 16 1 10 5 0 0 8484, .split 4, .split 0, .ext .corr 1 1 16 1 10 5 0 0 8523,
     .ext .corr 1 1 16 1 10 5 0 0 8749, .ext .unit 1 1 16 1 10 5 0 0 8329, .split 5,
     .ext .corr 1 1 16 1 10 5 0 0 8438, .ext .unit 1 1 16 1 10 5 0 0 8438, .clamp, .split 2, .clamp,
     .split 5, .shep 5 1 1 16 1 10 10, .shep 5 1 1 16 1 10 10, .shep 5 1 1 16 1 4 10,
     .splitAt 5 525248, .split 4, .split 3, .split 4, .split 3, .split 2,
     .ext .unit 1 1 16 1 10 10 0 15370 9093, .ext .unit 1 1 16 1 10 10 0 0 9067,
     .ext .unit 1 1 16 1 10 10 0 15370 9274, .ext .unit 1 1 16 1 10 10 0 15370 8903,
     .ext .unit 1 1 16 1 10 10 0 15370 9467, .split 3, .ext .unit 1 1 16 1 10 5 0 15605 8462,
     .shep 5 1 1 16 1 10 10, .ext .unit 1 1 16 1 10 10 0 15370 8956, .split 4, .split 3,
     .ext .unit 1 1 16 1 10 5 0 0 9543, .ext .unit 1 1 16 1 10 10 0 0 10037,
     .ext .unit 1 1 16 1 10 5 0 0 9163, .split 0, .split 4, .split 3, .split 2, .splitAt 5 207698,
     .split 0, .ext .corr 1 1 16 1 10 5 0 0 8881, .ext .corr 1 1 16 1 10 5 0 0 9118,
     .ext .unit 1 1 16 1 10 5 0 0 8998, .ext .unit 1 1 16 1 10 5 0 0 8966, .split 2,
     .ext .unit 1 1 16 1 10 5 0 0 9441, .ext .unit 1 1 16 1 10 5 0 0 9422, .clamp, .split 3,
     .split 2, .ext .unit 1 1 16 1 10 5 0 0 8389, .ext .unit 1 1 16 1 10 5 0 0 8337,
     .shep 5 1 1 16 1 10 10, .split 5, .ext .unit 1 1 16 1 10 5 0 0 9423, .shep 5 1 1 16 1 10 10,
     .split 0, .split 2, .split 4, .split 3, .ext .unit 1 1 16 1 10 5 0 0 8492,
     .ext .unit 1 1 16 1 10 10 0 0 8885, .ext .unit 1 1 16 1 10 5 0 0 8055,
     .ext .unit 1 1 16 1 10 5 0 0 8294, .ext .unit 1 1 16 1 10 5 0 0 8834]
    (by decide +kernel)

private def leafBox_66 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   4375436, 5000500, 3750374, 5000500, (-378908), 1142662⟩

private theorem leafCert_66 : Certified leafBox_66 :=
  .of_steps []
    [.clamp, .split 2, .split 4, .clamp, .split 2, .clamp, .split 5, .shep 5 1 1 16 1 10 10,
     .shep 5 1 1 16 1 10 10, .ext .unit 1 1 16 1 10 10 0 0 10000, .clamp, .shep 5 1 1 16 1 10 10,
     .shep 5 1 1 16 1 10 10]
    (by decide +kernel)

private def leafBox_67 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   3750374, 5000500, 3750374, 5000500, (-378908), 1251695⟩

private theorem leafCert_67 : Certified leafBox_67 :=
  .of_steps []
    [.split 3, .split 4, .split 2, .split 3, .split 1, .split 0, .split 4, .split 5, .split 2,
     .ext .corr 1 1 14 2 5 5 0 0 10000, .ext .corr 1 1 16 2 5 5 0 0 10000, .split 5,
     .shep 5 1 1 14 2 10 10, .shep 5 1 1 16 2 10 10, .clamp, .split 2, .split 5,
     .ext .corr 1 1 16 1 10 5 0 0 9501, .shep 5 1 1 16 1 10 10, .ext .unit 1 1 16 2 10 5 0 0 9485,
     .ext .unit 1 1 16 2 10 5 0 0 10306, .ext .unit 1 1 16 2 10 5 0 0 9466, .clamp, .split 5,
     .shep 5 1 1 14 1 10 10, .shep 5 1 1 16 1 10 10, .split 3, .split 4, .split 2,
     .ext .unit 1 1 16 2 5 5 0 0 10000, .ext .unit 1 1 16 2 5 5 0 0 10000,
     .ext .unit 1 1 16 2 5 5 0 0 9439, .clamp, .shep 5 1 1 16 1 10 10, .clamp, .split 2, .split 4,
     .split 5, .shep 5 1 1 14 1 10 10, .shep 5 1 1 16 1 10 10, .shep 5 1 1 16 1 10 10,
     .shep 5 1 1 16 1 10 10, .clamp, .shep 5 1 1 16 1 10 10]
    (by decide +kernel)

private def leafBox_68 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 88748874, 89999000,
   3750374, 5000500, 3750374, 5000500, (-378908), 1281155⟩

private theorem leafCert_68 : Certified leafBox_68 :=
  .of_steps []
    [.split 3, .split 2, .split 4, .split 4, .ext .unit 1 2 14 2 10 10 0 0 8901,
     .ext .unit 1 2 16 1 10 10 0 0 8568, .ext .unit 1 2 16 1 10 5 0 0 7603, .split 5,
     .shep 5 1 1 14 1 10 10, .shep 5 1 1 14 1 10 10, .clamp, .shep 5 1 1 14 1 10 10]
    (by decide +kernel)

private def leafBox_69 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 88748874, 89999000,
   3750374, 5000500, 3750374, 5000500, (-378908), 1307532⟩

private theorem leafCert_69 : Certified leafBox_69 :=
  .of_steps []
    [.split 3, .split 1, .split 2, .split 4, .split 4, .ext .unit 2 1 14 2 10 10 0 0 11235,
     .ext .unit 2 1 16 1 10 10 0 0 11029, .clamp, .ext .unit 2 1 16 1 10 5 0 0 10088, .split 5,
     .shep 5 1 1 14 1 10 10, .shep 5 1 1 14 1 10 10, .split 2, .ext .unit 2 2 16 1 10 10 0 0 9375,
     .shep 5 1 1 14 1 10 10, .clamp, .shep 5 1 1 14 1 10 10]
    (by decide +kernel)

private def leafBox_70 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 89999000, 94999500,
   5000500, 10001000, 0, 10001000, (-3570500), 2860000⟩

private theorem leafCert_70 : Certified leafBox_70 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .split 4, .shep 5 1 1 16 1 10 5, .gram, .shep 0 1 1 7 1 5 14]
    (by decide +kernel)

private def leafBox_71 : BoxI :=
  ⟨97140000, 100000000, 94280000, 100000000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-3570500), 2860000⟩

private theorem leafCert_71 : Certified leafBox_71 :=
  .of_steps []
    [.split 1, .split 3, .split 2, .split 0, .split 1, .split 2, .split 0, .split 1, .split 2,
     .split 4, .ext .unit 3 1 11 3 5 13 0 0 14057, .split 3, .split 4, .clamp, .split 3,
     .ext .unit 3 1 14 2 3 14 0 0 2323, .shep 5 3 1 13 1 2 5, .gram, .clamp, .shep 5 3 1 13 1 2 5,
     .shep 0 3 1 5 1 1 10, .shep 0 3 1 5 1 1 10, .shep 0 4 1 5 1 1 10, .shep 0 3 1 5 1 1 10,
     .shep 0 3 2 5 1 1 10, .shep 0 4 1 5 1 1 10, .shep 0 3 1 6 1 1 5, .clamp, .shep 0 3 1 6 1 3 5,
     .shep 0 3 3 5 1 1 10]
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
   ⟨leafBox_66, leafCert_66⟩, ⟨leafBox_67, leafCert_67⟩, ⟨leafBox_68, leafCert_68⟩,
   ⟨leafBox_69, leafCert_69⟩, ⟨leafBox_70, leafCert_70⟩, ⟨leafBox_71, leafCert_71⟩]

/-- Certified intermediate sub-box 1.0 of the 6D Gram domain. -/
@[expose] def midBox1b0 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-2394409), 2135075⟩

theorem midCert_1_0 : Certified midBox1b0 :=
  .of_steps localSubs
    [.clamp, .split 1, .clamp, .split 5, .clamp, .splitAt 5 (-1254326), .sub 0, .sub 1, .clamp,
     .split 5, .splitAt 4 1250124, .clamp, .split 5, .split 0, .splitAt 2 86248624, .sub 2, .sub 3,
     .sub 4, .sub 5, .splitAt 2 86248624, .split 0, .split 5, .split 1, .sub 6, .sub 7, .sub 8,
     .sub 9, .split 0, .sub 10, .sub 11, .sub 12, .clamp, .splitAt 2 86248624, .clamp,
     .splitAt 5 (-107028), .sub 13, .clamp, .split 5, .sub 14, .sub 15, .sub 16]
    (by decide +kernel)

/-- Certified intermediate sub-box 1.1 of the 6D Gram domain. -/
@[expose] def midBox1b1 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 84998500, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2500250), 1763484⟩

theorem midCert_1_1 : Certified midBox1b1 :=
  .of_steps localSubs
    [.clamp, .split 1, .clamp, .splitAt 5 (-374324), .sub 17, .clamp, .splitAt 3 3750374, .clamp,
     .splitAt 2 86248624, .clamp, .splitAt 4 3750374, .clamp, .split 5, .split 0, .sub 18, .sub 19,
     .sub 20, .sub 21, .clamp, .splitAt 4 3750374, .clamp, .split 5, .split 0, .split 1, .sub 22,
     .sub 23, .sub 24, .sub 25, .clamp, .split 0, .clamp, .splitAt 5 540550, .split 1,
     .splitAt 4 4375436, .sub 26, .sub 27, .sub 28, .sub 29, .sub 30, .sub 31, .clamp,
     .splitAt 2 86248624, .clamp, .splitAt 3 3750374, .clamp, .split 1, .sub 32, .sub 33, .sub 34,
     .sub 35]
    (by decide +kernel)

/-- Certified intermediate sub-box 1.2 of the 6D Gram domain. -/
@[expose] def midBox1b2 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 87498750, 89999000,
   0, 2500250, 2500250, 5000500, (-2830936), 2456030⟩

theorem midCert_1_2 : Certified midBox1b2 :=
  .of_steps localSubs
    [.clamp, .splitAt 2 88748874, .clamp, .splitAt 5 (-284722), .sub 36, .clamp, .split 0, .sub 37,
     .sub 38, .sub 39]
    (by decide +kernel)

/-- Certified intermediate sub-box 1.3 of the 6D Gram domain. -/
@[expose] def midBox1b3 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   2500250, 5000500, 2500250, 5000500, (-378908), 2072986⟩

theorem midCert_1_3 : Certified midBox1b3 :=
  .of_steps localSubs
    [.clamp, .splitAt 3 3750374, .clamp, .splitAt 4 3750374, .clamp, .split 0, .clamp, .split 1,
     .clamp, .split 5, .splitAt 2 89373936, .split 4, .sub 40, .splitAt 5 210118, .sub 41, .split 3,
     .sub 42, .sub 43, .sub 44, .clamp, .split 4, .sub 45, .clamp, .splitAt 2 89373936, .sub 46,
     .sub 47, .sub 48, .sub 49, .clamp, .split 1, .clamp, .split 0, .clamp, .splitAt 2 89373936,
     .clamp, .splitAt 5 581484, .splitAt 4 4375436, .split 3, .sub 50, .split 1, .sub 51, .sub 52,
     .split 1, .split 3, .sub 53, .sub 54, .sub 55, .clamp, .splitAt 4 4375436, .sub 56, .sub 57,
     .clamp, .splitAt 4 4375436, .clamp, .split 3, .sub 58, .sub 59, .sub 60, .sub 61, .sub 62,
     .clamp, .split 0, .clamp, .split 1, .clamp, .splitAt 2 89373936, .clamp, .splitAt 3 4375436,
     .clamp, .splitAt 4 4375436, .clamp, .split 5, .sub 63, .sub 64, .sub 65, .sub 66, .sub 67,
     .sub 68, .sub 69]
    (by decide +kernel)

/-- Certified intermediate sub-box 1.4 of the 6D Gram domain. -/
@[expose] def midBox1b4 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 89999000, 94999500,
   5000500, 10001000, 0, 10001000, (-3570500), 2860000⟩

theorem midCert_1_4 : Certified midBox1b4 :=
  .of_steps localSubs
    [.sub 70]
    (by decide +kernel)

/-- Certified intermediate sub-box 1.5 of the 6D Gram domain. -/
@[expose] def midBox1b5 : BoxI :=
  ⟨97140000, 100000000, 94280000, 100000000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-3570500), 2860000⟩

theorem midCert_1_5 : Certified midBox1b5 :=
  .of_steps localSubs
    [.sub 71]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
