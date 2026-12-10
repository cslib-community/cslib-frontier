/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 0 for matched-pair Gaussian majorant

Shard 0 of 8: subdivision proofs for 4 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 64 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox0b0` ..
  `midBox0b3`: intermediate sub-boxes for shard 0.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_0_0` ..
  `midCert_0_3`: the intermediate sub-boxes of shard 0 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-2383877), (-1254308)⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.split 1, .split 3, .ext .unit 1 2 3 2 10 10 14607 0 8731, .clamp,
     .ext .unit 1 2 10 1 10 10 14757 0 8778, .ext .unit 1 3 4 2 10 10 13114 0 7951]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-1254308), (-689524)⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.split 1, .split 2, .split 5, .ext .corr 1 2 10 2 10 10 14891 0 8829,
     .ext .det 1 2 10 2 3 3 14322 0 8829, .split 4, .clamp, .ext .corr 1 2 10 3 10 10 12740 0 8855,
     .split 5, .ext .corr 1 2 10 2 10 10 14115 0 8938, .split 0,
     .ext .det 1 2 10 2 10 10 12584 0 8297, .ext .det 2 2 10 2 10 10 12865 0 8938, .split 4, .clamp,
     .ext .corr 1 3 10 3 10 10 13271 0 8001, .split 2, .split 5,
     .ext .corr 1 3 10 1 3 10 12905 0 7732, .ext .corr 1 3 10 2 3 10 12972 0 7732, .split 0,
     .split 5, .ext .corr 1 3 10 2 10 10 13114 0 7428, .ext .corr 1 3 10 2 10 10 13114 0 7428,
     .ext .corr 2 3 10 2 10 10 0 0 8173]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-689524), (-124740)⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.split 2, .split 1, .split 0, .split 5, .ext .det 1 2 10 2 3 3 14322 0 8521, .split 5,
     .ext .det 1 2 10 2 3 3 14322 0 8521, .split 4, .clamp, .int .det 1 2 10 3 3 3 14635 0 8553,
     .split 3, .split 4, .int .det 1 2 10 2 3 10 14607 0 8351, .ext .det 1 2 10 2 3 10 14607 0 8114,
     .split 4, .clamp, .ext .det 1 2 10 2 3 3 14322 0 8496, .split 2,
     .ext .det 1 2 10 1 3 3 14188 0 8338, .int .det 1 2 5 2 3 3 14791 0 8326, .split 5,
     .ext .det 2 2 10 2 3 3 14322 0 9173, .split 4, .clamp, .split 2, .split 0,
     .ext .det 2 2 3 2 3 3 14037 0 9019, .ext .det 2 2 3 2 3 3 14037 0 9376,
     .int .det 2 2 10 3 3 3 12737 0 9192, .split 3, .split 5, .ext .det 2 2 10 2 3 10 12723 0 8865,
     .split 4, .int .det 2 2 10 2 3 10 12723 0 8979, .int .det 2 2 10 2 3 10 12723 0 8728, .split 3,
     .split 4, .int .det 2 2 10 2 3 3 14322 0 9158, .int .det 2 2 10 2 3 3 12580 0 8902, .clamp,
     .int .det 2 2 5 1 3 3 12748 0 9114, .split 4, .clamp, .split 5,
     .ext .det 1 3 3 2 3 3 12687 0 8002, .split 3, .split 0, .int .det 1 3 3 3 3 3 12844 0 7711,
     .ext .det 2 3 3 3 3 3 13125 0 8284, .clamp, .int .det 1 3 10 2 3 3 12830 0 7983, .split 3,
     .split 5, .ext .det 1 3 10 2 3 10 12972 0 7653, .split 5, .ext .det 1 3 10 2 3 10 12972 0 7653,
     .split 4, .split 0, .int .det 1 3 10 2 3 10 12972 0 7508, .ext .det 2 3 10 2 3 10 13253 0 8072,
     .int .det 1 3 10 2 3 10 12972 0 7506, .split 5, .ext .det 1 3 10 1 3 3 12763 0 7869, .split 3,
     .split 4, .int .det 1 3 10 2 3 3 12830 0 7917, .int .det 1 3 10 2 3 3 12830 0 7643, .clamp,
     .int .det 1 3 5 1 3 3 12997 0 7810, .split 1, .split 4, .clamp, .split 5,
     .ext .det 1 2 10 3 10 10 12740 0 8855, .split 3, .int .det 1 2 10 3 10 10 12740 0 8829, .clamp,
     .int .det 1 2 10 3 10 10 12740 0 8843, .split 3, .split 5,
     .ext .det 1 2 10 2 3 10 12441 0 8501, .split 5, .ext .det 1 2 10 2 3 10 12441 0 8501, .split 4,
     .int .det 1 2 10 3 3 10 12598 0 8624, .split 0, .int .det 1 2 5 2 3 10 12676 0 8063,
     .int .det 2 2 5 2 3 10 0 0 8676, .split 5, .split 0, .ext .det 1 2 5 2 10 10 12818 0 8453,
     .ext .det 2 2 5 2 10 10 13099 0 9131, .split 4, .clamp, .split 0,
     .int .det 1 2 5 2 10 10 12818 0 8489, .int .det 2 2 5 2 10 10 0 0 9153, .split 4, .clamp,
     .int .det 1 2 5 2 10 10 12818 0 8650, .split 2, .int .det 1 2 5 2 3 10 12676 0 8544,
     .int .det 1 2 5 2 10 10 12818 0 8524, .split 0, .split 5,
     .ext .det 1 3 10 2 10 10 11337 0 7669, .split 5, .ext .det 1 3 10 2 10 10 11337 0 7669,
     .ext .det 1 3 10 3 10 10 0 0 7669, .ext .det 2 3 10 2 10 10 0 0 8258]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 84998500, 86248624,
   0, 1250124, 0, 1250124, (-124740), 440114⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.split 0, .split 5, .split 4, .clamp, .split 0, .int .det 1 2 3 3 3 3 7175 7175 8421, .split 2,
     .int .det 1 2 3 3 3 3 7175 7175 8708, .split 1, .int .det 1 0 3 3 3 3 7175 7175 8904,
     .int .det 1 2 3 3 3 3 6157 6157 8507, .split 0, .split 1, .clamp,
     .int .det 1 0 10 2 3 3 7161 7161 8558, .int .det 1 2 10 2 3 3 7161 7161 8170, .split 3,
     .split 2, .int .det 1 2 3 2 3 3 7019 7019 8632, .split 1,
     .int .det 1 0 10 3 3 3 7568 6318 8825, .int .det 1 2 10 3 3 3 6228 6228 8426, .split 4, .clamp,
     .int .det 1 2 10 2 3 3 7161 7161 8695, .split 2, .int .det 1 2 10 2 3 3 7161 7161 8658,
     .int .det 1 2 10 2 3 3 7161 7161 8655, .int .det 1 2 10 3 3 3 0 14635 8553, .split 5, .split 4,
     .clamp, .split 2, .split 1, .split 0, .int .det 2 0 3 3 3 3 7175 7175 9228, .split 2, .split 1,
     .int .det 2 0 3 3 3 3 7175 7175 9695, .split 3, .split 0, .int .det 2 0 3 3 3 3 7175 7175 9386,
     .int .det 2 0 3 3 3 3 6316 6316 9576, .clamp, .int .det 2 0 3 3 3 3 6316 6316 9485, .split 3,
     .int .det 2 0 3 3 3 3 6316 6316 9584, .clamp, .int .det 2 0 3 3 3 3 6316 6316 9590, .split 1,
     .split 3, .int .det 2 2 3 3 3 3 6297 6297 9086, .clamp, .int .det 2 2 3 3 3 3 6297 6297 9090,
     .int .det 2 2 3 3 3 3 6297 6297 8877, .split 1, .int .det 2 0 3 3 3 3 6316 6316 9404,
     .int .det 2 2 3 3 3 3 6297 6297 8985, .split 2, .split 3, .split 0, .split 0,
     .int .det 2 2 3 2 3 3 7019 7019 8866, .split 1, .int .det 2 0 3 2 3 3 7019 7019 9239, .split 2,
     .int .det 2 2 3 2 3 3 7019 7019 8821, .int .det 2 2 10 3 3 3 6368 6368 8819, .split 1,
     .split 2, .split 4, .split 0, .int .det 2 0 3 2 3 3 7019 7019 9446,
     .int .det 2 0 3 2 3 3 7019 7019 9637, .int .det 2 0 3 2 3 3 7019 7019 9482, .split 4, .split 0,
     .int .det 2 0 3 3 3 3 6316 6316 9445, .int .det 2 0 3 3 3 3 6316 6316 9636,
     .int .det 2 0 10 2 3 3 6309 6309 9479, .split 4, .int .det 2 2 3 3 3 3 6297 6297 9110,
     .int .det 2 2 10 2 3 3 6290 6290 9049, .split 1, .split 0, .split 3,
     .int .det 2 0 10 2 3 3 7161 7161 9194, .int .det 2 0 10 2 3 3 7161 7161 9212, .split 3,
     .split 2, .split 4, .int .det 2 0 10 2 3 3 7161 7161 9587,
     .int .det 2 0 10 2 3 3 7161 7161 9528, .split 4, .int .det 2 0 10 2 3 3 6309 6309 9587,
     .int .det 2 0 10 2 3 3 6309 6309 9527, .clamp, .int .det 2 0 10 2 3 3 7559 6309 9582, .split 3,
     .split 4, .split 0, .int .det 2 2 10 2 3 3 6290 6290 8805,
     .int .det 2 2 10 2 3 3 6290 6290 9155, .int .det 2 2 10 2 3 3 6290 6290 8914, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 8963, .split 3, .split 1, .split 4,
     .int .det 2 0 10 3 3 3 6387 6387 9351, .int .det 2 0 10 3 3 10 6459 6459 9290,
     .int .det 2 2 10 3 3 3 6368 6368 8901, .split 1, .split 3, .split 1,
     .int .det 2 0 10 3 3 3 6387 6387 9473, .int .det 2 0 10 3 3 3 6387 6387 9266, .clamp,
     .int .det 2 0 10 2 3 3 6309 6309 9391, .int .det 2 2 10 2 3 3 6290 6290 8968, .split 2,
     .int .det 2 2 10 3 3 3 0 12737 9192, .ext .det 2 2 10 3 3 3 0 12737 9192]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 86248624, 87498750,
   0, 1250124, 0, 1250124, (-124740), 440114⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.split 0, .split 5, .split 4, .clamp, .split 2, .int .det 1 2 10 3 3 3 6228 6228 8561,
     .ext .det 1 2 10 3 10 10 5138 5138 8561, .split 2, .split 1, .split 3,
     .int .det 1 0 10 3 3 10 6318 6318 8673, .split 0, .int .det 1 0 10 3 3 3 6247 6247 8590,
     .int .det 1 0 10 3 3 3 6247 6247 8886, .split 0, .int .det 1 2 10 3 3 10 6299 6299 8165,
     .ext .det 1 2 10 3 3 10 0 0 8444, .split 0, .int .det 1 2 10 3 10 10 5138 5138 8358,
     .ext .det 1 2 10 3 10 10 0 0 8644, .int .det 1 2 10 3 3 3 0 12456 8552, .split 5, .split 2,
     .int .det 2 2 10 3 3 3 0 0 9192, .ext .det 2 2 10 3 10 10 0 0 9191,
     .ext .det 2 2 10 3 3 3 0 12737 9192]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 84998500, 87498750,
   0, 1250124, 0, 1250124, (-124740), 440114⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.split 2, .split 0, .split 5, .split 1, .split 4, .clamp, .int .det 1 3 3 3 3 3 6422 6422 7954,
     .split 2, .split 0, .ext .det 1 3 10 2 3 3 7161 7161 7764, .split 3,
     .int .det 1 3 3 2 3 3 6344 6344 8011, .int .det 1 3 10 2 3 3 6415 6415 8062, .split 0,
     .int .det 1 3 10 3 3 3 6493 6493 7761, .ext .det 1 3 10 3 3 3 5669 5669 8027, .split 2,
     .int .det 1 3 3 2 3 3 6344 6344 7509, .ext .det 1 3 10 3 3 3 0 0 7509,
     .ext .det 1 3 10 3 3 3 0 12986 7729, .split 2, .split 1, .split 5, .split 4, .clamp,
     .int .det 2 3 3 3 3 3 6563 6563 8546, .split 3, .int .det 2 3 3 2 3 3 6484 6484 8462, .split 0,
     .int .det 2 3 10 2 3 3 6556 6556 8360, .ext .det 2 3 10 2 3 3 0 0 8694,
     .ext .det 2 3 10 3 3 3 0 13268 8537, .ext .det 2 3 10 3 3 3 0 0 8071,
     .ext .det 2 3 10 3 3 3 0 0 8306, .ext .det 1 3 10 3 10 10 0 0 8001]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 1250124, 0, 1250124, 440114, 1004970⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.split 5, .split 0, .int .det 1 3 10 3 3 3 0 14635 8151, .ext .det 2 3 10 3 3 3 0 13268 8760,
     .split 2, .ext .corr 1 3 10 3 3 3 0 12986 8440, .ext .corr 1 3 10 3 3 3 0 12986 8438]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, (-124740), 440114⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.split 3, .split 4, .split 5, .split 0, .split 2, .clamp, .empty,
     .int .det 1 2 10 2 3 10 7303 7303 8208, .split 3, .split 4, .split 1,
     .int .det 1 0 10 2 3 10 7303 7303 8721, .int .det 1 2 10 2 3 10 7303 7303 8317,
     .int .det 1 2 10 2 3 10 7303 7303 8423, .split 4, .int .det 1 2 10 2 3 3 7161 7161 8578,
     .int .det 1 2 10 2 3 3 7161 7161 8479, .ext .det 1 2 10 2 3 3 0 14322 8351, .split 5, .split 0,
     .int .det 1 2 10 2 2 10 7147 7147 7979, .split 3, .int .det 1 2 10 2 2 10 7147 7147 8235,
     .split 4, .int .det 1 2 10 2 3 10 7303 7303 8359, .int .det 1 2 10 2 3 10 7303 7303 8216,
     .ext .det 1 2 10 2 2 10 0 14293 8114, .split 4, .clamp, .split 5, .split 4, .clamp,
     .int .det 1 2 10 2 3 3 7161 7161 8510, .split 2, .int .det 1 2 10 2 3 3 7161 7161 8447,
     .int .det 1 2 10 2 3 3 7161 7161 8441, .ext .det 1 2 10 2 3 3 0 14322 8496, .split 5, .split 3,
     .split 4, .int .det 1 2 10 2 3 3 7161 7161 8324, .split 0,
     .int .det 1 2 5 2 3 3 7396 7396 8041, .int .det 1 2 5 2 3 3 7396 7396 8328, .split 4, .clamp,
     .int .det 1 2 5 2 3 3 7396 7396 8446, .int .det 1 2 5 1 3 3 7329 7329 8350, .split 3,
     .int .det 1 2 5 2 3 3 0 14791 8255, .int .det 1 2 5 2 3 3 0 14791 8426]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, (-124740), 440114⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 2, .split 3, .split 0, .split 1,
     .int .det 2 0 10 2 2 3 7004 7004 8999, .int .det 2 2 10 2 2 3 7004 7004 8578, .split 1,
     .split 2, .int .det 2 0 10 2 2 3 7004 7004 9357, .split 1,
     .int .det 2 0 10 2 3 10 6380 6380 9458, .int .det 2 0 10 2 3 10 6380 6380 9244, .split 3,
     .int .det 2 2 10 2 2 10 6283 6283 8911, .int .det 2 2 10 2 3 3 6290 6290 8927, .split 1,
     .split 0, .split 3, .int .det 2 0 10 2 3 3 7161 7161 9040,
     .int .det 2 0 10 2 3 3 7161 7161 9088, .split 4, .split 2,
     .int .det 2 0 10 2 3 3 7161 7161 9474, .int .det 2 0 10 2 3 3 6309 6309 9471,
     .int .det 2 0 10 2 3 3 7559 6309 9369, .split 4, .split 0,
     .int .det 2 2 10 2 3 3 7161 7161 8686, .int .det 2 2 10 2 3 3 6290 6290 9033,
     .int .det 2 2 10 2 3 3 6290 6290 8751, .split 3, .split 4,
     .int .det 2 2 10 3 3 10 6440 6440 8998, .int .det 2 2 10 2 3 10 6361 6361 8892, .split 4,
     .split 1, .int .det 2 0 10 2 3 3 6309 6309 9279, .int .det 2 2 10 2 3 3 6290 6290 8848,
     .int .det 2 2 10 2 3 10 6361 6361 8960, .split 2, .split 3, .split 4,
     .int .det 2 2 10 2 2 10 7147 7147 8785, .int .det 2 2 10 2 2 10 6283 6283 8641, .split 0,
     .int .det 2 2 10 2 2 3 7004 7004 8610, .split 1, .split 2,
     .int .det 2 0 10 2 2 3 7004 7004 9185, .int .det 2 0 10 2 3 10 6380 6380 9175,
     .int .det 2 2 10 2 2 3 6212 6212 8729, .split 3, .int .det 2 2 10 2 2 10 6283 6283 8691,
     .split 4, .int .det 2 2 10 2 3 10 6361 6361 8831, .int .det 2 2 10 2 3 10 6361 6361 8678,
     .split 4, .split 2, .ext .det 2 2 10 2 2 3 0 14009 8984, .int .det 2 2 10 2 3 3 0 12580 8973,
     .int .det 2 2 10 2 2 10 0 14293 8728, .split 4, .clamp, .split 5, .split 2, .split 3, .split 0,
     .int .det 2 2 10 2 3 3 7161 7161 8941, .split 1, .split 2,
     .int .det 2 0 10 2 3 3 7161 7161 9528, .int .det 2 0 10 2 3 3 6309 6309 9526,
     .int .det 2 2 10 2 3 3 6290 6290 9080, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9150, .split 4,
     .clamp, .int .det 2 2 10 2 3 3 6290 6290 9165, .split 1, .int .det 2 0 10 2 3 3 6309 6309 9319,
     .int .det 2 2 10 2 3 3 6290 6290 8875, .int .det 2 2 10 2 3 3 0 14322 9158, .split 5, .split 3,
     .split 2, .split 4, .split 3, .int .det 2 2 10 2 3 3 6290 6290 8940,
     .int .det 2 2 10 2 3 3 6290 6290 9024, .int .det 2 2 10 1 3 3 7094 7094 8832, .split 4,
     .split 0, .int .det 2 2 5 2 3 3 6407 6407 8792, .int .det 2 2 5 2 3 3 6407 6407 9156,
     .int .det 2 2 5 2 3 10 6479 6479 8813, .split 3, .split 2, .split 1,
     .int .det 2 0 5 1 3 3 6393 6393 9283, .int .det 2 2 5 1 3 3 6374 6374 8824,
     .int .det 2 2 5 2 3 3 6407 6407 9049, .clamp, .int .det 2 2 5 1 3 3 6374 6374 9100, .split 4,
     .clamp, .int .det 2 2 5 2 3 3 0 12815 9020, .split 3, .int .det 2 2 5 2 3 3 0 12815 8823,
     .int .det 2 2 5 1 3 3 0 12748 9033]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, 440114, 1004970⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.split 0, .clamp, .split 5, .ext .det 1 2 5 2 3 3 0 14791 8324,
     .ext .corr 1 2 5 2 3 3 0 14791 8324, .split 3, .split 5, .ext .det 2 2 10 2 2 3 0 14009 8865,
     .ext .corr 2 2 10 2 2 3 0 12424 8865, .split 5, .split 3, .ext .det 2 2 5 2 3 3 0 14791 9041,
     .clamp, .ext .det 2 2 5 2 3 3 0 14791 9114, .ext .corr 2 2 5 2 3 3 0 14791 9138]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 84998500, 86248624,
   0, 2500250, 1250124, 2500250, (-124740), 1004970⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.split 5, .split 3, .split 0, .split 5, .split 4, .split 1, .split 2, .split 3,
     .int .det 1 3 10 2 2 3 6337 6337 7715, .split 0, .ext .det 1 3 10 2 3 3 7161 7161 7634,
     .int .det 1 3 10 2 3 3 6415 6415 7898, .split 0, .int .det 1 3 10 2 3 10 6486 6486 7594,
     .int .det 1 3 10 2 3 10 6486 6486 7855, .int .det 1 3 10 2 3 3 6415 6415 7281, .split 1,
     .split 4, .int .det 1 3 10 2 3 10 6486 6486 7545, .int .det 1 3 10 2 2 10 6408 6408 7394,
     .int .det 1 3 10 2 2 10 6408 6408 7012, .split 4, .int .det 1 3 10 2 3 3 0 12830 7508,
     .int .det 1 3 10 2 2 10 0 12815 7246, .split 2, .split 1, .split 5, .split 0, .split 4,
     .split 3, .int .det 2 3 10 2 2 3 6477 6477 8136, .int .det 2 3 10 2 3 3 6556 6556 8192,
     .int .det 2 3 10 2 2 10 6548 6548 7898, .ext .det 2 3 10 2 2 3 0 0 8359,
     .ext .det 2 3 10 2 2 3 0 12954 8195, .ext .det 2 3 10 2 2 3 0 0 7710,
     .ext .det 2 3 10 2 3 10 0 0 7938, .split 4, .clamp, .split 5, .split 1, .split 2, .split 4,
     .clamp, .int .det 1 3 10 2 3 3 6415 6415 8168, .int .det 1 3 10 2 3 3 6415 6415 8095,
     .int .det 1 3 10 2 3 3 5669 5669 8147, .int .det 1 3 10 2 3 3 5669 5669 7678,
     .int .det 1 3 10 2 3 3 0 12830 7917, .split 0, .split 5, .split 3, .split 1, .split 2,
     .int .det 1 3 10 2 3 3 6415 6415 7610, .int .det 1 3 5 2 3 3 6532 6532 7592,
     .int .det 1 3 5 2 3 3 6532 6532 7132, .split 1, .split 2, .int .det 1 3 5 1 3 3 6499 6499 7761,
     .int .det 1 3 5 2 3 3 6532 6532 7751, .int .det 1 3 5 1 3 3 6499 6499 7276, .split 3,
     .int .det 1 3 5 2 3 3 0 13064 7370, .int .det 1 3 5 2 3 3 0 14314 7514, .split 2, .split 1,
     .split 5, .split 3, .int .det 2 3 10 2 3 3 6556 6556 8206,
     .int .det 2 3 5 1 3 3 6639 6639 8394, .int .det 2 3 5 2 3 3 0 13346 8291,
     .int .det 2 3 5 1 3 3 0 0 7781, .ext .det 2 3 5 2 3 3 0 0 8025, .split 3, .split 5,
     .ext .det 1 3 10 2 2 3 0 12673 7653, .ext .corr 1 3 10 2 2 3 0 12673 7653, .split 5, .split 4,
     .clamp, .ext .det 1 3 5 2 3 3 0 13064 7917, .split 5, .ext .det 1 3 5 2 3 3 0 13064 7718,
     .ext .corr 1 3 5 2 3 3 0 13064 7718, .split 1, .ext .corr 1 3 5 2 3 3 0 13064 8107,
     .ext .corr 1 3 5 2 3 3 0 13064 7624]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 86248624, 87498750,
   0, 2500250, 1250124, 2500250, (-124740), 1004970⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.split 5, .split 3, .split 0, .split 4, .split 5, .split 2, .split 3, .split 0,
     .int .det 1 2 10 3 3 10 6299 6299 8176, .int .det 1 2 10 3 3 10 6299 6299 8456, .split 1,
     .split 0, .int .det 1 0 10 2 3 10 7303 7303 8427, .int .det 1 0 10 2 3 10 6240 6240 8720,
     .int .det 1 2 10 2 3 10 6221 6221 8166, .split 3, .int .det 1 2 10 3 3 10 6299 6299 8298,
     .int .det 1 2 5 3 3 10 5138 5138 8359, .split 2, .int .det 1 2 10 3 3 10 0 12598 8334,
     .ext .det 1 2 5 3 3 10 0 12832 8321, .split 5, .split 2, .split 3,
     .int .det 1 2 10 2 3 10 6221 6221 8056, .split 4, .int .det 1 2 5 2 3 10 6338 6338 8186,
     .int .det 1 2 5 2 3 10 6338 6338 8033, .split 3, .int .det 1 2 5 3 3 10 6416 6416 8027,
     .int .det 1 2 5 2 3 10 6338 6338 8086, .split 2, .int .det 1 2 5 2 3 10 0 12676 8077,
     .ext .det 1 2 5 3 3 10 0 12832 8049, .split 2, .split 1, .split 0, .split 4,
     .int .det 2 0 10 3 3 10 0 0 9000, .int .det 2 0 5 2 3 10 0 0 8739,
     .ext .det 2 0 10 3 3 10 0 0 9236, .ext .det 2 2 10 3 3 10 0 0 8617,
     .ext .det 2 2 5 3 3 10 0 0 8817, .split 0, .split 4, .clamp, .split 5, .split 2, .split 4,
     .clamp, .int .det 1 2 5 2 3 3 6267 6267 8505, .split 0, .int .det 1 2 5 2 3 10 6338 6338 8290,
     .int .det 1 2 5 2 3 10 6338 6338 8586, .split 1, .int .det 1 0 5 2 10 10 5176 5176 8690,
     .ext .det 1 2 5 2 10 10 0 0 8278, .int .det 1 2 5 2 3 3 0 12534 8489, .split 3, .split 5,
     .split 2, .split 4, .int .det 1 2 5 2 3 10 6338 6338 8304,
     .int .det 1 2 5 2 3 10 6338 6338 8148, .split 1, .int .det 1 0 5 2 3 10 6357 6357 8418,
     .ext .det 1 2 5 2 3 10 0 0 7995, .int .det 1 2 5 2 3 10 0 13926 9459, .split 5, .split 2,
     .split 4, .clamp, .int .det 1 2 5 2 3 3 6267 6267 8436, .int .det 1 2 5 2 3 10 6338 6338 8331,
     .split 3, .int .det 1 2 5 2 10 10 6409 6409 8348, .clamp, .int .det 1 2 13 2 10 10 0 0 8378,
     .split 3, .int .det 1 2 5 2 3 10 0 12676 8355, .int .det 1 2 5 2 10 3 0 12932 8384, .split 2,
     .split 1, .split 0, .split 4, .clamp, .int .det 2 0 5 2 3 3 0 0 9188, .split 3,
     .int .det 2 0 5 2 3 10 0 0 8921, .split 2, .int .det 2 0 5 2 3 3 0 0 9145,
     .ext .det 2 0 5 2 3 3 0 0 9143, .ext .det 2 0 5 2 3 3 0 0 9558, .ext .det 2 2 5 2 3 3 0 0 8903,
     .ext .det 2 2 5 2 10 10 0 0 9129, .split 3, .split 5, .ext .det 2 2 5 3 3 10 0 13114 8828,
     .ext .corr 1 2 5 3 3 10 0 12832 8501, .split 0, .split 5, .split 5,
     .ext .det 1 2 5 2 3 3 0 14068 8450, .ext .det 1 2 5 2 3 3 0 14791 8453, .split 3,
     .ext .corr 1 2 5 3 3 3 0 12690 8366, .ext .corr 1 2 13 2 3 3 0 14182 8409, .split 2, .split 5,
     .split 3, .ext .det 2 2 5 2 3 3 0 12815 9028, .clamp, .int .corr 2 2 5 2 3 3 0 12815 9107,
     .ext .corr 2 2 5 2 3 3 0 14065 9329, .split 1, .split 3, .ext .corr 2 0 5 3 3 10 0 0 9240,
     .clamp, .ext .corr 2 0 13 2 3 3 0 0 9334, .ext .corr 2 2 5 3 3 3 0 0 8899]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 86248624, 87498750,
   0, 2500250, 1250124, 2500250, (-124740), 1004970⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.split 0, .split 2, .split 5, .split 3, .ext .det 1 3 10 3 3 10 0 0 7360, .split 3, .split 4,
     .ext .det 1 3 5 2 3 3 0 0 7627, .ext .det 1 3 5 2 3 10 0 0 7339, .clamp,
     .int .det 1 3 5 2 3 3 0 0 7501, .split 3, .split 5, .ext .det 1 3 5 3 3 10 0 13363 7360,
     .ext .corr 1 3 5 3 3 10 0 13363 7360, .split 5, .split 1, .ext .det 1 3 5 2 3 3 0 13064 7801,
     .ext .corr 1 3 5 2 3 3 0 0 7333, .ext .corr 1 3 5 2 3 3 0 13064 7571, .split 3,
     .ext .corr 1 3 5 3 3 10 0 0 7338, .split 1, .ext .corr 1 3 5 2 10 10 0 0 7792,
     .ext .corr 1 3 5 2 10 10 0 0 7321, .split 2, .ext .corr 2 3 5 2 3 10 0 0 8012,
     .ext .corr 2 3 5 3 3 10 0 0 7994]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 0, 2500250, 1004970, 2134680⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 5, .split 2, .split 5, .split 4, .ext .corr 1 3 10 3 3 3 0 15486 8440, .split 1,
     .ext .corr 1 2 5 2 2 3 0 14478 8627, .split 0, .ext .corr 1 3 5 2 2 3 0 14478 7460,
     .ext .unit 2 3 5 2 2 3 0 14478 8035, .ext .unit 1 3 5 3 3 3 0 15104 8403, .split 4, .clamp,
     .split 1, .ext .corr 1 2 5 10 3 3 0 12832 8855, .ext .corr 1 3 5 10 3 3 0 13363 8001, .split 1,
     .split 5, .split 3, .ext .corr 1 2 5 3 3 10 0 12832 8501, .split 0,
     .ext .corr 1 2 5 3 3 3 0 15104 8453, .split 1, .ext .corr 2 0 5 3 3 3 0 13009 9356,
     .ext .corr 2 2 5 3 3 3 0 12971 8901, .ext .unit 1 2 5 3 3 3 0 15104 8600, .split 3,
     .ext .unit 1 3 5 3 3 10 0 13363 7613, .split 3, .ext .unit 1 3 5 3 3 3 0 13221 7767,
     .ext .unit 1 3 13 2 3 3 0 13462 7785, .ext .unit 1 3 5 3 3 3 0 13221 8401]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2279868), (-273850)⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 3, .split 2, .split 4, .split 4, .clamp, .split 0, .schur true,
     .ext .det 2 1 5 1 3 3 14657 0 10445, .clamp, .ext .det 1 1 5 1 3 3 14657 0 9775, .clamp,
     .empty, .split 4, .splitAt 5 (-1218436), .split 0, .ext .unit 1 1 13 1 10 10 16023 0 9581,
     .ext .unit 2 1 5 1 10 10 15226 0 10477, .split 5, .split 4,
     .ext .corr 1 1 5 1 10 10 13976 0 10000, .ext .corr 1 1 13 1 10 10 14773 0 9528, .split 3,
     .split 0, .split 1, .ext .det 1 1 13 1 10 10 16023 0 9792, .split 4,
     .ext .det 1 2 13 1 10 10 13149 0 9182, .ext .det 1 2 13 1 10 10 13149 0 8706, .split 4,
     .ext .det 2 2 13 1 10 10 13431 0 10000, .ext .det 2 1 13 1 10 10 13149 0 9966, .clamp,
     .ext .det 1 1 6 1 10 10 14399 0 10504, .clamp, .split 0, .split 1, .clamp, .split 4,
     .ext .det 1 1 13 1 3 10 15738 0 9188, .ext .det 1 1 13 1 3 10 15738 0 8471, .split 4, .split 5,
     .ext .det 1 2 13 1 10 10 13149 0 8266, .ext .det 1 2 13 1 3 10 15738 0 8266, .clamp,
     .ext .det 1 2 13 1 3 10 15738 0 7477, .split 4, .split 5,
     .ext .corr 2 1 13 1 10 10 16023 0 9576, .split 3, .ext .det 2 1 6 1 3 10 13007 0 9346,
     .ext .det 2 1 13 1 10 10 13149 0 9851, .clamp, .split 3, .ext .det 2 1 13 1 3 10 13007 0 8566,
     .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 86248624,
   2500250, 3750374, 2500250, 5000500, (-273850), 1731478⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.clamp, .split 4, .split 0, .clamp, .split 1, .schur false, .split 3, .split 0, .schur false,
     .clamp, .split 4, .clamp, .int .det 1 2 5 1 3 3 7329 7329 9380,
     .int .det 1 2 13 1 3 3 7727 7727 8954, .clamp, .ext .det 1 2 13 1 3 3 0 15454 9127, .split 1,
     .clamp, .split 3, .split 1, .schur false, .clamp, .split 4, .clamp,
     .int .det 2 1 5 1 3 3 7329 7329 10661, .int .det 2 1 13 1 3 3 7727 7727 10238, .clamp,
     .ext .det 2 1 13 1 3 3 0 15454 10957, .splitAt 5 286620, .split 3, .split 4, .split 3,
     .split 4, .int .det 2 2 5 1 3 3 7329 7329 10000, .int .det 2 2 5 1 3 3 7329 7329 9805, .clamp,
     .int .det 2 2 5 1 3 3 7329 7329 10000, .split 2, .clamp, .int .det 2 2 5 1 3 3 0 14657 9565,
     .split 5, .split 3, .int .det 2 2 13 1 3 10 6644 6644 9446,
     .int .det 2 2 13 1 3 3 6573 6573 9640, .split 5, .split 3,
     .int .det 2 2 13 1 3 10 6644 6644 9446, .int .det 2 2 13 1 3 3 0 13146 9640,
     .ext .det 2 2 13 1 3 3 0 15454 9539, .splitAt 4 3437842, .clamp,
     .int .det 2 2 13 1 3 3 0 15454 10000, .clamp, .empty, .split 2, .schur false, .split 3,
     .split 0, .clamp, .ext .det 2 2 13 1 3 3 0 15454 9567, .clamp, .split 5, .split 4,
     .ext .det 2 2 13 1 3 3 0 15454 10236, .ext .corr 2 2 13 1 3 3 0 15454 9767,
     .ext .corr 2 2 13 1 3 3 0 15454 10016, .clamp, .split 5, .split 0,
     .ext .corr 2 2 13 1 3 3 0 15454 9758, .ext .corr 2 2 6 1 3 3 0 15454 10261,
     .ext .corr 2 2 13 1 3 3 0 15454 10000, .clamp, .split 2, .clamp, .empty, .split 4, .split 3,
     .split 0, .clamp, .ext .det 1 1 13 1 3 10 0 15738 8663, .split 1, .clamp,
     .ext .det 2 1 13 1 3 10 7869 7869 9909, .split 2, .clamp,
     .ext .corr 2 2 13 1 3 10 0 15738 8970, .split 5, .split 5, .split 3,
     .ext .det 2 2 13 1 3 10 0 13288 8850, .clamp, .empty, .ext .corr 2 2 13 1 3 10 0 15738 8938,
     .clamp, .split 3, .ext .corr 2 2 13 1 2 10 0 15425 8850, .ext .corr 2 2 13 1 3 3 0 15454 9034,
     .clamp, .ext .unit 1 1 13 1 3 3 0 15454 9434, .clamp, .ext .unit 1 1 13 1 2 10 0 15425 8524]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-273850), 706604⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 4, .clamp, .split 0, .clamp, .split 3, .clamp,
     .int .det 1 1 13 2 10 10 8078 8078 9716, .ext .det 1 1 13 1 10 10 8011 6761 9804, .split 1,
     .clamp, .split 3, .clamp, .int .det 1 1 13 2 10 10 6467 6467 10299,
     .ext .det 1 1 13 1 10 10 8011 8011 10413, .split 5, .split 3,
     .int .det 1 1 13 2 10 10 6467 6467 9900, .int .det 1 1 13 1 10 10 8934 6434 10000, .split 3,
     .clamp, .int .det 1 1 13 2 10 10 0 16157 9900, .clamp, .ext .det 1 1 13 1 10 10 0 16023 10000,
     .split 1, .clamp, .split 0, .schur false, .split 2, .schur false, .split 1, .clamp, .empty,
     .clamp, .split 3, .split 0, .clamp, .empty, .ext .det 1 1 13 1 10 10 8011 8011 9939,
     .ext .det 1 1 13 1 10 10 8011 8011 10337, .split 0, .clamp, .split 2, .schur false, .split 0,
     .clamp, .empty, .split 3, .ext .det 1 1 13 1 10 10 8011 6761 9128,
     .ext .det 1 1 13 1 10 10 8011 8011 9674, .split 3, .split 5, .split 5,
     .ext .det 1 1 13 1 10 10 16023 0 9527, .split 4, .split 2,
     .ext .det 1 1 13 1 3 10 7869 7869 9662, .int .det 1 1 13 1 10 10 6434 6434 9650,
     .ext .det 1 1 13 1 3 10 7869 7869 9390, .clamp, .split 5, .ext .det 1 1 13 1 3 10 0 15738 9527,
     .ext .det 1 1 13 1 3 10 0 15738 9527, .split 5, .split 4,
     .ext .det 1 1 13 1 10 10 7684 6434 10000, .ext .det 1 1 13 1 10 10 8934 6434 9853, .split 5,
     .split 3, .ext .det 1 1 13 1 10 10 0 16023 9866, .ext .det 1 1 13 1 10 10 0 17868 10000,
     .ext .corr 1 1 13 1 10 10 0 16023 10000]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-273850), 706604⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.split 5, .split 4, .clamp, .split 2, .split 3, .split 4,
     .int .det 1 2 13 1 10 10 6575 6575 9202, .int .det 1 2 13 1 3 10 6504 6504 9001, .clamp,
     .int .det 1 2 13 1 10 10 6575 6575 9169, .split 4, .clamp,
     .int .det 1 2 13 2 10 10 6608 6608 9194, .split 3, .split 0,
     .int .det 1 2 13 1 10 10 6575 6575 8810, .int .det 1 2 13 1 10 10 6575 6575 9161, .split 0,
     .int .det 1 2 13 1 10 10 6575 6575 8980, .int .det 1 2 13 1 10 10 6575 6575 9350, .split 3,
     .split 2, .split 0, .split 4, .int .det 1 2 13 1 3 10 7869 7869 8682, .split 1, .clamp, .empty,
     .ext .det 1 2 13 1 3 10 7869 7869 8202, .split 4, .split 3,
     .int .det 1 2 13 1 3 10 6504 6504 8949, .int .det 1 2 13 1 3 10 6504 6504 9122, .split 3,
     .int .det 1 2 13 1 3 10 6504 6504 8688, .int .det 1 2 13 1 3 10 7869 7869 8856, .split 1,
     .split 4, .split 3, .int .det 1 2 13 1 10 10 6575 6575 8953, .split 0,
     .int .det 1 2 13 1 10 10 6575 6575 8952, .int .det 1 2 13 1 10 10 6575 6575 9324, .split 5,
     .ext .det 1 2 13 1 3 10 6504 6504 8766, .split 3, .int .det 1 2 13 1 3 10 0 13007 8682,
     .ext .det 1 2 13 1 3 10 1250 13007 9044, .split 4, .split 3,
     .int .det 1 2 13 1 10 10 6575 6575 8516, .int .det 1 2 13 1 10 10 6575 6575 8685, .split 5,
     .ext .det 1 2 13 1 3 10 6504 6504 8312, .split 3, .ext .det 1 2 13 1 3 10 0 13007 8233,
     .ext .det 1 2 13 1 3 10 0 13007 8397, .split 2, .split 3, .split 4, .split 0,
     .ext .det 1 2 13 1 10 10 8011 8011 8945, .int .det 1 2 13 1 10 10 6575 6575 9327, .split 5,
     .ext .det 1 2 13 1 3 10 6504 6504 8862, .ext .det 1 2 13 1 3 10 0 15738 8862, .clamp,
     .ext .det 1 2 13 1 3 3 0 15454 9083, .split 4, .splitAt 3 3281576, .split 0,
     .int .det 1 2 13 1 10 10 6575 6575 8878, .int .det 1 2 13 1 10 10 6575 6575 9259, .clamp,
     .int .det 1 2 13 1 10 10 6575 6575 9106, .split 5, .split 1,
     .ext .det 1 2 13 1 10 10 6575 6575 9180, .ext .det 1 2 13 1 10 10 6575 6575 8700, .split 5,
     .split 3, .ext .det 1 2 13 1 10 10 0 13149 8829, .ext .det 1 2 13 1 10 10 0 13149 9066,
     .split 1, .ext .det 1 2 13 1 10 10 0 13149 9180, .ext .det 1 2 13 1 10 10 0 13149 8700,
     .split 4, .clamp, .split 5, .split 2, .ext .det 1 2 13 1 3 3 0 15454 9186, .split 3,
     .int .det 1 2 13 2 10 10 0 13216 9091, .ext .det 1 2 13 2 10 10 0 14466 9160,
     .ext .corr 1 2 13 2 3 3 0 14337 10256, .split 3, .split 5, .split 2, .split 3,
     .ext .det 1 2 13 1 3 10 0 15738 8648, .ext .det 1 2 13 1 3 10 0 15738 8810, .split 5, .split 1,
     .ext .det 1 2 13 1 3 10 0 15738 8906, .ext .det 1 2 13 1 3 10 0 13007 8458,
     .ext .corr 1 2 13 1 3 10 0 14488 9765, .split 3, .ext .corr 1 2 13 1 3 10 0 15738 8627,
     .ext .corr 1 2 13 1 3 10 0 15738 8793, .split 5, .split 4, .clamp,
     .ext .corr 1 2 13 1 3 3 0 15454 9124, .split 3, .ext .corr 1 2 13 1 3 10 0 15738 8846,
     .ext .corr 1 2 13 1 3 3 0 15454 9075, .split 3, .ext .corr 1 2 13 1 3 3 0 15454 8990,
     .ext .corr 1 2 13 1 3 3 0 15454 9075]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-273850), 706604⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.split 5, .split 3, .split 4, .split 2, .split 3, .split 4,
     .int .det 2 1 13 1 10 10 6575 6575 10868, .int .det 2 1 13 1 3 10 6504 6504 10668, .clamp,
     .int .det 2 1 13 1 10 10 6575 6575 10906, .split 4, .clamp,
     .int .det 2 1 13 2 10 10 6608 6608 10876, .split 3, .split 0,
     .int .det 2 1 13 1 10 10 6575 6575 10427, .int .det 2 1 13 1 10 10 6575 6575 10916, .split 0,
     .int .det 2 1 13 1 10 10 6575 6575 10665, .int .det 2 1 13 1 10 10 6575 6575 11188, .split 2,
     .split 1, .split 3, .int .det 2 1 13 1 3 10 7869 7869 10535, .split 0, .clamp, .empty,
     .int .det 2 1 13 1 3 10 7869 7869 11036, .split 4, .split 3,
     .int .det 2 1 13 1 3 10 6504 6504 10225, .int .det 2 1 13 1 3 10 6504 6504 10451, .split 3,
     .int .det 2 1 13 1 3 10 6504 6504 9966, .int .det 2 1 13 1 3 10 6504 6504 10187, .split 0,
     .split 4, .split 3, .int .det 2 1 13 1 10 10 6575 6575 10190, .split 1,
     .int .det 2 1 13 1 10 10 6575 6575 10640, .int .det 2 1 13 1 10 10 6575 6575 10201, .split 3,
     .int .det 2 1 13 1 3 10 6504 6504 9922, .split 1, .ext .det 2 1 13 1 10 10 8011 8011 10371,
     .int .det 2 1 13 1 10 10 6575 6575 9923, .split 4, .split 3,
     .int .det 2 1 13 1 10 10 6575 6575 10671, .int .det 2 1 13 1 10 10 6575 6575 10936, .split 3,
     .int .det 2 1 13 1 3 10 6504 6504 10394, .split 1, .int .det 2 1 13 1 10 10 6575 6575 10885,
     .int .det 2 1 13 1 10 10 6575 6575 10415, .clamp, .split 2, .split 3, .split 4, .split 0,
     .ext .det 2 1 13 1 10 10 8011 8011 10690, .int .det 2 1 13 1 10 10 6575 6575 11235, .split 5,
     .ext .det 2 1 13 1 3 10 6504 6504 10686, .ext .det 2 1 13 1 3 10 0 15738 10686, .clamp,
     .ext .det 2 1 13 1 3 3 0 15454 11009, .split 4, .splitAt 3 3281576, .split 0,
     .int .det 2 1 13 1 10 10 6575 6575 10626, .ext .det 2 1 13 1 10 10 6575 6575 11170, .clamp,
     .int .det 2 1 13 1 10 10 6575 6575 10982, .split 5, .split 0,
     .ext .det 2 1 13 1 10 10 6575 6575 10575, .ext .det 2 1 13 1 10 10 6575 6575 11142, .split 3,
     .split 5, .ext .det 2 1 13 1 10 10 0 13149 10682, .ext .det 2 1 13 1 10 10 0 13149 10682,
     .split 5, .ext .det 2 1 13 1 10 10 0 13149 11030, .ext .det 2 1 13 1 10 10 0 13149 11030,
     .split 3, .split 4, .split 5, .split 2, .ext .det 2 1 13 1 3 3 0 15454 10886, .split 3,
     .int .det 2 1 13 2 10 10 0 13216 10773, .ext .det 2 1 13 2 10 10 0 14466 10917,
     .ext .corr 2 1 13 2 3 3 0 14337 9902, .split 5, .split 2, .split 1,
     .ext .det 2 1 13 1 3 10 0 18007 10647, .ext .det 2 1 13 1 3 10 0 15738 10206, .split 5,
     .split 0, .ext .det 2 1 13 1 3 10 0 15738 10170, .ext .det 2 1 13 1 3 10 0 13007 10661,
     .ext .corr 2 1 13 1 3 10 0 14488 10661, .split 3, .ext .corr 2 1 13 1 3 10 0 15738 10305,
     .ext .corr 2 1 13 1 3 10 0 15738 10542, .clamp, .split 5, .split 4, .clamp,
     .ext .corr 2 1 13 1 3 3 0 15454 10960, .split 3, .ext .corr 2 1 13 1 3 10 0 15738 10684,
     .ext .corr 2 1 13 1 3 3 0 15454 11019, .split 3, .ext .corr 2 1 13 1 3 3 0 15454 10826,
     .ext .corr 2 1 13 1 3 3 0 15454 11019]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-273850), 706604⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.split 4, .clamp, .split 5, .split 4, .clamp, .split 2,
     .int .det 2 2 13 1 10 10 6715 6715 10000, .int .det 2 2 13 2 10 10 6749 6749 10000, .split 2,
     .split 3, .int .det 2 2 13 1 3 10 6644 6644 9787, .int .det 2 2 13 1 10 10 6715 6715 10000,
     .split 3, .int .det 2 2 13 1 10 10 6715 6715 9772, .split 0,
     .int .det 2 2 13 1 10 10 6715 6715 9769, .ext .det 2 2 13 1 10 10 0 0 10247, .split 5,
     .split 4, .clamp, .int .det 2 2 13 2 3 3 0 13213 10000, .split 2,
     .int .det 2 2 13 1 3 3 0 13146 9889, .split 0, .int .det 2 2 13 2 10 10 0 13498 9658,
     .ext .det 2 2 13 2 10 10 0 0 10120, .split 2, .ext .corr 2 2 13 1 3 3 0 15454 10000, .split 3,
     .ext .corr 2 2 6 2 3 10 0 13355 9890, .ext .corr 2 2 13 2 10 10 0 13498 10000, .split 5,
     .split 3, .split 2, .split 4, .split 3, .int .det 2 2 13 1 3 10 6644 6644 9544, .split 0,
     .int .det 2 2 13 1 3 10 6644 6644 9529, .int .det 2 2 13 1 3 10 6644 6644 9992, .split 3,
     .int .det 2 2 13 1 3 10 6644 6644 9270, .split 0, .int .det 2 2 13 1 3 10 6644 6644 9253,
     .int .det 2 2 13 1 3 10 6644 6644 9706, .split 1, .split 0, .split 2, .split 4,
     .int .det 2 2 13 1 10 10 6715 6715 9639, .split 0, .int .det 2 2 13 1 3 10 6644 6644 9254,
     .ext .det 2 2 13 1 3 10 0 0 9466, .ext .det 2 2 13 1 10 10 0 0 9485,
     .ext .det 2 2 13 1 10 10 0 0 9953, .ext .det 2 2 13 1 10 10 0 0 9229, .split 2, .split 3,
     .split 4, .split 0, .int .det 2 2 13 1 10 10 6715 6715 9760,
     .int .det 2 2 13 1 10 10 6715 6715 10257, .split 2, .clamp,
     .ext .det 2 2 13 1 3 10 0 13288 9718, .split 0, .ext .det 2 2 13 1 3 10 6644 6644 9473,
     .ext .det 2 2 13 1 3 10 0 0 9960, .clamp, .ext .det 2 2 13 1 3 3 1250 13146 9746, .split 0,
     .split 1, .split 2, .split 3, .split 4, .ext .det 2 2 13 1 10 10 6715 6715 10000,
     .ext .det 2 2 13 1 10 10 6715 6715 9709, .clamp, .ext .det 2 2 13 1 10 10 6715 6715 10000,
     .ext .det 2 2 13 1 10 10 0 0 10000, .ext .det 2 2 13 1 10 10 0 0 9493,
     .ext .corr 2 2 13 1 10 10 0 0 10270, .split 3, .split 5, .split 2, .split 5, .split 0,
     .ext .det 2 2 13 1 3 10 0 13288 9295, .ext .det 2 2 13 1 3 10 0 13288 9739,
     .ext .corr 2 2 13 1 3 10 0 14538 9739, .split 1, .split 5,
     .ext .det 2 2 13 1 3 10 0 14538 9494, .ext .corr 2 2 13 1 3 10 0 14538 9494, .split 4,
     .ext .corr 2 2 13 1 3 10 0 0 9376, .ext .corr 2 2 13 1 3 10 0 0 9072, .split 5,
     .ext .corr 2 2 13 1 3 10 0 14488 9603, .ext .corr 2 2 13 2 3 10 0 14622 9475, .split 5,
     .split 3, .split 2, .split 4, .ext .corr 2 2 13 1 3 3 0 15454 10000,
     .ext .corr 2 2 13 1 3 3 0 15454 9713, .split 5, .ext .corr 2 2 13 1 10 10 0 14681 9610,
     .ext .corr 2 2 13 1 10 10 0 13431 9850, .clamp, .split 0, .ext .corr 2 2 13 1 3 3 0 15454 9744,
     .split 2, .ext .corr 2 2 13 1 3 3 0 13146 10274, .ext .corr 2 2 13 1 10 10 0 0 10280, .split 3,
     .split 4, .ext .corr 2 2 13 1 3 3 0 15454 10000, .ext .corr 2 2 13 1 3 10 0 15738 9702, .clamp,
     .ext .corr 2 2 13 1 3 3 0 15454 10000]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, 706604, 1687061⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 5, .split 3, .split 4, .split 5, .split 0, .ext .corr 1 1 13 2 3 3 0 15587 9599,
     .split 1, .ext .corr 2 1 13 2 3 3 0 15587 10891, .ext .corr 2 2 13 2 3 3 0 15587 10000,
     .ext .unit 1 1 13 2 3 3 0 15587 10000, .split 5, .split 0,
     .ext .corr 1 1 13 1 3 10 0 15738 9141, .split 4, .ext .corr 2 1 13 2 3 3 0 15587 10099,
     .ext .unit 2 1 13 1 3 10 0 15738 9824, .ext .unit 1 1 13 2 3 3 0 15587 9528, .clamp, .split 0,
     .ext .unit 1 1 13 1 3 3 0 15454 9560, .ext .unit 2 1 13 1 3 3 0 15454 10504,
     .ext .unit 1 1 13 2 3 3 0 15587 10000]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, (-273850), 583924⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 4, .split 1, .split 0, .schur false, .clamp, .split 3,
     .ext .det 1 1 13 1 3 10 7869 7869 9366, .clamp, .split 3,
     .ext .det 1 1 13 1 3 10 7869 7869 9703, .ext .corr 1 1 13 1 10 10 8011 8011 9983, .split 0,
     .clamp, .split 3, .ext .det 1 1 13 1 3 10 7869 7869 8568, .clamp, .split 3,
     .ext .det 1 1 13 1 3 10 7869 7869 8851, .ext .corr 1 1 13 1 10 10 8011 8011 9084, .split 3,
     .split 5, .split 3, .ext .det 1 1 13 1 3 10 7869 7869 8837,
     .ext .det 1 1 13 1 3 10 7869 7869 9023, .clamp, .split 5, .ext .det 1 1 13 1 3 10 0 15738 8926,
     .ext .corr 1 1 13 1 3 10 0 15738 8926, .clamp, .split 5, .split 4,
     .ext .det 1 1 13 1 10 4 8011 8011 9541, .ext .det 1 1 13 1 3 10 7869 7869 9188, .split 5,
     .split 3, .ext .det 1 1 13 1 3 10 0 15738 9244, .ext .corr 1 1 14 1 3 10 0 17232 9507,
     .ext .corr 1 1 14 1 3 10 0 17232 9369, .split 3, .split 1, .clamp,
     .ext .det 1 1 13 1 3 10 7869 7869 8459, .split 0, .clamp,
     .ext .det 1 1 13 1 3 10 7869 7869 7831, .splitAt 5 94000, .split 4,
     .ext .det 1 1 13 1 3 10 7869 7869 8376, .ext .det 1 1 13 1 3 5 6480 6480 7951, .split 4,
     .ext .corr 1 1 13 1 3 10 0 15738 8376, .split 2, .clamp,
     .ext .det 1 1 13 1 3 10 6363 6363 7990, .ext .corr 1 1 14 1 3 10 0 17232 7911, .split 4,
     .clamp, .split 5, .split 3, .ext .corr 1 1 14 1 3 10 0 17232 8719, .clamp, .empty,
     .ext .corr 1 1 14 1 3 10 0 17232 8834, .clamp, .ext .corr 1 1 14 1 3 10 0 17232 8405]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 3750374, 4375436, (-273850), 583924⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.split 5, .split 3, .split 2, .split 4, .split 3, .ext .det 1 2 13 1 3 10 7869 7869 8225,
     .ext .det 1 2 13 1 3 10 7869 7869 8379, .split 0, .ext .det 1 2 13 1 3 10 7869 7869 7811,
     .ext .det 1 2 13 1 3 10 7869 7869 8137, .split 4, .split 5,
     .ext .det 1 2 13 1 3 10 6504 6504 8227, .split 5, .split 1,
     .ext .det 1 2 13 1 3 10 6504 6504 8458, .ext .det 1 2 13 1 3 10 6504 6504 7989,
     .ext .det 1 2 13 1 3 10 0 15507 8400, .split 5, .ext .det 1 2 13 1 3 10 6504 6504 7871,
     .split 5, .split 0, .ext .det 1 2 13 1 3 10 7869 7869 7712,
     .ext .det 1 2 13 1 3 10 0 13007 8039, .ext .det 1 2 13 1 3 10 0 15738 7871, .split 2, .clamp,
     .split 3, .ext .det 1 2 13 1 3 10 0 15738 8395, .clamp, .empty, .split 4, .split 1, .split 5,
     .ext .det 1 2 13 1 10 10 6575 6575 8857, .split 5, .split 0,
     .ext .det 1 2 13 1 10 10 6575 6575 8667, .ext .det 1 2 13 1 10 10 6575 6575 9059,
     .ext .det 1 2 13 1 10 10 0 16023 8857, .split 5, .ext .det 1 2 13 1 10 10 6575 6575 8362,
     .split 3, .ext .det 1 2 13 1 3 10 6504 6504 8257, .split 0,
     .ext .det 1 2 13 1 10 10 6575 6575 8290, .ext .det 1 2 13 1 10 10 6575 6575 8675, .split 3,
     .split 0, .ext .det 1 2 13 1 3 10 7869 7869 7963, .split 1,
     .ext .det 1 2 13 1 3 10 6504 6504 8575, .ext .det 1 2 13 1 3 10 6504 6504 8059, .clamp,
     .split 1, .ext .corr 1 2 14 1 3 10 0 13754 8612, .ext .corr 1 2 14 1 3 10 0 13754 8090,
     .split 3, .split 5, .split 4, .split 3, .ext .det 1 2 13 1 3 10 0 15738 8188,
     .ext .corr 1 2 13 1 3 10 0 15738 8346, .split 3, .ext .corr 1 2 13 1 3 10 0 15738 7850,
     .ext .corr 1 2 13 1 3 10 0 15738 8001, .split 4, .ext .corr 1 2 13 1 3 10 0 15738 8264,
     .ext .corr 1 2 13 1 3 10 0 15738 7922, .split 5, .split 4, .split 3,
     .ext .corr 1 2 13 1 3 10 0 15738 8533, .ext .corr 1 2 13 1 3 10 0 15738 8753, .split 0,
     .ext .corr 1 2 13 1 3 10 0 15738 8103, .split 1, .ext .corr 1 2 13 1 3 10 0 15738 8727,
     .split 5, .ext .corr 1 2 13 1 3 10 0 15738 8208, .ext .corr 1 2 14 1 3 10 0 17232 8208,
     .split 2, .ext .corr 1 2 13 1 3 10 0 15738 8495, .split 4, .split 3,
     .ext .corr 1 2 14 1 3 10 0 13754 8504, .ext .corr 1 2 14 1 3 10 0 17232 8732, .split 3,
     .ext .corr 1 2 14 1 3 10 0 13754 8136, .ext .corr 1 2 14 1 3 10 0 17232 8354]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 4375436, 5000500, (-273850), 583924⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.split 3, .split 5, .split 2, .clamp, .split 0, .ext .corr 1 2 13 1 3 10 0 15738 7245,
     .ext .corr 1 2 13 1 3 10 0 15738 7555, .split 4, .split 5,
     .ext .det 1 2 13 1 3 10 6504 6504 7470, .split 5, .split 0,
     .ext .det 1 2 13 1 3 10 7869 7869 7315, .ext .det 1 2 13 1 3 10 0 15738 7632,
     .ext .corr 1 2 13 1 3 10 0 15738 7470, .split 2, .clamp, .ext .corr 1 2 13 1 3 10 0 13007 7058,
     .split 3, .ext .corr 1 2 13 1 3 5 6621 6621 6901, .clamp,
     .ext .corr 1 2 14 1 3 10 0 13754 7041, .split 5, .split 4, .split 0,
     .ext .corr 1 2 13 1 3 10 0 15738 7383, .ext .corr 1 2 13 1 3 10 0 15738 7699, .split 5,
     .ext .corr 1 2 13 1 3 10 0 15738 7100, .ext .corr 1 2 14 1 3 10 0 17232 7100, .split 4,
     .ext .corr 1 2 13 1 3 10 0 15738 7537, .ext .unit 1 2 14 1 3 10 0 17232 7100, .clamp, .split 2,
     .clamp, .empty, .split 2, .clamp, .ext .unit 1 2 14 1 3 10 0 17232 7624, .split 4, .split 3,
     .split 5, .split 1, .ext .corr 1 2 14 1 3 10 0 13754 7951,
     .ext .corr 1 2 14 1 3 10 0 13754 7418, .ext .unit 1 2 14 1 3 10 0 17232 7689, .clamp,
     .ext .unit 1 2 14 1 3 10 0 13754 7899, .clamp, .ext .unit 1 2 14 1 3 10 0 13754 7301]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, (-273850), 155036⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 4, .split 3, .split 2, .split 4, .split 3, .ext .det 2 1 13 1 3 10 7869 7869 9904,
     .ext .det 2 1 13 1 3 10 7869 7869 10124, .split 3, .ext .det 2 1 13 1 3 10 6504 6504 9586,
     .ext .det 2 1 13 1 3 10 7869 7869 9799, .split 4, .split 5,
     .ext .det 2 1 13 1 3 10 6504 6504 9957, .split 3, .ext .det 2 1 13 1 3 10 7754 6504 10083,
     .split 2, .ext .det 2 1 13 1 3 10 6504 6504 10091, .ext .det 2 1 13 1 3 10 6504 6504 10067,
     .split 5, .ext .det 2 1 13 1 3 10 6504 6504 9611, .split 5,
     .ext .det 2 1 13 1 3 10 7754 6504 9850, .ext .det 2 1 13 1 3 10 0 15507 9850, .split 2, .clamp,
     .split 3, .ext .det 2 1 13 1 3 10 0 15738 10225, .clamp, .empty, .split 4, .split 3, .split 5,
     .ext .det 2 1 13 1 10 10 6575 6575 10360, .split 5, .ext .det 2 1 13 1 3 10 6504 6504 10360,
     .ext .det 2 1 13 1 3 10 0 13007 10360, .split 2, .clamp,
     .ext .det 2 1 13 1 10 10 0 13149 10699, .split 0, .ext .det 2 1 13 1 10 10 6575 6575 10417,
     .ext .det 2 1 13 1 10 10 6575 6575 11001, .split 3, .split 1,
     .ext .det 2 1 13 1 3 10 7869 7869 10248, .split 0, .ext .det 2 1 13 1 3 10 6504 6504 9504,
     .ext .det 2 1 13 1 3 10 6504 6504 10009, .clamp, .split 0,
     .ext .corr 2 1 14 1 3 10 0 13754 10055, .ext .corr 2 1 14 1 3 10 0 13754 10621, .split 3,
     .split 2, .clamp, .split 4, .ext .det 2 1 13 1 3 10 7869 7869 9329, .clamp, .empty, .split 4,
     .split 5, .ext .det 2 1 13 1 3 10 6504 6504 9224, .split 5,
     .ext .det 2 1 13 1 3 10 5254 9004 9456, .ext .det 2 1 13 1 3 10 1250 13007 9456, .split 3,
     .ext .det 2 1 13 1 3 5 7871 6621 8910, .clamp, .ext .corr 2 1 14 1 3 10 0 13754 8899, .clamp,
     .split 2, .clamp, .empty, .split 4, .split 3, .ext .corr 2 1 14 1 3 10 1250 13754 9858, .clamp,
     .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, 155036, 583924⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.split 4, .split 3, .split 5, .split 2, .split 3, .ext .det 2 1 13 1 3 10 0 15738 9749,
     .ext .corr 2 1 13 1 3 10 0 15738 9966, .split 4, .split 3,
     .ext .det 2 1 13 1 3 10 0 13007 9845, .ext .corr 2 1 13 1 3 10 0 15738 10079, .split 3,
     .ext .corr 2 1 13 1 3 10 0 15738 9503, .ext .corr 2 1 13 1 3 10 0 15738 9729, .split 3,
     .ext .corr 2 1 13 1 3 10 0 15738 9715, .ext .corr 2 1 13 1 3 10 0 15738 9939, .split 5,
     .split 4, .split 3, .ext .corr 2 1 13 1 3 10 0 15738 10374,
     .ext .corr 2 1 13 1 3 10 0 15738 10700, .split 1, .ext .corr 2 1 13 1 3 10 0 15738 10428,
     .split 0, .ext .corr 2 1 13 1 3 10 0 15738 9672, .split 5,
     .ext .corr 2 1 13 1 3 10 0 15738 10194, .ext .corr 2 1 14 1 3 10 0 17232 10194, .split 4,
     .ext .corr 2 1 13 1 3 10 0 15738 10530, .split 3, .ext .corr 2 1 14 1 3 10 0 17232 10028,
     .ext .corr 2 1 14 1 3 10 0 17232 10343, .split 3, .split 5, .split 2,
     .ext .corr 2 1 13 1 3 10 0 15738 9135, .split 4, .ext .corr 2 1 13 1 3 10 0 14488 9456,
     .split 3, .ext .corr 2 1 14 1 3 10 0 13754 8692, .ext .corr 2 1 14 1 3 10 0 13754 8899,
     .split 4, .ext .corr 2 1 13 1 3 10 0 15738 9279, .ext .corr 2 1 13 1 2 10 0 15425 8929,
     .split 2, .clamp, .empty, .split 4, .split 5, .split 3, .ext .corr 2 1 14 1 3 10 0 16254 9858,
     .ext .corr 2 1 14 1 3 10 0 16254 9911, .ext .unit 2 1 14 1 3 10 0 17232 9747, .clamp,
     .ext .unit 2 1 14 1 3 10 0 17232 9289]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 3750374, 4375436, (-273850), 583924⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.split 5, .split 3, .split 2, .split 4, .split 3, .ext .det 2 2 13 1 3 10 6644 6644 8961,
     .ext .det 2 2 13 1 3 10 7894 6644 9385, .split 3, .ext .det 2 2 13 1 3 10 6644 6644 8615,
     .clamp, .ext .det 2 2 13 1 3 10 0 13288 8802, .split 1, .split 0, .split 2, .split 3,
     .ext .det 2 2 13 1 3 10 6644 6644 8777, .ext .det 2 2 13 1 3 10 6644 6644 8970,
     .ext .det 2 2 13 1 3 10 0 0 8827, .ext .det 2 2 13 1 3 10 0 0 9285,
     .ext .det 2 2 13 1 3 10 0 0 8541, .split 2, .clamp, .split 4, .split 3,
     .ext .det 2 2 13 1 3 10 0 13288 9389, .clamp, .empty, .clamp, .empty, .split 1, .split 0,
     .split 2, .split 4, .split 0, .ext .det 2 2 13 1 10 10 6715 6715 9398,
     .ext .det 2 2 13 1 10 10 0 0 9636, .clamp, .ext .corr 2 2 13 1 3 10 0 13288 9141,
     .ext .corr 2 2 13 1 10 10 0 0 9307, .ext .corr 2 2 13 1 10 10 0 0 9827,
     .ext .corr 2 2 13 1 10 10 0 0 9012, .split 3, .split 5, .split 2, .split 4, .split 1,
     .ext .det 2 2 13 1 3 10 0 13288 9302, .ext .corr 2 2 13 1 3 10 0 13288 8801,
     .ext .corr 2 2 13 1 3 10 0 14538 8919, .split 1, .split 0, .split 4,
     .ext .det 2 2 13 1 3 10 0 13288 9025, .ext .corr 2 2 13 1 3 10 0 13288 8662,
     .ext .corr 2 2 13 1 3 10 0 0 9285, .split 0, .ext .corr 2 2 13 1 3 10 0 0 8342,
     .ext .corr 2 2 13 1 3 10 0 0 8755, .split 4, .split 3, .ext .corr 2 2 13 1 3 10 0 15738 8926,
     .ext .corr 2 2 13 1 3 10 0 15738 9127, .split 3, .ext .corr 2 2 13 1 3 10 0 15738 8567,
     .ext .corr 2 2 13 1 3 10 0 15738 8759, .split 2, .split 4, .split 5, .split 3,
     .ext .corr 2 2 13 1 3 10 0 13288 9389, .ext .corr 2 2 13 1 3 3 0 15646 9667,
     .ext .corr 2 2 13 1 3 3 0 15454 9522, .clamp, .split 0, .ext .corr 2 2 13 1 3 10 0 15738 8923,
     .ext .corr 2 2 13 1 3 10 0 15738 9401, .split 5, .split 1, .split 4, .split 3,
     .ext .corr 2 2 13 1 3 10 0 13288 9606, .ext .corr 2 2 14 1 10 10 0 14178 9914, .split 3,
     .ext .corr 2 2 14 1 3 10 0 14035 9223, .ext .corr 2 2 14 1 3 10 0 14035 9519, .split 2,
     .split 0, .ext .corr 2 2 13 1 3 10 0 0 8797, .ext .corr 2 2 13 1 3 10 0 0 9274,
     .ext .corr 2 2 14 1 3 10 0 0 8996, .split 4, .split 3, .ext .corr 2 2 14 1 3 10 0 15285 9592,
     .ext .corr 2 2 14 1 3 10 0 15285 9913, .split 3, .ext .corr 2 2 14 1 3 10 0 15285 9192,
     .ext .unit 2 2 14 1 3 10 0 14035 9236]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 86248624, 87498750,
   2500250, 3750374, 4375436, 5000500, (-273850), 583924⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .split 4, .split 5, .split 3,
     .ext .corr 2 2 13 1 3 10 1250 13288 8427, .clamp, .empty,
     .ext .corr 2 2 13 1 3 10 0 15738 8310, .clamp, .ext .unit 2 2 13 1 3 10 0 15738 7866, .clamp,
     .empty, .split 1, .split 3, .split 5, .split 2, .split 4, .split 0,
     .ext .det 2 2 13 1 3 10 6644 6644 8286, .ext .det 2 2 13 1 3 10 0 0 8702,
     .ext .corr 2 2 13 1 3 10 6644 6644 8028, .ext .corr 2 2 13 1 3 5 0 0 8190, .split 5, .split 4,
     .ext .corr 2 2 13 1 3 10 0 14538 8254, .split 0, .ext .corr 2 2 14 1 3 10 0 14035 7793,
     .ext .corr 2 2 14 1 3 10 0 0 8193, .split 4, .ext .corr 2 2 14 1 3 10 0 14035 8455,
     .ext .unit 2 2 14 1 3 10 0 14035 7987, .clamp, .split 4, .split 2, .clamp,
     .ext .unit 2 2 14 1 3 10 0 14035 8951, .split 5, .ext .corr 2 2 14 1 3 10 0 0 8900,
     .ext .unit 2 2 14 1 3 10 0 14035 8900, .clamp, .ext .unit 2 2 14 1 3 10 0 14035 8432, .split 0,
     .split 2, .split 3, .split 4, .ext .corr 2 2 13 1 3 10 0 0 7749, .clamp,
     .ext .unit 2 2 14 1 3 10 0 0 7269, .clamp, .ext .unit 2 2 14 1 3 10 0 0 7906,
     .ext .unit 2 2 14 1 3 10 0 0 7616, .ext .unit 2 2 14 1 3 10 0 0 8066]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, 583924, 1441699⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.splitAt 5 1012792, .split 0, .split 1, .schur false, .splitAt 4 4375436, .split 3, .split 0,
     .ext .unit 1 2 13 1 3 10 0 16988 7937, .split 1,
     .planar ⟨.exterior, 1, 2, 13, 1, 3, 10, 0, 157381484, 85062800,
      42805413, 45654849, 42980131, .unit⟩,
     .ext .unit 1 2 13 1 3 10 0 15738 8024, .ext .unit 1 2 14 1 3 10 0 17232 8465,
     .ext .unit 1 2 14 1 3 10 0 17232 7477, .split 1, .split 4, .split 3, .split 5,
     .ext .corr 2 1 13 1 3 10 0 15738 9822, .ext .unit 2 1 13 1 3 10 0 15738 9822,
     .ext .unit 2 1 14 1 3 10 0 17232 10359, .split 2, .ext .unit 2 1 14 1 3 10 0 17232 9355,
     .ext .unit 2 1 14 1 3 10 0 17232 9246, .split 4, .split 2,
     .ext .unit 2 2 13 1 3 10 0 15738 9094, .split 3, .split 4,
     .ext .unit 2 2 13 1 3 10 0 15738 8987, .ext .unit 2 2 14 1 3 10 0 14035 8610,
     .ext .unit 2 2 14 1 3 10 0 14035 9292, .ext .unit 2 2 14 1 3 10 0 15982 9275,
     .ext .unit 1 1 14 1 3 10 0 17232 8767]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   3750374, 5000500, 2500250, 5000500, (-273850), 1732050⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.split 2, .clamp, .empty, .splitAt 4 4375436, .split 2, .clamp,
     .ext .unit 1 1 14 1 3 3 0 16947 10000, .clamp, .split 5, .split 3, .split 0, .split 4,
     .split 2, .clamp, .ext .corr 1 1 14 1 10 10 0 17517 9515, .split 3, .split 1, .clamp, .split 5,
     .ext .corr 1 1 14 1 10 10 0 13615 9916, .ext .corr 1 1 14 1 10 10 0 13615 9916, .split 5,
     .split 0, .ext .corr 1 2 14 1 10 10 0 13896 8718, .ext .corr 1 2 14 1 10 10 0 13896 9141,
     .ext .corr 1 2 14 1 10 10 0 13896 8922, .clamp, .ext .corr 1 1 14 1 10 10 0 17517 9500, .clamp,
     .ext .unit 1 1 14 1 3 10 0 17232 9141, .split 1, .split 4, .split 2, .clamp,
     .ext .corr 2 1 14 1 10 10 0 13896 11100, .split 3, .split 5,
     .ext .corr 2 1 14 1 10 10 0 13896 11003, .ext .corr 2 1 14 1 10 10 0 13896 11003, .clamp,
     .ext .corr 2 1 14 1 10 10 0 13896 11139, .clamp, .ext .unit 2 1 14 1 3 10 0 17232 10722,
     .split 4, .split 2, .clamp, .ext .unit 2 2 14 1 10 10 0 14178 10000, .split 5,
     .ext .corr 2 2 14 1 10 10 0 0 10000, .split 0, .ext .corr 2 2 14 1 10 10 0 14178 9720,
     .ext .unit 2 2 14 1 10 10 0 0 10304, .clamp, .ext .unit 2 2 14 1 3 10 0 14035 9580, .clamp,
     .empty, .ext .unit 1 1 14 1 3 3 0 16947 10000, .clamp, .ext .unit 1 1 14 1 3 3 0 16947 9534]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2500250), (-374330)⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .ext .unit 1 3 5 1 10 10 15226 0 8067, .clamp, .empty, .split 2,
     .split 4, .split 4, .clamp, .split 5, .ext .corr 1 3 5 1 10 10 15226 0 8171,
     .ext .det 2 3 5 1 3 3 14529 0 8535, .clamp, .ext .det 1 3 5 1 3 3 12997 0 7818, .clamp, .empty,
     .split 4, .split 5, .split 3, .split 1, .split 4, .ext .corr 1 2 5 1 10 10 12751 0 8637,
     .ext .corr 1 2 13 1 10 10 13149 0 8100, .split 4, .ext .corr 1 3 5 1 10 10 13282 0 7602,
     .ext .unit 1 3 13 1 10 10 13680 0 6996, .clamp, .ext .corr 1 3 13 1 10 10 13680 0 7926,
     .split 1, .split 4, .clamp, .ext .det 1 2 13 1 10 10 13149 0 8637, .split 2,
     .ext .det 1 2 13 1 10 10 13149 0 8297, .ext .det 1 2 13 1 10 10 13149 0 8256, .split 0,
     .split 4, .ext .det 1 3 13 1 10 10 12430 0 7295, .ext .det 1 3 13 1 10 10 11337 0 6841,
     .ext .det 2 3 13 1 10 10 0 0 7836, .clamp, .split 1, .split 4, .split 5,
     .ext .corr 1 2 13 1 10 10 13431 0 7940, .ext .det 1 2 13 1 3 10 13007 0 7566, .clamp, .split 0,
     .ext .det 1 2 13 1 3 10 13007 0 6338, .ext .det 2 2 13 1 3 10 13288 0 6984, .split 2, .clamp,
     .split 1, .ext .det 1 3 13 1 3 10 11337 0 6245, .ext .corr 1 3 13 1 3 10 0 0 5522,
     .ext .unit 1 3 13 1 10 10 0 0 5722, .clamp, .empty]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 84998500, 86248624,
   2500250, 3750374, 2500250, 3750374, (-374330), 578280⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.split 0, .split 3, .split 5, .split 4, .split 3, .int .det 1 2 5 1 3 3 7329 7329 8255, .clamp,
     .ext .det 1 2 5 1 3 3 7329 7329 8288, .split 4, .int .det 1 2 5 1 3 3 7329 7329 7988, .split 0,
     .ext .det 1 2 13 1 3 3 7727 7727 7579, .int .det 1 2 13 1 3 3 7727 7727 7885, .split 2,
     .split 0, .schur false, .clamp, .ext .det 1 2 5 1 3 3 0 14657 8281, .split 5, .split 4,
     .split 0, .ext .det 1 2 13 1 3 3 0 15454 8157, .int .det 1 2 13 1 3 3 0 15454 8480, .split 3,
     .ext .det 1 2 13 1 3 3 0 15454 7776, .ext .det 1 2 13 1 3 3 0 15454 7910, .split 4,
     .ext .det 1 2 13 1 3 3 0 15454 8314, .ext .corr 1 2 13 1 3 3 0 15454 7841, .splitAt 4 3437842,
     .clamp, .split 5, .ext .det 1 2 13 1 3 3 0 15454 8212, .ext .corr 1 2 13 1 3 3 0 15454 8212,
     .clamp, .ext .corr 1 2 13 1 3 3 0 15454 8030, .split 3, .split 5, .split 4, .split 4, .clamp,
     .int .det 2 2 5 1 3 3 6374 6374 9067, .int .det 2 2 5 1 3 3 7624 6374 8930, .split 2, .clamp,
     .ext .det 2 2 5 1 3 3 0 14657 8577, .split 4, .int .det 2 2 13 1 3 3 6573 6573 8678, .split 0,
     .int .det 2 2 13 1 3 10 6644 6644 8204, .int .det 2 2 13 1 3 10 6644 6644 8594, .split 4,
     .split 5, .split 3, .int .det 2 2 5 1 3 3 0 14657 8965, .int .det 2 2 5 1 3 3 1250 13146 9028,
     .split 0, .ext .corr 2 2 5 1 3 3 0 14657 8849, .ext .corr 2 2 5 1 3 3 0 14657 9261, .split 5,
     .split 2, .split 3, .ext .det 2 2 5 1 3 3 0 14657 8499, .ext .det 2 2 13 1 3 3 0 14396 8661,
     .split 4, .split 0, .int .det 2 2 13 1 3 3 0 13146 8484, .int .det 2 2 13 1 3 3 0 13146 8885,
     .split 1, .ext .det 2 0 13 1 3 3 0 13184 8656, .ext .det 2 2 13 1 3 3 0 13146 8120, .split 3,
     .ext .corr 2 2 13 1 3 3 0 15454 8479, .ext .corr 2 2 13 1 3 3 0 15454 8645, .clamp, .split 2,
     .clamp, .empty, .split 3, .split 4, .split 5, .split 0, .int .det 2 2 13 1 3 3 0 13146 8761,
     .int .det 2 2 13 1 3 3 0 13146 9201, .ext .corr 2 2 13 1 3 3 0 13146 8973, .clamp,
     .ext .corr 2 2 13 1 3 3 0 13146 8677, .clamp, .empty]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 84998500, 86248624,
   2500250, 3750374, 2500250, 3750374, (-374330), 578280⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.split 4, .clamp, .split 5, .split 4, .clamp, .int .det 1 3 5 1 3 3 6499 6499 7695, .split 2,
     .int .det 1 3 5 1 3 3 6499 6499 7542, .split 0, .int .det 1 3 5 1 3 3 6499 6499 7215,
     .ext .det 2 3 5 1 3 3 0 0 7853, .split 0, .split 5, .split 1,
     .int .det 1 3 5 1 3 3 0 13395 8841, .ext .det 1 3 5 1 3 3 0 12997 7082, .split 0,
     .ext .corr 1 3 5 1 3 3 0 14657 7207, .ext .corr 1 3 5 1 3 3 0 14657 7493, .split 5, .split 5,
     .int .det 2 3 5 1 3 3 0 13279 7991, .ext .det 2 3 5 1 3 3 0 13279 7991, .split 1,
     .ext .corr 2 3 5 1 3 3 0 13279 8267, .ext .corr 2 3 5 1 3 3 0 13279 7704, .split 0, .split 5,
     .split 3, .split 2, .clamp, .ext .det 1 3 5 1 3 3 0 14657 6855, .split 1, .split 0,
     .ext .det 1 3 13 1 3 10 6769 6769 6939, .ext .det 1 3 13 1 3 10 5669 5669 7220,
     .ext .det 1 3 13 1 3 10 0 0 6517, .clamp, .split 4, .ext .det 1 3 13 1 3 3 1250 13395 8415,
     .clamp, .empty, .split 3, .split 5, .split 1, .split 5, .ext .det 1 3 13 1 3 3 0 13395 7101,
     .ext .det 1 3 13 1 3 3 0 13395 7101, .split 2, .ext .corr 1 3 13 1 3 3 0 13395 6575,
     .ext .corr 1 3 13 1 3 3 0 11337 6517, .split 1, .ext .corr 1 3 13 1 3 3 0 15454 7101,
     .ext .corr 1 3 13 1 3 3 0 13395 6547, .split 2, .clamp, .empty, .split 3, .split 4, .split 5,
     .ext .corr 1 3 13 1 3 3 0 13395 7146, .ext .corr 1 3 13 1 3 3 0 13395 7146, .clamp,
     .ext .corr 1 3 13 1 3 3 0 13395 6833, .clamp, .empty, .split 2, .clamp, .split 3, .split 4,
     .split 5, .split 0, .int .det 2 3 5 1 3 3 0 13279 7443, .ext .det 2 3 5 1 3 3 0 0 7793,
     .ext .corr 2 3 13 1 3 3 0 13677 7612, .clamp, .ext .corr 2 3 13 1 3 3 0 13677 7307, .clamp,
     .empty, .split 1, .split 0, .split 2, .split 3, .ext .corr 2 3 13 1 3 3 0 0 7549, .clamp,
     .ext .corr 2 3 13 1 3 3 0 0 7881, .ext .corr 2 3 13 1 3 3 0 0 7680,
     .ext .corr 2 3 13 1 3 3 0 0 8071, .ext .unit 2 3 13 1 3 3 0 0 7255]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 86248624,
   2500250, 3750374, 2500250, 3750374, 578280, 1530890⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 5, .split 1, .split 3, .split 0, .clamp, .split 4, .ext .corr 1 2 13 1 3 3 0 15454 8321,
     .ext .corr 1 2 13 1 3 3 0 15454 7862, .split 5, .split 4, .ext .corr 2 2 13 1 3 3 0 15454 9048,
     .ext .corr 2 2 13 1 3 3 0 15454 8559, .ext .unit 2 2 13 1 3 3 0 15454 8819, .clamp,
     .ext .unit 2 2 13 1 3 3 0 15454 8952, .split 3, .split 5, .split 4, .split 1,
     .ext .corr 1 3 13 1 3 3 0 13395 7914, .ext .corr 1 3 13 1 3 3 0 13395 7375, .split 0,
     .ext .unit 1 3 13 1 3 3 0 15454 8052, .ext .unit 2 3 13 1 3 3 0 13677 7440,
     .ext .unit 1 3 13 1 3 3 0 13395 7401, .clamp, .ext .unit 1 3 13 1 3 3 0 13395 7411,
     .ext .unit 1 3 13 1 3 3 0 15454 8090]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 86248624,
   2500250, 3750374, 3750374, 5000500, (-374330), 1532813⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.clamp, .split 4, .split 3, .split 2, .clamp, .ext .unit 1 3 13 1 2 3 0 15140 7066,
     .splitAt 5 641908, .split 1, .split 0, .split 4, .split 5, .split 3,
     .ext .det 1 2 13 1 3 10 0 15738 7338, .clamp, .ext .det 1 2 13 1 3 3 0 12865 7464,
     .ext .corr 1 2 13 1 3 3 0 15454 7399, .clamp, .ext .corr 1 2 13 1 2 10 0 15425 7055, .split 5,
     .split 4, .split 5, .ext .det 2 2 13 1 3 10 0 13288 8069,
     .ext .corr 2 2 13 1 3 10 0 13288 8069, .clamp, .ext .corr 2 2 13 1 3 10 0 13288 7703, .split 5,
     .ext .corr 2 2 13 1 3 10 0 14488 9334, .ext .corr 2 2 13 1 3 10 0 15738 7892, .split 4,
     .split 0, .split 5, .split 1, .split 2, .ext .corr 1 3 13 1 3 3 0 13395 6609,
     .ext .corr 1 3 13 1 3 10 0 11337 6566, .ext .corr 1 3 13 1 3 10 5669 5669 5988, .split 1,
     .ext .corr 1 3 13 1 3 3 0 13395 6588, .ext .corr 1 3 13 1 3 3 0 13395 5988, .split 1, .split 0,
     .ext .corr 2 3 13 1 3 10 0 0 7026, .ext .corr 2 3 13 1 3 10 0 0 7367,
     .ext .unit 2 3 13 1 3 10 0 0 6543, .clamp, .ext .unit 1 3 13 1 2 10 0 13381 6154,
     .ext .unit 1 3 13 1 2 3 0 15140 11690, .clamp, .ext .unit 1 3 13 1 3 3 0 15454 7318, .clamp,
     .ext .unit 1 3 13 1 2 3 0 15140 6303]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-374330), 667224⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.split 4, .clamp, .split 5, .split 2, .split 4, .clamp, .int .det 1 2 5 1 10 10 6376 6376 8332,
     .split 1, .int .det 1 0 13 1 3 10 6522 6522 8417, .int .det 1 2 13 1 3 10 6504 6504 7945,
     .split 3, .split 4, .int .det 1 2 13 2 10 10 0 0 8316, .int .det 1 2 13 1 10 10 6575 6575 8084,
     .clamp, .int .det 1 2 13 1 10 10 6575 6575 8241, .split 5, .split 4, .clamp,
     .int .det 1 2 13 2 10 10 0 13216 8324, .split 2, .split 0, .ext .det 1 2 13 1 3 3 0 15454 8028,
     .int .det 1 2 13 1 3 3 0 12865 8351, .split 1, .ext .det 1 0 6 2 10 10 0 13254 8395,
     .ext .det 1 2 6 2 10 10 0 0 7917, .split 4, .clamp, .int .corr 1 2 13 2 3 3 0 12932 8324,
     .split 5, .ext .corr 1 2 13 2 3 3 0 15587 8172, .ext .corr 1 2 13 2 3 3 0 12932 8172,
     .splitAt 5 146446, .split 3, .split 2, .split 5, .ext .det 1 2 13 1 3 10 13007 0 7794,
     .split 4, .split 1, .int .det 1 0 13 1 3 10 6522 6522 8172,
     .int .det 1 2 13 1 3 10 6504 6504 7687, .split 5, .ext .det 1 2 13 1 3 10 6504 6504 7646,
     .ext .det 1 2 13 1 3 10 0 13007 7646, .split 1, .split 2, .split 4,
     .ext .det 1 0 13 1 10 10 6594 6594 8142, .ext .det 1 0 13 1 3 10 6522 6522 7848,
     .ext .det 1 0 13 1 10 10 0 0 7973, .ext .det 1 2 13 1 10 10 0 0 7487, .split 2, .split 3,
     .split 4, .int .det 1 2 13 1 10 10 6575 6575 8177, .split 0,
     .ext .det 1 2 13 1 3 10 6504 6504 7720, .ext .det 1 2 13 1 3 10 6504 6504 8054, .clamp,
     .ext .det 1 2 13 1 3 3 0 12865 8074, .split 1, .split 3, .split 4,
     .ext .det 1 0 13 1 10 10 6594 6594 8401, .ext .det 1 0 13 1 10 10 6594 6594 8092, .clamp,
     .ext .det 1 0 13 1 10 10 6594 6594 8305, .ext .det 1 2 13 1 10 10 0 0 7829, .split 3, .split 5,
     .split 2, .split 5, .split 1, .ext .det 1 0 13 1 3 10 0 13045 8037,
     .ext .det 1 2 13 1 3 10 0 13007 7544, .split 0, .ext .det 1 2 13 1 3 10 0 15738 7643,
     .ext .corr 1 2 13 1 3 10 0 15738 7954, .split 1, .split 5,
     .ext .det 1 0 13 1 3 10 0 13045 7987, .ext .corr 1 0 13 1 3 10 0 13045 7987,
     .ext .corr 1 2 13 1 3 10 0 0 7487, .split 2, .split 1, .ext .corr 1 0 13 1 3 10 0 15738 8037,
     .ext .corr 1 2 13 1 3 10 0 13007 7544, .split 1, .split 3,
     .ext .corr 1 0 13 2 3 10 0 13112 7913, .ext .corr 1 0 13 1 3 10 0 13045 8068, .split 0,
     .ext .corr 1 2 13 1 3 10 0 13007 7340, .ext .corr 1 2 13 1 3 10 0 0 7644, .splitAt 5 406834,
     .split 2, .split 3, .split 5, .ext .det 1 2 13 1 3 3 0 15365 8209,
     .ext .corr 1 2 13 1 3 3 0 12865 8034, .clamp, .ext .corr 1 2 13 1 3 3 0 15454 8074, .split 1,
     .split 4, .clamp, .ext .corr 1 0 13 1 10 10 0 13187 8401, .split 2,
     .ext .corr 1 0 13 1 10 10 0 13187 8204, .ext .corr 1 0 13 1 10 10 0 0 8183, .split 0,
     .ext .corr 1 2 13 1 10 10 0 0 7663, .ext .corr 1 2 13 1 10 10 0 0 8006, .splitAt 4 3437842,
     .clamp,
     .planar ⟨.exterior, 1, 2, 13, 1, 3, 3, 0, 143993074, 93995772,
      43007014, 46223894, 45865454, .correlation 90456263 39554384 83060719⟩,
     .split 5, .split 0, .ext .corr 1 2 13 1 3 3 0 15454 7785, .ext .corr 1 2 13 1 3 3 0 15454 8132,
     .ext .corr 1 2 13 1 3 3 0 15454 7953]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-374330), 667224⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.split 2, .split 4, .clamp, .split 1, .split 5, .int .det 2 0 13 1 10 10 0 0 9285, .split 0,
     .split 5, .int .det 2 0 13 1 3 3 0 13184 9078, .ext .corr 2 0 13 1 3 3 0 13184 9078,
     .ext .corr 2 0 13 1 3 3 0 0 9506, .ext .corr 2 2 13 1 3 3 0 0 8778, .split 1, .split 0,
     .split 5, .split 3, .ext .det 2 0 13 1 3 10 0 0 8562, .ext .det 2 0 13 1 10 10 0 0 8979,
     .split 5, .split 2, .split 3, .split 0, .ext .det 2 0 13 1 3 10 0 13326 8479,
     .ext .det 2 0 13 1 3 10 0 0 8670, .split 3, .ext .corr 2 0 13 1 3 3 0 13184 8867,
     .ext .corr 2 0 13 1 3 3 0 5000 8952, .ext .corr 2 0 13 1 3 10 0 0 8745, .split 3,
     .ext .corr 2 0 13 1 3 10 0 13326 8562, .ext .corr 2 0 13 1 3 3 0 14434 8983, .split 3,
     .ext .corr 2 0 13 1 3 10 0 0 8973, .split 2, .ext .corr 2 0 13 1 3 3 0 0 9452,
     .ext .corr 2 0 13 1 3 3 0 0 9447, .split 0, .split 3, .ext .corr 2 2 13 1 3 10 0 0 8039,
     .split 5, .ext .det 2 2 13 1 10 10 0 0 8426, .ext .corr 2 2 13 1 3 3 0 0 8426,
     .ext .corr 2 2 13 1 3 10 0 0 8628, .split 4, .clamp, .ext .corr 2 2 13 2 10 10 0 0 9024,
     .split 3, .ext .corr 2 2 13 1 3 10 0 0 8449, .ext .unit 2 2 13 1 10 10 0 0 8906]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, (-374330), 667224⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.split 0, .split 2, .split 4, .clamp, .split 1, .split 5, .ext .det 1 3 13 1 10 10 0 0 7568,
     .split 5, .ext .det 1 3 13 1 3 3 0 11337 7568, .ext .corr 1 3 13 1 3 3 0 13395 7568,
     .ext .corr 1 3 13 1 3 3 0 0 7041, .split 1, .split 5, .split 3,
     .ext .det 1 3 13 1 3 10 0 0 7019, .ext .det 1 3 13 1 10 10 0 0 7315, .split 0, .split 5,
     .split 4, .clamp, .ext .corr 1 3 13 1 3 10 0 11337 7094, .split 3,
     .ext .corr 1 3 6 1 3 10 0 0 6721, .ext .corr 1 3 13 1 3 3 0 0 6994, .split 3,
     .ext .corr 1 3 13 1 3 10 0 13538 6881, .ext .corr 1 3 13 1 3 3 0 13395 7161, .split 3,
     .ext .corr 1 3 13 1 3 10 0 0 7164, .ext .corr 1 3 13 1 3 3 0 0 7478,
     .ext .unit 1 3 13 1 3 10 0 0 6576, .split 4, .clamp, .ext .corr 1 3 13 2 10 10 0 0 7280,
     .ext .unit 1 3 13 1 10 10 0 0 6808, .split 2, .ext .unit 2 3 13 1 3 3 0 0 7852,
     .ext .unit 2 3 13 1 10 10 0 0 7819]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 86248624, 87498750,
   2500250, 3750374, 2500250, 3750374, 667224, 1708781⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.split 5, .split 1, .split 3, .split 0, .split 5, .split 4, .split 3,
     .ext .corr 1 2 13 2 3 3 0 15587 8216, .ext .corr 1 2 13 2 3 3 0 15432 8252, .split 4,
     .ext .corr 1 2 13 2 3 10 0 14622 7890, .ext .unit 1 2 13 1 3 10 0 15738 7615,
     .ext .unit 1 2 13 2 3 3 0 15587 8046, .split 5, .split 4, .split 3,
     .ext .corr 2 2 13 2 3 3 0 14463 8943, .clamp, .ext .corr 2 2 13 2 3 3 0 15587 9005, .split 4,
     .split 2, .ext .corr 2 2 13 1 3 3 0 13146 8645, .ext .unit 2 2 13 2 3 10 0 13355 8607,
     .ext .unit 2 2 13 1 3 10 0 15738 8311, .ext .unit 2 2 13 2 3 3 0 15587 8770, .clamp,
     .ext .unit 2 2 13 1 3 3 0 15454 10167, .split 0, .split 3, .split 4, .split 2, .split 1,
     .ext .unit 1 3 13 2 3 3 0 13462 7568, .ext .unit 1 3 13 2 3 3 0 13462 7041,
     .ext .unit 1 3 13 2 3 3 0 0 7280, .ext .unit 1 3 13 2 3 3 0 13462 6707, .clamp,
     .ext .unit 1 3 13 1 3 3 0 13395 6998, .ext .unit 2 3 13 2 3 3 0 0 7836,
     .ext .unit 1 3 13 2 3 3 0 15587 8041]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 86248624, 87498750,
   2500250, 3750374, 3750374, 4375436, (-374330), 540052⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.split 5, .split 3, .split 2, .split 5, .ext .det 1 2 13 1 3 10 6504 6504 7142, .split 4,
     .split 0, .ext .det 1 2 6 1 3 10 6504 6504 7176, .ext .det 1 2 6 1 3 10 6504 6504 7475,
     .split 0, .ext .det 1 2 13 1 3 10 6504 6504 6811, .ext .det 1 2 13 1 3 10 6504 6504 7100,
     .split 1, .split 4, .ext .det 1 0 13 1 3 10 6522 6522 7492,
     .ext .det 1 0 13 1 3 10 6522 6522 7106, .ext .det 1 2 13 1 3 10 0 0 6762, .split 2, .clamp,
     .split 4, .ext .det 1 2 13 1 3 10 0 13007 7808, .clamp, .empty, .split 1, .split 2, .split 3,
     .ext .det 1 0 13 1 3 10 6522 6522 7570, .clamp, .ext .corr 1 0 13 1 3 10 6522 6522 7766,
     .ext .corr 1 0 13 1 10 10 0 0 7620, .ext .corr 1 2 13 1 10 10 0 0 7071, .split 3, .split 2,
     .split 5, .split 1, .split 4, .ext .det 1 0 13 1 3 10 0 13045 7577,
     .ext .corr 1 0 13 1 3 10 0 13045 7219, .split 4, .ext .corr 1 2 13 1 3 10 0 13007 7056,
     .ext .corr 1 2 13 1 3 10 0 13007 6674, .split 4, .ext .corr 1 2 13 1 3 10 0 15738 7321,
     .ext .corr 1 2 13 1 3 10 0 15738 6952, .split 1, .split 5, .split 2, .split 3,
     .ext .corr 1 0 13 1 3 10 0 13045 7264, .ext .corr 1 0 13 1 3 10 0 13045 7404,
     .ext .corr 1 0 13 1 3 10 0 0 7278, .split 4, .ext .corr 1 0 13 1 3 10 0 13045 7492,
     .ext .corr 1 0 13 1 3 10 0 13045 7106, .split 4, .ext .corr 1 2 13 1 3 10 0 0 6962,
     .ext .corr 1 2 13 1 3 10 0 0 6548, .split 2, .split 4, .split 3, .split 5,
     .ext .corr 1 2 13 1 3 10 0 14257 8964, .ext .corr 1 2 13 1 3 10 0 13007 7547, .clamp,
     .ext .corr 1 2 13 1 3 3 0 15454 7731, .clamp, .split 0, .ext .corr 1 2 13 1 3 10 0 15738 7093,
     .ext .unit 1 2 13 1 3 10 0 15738 7416, .split 1, .split 5, .split 4, .split 2,
     .ext .corr 1 0 13 1 3 10 0 13045 7856, .ext .corr 1 0 14 1 10 10 0 0 7820, .split 3,
     .ext .corr 1 0 14 1 3 10 0 13792 7341, .ext .corr 1 0 14 1 3 10 0 13792 7534, .split 4,
     .split 2, .ext .corr 1 0 13 1 3 10 0 13045 7856, .ext .corr 1 0 14 1 3 10 0 13792 7820,
     .split 2, .ext .corr 1 0 14 1 3 10 0 13792 7459, .ext .unit 1 0 14 1 3 10 0 13792 7407,
     .split 2, .split 4, .ext .corr 1 2 13 1 3 10 0 0 7300, .ext .unit 1 2 14 1 3 10 0 0 6876,
     .ext .unit 1 2 14 1 3 10 0 0 7045]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 86248624, 87498750,
   2500250, 3750374, 4375436, 5000500, (-374330), 540052⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .split 4, .split 3, .split 5, .split 0,
     .ext .corr 1 2 13 1 3 10 0 15738 6341, .ext .corr 1 2 13 1 3 10 0 13007 6613,
     .ext .corr 1 2 13 1 3 10 0 15738 6474, .clamp, .ext .unit 1 2 13 1 3 10 0 15738 6592, .clamp,
     .ext .unit 1 2 13 1 3 10 0 13007 6046, .clamp, .empty, .split 1, .split 3, .split 5, .split 4,
     .split 0, .ext .det 1 0 13 1 3 10 0 0 6524, .ext .det 1 0 13 1 3 10 0 0 6812,
     .ext .corr 1 0 13 1 3 5 6640 6640 6156, .split 0, .split 5, .split 4,
     .ext .corr 1 0 13 1 3 10 0 13045 6524, .split 2, .ext .corr 1 0 14 1 3 10 0 13792 6073,
     .ext .corr 1 0 14 1 3 10 0 0 5969, .split 4, .ext .corr 1 0 14 1 3 10 0 13792 6524,
     .ext .unit 1 0 14 1 3 10 0 13792 6022, .split 4, .ext .corr 1 0 13 1 3 10 0 0 6851,
     .ext .unit 1 0 14 1 3 10 0 0 6298, .split 2, .clamp, .ext .unit 1 0 14 1 3 10 0 13792 6757,
     .split 2, .clamp, .ext .unit 1 0 14 1 3 10 0 0 6694, .ext .unit 1 0 14 1 3 10 0 0 6650,
     .split 3, .ext .unit 1 2 13 1 3 10 0 0 5937, .ext .unit 1 2 14 1 3 10 0 0 6068]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, (-374330), 540052⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.split 2, .split 1, .split 0, .split 4, .split 3, .split 2, .splitAt 5 113760,
     .ext .det 2 0 13 1 3 4 0 0 7922, .split 5, .ext .corr 2 0 13 1 3 10 0 13326 7922,
     .ext .corr 2 0 13 1 3 10 0 13326 7922, .ext .corr 2 0 13 1 3 10 0 0 7877, .clamp, .split 2,
     .clamp, .ext .corr 2 0 13 1 3 10 0 13326 8301, .ext .corr 2 0 13 1 3 10 0 0 8267, .clamp,
     .split 2, .clamp, .split 3, .ext .unit 2 0 13 1 3 10 0 13326 7088, .clamp, .empty,
     .ext .unit 2 0 13 1 3 10 0 0 7168, .split 4, .split 3, .ext .corr 2 0 13 1 3 10 0 0 8287,
     .ext .unit 2 0 13 1 3 10 0 0 8728, .ext .unit 2 0 13 1 3 10 0 0 7587, .split 4, .split 3,
     .ext .corr 2 2 13 1 3 10 0 0 7511, .ext .unit 2 2 13 1 3 10 0 0 7888,
     .ext .unit 2 2 13 1 3 10 0 0 6730, .split 4, .split 3, .ext .unit 2 2 13 1 3 10 0 0 7703,
     .ext .unit 2 2 13 1 3 10 0 0 8120, .ext .unit 2 2 14 1 3 10 0 0 6895]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, 540052, 1454435⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.split 5, .split 4, .split 0, .split 5, .split 3, .split 4, .split 1,
     .ext .corr 1 0 13 1 3 10 0 15738 7536, .ext .unit 1 2 13 1 3 10 0 15738 7011,
     .ext .unit 1 2 13 1 3 10 0 15738 6894, .ext .unit 1 2 13 1 3 3 0 15454 7449,
     .ext .unit 1 2 14 1 3 10 0 17232 7237, .split 5, .split 2, .split 3,
     .ext .unit 2 2 13 1 3 10 0 14538 7997, .ext .unit 2 2 13 1 3 3 0 13146 8198, .split 1,
     .ext .unit 2 0 14 1 3 10 0 0 8190, .ext .unit 2 2 14 1 3 10 0 0 7585,
     .ext .unit 2 2 14 1 3 10 0 14035 7940, .split 2, .ext .unit 1 2 14 1 3 10 0 13754 6724,
     .ext .unit 1 2 14 1 3 10 0 13754 6551, .ext .unit 1 2 14 1 3 10 0 13754 7135]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 86248624, 87498750,
   2500250, 3750374, 3750374, 5000500, (-374330), 1470246⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.split 0, .split 2, .split 1, .split 0, .splitAt 5 480584, .split 4, .split 3, .split 2,
     .clamp, .split 4, .ext .corr 1 3 13 1 3 10 0 0 6389, .ext .corr 1 3 13 1 3 10 0 0 5988,
     .ext .corr 1 3 13 1 3 10 0 0 6139, .split 2, .clamp, .ext .corr 1 3 13 1 3 10 0 13538 6444,
     .ext .unit 1 3 13 1 3 10 0 0 6393, .split 2, .clamp, .ext .unit 1 3 13 1 3 10 0 13538 5360,
     .ext .unit 1 3 13 1 3 10 0 0 5262, .split 4, .ext .unit 1 3 13 1 3 10 0 13538 6283,
     .ext .unit 1 3 14 1 3 10 0 14285 5312, .split 4, .ext .unit 1 3 13 1 3 10 0 0 6561,
     .ext .unit 1 3 14 1 3 10 0 0 5563, .ext .unit 1 3 13 1 3 10 0 0 5267,
     .ext .unit 1 3 13 1 3 10 0 0 5455, .ext .unit 2 3 14 1 3 10 0 0 6114]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   3750374, 5000500, 2500250, 5000500, (-374330), 1751477⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 4, .split 2, .clamp,
     .ext .unit 1 3 14 1 3 3 0 14142 7638, .split 1, .split 0, .split 4, .clamp, .split 2, .clamp,
     .ext .unit 1 2 14 1 3 3 0 13612 7911, .split 2, .split 2, .clamp,
     .ext .unit 1 2 14 1 10 10 0 13896 7894, .ext .unit 1 2 14 1 10 10 0 0 7887,
     .ext .unit 1 2 14 1 10 10 0 0 7877, .clamp, .ext .unit 1 2 14 1 3 10 0 13754 7586,
     .ext .unit 2 2 14 1 10 10 0 0 8722, .ext .unit 1 3 14 1 10 10 0 0 6842, .clamp,
     .ext .unit 1 3 14 1 3 3 0 14142 6762]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 2500250, 5000500, (-2830936), (-378908)⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.split 5, .split 4, .ext .unit 2 1 13 1 5 5 15711 0 10493,
     .ext .unit 1 1 13 1 10 5 16492 0 8551, .splitAt 4 3750374, .splitAt 5 (-991914), .split 3,
     .split 1, .split 5, .ext .corr 1 1 13 1 5 5 16961 0 10180,
     .ext .corr 1 1 13 1 10 5 15884 0 10658, .split 0, .split 4,
     .ext .corr 1 2 13 1 5 5 13618 0 9163, .ext .corr 1 2 13 1 10 5 13384 0 8612, .split 4,
     .ext .corr 2 2 13 1 5 5 13900 0 10000, .ext .corr 2 2 13 1 10 5 13665 0 9413, .clamp, .split 5,
     .ext .corr 1 1 13 1 5 5 16961 0 10000, .ext .corr 1 1 13 1 5 5 16961 0 10000, .split 3,
     .split 1, .split 0, .split 5, .ext .det 1 1 13 1 10 5 13103 0 9760, .split 2,
     .ext .det 1 1 13 1 10 10 12868 0 9769, .ext .det 1 1 13 2 10 5 13170 0 9750, .split 4,
     .split 2, .ext .det 2 1 13 1 10 10 13149 0 10907, .ext .det 2 1 13 2 10 10 0 0 10921,
     .ext .det 2 1 13 1 10 5 13384 0 10367, .split 0, .split 4, .split 2,
     .ext .det 1 2 13 1 10 10 13149 0 9168, .ext .det 1 2 13 2 10 10 0 0 9157,
     .ext .det 1 2 13 1 10 5 13384 0 8612, .split 2, .ext .det 2 2 13 1 10 10 0 0 9736,
     .ext .det 2 2 13 2 10 5 0 0 9715, .clamp, .splitAt 3 3437842,
     .ext .det 1 1 13 1 10 10 14353 0 9837,
     .planar ⟨.exterior, 1, 1, 13, 1, 10, 10, 153679953, 0, 100000000,
      39494516, 43812898, 44153707, .determinant 69388868⟩,
     .split 0, .split 5, .split 4, .split 3, .ext .corr 1 1 13 1 10 5 16492 0 8378,
     .ext .corr 1 1 13 1 10 5 16492 0 8825, .split 5, .ext .unit 1 1 13 1 10 5 16492 0 7688,
     .ext .corr 1 1 13 1 10 5 16492 0 7688, .split 1, .split 4, .split 3,
     .ext .det 1 1 13 1 10 5 16492 0 8832, .ext .det 1 1 14 1 10 5 16349 0 9277, .split 3,
     .ext .det 1 1 14 1 10 5 13849 0 8000, .split 2, .ext .det 1 1 14 1 10 5 13849 0 8503,
     .ext .det 1 1 14 1 10 5 13849 0 8355, .split 4, .split 3, .ext .det 1 2 13 1 10 5 13384 0 7900,
     .ext .det 1 2 14 1 10 5 14131 0 8316, .split 2, .ext .det 1 2 14 1 10 5 14131 0 7240, .split 2,
     .ext .det 1 2 14 1 10 5 0 0 7095, .ext .corr 1 2 14 1 10 5 0 0 6985, .split 1, .split 5,
     .split 4, .split 3, .ext .corr 2 1 13 1 10 5 13384 0 9671,
     .ext .corr 2 1 13 1 10 5 13384 0 10290, .split 3, .ext .corr 2 1 13 1 10 5 13384 0 8789,
     .ext .corr 2 1 14 1 10 5 14131 0 9352, .split 4, .split 3,
     .ext .det 2 1 13 1 10 5 13384 0 9671, .ext .det 2 1 14 1 10 5 14131 0 10290, .split 2,
     .ext .det 2 1 14 1 10 5 14131 0 9117, .split 3, .ext .det 2 1 14 1 10 5 0 0 8700,
     .ext .det 2 1 14 1 10 5 0 0 9282, .split 2, .split 5, .split 4,
     .ext .corr 2 2 13 1 10 5 16165 0 8724, .clamp, .ext .corr 2 2 13 1 10 5 0 0 7990,
     .ext .det 2 2 13 1 10 5 0 0 8499, .split 4, .ext .unit 2 2 13 1 10 5 0 0 8852,
     .ext .unit 2 2 14 1 10 5 0 0 7797]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   3750374, 5000500, 2500250, 5000500, (-2830936), (-378908)⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.clamp, .split 3, .split 4, .split 0, .split 2, .ext .det 1 1 14 1 10 10 13615 0 9479,
     .split 3, .ext .det 1 1 14 1 10 5 13849 0 9266, .clamp, .ext .corr 1 1 14 1 10 10 13615 0 9434,
     .split 2, .ext .det 2 1 14 1 10 10 13896 0 10610, .split 1,
     .ext .det 2 1 14 1 10 10 13896 0 11243, .ext .corr 2 2 14 1 10 10 0 0 10000, .clamp, .split 2,
     .clamp, .empty, .split 4, .split 3, .ext .corr 1 1 14 1 10 5 15099 0 8526, .clamp, .empty,
     .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   2500250, 5000500, 2500250, 3750374, (-2830936), (-378908)⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.clamp, .split 5, .split 3, .splitAt 5 (-2217928), .ext .unit 1 1 13 1 5 13 13735 0 9697,
     .splitAt 5 (-1911424), .ext .unit 1 1 6 1 5 5 16961 0 9697, .split 4, .split 0, .split 1,
     .ext .corr 1 1 6 2 5 5 13404 0 10000, .ext .corr 1 2 6 2 5 5 13685 0 9136,
     .ext .unit 2 1 6 2 5 5 13685 0 10482, .split 0,
     .planar ⟨.exterior, 1, 1, 13, 1, 5, 5, 169608752, 0, 93884898,
      36556250, 40795287, 38675768, .unit⟩,
     .ext .unit 2 1 13 1 5 5 16961 0 9810, .clamp, .split 0, .ext .unit 1 1 13 1 5 5 16961 0 9518,
     .ext .unit 2 1 13 1 5 5 16961 0 10557, .split 0, .split 1, .split 5, .split 4, .clamp,
     .split 5, .ext .corr 1 1 13 2 5 5 13404 0 10000, .ext .det 1 1 13 2 5 5 13404 0 10000,
     .split 3, .split 5, .ext .corr 1 1 13 2 5 5 13404 0 9388, .ext .det 1 1 13 2 5 5 13404 0 9388,
     .split 5, .ext .corr 1 1 13 1 5 5 16961 0 10000, .ext .det 1 1 14 1 5 5 14084 0 10000,
     .split 2, .split 3, .split 4, .ext .det 1 1 13 2 5 5 13404 0 10000,
     .ext .det 1 1 13 2 10 5 13170 0 9417, .clamp, .ext .det 1 1 14 1 5 5 14084 0 10000, .split 3,
     .split 1, .ext .det 1 1 14 2 5 5 0 0 9912, .ext .det 1 1 14 2 5 5 0 0 9484, .clamp,
     .ext .det 1 1 14 2 5 5 0 0 10000, .split 2, .split 4, .clamp, .ext .corr 1 2 13 2 5 5 0 0 9144,
     .split 3, .ext .corr 1 2 13 2 5 5 0 0 8517, .ext .corr 1 2 14 1 5 5 0 0 9030, .split 3,
     .ext .corr 1 2 13 2 5 5 0 0 8807, .ext .corr 1 2 14 2 5 5 0 0 8999, .split 1, .split 2,
     .split 3, .split 4, .ext .corr 2 1 13 2 5 5 0 0 10936, .ext .corr 2 1 13 2 5 5 0 0 10316,
     .clamp, .ext .corr 2 1 14 1 5 5 0 0 11075, .split 3, .ext .corr 2 1 13 2 5 5 0 0 10637,
     .ext .corr 2 1 14 2 5 5 0 0 11113, .split 2, .ext .unit 2 2 13 2 5 5 0 0 10000,
     .ext .unit 2 2 14 2 5 5 0 0 10000]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   2500250, 3750374, 3750374, 5000500, (-2830936), (-378908)⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.split 5, .split 4, .split 2, .ext .unit 1 1 13 1 5 13 17757 0 8832, .split 5,
     .ext .unit 1 1 13 1 5 13 13735 0 8702, .split 5, .ext .unit 1 1 13 1 5 13 17757 0 8702,
     .split 3, .ext .unit 1 1 13 1 5 13 16507 0 8039, .ext .unit 1 1 14 1 5 13 16982 0 9242,
     .split 2, .ext .unit 1 1 13 1 5 13 17757 0 7755, .split 3,
     .ext .unit 1 1 14 1 5 13 14482 0 7246, .ext .unit 1 1 14 1 5 13 16751 0 9853, .split 1,
     .split 0, .split 2, .split 4, .split 5, .split 3, .ext .corr 1 1 13 1 10 5 13103 0 8665,
     .ext .corr 1 1 14 1 5 5 14084 0 9202, .split 3, .ext .det 1 1 14 1 10 5 13849 0 8665, .split 1,
     .ext .det 1 1 14 1 10 5 13849 0 9446, .ext .det 1 1 14 1 10 5 0 0 8951, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 13 14248 0 7695, .ext .det 1 1 14 1 10 5 13849 0 7695, .split 5,
     .ext .corr 1 1 14 1 10 5 13849 0 8172, .split 4, .ext .det 1 1 14 1 10 5 13849 0 8455,
     .split 1, .ext .det 1 1 14 1 10 5 13849 0 8143, .ext .corr 1 1 14 1 10 5 0 0 7585, .split 4,
     .split 3, .split 5, .split 2, .ext .corr 1 1 14 1 5 13 14482 0 8561,
     .ext .corr 1 1 14 2 5 13 0 0 8482, .ext .det 1 1 14 2 10 5 0 0 8523, .split 2, .split 5,
     .ext .corr 1 1 14 1 5 5 14084 0 9133, .ext .det 1 1 14 1 5 5 0 0 9133,
     .ext .corr 1 1 14 1 5 5 0 0 9081, .split 3, .split 1, .split 2,
     .ext .corr 1 1 14 1 10 13 0 0 7758, .ext .corr 1 1 14 1 10 13 0 0 7616,
     .ext .corr 1 1 14 1 10 13 0 0 7165, .split 1, .split 2, .ext .corr 1 1 14 1 5 5 0 0 8281,
     .ext .corr 1 1 14 1 5 13 0 0 8158, .ext .corr 1 1 14 1 5 13 0 0 7652, .split 2, .split 4,
     .split 3, .ext .corr 2 1 14 1 10 5 0 0 9519, .ext .corr 2 1 14 1 5 5 0 0 10219, .split 3,
     .ext .corr 2 1 14 1 10 13 0 0 8494, .ext .corr 2 1 14 1 10 5 0 0 9119, .split 1, .split 4,
     .ext .corr 2 1 14 1 5 5 0 0 9997, .ext .corr 2 1 14 1 10 13 0 0 8831,
     .ext .unit 2 1 14 1 5 13 0 0 8890, .split 0, .split 2, .split 4, .split 3, .split 0,
     .ext .corr 1 2 14 1 10 5 0 0 7534, .ext .corr 1 2 14 1 10 5 0 0 7874,
     .ext .corr 1 2 14 1 5 5 0 0 8162, .split 3, .split 1, .ext .corr 1 2 14 1 10 13 0 0 6902,
     .ext .unit 1 2 14 1 10 13 0 0 6320, .ext .corr 1 2 14 1 10 5 0 0 7015, .split 4, .split 0,
     .ext .corr 1 2 14 1 5 5 0 0 7573, .ext .corr 1 2 14 1 5 5 0 0 7944,
     .ext .unit 1 2 14 1 10 13 0 0 6490, .split 2, .ext .unit 2 2 14 1 10 5 0 0 8192,
     .ext .unit 2 2 14 1 5 13 0 0 7983]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   3750374, 5000500, 3750374, 5000500, (-2830936), (-378908)⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.split 0, .split 1, .splitAt 5 (-1439580), .splitAt 3 4375436, .splitAt 4 4375436,
     .splitAt 4 4062904,
     .planar ⟨.exterior, 1, 1, 14, 1, 5, 5, 172047797, 0, 100000000,
      36556250, 40365829, 39711039, .unit⟩,
     .planar ⟨.exterior, 1, 1, 14, 1, 5, 5, 184547797, 0, 97307104,
      36556250, 40365829, 40961039, .unit⟩,
     .clamp, .split 4, .ext .corr 1 1 14 1 5 5 18455 0 9136, .clamp,
     .ext .corr 1 1 14 1 5 5 14084 0 8452, .clamp, .empty, .split 4, .clamp, .split 2, .split 4,
     .clamp, .ext .det 1 1 14 1 5 5 14084 0 10000, .split 2, .ext .det 1 1 14 1 5 5 14084 0 9754,
     .ext .det 1 1 14 1 5 5 2500 0 9475, .split 0, .split 2, .ext .corr 1 1 14 1 5 5 1250 0 10000,
     .ext .corr 1 1 14 1 5 5 0 0 9716, .ext .corr 1 1 14 1 5 5 0 0 10302, .split 2, .clamp,
     .split 3, .split 5, .ext .det 1 1 14 1 5 5 14084 0 8881, .split 1, .split 0, .split 5,
     .ext .corr 1 1 14 1 10 5 13849 0 8924, .split 2, .split 4, .ext .corr 1 1 14 1 10 5 0 0 9243,
     .ext .corr 1 1 16 1 10 5 15605 0 8650, .split 4, .ext .corr 1 1 16 1 10 5 0 0 9194,
     .ext .corr 1 1 16 1 10 5 0 0 8561, .split 2, .ext .corr 1 1 14 1 10 5 0 0 9479,
     .ext .corr 1 1 16 1 10 5 0 0 9423, .split 2, .ext .corr 1 1 14 1 10 5 0 0 8615,
     .ext .corr 1 1 16 1 10 5 0 0 8535, .clamp, .split 2, .clamp, .empty, .shep 5 1 1 14 1 10 5,
     .split 3, .split 5, .split 1, .ext .det 1 1 14 1 5 5 14084 0 9035,
     .ext .det 1 1 14 1 5 5 0 0 8395, .split 2, .split 4, .split 0,
     .ext .corr 1 1 16 1 5 5 0 0 8845, .shep 5 1 1 14 1 10 5, .shep 5 1 1 14 1 10 5,
     .shep 5 1 1 14 1 10 5, .shep 5 1 1 14 1 10 5, .split 3, .split 2, .split 4, .split 5,
     .ext .unit 1 2 14 1 5 5 14365 0 8846, .ext .corr 1 2 14 1 5 5 0 0 8846,
     .ext .unit 1 2 14 1 10 5 0 0 7603, .split 4, .ext .unit 1 2 14 1 5 5 0 0 8784,
     .ext .unit 1 2 16 1 5 5 0 0 7353, .clamp, .shep 5 1 1 14 1 10 10, .split 3, .split 1, .split 2,
     .clamp, .split 4, .split 5, .ext .unit 2 1 14 1 5 5 14365 0 11305,
     .ext .corr 2 1 14 1 5 5 0 0 11305, .ext .unit 2 1 14 1 10 5 0 0 10088, .split 4,
     .ext .unit 2 1 14 1 5 5 0 0 11385, .ext .unit 2 1 16 1 5 5 0 0 9990,
     .ext .unit 2 2 14 1 5 5 0 0 9333, .clamp, .shep 5 1 1 14 1 10 10]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   2500250, 3750374, 2500250, 3125312, (-378908), 736730⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.clamp, .split 5, .split 2, .split 4, .clamp, .split 0,
     .int .det 1 1 13 2 10 10 6467 6467 9810, .int .det 1 1 13 2 10 10 6467 6467 10202, .split 3,
     .split 2, .int .det 1 1 13 2 10 10 6467 6467 9789, .split 0,
     .int .det 1 1 13 2 4 10 6467 6467 9593, .int .det 1 1 13 2 4 10 6467 6467 9981, .split 3,
     .split 0, .int .det 1 1 13 2 10 10 6467 6467 9747, .int .det 1 1 13 2 10 10 6467 6467 10150,
     .clamp, .int .det 1 1 13 2 10 10 6467 6467 10000, .split 4, .splitAt 3 2656514, .split 0,
     .int .det 1 1 13 2 10 10 6467 6467 9757, .int .det 1 1 13 2 10 10 6467 6467 10148, .clamp,
     .int .det 1 1 13 2 10 10 6467 6467 10000, .split 5, .split 2,
     .ext .det 1 1 13 2 10 10 12935 0 9881, .ext .det 1 1 13 2 10 10 12935 0 9876, .split 3,
     .split 2, .split 0, .int .det 1 1 13 2 10 10 6467 6467 9584,
     .int .det 1 1 13 2 10 10 6467 6467 9973, .split 1, .split 4,
     .int .det 1 1 13 2 10 10 6467 6467 10025, .int .det 1 1 13 2 10 10 6467 6467 9901,
     .ext .det 1 1 13 2 10 10 0 0 9559, .split 4, .clamp, .split 0,
     .int .det 1 1 13 2 10 10 6467 6467 9801, .int .det 1 1 13 2 10 10 6467 6467 10212, .split 2,
     .split 0, .int .det 1 1 13 2 10 10 6467 6467 9737, .ext .det 1 1 13 2 10 10 6467 6467 10149,
     .split 5, .ext .det 1 1 13 2 10 10 6467 6467 9934, .ext .det 1 1 13 2 10 10 0 12935 9934,
     .split 5, .split 2, .split 4, .clamp, .int .det 1 1 13 2 10 10 0 12935 10000, .split 5,
     .ext .det 1 1 13 2 10 10 0 15435 10092, .ext .det 1 1 13 2 10 10 0 12935 9888, .split 4,
     .clamp, .split 0, .int .det 1 1 13 2 10 10 0 12935 9807,
     .int .det 1 1 13 2 10 10 0 12935 10204, .split 5, .split 3,
     .ext .det 1 1 13 2 10 10 0 12935 9768, .ext .det 1 1 13 2 10 10 1250 12935 9798,
     .ext .det 1 1 13 2 10 10 0 14185 9768, .split 2, .split 3,
     .ext .corr 1 1 13 2 10 10 0 16157 9896, .ext .corr 1 1 13 2 10 10 0 16157 10000, .split 4,
     .clamp, .ext .det 1 1 13 2 10 10 0 15435 9807, .split 5,
     .ext .corr 1 1 13 2 4 10 0 14932 10000, .ext .corr 1 1 14 2 10 10 0 14932 9684]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   2500250, 3125312, 3125312, 3750374, (-378908), 178910⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.split 2, .split 5, .split 5, .ext .det 1 1 13 1 10 10 12868 0 9506, .split 4,
     .ext .det 1 1 13 2 10 10 14185 0 9635, .ext .det 1 1 13 1 10 10 14118 0 9560, .split 4,
     .split 3, .split 2, .int .det 1 1 13 2 10 10 6467 6467 9550, .split 0,
     .int .det 1 1 13 2 10 10 6467 6467 9348, .int .det 1 1 13 2 10 10 6467 6467 9728, .split 5,
     .split 2, .ext .det 1 1 13 1 10 10 6434 6434 9755, .ext .det 1 1 13 2 10 10 6467 6467 9746,
     .ext .det 1 1 13 2 10 10 0 14185 9958, .split 1, .split 5, .split 0,
     .ext .det 1 1 13 1 10 10 8011 8011 9381, .split 2, .ext .det 1 1 13 1 10 10 6434 6434 9783,
     .ext .det 1 1 13 1 10 10 6434 6434 9761, .split 0, .ext .det 1 1 13 1 10 10 0 16023 9381,
     .ext .det 1 1 13 1 10 10 0 16023 9772, .split 3, .split 2,
     .ext .det 1 1 13 1 10 10 6434 6434 9070, .ext .det 1 1 13 2 10 10 6467 6467 9041, .split 5,
     .ext .det 1 1 13 1 10 10 7684 6434 9066, .ext .det 1 1 13 1 10 10 0 12868 9253, .split 5,
     .split 5, .ext .det 1 1 13 2 10 5 13170 0 9465, .split 4, .split 2,
     .ext .det 1 1 13 2 10 10 12935 0 9620, .ext .det 1 1 13 2 10 10 12935 0 9604, .split 2,
     .ext .det 1 1 13 2 10 10 12935 0 9324, .ext .det 1 1 13 2 10 5 13170 0 9295, .split 1,
     .split 4, .split 3, .split 2, .split 0, .int .det 1 1 13 2 10 10 6467 6467 9528,
     .ext .det 1 1 13 2 10 10 6467 6467 9918, .split 5, .ext .det 1 1 13 2 10 10 6467 6467 9699,
     .ext .det 1 1 13 2 10 10 0 12935 9699, .split 2, .split 5,
     .ext .det 1 1 13 2 10 10 6467 6467 9945, .ext .det 1 1 13 2 10 10 0 12935 9945, .split 5,
     .split 0, .ext .det 1 1 13 2 10 10 6467 6467 9732, .ext .det 1 1 13 2 10 10 0 0 10151,
     .ext .det 1 1 14 2 10 10 0 13682 9935, .split 3, .split 5, .split 2,
     .ext .det 1 1 13 2 10 10 6467 6467 9429, .ext .det 1 1 13 2 10 5 6585 6585 9398, .split 0,
     .ext .det 1 1 13 2 10 5 0 13170 9228, .ext .det 1 1 13 2 10 5 0 13170 9611, .split 2, .split 5,
     .ext .det 1 1 13 2 10 10 6467 6467 9650, .ext .det 1 1 14 2 10 10 0 13682 9650, .split 5,
     .split 0, .ext .det 1 1 14 2 10 10 6841 6841 9428, .ext .det 1 1 14 2 10 10 0 0 9838,
     .ext .det 1 1 14 2 10 10 0 13682 9627, .split 0, .split 2, .split 4, .split 3,
     .ext .det 1 1 13 2 10 10 6467 6467 9125, .split 0, .ext .det 1 1 13 2 10 10 6467 6467 9236,
     .ext .det 1 1 13 2 10 10 0 0 9424, .split 5, .ext .det 1 1 13 2 10 10 6467 6467 8925,
     .ext .det 1 1 13 2 10 10 0 12935 8925, .split 3, .ext .det 1 1 13 2 10 5 0 0 8954,
     .ext .det 1 1 14 2 10 10 0 0 9162, .ext .det 1 1 13 2 10 10 0 0 9449]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   3125312, 3750374, 3125312, 3750374, (-378908), 178910⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.split 2, .split 4, .clamp, .split 5, .ext .det 1 1 13 1 10 10 12868 0 10000, .split 5,
     .ext .det 1 1 13 1 10 10 7684 6434 10000, .ext .det 1 1 13 1 10 10 0 13523 9791, .split 5,
     .ext .det 1 1 13 1 10 10 14773 0 9636, .split 3, .split 5,
     .ext .det 1 1 13 1 10 10 7684 6434 9701, .ext .det 1 1 13 1 10 10 1249 13523 9929, .split 5,
     .split 2, .ext .det 1 1 13 1 10 10 6434 6434 10000, .ext .det 1 1 14 1 10 10 6807 6807 10000,
     .split 2, .ext .det 1 1 14 1 10 10 0 13615 10000, .ext .det 1 1 14 1 10 10 0 13615 10000,
     .split 4, .clamp, .split 5, .ext .det 1 1 13 2 10 10 12935 0 10000, .split 2, .split 5,
     .ext .det 1 1 13 2 10 10 7717 6467 9788, .ext .det 1 1 14 2 10 10 0 13682 10000, .split 0,
     .split 5, .split 1, .ext .det 1 1 14 2 10 10 6841 6841 10000,
     .ext .det 1 1 14 2 10 10 0 0 9567, .ext .det 1 1 14 2 10 10 0 13682 9786,
     .ext .det 1 1 14 2 10 10 0 0 10228, .split 5, .split 3, .ext .det 1 1 14 1 10 10 13615 0 9685,
     .split 0, .ext .det 1 1 14 1 10 10 13615 0 9773, .ext .det 1 1 14 1 10 10 13615 0 10243,
     .split 3, .split 2, .split 5, .split 0, .ext .det 1 1 14 1 10 10 6807 6807 9485,
     .ext .det 1 1 14 1 10 10 6807 6807 9913, .split 0, .ext .det 1 1 14 1 10 10 0 13615 9485,
     .ext .det 1 1 14 1 10 10 0 13615 9913, .split 1, .split 0, .split 5,
     .ext .det 1 1 14 2 10 10 6841 6841 9688, .ext .det 1 1 14 2 10 10 0 13682 9688,
     .ext .det 1 1 14 2 10 10 0 0 10131, .ext .det 1 1 14 2 10 10 0 0 9449, .split 2, .split 5,
     .split 0, .ext .det 1 1 14 1 10 10 6807 6807 9774, .ext .det 1 1 14 1 10 10 6807 6807 10241,
     .split 0, .ext .det 1 1 14 1 10 10 0 13615 9774, .ext .det 1 1 14 1 10 10 0 13615 10241,
     .split 0, .split 1, .split 5, .ext .det 1 1 14 1 10 10 6807 6807 10000,
     .ext .det 1 1 14 1 10 10 0 13615 10000, .ext .det 1 1 14 1 10 10 0 0 9538,
     .ext .det 1 1 14 1 10 10 0 0 10244]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   2500250, 3125312, 3125312, 3750374, 178910, 736730⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 2, .split 5, .split 5, .split 4, .ext .det 1 1 13 2 10 10 0 13657 9452,
     .ext .det 1 1 13 2 10 10 0 14773 9469, .split 4, .ext .det 1 1 13 2 10 10 0 16157 9642,
     .ext .det 1 1 13 2 10 10 0 16157 9363, .split 4, .ext .corr 1 1 13 2 10 10 0 14907 9452,
     .ext .corr 1 1 13 2 3 10 0 15872 9363, .split 5, .splitAt 4 3437842, .split 5, .split 3,
     .ext .det 1 1 13 2 10 10 1250 12935 9702, .split 0, .ext .det 1 1 14 2 10 10 0 13682 9532,
     .ext .det 1 1 14 2 10 10 0 13682 9940, .split 3, .ext .det 1 1 13 2 10 10 0 12935 9504,
     .ext .det 1 1 14 2 10 10 0 14932 9940, .splitAt 5 318364, .split 3, .split 0,
     .ext .det 1 1 14 2 10 10 0 13682 9023, .ext .det 1 1 14 2 10 10 0 13682 9398, .split 2,
     .ext .det 1 1 14 2 10 10 0 13682 9436, .split 0, .ext .det 1 1 14 2 10 10 0 13682 9216,
     .ext .det 1 1 14 2 10 10 0 0 9618, .splitAt 3 2812780, .ext .det 1 1 14 2 10 10 0 14932 9398,
     .planar ⟨.exterior, 1, 1, 14, 2, 10, 10, 0, 149319271, 94356867,
      39494516, 41712786, 41853651, .correlation 81332557 35032584 64178747⟩,
     .split 4, .split 5, .split 3, .ext .corr 1 1 14 2 10 10 0 13682 9504,
     .ext .corr 1 1 14 2 10 10 0 13682 9730, .ext .corr 1 1 14 2 10 10 0 14932 9420, .split 3,
     .split 5, .ext .corr 1 1 14 2 10 10 0 13682 9205, .ext .corr 1 1 14 2 10 10 0 13682 9205,
     .split 5, .ext .corr 1 1 14 2 10 10 0 16182 9629, .ext .corr 1 1 14 2 10 10 0 13682 9424]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   3125312, 3750374, 3125312, 3750374, 178910, 736730⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 2, .split 5, .split 4, .clamp, .split 5, .ext .det 1 1 13 1 10 10 0 16023 10000,
     .ext .det 1 1 13 2 10 10 0 16157 10000, .split 1, .split 0, .clamp,
     .ext .det 1 1 14 1 10 4 0 13615 9854, .split 3, .ext .corr 1 1 14 1 10 10 0 16115 10148,
     .ext .corr 1 1 14 1 10 10 0 17517 10469, .split 3, .split 5,
     .ext .det 1 1 14 1 10 10 0 13615 9488, .ext .corr 1 1 14 1 10 10 0 13615 9488, .split 5,
     .ext .corr 1 1 14 1 10 10 0 13615 9769, .ext .corr 1 1 14 1 10 10 0 13615 9769, .split 3,
     .split 4, .ext .corr 1 1 14 2 10 10 0 17651 10000, .ext .corr 1 1 14 1 10 10 0 17517 9711,
     .clamp, .ext .corr 1 1 14 1 10 10 0 17517 10000, .split 5, .split 4, .clamp, .split 5,
     .split 2, .ext .det 1 1 14 2 10 10 0 13682 10000, .split 0,
     .ext .det 1 1 14 2 10 10 0 13682 9786, .ext .det 1 1 14 2 10 10 0 0 10228, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 10000, .ext .corr 1 1 14 2 10 10 0 13682 10000, .split 3,
     .split 5, .split 2, .ext .det 1 1 14 2 10 10 0 14932 9913, .split 1,
     .ext .det 1 1 14 2 10 10 0 13682 9902, .ext .corr 1 1 14 2 10 10 0 13682 9449, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 9692, .ext .corr 1 1 14 2 10 10 0 14932 9901, .split 2,
     .split 5, .split 0, .ext .corr 1 1 14 1 10 10 0 13615 9774,
     .ext .corr 1 1 14 1 10 10 0 13615 10241, .ext .corr 1 1 14 1 10 10 0 13615 10000, .split 5,
     .split 0, .ext .corr 1 1 14 2 10 10 0 14932 10000, .ext .corr 1 1 14 2 10 10 0 13682 10244,
     .ext .corr 1 1 14 2 10 10 0 14932 9771, .split 4, .clamp, .split 5,
     .ext .corr 1 1 14 2 10 10 0 16182 9787, .ext .corr 1 1 14 2 10 10 0 13682 10000, .split 3,
     .split 5, .ext .corr 1 1 14 2 10 10 0 14932 9907, .ext .corr 1 1 14 2 10 10 0 16182 9907,
     .split 5, .split 0, .ext .corr 1 1 14 2 10 10 0 17651 9773,
     .ext .corr 1 1 14 2 10 10 0 16182 10481, .ext .corr 1 1 14 2 10 10 0 15151 9773]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 87498750, 88748874,
   2500250, 3750374, 2500250, 3125312, (-378908), 736730⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.clamp, .split 5, .split 2, .split 4, .clamp, .split 0,
     .int .det 1 2 13 2 10 10 6608 6608 9011, .ext .det 1 2 13 2 10 10 0 0 9371, .split 1, .split 3,
     .int .det 1 2 13 2 10 10 6608 6608 9170, .split 0, .int .det 1 2 13 2 10 10 6608 6608 9182,
     .ext .det 1 2 13 2 10 10 0 0 9566, .ext .det 1 2 13 2 4 10 0 0 8827,
     .ext .det 1 2 13 2 10 10 0 0 9157, .split 2, .split 5, .split 4, .clamp,
     .ext .det 1 2 13 2 10 10 0 13216 9186, .split 5, .ext .det 1 2 13 2 10 10 0 13216 9048,
     .ext .det 1 2 13 2 10 10 0 13216 9048, .split 3, .split 1,
     .ext .corr 1 2 13 2 10 10 0 13216 9287, .ext .corr 1 2 13 2 10 10 0 13216 8859, .clamp,
     .ext .corr 1 2 13 2 10 10 0 13216 9148, .split 1, .split 0, .split 2, .split 5,
     .ext .det 1 2 13 2 10 10 0 0 9192, .split 1, .ext .corr 1 2 13 2 10 10 0 13216 9297,
     .ext .corr 1 2 13 2 10 10 0 0 9087, .ext .corr 1 2 13 2 10 10 0 0 9186,
     .ext .corr 1 2 13 2 10 10 0 0 9570, .ext .corr 1 2 13 2 10 10 0 0 8935]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 87498750, 88123812,
   2500250, 3750374, 3125312, 3750374, (-378908), 736730⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.split 5, .split 3, .split 1, .split 0, .split 5, .split 2,
     .ext .det 1 2 13 1 10 10 6575 6575 8699, .ext .det 1 2 13 1 10 10 0 0 8675, .split 4, .split 3,
     .int .det 1 2 13 2 10 10 6608 6608 8741, .split 2, .ext .det 1 2 13 1 10 10 6575 6575 8930,
     .ext .det 1 2 13 2 10 10 0 0 8915, .split 5, .split 2, .ext .det 1 2 13 1 10 10 6575 6575 8552,
     .ext .det 1 2 13 1 10 10 0 0 8522, .ext .det 1 2 13 1 10 10 0 13149 8537, .split 4,
     .ext .det 1 2 13 2 10 10 0 0 9193, .ext .det 1 2 13 1 10 10 0 0 8895, .split 4,
     .ext .det 1 2 13 2 10 10 0 0 8557, .ext .det 1 2 13 1 10 10 0 0 8249, .split 1, .split 4,
     .clamp, .split 2, .ext .det 1 2 13 1 4 4 6575 6575 9337, .ext .det 1 2 13 1 10 10 0 0 9331,
     .split 5, .ext .det 1 2 13 1 10 10 13149 0 9155, .split 0, .split 3, .split 2,
     .ext .det 1 2 13 1 10 10 6575 6575 8848, .ext .det 1 2 14 1 10 10 0 0 8828, .split 2,
     .ext .det 1 2 14 1 10 10 6948 6948 9091, .ext .det 1 2 14 1 10 10 0 0 9081, .split 2,
     .ext .det 1 2 13 1 10 10 0 0 9371, .ext .det 1 2 14 1 10 10 0 0 9360, .split 2, .split 3,
     .ext .det 1 2 13 1 10 10 0 0 8719, .ext .det 1 2 13 1 4 4 0 0 8800,
     .ext .det 1 2 13 1 10 10 0 0 8825, .split 3, .split 5, .split 5, .split 4, .split 0,
     .ext .det 1 2 13 2 10 10 0 13216 8611, .ext .det 1 2 13 2 10 10 0 13216 8967, .split 1,
     .ext .det 1 2 13 2 10 10 0 13216 8711, .ext .det 1 2 13 2 10 10 0 13216 8249, .split 4,
     .ext .det 1 2 13 2 10 10 0 14466 9861, .split 0, .ext .corr 1 2 13 2 10 10 0 16157 8314,
     .ext .corr 1 2 13 2 10 10 0 13216 8662, .split 5, .split 4,
     .ext .corr 1 2 13 2 10 4 0 13216 8784, .ext .corr 1 2 13 2 3 10 0 15872 8483, .split 4,
     .ext .corr 1 2 13 2 10 10 0 13216 8784, .ext .corr 1 2 14 2 3 10 0 13821 8483, .split 5,
     .split 4, .clamp, .split 5, .ext .det 1 2 13 1 10 10 0 13149 9102,
     .ext .corr 1 2 13 2 10 10 0 13216 9102, .split 3, .split 5, .split 0,
     .ext .det 1 2 14 1 10 10 0 13896 8605, .ext .corr 1 2 14 1 10 10 0 13896 8989,
     .ext .corr 1 2 14 1 10 10 0 13896 8791, .split 5, .split 0,
     .ext .corr 1 2 14 1 10 10 0 13896 8845, .ext .corr 1 2 14 1 10 10 0 13896 9260,
     .ext .corr 1 2 14 1 10 10 0 15146 8845, .split 4, .clamp, .split 1,
     .ext .corr 1 2 14 2 10 10 0 13963 9334, .ext .corr 1 2 14 2 10 10 0 13963 8865, .split 3,
     .split 1, .ext .corr 1 2 14 1 10 10 0 13896 9029, .ext .corr 1 2 14 1 10 10 0 13896 8547,
     .split 5, .ext .corr 1 2 14 1 10 10 0 13896 9046, .ext .corr 1 2 14 1 10 10 0 13896 9046]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 88123812, 88748874,
   2500250, 3750374, 3125312, 3750374, (-378908), 736730⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.split 3, .split 5, .split 1, .ext .det 1 2 13 2 10 10 0 0 8811,
     .ext .det 1 2 13 2 10 10 0 0 8349, .split 1, .split 0, .split 2, .split 5, .split 4,
     .ext .det 1 2 13 2 10 10 0 0 8798, .split 0, .ext .det 1 2 14 2 10 10 0 0 8405,
     .ext .corr 1 2 14 2 10 10 0 0 8575, .split 4, .ext .corr 1 2 14 2 10 10 0 13963 8798,
     .ext .corr 1 2 14 2 10 10 0 13963 8489, .split 3, .ext .corr 1 2 14 2 10 10 0 0 8526,
     .ext .corr 1 2 14 2 10 10 0 0 8721, .split 2, .ext .corr 1 2 14 2 10 10 0 0 9012,
     .ext .corr 1 2 14 2 10 10 0 0 8985, .split 4, .ext .corr 1 2 14 2 10 10 0 0 8510,
     .ext .corr 1 2 14 2 10 10 0 0 8177, .split 1, .split 0, .split 5, .split 2,
     .ext .det 1 2 14 1 10 10 0 0 9099, .ext .det 1 2 14 2 10 10 0 0 9089, .split 2, .split 5,
     .split 4, .clamp, .ext .corr 1 2 14 2 10 10 0 0 9126, .split 3,
     .ext .corr 1 2 14 2 10 10 0 0 8806, .ext .corr 1 2 14 1 10 10 0 0 9069, .split 3, .split 1,
     .ext .corr 1 2 14 2 10 10 0 13963 9086, .ext .corr 1 2 14 2 10 10 0 0 8855, .clamp,
     .ext .corr 1 2 14 2 10 10 0 13963 9069, .split 3, .split 1, .ext .corr 1 2 14 2 10 10 0 0 9071,
     .ext .corr 1 2 14 2 10 10 0 0 8838, .clamp, .ext .corr 1 2 14 2 10 10 0 0 9057, .split 3,
     .split 2, .ext .corr 1 2 14 2 10 10 0 0 9375, .ext .corr 1 2 14 2 10 10 0 0 9363, .clamp,
     .ext .corr 1 2 14 1 10 10 0 0 9499, .split 4, .clamp, .ext .corr 1 2 14 2 10 10 0 0 8843,
     .split 3, .ext .corr 1 2 14 2 10 10 0 0 8496, .ext .unit 1 2 14 1 10 10 0 0 8762]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88748874,
   2500250, 3750374, 2500250, 3125312, (-378908), 736730⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.clamp, .split 5, .split 2, .split 4, .clamp, .split 0,
     .int .det 2 1 13 2 10 10 6608 6608 10643, .ext .det 2 1 13 2 10 10 0 0 11146, .split 0,
     .split 3, .int .det 2 1 13 2 10 10 6608 6608 10419, .split 1,
     .int .det 2 1 13 2 10 10 6608 6608 10891, .ext .det 2 1 13 2 10 10 0 0 10454,
     .ext .det 2 1 13 2 4 10 0 0 11053, .ext .det 2 1 13 2 10 10 0 0 10921, .split 2, .split 5,
     .split 4, .clamp, .ext .det 2 1 13 2 10 10 0 13216 10886, .split 5, .split 0,
     .ext .det 2 1 13 2 10 10 0 13216 10541, .ext .det 2 1 13 2 10 10 0 13216 11053,
     .ext .det 2 1 13 2 10 10 0 13216 10788, .split 3, .ext .corr 2 1 13 2 10 10 0 14466 9783,
     .clamp, .ext .corr 2 1 13 2 10 10 0 13216 10931, .split 0, .split 1, .split 2, .split 5,
     .ext .det 2 1 13 2 10 10 0 0 10879, .split 0, .ext .corr 2 1 13 2 10 10 0 13216 10757,
     .ext .corr 2 1 13 2 10 10 0 0 11005, .ext .corr 2 1 13 2 10 10 0 0 10886,
     .ext .corr 2 1 13 2 10 10 0 0 10449, .ext .corr 2 1 13 2 10 10 0 0 11192]
    (by decide +kernel)

private def leafBox_59 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88123812,
   2500250, 3750374, 3125312, 3750374, (-378908), 736730⟩

private theorem leafCert_59 : Certified leafBox_59 :=
  .of_steps []
    [.split 5, .split 3, .split 0, .split 1, .split 5, .split 2,
     .ext .det 2 1 13 1 10 10 6575 6575 10367, .ext .det 2 1 13 1 10 10 0 0 10354, .split 4,
     .split 3, .int .det 2 1 13 2 10 10 6608 6608 10378, .split 2,
     .ext .det 2 1 13 1 10 10 6575 6575 10636, .ext .det 2 1 13 2 10 10 0 0 10633, .split 3,
     .int .det 2 1 13 2 10 10 6608 6608 10094, .split 2, .ext .det 2 1 13 1 10 10 6575 6575 10351,
     .ext .det 2 1 13 1 10 10 0 0 10336, .split 3, .ext .det 2 1 13 2 10 10 0 0 9804,
     .ext .det 2 1 13 1 10 10 0 0 10043, .split 4, .ext .det 2 1 13 2 10 10 0 0 10785,
     .ext .det 2 1 13 1 10 10 0 0 10483, .split 0, .split 4, .clamp, .split 2,
     .ext .det 2 1 13 1 4 4 6575 6575 10710, .ext .det 2 1 13 1 10 10 0 0 10717, .split 5,
     .ext .det 2 1 13 1 10 10 13149 0 10577, .split 3, .split 5,
     .ext .det 2 1 13 1 10 10 6575 6575 10410, .ext .det 2 1 13 1 10 10 0 13149 10410, .split 1,
     .split 2, .ext .det 2 1 14 1 10 10 6948 6948 11000, .ext .det 2 1 14 1 10 10 0 0 11012,
     .ext .det 2 1 14 1 10 10 0 0 10513, .split 2, .split 3, .ext .det 2 1 13 1 10 10 0 0 11123,
     .ext .det 2 1 13 1 4 4 0 0 11364, .ext .det 2 1 13 1 10 10 0 0 11331, .split 3, .split 5,
     .split 5, .split 4, .split 0, .ext .det 2 1 13 2 10 10 0 13216 10283,
     .ext .det 2 1 13 2 10 10 0 13216 10785, .split 0, .ext .det 2 1 13 2 10 10 0 13216 9991,
     .ext .det 2 1 13 2 10 10 0 13216 10483, .split 4, .ext .det 2 1 13 2 10 10 0 14466 10283,
     .split 0, .ext .corr 2 1 13 2 10 10 0 13216 9991, .ext .corr 2 1 13 2 10 10 0 13216 10483,
     .split 5, .split 4, .ext .corr 2 1 13 2 10 4 0 13216 10525,
     .ext .corr 2 1 13 2 3 10 0 15872 10229, .split 1, .ext .corr 2 1 13 2 3 10 0 15872 10606,
     .ext .corr 2 1 13 2 3 10 0 15872 10153, .split 5, .split 4, .clamp, .split 5,
     .ext .det 2 1 13 1 10 10 0 13149 10986, .ext .corr 2 1 13 2 10 10 0 13216 10986, .split 3,
     .split 5, .split 0, .ext .det 2 1 14 1 10 10 0 13896 10410,
     .ext .corr 2 1 14 1 10 10 0 13896 10964, .ext .corr 2 1 14 1 10 10 0 13896 10677, .split 5,
     .split 0, .ext .corr 2 1 14 1 10 10 0 13896 10762, .ext .corr 2 1 14 1 10 10 0 13896 11373,
     .ext .corr 2 1 14 1 10 10 0 15146 11373, .split 4, .clamp, .split 0,
     .ext .corr 2 1 14 2 10 10 0 13963 10714, .ext .corr 2 1 14 2 10 10 0 13963 11280, .split 3,
     .split 0, .ext .corr 2 1 14 1 10 10 0 13896 10410, .ext .corr 2 1 14 1 10 10 0 13896 10964,
     .split 5, .ext .corr 2 1 14 1 10 10 0 13896 11055, .ext .corr 2 1 14 1 10 10 0 13896 11055]
    (by decide +kernel)

private def leafBox_60 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3750374, 3125312, 3750374, (-378908), 736730⟩

private theorem leafCert_60 : Certified leafBox_60 :=
  .of_steps []
    [.split 3, .split 5, .split 0, .ext .det 2 1 13 2 10 10 0 0 10108,
     .ext .det 2 1 13 2 10 10 0 0 10613, .split 0, .split 1, .split 2, .split 5, .split 4,
     .ext .det 2 1 13 2 10 10 0 0 10487, .split 0, .ext .det 2 1 14 2 10 10 0 0 10066,
     .ext .det 2 1 14 2 10 10 0 0 10303, .split 4, .ext .corr 2 1 14 2 10 10 0 13963 10487,
     .ext .corr 2 1 14 2 10 10 0 13963 10182, .split 3, .ext .corr 2 1 14 2 10 10 0 0 10191,
     .ext .corr 2 1 14 2 10 10 0 0 10469, .split 2, .ext .corr 2 1 14 2 10 10 0 0 9891,
     .ext .corr 2 1 14 2 10 10 0 0 9871, .split 4, .ext .corr 2 1 14 2 10 10 0 0 10771,
     .ext .corr 2 1 14 2 10 10 0 0 10444, .split 0, .split 1, .split 5, .split 2,
     .ext .det 2 1 14 1 10 10 0 0 10990, .ext .det 2 1 14 2 10 10 0 0 11003, .split 2, .split 5,
     .split 3, .split 4, .ext .corr 2 1 14 2 10 10 0 0 10957, .ext .corr 2 1 14 2 10 10 0 0 10639,
     .clamp, .ext .corr 2 1 14 1 10 10 0 0 11026, .split 3, .split 0,
     .ext .corr 2 1 14 2 10 10 0 13963 10670, .ext .corr 2 1 14 2 10 10 0 0 10941, .clamp,
     .ext .corr 2 1 14 2 10 10 0 13963 11026, .split 3, .split 0,
     .ext .corr 2 1 14 2 10 10 0 0 10673, .ext .corr 2 1 14 2 10 10 0 0 10946, .clamp,
     .ext .corr 2 1 14 2 10 10 0 0 11041, .split 3, .split 2, .ext .corr 2 1 14 2 10 10 0 0 10328,
     .ext .corr 2 1 14 2 10 10 0 0 10327, .clamp, .ext .corr 2 1 14 1 10 10 0 0 10527, .split 3,
     .split 2, .ext .corr 2 1 14 2 10 10 0 0 11138, .ext .corr 2 1 14 2 10 10 0 0 11146, .clamp,
     .ext .unit 2 1 14 1 10 10 0 0 11413]
    (by decide +kernel)

private def leafBox_61 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 87498750, 88748874,
   2500250, 3750374, 2500250, 3750374, (-378908), 736730⟩

private theorem leafCert_61 : Certified leafBox_61 :=
  .of_steps []
    [.split 2, .split 4, .clamp, .split 0, .split 4, .clamp, .int .det 2 2 13 2 10 10 0 0 9777,
     .split 2, .split 5, .ext .det 2 2 13 2 10 10 0 0 9649, .ext .corr 2 2 13 2 10 10 0 0 9649,
     .ext .corr 2 2 13 2 10 10 0 0 9643, .ext .corr 2 2 13 2 10 10 0 0 10244, .split 1, .split 0,
     .split 5, .ext .det 2 2 13 1 10 10 0 0 9703, .split 3, .split 4,
     .ext .corr 2 2 13 2 10 10 0 0 9605, .split 2, .ext .corr 2 2 13 2 3 10 0 0 9310,
     .ext .corr 2 2 14 2 10 10 0 0 9283, .split 4, .clamp, .ext .corr 2 2 14 2 10 10 0 0 10000,
     .split 3, .ext .corr 2 2 14 1 10 10 0 0 9679, .split 2, .ext .corr 2 2 14 1 10 10 0 0 10000,
     .ext .corr 2 2 14 1 10 10 0 0 10000, .split 3, .ext .corr 2 2 13 2 10 10 0 0 9920,
     .ext .corr 2 2 14 1 10 10 0 0 10546, .split 3, .ext .corr 2 2 13 2 10 10 0 0 9185,
     .ext .unit 2 2 14 1 10 10 0 0 9731, .split 3, .split 0, .ext .corr 2 2 13 2 10 10 0 0 9488,
     .ext .corr 2 2 13 2 10 10 0 0 9958, .clamp, .ext .unit 2 2 14 2 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_62 : BoxI :=
  ⟨94280000, 94995000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 2500250, 3750374, 736730, 1852355⟩

private theorem leafCert_62 : Certified leafBox_62 :=
  .of_steps []
    [.split 5, .split 1, .split 4, .clamp, .split 2, .clamp,
     .ext .corr 1 1 13 2 10 10 0 16157 10000, .split 5, .split 3,
     .ext .corr 1 1 13 2 10 10 0 16157 9888, .ext .corr 1 1 14 2 10 10 0 14932 10214, .split 3,
     .ext .corr 1 1 14 3 10 10 0 13839 9888, .ext .corr 1 1 14 2 10 10 0 16182 10000, .split 3,
     .splitAt 5 1013356, .split 2, .split 0, .schur false, .ext .corr 1 1 14 2 3 10 0 17366 9705,
     .split 4, .split 3, .ext .corr 1 1 14 2 10 10 0 13682 9504,
     .ext .corr 1 1 14 2 10 10 0 16182 9940, .split 5, .ext .corr 1 1 14 2 10 10 0 16182 9509,
     .ext .corr 1 1 14 2 10 10 0 17651 9310, .ext .unit 1 1 14 2 3 10 0 17366 9487, .split 3,
     .split 2, .ext .unit 1 1 14 2 10 10 0 17651 9860, .split 5, .split 5, .split 4,
     .ext .corr 1 1 14 2 10 10 0 13682 10000, .ext .corr 1 1 14 2 10 10 0 17651 9685,
     .ext .unit 1 1 14 2 10 10 0 17651 9847, .ext .unit 1 1 14 2 10 10 0 13682 9847, .clamp,
     .ext .unit 1 1 14 2 10 10 0 17651 10000, .split 3, .split 2, .split 4, .split 5, .split 3,
     .ext .corr 1 2 13 2 10 10 0 13216 9075, .ext .corr 1 2 13 2 10 10 0 15716 9148,
     .ext .unit 1 2 13 2 10 10 0 16157 9168, .split 5, .split 4,
     .ext .corr 1 2 13 2 3 10 0 15872 8784, .split 3, .ext .corr 1 2 14 2 3 10 0 13821 8397,
     .ext .unit 1 2 14 2 3 10 0 17366 8577, .ext .unit 1 2 14 2 3 10 0 13821 8638, .split 4,
     .split 5, .split 4, .clamp, .ext .corr 1 2 13 2 10 10 0 13216 9177, .split 5,
     .ext .corr 1 2 14 2 10 10 0 13963 9028, .ext .corr 1 2 14 2 10 10 0 13963 9028, .split 4,
     .ext .unit 1 2 14 3 10 10 0 15370 9177, .ext .unit 1 2 14 2 10 10 0 13963 9028, .split 5,
     .split 4, .split 5, .split 0, .ext .corr 1 2 14 2 10 10 0 13963 8566,
     .ext .corr 1 2 14 2 10 10 0 13963 8926, .ext .corr 1 2 14 2 10 10 0 15213 8926, .split 5,
     .split 1, .ext .corr 1 2 14 2 10 10 0 13963 8646, .ext .corr 1 2 14 2 10 10 0 13963 8177,
     .ext .unit 1 2 14 2 10 10 0 13963 8414, .ext .unit 1 2 14 2 10 10 0 13963 8583, .clamp,
     .split 3, .split 5, .split 2, .ext .unit 1 2 14 2 10 10 0 16463 9102, .split 4, .split 2,
     .ext .unit 1 2 14 2 10 10 0 13963 9089, .ext .unit 1 2 14 2 10 10 0 13963 9080,
     .ext .unit 1 2 14 2 10 10 0 13963 8745, .ext .unit 1 2 7 2 10 10 0 13963 8937, .clamp,
     .ext .unit 1 2 14 2 10 10 0 17651 9034, .split 3, .ext .unit 1 1 14 2 3 10 0 17366 9341,
     .ext .unit 1 1 14 2 10 3 0 18682 9543]
    (by decide +kernel)

private def leafBox_63 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 2500250, 3750374, 736730, 1852355⟩

private theorem leafCert_63 : Certified leafBox_63 :=
  .of_steps []
    [.split 5, .split 3, .split 1, .split 2, .split 5, .split 4, .split 3,
     .ext .corr 2 1 13 2 10 10 0 13216 10776, .ext .corr 2 1 13 2 10 10 0 15716 10931, .split 4,
     .ext .corr 2 1 13 2 3 10 0 15872 10525, .split 3, .ext .corr 2 1 14 2 3 10 0 13821 10106,
     .ext .corr 2 1 14 2 3 10 0 13821 10364, .ext .unit 2 1 13 2 10 10 0 16157 10907, .split 4,
     .split 5, .split 4, .clamp, .ext .corr 2 1 13 2 10 10 0 13216 10897, .split 5,
     .ext .corr 2 1 14 2 10 10 0 13963 10792, .ext .corr 2 1 14 2 10 10 0 13963 10792, .split 4,
     .ext .unit 2 1 14 3 10 10 0 15370 10897, .ext .unit 2 1 14 2 10 10 0 13963 10792, .split 5,
     .split 4, .split 3, .ext .corr 2 1 14 2 10 10 0 15213 10133, .split 0,
     .ext .corr 2 1 14 2 10 10 0 13963 10403, .ext .corr 2 1 14 2 10 10 0 13963 10933, .split 5,
     .split 0, .ext .corr 2 1 14 2 10 10 0 13963 9945, .ext .corr 2 1 14 2 10 10 0 13963 10444,
     .ext .unit 2 1 14 2 10 10 0 13963 10186, .ext .unit 2 1 14 2 10 10 0 13963 10352, .split 2,
     .split 4, .split 5, .split 5, .ext .corr 2 2 13 2 10 10 0 13498 10000,
     .ext .corr 2 2 13 2 10 10 0 13498 10000, .ext .unit 2 2 13 2 10 10 0 13498 10000, .split 1,
     .split 0, .split 4, .split 5, .ext .corr 2 2 13 2 3 10 0 13355 9605,
     .ext .unit 2 2 14 2 3 10 0 14102 9605, .ext .unit 2 2 14 2 3 10 0 14102 9297,
     .ext .unit 2 2 14 2 3 10 0 0 9920, .ext .unit 2 2 14 2 3 10 0 0 9185, .split 4, .split 0,
     .ext .unit 2 2 14 2 10 10 0 0 9768, .ext .unit 2 2 14 2 10 10 0 0 10248,
     .ext .unit 2 2 14 2 10 10 0 0 9389, .clamp, .split 1, .split 3, .split 5, .split 2,
     .ext .unit 2 1 14 2 10 10 0 16463 10986, .split 4, .split 2,
     .ext .unit 2 1 14 2 10 10 0 13963 11002, .ext .unit 2 1 14 2 10 10 0 13963 11014,
     .ext .unit 2 1 14 2 10 10 0 13963 10671, .ext .unit 2 1 7 2 10 10 0 13963 10840, .clamp,
     .ext .unit 2 1 14 2 10 10 0 17651 11069, .split 2, .ext .unit 2 2 14 2 10 10 0 15495 10000,
     .ext .unit 2 2 14 2 10 10 0 0 10000, .split 4, .ext .unit 2 1 14 2 3 3 0 16179 10466,
     .ext .unit 2 1 14 2 3 10 0 13821 10183]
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
   ⟨leafBox_63, leafCert_63⟩]

/-- Certified intermediate sub-box 0.0 of the 6D Gram domain. -/
@[expose] def midBox0b0 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-2393706), 2134796⟩

theorem midCert_0_0 : Certified midBox0b0 :=
  .of_steps localSubs
    [.clamp, .splitAt 5 (-124740), .clamp, .splitAt 5 (-1254308), .sub 0, .split 5, .sub 1, .sub 2,
     .clamp, .split 5, .splitAt 4 1250124, .clamp, .splitAt 5 440114, .split 1, .splitAt 2 86248624,
     .sub 3, .sub 4, .sub 5, .sub 6, .splitAt 2 86248624, .split 1, .splitAt 5 440114, .split 0,
     .sub 7, .sub 8, .sub 9, .sub 10, .split 1, .sub 11, .sub 12, .sub 13]
    (by decide +kernel)

/-- Certified intermediate sub-box 0.1 of the 6D Gram domain. -/
@[expose] def midBox0b1 : BoxI :=
  ⟨94280000, 95710000, 94280000, 97140000, 84998500, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2500250), 1763484⟩

theorem midCert_0_1 : Certified midBox0b1 :=
  .of_steps localSubs
    [.clamp, .split 1, .clamp, .splitAt 5 (-273850), .sub 14, .clamp, .splitAt 3 3750374, .clamp,
     .splitAt 2 86248624, .sub 15, .clamp, .splitAt 4 3750374, .clamp, .splitAt 5 706604, .split 0,
     .split 1, .sub 16, .sub 17, .split 1, .sub 18, .sub 19, .sub 20, .clamp, .split 5, .split 0,
     .split 1, .sub 21, .splitAt 4 4375436, .sub 22, .sub 23, .split 1, .splitAt 5 155036, .sub 24,
     .sub 25, .splitAt 4 4375436, .sub 26, .sub 27, .sub 28, .sub 29, .clamp, .splitAt 5 (-374330),
     .sub 30, .clamp, .splitAt 3 3750374, .clamp, .splitAt 2 86248624, .clamp, .splitAt 4 3750374,
     .clamp, .split 5, .split 1, .sub 31, .sub 32, .sub 33, .sub 34, .clamp, .splitAt 4 3750374,
     .clamp, .splitAt 5 667224, .split 1, .split 0, .sub 35, .sub 36, .sub 37, .sub 38, .clamp,
     .split 1, .clamp, .split 5, .split 0, .splitAt 4 4375436, .sub 39, .sub 40, .sub 41, .sub 42,
     .sub 43, .sub 44]
    (by decide +kernel)

/-- Certified intermediate sub-box 0.2 of the 6D Gram domain. -/
@[expose] def midBox0b2 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 89999000,
   2500250, 5000500, 2500250, 5000500, (-2830936), (-378908)⟩

theorem midCert_0_2 : Certified midBox0b2 :=
  .of_steps localSubs
    [.splitAt 2 88748874, .splitAt 3 3750374, .sub 45, .sub 46, .splitAt 4 3750374, .sub 47,
     .splitAt 3 3750374, .sub 48, .sub 49]
    (by decide +kernel)

/-- Certified intermediate sub-box 0.3 of the 6D Gram domain. -/
@[expose] def midBox0b3 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   2500250, 5000500, 2500250, 3750374, (-378908), 1854880⟩

theorem midCert_0_3 : Certified midBox0b3 :=
  .of_steps localSubs
    [.clamp, .splitAt 5 736730, .split 0, .split 1, .split 4, .sub 50, .splitAt 5 178910, .split 3,
     .sub 51, .sub 52, .split 3, .sub 53, .sub 54, .split 4, .sub 55, .split 2, .sub 56, .sub 57,
     .split 1, .split 4, .sub 58, .split 2, .sub 59, .sub 60, .sub 61, .clamp, .split 0, .sub 62,
     .sub 63]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
