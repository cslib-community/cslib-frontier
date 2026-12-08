/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 5 for matched-pair Gaussian majorant

Shard 5 of 8: subdivision proofs for 4 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 59 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox5b0` ..
  `midBox5b3`: intermediate sub-boxes for shard 5.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_5_0` ..
  `midCert_5_3`: the intermediate sub-boxes of shard 5 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-1439010), 1358403⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 82498250, 83748374,
   0, 2500250, 2500250, 5000500, (-1432935), 1355511⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.clamp, .split 1, .schur false, .clamp, .split 0, .schur false, .split 0, .schur false,
     .split 2, .schur false, .split 1, .schur false, .split 4, .clamp, .split 3,
     .ext .det 3 2 10 1 1 3 6410 6410 11166, .clamp, .ext .det 3 2 10 1 2 3 0 13875 11620, .clamp,
     .ext .det 3 2 10 1 1 3 0 13741 10239]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 83748374, 84998500,
   0, 2500250, 2500250, 5000500, (-1431395), 1354562⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.clamp, .split 1, .clamp, .empty, .split 2, .clamp, .empty, .split 4, .split 3, .clamp,
     .split 4, .split 1, .clamp, .int .det 2 2 10 1 2 10 7080 7080 10354, .clamp, .split 3,
     .int .det 2 2 10 2 2 10 7147 7147 9876, .clamp, .split 3,
     .int .det 2 2 10 1 2 10 7080 7080 9928, .clamp, .int .det 2 2 10 1 2 3 6937 6937 9990,
     .split 4, .clamp, .int .det 2 2 10 1 2 10 7080 7080 9834,
     .int .det 2 2 10 1 2 10 7080 7080 9604, .split 1, .clamp, .split 4, .split 0, .schur false,
     .clamp, .int .det 2 2 5 1 2 3 7172 7172 10986, .clamp, .int .det 2 2 5 1 2 3 7172 7172 10295,
     .split 4, .clamp, .split 3, .split 4, .split 0, .clamp, .ext .det 0 2 10 1 2 3 6937 6937 9978,
     .clamp, .int .det 2 2 10 1 2 3 6937 6937 10471, .int .det 2 2 10 1 2 3 6937 6937 10027, .clamp,
     .split 0, .clamp, .int .det 0 2 5 1 3 3 6393 6393 10139, .split 5, .clamp,
     .int .det 2 2 5 1 3 3 6374 6374 10667, .split 5, .int .det 2 2 5 1 2 3 7172 7172 10667,
     .ext .det 2 2 5 1 2 3 0 12591 10667, .split 0, .clamp, .int .det 0 2 5 1 2 3 7172 7172 9576,
     .split 5, .clamp, .int .det 2 2 5 1 2 3 7172 7172 10066, .splitAt 5 216648, .split 3,
     .ext .det 2 2 5 1 2 3 7172 7172 9941, .clamp, .ext .det 2 2 5 1 2 3 0 14344 10218, .clamp,
     .ext .det 2 2 5 1 2 3 0 14344 10066, .split 3, .clamp, .split 1, .clamp,
     .ext .det 2 2 5 1 1 10 7247 7247 9151, .clamp, .split 4, .split 0, .clamp,
     .ext .det 0 2 5 1 1 10 6352 6352 8754, .clamp, .int .det 2 2 5 1 1 10 7247 7247 9179,
     .ext .det 2 2 5 1 1 10 7247 7247 8301, .clamp, .split 4, .split 3, .split 1, .clamp,
     .ext .det 2 2 5 1 2 10 7314 7314 9657, .clamp, .int .det 2 2 5 1 2 10 0 14629 9157, .clamp,
     .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨96425000, 97140000, 94280000, 94995000, 83748374, 84998500,
   0, 2500250, 2500250, 3750374, (-1387575), 1327117⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 3, .clamp, .split 1, .clamp,
     .ext .det 3 1 10 1 2 10 7080 7080 12209, .split 0, .clamp,
     .int .det 3 1 10 1 2 10 7080 7080 11426, .clamp, .split 4, .clamp,
     .int .det 3 1 10 1 2 10 7080 7080 12297, .int .det 3 1 10 1 2 10 6374 6374 11864, .split 1,
     .clamp, .split 3, .clamp, .int .det 3 1 5 1 2 3 7172 7172 12545, .clamp,
     .int .det 3 1 5 1 2 3 7172 7172 12966, .split 0, .clamp, .split 3, .clamp,
     .int .det 3 1 5 1 2 3 7172 7172 11722, .clamp, .int .det 3 1 5 1 2 3 7172 7172 12090, .clamp,
     .split 4, .clamp, .split 3, .int .det 3 1 10 1 2 3 6937 6937 12653, .clamp, .split 3,
     .int .det 3 1 5 1 2 3 7172 7172 12970, .clamp, .int .det 3 1 5 1 3 3 7329 7329 13246, .split 3,
     .int .det 3 1 5 1 2 10 7314 7314 12208, .split 2, .clamp, .empty, .clamp,
     .int .det 3 1 5 1 2 3 0 14344 12634]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨96425000, 97140000, 94995000, 95710000, 83748374, 84998500,
   0, 2500250, 2500250, 3750374, (-1387575), 1327117⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.clamp, .split 3, .split 2, .clamp, .split 0, .clamp, .split 4, .clamp,
     .int .det 3 2 10 1 2 3 6937 6937 10953, .clamp, .ext .det 3 2 10 1 1 10 7013 7013 10537,
     .split 1, .clamp, .int .det 3 2 10 1 2 3 6937 6937 11641, .clamp, .split 4, .split 0, .clamp,
     .int .det 3 2 10 1 2 3 6444 6444 11168, .clamp, .split 3,
     .int .det 3 2 10 1 2 3 6444 6444 11463, .clamp, .split 4, .clamp,
     .int .det 3 2 10 1 2 3 6444 6444 11679, .int .det 3 2 10 1 2 3 6444 6444 11479, .split 0,
     .clamp, .int .det 3 2 10 1 1 10 6481 6481 10727, .clamp, .split 3,
     .int .det 3 2 10 1 1 10 6481 6481 11013, .clamp, .split 5,
     .ext .det 3 2 10 1 2 10 6515 6515 11127, .clamp, .int .det 3 2 10 1 1 3 0 12820 11127,
     .split 5, .split 5, .clamp, .ext .corr 3 2 10 1 2 10 14160 0 11014, .split 5,
     .ext .det 3 2 10 1 2 10 13030 0 11014, .split 4, .split 0,
     .int .det 3 2 10 1 2 10 6515 6515 10919, .ext .det 3 2 10 1 2 10 6515 6515 11556,
     .int .det 3 2 10 1 2 10 6515 6515 10778, .split 5, .split 5, .split 4, .split 5,
     .int .det 3 2 10 1 2 10 6515 6515 11224, .ext .det 3 2 10 1 2 10 0 13030 11224,
     .int .det 3 2 10 1 2 10 6515 6515 10778, .ext .det 3 2 10 1 2 10 0 13030 11014, .split 4,
     .clamp, .ext .corr 3 2 10 2 1 3 0 13875 11224, .ext .unit 3 2 5 2 1 3 0 14344 10778, .clamp,
     .split 5, .split 5, .split 0, .clamp, .ext .det 3 2 10 1 2 3 12887 0 11154,
     .ext .corr 3 2 10 1 2 3 13875 0 11860, .split 5, .ext .det 3 2 10 1 2 3 12887 0 11491,
     .split 4, .split 3, .int .det 3 2 10 1 2 3 6444 6444 11539,
     .int .det 3 2 10 1 2 3 6444 6444 11909, .split 3, .ext .det 3 2 10 1 2 3 6937 6937 11091,
     .clamp, .ext .det 3 2 5 1 2 3 0 13122 11447, .split 5, .split 5, .split 4, .split 5, .split 3,
     .int .det 3 2 10 1 2 3 0 12887 11539, .int .det 3 2 5 1 2 3 0 13122 11909,
     .ext .det 3 2 5 1 2 3 0 14344 11704, .split 5, .split 0, .int .det 3 2 5 1 2 3 0 14344 10920,
     .ext .det 3 2 5 1 2 3 0 13122 11612, .ext .det 3 2 5 1 2 3 0 14344 11250, .split 5, .split 0,
     .ext .det 3 2 5 1 2 3 0 14344 11154, .ext .corr 3 2 5 1 2 3 0 13122 11860,
     .ext .corr 3 2 5 1 2 3 0 14344 11491, .split 0, .clamp, .ext .corr 3 2 5 1 2 3 0 13122 11154,
     .split 1, .clamp, .ext .corr 3 2 5 1 2 3 0 13122 12128, .ext .unit 3 2 5 1 2 3 0 14344 11584]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 83748374, 84998500,
   0, 2500250, 3750374, 5000500, (-1429085), 1353514⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.clamp, .split 1, .split 3, .clamp, .split 0, .clamp, .ext .det 3 1 5 1 1 10 7247 7247 10683,
     .clamp, .split 4, .clamp, .int .det 3 1 10 1 1 10 7013 7013 11617,
     .ext .det 3 1 5 1 1 10 7247 7247 10982, .split 3, .split 4, .clamp, .split 0, .clamp,
     .ext .det 3 1 5 1 2 10 6491 6491 11250, .clamp, .int .det 3 1 5 1 2 10 0 14629 11948, .clamp,
     .empty, .clamp, .empty, .split 3, .split 5, .split 4, .split 5,
     .ext .corr 3 2 10 1 2 10 13030 0 10258, .split 0, .int .det 3 2 10 1 1 10 6481 6481 9975,
     .ext .det 3 2 10 1 1 10 6481 6481 10565, .clamp, .int .det 3 2 5 1 1 10 7247 7247 9580,
     .split 5, .splitAt 5 359496, .split 4, .ext .det 3 2 10 1 1 10 0 12963 10258,
     .ext .det 3 2 5 1 1 10 6599 6599 9580, .ext .corr 3 2 5 1 1 10 0 14495 9937,
     .ext .unit 3 2 5 1 1 10 0 14495 9937, .clamp, .split 2, .clamp,
     .ext .corr 3 2 5 1 1 3 0 14210 10386, .split 5, .split 4, .split 3, .split 5,
     .int .det 3 2 5 1 2 10 6632 6632 10492, .ext .corr 3 2 5 1 2 10 0 13264 10492, .clamp,
     .ext .corr 3 2 5 1 2 3 0 13122 10837, .clamp, .ext .corr 3 2 13 1 1 10 0 13595 9920,
     .ext .unit 3 2 13 1 1 3 0 15006 10303]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 82498250, 83748374,
   0, 2500250, 2500250, 5000500, (-1434104), 1356272⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.clamp, .split 0, .schur false, .clamp, .split 1, .schur false, .split 1, .schur false,
     .split 2, .schur false, .split 0, .schur false, .split 1, .clamp, .empty, .split 2, .clamp,
     .empty, .split 0, .clamp, .empty, .split 4, .clamp, .split 3,
     .ext .det 2 3 10 1 1 3 6410 6410 7148, .clamp, .ext .det 2 3 10 1 2 3 6444 6444 7345, .clamp,
     .split 3, .ext .det 2 3 10 1 1 10 6481 6481 5921, .clamp, .empty]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 83748374, 84998500,
   0, 2500250, 2500250, 3750374, (-1389063), 1327736⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .empty, .split 2, .clamp, .empty, .split 3, .clamp, .split 4,
     .split 0, .clamp, .ext .det 2 2 10 1 2 10 7080 7080 8277, .clamp, .split 4, .clamp, .split 3,
     .int .det 2 2 10 2 2 10 7147 7147 8678, .clamp, .int .det 2 2 10 1 2 3 6937 6937 8740,
     .int .det 2 2 10 1 2 10 7080 7080 8514, .split 4, .clamp,
     .int .det 2 2 10 1 2 10 7080 7080 8134, .int .det 2 2 10 1 2 10 7080 7080 7898, .split 0,
     .clamp, .split 4, .clamp, .int .det 2 2 5 1 2 3 7172 7172 8506, .clamp,
     .int .det 2 2 5 1 2 3 7172 7172 8082, .split 4, .clamp, .split 3, .split 4, .clamp, .split 1,
     .clamp, .ext .det 2 0 10 1 2 3 6937 6937 9100, .int .det 2 2 10 1 2 3 6937 6937 8631,
     .int .det 2 2 10 1 2 3 6937 6937 8678, .clamp, .split 1, .clamp,
     .int .det 2 0 5 1 3 3 6393 6393 9218, .split 5, .clamp, .int .det 2 2 5 1 3 3 6374 6374 8732,
     .split 5, .int .det 2 2 5 1 2 3 7172 7172 8732, .ext .det 2 2 5 1 2 3 0 12591 8732, .split 1,
     .clamp, .int .det 2 0 5 1 2 3 7172 7172 8676, .split 5, .clamp,
     .int .det 2 2 5 1 2 3 7172 7172 8174, .split 5, .split 3, .int .det 2 2 5 1 2 3 6296 6296 8090,
     .clamp, .ext .det 2 2 5 1 2 3 0 14344 8276, .clamp, .ext .det 2 2 5 1 2 3 0 14344 8174]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨94280000, 94995000, 96425000, 97140000, 83748374, 84998500,
   0, 2500250, 2500250, 3750374, (-1388800), 1327638⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 3, .split 1, .clamp, .split 4, .clamp,
     .ext .det 1 3 10 1 2 10 7080 7080 7178, .clamp, .ext .det 1 3 10 1 2 10 7080 7080 6746,
     .split 0, .clamp, .ext .det 1 3 10 1 2 10 7080 7080 6374, .split 2, .clamp,
     .ext .det 1 3 10 1 2 10 7080 7080 6612, .clamp, .split 4, .clamp, .split 3,
     .int .det 1 3 10 2 2 10 6408 6408 6792, .clamp, .int .det 1 3 10 1 2 10 6374 6374 6835,
     .split 3, .ext .det 1 3 10 1 2 10 6374 6374 6319, .clamp,
     .int .det 1 3 10 1 2 10 6374 6374 6358, .split 1, .clamp, .split 4, .clamp,
     .int .det 1 3 5 1 2 3 7172 7172 7356, .clamp, .int .det 1 3 5 1 2 3 7172 7172 6913, .split 0,
     .clamp, .split 3, .clamp, .ext .det 1 3 5 1 2 3 7172 7172 6472, .clamp,
     .ext .det 1 3 5 1 2 3 7172 7172 6590, .split 4, .clamp, .split 1, .clamp,
     .int .det 1 3 5 1 2 3 7172 7172 7119, .split 3, .int .det 1 3 10 1 2 3 6303 6303 6800, .clamp,
     .split 3, .int .det 1 3 5 1 2 3 6420 6420 6895, .clamp, .int .det 1 3 5 1 3 3 6499 6499 6974,
     .split 5, .clamp, .ext .det 1 3 5 1 2 3 6420 6420 6510, .split 5,
     .int .det 1 3 5 1 2 3 7172 7172 6510, .clamp, .ext .corr 1 3 5 1 2 3 0 12841 6510]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨94995000, 95710000, 96425000, 97140000, 83748374, 84373436,
   0, 1250124, 2500250, 3750374, (-1325816), 1299524⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.clamp, .split 1, .clamp, .split 4, .clamp, .int .det 2 3 10 1 2 3 6937 6937 7763, .clamp,
     .ext .det 2 3 10 1 1 10 7013 7013 7328, .split 0, .clamp, .split 3, .clamp,
     .ext .det 2 3 10 1 1 10 7013 7013 6882, .clamp, .int .det 2 3 10 1 2 3 6937 6937 6926, .clamp,
     .split 4, .split 1, .clamp, .int .det 2 3 10 1 2 3 6444 6444 7533, .clamp, .split 3,
     .int .det 2 3 10 1 2 3 6444 6444 7245, .clamp, .split 4, .clamp,
     .int .det 2 3 10 1 2 3 6444 6444 7395, .int .det 2 3 10 1 2 3 6444 6444 7185, .split 1, .clamp,
     .int .det 2 3 10 1 1 10 6481 6481 7069, .clamp, .split 3,
     .int .det 2 3 10 1 1 10 6481 6481 6765, .clamp, .split 5,
     .ext .det 2 3 10 1 2 10 6515 6515 6811, .split 5, .ext .det 2 3 10 1 1 3 6410 6410 6811,
     .clamp, .ext .corr 2 3 10 1 1 3 0 12820 6811]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨94995000, 95710000, 96425000, 97140000, 84373436, 84998500,
   0, 1250124, 2500250, 3750374, (-1325816), 1299524⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.split 1, .clamp, .split 0, .clamp, .split 4, .clamp, .split 4, .clamp,
     .int .det 2 3 10 1 2 10 7080 7080 7673, .int .det 2 3 10 1 2 10 6515 6515 7477, .clamp,
     .split 3, .int .det 2 3 10 1 2 10 6515 6515 7111, .clamp,
     .int .det 2 3 10 1 2 10 7080 7080 7158, .split 4, .split 2, .clamp, .split 1, .clamp,
     .int .det 2 3 10 1 2 10 6515 6515 8019, .clamp, .split 4, .clamp,
     .int .det 2 3 10 1 2 3 6444 6444 7865, .int .det 2 3 10 1 2 10 6515 6515 7661, .split 5,
     .split 5, .clamp, .ext .det 2 3 10 1 2 10 13030 0 7875, .int .det 2 3 10 1 2 10 6515 6515 7875,
     .split 5, .split 3, .int .det 2 3 10 2 2 10 6548 6548 7854,
     .int .det 2 3 10 1 2 3 6444 6444 7910, .clamp, .ext .corr 2 3 10 2 2 3 0 12954 7875, .split 2,
     .clamp, .split 4, .clamp, .split 3, .int .det 2 3 10 1 2 10 6515 6515 7542, .clamp,
     .int .det 2 3 10 1 2 10 6515 6515 7595, .clamp, .int .det 2 3 10 1 2 10 6515 6515 7302,
     .split 1, .clamp, .split 0, .clamp, .int .det 2 3 10 1 2 10 6515 6515 7461, .split 2, .clamp,
     .int .det 2 3 10 1 2 10 0 0 7625, .clamp, .ext .det 2 3 10 1 2 4 0 0 7610, .split 0, .clamp,
     .split 4, .clamp, .int .det 2 3 10 1 2 10 0 0 7325, .clamp, .int .det 2 3 10 1 2 10 0 0 7056,
     .clamp, .split 4, .clamp, .int .corr 2 3 10 1 2 10 0 0 7479, .ext .corr 2 3 10 1 2 10 0 0 7206,
     .split 5, .split 5, .split 0, .clamp, .ext .corr 2 3 10 1 2 10 13030 0 6850, .clamp,
     .ext .corr 2 3 10 1 2 10 13030 0 7129, .split 5, .ext .det 2 3 10 1 2 10 13030 0 6986,
     .split 3, .int .det 2 3 10 1 2 10 6515 6515 6968, .int .det 2 3 10 1 2 10 6515 6515 7015,
     .split 5, .split 5, .split 4, .int .det 2 3 10 1 2 10 6515 6515 7213,
     .ext .det 2 3 10 1 2 10 6515 6515 6725, .ext .corr 2 3 10 1 2 10 0 13030 6986, .split 4,
     .clamp, .ext .corr 2 3 10 2 1 3 0 12887 7213, .ext .unit 2 3 5 2 1 3 0 13122 6725]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨94995000, 95710000, 96425000, 97140000, 83748374, 84998500,
   1250124, 2500250, 2500250, 3750374, (-1359705), 1299553⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.clamp, .split 5, .split 5, .split 4, .ext .corr 2 3 10 1 3 3 14188 0 7701, .clamp,
     .ext .det 2 3 10 1 2 3 12887 0 7228, .split 5, .ext .det 2 3 10 1 2 3 12887 0 7480, .split 4,
     .split 3, .int .det 2 3 10 1 2 3 6937 6937 7628, .int .det 2 3 10 1 2 3 6937 6937 7790,
     .split 3, .ext .det 2 3 10 1 2 3 6937 6937 7159, .clamp, .ext .det 2 3 5 1 2 3 0 13122 7312,
     .split 5, .split 5, .split 4, .split 5, .split 3, .int .det 2 3 10 1 2 3 0 12887 7628,
     .int .det 2 3 5 1 2 3 0 13122 7790, .int .det 2 3 5 1 2 3 0 13122 7701, .split 3, .split 1,
     .int .det 2 3 5 1 2 3 0 13122 7431, .int .det 2 3 5 1 2 3 0 13122 6877, .split 4,
     .int .det 2 3 5 1 2 3 0 14344 7443, .clamp, .ext .det 2 3 5 1 2 3 0 13122 7172, .split 4,
     .split 1, .ext .corr 2 3 5 1 2 3 0 14344 7960, .ext .corr 2 3 5 1 2 3 0 13122 7432, .split 1,
     .ext .corr 2 3 5 1 2 3 0 14344 7503, .ext .corr 2 3 5 1 2 3 0 14344 6943, .split 1, .clamp,
     .ext .corr 2 3 5 1 2 3 0 14344 7746, .split 0, .clamp, .ext .corr 2 3 5 1 2 3 0 13122 7057,
     .ext .unit 2 3 5 1 2 3 0 14344 7360]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 83748374, 84998500,
   0, 2500250, 3750374, 5000500, (-1250126), 1354450⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .empty, .split 2, .clamp, .empty, .split 3, .clamp, .split 0, .clamp,
     .ext .det 2 2 5 1 1 10 7247 7247 7024, .split 1, .clamp, .ext .det 2 0 5 1 1 10 7247 7247 7583,
     .split 2, .clamp, .ext .det 2 2 5 1 1 10 7247 7247 7071, .clamp, .split 4, .clamp, .split 3,
     .ext .det 2 2 10 1 1 10 7013 7013 7337, .clamp, .int .det 2 2 5 1 2 10 7314 7314 7390,
     .split 3, .ext .det 2 2 5 1 1 10 6333 6333 6617, .clamp, .ext .det 2 2 5 1 1 10 7247 7247 6664,
     .split 4, .clamp, .split 3, .split 3, .int .det 2 2 5 1 2 10 0 14629 7592, .clamp,
     .ext .det 2 2 5 1 2 10 0 12734 7660, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 83748374, 84998500,
   0, 2500250, 3750374, 5000500, (-1250126), 1354450⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 3, .split 0, .clamp, .split 1, .clamp, .ext .det 1 3 5 1 1 10 7247 7247 5904, .split 0,
     .clamp, .ext .det 1 3 5 1 1 10 7247 7247 5224, .clamp, .split 2, .clamp, .empty, .split 2,
     .clamp, .ext .det 1 3 5 1 1 10 7247 7247 5392, .clamp, .split 4, .clamp, .split 1, .clamp,
     .ext .det 1 3 5 1 1 10 6458 6458 5859, .ext .det 1 3 5 1 1 10 6458 6458 5561, .split 1, .clamp,
     .ext .det 1 3 5 1 1 10 6458 6458 5058, .ext .corr 1 3 5 1 1 10 6458 6458 4713, .split 5,
     .split 5, .split 0, .ext .unit 2 3 10 1 1 10 14026 0 5954,
     .ext .unit 2 3 10 1 2 10 14160 0 6209, .splitAt 5 (-284154), .split 0,
     .ext .corr 2 3 10 1 1 10 14026 0 5954, .ext .corr 2 3 10 1 1 10 14026 0 6209, .split 0,
     .ext .det 2 3 10 1 1 10 7013 7013 5954, .ext .det 2 3 10 1 1 10 7013 7013 6209,
     .splitAt 5 681272, .split 4, .split 5, .split 0, .ext .det 2 3 10 1 1 10 0 14026 6310,
     .ext .det 2 3 10 1 1 10 0 14026 6575, .ext .corr 2 3 5 1 1 10 0 13197 6438, .split 5, .split 1,
     .ext .det 2 3 5 1 1 10 7247 7247 5989, .ext .corr 2 3 5 1 1 10 0 14495 5322, .split 0,
     .ext .corr 2 3 5 1 1 10 0 14495 5547, .ext .unit 2 3 5 1 1 10 0 14495 5790,
     .ext .unit 2 3 5 1 1 10 0 13197 6078, .clamp, .split 2, .clamp,
     .ext .unit 1 3 5 1 1 3 0 14210 6039, .split 4, .splitAt 5 658190, .split 3, .split 4, .split 5,
     .split 0, .ext .det 1 3 5 1 2 10 7314 7314 6173, .ext .det 2 3 5 1 2 10 0 13264 6679,
     .ext .corr 1 3 5 1 2 3 0 12841 6412, .clamp, .ext .corr 1 3 5 1 2 10 0 14629 6068, .clamp,
     .ext .corr 1 3 5 1 2 3 0 12841 6372, .ext .unit 1 3 5 1 1 3 0 12774 6303, .clamp,
     .ext .unit 1 3 13 1 1 3 0 13172 5506]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-1995501), (-191264)⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 5, .split 4, .ext .unit 3 3 3 1 2 10 13418 0 9072,
     .ext .unit 3 3 10 1 2 10 13560 0 7878, .split 4, .split 2, .split 3, .split 1, .clamp,
     .split 5, .clamp, .ext .corr 3 2 3 1 1 3 13456 0 9540, .int .det 3 2 3 1 1 3 13456 0 9540,
     .split 4, .split 5, .ext .corr 3 3 3 1 2 3 13276 0 8647, .int .det 3 3 3 1 1 3 13456 0 8647,
     .clamp, .ext .det 3 3 10 1 1 3 13741 0 8179, .clamp, .empty, .split 5, .split 1, .split 5,
     .ext .corr 3 2 10 1 2 10 14160 0 9581, .ext .corr 3 2 10 1 2 10 14160 0 9581, .split 5,
     .ext .unit 3 3 10 1 2 10 14160 0 8442, .split 0, .ext .corr 2 3 10 1 2 10 13030 0 8029,
     .ext .corr 3 3 10 1 2 10 13560 0 8925, .split 3, .split 5, .split 0,
     .ext .det 2 3 10 1 2 10 14160 0 8487, .ext .det 3 3 10 1 2 10 13560 0 9408, .split 0,
     .ext .det 2 3 10 1 2 10 14160 0 8487, .ext .det 3 3 10 1 2 10 13560 0 9408, .split 5, .split 0,
     .ext .det 2 3 10 1 2 3 13875 0 8766, .ext .det 3 3 10 1 2 3 13418 0 9786, .split 3,
     .ext .det 3 3 10 1 2 3 13875 0 9120, .ext .det 3 3 5 1 2 3 14344 0 9376, .split 2, .clamp,
     .empty, .split 3, .split 5, .split 1, .split 0, .ext .corr 2 2 10 1 1 10 14026 0 7885,
     .ext .unit 3 2 10 1 1 10 14026 0 8762, .ext .unit 3 3 10 1 1 10 13494 0 7000, .split 1,
     .split 4, .ext .det 3 2 10 1 1 10 14026 0 8635, .clamp, .ext .det 3 2 5 1 1 10 14495 0 7906,
     .split 5, .split 0, .ext .corr 2 3 10 1 1 10 14026 0 6652,
     .ext .corr 3 3 10 1 1 10 13494 0 7403, .ext .det 3 3 10 1 1 10 14026 0 7000, .clamp, .empty]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   0, 1250124, 2500250, 3750374, (-191264), 708208⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.split 2, .split 5, .split 4, .split 5, .int .det 3 3 3 1 1 3 6728 6728 9208,
     .int .det 3 3 10 1 1 3 0 13741 9208, .split 0, .int .det 2 3 10 1 1 3 6870 6870 8348,
     .int .det 3 3 10 1 1 3 6870 6870 9255, .split 1, .split 4, .int .det 3 2 10 1 1 3 0 13741 9736,
     .int .corr 3 2 10 1 1 3 0 13741 9319, .split 5, .ext .det 3 3 10 1 1 3 0 13741 8428,
     .ext .corr 3 3 10 1 1 3 0 13351 8428, .split 5, .split 4, .split 1, .split 0, .split 3,
     .int .det 2 2 10 1 2 10 7080 7080 9183, .int .det 2 2 10 1 2 3 6937 6937 9256, .split 5,
     .int .det 3 2 10 1 2 10 6515 6515 10204, .int .det 3 2 10 1 2 3 0 12887 10204, .split 0,
     .split 4, .int .det 2 3 10 1 2 3 6444 6444 8269, .int .det 2 3 10 1 2 10 6515 6515 8054,
     .ext .det 3 3 10 1 2 3 0 0 9049, .split 3, .int .det 3 3 10 1 1 10 7013 7013 8629, .split 4,
     .split 0, .int .det 2 3 10 1 2 10 7080 7080 8409, .int .det 3 3 10 1 2 10 6780 6780 9333,
     .int .det 3 3 10 1 2 10 7080 7080 8562, .split 1, .split 5, .split 0,
     .ext .det 2 2 10 1 1 3 0 13741 9005, .ext .det 3 2 10 1 1 3 0 12820 9980, .split 0,
     .ext .corr 2 2 10 1 1 3 0 13741 9005, .ext .corr 3 2 10 1 1 3 0 12820 9980, .split 0, .split 5,
     .ext .det 2 3 10 1 1 3 0 13741 7935, .ext .corr 2 3 10 1 1 3 0 13741 7935, .split 5, .split 2,
     .ext .det 3 3 10 1 1 3 0 13351 8824, .ext .det 3 3 10 1 2 10 0 0 8771,
     .ext .corr 3 3 10 1 1 3 0 13351 8798]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   1250124, 2500250, 2500250, 3750374, (-191264), 708208⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.split 2, .split 4, .split 3, .split 2, .clamp, .ext .corr 3 3 10 1 1 2 0 13195 9417,
     .splitAt 5 354104, .splitAt 5 177052, .int .det 3 3 10 1 2 3 6937 6937 9392,
     .ext .det 3 3 10 1 2 3 0 13875 9392, .split 0, .ext .corr 2 3 10 1 2 3 0 13875 8929,
     .int .corr 3 3 10 1 2 3 0 13875 9934, .clamp, .ext .corr 3 3 10 1 2 2 0 13562 9647, .clamp,
     .split 0, .ext .corr 2 3 10 1 1 2 0 13428 8600, .ext .corr 3 3 10 1 1 2 0 13195 9597, .split 1,
     .split 0, .split 5, .split 4, .split 3, .split 2, .int .det 2 2 10 1 2 3 6937 6937 9420,
     .int .det 2 2 10 1 2 3 6937 6937 9393, .split 4, .int .det 2 2 10 1 2 3 6937 6937 9745,
     .int .det 2 2 5 1 2 3 7172 7172 9544, .split 3, .split 0, .int .det 0 2 5 1 2 3 7172 7172 8749,
     .int .det 2 2 5 1 2 3 7172 7172 9186, .clamp, .int .det 2 2 5 1 2 3 0 14344 9189, .split 5,
     .split 4, .ext .det 2 2 5 1 2 3 0 14344 9515, .ext .corr 2 2 5 1 2 3 0 14344 9063, .split 0,
     .ext .corr 0 2 5 1 2 3 0 14344 9080, .ext .corr 2 2 5 1 2 3 0 14344 9542, .split 5, .split 4,
     .split 3, .split 0, .int .det 3 2 10 1 2 3 6937 6937 10171,
     .int .det 3 2 10 1 2 3 6444 6444 10796, .split 5, .int .det 3 2 5 1 2 3 6561 6561 10801,
     .int .det 3 2 5 1 2 3 0 13122 10801, .split 3, .split 0, .int .det 3 2 5 1 2 3 6561 6561 9694,
     .int .det 3 2 5 1 2 3 6561 6561 10293, .clamp, .split 0, .int .det 3 2 5 1 2 3 0 13122 9983,
     .int .det 3 2 5 1 2 3 6561 6561 10639, .split 5, .split 4, .split 0,
     .ext .det 3 2 5 1 2 3 0 14344 10307, .ext .det 3 2 5 1 2 3 0 13122 10958, .split 0,
     .ext .corr 3 2 5 1 2 3 0 14344 9823, .ext .corr 3 2 5 1 2 3 0 13122 10447, .split 4,
     .ext .corr 3 2 5 1 2 3 0 14344 10618, .ext .corr 3 2 5 1 2 3 0 14344 10121, .split 0, .split 5,
     .split 4, .split 3, .split 4, .int .det 2 3 10 1 2 3 6444 6444 8443,
     .int .det 2 3 10 1 2 3 6444 6444 8223, .split 5, .int .det 2 3 5 1 2 3 6561 6561 8547,
     .split 2, .ext .det 2 3 10 1 2 3 0 13875 8558, .int .det 2 3 5 1 2 3 0 13122 8535, .split 3,
     .split 1, .int .det 2 3 5 1 2 3 6561 6561 8130, .int .det 2 3 5 1 2 3 6561 6561 7526, .clamp,
     .split 1, .int .det 2 3 5 1 2 3 0 13122 8336, .int .det 2 3 5 1 2 3 0 13122 7716, .split 5,
     .split 4, .split 1, .ext .det 2 3 5 1 2 3 0 14344 8715, .ext .corr 2 3 5 1 2 3 0 13122 8138,
     .split 1, .ext .corr 2 3 5 1 2 3 0 14344 8222, .ext .corr 2 3 5 1 2 3 0 13122 7611, .split 4,
     .ext .corr 2 3 5 1 2 3 0 14344 8431, .ext .corr 2 3 5 1 2 3 0 14344 7923, .split 2, .split 1,
     .split 0, .split 5, .split 3, .ext .det 3 3 10 1 2 3 0 0 9096, .ext .det 3 3 5 1 2 3 0 0 9358,
     .split 5, .split 3, .ext .det 3 3 10 1 2 3 0 13418 9096, .ext .corr 3 3 5 1 2 3 0 13653 9358,
     .ext .corr 3 3 5 1 2 3 0 13653 9213, .ext .corr 3 3 5 1 2 3 0 0 9796, .split 0,
     .ext .corr 3 3 5 1 2 3 0 0 8575, .ext .corr 3 3 5 1 2 3 0 0 9119,
     .ext .unit 3 3 5 1 2 3 0 0 9129]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 2500250, 3750374, 708208, 1607681⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.split 5, .split 1, .split 2, .clamp, .split 0, .schur false, .clamp,
     .ext .corr 3 2 10 1 1 3 0 13741 10203, .split 5, .split 3,
     .ext .corr 3 2 10 1 1 3 0 13741 9456, .split 0, .ext .corr 2 2 5 1 2 3 0 14344 9303,
     .ext .unit 3 2 5 1 2 3 0 14344 10385, .ext .unit 3 2 5 1 1 3 0 14210 9581, .split 4, .split 0,
     .split 3, .ext .corr 2 3 10 1 1 3 0 13741 8202, .ext .unit 2 3 5 1 2 2 0 14031 8458,
     .ext .unit 3 3 10 1 1 3 0 13351 9214, .ext .unit 3 3 5 1 1 3 0 14210 8224,
     .ext .unit 3 3 5 1 1 3 0 13586 9072]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 3750374, 5000500, (-191264), 1612665⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.splitAt 5 657232, .split 2, .split 3, .split 4, .split 3, .split 3, .clamp,
     .ext .det 3 3 10 1 1 10 6747 6747 8178, .clamp, .ext .corr 3 3 10 1 1 3 0 13741 8194, .clamp,
     .ext .corr 3 3 10 1 1 3 0 13351 8250, .clamp, .ext .unit 3 3 10 1 1 3 0 13351 7504, .clamp,
     .empty, .split 3, .split 1, .split 5, .split 4, .ext .det 3 2 10 1 1 10 7013 7013 8635,
     .ext .det 3 2 5 1 1 10 7247 7247 7906, .split 4, .split 4,
     .ext .corr 3 2 5 1 1 10 0 14495 8792, .ext .corr 3 2 5 1 1 10 0 14495 8468, .split 4,
     .ext .corr 3 2 5 1 1 10 0 14495 8104, .ext .corr 3 2 5 1 1 10 0 14495 7695, .split 0, .split 5,
     .split 4, .ext .det 2 3 10 1 1 10 7013 7013 7036, .split 2,
     .ext .det 2 3 5 1 1 10 6599 6599 6283, .ext .det 2 3 5 1 1 10 6599 6599 6137, .split 4,
     .split 5, .ext .corr 2 3 5 1 1 10 0 13197 7036, .ext .corr 2 3 5 1 1 10 0 13197 7036, .split 5,
     .ext .corr 2 3 5 1 1 10 0 13197 6212, .ext .unit 2 3 5 1 1 10 0 13197 6212, .split 2, .split 1,
     .split 5, .ext .det 3 3 10 1 1 10 0 0 7825, .split 4, .ext .corr 3 3 10 1 1 10 0 13494 8214,
     .ext .corr 3 3 5 1 1 10 0 13728 7384, .ext .unit 3 3 5 1 1 10 0 0 7087,
     .ext .unit 3 3 5 1 1 10 0 0 7338, .clamp, .split 2, .clamp,
     .ext .unit 3 3 5 1 1 3 0 14210 8001, .split 4, .split 3, .split 1, .split 4, .split 5,
     .int .det 3 2 5 1 2 10 0 14629 8962, .ext .corr 3 2 5 1 2 3 0 14344 8962, .clamp,
     .ext .corr 3 2 5 1 2 10 0 14629 8621, .split 0, .split 1, .split 5,
     .int .det 2 3 5 1 2 10 0 13264 7459, .ext .corr 2 3 5 1 2 10 0 13264 7459,
     .ext .corr 2 3 5 1 2 10 0 0 6800, .ext .unit 3 3 5 1 2 10 0 0 7972, .clamp,
     .ext .unit 3 3 5 1 2 3 0 13653 8419, .clamp, .ext .unit 3 3 13 1 1 10 0 14126 7452, .split 1,
     .split 3, .ext .unit 3 2 5 1 1 3 0 14210 8391, .ext .unit 3 2 5 1 1 3 0 14210 8684,
     .ext .unit 3 3 5 1 1 3 0 14210 7205]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89999000,
   0, 1250124, 2500250, 3750374, (-194308), 1112832⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.split 5, .split 2, .split 1, .split 2, .split 0, .split 2, .split 4,
     .int .det 1 1 13 3 3 5 0 0 9109, .ext .det 1 1 13 3 3 5 0 0 8609,
     .ext .det 1 1 13 3 3 5 0 0 8853, .ext .det 1 1 13 3 3 5 0 0 9182,
     .ext .det 1 1 13 3 3 5 0 0 8973, .ext .det 1 1 13 3 3 5 0 0 8627,
     .ext .det 1 1 13 3 10 13 0 0 8713, .split 2, .split 5, .split 4,
     .ext .det 1 1 13 3 3 5 0 13184 9061, .split 0, .ext .det 1 1 13 3 3 5 0 13184 8383,
     .ext .det 1 1 13 3 3 5 0 0 8689, .split 4, .ext .corr 1 1 13 3 3 5 0 13184 9061,
     .ext .corr 1 1 13 3 3 5 0 13184 8532, .split 1, .split 0, .split 2, .split 4,
     .ext .det 1 1 13 10 3 5 0 0 9026, .ext .corr 1 1 13 3 3 5 0 0 8476,
     .ext .corr 1 1 13 10 3 5 0 0 8715, .ext .corr 1 1 13 10 3 5 0 0 9059,
     .ext .corr 1 1 13 10 3 5 0 0 8525]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   1250124, 2500250, 2500250, 3750374, (-194308), 1112832⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 4, .split 2, .split 3, .split 4,
     .int .det 1 1 13 3 10 5 0 0 9431, .int .det 1 1 13 3 10 5 0 0 9204, .split 1, .split 0,
     .split 5, .split 3, .ext .det 1 1 13 2 10 5 0 0 9521, .ext .det 1 1 13 2 10 5 0 0 9686,
     .split 4, .int .det 1 1 13 3 10 10 0 13092 9711, .split 3,
     .ext .det 1 1 13 3 10 5 0 13326 9403, .ext .det 1 1 13 2 10 10 0 12935 9566,
     .ext .det 1 1 13 2 10 5 0 0 9778, .ext .det 1 1 13 2 10 5 0 0 9501, .split 3,
     .ext .det 1 1 13 3 10 5 0 0 9293, .ext .det 1 1 13 3 10 5 0 0 9577, .split 2, .split 3,
     .split 5, .ext .det 1 1 13 2 10 5 0 0 8804, .split 4, .ext .det 1 1 13 3 10 5 0 13326 8946,
     .ext .det 1 1 13 2 3 5 0 13027 8654, .split 5, .split 4, .ext .det 1 1 13 2 10 5 0 0 9209,
     .ext .det 1 1 13 2 10 5 0 0 8908, .split 5, .split 4, .ext .det 1 1 13 2 10 5 0 13170 9209,
     .ext .det 1 1 14 2 10 5 0 13916 8908, .split 3, .ext .det 1 1 13 2 10 5 0 13170 8988,
     .ext .det 1 1 14 2 10 5 0 13916 9145, .split 4, .ext .det 1 1 13 3 10 5 0 0 9024, .split 3,
     .ext .det 1 1 13 3 10 5 0 0 8596, .ext .det 1 1 14 2 10 5 0 0 8859, .split 4,
     .ext .det 1 1 13 3 10 5 0 0 9790, .split 3, .ext .det 1 1 13 3 10 5 0 0 9113,
     .ext .det 1 1 13 2 10 5 0 0 9403, .split 2, .split 4, .ext .det 1 1 13 3 10 5 0 0 9238,
     .split 0, .ext .det 1 1 13 2 10 5 0 0 8530, .ext .det 1 1 13 2 10 5 0 0 8861,
     .ext .det 1 1 13 3 10 5 0 0 8947, .split 4, .split 5, .split 3, .split 5,
     .ext .det 1 1 13 3 10 5 0 13326 9290, .ext .det 1 1 13 3 10 5 0 13326 9290, .split 5, .split 4,
     .ext .det 1 1 13 3 10 10 0 13092 9693, .split 0, .ext .det 1 1 13 3 10 5 0 13326 9272,
     .ext .det 1 1 13 3 10 5 0 0 9636, .split 4, .ext .det 1 1 13 3 10 10 0 13092 9693, .split 0,
     .ext .corr 1 1 14 3 10 10 0 13839 9272, .ext .corr 1 1 14 3 10 10 0 13839 9636, .split 3,
     .split 0, .ext .corr 1 1 13 3 10 5 0 13326 9126, .ext .corr 1 1 13 3 10 5 0 13326 9464,
     .split 5, .split 4, .ext .corr 1 1 13 3 10 10 0 13092 9693,
     .ext .corr 1 1 14 3 10 10 0 13839 9449, .split 0, .ext .corr 1 1 14 3 10 10 0 13839 9397,
     .ext .corr 1 1 14 3 10 10 0 13839 9764, .split 5, .split 3, .split 5, .split 0,
     .ext .det 1 1 13 3 10 5 0 13326 8589, .ext .det 1 1 13 3 10 5 0 0 8916, .split 1,
     .ext .corr 1 1 13 3 3 5 0 13184 8942, .ext .corr 1 1 13 3 3 5 0 13184 8551, .split 4, .split 5,
     .split 3, .ext .det 1 1 14 3 10 5 0 14073 9091, .split 0, .ext .det 1 1 14 2 10 5 0 13916 9080,
     .ext .corr 1 1 14 2 10 5 0 13916 9446, .split 1, .ext .corr 1 1 14 3 10 5 0 14073 9369,
     .ext .corr 1 1 14 3 10 5 0 14073 8967, .split 5, .split 3, .split 0,
     .ext .det 1 1 14 2 10 5 0 13916 8610, .ext .corr 1 1 14 2 10 5 0 0 8952, .split 1,
     .ext .corr 1 1 14 2 10 5 0 13916 9144, .ext .corr 1 1 14 2 10 5 0 0 8727, .split 3,
     .ext .corr 1 1 14 3 10 5 0 14073 8777, .split 0, .ext .corr 1 1 14 2 10 5 0 13916 8764,
     .ext .corr 1 1 14 2 10 5 0 13916 9122, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 3 3 5 0 13931 8589, .ext .corr 1 1 14 3 3 5 0 13931 8916,
     .ext .corr 1 1 14 3 3 5 0 13931 8748, .split 4, .split 5, .split 0,
     .ext .corr 1 1 14 3 10 5 0 14073 8997, .ext .corr 1 1 14 3 10 5 0 14073 9354, .split 0,
     .ext .corr 1 1 14 3 10 10 0 13839 8997, .ext .corr 1 1 14 3 10 10 0 13839 9354, .split 5,
     .split 0, .ext .corr 1 1 14 3 10 5 0 14073 8683, .ext .corr 1 1 14 3 10 5 0 14073 9033,
     .split 0, .ext .corr 1 1 14 3 10 5 0 14073 8683, .ext .corr 1 1 14 3 10 5 0 14073 9033]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   1250124, 2500250, 2500250, 3750374, (-194308), 1112832⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.split 5, .split 1, .split 4, .ext .det 1 1 13 3 10 5 0 0 9556, .split 2, .split 0,
     .ext .det 1 1 14 3 10 5 0 0 8822, .ext .det 1 1 14 3 10 5 0 0 9169,
     .ext .det 1 1 14 3 10 5 0 0 8935, .ext .det 1 1 13 3 10 5 0 0 8887, .split 4, .split 1,
     .split 0, .split 3, .split 5, .ext .det 1 1 13 3 10 5 0 0 9247, .split 2,
     .ext .corr 1 1 14 3 10 5 0 14073 9263, .ext .corr 1 1 14 3 10 5 0 0 9230, .split 2, .split 5,
     .split 1, .ext .det 1 1 14 3 10 5 0 0 9652, .ext .corr 1 1 14 3 10 5 0 0 9463, .split 5,
     .ext .corr 1 1 14 3 10 5 0 14073 9558, .ext .corr 1 1 14 3 10 10 0 13839 9558, .split 3,
     .ext .corr 1 1 14 3 10 5 0 0 9448, .ext .corr 1 1 14 3 10 5 0 0 9637, .split 3,
     .ext .corr 1 1 14 3 10 5 0 0 9593, .split 2, .ext .corr 1 1 14 3 10 5 0 0 9935,
     .ext .corr 1 1 14 3 10 5 0 0 9916, .split 3, .ext .corr 1 1 14 3 10 5 0 0 9038, .split 2,
     .ext .corr 1 1 14 3 10 5 0 0 9349, .ext .corr 1 1 14 3 10 5 0 0 9327, .split 1, .split 0,
     .split 3, .split 2, .split 5, .ext .corr 1 1 14 3 10 5 0 0 8699, .split 1,
     .ext .corr 1 1 14 3 10 5 0 14073 8793, .ext .corr 1 1 14 3 10 5 0 0 8603,
     .ext .corr 1 1 14 3 10 5 0 0 8638, .split 2, .split 5, .split 4,
     .ext .corr 1 1 14 3 10 5 0 0 9136, .ext .corr 1 1 14 3 10 5 0 0 8805, .split 4, .split 3,
     .ext .corr 1 1 14 3 10 5 0 14073 9054, .ext .corr 1 1 14 3 10 5 0 14073 9227, .split 3,
     .ext .corr 1 1 14 3 10 5 0 14073 8726, .ext .corr 1 1 14 3 10 5 0 14073 8893, .split 1,
     .split 4, .ext .corr 1 1 14 3 10 5 0 0 9192, .split 5, .ext .corr 1 1 14 3 10 5 0 0 8847,
     .ext .corr 1 1 14 3 10 5 0 0 8847, .ext .corr 1 1 14 3 10 5 0 0 8826, .split 3,
     .ext .corr 1 1 14 3 10 5 0 0 9002, .split 2, .split 5, .ext .corr 1 1 14 3 10 5 0 0 9339,
     .ext .corr 1 1 14 3 10 5 0 0 9339, .ext .corr 1 1 14 3 10 5 0 0 9290, .split 0, .split 3,
     .ext .corr 1 1 14 3 10 5 0 0 8280, .split 2, .split 5, .ext .corr 1 1 14 3 10 5 0 0 8572,
     .ext .corr 1 1 14 3 10 5 0 0 8572, .ext .corr 1 1 14 3 10 5 0 0 8518,
     .ext .corr 1 1 14 3 10 5 0 0 8731]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88748874, 89999000,
   0, 2500250, 2500250, 3750374, (-194308), 1112832⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.split 3, .split 2, .split 4, .ext .corr 2 1 13 3 3 5 0 0 9763,
     .ext .corr 2 1 13 3 3 5 0 0 9210, .ext .corr 2 1 13 3 10 5 0 0 9402, .split 2, .split 5,
     .split 0, .ext .det 2 1 13 3 10 5 0 0 9723, .ext .det 2 1 13 3 10 5 0 0 10156, .split 4,
     .split 0, .split 1, .split 2, .split 3, .ext .corr 2 1 13 3 10 5 0 0 10049,
     .ext .corr 2 1 13 3 10 10 0 0 10386, .ext .corr 2 1 13 3 10 5 0 0 10178,
     .ext .corr 2 1 13 3 10 10 0 0 9786, .ext .corr 2 1 13 3 10 10 0 0 10431, .split 0, .split 1,
     .split 3, .ext .corr 2 1 14 3 3 5 0 0 9483, .split 2, .split 3,
     .ext .corr 2 1 14 3 10 5 0 0 9733, .ext .corr 2 1 14 2 10 10 0 0 9929,
     .ext .corr 2 1 14 3 10 5 0 0 9787, .ext .corr 2 1 14 3 10 5 0 0 9206,
     .ext .unit 2 1 14 3 10 5 0 0 9843, .split 4, .ext .corr 2 1 14 3 10 5 0 0 10156, .split 3,
     .ext .corr 2 1 14 3 10 5 0 0 9364, .ext .unit 2 1 14 3 10 5 0 0 9723]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 88748874, 89999000,
   0, 2500250, 2500250, 3750374, (-194308), 1112832⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.split 0, .split 2, .split 3, .split 4, .ext .corr 1 2 13 3 3 5 0 0 8305,
     .ext .corr 1 2 13 3 3 5 0 0 7736, .split 1, .split 5, .ext .det 1 2 13 3 10 5 0 0 8559,
     .split 4, .split 0, .split 2, .split 3, .ext .corr 1 2 13 3 10 5 0 0 8572,
     .ext .corr 1 2 13 3 10 10 0 0 8818, .ext .corr 1 2 13 3 10 5 0 0 8655,
     .ext .corr 1 2 13 3 10 10 0 0 8999, .split 0, .split 2, .split 3,
     .ext .corr 1 2 13 3 3 5 0 0 8019, .split 3, .ext .corr 1 2 14 3 10 5 0 0 8182,
     .ext .corr 1 2 14 2 10 10 0 0 8322, .ext .corr 1 2 14 3 10 5 0 0 8070,
     .ext .corr 1 2 14 3 10 5 0 0 8413, .split 4, .ext .corr 1 2 13 3 10 5 0 0 8415, .split 5,
     .ext .det 1 2 13 2 10 5 0 0 7812, .ext .unit 1 2 14 3 10 5 0 0 7812, .split 3,
     .ext .corr 1 2 13 3 10 5 0 0 7933, .split 2, .split 4, .ext .corr 1 2 13 3 10 5 0 0 8581,
     .ext .unit 1 2 14 3 10 5 0 0 7949, .ext .unit 1 2 14 3 10 5 0 0 8240, .split 2,
     .ext .unit 2 2 13 3 10 5 0 0 8812, .ext .unit 2 2 13 3 10 5 0 0 8712]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 1250124, 2500250, 3750374, 1112832, 2419854⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 4, .split 5, .split 2,
     .ext .corr 1 1 13 10 3 5 0 13326 9061, .ext .corr 1 1 13 10 3 5 0 13326 8982,
     .ext .corr 1 1 13 10 3 5 0 13326 9023, .split 5, .split 2,
     .ext .corr 1 1 13 3 3 5 0 13184 8532, .split 4, .ext .corr 1 1 14 10 3 5 0 14073 8564,
     .ext .corr 1 1 14 10 3 5 0 14073 8236, .ext .unit 1 1 14 10 3 5 0 14073 8471, .split 2,
     .split 5, .split 4, .ext .corr 2 1 13 10 3 5 0 13607 9763,
     .ext .corr 2 1 13 3 3 5 0 13465 9210, .ext .unit 2 1 13 10 3 5 0 13607 9504,
     .ext .unit 2 1 14 10 3 5 0 0 9402, .split 0, .split 2, .split 1, .split 4, .split 0,
     .ext .corr 1 2 13 10 3 5 0 13607 8355, .ext .corr 1 2 13 10 3 5 0 0 8653,
     .ext .unit 1 2 13 3 3 5 0 13465 7943, .ext .unit 1 2 13 10 3 5 0 0 7834, .split 1,
     .ext .unit 1 2 14 10 3 5 0 0 8135, .ext .unit 1 2 14 10 3 5 0 0 7726,
     .ext .unit 2 2 13 10 3 5 0 0 8623, .ext .unit 1 1 14 10 3 5 0 14073 8700]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   1250124, 2500250, 2500250, 3750374, 1112832, 2419854⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.split 1, .split 0, .splitAt 5 1672094, .split 4, .split 2, .split 3, .split 5,
     .ext .corr 1 1 13 3 3 10 0 12949 9290, .ext .corr 1 1 14 3 3 10 0 13696 9290, .split 5,
     .split 5, .split 0, .ext .corr 1 1 14 3 10 10 0 13839 9397,
     .ext .corr 1 1 14 3 10 10 0 13839 9764, .ext .corr 1 1 14 3 10 10 0 13839 9576,
     .ext .unit 1 1 14 3 10 10 0 13839 9576, .split 3, .split 5, .split 4,
     .ext .corr 1 1 14 10 10 5 0 14215 9353, .ext .corr 1 1 14 3 10 5 0 14073 9095, .split 0,
     .ext .corr 1 1 14 10 10 5 0 14215 9063, .ext .unit 1 1 14 10 10 5 0 14215 9403, .split 5,
     .split 4, .split 5, .ext .corr 1 1 14 3 10 10 0 13839 9666,
     .ext .corr 1 1 14 3 10 10 0 13839 9666, .split 3, .split 0,
     .ext .corr 1 1 14 3 10 5 0 14073 9136, .ext .corr 1 1 14 3 10 5 0 14073 9494, .split 5,
     .ext .corr 1 1 14 3 10 10 0 13839 9496, .ext .unit 1 1 14 3 10 10 0 13839 9496, .split 2,
     .ext .unit 1 1 14 3 10 10 0 13839 9547, .ext .unit 1 1 14 3 10 10 0 13839 9526, .split 2,
     .split 5, .split 3, .split 4, .ext .corr 1 1 14 3 3 5 0 13931 8897,
     .ext .corr 1 1 14 3 3 5 0 13931 8590, .split 4, .split 0,
     .ext .corr 1 1 14 3 10 10 0 17964 8997, .ext .unit 1 1 14 3 10 10 0 13839 9354,
     .ext .unit 1 1 14 3 3 10 0 17679 8853, .ext .unit 1 1 14 3 3 10 0 13696 8868, .split 3,
     .split 5, .split 4, .split 0, .ext .corr 1 1 14 3 10 5 0 14073 8638,
     .ext .corr 1 1 14 3 10 5 0 14073 8968, .split 5, .ext .corr 1 1 14 3 3 5 0 13931 8461,
     .ext .unit 1 1 14 3 3 5 0 13931 8461, .ext .unit 1 1 14 3 3 5 0 13931 8636, .split 5, .split 4,
     .split 2, .split 3, .ext .corr 1 1 14 3 10 5 0 14073 9030,
     .ext .unit 1 1 14 3 10 10 0 13839 9206, .split 1, .split 3,
     .ext .corr 1 1 14 3 10 5 0 14073 9183, .ext .unit 1 1 14 3 10 5 0 14073 9373,
     .ext .unit 1 1 14 3 10 5 0 0 8864, .split 2, .ext .unit 1 1 14 3 10 5 0 14073 8773, .split 3,
     .ext .unit 1 1 14 3 10 5 0 14073 8629, .ext .unit 1 1 14 3 10 5 0 14073 8806,
     .ext .unit 1 1 14 3 10 5 0 14073 8924, .split 3, .ext .unit 1 1 14 10 3 10 0 13839 8996,
     .ext .unit 1 1 14 3 3 10 0 17679 9284, .split 5, .split 2, .split 4, .splitAt 5 1394676,
     .split 3, .ext .corr 2 1 13 3 3 10 0 13231 10046, .split 0, .split 1,
     .ext .corr 2 1 14 3 10 10 0 14120 10379, .ext .corr 2 1 14 3 10 10 0 0 9966,
     .ext .unit 2 1 14 3 10 10 0 0 10640, .ext .unit 2 1 14 3 10 10 0 14120 10203, .split 0,
     .split 3, .split 2, .ext .unit 2 1 14 3 3 5 0 14212 9303, .ext .unit 2 1 14 3 3 5 0 0 9252,
     .ext .unit 2 1 14 3 3 10 0 13978 9594, .ext .unit 2 1 14 3 3 10 0 0 9843, .split 4, .split 3,
     .ext .unit 2 1 14 10 10 5 0 0 9986, .ext .unit 2 1 14 3 10 10 0 0 10369,
     .ext .unit 2 1 14 3 10 5 0 0 9524, .ext .unit 2 1 14 3 3 10 0 13978 9898, .split 0, .split 2,
     .split 5, .split 4, .splitAt 5 1367314, .split 3, .ext .corr 1 2 13 3 3 10 0 13231 8511,
     .split 4, .ext .corr 1 2 14 3 10 10 0 14120 8891, .ext .unit 1 2 14 3 10 10 0 14120 8630,
     .ext .unit 1 2 14 3 10 10 0 14120 8625, .split 3, .split 2,
     .ext .unit 1 2 14 3 3 5 0 14212 7955, .ext .unit 1 2 14 3 3 5 0 0 7899,
     .ext .unit 1 2 14 3 3 10 0 13978 8165, .ext .unit 1 2 14 3 3 10 0 13978 8349, .split 4,
     .split 3, .ext .unit 1 2 14 10 10 5 0 0 8442, .ext .unit 1 2 14 3 10 10 0 0 8717,
     .ext .unit 1 2 14 3 3 5 0 0 7918, .ext .unit 2 2 14 3 3 10 0 0 9017]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89999000,
   0, 1250124, 3750374, 5000500, (-194308), 1016260⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.split 2, .split 5, .split 4, .split 2, .split 0, .ext .det 1 1 13 3 3 13 0 0 7752,
     .ext .det 1 1 13 3 3 13 0 0 8044, .ext .det 1 1 13 3 3 13 0 0 7805, .split 4,
     .ext .det 1 1 13 2 3 13 0 0 7214, .ext .det 1 1 13 2 3 13 0 0 6714, .split 4, .split 5,
     .split 4, .ext .det 1 1 13 3 3 13 0 13582 8038, .ext .corr 1 1 13 3 3 13 0 13582 7652,
     .split 1, .ext .corr 1 1 13 3 3 5 0 13184 8051, .ext .corr 1 1 13 3 3 5 0 13184 7646, .split 5,
     .split 4, .ext .corr 1 1 13 3 3 13 0 13582 7214, .split 0,
     .ext .corr 1 1 14 3 3 13 0 14329 6580, .ext .corr 1 1 14 3 3 13 0 0 6853, .split 4,
     .ext .corr 1 1 14 3 3 13 0 14329 7214, .split 0, .ext .corr 1 1 14 3 2 13 0 14172 6580,
     .ext .corr 1 1 14 3 2 13 0 14172 6853, .split 4, .split 1, .split 2, .split 0,
     .ext .corr 1 1 13 3 3 13 0 0 7765, .ext .corr 1 1 13 3 3 13 0 0 8062,
     .ext .corr 1 1 14 3 3 13 0 0 7804, .ext .corr 1 1 13 3 3 13 0 0 7447, .split 1, .split 0,
     .split 2, .split 4, .ext .corr 1 1 14 3 3 13 0 0 7096, .ext .corr 1 1 14 3 3 13 0 0 6568,
     .ext .corr 1 1 14 3 3 13 0 0 6681, .ext .corr 1 1 14 3 3 13 0 0 7046,
     .ext .unit 1 1 14 3 3 13 0 0 6440]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   1250124, 2500250, 3750374, 4375436, (-194308), 1016260⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.split 5, .split 3, .split 1, .split 2, .split 4, .split 0, .ext .det 1 1 13 2 3 5 0 0 8323,
     .ext .det 1 1 13 2 3 5 0 0 8645, .ext .det 1 1 13 2 3 5 0 0 8102,
     .ext .det 1 1 14 2 10 5 0 0 8214, .ext .det 1 1 13 2 3 5 0 0 7838, .split 1, .split 0,
     .split 2, .split 5, .split 3, .ext .det 1 1 14 2 10 5 0 0 8311,
     .ext .det 1 1 14 2 10 5 0 0 8456, .split 4, .split 5, .ext .det 1 1 14 2 10 5 0 13916 8567,
     .ext .det 1 1 14 2 10 5 0 13916 8567, .split 5, .ext .det 1 1 14 2 10 5 0 13916 8182,
     .ext .det 1 1 14 2 3 5 0 13774 8182, .split 4, .ext .det 1 1 14 2 10 5 0 0 8501,
     .ext .corr 1 1 14 2 10 5 0 0 8096, .split 2, .ext .det 1 1 14 2 10 5 0 0 8724,
     .ext .corr 1 1 14 2 10 5 0 0 8650, .split 2, .ext .corr 1 1 14 2 10 5 0 0 8116,
     .ext .corr 1 1 14 2 10 5 0 0 8037, .split 3, .split 5, .split 4, .split 5,
     .ext .det 1 1 14 2 3 5 0 13774 8241, .ext .corr 1 1 14 3 3 5 0 13931 8241, .split 5, .split 0,
     .ext .corr 1 1 14 2 3 5 0 13774 7696, .ext .corr 1 1 14 2 3 5 0 0 8004,
     .ext .corr 1 1 14 2 3 5 0 13774 7846, .split 4, .split 1, .ext .corr 1 1 14 3 3 5 0 13931 8444,
     .ext .corr 1 1 14 3 3 5 0 13931 8034, .split 5, .ext .corr 1 1 14 2 3 5 0 13774 7846,
     .ext .corr 1 1 14 3 3 5 0 13931 7846, .split 5, .split 1, .split 4, .split 5, .split 3,
     .ext .det 1 1 14 2 10 5 0 13916 8629, .split 0, .ext .corr 1 1 14 2 10 5 0 13916 8614,
     .ext .corr 1 1 14 2 10 5 0 0 8972, .split 0, .ext .corr 1 1 14 2 10 5 0 13916 8535,
     .ext .corr 1 1 14 2 10 5 0 13916 8884, .split 5, .split 3,
     .ext .corr 1 1 14 2 3 5 0 13774 8233, .split 0, .ext .corr 1 1 14 2 10 5 0 13916 8216,
     .ext .corr 1 1 14 2 10 5 0 0 8564, .split 3, .ext .corr 1 1 14 2 3 5 0 13774 8233,
     .ext .corr 1 1 14 2 3 5 0 13774 8385, .split 0, .split 2, .split 4,
     .ext .corr 1 1 14 2 10 5 0 0 8150, .ext .corr 1 1 14 2 3 5 0 0 7749,
     .ext .corr 1 1 14 2 10 5 0 0 7876, .ext .corr 1 1 14 2 10 5 0 0 8246, .split 4, .split 1,
     .split 5, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 8535, .ext .corr 1 1 14 2 3 5 0 13774 8884,
     .split 0, .ext .corr 1 1 14 2 3 5 0 13774 8535, .ext .corr 1 1 14 2 3 5 0 13774 8884, .split 0,
     .split 2, .ext .corr 1 1 14 2 3 5 0 13774 8150, .ext .corr 1 1 14 2 10 5 0 0 8081,
     .ext .corr 1 1 14 2 3 5 0 0 8450, .split 2, .split 5, .split 0,
     .ext .corr 1 1 14 2 3 5 0 13774 7968, .ext .corr 1 1 14 2 3 5 0 13774 8300,
     .ext .unit 1 1 14 2 3 5 0 13774 8130, .split 1, .split 5, .ext .corr 1 1 14 2 3 5 0 13774 8262,
     .ext .corr 1 1 14 2 3 5 0 13774 8262, .split 3, .ext .corr 1 1 14 2 3 5 0 0 7748,
     .ext .unit 1 1 14 2 3 5 0 0 7892]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   1250124, 2500250, 4375436, 5000500, (-194308), 1016260⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.split 1, .split 5, .split 3, .split 0, .split 2, .split 4, .ext .det 1 1 14 2 3 5 0 0 7525,
     .ext .det 1 1 14 2 3 13 0 0 7042, .ext .corr 1 1 14 2 3 13 0 0 7163,
     .ext .corr 1 1 14 2 3 13 0 0 7531, .split 0, .split 2, .split 4, .split 5,
     .ext .det 1 1 14 2 10 5 0 0 7745, .split 5, .ext .det 1 1 14 2 3 5 0 13774 7745,
     .ext .corr 1 1 14 2 3 5 0 13774 7745, .split 2, .split 3, .ext .corr 1 1 14 2 3 5 0 0 7222,
     .ext .corr 1 1 14 2 3 5 0 0 7347, .ext .corr 1 1 14 2 3 5 0 0 7216, .split 4,
     .ext .corr 1 1 14 2 10 5 0 0 7636, .ext .corr 1 1 14 2 3 5 0 0 7110, .split 2,
     .ext .corr 1 1 14 2 3 5 0 0 7831, .ext .corr 1 1 14 2 10 5 0 0 7708, .split 3, .split 5,
     .split 4, .split 2, .ext .corr 1 1 14 2 3 5 0 13774 7674, .ext .corr 1 1 14 2 3 5 0 13774 7559,
     .split 2, .ext .corr 1 1 14 2 3 5 0 13774 7187, .ext .corr 1 1 14 2 3 13 0 14172 7044,
     .split 4, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 7469, .ext .corr 1 1 14 2 3 5 0 13774 7775,
     .split 0, .ext .unit 1 1 14 2 3 5 0 17835 6973, .ext .unit 1 1 14 2 3 5 0 13774 7270, .split 5,
     .split 4, .split 2, .split 5, .ext .corr 1 1 14 2 3 5 0 13774 7906,
     .ext .corr 1 1 14 2 3 5 0 13774 7906, .split 0, .split 5, .ext .corr 1 1 14 2 3 5 0 13774 7636,
     .ext .corr 1 1 14 2 3 5 0 13774 7636, .ext .corr 1 1 14 2 3 5 0 0 7967, .split 2, .split 5,
     .ext .corr 1 1 14 2 3 5 0 13774 7405, .ext .corr 1 1 14 2 3 5 0 13774 7405, .split 0, .split 3,
     .ext .corr 1 1 14 2 3 5 0 13774 7049, .split 2, .ext .corr 1 1 14 2 3 5 0 13774 7213,
     .ext .corr 1 1 14 2 3 5 0 0 7141, .ext .unit 1 1 14 2 3 5 0 0 7431, .split 4, .split 5,
     .split 0, .ext .corr 1 1 14 2 3 5 0 17835 7692, .split 2, .ext .corr 1 1 14 2 3 5 0 13774 8076,
     .ext .corr 1 1 14 2 3 5 0 0 7967, .ext .unit 1 1 14 2 3 5 0 13774 7853,
     .ext .unit 1 1 14 2 3 5 0 13774 7337, .split 0, .split 2, .split 5, .split 3,
     .ext .corr 1 1 14 2 3 13 0 0 6841, .ext .corr 1 1 14 2 3 5 0 0 7039, .split 3, .split 5,
     .split 1, .ext .corr 1 1 14 2 3 5 0 0 6956, .ext .corr 1 1 14 2 3 5 0 0 6723, .split 4,
     .ext .corr 1 1 14 2 3 5 0 13774 7086, .ext .unit 1 1 14 2 3 5 0 13774 6577, .split 5, .split 4,
     .ext .corr 1 1 14 2 3 5 0 0 7292, .split 0, .ext .corr 1 1 14 2 3 5 0 0 6696,
     .ext .unit 1 1 14 2 3 5 0 0 6841, .ext .unit 1 1 14 2 3 5 0 13774 7039, .split 5,
     .ext .corr 1 1 14 2 3 13 0 0 6796, .split 4, .split 3, .ext .corr 1 1 14 2 3 5 0 0 6966,
     .ext .unit 1 1 14 2 3 5 0 0 7176, .ext .unit 1 1 14 2 3 5 0 0 6513, .split 2, .split 3,
     .ext .unit 1 1 14 2 3 5 0 0 7128, .ext .unit 1 1 14 2 3 5 0 0 7348,
     .ext .unit 1 1 14 2 3 5 0 0 7093]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   1250124, 2500250, 3750374, 5000500, (-194308), 1016260⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.split 4, .split 1, .split 5, .split 2, .split 3, .ext .det 1 1 14 2 10 13 0 0 8124,
     .ext .corr 1 1 14 2 10 5 0 0 8391, .ext .corr 1 1 14 2 10 13 0 0 8147, .split 0, .split 3,
     .split 2, .split 5, .ext .corr 1 1 14 3 3 5 0 0 7969, .split 4,
     .ext .corr 1 1 14 3 3 5 0 0 8169, .ext .corr 1 1 14 3 3 5 0 0 7755, .split 1,
     .ext .corr 1 1 14 3 10 5 0 0 7971, .ext .corr 1 1 14 3 10 5 0 0 7766, .split 2, .split 4,
     .split 5, .ext .corr 1 1 14 2 10 5 0 0 8429, .split 5, .ext .corr 1 1 14 3 10 5 0 14073 8429,
     .ext .corr 1 1 14 3 10 5 0 14073 8429, .split 5, .ext .corr 1 1 14 2 10 5 0 0 8002, .split 3,
     .ext .corr 1 1 14 3 3 5 0 13931 7930, .split 2, .ext .corr 1 1 14 2 10 5 0 13916 8105,
     .ext .corr 1 1 14 2 10 5 0 0 8057, .split 4, .split 1, .ext .corr 1 1 14 3 10 5 0 0 8454,
     .ext .corr 1 1 14 3 10 5 0 0 8244, .split 3, .ext .corr 1 1 14 3 10 5 0 0 7823,
     .ext .unit 1 1 14 2 10 5 0 0 7980, .split 3, .ext .corr 1 1 14 3 3 5 0 0 8239, .split 4,
     .split 2, .ext .corr 1 1 14 3 10 5 0 0 8780, .ext .corr 1 1 14 3 10 5 0 0 8701,
     .ext .unit 1 1 14 2 10 5 0 0 8293, .split 5, .ext .corr 1 1 14 2 10 5 0 0 7763, .split 2,
     .split 3, .ext .corr 1 1 14 3 3 5 0 0 7700, .split 3, .ext .unit 1 1 14 3 10 5 0 0 7877,
     .ext .unit 1 1 14 2 10 5 0 0 8030, .ext .unit 1 1 14 3 10 5 0 0 7711, .split 1, .split 0,
     .split 2, .split 5, .split 4, .ext .corr 1 1 14 2 10 13 0 0 7387,
     .ext .corr 1 1 14 2 3 13 0 0 6837, .split 3, .split 4, .split 1,
     .ext .corr 1 1 14 3 3 13 0 0 7391, .ext .corr 1 1 14 3 3 13 0 0 7173,
     .ext .unit 1 1 14 2 3 13 0 0 6741, .split 4, .split 2, .split 5,
     .ext .corr 1 1 14 2 3 5 0 0 7547, .ext .unit 1 1 14 2 3 5 0 13774 7547,
     .ext .unit 1 1 14 2 3 5 0 0 7483, .ext .unit 1 1 14 2 3 5 0 0 6956, .split 3, .split 4,
     .ext .corr 1 1 14 3 3 13 0 0 7142, .ext .unit 1 1 14 2 3 13 0 0 6563, .split 4, .split 5,
     .ext .corr 1 1 14 2 10 13 0 0 7380, .ext .unit 1 1 14 2 10 5 0 0 7380,
     .ext .unit 1 1 14 2 10 13 0 0 6782, .split 2, .split 3, .ext .unit 1 1 14 2 3 13 0 0 7323,
     .ext .unit 1 1 14 2 10 5 0 0 7572, .ext .unit 1 1 14 2 10 13 0 0 7279, .split 2,
     .ext .unit 1 1 14 2 3 13 0 0 6794, .ext .unit 1 1 14 2 10 13 0 0 6629]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89999000,
   0, 2500250, 3750374, 5000500, 1016260, 2226828⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 2, .split 3, .ext .unit 1 1 13 3 2 5 0 16341 7824,
     .split 4, .split 2, .ext .unit 1 1 14 3 3 5 0 13931 8123, .ext .unit 1 1 14 3 3 5 0 13931 8044,
     .ext .unit 1 1 14 3 3 5 0 13931 7697, .split 5, .split 3,
     .ext .corr 1 1 14 3 3 13 0 14329 7627, .split 4, .ext .corr 1 1 14 3 3 5 0 13931 7911,
     .ext .unit 1 1 14 3 3 13 0 14329 7482, .ext .unit 1 1 14 3 3 5 0 13931 7655, .split 2,
     .ext .unit 1 1 14 3 2 13 0 14172 6973, .split 3, .ext .unit 1 1 7 3 2 13 0 14172 6650,
     .ext .unit 1 1 14 3 3 13 0 14329 6717, .ext .unit 1 1 14 3 2 5 0 13774 7326, .split 4,
     .splitAt 5 1495154, .split 2, .split 5, .split 3, .split 4,
     .ext .corr 1 1 14 3 3 5 0 13931 8241, .ext .unit 1 1 14 3 3 5 0 13931 7846, .split 4, .split 0,
     .ext .unit 1 1 14 3 3 5 0 18148 8328, .ext .unit 1 1 14 3 3 5 0 13931 8669,
     .ext .unit 1 1 14 2 3 5 0 13774 8087, .ext .unit 1 1 14 3 3 5 0 13931 8160, .split 3, .split 5,
     .split 4, .split 1, .split 0, .ext .corr 1 1 14 3 3 5 0 13931 8126,
     .ext .corr 1 1 14 3 3 5 0 0 8448, .ext .unit 1 1 14 3 3 5 0 0 7866, .split 2,
     .ext .unit 1 1 14 3 3 5 0 13931 7695, .ext .unit 1 1 14 3 3 5 0 0 7580,
     .ext .unit 1 1 14 3 3 5 0 13931 7865, .split 4, .split 2, .ext .unit 1 1 14 3 3 5 0 13931 8386,
     .split 2, .ext .unit 1 1 14 3 10 5 0 14073 8326, .ext .unit 1 1 14 3 10 5 0 0 8283, .split 3,
     .ext .unit 1 1 14 3 3 5 0 13931 7820, .ext .unit 1 1 16 3 3 5 0 15686 7976,
     .ext .unit 1 1 14 3 3 5 0 18148 8076, .split 2, .split 0, .ext .unit 1 1 14 2 3 5 0 17835 7099,
     .ext .unit 1 1 14 2 3 5 0 17835 7403, .split 5, .split 3, .split 4,
     .ext .unit 1 1 14 3 3 5 0 13931 7137, .ext .unit 1 1 16 3 3 5 0 15686 6557, .split 4,
     .ext .unit 1 1 16 3 3 5 0 15686 7375, .ext .unit 1 1 16 2 3 5 0 15530 6776,
     .ext .unit 1 1 16 3 3 5 0 15686 6960]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88748874, 89999000,
   0, 2500250, 3750374, 5000500, (-194308), 2236313⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.split 2, .split 3, .split 1, .split 0, .split 5, .split 4, .ext .corr 2 1 13 3 3 13 0 0 8533,
     .ext .corr 2 1 13 3 3 13 0 0 7649, .split 4, .split 2, .split 3,
     .ext .unit 2 1 13 3 2 5 0 0 8545, .ext .unit 2 1 14 3 3 5 0 14212 8631,
     .ext .unit 2 1 14 3 3 5 0 0 8488, .ext .unit 2 1 14 3 2 5 0 0 7649,
     .ext .unit 2 1 14 3 3 13 0 0 8476, .ext .unit 2 1 14 3 3 13 0 0 7840, .split 4, .split 1,
     .split 0, .splitAt 5 835714, .split 3, .ext .corr 2 1 14 2 3 5 0 0 8773, .split 2,
     .ext .corr 2 1 14 2 10 5 0 0 9109, .ext .corr 2 1 14 2 10 5 0 0 9035, .split 2,
     .splitAt 5 1323432, .split 4, .split 3, .ext .corr 2 1 14 3 3 5 0 0 9003,
     .ext .unit 2 1 14 2 3 5 0 0 9305, .ext .unit 2 1 14 2 3 5 0 0 8741,
     .ext .unit 2 1 14 3 3 5 0 14212 8945, .ext .unit 2 1 14 3 3 5 0 0 8867,
     .ext .unit 2 1 14 2 3 5 0 0 9319, .ext .unit 2 1 14 2 3 5 0 0 8649, .split 2, .split 3,
     .ext .unit 2 1 14 2 3 5 0 0 7867, .ext .unit 2 1 14 2 3 5 0 0 8139,
     .ext .unit 2 1 14 2 3 5 0 0 7858, .split 3, .ext .unit 2 1 14 3 3 13 0 0 7825, .split 4,
     .ext .unit 2 1 14 3 10 5 0 0 8704, .ext .unit 2 1 14 2 3 5 0 0 7637]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 88748874, 89999000,
   0, 2500250, 3750374, 5000500, (-194308), 2243277⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.split 0, .split 2, .split 3, .split 1, .split 0, .split 4, .split 5,
     .ext .corr 1 2 13 3 3 13 0 0 7084, .split 2, .ext .unit 1 2 14 3 2 5 0 14055 7130,
     .ext .unit 1 2 14 3 3 5 0 0 7036, .splitAt 5 899606, .ext .corr 1 2 13 3 3 13 0 0 6139,
     .ext .unit 1 2 14 3 2 5 0 0 6139, .ext .unit 1 2 14 3 3 13 0 0 6910,
     .ext .unit 1 2 14 3 3 13 0 0 6291, .split 4, .split 1, .split 0, .clamp, .split 2, .split 1,
     .splitAt 5 775252, .ext .corr 1 2 14 2 3 5 0 0 7505, .split 3, .split 3,
     .ext .unit 1 2 14 3 3 5 0 0 7370, .ext .unit 1 2 14 3 3 5 0 0 7455,
     .ext .unit 1 2 14 2 3 5 0 0 7622, .ext .unit 1 2 14 2 3 5 0 0 7279,
     .ext .unit 1 2 14 3 3 5 0 0 7305, .ext .unit 1 2 14 2 3 5 0 0 7650,
     .ext .unit 1 2 14 2 3 5 0 0 7019, .split 2, .split 3, .ext .unit 1 2 14 2 3 5 0 0 6231,
     .ext .unit 1 2 14 2 3 5 0 0 6414, .ext .unit 1 2 14 2 3 5 0 0 6166, .split 3,
     .ext .unit 1 2 14 3 3 13 0 0 6273, .split 4, .ext .unit 1 2 14 3 10 5 0 0 7063,
     .ext .unit 1 2 14 2 3 5 0 0 5913, .split 2, .ext .unit 2 2 14 3 3 5 0 0 7218,
     .ext .unit 2 2 14 3 3 13 0 0 6955]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88123812,
   2500250, 3125312, 3750374, 4375436, (-378908), 599238⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 5, .split 5, .split 1, .ext .det 1 1 13 1 10 5 16492 0 9095,
     .ext .det 1 1 13 1 10 5 13103 0 8656, .split 0, .split 1, .split 3,
     .ext .det 1 1 13 1 3 10 7869 7869 8821, .split 4, .ext .det 1 1 13 1 10 10 8011 8011 9177,
     .ext .det 1 1 14 1 3 10 8616 8616 8832, .split 4, .split 3,
     .ext .det 1 1 13 1 3 10 6363 6363 8567, .ext .det 1 1 13 1 10 10 8011 8011 8747, .split 3,
     .ext .det 1 1 13 1 3 5 6480 6480 8215, .ext .det 1 1 14 1 3 10 6736 6736 8388, .split 4,
     .split 3, .split 1, .ext .det 1 1 13 1 3 10 6363 6363 9358,
     .ext .det 1 1 13 1 3 10 6363 6363 8922, .split 1, .ext .det 1 1 13 1 10 10 8011 8011 9571,
     .ext .det 1 1 13 1 10 10 6434 6434 9124, .split 3, .split 1,
     .ext .det 1 1 13 1 3 5 6480 6480 9011, .ext .det 1 1 13 1 3 5 6480 6480 8562, .split 1,
     .ext .det 1 1 14 1 3 10 6736 6736 9217, .ext .det 1 1 14 1 3 10 6736 6736 8755, .split 5,
     .split 4, .split 5, .split 1, .ext .det 1 1 13 1 3 10 0 15738 9263,
     .ext .det 1 1 13 1 3 10 0 15738 8831, .ext .det 1 1 13 1 3 10 0 15738 9049, .split 1, .split 3,
     .ext .det 1 1 14 1 3 10 0 17232 8824, .split 0, .clamp, .ext .det 1 1 14 1 3 10 0 13473 8832,
     .ext .corr 1 1 14 1 3 10 0 17232 9217, .split 3, .split 0,
     .ext .det 1 1 14 1 3 10 0 13473 8215, .ext .det 1 1 14 1 3 10 0 13473 8562, .split 2,
     .ext .corr 1 1 14 1 3 10 0 13473 8591, .ext .corr 1 1 14 1 3 10 0 13473 8540, .split 4,
     .split 3, .ext .corr 1 1 14 2 3 10 0 17366 8955, .ext .corr 1 1 14 1 3 10 0 17232 9152,
     .split 3, .ext .corr 1 1 14 1 3 10 0 17232 8606, .ext .corr 1 1 14 1 3 10 0 17232 8795]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88123812,
   3125312, 3750374, 3750374, 4375436, (-378908), 599238⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.split 5, .split 5, .split 4, .ext .det 1 1 14 1 10 10 13615 0 9519,
     .ext .det 1 1 14 1 10 10 13615 0 9148, .split 4, .split 3, .split 2,
     .ext .det 1 1 14 1 10 10 6807 6807 9398, .split 0, .ext .det 1 1 14 1 10 10 6807 6807 9172,
     .ext .det 1 1 14 1 10 10 6807 6807 9586, .split 2, .split 0,
     .ext .det 1 1 14 1 10 10 6807 6807 9457, .ext .det 1 1 14 1 10 10 6807 6807 9902, .split 5,
     .ext .det 1 1 14 1 10 10 6807 6807 9658, .split 0, .ext .det 1 1 14 1 10 10 0 13615 9440,
     .ext .det 1 1 14 1 10 10 0 13615 9890, .split 3, .split 2, .split 0,
     .ext .det 1 1 14 1 10 10 6807 6807 8846, .ext .det 1 1 14 1 10 10 6807 6807 9247, .split 1,
     .ext .det 1 1 14 1 10 10 6807 6807 9231, .ext .det 1 1 14 1 10 10 6807 6807 8761, .split 2,
     .split 4, .ext .det 1 1 14 1 10 10 6807 6807 9400, .ext .corr 1 1 14 1 10 10 6807 6807 9205,
     .split 5, .ext .det 1 1 14 1 10 10 6807 6807 9272, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9060, .ext .corr 1 1 14 1 10 10 0 13615 9498, .split 5,
     .split 4, .split 1, .split 0, .clamp, .ext .det 1 1 14 1 10 10 0 17517 9534, .split 3,
     .split 2, .clamp, .ext .det 1 1 14 1 10 10 0 13615 9838,
     .ext .corr 1 1 14 1 10 10 0 13615 9816, .ext .corr 1 1 14 1 10 10 0 17517 10134, .split 3,
     .split 5, .ext .det 1 1 14 1 10 10 0 13615 9157, .ext .corr 1 1 14 1 10 10 0 13615 9157,
     .split 0, .ext .corr 1 1 14 1 10 10 0 17517 9216, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 9660, .ext .corr 1 1 14 1 10 10 0 13615 9645, .split 3,
     .split 5, .split 0, .ext .corr 1 1 14 1 10 10 0 17517 8825,
     .ext .corr 1 1 14 1 10 10 0 13615 9227, .ext .corr 1 1 14 1 3 10 0 17232 9020, .split 5,
     .split 1, .ext .corr 1 1 14 1 10 10 0 17517 9528, .ext .corr 1 1 14 1 10 10 0 13615 9043,
     .ext .corr 1 1 14 1 10 10 0 17517 9288, .split 4, .split 5, .split 3,
     .ext .corr 1 1 14 1 10 10 0 13615 9386, .ext .corr 1 1 14 1 10 10 0 17517 9665,
     .ext .corr 1 1 14 1 10 4 0 17517 9519, .split 3, .ext .corr 1 1 14 1 3 10 0 17232 9020,
     .split 0, .ext .corr 1 1 14 1 10 10 0 17517 9077, .ext .corr 1 1 14 1 10 10 0 17517 9513]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88123812,
   2500250, 3750374, 4375436, 5000500, (-378908), 599238⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.split 5, .split 3, .split 4, .split 5, .ext .det 1 1 14 1 3 5 6854 6854 8300, .split 3,
     .split 0, .ext .det 1 1 14 1 3 5 6854 6854 8046, .ext .det 1 1 14 1 3 5 6854 6854 8391,
     .split 2, .ext .det 1 1 14 1 3 10 6736 6736 8427, .split 0,
     .ext .det 1 1 14 1 3 5 6854 6854 8182, .ext .det 1 1 14 1 3 5 6854 6854 8548, .split 5,
     .ext .det 1 1 14 1 3 5 6854 6854 7853, .split 3, .split 1,
     .ext .det 1 1 14 1 3 5 6854 6854 8008, .ext .det 1 1 14 1 3 5 6854 6854 7528, .split 2,
     .ext .corr 1 1 14 1 3 5 6854 6854 7985, .split 0, .ext .corr 1 1 14 1 3 5 6854 6854 7725,
     .ext .corr 1 1 14 1 3 5 6854 6854 8079, .split 4, .split 5, .split 0,
     .ext .det 1 1 14 1 10 10 13615 0 8534, .ext .det 1 1 14 1 10 10 13615 0 8940, .split 1,
     .split 3, .split 4, .ext .det 1 1 14 1 10 10 8758 8758 8953,
     .ext .det 1 1 14 1 3 10 8616 8616 8740, .split 5, .ext .det 1 1 14 1 10 10 8758 8758 9113,
     .ext .corr 1 1 14 1 10 10 0 17517 9113, .split 3, .split 2,
     .ext .det 1 1 14 1 3 10 6736 6736 8394, .split 0, .ext .corr 1 1 14 1 10 10 6807 6807 8145,
     .ext .corr 1 1 14 1 10 10 0 0 8527, .split 2, .clamp, .ext .corr 1 1 14 1 10 10 6807 6807 8637,
     .split 0, .ext .corr 1 1 14 1 10 10 6807 6807 8382, .ext .corr 1 1 14 1 10 10 0 0 8795, .clamp,
     .split 3, .split 2, .clamp, .ext .corr 1 1 14 1 3 10 0 13473 8185, .split 4,
     .ext .corr 1 1 14 1 3 5 6854 6854 8227, .clamp, .ext .corr 1 1 14 1 3 5 6854 6854 7974, .clamp,
     .split 3, .ext .corr 1 1 14 1 3 10 0 17232 8323, .clamp, .empty, .split 3, .split 5, .split 4,
     .split 3, .split 2, .ext .corr 1 1 14 1 3 5 0 13707 8249, .ext .corr 1 1 14 1 3 5 0 13707 8177,
     .split 5, .split 0, .ext .corr 1 1 14 1 3 10 0 13473 8217,
     .ext .corr 1 1 14 1 3 10 0 13473 8582, .ext .corr 1 1 14 1 3 10 0 17232 8394, .split 1,
     .split 3, .ext .corr 1 1 14 1 3 5 0 13707 8008, .ext .corr 1 1 14 1 3 5 0 17701 8184, .split 3,
     .ext .corr 1 1 14 1 3 5 0 13707 7528, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 7525,
     .ext .corr 1 1 14 1 3 5 0 13707 7869, .split 4, .split 3,
     .ext .corr 1 1 14 1 3 10 0 17232 8214, .ext .corr 1 1 14 1 3 10 0 17232 8394, .split 3,
     .ext .corr 1 1 14 1 3 5 0 17701 7772, .ext .unit 1 1 14 1 3 10 0 17232 7942, .split 5,
     .split 4, .split 3, .split 5, .split 0, .ext .corr 1 1 14 1 3 10 0 17232 8419,
     .ext .corr 1 1 14 1 3 10 0 17232 8810, .ext .corr 1 1 14 1 3 10 0 17232 8609, .split 5,
     .split 0, .ext .corr 1 1 14 1 10 10 0 17517 8660, .ext .corr 1 1 14 1 10 10 0 17517 9083,
     .ext .corr 1 1 14 1 3 10 0 17232 8865, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 1 3 10 0 17232 7962, .ext .corr 1 1 14 1 3 10 0 17232 8339,
     .ext .corr 1 1 14 1 3 10 0 17232 8145, .split 4, .split 0,
     .ext .corr 1 1 14 1 3 10 0 17232 8313, .ext .corr 1 1 14 1 3 10 0 17232 8725, .clamp,
     .ext .unit 1 1 14 1 3 10 0 17232 8259, .split 4, .split 3,
     .ext .corr 1 1 14 1 3 10 0 17232 8609, .ext .unit 1 1 14 1 3 10 0 17232 8865,
     .ext .unit 1 1 14 1 3 10 0 17232 8261]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3125312, 3750374, 4375436, (-378908), 599238⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.split 5, .split 4, .split 5, .split 0, .ext .det 1 1 14 1 10 5 13849 0 8784,
     .ext .det 1 1 14 1 10 5 13849 0 9162, .split 3, .split 2, .split 0,
     .ext .det 1 1 14 2 10 5 6958 6958 8713, .ext .det 1 1 14 2 10 5 6958 6958 9079, .split 3,
     .ext .det 1 1 14 2 10 5 6958 6958 8795, .ext .det 1 1 14 2 10 5 6958 6958 8893, .split 2,
     .split 3, .ext .det 1 1 14 1 10 5 6925 6925 9042, .ext .det 1 1 14 1 10 10 6807 6807 9155,
     .split 1, .split 0, .ext .det 1 1 14 2 10 5 6958 6958 9085, .ext .det 1 1 14 2 10 5 0 0 9486,
     .ext .det 1 1 14 2 10 5 0 0 8830, .split 5, .ext .det 1 1 14 1 10 5 13849 0 8583, .split 3,
     .split 2, .ext .det 1 1 14 1 10 5 6925 6925 8518, .split 1,
     .ext .det 1 1 14 2 10 5 6958 6958 8676, .ext .det 1 1 14 2 10 5 0 0 8224, .split 2, .split 1,
     .ext .det 1 1 14 1 10 5 6925 6925 8944, .ext .det 1 1 14 1 10 5 6925 6925 8484, .split 1,
     .split 0, .ext .det 1 1 14 1 10 5 6925 6925 8698, .ext .det 1 1 14 1 10 5 0 0 9089,
     .ext .det 1 1 14 1 10 5 0 0 8422, .split 5, .split 4, .split 3, .split 5, .split 0,
     .ext .det 1 1 14 2 10 5 0 13916 8689, .ext .det 1 1 14 2 10 5 0 13916 9056, .split 0,
     .ext .det 1 1 14 2 10 5 0 13916 8689, .ext .det 1 1 14 2 10 5 0 13916 9056, .split 5, .split 2,
     .ext .det 1 1 14 2 10 10 0 13682 9098, .split 0, .ext .det 1 1 14 2 10 5 0 13916 8867,
     .ext .det 1 1 14 2 10 5 0 0 9259, .split 2, .ext .corr 1 1 14 2 10 10 0 13682 9098, .split 0,
     .ext .corr 1 1 14 2 10 10 0 13682 8867, .ext .corr 1 1 14 2 10 10 0 13682 9259, .split 3,
     .split 5, .split 1, .ext .det 1 1 14 2 10 5 0 13916 8708, .ext .det 1 1 14 2 10 5 0 13916 8259,
     .split 1, .ext .corr 1 1 14 2 3 5 0 13774 8708, .ext .corr 1 1 14 2 3 5 0 13774 8259, .split 2,
     .split 5, .ext .corr 1 1 14 1 10 5 0 13849 8716, .ext .corr 1 1 14 1 10 10 0 13615 8716,
     .split 1, .split 4, .ext .corr 1 1 14 2 10 5 0 13916 8990,
     .ext .corr 1 1 14 2 10 5 0 13916 8782, .split 0, .ext .corr 1 1 14 2 10 5 0 0 8241,
     .ext .corr 1 1 14 2 10 5 0 0 8613, .split 4, .split 3, .split 5,
     .ext .corr 1 1 14 2 10 5 0 13916 8868, .ext .corr 1 1 14 2 10 10 0 13682 8868, .split 5,
     .split 0, .ext .corr 1 1 14 2 10 10 0 13682 8888, .ext .corr 1 1 14 2 10 10 0 13682 9279,
     .split 0, .ext .corr 1 1 14 2 10 10 0 13682 8888, .ext .corr 1 1 14 2 10 10 0 13682 9279,
     .split 3, .split 5, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 8313,
     .ext .corr 1 1 14 2 3 5 0 13774 8670, .ext .corr 1 1 14 2 3 5 0 13774 8487, .split 1, .split 5,
     .ext .corr 1 1 14 2 10 5 0 13916 8916, .ext .corr 1 1 14 2 10 10 0 13682 8916, .split 5,
     .ext .corr 1 1 14 2 10 5 0 13916 8453, .ext .corr 1 1 14 2 10 10 0 13682 8453]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3125312, 3750374, 3750374, 4375436, (-378908), 110164⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.split 4, .split 5, .split 3, .ext .det 1 1 14 1 10 5 13849 0 9330,
     .ext .det 1 1 14 1 10 10 13615 0 9633, .split 3, .split 2, .split 5,
     .ext .det 1 1 14 1 10 10 6807 6807 9345, .split 0, .ext .det 1 1 14 1 10 10 0 13615 9142,
     .ext .det 1 1 14 1 10 10 0 13615 9560, .split 1, .split 0, .split 2,
     .ext .det 1 1 14 1 10 10 6807 6807 9343, .ext .det 1 1 14 1 10 5 6925 6925 9328,
     .ext .det 1 1 14 1 10 10 0 0 9768, .ext .det 1 1 14 1 10 10 0 0 9079, .split 2, .split 5,
     .split 0, .ext .det 1 1 14 1 10 10 6807 6807 9421, .ext .det 1 1 14 1 10 10 6807 6807 9877,
     .split 1, .split 0, .ext .det 1 1 14 1 10 10 6807 6807 9653,
     .ext .det 1 1 14 1 10 10 6807 6807 10119, .ext .det 1 1 14 1 10 10 0 13615 9400, .split 1,
     .split 0, .split 4, .ext .det 1 1 7 1 10 10 6807 6807 9731,
     .ext .det 1 1 14 1 10 10 6807 6807 9538, .ext .det 1 1 14 1 10 10 0 0 10109,
     .ext .corr 1 1 14 1 10 10 0 0 9379, .split 5, .split 3, .ext .det 1 1 14 1 4 5 13849 0 8929,
     .split 0, .ext .det 1 1 7 1 10 5 13849 0 9004, .ext .det 1 1 7 1 10 5 13849 0 9449, .split 3,
     .split 2, .split 5, .ext .det 1 1 14 1 10 5 6925 6925 8953, .split 0,
     .ext .det 1 1 14 1 10 10 0 13615 8756, .ext .det 1 1 14 1 10 10 0 13615 9163, .split 1,
     .split 0, .split 4, .ext .det 1 1 7 1 4 5 6925 6925 9042,
     .ext .det 1 1 14 1 10 5 6925 6925 8831, .ext .det 1 1 14 1 10 5 0 0 9359,
     .ext .corr 1 1 14 1 10 5 0 0 8659, .split 2, .split 1, .split 5,
     .ext .det 1 1 14 1 10 10 6807 6807 9482, .split 0, .ext .det 1 1 14 1 10 10 0 13615 9263,
     .ext .corr 1 1 14 1 10 10 0 13615 9717, .split 4, .ext .corr 1 1 7 1 4 10 6807 6807 9095,
     .ext .corr 1 1 14 1 10 10 6807 6807 8876, .split 1, .split 0, .split 5,
     .ext .det 1 1 14 1 10 5 6925 6925 9226, .split 2, .ext .corr 1 1 14 1 10 10 0 13615 9235,
     .ext .corr 1 1 14 1 10 10 0 13615 9216, .ext .corr 1 1 14 1 10 10 0 0 9685,
     .ext .corr 1 1 14 1 10 10 0 0 8945]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3125312, 3750374, 3750374, 4375436, 110164, 599238⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.split 5, .split 4, .split 3, .split 2, .split 5, .split 0,
     .ext .det 1 1 14 1 10 10 0 13615 9142, .ext .det 1 1 14 1 10 10 0 13615 9560,
     .ext .corr 1 1 14 1 10 10 0 13615 9345, .split 1, .split 0, .split 3,
     .ext .corr 1 1 14 2 10 10 0 13682 9268, .ext .corr 1 1 14 2 10 10 0 13682 9405,
     .ext .corr 1 1 14 2 10 10 0 0 9768, .split 0, .ext .corr 1 1 14 2 10 10 0 0 8879,
     .ext .corr 1 1 14 2 10 10 0 0 9291, .split 2, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9421, .ext .corr 1 1 14 1 10 10 0 13615 9877, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9421, .ext .corr 1 1 14 1 10 10 0 13615 9877, .split 1,
     .split 0, .split 4, .ext .corr 1 1 14 1 10 10 0 13615 9731,
     .ext .corr 1 1 14 1 10 10 0 13615 9538, .split 0, .ext .corr 1 1 14 1 10 10 0 0 9985,
     .ext .corr 1 1 14 1 10 10 0 0 10237, .split 4, .ext .corr 1 1 14 1 10 10 0 0 9479,
     .ext .corr 1 1 14 1 10 10 0 0 9275, .split 3, .split 2, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 8756, .ext .corr 1 1 14 1 10 10 0 13615 9163,
     .ext .corr 1 1 14 1 10 10 0 13615 8953, .split 1, .split 0, .split 4,
     .ext .corr 1 1 14 1 10 10 0 13615 9042, .ext .corr 1 1 14 1 10 5 0 13849 8831,
     .ext .corr 1 1 14 1 10 5 0 0 9359, .split 0, .ext .corr 1 1 14 1 10 5 0 0 8465,
     .ext .corr 1 1 14 1 10 5 0 0 8866, .split 1, .split 0, .split 5, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 9263, .ext .corr 1 1 14 1 10 10 0 13615 9226,
     .ext .corr 1 1 14 1 10 10 0 17517 9245, .split 2, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9597, .ext .corr 1 1 14 1 10 10 0 13615 9840, .split 0,
     .ext .corr 1 1 14 1 10 10 0 0 9565, .ext .corr 1 1 14 1 10 10 0 0 9810, .split 0, .split 2,
     .split 0, .ext .corr 1 1 14 1 10 10 0 13615 8679, .ext .corr 1 1 14 1 10 10 0 13615 8881,
     .split 0, .ext .corr 1 1 14 1 10 10 0 0 8634, .ext .corr 1 1 14 1 10 10 0 0 8838, .split 2,
     .ext .corr 1 1 14 1 10 10 0 0 9210, .ext .corr 1 1 14 1 10 10 0 0 9171, .split 4, .split 3,
     .split 1, .split 0, .ext .corr 1 1 14 2 10 10 0 17651 9351, .split 2,
     .ext .corr 1 1 14 2 10 10 0 13682 9793, .ext .corr 1 1 14 2 10 10 0 13682 9768, .split 5,
     .split 0, .ext .corr 1 1 14 2 10 10 0 13682 8897, .ext .corr 1 1 14 2 10 10 0 13682 9307,
     .ext .corr 1 1 14 2 10 10 0 13682 9096, .split 1, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9645, .ext .corr 1 1 14 1 10 10 0 13615 10114,
     .ext .corr 1 1 14 1 10 10 0 17517 9872, .split 2, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9185, .ext .corr 1 1 14 1 10 10 0 13615 9629, .split 5,
     .ext .corr 1 1 14 1 10 10 0 13615 9379, .ext .corr 1 1 14 2 4 10 0 13682 9379, .split 3,
     .split 1, .split 5, .split 0, .ext .corr 1 1 14 1 10 10 0 13615 8963,
     .ext .corr 1 1 14 1 10 10 0 13615 9381, .ext .corr 1 1 14 1 10 10 0 17517 9166, .split 2,
     .split 0, .ext .corr 1 1 14 1 10 10 0 13615 8520, .ext .corr 1 1 14 1 10 10 0 13615 8917,
     .split 0, .ext .corr 1 1 14 2 10 10 0 13682 8465, .ext .corr 1 1 14 2 10 10 0 0 8866, .split 5,
     .split 1, .split 0, .ext .corr 1 1 14 1 10 10 0 17517 9245,
     .ext .corr 1 1 14 1 10 10 0 17517 9701, .split 0, .ext .corr 1 1 14 1 10 10 0 17517 8757,
     .split 2, .ext .corr 1 1 14 1 10 10 0 0 9210, .ext .corr 1 1 14 1 10 10 0 0 9171, .split 0,
     .ext .corr 1 1 14 1 10 10 0 17517 9004, .split 1, .ext .corr 1 1 14 1 10 10 0 17517 9701,
     .ext .unit 1 1 14 1 10 10 0 13615 9191]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3125312, 4375436, 5000500, (-378908), 599238⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.split 5, .split 4, .split 5, .ext .det 1 1 14 1 10 5 13849 0 8147, .split 3, .split 2,
     .split 0, .ext .det 1 1 14 1 3 5 6854 6854 7930, .ext .det 1 1 14 1 3 5 6854 6854 8276,
     .split 1, .ext .det 1 1 14 1 10 5 6925 6925 8244, .ext .det 1 1 14 1 10 5 0 0 7772, .split 2,
     .split 4, .ext .det 1 1 14 1 10 5 6925 6925 8399, .ext .corr 1 1 14 1 10 5 6925 6925 8170,
     .split 1, .split 4, .ext .det 1 1 7 1 10 5 6925 6925 8561,
     .ext .det 1 1 14 1 10 5 6925 6925 8326, .ext .corr 1 1 14 1 10 5 0 0 7959, .split 5, .split 0,
     .ext .det 1 1 14 1 10 5 13849 0 7485, .ext .det 1 1 14 1 10 5 13849 0 7831, .split 1, .split 2,
     .split 3, .ext .det 1 1 14 1 3 5 6854 6854 7863, .split 0,
     .ext .corr 1 1 14 1 3 5 6854 6854 7870, .ext .corr 1 1 14 1 3 5 0 0 8235, .split 0, .split 3,
     .ext .det 1 1 14 1 3 5 6854 6854 7588, .split 0, .ext .corr 1 1 14 1 10 5 6925 6925 7681,
     .ext .corr 1 1 14 1 10 5 0 0 7854, .ext .corr 1 1 14 1 3 5 0 0 8028, .split 2, .split 3,
     .ext .corr 1 1 14 1 3 5 0 0 7373, .ext .corr 1 1 14 1 3 5 6854 6854 7544,
     .ext .corr 1 1 14 1 3 5 0 0 7341, .split 5, .split 4, .split 1, .split 3, .split 2,
     .ext .corr 1 1 14 1 3 5 0 13707 8328, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 8071,
     .ext .corr 1 1 14 2 3 5 0 0 8427, .split 2, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 8340,
     .ext .corr 1 1 14 1 3 5 0 13707 8717, .split 4, .ext .corr 1 1 14 1 10 5 0 13849 8561,
     .ext .corr 1 1 14 1 10 5 0 13849 8326, .split 0, .split 2, .split 3,
     .ext .corr 1 1 14 1 3 5 0 13707 7698, .ext .corr 1 1 14 1 3 5 0 13707 7870, .split 3,
     .ext .corr 1 1 14 2 3 5 0 0 7608, .ext .corr 1 1 14 1 10 5 0 0 7784, .split 2,
     .ext .corr 1 1 14 1 3 5 0 0 8127, .ext .corr 1 1 14 1 10 5 0 0 8041, .split 1, .split 3,
     .split 2, .ext .corr 1 1 14 1 3 5 0 13707 7863, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 7588,
     .ext .corr 1 1 14 1 3 5 0 0 7932, .split 2, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 7870,
     .ext .corr 1 1 14 1 3 5 0 13707 8235, .split 4, .ext .corr 1 1 14 1 3 5 0 13707 8076,
     .ext .corr 1 1 14 1 3 5 0 13707 7808, .split 0, .split 2, .split 1,
     .ext .corr 1 1 14 1 3 5 0 13707 7416, .ext .corr 1 1 14 1 3 5 0 13707 7165, .split 3,
     .ext .corr 1 1 14 1 3 5 0 0 7098, .ext .corr 1 1 14 1 3 5 0 0 7263, .split 2,
     .ext .corr 1 1 14 1 3 5 0 0 7627, .ext .corr 1 1 14 1 3 5 0 0 7513, .split 4, .split 1,
     .split 3, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 8114, .ext .corr 1 1 14 2 3 5 0 13774 8470,
     .split 4, .ext .corr 1 1 14 1 3 5 0 17701 8598, .ext .corr 1 1 14 1 3 5 0 17701 8369, .split 3,
     .split 0, .ext .corr 1 1 14 2 3 5 0 13774 7654, .ext .corr 1 1 14 2 3 5 0 13774 7992, .split 2,
     .ext .corr 1 1 14 1 3 5 0 13707 8044, .split 0, .ext .corr 1 1 14 2 3 5 0 13774 7784,
     .ext .corr 1 1 14 2 3 5 0 0 8144, .split 3, .split 1, .split 0,
     .ext .corr 1 1 14 1 3 5 0 17701 7643, .ext .corr 1 1 14 1 3 5 0 17701 7987, .split 2,
     .ext .corr 1 1 14 1 3 5 0 13707 7373, .ext .unit 1 1 14 2 3 5 0 13774 7257, .split 4, .split 1,
     .ext .corr 1 1 14 1 3 5 0 17701 8125, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 7454,
     .ext .unit 1 1 14 1 3 5 0 13707 7804, .ext .unit 1 1 14 1 3 5 0 17701 7611]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3125312, 3750374, 4375436, 5000500, (-378908), 110164⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.split 4, .split 3, .split 5, .ext .det 1 1 7 1 10 5 13849 0 8476, .split 2, .split 1,
     .split 4, .ext .det 1 1 7 1 10 5 6925 6925 8869, .ext .corr 1 1 14 1 10 5 6925 6925 8639,
     .split 0, .ext .corr 1 1 14 1 10 5 6925 6925 8074, .ext .corr 1 1 14 1 10 5 0 0 8459, .split 1,
     .split 0, .split 4, .ext .corr 1 1 14 1 10 5 6925 6925 8607,
     .ext .corr 1 1 14 1 10 5 6925 6925 8368, .ext .corr 1 1 14 1 10 5 0 0 8897,
     .ext .corr 1 1 14 1 10 5 0 0 8184, .split 5, .split 2, .ext .det 1 1 14 1 10 5 6925 6925 8782,
     .ext .corr 1 1 14 1 10 5 13849 0 8719, .split 2, .split 1, .split 4, .split 0,
     .ext .corr 1 1 14 1 10 10 6807 6807 8938, .ext .corr 1 1 14 1 10 10 0 0 9382,
     .ext .corr 1 1 14 1 10 5 6925 6925 8916, .split 2, .ext .corr 1 1 14 1 10 10 6807 6807 8537,
     .ext .corr 1 1 14 1 10 5 0 0 8505, .split 1, .split 0, .split 4, .split 0,
     .ext .corr 1 1 14 1 4 5 6925 6925 8780, .ext .corr 1 1 14 1 4 5 0 0 8991, .split 0,
     .ext .corr 1 1 14 1 10 5 6925 6925 8536, .ext .corr 1 1 14 1 10 5 0 0 8743,
     .ext .corr 1 1 14 1 10 5 0 0 9208, .ext .corr 1 1 14 1 10 5 0 0 8454, .split 1, .split 3,
     .split 5, .ext .det 1 1 14 1 10 5 13849 0 8221, .split 2, .split 0,
     .ext .corr 1 1 14 1 10 5 6925 6925 8078, .ext .corr 1 1 14 1 10 5 6925 6925 8469, .split 0,
     .split 4, .ext .corr 1 1 14 1 10 5 6925 6925 8114, .ext .corr 1 1 14 1 10 5 6925 6925 7842,
     .ext .corr 1 1 14 1 10 5 0 0 8374, .split 2, .clamp, .split 4, .split 0,
     .ext .corr 1 1 14 1 10 5 6925 6925 8456, .ext .corr 1 1 14 1 10 5 0 0 8885, .clamp,
     .ext .corr 1 1 14 1 10 5 6925 6925 8396, .split 0, .split 5,
     .ext .corr 1 1 14 1 10 5 6925 6925 8237, .split 4, .split 0,
     .ext .corr 1 1 14 1 10 5 6925 6925 8275, .ext .corr 1 1 14 1 10 5 0 0 8478, .split 0,
     .ext .corr 1 1 14 1 10 5 6925 6925 7997, .ext .corr 1 1 14 1 10 5 0 0 8196,
     .ext .corr 1 1 14 1 10 5 0 0 8667, .split 0, .split 2, .split 1, .split 3,
     .ext .corr 1 1 14 1 10 5 6925 6925 7698, .clamp, .ext .corr 1 1 14 1 10 5 6925 6925 7932,
     .ext .corr 1 1 14 1 10 5 0 0 7542, .split 1, .ext .corr 1 1 14 1 10 5 0 0 7709,
     .ext .corr 1 1 14 1 10 5 0 0 7436, .split 2, .ext .corr 1 1 14 1 10 5 0 0 8062,
     .ext .corr 1 1 14 1 10 5 0 0 7961]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3125312, 3750374, 4375436, 5000500, 110164, 599238⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.split 4, .split 5, .split 1, .split 3, .split 2, .split 0,
     .ext .corr 1 1 14 1 10 5 0 13849 8560, .ext .corr 1 1 14 1 10 5 0 13849 8964, .split 0,
     .split 4, .ext .corr 1 1 14 1 10 5 0 13849 8607, .ext .corr 1 1 14 1 10 5 0 13849 8368,
     .ext .corr 1 1 14 1 10 5 0 0 8897, .split 0, .split 5, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 8823, .ext .corr 1 1 14 1 10 5 0 13849 8763,
     .ext .corr 1 1 14 1 10 10 0 17517 8794, .split 2, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9148, .ext .corr 1 1 14 1 10 10 0 13615 9383, .split 1,
     .ext .corr 1 1 14 1 10 5 0 0 9337, .ext .corr 1 1 14 1 10 5 0 0 9076, .split 0, .split 2,
     .split 3, .ext .corr 1 1 14 1 10 5 0 13849 8074, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 8223, .ext .corr 1 1 14 1 10 10 0 13615 8419, .split 1,
     .split 3, .ext .corr 1 1 14 1 10 5 0 0 8122, .split 0, .ext .corr 1 1 14 1 10 5 0 0 8282,
     .ext .corr 1 1 14 1 10 5 0 0 8482, .ext .corr 1 1 14 1 10 5 0 0 7987, .split 2, .split 0,
     .ext .corr 1 1 14 1 10 10 0 0 8486, .ext .corr 1 1 14 1 10 10 0 0 8699,
     .ext .corr 1 1 14 1 10 5 0 0 8520, .split 3, .split 2, .split 1,
     .ext .corr 1 1 14 1 3 10 0 17232 8756, .split 0, .ext .corr 1 1 14 1 3 10 0 13473 8074,
     .ext .corr 1 1 14 1 3 10 0 13473 8459, .split 5, .split 1,
     .ext .corr 1 1 14 1 10 5 0 13849 8687, .ext .corr 1 1 14 1 10 5 0 13849 8184,
     .ext .unit 1 1 14 1 10 5 0 13849 8439, .split 2, .ext .unit 1 1 14 1 10 10 0 17517 8782,
     .split 0, .split 1, .ext .unit 1 1 14 1 10 10 0 17517 8763,
     .ext .unit 1 1 14 1 10 10 0 13615 8250, .ext .unit 1 1 14 1 10 10 0 13615 8943, .split 5,
     .split 2, .split 3, .split 1, .split 0, .ext .corr 1 1 14 1 3 5 0 17701 8078,
     .ext .corr 1 1 14 1 3 5 0 13707 8469, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 7568,
     .ext .corr 1 1 14 1 3 5 0 0 7938, .split 1, .split 0, .ext .corr 1 1 14 1 10 5 0 17986 8326,
     .split 0, .ext .corr 1 1 14 1 10 5 0 13849 8640, .ext .corr 1 1 14 1 10 5 0 13849 8866,
     .split 2, .split 0, .ext .corr 1 1 14 1 10 10 0 13615 7821, .ext .unit 1 1 14 1 10 10 0 0 8221,
     .ext .unit 1 1 14 1 10 5 0 13849 7968, .split 1, .split 3, .split 0, .split 4,
     .ext .corr 1 1 14 1 10 5 0 13849 8114, .ext .corr 1 1 14 1 10 5 0 13849 7842, .split 0,
     .ext .corr 1 1 14 1 10 5 0 0 8271, .ext .corr 1 1 14 1 10 5 0 0 8481, .split 0, .split 5,
     .split 0, .ext .corr 1 1 14 1 10 5 0 13849 8138, .ext .corr 1 1 14 1 10 5 0 13849 8340,
     .split 0, .ext .corr 1 1 16 1 10 5 0 15605 8138, .ext .corr 1 1 16 1 10 5 0 15605 8340,
     .split 2, .ext .unit 1 1 14 1 10 5 0 0 8689, .ext .unit 1 1 16 1 10 5 0 0 8644, .split 2,
     .split 3, .split 0, .ext .corr 1 1 14 1 10 5 0 0 7488, .ext .corr 1 1 14 1 10 5 0 0 7860,
     .ext .unit 1 1 14 1 10 5 0 0 7919, .ext .unit 1 1 14 1 10 5 0 0 7734, .split 2,
     .ext .unit 1 1 14 1 3 10 0 17232 8133, .split 3, .ext .unit 1 1 14 1 3 5 0 13707 7910,
     .ext .unit 1 1 16 1 10 5 0 15605 8173]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88123812,
   2500250, 3750374, 3750374, 4375436, (-378908), 599238⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.split 3, .split 5, .split 5, .ext .det 2 1 13 1 10 5 13384 0 9713, .split 0, .split 1,
     .split 4, .split 2, .ext .det 2 1 13 1 3 10 6504 6504 9907, .ext .det 2 1 13 1 10 10 0 0 9874,
     .split 2, .ext .det 2 1 13 1 3 10 6504 6504 9553, .ext .det 2 1 14 1 3 5 0 0 9505, .split 2,
     .ext .det 2 1 13 1 3 10 0 0 9270, .ext .det 2 1 14 1 10 10 0 0 9226, .split 1,
     .ext .det 2 1 13 1 3 10 0 0 10200, .ext .det 2 1 13 1 3 10 0 0 9711, .split 5, .split 4,
     .split 5, .split 3, .ext .det 2 1 13 1 3 10 0 13007 9776,
     .ext .det 2 1 14 1 10 10 0 13896 10026, .split 3, .ext .det 2 1 13 2 3 10 0 13074 9776,
     .ext .corr 2 1 14 1 3 10 0 13754 10026, .split 3, .split 5,
     .ext .det 2 1 14 1 3 10 0 13754 9406, .ext .corr 2 1 14 1 3 10 0 13754 9406, .split 5,
     .split 0, .ext .det 2 1 14 1 3 10 0 13754 9413, .ext .corr 2 1 14 1 3 10 0 0 9898,
     .ext .corr 2 1 14 1 3 10 0 13754 9647, .split 4, .split 3, .split 0,
     .ext .corr 2 1 14 2 3 10 0 13821 9551, .ext .corr 2 1 14 2 3 10 0 13821 10016, .split 0,
     .ext .corr 2 1 14 1 3 10 0 13754 9786, .ext .corr 2 1 14 1 3 10 0 13754 10284, .split 3,
     .split 0, .ext .corr 2 1 14 1 3 10 0 13754 9187, .ext .corr 2 1 14 1 3 10 0 13754 9639,
     .split 0, .ext .corr 2 1 14 1 3 10 0 13754 9413, .ext .corr 2 1 14 1 3 10 0 13754 9898,
     .split 5, .split 0, .split 1, .split 5, .split 2, .ext .det 2 1 14 1 10 10 13896 0 10298,
     .ext .det 2 1 14 1 10 10 0 0 10280, .split 4, .split 3, .split 2,
     .ext .det 2 1 14 1 10 10 6948 6948 10316, .ext .det 2 1 14 1 10 10 0 0 10299, .split 2,
     .ext .det 2 1 14 1 10 10 6948 6948 10660, .ext .det 2 1 14 1 10 10 0 0 10657, .split 3,
     .split 2, .ext .det 2 1 14 1 10 10 6948 6948 9947, .ext .det 2 1 14 1 10 10 0 0 9914, .split 2,
     .ext .det 2 1 14 1 10 10 6948 6948 10279, .ext .corr 2 1 14 1 10 10 0 0 10259, .split 2,
     .split 3, .ext .det 2 1 14 1 10 10 0 0 9648, .ext .corr 2 1 14 1 10 10 0 0 9966,
     .ext .corr 2 1 14 1 10 10 0 0 9775, .split 2, .split 3, .ext .det 2 1 14 1 10 10 0 0 10426,
     .ext .corr 2 1 14 1 10 10 0 0 10807, .ext .corr 2 1 14 1 10 10 0 0 10592, .split 5, .split 4,
     .split 3, .split 5, .split 0, .ext .det 2 1 14 1 10 10 0 13896 10068,
     .ext .corr 2 1 14 1 10 10 0 13896 10609, .ext .corr 2 1 14 1 10 10 0 13896 10328, .split 5,
     .split 0, .ext .corr 2 1 14 1 10 10 0 13896 10409, .ext .corr 2 1 14 1 10 10 0 13896 11004,
     .split 0, .ext .corr 2 1 14 1 10 10 0 13896 10409, .ext .corr 2 1 14 1 10 10 0 13896 11004,
     .split 3, .split 5, .split 0, .ext .corr 2 1 14 1 10 10 0 13896 9684,
     .ext .corr 2 1 14 1 10 10 0 0 10210, .split 0, .ext .corr 2 1 14 1 3 10 0 13754 9684,
     .ext .corr 2 1 14 1 3 10 0 13754 10210, .split 0, .split 5,
     .ext .corr 2 1 14 1 10 10 0 13896 10012, .ext .corr 2 1 14 1 10 10 0 13896 10012, .split 2,
     .ext .corr 2 1 14 1 10 10 0 13896 10599, .ext .corr 2 1 14 1 10 10 0 0 10582, .split 4,
     .split 3, .split 0, .ext .corr 2 1 14 1 10 10 0 13896 10068,
     .ext .corr 2 1 14 1 10 10 0 13896 10609, .split 5, .split 0,
     .ext .corr 2 1 14 1 10 10 0 13896 10409, .ext .corr 2 1 14 1 10 10 0 13896 11004,
     .ext .corr 2 1 14 1 10 10 0 13896 10695, .split 3, .split 5,
     .ext .corr 2 1 14 1 3 10 0 13754 9937, .ext .corr 2 1 14 1 3 10 0 13754 9937, .split 5,
     .split 0, .ext .corr 2 1 14 1 10 10 0 13896 10012, .ext .corr 2 1 14 1 10 10 0 13896 10591,
     .ext .unit 2 1 14 1 10 10 0 13896 10290]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88123812,
   2500250, 3750374, 4375436, 5000500, (-378908), 599238⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.split 3, .split 5, .split 1, .split 5, .ext .det 2 1 14 1 3 5 13988 0 9124, .split 0,
     .split 4, .split 2, .ext .det 2 1 14 1 3 5 6994 6994 9156, .ext .det 2 1 14 1 3 5 0 0 9091,
     .split 2, .ext .det 2 1 14 1 3 5 6994 6994 8711, .ext .corr 2 1 14 1 3 5 0 0 8625, .split 2,
     .ext .corr 2 1 14 1 3 5 0 0 9396, .ext .corr 2 1 14 1 3 5 0 0 9323, .split 2, .split 4,
     .ext .det 2 1 14 1 3 5 0 0 8879, .ext .corr 2 1 14 1 3 5 0 0 8405,
     .ext .corr 2 1 14 1 3 5 0 0 8568, .split 5, .split 4, .split 3, .split 4,
     .ext .corr 2 1 14 1 3 5 0 13988 9099, .ext .corr 2 1 14 1 3 5 0 13988 8879, .split 5, .split 0,
     .ext .corr 2 1 14 1 3 10 0 13754 8994, .ext .corr 2 1 14 1 3 10 0 0 9464,
     .ext .corr 2 1 14 1 3 10 0 13754 9221, .split 3, .split 1,
     .ext .corr 2 1 14 1 3 5 0 13988 8778, .ext .corr 2 1 14 1 3 5 0 13988 8259, .split 5, .split 0,
     .ext .corr 2 1 14 1 3 5 0 13988 8522, .ext .corr 2 1 14 1 3 5 0 0 8975,
     .ext .corr 2 1 14 1 3 5 0 13988 8741, .split 4, .split 3, .split 0,
     .ext .corr 2 1 14 1 3 10 0 13754 8778, .ext .corr 2 1 14 1 3 10 0 13754 9217, .split 5,
     .ext .corr 2 1 14 1 3 10 0 13754 9221, .ext .corr 2 1 14 1 3 10 0 13754 9221, .split 5,
     .split 3, .ext .corr 2 1 14 1 3 5 0 13988 8523, .ext .corr 2 1 14 1 3 5 0 13988 8741,
     .ext .unit 2 1 7 1 3 5 0 13988 8627, .split 5, .split 0, .split 1, .split 4, .split 5,
     .ext .det 2 1 14 1 10 10 6948 6948 9663, .split 3, .split 2,
     .ext .det 2 1 14 1 3 10 6877 6877 9534, .ext .corr 2 1 14 1 10 10 0 0 9482, .split 2, .clamp,
     .ext .corr 2 1 14 1 10 10 6948 6948 9852, .ext .corr 2 1 14 1 10 10 0 0 9812, .clamp, .split 3,
     .split 2, .clamp, .ext .corr 2 1 14 1 3 10 6877 6877 9071, .ext .corr 2 1 7 1 3 5 0 0 8996,
     .clamp, .ext .corr 2 1 14 1 3 10 0 13754 9342, .split 2, .clamp, .split 4,
     .ext .corr 2 1 14 1 10 10 0 0 9161, .clamp, .ext .corr 2 1 7 1 3 10 0 0 8668,
     .ext .corr 2 1 14 1 10 5 0 0 8856, .split 2, .clamp, .split 4,
     .ext .corr 2 1 14 1 10 10 0 0 9958, .clamp, .ext .corr 2 1 7 1 3 10 0 0 9457,
     .ext .corr 2 1 14 1 10 5 0 0 9657, .split 4, .split 5, .split 3, .split 5, .split 0,
     .ext .corr 2 1 14 1 3 10 0 13754 9253, .ext .corr 2 1 14 1 3 10 0 0 9762, .split 0,
     .ext .corr 2 1 14 1 3 10 0 13754 9253, .ext .corr 2 1 14 1 3 10 0 13754 9762, .split 0,
     .split 5, .split 1, .ext .corr 2 1 14 1 10 10 0 13896 9832, .ext .corr 2 1 14 1 10 10 0 0 9293,
     .ext .corr 2 1 14 1 3 10 0 13754 9566, .split 2, .ext .corr 2 1 14 1 3 10 0 13754 10145,
     .ext .corr 2 1 14 1 10 10 0 0 10107, .split 3, .split 2, .ext .unit 2 1 14 1 3 10 0 13754 9525,
     .ext .unit 2 1 14 1 3 10 0 13754 9471, .ext .unit 2 1 14 1 3 10 0 13754 9835, .split 5,
     .split 3, .split 1, .split 2, .ext .corr 2 1 14 1 3 10 0 13754 9313,
     .ext .corr 2 1 14 1 3 5 0 13988 9240, .split 2, .ext .corr 2 1 14 1 3 10 0 0 8764,
     .ext .corr 2 1 14 1 3 5 0 0 8681, .split 2, .clamp, .ext .unit 2 1 14 1 3 10 0 13754 9356,
     .split 2, .ext .unit 2 1 14 1 3 10 0 13754 9307, .ext .unit 2 1 14 1 3 10 0 0 9271,
     .ext .unit 2 1 14 1 3 10 0 17232 9156]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3750374, 3750374, 5000500, (-378908), 599238⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.split 4, .split 0, .split 3, .split 1, .split 5, .ext .det 2 1 14 1 10 5 0 0 9629, .split 2,
     .split 5, .split 3, .ext .det 2 1 14 2 10 5 0 0 9533, .ext .corr 2 1 14 1 10 10 0 0 9783,
     .split 4, .ext .corr 2 1 14 2 10 10 0 13963 9839, .ext .corr 2 1 14 2 3 10 0 13821 9453,
     .split 0, .ext .corr 2 1 14 2 10 5 0 0 9492, .ext .corr 2 1 14 2 10 5 0 0 9722, .split 2,
     .ext .corr 2 1 14 1 10 5 0 0 9178, .ext .corr 2 1 14 2 10 5 0 0 9126, .split 1, .split 5,
     .split 2, .ext .corr 2 1 14 1 10 10 0 0 10259, .ext .corr 2 1 14 1 10 5 0 0 10237, .split 2,
     .split 4, .split 5, .ext .corr 2 1 14 1 10 10 0 0 10458, .split 3,
     .ext .corr 2 1 14 2 10 10 0 13963 10281, .ext .corr 2 1 14 1 10 10 0 13896 10655, .split 5,
     .ext .corr 2 1 14 1 10 10 0 0 10048, .split 3, .ext .corr 2 1 14 1 10 10 0 13896 9878,
     .ext .corr 2 1 14 1 10 10 0 13896 10237, .split 4, .ext .corr 2 1 14 2 10 10 0 0 10446,
     .ext .unit 2 1 14 1 10 10 0 0 10016, .split 4, .split 5, .ext .corr 2 1 14 1 10 10 0 0 9945,
     .ext .corr 2 1 14 1 10 10 0 0 9945, .ext .unit 2 1 14 1 10 10 0 0 9508, .split 1, .split 2,
     .split 3, .ext .corr 2 1 14 1 10 5 0 0 10141, .split 5, .ext .corr 2 1 14 1 10 10 0 0 10842,
     .ext .unit 2 1 14 1 10 10 0 0 10842, .ext .unit 2 1 14 1 10 5 0 0 10425,
     .ext .unit 2 1 14 1 10 5 0 0 9922, .split 0, .split 1, .split 3, .split 5, .split 2,
     .ext .corr 2 1 14 1 3 5 0 0 8782, .ext .corr 2 1 14 1 10 5 0 0 8692, .split 2, .split 4,
     .split 5, .ext .corr 2 1 14 1 3 5 0 0 9020, .ext .corr 2 1 14 1 3 5 0 13988 9020, .split 3,
     .ext .corr 2 1 14 1 3 5 0 0 8425, .split 0, .ext .corr 2 1 14 1 3 5 0 0 8538,
     .ext .corr 2 1 14 1 3 5 0 0 8757, .split 4, .ext .corr 2 1 14 2 3 5 0 0 8942,
     .ext .unit 2 1 14 1 3 5 0 0 8426, .split 2, .split 5, .split 0,
     .ext .corr 2 1 14 1 10 5 0 0 9211, .ext .corr 2 1 14 1 10 5 0 0 9464, .split 1, .split 0,
     .split 4, .split 3, .ext .corr 2 1 14 1 10 10 0 0 9430, .ext .unit 2 1 14 1 10 10 0 0 9767,
     .ext .unit 2 1 14 1 3 5 0 0 9080, .ext .unit 2 1 14 1 10 10 0 0 9600,
     .ext .unit 2 1 14 1 10 10 0 0 9200, .split 5, .ext .corr 2 1 14 1 10 5 0 0 9264,
     .ext .unit 2 1 14 1 10 5 0 0 9264, .split 3, .split 5, .ext .corr 2 1 14 1 10 5 0 0 8221,
     .ext .unit 2 1 14 1 3 5 0 0 8221, .ext .unit 2 1 14 1 10 5 0 0 8743, .split 3, .split 5,
     .ext .corr 2 1 14 1 10 5 0 0 8932, .ext .unit 2 1 14 1 3 5 0 0 8932,
     .ext .unit 2 1 14 1 10 5 0 0 9559]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 87498750, 88123812,
   2500250, 3750374, 3750374, 4375436, (-378908), 599238⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.split 5, .split 3, .split 1, .split 5, .ext .det 1 2 13 1 10 5 13384 0 8195, .split 0,
     .split 4, .split 2, .ext .det 1 2 13 1 3 10 6504 6504 8230, .ext .det 1 2 13 1 10 10 0 0 8186,
     .split 2, .ext .det 1 2 13 1 3 10 6504 6504 7866, .ext .det 1 2 14 1 3 5 0 0 7806, .split 2,
     .ext .det 1 2 13 1 3 10 0 0 8397, .ext .det 1 2 14 1 10 10 0 0 8346, .split 2,
     .ext .det 1 2 13 1 3 10 0 0 7736, .ext .det 1 2 13 1 10 5 0 0 7680, .split 1, .split 5,
     .split 2, .ext .det 1 2 14 1 10 10 13896 0 8631, .ext .det 1 2 14 1 10 10 13896 0 8594,
     .split 0, .split 4, .split 3, .split 2, .ext .det 1 2 14 1 10 10 6948 6948 8514,
     .ext .det 1 2 14 1 10 10 0 0 8480, .split 2, .ext .det 1 2 14 1 10 10 6948 6948 8749,
     .ext .det 1 2 14 1 10 10 0 0 8723, .split 3, .split 2, .ext .det 1 2 14 1 10 10 6948 6948 8138,
     .ext .det 1 2 14 1 10 10 0 0 8086, .split 2, .ext .det 1 2 14 1 10 10 6948 6948 8362,
     .ext .corr 1 2 14 1 10 10 0 0 8318, .split 2, .split 3, .ext .det 1 2 14 1 10 10 0 0 8709,
     .ext .corr 1 2 14 1 10 10 0 0 8968, .ext .corr 1 2 14 1 10 10 0 0 8797, .split 2, .split 3,
     .ext .det 1 2 14 1 10 10 0 0 8010, .ext .corr 1 2 14 1 10 10 0 0 8236,
     .ext .corr 1 2 14 1 10 10 0 0 8074, .split 3, .split 5, .split 4, .split 1, .split 5, .split 0,
     .ext .det 1 2 13 1 3 10 0 13007 8208, .ext .det 1 2 13 1 3 10 0 0 8557, .split 0,
     .ext .det 1 2 13 1 3 10 0 13007 8208, .ext .corr 1 2 13 1 3 10 0 13007 8557, .split 5,
     .ext .det 1 2 13 1 3 10 0 13007 7900, .ext .corr 1 2 13 1 3 10 0 13007 7900, .split 1,
     .split 3, .split 0, .ext .det 1 2 14 1 3 10 0 13754 7760,
     .ext .corr 1 2 14 1 3 10 0 13754 8089, .split 2, .ext .corr 1 2 14 1 3 10 0 13754 8118,
     .ext .corr 1 2 14 1 3 10 0 13754 8061, .split 2, .split 0,
     .ext .corr 1 2 14 1 3 10 0 10276 7381, .ext .corr 1 2 14 1 3 10 0 0 7700,
     .ext .corr 1 2 14 1 3 10 0 0 7471, .split 4, .split 1, .split 3,
     .ext .corr 1 2 14 2 3 10 0 13821 8292, .ext .corr 1 2 14 1 3 10 0 13754 8471, .split 2,
     .ext .corr 1 2 14 1 3 10 0 13754 7924, .ext .corr 1 2 14 2 3 10 0 0 7876, .split 1, .split 3,
     .ext .corr 1 2 14 1 3 10 0 13754 7920, .ext .corr 1 2 14 1 3 10 0 13754 8090, .split 2,
     .ext .corr 1 2 14 1 3 10 0 13754 7536, .ext .corr 1 2 14 1 3 10 0 0 7471, .split 5, .split 4,
     .split 3, .split 5, .split 1, .ext .det 1 2 14 1 10 10 0 13896 8683,
     .ext .corr 1 2 14 1 10 10 0 13896 8185, .split 0, .ext .corr 1 2 14 1 10 10 0 13896 8257,
     .ext .corr 1 2 14 1 10 10 0 13896 8630, .split 1, .split 5,
     .ext .corr 1 2 14 1 10 10 0 13896 8937, .ext .corr 1 2 14 1 10 10 0 13896 8937, .split 2,
     .ext .corr 1 2 14 1 10 10 0 13896 8436, .ext .corr 1 2 14 1 10 10 0 0 8406, .split 1, .split 3,
     .split 2, .ext .corr 1 2 14 1 3 10 0 13754 8318, .ext .corr 1 2 14 1 10 10 0 13896 8268,
     .split 5, .ext .corr 1 2 14 1 10 10 0 13896 8535, .ext .corr 1 2 14 1 10 10 0 13896 8535,
     .split 2, .split 3, .ext .corr 1 2 14 1 3 10 0 0 7803, .ext .corr 1 2 14 1 10 10 0 13896 8023,
     .ext .corr 1 2 14 1 10 10 0 0 7854, .split 4, .split 1, .split 3,
     .ext .corr 1 2 14 1 10 10 0 13896 8683, .split 0, .ext .corr 1 2 14 1 10 10 0 13896 8736,
     .ext .corr 1 2 14 1 10 10 0 13896 9151, .split 3, .ext .corr 1 2 14 1 10 10 0 13896 8185,
     .split 0, .ext .corr 1 2 14 1 10 10 0 13896 8231, .ext .corr 1 2 14 1 10 10 0 0 8623, .split 3,
     .split 5, .split 0, .ext .corr 1 2 14 1 3 10 0 13754 7862,
     .ext .corr 1 2 14 1 3 10 0 13754 8224, .ext .corr 1 2 14 1 3 10 0 17232 8038, .split 2,
     .ext .unit 1 2 14 1 3 10 0 13754 8293, .ext .unit 1 2 14 1 10 10 0 13896 8247]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 87498750, 88123812,
   2500250, 3750374, 4375436, 5000500, (-378908), 599238⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.split 3, .split 5, .split 1, .split 4, .split 0, .split 2, .split 0,
     .ext .det 1 2 14 1 3 5 6994 6994 7378, .ext .det 1 2 14 1 3 5 6994 6994 7533,
     .ext .det 1 2 14 1 3 5 0 0 7375, .ext .det 1 2 14 1 3 5 0 0 7743, .split 0, .split 2, .split 0,
     .ext .corr 1 2 14 1 3 5 6994 6994 6913, .ext .corr 1 2 14 1 3 5 6994 6994 7062,
     .ext .corr 1 2 14 1 3 5 0 0 6884, .ext .corr 1 2 14 1 3 5 0 0 7252, .split 4,
     .ext .corr 1 2 14 1 3 5 0 0 7052, .ext .corr 1 2 14 1 3 5 0 0 6534, .split 1, .split 5,
     .split 4, .split 5, .split 0, .ext .corr 1 2 14 1 3 5 0 13988 7416,
     .ext .corr 1 2 14 1 3 5 0 13988 7743, .ext .corr 1 2 14 1 3 10 0 13754 7575, .split 3,
     .ext .corr 1 2 14 1 3 5 0 13988 7018, .split 0, .ext .corr 1 2 14 1 3 5 0 13988 7011,
     .ext .corr 1 2 14 1 3 5 0 13988 7336, .split 4, .split 3,
     .ext .corr 1 2 14 1 3 10 0 13754 7498, .ext .corr 1 2 14 1 3 10 0 13754 7659, .split 0,
     .ext .unit 1 2 14 1 3 5 0 17701 6936, .ext .unit 1 2 14 1 3 5 0 13988 7252, .split 0, .split 2,
     .split 5, .split 4, .ext .corr 1 2 14 1 3 10 0 0 6945, .ext .corr 1 2 14 1 3 5 0 0 6445,
     .split 4, .ext .corr 1 2 14 1 3 10 0 13754 6945, .ext .unit 1 2 14 1 3 10 0 13754 6445,
     .split 4, .ext .corr 1 2 14 1 3 5 0 0 6858, .ext .unit 1 2 14 1 3 5 0 0 6332, .split 2,
     .ext .unit 1 2 14 1 3 10 0 0 7006, .ext .unit 1 2 14 1 3 5 0 0 6907, .split 1, .split 5,
     .split 4, .split 5, .ext .det 1 2 14 1 10 10 13896 0 7961, .split 0, .split 2, .split 3,
     .ext .corr 1 2 14 1 3 10 6877 6877 7712, .clamp, .ext .corr 1 2 14 1 10 10 6948 6948 7924,
     .split 1, .ext .corr 1 2 14 1 10 10 0 0 7876, .ext .corr 1 2 14 1 10 10 0 0 7611, .split 2,
     .ext .corr 1 2 14 1 3 10 0 0 8186, .ext .corr 1 2 14 1 10 10 0 0 8119, .clamp, .split 2,
     .clamp, .ext .corr 1 2 7 1 3 10 0 13754 7497, .split 3, .ext .corr 1 2 7 1 3 5 0 0 7299,
     .clamp, .ext .corr 1 2 14 1 10 10 0 0 7517, .split 4, .split 5, .split 3, .split 2,
     .ext .corr 1 2 14 1 3 10 0 13754 7886, .ext .corr 1 2 14 1 3 10 0 13754 7815, .split 5,
     .ext .corr 1 2 14 1 10 10 0 13896 8080, .ext .corr 1 2 14 1 3 10 0 13754 8080, .split 2,
     .ext .unit 1 2 14 1 3 10 0 13754 7994, .ext .unit 1 2 14 1 3 10 0 13754 7926, .split 5,
     .split 3, .split 2, .ext .corr 1 2 14 1 3 10 0 13754 7396,
     .ext .corr 1 2 14 1 3 5 0 13988 7299, .split 2, .ext .unit 1 2 14 1 3 10 0 13754 7607,
     .ext .unit 1 2 14 1 3 10 0 13754 7517, .ext .unit 1 2 14 1 3 10 0 13754 7451, .split 0,
     .split 2, .clamp, .split 5, .split 4, .ext .corr 1 2 14 1 10 10 0 0 7275, .clamp,
     .ext .corr 1 2 7 1 3 10 0 0 6751, .split 4, .split 5, .split 0,
     .ext .corr 1 2 14 1 3 10 0 13754 7194, .ext .corr 1 2 14 1 3 10 0 0 7359,
     .ext .unit 1 2 14 1 3 10 0 13754 7275, .ext .unit 1 2 14 1 3 10 0 13754 6751, .split 5,
     .ext .corr 1 2 14 1 10 5 0 0 6931, .ext .unit 1 2 14 1 3 10 0 0 6931,
     .ext .unit 1 2 14 1 3 10 0 0 7321]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 88123812, 88748874,
   2500250, 3750374, 3750374, 5000500, (-378908), 599238⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.split 4, .split 1, .split 3, .split 0, .split 5, .split 2, .ext .det 1 2 14 1 10 5 0 0 7946,
     .ext .det 1 2 14 2 10 5 0 0 7884, .split 2, .split 4, .split 5,
     .ext .corr 1 2 14 2 10 10 0 0 8138, .ext .corr 1 2 14 2 10 10 0 13963 8138, .split 5,
     .ext .corr 1 2 14 1 10 5 0 0 7741, .split 0, .ext .corr 1 2 14 2 3 10 0 13821 7661,
     .ext .corr 1 2 14 2 3 10 0 0 7822, .split 3, .ext .corr 1 2 14 2 10 5 0 0 7799,
     .ext .corr 1 2 14 2 10 5 0 0 7978, .split 2, .ext .corr 1 2 14 1 10 5 0 0 8291,
     .ext .corr 1 2 14 2 10 5 0 0 8231, .split 0, .split 5, .split 2,
     .ext .corr 1 2 14 1 10 10 0 0 8360, .ext .corr 1 2 14 1 10 5 0 0 8314, .split 2, .split 4,
     .split 5, .ext .corr 1 2 14 1 10 10 0 0 8563, .split 3, .ext .corr 1 2 14 2 10 10 0 13963 8442,
     .ext .corr 1 2 14 1 10 10 0 13896 8695, .split 5, .ext .corr 1 2 14 1 10 10 0 0 8145, .split 3,
     .ext .corr 1 2 14 1 10 10 0 13896 8030, .ext .corr 1 2 14 1 10 10 0 13896 8270, .split 4,
     .ext .corr 1 2 14 2 10 10 0 0 8527, .ext .unit 1 2 14 1 10 10 0 0 8087, .split 4, .split 5,
     .ext .corr 1 2 14 1 10 10 0 0 8951, .ext .corr 1 2 14 1 10 10 0 0 8951,
     .ext .unit 1 2 14 1 10 10 0 0 8510, .split 2, .split 3, .split 0,
     .ext .corr 1 2 14 1 10 5 0 0 7460, .ext .corr 1 2 14 1 10 5 0 0 7787,
     .ext .unit 1 2 14 1 10 10 0 0 8026, .ext .unit 1 2 14 1 10 5 0 0 7744, .split 1, .split 0,
     .split 2, .split 3, .split 5, .ext .corr 1 2 14 1 3 5 0 0 7039, .split 4, .split 5,
     .ext .corr 1 2 14 1 3 5 0 0 7289, .split 0, .ext .corr 1 2 14 1 3 5 0 13988 7212,
     .ext .corr 1 2 14 1 3 5 0 0 7367, .split 3, .ext .corr 1 2 14 1 3 5 0 0 6700,
     .ext .unit 1 2 14 1 3 5 0 0 6848, .split 4, .split 5, .ext .corr 1 2 14 1 10 5 0 0 7669,
     .split 5, .split 0, .ext .corr 1 2 14 1 10 10 0 0 7581, .ext .corr 1 2 14 1 10 10 0 0 7759,
     .ext .unit 1 2 14 1 10 10 0 13896 7669, .ext .unit 1 2 14 1 10 5 0 0 7124, .split 3, .split 4,
     .ext .corr 1 2 14 1 10 5 0 0 7193, .ext .unit 1 2 14 1 3 5 0 0 6646,
     .ext .unit 1 2 14 1 10 5 0 0 7307, .split 3, .split 5, .ext .corr 1 2 14 1 10 5 0 0 7309,
     .ext .unit 1 2 14 1 3 5 0 0 7309, .ext .unit 1 2 14 1 10 5 0 0 7729, .split 3,
     .ext .unit 1 2 14 1 3 5 0 0 6585, .ext .unit 1 2 14 1 10 5 0 0 6945]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 87498750, 88748874,
   2500250, 3750374, 3750374, 5000500, (-378908), 599238⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.split 2, .split 1, .split 4, .split 3, .split 0, .split 2, .ext .corr 2 2 13 1 3 10 0 0 8782,
     .ext .corr 2 2 14 1 10 10 0 0 8733, .ext .corr 2 2 13 1 3 10 0 0 9198, .split 2, .split 5,
     .ext .corr 2 2 14 1 10 10 0 0 9525, .split 4, .split 0, .ext .corr 2 2 14 1 10 10 0 0 9475,
     .ext .corr 2 2 14 1 10 10 0 0 9997, .ext .unit 2 2 14 1 3 10 0 0 9312,
     .ext .unit 2 2 14 1 10 10 0 0 9496, .split 2, .split 3, .split 4,
     .ext .corr 2 2 14 1 3 5 0 0 8351, .ext .unit 2 2 14 1 3 5 0 0 7850,
     .ext .unit 2 2 14 1 3 10 0 0 8587, .ext .unit 2 2 14 1 3 5 0 0 8243, .split 4, .split 0,
     .ext .unit 2 2 14 1 10 10 0 0 8454, .ext .unit 2 2 14 1 10 10 0 0 8901,
     .ext .unit 2 2 14 1 3 5 0 0 7684, .split 4, .ext .unit 2 2 14 1 10 5 0 0 8852,
     .ext .unit 2 2 14 1 10 5 0 0 7797]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94280000, 94995000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 3750374, 5000500, 599238, 1577349⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.split 4, .split 5, .split 1, .split 3, .split 2, .split 0, .clamp,
     .ext .corr 1 1 14 2 3 10 0 17366 8698, .split 5, .split 3,
     .ext .corr 1 1 14 2 3 10 0 17366 8971, .ext .corr 1 1 14 1 3 10 0 17232 9175,
     .ext .unit 1 1 14 2 3 10 0 17366 9068, .splitAt 5 839888, .split 4, .split 3, .split 0,
     .ext .corr 1 1 14 2 3 10 0 17366 8689, .ext .corr 1 1 14 2 3 10 0 13540 9056, .split 5,
     .ext .corr 1 1 14 2 10 10 0 17651 9078, .ext .corr 1 1 14 2 10 10 0 17651 9078, .split 5,
     .split 3, .ext .corr 1 1 14 2 3 5 0 13774 8487, .ext .corr 1 1 14 2 3 10 0 17366 8688,
     .ext .unit 1 1 14 2 3 10 0 17366 8583, .split 0, .ext .unit 1 1 14 2 3 10 0 17366 8600,
     .ext .unit 1 1 14 2 3 10 0 17366 8973, .split 5, .split 2, .split 3,
     .ext .unit 1 1 14 1 3 10 0 17232 9208, .ext .unit 1 1 14 1 10 10 0 17517 9482, .split 4,
     .split 3, .split 5, .split 0, .ext .corr 1 1 14 2 10 10 0 13682 9126,
     .ext .corr 1 1 14 2 10 10 0 13682 9547, .ext .unit 1 1 14 2 10 10 0 17651 9330,
     .ext .unit 1 1 14 2 10 10 0 17651 9633, .split 3, .ext .unit 1 1 14 2 10 10 0 17651 8929,
     .ext .unit 1 1 14 1 10 10 0 17517 9219, .ext .unit 1 1 14 2 3 10 0 17366 9309, .split 3,
     .split 2, .split 5, .split 4, .split 5, .split 0, .ext .corr 1 2 14 2 3 10 0 13821 7978,
     .ext .corr 1 2 14 2 3 10 0 13821 8317, .ext .corr 1 2 14 2 3 10 0 13821 8142, .split 0,
     .ext .unit 1 2 14 1 3 10 0 17232 7596, .ext .unit 1 2 14 1 3 10 0 17232 7926,
     .ext .unit 1 2 14 2 3 10 0 13821 7955, .split 1, .split 5, .split 4, .split 3,
     .ext .corr 1 2 14 2 3 10 0 13821 8192, .split 0, .ext .corr 1 2 14 2 10 10 0 13963 8207,
     .ext .corr 1 2 14 2 10 10 0 0 8570, .split 2, .ext .unit 1 2 14 2 3 10 0 13821 7906,
     .ext .unit 1 2 14 2 3 5 0 14055 7835, .ext .unit 1 2 14 2 3 10 0 13821 8084, .split 2,
     .ext .unit 1 2 7 2 3 10 0 0 7619, .ext .unit 1 2 14 2 3 10 0 0 7552, .split 5, .split 2,
     .split 3, .split 0, .ext .unit 1 2 14 1 3 10 0 17232 8066,
     .ext .unit 1 2 14 1 3 10 0 13754 8434, .ext .unit 1 2 14 1 10 10 0 13896 8483, .split 4,
     .split 2, .ext .unit 1 2 14 2 10 10 0 13963 8504, .ext .unit 1 2 14 2 10 10 0 13963 8466,
     .ext .unit 1 2 14 1 10 10 0 13896 8039, .ext .unit 1 2 14 2 3 10 0 17366 8316,
     .ext .unit 1 1 14 2 3 4 0 17366 8582, .split 5, .split 3, .split 4, .split 3, .split 1,
     .ext .unit 1 1 14 2 3 10 0 17366 8139, .ext .unit 1 2 14 2 3 10 0 17366 7156,
     .ext .unit 1 1 14 1 3 10 0 17232 7835, .ext .unit 1 1 14 1 3 5 0 17701 7250, .split 4,
     .split 1, .ext .unit 1 1 14 1 3 10 0 17232 8672, .ext .unit 1 2 14 1 3 10 0 17232 7613,
     .ext .unit 1 1 14 1 3 10 0 17232 7637, .ext .unit 1 1 14 1 3 10 0 17232 7688]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 3750374, 5000500, 599238, 1577349⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.split 1, .split 5, .split 4, .split 3, .split 2, .split 5, .split 4, .split 5,
     .ext .corr 2 1 14 2 3 10 0 13821 9895, .ext .corr 2 1 14 2 3 10 0 13821 9895, .split 3,
     .ext .corr 2 1 14 2 3 10 0 13821 9406, .ext .unit 2 1 14 1 3 10 0 13754 9647,
     .ext .unit 2 1 14 2 3 10 0 13821 9713, .split 5, .split 0, .split 4, .split 3,
     .ext .corr 2 1 14 2 3 10 0 13821 9469, .split 1, .ext .corr 2 1 14 2 10 10 0 13963 9956,
     .ext .corr 2 1 14 2 10 10 0 0 9479, .split 3, .split 1, .ext .corr 2 1 14 2 3 5 0 14055 9307,
     .ext .corr 2 1 14 2 3 5 0 0 8830, .ext .unit 2 1 14 2 3 10 0 13821 9313, .split 2, .split 3,
     .ext .corr 2 1 14 2 3 10 0 0 9764, .ext .unit 2 1 14 2 3 10 0 0 10041,
     .ext .unit 2 1 14 2 10 10 0 0 9849, .split 1, .ext .unit 2 1 14 2 3 10 0 17366 9866,
     .ext .unit 2 1 14 2 3 10 0 13821 9378, .split 5, .split 2, .split 3, .split 0,
     .ext .unit 2 1 14 1 3 10 0 17232 9882, .ext .unit 2 1 14 1 3 10 0 13754 10415,
     .ext .unit 2 1 14 1 10 10 0 13896 10498, .split 4, .split 2,
     .ext .unit 2 1 14 2 10 10 0 13963 10486, .split 0, .ext .unit 2 1 14 2 10 10 0 13963 10193,
     .ext .unit 2 1 14 2 10 10 0 0 10777, .split 0, .ext .unit 2 1 14 1 10 10 0 13896 9773,
     .ext .unit 2 1 14 1 10 10 0 0 10336, .ext .unit 2 1 14 2 3 10 0 17366 10290, .split 3,
     .split 5, .split 2, .split 0, .ext .unit 2 1 14 1 3 10 0 17232 8655,
     .ext .unit 2 1 14 1 3 10 0 13754 9101, .split 2, .ext .unit 2 1 14 1 3 5 0 13988 8746,
     .split 0, .ext .unit 2 1 14 2 3 5 0 14055 8435, .ext .unit 2 1 14 2 3 5 0 0 8885,
     .ext .unit 2 1 14 2 3 10 0 17366 8789, .split 4, .ext .unit 2 1 14 1 3 10 0 17232 9608,
     .ext .unit 2 1 14 1 3 10 0 13754 9080, .split 4, .ext .unit 2 1 14 2 3 4 0 17366 9951,
     .ext .unit 2 1 14 2 3 10 0 13821 9043, .split 2, .splitAt 5 1031910, .split 4, .split 3,
     .split 2, .split 4, .split 3, .ext .unit 2 2 14 2 3 10 0 14102 8826,
     .ext .unit 2 2 14 2 3 10 0 14102 9043, .ext .unit 2 2 14 1 3 10 0 14035 8529,
     .ext .unit 2 2 14 2 3 10 0 0 8684, .ext .unit 2 2 14 1 3 10 0 14035 9231, .split 3,
     .ext .unit 2 2 14 1 3 10 0 14035 7779, .ext .unit 2 2 14 1 3 10 0 0 8244,
     .ext .unit 2 2 14 2 3 10 0 14102 8499, .split 4, .ext .unit 2 2 14 2 3 10 0 0 8852,
     .ext .unit 2 2 14 2 3 10 0 0 7797]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 92499250,
   0, 2500250, 5000500, 7500750, (-3570500), (-730968)⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.split 2, .split 4, .split 1, .split 4, .split 2, .split 3, .ext .unit 1 1 13 2 10 14 0 0 5002,
     .split 2, .ext .unit 1 1 14 1 10 14 0 0 5423, .ext .unit 1 1 14 1 10 14 0 0 5064, .split 3,
     .ext .unit 1 1 14 2 10 14 0 0 4159, .split 2, .ext .unit 1 1 14 2 10 14 0 0 4636,
     .ext .unit 1 1 14 2 5 14 0 0 4107, .split 3, .split 2, .split 1,
     .ext .unit 1 1 14 2 3 14 0 0 2698, .ext .unit 1 1 14 2 3 14 0 0 4360,
     .ext .unit 1 1 14 2 10 16 0 0 4365, .split 2, .split 2, .ext .unit 1 1 14 1 10 14 0 0 2656,
     .ext .unit 1 1 14 1 10 14 0 0 4822, .split 3, .ext .unit 1 1 14 2 10 14 0 0 4455,
     .ext .unit 1 1 16 1 10 14 0 0 4576, .split 3, .ext .unit 1 2 14 2 10 14 0 0 5453, .split 0,
     .split 2, .ext .unit 1 2 7 1 10 14 0 0 5424, .ext .unit 1 2 14 2 10 14 0 0 4927,
     .ext .unit 2 2 14 1 10 14 0 0 5954, .split 4, .split 2, .ext .unit 1 1 14 1 10 16 0 0 3175,
     .ext .unit 1 1 14 1 10 16 0 0 1622, .gram, .split 4, .split 3, .clamp, .split 2, .split 0,
     .split 4, .ext .unit 1 1 14 2 10 16 0 0 5482, .ext .unit 1 1 14 2 10 16 0 0 3387,
     .ext .unit 2 1 14 2 10 16 0 0 6049, .split 5, .shep 5 1 1 13 2 10 16, .shep 5 1 1 14 2 3 14,
     .split 0, .split 1, .split 2, .split 4, .splitAt 5 (-1897576), .split 0, .clamp,
     .shep 5 1 1 13 1 10 14, .shep 5 1 1 13 1 10 14, .shep 5 1 1 14 1 10 13, .split 5,
     .shep 5 1 1 14 1 10 14, .shep 5 1 1 14 1 10 14, .split 5, .shep 5 1 1 14 1 10 14,
     .shep 5 1 1 14 1 10 14, .split 5, .shep 5 1 1 13 1 10 14, .shep 5 1 1 14 1 10 13, .split 5,
     .shep 5 1 1 13 1 10 14, .shep 5 1 1 14 1 10 13, .gram]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 92499250,
   2500250, 5000500, 5000500, 7500750, (-3570500), (-730968)⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.split 2, .split 5, .split 3, .split 4, .split 1, .split 4, .clamp, .split 2, .split 3,
     .ext .unit 1 1 14 1 5 14 15229 0 5673, .clamp, .shep 5 1 1 14 1 5 13, .split 3,
     .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 5 13, .split 2, .clamp, .shep 5 1 1 14 1 10 13,
     .shep 5 1 1 14 1 10 13, .split 3, .split 2, .clamp, .shep 5 1 1 13 1 10 13,
     .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 10 13, .clamp, .shep 5 1 1 14 1 10 13, .clamp,
     .shep 5 1 1 14 1 10 13, .split 0, .split 1, .split 3, .split 4, .split 2, .split 4, .split 3,
     .split 2, .ext .unit 1 1 14 1 10 13 0 0 5491, .ext .unit 1 1 14 1 5 13 0 0 5120, .split 5,
     .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 10 13, .split 5, .shep 5 1 1 14 1 10 13,
     .shep 5 1 1 14 1 10 13, .split 5, .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 10 13,
     .shep 5 1 1 14 1 3 6, .split 5, .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 1 10 5, .split 3,
     .split 4, .split 5, .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 10 13, .gram,
     .shep 5 1 1 14 1 10 5, .split 3, .split 4, .split 5, .shep 5 1 1 14 1 10 13,
     .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 3 6, .shep 5 1 1 14 1 10 5, .split 5, .split 3,
     .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 10 13]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 89999000, 92499250,
   0, 5000500, 5000500, 7500750, (-3570500), (-730968)⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 4, .split 3, .split 2, .ext .unit 1 3 14 2 10 14 0 0 4433, .clamp, .split 3,
     .shep 5 1 2 13 1 3 14, .shep 5 1 2 13 1 10 13, .split 5, .split 3, .shep 5 1 2 13 1 10 13,
     .shep 5 1 2 14 1 5 13, .shep 5 1 2 14 1 10 5, .gram]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 89999000, 92499250,
   0, 5000500, 5000500, 7500750, (-3570500), (-730968)⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 1, .split 3, .split 0, .split 2, .clamp, .split 4, .ext .unit 2 1 14 2 10 14 0 0 6202,
     .split 3, .clamp, .shep 5 2 1 13 1 2 14, .shep 5 2 1 14 1 3 13, .split 3, .clamp,
     .shep 5 2 1 13 1 3 14, .shep 5 2 1 13 1 3 13, .split 2, .clamp, .split 4,
     .ext .unit 3 1 14 2 10 14 0 0 4222, .shep 5 3 1 13 1 2 13, .shep 0 3 1 6 1 3 13, .split 2,
     .split 3, .split 5, .shep 5 2 1 13 1 10 13, .shep 5 2 1 14 1 3 13, .shep 5 2 1 14 1 10 5,
     .shep 5 2 1 14 1 10 13, .split 0, .split 1, .split 3, .split 2,
     .ext .unit 2 2 14 1 10 14 0 0 5119, .shep 0 2 2 6 1 3 13, .shep 5 2 2 13 1 3 5,
     .shep 0 2 3 6 1 2 5, .shep 0 3 2 6 1 2 5]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨94280000, 95710000, 94280000, 97140000, 89999000, 92499250,
   0, 5000500, 5000500, 7500750, (-730968), 2108564⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.split 1, .split 3, .split 2, .split 4, .split 1, .split 3, .split 4, .split 2,
     .ext .unit 1 1 14 3 3 13 0 0 5002, .ext .unit 1 1 16 3 3 14 0 0 4159, .split 0, .split 3,
     .ext .unit 1 1 16 3 3 14 0 0 4853, .split 1, .split 2, .ext .unit 1 1 16 2 3 14 0 0 2360,
     .ext .unit 1 1 16 3 3 14 0 0 3988, .ext .unit 1 1 16 3 3 14 0 0 4162,
     .ext .unit 2 1 16 3 3 14 0 0 5387, .clamp, .split 4, .split 2, .split 0, .split 1, .split 2,
     .ext .unit 1 1 14 2 10 13 0 0 5425, .split 5, .ext .unit 1 1 16 2 10 13 0 0 5080,
     .ext .unit 1 1 16 3 3 13 0 0 5080, .ext .unit 1 1 16 2 3 13 0 0 4607,
     .ext .unit 2 1 16 2 3 13 0 0 5586, .split 0, .split 2, .splitAt 5 346482,
     .ext .unit 1 1 16 2 10 13 0 0 4316, .ext .unit 1 1 16 3 3 13 0 0 4316, .split 5,
     .shep 5 1 1 14 2 3 13, .shep 5 1 1 16 2 3 13, .ext .unit 2 1 16 2 10 13 0 0 4737, .clamp,
     .split 2, .split 2, .ext .unit 1 1 16 2 3 13 0 0 2656, .ext .unit 1 1 16 2 3 13 0 0 4822,
     .split 5, .shep 5 1 1 14 1 3 13, .shep 5 1 1 16 2 3 13, .split 3, .split 4,
     .ext .unit 1 2 14 3 3 13 0 0 2981, .ext .unit 1 2 16 3 3 14 0 0 3794, .split 0, .split 2,
     .ext .unit 1 2 16 2 3 13 0 0 5424, .split 5, .shep 5 1 1 14 1 3 13, .shep 5 1 1 14 2 3 13,
     .clamp, .ext .unit 2 2 16 2 10 13 0 0 5954, .split 4, .split 2,
     .ext .unit 1 1 16 2 3 14 0 0 3175, .ext .unit 1 1 16 2 3 14 0 0 1622, .gram, .split 4,
     .split 3, .split 2, .split 0, .split 4, .ext .unit 1 1 16 3 3 14 0 0 5482,
     .ext .unit 1 1 16 3 3 14 0 0 3387, .ext .unit 2 1 8 3 3 14 0 0 6049, .split 5,
     .shep 5 1 1 14 2 3 14, .shep 5 1 1 16 3 2 13, .split 5, .shep 5 1 1 14 2 3 13,
     .shep 5 1 1 16 2 3 13, .gram, .clamp, .split 2, .split 3, .split 4, .split 2, .split 1,
     .split 4, .split 3, .split 5, .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 1 3 5,
     .shep 5 1 1 16 1 10 5, .shep 5 1 1 16 1 3 5, .shep 5 1 1 14 1 3 5, .shep 5 1 1 16 1 3 5,
     .shep 5 1 1 16 1 3 13, .shep 5 1 1 16 1 3 5, .shep 5 1 1 16 1 3 5, .clamp, .split 3, .split 4,
     .split 2, .split 3, .ext .unit 1 3 16 3 3 14 0 0 4433, .ext .unit 1 3 16 2 10 13 0 0 4511,
     .split 0, .clamp, .shep 5 1 2 14 2 2 13, .shep 0 1 2 6 2 2 13, .gram, .clamp,
     .shep 5 1 2 14 1 3 10]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 89999000, 92499250,
   0, 5000500, 5000500, 7500750, (-730968), 2108564⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.clamp, .split 3, .split 1, .split 0, .split 2, .split 4, .split 4,
     .ext .unit 2 1 16 3 3 13 0 0 4966, .ext .unit 2 1 16 2 3 14 0 0 6202, .clamp, .split 3,
     .shep 5 2 1 14 1 1 13, .shep 5 2 1 14 1 2 13, .split 3, .shep 5 2 1 14 2 2 13,
     .shep 5 2 1 14 1 2 13, .split 2, .split 3, .ext .unit 3 1 16 3 3 14 0 0 8491,
     .shep 5 3 1 14 1 2 5, .shep 0 3 1 6 1 2 13, .clamp, .split 2,
     .ext .unit 3 3 16 2 3 14 0 0 5424, .shep 0 2 2 6 1 2 13, .clamp, .shep 5 2 1 14 1 3 10]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 92499250, 94999500,
   0, 5000500, 5000500, 7500750, (-3570500), 2108564⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.split 0, .split 1, .split 3, .split 2, .split 0, .split 1, .split 4, .split 2, .clamp,
     .split 4, .split 5, .split 3, .shep 5 1 1 14 2 10 14, .shep 5 1 1 14 1 10 14,
     .shep 5 1 1 14 2 3 13, .gram, .gram, .gram, .shep 0 1 1 6 1 2 13, .shep 0 1 1 6 1 2 13, .gram,
     .clamp, .shep 5 1 1 14 1 10 13, .gram, .shep 0 2 1 6 1 2 5]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 89999000, 94999500,
   0, 5000500, 7500750, 10001000, (-3570500), 2108564⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.gram]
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
   ⟨leafBox_57, leafCert_57⟩, ⟨leafBox_58, leafCert_58⟩]

/-- Certified intermediate sub-box 5.0 of the 6D Gram domain. -/
@[expose] def midBox5b0 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-2114376), 1708014⟩

theorem midCert_5_0 : Certified midBox5b0 :=
  .of_steps localSubs
    [.clamp, .split 1, .clamp, .split 0, .sub 0, .clamp, .splitAt 2 83748374, .sub 1, .clamp,
     .split 0, .sub 2, .clamp, .splitAt 4 3750374, .clamp, .split 1, .sub 3, .sub 4, .sub 5, .clamp,
     .split 0, .clamp, .splitAt 2 83748374, .sub 6, .clamp, .splitAt 4 3750374, .clamp, .split 1,
     .sub 7, .clamp, .split 0, .sub 8, .clamp, .splitAt 3 1250124, .clamp, .splitAt 2 84373436,
     .sub 9, .sub 10, .sub 11, .clamp, .split 1, .sub 12, .sub 13, .clamp, .splitAt 5 (-191264),
     .sub 14, .clamp, .splitAt 4 3750374, .clamp, .split 5, .splitAt 3 1250124, .sub 15, .sub 16,
     .sub 17, .sub 18]
    (by decide +kernel)

/-- Certified intermediate sub-box 5.1 of the 6D Gram domain. -/
@[expose] def midBox5b1 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 2500250, 5000500, (-194308), 2441878⟩

theorem midCert_5_1 : Certified midBox5b1 :=
  .of_steps localSubs
    [.clamp, .splitAt 4 3750374, .clamp, .split 5, .split 1, .split 0, .splitAt 3 1250124, .sub 19,
     .splitAt 2 89373936, .sub 20, .sub 21, .sub 22, .sub 23, .clamp, .splitAt 3 1250124, .sub 24,
     .sub 25, .clamp, .split 1, .clamp, .split 0, .clamp, .split 5, .splitAt 3 1250124, .sub 26,
     .splitAt 2 89373936, .splitAt 4 4375436, .sub 27, .sub 28, .sub 29, .sub 30, .sub 31, .sub 32]
    (by decide +kernel)

/-- Certified intermediate sub-box 5.2 of the 6D Gram domain. -/
@[expose] def midBox5b2 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 3750374, 5000500, (-378908), 1577395⟩

theorem midCert_5_2 : Certified midBox5b2 :=
  .of_steps localSubs
    [.clamp, .split 5, .split 1, .split 0, .split 2, .splitAt 4 4375436, .split 3, .sub 33, .sub 34,
     .sub 35, .splitAt 4 4375436, .split 3, .sub 36, .splitAt 5 110164, .sub 37, .sub 38, .split 3,
     .sub 39, .splitAt 5 110164, .sub 40, .sub 41, .split 2, .splitAt 4 4375436, .sub 42, .sub 43,
     .sub 44, .split 0, .split 2, .splitAt 4 4375436, .sub 45, .sub 46, .sub 47, .sub 48, .clamp,
     .split 0, .sub 49, .sub 50]
    (by decide +kernel)

/-- Certified intermediate sub-box 5.3 of the 6D Gram domain. -/
@[expose] def midBox5b3 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 89999000, 94999500,
   0, 5000500, 5000500, 10001000, (-3570500), 2860000⟩

theorem midCert_5_3 : Certified midBox5b3 :=
  .of_steps localSubs
    [.clamp, .split 4, .split 2, .split 5, .split 0, .split 1, .split 3, .sub 51, .sub 52, .sub 53,
     .sub 54, .split 0, .sub 55, .sub 56, .sub 57, .sub 58]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
