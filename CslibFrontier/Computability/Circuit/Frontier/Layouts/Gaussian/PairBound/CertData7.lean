/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 7 for matched-pair Gaussian majorant

Shard 7 of 8: subdivision proofs for 7 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 68 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox7b0` ..
  `midBox7b6`: intermediate sub-boxes for shard 7.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_7_0` ..
  `midCert_7_6`: the intermediate sub-boxes of shard 7 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1356428), 1310497⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 82498250, 83748374,
   0, 2500250, 0, 2500250, (-1355391), 1310099⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.clamp, .split 0, .schur false, .split 1, .schur false, .split 1, .schur false, .split 4,
     .clamp, .ext .det 2 3 3 2 2 2 6706 6706 8073, .split 2, .schur false, .split 0, .schur false,
     .clamp, .split 3, .ext .det 2 3 3 1 2 3 6795 6795 7911, .split 3, .clamp,
     .ext .det 2 3 10 1 2 2 6781 6781 8049, .clamp, .ext .det 2 3 10 1 2 2 6365 6365 8075]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨94280000, 94995000, 95710000, 96425000, 83748374, 84998500,
   0, 2500250, 0, 2500250, (-544423), 499706⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 83748374, 84373436,
   0, 2500250, 0, 2500250, (-522776), 479544⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨94995000, 95352500, 95710000, 96425000, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-478459), 467697⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.clamp, .split 3, .clamp, .split 1, .schur false, .int .det 2 2 3 2 3 3 7019 7019 8789, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 9011]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨95352500, 95710000, 95710000, 96425000, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-478459), 467697⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.split 4, .split 1, .clamp, .int .det 2 0 3 2 3 3 7019 7019 9591, .split 0, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 9073, .clamp, .split 2, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 9257, .split 1, .split 4, .clamp,
     .int .det 2 2 3 3 3 3 7175 7175 9367, .clamp, .int .det 2 2 3 2 3 3 7019 7019 9354, .split 2,
     .clamp, .split 3, .int .det 2 2 3 3 3 3 6297 6297 9139, .clamp,
     .int .det 2 2 3 2 3 3 6219 6219 9144, .split 1, .clamp, .split 3,
     .int .det 2 2 3 3 3 3 6297 6297 9195, .clamp, .int .det 2 2 3 2 3 3 6219 6219 9199,
     .int .det 2 3 3 3 3 3 0 0 9090, .split 1, .clamp, .split 3,
     .int .det 2 0 3 2 2 3 6862 6862 9516, .clamp, .int .det 2 0 3 2 3 3 7019 7019 9585, .split 3,
     .split 2, .clamp, .int .det 2 2 3 2 2 3 6862 6862 9087, .split 0, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 8995, .clamp, .split 1, .clamp, .split 4, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 9315, .int .det 2 2 3 2 2 3 6862 6862 9256, .split 2, .clamp,
     .split 4, .clamp, .int .det 2 2 3 2 3 3 7019 7019 9093, .clamp,
     .int .det 2 2 3 2 2 3 6141 6141 9033, .split 1, .clamp, .split 4, .clamp,
     .int .det 2 2 3 2 3 3 6219 6219 9149, .int .det 2 2 3 2 3 3 6219 6219 9088,
     .int .det 2 3 3 2 3 3 0 0 9009, .split 2, .clamp, .int .det 2 2 3 2 3 3 7019 7019 9151,
     .split 3, .split 0, .clamp, .int .det 2 2 3 2 3 3 7019 7019 9037, .clamp, .split 1, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 9333, .split 2, .clamp, .split 4, .clamp,
     .int .det 2 2 3 2 3 3 6219 6219 9137, .int .det 2 2 10 2 3 3 6290 6290 9077, .split 1, .clamp,
     .split 4, .clamp, .int .det 2 2 3 2 3 3 6219 6219 9193, .int .det 2 2 10 2 3 3 6290 6290 9132,
     .int .det 2 3 10 2 3 3 0 0 9052, .clamp, .split 1, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9256, .split 1, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9089,
     .int .det 2 3 10 2 3 3 6556 6556 8976]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 84373436, 84998500,
   0, 1250124, 1250124, 2500250, (-522472), 478472⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.split 4, .split 0, .clamp, .int .det 2 2 10 2 2 3 7004 7004 8823, .split 1, .clamp, .split 3,
     .int .det 2 0 3 2 2 3 6862 6862 9365, .clamp, .int .det 2 0 10 2 2 3 7004 7004 9432, .split 3,
     .split 0, .clamp, .int .det 2 2 3 2 2 3 6862 6862 8840, .clamp, .split 1, .clamp,
     .int .det 2 2 3 2 2 3 6862 6862 9132, .split 2, .clamp, .int .det 2 2 3 2 2 3 6862 6862 8908,
     .split 4, .clamp, .split 1, .clamp, .int .det 2 2 3 2 2 3 6141 6141 9008,
     .int .det 2 3 3 2 2 3 6406 6406 8894, .int .det 2 2 10 2 2 3 6212 6212 8849, .split 2, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 8994, .split 0, .clamp, .split 3,
     .int .det 2 2 10 2 2 3 7004 7004 8878, .clamp, .int .det 2 2 10 2 3 3 7161 7161 8926, .clamp,
     .split 4, .clamp, .split 1, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9244, .split 1, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 9075, .split 3, .int .det 2 3 10 2 3 3 6556 6556 8937, .clamp,
     .int .det 2 3 10 2 3 3 6556 6556 8987, .split 3, .int .det 2 2 10 2 2 3 7004 7004 9007, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 9057, .split 0, .clamp, .int .det 2 2 10 2 2 3 7004 7004 8594,
     .clamp, .split 1, .clamp, .int .det 2 0 10 2 2 3 7004 7004 9158, .split 2, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 8715, .clamp, .split 3, .split 4, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 8750, .int .det 2 2 10 2 2 10 6283 6283 8606, .clamp,
     .split 4, .clamp, .split 3, .int .det 2 2 10 2 2 3 7004 7004 8792, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 8840, .int .det 2 2 10 2 2 3 7004 7004 8668]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨94995000, 95710000, 95710000, 96425000, 84373436, 84998500,
   1250124, 2500250, 1250124, 2500250, (-522472), 478472⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.clamp, .split 3, .split 0, .clamp, .split 4, .clamp, .int .det 2 2 10 2 3 3 7161 7161 8981,
     .int .det 2 2 10 1 3 3 7094 7094 8747, .split 4, .split 1, .clamp,
     .int .det 2 0 10 2 3 3 7161 7161 9572, .split 3, .split 0, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 8991, .clamp, .split 2, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9181, .split 1, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9294,
     .split 4, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9112, .int .det 2 2 10 2 3 3 6290 6290 9008,
     .clamp, .int .det 2 2 10 1 3 3 7094 7094 9115, .split 1, .clamp,
     .int .det 2 0 10 1 3 3 7094 7094 9335, .split 0, .clamp, .int .det 2 2 10 1 3 3 7094 7094 8785,
     .clamp, .split 5, .clamp, .int .det 2 2 10 1 3 3 7094 7094 8972, .split 5,
     .int .det 2 2 10 1 2 3 6937 6937 8972, .ext .det 2 2 10 1 2 3 0 12357 8972, .split 0, .clamp,
     .int .det 2 2 10 1 3 3 7094 7094 8934, .splitAt 4 2187718, .clamp,
     .int .det 2 2 10 1 3 3 7094 7094 9328, .clamp, .split 3, .int .det 2 2 10 1 3 3 7094 7094 9183,
     .clamp, .int .det 2 2 5 1 3 3 7329 7329 9308]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨94280000, 94995000, 96425000, 97140000, 83748374, 84998500,
   0, 2500250, 0, 2500250, (-1354330), 1309466⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 4, .split 0, .clamp,
     .ext .det 1 3 3 2 3 3 7019 7019 7604, .split 1, .clamp, .int .det 1 3 3 2 3 3 7019 7019 8081,
     .splitAt 3 625062, .clamp, .split 4, .clamp, .int .det 1 3 3 2 3 3 6344 6344 7652,
     .int .det 1 3 3 2 2 3 6862 6862 7572, .clamp, .int .det 1 3 3 2 3 3 7019 7019 7618, .split 3,
     .clamp, .split 0, .clamp, .split 1, .schur false, .clamp,
     .ext .det 1 3 10 2 2 3 7004 7004 7066, .split 1, .clamp, .split 4, .clamp,
     .int .det 1 3 10 2 2 3 7004 7004 7877, .clamp, .ext .det 1 3 10 2 2 3 7004 7004 7637, .split 2,
     .clamp, .int .det 1 3 10 2 2 3 7004 7004 7313, .clamp, .split 4, .clamp, .split 3,
     .int .det 1 3 10 2 2 3 6337 6337 7405, .clamp, .int .det 1 3 10 2 3 3 6415 6415 7451, .split 3,
     .int .det 1 3 10 2 2 10 6408 6408 7149, .clamp, .int .det 1 3 10 2 2 3 6337 6337 7193,
     .split 4, .clamp, .split 1, .clamp, .int .det 1 3 10 2 3 3 7161 7161 7867, .split 1, .clamp,
     .int .det 1 3 10 2 3 3 6415 6415 7530, .int .det 1 3 10 2 3 3 6415 6415 7297, .split 0, .clamp,
     .int .det 1 3 10 1 3 3 7094 7094 7330, .clamp, .split 1, .clamp,
     .int .det 1 3 10 1 3 3 7094 7094 7832, .split 4, .clamp, .int .det 1 3 10 1 3 3 7094 7094 7393,
     .split 3, .int .det 1 3 10 1 2 3 6303 6303 7209, .clamp, .int .det 1 3 10 1 3 3 6381 6381 7349]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨94995000, 95710000, 96425000, 97140000, 83748374, 84373436,
   0, 1250124, 0, 1250124, (-1280705), 1269678⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.split 1, .clamp, .split 0, .clamp, .empty, .split 4, .clamp,
     .int .det 2 3 3 2 2 2 6706 6706 8715, .clamp, .split 1, .clamp,
     .int .det 2 3 3 2 2 3 6862 6862 8775, .int .det 2 3 3 2 2 3 6862 6862 8542, .split 0, .clamp,
     .split 3, .clamp, .ext .det 2 3 3 2 2 3 6862 6862 7901, .clamp,
     .ext .det 2 3 3 2 2 2 6706 6706 7901, .clamp, .split 1, .clamp, .split 3, .clamp, .split 4,
     .clamp, .int .det 2 3 3 2 2 2 6328 6328 8364, .int .det 2 3 3 2 2 3 6406 6406 8283, .clamp,
     .int .det 2 3 3 2 2 2 6706 6706 8339, .split 2, .clamp, .ext .det 2 3 3 2 2 2 6328 6328 8110,
     .split 0, .clamp, .ext .det 2 3 3 2 3 3 6484 6484 8029, .split 2, .clamp,
     .ext .det 2 3 3 2 3 3 6484 6484 8193, .clamp, .ext .det 2 3 3 2 3 3 0 0 8192]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨94995000, 95352500, 96425000, 96782500, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-878621), 867675⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.clamp, .split 4, .split 1, .clamp, .int .det 2 3 3 2 3 3 6484 6484 8496, .split 5, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 8274, .clamp, .int .det 2 3 3 3 3 3 6563 6563 8274, .split 2,
     .clamp, .int .det 2 3 3 2 3 3 7019 7019 8328, .clamp, .split 1, .clamp, .split 3,
     .int .det 2 3 3 2 3 3 6484 6484 8417, .clamp, .int .det 2 3 10 2 3 3 6556 6556 8473, .split 4,
     .clamp, .int .det 2 3 3 2 3 3 6484 6484 8230, .split 3, .int .det 2 3 3 2 2 3 6406 6406 8161,
     .clamp, .int .det 2 3 10 2 3 3 6556 6556 8215]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨95352500, 95710000, 96425000, 96782500, 84373436, 84685968,
   0, 1250124, 0, 1250124, (-869549), 858787⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.clamp, .split 4, .split 0, .clamp, .int .det 2 3 3 2 3 3 7019 7019 8629, .clamp, .split 1,
     .clamp, .int .det 2 3 3 2 3 3 6484 6484 8919, .split 2, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 8687, .int .det 2 3 3 2 3 3 0 0 8687, .clamp, .split 1,
     .split 0, .clamp, .int .det 2 3 3 2 3 3 7019 7019 8686, .clamp, .split 3, .split 3,
     .int .det 2 3 3 2 2 3 6406 6406 8833, .clamp, .int .det 2 3 3 2 2 3 6406 6406 8849, .split 3,
     .clamp, .int .det 2 3 3 2 3 3 6484 6484 8881, .clamp, .int .det 2 3 10 2 3 3 6556 6556 8895,
     .split 3, .split 1, .clamp, .int .det 2 3 3 2 2 3 6406 6406 8577, .split 4, .clamp,
     .int .det 2 3 3 2 2 3 6406 6406 8487, .int .det 2 3 3 2 2 3 6406 6406 8426, .split 0, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 8492, .clamp, .split 2, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 8667, .int .det 2 3 3 2 3 3 0 0 8666]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨95352500, 95710000, 96425000, 96782500, 84685968, 84998500,
   0, 1250124, 0, 1250124, (-869549), 858787⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.split 4, .split 1, .clamp, .split 0, .clamp, .split 1, .clamp,
     .int .det 2 3 3 3 3 3 6563 6563 8798, .int .det 2 3 3 3 3 3 6563 6563 8686, .split 2, .split 0,
     .clamp, .int .det 2 3 3 3 3 3 6563 6563 8874, .clamp, .ext .det 2 3 3 3 3 3 0 0 8965, .clamp,
     .ext .det 2 3 3 3 3 3 0 0 8919, .split 0, .clamp, .split 2, .clamp,
     .int .det 2 3 3 3 3 3 6563 6563 8515, .clamp, .ext .det 2 3 3 3 3 3 0 0 8515, .clamp,
     .ext .det 2 3 3 3 3 3 0 0 8687, .split 1, .clamp, .split 3, .split 0, .clamp, .split 4, .clamp,
     .split 3, .int .det 2 3 3 2 3 3 6484 6484 8684, .clamp, .int .det 2 3 3 2 3 3 6484 6484 8699,
     .int .det 2 3 3 2 2 3 6406 6406 8629, .clamp, .split 2, .clamp, .split 1, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 8895, .ext .det 2 3 3 2 3 3 0 0 8780,
     .ext .det 2 3 3 2 3 3 0 0 8837, .split 0, .split 4, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 8730, .clamp, .split 3, .int .det 2 3 10 2 3 3 6556 6556 8668,
     .clamp, .int .det 2 3 10 2 3 3 6556 6556 8715, .clamp, .split 2, .clamp, .split 1, .split 3,
     .clamp, .int .det 2 3 3 2 3 3 6484 6484 8938, .clamp, .int .det 2 3 10 2 3 3 0 0 8954,
     .ext .det 2 3 10 2 3 3 0 0 8844, .ext .det 2 3 10 2 3 3 0 0 8902, .split 0, .clamp, .split 2,
     .clamp, .split 1, .clamp, .split 3, .int .det 2 3 3 2 3 3 0 0 8491, .clamp,
     .int .det 2 3 10 2 3 3 6556 6556 8550, .clamp, .ext .det 2 3 3 2 3 3 0 0 8396, .clamp,
     .ext .det 2 3 3 2 3 3 0 0 8454, .clamp, .split 3, .ext .det 2 3 3 2 3 3 0 0 8603, .clamp,
     .int .det 2 3 10 2 3 3 0 0 8666]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨94995000, 95710000, 96782500, 97140000, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-1280497), 1269525⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 0, .clamp, .split 1, .clamp, .split 4, .split 1, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 8105, .split 2, .clamp, .ext .det 2 3 3 2 3 3 6484 6484 7989,
     .clamp, .int .det 2 3 3 3 3 3 5950 5950 7989, .split 2, .clamp,
     .ext .det 2 3 3 2 3 3 6484 6484 7985, .split 0, .clamp, .int .det 2 3 3 2 3 3 6484 6484 7910,
     .split 2, .clamp, .split 3, .clamp, .int .det 2 3 3 2 3 3 0 0 8040, .clamp,
     .int .det 2 3 10 2 3 3 0 0 8094, .clamp, .ext .det 2 3 3 2 3 3 0 0 8059, .split 2, .clamp,
     .split 1, .clamp, .ext .det 2 3 3 2 3 3 6484 6484 7860, .clamp,
     .ext .det 2 3 3 2 3 3 5950 5950 7741, .split 0, .clamp, .split 2, .clamp,
     .ext .det 2 3 3 2 3 3 0 0 7729, .clamp, .ext .det 2 3 3 2 3 3 0 0 7729, .clamp,
     .ext .det 2 3 3 2 3 3 0 0 7874, .split 2, .clamp, .split 1, .clamp, .split 0, .clamp, .split 2,
     .split 3, .clamp, .ext .det 2 3 3 2 3 3 6484 6484 8250, .clamp,
     .ext .det 2 3 3 2 3 3 6484 6484 8254, .clamp, .ext .det 2 3 3 2 3 3 0 0 8271, .clamp, .split 2,
     .clamp, .ext .det 2 3 3 2 3 3 0 0 8439, .ext .det 2 3 3 2 3 3 0 0 8439, .split 0, .clamp,
     .ext .det 2 3 3 2 3 3 0 0 8029, .clamp, .ext .det 2 3 3 2 3 3 0 0 8192, .split 1, .split 0,
     .clamp, .ext .det 2 3 3 2 3 3 0 0 8271, .clamp, .ext .det 2 3 3 2 3 3 0 0 8439, .split 3,
     .clamp, .ext .corr 2 3 3 2 3 3 0 0 8087, .clamp, .int .corr 2 3 10 2 3 3 0 0 8090]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨94995000, 95710000, 96425000, 97140000, 83748374, 84998500,
   0, 1250124, 1250124, 2500250, (-1325772), 1280705⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 2, .split 1, .clamp, .split 0, .clamp, .empty, .clamp, .split 4, .clamp, .split 3,
     .int .det 2 3 3 2 2 3 6862 6862 8479, .clamp, .int .det 2 3 3 2 2 3 6862 6862 8537,
     .int .det 2 3 10 1 2 3 6937 6937 8257, .split 0, .clamp, .split 4, .clamp,
     .int .det 2 3 3 2 2 3 6406 6406 7708, .clamp, .ext .det 2 3 10 1 2 3 6937 6937 7459, .clamp,
     .split 4, .split 2, .clamp, .int .det 2 3 3 2 2 3 6406 6406 8017, .split 1, .clamp, .split 3,
     .clamp, .int .det 2 3 3 2 2 3 6406 6406 8115, .clamp, .int .det 2 3 10 2 2 3 6477 6477 8171,
     .split 0, .clamp, .int .det 2 3 3 2 2 3 6406 6406 7807, .split 2, .clamp,
     .int .det 2 3 3 2 2 3 0 0 7968, .clamp, .ext .det 2 3 3 2 2 3 0 0 7965, .split 2, .clamp,
     .int .det 2 3 10 1 2 3 6444 6444 7762, .split 1, .clamp, .split 3, .clamp,
     .int .det 2 3 10 2 2 3 6477 6477 7860, .clamp, .int .det 2 3 10 1 2 3 6444 6444 7913, .split 0,
     .clamp, .int .det 2 3 10 1 2 3 6444 6444 7545, .clamp, .split 2, .clamp,
     .int .det 2 3 10 1 2 3 0 0 7703, .ext .det 2 3 10 1 2 3 0 0 7697, .split 5, .split 5, .clamp,
     .ext .corr 2 3 3 1 3 10 14188 0 7972, .split 5, .ext .det 2 3 10 2 2 3 12954 0 7972, .split 5,
     .ext .det 2 3 10 2 2 3 12954 0 7972, .split 4, .split 1, .split 3,
     .int .det 2 3 3 2 2 3 6406 6406 8303, .int .det 2 3 10 2 3 3 6556 6556 8360,
     .ext .det 2 3 10 2 2 3 6477 6477 7847, .split 1, .int .det 2 3 10 2 2 3 6477 6477 8074,
     .ext .det 2 3 10 2 2 3 6477 6477 7582, .split 5, .split 5, .split 5, .split 4, .split 1,
     .split 3, .int .det 2 3 10 2 2 3 6477 6477 8303, .split 0,
     .int .det 2 3 10 2 2 3 6477 6477 8201, .int .det 2 3 10 2 2 3 6477 6477 8529,
     .int .det 2 3 10 2 2 3 6477 6477 7847, .split 3, .int .det 2 3 10 2 2 3 6477 6477 7812,
     .split 0, .int .det 2 3 10 2 2 3 7004 7004 7714, .int .det 2 3 10 2 2 3 6477 6477 8025,
     .ext .det 2 3 10 2 2 3 0 12954 7972, .ext .det 2 3 10 2 2 3 0 12954 7972, .clamp, .split 1,
     .clamp, .ext .det 2 3 10 2 2 3 0 12954 8210, .ext .corr 2 3 10 2 2 3 0 14009 7726]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨94995000, 95710000, 96425000, 97140000, 83748374, 84998500,
   1250124, 2500250, 1250124, 2500250, (-1325772), 1280705⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.splitAt 5 (-27790), .split 5, .split 1, .clamp, .ext .det 2 3 10 1 3 3 13044 0 8446, .clamp,
     .ext .corr 2 3 10 1 3 3 13044 0 7947, .split 5, .ext .det 2 3 10 1 3 3 13044 0 8200, .split 5,
     .int .det 2 3 10 1 3 3 13044 0 8200, .split 3, .split 5, .int .det 2 3 10 1 3 3 13044 0 8122,
     .split 4, .split 2, .int .det 2 3 10 1 3 3 7094 7094 8241, .int .det 2 3 4 1 3 3 13044 0 8237,
     .split 2, .int .det 2 3 4 1 2 3 6444 6444 7990, .int .det 2 3 10 1 3 3 6522 6522 7975, .clamp,
     .int .det 2 3 10 1 3 3 13044 0 8153, .split 5, .split 5, .split 4, .clamp, .split 1, .split 4,
     .clamp, .int .det 2 3 10 2 3 3 6556 6556 8492, .split 2, .clamp,
     .int .det 2 3 10 1 2 3 6444 6444 8427, .int .det 2 3 10 1 3 3 6522 6522 8422,
     .int .det 2 3 10 1 3 3 6522 6522 7992, .split 5, .split 3, .split 4,
     .int .det 2 3 10 1 2 3 6937 6937 8055, .int .det 2 3 10 1 2 3 6444 6444 7904, .split 1,
     .int .det 2 3 10 1 3 3 6522 6522 8405, .int .det 2 3 10 1 3 3 6522 6522 7892,
     .int .det 2 3 10 1 2 3 0 12887 8059, .split 3, .int .det 2 3 10 1 2 3 0 13875 8122, .clamp,
     .ext .det 2 3 10 1 2 2 0 13562 8153, .split 5, .ext .corr 2 3 10 1 2 2 0 13562 8200,
     .ext .unit 2 3 10 2 2 2 0 12798 8200]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 82498250, 83748374,
   0, 2500250, 0, 2500250, (-1356296), 1310464⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.clamp, .split 1, .schur false, .split 0, .schur false, .split 0, .schur false, .split 4,
     .clamp, .ext .det 3 2 3 2 2 2 6706 6706 12387, .clamp, .split 3,
     .int .det 3 2 3 1 2 3 6795 6795 12082, .split 3, .clamp, .int .det 3 2 3 1 2 2 6639 6639 12392,
     .clamp, .ext .det 3 2 10 1 2 2 6781 6781 12645]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨95710000, 96425000, 94280000, 94995000, 83748374, 84998500,
   0, 2500250, 0, 2500250, (-543570), 499481⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95710000, 83748374, 84373436,
   0, 2500250, 0, 2500250, (-522793), 479551⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95352500, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-478461), 467697⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.clamp, .split 3, .int .det 2 2 3 2 3 3 7019 7019 11053, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 11098]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨95710000, 96425000, 95352500, 95710000, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-478461), 467697⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 4, .split 0, .clamp, .int .det 0 2 3 2 3 3 7019 7019 10427, .split 1, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 11022, .clamp, .split 2, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 10803, .split 0, .split 4, .clamp,
     .int .det 2 2 3 3 3 3 7175 7175 10675, .clamp, .int .det 2 2 3 2 3 3 7019 7019 10664, .split 2,
     .clamp, .split 3, .int .det 2 2 3 3 3 3 6297 6297 10925, .clamp,
     .int .det 2 2 3 2 3 3 6219 6219 10937, .split 0, .clamp, .split 3,
     .int .det 2 2 3 3 3 3 6297 6297 10859, .clamp, .int .det 2 2 3 2 3 3 6219 6219 10870,
     .int .det 3 2 3 3 3 3 0 0 11002, .split 0, .clamp, .split 3,
     .int .det 0 2 3 2 2 3 6862 6862 10352, .clamp, .int .det 0 2 3 2 3 3 7019 7019 10433, .split 3,
     .split 2, .clamp, .int .det 2 2 3 2 2 3 6862 6862 10836, .split 1, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 10944, .clamp, .split 0, .clamp, .split 3,
     .int .det 2 2 3 2 2 3 6862 6862 10590, .clamp, .int .det 2 2 3 2 3 3 7019 7019 10612, .split 2,
     .clamp, .split 4, .clamp, .int .det 2 2 3 2 3 3 7019 7019 10882, .clamp,
     .int .det 2 2 3 2 2 3 6141 6141 10822, .split 0, .clamp, .split 4, .clamp,
     .int .det 2 2 3 2 3 3 6219 6219 10816, .int .det 2 2 3 2 3 3 6219 6219 10755,
     .int .det 3 2 3 2 3 3 0 0 10921, .split 2, .clamp, .int .det 2 2 3 2 3 3 7019 7019 10928,
     .split 3, .split 1, .clamp, .int .det 2 2 3 2 3 3 7019 7019 11006, .clamp, .split 0, .clamp,
     .int .det 2 2 3 2 3 3 7019 7019 10657, .split 2, .clamp, .int .det 2 2 3 2 3 3 7019 7019 10917,
     .split 0, .clamp, .split 4, .clamp, .int .det 2 2 3 2 3 3 6219 6219 10878,
     .int .det 2 2 10 2 3 3 6290 6290 10817, .int .det 3 2 10 2 3 3 0 0 10985, .clamp, .split 0,
     .clamp, .int .det 2 2 10 2 3 3 7161 7161 10803, .split 0, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 11002, .int .det 3 2 10 2 3 3 6556 6556 11141]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95710000, 84373436, 84998500,
   0, 1250124, 1250124, 2500250, (-522489), 478459⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.split 4, .split 1, .clamp, .split 0, .schur false, .int .det 2 2 10 2 2 3 7004 7004 11151,
     .split 3, .split 0, .clamp, .int .det 0 2 3 2 2 3 6862 6862 10201, .split 1, .clamp,
     .int .det 2 2 3 2 2 3 6862 6862 10790, .split 0, .clamp, .int .det 2 2 3 2 2 3 6862 6862 10442,
     .clamp, .split 2, .clamp, .int .det 2 2 3 2 2 3 6862 6862 10698, .split 2, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 10694, .split 0, .clamp,
     .int .det 2 2 10 2 2 3 6212 6212 10627, .int .det 3 2 10 2 2 3 0 0 10758, .split 0, .clamp,
     .int .det 0 2 10 2 2 3 7004 7004 10281, .split 2, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 10772, .split 1, .clamp, .split 3,
     .int .det 2 2 10 2 2 3 7004 7004 10848, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10919, .clamp,
     .split 4, .clamp, .split 0, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10576, .split 2, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10837, .split 3, .int .det 2 2 10 2 3 3 6290 6290 10802,
     .clamp, .int .det 2 2 10 2 3 3 6290 6290 10875, .split 3,
     .int .det 2 2 10 2 2 3 7004 7004 10570, .clamp, .int .det 2 2 10 2 2 3 7004 7004 10640,
     .split 1, .clamp, .int .det 2 2 10 2 2 3 7004 7004 10665, .split 0, .clamp,
     .int .det 0 2 10 2 2 3 7004 7004 10000, .split 2, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 10478, .clamp, .split 3, .split 4, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 10503, .int .det 2 2 10 2 2 10 6283 6283 10360, .clamp,
     .split 4, .clamp, .split 3, .int .det 2 2 10 2 2 3 7004 7004 10562, .clamp,
     .int .det 2 2 10 2 2 3 7004 7004 10631, .int .det 2 2 10 2 2 3 7004 7004 10450]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨95710000, 96425000, 94995000, 95710000, 84373436, 84998500,
   1250124, 2500250, 1250124, 2500250, (-522489), 478459⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.split 3, .split 1, .clamp, .split 4, .clamp, .int .det 2 2 10 2 3 3 7161 7161 11134,
     .int .det 2 2 10 1 3 3 7094 7094 10902, .split 4, .split 0, .clamp,
     .int .det 0 2 10 2 3 3 7161 7161 10447, .split 3, .split 1, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 11016, .clamp, .split 2, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 10788, .split 0, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10656, .split 4, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10974, .int .det 2 2 10 2 3 3 6290 6290 10870, .clamp,
     .int .det 2 2 10 1 3 3 7094 7094 10971, .split 0, .clamp,
     .int .det 0 2 10 1 3 3 7094 7094 10211, .split 5, .clamp,
     .int .det 2 2 10 1 3 3 7094 7094 10715, .clamp, .split 5,
     .int .det 2 2 10 1 2 3 6937 6937 10715, .ext .det 2 2 10 1 2 3 0 12357 10715, .split 1, .clamp,
     .int .det 2 2 10 1 3 3 7094 7094 11193, .splitAt 4 2187718, .clamp,
     .int .det 2 2 10 1 3 3 7094 7094 10721, .clamp, .split 3,
     .int .det 2 2 10 1 3 3 7094 7094 10576, .clamp, .int .det 2 2 5 1 3 3 7329 7329 10743]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨96425000, 97140000, 94280000, 94995000, 83748374, 84998500,
   0, 2500250, 0, 2500250, (-1353529), 1309254⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 4, .split 1, .clamp,
     .ext .det 3 1 3 2 3 3 7019 7019 13152, .split 0, .clamp, .int .det 3 1 3 2 3 3 7019 7019 12375,
     .splitAt 3 625062, .clamp, .split 4, .clamp, .int .det 3 1 3 2 3 3 6344 6344 13068,
     .int .det 3 1 3 2 2 3 6862 6862 12989, .clamp, .int .det 3 1 3 2 3 3 7019 7019 13127, .split 3,
     .clamp, .split 1, .clamp, .split 0, .schur false, .clamp,
     .ext .det 3 1 10 2 2 3 7004 7004 13222, .split 0, .clamp, .split 4, .clamp,
     .int .det 3 1 10 2 2 3 7004 7004 12174, .ext .det 3 1 10 2 2 3 7004 7004 11939, .split 1,
     .clamp, .int .det 3 1 10 2 2 3 7004 7004 12882, .split 2, .clamp,
     .ext .det 3 1 10 2 2 3 7004 7004 12653, .clamp, .split 4, .clamp, .split 3,
     .int .det 3 1 10 2 2 3 6337 6337 12710, .clamp, .int .det 3 1 10 2 3 3 6415 6415 12847,
     .int .det 3 1 10 2 2 3 7004 7004 12510, .split 3, .split 1, .clamp,
     .int .det 3 1 10 1 3 3 7094 7094 13199, .clamp, .split 0, .clamp,
     .int .det 3 1 10 1 3 3 7094 7094 12380, .split 0, .clamp,
     .int .det 3 1 10 1 3 3 7094 7094 12934, .split 4, .clamp,
     .int .det 3 1 10 2 3 3 6415 6415 13465, .int .det 3 1 10 1 3 3 6381 6381 13208, .split 0,
     .clamp, .int .det 3 1 10 1 3 3 6381 6381 12869, .split 3, .clamp,
     .int .det 3 1 10 1 3 3 7094 7094 13571, .clamp, .int .det 3 1 5 1 3 3 6499 6499 13781]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨96425000, 97140000, 94995000, 95710000, 83748374, 84373436,
   0, 1250124, 0, 1250124, (-1280723), 1269680⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 0, .clamp, .split 1, .clamp, .empty, .split 4, .clamp,
     .int .det 3 2 3 2 2 2 6706 6706 11474, .clamp, .split 3, .int .det 3 2 3 2 2 3 6862 6862 11396,
     .clamp, .split 2, .clamp, .empty, .int .det 3 2 3 2 3 3 7019 7019 11500, .split 1, .clamp,
     .split 3, .clamp, .ext .det 3 2 3 2 2 3 6862 6862 12579, .clamp,
     .ext .det 3 2 3 2 2 2 6706 6706 12657, .clamp, .split 0, .clamp, .split 3, .clamp, .split 4,
     .clamp, .int .det 3 2 3 2 2 2 6328 6328 11957, .int .det 3 2 3 2 2 3 6406 6406 11876, .clamp,
     .int .det 3 2 3 2 2 2 6706 6706 11992, .split 2, .clamp, .ext .det 3 2 3 2 2 2 6328 6328 12331,
     .split 1, .clamp, .ext .det 3 2 3 2 3 3 6484 6484 12455, .split 2, .clamp,
     .ext .det 3 2 3 2 3 3 6484 6484 12206, .clamp, .ext .det 3 2 3 2 3 3 0 0 12206]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨96425000, 96782500, 94995000, 95352500, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-878520), 867648⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.clamp, .split 4, .clamp, .split 0, .clamp, .int .det 3 2 3 2 3 3 6484 6484 11771, .clamp,
     .int .det 3 2 3 3 3 3 6563 6563 12085, .split 3, .split 0, .clamp,
     .int .det 3 2 3 2 2 3 6862 6862 11693, .clamp, .split 2, .clamp,
     .ext .det 3 2 3 2 2 3 6406 6406 12007, .int .det 3 2 3 2 3 3 6484 6484 12006, .clamp, .split 0,
     .clamp, .int .det 3 2 3 2 3 3 7019 7019 11802, .split 0, .clamp,
     .int .det 3 2 3 2 3 3 6484 6484 12040, .int .det 3 2 3 2 3 3 6484 6484 12208]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨96425000, 96782500, 95352500, 95710000, 84373436, 84685968,
   0, 1250124, 0, 1250124, (-869558), 858789⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.split 4, .split 1, .clamp, .int .det 3 2 3 2 3 3 7019 7019 11588, .clamp, .split 0, .clamp,
     .int .det 3 2 3 2 3 3 6484 6484 11212, .split 2, .clamp, .int .det 3 2 3 2 3 3 6484 6484 11511,
     .int .det 3 2 3 2 3 3 0 0 11511, .split 0, .split 1, .clamp,
     .int .det 3 2 3 2 3 3 7019 7019 11399, .clamp, .split 3, .split 3,
     .int .det 3 2 3 2 2 3 6406 6406 11122, .clamp, .int .det 3 2 3 2 2 3 6406 6406 11147, .split 3,
     .clamp, .int .det 3 2 3 2 3 3 6484 6484 11198, .clamp, .int .det 3 2 10 2 3 3 6556 6556 11242,
     .clamp, .split 3, .split 0, .clamp, .int .det 3 2 3 2 2 3 6406 6406 11470, .split 4, .clamp,
     .int .det 3 2 3 2 2 3 6406 6406 11655, .int .det 3 2 3 2 2 3 6406 6406 11593, .split 1, .clamp,
     .int .det 3 2 3 2 3 3 6484 6484 11776, .clamp, .split 2, .clamp,
     .int .det 3 2 3 2 3 3 6484 6484 11539, .int .det 3 2 3 2 3 3 0 0 11539]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨96425000, 96782500, 95352500, 95710000, 84685968, 84998500,
   0, 1250124, 0, 1250124, (-869558), 858789⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.split 4, .split 0, .clamp, .split 1, .split 3, .clamp, .int .det 3 2 3 3 3 3 6563 6563 11429,
     .clamp, .int .det 3 2 3 2 3 3 6484 6484 11443, .split 2, .clamp, .split 0, .clamp,
     .int .det 3 2 3 3 3 3 6563 6563 11140, .ext .det 3 2 3 3 3 3 0 0 11284, .clamp,
     .ext .det 3 2 3 3 3 3 0 0 11212, .split 1, .clamp, .split 2, .clamp,
     .int .det 3 2 3 3 3 3 6563 6563 11744, .clamp, .ext .det 3 2 3 3 3 3 0 0 11744, .clamp,
     .ext .det 3 2 3 3 3 3 0 0 11511, .split 0, .clamp, .split 3, .split 1, .clamp, .split 0,
     .clamp, .int .det 3 2 3 2 3 3 6484 6484 11286, .clamp, .int .det 3 2 3 2 2 3 6406 6406 11432,
     .clamp, .split 2, .clamp, .split 0, .clamp, .int .det 3 2 3 2 3 3 6484 6484 11060,
     .ext .det 3 2 3 2 3 3 0 0 11203, .ext .det 3 2 3 2 3 3 0 0 11130, .split 1, .split 3, .clamp,
     .split 4, .clamp, .int .det 3 2 3 2 3 3 6484 6484 11455,
     .int .det 3 2 10 2 3 3 6556 6556 11395, .clamp, .int .det 3 2 10 2 3 3 6556 6556 11475, .clamp,
     .split 2, .clamp, .split 0, .split 3, .clamp, .int .det 3 2 3 2 3 3 6484 6484 11125, .clamp,
     .int .det 3 2 10 2 3 3 0 0 11169, .ext .det 3 2 10 2 3 3 0 0 11307,
     .ext .det 3 2 10 2 3 3 0 0 11233, .split 1, .clamp, .split 2, .clamp, .split 0, .clamp,
     .split 3, .int .det 3 2 3 2 3 3 0 0 11585, .clamp, .int .det 3 2 10 2 3 3 6556 6556 11696,
     .ext .det 3 2 3 2 3 3 0 0 11786, .clamp, .ext .det 3 2 3 2 3 3 0 0 11705, .clamp, .split 3,
     .ext .det 3 2 3 2 3 3 0 0 11428, .clamp, .int .det 3 2 10 2 3 3 0 0 11540]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨96782500, 97140000, 94995000, 95710000, 84373436, 84998500,
   0, 1250124, 0, 1250124, (-1280517), 1269531⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.split 1, .clamp, .split 0, .clamp, .split 4, .split 0, .clamp,
     .int .det 3 2 3 2 3 3 6484 6484 12339, .split 2, .clamp, .ext .det 3 2 3 2 3 3 6484 6484 12517,
     .clamp, .int .det 3 2 3 3 3 3 5950 5950 12517, .split 2, .clamp,
     .int .det 3 2 3 2 3 3 6484 6484 12393, .split 1, .clamp, .int .det 3 2 3 2 3 3 6484 6484 12508,
     .split 2, .clamp, .split 3, .clamp, .int .det 3 2 3 2 3 3 0 0 12229, .clamp,
     .int .det 3 2 10 2 3 3 0 0 12355, .clamp, .ext .det 3 2 3 2 3 3 0 0 12275, .split 2, .clamp,
     .split 3, .clamp, .int .det 3 2 3 2 3 3 6484 6484 12768, .clamp,
     .int .det 3 2 3 2 3 3 6484 6484 12853, .split 1, .clamp, .split 3, .clamp,
     .int .det 3 2 3 2 3 3 0 0 12886, .clamp, .int .det 3 2 10 2 3 3 0 0 12975, .clamp,
     .ext .det 3 2 3 2 3 3 0 0 12699, .split 2, .clamp, .split 0, .clamp, .split 1, .clamp,
     .split 2, .split 3, .clamp, .ext .det 3 2 3 2 3 3 6484 6484 12045, .clamp,
     .ext .det 3 2 3 2 3 3 6484 6484 12115, .clamp, .ext .det 3 2 3 2 3 3 0 0 12091, .clamp,
     .split 2, .clamp, .ext .det 3 2 3 2 3 3 0 0 11849, .ext .det 3 2 3 2 3 3 0 0 11849, .split 1,
     .clamp, .ext .det 3 2 3 2 3 3 0 0 12455, .clamp, .ext .det 3 2 3 2 3 3 0 0 12207, .split 0,
     .split 1, .clamp, .ext .det 3 2 3 2 3 3 0 0 12091, .clamp, .ext .det 3 2 3 2 3 3 0 0 11850,
     .split 3, .clamp, .ext .corr 3 2 3 2 3 3 0 0 12282, .clamp, .int .corr 3 2 10 2 3 3 0 0 12362]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨96425000, 97140000, 94995000, 95710000, 83748374, 84373436,
   0, 1250124, 1250124, 2500250, (-1299498), 1280690⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .split 1, .clamp, .empty, .clamp, .split 4, .clamp, .split 3,
     .int .det 3 2 3 2 2 3 6862 6862 11240, .clamp, .int .det 3 2 3 2 2 3 6862 6862 11341,
     .int .det 3 2 10 1 2 3 6937 6937 11038, .split 1, .clamp, .split 4, .clamp,
     .int .det 3 2 3 2 2 3 6406 6406 12417, .clamp, .ext .det 3 2 10 1 2 3 6937 6937 12174,
     .split 4, .split 2, .clamp, .int .det 3 2 3 2 2 3 6862 6862 11932, .split 0, .clamp, .split 3,
     .clamp, .int .det 3 2 3 2 2 3 6406 6406 11712, .clamp, .int .det 3 2 10 2 2 3 6477 6477 11827,
     .split 1, .clamp, .ext .det 3 2 3 2 2 3 6406 6406 12235, .clamp, .split 2, .clamp,
     .int .det 3 2 3 2 2 3 0 0 11984, .ext .det 3 2 3 2 2 3 0 0 11982, .split 2, .clamp,
     .int .det 3 2 10 1 2 3 6444 6444 11683, .split 0, .clamp, .split 3, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11461, .clamp, .int .det 3 2 10 1 2 3 6444 6444 11574, .clamp,
     .split 3, .int .det 3 2 10 2 2 3 6477 6477 11806, .clamp, .split 4, .clamp,
     .int .det 3 2 10 1 2 3 6444 6444 12003, .int .det 3 2 10 1 2 3 6444 6444 11850]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨96425000, 96782500, 94995000, 95352500, 84373436, 84998500,
   0, 1250124, 1250124, 2500250, (-897044), 878505⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.clamp, .split 4, .split 2, .clamp, .int .det 3 2 10 2 2 3 7004 7004 11732, .clamp, .split 3,
     .split 0, .clamp, .int .det 3 2 10 2 2 3 6477 6477 11535,
     .int .det 3 2 10 2 2 3 6477 6477 11844, .clamp, .split 0, .clamp,
     .int .det 3 2 10 2 3 3 6556 6556 11643, .split 3, .int .det 3 2 10 2 2 3 6477 6477 11920,
     .clamp, .int .det 3 2 10 2 3 3 6556 6556 12009, .split 0, .clamp,
     .int .det 3 2 10 2 2 3 7004 7004 11338, .clamp, .split 3,
     .int .det 3 2 10 2 2 3 6477 6477 11603, .split 2, .clamp,
     .ext .det 3 2 10 1 2 3 6444 6444 11720, .clamp, .int .det 3 2 10 2 2 3 6477 6477 11712]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨96425000, 96782500, 95352500, 95710000, 84373436, 84998500,
   0, 1250124, 1250124, 1875186, (-887905), 869549⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.split 2, .clamp, .split 0, .clamp, .split 3, .int .det 3 2 3 2 2 3 6406 6406 11087, .clamp,
     .split 3, .int .det 3 2 10 2 2 3 6477 6477 11153, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11229, .clamp, .split 3, .split 0, .clamp,
     .int .det 3 2 3 2 2 3 6406 6406 11307, .int .det 3 2 3 2 2 3 6406 6406 11462, .split 1, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11612, .clamp, .split 2, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11373, .int .det 3 2 10 2 2 3 0 0 11371, .split 0, .clamp,
     .split 3, .split 1, .clamp, .split 3, .clamp, .int .det 3 2 3 2 2 3 6406 6406 11187, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11213, .clamp, .split 2, .clamp, .split 4, .clamp,
     .int .det 3 2 3 2 2 3 6406 6406 11015, .clamp, .int .det 3 2 10 2 2 3 6477 6477 10912,
     .ext .det 3 2 10 2 2 3 0 0 10964, .split 1, .clamp, .split 4, .clamp, .split 3,
     .int .det 3 2 10 2 3 3 6556 6556 11313, .clamp, .int .det 3 2 10 2 3 3 6556 6556 11393, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11247, .clamp, .split 2, .clamp, .split 0, .clamp, .split 3,
     .int .det 3 2 10 2 2 3 6477 6477 10961, .clamp, .int .det 3 2 10 2 3 3 6556 6556 11037,
     .ext .det 3 2 10 2 3 3 0 0 11141, .int .det 3 2 10 2 3 3 0 0 11066, .split 1, .split 2, .clamp,
     .split 3, .clamp, .int .det 3 2 10 2 2 3 6477 6477 11498, .clamp, .split 3,
     .int .det 3 2 10 2 2 3 6477 6477 11571, .clamp, .int .det 3 2 10 2 3 3 6556 6556 11657, .clamp,
     .ext .det 3 2 10 2 2 3 0 0 11537, .clamp, .split 3, .int .det 3 2 10 2 2 3 0 0 11259, .clamp,
     .int .det 3 2 10 2 3 3 0 0 11369]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨96425000, 96782500, 95352500, 95710000, 84373436, 84998500,
   0, 1250124, 1875186, 2500250, (-887905), 869549⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.split 2, .clamp, .split 0, .clamp, .split 3, .clamp, .int .det 3 2 10 2 2 3 6477 6477 10842,
     .clamp, .int .det 3 2 10 1 2 3 6444 6444 10941, .split 1, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11295, .clamp, .split 2, .clamp,
     .int .det 3 2 10 2 2 3 6477 6477 11054, .split 3, .int .det 3 2 10 2 2 3 0 0 11010, .clamp,
     .int .det 3 2 10 1 2 3 0 0 11115, .split 3, .split 0, .clamp, .split 1, .clamp,
     .int .det 3 2 10 2 2 10 6548 6548 10949, .clamp, .split 2, .clamp,
     .int .det 3 2 10 2 2 10 6548 6548 10716, .ext .det 3 2 10 2 2 10 0 0 10710, .split 1, .clamp,
     .split 4, .clamp, .int .det 3 2 10 2 2 3 6477 6477 11315, .clamp,
     .int .det 3 2 10 2 2 10 0 0 11166, .clamp, .int .det 3 2 10 2 2 10 0 0 11001, .split 5, .clamp,
     .split 5, .clamp, .ext .det 3 2 10 1 3 10 13186 0 11079,
     .int .det 3 2 10 1 2 3 6444 6444 11079, .split 5, .split 4,
     .int .det 3 2 10 2 2 3 6477 6477 11151, .int .det 3 2 10 2 2 3 6477 6477 11001, .clamp,
     .ext .det 3 2 10 2 2 3 0 12954 11079]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨96782500, 97140000, 94995000, 95710000, 84373436, 84998500,
   0, 1250124, 1250124, 2500250, (-1299227), 1280495⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 5, .split 5, .clamp, .ext .corr 3 2 3 1 3 10 13044 0 12050, .split 5,
     .ext .det 3 2 10 2 2 3 12954 0 12050, .split 4, .int .det 3 2 10 2 2 3 6477 6477 12168,
     .int .det 3 2 10 2 2 3 6477 6477 11910, .split 5, .split 5, .split 4, .split 1,
     .int .det 3 2 10 2 2 3 6477 6477 12409, .int .det 3 2 10 2 2 3 6477 6477 11922,
     .int .det 3 2 10 2 2 3 6477 6477 11910, .ext .det 3 2 10 2 2 3 0 12954 12050, .clamp,
     .ext .corr 3 2 10 2 2 3 0 12954 12050]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨96425000, 97140000, 94995000, 95710000, 83748374, 84998500,
   1250124, 2500250, 1250124, 2500250, (-1325862), 1280690⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.splitAt 5 (-27832), .split 5, .split 0, .clamp, .ext .det 3 2 10 1 3 3 13044 0 11840, .clamp,
     .ext .corr 3 2 10 1 3 3 13044 0 12583, .split 5, .ext .det 3 2 10 1 3 3 13044 0 12195,
     .split 5, .int .det 3 2 10 1 3 3 13044 0 12195, .split 3, .split 4, .split 2,
     .int .det 3 2 10 1 3 3 7094 7094 12135, .int .det 3 2 10 1 3 3 13044 0 12140,
     .int .det 3 2 10 1 2 3 13875 0 11885, .clamp, .int .det 3 2 10 1 3 3 13044 0 12266, .split 5,
     .split 5, .split 3, .split 5, .split 4, .split 0, .split 2,
     .int .det 3 2 10 1 2 2 6781 6781 11792, .int .det 3 2 10 2 3 3 6556 6556 11796,
     .int .det 3 2 10 1 3 3 6522 6522 12513, .split 3, .int .det 3 2 10 1 2 3 6937 6937 11813,
     .int .det 3 2 10 1 2 3 6937 6937 11965, .int .det 3 2 10 1 2 3 0 12887 12022, .clamp, .split 0,
     .split 3, .int .det 3 2 10 1 3 3 6522 6522 11796, .int .det 3 2 10 1 3 3 6522 6522 11931,
     .int .det 3 2 10 1 3 3 6522 6522 12671, .split 3, .ext .det 3 2 10 1 2 3 0 13875 12022, .clamp,
     .ext .det 3 2 10 1 2 2 0 13562 12266, .split 5, .ext .corr 3 2 10 1 2 2 0 13562 12195,
     .ext .unit 3 2 10 2 2 2 0 12798 12195]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1882486), (-96272)⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.split 5, .split 2, .ext .unit 3 3 3 1 3 3 13904 0 10000, .split 3, .split 0,
     .ext .unit 2 3 3 1 3 3 13904 0 9407, .ext .unit 3 3 3 1 3 3 13432 0 10411, .clamp,
     .ext .unit 3 3 10 1 3 3 14188 0 10000, .split 5, .split 4, .clamp, .split 0,
     .ext .corr 2 3 3 2 3 3 14037 0 9531, .ext .corr 3 3 3 2 3 3 13499 0 10546, .split 3, .split 5,
     .ext .corr 3 3 3 1 2 3 13590 0 9665, .ext .corr 3 3 3 1 2 3 13590 0 9665, .split 5,
     .ext .corr 3 3 10 1 3 3 14188 0 10000, .split 0, .ext .det 2 3 10 1 3 3 13044 0 9500,
     .ext .corr 3 3 10 1 3 3 13575 0 10588, .split 4, .clamp, .split 5,
     .ext .det 3 3 3 2 3 3 13499 0 10000, .split 4, .clamp, .int .det 3 3 3 2 2 2 13411 0 10000,
     .split 1, .split 0, .int .det 2 2 3 2 2 3 13724 0 9953, .int .det 3 2 3 2 2 3 12812 0 11013,
     .int .det 3 3 3 2 2 3 13343 0 9428, .split 3, .split 5, .ext .det 3 3 3 1 2 3 13590 0 9665,
     .split 5, .ext .det 3 3 3 1 2 3 13590 0 9665, .split 4, .int .det 3 3 3 1 2 3 13590 0 9782,
     .int .det 3 3 3 1 2 3 13590 0 9526, .split 3, .split 5, .ext .det 3 3 10 1 2 3 13418 0 9881,
     .split 4, .int .det 3 3 10 1 2 2 13562 0 10000, .int .det 3 3 10 1 2 3 13418 0 9739, .clamp,
     .split 5, .ext .det 3 3 10 1 3 3 13575 0 10000, .int .det 3 3 10 1 2 2 13562 0 10000]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 1250124, (-96272), 796792⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.clamp, .split 5, .split 2, .split 5, .split 0, .split 1, .split 4, .clamp,
     .int .det 2 2 2 2 2 2 6549 6549 10000, .clamp, .int .det 2 2 3 2 2 2 6706 6706 9954, .split 1,
     .split 3, .int .det 2 3 2 2 2 2 6549 6549 9263, .int .det 2 3 3 1 2 2 6639 6639 9281,
     .ext .det 2 3 3 2 2 2 6328 6328 8781, .split 1, .split 3, .split 0,
     .int .det 3 2 2 2 2 2 6549 6549 10733, .ext .det 3 2 2 2 2 2 6549 6549 11349, .clamp,
     .int .det 3 2 3 1 2 2 6639 6639 11076, .ext .det 3 3 3 2 2 2 6593 6593 10000,
     .ext .det 3 3 3 2 2 2 0 13411 10000, .split 0, .split 1, .split 5, .split 4, .clamp, .split 2,
     .int .det 2 2 3 2 2 2 6706 6706 10000, .split 0, .split 1, .split 2,
     .int .det 0 0 3 2 3 3 7019 7019 10000, .split 3, .split 0,
     .int .det 0 0 3 3 3 3 7175 7175 9886, .split 1, .int .det 0 0 3 3 3 3 7175 7175 10213,
     .int .det 0 0 3 3 3 3 6335 6335 9993, .clamp, .int .det 0 0 3 2 3 3 7019 7019 10000, .split 2,
     .split 3, .int .det 0 2 3 2 3 3 7019 7019 9548, .clamp, .int .det 0 2 3 2 3 3 7019 7019 9553,
     .split 0, .int .det 0 2 3 3 3 3 6316 6316 9452, .int .det 0 2 3 3 3 3 6316 6316 9660, .split 1,
     .split 2, .split 3, .int .det 2 0 3 2 3 3 7019 7019 10458,
     .int .det 2 0 3 2 3 3 7019 7019 10468, .split 0, .int .det 2 0 3 3 3 3 6316 6316 10344,
     .int .det 2 0 3 3 3 3 6316 6316 10593, .int .det 2 2 3 2 3 3 6219 6219 10000, .split 4, .clamp,
     .split 2, .int .det 2 2 3 2 2 3 6862 6862 9961, .split 3, .split 2,
     .int .det 2 2 3 2 2 3 6862 6862 9944, .split 0, .split 1, .int .det 0 0 3 2 3 3 7019 7019 9945,
     .int .det 0 2 3 2 3 3 6238 6238 9497, .int .det 2 2 3 2 3 3 6219 6219 10177, .split 2,
     .split 4, .clamp, .int .det 2 2 3 2 3 3 7019 7019 9989, .split 3,
     .int .det 2 2 3 2 3 3 7019 7019 9960, .int .det 2 2 3 2 3 3 7019 7019 9993, .split 0, .split 1,
     .int .det 0 0 3 2 3 3 7019 7019 9988, .int .det 0 2 3 2 3 3 6238 6238 9539, .split 1,
     .int .det 2 0 3 2 3 3 6238 6238 10458, .ext .det 2 2 3 2 3 3 0 0 9987, .split 3,
     .int .det 2 2 3 2 2 3 6862 6862 9889, .split 3, .int .det 2 2 3 2 2 3 6862 6862 9940, .split 2,
     .int .det 2 2 3 2 2 2 6706 6706 10000, .split 0, .split 1,
     .int .det 0 0 10 2 3 3 7161 7161 10000, .int .det 0 2 10 2 3 3 6309 6309 9544, .split 1,
     .int .det 2 0 10 2 3 3 6309 6309 10478, .int .det 2 2 10 2 3 3 6290 6290 10000,
     .ext .det 2 2 3 2 3 3 0 14037 10000, .split 5, .split 1, .split 4, .clamp,
     .int .det 2 3 3 2 3 3 6484 6484 9292, .split 1, .split 3, .split 2,
     .int .det 2 3 3 2 2 3 6406 6406 9332, .int .det 2 3 3 2 2 3 6406 6406 9329,
     .int .det 2 3 3 2 3 3 6484 6484 9404, .int .det 2 3 3 2 2 3 6406 6406 9110,
     .ext .det 2 3 3 2 3 3 6484 6484 8780, .ext .det 2 3 3 2 3 3 0 12969 9037, .split 1, .split 5,
     .split 0, .split 4, .clamp, .int .det 3 2 3 2 3 3 6484 6484 10762, .split 3, .split 2,
     .int .det 3 2 3 2 2 3 6406 6406 10680, .int .det 3 2 3 2 2 3 6406 6406 10677, .split 2,
     .int .det 3 2 3 2 2 2 6706 6706 10776, .int .det 3 2 3 2 3 3 6484 6484 10776,
     .ext .det 3 2 3 2 3 3 6484 6484 11389, .ext .det 3 2 3 2 3 3 0 12969 11065,
     .ext .det 3 3 3 2 3 3 0 0 10000, .split 5, .ext .det 3 3 3 2 2 2 0 13186 10000,
     .ext .corr 3 3 3 2 2 2 0 13186 10000]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 83748374,
   0, 2500250, 1250124, 2500250, (-96272), 796792⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.split 1, .split 0, .split 2, .schur false, .split 2, .schur false, .split 0, .schur false,
     .split 1, .schur false, .split 0, .schur false, .split 1, .schur false, .clamp, .split 4,
     .clamp, .int .det 2 2 3 1 2 3 6795 6795 9838, .split 3, .ext .det 2 2 3 1 2 3 6795 6795 9541,
     .clamp, .int .det 2 2 10 1 2 2 6781 6781 9861, .split 5, .split 3, .split 5, .split 4,
     .split 2, .int .det 3 2 3 1 2 2 6639 6639 10858, .int .det 3 2 3 1 2 3 6795 6795 10850,
     .int .det 3 2 3 1 2 3 6795 6795 10609, .ext .det 3 2 3 1 2 3 0 13590 10742, .split 3, .split 5,
     .split 4, .int .det 3 2 3 1 2 2 6639 6639 11114, .int .det 3 2 10 1 2 2 6781 6781 10863,
     .ext .det 3 2 10 1 2 2 0 13562 11000, .clamp, .int .det 3 2 10 1 2 2 0 13562 11177, .split 5,
     .ext .det 3 2 10 1 2 2 0 13562 10887, .ext .corr 3 2 10 1 2 2 0 13562 10887, .split 5,
     .split 3, .split 5, .split 4, .split 0, .split 2, .int .det 2 3 3 1 2 2 6639 6639 8831,
     .int .det 2 3 3 1 2 3 6795 6795 8822, .int .det 3 3 3 1 2 2 6560 6560 9769,
     .int .det 3 3 3 1 2 3 6795 6795 9004, .ext .det 3 3 3 1 2 3 0 13590 9145, .split 3, .split 5,
     .split 4, .split 0, .int .det 2 3 3 1 2 2 6639 6639 8997,
     .int .det 3 3 3 1 2 2 6560 6560 10000, .int .det 3 3 10 1 2 2 6631 6631 9195,
     .int .det 3 3 10 1 2 2 0 13262 9339, .clamp, .split 0, .int .det 2 3 10 1 2 2 0 13562 8947,
     .int .det 3 3 10 1 2 2 0 13262 10000, .split 0, .split 5, .ext .det 2 3 10 1 2 2 0 13562 8809,
     .ext .corr 2 3 10 1 2 2 0 13562 8809, .split 5, .split 3, .ext .det 3 3 3 1 1 2 0 13052 9646,
     .ext .corr 3 3 10 1 2 2 0 13262 10000, .ext .corr 3 3 10 1 2 2 0 13262 9774]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 83748374, 84998500,
   0, 1250124, 1250124, 2500250, (-96272), 796792⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 5, .split 4, .split 3, .split 2,
     .int .det 2 2 3 2 2 3 6862 6862 9767, .int .det 2 2 3 2 2 3 6862 6862 9757, .split 2,
     .int .det 2 2 3 2 2 3 6862 6862 9843, .split 4, .split 2,
     .int .det 2 2 10 2 2 3 7004 7004 9886, .split 0, .split 1,
     .int .det 0 0 10 2 3 3 7161 7161 9888, .int .det 0 2 10 2 3 3 6309 6309 9431,
     .int .det 2 2 10 2 3 3 6290 6290 10121, .int .det 2 2 10 2 2 3 7004 7004 9782, .split 3,
     .int .det 2 2 10 2 2 3 7004 7004 9518, .int .det 2 2 10 1 2 3 6937 6937 9594, .split 2,
     .ext .det 2 2 10 2 2 3 0 14009 9686, .int .det 2 2 10 2 2 3 0 14009 9673, .split 5, .split 4,
     .split 0, .split 3, .int .det 3 2 3 2 2 3 6406 6406 10509, .split 2,
     .int .det 3 2 3 2 2 3 6406 6406 10608, .int .det 3 2 10 2 2 3 6477 6477 10601,
     .int .det 3 2 3 2 2 3 6406 6406 11155, .split 3, .int .det 3 2 10 2 2 3 6477 6477 10533,
     .split 2, .int .det 3 2 10 1 2 3 6444 6444 10643, .int .det 3 2 10 2 2 3 6477 6477 10625,
     .split 2, .ext .det 3 2 10 2 2 3 0 14009 10723, .int .det 3 2 10 2 2 3 0 12954 10708, .split 0,
     .split 5, .split 4, .split 1, .split 3, .int .det 2 3 3 2 2 3 6406 6406 9037, .split 2,
     .int .det 2 3 3 2 2 3 6406 6406 9112, .int .det 2 3 10 2 2 3 6477 6477 9104,
     .int .det 2 3 3 2 2 3 6406 6406 8545, .split 4, .int .det 2 3 10 2 2 3 6477 6477 8615,
     .int .det 2 3 10 1 2 3 6444 6444 8455, .split 1, .int .det 2 3 10 2 2 3 0 12954 8944,
     .ext .det 2 3 10 2 2 3 0 12954 8419, .split 4, .int .det 3 3 10 2 2 3 0 0 9750,
     .int .det 3 3 10 2 2 3 0 0 9456, .split 5, .split 0, .ext .det 2 3 10 2 2 3 0 14009 9196,
     .ext .det 3 3 10 2 2 3 0 13485 10181, .ext .corr 3 3 10 2 2 3 0 14009 9651]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 83748374, 84998500,
   1250124, 2500250, 1250124, 2500250, (-96272), 796792⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.split 0, .split 5, .split 1, .split 3, .split 5, .split 4, .split 3, .split 5, .split 4,
     .split 0, .int .det 0 2 10 1 3 3 7094 7094 9771, .split 2,
     .int .det 2 2 10 1 3 3 7094 7094 10245, .int .det 2 2 10 2 3 3 6290 6290 10246,
     .int .det 2 2 10 1 3 3 7094 7094 9898, .int .det 2 2 10 1 3 3 0 14188 9952, .clamp,
     .int .det 2 2 10 1 3 3 7094 7094 10000, .int .det 2 2 10 1 2 3 6937 6937 9750,
     .int .det 2 2 10 1 2 3 0 13875 9886, .clamp, .split 5, .split 3,
     .int .det 2 2 10 1 3 3 7094 7094 9928, .int .det 2 2 10 1 3 3 7094 7094 10000,
     .ext .det 2 2 10 1 3 3 0 14188 10000, .split 4, .clamp, .split 5, .split 2,
     .int .det 2 3 10 1 2 2 6781 6781 8994, .int .det 2 3 10 2 3 3 6556 6556 8992,
     .ext .det 2 3 10 1 3 3 0 13044 8993, .split 5, .split 1, .split 3,
     .int .det 2 3 10 1 2 3 6444 6444 8987, .int .det 2 3 10 1 3 3 6522 6522 9215,
     .int .det 2 3 10 1 2 3 6444 6444 8536, .split 2, .int .det 2 3 10 1 2 3 0 12887 8822,
     .int .det 2 3 10 1 3 3 0 13044 8811, .split 1, .split 5, .ext .det 2 2 10 1 2 2 0 13562 10000,
     .ext .corr 2 2 10 1 2 2 0 13562 10000, .split 5, .split 1, .ext .det 2 3 10 1 2 2 0 13562 9237,
     .ext .det 2 3 10 1 2 2 0 12731 8692, .ext .corr 2 3 10 1 2 2 0 13562 8969, .split 1, .split 5,
     .split 4, .clamp, .split 5, .split 2, .int .det 3 2 10 1 2 2 6781 6781 11118,
     .int .det 3 2 10 2 3 3 6556 6556 11121, .ext .det 3 2 10 1 3 3 0 13044 11119, .split 5,
     .split 3, .split 2, .int .det 3 2 10 1 2 3 6444 6444 10850,
     .int .det 3 2 10 1 2 3 6444 6444 10841, .split 2, .int .det 3 2 10 1 2 2 6365 6365 11185,
     .int .det 3 2 10 1 3 3 6522 6522 11192, .split 0, .int .det 3 2 10 1 2 3 0 12887 10679,
     .ext .det 3 2 10 1 2 3 0 12887 11349, .split 5, .split 0, .ext .det 3 2 10 1 2 2 0 13562 10826,
     .ext .det 3 2 10 1 2 2 0 12731 11505, .ext .corr 3 2 10 1 2 2 0 13562 11150, .split 2,
     .split 0, .split 1, .split 5, .split 3, .int .det 3 3 10 1 2 3 0 0 9873, .clamp,
     .ext .det 3 3 10 1 2 2 0 0 10000, .split 3, .ext .corr 3 3 10 1 2 2 0 13262 9873, .clamp,
     .ext .corr 3 3 10 1 2 2 0 13262 10000, .ext .corr 3 3 10 1 2 2 0 0 9411,
     .ext .corr 3 3 10 1 2 2 0 0 10317, .ext .corr 3 3 10 1 3 3 0 0 10000]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 2500250, 796792, 1689856⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.split 5, .split 4, .clamp, .split 0, .ext .corr 2 3 3 2 2 2 0 13411 9531,
     .ext .corr 3 3 3 2 2 2 0 13186 10546, .split 1, .split 2, .clamp,
     .ext .corr 3 2 10 1 2 2 0 13562 10308, .split 5, .split 0,
     .ext .corr 2 2 10 2 2 3 0 14009 9796, .ext .corr 3 2 10 2 2 3 0 14009 10873,
     .ext .unit 3 2 10 2 2 2 0 13696 10293, .split 0, .split 5,
     .ext .corr 2 3 10 1 2 2 0 13562 8799, .ext .unit 2 3 10 2 2 2 0 12798 8799,
     .ext .unit 3 3 10 2 2 2 0 13329 9765, .ext .unit 3 3 10 2 2 2 0 13329 10000]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 79998000, 84998500,
   0, 5000500, 5000500, 10001000, (-3427006), 1792015⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.split 2, .clamp, .empty, .split 4, .split 3, .split 2, .clamp, .empty, .split 3, .split 2,
     .clamp, .empty, .split 4, .split 1, .split 4, .split 3, .clamp, .split 2, .clamp, .empty,
     .split 0, .split 4, .split 1, .split 3, .clamp, .ext .det 2 1 5 1 1 5 6310 6310 8068, .clamp,
     .ext .corr 2 1 5 1 1 10 7247 7247 8084, .split 0, .split 1, .clamp,
     .ext .det 1 2 5 1 1 5 7482 7482 5872, .split 1, .ext .corr 1 3 5 1 1 5 6575 6575 4911,
     .ext .unit 1 3 5 1 1 5 6575 6575 4147, .split 3, .clamp, .ext .det 3 3 5 1 1 5 6981 6981 6350,
     .clamp, .ext .unit 3 3 5 1 1 10 0 13728 6364, .clamp, .ext .unit 2 2 5 1 1 5 0 14964 6533,
     .split 0, .split 1, .split 0, .ext .corr 3 1 5 1 1 5 6575 6575 10479,
     .ext .corr 4 1 5 1 1 5 0 0 12479, .ext .unit 4 3 5 1 1 5 0 0 8014,
     .ext .unit 5 2 5 1 1 5 0 0 17334, .clamp, .ext .unit 3 2 13 1 1 10 0 15291 8586, .clamp,
     .ext .unit 3 2 13 1 1 5 0 15760 7283, .split 0, .split 1, .split 1,
     .ext .unit 2 3 5 1 1 10 5950 5950 4155, .ext .unit 2 4 5 1 1 10 0 0 2253, .gram,
     .ext .unit 4 4 5 1 1 10 0 0 6338, .clamp, .empty, .clamp,
     .ext .unit 3 3 13 1 1 10 0 14126 8535, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 2500250, 5000500, (-2164512), (-69808)⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.clamp, .split 4, .clamp, .split 1, .clamp, .split 0, .schur false, .split 2, .schur false,
     .split 1, .schur false, .split 0, .schur false, .split 3, .clamp,
     .ext .det 2 1 5 2 2 10 14763 0 9842, .split 4, .int .det 2 1 5 1 3 10 14942 0 10374,
     .ext .det 2 1 5 1 3 10 14942 0 9951, .split 0, .clamp, .split 2, .schur false, .split 0,
     .schur false, .split 1, .schur false, .split 3, .clamp, .ext .det 1 2 5 2 2 10 14763 0 8334,
     .split 4, .int .det 1 2 5 1 3 10 14942 0 8775, .ext .det 1 2 5 1 3 10 14942 0 8346, .split 5,
     .clamp, .split 3, .clamp, .ext .det 2 2 10 1 2 10 14160 0 9057,
     .ext .det 2 2 5 1 3 10 14942 0 9341, .split 3, .split 5, .ext .det 2 2 10 1 2 10 14160 0 9057,
     .split 4, .int .det 2 2 10 2 2 10 14293 0 9251, .int .det 2 2 5 1 2 10 14629 0 8837, .split 5,
     .ext .det 2 2 5 1 3 10 14942 0 9341, .split 4, .split 3, .split 2,
     .int .det 2 2 5 1 3 10 7471 7471 9453, .int .det 2 2 5 1 3 10 6445 6445 9423,
     .int .det 2 2 5 1 3 3 14657 0 9667, .split 3, .int .det 2 2 5 1 2 10 7314 7314 9016,
     .int .det 2 2 5 1 3 10 14942 0 9235, .split 0, .clamp, .split 3, .clamp,
     .ext .det 1 1 5 1 2 5 15098 0 7840, .split 4, .ext .det 1 1 5 1 2 10 14629 0 8344,
     .ext .det 1 1 13 1 2 10 7712 7712 7735, .split 1, .clamp, .split 4, .split 3, .clamp,
     .ext .det 2 1 5 1 2 10 7314 7314 9177, .ext .det 2 1 5 1 2 10 7314 7314 9470,
     .ext .det 2 1 5 1 2 10 7314 7314 8679, .split 5, .clamp, .split 3, .clamp,
     .ext .corr 2 2 5 1 2 5 15098 0 8003, .ext .det 2 2 5 1 2 10 14629 0 8254, .split 5,
     .ext .det 2 2 5 1 2 10 14629 0 8095, .split 4, .split 3, .ext .det 2 2 5 1 2 10 7314 7314 8313,
     .split 2, .ext .det 2 2 5 1 2 10 7314 7314 8613, .ext .det 2 2 5 1 2 10 14629 0 8533,
     .ext .det 2 2 5 1 2 10 14629 0 7744]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 2500250, 5000500, (-2163368), (-1116588)⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.splitAt 5 (-1638942), .ext .unit 1 1 5 1 3 5 15411 0 8622, .split 4, .split 3,
     .ext .corr 1 1 10 2 3 5 15076 0 9011, .split 3, .ext .corr 1 1 5 1 10 5 15695 0 9202,
     .ext .corr 1 1 5 1 10 10 15226 0 9437, .split 3, .ext .unit 1 1 5 1 3 13 16207 0 7900,
     .ext .unit 1 1 5 1 3 5 15411 0 8159]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 2500250, 3750374, (-1116588), (-593198)⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.split 3, .split 5, .ext .corr 1 1 5 2 3 5 15545 0 9011, .split 0,
     .ext .det 1 1 5 2 3 5 15545 0 8694, .ext .det 2 1 5 2 3 5 12910 0 9364, .split 5,
     .ext .corr 1 1 5 1 10 10 15226 0 9308, .split 0, .ext .det 1 1 5 1 3 10 14942 0 8962,
     .ext .det 2 1 5 1 3 10 14942 0 9695]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 2500250, 3750374, (-593198), (-69808)⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.split 3, .split 1, .split 0, .split 2, .schur true, .split 5, .clamp,
     .ext .det 1 1 5 2 3 5 12629 0 9036, .split 4, .int .det 1 1 5 2 3 5 12629 0 9235,
     .int .det 1 1 5 2 3 5 12629 0 8812, .split 4, .split 5, .ext .det 2 1 5 2 3 5 12910 0 9965,
     .split 4, .int .det 2 1 5 2 3 10 12676 0 10057, .int .det 2 1 5 2 3 5 12910 0 9867, .split 4,
     .split 2, .int .det 2 1 5 2 3 5 12910 0 9682, .int .det 2 1 5 2 3 5 6455 6455 9618,
     .int .det 2 1 5 2 3 5 12910 0 9408, .split 5, .split 2, .ext .det 1 2 5 2 3 5 12910 0 8639,
     .ext .det 1 2 5 2 3 5 12910 0 8579, .split 4, .split 3, .int .det 1 2 5 2 3 5 12910 0 8797,
     .split 2, .int .det 1 2 5 2 3 10 12676 0 8887, .int .det 1 2 5 2 3 5 12910 0 8842, .split 4,
     .int .det 1 2 5 2 3 5 12910 0 8494, .int .det 1 2 5 2 3 5 12910 0 8238, .split 1, .split 0,
     .split 2, .schur true, .split 5, .clamp, .ext .det 1 1 5 2 3 10 15076 0 9326, .split 4,
     .split 3, .int .det 1 1 5 2 3 10 15076 0 9426, .split 2, .int .det 1 1 13 2 3 10 12793 0 9665,
     .int .det 1 1 13 2 10 10 12935 0 9654, .split 5, .ext .det 1 1 13 2 3 10 15872 0 9094,
     .split 3, .split 0, .ext .det 1 1 13 2 3 10 7936 7936 8835,
     .int .det 1 1 13 2 3 10 12793 0 9161, .split 3, .int .det 1 1 13 2 3 10 12793 0 9152,
     .ext .det 1 1 13 1 3 10 15738 0 9287, .split 5, .split 0, .ext .det 2 1 5 1 3 10 14942 0 9903,
     .ext .det 2 1 5 1 3 10 14942 0 10331, .split 2, .split 4, .split 3,
     .int .det 2 1 5 2 3 10 12676 0 10210, .split 0, .int .det 2 1 5 1 3 10 7471 7471 10265,
     .int .det 2 1 5 1 3 10 12609 0 10717, .split 3, .int .det 2 1 5 1 3 10 7471 7471 9781,
     .split 0, .ext .det 2 1 13 1 3 10 15738 0 9832, .int .det 2 1 13 1 3 10 13007 0 10269,
     .split 4, .split 3, .int .det 2 1 5 2 3 10 12676 0 10177, .split 0,
     .int .det 2 1 13 2 10 10 13216 0 10247, .int .det 2 1 13 2 10 10 13216 0 10702, .split 3,
     .int .det 2 1 13 2 3 5 13309 0 9720, .split 2, .int .det 2 1 13 1 3 10 13007 0 10010,
     .int .det 2 1 13 1 3 10 13007 0 9985, .split 0, .split 5, .split 0,
     .ext .det 1 2 5 1 3 10 14942 0 8407, .ext .det 1 2 5 1 3 10 14942 0 8721, .split 2, .split 4,
     .split 3, .int .det 1 2 5 2 3 10 12676 0 8699, .split 0, .ext .det 1 2 5 1 3 10 14942 0 8738,
     .int .det 1 2 5 1 3 10 14942 0 9068, .split 3, .ext .det 1 2 5 1 3 10 14942 0 8263, .split 1,
     .ext .det 1 2 13 1 3 10 15738 0 8663, .int .det 1 2 13 1 3 10 13007 0 8237, .split 4, .split 3,
     .int .det 1 2 5 2 3 10 12676 0 8662, .split 2, .int .det 1 2 13 2 10 10 13216 0 8879,
     .int .det 1 2 13 2 10 10 13216 0 8865, .split 5, .ext .det 1 2 13 2 3 10 13074 0 8286,
     .split 3, .split 0, .int .det 1 2 13 2 3 10 13074 0 8051, .int .det 1 2 13 2 3 10 13074 0 8350,
     .split 3, .int .det 1 2 13 2 3 10 13074 0 8338, .int .det 1 2 13 1 3 10 13007 0 8459, .split 4,
     .split 5, .ext .det 2 2 5 2 3 10 12957 0 9486, .split 3, .split 2,
     .int .det 2 2 5 2 3 10 6479 6479 9390, .int .det 2 2 5 2 3 10 6479 6479 9353, .split 2,
     .int .det 2 2 5 1 3 10 12890 0 9638, .int .det 2 2 13 2 10 10 13498 0 9615, .split 5,
     .ext .det 2 2 5 1 3 10 12890 0 9005, .split 3, .split 2, .int .det 2 2 5 1 3 10 6445 6445 8930,
     .ext .det 2 2 13 2 3 5 13590 0 8862, .split 4, .int .det 2 2 13 1 3 10 13288 0 9272,
     .int .det 2 2 13 1 3 10 13288 0 8996]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 3750374, 5000500, (-1116588), (-69808)⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.split 3, .split 5, .split 5, .split 0, .ext .corr 1 1 5 1 3 5 15411 0 7609,
     .ext .corr 2 1 5 1 3 5 15411 0 8222, .split 0, .ext .corr 1 1 5 1 2 5 15098 0 7609,
     .ext .corr 2 1 5 1 2 5 15098 0 8222, .split 1, .split 5, .ext .det 1 1 5 1 2 5 15098 0 8327,
     .split 4, .split 0, .ext .det 1 1 5 2 2 5 15232 0 8329, .split 2,
     .ext .det 2 1 5 2 2 5 12754 0 9039, .ext .det 2 1 5 2 2 5 6377 6377 8931,
     .ext .det 1 1 13 1 2 5 15894 0 7976, .split 4, .split 5, .ext .det 1 2 5 2 2 5 12754 0 7792,
     .split 2, .ext .det 1 2 5 2 2 5 12754 0 7848, .ext .det 1 2 5 2 2 5 12754 0 7733, .split 5,
     .ext .det 1 2 5 1 2 5 12687 0 7059, .ext .det 1 2 13 1 2 5 13085 0 7059, .split 5, .split 4,
     .split 5, .ext .corr 1 1 13 1 3 5 16207 0 8498, .ext .det 1 1 13 1 3 5 12960 0 8498, .split 3,
     .ext .corr 1 1 13 1 3 5 16207 0 7692, .ext .corr 1 1 13 1 3 5 16207 0 7887, .split 1, .split 0,
     .clamp, .split 2, .schur true, .split 4, .split 3, .clamp, .ext .det 1 1 13 1 3 5 12960 0 8446,
     .ext .det 1 1 13 1 3 5 16207 0 8655, .ext .det 1 1 13 1 3 5 16207 0 7844, .split 5,
     .ext .det 2 1 13 1 3 5 16207 0 8974, .split 4, .split 5, .ext .det 2 1 13 1 3 5 13242 0 9307,
     .split 2, .split 3, .ext .det 2 1 13 1 3 10 6504 6504 9241,
     .ext .det 2 1 13 1 3 10 13007 0 9489, .split 3, .ext .det 2 1 13 1 3 5 6621 6621 9143,
     .split 0, .ext .det 2 1 13 1 3 10 13007 0 9200, .ext .det 2 1 13 1 3 10 6504 6504 9620,
     .split 2, .ext .det 2 1 13 1 2 5 13085 0 8671, .split 0, .ext .det 2 1 13 1 3 5 13242 0 8341,
     .ext .det 2 1 13 1 3 5 6621 6621 8722, .split 4, .split 5, .ext .det 1 2 13 1 3 5 13242 0 8046,
     .split 2, .split 3, .ext .det 1 2 13 1 3 5 13242 0 8008, .split 0,
     .ext .det 1 2 13 1 3 10 15738 0 7884, .ext .det 2 2 13 1 3 10 6644 6644 8563, .split 3,
     .ext .det 1 2 13 1 3 5 13242 0 7901, .split 1, .ext .det 1 2 6 1 3 5 13242 0 8340,
     .ext .det 1 2 6 1 3 5 13242 0 7865, .split 5, .ext .det 1 2 13 1 3 5 13242 0 7289, .split 5,
     .ext .det 1 2 13 1 3 5 13242 0 7289, .split 2, .split 0, .ext .det 1 2 13 1 2 5 7947 7947 7076,
     .ext .det 2 2 13 1 2 5 13366 0 7692, .split 4, .ext .det 1 2 13 1 3 5 6621 6621 7421,
     .ext .det 1 2 13 1 3 5 6621 6621 6976]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 95710000, 94280000, 94995000, 84998500, 86248624,
   0, 2500250, 2500250, 3750374, (-69808), 887568⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.clamp, .split 0, .schur false, .split 2, .schur false, .split 1, .schur false, .split 0,
     .schur false, .split 2, .schur false, .split 1, .schur false, .split 0, .schur false, .clamp,
     .split 2, .clamp, .empty, .split 3, .split 4, .clamp, .int .det 2 1 5 2 2 10 6260 6260 10022,
     .ext .det 2 1 5 2 2 10 6260 6260 9598, .clamp, .split 4, .clamp, .split 3,
     .int .det 2 1 5 2 3 10 6338 6338 10249, .clamp, .int .det 2 1 5 1 3 10 6304 6304 10529,
     .int .det 2 1 5 1 3 10 7471 7471 9936]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 84998500, 86248624,
   0, 2500250, 2500250, 3750374, (-69808), 887568⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.split 0, .clamp, .split 2, .schur false, .split 0, .schur false, .split 1, .schur false,
     .split 2, .schur false, .split 0, .schur false, .clamp, .split 1, .schur false, .split 2,
     .clamp, .empty, .split 3, .split 4, .clamp, .int .det 1 2 5 2 2 10 6260 6260 8488,
     .ext .det 1 2 5 2 2 10 6260 6260 8055, .clamp, .split 4, .clamp, .split 3,
     .int .det 1 2 5 2 3 10 6338 6338 8652, .clamp, .int .det 1 2 5 1 3 10 6304 6304 8852,
     .int .det 1 2 5 1 3 10 7471 7471 8296, .split 5, .split 3, .split 4, .split 5, .split 3,
     .int .det 2 2 10 2 2 10 7147 7147 9225, .split 2, .int .det 2 2 10 2 2 10 7147 7147 9312,
     .split 0, .int .det 2 2 5 2 2 10 7381 7381 9097, .int .det 2 2 5 2 2 10 6400 6400 9466,
     .ext .det 2 2 5 2 2 10 0 14763 9251, .split 5, .split 3, .int .det 2 2 5 2 2 10 6400 6400 8812,
     .int .det 2 2 5 1 2 10 7314 7314 8879, .ext .det 2 2 5 2 2 10 0 14763 8837, .split 4, .split 5,
     .split 3, .split 2, .int .det 2 2 5 1 2 3 7172 7172 9453, .split 3,
     .int .det 2 2 5 2 3 10 6479 6479 9379, .int .det 2 2 5 1 3 10 6445 6445 9473, .split 5,
     .split 4, .int .det 2 2 5 1 3 3 7329 7329 9759, .int .det 2 2 5 1 3 3 7329 7329 9569,
     .int .det 2 2 5 1 3 3 0 14657 9667, .split 3, .int .det 2 2 5 1 3 10 0 12890 9439,
     .ext .det 2 2 5 1 3 3 0 14657 9667, .split 5, .split 3, .split 3,
     .int .det 2 2 5 1 2 10 7314 7314 8975, .int .det 2 2 5 1 2 10 7314 7314 9063, .split 4,
     .split 2, .int .det 2 2 5 1 3 3 7329 7329 9370, .int .det 2 2 5 1 3 10 6445 6445 9335,
     .int .det 2 2 5 1 3 10 7471 7471 9109, .split 3, .ext .det 2 2 5 1 2 10 0 14629 9016,
     .ext .det 2 2 5 1 3 10 0 14942 9235, .split 2, .schur false, .split 0, .clamp,
     .ext .det 2 2 5 2 2 10 0 14763 8958, .split 1, .clamp, .ext .det 2 2 5 2 2 10 0 14763 9545,
     .split 5, .split 4, .ext .det 2 2 5 2 2 10 0 14763 9317, .ext .corr 2 2 5 2 2 10 0 14763 8870,
     .clamp, .ext .corr 2 2 5 2 2 10 0 14763 9107]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 1250124, 2500250, 3750374, (-69808), 979682⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 2, .schur false, .split 4, .split 3,
     .int .det 1 1 5 3 3 5 6393 6393 9209, .split 4, .split 0, .clamp,
     .ext .det 1 1 5 2 3 10 7538 7538 9212, .int .det 1 1 5 2 3 10 7538 7538 9536,
     .int .det 1 1 5 2 3 10 7538 7538 9183, .split 3, .int .det 1 1 5 2 2 5 7616 7616 8786,
     .split 4, .int .det 1 1 5 2 3 5 7772 7772 8970, .int .det 1 1 13 2 3 5 6514 6514 8730,
     .split 4, .split 5, .split 3, .split 2, .int .det 2 1 5 2 2 10 6260 6260 9956,
     .int .det 2 1 5 3 3 5 6533 6533 9909, .split 2, .split 0,
     .int .det 2 1 5 2 3 10 7538 7538 9844, .int .det 2 1 5 2 3 10 6338 6338 10245, .split 0,
     .int .det 2 1 5 2 3 10 6338 6338 9802, .int .det 2 1 5 2 3 10 6338 6338 10202, .split 2,
     .ext .det 2 1 5 2 2 10 0 14763 9987, .ext .det 2 1 5 2 3 10 0 12676 9942, .split 5, .split 3,
     .int .det 2 1 5 2 2 5 6377 6377 9503, .split 2, .int .det 2 1 5 2 2 10 7381 7381 9617,
     .int .det 2 1 5 2 3 5 6455 6455 9548, .int .det 2 1 5 2 2 5 0 15232 9533, .split 0, .split 4,
     .split 5, .split 2, .split 3, .int .det 1 2 5 2 2 10 7381 7381 8513, .split 4,
     .int .det 1 2 5 2 3 10 6338 6338 8665, .int .det 1 2 5 2 3 10 6338 6338 8477, .split 4,
     .int .det 1 2 5 2 3 10 6338 6338 8586, .int .det 1 2 5 2 3 5 6455 6455 8386, .split 2,
     .ext .det 1 2 5 2 2 10 0 14763 8536, .ext .det 1 2 5 2 3 10 0 12676 8489, .split 5, .split 2,
     .split 3, .int .det 1 2 5 2 2 5 6377 6377 8087, .int .det 1 2 5 2 2 10 7381 7381 8144,
     .split 4, .int .det 1 2 5 2 3 5 6455 6455 8159, .int .det 1 2 5 2 3 5 6455 6455 7901, .split 2,
     .ext .det 1 2 5 2 2 10 0 14763 8108, .ext .det 1 2 5 2 2 5 0 12754 8034, .split 4, .split 5,
     .split 3, .int .det 2 2 5 2 3 5 6596 6596 9137, .split 2,
     .int .det 2 2 5 2 3 10 6479 6479 9236, .int .det 2 2 5 2 3 10 6479 6479 9190,
     .int .det 2 2 5 2 3 10 0 12957 9166, .split 5, .split 4, .int .det 2 2 5 2 3 5 6596 6596 8828,
     .int .det 2 2 5 2 2 5 6518 6518 8566, .split 2, .ext .det 2 2 5 2 2 10 0 12801 8738,
     .ext .det 2 2 5 2 2 5 0 13035 8661, .split 5, .split 1, .ext .det 1 1 5 2 2 10 0 14763 9395,
     .split 4, .ext .det 1 2 5 2 3 10 0 12676 8822, .ext .det 1 2 5 2 2 10 0 14763 8370, .split 0,
     .ext .corr 1 1 5 2 2 10 0 14763 8694, .ext .corr 2 1 5 2 2 10 0 14763 9364]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 86248624, 87498750,
   1250124, 2500250, 2500250, 3750374, (-69808), 979682⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.clamp, .split 2, .schur false, .split 0, .clamp, .split 1, .schur false, .split 2,
     .schur false, .split 0, .schur false, .clamp, .split 1, .schur false, .split 2, .schur false,
     .split 4, .clamp, .split 3, .int .det 1 1 13 2 3 10 6396 6396 9052, .clamp,
     .int .det 1 1 13 2 10 10 6467 6467 9276, .split 3, .ext .det 1 1 13 2 3 5 6514 6514 8600,
     .clamp, .ext .det 1 1 13 2 3 10 7936 7936 8813, .split 1, .split 2, .schur false, .split 1,
     .schur false, .split 0, .schur false, .split 2, .schur false, .clamp, .split 4, .clamp,
     .split 3, .int .det 1 1 13 2 3 10 6396 6396 9769, .clamp,
     .int .det 1 1 13 2 10 10 6467 6467 10030, .split 3, .ext .det 1 1 13 2 3 5 6514 6514 9320,
     .clamp, .ext .det 1 1 13 2 3 10 7936 7936 9570, .split 5, .split 4, .split 3, .split 3,
     .int .det 1 1 5 2 3 10 6197 6197 9365, .int .det 1 1 13 2 3 10 6396 6396 9461, .split 4,
     .int .det 1 1 13 2 10 10 6467 6467 9747, .split 2, .clamp,
     .int .det 1 1 13 2 3 10 6396 6396 9553, .int .det 1 1 13 2 3 10 6396 6396 9539, .split 3,
     .split 3, .int .det 1 1 13 2 3 10 6396 6396 8922, .int .det 1 1 13 2 3 10 6396 6396 9013,
     .split 4, .int .det 1 1 13 2 3 10 7936 7936 9318, .int .det 1 1 13 1 3 10 7869 7869 9061,
     .split 2, .schur false, .clamp, .split 4, .clamp, .split 3,
     .ext .det 1 1 13 2 3 10 0 12793 9401, .clamp, .ext .det 1 1 13 2 3 10 0 12793 9644, .split 3,
     .ext .det 1 1 13 2 3 10 0 12793 8948, .clamp, .ext .det 1 1 13 2 3 10 0 12793 9180]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 86248624, 87498750,
   1250124, 2500250, 2500250, 3750374, (-69808), 979682⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.split 5, .split 4, .split 3, .split 5, .split 2, .split 4, .split 0,
     .int .det 2 1 5 2 3 10 6338 6338 10096, .int .det 2 1 5 2 3 10 6338 6338 10519,
     .int .det 2 1 5 2 3 10 6338 6338 10112, .split 4, .int .det 2 1 5 2 3 10 6338 6338 10274,
     .int .det 2 1 5 2 3 10 6338 6338 10073, .split 2, .ext .det 2 1 5 2 3 10 0 15076 10210,
     .int .det 2 1 13 2 3 10 0 13074 10177, .split 5, .split 2, .split 5, .split 4, .split 0,
     .int .det 2 1 5 2 3 10 6338 6338 10357, .int .det 2 1 5 2 3 10 6338 6338 10812,
     .int .det 2 1 5 1 3 10 7471 7471 10384, .int .det 2 1 5 2 3 10 0 15076 10484, .split 4,
     .split 3, .int .det 2 1 13 2 3 4 6537 6537 10482, .int .det 2 1 13 2 10 10 6608 6608 10661,
     .split 2, .int .det 2 1 13 2 3 4 6537 6537 10366, .int .det 2 1 13 2 3 10 6537 6537 10354,
     .split 2, .int .det 2 1 13 2 3 10 0 13074 10484, .split 0,
     .int .det 2 1 13 2 3 10 0 13074 10247, .int .det 2 1 13 2 3 10 0 13074 10702, .split 5,
     .split 3, .split 2, .split 3, .int .det 2 1 5 2 3 10 6338 6338 9732,
     .int .det 2 1 5 1 3 10 7471 7471 9837, .split 4, .int .det 2 1 13 2 3 10 6537 6537 9845,
     .int .det 2 1 13 2 3 10 6537 6537 9588, .split 2, .split 4, .split 0,
     .int .det 2 1 13 1 3 10 6504 6504 9950, .int .det 2 1 13 1 3 10 6504 6504 10392, .split 0,
     .int .det 2 1 13 1 3 10 6504 6504 9707, .int .det 2 1 13 1 3 10 6504 6504 10140, .split 4,
     .split 3, .int .det 2 1 13 2 3 10 6537 6537 10044, .int .det 2 1 13 2 3 10 6537 6537 10216,
     .split 3, .int .det 2 1 13 2 3 10 6537 6537 9782, .int .det 2 1 13 1 3 10 6504 6504 9949,
     .split 3, .split 2, .ext .det 2 1 13 2 3 10 0 13074 9781, .int .det 2 1 13 2 3 10 0 13074 9720,
     .split 5, .split 2, .ext .det 2 1 13 1 3 10 0 13007 10044,
     .ext .det 2 1 13 2 3 10 0 13074 9998, .ext .det 2 1 13 2 3 10 0 15872 10021, .split 2, .clamp,
     .split 3, .clamp, .ext .det 2 1 13 2 3 10 0 13074 10009, .clamp,
     .ext .det 2 1 13 2 3 10 0 15872 10277, .split 5, .split 4, .split 3,
     .ext .det 2 1 13 2 3 10 0 13074 10177, .ext .det 2 1 13 2 3 10 0 15872 10467, .split 3,
     .ext .det 2 1 13 2 3 10 0 13074 9720, .split 0, .ext .corr 2 1 13 2 3 10 0 15872 9785,
     .ext .corr 2 1 13 2 3 10 0 13074 10224, .split 4, .ext .corr 2 1 13 2 3 10 0 15872 10307,
     .ext .corr 2 1 13 2 3 10 0 15872 9845]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 86248624, 87498750,
   1250124, 2500250, 2500250, 3750374, (-69808), 454936⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.split 0, .split 4, .split 3, .split 5, .split 2, .split 4, .split 0,
     .int .det 1 2 5 2 3 10 7538 7538 8640, .int .det 1 2 5 2 3 10 6338 6338 8952,
     .int .det 1 2 5 2 3 10 7538 7538 8601, .split 4, .int .det 1 2 5 2 3 10 6338 6338 8760,
     .int .det 1 2 5 2 3 10 6338 6338 8556, .split 2, .ext .det 1 2 5 2 3 10 0 15076 8699,
     .int .det 1 2 13 2 3 10 0 13074 8662, .split 5, .split 2, .split 5, .split 4,
     .int .det 1 2 5 2 3 10 7538 7538 8993, .int .det 1 2 5 1 3 10 7471 7471 8797,
     .int .det 1 2 5 2 3 10 0 15076 8898, .split 4, .split 3, .int .det 1 2 13 2 3 4 6537 6537 8911,
     .int .det 1 2 13 2 10 10 6608 6608 9040, .split 3, .int .det 1 2 13 2 3 10 6537 6537 8704,
     .int .det 1 2 13 2 3 4 6537 6537 8830, .split 2, .int .det 1 2 13 2 3 10 0 15872 8898,
     .split 1, .int .det 1 2 13 2 3 10 0 13074 9075, .int .det 1 2 13 2 3 10 0 13074 8664, .split 5,
     .split 2, .split 3, .split 4, .int .det 1 2 5 2 3 10 6338 6338 8383,
     .int .det 1 2 5 1 3 10 6304 6304 8137, .split 4, .split 1,
     .int .det 1 2 13 1 3 10 6504 6504 8782, .int .det 1 2 13 1 3 10 6504 6504 8362, .split 1,
     .int .det 1 2 13 1 3 10 6504 6504 8536, .int .det 1 2 13 1 3 10 6504 6504 8104, .split 3,
     .split 4, .split 0, .int .det 1 2 13 2 3 10 6537 6537 8177,
     .int .det 1 2 13 2 3 10 6537 6537 8479, .split 0, .int .det 1 2 13 2 3 10 6537 6537 7917,
     .int .det 1 2 13 2 3 10 6537 6537 8212, .split 4, .split 3,
     .int .det 1 2 13 2 3 10 6537 6537 8468, .int .det 1 2 13 2 3 10 6537 6537 8590, .split 3,
     .int .det 1 2 13 2 3 10 6537 6537 8200, .split 0, .int .det 1 2 13 1 3 10 6504 6504 8162,
     .int .det 1 2 13 1 3 10 6504 6504 8484, .split 3, .split 4,
     .int .det 1 2 13 2 3 10 0 13074 8354, .int .det 1 2 13 2 3 10 0 13074 8100, .split 5, .split 4,
     .int .det 1 2 13 2 3 10 0 13074 8551, .ext .det 1 2 13 1 3 10 0 15738 8291,
     .ext .det 1 2 13 2 3 10 0 15872 8425, .split 4, .split 3, .split 5, .split 2, .split 3,
     .int .det 2 2 5 2 3 10 6479 6479 9344, .int .det 2 2 5 2 3 10 6479 6479 9443, .split 4,
     .int .det 2 2 5 2 3 10 6479 6479 9457, .int .det 2 2 5 2 3 10 6479 6479 9242, .split 2,
     .int .det 2 2 5 2 3 10 0 12957 9390, .int .det 2 2 13 2 3 10 0 13355 9353, .split 5, .split 2,
     .split 5, .split 3, .int .det 2 2 5 2 3 10 6479 6479 9566,
     .int .det 2 2 5 1 3 10 6445 6445 9716, .int .det 2 2 5 2 3 10 0 12957 9638, .split 2, .split 3,
     .int .det 2 2 13 2 3 4 6678 6678 9546, .int .det 2 2 13 2 3 10 6678 6678 9703,
     .ext .det 2 2 13 2 10 10 0 0 9608, .split 2, .int .det 2 2 13 2 3 10 0 13355 9638, .split 3,
     .int .det 2 2 13 2 3 10 0 13355 9539, .int .det 2 2 13 2 3 10 0 13355 9698, .split 5, .split 3,
     .split 2, .split 4, .int .det 2 2 5 2 3 10 6479 6479 9056,
     .int .det 2 2 5 1 3 10 6445 6445 8796, .split 4, .int .det 2 2 13 2 3 10 6678 6678 8997,
     .int .det 2 2 13 2 3 10 6678 6678 8719, .split 2, .split 4, .split 0,
     .int .det 2 2 13 1 3 10 6644 6644 9098, .int .det 2 2 13 1 3 10 6644 6644 9503, .split 0,
     .int .det 2 2 13 1 3 10 6644 6644 8835, .int .det 2 2 13 1 3 10 6644 6644 9231, .split 1,
     .split 2, .split 3, .int .det 2 2 13 2 3 10 6678 6678 9280,
     .int .det 2 2 13 1 3 10 6644 6644 9434, .ext .det 2 2 13 2 3 10 0 0 9325,
     .ext .det 2 2 13 2 3 10 0 0 8875, .split 3, .split 4, .int .det 2 2 13 2 3 10 0 13355 9027,
     .int .det 2 2 13 2 3 10 0 13355 8759, .split 2, .split 4, .ext .det 2 2 13 1 3 10 0 13288 9294,
     .ext .det 2 2 13 1 3 10 0 13288 9027, .split 5, .split 0, .ext .det 2 2 13 2 3 10 0 13355 8915,
     .ext .det 2 2 13 2 3 10 0 0 9317, .ext .det 2 2 13 2 3 10 0 13355 9110]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 86248624, 87498750,
   1250124, 2500250, 2500250, 3750374, 454936, 979682⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 0, .split 2, .clamp, .split 4, .clamp, .ext .det 1 2 13 2 3 10 0 13074 8789, .clamp,
     .ext .corr 1 2 13 2 3 10 0 15872 8348, .split 5, .split 4, .split 5,
     .ext .det 1 2 13 2 3 10 0 13074 8756, .ext .det 1 2 13 2 3 10 0 13074 8756, .split 3,
     .ext .det 1 2 13 2 3 10 0 13074 8197, .split 0, .ext .corr 1 2 13 2 3 10 0 15872 8241,
     .ext .corr 1 2 13 2 3 10 0 15872 8559, .split 4, .ext .corr 1 2 13 2 3 10 0 15872 8756,
     .ext .corr 1 2 13 2 3 10 0 15872 8286, .split 4, .split 5, .split 3,
     .ext .det 2 2 13 2 3 10 0 13355 9372, .split 5, .ext .det 2 2 13 2 3 10 0 13355 9627,
     .ext .corr 2 2 13 2 3 10 0 13355 9627, .split 3, .ext .corr 2 2 13 2 3 10 0 13355 9372,
     .ext .corr 2 2 13 2 3 10 0 15872 9627, .split 5, .split 3, .split 2,
     .ext .corr 2 2 13 2 3 10 0 13355 8930, .ext .corr 2 2 13 2 3 10 0 13355 8862, .split 5,
     .split 2, .ext .corr 2 2 13 1 3 10 0 13288 9165, .ext .corr 2 2 13 2 3 10 0 13355 9110,
     .ext .corr 2 2 13 2 3 10 0 13355 9138, .split 3, .ext .corr 2 2 13 2 3 10 0 13355 8897,
     .split 2, .ext .corr 2 2 13 2 3 10 0 13355 9165, .ext .corr 2 2 13 2 3 10 0 15872 9110]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 3750374, 5000500, (-69808), 979682⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 0, .clamp, .split 1, .schur false, .split 2, .schur false, .split 0, .schur false,
     .clamp, .split 3, .ext .det 1 2 5 1 2 5 7549 7549 7494, .clamp, .split 4, .split 1,
     .schur false, .clamp, .ext .det 1 2 13 1 2 10 7712 7712 7800,
     .ext .det 1 2 13 1 2 10 7712 7712 7357, .split 1, .clamp, .split 2, .schur false, .split 1,
     .schur false, .clamp, .split 3, .ext .det 2 1 5 1 2 5 7549 7549 8627, .clamp, .split 4, .clamp,
     .split 3, .ext .det 2 1 5 1 2 10 7314 7314 9113, .clamp,
     .ext .det 2 1 13 1 2 10 7712 7712 9343, .ext .det 2 1 13 1 2 10 7712 7712 8566, .split 3,
     .splitAt 5 415710, .split 5, .split 4, .ext .det 2 2 5 1 2 10 7314 7314 8313,
     .ext .det 2 2 5 1 1 5 7482 7482 7656, .ext .det 2 2 5 1 2 10 0 14629 8003, .clamp, .split 4,
     .clamp, .ext .corr 2 2 5 2 1 10 0 14629 8313, .ext .corr 2 2 5 1 1 10 0 14495 7656, .clamp,
     .split 5, .split 4, .split 5, .split 3, .split 2, .ext .det 2 2 5 1 2 10 7314 7314 8522,
     .int .det 2 2 5 1 2 10 7314 7314 8438, .split 4, .int .det 2 2 5 1 2 10 7314 7314 8836,
     .split 2, .clamp, .empty, .ext .det 2 2 13 1 2 10 7712 7712 8486, .split 4,
     .ext .det 2 2 5 1 2 10 0 14629 8721, .ext .det 2 2 13 1 2 10 0 15425 8419, .split 5, .split 3,
     .ext .det 2 2 13 1 2 10 7712 7712 7812, .clamp, .ext .det 2 2 13 1 2 10 0 15425 8001, .split 3,
     .ext .det 2 2 13 1 2 10 0 15425 7812, .ext .corr 2 2 13 1 2 10 0 15425 8001, .split 2,
     .schur false, .split 0, .clamp, .ext .corr 2 2 13 1 2 10 0 15425 8029, .split 1, .clamp,
     .ext .corr 2 2 13 1 2 10 0 15425 8633, .clamp, .split 4, .clamp, .split 3,
     .ext .corr 2 2 13 1 2 10 0 15425 8379, .clamp, .ext .corr 2 2 13 1 2 10 0 15425 8596, .split 3,
     .ext .corr 2 2 13 1 2 10 0 15425 7657, .ext .unit 2 2 13 1 2 10 0 15425 7855]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 1250124, 3750374, 5000500, (-69808), 979682⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 2, .schur false, .split 4, .split 5, .split 2,
     .ext .det 1 1 5 2 2 5 7616 7616 8302, .ext .det 1 1 13 2 2 5 6435 6435 8246,
     .ext .det 1 1 13 2 2 5 0 12871 8275, .split 4, .ext .det 1 1 13 2 2 5 8014 8014 7784,
     .ext .det 1 1 13 2 2 5 6435 6435 7406, .split 4, .split 5, .split 4,
     .int .det 2 1 5 2 2 5 6377 6377 9135, .int .det 2 1 5 2 2 5 6377 6377 8830,
     .ext .det 2 1 13 2 2 5 0 13152 8987, .split 5, .split 2, .ext .det 2 1 13 1 2 5 6542 6542 8380,
     .ext .det 2 1 13 2 2 5 6576 6576 8224, .ext .det 2 1 13 2 2 5 0 13152 8305, .split 4, .split 0,
     .split 5, .split 4, .split 2, .ext .det 1 2 5 2 2 5 7616 7616 7711,
     .ext .det 1 2 5 2 2 5 6377 6377 7609, .ext .det 1 2 5 2 2 5 7616 7616 7345, .split 2,
     .ext .det 1 2 5 2 2 5 0 12754 7563, .ext .det 1 2 13 2 2 5 0 13152 7450, .split 5, .split 2,
     .int .det 2 2 5 2 2 5 6518 6518 8164, .ext .det 2 2 13 2 2 5 6717 6717 8048,
     .ext .det 2 2 13 2 2 5 0 13433 8108, .split 0, .split 5, .split 2,
     .ext .det 1 2 13 1 2 5 6542 6542 6872, .ext .det 1 2 13 2 2 5 6576 6576 6705,
     .ext .det 1 2 13 2 2 5 0 16028 6792, .split 5, .split 2, .ext .det 2 2 13 1 2 5 6683 6683 7439,
     .ext .det 2 2 13 2 2 5 0 0 7267, .split 2, .ext .det 2 2 13 2 2 5 0 13433 7439,
     .ext .det 2 2 13 2 2 5 0 13433 7267, .split 1, .split 0, .clamp,
     .ext .det 1 1 13 2 2 5 0 12871 8022, .split 5, .split 4, .ext .det 2 1 13 2 2 5 0 13152 8987,
     .ext .corr 2 1 13 2 2 5 0 13152 8305, .ext .corr 2 1 13 2 2 5 0 16028 8665, .split 0, .split 2,
     .clamp, .ext .corr 1 2 13 2 2 5 0 16028 7238, .split 4, .split 4,
     .ext .corr 1 2 13 2 2 5 0 13152 7609, .ext .corr 1 2 13 2 2 5 0 13152 7281, .split 4,
     .ext .corr 1 2 13 2 2 5 0 16028 6909, .ext .corr 1 2 13 2 2 5 0 16028 6488, .split 4, .split 5,
     .ext .corr 2 2 13 2 2 5 0 13433 8108, .ext .corr 2 2 13 2 2 5 0 13433 8108, .split 5,
     .ext .corr 2 2 13 2 2 5 0 16028 7356, .ext .corr 2 2 13 2 2 5 0 16028 7356]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨94280000, 94995000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 3750374, 5000500, (-69808), 979682⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.split 1, .clamp, .split 2, .schur false, .split 4, .splitAt 5 201610, .split 3, .split 4,
     .int .det 1 1 13 2 3 5 6514 6514 8595, .ext .det 1 1 13 1 3 5 6480 6480 8288, .split 0, .clamp,
     .ext .det 1 1 13 1 3 10 7869 7869 8493, .split 4, .split 1, .clamp,
     .ext .det 1 1 13 1 3 10 7869 7869 9187, .ext .det 1 1 13 1 3 10 7869 7869 8771,
     .ext .det 1 1 13 1 3 10 7869 7869 8663, .clamp, .split 3, .ext .det 1 1 13 2 3 5 0 16341 8446,
     .clamp, .ext .det 1 1 13 1 3 10 0 15738 8655, .split 0, .clamp,
     .ext .det 1 1 13 1 3 5 8104 8104 7695, .split 1, .clamp, .ext .det 1 1 13 1 3 5 8104 8104 8220,
     .split 5, .split 3, .ext .det 1 1 13 1 2 5 6402 6402 7688, .split 3,
     .ext .det 1 1 13 1 3 5 6480 6480 7827, .ext .det 1 1 13 1 3 5 8104 8104 7946, .clamp, .split 3,
     .ext .det 1 1 13 1 2 5 0 12804 7688, .clamp, .ext .corr 1 1 13 1 3 5 0 16207 7884, .split 5,
     .split 4, .split 5, .split 2, .split 3, .split 4, .int .det 1 2 13 1 3 10 6504 6504 7859,
     .ext .det 1 2 13 1 2 10 7712 7712 7547, .split 5, .split 3,
     .ext .det 1 2 13 1 3 10 7869 7869 7833, .ext .det 1 2 13 1 3 10 7869 7869 7940,
     .ext .det 1 2 13 1 3 10 0 15738 7884, .split 3, .split 4, .split 0,
     .int .det 1 2 13 2 3 5 6654 6654 7623, .ext .det 1 2 13 2 3 5 6654 6654 7912,
     .ext .det 1 2 13 1 3 5 6621 6621 7428, .split 4, .split 5, .split 0,
     .ext .det 1 2 13 1 3 10 6504 6504 7803, .ext .det 1 2 13 1 3 10 6504 6504 8110,
     .ext .det 1 2 13 1 3 10 0 13007 7952, .split 5, .ext .det 1 2 13 1 3 10 6504 6504 7609,
     .ext .det 1 2 13 1 3 10 0 13007 7609, .split 3, .split 4, .ext .det 1 2 13 2 3 10 0 15872 7813,
     .ext .det 1 2 13 1 2 10 0 15425 7490, .split 5, .split 3, .ext .det 1 2 13 1 3 10 0 15738 7785,
     .ext .det 1 2 13 1 3 10 0 15738 7894, .ext .corr 1 2 13 1 3 10 0 15738 7837, .split 5,
     .split 3, .split 4, .split 2, .ext .det 1 2 13 1 2 5 6542 6542 7196,
     .ext .det 1 2 13 1 3 5 6621 6621 7049, .ext .det 1 2 13 1 2 5 7947 7947 6713, .split 4,
     .split 5, .ext .det 1 2 13 1 3 10 7869 7869 7293, .ext .det 1 2 13 1 3 10 0 15738 7293,
     .split 5, .ext .det 1 2 13 1 3 5 8104 8104 6871, .ext .corr 1 2 13 1 3 5 0 16207 6871,
     .split 3, .split 4, .ext .det 1 2 13 1 2 5 0 15894 7125, .ext .corr 1 2 13 1 2 5 0 15894 6713,
     .split 4, .ext .corr 1 2 13 1 3 10 0 15738 7293, .split 2,
     .ext .corr 1 2 13 1 2 10 0 15425 6955, .ext .corr 1 2 13 1 3 5 0 16207 6780, .split 4,
     .split 2, .clamp, .ext .corr 1 2 13 1 2 10 0 15425 7787, .split 5, .split 3,
     .ext .corr 1 2 13 2 3 10 0 15872 7601, .ext .corr 1 2 13 1 3 10 0 15738 7786, .split 0, .clamp,
     .ext .corr 1 2 13 2 3 10 0 15872 7541, .ext .corr 1 2 13 2 3 10 0 15872 7834, .split 2, .clamp,
     .ext .corr 1 2 13 1 2 10 0 15425 7076, .split 5, .split 3,
     .ext .corr 1 2 13 1 2 5 0 15894 6841, .split 4, .ext .corr 1 2 13 1 3 10 0 15738 7221,
     .ext .unit 1 2 13 1 2 10 0 15425 6780, .ext .unit 1 2 13 1 2 10 0 15425 6916]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 3750374, 5000500, (-69808), 454936⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.split 1, .split 4, .split 5, .split 2, .split 3, .split 4,
     .int .det 2 1 13 1 3 10 6504 6504 9387, .ext .det 2 1 13 1 2 10 6425 6425 9086, .split 5,
     .split 4, .int .det 2 1 13 1 3 10 6504 6504 9639, .ext .det 2 1 13 1 3 10 6504 6504 9330,
     .ext .det 2 1 13 1 3 10 0 15738 9489, .split 3, .split 4,
     .int .det 2 1 13 2 3 5 6654 6654 9300, .ext .det 2 1 13 1 3 5 6621 6621 8977, .split 4,
     .split 3, .int .det 2 1 13 1 3 10 6504 6504 9488, .split 0,
     .ext .det 2 1 13 1 3 10 6504 6504 9438, .ext .det 2 1 13 1 3 10 6504 6504 9874, .split 2,
     .ext .det 2 1 13 1 3 10 6504 6504 9258, .ext .det 2 1 13 1 3 5 6621 6621 9206, .split 3,
     .split 2, .ext .det 2 1 13 1 2 10 0 15425 9241, .ext .det 2 1 13 2 3 5 0 13309 9143, .split 5,
     .split 1, .ext .det 2 1 13 1 3 10 0 15738 9667, .ext .det 2 1 13 1 3 10 0 15738 9223,
     .ext .det 2 1 13 1 3 10 0 15738 9448, .split 5, .split 3, .split 2,
     .ext .det 2 1 13 1 2 5 7947 7947 8568, .split 0, .ext .det 2 1 13 1 2 5 6542 6542 8240,
     .ext .det 2 1 13 1 2 5 6542 6542 8608, .split 2, .split 4,
     .ext .det 2 1 13 1 3 10 7869 7869 8985, .ext .det 2 1 13 1 2 10 7712 7712 8600, .split 4,
     .split 0, .ext .det 2 1 13 1 3 5 6621 6621 8665, .ext .det 2 1 13 1 3 5 6621 6621 9069,
     .split 0, .ext .det 2 1 13 1 3 5 6621 6621 8255, .ext .det 2 1 13 1 3 5 6621 6621 8646,
     .split 3, .split 4, .ext .det 2 1 13 1 2 5 0 15894 8685, .ext .det 2 1 13 1 2 5 0 15894 8296,
     .split 4, .ext .corr 2 1 13 1 3 10 0 15738 8925, .ext .corr 2 1 13 1 2 10 0 15425 8525,
     .split 4, .split 5, .split 3, .split 2, .split 4, .ext .det 2 2 13 1 3 10 6644 6644 8503,
     .ext .det 2 2 13 1 2 10 6566 6566 8174, .split 4, .ext .det 2 2 13 2 3 5 6795 6795 8406,
     .ext .det 2 2 13 1 3 5 6761 6761 8053, .split 2, .split 4, .split 0,
     .int .det 2 2 13 1 3 10 6644 6644 8539, .int .det 2 2 13 1 3 10 6644 6644 8926, .split 1,
     .ext .det 2 2 13 1 3 10 6644 6644 8634, .ext .det 2 2 13 1 3 10 6644 6644 8137, .split 1,
     .split 2, .split 4, .ext .det 2 2 13 1 3 10 6644 6644 8902,
     .ext .det 2 2 13 1 3 10 6644 6644 8555, .ext .det 2 2 13 1 3 10 0 0 8683,
     .ext .det 2 2 13 1 3 10 0 0 8214, .split 3, .split 5, .split 2,
     .ext .det 2 2 13 1 2 10 0 13132 8343, .ext .det 2 2 13 2 3 5 0 13590 8235,
     .ext .det 2 2 13 2 2 10 0 13199 8291, .split 2, .split 5, .ext .det 2 2 13 1 3 10 0 13288 8563,
     .ext .corr 2 2 13 1 3 10 0 13288 8563, .split 1, .split 4,
     .ext .det 2 2 13 1 3 10 0 13288 8881, .ext .corr 2 2 13 1 3 10 0 13288 8526, .split 0,
     .ext .corr 2 2 13 1 3 10 0 0 8034, .ext .corr 2 2 13 1 3 10 0 0 8405, .split 2, .split 5,
     .split 3, .split 0, .ext .det 2 2 13 1 2 5 6683 6683 7440,
     .ext .det 2 2 13 1 2 5 6683 6683 7773, .split 4, .split 0,
     .ext .det 2 2 13 1 3 10 6644 6644 7833, .ext .det 2 2 13 1 3 10 6644 6644 8197, .split 0,
     .ext .det 2 2 13 1 2 10 6566 6566 7411, .ext .det 2 2 13 1 2 10 6566 6566 7762, .split 3,
     .split 0, .ext .corr 2 2 13 1 2 5 0 13366 7440, .ext .corr 2 2 13 1 2 5 0 13366 7773, .split 3,
     .ext .corr 2 2 13 1 2 10 0 15425 7744, .ext .corr 2 2 13 1 2 10 0 15425 7866, .split 1,
     .split 0, .split 5, .split 3, .ext .det 2 2 13 1 2 5 6683 6683 7528, .split 2,
     .ext .det 2 2 13 1 3 5 6761 6761 7772, .ext .det 2 2 13 1 3 5 0 0 7689, .split 3,
     .ext .corr 2 2 13 1 2 5 0 13366 7528, .split 2, .ext .corr 2 2 13 1 3 10 0 13288 7772,
     .ext .corr 2 2 13 1 3 5 0 13523 7689, .split 3, .ext .corr 2 2 13 1 2 5 0 0 7869,
     .ext .corr 2 2 13 1 3 5 0 0 8098, .split 4, .ext .corr 2 2 13 1 3 5 0 0 7487,
     .ext .corr 2 2 13 1 2 5 0 0 7015]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 3750374, 5000500, 454936, 979682⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.split 4, .split 1, .split 5, .split 3, .ext .corr 2 1 13 2 2 10 0 15559 9193, .split 2,
     .clamp, .ext .corr 2 1 13 1 3 10 0 15738 9489, .ext .corr 2 1 13 1 3 10 0 15738 9403,
     .ext .corr 2 1 13 2 2 10 0 15559 9307, .split 5, .split 3, .split 3,
     .ext .corr 2 2 13 2 2 10 0 13199 8248, .ext .corr 2 2 6 2 2 10 0 15559 8338, .split 4,
     .split 2, .ext .corr 2 2 6 1 3 10 0 13288 8727, .ext .corr 2 2 13 2 3 10 0 13355 8641,
     .ext .corr 2 2 13 1 3 10 0 15738 8335, .split 3, .ext .corr 2 2 13 2 2 10 0 15559 8291,
     .ext .unit 2 2 13 1 3 10 0 15738 8515, .split 5, .split 1, .split 3,
     .ext .corr 2 1 13 1 2 5 0 15894 8496, .ext .corr 2 1 13 1 2 10 0 15425 8731, .split 3,
     .split 4, .ext .corr 2 2 13 1 2 10 0 15425 7732, .ext .corr 2 2 13 1 2 5 0 15894 7298,
     .split 4, .ext .corr 2 2 13 1 2 10 0 15425 7941, .ext .unit 2 2 13 1 2 10 0 15425 7496,
     .ext .unit 2 1 13 1 2 10 0 15425 8122]
    (by decide +kernel)

private def leafBox_59 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, 979682, 2029174⟩

private theorem leafCert_59 : Certified leafBox_59 :=
  .of_steps []
    [.split 2, .schur false, .split 5, .split 4, .split 5, .split 3,
     .ext .corr 1 1 5 3 2 10 0 15076 9011, .split 4, .split 3,
     .ext .corr 1 1 13 2 3 10 0 15872 9411, .ext .corr 1 1 13 2 3 3 0 15587 9650, .split 0,
     .ext .corr 1 1 13 2 3 10 0 15872 8730, .ext .unit 2 1 13 2 3 10 0 15872 9449,
     .ext .unit 1 1 13 2 2 10 0 15559 9119, .split 3, .ext .unit 1 1 13 2 2 5 0 16028 7900,
     .ext .unit 1 1 13 2 2 10 0 15559 8159, .ext .unit 1 1 13 2 2 10 0 15559 8622]
    (by decide +kernel)

private def leafBox_60 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 87498750, 88748874,
   2500250, 5000500, 2500250, 5000500, (-2830936), (-475482)⟩

private theorem leafCert_60 : Certified leafBox_60 :=
  .of_steps []
    [.split 3, .split 0, .split 1, .split 5, .split 4, .ext .unit 2 1 13 1 5 5 13618 0 12263,
     .ext .unit 2 1 13 1 10 5 13384 0 10693, .split 4, .split 2, .split 5, .split 5,
     .ext .unit 2 1 13 1 5 5 13618 0 12240, .ext .corr 2 1 13 1 10 10 13149 0 12240, .split 0,
     .ext .det 0 1 13 1 10 10 0 0 11879, .ext .det 2 1 13 1 10 10 0 0 12635, .split 3,
     .ext .corr 2 1 13 1 10 5 0 0 11852, .clamp, .ext .corr 2 1 13 1 5 5 0 0 12478, .split 2,
     .split 5, .split 4, .ext .unit 2 1 13 1 10 5 13384 0 11179, .clamp,
     .ext .corr 2 1 13 1 10 5 0 0 10238, .ext .det 2 1 13 1 10 5 0 0 10736, .split 4,
     .ext .unit 2 1 13 1 10 5 0 0 11134, .ext .unit 2 1 14 1 10 5 0 0 10099, .split 4,
     .ext .unit 2 2 13 1 5 5 0 0 11181, .ext .unit 2 2 13 1 10 5 0 0 9476, .split 4,
     .ext .unit 3 1 13 1 5 5 0 0 13527, .ext .unit 3 1 13 1 10 5 0 0 11695, .clamp, .split 0,
     .split 2, .split 4, .clamp, .ext .det 2 1 14 1 10 10 0 0 12232, .clamp, .empty,
     .ext .unit 2 1 14 1 5 5 0 0 12697, .ext .unit 3 1 14 1 10 10 0 0 16009]
    (by decide +kernel)

private def leafBox_61 : BoxI :=
  ⟨95710000, 96425000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 2500250, 5000500, (-475482), 1879234⟩

private theorem leafCert_61 : Certified leafBox_61 :=
  .of_steps []
    [.split 1, .split 4, .split 2, .clamp, .split 0, .split 5, .splitAt 5 78244,
     .ext .det 0 1 13 1 10 10 0 0 11879, .split 4, .clamp, .ext .corr 0 1 13 2 10 10 0 0 11771,
     .split 1, .split 3, .ext .corr 0 1 13 2 10 10 0 0 11456, .split 3,
     .ext .corr 0 1 14 1 10 10 0 0 12041, .clamp, .ext .corr 0 1 14 1 10 10 0 0 12371,
     .ext .corr 0 1 13 2 10 10 0 0 11316, .split 5, .split 3, .split 1, .split 5, .split 4,
     .ext .corr 0 1 13 2 10 10 0 13254 12005, .split 2, .ext .corr 0 1 13 2 3 10 0 13112 11459,
     .ext .corr 0 1 14 2 3 10 0 0 11453, .split 4, .ext .corr 0 1 13 2 10 10 0 13254 12005,
     .ext .unit 0 1 14 2 3 10 0 13859 11456, .split 4, .ext .unit 0 1 13 2 10 10 0 0 11532,
     .ext .unit 0 1 14 2 3 10 0 0 10966, .clamp, .split 2, .ext .unit 0 1 14 2 10 10 0 14001 12002,
     .ext .unit 0 1 14 2 10 10 0 0 12027, .ext .unit 0 1 14 2 3 3 0 13717 11879, .split 3, .split 4,
     .ext .unit 2 1 13 2 10 10 0 0 12471, .ext .unit 2 1 13 2 10 10 0 0 11888, .clamp,
     .ext .unit 2 1 14 1 10 10 0 0 12844, .split 4, .clamp, .ext .unit 2 1 13 2 10 10 0 0 12141,
     .split 3, .ext .unit 2 1 14 2 10 10 0 0 11524, .ext .unit 2 1 14 2 10 10 0 0 12478, .split 2,
     .split 0, .split 4, .split 1, .split 3, .splitAt 5 488946, .ext .corr 0 1 13 1 3 10 0 0 10760,
     .split 2, .clamp, .split 4, .split 5, .split 3, .ext .corr 0 1 14 2 3 10 0 0 10813,
     .ext .corr 0 1 14 1 3 10 0 0 11127, .ext .unit 0 1 14 2 3 10 0 13859 10962,
     .ext .unit 0 1 14 1 3 10 0 13792 10581, .ext .unit 0 1 14 2 3 10 0 0 10743, .split 2,
     .splitAt 5 379806, .ext .corr 0 1 14 1 10 10 0 0 11536, .split 3,
     .ext .unit 0 1 14 1 3 10 0 0 11316, .ext .unit 0 1 14 1 3 10 0 0 11780,
     .ext .unit 0 1 14 1 10 10 0 0 11533, .split 5, .ext .unit 0 1 14 1 10 10 0 0 10572,
     .ext .unit 0 1 14 2 3 10 0 0 10572, .split 2, .split 3, .splitAt 5 383850,
     .ext .corr 0 1 14 1 3 5 0 0 9651, .ext .unit 0 1 14 1 3 10 0 0 9651,
     .ext .unit 0 1 14 1 3 10 0 0 10326, .ext .unit 0 1 14 1 3 10 0 0 9889, .split 4,
     .ext .unit 2 1 14 1 3 10 0 0 11547, .ext .unit 2 1 14 1 3 10 0 0 10582, .split 4,
     .ext .unit 2 1 14 2 10 10 0 0 11134, .ext .unit 2 1 14 1 3 5 0 0 10099, .split 4, .split 2,
     .ext .unit 2 2 13 2 10 10 0 0 11169, .ext .unit 2 2 14 2 10 10 0 0 11194,
     .ext .unit 2 2 14 1 3 10 0 0 9476]
    (by decide +kernel)

private def leafBox_62 : BoxI :=
  ⟨96425000, 97140000, 94280000, 95710000, 87498750, 88748874,
   2500250, 3750374, 2500250, 5000500, (-475482), 1879234⟩

private theorem leafCert_62 : Certified leafBox_62 :=
  .of_steps []
    [.split 4, .split 1, .ext .unit 3 1 14 2 10 10 0 0 14144, .ext .unit 3 2 14 2 10 10 0 0 12887,
     .ext .unit 3 1 14 1 3 10 0 0 11695]
    (by decide +kernel)

private def leafBox_63 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 87498750, 88748874,
   3750374, 5000500, 2500250, 5000500, (-475482), 1879842⟩

private theorem leafCert_63 : Certified leafBox_63 :=
  .of_steps []
    [.clamp, .split 0, .split 1, .split 3, .split 2, .split 4, .split 2,
     .ext .unit 2 1 14 1 10 10 0 0 12880, .ext .unit 2 1 14 1 10 10 0 0 12944,
     .ext .unit 2 1 14 1 10 10 0 0 11824, .ext .unit 2 1 14 1 10 10 0 0 12484, .clamp,
     .ext .unit 2 1 16 1 10 10 0 0 14008, .ext .unit 2 2 14 1 10 10 0 0 11785,
     .ext .unit 3 1 14 1 10 10 0 0 16009]
    (by decide +kernel)

private def leafBox_64 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 88748874, 89999000,
   2500250, 5000500, 2500250, 5000500, (-2830936), 1921238⟩

private theorem leafCert_64 : Certified leafBox_64 :=
  .of_steps []
    [.split 4, .clamp, .split 2, .ext .unit 3 1 13 2 5 5 0 0 12639,
     .ext .unit 3 1 14 2 5 5 0 0 12727, .split 3, .split 2, .ext .unit 3 1 14 1 10 5 0 0 10656,
     .ext .unit 3 1 14 1 10 5 0 0 10515, .clamp, .split 0, .split 3,
     .ext .unit 2 1 14 1 5 5 0 0 11850, .clamp, .shep 5 2 1 14 1 10 10,
     .ext .unit 3 1 14 1 5 5 0 0 17543]
    (by decide +kernel)

private def leafBox_65 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 87498750, 89999000,
   2500250, 5000500, 2500250, 5000500, (-2830936), 1941124⟩

private theorem leafCert_65 : Certified leafBox_65 :=
  .of_steps []
    [.clamp, .split 2, .split 3, .ext .unit 3 3 13 1 10 5 0 0 9079,
     .ext .unit 3 3 14 1 10 10 0 0 10000, .ext .unit 3 3 14 1 5 5 0 0 10000]
    (by decide +kernel)

private def leafBox_66 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-3570500), 2860000⟩

private theorem leafCert_66 : Certified leafBox_66 :=
  .of_steps []
    [.clamp, .split 3, .split 2, .split 0, .split 4, .split 2, .split 4, .clamp,
     .ext .unit 1 4 13 4 5 5 0 0 5040, .split 2, .ext .unit 1 4 14 2 5 13 0 0 6101,
     .shep 0 1 3 5 1 2 10, .shep 0 1 3 5 1 3 10, .gram, .shep 0 2 3 5 1 1 10, .shep 0 1 3 6 1 1 5,
     .clamp, .shep 0 1 3 6 1 3 5]
    (by decide +kernel)

private def leafBox_67 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 94999500, 100000000,
   0, 10001000, 0, 10001000, (-10001000), 10001000⟩

private theorem leafCert_67 : Certified leafBox_67 :=
  .of_steps []
    [.shep 0 1 1 7 1 1 5]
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

/-- Certified intermediate sub-box 7.0 of the 6D Gram domain. -/
@[expose] def midBox7b0 : BoxI :=
  ⟨94280000, 95710000, 94280000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1903523), 1699019⟩

theorem midCert_7_0 : Certified midBox7b0 :=
  .of_steps localSubs
    [.clamp, .split 1, .sub 0, .clamp, .splitAt 2 83748374, .sub 1, .clamp, .split 1, .clamp,
     .split 0, .sub 2, .clamp, .splitAt 2 84373436, .sub 3, .clamp, .splitAt 4 1250124, .clamp,
     .split 0, .sub 4, .sub 5, .clamp, .splitAt 3 1250124, .sub 6, .sub 7, .clamp, .split 0, .sub 8,
     .clamp, .splitAt 4 1250124, .clamp, .splitAt 2 84373436, .sub 9, .clamp, .split 1, .clamp,
     .split 0, .sub 10, .clamp, .split 2, .sub 11, .sub 12, .sub 13, .clamp, .splitAt 3 1250124,
     .sub 14, .sub 15]
    (by decide +kernel)

/-- Certified intermediate sub-box 7.1 of the 6D Gram domain. -/
@[expose] def midBox7b1 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1903523), 1699019⟩

theorem midCert_7_1 : Certified midBox7b1 :=
  .of_steps localSubs
    [.clamp, .split 1, .clamp, .splitAt 2 83748374, .sub 16, .clamp, .split 0, .clamp, .split 1,
     .sub 17, .clamp, .splitAt 2 84373436, .sub 18, .clamp, .splitAt 4 1250124, .clamp, .split 1,
     .sub 19, .sub 20, .clamp, .splitAt 3 1250124, .sub 21, .sub 22, .clamp, .split 1, .sub 23,
     .clamp, .splitAt 4 1250124, .clamp, .splitAt 2 84373436, .sub 24, .clamp, .split 0, .clamp,
     .split 1, .sub 25, .clamp, .split 2, .sub 26, .sub 27, .sub 28, .clamp, .splitAt 3 1250124,
     .clamp, .splitAt 2 84373436, .sub 29, .clamp, .split 0, .clamp, .split 1, .sub 30, .clamp,
     .splitAt 4 1875186, .sub 31, .sub 32, .sub 33, .sub 34, .clamp, .splitAt 5 (-96272), .sub 35,
     .clamp, .split 5, .splitAt 4 1250124, .sub 36, .splitAt 2 83748374, .sub 37,
     .splitAt 3 1250124, .sub 38, .sub 39, .sub 40]
    (by decide +kernel)

/-- Certified intermediate sub-box 7.2 of the 6D Gram domain. -/
@[expose] def midBox7b2 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 79998000, 84998500,
   0, 5000500, 5000500, 10001000, (-3427006), 1792015⟩

theorem midCert_7_2 : Certified midBox7b2 :=
  .of_steps localSubs
    [.sub 41]
    (by decide +kernel)

/-- Certified intermediate sub-box 7.3 of the 6D Gram domain. -/
@[expose] def midBox7b3 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, (-2557557), 2041889⟩

theorem midCert_7_3 : Certified midBox7b3 :=
  .of_steps localSubs
    [.clamp, .split 5, .clamp, .splitAt 2 86248624, .sub 42, .clamp, .split 5, .sub 43,
     .splitAt 4 3750374, .split 5, .sub 44, .sub 45, .sub 46, .clamp, .splitAt 5 979682,
     .splitAt 4 3750374, .splitAt 2 86248624, .clamp, .split 1, .sub 47, .sub 48,
     .splitAt 3 1250124, .sub 49, .split 1, .split 0, .sub 50, .sub 51, .splitAt 5 454936, .sub 52,
     .sub 53, .splitAt 2 86248624, .sub 54, .splitAt 3 1250124, .sub 55, .split 0, .sub 56,
     .splitAt 5 454936, .sub 57, .sub 58, .sub 59]
    (by decide +kernel)

/-- Certified intermediate sub-box 7.4 of the 6D Gram domain. -/
@[expose] def midBox7b4 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 87498750, 89999000,
   2500250, 5000500, 2500250, 5000500, (-2830936), 2115480⟩

theorem midCert_7_4 : Certified midBox7b4 :=
  .of_steps localSubs
    [.clamp, .split 1, .clamp, .splitAt 2 88748874, .clamp, .split 5, .sub 60, .clamp,
     .splitAt 3 3750374, .clamp, .split 0, .sub 61, .sub 62, .sub 63, .sub 64, .sub 65]
    (by decide +kernel)

/-- Certified intermediate sub-box 7.5 of the 6D Gram domain. -/
@[expose] def midBox7b5 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-3570500), 2860000⟩

theorem midCert_7_5 : Certified midBox7b5 :=
  .of_steps localSubs
    [.sub 66]
    (by decide +kernel)

/-- Certified intermediate sub-box 7.6 of the 6D Gram domain. -/
@[expose] def midBox7b6 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 94999500, 100000000,
   0, 10001000, 0, 10001000, (-10001000), 10001000⟩

theorem midCert_7_6 : Certified midBox7b6 :=
  .of_steps localSubs
    [.sub 67]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
