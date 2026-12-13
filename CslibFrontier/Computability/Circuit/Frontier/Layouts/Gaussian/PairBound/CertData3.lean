/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 3 for matched-pair Gaussian majorant

Shard 3 of 8: subdivision proofs for 6 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 76 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox3b0` ..
  `midBox3b5`: intermediate sub-boxes for shard 3.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_3_0` ..
  `midCert_3_5`: the intermediate sub-boxes of shard 3 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 79998000, 82498250,
   0, 5000500, 0, 5000500, (-2527873), 1709240⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.clamp, .split 3, .split 0, .schur false, .split 1, .schur false, .split 2, .schur true,
     .split 0, .clamp, .empty, .split 1, .clamp, .empty, .clamp, .split 2, .clamp, .empty, .split 4,
     .split 3, .split 0, .clamp, .split 4, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 9731, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 9404, .split 4, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 10292,
     .split 1, .clamp, .ext .det 3 3 3 1 1 2 6526 6526 10242, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 9647, .splitAt 4 1875186, .clamp,
     .int .det 3 3 3 1 2 2 0 13277 10000, .clamp, .empty, .split 4, .split 3, .split 4, .clamp,
     .int .det 3 3 3 1 1 3 0 13456 9173, .clamp, .empty, .clamp, .empty, .clamp, .empty, .clamp,
     .empty]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-2817048), (-1505678)⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.split 4, .split 3, .clamp, .ext .unit 1 1 5 2 10 13 16626 0 8878,
     .ext .unit 1 1 5 1 10 5 15695 0 9209, .ext .unit 1 1 5 1 10 13 16492 0 7694]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 2500250, 3750374, (-1505678), (-194308)⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 2, .clamp, .ext .det 1 1 5 2 10 5 15829 0 9084, .split 5,
     .ext .corr 1 1 5 2 10 5 15829 0 9017, .split 3, .ext .det 1 1 5 2 10 13 13170 0 8899,
     .ext .det 1 1 13 2 10 5 13170 0 9225, .split 3, .split 5,
     .ext .corr 2 1 5 2 10 13 13451 0 9631, .ext .corr 2 1 5 2 10 5 13053 0 9631, .split 5,
     .split 2, .ext .corr 2 1 5 1 10 5 12986 0 10045, .ext .corr 2 1 13 2 10 5 13451 0 9993,
     .split 2, .ext .det 2 1 13 2 10 5 13451 0 10045, .ext .det 2 1 13 2 10 5 13451 0 9993,
     .split 3, .split 5, .split 0, .ext .corr 1 2 5 2 10 13 13451 0 8171,
     .ext .corr 2 2 5 2 10 13 13732 0 8808, .split 4, .ext .corr 1 2 5 2 10 5 13053 0 8715,
     .ext .corr 1 2 5 2 3 13 13309 0 8197, .split 0, .split 5, .split 2,
     .ext .corr 1 2 5 1 10 5 12986 0 8483, .ext .corr 1 2 13 2 10 5 13451 0 8421, .split 3,
     .ext .corr 1 2 13 2 10 5 13451 0 8353, .ext .det 1 2 13 2 10 5 13451 0 8577, .split 2,
     .split 5, .ext .corr 2 2 5 1 10 5 13267 0 9186, .ext .corr 2 2 13 2 10 5 13732 0 9186,
     .split 0, .ext .corr 2 2 13 2 10 5 0 0 8934, .ext .corr 2 2 13 2 10 5 0 0 9330, .split 3,
     .split 1, .split 0, .split 5, .split 2, .ext .det 1 1 5 2 3 5 12629 0 8973,
     .ext .det 1 1 5 2 10 5 12771 0 8899, .split 4, .split 2, .ext .det 1 1 5 2 3 5 12629 0 9185,
     .ext .det 1 1 5 3 10 5 12928 0 9128, .split 2, .ext .det 1 1 5 2 3 5 12629 0 8732,
     .ext .det 1 1 13 2 3 5 13027 0 8640, .split 5, .ext .det 2 1 5 2 3 5 12910 0 9631, .split 4,
     .int .det 2 1 5 3 3 5 13067 0 9862, .split 2, .ext .det 2 1 5 2 3 5 12910 0 9414,
     .ext .det 2 1 13 2 3 5 0 0 9319, .split 0, .split 5, .split 2,
     .ext .det 1 2 5 2 3 5 12910 0 8208, .ext .det 1 2 5 2 10 5 13053 0 8130, .split 2, .split 4,
     .ext .det 1 2 5 2 3 5 12910 0 8436, .ext .det 1 2 5 2 3 5 12910 0 7948,
     .ext .det 1 2 13 3 3 5 0 0 8130, .split 2, .ext .det 2 2 5 2 3 5 0 0 8847,
     .ext .det 2 2 5 3 3 5 0 0 8767, .split 1, .split 0, .split 5, .split 2,
     .ext .det 1 1 13 2 10 5 13170 0 9279, .ext .det 1 1 13 2 10 5 13170 0 9225, .split 4, .split 5,
     .ext .det 1 1 13 2 10 5 13170 0 9481, .split 2, .split 3, .ext .det 1 1 13 2 10 5 13170 0 9387,
     .ext .det 1 1 13 2 10 10 12935 0 9636, .split 3, .ext .det 1 1 13 2 10 5 13170 0 9343,
     .ext .det 1 1 13 2 10 5 13170 0 9608, .split 2, .ext .det 1 1 13 2 10 5 13170 0 9030, .split 3,
     .ext .det 1 1 13 2 10 5 13170 0 8843, .ext .det 1 1 13 2 10 5 13170 0 9094, .split 2, .split 5,
     .ext .det 2 1 13 2 10 5 13451 0 10045, .split 4, .split 3,
     .ext .det 2 1 13 2 10 5 13451 0 10139, .ext .det 2 1 13 2 10 10 13216 0 10448,
     .ext .det 2 1 13 2 10 5 13451 0 9782, .split 5, .ext .det 2 1 13 2 10 5 13451 0 9993,
     .ext .det 2 1 13 2 10 5 0 0 9993, .split 0, .split 2, .split 5,
     .ext .det 1 2 13 2 10 5 13451 0 8483, .split 4, .split 3, .ext .det 1 2 13 2 10 5 13451 0 8618,
     .ext .det 1 2 13 2 10 10 13216 0 8842, .ext .det 1 2 13 2 10 5 13451 0 8214, .split 4,
     .split 1, .ext .det 1 2 13 2 10 5 0 0 8878, .ext .det 1 2 13 2 10 5 0 0 8468,
     .ext .det 1 2 13 2 10 5 0 0 8131, .split 2, .ext .det 2 2 13 2 10 5 0 0 9186,
     .ext .det 2 2 13 2 10 5 0 0 9126]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 3750374, 5000500, (-1505678), (-194308)⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.split 3, .split 5, .split 0, .split 4, .split 5, .ext .corr 1 1 5 2 3 13 16341 0 7679,
     .split 1, .ext .corr 1 1 13 2 3 13 13425 0 8087, .ext .corr 1 2 13 2 3 13 13707 0 7248,
     .split 2, .ext .unit 1 1 13 1 3 13 17004 0 6983, .split 1, .split 0, .clamp,
     .ext .corr 1 1 13 2 3 13 13425 0 7082, .ext .corr 1 1 13 2 3 13 17138 0 7361,
     .ext .unit 1 2 13 2 3 13 13707 0 6283, .split 1, .split 4, .split 5,
     .ext .corr 2 1 5 2 3 13 13309 0 8739, .ext .corr 2 1 13 2 3 13 13707 0 8739, .split 5,
     .ext .unit 2 1 13 1 3 13 13640 0 7942, .ext .corr 2 1 13 2 3 13 13707 0 7942, .split 2,
     .split 4, .split 1, .ext .corr 2 2 5 2 3 13 13590 0 8147, .ext .unit 2 2 5 2 3 13 0 0 7675,
     .ext .unit 2 2 13 1 3 13 13921 0 7069, .ext .unit 2 2 13 2 3 13 0 0 7329, .split 1, .split 4,
     .split 5, .ext .det 1 1 13 2 3 13 13425 0 8396, .split 0, .ext .det 1 1 13 2 3 13 13425 0 8087,
     .ext .det 2 1 13 2 3 13 13707 0 8739, .split 5, .split 0, .ext .det 1 1 13 2 3 13 13425 0 7326,
     .ext .det 2 1 13 2 3 13 13707 0 7942, .ext .det 1 1 13 2 3 13 13425 0 7618, .split 0, .split 4,
     .split 5, .ext .det 1 2 13 2 3 13 13707 0 7248, .split 2, .ext .det 1 2 13 2 3 5 13309 0 7320,
     .ext .det 1 2 13 2 3 13 0 0 7170, .split 5, .split 2, .ext .corr 1 2 13 2 3 13 13707 0 6511,
     .ext .corr 1 2 13 2 3 13 13707 0 6283, .ext .det 1 2 13 2 3 13 13707 0 6402, .split 4,
     .ext .det 2 2 13 2 3 13 0 0 7841, .ext .corr 2 2 13 2 3 13 0 0 6957, .split 5, .split 4,
     .split 1, .split 5, .ext .corr 1 1 13 1 10 5 16492 0 8713,
     .ext .corr 1 1 13 1 10 5 16492 0 8713, .split 5, .split 0,
     .ext .corr 1 2 13 1 10 5 13384 0 7499, .ext .corr 2 2 13 1 10 5 13665 0 8151, .split 0,
     .ext .corr 1 2 13 1 10 5 13384 0 7499, .ext .corr 2 2 13 1 10 5 13665 0 8151, .split 0,
     .split 5, .ext .unit 1 1 13 1 10 13 17288 0 7120, .split 1,
     .ext .corr 1 1 13 1 3 13 13358 0 7584, .ext .corr 1 2 13 1 3 13 17004 0 6623, .split 5,
     .ext .unit 2 1 13 1 10 13 17288 0 7765, .split 1, .ext .corr 2 1 13 1 3 13 13640 0 8264,
     .ext .corr 2 2 13 1 3 13 13921 0 7232, .split 1, .split 0, .split 4, .split 5,
     .ext .det 1 1 13 1 10 5 13103 0 8373, .split 2, .ext .det 1 1 13 1 3 5 12960 0 8433, .split 1,
     .ext .det 1 1 13 2 10 5 13170 0 8515, .ext .det 1 1 13 2 10 5 13170 0 8097, .split 2,
     .ext .det 1 1 13 1 3 5 16207 0 7678, .split 3, .ext .det 1 1 13 2 3 13 13425 0 7388,
     .ext .det 1 1 13 1 3 5 12960 0 7598, .split 2, .split 4, .split 3,
     .ext .det 2 1 13 2 3 5 13309 0 9029, .ext .det 2 1 13 1 3 5 13242 0 9304,
     .ext .det 2 1 13 1 3 5 13242 0 8358, .split 3, .ext .det 2 1 13 2 3 5 0 0 8497,
     .ext .det 2 1 13 1 10 5 0 0 8774, .split 0, .split 4, .split 2, .split 3,
     .ext .det 1 2 13 2 3 5 13309 0 7478, .ext .det 1 2 13 1 3 5 13242 0 7672,
     .ext .det 1 2 13 2 10 5 0 0 7426, .split 2, .split 0, .ext .det 1 2 13 1 3 5 13242 0 6595,
     .ext .det 1 2 13 1 3 5 0 0 6870, .ext .det 1 2 13 1 3 5 0 0 6508, .split 2,
     .ext .det 2 2 13 1 3 5 0 0 7807, .ext .det 2 2 13 2 3 5 0 0 7629]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 2500250, 5000500, (-2830936), (-1512622)⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.split 4, .split 5, .ext .unit 1 1 5 2 5 13 17095 0 8835, .split 3, .split 5,
     .ext .unit 1 1 5 2 10 13 16626 0 8700, .split 0, .split 4, .split 1,
     .ext .corr 1 1 5 3 10 6 13326 0 9023, .ext .corr 1 2 5 3 10 6 13607 0 8265,
     .ext .unit 1 1 5 2 10 13 16626 0 8082, .split 4, .ext .unit 2 1 5 3 10 6 13607 0 9328,
     .ext .unit 2 1 5 2 10 13 13451 0 8730, .split 1, .split 0, .split 4, .split 5,
     .ext .unit 1 1 13 2 5 13 13802 0 9393, .ext .corr 1 1 13 2 5 13 13802 0 9393, .split 2,
     .ext .unit 1 1 13 2 5 13 13802 0 8868, .split 5, .ext .unit 1 1 13 2 5 13 13802 0 8764,
     .split 0, .ext .corr 1 1 13 2 5 13 13802 0 8599, .ext .corr 1 1 13 2 5 13 13802 0 8939,
     .split 5, .ext .unit 2 1 13 2 5 13 14084 0 9898, .split 4,
     .ext .corr 2 1 13 2 5 13 14084 0 10181, .split 2, .ext .corr 2 1 13 2 10 13 13849 0 9625,
     .ext .unit 2 1 13 2 5 13 0 0 9524, .split 0, .split 5, .ext .unit 1 2 13 2 5 13 14084 0 8308,
     .split 4, .split 2, .ext .corr 1 2 13 2 5 5 13685 0 8625, .ext .corr 1 2 13 2 5 13 0 0 8565,
     .split 2, .ext .unit 1 2 13 2 10 13 13849 0 8034, .ext .unit 1 2 13 2 5 13 0 0 7918,
     .ext .unit 2 2 13 2 5 13 0 0 9017, .split 3, .split 4, .split 2,
     .ext .unit 1 1 13 2 10 13 13568 0 7727, .ext .unit 1 1 13 2 10 14 14315 0 7524,
     .ext .unit 1 1 13 2 10 14 14315 0 6636, .split 5, .ext .unit 1 1 13 1 5 13 17757 0 7477,
     .split 4, .split 2, .ext .unit 1 1 13 1 10 13 17288 0 8048, .split 0, .split 1, .split 0,
     .ext .unit 1 1 13 2 5 13 17891 0 7825, .ext .unit 1 1 13 2 5 13 13802 0 8148,
     .ext .unit 1 2 13 2 5 13 0 0 7063, .ext .unit 2 1 13 2 5 13 0 0 8224, .split 4,
     .ext .unit 1 1 13 1 10 13 17288 0 7210, .ext .unit 1 1 13 1 10 13 17288 0 6612]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 2500250, 3750374, (-1512622), (-194308)⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.split 1, .split 0, .split 3, .split 5, .split 5, .split 4,
     .ext .corr 1 1 5 3 10 13 13326 0 9023, .ext .corr 1 1 13 2 10 13 13568 0 8471, .split 4,
     .ext .det 1 1 13 3 10 13 13724 0 9023, .split 2, .ext .corr 1 1 13 2 10 13 13568 0 8532,
     .ext .corr 1 1 13 3 10 13 13724 0 8405, .split 2, .split 5,
     .ext .det 1 1 13 3 10 13 13724 0 8814, .split 4, .ext .det 1 1 13 3 10 5 13326 0 9061,
     .ext .det 1 1 13 3 10 13 13724 0 8532, .ext .det 1 1 13 3 10 13 0 0 8713, .split 5, .split 4,
     .split 5, .split 2, .ext .corr 1 1 13 2 5 5 13404 0 9418,
     .ext .corr 1 1 13 2 5 13 13802 0 9366, .split 2, .ext .det 1 1 13 2 10 5 13170 0 9418,
     .ext .det 1 1 13 2 5 5 13404 0 9366, .split 5, .split 2,
     .ext .corr 1 1 13 2 10 13 13568 0 8868, .ext .corr 1 1 13 2 5 13 13802 0 8764, .split 2,
     .ext .det 1 1 13 2 10 5 13170 0 8868, .ext .det 1 1 13 2 10 13 13568 0 8764, .split 2,
     .split 1, .split 0, .split 5, .ext .det 1 1 13 2 10 5 13170 0 9182, .split 2, .split 4,
     .ext .det 1 1 6 2 10 5 13170 0 9444, .ext .det 1 1 13 2 10 5 13170 0 8920,
     .ext .det 1 1 13 2 10 5 0 0 9165, .ext .det 1 1 13 2 10 5 0 0 9534, .split 0,
     .ext .det 1 1 13 2 10 5 0 0 8800, .ext .det 1 1 13 2 10 5 0 0 9138,
     .ext .det 1 1 13 3 10 5 0 0 9085, .split 2, .split 5, .split 3, .split 5,
     .ext .corr 2 1 5 2 10 13 13451 0 9504, .ext .corr 2 1 13 3 10 13 0 0 9504, .split 5, .split 0,
     .ext .corr 2 1 13 2 10 5 13451 0 9723, .ext .corr 2 1 13 2 10 5 0 0 10156,
     .ext .corr 2 1 13 2 10 5 0 0 9933, .ext .det 2 1 13 3 10 5 0 0 9658, .split 3,
     .ext .corr 2 1 13 3 10 13 0 0 9402, .ext .corr 2 1 13 2 5 13 0 0 9861, .split 0, .split 3,
     .split 2, .split 1, .split 4, .ext .corr 1 2 5 3 10 13 0 0 8500,
     .ext .corr 1 2 13 3 10 13 0 0 7943, .ext .corr 1 2 13 3 10 13 0 0 7834,
     .ext .corr 1 2 13 3 10 13 0 0 7933, .split 2, .split 1, .split 4,
     .ext .corr 1 2 13 2 10 5 0 0 8829, .ext .corr 1 2 13 2 10 5 0 0 8250,
     .ext .corr 1 2 13 2 10 5 0 0 8134, .ext .corr 1 2 13 2 5 13 0 0 8264, .split 3,
     .ext .corr 2 2 13 3 10 13 0 0 8623, .ext .corr 2 2 13 2 10 5 0 0 9017]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 3750374, 5000500, (-1512622), (-194308)⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.split 1, .split 0, .split 3, .split 5, .split 4, .split 5, .split 3,
     .ext .corr 1 1 13 2 10 13 13568 0 7730, .ext .corr 1 1 13 2 10 13 13568 0 7805, .split 2,
     .ext .corr 1 1 13 2 10 13 13568 0 7851, .ext .corr 1 1 13 2 10 13 13568 0 7655, .split 5,
     .split 0, .ext .unit 1 1 13 2 10 13 17422 0 6696, .ext .unit 1 1 13 2 10 13 17422 0 6973,
     .split 2, .ext .corr 1 1 13 2 3 13 13425 0 6973, .split 1,
     .ext .corr 1 1 13 2 10 13 13568 0 6901, .ext .corr 1 1 13 2 10 13 0 0 6440, .split 2, .split 4,
     .split 5, .ext .det 1 1 13 2 3 13 13425 0 7851, .ext .det 1 1 13 2 3 13 0 0 7851, .split 5,
     .ext .det 1 1 13 2 3 13 13425 0 6973, .ext .det 1 1 13 2 3 13 0 0 6973, .split 4,
     .ext .det 1 1 13 3 10 13 0 0 7655, .ext .corr 1 1 13 2 3 13 0 0 6675, .split 5, .split 4,
     .split 2, .split 3, .ext .corr 1 1 13 2 4 13 13568 0 8050,
     .ext .corr 1 1 13 2 10 13 13568 0 8297, .split 1, .split 5,
     .ext .corr 1 1 13 2 10 13 13568 0 8196, .ext .det 1 1 13 2 10 13 13568 0 8196,
     .ext .corr 1 1 13 2 10 13 0 0 7763, .split 2, .split 5, .ext .corr 1 1 13 1 10 13 17288 0 7247,
     .ext .corr 1 1 13 1 10 13 13501 0 7247, .split 3, .split 5, .split 0,
     .ext .corr 1 1 13 2 10 13 13568 0 6714, .ext .corr 1 1 13 2 10 13 0 0 7009,
     .ext .corr 1 1 14 2 10 13 14315 0 6858, .split 5, .ext .corr 1 1 14 1 10 13 14248 0 7087,
     .ext .det 1 1 14 2 10 13 0 0 7087, .split 2, .split 4, .split 2, .split 3,
     .ext .det 1 1 13 2 10 13 0 0 8091, .ext .det 1 1 13 2 10 5 0 0 8334,
     .ext .det 1 1 13 2 10 13 0 0 8119, .split 2, .split 1, .ext .det 1 1 14 2 10 13 14315 0 7539,
     .ext .det 1 1 14 2 10 13 0 0 7074, .ext .det 1 1 14 2 10 13 0 0 7181, .split 4,
     .ext .det 1 1 14 2 10 13 0 0 7982, .ext .det 1 1 14 2 10 13 0 0 6960, .split 2, .split 3,
     .split 4, .split 1, .ext .corr 2 1 13 2 3 13 0 0 8712, .ext .corr 2 1 13 2 3 13 0 0 8278,
     .ext .unit 2 1 13 2 3 13 0 0 7583, .split 5, .split 4, .split 0,
     .ext .corr 2 1 13 2 10 13 0 0 8685, .ext .corr 2 1 13 2 10 13 0 0 9088, .split 1,
     .ext .corr 2 1 13 1 10 13 0 0 8172, .ext .corr 2 1 13 1 10 13 0 0 7669,
     .ext .det 2 1 13 2 10 13 0 0 8433, .split 4, .ext .unit 2 1 13 2 10 13 0 0 8444,
     .ext .unit 2 1 13 2 10 13 0 0 7409, .split 0, .split 2, .split 3, .split 4, .split 4, .split 5,
     .ext .corr 1 2 13 2 10 13 0 0 7198, .ext .det 1 2 13 2 3 13 0 0 7198,
     .ext .unit 1 2 13 2 3 13 0 0 6773, .ext .unit 1 2 13 2 3 13 0 0 6010, .split 1, .split 5,
     .split 4, .split 0, .ext .corr 1 2 13 2 10 13 0 0 7350, .ext .corr 1 2 13 2 10 13 0 0 7650,
     .split 3, .ext .corr 1 2 13 2 10 13 0 0 6421, .ext .corr 1 2 13 1 4 13 0 0 6614,
     .ext .det 1 2 13 2 10 13 0 0 7037, .ext .unit 1 2 13 2 10 13 0 0 6532, .split 4,
     .ext .unit 1 2 13 2 10 13 0 0 6883, .ext .unit 1 2 13 2 10 13 0 0 5762, .split 3,
     .ext .unit 2 2 13 2 3 13 0 0 6978, .ext .unit 2 2 13 2 10 13 0 0 7297]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 5000500, 7500750, (-2279658), (-275328)⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.split 4, .split 5, .ext .unit 1 1 5 1 2 13 15894 0 6448, .split 2, .split 3, .clamp, .split 4,
     .split 0, .schur true, .clamp, .ext .corr 2 1 5 1 2 5 15098 0 7353, .clamp,
     .ext .corr 1 1 5 1 1 5 14964 0 6089, .clamp, .empty, .split 3, .splitAt 5 (-760054),
     .ext .unit 1 1 13 1 2 13 16690 0 6111, .split 4, .split 1,
     .ext .det 1 1 13 1 2 13 16690 0 7141, .split 4, .ext .corr 1 2 13 1 2 13 13483 0 6376,
     .ext .corr 1 2 13 1 2 13 13483 0 5834, .split 1, .ext .corr 1 1 13 1 2 13 16690 0 6066,
     .split 4, .split 0, .ext .corr 1 2 13 1 2 13 16690 0 4967,
     .ext .unit 2 2 13 1 2 13 16690 0 5455, .ext .unit 1 2 13 1 2 13 13483 0 4433, .split 4,
     .split 5, .ext .unit 1 1 13 1 3 5 16207 0 6867, .split 0, .ext .det 1 1 13 1 2 5 15894 0 6581,
     .ext .det 2 1 13 1 2 5 15894 0 7185, .clamp, .split 1, .ext .det 1 1 13 1 2 5 15894 0 6267,
     .split 2, .clamp, .empty, .split 1, .ext .corr 1 2 13 1 2 5 13085 0 5143,
     .ext .unit 1 2 13 1 2 5 13085 0 4393, .split 3, .split 2, .clamp, .empty, .split 1, .split 4,
     .ext .unit 1 1 13 1 2 13 16690 0 4585, .split 2, .clamp, .empty,
     .ext .unit 1 1 13 1 1 13 6567 6567 4411, .ext .unit 1 2 13 1 1 13 13416 0 5017, .clamp, .empty]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 5000500, 6250624, (-275328), 722470⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.split 3, .split 1, .clamp, .ext .det 1 1 13 1 1 5 7880 7880 7102, .split 0, .clamp, .split 0,
     .schur false, .clamp, .ext .det 1 2 13 1 1 5 7880 7880 5938, .split 4, .split 5,
     .ext .det 2 2 5 1 1 5 6451 6451 6829, .ext .corr 2 2 13 1 1 5 0 15760 6829, .split 5,
     .ext .corr 2 2 13 1 1 5 7880 7880 5758, .ext .unit 2 2 13 1 1 5 0 15760 5758, .clamp, .split 4,
     .split 0, .clamp, .ext .corr 1 1 13 1 2 10 0 15425 6973, .split 1, .clamp,
     .ext .det 2 1 13 1 2 10 7712 7712 8091, .split 5, .split 3, .split 0,
     .ext .corr 2 2 13 1 2 10 7712 7712 6816, .ext .corr 2 2 13 1 2 10 0 15425 7128, .clamp, .empty,
     .ext .unit 2 2 13 1 2 10 0 15425 7044, .clamp, .ext .unit 1 1 13 1 1 10 0 15291 6269]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 1250124, 5000500, 6250624, (-275328), 722470⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.split 0, .split 4, .split 1, .clamp, .split 5, .ext .det 1 1 13 1 2 5 6402 6402 6862, .clamp,
     .ext .corr 1 1 13 1 2 5 0 15894 6862, .split 5, .split 2,
     .ext .det 1 2 13 1 2 5 6542 6542 5986, .ext .det 1 2 13 1 2 13 6742 6742 5737, .split 5,
     .split 2, .ext .corr 1 2 13 1 1 5 0 13018 5986, .ext .corr 1 2 13 2 2 5 0 16028 5737,
     .ext .unit 1 2 13 1 2 5 0 15894 5866, .split 1, .clamp, .split 4, .clamp,
     .ext .corr 1 1 13 1 2 13 8345 8345 6100, .split 2, .clamp, .empty, .clamp,
     .ext .corr 1 1 13 1 2 13 8345 8345 5301, .split 4, .split 5,
     .ext .corr 1 2 13 1 2 13 8345 8345 4967, .ext .unit 1 2 13 1 1 5 0 15760 4967, .split 2,
     .ext .unit 1 2 13 1 1 13 8278 8278 4426, .split 0, .ext .unit 1 2 13 1 1 13 8278 8278 3860,
     .ext .unit 1 2 13 1 1 13 6708 6708 4076, .split 4, .split 5, .split 1,
     .ext .det 2 1 13 1 2 5 7947 7947 7449, .split 2, .ext .det 2 2 13 1 2 5 6683 6683 6511,
     .ext .det 2 2 13 1 2 13 6882 6882 6257, .split 1, .split 4,
     .ext .corr 2 1 13 2 2 5 0 16028 7683, .ext .corr 2 1 13 1 2 5 0 15894 7201, .split 5, .split 4,
     .ext .corr 2 2 13 1 2 5 0 13366 6656, .ext .corr 2 2 13 1 2 5 0 13366 6102, .split 2,
     .ext .corr 2 2 13 1 1 5 0 13299 6511, .ext .unit 2 2 13 2 2 5 0 13433 6257, .split 1, .split 5,
     .split 2, .ext .det 2 1 13 1 1 13 6708 6708 6509, .ext .det 2 1 13 1 2 13 6742 6742 6178,
     .split 2, .ext .unit 2 1 13 1 1 5 0 15760 6509, .ext .unit 2 1 13 1 1 13 0 16556 6178,
     .split 2, .split 5, .split 1, .ext .det 2 2 13 1 1 13 6849 6849 5611,
     .ext .corr 2 2 13 1 1 13 6849 6849 4920, .ext .unit 2 2 13 1 1 5 0 13299 5277, .split 1,
     .split 5, .ext .corr 2 2 13 1 2 13 0 0 5232, .ext .unit 2 2 13 1 1 13 0 13697 5232,
     .ext .unit 2 2 13 1 2 13 0 0 4491]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨94280000, 94995000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 5000500, 6250624, (-275328), 722470⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.split 4, .split 1, .clamp, .split 2, .clamp, .empty, .split 1, .clamp,
     .ext .det 1 1 13 1 2 5 7947 7947 7203, .split 0, .clamp, .ext .det 1 1 13 1 2 5 7947 7947 6582,
     .split 5, .split 3, .ext .det 1 1 13 1 2 5 6402 6402 6783,
     .ext .det 1 1 13 1 3 5 8104 8104 6956, .clamp, .split 4, .clamp,
     .ext .corr 1 1 13 1 2 5 0 15894 7112, .split 3, .ext .corr 1 1 13 1 2 5 7947 7947 6518, .clamp,
     .ext .corr 1 1 14 1 2 5 0 17388 6684, .split 5, .split 3, .split 4,
     .ext .det 1 2 13 1 2 5 7947 7947 6243, .split 2, .ext .det 1 2 13 1 2 5 6542 6542 5833,
     .ext .corr 1 2 13 1 2 5 7947 7947 5557, .split 2, .clamp, .split 3,
     .ext .corr 1 2 13 1 2 5 7947 7947 6200, .clamp, .empty, .split 4, .split 1,
     .ext .corr 1 2 13 1 3 5 8104 8104 6548, .split 0, .ext .corr 1 2 13 1 3 5 6621 6621 5865,
     .ext .corr 1 2 13 1 3 5 6621 6621 6126, .split 1, .ext .corr 1 2 13 1 2 5 7947 7947 5988,
     .split 0, .ext .corr 1 2 13 1 2 5 6542 6542 5259, .ext .corr 1 2 13 1 2 5 6542 6542 5507,
     .split 3, .split 5, .split 4, .ext .corr 1 2 13 1 2 5 0 15894 6243,
     .ext .corr 1 2 13 1 2 5 0 15894 5701, .ext .unit 1 2 13 1 2 5 0 15894 5982, .split 4, .split 5,
     .split 0, .ext .corr 1 2 13 1 2 5 0 15894 6258, .ext .corr 1 2 13 1 2 5 0 15894 6528,
     .ext .unit 1 2 13 1 2 10 0 15425 6390, .ext .unit 1 2 14 1 2 5 0 17388 5835, .split 1,
     .split 2, .clamp, .empty, .split 3, .splitAt 5 116928, .ext .corr 1 1 13 1 2 5 7947 7947 5754,
     .ext .unit 1 1 14 1 2 5 0 17388 5754, .clamp, .split 4, .split 0, .clamp,
     .ext .corr 1 1 14 1 2 5 6775 6775 6084, .ext .unit 1 1 14 1 2 5 0 17388 6364,
     .ext .unit 1 1 14 1 2 5 8694 8694 5545, .split 2, .clamp, .split 3, .split 4, .split 0, .clamp,
     .ext .corr 1 2 13 1 2 5 7947 7947 5117, .ext .unit 1 2 13 1 2 5 0 15894 5352,
     .ext .unit 1 2 13 1 1 5 7880 7880 4510, .clamp, .ext .unit 1 2 14 1 2 5 0 13832 5001, .split 5,
     .split 3, .split 4, .split 1, .ext .corr 1 2 13 1 2 5 6542 6542 5204,
     .ext .corr 1 2 13 1 2 5 6542 6542 4535, .ext .unit 1 2 13 1 2 5 6542 6542 4047, .clamp,
     .split 4, .split 1, .ext .corr 1 2 14 1 2 5 0 17388 5331,
     .ext .unit 1 2 14 1 2 5 6916 6916 4645, .clamp, .empty, .split 0,
     .ext .unit 1 2 14 1 2 5 0 17388 4423, .ext .unit 1 2 14 1 2 5 0 17388 4657]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 5000500, 6250624, (-275328), 722470⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.split 1, .split 4, .split 5, .split 3, .split 4, .ext .det 2 1 13 1 2 5 7947 7947 7859,
     .ext .det 2 1 13 1 2 5 7947 7947 7367, .split 2, .clamp, .ext .corr 2 1 13 1 2 5 0 15894 7934,
     .split 5, .ext .det 2 1 13 1 3 5 6621 6621 7720, .split 4, .split 0,
     .ext .corr 2 1 13 1 3 5 8104 8104 7793, .ext .corr 2 1 13 1 3 5 0 13242 8171, .split 0,
     .ext .corr 2 1 14 1 2 5 0 13832 7271, .ext .corr 2 1 14 1 2 5 0 13832 7634, .split 5, .split 3,
     .ext .corr 2 1 13 1 2 5 0 15894 7620, .split 4, .ext .corr 2 1 13 1 2 5 0 15894 8076,
     .ext .corr 2 1 14 1 2 5 0 17388 7570, .ext .unit 2 1 13 1 2 5 0 15894 7715, .split 3, .split 5,
     .split 4, .ext .corr 2 1 13 1 2 5 7947 7947 6807, .ext .corr 2 1 13 1 2 5 7947 7947 6161,
     .split 2, .ext .unit 2 1 13 1 2 5 0 15894 6654, .ext .unit 2 1 14 1 2 5 0 17388 6324, .clamp,
     .split 2, .clamp, .ext .unit 2 1 14 1 2 5 0 13832 6833, .split 2, .clamp,
     .ext .unit 2 1 14 1 2 5 0 13832 6592, .split 4, .split 2, .clamp,
     .ext .unit 2 1 14 1 2 5 0 13832 6801, .split 3, .ext .unit 2 1 14 1 2 5 0 13832 6662, .clamp,
     .ext .unit 2 1 14 1 2 5 6916 6916 6778, .ext .unit 2 1 14 1 2 5 6916 6916 6035, .split 4,
     .split 5, .split 2, .split 3, .split 4, .ext .det 2 2 13 1 2 5 6683 6683 6915,
     .ext .det 2 2 13 1 2 5 6683 6683 6375, .clamp, .split 4, .ext .corr 2 2 13 1 2 5 0 13366 7097,
     .clamp, .empty, .split 1, .split 2, .split 3, .ext .det 2 2 13 1 2 5 0 0 6759, .split 3,
     .ext .corr 2 2 13 1 2 5 6683 6683 6892, .clamp, .ext .corr 2 2 13 1 2 5 0 13366 7006,
     .ext .corr 2 2 13 1 2 5 0 0 6713, .split 0, .ext .corr 2 2 13 1 2 5 0 0 6023,
     .ext .corr 2 2 13 1 2 5 0 0 6326, .split 5, .split 2, .split 3,
     .ext .corr 2 2 13 1 2 5 0 15894 6654, .split 4, .ext .corr 2 2 13 1 2 10 0 15425 7097,
     .ext .unit 2 2 13 1 2 5 0 13366 6543, .split 1, .split 3, .ext .corr 2 2 13 1 2 5 0 13366 6695,
     .split 4, .ext .corr 2 2 14 1 2 5 0 14113 7166, .ext .unit 2 2 14 1 2 5 0 14113 6579, .split 3,
     .ext .corr 2 2 13 1 2 5 0 0 6094, .ext .unit 2 2 14 1 2 5 0 0 6264, .split 0,
     .ext .unit 2 2 13 1 2 5 0 15894 6459, .ext .unit 2 2 13 1 2 5 0 15894 6775, .split 2, .clamp,
     .split 3, .split 2, .clamp, .ext .unit 2 2 13 1 1 5 0 13299 5482, .split 4,
     .ext .unit 2 2 13 1 2 5 0 13366 5665, .ext .unit 2 2 14 1 2 5 7057 7057 4895, .clamp,
     .ext .unit 2 2 14 1 2 5 0 14113 5535, .split 1, .split 2, .split 3, .split 5, .split 0,
     .ext .corr 2 2 13 1 2 5 6683 6683 5317, .ext .corr 2 2 13 1 2 5 0 0 5603,
     .ext .unit 2 2 14 1 2 5 0 14113 5456, .clamp, .ext .unit 2 2 14 1 2 5 0 14113 5607,
     .ext .unit 2 2 14 1 2 5 0 0 5314, .ext .unit 2 2 14 1 2 5 0 0 4652]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 5000500, 6250624, 722470, 1720271⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.split 2, .ext .unit 1 1 13 1 1 10 0 15291 6674, .split 4, .split 0,
     .ext .unit 1 1 13 1 2 5 0 15894 6456, .ext .unit 2 1 13 1 2 5 0 15894 7029,
     .ext .unit 1 1 14 1 1 5 0 17254 5552]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 6250624, 7500750, (-275328), 1728179⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .split 4, .split 4, .ext .unit 1 1 13 1 1 5 0 15760 5161,
     .ext .unit 1 1 13 1 1 5 7880 7880 4386, .clamp, .ext .unit 1 1 13 1 1 5 0 15760 2733, .clamp,
     .empty, .split 1, .split 3, .split 5, .split 0, .split 2, .split 4, .clamp, .empty, .clamp,
     .empty, .split 4, .ext .unit 1 1 13 1 1 13 8278 8278 4062,
     .ext .unit 1 1 14 1 1 13 6941 6941 4245, .split 4, .split 4,
     .ext .unit 2 1 13 1 1 13 8278 8278 5277, .ext .unit 2 1 13 1 1 13 6708 6708 4359, .split 2,
     .ext .unit 2 1 13 1 1 13 6708 6708 2819, .ext .unit 2 1 14 1 1 13 7082 7082 4716, .split 0,
     .ext .unit 1 1 14 1 1 13 0 18050 3300, .ext .unit 2 1 14 1 1 13 0 18050 3798, .clamp, .split 4,
     .split 2, .clamp, .ext .unit 1 1 14 1 1 5 0 13484 4991, .split 0,
     .ext .unit 1 1 14 1 2 5 0 17388 4192, .split 1, .clamp, .ext .unit 2 1 14 1 2 5 0 17388 5118,
     .ext .unit 2 1 14 1 2 5 0 13832 4311, .clamp, .ext .unit 1 1 14 1 1 5 0 17254 1978,
     .splitAt 5 573758, .split 4, .split 3, .split 2, .split 4,
     .ext .unit 1 2 13 1 1 13 6708 6708 3749, .ext .unit 1 2 13 1 1 13 6708 6708 2471,
     .ext .unit 1 2 13 1 1 13 6708 6708 3888, .split 2, .clamp, .empty,
     .ext .unit 1 2 14 1 2 5 6916 6916 3939, .ext .unit 1 2 14 1 1 13 7082 7082 3475,
     .ext .unit 1 2 7 1 1 5 0 13765 5017]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 5000500, 7500750, (-2493010), (-371454)⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 5, .ext .unit 3 1 13 1 2 13 16690 0 6477, .split 4, .split 2, .split 3, .split 4,
     .splitAt 5 (-810788), .ext .unit 3 1 5 1 2 5 13217 0 8490, .ext .corr 3 1 5 1 1 5 14964 0 8490,
     .clamp, .ext .corr 3 1 5 1 1 5 14964 0 7404, .clamp, .empty, .split 3, .split 5,
     .ext .unit 3 1 13 1 2 13 14014 0 7449, .split 4, .split 1, .split 0,
     .ext .corr 2 1 13 1 2 13 13483 0 8181, .ext .corr 3 1 13 1 2 13 14014 0 9136, .split 5,
     .ext .unit 3 2 13 1 2 13 14295 0 7429, .ext .corr 3 2 13 1 2 13 14295 0 7429, .split 1,
     .split 0, .ext .unit 2 1 13 1 2 13 16690 0 7021, .ext .unit 3 1 13 1 2 13 14014 0 7889,
     .ext .unit 3 2 13 1 2 13 14295 0 6017, .split 4, .splitAt 5 (-810790),
     .ext .unit 3 1 13 1 3 5 16207 0 8417, .split 5, .ext .corr 3 1 13 1 3 5 13772 0 8417,
     .ext .det 3 1 13 1 2 5 13616 0 8417, .clamp, .split 4, .ext .det 3 1 13 1 2 5 13616 0 7442,
     .clamp, .empty, .split 3, .split 2, .clamp, .empty, .split 4,
     .ext .unit 3 1 13 1 2 13 14014 0 4943, .ext .unit 3 1 13 1 1 13 6973 6973 6026, .clamp, .empty]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 5000500, 6250624, (-371454), 684932⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.split 3, .split 4, .split 5, .split 0, .ext .det 2 1 5 1 1 5 7482 7482 8061,
     .ext .det 3 1 5 1 1 5 6575 6575 8987, .split 1, .split 5, .ext .corr 3 1 13 1 1 5 0 15760 9042,
     .ext .corr 3 1 13 1 1 5 0 13549 9042, .split 5, .split 0, .ext .corr 2 2 13 1 1 5 0 13299 7496,
     .ext .corr 3 2 13 1 1 5 0 13830 8365, .ext .unit 3 2 13 1 1 5 0 15760 7899, .split 5, .split 1,
     .ext .det 3 1 13 1 1 5 6774 6774 8025, .ext .corr 3 2 13 1 1 5 7880 7880 6726, .split 4,
     .split 1, .ext .corr 3 1 13 1 1 5 0 15760 8302, .ext .unit 3 2 13 1 1 5 0 15760 7050,
     .ext .unit 3 1 13 1 1 5 0 15760 7086, .clamp, .split 4, .split 2, .clamp,
     .ext .unit 3 1 13 1 1 10 0 13314 8927, .split 3, .split 4, .split 5, .split 5,
     .ext .det 3 1 13 1 2 5 0 13616 8866, .ext .corr 3 1 13 1 2 5 0 13616 8866,
     .ext .unit 3 1 13 1 2 10 0 15425 8866, .clamp, .ext .unit 3 1 13 1 1 5 0 15760 8354, .clamp,
     .ext .unit 3 1 13 1 2 10 0 13381 8901, .clamp, .ext .unit 3 1 13 1 1 10 0 13314 7708]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 5000500, 6250624, (-371454), 684932⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.split 0, .split 3, .split 1, .split 5, .split 4, .ext .det 2 1 13 1 2 5 6542 6542 8181,
     .ext .det 2 1 13 1 2 13 6742 6742 7021, .split 4, .split 5,
     .ext .corr 2 1 13 1 2 5 0 13085 8181, .ext .corr 2 1 13 1 2 5 0 13085 8181, .split 4, .split 2,
     .ext .corr 2 1 13 1 1 5 0 13018 7490, .ext .corr 2 1 13 1 2 13 0 13483 7180,
     .ext .unit 2 1 13 1 1 13 0 16556 6677, .split 2, .split 1, .split 4, .split 4,
     .ext .corr 2 2 13 1 2 5 0 0 7723, .ext .corr 2 2 13 1 2 5 0 0 7185,
     .ext .unit 2 2 13 1 1 5 0 0 6222, .ext .unit 2 2 13 1 1 5 0 0 6226,
     .ext .unit 2 2 13 1 2 13 0 0 6239, .split 1, .split 4, .split 5, .split 3, .split 2,
     .ext .det 2 1 13 1 2 5 6542 6542 8511, .ext .det 2 1 13 1 2 5 0 0 8284, .split 5,
     .ext .det 2 1 13 1 2 5 13085 0 8677, .split 2, .clamp, .split 0,
     .ext .corr 0 1 13 1 2 5 0 13123 8548, .ext .corr 2 1 13 1 2 5 6542 6542 9034, .split 4,
     .ext .corr 2 1 13 1 3 5 0 0 8837, .split 0, .ext .corr 0 1 14 1 2 5 0 0 8045,
     .ext .corr 2 1 14 1 2 5 0 0 8517, .split 5, .split 3, .split 4,
     .ext .corr 2 1 13 1 2 5 0 13085 8655, .ext .corr 2 1 13 1 2 5 0 13085 8132, .split 4, .split 3,
     .ext .corr 2 1 13 1 2 5 0 15894 8856, .ext .corr 2 1 13 1 2 5 0 15894 9030, .split 1,
     .ext .corr 2 1 13 1 2 5 0 15894 8686, .split 2, .clamp, .ext .corr 2 1 13 1 2 5 0 13085 8222,
     .ext .corr 2 1 14 1 2 5 0 0 7970, .split 4, .ext .unit 2 1 13 1 2 5 0 15894 8782,
     .ext .unit 2 1 13 1 2 5 0 15894 8251, .split 2, .clamp, .split 3, .split 5, .split 0,
     .ext .corr 0 1 13 1 2 5 0 15894 7177, .ext .corr 2 1 13 1 2 5 0 13085 7584,
     .ext .unit 2 1 13 1 2 5 0 13085 7373, .clamp, .ext .unit 2 1 14 1 2 5 0 13832 7608, .split 1,
     .split 2, .split 3, .split 5, .ext .corr 2 1 13 1 2 5 0 0 7435,
     .ext .unit 2 1 14 1 2 5 0 13832 7435, .clamp, .ext .unit 2 1 14 1 2 5 0 13832 7683,
     .ext .unit 2 1 14 1 2 5 0 0 7368, .ext .unit 2 1 14 1 2 5 0 0 6805, .split 2, .split 1,
     .split 4, .split 5, .ext .corr 2 2 13 1 2 5 0 0 7763, .split 0, .split 5, .split 4,
     .ext .corr 0 2 13 1 2 5 0 0 7825, .ext .corr 0 2 13 1 2 5 0 0 7275,
     .ext .unit 0 2 13 1 2 5 0 13404 7559, .ext .unit 2 2 13 1 2 5 0 0 7983, .clamp,
     .ext .unit 2 2 13 1 2 5 0 0 6472, .ext .unit 2 2 13 1 2 5 0 0 6474,
     .ext .unit 2 2 14 1 2 5 0 0 6504, .split 1, .split 2, .split 1, .split 0, .split 3, .split 4,
     .ext .corr 3 1 13 1 2 5 0 0 9264, .ext .corr 3 1 13 1 1 5 0 0 8131, .split 4, .split 5,
     .ext .det 3 1 13 1 2 5 0 0 9704, .split 5, .ext .corr 3 1 13 1 2 5 0 0 9704,
     .ext .unit 3 1 13 1 2 5 0 13616 9704, .ext .unit 3 1 13 1 2 5 0 0 8517,
     .ext .unit 3 1 13 1 2 5 0 0 9458, .ext .unit 3 1 13 1 2 5 0 0 8533,
     .ext .unit 3 1 13 1 2 5 0 0 8557, .ext .unit 3 2 13 1 2 5 0 0 7336]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 5000500, 6250624, 684932, 1741319⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.split 3, .ext .unit 3 1 13 1 1 5 0 15760 7734, .split 3,
     .ext .unit 3 1 13 1 1 10 0 15291 7949, .ext .unit 3 1 14 1 2 10 0 16919 8217]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨95710000, 97140000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 6250624, 7500750, (-371454), 1749288⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .split 4, .split 2, .ext .unit 3 1 13 1 1 5 7880 7880 6172,
     .ext .unit 3 1 13 1 1 5 0 15760 5750, .clamp, .ext .unit 3 1 13 1 1 5 7880 7880 3814, .clamp,
     .empty, .split 4, .splitAt 5 540882, .split 1, .split 0, .split 3, .split 2,
     .ext .unit 2 1 13 1 1 13 6708 6708 5706, .ext .unit 2 1 13 1 1 13 0 0 5166, .clamp, .split 2,
     .clamp, .empty, .ext .unit 2 1 14 1 2 5 0 13832 5389, .ext .unit 3 1 13 1 1 13 0 0 6331,
     .split 3, .ext .unit 3 2 13 1 1 13 0 0 3888, .clamp, .ext .unit 3 2 14 1 2 5 0 0 4064,
     .ext .unit 3 1 14 1 1 5 0 14296 5024, .split 3, .ext .unit 3 1 14 1 1 13 7347 7347 6026,
     .ext .unit 3 1 14 1 1 5 7148 7148 6126]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨94280000, 97140000, 94280000, 95710000, 84998500, 87498750,
   2500250, 5000500, 5000500, 7500750, (-2500250), 1751021⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.clamp, .split 4, .split 3, .split 2, .clamp, .empty, .split 4, .split 3, .split 2, .clamp,
     .ext .unit 2 1 14 1 2 10 0 13597 8097, .splitAt 5 562942, .split 0, .split 4, .split 3,
     .split 2, .clamp, .ext .unit 1 1 14 1 3 10 0 17232 7352, .split 1, .split 0, .splitAt 5 234328,
     .ext .corr 1 1 14 1 3 5 6854 6854 7436, .clamp, .ext .corr 1 1 14 1 3 5 0 13707 7436, .split 5,
     .ext .corr 2 1 14 1 3 5 0 13988 8159, .ext .corr 2 1 14 1 3 5 0 13988 8159, .split 0, .split 5,
     .split 0, .ext .corr 1 2 14 1 3 5 0 13988 6232, .ext .corr 1 2 14 1 3 5 0 13988 6518,
     .ext .unit 1 2 14 1 3 5 0 13988 6372, .ext .unit 2 2 14 1 3 5 0 0 7012, .clamp,
     .ext .unit 1 1 14 1 3 10 0 17232 7458, .clamp, .ext .unit 1 1 14 1 3 5 0 17701 6804, .split 0,
     .split 1, .split 2, .clamp, .ext .unit 2 1 14 1 3 10 0 13754 9039, .split 4,
     .ext .unit 2 1 14 1 3 5 0 0 9223, .ext .unit 2 1 14 1 3 5 0 0 8616,
     .ext .unit 2 2 14 1 3 5 0 0 7676, .ext .unit 3 1 14 1 3 5 0 0 9592,
     .ext .unit 2 1 14 1 2 10 0 16919 7877, .clamp, .ext .unit 2 1 14 1 3 10 0 17232 8467, .clamp,
     .ext .unit 2 1 14 1 2 10 0 16919 6835, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 5000500, 7500750, (-2489926), (-371424)⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 5, .ext .unit 1 3 13 1 2 13 16690 0 6298, .split 4, .split 2, .split 3, .split 1,
     .split 4, .split 0, .ext .unit 1 2 5 1 2 5 15098 0 5175, .split 2, .clamp,
     .ext .corr 2 2 5 1 1 5 12901 0 5746, .ext .unit 2 2 5 1 2 5 15098 0 5521,
     .ext .unit 1 2 5 1 1 5 14964 0 4080, .split 5, .ext .unit 1 3 5 1 2 5 13217 0 3054, .split 4,
     .split 0, .ext .unit 1 3 5 1 1 5 14964 0 3732, .ext .unit 2 3 5 1 1 5 13432 0 4112, .split 2,
     .clamp, .empty, .ext .unit 1 3 13 1 1 5 6774 6774 3942, .clamp, .empty, .split 1, .split 4,
     .split 5, .ext .unit 1 2 13 1 2 13 13483 0 4931, .split 3, .split 4, .split 2,
     .ext .unit 1 2 5 1 2 5 12687 0 5323, .ext .unit 1 2 13 1 2 13 13483 0 5053,
     .ext .unit 1 2 13 1 2 13 13483 0 4523, .split 2, .clamp, .ext .det 1 2 13 1 2 5 13085 0 5177,
     .split 1, .ext .corr 1 0 13 1 3 5 13279 0 5230, .ext .unit 1 2 13 1 3 5 0 0 4481, .split 5,
     .ext .unit 1 2 13 1 2 13 13483 0 3192, .split 2, .split 3,
     .ext .unit 1 2 13 1 2 13 13483 0 3431, .clamp, .empty, .split 3,
     .ext .unit 1 2 13 1 2 13 13483 0 2835, .ext .unit 1 2 13 1 2 5 13085 0 2928, .split 4,
     .split 2, .ext .unit 1 3 13 1 2 5 11337 0 3432, .ext .unit 1 3 13 1 2 13 0 0 2971,
     .ext .unit 1 3 13 1 2 13 0 0 3640, .split 2, .clamp, .empty,
     .ext .unit 1 3 13 1 2 13 14014 0 3798]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 86248624,
   0, 2500250, 5000500, 6250624, (-371424), 1738317⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.split 1, .splitAt 5 568632, .split 3, .split 0, .split 4, .split 5,
     .ext .det 1 2 5 1 1 5 7482 7482 5175, .split 5, .ext .corr 1 2 5 1 1 5 0 14964 5175,
     .ext .unit 1 2 13 1 1 5 0 15760 5175, .split 4, .split 5,
     .ext .corr 1 2 13 1 1 5 7880 7880 4257, .ext .unit 1 2 13 1 1 5 0 15760 4257,
     .ext .unit 1 2 13 1 1 5 7880 7880 3455, .split 4, .split 5,
     .ext .det 2 2 5 1 1 5 6451 6451 5638, .split 5, .split 1, .ext .det 2 0 5 1 1 5 0 12939 5958,
     .ext .corr 2 2 5 1 1 5 0 12901 5298, .split 0, .ext .unit 2 2 13 1 1 5 0 15760 5513,
     .ext .unit 2 2 13 1 1 5 0 15760 5769, .split 2, .clamp, .split 4, .split 1,
     .ext .corr 2 0 13 1 1 5 6669 6669 5205, .ext .unit 2 2 13 1 1 5 6650 6650 4439,
     .ext .unit 2 2 13 1 1 5 6650 6650 4066, .split 1, .split 5,
     .ext .corr 2 0 13 1 1 5 6669 6669 4527, .ext .unit 2 0 13 1 1 5 0 13337 4527,
     .ext .unit 2 2 13 1 1 5 0 0 3629, .clamp, .split 4, .split 2, .clamp, .empty, .split 3,
     .split 4, .split 2, .clamp, .ext .corr 1 2 13 1 2 10 0 12850 5712, .split 5,
     .ext .corr 1 2 13 1 2 5 0 13085 5606, .ext .unit 1 2 6 1 2 10 0 12850 5606, .clamp,
     .ext .unit 1 2 13 1 2 5 0 13085 5077, .clamp, .empty, .clamp, .empty, .split 4,
     .ext .unit 1 2 13 1 1 10 0 15291 5452, .ext .unit 1 2 13 1 1 5 0 13018 4123, .splitAt 5 573484,
     .split 3, .split 0, .split 2, .split 4, .split 1, .split 5,
     .ext .det 1 3 5 1 1 5 6575 6575 4269, .split 4, .ext .corr 1 3 5 1 1 5 0 13151 4568,
     .ext .unit 1 3 5 1 1 5 7482 7482 3938, .split 4, .ext .unit 1 3 5 1 1 5 6575 6575 3795,
     .ext .unit 1 3 5 1 1 5 6575 6575 3013, .split 1, .ext .unit 1 3 13 1 1 5 7880 7880 2625,
     .ext .unit 1 3 13 1 1 5 6774 6774 3258, .split 4, .split 1, .split 5,
     .ext .corr 1 3 5 1 1 5 6575 6575 4000, .split 4, .split 0,
     .ext .corr 1 3 13 1 1 5 0 13549 4240, .ext .corr 1 3 13 1 1 5 0 13549 4428,
     .ext .unit 1 3 13 1 1 5 6774 6774 3626, .ext .unit 1 3 13 1 1 5 0 0 3095,
     .ext .unit 1 3 13 1 1 5 6774 6774 3849, .split 2, .split 4, .split 1, .split 5,
     .ext .det 2 3 5 1 1 5 0 0 4674, .split 4, .ext .corr 2 3 5 1 1 5 0 13432 4984,
     .ext .unit 2 3 5 1 1 5 6716 6716 4331, .ext .unit 2 3 5 1 1 5 0 0 3793, .split 1,
     .ext .unit 2 3 13 1 1 5 6915 6915 2992, .ext .unit 2 3 13 1 1 5 0 0 3590, .split 1,
     .ext .unit 2 3 13 1 1 5 0 0 3575, .ext .unit 2 3 13 1 1 5 0 0 2323, .clamp, .split 4, .split 2,
     .clamp, .empty, .split 0, .split 2, .clamp, .ext .unit 1 3 13 1 2 10 0 13381 3754, .split 1,
     .split 3, .ext .unit 1 3 13 1 2 5 0 11337 3995, .clamp, .empty,
     .ext .unit 1 3 13 1 2 10 0 0 3081, .ext .unit 2 3 13 1 2 10 0 0 4078, .clamp, .empty, .split 4,
     .ext .unit 1 3 6 1 1 10 0 13314 3954, .split 2, .ext .unit 1 3 13 1 1 10 0 13314 2125,
     .ext .unit 1 3 13 1 1 5 5669 5669 3942]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 86248624, 87498750,
   0, 2500250, 5000500, 6250624, (-371424), 1698187⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.split 5, .split 3, .split 0, .split 4, .split 2, .split 5, .split 1,
     .ext .det 1 0 13 1 2 5 6561 6561 5126, .ext .det 1 2 13 1 2 5 6542 6542 4461, .split 5,
     .split 1, .ext .corr 1 0 13 1 2 5 0 13123 5126, .split 2, .ext .corr 1 2 13 1 1 5 0 13018 4534,
     .ext .corr 1 2 13 1 2 5 0 10276 4385, .ext .unit 1 2 13 1 1 5 0 15760 4805, .split 1, .split 5,
     .ext .det 1 0 13 1 2 13 0 0 4840, .split 4, .split 0, .ext .corr 1 0 13 2 2 5 0 13190 5045,
     .ext .corr 1 0 13 2 2 5 0 0 5263, .ext .unit 1 0 13 1 2 5 0 13123 4495,
     .ext .unit 1 2 13 1 2 5 0 0 4134, .split 2, .split 1, .split 4, .split 0,
     .ext .unit 1 0 13 1 1 5 6528 6528 4012, .ext .unit 1 0 13 1 1 5 6528 6528 4213,
     .ext .unit 1 0 13 1 1 13 6727 6727 3193, .ext .unit 1 2 13 1 1 5 5138 5138 2702, .split 1,
     .ext .unit 1 0 13 1 2 13 0 0 3165, .ext .unit 1 2 13 1 2 13 0 0 1944, .split 2, .split 4,
     .split 1, .split 4, .ext .corr 2 0 13 1 2 5 0 0 5890, .ext .unit 2 0 13 1 2 5 0 0 5281,
     .ext .unit 2 2 13 1 2 5 0 0 4895, .ext .unit 2 2 13 1 1 5 0 0 3646,
     .ext .unit 2 2 13 1 2 13 0 0 4139, .split 0, .split 4, .split 2, .split 3, .split 5, .split 4,
     .ext .det 1 2 13 1 2 5 6542 6542 5198, .split 0, .ext .corr 1 2 13 1 2 5 7947 7947 4460,
     .ext .corr 1 2 13 1 2 5 6542 6542 4671, .split 4, .split 1, .split 0,
     .ext .corr 1 0 13 1 2 5 0 15894 5396, .ext .corr 1 0 13 1 2 5 0 15894 5626,
     .ext .unit 1 2 13 1 2 5 0 13085 4868, .ext .unit 1 2 13 1 2 5 0 13085 4563, .clamp, .split 2,
     .clamp, .ext .unit 1 2 13 1 2 10 0 12850 5074, .split 1, .split 4, .split 5,
     .ext .corr 1 0 13 1 2 5 6561 6561 5574, .ext .unit 1 0 13 1 2 10 0 12888 5574,
     .ext .unit 1 0 14 1 2 5 0 13870 4946, .ext .unit 1 2 13 1 2 5 0 0 4570, .split 1, .split 0,
     .split 2, .split 5, .split 4, .ext .corr 1 0 13 1 2 5 0 0 5264,
     .ext .corr 1 0 13 1 2 5 0 0 4613, .split 4, .split 3, .ext .corr 1 0 13 1 2 5 0 13123 5211,
     .ext .unit 1 0 13 1 2 5 0 13123 5330, .ext .unit 1 0 13 1 2 5 0 13123 4613, .split 3,
     .ext .unit 1 0 13 1 2 5 0 0 4747, .ext .unit 1 0 14 1 2 5 0 0 4859,
     .ext .unit 1 0 13 1 2 5 0 0 5107, .ext .unit 1 2 13 1 2 5 0 0 4261, .split 2, .clamp, .split 1,
     .split 4, .ext .unit 1 0 13 1 2 5 0 13123 4230, .ext .unit 1 0 14 1 2 5 6935 6935 3287,
     .ext .unit 1 2 13 1 2 5 5138 5138 2780, .split 1, .split 3, .ext .unit 1 0 13 1 2 5 0 0 3228,
     .ext .unit 1 0 14 1 2 5 0 0 3305, .ext .unit 1 2 14 1 2 5 0 0 2003, .split 2, .split 4,
     .split 1, .split 2, .splitAt 5 172312, .ext .corr 2 0 13 1 2 5 0 0 5852, .split 3, .split 1,
     .ext .unit 2 0 13 1 2 5 0 13404 5949, .ext .unit 2 0 13 1 2 5 0 0 5616,
     .ext .unit 2 0 13 1 2 10 0 13170 5933, .ext .unit 2 0 13 1 2 5 0 0 5718,
     .ext .unit 2 2 13 1 2 5 0 0 5058, .ext .unit 2 2 13 1 2 5 0 0 3768,
     .ext .unit 2 2 13 1 2 5 0 0 4285, .split 5, .split 4, .split 0,
     .ext .unit 1 2 13 1 2 5 0 15894 4711, .ext .unit 2 2 13 1 2 5 0 13366 5175, .split 0,
     .ext .unit 1 2 14 1 1 5 0 17254 2986, .ext .unit 2 2 14 1 1 5 0 14046 3415,
     .ext .unit 1 2 14 1 1 5 0 13765 4178]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 86248624, 87498750,
   0, 2500250, 5000500, 6250624, (-371424), 1698187⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.split 4, .split 2, .split 3, .ext .unit 1 3 13 1 1 5 0 0 3394, .clamp,
     .ext .unit 1 3 13 1 2 5 0 0 3498, .ext .unit 1 3 13 1 2 5 0 0 2971,
     .ext .unit 1 3 13 1 2 5 0 0 3640]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 6250624, 7500750, (-371424), 1746286⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .split 0, .ext .unit 1 3 13 1 1 5 7880 7880 4355,
     .ext .unit 2 3 13 1 1 5 0 15760 4754, .clamp, .empty, .split 2, .split 3,
     .ext .unit 1 3 13 1 1 13 6973 6973 3798, .clamp, .ext .unit 1 3 14 1 1 5 7148 7148 3844,
     .ext .unit 1 3 14 1 1 13 0 0 3361]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 84998500, 87498750,
   0, 2500250, 5000500, 7500750, (-2500250), 1759942⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 3 3 13 1 2 13 14826 0 7363, .split 4, .split 2, .split 1,
     .split 3, .split 4, .ext .unit 3 2 5 1 2 5 15098 0 6557, .ext .unit 3 2 5 1 1 5 13432 0 5103,
     .clamp, .empty, .ext .unit 3 3 5 1 2 5 0 0 3985, .split 1, .ext .unit 3 2 13 1 2 13 0 0 5267,
     .ext .unit 3 3 13 1 2 13 0 0 2830, .split 2, .clamp, .empty, .ext .unit 3 3 13 1 2 13 0 0 4662,
     .split 4, .split 2, .split 1, .split 0, .splitAt 5 551118, .split 3, .split 2, .split 4,
     .split 5, .ext .det 2 2 5 1 1 5 6451 6451 6324, .split 5, .ext .corr 2 2 5 1 1 5 0 12901 6324,
     .ext .corr 2 2 5 1 1 5 0 12901 6324, .split 2, .clamp, .ext .unit 2 2 13 1 1 5 0 13299 5069,
     .ext .unit 2 2 13 1 1 5 0 0 4895, .split 4, .ext .unit 2 2 13 1 1 5 0 0 6090,
     .ext .unit 2 2 13 1 1 5 0 0 4604, .split 2, .clamp, .empty, .split 4,
     .ext .unit 2 2 13 1 2 10 0 0 6317, .clamp, .empty, .split 3,
     .ext .unit 2 2 13 1 1 5 0 13299 5571, .ext .unit 2 2 13 1 1 10 0 13065 5774, .split 3,
     .ext .unit 3 2 13 1 1 5 0 0 6269, .ext .unit 3 2 13 1 1 10 0 0 6548, .split 3,
     .ext .unit 3 3 13 1 1 5 0 0 3929, .ext .unit 3 3 13 1 1 10 0 0 4084, .split 1,
     .ext .unit 3 2 13 1 2 5 0 0 5267, .ext .unit 3 3 13 1 2 5 0 0 2830, .split 2, .clamp, .split 3,
     .ext .unit 3 3 13 1 1 5 0 14361 5334, .clamp, .empty, .ext .unit 3 3 14 1 1 13 0 0 4662]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨94280000, 97140000, 95710000, 97140000, 84998500, 87498750,
   2500250, 5000500, 5000500, 7500750, (-2500250), 1759943⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.clamp, .split 3, .split 2, .clamp, .empty, .split 4, .split 0, .split 2, .clamp, .split 1,
     .ext .unit 1 2 14 1 2 10 0 13597 4768, .ext .unit 1 3 14 1 2 10 0 11337 2480, .split 1,
     .split 0, .split 4, .split 2, .clamp, .ext .unit 1 2 14 1 3 10 0 13754 5043,
     .ext .unit 1 2 14 1 3 10 0 0 4874, .clamp, .ext .unit 1 2 14 1 2 10 0 13597 2895,
     .ext .unit 2 2 14 1 3 10 0 0 4631, .ext .unit 1 3 14 1 3 10 0 0 4900,
     .ext .unit 3 3 14 1 2 10 0 0 4800, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 84998500, 87498750,
   0, 5000500, 7500750, 10001000, (-2500250), 1785026⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.clamp, .split 3, .split 1, .split 4, .split 2, .clamp, .empty,
     .ext .unit 2 1 14 1 1 13 7082 7082 3661, .gram, .gram, .clamp, .empty]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 5000500, 6250624, (-2585967), (-370742)⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.split 5, .ext .unit 1 1 13 1 3 13 17004 0 5495, .split 3, .split 1, .split 4, .split 5,
     .ext .unit 1 1 13 1 3 13 17004 0 6618, .split 0, .split 4,
     .ext .corr 1 1 13 2 3 13 17138 0 6615, .ext .corr 1 1 13 1 2 13 16690 0 6052, .split 5,
     .ext .corr 2 1 13 1 3 13 13640 0 6920, .ext .det 2 1 13 2 2 13 13550 0 6920, .split 5,
     .ext .unit 1 1 13 1 2 13 13202 0 5271, .split 2, .split 0,
     .ext .unit 1 1 13 1 2 13 16690 0 5245, .ext .unit 2 1 13 1 2 13 13483 0 5781, .split 2,
     .ext .unit 1 1 13 1 2 13 13202 0 5146, .ext .unit 1 1 13 1 2 13 13202 0 4872, .split 4,
     .split 5, .ext .unit 1 2 13 1 3 13 13640 0 5516, .split 0, .split 2, .split 4,
     .ext .corr 1 2 13 1 2 13 13483 0 5741, .ext .unit 1 2 13 1 2 13 13483 0 5115, .split 4,
     .ext .corr 1 2 13 2 3 13 0 0 5423, .ext .unit 1 2 13 2 3 13 0 0 4709, .split 2,
     .ext .unit 2 2 13 1 2 13 0 0 5956, .ext .unit 2 2 13 2 3 13 0 0 5595, .split 2,
     .ext .unit 1 2 13 1 2 13 13483 0 4131, .ext .unit 1 2 13 1 2 13 0 0 3480, .split 1, .split 4,
     .split 5, .split 0, .ext .unit 1 1 13 1 3 13 17004 0 6568,
     .ext .unit 2 1 13 1 3 13 17004 0 7200, .split 2, .ext .det 1 1 13 1 3 13 13358 0 7012,
     .split 0, .ext .det 1 1 14 1 3 13 14105 0 6409, .ext .det 2 1 14 1 3 13 0 0 7040, .split 5,
     .ext .unit 1 1 13 1 3 13 17004 0 5469, .split 2, .split 0,
     .ext .corr 1 1 14 1 3 13 18497 0 5424, .ext .corr 2 1 14 1 3 13 14387 0 6007, .split 4,
     .ext .corr 1 1 14 1 3 13 14105 0 5638, .ext .unit 1 1 14 1 3 13 14105 0 4728, .split 0,
     .split 4, .split 5, .ext .unit 1 2 13 1 3 13 17004 0 5454, .split 2, .split 0,
     .ext .corr 1 2 13 1 3 13 13640 0 5500, .ext .corr 1 2 13 1 3 13 13640 0 5753, .split 1,
     .ext .corr 1 2 14 1 3 13 0 0 5574, .ext .corr 1 2 14 1 3 13 0 0 4939, .split 5,
     .ext .unit 1 2 13 1 3 13 13640 0 3722, .split 2, .split 2,
     .ext .unit 1 2 13 1 3 13 13640 0 4171, .ext .unit 1 2 14 1 3 13 10276 0 3883, .split 1,
     .ext .unit 1 2 14 1 3 13 0 0 3813, .ext .unit 1 2 14 1 3 13 0 0 2831, .split 2, .split 4,
     .split 1, .ext .unit 2 2 13 1 3 13 0 0 6494, .ext .unit 2 2 13 1 3 13 0 0 5858,
     .ext .unit 2 2 13 1 3 13 0 0 4546, .ext .unit 2 2 14 1 3 13 0 0 4977]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 1250124, 5000500, 6250624, (-370742), 736564⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.split 1, .split 0, .split 4, .split 5, .split 4, .ext .det 1 1 13 2 2 13 6634 6634 6615,
     .ext .det 1 1 13 2 2 13 6634 6634 6052, .split 5, .split 4,
     .ext .corr 1 1 13 2 2 13 0 16824 6615, .split 2, .ext .corr 1 1 13 2 2 13 0 13269 6215,
     .ext .corr 1 1 14 2 2 13 0 14016 5873, .split 4, .ext .corr 1 1 13 2 2 13 0 16824 6615,
     .ext .unit 1 1 13 2 2 13 0 16824 6052, .split 2, .split 5, .split 0,
     .ext .corr 1 1 13 1 2 13 8345 8345 5125, .ext .corr 1 1 13 1 2 13 8345 8345 5370, .split 4,
     .ext .unit 1 1 13 2 2 13 0 16824 5596, .ext .unit 1 1 14 2 2 13 0 14016 4858, .split 4,
     .split 5, .ext .corr 1 1 13 2 2 13 6634 6634 5166, .split 2, .split 0,
     .ext .unit 1 1 14 2 2 13 0 18318 5161, .ext .unit 1 1 14 2 2 13 0 14016 5410,
     .ext .unit 1 1 14 2 2 13 0 14016 5043, .split 2, .split 1,
     .ext .unit 1 1 14 2 2 13 7008 7008 4777, .ext .unit 1 1 14 2 2 13 0 0 4098,
     .ext .unit 1 1 14 2 2 13 4857 4857 4129, .split 2, .split 4, .split 5,
     .ext .det 2 1 13 2 2 13 6775 6775 7069, .split 5, .ext .corr 2 1 13 2 2 13 0 13550 7069,
     .split 0, .ext .corr 2 1 13 2 2 13 0 13550 6914, .ext .corr 2 1 13 2 2 13 0 13550 7234,
     .split 5, .split 1, .ext .det 2 1 13 1 2 13 6742 6742 6080, .ext .corr 2 1 13 1 2 13 0 0 5464,
     .split 4, .split 0, .ext .unit 2 1 13 2 2 13 0 16824 5996,
     .ext .unit 2 1 13 2 2 13 0 13550 6297, .ext .unit 2 1 14 2 2 13 0 14297 5384, .split 4,
     .split 1, .split 2, .ext .corr 2 1 13 2 2 13 0 0 7098, .ext .corr 2 1 13 2 2 13 0 0 6932,
     .ext .unit 2 1 13 2 2 13 0 0 6486, .split 1, .ext .unit 2 1 14 2 2 13 0 0 5613,
     .ext .unit 2 1 14 2 2 13 0 0 4949, .split 0, .split 2, .split 4, .split 5, .split 1,
     .ext .det 1 2 13 2 2 13 6775 6775 5722, .ext .det 1 2 13 2 2 13 0 0 5145, .split 4, .split 5,
     .ext .corr 1 2 13 2 2 13 0 13550 5741, .ext .corr 1 2 13 2 2 5 0 13152 5741, .split 5,
     .split 0, .ext .corr 1 2 13 2 2 13 0 13550 5002, .ext .corr 1 2 13 2 2 13 0 0 5232,
     .ext .unit 1 2 13 2 2 13 0 13550 5115, .split 1, .split 4, .split 5,
     .ext .corr 1 2 13 1 2 13 0 0 4697, .ext .unit 1 2 13 2 2 13 0 13550 4697,
     .ext .unit 1 2 13 1 2 13 6742 6742 3799, .ext .unit 1 2 13 1 2 13 0 0 3485, .split 4, .split 2,
     .split 4, .split 0, .ext .corr 1 2 13 2 2 13 0 0 5392, .ext .unit 1 2 13 2 2 13 0 0 5630,
     .ext .unit 1 2 13 2 2 13 0 0 4819, .ext .unit 1 2 13 2 2 13 0 0 4982,
     .ext .unit 1 2 14 2 2 13 0 0 3242, .split 2, .split 4, .ext .unit 2 2 13 2 2 13 0 0 5956,
     .ext .unit 2 2 13 1 2 13 0 0 4379, .ext .unit 2 2 14 2 2 13 0 0 4782]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 5000500, 5625562, (-370742), 736564⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.split 2, .split 5, .split 3, .split 4, .ext .det 1 1 13 1 3 5 6480 6480 6896,
     .ext .det 1 1 13 1 2 13 6601 6601 6352, .split 4, .split 5,
     .ext .det 1 1 14 1 3 5 6854 6854 7079, .split 5, .ext .det 1 1 14 1 3 5 6854 6854 7079,
     .split 0, .ext .corr 1 1 14 1 3 5 0 13707 6932, .ext .corr 1 1 14 1 3 5 0 13707 7233, .split 5,
     .ext .det 1 1 14 1 3 5 6854 6854 6520, .split 2, .ext .corr 1 1 14 1 3 5 6854 6854 6594,
     .split 0, .ext .corr 1 1 14 1 3 5 8851 8851 6300, .ext .corr 1 1 14 1 3 5 6854 6854 6591,
     .split 3, .split 5, .split 4, .ext .corr 1 1 14 1 2 5 0 13551 6896,
     .ext .corr 1 1 14 1 2 5 0 17388 6352, .ext .unit 1 1 14 1 2 5 0 17388 6634, .split 5, .split 4,
     .split 3, .ext .corr 1 1 14 1 3 5 0 13707 7026, .ext .corr 1 1 14 1 3 5 0 17701 7137, .split 3,
     .ext .corr 1 1 14 1 2 5 0 17388 6471, .ext .unit 1 1 14 1 3 5 0 17701 6573,
     .ext .unit 1 1 14 1 3 5 0 17701 6809, .split 5, .split 3, .split 5,
     .ext .det 1 1 14 1 3 13 14105 0 6329, .split 4, .split 1,
     .ext .det 1 1 14 2 3 13 7086 7086 6865, .ext .det 1 1 14 2 3 13 7086 7086 6371, .split 1,
     .ext .corr 1 1 14 1 3 13 7053 7053 6274, .ext .corr 1 1 14 1 3 13 7053 7053 5736, .split 4,
     .split 5, .ext .det 1 1 14 1 3 5 6854 6854 6811, .split 1, .split 3,
     .ext .det 1 1 14 1 3 5 6854 6854 7004, .split 2, .ext .corr 1 1 14 1 3 5 6854 6854 7193,
     .ext .corr 1 1 14 1 3 5 6854 6854 7051, .split 2, .ext .corr 1 1 14 1 3 5 6854 6854 6626,
     .ext .corr 1 1 14 1 3 5 0 0 6473, .split 5, .ext .corr 1 1 14 1 3 13 14105 0 6182, .split 1,
     .split 2, .ext .corr 1 1 14 1 3 5 6854 6854 6541, .split 1,
     .ext .corr 1 1 14 1 3 13 7053 7053 6494, .ext .corr 1 1 14 1 3 13 0 0 6225, .split 2,
     .ext .corr 1 1 14 1 3 5 6854 6854 5993, .ext .corr 1 1 14 1 3 13 0 0 5798, .split 3, .split 5,
     .split 4, .split 1, .ext .corr 1 1 14 2 3 5 0 13774 6865, .ext .corr 1 1 14 2 3 5 0 13774 6371,
     .split 1, .ext .corr 1 1 14 2 3 13 0 14172 6274, .split 0,
     .ext .corr 1 1 14 2 3 13 0 14172 5607, .ext .corr 1 1 14 2 3 13 0 0 5871, .split 4, .split 1,
     .ext .corr 1 1 14 2 3 5 0 13774 6865, .ext .corr 1 1 14 2 3 5 0 13774 6371,
     .ext .unit 1 1 14 2 2 5 0 13618 6011, .split 4, .split 5, .split 1, .split 5, .split 0,
     .ext .corr 1 1 14 1 3 5 0 13707 6910, .ext .corr 1 1 14 1 3 5 0 13707 7219,
     .ext .corr 1 1 14 1 3 5 0 17701 7061, .split 2, .ext .corr 1 1 14 1 3 5 0 13707 6626, .split 1,
     .ext .corr 1 1 14 2 3 5 0 0 6605, .ext .corr 1 1 14 2 3 5 0 0 6338, .split 0,
     .ext .unit 1 1 14 2 3 5 0 17835 6664, .ext .unit 1 1 14 2 3 5 0 17835 6965, .split 5, .split 2,
     .split 1, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 6396, .ext .corr 1 1 14 1 3 5 0 13707 6694,
     .ext .unit 1 1 14 1 3 5 0 13707 5993, .split 3, .split 1, .ext .corr 1 1 14 1 3 5 0 13707 6309,
     .ext .unit 1 1 14 1 3 5 0 0 5751, .ext .unit 1 1 14 1 3 5 0 13707 6141,
     .ext .unit 1 1 14 1 3 5 0 13707 6182]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 5625562, 6250624, (-370742), 736564⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.split 2, .split 5, .split 4, .split 3, .split 0, .ext .corr 1 1 14 1 2 13 6974 6974 5591,
     .ext .corr 1 1 14 1 2 13 6974 6974 5853, .split 5, .ext .corr 1 1 14 1 3 5 6854 6854 5871,
     .split 1, .ext .corr 1 1 14 1 3 5 8851 8851 6154, .split 2,
     .ext .corr 1 1 14 1 2 5 6775 6775 5671, .ext .corr 1 1 14 1 3 5 6854 6854 5469, .split 3,
     .split 4, .ext .corr 1 1 14 1 2 13 6974 6974 5168, .ext .unit 1 1 14 1 2 13 6974 6974 4751,
     .clamp, .split 0, .ext .unit 1 1 14 1 2 13 9092 9092 4965,
     .ext .unit 1 1 14 1 2 13 9092 9092 5234, .split 4, .split 3,
     .ext .unit 1 1 14 1 2 5 0 17388 5719, .ext .unit 1 1 14 1 2 5 0 17388 5871,
     .ext .unit 1 1 14 1 2 5 0 17388 5024, .split 4, .split 3, .split 5, .split 1,
     .ext .corr 1 1 14 1 3 13 7053 7053 5582, .split 2, .ext .corr 1 1 14 1 3 13 0 0 5100,
     .ext .corr 1 1 14 1 3 13 0 0 4846, .split 2, .ext .unit 1 1 14 1 2 13 0 13949 5405,
     .ext .unit 1 1 14 2 2 13 0 14016 5164, .split 5, .split 2, .split 5,
     .ext .corr 1 1 14 1 3 13 7053 7053 5556, .split 1, .split 0,
     .ext .corr 1 1 14 1 3 13 7053 7053 5713, .ext .corr 1 1 14 1 3 13 0 0 6000,
     .ext .unit 1 1 14 1 3 13 4857 4857 5242, .split 1, .split 4,
     .ext .corr 1 1 14 1 3 13 7053 7053 5820, .ext .unit 1 1 14 1 3 13 7053 7053 5415,
     .ext .unit 1 1 14 1 3 13 0 0 4985, .split 0, .ext .unit 1 1 14 1 3 5 0 17701 5302,
     .ext .unit 1 1 14 1 3 5 0 13707 5581, .split 3, .split 2,
     .ext .unit 1 1 14 1 2 13 6974 6974 4554, .ext .unit 1 1 14 1 2 13 6974 6974 4228, .split 2,
     .ext .unit 1 1 14 1 3 13 7053 7053 4681, .ext .unit 1 1 14 1 3 13 7053 7053 4351]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88748874,
   1250124, 2500250, 5000500, 6250624, (-370742), 736564⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.split 2, .split 4, .split 5, .split 3, .split 4, .ext .det 2 1 13 1 3 5 6621 6621 7522,
     .ext .det 2 1 13 1 2 13 6742 6742 6954, .split 1, .split 5,
     .ext .det 2 1 14 1 3 5 6994 6994 7736, .split 0, .split 4,
     .ext .det 2 1 14 1 3 5 6994 6994 7823, .ext .corr 2 1 14 1 3 5 6994 6994 7263,
     .ext .corr 2 1 14 1 3 5 0 0 7931, .split 2, .ext .corr 2 1 14 1 3 5 0 0 7260,
     .ext .corr 2 1 14 1 3 5 0 0 7117, .split 3, .split 5, .split 4,
     .ext .corr 2 1 14 1 2 5 0 13832 7522, .ext .corr 2 1 14 1 2 5 0 13832 6954, .split 4,
     .ext .corr 2 1 14 2 2 5 0 13899 7522, .ext .unit 2 1 14 1 2 5 0 13832 6954, .split 5, .split 4,
     .split 5, .ext .corr 2 1 14 1 3 5 0 13988 7751, .ext .corr 2 1 14 1 3 5 0 13988 7751, .split 5,
     .split 0, .ext .corr 2 1 14 1 3 5 0 13988 6991, .ext .corr 2 1 14 1 3 5 0 13988 7351,
     .ext .unit 2 1 14 1 3 5 0 13988 7165, .split 0, .ext .unit 2 1 14 1 3 5 0 17701 7289,
     .ext .unit 2 1 14 1 3 5 0 13988 7658, .split 1, .split 3, .split 5, .split 2,
     .ext .corr 2 1 14 1 2 13 7115 7115 6337, .ext .corr 2 1 14 1 2 13 0 0 6126, .split 2,
     .ext .unit 2 1 14 1 2 5 0 13832 6337, .ext .unit 2 1 14 1 2 13 0 14230 6126, .split 4,
     .split 5, .split 0, .ext .corr 2 1 14 1 3 5 6994 6994 6619, .ext .corr 2 1 14 1 3 5 0 0 6973,
     .ext .unit 2 1 14 1 2 5 0 13832 6791, .split 2, .ext .unit 2 1 14 1 2 5 6916 6916 6142,
     .ext .unit 2 1 14 1 2 5 0 0 5904, .split 2, .split 3, .ext .unit 2 1 14 1 2 13 0 0 5714,
     .ext .unit 2 1 7 1 2 5 0 0 5884, .ext .unit 2 1 14 1 2 13 0 0 5558, .split 4, .split 1,
     .split 0, .split 2, .split 5, .ext .corr 2 1 14 1 3 13 0 0 7217, .split 3, .split 4,
     .ext .corr 2 1 14 2 3 5 0 0 7402, .ext .corr 2 1 14 2 2 5 0 0 6812, .split 4, .split 3,
     .ext .corr 2 1 14 2 3 5 0 0 7565, .ext .unit 2 1 14 1 3 5 0 0 7706,
     .ext .unit 2 1 14 1 3 5 0 0 7024, .split 3, .ext .unit 2 1 14 2 3 13 0 0 6954,
     .ext .unit 2 1 14 1 3 5 0 0 7179, .ext .unit 2 1 14 1 3 5 0 0 7498,
     .ext .unit 2 1 14 1 3 5 0 0 6756, .split 3, .ext .unit 2 1 14 1 2 13 0 0 5434,
     .ext .unit 2 1 14 1 3 13 0 0 5612]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 87498750, 88748874,
   1250124, 2500250, 5000500, 6250624, (-370742), 736564⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 0, .split 2, .split 4, .split 1, .split 5, .split 3, .split 2,
     .ext .det 1 2 13 1 2 5 6542 6542 5922, .ext .corr 1 2 13 1 3 13 0 0 5767, .split 4, .split 2,
     .ext .corr 1 2 14 1 3 5 6994 6994 6365, .ext .corr 1 2 14 1 3 5 0 0 6229, .split 2,
     .ext .corr 1 2 14 1 3 5 6994 6994 5757, .ext .corr 1 2 14 1 3 5 0 0 5584, .split 3, .split 5,
     .split 4, .ext .corr 1 2 14 1 2 5 0 13832 6139, .ext .corr 1 2 14 1 2 5 0 13832 5529,
     .ext .unit 1 2 14 1 2 5 0 13832 5846, .split 4, .split 5, .split 2,
     .ext .corr 1 2 14 1 3 5 0 13988 6365, .ext .corr 1 2 14 1 3 5 0 13988 6229,
     .ext .unit 1 2 14 1 3 5 0 13988 6299, .ext .unit 1 2 14 1 2 5 0 13832 5673, .split 0, .split 2,
     .split 3, .split 5, .ext .corr 1 2 13 1 2 5 0 0 5222, .split 4, .split 1,
     .ext .corr 1 2 14 1 2 5 0 13832 5673, .ext .unit 1 2 14 1 2 5 0 0 5385,
     .ext .unit 1 2 14 1 2 5 0 0 4883, .split 4, .split 5, .ext .corr 1 2 14 1 3 5 0 0 5667,
     .ext .unit 1 2 14 1 3 5 0 13988 5667, .ext .unit 1 2 14 1 3 5 0 0 5003,
     .ext .unit 1 2 14 1 3 5 0 0 5110, .ext .unit 1 2 14 1 3 5 0 0 5442, .split 1, .split 4,
     .split 5, .split 2, .split 3, .ext .corr 1 2 14 1 2 13 0 0 4908, .clamp,
     .ext .unit 1 2 14 1 3 5 6994 6994 5034, .ext .unit 1 2 14 1 3 13 0 0 4738,
     .ext .unit 1 2 14 1 2 5 0 13832 4855, .split 3, .ext .unit 1 2 14 1 2 13 7115 7115 3882,
     .ext .unit 1 2 14 1 2 5 6916 6916 3983, .split 3, .ext .unit 1 2 14 1 2 13 0 0 3560,
     .ext .unit 1 2 14 1 2 5 0 0 3651, .split 4, .split 2, .split 1, .split 4, .split 3, .split 5,
     .ext .det 1 2 14 1 3 13 0 0 5917, .ext .unit 1 2 14 2 3 5 0 0 5917,
     .ext .unit 1 2 14 1 3 5 0 0 6079, .ext .unit 1 2 14 1 3 5 0 0 5311,
     .ext .unit 1 2 14 1 3 5 0 0 5041, .ext .unit 1 2 14 2 3 13 0 0 5164, .split 1,
     .ext .unit 1 2 14 1 3 13 0 0 3813, .ext .unit 1 2 14 1 3 13 0 0 2831, .split 2, .split 4,
     .split 3, .ext .unit 2 2 14 1 2 5 0 0 6103, .ext .unit 2 2 14 1 3 5 0 0 6285,
     .ext .unit 2 2 14 1 2 5 0 0 4546, .ext .unit 2 2 14 1 3 13 0 0 4977]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 5000500, 6250624, 736564, 1843872⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 2, .ext .unit 1 1 13 2 2 5 0 16028 6250, .split 0,
     .ext .unit 1 1 14 2 2 13 0 18318 5661, .ext .unit 2 1 14 2 2 13 0 14297 6204, .split 0,
     .ext .unit 1 1 14 2 2 13 0 18318 4365, .ext .unit 2 1 14 2 2 13 0 14297 4871,
     .ext .unit 1 1 14 2 2 5 0 17522 5422, .split 4, .split 4, .split 3,
     .ext .unit 1 1 7 2 2 5 0 17522 6542, .ext .unit 1 1 14 2 3 5 0 17835 6731,
     .ext .unit 1 1 14 2 2 5 0 17522 5987, .split 0, .ext .unit 1 1 14 1 2 5 0 17388 4518,
     .ext .unit 2 1 14 1 2 5 0 17388 5066]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 6250624, 7500750, (-2742028), 1852763⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 1 1 13 1 3 14 14105 0 5556, .split 4, .split 1, .split 2,
     .split 0, .ext .unit 1 1 13 1 2 13 16690 0 3398, .ext .unit 2 1 13 1 2 13 13483 0 3930,
     .split 4, .ext .unit 1 1 14 1 3 13 14105 0 3440, .ext .unit 1 1 14 1 2 14 7348 7348 4191,
     .ext .unit 1 2 14 1 2 13 14230 0 4256, .ext .unit 1 1 14 1 2 14 14696 0 4044, .split 3,
     .split 5, .split 4, .split 1, .split 2, .split 4, .split 0,
     .ext .unit 1 1 14 1 2 13 9092 9092 3934, .ext .unit 2 1 14 1 2 13 7115 7115 4449,
     .ext .unit 1 1 14 1 2 13 6974 6974 2904, .split 4, .split 1,
     .ext .unit 1 1 14 1 2 13 6974 6974 3833, .ext .unit 1 1 14 1 2 13 0 0 2884,
     .ext .unit 1 1 14 1 2 13 0 0 4191, .ext .unit 1 2 14 1 2 13 5138 5138 4256,
     .ext .unit 1 1 7 1 1 13 6941 6941 4044, .ext .unit 1 1 14 2 1 13 0 13949 5556, .clamp,
     .split 1, .split 0, .split 4, .split 2, .split 4, .split 0,
     .ext .unit 1 1 14 1 2 13 9092 9092 3943, .ext .unit 1 1 14 1 2 13 9092 9092 4199,
     .ext .unit 1 1 14 1 2 13 6974 6974 2726, .split 4, .split 3,
     .ext .unit 1 1 14 1 2 13 6974 6974 3202, .ext .unit 1 1 14 1 2 13 6974 6974 3293,
     .ext .unit 1 1 16 1 2 13 7852 7852 4052, .split 2, .ext .unit 1 1 16 1 2 13 7852 7852 3685,
     .ext .unit 1 1 16 1 2 13 0 0 2821, .split 4, .split 2, .split 4, .split 5,
     .ext .unit 2 1 14 1 2 13 7115 7115 4623, .ext .unit 2 1 14 1 2 5 6916 6916 4623,
     .ext .unit 2 1 14 1 2 13 0 0 3307, .ext .unit 2 1 14 1 2 13 0 0 3018, .split 2,
     .ext .unit 2 1 16 1 2 13 0 0 4181, .ext .unit 2 1 16 1 2 13 0 0 3358, .split 2, .split 0,
     .clamp, .ext .unit 1 2 14 1 2 13 5138 5138 4161, .ext .unit 2 2 14 1 2 13 0 0 4624,
     .ext .unit 1 2 16 1 2 13 0 0 3785]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 5000500, 7500750, (-2830936), (-413334)⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.split 4, .split 1, .split 5, .split 5, .ext .unit 1 1 13 1 10 14 18782 0 5118, .split 2,
     .ext .unit 1 1 13 1 10 14 14248 0 5405, .split 4, .ext .unit 1 1 13 1 10 14 14248 0 5703,
     .ext .unit 1 1 14 1 10 14 14995 0 3573, .split 0, .split 3, .split 2, .split 4, .split 5,
     .ext .unit 1 1 13 2 3 14 14172 0 5808, .split 5, .split 1,
     .ext .corr 1 1 13 2 3 13 13425 0 6065, .ext .unit 1 1 13 2 3 13 13425 0 5540, .split 0,
     .ext .corr 1 1 13 2 3 13 13425 0 5681, .ext .corr 1 1 13 2 3 13 0 0 5941, .split 4,
     .ext .unit 1 1 13 2 3 14 14172 0 4621, .ext .unit 1 1 13 1 3 14 0 0 3539, .split 4, .split 2,
     .split 3, .ext .unit 1 1 13 2 3 14 0 0 5447, .ext .unit 1 1 13 2 3 14 0 0 5501,
     .ext .unit 1 1 13 2 3 14 0 0 5201, .ext .unit 1 1 14 2 3 14 0 0 3230, .split 2, .split 4,
     .split 5, .split 3, .ext .unit 1 1 13 1 10 13 13501 0 5956,
     .ext .unit 1 1 14 1 10 13 14248 0 6138, .split 4, .ext .det 1 1 14 1 3 13 14105 0 6376,
     .ext .corr 1 1 14 1 3 13 14105 0 5667, .split 4, .split 2,
     .ext .unit 1 1 14 1 3 13 14105 0 4956, .ext .unit 1 1 14 1 3 13 0 0 4639,
     .ext .unit 1 1 14 1 3 13 9713 0 3678, .split 4, .split 1, .split 0, .split 5, .split 2,
     .ext .unit 1 1 14 1 10 13 14248 0 5833, .split 3, .ext .unit 1 1 14 2 10 14 0 0 5494,
     .ext .unit 1 1 14 1 10 13 0 0 5677, .split 3, .ext .corr 1 1 14 2 10 13 0 0 5627,
     .ext .det 1 1 14 1 10 13 0 0 5810, .ext .unit 1 1 14 1 10 13 0 0 6003,
     .ext .unit 1 1 14 1 10 13 0 0 5264, .split 2, .ext .unit 1 1 14 1 3 13 0 0 3635,
     .ext .unit 1 1 14 1 10 14 0 0 3064, .split 2, .split 4, .split 3,
     .ext .unit 2 1 13 2 3 13 0 0 6379, .ext .unit 2 1 14 1 10 13 0 0 6666,
     .ext .unit 2 1 14 1 3 13 0 0 4742, .split 4, .ext .unit 2 1 14 2 10 13 0 0 6013,
     .ext .unit 2 1 14 1 3 14 0 0 3881, .split 2, .split 4, .ext .unit 1 2 13 1 3 13 0 0 4955,
     .ext .unit 1 2 13 1 3 14 0 0 2573, .ext .unit 1 2 13 2 10 14 0 0 4379, .split 1, .split 4,
     .split 2, .ext .unit 1 1 14 1 3 14 14852 0 4501, .ext .unit 1 1 14 1 3 14 0 0 3814,
     .ext .unit 1 1 14 1 3 14 0 0 1876, .ext .unit 1 2 14 1 3 14 0 0 3020]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   0, 2500250, 5000500, 6250624, (-413334), 1967825⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.split 3, .split 5, .split 4, .split 5, .split 1, .ext .det 1 1 14 2 3 13 0 0 6065,
     .ext .det 1 1 14 2 3 13 0 0 5540, .split 1, .split 4, .split 5,
     .ext .corr 1 1 14 2 3 13 0 0 6379, .ext .corr 1 1 14 2 2 13 0 14016 6379, .splitAt 5 438654,
     .ext .corr 1 1 14 2 2 13 0 0 5723, .ext .unit 1 1 14 2 2 13 0 14016 5723, .split 4,
     .ext .corr 1 1 14 2 3 13 0 0 5879, .ext .unit 1 1 14 2 2 13 0 0 5167, .split 2, .split 4,
     .split 1, .ext .unit 1 1 14 2 2 13 0 0 5076, .ext .unit 1 1 14 2 2 13 0 0 4445,
     .ext .unit 1 1 14 2 2 13 0 0 3753, .ext .unit 1 1 14 2 2 13 0 0 3931, .split 4, .split 3,
     .ext .unit 1 1 14 3 2 13 0 14172 5788, .ext .unit 1 1 14 2 2 13 0 14016 5842,
     .ext .unit 1 1 14 2 2 13 0 14016 4123, .split 4, .splitAt 5 560620, .split 1, .split 0,
     .split 2, .split 3, .split 5, .ext .det 1 1 14 2 3 13 0 0 6179, .split 4, .split 5,
     .ext .corr 1 1 14 2 3 13 0 0 6488, .ext .corr 1 1 14 2 3 13 0 14172 6488, .split 1,
     .ext .corr 1 1 14 2 3 13 0 0 5973, .ext .corr 1 1 14 2 3 13 0 0 5709, .split 5, .split 4,
     .ext .det 1 1 14 1 3 13 0 0 6679, .ext .corr 1 1 14 1 3 13 0 0 6014, .split 4, .split 5,
     .split 1, .ext .corr 1 1 14 2 3 5 0 0 6802, .ext .corr 1 1 14 2 3 5 0 0 6553, .split 1,
     .ext .corr 1 1 14 2 3 5 0 13774 6802, .ext .corr 1 1 14 2 3 5 0 13774 6553, .split 2, .split 5,
     .ext .corr 1 1 14 1 3 13 0 0 6067, .ext .unit 1 1 14 2 3 5 0 13774 6067,
     .ext .unit 1 1 14 2 3 13 0 0 5960, .split 4, .split 3, .ext .corr 1 1 14 2 3 13 0 0 6310,
     .split 4, .split 5, .ext .det 1 1 14 2 3 13 0 0 6663, .ext .corr 1 1 14 2 3 13 0 0 6663,
     .ext .unit 1 1 14 2 3 13 0 0 6335, .split 3, .ext .unit 1 1 14 2 3 13 0 0 5615,
     .ext .unit 1 1 14 2 3 13 0 0 5787, .split 2, .split 4, .split 3,
     .ext .corr 1 1 14 2 3 13 0 0 6776, .ext .corr 1 1 14 2 3 13 0 0 6988,
     .ext .unit 1 1 14 2 3 13 0 0 6207, .ext .unit 1 1 14 2 3 13 0 0 6352, .split 2, .split 4,
     .split 3, .ext .corr 1 1 14 2 3 13 0 0 6120, .ext .unit 1 1 14 2 3 13 0 0 6303,
     .ext .unit 1 1 14 2 3 13 0 0 5489, .ext .unit 1 1 14 2 3 13 0 0 5645, .split 5, .split 4,
     .split 5, .split 3, .split 2, .ext .unit 1 1 14 2 3 13 0 14172 6380,
     .ext .unit 1 1 14 2 3 13 0 14172 6195, .split 0, .ext .unit 1 1 14 2 3 5 0 17835 6336,
     .ext .unit 1 1 14 2 3 5 0 13774 6637, .ext .unit 1 1 14 2 3 5 0 13774 6376, .split 1,
     .ext .unit 1 1 14 2 3 13 0 14172 5950, .ext .unit 1 1 14 2 3 13 0 0 5369,
     .ext .unit 1 1 16 2 3 5 0 15530 6037, .clamp, .split 2, .split 4, .split 5, .split 3,
     .ext .unit 1 1 14 2 3 13 0 0 4890, .ext .unit 1 1 14 1 3 13 0 0 5037,
     .ext .unit 1 1 16 2 3 13 0 15928 4956, .ext .unit 1 1 14 1 3 13 0 0 3899, .split 3,
     .ext .unit 1 1 14 2 3 13 0 0 4032, .split 3, .ext .unit 1 1 16 2 3 13 0 0 4122,
     .ext .unit 1 1 16 1 3 13 0 0 4199]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   0, 2500250, 5000500, 6250624, (-413334), 1967825⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.clamp, .split 3, .split 4, .split 2, .split 3, .ext .unit 1 1 14 3 2 13 0 0 5447,
     .ext .unit 1 1 14 2 3 13 0 0 5501, .ext .unit 1 1 14 3 3 13 0 0 5201,
     .ext .unit 1 1 14 2 2 13 0 0 3230, .clamp, .split 4, .split 2, .split 1, .split 0, .split 1,
     .split 3, .ext .unit 1 1 14 2 3 13 0 0 5883, .split 4, .splitAt 5 433160,
     .ext .corr 1 1 14 2 3 13 0 0 6434, .ext .unit 1 1 16 2 3 5 0 0 6434,
     .ext .unit 1 1 16 2 3 13 0 0 5674, .ext .unit 1 1 14 2 3 13 0 0 5696,
     .ext .unit 1 1 14 2 3 13 0 0 6127, .ext .unit 1 1 14 2 3 13 0 0 5400, .split 3,
     .ext .unit 1 1 14 2 3 13 0 0 5347, .splitAt 5 455190, .ext .unit 1 1 16 2 10 13 0 0 5529,
     .ext .unit 1 1 16 2 3 13 0 0 5529, .clamp, .split 2, .split 3,
     .ext .unit 1 1 16 2 3 13 0 0 3583, .ext .unit 1 1 16 2 3 13 0 0 3700,
     .ext .unit 1 1 16 2 3 13 0 0 3064]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88748874, 89999000,
   0, 2500250, 5000500, 6250624, (-413334), 1982993⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.split 2, .split 4, .split 3, .ext .unit 2 1 14 2 2 13 0 0 6379, .clamp,
     .ext .unit 2 1 14 2 3 13 0 0 6666, .ext .unit 2 1 14 2 2 13 0 0 4742, .split 4,
     .ext .unit 2 1 14 2 3 13 0 0 6013, .ext .unit 2 1 16 2 3 13 0 0 3881]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 88748874, 89999000,
   0, 2500250, 5000500, 6250624, (-413334), 1995324⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.split 2, .split 4, .split 3, .ext .unit 1 2 14 2 2 13 0 0 4883,
     .ext .unit 1 2 14 2 3 13 0 0 5083, .ext .unit 1 2 14 2 2 13 0 0 2573, .split 4,
     .ext .unit 1 2 14 2 3 13 0 0 4379, .ext .unit 1 2 16 2 3 13 0 0 4423]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 6250624, 7500750, (-413334), 2003354⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.clamp, .split 1, .split 4, .split 2, .split 2, .ext .unit 1 1 14 2 2 13 0 0 4501,
     .ext .unit 1 1 16 2 2 13 0 0 4184, .split 0, .ext .unit 1 1 16 2 2 13 0 0 3547,
     .ext .unit 2 1 16 2 2 13 0 0 4077, .split 0, .ext .unit 1 1 16 1 2 13 0 0 1206,
     .ext .unit 2 1 16 1 2 14 0 0 2005, .split 2, .ext .unit 1 2 16 1 2 13 0 0 3020,
     .ext .unit 1 2 16 2 2 13 0 0 1903]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 89999000,
   0, 2500250, 7500750, 10001000, (-2830936), 2092592⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.split 1, .gram, .gram]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88123812,
   2500250, 3750374, 5000500, 6250624, (-1250124), 1195664⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.split 4, .splitAt 5 217182, .split 3, .splitAt 5 (-203940), .split 1,
     .ext .det 1 1 14 1 3 5 13707 0 7327, .ext .det 1 1 14 1 3 5 13707 0 6796, .split 4, .split 1,
     .split 5, .split 0, .ext .det 1 1 14 1 3 5 8851 8851 7433,
     .ext .corr 1 1 14 1 3 5 6854 6854 7774, .split 3, .ext .corr 1 1 14 1 3 5 0 13707 7520,
     .ext .corr 1 1 14 1 3 5 0 17701 7685, .split 5, .split 0,
     .ext .corr 1 1 14 1 3 5 6854 6854 6928, .ext .corr 1 1 14 1 3 5 6854 6854 7251, .split 2,
     .ext .corr 1 1 14 1 3 5 0 13707 7144, .split 0, .ext .corr 1 1 14 1 3 5 0 13707 6866,
     .ext .corr 1 1 14 1 3 5 0 13707 7188, .split 3, .split 5,
     .ext .corr 1 1 14 1 3 5 6854 6854 6696, .split 1, .ext .corr 1 1 14 1 3 5 8851 8851 6964,
     .ext .corr 1 1 14 1 3 5 0 13707 6418, .clamp, .split 4, .ext .corr 1 1 14 1 3 5 0 17701 6998,
     .clamp, .ext .unit 1 1 14 1 3 5 0 13707 6683, .clamp, .split 4, .split 3, .split 4, .split 0,
     .ext .corr 1 1 14 1 3 5 0 17701 7579, .ext .corr 1 1 14 1 3 5 0 17701 7946, .clamp,
     .ext .corr 1 1 14 1 3 5 0 13707 7477, .clamp, .empty, .clamp, .empty, .split 5, .split 3,
     .split 4, .split 3, .split 5, .ext .corr 1 1 14 1 3 5 0 17701 7270,
     .ext .unit 1 1 14 1 3 5 0 13707 7270, .ext .unit 1 1 14 1 3 5 0 17701 7429,
     .ext .unit 1 1 14 1 3 5 0 17701 6766, .split 4, .ext .unit 1 1 14 1 3 10 0 17232 7728,
     .ext .unit 1 1 14 1 3 5 0 13707 7118, .ext .unit 1 1 14 1 3 10 0 17232 7234, .clamp, .split 3,
     .split 4, .split 0, .ext .unit 1 1 14 1 3 5 0 17701 5944, .ext .unit 1 1 14 1 3 5 0 17701 6249,
     .clamp, .ext .unit 1 1 14 1 2 5 6775 6775 5289, .clamp, .ext .unit 1 1 16 1 3 5 0 15463 6007]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3750374, 5000500, 5625562, (-1250124), (-66302)⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.split 5, .ext .corr 1 1 14 1 10 5 17986 0 6948, .split 3, .split 4, .split 5,
     .ext .det 1 1 14 1 10 5 6925 6925 7089, .split 5, .ext .corr 1 1 14 1 3 5 13707 0 7089,
     .split 2, .split 0, .ext .corr 1 1 14 1 3 5 6854 6854 6996,
     .ext .corr 1 1 14 1 3 5 6854 6854 7328, .split 4, .ext .corr 1 1 14 1 3 5 6854 6854 7169,
     .ext .corr 1 1 14 1 3 5 6854 6854 6856, .split 5, .ext .det 1 1 14 1 3 5 13707 0 6434,
     .split 1, .split 2, .ext .corr 1 1 14 1 3 5 6854 6854 6805, .split 0,
     .ext .corr 1 1 14 1 3 5 6854 6854 6467, .ext .corr 1 1 14 1 3 5 0 0 6797, .split 2,
     .ext .corr 1 1 14 1 3 5 0 0 6232, .ext .corr 1 1 14 1 3 5 0 0 6038, .clamp, .split 4, .split 5,
     .ext .corr 1 1 14 1 10 5 13849 0 7489, .split 1, .split 3, .split 2, .clamp,
     .ext .corr 1 1 14 1 10 5 6925 6925 7713, .ext .corr 1 1 14 1 10 5 6925 6925 7583, .clamp,
     .split 2, .clamp, .empty, .split 0, .ext .corr 1 1 14 1 10 5 6925 6925 7637,
     .ext .corr 1 1 14 1 10 5 0 0 8050, .split 2, .clamp, .split 3,
     .ext .corr 1 1 14 1 10 5 0 0 7159, .clamp, .empty, .ext .corr 1 1 14 1 10 5 0 0 7127, .clamp,
     .split 3, .split 2, .clamp, .empty, .split 1, .split 0,
     .ext .corr 1 1 14 1 10 5 6925 6925 6726, .ext .corr 1 1 14 1 10 5 0 0 7090,
     .ext .unit 1 1 14 1 10 5 0 0 6285, .clamp, .empty]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3125312, 5000500, 5625562, (-66302), 525574⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.split 4, .split 5, .split 1, .split 2, .split 3, .split 0,
     .ext .corr 1 1 14 1 3 5 6854 6854 7174, .ext .corr 1 1 14 1 3 5 6854 6854 7506, .split 4,
     .ext .corr 1 1 14 1 3 5 6854 6854 7649, .ext .corr 1 1 14 1 3 5 6854 6854 7360, .split 0,
     .split 3, .split 1, .ext .corr 1 1 14 1 3 5 6854 6854 7160, .ext .corr 1 1 14 1 3 5 0 0 6907,
     .split 4, .ext .corr 1 1 14 1 3 5 6854 6854 7349, .ext .corr 1 1 14 1 3 5 6854 6854 7046,
     .ext .corr 1 1 14 1 3 5 0 0 7456, .split 0, .split 2, .split 5,
     .ext .corr 1 1 14 1 3 5 6854 6854 6732, .ext .corr 1 1 14 1 3 5 0 13707 6732,
     .ext .corr 1 1 14 1 3 5 0 0 6583, .ext .corr 1 1 14 1 3 5 0 0 6983, .split 2, .split 5,
     .split 3, .ext .corr 1 1 14 1 3 5 0 13707 7079, .split 0, .ext .corr 1 1 14 1 3 5 0 17701 7077,
     .ext .unit 1 1 14 1 3 5 0 13707 7420, .ext .unit 1 1 14 1 3 5 0 13707 7158, .split 5, .split 3,
     .split 1, .ext .corr 1 1 14 1 3 5 0 13707 7197, .ext .corr 1 1 14 1 3 5 0 0 6664, .split 0,
     .ext .unit 1 1 14 1 3 5 0 17701 6936, .ext .unit 1 1 14 1 3 5 0 13707 7280,
     .ext .unit 1 1 14 1 3 5 0 13707 7015, .split 5, .split 2, .split 1, .split 3, .split 0,
     .ext .corr 1 1 14 1 3 5 6854 6854 6574, .ext .corr 1 1 14 1 3 5 0 0 6893, .split 4,
     .ext .corr 1 1 14 1 3 5 6854 6854 7050, .ext .corr 1 1 14 1 3 5 6854 6854 6717, .split 2,
     .split 3, .ext .corr 1 1 14 1 3 5 0 0 6209, .ext .unit 1 1 14 1 3 5 6854 6854 6351,
     .ext .unit 1 1 14 1 3 5 0 0 6185, .split 1, .split 0, .split 3, .split 1,
     .ext .corr 1 1 14 1 3 5 6854 6854 6531, .ext .corr 1 1 14 1 3 5 0 0 6257, .split 4,
     .ext .corr 1 1 14 1 3 5 6854 6854 6719, .ext .unit 1 1 14 1 3 5 6854 6854 6366,
     .ext .unit 1 1 14 1 3 5 0 0 6797, .ext .unit 1 1 14 1 3 5 0 0 6038, .split 2,
     .ext .unit 1 1 14 1 3 5 0 13707 6524, .ext .unit 1 1 14 1 3 5 0 13707 6339]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3125312, 3750374, 5000500, 5625562, (-66302), 525574⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.split 4, .split 5, .split 2, .split 3, .split 1, .split 5,
     .ext .corr 1 1 14 1 3 5 0 13707 7713, .ext .corr 1 1 14 1 3 5 0 13707 7713, .split 5,
     .ext .corr 1 1 14 1 3 5 0 13707 7159, .ext .unit 1 1 14 1 3 5 0 13707 7159, .clamp, .split 2,
     .clamp, .ext .unit 1 1 14 1 3 5 0 13707 7707, .split 4, .split 1,
     .ext .corr 1 1 14 1 10 5 0 13849 8083, .ext .unit 1 1 14 1 10 5 0 0 7515,
     .ext .unit 1 1 16 1 3 5 0 15463 7483, .split 1, .split 0, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 5 0 13849 7311, .ext .corr 1 1 14 1 10 5 0 0 7490, .split 0,
     .ext .corr 1 1 14 1 3 5 0 13707 7311, .ext .corr 1 1 14 1 3 5 0 13707 7490, .split 5, .split 4,
     .ext .corr 1 1 14 1 10 5 6925 6925 7795, .ext .corr 1 1 16 1 10 5 0 15605 7474, .split 2,
     .ext .unit 1 1 16 1 10 5 0 15605 7670, .ext .unit 1 1 16 1 10 5 0 15605 7604, .split 3,
     .ext .corr 1 1 14 1 10 5 0 0 7778, .ext .unit 1 1 16 1 10 5 0 0 8050, .split 0,
     .ext .unit 1 1 14 1 10 5 0 0 6947, .ext .unit 1 1 14 1 10 5 0 0 7318, .split 3, .split 2,
     .ext .unit 1 1 14 1 3 5 0 13707 7441, .ext .unit 1 1 16 1 3 5 0 15463 7305, .split 1,
     .ext .unit 1 1 16 1 3 5 0 15463 7900, .ext .unit 1 1 16 1 3 5 0 15463 7319, .split 2, .clamp,
     .split 3, .split 4, .ext .unit 1 1 14 1 3 5 0 13707 6956, .clamp,
     .ext .unit 1 1 16 1 3 5 7731 7731 6601, .ext .unit 1 1 16 1 3 5 0 15463 6997, .split 1,
     .split 3, .split 0, .split 4, .split 2, .split 0, .ext .unit 1 1 16 1 3 5 0 15463 6861,
     .ext .unit 1 1 16 1 3 5 0 0 7034, .ext .unit 1 1 16 1 3 5 0 0 6861,
     .ext .unit 1 1 16 1 3 5 7731 7731 6541, .ext .unit 1 1 16 1 3 5 0 0 7090, .clamp,
     .ext .unit 1 1 16 1 3 5 0 15463 7134, .ext .unit 1 1 16 1 3 5 0 0 6384]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3750374, 5000500, 5625562, 525574, 1117453⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.split 3, .split 2, .ext .unit 1 1 14 1 3 5 0 13707 6853, .clamp,
     .ext .unit 1 1 16 1 3 5 0 15463 6691, .ext .unit 1 1 16 1 3 5 0 15463 7157]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   2500250, 3750374, 5625562, 6250624, (-1250124), 1119467⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.clamp, .split 3, .split 5, .split 4, .split 2, .clamp, .split 3, .split 2,
     .ext .unit 1 1 14 1 3 5 6854 6854 5771, .ext .unit 1 1 14 1 3 5 6854 6854 5657,
     .ext .unit 1 1 14 1 3 5 6854 6854 5847, .split 3, .split 2,
     .ext .unit 1 1 14 1 3 13 7053 7053 5535, .ext .unit 1 1 14 1 3 13 0 0 5405, .clamp,
     .ext .unit 1 1 14 1 3 5 6854 6854 5604, .clamp, .split 2,
     .ext .unit 1 1 14 1 3 5 6854 6854 4868, .ext .unit 1 1 16 1 3 13 4857 4857 4532, .split 4,
     .split 2, .ext .unit 1 1 16 1 3 5 0 15463 5778, .ext .unit 1 1 16 1 3 5 0 15463 5534,
     .ext .unit 1 1 16 1 3 5 0 15463 4707, .clamp, .split 2, .clamp,
     .ext .unit 1 1 16 1 3 5 0 15463 5644, .split 4, .ext .unit 1 1 16 1 3 5 0 15463 5854, .clamp,
     .shep 5 1 1 16 1 3 5]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88748874,
   2500250, 3750374, 5000500, 6250624, (-1250124), 1219158⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .split 4, .splitAt 5 241224, .split 3, .split 5, .split 1,
     .ext .det 2 1 14 1 3 5 13988 0 8078, .ext .corr 2 1 14 1 3 5 0 0 7504, .split 1, .split 4,
     .split 0, .split 5, .ext .corr 2 1 14 1 3 5 6994 6994 8155, .split 2,
     .ext .corr 2 1 14 1 3 5 0 13988 8210, .ext .corr 2 1 14 1 3 5 0 13988 8098, .split 2,
     .ext .corr 2 1 14 1 3 5 0 0 8642, .ext .corr 2 1 14 1 3 5 0 0 8531, .split 2, .clamp, .split 0,
     .ext .corr 2 1 14 1 3 5 0 13988 7641, .ext .corr 2 1 14 1 3 5 0 0 8056, .split 3,
     .ext .corr 2 1 14 1 3 5 0 0 7604, .clamp, .ext .corr 2 1 14 1 3 5 0 0 7803, .split 2, .split 4,
     .ext .corr 2 1 14 1 3 5 0 0 7868, .clamp, .ext .corr 2 1 14 1 3 5 0 0 7254,
     .ext .unit 2 1 14 1 3 5 0 0 7434, .clamp, .split 2, .clamp, .empty, .split 2, .clamp,
     .ext .unit 2 1 14 1 3 5 0 13988 8244, .split 3, .ext .unit 2 1 14 1 3 5 0 0 8041, .clamp,
     .empty, .split 5, .split 3, .split 4, .split 3, .split 2, .ext .unit 2 1 14 1 3 5 0 13988 8051,
     .ext .unit 2 1 14 1 3 5 0 13988 7933, .ext .unit 2 1 14 1 3 5 0 13988 8198,
     .ext .unit 2 1 14 1 3 5 0 13988 7480, .split 2, .ext .unit 2 1 14 1 3 10 0 13754 8333,
     .ext .unit 2 1 14 1 3 5 0 13988 8213, .ext .unit 2 1 14 1 3 10 0 13754 8013, .clamp, .split 3,
     .split 2, .clamp, .ext .unit 2 1 14 1 2 5 0 13832 6482, .split 1,
     .ext .unit 2 1 14 1 3 5 0 0 6602, .ext .unit 2 1 14 1 3 5 0 0 5903, .clamp,
     .ext .unit 2 1 16 1 3 5 0 15744 6766, .split 4, .split 1, .split 0, .split 2, .split 3,
     .split 5, .ext .corr 2 1 14 1 3 5 0 0 7669, .split 4, .ext .unit 2 1 14 1 3 5 0 0 7975,
     .ext .unit 2 1 14 1 3 5 0 0 7340, .clamp, .ext .unit 2 1 14 1 3 5 0 0 8013, .split 3,
     .ext .unit 2 1 14 1 3 5 0 0 7514, .clamp, .ext .unit 2 1 16 1 10 5 0 0 8009, .split 3,
     .ext .unit 2 1 14 1 3 5 0 0 8019, .ext .unit 2 1 16 1 3 5 0 0 8586, .clamp, .split 3,
     .ext .unit 2 1 14 1 3 5 0 0 7200, .ext .unit 2 1 16 1 3 5 0 0 7679, .clamp, .split 3,
     .ext .unit 2 1 14 1 3 13 0 0 5878, .clamp, .ext .unit 2 1 16 1 3 5 0 0 6271]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 87498750, 88748874,
   2500250, 3750374, 5000500, 6250624, (-1250124), 1239763⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.split 0, .clamp, .split 2, .split 4, .splitAt 5 240504, .split 3, .split 1,
     .splitAt 5 (-192278), .ext .corr 1 2 14 1 3 5 13988 0 6221, .split 4, .split 2, .split 3,
     .ext .corr 1 2 14 1 3 5 6994 6994 6531, .clamp, .ext .corr 1 2 14 1 3 5 6994 6994 6669,
     .split 4, .ext .corr 1 2 14 1 3 5 0 0 6616, .ext .corr 1 2 14 1 3 5 0 0 6308, .split 2, .clamp,
     .ext .unit 1 2 14 1 3 5 0 13988 5967, .ext .unit 1 2 14 1 3 5 0 0 5795, .split 2, .clamp,
     .split 4, .ext .corr 1 2 14 1 3 5 0 0 6002, .ext .unit 1 2 14 1 3 5 0 0 5309,
     .ext .unit 1 2 14 1 3 5 0 0 5503, .clamp, .split 2, .clamp, .empty, .split 2, .clamp,
     .ext .unit 1 2 14 1 3 5 0 13988 6173, .ext .unit 1 2 14 1 3 5 0 0 6091, .split 4, .split 3,
     .split 0, .ext .unit 1 2 14 1 3 5 0 17701 6096, .ext .unit 1 2 14 1 3 5 0 13988 6389,
     .ext .unit 1 2 14 1 3 10 0 13754 6555, .ext .unit 1 2 14 1 3 5 0 13988 5687, .clamp, .split 3,
     .split 2, .ext .unit 1 2 14 1 2 5 0 13832 4382, .ext .unit 1 2 14 1 3 5 0 0 4087, .clamp,
     .gram, .split 4, .split 1, .split 0, .clamp, .split 2, .clamp, .split 4, .split 3,
     .ext .unit 1 2 14 1 3 5 0 0 6170, .ext .unit 1 2 14 1 3 5 0 0 6492,
     .ext .unit 1 2 14 1 3 5 0 0 5591, .ext .unit 1 2 14 1 3 5 0 0 5784,
     .ext .unit 1 2 14 1 3 5 0 0 6195, .ext .unit 1 2 14 1 3 5 0 0 5341, .split 2, .clamp,
     .ext .unit 1 2 16 1 3 5 0 0 3833, .ext .unit 1 2 16 1 3 5 0 0 3412, .split 2, .clamp, .split 4,
     .split 3, .ext .unit 2 2 14 1 3 5 0 0 6555, .ext .unit 2 2 14 1 3 10 0 0 6947,
     .ext .unit 2 2 16 1 3 5 0 0 4949, .ext .unit 2 2 14 1 3 5 0 0 5454]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   3750374, 5000500, 5000500, 6250624, (-1250124), 1239764⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.split 4, .split 2, .clamp, .ext .unit 1 1 16 1 3 10 0 15228 8140, .clamp, .split 3, .split 2,
     .clamp, .ext .unit 1 1 16 1 3 10 0 15228 7569, .split 1, .split 0, .split 4, .split 3,
     .split 2, .ext .unit 1 1 16 1 10 5 0 15605 7874, .ext .unit 1 1 16 1 10 5 0 15605 7810, .clamp,
     .shep 5 1 1 16 1 10 10, .clamp, .shep 5 1 1 16 1 3 10, .shep 5 1 1 14 1 3 10,
     .shep 5 1 1 14 1 3 10, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   2500250, 5000500, 6250624, 7500750, (-1250124), 1244874⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.clamp, .split 3, .split 2, .clamp, .ext .unit 1 1 16 1 2 5 0 15306 5891, .split 4, .split 3,
     .ext .unit 1 1 16 1 3 13 0 15861 5497, .clamp, .empty, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   2500250, 5000500, 5000500, 6250624, (-2500250), (-596696)⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 3, .split 1, .split 0, .split 2, .split 4, .splitAt 5 (-1235940),
     .ext .unit 1 1 14 1 10 13 18782 0 6590, .split 3, .ext .corr 1 1 14 1 10 13 14248 0 6410,
     .split 4, .ext .det 1 1 14 1 10 5 13849 0 7190, .ext .corr 1 1 14 1 10 13 14248 0 6390, .clamp,
     .split 3, .split 2, .ext .unit 1 1 14 1 3 13 14105 0 4736, .ext .unit 1 1 14 1 10 13 0 0 4347,
     .clamp, .split 2, .clamp, .empty, .shep 5 1 1 14 1 3 5, .split 4, .split 5, .split 3,
     .ext .unit 1 1 14 1 10 13 14248 0 5943, .ext .unit 1 1 14 1 5 13 14482 0 6351, .split 2,
     .split 1, .split 4, .ext .corr 1 1 14 1 10 13 0 0 6970, .ext .corr 1 1 14 1 10 13 0 0 6128,
     .ext .unit 1 1 14 1 10 13 0 0 5926, .split 1, .split 3, .ext .corr 1 1 14 1 10 13 0 0 6120,
     .split 5, .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 10 5, .ext .unit 1 1 14 1 10 13 0 0 5643,
     .split 3, .split 2, .ext .unit 1 1 14 1 10 13 0 0 3876, .ext .unit 1 1 16 1 10 13 0 0 3277,
     .clamp, .shep 5 1 1 14 1 10 13, .split 2, .split 4, .splitAt 5 (-1235940),
     .ext .unit 2 1 14 1 10 13 14529 0 7381, .ext .corr 2 1 14 1 10 13 0 0 7381,
     .ext .unit 2 1 14 1 10 13 0 0 5400, .split 4, .ext .unit 2 1 14 1 10 13 0 0 6929,
     .ext .unit 2 1 16 1 10 13 0 0 4472, .split 2, .split 4, .splitAt 5 (-1235940),
     .ext .unit 1 2 14 1 10 13 14529 0 5571, .ext .unit 1 2 14 1 10 13 0 0 5571,
     .ext .unit 1 2 14 1 10 13 0 0 2893, .split 4, .ext .unit 1 2 14 1 10 13 0 0 4975,
     .ext .unit 1 2 16 1 10 13 0 0 4752, .clamp, .split 4, .split 3, .split 2, .clamp, .split 2,
     .clamp, .empty, .shep 5 1 1 14 1 10 5, .shep 5 1 1 14 1 10 5, .clamp, .shep 5 1 1 16 1 10 5,
     .clamp, .shep 5 1 1 16 1 10 5]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3750374, 5000500, 5625562, (-596696), 1141399⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 5, .split 3, .split 1, .split 2, .split 0, .split 4, .split 5,
     .ext .det 1 1 14 1 10 5 0 0 6961, .split 1, .split 3, .ext .corr 1 1 14 1 3 5 0 0 7008,
     .split 2, .ext .corr 1 1 14 1 3 5 0 0 7220, .ext .corr 1 1 14 1 10 5 0 0 7141,
     .ext .corr 1 1 14 1 3 5 0 0 6829, .split 5, .ext .corr 1 1 14 1 10 13 0 0 6268, .split 2,
     .split 3, .ext .corr 1 1 14 1 3 5 0 0 6248, .ext .unit 1 1 16 1 3 5 0 0 6400,
     .ext .unit 1 1 16 1 3 5 0 0 6214, .split 3, .ext .unit 1 1 14 1 3 5 0 0 6879,
     .ext .unit 1 1 14 1 10 5 0 0 7061, .split 0, .split 1, .split 5,
     .ext .corr 1 1 14 1 10 13 0 0 6571, .split 4, .split 3, .ext .corr 1 1 14 1 10 5 0 0 6838,
     .ext .corr 1 1 16 1 10 5 0 0 7015, .ext .unit 1 1 16 1 3 13 0 0 6189,
     .ext .unit 1 1 14 1 10 13 0 0 6290, .ext .unit 1 1 14 1 10 13 0 0 6771, .split 2,
     .ext .unit 1 1 14 1 3 5 0 0 6214, .ext .unit 1 1 14 1 10 13 0 0 5999, .split 1, .split 2,
     .split 0, .split 4, .split 5, .split 1, .ext .corr 1 1 14 1 10 5 0 0 7508,
     .ext .corr 1 1 14 1 10 5 0 0 7228, .split 3, .split 2, .split 4,
     .ext .corr 1 1 14 1 10 5 0 0 7451, .ext .unit 1 1 16 1 10 5 0 0 7124,
     .ext .unit 1 1 16 1 10 5 0 0 7213, .split 2, .split 5, .ext .corr 1 1 16 1 10 5 0 0 7534,
     .ext .unit 1 1 16 1 10 5 0 0 7534, .ext .unit 1 1 16 1 10 5 0 0 7460, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 6531, .ext .unit 1 1 16 1 10 5 0 0 6531, .clamp,
     .ext .unit 1 1 16 1 10 5 0 0 6752, .split 3, .ext .unit 1 1 16 1 10 5 0 0 7280,
     .ext .unit 1 1 16 1 10 5 0 0 7547, .split 4, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 5 0 0 7274, .ext .unit 1 1 16 1 10 5 0 0 7274,
     .ext .unit 1 1 16 1 10 5 0 0 7544, .ext .unit 1 1 16 1 10 5 0 0 6601, .split 2,
     .ext .unit 1 1 14 1 10 5 0 0 6587, .ext .unit 1 1 16 1 10 5 0 0 6377, .split 3, .split 5,
     .split 1, .split 4, .split 2, .split 5, .split 0, .split 3, .split 0,
     .ext .corr 1 1 14 1 3 5 0 13707 6802, .ext .corr 1 1 14 1 3 5 0 0 6960, .split 2,
     .ext .unit 1 1 16 1 3 5 0 15463 7089, .ext .unit 1 1 16 1 3 5 0 0 7009,
     .ext .unit 1 1 14 1 3 5 0 0 7304, .ext .unit 1 1 16 1 3 5 0 15463 7128, .split 3, .split 0,
     .ext .unit 1 1 16 2 3 5 0 0 6707, .ext .unit 1 1 16 2 3 5 0 0 7042,
     .ext .unit 1 1 16 2 3 5 0 0 7053, .split 2, .ext .unit 1 1 16 1 3 5 0 15463 6429,
     .ext .unit 1 1 16 1 3 5 0 0 6204, .split 2, .ext .unit 1 1 16 1 3 5 0 0 6214,
     .ext .unit 1 1 16 2 3 5 0 0 5999, .split 1, .ext .unit 1 1 16 2 3 5 0 15530 6698,
     .ext .unit 1 1 16 2 3 5 0 15530 6110, .clamp, .split 4, .split 1, .split 2, .split 3,
     .ext .unit 1 1 16 1 3 5 0 15463 7438, .ext .unit 1 1 16 1 10 5 0 15605 7700,
     .ext .unit 1 1 16 1 10 5 0 0 7402, .ext .unit 1 1 16 1 10 5 0 0 6883, .split 2,
     .ext .unit 1 1 8 1 3 5 0 15463 6502, .shep 5 1 1 16 1 3 5]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88748874, 89373936,
   2500250, 3750374, 5625562, 6250624, (-596696), 1141399⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.clamp, .split 3, .split 1, .split 2, .split 4, .ext .unit 1 1 14 1 3 13 0 0 5595,
     .ext .unit 1 1 16 1 3 13 0 0 4551, .split 5, .ext .unit 1 1 16 1 3 13 0 0 4747,
     .ext .unit 1 1 16 1 3 13 0 0 4747, .ext .unit 1 1 16 1 3 13 0 0 4131, .split 4, .split 2,
     .clamp, .ext .unit 1 1 16 1 3 5 0 0 5573, .ext .unit 1 1 16 1 10 5 0 0 5246, .clamp,
     .shep 5 1 1 16 1 3 5]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89373936, 89999000,
   2500250, 3750374, 5000500, 6250624, (-596696), 1247328⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.clamp, .split 4, .split 3, .split 1, .split 2, .split 4, .split 3,
     .ext .unit 1 1 16 2 10 13 0 0 6676, .ext .unit 1 1 16 2 10 5 0 0 6862,
     .ext .unit 1 1 16 1 10 13 0 0 5947, .split 3, .ext .unit 1 1 16 2 10 13 0 0 6036,
     .ext .unit 1 1 16 2 10 13 0 0 6213, .clamp, .ext .unit 1 1 16 2 10 13 0 0 5618, .split 5,
     .splitAt 5 (-240676), .shep 5 1 1 14 1 10 5, .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 1 3 5,
     .clamp, .split 3, .split 2, .ext .unit 1 1 16 1 3 13 0 0 3876, .clamp, .shep 5 1 1 14 1 3 5,
     .shep 5 1 1 16 1 3 5]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88748874, 89999000,
   2500250, 3750374, 5000500, 6250624, (-596696), 1280186⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.clamp, .split 2, .split 4, .split 3, .ext .unit 2 1 14 1 10 5 0 0 7145,
     .ext .unit 2 1 16 1 10 5 0 0 7671, .ext .unit 2 1 16 1 3 5 0 0 5400, .clamp, .split 4,
     .ext .unit 2 1 16 1 10 13 0 0 6929, .shep 5 1 1 14 1 3 5]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 88748874, 89999000,
   2500250, 3750374, 5000500, 6250624, (-596696), 1306689⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.clamp, .split 2, .split 4, .split 3, .ext .unit 1 2 16 1 3 5 0 0 5412,
     .ext .unit 1 2 16 1 10 5 0 0 5765, .ext .unit 1 2 16 1 3 5 0 0 2893, .clamp, .split 4,
     .ext .unit 1 2 16 1 10 5 0 0 4975, .shep 5 1 1 14 1 3 5]
    (by decide +kernel)

private def leafBox_59 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   3750374, 5000500, 5000500, 6250624, (-596696), 1306689⟩

private theorem leafCert_59 : Certified leafBox_59 :=
  .of_steps []
    [.clamp, .split 2, .split 4, .split 3, .split 1, .split 0, .split 2, .clamp, .split 4, .split 2,
     .clamp, .split 3, .ext .unit 1 1 16 1 10 5 0 0 7743, .shep 5 1 1 16 1 10 10,
     .ext .unit 1 1 16 1 4 5 0 0 7850, .clamp, .shep 5 1 1 16 1 3 10, .split 4, .split 5,
     .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 1 10 10, .shep 5 1 1 16 1 10 5, .clamp,
     .shep 5 1 1 14 1 3 10, .clamp, .shep 5 1 1 14 1 3 10, .clamp, .shep 5 1 1 16 1 10 10, .clamp,
     .shep 5 1 1 16 1 3 10, .clamp, .split 3, .shep 5 1 1 16 1 3 5, .shep 5 1 1 16 1 10 10]
    (by decide +kernel)

private def leafBox_60 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   2500250, 5000500, 6250624, 7500750, (-2500250), 1312095⟩

private theorem leafCert_60 : Certified leafBox_60 :=
  .of_steps []
    [.clamp, .split 3, .split 1, .split 0, .split 2, .split 4, .split 3,
     .ext .unit 1 1 16 1 3 13 0 0 4619, .clamp, .shep 5 1 1 16 1 3 5, .clamp, .gram, .split 4,
     .split 3, .ext .unit 1 1 16 1 3 13 0 0 3825, .shep 5 1 1 16 1 3 5, .gram, .split 2,
     .ext .unit 2 1 16 1 3 13 0 0 5208, .shep 5 1 1 14 1 2 5, .split 2,
     .ext .unit 1 2 16 1 3 13 0 0 3228, .shep 5 1 1 14 1 2 5, .clamp, .gram]
    (by decide +kernel)

private def leafBox_61 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 89999000,
   2500250, 5000500, 7500750, 10001000, (-2500250), 1478495⟩

private theorem leafCert_61 : Certified leafBox_61 :=
  .of_steps []
    [.clamp, .gram]
    (by decide +kernel)

private def leafBox_62 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 87498750, 89999000,
   0, 5000500, 5000500, 10001000, (-2830936), 2119850⟩

private theorem leafCert_62 : Certified leafBox_62 :=
  .of_steps []
    [.split 4, .split 3, .split 2, .split 1, .split 4, .split 4, .split 2,
     .ext .unit 1 2 13 1 2 13 0 0 4398, .ext .unit 1 2 13 2 3 13 0 0 3931,
     .ext .unit 1 2 14 1 2 13 0 0 4427, .ext .unit 1 2 14 1 2 13 0 0 2570,
     .ext .unit 1 3 14 1 2 13 0 0 4398, .split 4, .ext .unit 1 3 14 2 3 13 0 0 5162, .gram,
     .split 2, .clamp, .split 3, .split 1, .split 4, .split 2, .clamp, .split 4,
     .ext .unit 1 2 14 1 3 5 0 0 4854, .ext .unit 1 2 16 1 3 5 0 0 2186,
     .ext .unit 1 2 14 1 3 5 0 0 3037, .clamp, .gram, .ext .unit 1 3 14 1 3 5 0 0 4653, .clamp,
     .split 1, .split 4, .split 2, .clamp, .gram, .shep 5 1 2 14 1 3 10, .gram, .clamp,
     .shep 5 1 3 14 1 2 10, .clamp, .split 4, .split 3, .split 0,
     .ext .unit 1 3 14 1 10 13 0 0 5407, .ext .unit 2 3 14 1 10 13 0 0 5942, .clamp,
     .shep 5 1 2 14 1 3 10, .gram, .gram]
    (by decide +kernel)

private def leafBox_63 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 87498750, 89999000,
   0, 5000500, 5000500, 10001000, (-2830936), 2139078⟩

private theorem leafCert_63 : Certified leafBox_63 :=
  .of_steps []
    [.split 1, .split 4, .split 3, .split 4, .split 2, .split 1, .split 0, .split 2, .split 4,
     .split 3, .ext .unit 2 1 13 2 2 13 0 0 7788, .split 2, .ext .unit 2 1 13 1 3 5 0 0 8216,
     .ext .unit 2 1 14 1 3 5 0 0 8073, .ext .unit 2 1 13 1 2 13 0 0 6542,
     .ext .unit 2 1 14 1 3 13 0 0 6886, .ext .unit 3 1 13 1 3 13 0 0 8016,
     .ext .unit 3 2 13 1 3 13 0 0 6091, .split 2, .ext .unit 3 1 14 2 3 13 0 0 6075,
     .ext .unit 3 1 14 2 3 13 0 0 5379, .split 2, .split 2, .ext .unit 3 1 14 1 2 13 0 0 6663,
     .ext .unit 3 1 14 1 2 13 0 0 6262, .ext .unit 3 1 14 1 3 14 0 0 5773, .clamp, .split 2, .clamp,
     .split 4, .split 3, .split 2, .clamp, .split 1, .split 0, .split 4, .split 3,
     .ext .unit 2 1 14 1 3 5 0 0 8746, .ext .unit 2 1 14 1 3 10 0 0 9408,
     .ext .unit 2 1 16 1 3 5 0 0 7473, .ext .unit 3 1 14 1 3 5 0 0 9703,
     .ext .unit 3 2 14 1 3 5 0 0 7303, .ext .unit 3 1 14 1 3 5 0 0 7743, .clamp, .split 2, .clamp,
     .ext .unit 3 1 16 1 3 10 0 16040 10431, .shep 5 2 1 14 1 3 10, .clamp, .split 3, .split 2,
     .ext .unit 3 1 16 1 2 5 0 0 7199, .shep 5 2 1 14 1 2 5, .shep 5 2 1 16 1 2 10, .split 4,
     .split 3, .split 2, .clamp, .ext .unit 3 1 16 1 10 13 0 0 7206,
     .ext .unit 3 1 16 1 10 13 0 0 6484, .clamp, .shep 5 2 1 14 1 3 10, .clamp, .split 3,
     .shep 5 2 1 14 1 2 5, .shep 5 2 1 16 1 3 5, .split 3, .split 2, .split 4,
     .ext .unit 3 1 15 1 1 14 0 0 2295, .gram, .gram, .clamp, .gram, .split 4, .split 3, .split 2,
     .ext .unit 3 3 14 1 2 13 0 0 6680, .ext .unit 3 3 14 1 3 14 0 0 6164, .clamp, .split 2,
     .split 3, .ext .unit 3 3 14 1 3 5 0 0 7197, .clamp, .shep 5 2 2 14 1 2 10, .split 3,
     .ext .unit 3 3 15 1 4 13 0 0 6705, .shep 5 2 2 14 1 3 10, .gram]
    (by decide +kernel)

private def leafBox_64 : BoxI :=
  ⟨97140000, 98570000, 94280000, 95710000, 84998500, 87498750,
   0, 5000500, 0, 2500250, (-2830936), 2145000⟩

private theorem leafCert_64 : Certified leafBox_64 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .split 0, .split 5, .split 5, .ext .unit 3 1 3 1 10 10 12905 0 14344,
     .split 1, .split 5, .split 3, .ext .corr 3 1 10 2 3 10 12972 0 14554, .clamp,
     .ext .corr 3 1 10 1 3 3 12763 0 15177, .split 4, .clamp, .ext .det 3 1 3 2 3 3 12687 0 14693,
     .split 5, .ext .det 3 1 10 2 3 10 12972 0 14624, .ext .det 3 1 10 2 3 3 11337 0 14624,
     .split 4, .clamp, .ext .corr 3 2 3 2 3 3 0 0 13671, .split 3,
     .ext .corr 3 2 10 2 3 10 0 0 13274, .split 0, .ext .corr 3 2 10 1 3 3 0 0 13518,
     .ext .corr 3 2 10 1 3 3 0 0 14661, .split 5, .split 1, .split 4, .clamp, .split 5,
     .ext .det 3 1 10 3 3 3 5669 5669 14693, .ext .corr 3 1 10 3 3 3 0 12986 14693,
     .splitAt 5 400566, .split 0, .split 3, .ext .det 3 1 10 2 3 10 5669 5669 13827, .split 3,
     .int .det 3 1 10 2 3 3 5669 5669 14317, .clamp, .int .det 3 1 5 1 3 3 5669 5669 14786,
     .ext .det 3 1 10 2 3 3 0 0 15210, .split 3, .ext .corr 3 1 10 2 2 3 0 12673 14320, .split 5,
     .split 2, .ext .corr 3 1 5 2 3 3 0 13064 15163, .ext .corr 3 1 5 2 3 3 0 0 15191,
     .ext .corr 3 1 5 2 3 3 0 13064 15177, .split 3, .ext .corr 3 2 10 3 3 3 0 0 13523, .split 0,
     .split 3, .ext .corr 3 2 5 2 3 3 0 0 13264, .clamp, .ext .corr 3 2 5 2 3 3 0 0 13665,
     .ext .corr 3 2 5 2 3 3 0 0 14661, .split 1, .ext .unit 3 1 5 3 3 3 0 13221 14863,
     .ext .unit 3 2 5 3 3 3 0 13502 13806, .ext .unit 4 1 4 2 3 3 0 0 17163, .split 0,
     .ext .unit 3 1 10 3 4 10 0 0 14366, .ext .unit 4 1 10 3 4 10 0 0 17211]
    (by decide +kernel)

private def leafBox_65 : BoxI :=
  ⟨97140000, 98570000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 2500250, 5000500, (-2830936), 2023103⟩

private theorem leafCert_65 : Certified leafBox_65 :=
  .of_steps []
    [.split 2, .split 0, .splitAt 5 (-212672), .splitAt 5 (-1234156),
     .ext .unit 3 1 10 1 3 5 13140 0 12685, .split 1, .split 4, .split 5, .split 3,
     .ext .corr 3 1 10 1 3 10 12905 0 13544, .ext .corr 3 1 5 1 3 10 13140 0 14354, .split 5,
     .ext .det 3 1 5 1 3 10 13140 0 13831, .ext .det 3 1 5 1 3 10 11337 0 13831, .split 5,
     .ext .unit 3 1 5 1 2 5 13217 0 12548, .split 5, .ext .corr 3 1 5 1 2 5 13217 0 12548,
     .ext .det 3 1 5 1 2 10 12983 0 12548, .split 2, .split 4, .split 5, .split 3,
     .ext .corr 3 2 10 1 2 10 13030 0 12471, .ext .unit 3 2 5 1 3 10 13421 0 13187,
     .ext .det 3 2 10 1 2 10 0 0 12726, .ext .unit 3 2 5 1 2 10 0 0 11372,
     .ext .unit 3 2 5 1 3 10 0 0 12044, .split 1, .splitAt 5 808228, .split 4, .split 3, .split 2,
     .split 5, .ext .det 3 1 10 2 2 10 5669 5669 13570, .split 0,
     .ext .corr 3 1 5 2 2 10 0 13050 13100, .ext .corr 3 1 5 2 2 10 0 0 14094,
     .ext .corr 3 1 5 2 2 10 0 0 13516, .split 5, .split 2, .split 0, .split 4,
     .int .det 3 1 5 1 3 3 5669 5669 14045, .ext .det 3 1 5 1 2 10 5669 5669 13547,
     .ext .det 3 1 5 1 2 3 0 0 14984, .ext .det 3 1 5 1 3 10 0 0 14346, .split 5, .split 0,
     .split 2, .ext .corr 3 1 5 1 2 3 0 12841 13810, .ext .corr 3 1 5 1 3 10 0 0 13792,
     .ext .corr 3 1 5 1 2 3 0 12841 14978, .split 0, .ext .corr 3 1 5 1 2 3 0 12841 13801,
     .ext .corr 3 1 5 1 2 3 0 12841 14978, .split 3, .split 5,
     .ext .det 3 1 5 1 2 5 5669 5669 12288, .split 4, .ext .corr 3 1 5 1 2 10 0 12983 12653,
     .ext .corr 3 1 5 1 1 10 0 12916 11882, .split 2, .split 5, .split 0, .split 4, .split 1,
     .ext .det 3 1 5 1 2 10 6491 6491 13208, .ext .det 3 1 5 1 2 10 0 0 12634, .clamp,
     .ext .corr 3 1 13 1 2 10 0 13381 12157, .ext .corr 3 1 5 1 2 10 0 0 13640, .split 5, .split 4,
     .ext .corr 3 1 5 1 2 10 0 12983 13444, .ext .corr 3 1 13 1 2 10 0 13381 12650,
     .ext .unit 3 1 13 1 2 10 0 13381 13067, .split 4, .split 3, .ext .corr 3 1 13 1 2 10 0 0 13093,
     .ext .unit 3 1 13 1 2 10 0 0 13733, .ext .unit 3 1 13 1 2 10 0 0 12532, .split 4,
     .ext .unit 3 1 5 2 2 3 0 12908 13831, .ext .unit 3 1 13 1 1 10 0 13314 12548, .split 2, .clamp,
     .split 1, .split 4, .split 5, .split 0, .ext .corr 3 2 5 1 2 10 0 0 12548,
     .ext .corr 3 2 5 1 2 10 0 0 13540, .ext .unit 3 2 5 2 2 3 0 13189 13016,
     .ext .unit 3 2 5 1 1 4 0 0 11692, .ext .unit 3 2 5 1 2 10 0 0 11814,
     .ext .unit 3 2 5 2 2 10 0 0 12044, .ext .unit 4 1 5 1 2 4 0 0 15211, .split 4, .split 0,
     .ext .unit 3 1 5 2 3 10 0 0 13180, .ext .unit 4 1 5 2 3 10 0 0 15815,
     .ext .unit 4 1 13 1 2 5 0 0 12707]
    (by decide +kernel)

private def leafBox_66 : BoxI :=
  ⟨97140000, 98570000, 94280000, 95710000, 84998500, 87498750,
   2500250, 5000500, 2500250, 5000500, (-2830936), 2023103⟩

private theorem leafCert_66 : Certified leafBox_66 :=
  .of_steps []
    [.clamp, .split 2, .split 3, .split 0, .split 1, .split 4, .splitAt 5 143246, .split 2, .clamp,
     .split 3, .split 0, .ext .det 3 1 5 1 3 3 5669 5669 15038, .ext .det 3 1 5 1 3 3 0 0 16578,
     .clamp, .empty, .split 4, .clamp, .ext .corr 3 1 5 1 3 3 0 0 16107, .clamp,
     .ext .corr 3 1 13 1 3 3 0 0 16268, .split 5, .split 2, .split 3, .splitAt 5 491582, .split 0,
     .split 4, .ext .corr 3 1 5 1 3 3 0 12997 15294, .ext .corr 3 1 13 1 3 3 0 13395 14751,
     .ext .corr 3 1 5 1 3 3 0 0 16578, .split 0, .ext .unit 3 1 13 1 3 3 0 13395 15038,
     .ext .unit 3 1 13 1 3 3 0 13395 16578, .clamp, .ext .unit 3 1 13 1 3 3 0 13395 17071, .split 3,
     .split 0, .split 5, .ext .corr 3 1 13 1 3 3 0 0 15095, .ext .unit 3 1 13 1 3 3 0 13395 15095,
     .ext .unit 3 1 13 1 3 3 0 0 16669, .clamp, .ext .unit 3 1 13 1 3 3 0 0 17257,
     .ext .unit 3 1 13 1 3 3 0 13395 16536, .clamp, .split 2, .clamp,
     .ext .unit 3 1 13 1 2 3 0 13239 14991, .split 4, .ext .unit 3 1 13 1 3 3 0 0 15479,
     .ext .unit 3 1 13 1 2 10 0 0 14503, .split 4, .split 4, .clamp,
     .ext .unit 3 2 5 1 3 3 0 0 14758, .clamp, .ext .unit 3 2 13 1 3 3 0 0 14788,
     .ext .unit 3 2 13 1 2 3 0 0 13477, .ext .unit 4 1 13 1 3 3 0 0 20001, .clamp, .empty, .split 3,
     .split 4, .ext .unit 4 1 13 1 10 10 0 0 18297, .ext .unit 4 1 13 1 3 10 0 0 16235, .clamp,
     .ext .unit 4 1 14 1 3 3 0 0 30816]
    (by decide +kernel)

private def leafBox_67 : BoxI :=
  ⟨97140000, 98570000, 95710000, 97140000, 84998500, 87498750,
   0, 5000500, 0, 5000500, (-2830936), 2145000⟩

private theorem leafCert_67 : Certified leafBox_67 :=
  .of_steps []
    [.clamp, .split 4, .clamp, .ext .unit 4 3 4 2 3 3 0 0 13085, .split 3,
     .ext .unit 4 3 5 1 2 10 0 0 10842, .split 2, .ext .unit 4 3 13 1 3 3 0 0 15719,
     .ext .unit 4 3 13 1 4 10 0 0 16340]
    (by decide +kernel)

private def leafBox_68 : BoxI :=
  ⟨98570000, 100000000, 94280000, 97140000, 84998500, 87498750,
   0, 5000500, 0, 5000500, (-2830936), 2145000⟩

private theorem leafCert_68 : Certified leafBox_68 :=
  .of_steps []
    [.clamp, .split 3, .ext .unit 5 2 5 2 3 10 0 0 25458, .clamp,
     .ext .unit 5 2 13 1 4 10 0 0 23424]
    (by decide +kernel)

private def leafBox_69 : BoxI :=
  ⟨97140000, 100000000, 94280000, 97140000, 87498750, 89999000,
   0, 5000500, 0, 5000500, (-2830936), 2145000⟩

private theorem leafCert_69 : Certified leafBox_69 :=
  .of_steps []
    [.split 0, .split 4, .clamp, .ext .unit 4 2 5 3 4 10 0 0 14449, .split 3,
     .ext .unit 4 2 13 2 3 5 0 0 11835, .clamp, .split 1, .split 3, .split 2,
     .ext .unit 4 1 13 1 10 5 0 0 17819, .ext .unit 4 1 14 2 5 5 0 0 18499, .clamp,
     .ext .unit 4 1 14 1 5 5 0 0 17036, .ext .unit 4 3 14 1 5 5 0 0 18109,
     .ext .unit 5 2 6 2 5 5 0 0 20000]
    (by decide +kernel)

private def leafBox_70 : BoxI :=
  ⟨97140000, 100000000, 94280000, 97140000, 84998500, 89999000,
   0, 5000500, 5000500, 10001000, (-2830936), 2145000⟩

private theorem leafCert_70 : Certified leafBox_70 :=
  .of_steps []
    [.clamp, .split 2, .split 4, .split 0, .split 3, .split 1, .split 2, .split 0, .split 4,
     .split 1, .split 2, .clamp, .split 3, .split 5, .split 0,
     .ext .corr 3 1 5 1 1 5 6575 6575 10119, .ext .corr 3 1 5 1 1 5 0 0 10919,
     .ext .unit 3 1 13 1 1 5 0 13549 10498, .clamp, .ext .unit 3 1 13 1 1 10 0 13314 11110,
     .ext .unit 3 1 13 1 1 5 0 0 10476, .ext .unit 3 2 13 1 1 5 0 0 9132, .split 2, .clamp,
     .ext .unit 3 1 13 1 1 5 0 13549 6755, .ext .unit 3 1 13 1 1 5 0 0 6151,
     .ext .unit 4 1 6 1 1 5 0 0 10246, .split 0, .ext .unit 3 1 13 1 2 13 0 0 7554,
     .ext .unit 4 1 13 1 2 13 0 0 9249, .split 2, .ext .unit 4 3 13 1 1 5 0 0 4206,
     .ext .unit 4 3 13 1 2 13 0 0 8782, .clamp, .split 2, .clamp, .empty, .split 4,
     .ext .unit 4 2 14 1 3 10 0 0 12845, .clamp, .empty, .ext .unit 5 2 13 1 2 5 0 0 13011,
     .split 3, .split 2, .clamp, .empty, .ext .unit 4 2 14 1 1 13 0 0 6477, .clamp, .empty,
     .split 4, .split 0, .split 3, .split 4, .ext .unit 4 2 14 1 3 13 0 0 6590,
     .ext .unit 4 2 14 1 2 14 0 0 8685, .split 3, .split 4, .ext .unit 4 2 14 1 4 13 0 0 8934,
     .clamp, .shep 5 3 1 14 1 2 5, .clamp, .shep 5 3 1 14 1 2 10, .clamp, .split 3,
     .ext .unit 5 2 14 1 3 13 0 0 6187, .shep 5 4 1 13 1 2 10, .clamp, .split 3, .split 2,
     .ext .unit 4 2 15 1 1 14 0 0 5134, .shep 5 3 1 13 1 1 13, .clamp, .gram]
    (by decide +kernel)

private def leafBox_71 : BoxI :=
  ⟨97140000, 100000000, 94280000, 97140000, 84998500, 89999000,
   5000500, 10001000, 0, 10001000, (-2830936), 2145000⟩

private theorem leafCert_71 : Certified leafBox_71 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .gram]
    (by decide +kernel)

private def leafBox_72 : BoxI :=
  ⟨97140000, 100000000, 97140000, 100000000, 84998500, 89999000,
   0, 10001000, 0, 10001000, (-2830936), 2145000⟩

private theorem leafCert_72 : Certified leafBox_72 :=
  .of_steps []
    [.clamp, .split 3, .split 2, .split 4, .ext .unit 4 4 5 1 4 10 0 0 10000, .split 3,
     .ext .unit 4 4 13 1 1 11 0 0 6156, .clamp, .shep 5 3 3 13 1 1 3, .shep 0 3 3 4 1 1 3, .clamp,
     .empty]
    (by decide +kernel)

private def leafBox_73 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-10001000), (-3570500)⟩

private theorem leafCert_73 : Certified leafBox_73 :=
  .of_steps []
    [.split 3, .split 4, .split 2, .split 4, .clamp, .empty, .split 0, .split 1, .split 3, .split 2,
     .clamp, .empty, .split 4, .split 3, .gram, .gram, .gram, .split 2, .clamp, .split 4, .clamp,
     .empty, .split 3, .clamp, .empty, .split 2, .clamp, .empty, .shep 5 1 1 13 1 13 13, .split 3,
     .split 4, .clamp, .split 4, .clamp, .empty, .shep 5 1 1 13 1 13 13, .clamp,
     .shep 5 1 1 13 1 13 13, .clamp, .shep 5 1 1 13 1 13 13, .split 3, .gram, .clamp, .split 2,
     .split 3, .gram, .shep 5 1 2 13 1 13 13, .shep 5 1 2 5 1 13 13, .split 3, .gram, .clamp,
     .split 1, .split 2, .split 3, .gram, .shep 5 2 1 13 1 13 13, .shep 5 2 1 5 1 13 13,
     .shep 5 2 2 5 1 5 13, .split 0, .split 1, .split 2, .split 3, .clamp, .split 4, .split 3,
     .gram, .clamp, .shep 5 1 1 5 2 13 14, .split 3, .gram, .split 4, .clamp,
     .shep 5 1 1 13 2 13 14, .shep 5 1 1 13 1 13 16, .clamp, .split 3, .clamp,
     .shep 5 1 1 13 1 13 14, .shep 5 1 1 14 1 13 14, .shep 0 1 1 6 1 13 16, .shep 0 1 2 6 1 5 14,
     .shep 0 2 1 6 1 5 14, .split 4, .split 5, .split 2, .gram, .shep 0 1 1 8 1 5 17, .split 2,
     .clamp, .split 0, .split 1, .split 3, .split 4, .gram, .gram, .clamp, .split 4, .split 3,
     .split 2, .clamp, .empty, .shep 5 1 1 13 1 5 14, .clamp, .shep 5 1 1 14 1 5 13, .clamp,
     .shep 5 1 1 14 1 10 13, .split 3, .gram, .split 2, .clamp, .shep 5 1 2 13 1 10 13,
     .shep 5 1 2 13 1 5 13, .split 3, .gram, .split 2, .clamp, .shep 5 2 1 13 1 10 13,
     .shep 5 2 1 13 1 5 13, .split 0, .split 1, .split 3, .shep 6 1 1 5 1 10 16, .split 5,
     .shep 0 1 1 7 1 13 16, .shep 5 1 1 14 1 5 14, .gram, .shep 0 2 1 7 1 10 14, .gram, .clamp,
     .split 2, .clamp, .empty, .shep 0 1 1 7 1 5 14]
    (by decide +kernel)

private def leafBox_74 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-10001000), (-3570500)⟩

private theorem leafCert_74 : Certified leafBox_74 :=
  .of_steps []
    [.split 3, .split 4, .split 0, .split 1, .split 3, .split 2, .gram, .shep 0 1 3 6 1 5 14,
     .clamp, .shep 5 1 3 10 1 5 13, .shep 0 1 4 5 1 10 13, .shep 0 2 3 5 1 10 13,
     .shep 0 1 3 6 1 2 13, .shep 0 1 3 6 1 10 13]
    (by decide +kernel)

private def leafBox_75 : BoxI :=
  ⟨97140000, 100000000, 94280000, 100000000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-10001000), (-3570500)⟩

private theorem leafCert_75 : Certified leafBox_75 :=
  .of_steps []
    [.split 1, .split 3, .split 4, .split 0, .split 1, .split 3, .split 2, .gram,
     .shep 0 3 1 6 1 5 14, .clamp, .shep 5 3 1 10 1 5 13, .shep 0 3 2 5 1 10 13,
     .shep 0 4 1 5 1 10 13, .shep 0 3 1 6 1 2 13, .shep 0 3 1 6 1 10 13, .shep 0 3 3 5 1 2 13]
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
   ⟨leafBox_69, leafCert_69⟩, ⟨leafBox_70, leafCert_70⟩, ⟨leafBox_71, leafCert_71⟩,
   ⟨leafBox_72, leafCert_72⟩, ⟨leafBox_73, leafCert_73⟩, ⟨leafBox_74, leafCert_74⟩,
   ⟨leafBox_75, leafCert_75⟩]

/-- Certified intermediate sub-box 3.0 of the 6D Gram domain. -/
@[expose] def midBox3b0 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 79998000, 82498250,
   0, 5000500, 0, 5000500, (-2527873), 1709240⟩

theorem midCert_3_0 : Certified midBox3b0 :=
  .of_steps localSubs
    [.sub 0]
    (by decide +kernel)

/-- Certified intermediate sub-box 3.1 of the 6D Gram domain. -/
@[expose] def midBox3b1 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 89999000,
   0, 2500250, 2500250, 5000500, (-2830936), (-194308)⟩

theorem midCert_3_1 : Certified midBox3b1 :=
  .of_steps localSubs
    [.splitAt 2 88748874, .clamp, .split 5, .sub 1, .splitAt 4 3750374, .sub 2, .sub 3, .split 5,
     .sub 4, .splitAt 4 3750374, .sub 5, .sub 6]
    (by decide +kernel)

/-- Certified intermediate sub-box 3.2 of the 6D Gram domain. -/
@[expose] def midBox3b2 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 84998500, 87498750,
   0, 5000500, 5000500, 10001000, (-2830936), 2223272⟩

theorem midCert_3_2 : Certified midBox3b2 :=
  .of_steps localSubs
    [.clamp, .split 4, .clamp, .split 1, .clamp, .split 3, .clamp, .split 0, .clamp,
     .splitAt 5 (-275328), .sub 7, .clamp, .splitAt 4 6250624, .clamp, .splitAt 5 722470,
     .splitAt 2 86248624, .sub 8, .splitAt 3 1250124, .sub 9, .split 0, .sub 10, .sub 11, .sub 12,
     .sub 13, .clamp, .splitAt 5 (-371454), .sub 14, .clamp, .splitAt 4 6250624, .clamp, .split 5,
     .splitAt 2 86248624, .sub 15, .sub 16, .sub 17, .sub 18, .sub 19, .clamp, .split 3, .clamp,
     .split 0, .clamp, .splitAt 5 (-371424), .sub 20, .clamp, .splitAt 4 6250624, .clamp,
     .splitAt 2 86248624, .sub 21, .clamp, .split 1, .sub 22, .sub 23, .sub 24, .sub 25, .sub 26,
     .sub 27]
    (by decide +kernel)

/-- Certified intermediate sub-box 3.3 of the 6D Gram domain. -/
@[expose] def midBox3b3 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 87498750, 89999000,
   0, 5000500, 5000500, 10001000, (-2830936), 2223272⟩

theorem midCert_3_3 : Certified midBox3b3 :=
  .of_steps localSubs
    [.clamp, .split 0, .clamp, .split 1, .clamp, .split 3, .clamp, .split 4, .clamp,
     .splitAt 2 88748874, .clamp, .splitAt 4 6250624, .clamp, .splitAt 5 (-370742), .sub 28, .clamp,
     .splitAt 5 736564, .splitAt 3 1250124, .sub 29, .split 1, .split 0, .split 4, .sub 30, .sub 31,
     .sub 32, .sub 33, .sub 34, .sub 35, .clamp, .split 5, .sub 36, .clamp, .splitAt 4 6250624,
     .clamp, .split 1, .clamp, .split 0, .clamp, .splitAt 2 89373936, .sub 37, .sub 38, .sub 39,
     .sub 40, .sub 41, .sub 42, .clamp, .split 4, .clamp, .splitAt 2 88748874, .clamp,
     .splitAt 4 6250624, .clamp, .splitAt 3 3750374, .clamp, .split 1, .clamp, .split 0, .clamp,
     .split 2, .sub 43, .clamp, .split 4, .clamp, .split 5, .sub 44, .clamp, .splitAt 5 525574,
     .split 3, .sub 45, .sub 46, .sub 47, .sub 48, .sub 49, .sub 50, .sub 51, .sub 52, .clamp,
     .splitAt 4 6250624, .clamp, .splitAt 5 (-596696), .sub 53, .clamp, .splitAt 3 3750374,
     .split 1, .clamp, .split 0, .clamp, .splitAt 2 89373936, .clamp, .split 4, .sub 54, .sub 55,
     .sub 56, .sub 57, .sub 58, .sub 59, .sub 60, .sub 61, .sub 62, .sub 63]
    (by decide +kernel)

/-- Certified intermediate sub-box 3.4 of the 6D Gram domain. -/
@[expose] def midBox3b4 : BoxI :=
  ⟨97140000, 100000000, 94280000, 100000000, 84998500, 89999000,
   0, 10001000, 0, 10001000, (-2830936), 2667961⟩

theorem midCert_3_4 : Certified midBox3b4 :=
  .of_steps localSubs
    [.clamp, .split 1, .split 3, .split 4, .split 2, .split 0, .split 1, .split 4, .sub 64, .clamp,
     .split 3, .sub 65, .sub 66, .sub 67, .sub 68, .sub 69, .sub 70, .sub 71, .sub 72]
    (by decide +kernel)

/-- Certified intermediate sub-box 3.5 of the 6D Gram domain. -/
@[expose] def midBox3b5 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 89999000, 94999500,
   0, 10001000, 0, 10001000, (-10001000), (-3570500)⟩

theorem midCert_3_5 : Certified midBox3b5 :=
  .of_steps localSubs
    [.split 0, .split 1, .sub 73, .sub 74, .sub 75]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
