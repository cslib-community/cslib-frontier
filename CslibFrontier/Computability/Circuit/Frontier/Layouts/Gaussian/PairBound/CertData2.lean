/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 2 for matched-pair Gaussian majorant

Shard 2 of 8: subdivision proofs for 7 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 77 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox2b0` ..
  `midBox2b6`: intermediate sub-boxes for shard 2.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_2_0` ..
  `midCert_2_6`: the intermediate sub-boxes of shard 2 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨94280000, 95710000, 97140000, 98570000, 79998000, 82498250,
   0, 2500250, 0, 2500250, (-1438698), 1278387⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.split 1, .clamp, .empty, .split 0, .clamp, .empty, .clamp, .split 1, .clamp,
     .ext .det 2 4 2 1 1 1 6702 6702 6404, .clamp, .ext .corr 2 4 2 1 1 1 6348 6348 5758]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨95710000, 97140000, 97140000, 98570000, 79998000, 81248124,
   0, 2500250, 0, 2500250, (-1419219), 1263007⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.clamp, .split 1, .clamp, .ext .det 3 3 2 1 1 1 6481 6481 8316, .split 1, .clamp,
     .ext .corr 3 4 2 1 1 1 7587 7587 7331, .split 0, .clamp, .ext .det 2 4 2 1 1 1 6702 6702 6278,
     .ext .unit 3 4 2 1 1 1 6968 6968 6962]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨95710000, 96425000, 97140000, 97855000, 81248124, 82498250,
   0, 2500250, 0, 2500250, (-1329436), 1257533⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.clamp, .split 1, .clamp, .ext .det 2 3 3 1 2 2 6639 6639 8204, .split 3, .clamp,
     .ext .det 2 3 2 1 1 2 6415 6415 7539, .clamp, .split 0, .clamp,
     .ext .det 0 3 3 1 2 2 6313 6313 7340, .clamp, .ext .det 2 3 3 1 2 2 0 13277 7705]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨96425000, 97140000, 97140000, 97855000, 81248124, 82498250,
   0, 1250124, 0, 1250124, (-1282068), 1253529⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.split 2, .clamp, .split 1, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 9121, .clamp,
     .ext .det 3 3 2 1 2 2 6481 6481 8485, .split 1, .clamp, .split 0, .clamp,
     .ext .det 3 3 2 1 2 2 6481 6481 8876, .split 1, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 9545,
     .split 0, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 9095, .clamp, .split 2, .clamp,
     .ext .det 3 3 2 1 2 2 0 0 9369, .ext .corr 3 3 2 1 2 2 0 0 9368, .split 0, .clamp, .split 1,
     .clamp, .ext .det 3 3 2 1 2 2 6481 6481 8416, .split 0, .clamp,
     .ext .det 3 4 2 1 2 2 7035 7035 7989, .clamp, .ext .corr 3 4 2 1 2 2 6482 6482 8204, .split 2,
     .clamp, .split 0, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 8606, .clamp,
     .ext .corr 3 3 2 1 2 2 0 0 8866, .split 0, .clamp, .ext .corr 3 3 2 1 2 2 0 0 8606,
     .ext .unit 3 3 2 1 2 2 0 0 8865]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨96425000, 97140000, 97140000, 97855000, 81248124, 82498250,
   0, 1250124, 1250124, 2500250, (-1282068), 1253529⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.split 2, .clamp, .split 1, .clamp, .ext .det 3 3 2 1 1 2 6448 6448 8768, .clamp, .split 1,
     .clamp, .ext .det 3 3 2 1 1 2 6448 6448 8276, .ext .corr 3 4 3 1 1 2 7587 7587 7932, .split 1,
     .clamp, .split 0, .clamp, .ext .det 3 3 3 1 1 2 6526 6526 8519, .split 2, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 9016, .split 1, .split 4, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 9301, .clamp, .int .det 3 3 3 1 1 2 6526 6526 9016, .split 0,
     .clamp, .split 4, .clamp, .ext .det 3 3 3 1 1 2 0 0 8847, .clamp,
     .ext .det 3 3 3 1 1 2 0 0 8555, .clamp, .ext .corr 3 3 3 1 1 2 0 0 8978, .split 0, .clamp,
     .split 2, .clamp, .ext .det 3 3 3 1 1 2 6526 6526 7876, .split 1, .clamp, .split 4, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 8168, .clamp, .int .det 3 3 3 1 1 2 6526 6526 7876, .split 0,
     .clamp, .split 4, .clamp, .ext .det 3 4 3 1 1 2 0 0 7735, .clamp,
     .ext .det 3 4 3 1 1 2 0 0 7434, .clamp, .ext .corr 3 4 3 1 1 2 0 0 7804, .split 2, .clamp,
     .split 1, .clamp, .split 4, .clamp, .int .corr 3 3 3 1 1 2 6526 6526 8646, .clamp,
     .ext .corr 3 3 3 1 1 2 6526 6526 8344, .split 4, .clamp, .ext .corr 3 4 3 1 1 2 0 0 8296,
     .clamp, .ext .corr 3 4 3 1 1 2 0 0 7982, .split 1, .clamp, .split 4, .clamp,
     .ext .corr 3 3 3 1 1 2 0 0 8641, .ext .unit 3 3 3 1 1 2 0 0 8334,
     .ext .unit 3 4 3 1 1 2 0 0 8146]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨96425000, 97140000, 97140000, 97855000, 81248124, 82498250,
   1250124, 2500250, 0, 2500250, (-1308108), 1253712⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.clamp, .split 5, .split 5, .int .det 3 3 3 1 2 2 0 13119 8720,
     .ext .corr 3 3 3 1 1 1 0 12985 8720, .ext .unit 3 3 3 1 1 1 0 12985 8720]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨95710000, 97140000, 97855000, 98570000, 81248124, 82498250,
   0, 2500250, 0, 2500250, (-1419029), 1262885⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.split 3, .split 4, .split 1, .split 0, .clamp, .split 1, .clamp,
     .ext .det 2 4 2 1 2 2 6769 6769 7208, .clamp, .ext .corr 2 4 2 1 2 2 6769 6769 6883, .split 5,
     .splitAt 5 (-655148), .ext .unit 3 4 2 1 2 2 14069 0 7797,
     .ext .det 3 4 2 1 2 2 7035 7035 7797, .split 5, .ext .det 3 4 2 1 2 2 7035 7035 7797,
     .ext .unit 3 4 2 2 1 1 0 14002 7797, .split 0, .ext .unit 2 4 2 1 2 2 6482 6482 6365,
     .ext .unit 3 4 2 1 2 2 6482 6482 7043, .split 1, .split 0, .clamp, .split 0, .clamp,
     .ext .det 0 4 3 1 1 2 6833 6833 6514, .split 1, .clamp, .ext .corr 2 4 3 1 1 2 6814 6814 6995,
     .split 4, .clamp, .ext .corr 2 4 2 1 1 2 6736 6736 6785, .clamp,
     .ext .corr 2 4 3 1 1 2 6814 6814 6474, .split 5, .splitAt 5 (-628750),
     .ext .unit 3 4 2 1 2 2 14069 0 7377, .ext .det 3 4 2 1 1 2 7001 7001 7377, .split 5,
     .ext .corr 3 4 3 1 1 2 6572 6572 7377, .ext .unit 3 4 3 1 1 2 0 14159 7377, .split 0, .split 4,
     .ext .unit 2 4 2 1 1 2 6736 6736 6089, .ext .unit 2 4 3 1 1 2 6814 6814 5756,
     .ext .unit 3 4 3 1 1 2 6572 6572 6576, .splitAt 4 1875186, .clamp, .split 5, .split 0,
     .ext .corr 2 4 3 1 2 2 6639 6639 6566, .ext .corr 3 4 3 1 2 2 0 13277 7296,
     .ext .unit 3 4 3 1 1 1 0 14092 6902, .clamp, .ext .unit 3 4 10 1 1 1 0 14234 6637]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨94280000, 97140000, 97140000, 98570000, 79998000, 82498250,
   0, 2500250, 2500250, 5000500, (-1605089), 1287099⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.split 2, .clamp, .empty, .split 4, .split 3, .split 2, .clamp, .empty, .split 4, .split 3,
     .clamp, .split 4, .split 2, .clamp, .empty, .split 0, .split 1, .schur false, .split 0,
     .schur false, .clamp, .ext .det 2 4 3 1 1 3 6892 6892 5303, .split 1, .split 1,
     .int .det 3 3 3 1 1 3 6604 6604 7857, .ext .det 3 3 3 1 1 3 6728 6728 7195,
     .int .corr 3 4 3 1 1 3 0 13456 6068, .clamp, .ext .det 2 4 3 1 1 3 0 13785 6013, .clamp,
     .ext .unit 2 4 10 1 1 2 0 14113 6169, .clamp, .ext .unit 2 4 10 1 1 3 0 13927 5618, .clamp,
     .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨94280000, 97140000, 98570000, 100000000, 79998000, 82498250,
   0, 2500250, 0, 5000500, (-1627487), 1309178⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.split 1, .split 4, .split 1, .ext .unit 2 4 2 1 1 1 6348 6348 5242,
     .ext .unit 2 5 2 1 1 1 6348 6348 4354, .split 4, .split 1,
     .ext .unit 2 4 3 1 1 2 6814 6814 3876, .ext .unit 2 5 3 1 1 2 6572 6572 2559, .clamp, .empty,
     .ext .unit 2 5 3 1 1 2 6572 6572 3536]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 79998000, 82498250,
   2500250, 5000500, 0, 5000500, (-1952327), 1310248⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨94280000, 95710000, 97140000, 97855000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1906412), 1713808⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 1 3 3 1 3 3 12620 0 6984, .split 5, .split 5,
     .ext .corr 1 3 3 1 3 3 12620 0 6984, .ext .corr 1 3 3 1 3 3 12620 0 6984, .split 0, .split 2,
     .clamp, .ext .det 1 3 3 1 2 2 13277 0 6745, .split 4, .clamp,
     .ext .det 1 3 3 2 3 3 12687 0 6808, .split 1, .split 5, .ext .det 1 3 10 1 3 3 12763 0 6770,
     .ext .det 1 3 10 1 2 3 13875 0 6770, .ext .det 1 3 10 1 2 3 12606 0 6248, .split 4, .clamp,
     .ext .det 2 3 3 2 2 2 12656 0 7318, .split 5, .ext .det 2 3 3 1 2 3 12745 0 7029, .split 3,
     .ext .det 2 3 3 1 2 3 12745 0 6962, .split 2, .ext .det 2 3 10 1 2 2 12731 0 7152,
     .ext .det 2 3 10 1 3 3 13044 0 7135, .splitAt 5 804566, .split 4, .clamp, .split 5, .split 1,
     .split 0, .ext .det 1 3 3 2 2 2 6706 6706 7051, .ext .det 2 3 3 2 2 2 6328 6328 7578,
     .ext .det 1 3 3 2 2 2 6187 6187 6790, .ext .det 1 3 3 2 2 2 0 13411 7050, .split 2, .split 0,
     .clamp, .split 1, .schur false, .clamp, .ext .det 1 3 3 1 2 2 6639 6639 6275, .split 5,
     .split 3, .split 4, .int .det 2 3 3 1 2 2 6639 6639 7096, .int .det 2 3 3 1 1 3 6728 6728 6833,
     .split 4, .clamp, .int .det 2 3 3 1 2 2 6294 6294 7211, .split 1,
     .int .det 2 3 10 1 2 2 6781 6781 7288, .ext .det 2 3 10 1 2 2 6365 6365 6709, .split 1, .clamp,
     .ext .det 2 3 10 1 2 2 0 12731 7315, .ext .corr 2 3 10 1 2 2 0 12731 6756, .split 5, .split 3,
     .split 1, .split 5, .split 4, .ext .det 1 3 3 2 2 3 6265 6265 7073,
     .ext .det 1 3 10 2 2 3 6337 6337 6805, .ext .det 1 3 10 2 2 3 0 12673 6951, .split 0,
     .ext .det 1 3 10 2 2 3 6337 6337 6194, .ext .det 2 3 10 2 2 3 6477 6477 6662, .split 4, .clamp,
     .split 1, .split 0, .int .det 1 3 10 1 3 3 6381 6381 6935,
     .int .det 2 3 10 1 3 3 6522 6522 7473, .ext .det 1 3 10 1 3 3 6381 6381 6654, .split 0,
     .split 5, .int .det 1 3 10 1 2 3 6937 6937 6460, .ext .det 1 3 10 1 2 3 0 12606 6460, .split 5,
     .int .det 2 3 10 1 2 3 6444 6444 6974, .ext .det 2 3 10 1 2 3 0 12887 6974, .split 3, .split 1,
     .ext .corr 1 3 10 2 2 3 0 12673 6951, .ext .corr 1 3 10 2 2 3 0 12673 6416, .split 5, .split 0,
     .ext .det 1 3 10 1 2 2 0 13562 6611, .ext .corr 2 3 10 1 2 2 0 12731 7135,
     .ext .corr 1 3 10 1 2 2 0 13562 6858, .split 4, .clamp, .ext .unit 1 3 3 2 2 2 0 12374 7050,
     .split 0, .ext .unit 1 3 10 2 2 2 0 13696 6528, .ext .unit 2 3 10 2 2 2 0 12798 7029]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨94280000, 95710000, 97855000, 98570000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1906412), 1713808⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 1 4 3 1 3 3 13727 0 5845, .split 5, .split 5,
     .ext .unit 1 4 3 1 3 3 13727 0 5845, .ext .corr 1 4 3 1 3 3 13550 0 5845, .split 1, .split 0,
     .ext .det 1 4 3 1 2 2 6639 6639 5935, .ext .det 2 4 3 1 2 2 13277 0 6388,
     .ext .det 1 4 3 1 2 2 13414 0 5524, .split 5, .split 4, .clamp, .split 5,
     .ext .det 1 4 3 2 2 2 6740 6740 5944, .ext .corr 1 4 3 2 2 2 0 13481 5944, .split 5, .split 3,
     .split 5, .ext .det 1 4 3 1 2 3 6785 6785 5535, .ext .det 1 4 3 1 2 3 0 13570 5535, .split 4,
     .clamp, .int .det 1 4 10 1 2 2 6775 6775 5767, .split 1, .split 0,
     .ext .det 1 4 10 1 2 2 6778 6778 5609, .ext .det 2 4 10 1 2 2 6781 6781 6056,
     .ext .det 1 4 10 1 2 2 6778 6778 5135, .split 1, .split 5,
     .ext .corr 1 4 10 1 2 2 0 13556 5901, .ext .corr 1 4 10 1 2 2 0 13556 5901,
     .ext .unit 1 4 10 1 2 2 0 13556 5247, .ext .unit 1 4 10 2 2 2 0 13623 5845]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨95710000, 97140000, 97140000, 98570000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1907191), 1714222⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.split 1, .split 5, .split 5, .ext .unit 3 3 3 1 3 3 13432 0 8306, .splitAt 5 (-540374),
     .split 4, .clamp, .ext .corr 3 3 3 2 3 3 13499 0 8352, .splitAt 5 (-763750), .split 0,
     .ext .corr 2 3 3 1 2 3 12745 0 7664, .ext .unit 3 3 3 1 2 3 13276 0 8506,
     .ext .corr 3 3 3 1 2 3 13276 0 8052, .split 4, .clamp, .split 0,
     .ext .det 2 3 3 2 2 2 12656 0 7960, .ext .det 3 3 3 2 2 2 13186 0 8808, .split 5,
     .ext .det 3 3 3 1 2 3 13276 0 8052, .split 3, .ext .det 3 3 3 1 2 3 13276 0 7954,
     .int .det 3 3 10 1 2 2 13262 0 8224, .splitAt 5 800002, .split 4, .clamp, .split 5, .split 5,
     .ext .det 3 3 3 2 2 2 6593 6593 8352, .ext .det 3 3 3 2 2 2 0 13186 8352,
     .ext .corr 3 3 3 2 2 2 0 13186 8352, .split 2, .split 5, .split 3, .split 5,
     .ext .det 3 3 3 1 2 3 6638 6638 7970, .ext .det 3 3 3 1 2 3 0 13276 7970, .split 4, .clamp,
     .int .det 3 3 3 1 2 2 6560 6560 8274, .split 5, .int .det 3 3 10 1 2 2 6631 6631 8064,
     .ext .det 3 3 10 1 2 2 0 13262 8064, .split 0, .split 5, .ext .corr 2 3 10 1 2 2 0 13562 7676,
     .ext .corr 2 3 10 1 2 2 0 12731 7676, .split 5, .ext .corr 3 3 10 1 2 2 0 13262 8518,
     .ext .corr 3 3 10 1 2 2 0 13262 8518, .split 0, .split 2, .split 1, .split 0, .split 5,
     .ext .det 0 3 10 1 2 3 0 0 7775, .split 3, .ext .corr 0 3 10 2 2 3 0 12992 7690,
     .ext .corr 0 3 10 1 2 2 0 12769 7923, .ext .corr 2 3 10 1 2 3 0 0 8151,
     .ext .corr 2 3 10 1 2 3 0 0 7345, .ext .corr 2 3 10 2 2 3 0 0 7643,
     .ext .unit 3 3 10 2 2 3 0 0 8492, .ext .unit 3 3 10 2 2 2 0 13329 8306, .split 2, .split 0,
     .split 1, .split 2, .split 4, .split 0, .clamp, .split 1, .clamp,
     .ext .corr 0 4 2 2 2 2 6549 6549 7047, .split 2, .clamp, .ext .corr 0 4 2 1 2 2 0 0 6730,
     .clamp, .ext .corr 0 4 3 2 2 2 0 0 6729, .split 2, .clamp, .split 0, .clamp,
     .ext .corr 2 4 2 1 2 2 0 0 7129, .ext .unit 2 4 2 1 2 2 0 0 7302,
     .ext .unit 2 4 3 2 2 2 0 0 7213, .split 5, .splitAt 5 (-794188),
     .ext .unit 2 4 3 1 2 3 13852 0 6709, .split 3, .ext .corr 2 4 3 1 2 3 13590 0 6640, .clamp,
     .ext .det 2 4 3 1 2 2 6848 6848 6831, .split 5, .split 5, .ext .det 2 4 3 1 2 2 6848 6848 6709,
     .ext .corr 2 4 3 1 2 2 0 13695 6709, .ext .unit 2 4 10 1 1 2 0 13770 6709, .split 4,
     .ext .unit 2 4 3 2 2 2 0 0 7045, .split 3, .ext .unit 2 4 3 1 2 3 0 0 6623,
     .ext .unit 2 4 10 1 2 2 0 0 6821, .split 3, .ext .unit 2 4 3 1 2 2 0 0 6195, .clamp,
     .ext .unit 2 4 10 1 2 2 0 0 6075, .ext .unit 3 4 3 1 2 2 0 0 7347,
     .ext .unit 3 4 4 2 3 3 0 0 6948]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨94280000, 97140000, 98570000, 100000000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1929203), 1735901⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 0, .split 1, .split 2, .split 1, .split 0, .ext .unit 1 4 3 1 2 2 6639 6639 4656,
     .ext .unit 2 4 3 1 2 2 6639 6639 5012, .ext .unit 1 5 3 1 2 2 6639 6639 3998,
     .ext .unit 1 5 4 2 3 3 0 0 4414, .ext .unit 1 5 3 1 2 2 0 0 2227,
     .ext .unit 3 5 3 1 2 2 0 0 4171]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨94280000, 95710000, 97140000, 97855000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-2009341), (-191274)⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 5, .ext .unit 1 3 4 1 2 10 14160 0 5427, .split 4, .split 2, .split 3, .clamp, .split 0,
     .schur true, .split 5, .clamp, .ext .corr 2 3 3 1 1 3 12678 0 6238,
     .ext .det 2 3 3 1 1 3 13456 0 6238, .clamp, .empty, .split 5, .split 1, .split 3,
     .ext .corr 1 3 10 1 2 4 12748 0 6197, .ext .corr 1 3 10 1 2 3 12606 0 6355,
     .ext .unit 1 3 10 1 2 10 12748 0 5646, .split 3, .split 5,
     .ext .corr 1 3 10 1 2 10 12748 0 5903, .ext .det 1 3 10 1 2 10 12748 0 5903, .split 5,
     .ext .det 1 3 10 1 2 3 12606 0 6053, .ext .det 1 3 10 1 2 3 12606 0 6053, .split 2, .clamp,
     .empty, .split 3, .split 5, .ext .unit 1 3 10 1 1 10 12681 0 4473, .split 4, .split 1,
     .ext .corr 1 3 10 1 1 10 12681 0 5264, .ext .corr 1 3 10 1 1 10 12681 0 4545, .clamp, .split 1,
     .split 0, .ext .corr 1 3 5 1 1 10 12916 0 4186, .ext .corr 2 3 5 1 1 10 13197 0 4557,
     .ext .unit 1 3 5 1 1 10 12916 0 3468, .clamp, .empty]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨94280000, 95710000, 97140000, 97855000, 82498250, 84998500,
   0, 2500250, 2500250, 3750374, (-191274), 1626498⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.split 5, .split 2, .split 0, .clamp, .split 3, .clamp, .ext .det 1 3 10 1 1 3 6870 6870 5790,
     .split 0, .schur false, .clamp, .ext .det 1 3 10 1 2 3 0 13875 6026, .split 3, .split 5,
     .split 1, .ext .det 2 3 10 1 1 3 6870 6870 6538, .ext .det 2 3 10 1 1 3 6410 6410 5922,
     .split 1, .clamp, .ext .det 2 3 10 1 1 3 0 12820 6538, .ext .corr 2 3 10 1 1 3 0 12820 5922,
     .clamp, .split 4, .split 5, .split 1, .int .det 2 3 10 1 2 2 0 12731 6926,
     .ext .det 2 3 10 1 2 2 6365 6365 6316, .ext .corr 2 3 10 1 2 2 0 13562 6628, .clamp,
     .ext .unit 2 3 10 1 1 2 0 12664 6125, .split 3, .split 5, .split 4, .split 0,
     .int .det 1 3 10 1 2 3 6303 6303 5930, .int .det 2 3 10 1 2 3 6444 6444 6388, .split 0,
     .ext .det 1 3 10 1 1 10 7013 7013 5419, .ext .det 2 3 10 1 1 10 6481 6481 5847, .split 0,
     .split 5, .split 0, .ext .det 1 3 10 1 1 3 0 13741 5596, .ext .corr 1 3 10 1 1 3 0 13741 5796,
     .ext .corr 1 3 10 1 1 3 0 13741 5693, .split 5, .split 2, .ext .corr 2 3 10 1 1 3 0 12820 6164,
     .ext .corr 2 3 10 1 2 10 0 13030 6109, .ext .corr 2 3 10 1 1 3 0 13741 6137, .splitAt 5 261926,
     .split 0, .split 4, .split 1, .int .det 1 3 10 1 2 3 6937 6937 6352,
     .ext .det 1 3 10 1 2 3 6303 6303 5777, .split 5, .ext .det 1 3 5 1 2 3 7172 7172 5547,
     .split 1, .ext .det 1 3 5 1 2 3 0 12841 5852, .ext .det 1 3 5 1 2 3 0 12841 5225, .split 4,
     .split 1, .split 2, .ext .det 2 3 10 1 2 3 6444 6444 6881,
     .int .det 2 3 5 1 2 3 6561 6561 6847, .ext .det 2 3 10 1 2 3 6444 6444 6245, .split 1,
     .split 3, .ext .det 2 3 5 1 2 3 6561 6561 6274, .clamp, .ext .det 2 3 5 1 2 3 6561 6561 6406,
     .split 2, .ext .det 2 3 5 1 2 3 6561 6561 5694, .ext .det 2 3 5 1 2 3 0 0 5624, .split 0,
     .split 4, .split 5, .ext .corr 1 3 5 1 2 3 0 14344 6071, .ext .corr 1 3 5 1 2 3 0 12841 6071,
     .split 5, .split 0, .ext .corr 1 3 5 1 2 3 0 14344 5447, .ext .corr 1 3 5 1 2 3 0 14344 5653,
     .ext .unit 1 3 5 1 2 3 0 14344 5547, .split 4, .split 5, .split 2,
     .ext .corr 2 3 10 1 2 3 0 12887 6580, .ext .corr 2 3 5 1 2 3 0 13122 6543,
     .ext .corr 2 3 5 1 2 3 0 13122 6562, .split 5, .split 1, .ext .corr 2 3 5 1 2 3 0 13122 6334,
     .ext .corr 2 3 5 1 2 3 0 13122 5660, .ext .unit 2 3 5 1 2 3 0 13122 6006, .split 3,
     .ext .unit 1 3 10 1 1 3 0 13741 5955, .ext .unit 1 3 5 1 1 2 0 13897 6100]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨94280000, 95710000, 97140000, 97855000, 82498250, 84998500,
   0, 2500250, 3750374, 5000500, (-191274), 1626498⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.splitAt 5 663088, .split 2, .split 3, .split 4, .split 0, .clamp,
     .ext .det 1 3 10 1 1 3 6270 6270 4928, .splitAt 5 331544, .split 0,
     .ext .det 2 3 10 1 1 3 6870 6870 5219, .ext .det 2 3 10 1 1 3 6870 6870 5441,
     .ext .corr 2 3 10 1 1 3 0 13741 5327, .clamp, .ext .unit 1 3 10 1 1 3 0 12539 4266, .clamp,
     .empty, .split 3, .split 0, .split 4, .split 5, .ext .det 1 3 10 1 1 10 7013 7013 4732,
     .split 1, .ext .corr 1 3 5 1 1 10 0 12916 5068, .ext .unit 1 3 5 1 1 10 0 12916 4370, .split 5,
     .split 1, .ext .det 1 3 5 1 1 10 7247 7247 4186, .split 2, .clamp,
     .ext .unit 1 3 5 1 1 10 7247 7247 3415, .ext .unit 1 3 5 1 1 10 6458 6458 3207,
     .ext .unit 1 3 5 1 1 10 0 14495 3776, .split 4, .split 5, .split 2,
     .ext .det 2 3 10 1 1 10 6481 6481 5179, .ext .det 2 3 5 1 1 10 0 0 5065, .split 1,
     .ext .corr 2 3 5 1 1 10 0 13197 5482, .ext .unit 2 3 5 1 1 10 0 13197 4738, .split 1, .split 5,
     .ext .corr 2 3 5 1 1 10 6599 6599 4557, .ext .unit 2 3 5 1 1 10 0 13197 4557, .split 2, .clamp,
     .ext .unit 2 3 5 1 1 10 6599 6599 3737, .ext .unit 2 3 5 1 1 10 0 0 3525, .clamp, .split 2,
     .clamp, .ext .unit 1 3 5 1 1 3 0 12774 4655, .split 4, .split 3, .split 2, .clamp,
     .ext .unit 1 3 5 1 2 3 0 12841 4971, .split 0, .split 5, .split 1,
     .ext .corr 1 3 5 1 2 10 6491 6491 5067, .ext .corr 1 3 5 1 2 10 0 0 4346,
     .ext .unit 1 3 5 1 2 10 0 12983 4720, .ext .unit 2 3 5 1 2 10 0 0 5127, .clamp,
     .ext .unit 1 3 5 1 2 3 0 12841 5041, .clamp, .ext .unit 1 3 13 1 1 10 0 13314 3944,
     .ext .unit 1 3 5 1 1 3 0 14210 4648]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨94280000, 95710000, 97855000, 98570000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-2018845), 1636199⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.split 4, .split 5, .split 5, .ext .unit 1 4 3 1 2 10 13713 0 4648, .split 5,
     .ext .unit 1 4 10 1 2 3 13550 0 4648, .split 1, .split 5, .ext .corr 1 4 10 1 2 3 13713 0 5023,
     .ext .det 1 4 10 1 2 3 13713 0 5023, .split 4, .ext .corr 1 4 10 1 2 3 13713 0 4563,
     .ext .unit 1 4 10 1 2 3 13713 0 3854, .split 5, .split 2, .split 3, .splitAt 5 301262,
     .split 1, .ext .det 1 4 10 1 1 3 6823 6823 5034, .ext .corr 1 4 10 1 1 3 6823 6823 4269,
     .split 1, .split 0, .clamp, .ext .corr 1 4 10 1 1 3 0 13646 4854,
     .ext .unit 2 4 10 1 1 3 0 13927 5235, .ext .unit 1 4 10 1 1 3 0 13646 4269, .clamp, .split 4,
     .split 5, .split 5, .ext .det 1 4 10 1 2 2 0 13556 5060, .ext .corr 1 4 10 1 2 2 0 13556 5060,
     .ext .unit 1 4 10 1 2 2 0 13556 5060, .clamp, .ext .unit 1 4 10 1 1 2 0 13489 4438, .split 0,
     .split 3, .splitAt 5 301262, .split 1, .ext .det 1 4 10 1 2 10 6927 6927 4740,
     .ext .corr 1 4 10 1 2 10 0 0 3979, .split 4, .split 0, .ext .corr 1 4 10 1 2 3 0 13713 4597,
     .ext .unit 1 4 10 1 2 3 0 13713 4762, .ext .unit 1 4 10 1 1 10 0 13788 4016, .split 1,
     .splitAt 5 301262, .split 4, .ext .det 1 4 10 1 2 3 6856 6856 5138,
     .ext .corr 1 4 5 1 2 3 6775 6775 4512, .split 2, .ext .unit 1 4 5 1 2 3 0 13947 4880,
     .ext .unit 1 4 5 1 2 3 0 13550 4820, .split 4, .split 0, .ext .unit 1 4 5 1 2 3 6775 6775 4328,
     .ext .unit 1 4 5 1 2 3 0 0 4492, .ext .unit 1 4 5 1 2 3 0 0 3664, .split 2, .split 4,
     .splitAt 5 301262, .ext .corr 2 4 10 1 2 3 0 0 5120, .split 3,
     .ext .unit 2 4 10 1 1 3 0 13741 5071, .ext .unit 2 4 5 1 2 3 0 14113 5204,
     .ext .unit 2 4 10 1 2 3 0 0 4435, .ext .unit 2 4 5 1 2 3 0 0 4737,
     .ext .unit 1 4 5 1 1 3 0 13880 4648, .split 2, .split 3, .split 4, .split 1, .split 0,
     .ext .unit 1 4 10 1 1 3 6823 6823 3793, .ext .unit 2 4 10 1 1 3 6963 6963 4116,
     .ext .unit 1 4 10 1 1 3 6823 6823 2915, .clamp, .ext .unit 1 4 10 1 1 3 0 13646 2031, .clamp,
     .empty, .split 4, .split 0, .split 1, .splitAt 5 125354, .split 3, .split 2,
     .ext .unit 1 4 10 1 1 4 6894 6894 3608, .ext .unit 1 4 10 1 2 10 0 0 3464, .clamp,
     .ext .unit 1 4 5 1 2 3 0 13550 3622, .ext .unit 1 4 5 1 1 3 0 13880 3569,
     .ext .unit 1 4 5 1 1 10 0 0 2458, .ext .unit 2 4 5 1 1 10 0 0 3356, .split 0,
     .ext .unit 1 4 5 1 1 10 7011 7011 3559, .ext .unit 2 4 5 1 1 10 0 0 3853]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨95710000, 97140000, 97140000, 97855000, 82498250, 83748374,
   0, 2500250, 2500250, 5000500, (-1989074), 1617150⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.splitAt 4 3750374, .split 3, .split 0, .splitAt 5 71230, .splitAt 5 (-589446),
     .ext .unit 2 3 3 1 2 3 12745 0 6801, .split 5, .ext .det 2 3 3 1 1 3 12678 0 6801,
     .ext .det 2 3 10 1 1 3 6410 6410 6801, .splitAt 5 731848, .split 5, .split 1,
     .ext .det 2 3 10 1 1 3 0 12820 7127, .ext .det 2 3 10 1 1 3 0 12820 6459, .split 2,
     .ext .corr 2 3 10 1 1 3 0 13741 6825, .ext .corr 2 3 4 1 1 3 0 13741 6777,
     .ext .unit 2 3 10 1 1 3 0 12820 6801, .split 2, .clamp, .split 5, .split 4, .split 1,
     .int .det 3 3 3 1 1 3 6604 6604 8177, .ext .det 3 3 3 1 1 3 0 0 7465, .clamp,
     .ext .det 3 3 10 1 1 3 6676 6676 7269, .split 4, .split 5,
     .ext .corr 3 3 10 1 1 3 0 13351 7829, .ext .unit 3 3 10 1 1 2 0 13195 7829,
     .ext .unit 3 3 10 1 1 3 0 13351 7269, .split 1, .split 4, .split 0, .split 2, .clamp, .split 5,
     .ext .corr 3 3 3 1 1 3 0 0 7926, .split 5, .ext .corr 3 3 10 1 1 3 0 0 7926,
     .ext .unit 3 3 10 1 1 3 0 13351 7926, .ext .unit 3 3 10 1 1 3 0 0 7906,
     .ext .unit 3 3 10 1 1 3 0 0 8380, .ext .unit 3 3 10 1 1 3 0 0 7579,
     .ext .unit 3 3 10 1 1 3 0 0 7138, .clamp, .split 2, .clamp,
     .ext .unit 3 3 10 1 1 2 0 13195 7398, .split 4, .split 5, .split 3, .split 5,
     .int .det 3 3 10 1 2 3 0 13418 7538, .ext .corr 3 3 10 1 2 3 0 13418 7538, .clamp,
     .ext .corr 3 3 10 1 2 2 0 13262 7731, .ext .unit 3 3 10 1 1 2 0 13195 7625, .clamp,
     .ext .unit 3 3 5 1 1 2 0 13429 7046, .split 3, .splitAt 4 4375436, .split 2, .clamp,
     .ext .unit 3 3 10 1 1 3 0 13351 6180, .split 0, .split 3, .split 3, .clamp,
     .ext .det 2 3 10 1 1 10 6481 6481 5759, .clamp, .ext .corr 2 3 10 1 1 3 0 12820 5769, .clamp,
     .ext .unit 2 3 5 1 1 3 0 13055 5804, .ext .unit 3 3 10 1 1 3 0 0 6430, .clamp,
     .ext .unit 3 3 10 1 1 3 0 13351 5164, .clamp, .empty]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨95710000, 97140000, 97140000, 97855000, 83748374, 84998500,
   0, 2500250, 2500250, 5000500, (-1989074), 1617150⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.split 0, .split 4, .split 2, .split 1, .split 0, .split 5, .splitAt 5 (-785860),
     .ext .unit 0 3 10 1 2 10 13068 0 6968, .split 5, .ext .corr 0 3 10 1 2 3 12925 0 6968,
     .ext .det 0 3 10 1 2 3 0 0 6968, .split 5, .split 3, .splitAt 5 348628,
     .ext .det 0 3 10 1 1 3 0 0 6892, .ext .corr 0 3 10 1 1 3 0 12858 6892, .splitAt 5 348628,
     .split 4, .ext .det 0 3 10 1 2 3 0 0 7354, .ext .det 0 3 5 1 2 3 0 0 6809, .split 4,
     .ext .corr 0 3 5 1 2 3 0 13160 7354, .ext .corr 0 3 5 1 2 3 0 13160 6809,
     .ext .unit 0 3 5 1 1 3 0 13093 6968, .split 3, .ext .unit 2 3 4 1 2 10 0 0 7225,
     .ext .unit 2 3 5 1 2 3 0 0 7464, .ext .unit 2 3 10 1 2 3 0 0 6451,
     .ext .unit 2 3 10 1 2 3 0 0 6745, .split 2, .clamp, .split 3, .split 5, .split 4,
     .ext .corr 2 3 10 1 1 10 0 0 5672, .ext .unit 2 3 5 1 1 10 0 0 4646,
     .ext .unit 2 3 5 1 1 10 0 13197 5202, .clamp, .ext .unit 2 3 5 1 1 3 0 13055 5366,
     .ext .unit 2 3 5 1 1 10 0 0 5111, .ext .unit 3 3 10 1 2 4 0 0 6800]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨95710000, 97140000, 97855000, 98570000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-1995551), 1623532⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 2, .clamp, .split 0, .split 4, .split 2, .clamp, .split 3, .split 5, .split 1, .split 0,
     .ext .corr 0 4 3 1 1 3 6911 6911 5610, .ext .corr 2 4 3 1 1 3 0 0 5882,
     .ext .unit 2 4 3 1 1 3 0 0 4887, .ext .unit 2 4 10 1 1 3 0 13927 5331, .clamp,
     .ext .unit 2 4 10 1 1 2 0 13770 5484, .ext .unit 2 4 10 1 1 3 0 0 5328, .split 2, .clamp,
     .ext .unit 2 4 5 1 1 3 0 14161 3467, .ext .unit 2 4 5 1 1 3 0 0 3275,
     .ext .unit 3 4 10 1 1 3 0 0 5093, .ext .unit 3 4 10 1 2 4 0 0 4567]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨94280000, 97140000, 97140000, 98570000, 82498250, 84998500,
   2500250, 5000500, 2500250, 5000500, (-2411831), 1639083⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.clamp, .split 4, .split 2, .clamp, .empty, .split 3, .split 4, .split 5, .split 2, .clamp,
     .ext .unit 2 4 5 1 2 2 0 14031 6467, .split 0, .splitAt 3 2812780, .split 1, .split 4,
     .split 5, .int .det 1 3 5 1 3 3 0 12997 6598, .ext .corr 1 3 5 1 3 3 0 12997 6598, .clamp,
     .ext .corr 1 3 5 1 2 3 0 12841 6353, .split 2, .clamp, .ext .unit 1 4 5 1 2 3 0 13947 5111,
     .ext .unit 1 4 5 1 3 3 0 0 5088, .clamp, .ext .unit 1 4 5 1 2 2 0 13791 5780,
     .ext .unit 3 4 5 1 3 3 0 0 7184, .ext .unit 2 4 5 1 2 2 0 14072 6451, .clamp,
     .ext .unit 2 4 5 1 2 2 0 14072 5782, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨94280000, 97140000, 98570000, 100000000, 82498250, 84998500,
   0, 5000500, 2500250, 5000500, (-2436108), 1662803⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.split 1, .split 0, .split 3, .split 2, .clamp, .split 4, .split 1,
     .ext .unit 1 4 10 1 1 3 6823 6823 3360, .ext .unit 1 5 10 1 1 3 0 0 2013,
     .ext .unit 1 5 5 1 1 3 7105 7105 2901, .ext .unit 1 5 10 1 2 4 0 0 4132, .clamp, .split 2,
     .clamp, .empty, .ext .unit 1 5 13 1 2 2 0 0 4302, .ext .unit 3 5 5 1 2 3 0 0 4872,
     .ext .unit 2 5 5 1 2 3 0 0 2316]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 79998000, 84998500,
   5000500, 10001000, 0, 10001000, (-5000500), 1796875⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 84998500, 89999000,
   0, 10001000, 0, 10001000, (-8335425), (-2830936)⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 3, .split 0, .split 1, .clamp, .split 4, .split 4, .clamp,
     .ext .unit 2 2 4 2 5 5 13334 0 10000, .split 2, .ext .unit 2 2 5 1 4 5 15695 0 8986, .split 3,
     .clamp, .ext .unit 2 2 5 1 10 13 16492 0 8060, .split 3, .split 4,
     .ext .unit 2 2 13 1 5 5 16961 0 10000, .ext .unit 2 2 13 1 5 13 17757 0 8116, .clamp, .empty,
     .split 2, .clamp, .empty, .split 3, .clamp, .split 4, .split 2, .clamp, .empty, .split 0,
     .split 1, .split 3, .gram, .ext .unit 1 1 13 1 10 14 18782 0 7186, .gram,
     .ext .unit 3 2 13 1 10 14 15341 0 8472, .gram, .clamp, .empty, .split 4, .split 3, .gram,
     .clamp, .split 2, .clamp, .empty, .split 2, .ext .unit 2 4 13 1 5 5 0 0 6671,
     .ext .unit 2 4 13 1 13 13 0 0 6620, .split 3, .gram, .clamp, .empty, .split 4, .split 1,
     .split 3, .gram, .clamp, .split 2, .clamp, .empty, .split 2, .ext .unit 4 2 13 1 5 5 0 0 14990,
     .ext .unit 4 2 13 1 13 13 0 0 15107, .gram, .split 3, .split 4, .gram, .gram, .clamp, .empty,
     .clamp, .empty]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88123812,
   3750374, 4375436, 3750374, 4375436, (-378908), 408672⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.split 3, .split 5, .split 5, .ext .det 1 1 14 1 10 10 13615 0 9811, .split 4, .split 2,
     .ext .det 1 1 14 1 10 10 6807 6807 10000, .split 0, .ext .det 1 1 14 1 10 10 6807 6807 9761,
     .ext .det 1 1 14 1 10 10 6807 6807 10256, .split 2, .clamp,
     .ext .corr 1 1 14 1 10 10 6807 6807 9619, .split 4, .ext .corr 1 1 14 1 10 10 6807 6807 9705,
     .clamp, .ext .corr 1 1 14 1 10 10 6807 6807 9494, .split 5, .split 4, .split 0, .split 3,
     .ext .corr 1 1 14 1 10 10 0 17517 9679, .clamp, .ext .corr 1 1 14 1 10 10 0 13615 9758,
     .split 2, .ext .corr 1 1 14 1 10 10 0 13615 10252, .split 1,
     .ext .corr 1 1 14 1 10 10 0 13615 10507, .ext .corr 1 1 14 1 10 10 0 13615 10000, .split 1,
     .split 0, .ext .corr 1 1 14 1 10 10 0 17517 9624, .ext .corr 1 1 14 1 10 10 0 17517 10114,
     .split 0, .ext .corr 1 1 14 1 10 10 0 17517 9130, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 9605, .ext .corr 1 1 14 1 10 10 0 13615 9586, .split 4,
     .split 3, .ext .corr 1 1 14 1 10 10 0 17517 9910, .clamp,
     .ext .corr 1 1 14 1 10 10 0 13615 10000, .split 4, .ext .corr 1 1 14 1 10 10 0 17517 9712,
     .ext .corr 1 1 14 1 10 10 0 17517 9506, .clamp, .split 2, .clamp,
     .ext .corr 1 1 14 1 10 10 0 13615 10000, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9641, .ext .corr 1 1 14 1 10 10 0 13615 10163,
     .ext .corr 1 1 14 1 10 10 0 17517 9893, .clamp, .ext .unit 1 1 14 1 10 10 0 13615 10000]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3750374, 4375436, 3750374, 4062904, (-378908), 408672⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.clamp, .split 5, .split 5, .ext .det 1 1 14 1 10 10 13615 0 10000, .split 2, .split 3,
     .ext .det 1 1 14 1 10 10 6807 6807 9904, .clamp, .ext .corr 1 1 14 1 10 10 6807 6807 10000,
     .split 0, .split 1, .split 0, .ext .det 1 1 14 1 10 10 6807 6807 9880,
     .ext .det 1 1 14 1 10 10 0 0 10124, .ext .det 1 1 14 1 10 10 0 0 9501,
     .ext .corr 1 1 14 1 10 10 0 0 10265, .split 5, .split 2, .split 3, .split 4,
     .ext .corr 1 1 14 1 10 10 0 13615 10000, .ext .corr 1 1 14 1 10 10 0 13615 9805, .clamp,
     .ext .corr 1 1 14 1 10 10 0 13615 10000, .split 0, .split 1, .split 3, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9785, .ext .corr 1 1 14 1 10 10 0 13615 10023, .clamp,
     .ext .corr 1 1 14 1 10 10 0 13615 10000, .ext .corr 1 1 14 1 10 10 0 0 9501,
     .ext .corr 1 1 14 1 10 10 0 0 10265, .split 0, .split 1, .split 3,
     .ext .corr 1 1 14 1 10 10 0 17517 9905, .clamp, .ext .corr 1 1 14 1 10 10 0 13615 10000,
     .split 2, .ext .corr 1 1 14 1 10 10 0 13615 9510, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9387, .ext .corr 1 1 14 1 10 10 0 0 9620, .split 4, .clamp,
     .ext .corr 1 1 14 1 10 10 0 13615 10257, .split 1, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 10415, .ext .corr 1 1 14 1 10 10 0 0 10419,
     .ext .corr 1 1 14 1 10 10 0 0 9894]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3750374, 4375436, 4062904, 4375436, (-378908), 408672⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.split 5, .split 3, .split 2, .split 5, .ext .det 1 1 14 1 10 10 6807 6807 9581, .split 1,
     .split 0, .ext .corr 1 1 14 1 10 10 6807 6807 9596, .ext .corr 1 1 14 1 10 10 6807 6807 10097,
     .split 0, .ext .corr 1 1 14 1 10 10 6807 6807 9089, .ext .corr 1 1 14 1 10 10 0 0 9565,
     .split 1, .split 0, .split 4, .ext .corr 1 1 14 1 10 10 6807 6807 9686,
     .ext .corr 1 1 14 1 10 10 6807 6807 9459, .ext .corr 1 1 14 1 10 10 0 0 10084,
     .ext .corr 1 1 14 1 10 10 0 0 9292, .split 2, .split 4, .clamp,
     .ext .corr 1 1 14 1 10 10 6807 6807 10000, .clamp, .split 0,
     .ext .corr 1 1 14 1 10 10 6807 6807 9620, .ext .corr 1 1 14 1 10 10 6807 6807 10165, .split 0,
     .split 1, .split 3, .split 0, .ext .corr 1 1 14 1 10 10 6807 6807 9758,
     .ext .corr 1 1 14 1 10 10 0 0 10017, .clamp, .ext .corr 1 1 14 1 10 10 6807 6807 10000,
     .ext .corr 1 1 14 1 10 10 0 0 9455, .ext .corr 1 1 14 1 10 10 0 0 10291, .split 1, .split 3,
     .split 5, .split 2, .split 5, .split 0, .ext .corr 1 1 14 1 10 10 0 13615 9596,
     .ext .corr 1 1 14 1 10 10 0 13615 10097, .ext .corr 1 1 14 1 10 10 0 13615 9837, .split 0,
     .split 5, .split 0, .ext .corr 1 1 14 1 10 10 0 13615 9457,
     .ext .corr 1 1 14 1 10 10 0 13615 9695, .ext .corr 1 1 14 1 10 10 0 13615 9574,
     .ext .corr 1 1 14 1 10 10 0 0 10084, .split 0, .split 4,
     .ext .corr 1 1 14 1 10 10 0 17517 9694, .ext .corr 1 1 14 1 10 10 0 17517 9473, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 10097, .split 2, .ext .corr 1 1 14 1 10 10 0 13615 10087,
     .ext .corr 1 1 14 1 10 10 0 0 10080, .split 5, .split 0, .split 4, .clamp, .split 2,
     .ext .corr 1 1 14 1 10 10 6807 6807 10000, .ext .corr 1 1 14 1 10 10 0 13615 10000, .split 2,
     .ext .corr 1 1 14 1 10 10 0 13615 9887, .split 3, .ext .corr 1 1 14 1 10 10 0 13615 9767,
     .ext .corr 1 1 16 1 10 10 0 15370 10000, .split 2, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 10415, .ext .corr 1 1 14 1 10 10 0 0 10719,
     .ext .corr 1 1 14 1 10 10 0 0 10577, .split 4, .clamp, .split 0,
     .ext .corr 1 1 14 1 10 10 0 17517 10000, .ext .corr 1 1 14 1 10 10 0 13615 10556, .split 2,
     .ext .unit 1 1 14 1 10 10 0 17517 10156, .split 2, .ext .unit 1 1 16 1 10 10 0 15370 10155,
     .ext .unit 1 1 16 1 10 10 0 15370 10155, .split 0, .split 2, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 8980, .ext .corr 1 1 14 1 10 10 0 0 9202,
     .ext .corr 1 1 14 1 10 10 0 13615 9089, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9345, .ext .corr 1 1 14 1 10 10 0 0 9592, .split 0,
     .ext .corr 1 1 14 1 10 10 0 13615 9345, .ext .corr 1 1 14 1 10 10 0 13615 9592, .split 3,
     .split 2, .split 1, .ext .corr 1 1 14 1 10 10 0 0 9197, .ext .corr 1 1 14 1 10 10 0 0 8935,
     .ext .corr 1 1 14 1 10 10 0 0 9051, .split 2, .split 5, .ext .corr 1 1 14 1 10 10 0 0 9458,
     .ext .unit 1 1 14 1 10 10 0 13615 9458, .ext .unit 1 1 16 1 10 10 0 0 9452, .split 2, .split 3,
     .ext .corr 1 1 14 1 4 10 0 0 9565, .ext .unit 1 1 14 1 10 10 0 0 10000,
     .ext .unit 1 1 14 1 10 10 0 0 9758]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88748874,
   3750374, 4375436, 3750374, 4375436, 408672, 1196254⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.split 5, .split 3, .split 5, .split 2, .split 4, .ext .corr 1 1 14 1 10 10 0 17517 10000,
     .ext .unit 1 1 14 1 10 10 0 17517 9610, .split 4, .split 3, .split 0,
     .ext .corr 1 1 14 1 10 10 0 17517 9663, .split 1, .ext .corr 1 1 14 1 10 10 0 13615 10411,
     .ext .corr 1 1 14 1 10 10 0 13615 9898, .clamp, .ext .unit 1 1 14 1 10 10 0 17517 10000,
     .split 0, .ext .unit 1 1 14 1 10 10 0 17517 9333, .split 1,
     .ext .unit 1 1 14 1 10 10 0 17517 10091, .ext .unit 1 1 14 1 10 10 0 13615 9554,
     .ext .unit 1 1 14 1 10 10 0 17517 9802, .clamp, .split 0,
     .ext .unit 1 1 14 1 10 10 0 17517 9739, .ext .unit 1 1 14 1 10 10 0 17517 10282,
     .ext .unit 1 1 14 1 10 10 0 17517 10000]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 87498750, 88123812,
   3750374, 4375436, 4375436, 5000500, (-378908), 997808⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.clamp, .split 3, .split 4, .split 2, .clamp, .ext .unit 1 1 14 1 3 4 0 13473 9191, .split 5,
     .split 4, .split 5, .split 0, .ext .corr 1 1 14 1 10 10 0 13615 9042,
     .ext .corr 1 1 14 1 10 10 0 13615 9512, .ext .corr 1 1 14 1 10 10 0 17517 9269, .clamp,
     .ext .unit 1 1 14 1 10 10 0 17517 9031, .ext .unit 1 1 14 1 10 10 0 13615 9152, .clamp,
     .ext .unit 1 1 14 1 3 10 0 13473 8678, .clamp, .ext .unit 1 1 14 1 10 10 0 17517 9295]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨94280000, 94637500, 94280000, 94995000, 88123812, 88748874,
   3750374, 4375436, 4375436, 5000500, (-378908), 264728⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.split 1, .split 2, .clamp, .split 4, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 10 6807 6807 9140, .split 5, .ext .corr 1 1 14 1 10 10 0 17517 9140,
     .ext .corr 1 1 14 1 10 10 0 13615 9140, .clamp, .split 5,
     .ext .corr 1 1 14 1 10 10 0 17517 9525, .ext .corr 1 1 14 1 10 10 0 17517 9525, .clamp,
     .split 3, .split 4, .ext .corr 1 1 14 1 10 10 0 17517 8760, .clamp,
     .ext .corr 1 1 16 1 10 10 0 15370 8486, .clamp, .empty, .split 4, .split 3, .split 5, .split 0,
     .ext .corr 1 1 14 1 10 5 13849 0 8980, .ext .corr 1 1 14 1 10 5 0 0 9210, .split 5, .split 4,
     .ext .corr 1 1 14 1 10 10 0 13615 9219, .ext .corr 1 1 14 1 10 5 0 13849 8964, .split 4,
     .ext .corr 1 1 14 1 10 10 0 13615 9219, .ext .corr 1 1 16 1 10 10 0 15370 8964, .clamp,
     .split 5, .split 4, .ext .corr 1 1 14 1 10 10 6807 6807 9629, .clamp,
     .ext .corr 1 1 16 1 10 10 7685 7685 9362, .split 5, .split 4, .split 0,
     .ext .corr 1 1 16 1 10 10 0 15370 9501, .ext .corr 1 1 16 1 10 10 0 15370 9762, .split 1,
     .ext .corr 1 1 16 1 10 10 0 15370 9501, .ext .corr 1 1 16 1 10 10 0 15370 9221, .split 4,
     .ext .corr 1 1 16 1 10 10 0 15370 9629, .ext .unit 1 1 16 1 10 10 0 15370 9362, .clamp,
     .split 3, .split 5, .split 4, .ext .corr 1 1 14 1 10 5 6925 6925 8691, .clamp,
     .ext .corr 1 1 16 1 10 5 7803 7803 8401, .split 5, .split 4, .split 0,
     .ext .corr 1 1 16 1 10 5 0 15605 8581, .ext .corr 1 1 16 1 10 5 0 0 8805, .split 0,
     .ext .corr 1 1 16 1 10 5 0 15605 8293, .ext .corr 1 1 16 1 10 5 0 0 8512, .split 2,
     .ext .unit 1 1 16 1 10 10 0 15370 8568, .ext .unit 1 1 16 1 10 5 0 15605 8528, .clamp,
     .split 2, .clamp, .ext .unit 1 1 16 1 10 10 0 15370 8944, .split 3,
     .ext .unit 1 1 16 1 10 10 0 15370 8808, .shep 5 1 1 16 1 10 10, .split 2, .clamp, .split 4,
     .split 3, .split 5, .ext .corr 1 1 14 1 10 10 0 0 8614, .split 5,
     .ext .corr 1 1 14 1 10 10 0 13615 8614, .ext .corr 1 1 14 1 10 10 0 13615 8614, .clamp,
     .split 5, .split 0, .ext .corr 1 1 14 1 10 10 0 13615 8854, .ext .corr 1 1 14 1 10 10 0 0 9093,
     .ext .unit 1 1 14 1 10 10 0 13615 8971, .clamp, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 10 0 13615 8073, .ext .unit 1 1 14 1 10 10 0 13615 8073, .clamp, .empty,
     .split 4, .split 1, .split 0, .split 3, .ext .corr 1 1 14 1 10 5 0 0 8585, .split 2, .clamp,
     .ext .corr 1 1 16 1 10 10 0 0 8964, .ext .unit 1 1 16 1 10 10 0 0 8943,
     .ext .unit 1 1 14 1 10 10 0 0 8993, .ext .unit 1 1 14 1 10 10 0 0 8592, .split 2, .split 3,
     .ext .unit 1 1 16 1 10 5 0 0 8007, .clamp, .shep 5 1 1 16 1 10 10,
     .ext .unit 1 1 16 1 10 5 0 0 8126]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨94637500, 94995000, 94280000, 94995000, 88123812, 88748874,
   3750374, 4375436, 4375436, 5000500, (-378908), 264728⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.split 1, .split 2, .clamp, .split 4, .split 3, .split 5, .ext .corr 1 1 14 1 10 10 0 0 9626,
     .split 5, .ext .corr 1 1 14 1 10 10 0 13615 9626, .ext .corr 1 1 14 1 10 10 0 13615 9626,
     .clamp, .split 5, .ext .corr 1 1 14 1 10 10 0 13615 10071,
     .ext .unit 1 1 14 1 10 10 0 13615 10071, .clamp, .split 3, .split 5,
     .ext .corr 1 1 14 1 10 10 0 13615 9094, .ext .unit 1 1 14 1 10 10 0 13615 9094, .clamp, .empty,
     .split 1, .split 0, .split 4, .split 3, .ext .corr 1 1 14 1 10 5 0 0 9592, .split 2, .clamp,
     .ext .corr 1 1 16 1 10 10 0 0 10055, .ext .unit 1 1 16 1 10 10 0 0 10047, .split 2, .clamp,
     .split 3, .ext .corr 1 1 16 1 10 5 0 0 9058, .clamp, .shep 5 1 1 16 1 10 10,
     .ext .unit 1 1 16 1 10 5 0 0 9228, .split 4, .ext .unit 1 1 14 1 10 10 0 0 10094,
     .ext .unit 1 1 16 1 10 5 0 0 9519, .split 4, .ext .unit 1 1 14 1 10 10 0 0 9665,
     .ext .unit 1 1 16 1 10 5 0 0 9082, .split 2, .clamp, .split 4, .split 3,
     .ext .corr 1 1 14 1 10 10 0 0 9073, .ext .unit 1 1 14 1 10 10 0 0 9486,
     .ext .unit 1 1 16 1 10 10 0 0 8698, .ext .unit 1 1 14 1 10 5 0 0 8935]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 88123812, 88748874,
   3750374, 4375436, 4375436, 5000500, 264728, 908364⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.split 5, .split 4, .split 3, .split 5, .split 2, .split 0,
     .ext .unit 1 1 14 1 10 10 0 17517 8880, .ext .unit 1 1 14 1 10 10 0 13615 9353, .split 2,
     .ext .unit 1 1 16 1 10 10 0 15370 9072, .ext .unit 1 1 16 1 10 10 0 15370 9047,
     .ext .unit 1 1 16 1 10 10 0 15370 9085, .split 2, .ext .unit 1 1 16 1 10 10 0 15370 9507,
     .ext .unit 1 1 16 1 10 10 0 15370 9478, .split 2, .ext .unit 1 1 16 1 10 10 0 15370 8751,
     .split 0, .ext .unit 1 1 16 1 10 10 0 15370 8443, .ext .unit 1 1 16 1 10 10 0 15370 8931,
     .ext .unit 1 1 16 1 10 10 0 15370 9006]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 87498750, 88123812,
   3750374, 4375436, 3750374, 5000500, (-378908), 1218789⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 4, .splitAt 5 365242, .split 3, .split 1, .split 5, .split 5,
     .ext .det 1 2 14 1 10 10 13896 0 9039, .split 0, .split 4,
     .ext .det 1 2 14 1 10 10 6948 6948 9021, .ext .corr 1 2 14 1 10 10 6948 6948 8612,
     .ext .corr 1 2 14 1 4 10 0 0 9270, .split 4, .split 5, .split 2,
     .ext .corr 1 2 14 1 10 10 0 13896 9246, .ext .corr 1 2 14 1 10 10 0 13896 9234, .split 0,
     .ext .corr 1 2 14 1 10 10 0 13896 9021, .ext .corr 1 2 14 1 10 10 0 13896 9475, .split 5,
     .split 5, .ext .corr 1 2 14 1 10 10 0 13896 8825, .ext .corr 1 2 14 1 10 10 0 13896 8825,
     .split 0, .ext .corr 1 2 14 1 10 10 0 13896 8612, .ext .corr 1 2 14 1 10 10 0 13896 9053,
     .split 0, .split 2, .split 4, .split 5, .ext .det 1 2 14 1 10 10 0 0 8506,
     .ext .corr 1 2 14 1 10 10 0 0 8506, .clamp, .ext .corr 1 2 14 1 10 10 0 0 8087,
     .ext .corr 1 2 14 1 10 10 0 0 8272, .ext .corr 1 2 14 1 10 10 0 0 8710, .clamp, .split 2,
     .clamp, .ext .unit 1 2 14 1 10 10 0 13896 8896, .split 2, .clamp,
     .ext .unit 1 2 14 1 10 10 0 13896 8881, .split 5, .ext .corr 1 2 14 1 10 10 0 0 8870,
     .ext .unit 1 2 14 1 10 10 0 0 8870, .split 3, .split 4, .split 1, .split 2,
     .ext .unit 1 2 14 1 10 10 0 13896 9246, .ext .unit 1 2 14 1 10 10 0 13896 9234,
     .ext .unit 1 2 14 1 10 10 0 13896 8703, .ext .unit 1 2 14 1 10 10 0 13896 8550, .clamp,
     .ext .unit 1 2 14 1 10 10 0 13896 8886, .clamp, .split 2, .clamp,
     .ext .unit 1 2 14 1 3 10 0 13754 7979, .split 1, .split 0, .split 4, .split 2, .clamp,
     .ext .unit 1 2 14 1 10 10 0 13896 8284, .split 3, .ext .unit 1 2 14 1 10 10 0 0 8106,
     .ext .unit 1 2 16 1 10 10 0 0 8425, .clamp, .ext .unit 1 2 16 1 10 10 0 15652 7720,
     .ext .unit 1 2 14 1 10 10 0 0 8445, .ext .unit 1 2 14 1 10 10 0 0 7594]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 88123812, 88748874,
   3750374, 4375436, 3750374, 5000500, (-378908), 1218789⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.clamp, .split 1, .split 0, .split 4, .split 2, .split 3, .split 5, .split 4,
     .ext .corr 1 2 14 1 10 10 0 0 8998, .ext .corr 1 2 14 1 10 10 0 0 8559, .split 4, .split 2,
     .ext .unit 1 2 14 1 10 10 0 13896 9002, .ext .unit 1 2 14 1 10 10 0 0 8994,
     .ext .unit 1 2 14 1 10 10 0 0 8559, .clamp, .ext .unit 1 2 14 1 10 10 0 0 8908, .split 3,
     .ext .unit 1 2 14 1 10 10 0 0 8757, .ext .unit 1 2 14 1 10 10 0 0 8884, .split 2, .clamp,
     .split 4, .ext .unit 1 2 14 1 10 10 0 0 8215, .ext .unit 1 2 16 1 10 10 0 0 7631,
     .ext .unit 1 2 16 1 10 10 0 0 7854, .split 4, .ext .unit 1 2 14 1 10 10 0 0 9433,
     .ext .unit 1 2 16 1 10 10 0 0 8344, .split 4, .ext .unit 1 2 14 1 10 10 0 0 8600,
     .ext .unit 1 2 16 1 10 10 0 0 7465]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 87498750, 88123812,
   3750374, 4375436, 3750374, 5000500, (-378908), 1218784⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.split 4, .splitAt 5 365242, .split 3, .split 0, .split 5, .split 1, .split 4,
     .ext .det 2 1 14 1 10 10 6948 6948 11086, .clamp, .ext .corr 2 1 14 1 10 10 6948 6948 10680,
     .ext .corr 2 1 14 1 10 10 0 0 10350, .split 5, .split 4, .split 2,
     .ext .corr 2 1 14 1 10 10 0 13896 10816, .ext .corr 2 1 14 1 10 10 0 13896 10829, .split 1,
     .split 2, .clamp, .ext .corr 2 1 14 1 10 10 6948 6948 10681,
     .ext .corr 2 1 14 1 10 10 0 0 10680, .ext .corr 2 1 14 1 10 10 0 0 10133, .split 4, .split 1,
     .ext .corr 2 1 14 1 10 10 0 13896 11086, .ext .corr 2 1 14 1 10 10 0 13896 10554, .split 1,
     .ext .corr 2 1 14 1 10 10 0 13896 10680, .ext .corr 2 1 14 1 10 10 0 13896 10133, .split 1,
     .split 2, .split 4, .split 5, .ext .det 2 1 14 1 10 10 0 0 11756,
     .ext .corr 2 1 14 1 10 10 0 0 11756, .clamp, .ext .corr 2 1 14 1 10 10 0 0 11341,
     .ext .corr 2 1 14 1 10 10 0 0 11575, .ext .corr 2 1 14 1 10 10 0 0 10991, .clamp, .split 2,
     .clamp, .ext .unit 2 1 14 1 10 10 0 13896 11241, .split 2, .clamp,
     .ext .unit 2 1 14 1 10 10 0 13896 11260, .split 5, .ext .corr 2 1 14 1 10 10 0 0 11274,
     .ext .unit 2 1 14 1 10 10 0 0 11274, .split 3, .split 4, .split 0, .split 2,
     .ext .unit 2 1 14 1 10 10 0 13896 10816, .ext .unit 2 1 14 1 10 10 0 13896 10829,
     .ext .unit 2 1 14 1 10 10 0 13896 11490, .ext .unit 2 1 14 1 10 10 0 13896 10720, .clamp,
     .ext .unit 2 1 14 1 10 10 0 13896 11254, .clamp, .split 2, .clamp,
     .ext .unit 2 1 14 1 3 10 0 13754 10236, .split 0, .split 1, .split 4, .split 3, .split 2,
     .clamp, .ext .unit 2 1 14 1 10 10 0 13896 10220, .splitAt 5 411084,
     .ext .corr 2 1 14 1 10 10 0 0 10208, .ext .unit 2 1 14 1 10 10 0 0 10208, .clamp,
     .ext .unit 2 1 14 1 10 4 0 13896 10711, .clamp, .ext .unit 2 1 16 1 10 10 0 15652 9913,
     .ext .unit 2 1 14 1 10 10 0 0 9589, .ext .unit 2 1 14 1 10 10 0 0 10555]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 88123812, 88748874,
   3750374, 4375436, 3750374, 5000500, (-378908), 1218784⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.clamp, .split 0, .split 1, .split 4, .split 2, .split 3, .split 5, .split 4,
     .ext .corr 2 1 14 1 10 10 0 0 11113, .ext .corr 2 1 14 1 10 10 0 0 10678, .split 4, .split 2,
     .ext .unit 2 1 14 1 10 10 0 13896 11108, .ext .unit 2 1 14 1 10 10 0 0 11119,
     .ext .unit 2 1 14 1 10 10 0 0 10678, .clamp, .ext .unit 2 1 14 1 10 10 0 0 11226, .split 3,
     .ext .unit 2 1 14 1 10 10 0 0 10912, .ext .unit 2 1 14 1 10 10 0 0 11256, .clamp, .split 2,
     .split 4, .split 3, .ext .unit 2 1 14 1 10 10 0 0 10188, .ext .unit 2 1 16 1 10 10 0 0 10711,
     .clamp, .ext .unit 2 1 16 1 10 10 0 0 9868, .ext .unit 2 1 16 1 10 10 0 0 10128, .split 4,
     .ext .unit 2 1 14 1 10 10 0 0 10601, .ext .unit 2 1 16 1 10 10 0 0 9523, .split 4,
     .ext .unit 2 1 14 1 10 10 0 0 11628, .ext .unit 2 1 16 1 10 10 0 0 10521]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 87498750, 88748874,
   3750374, 4375436, 3750374, 5000500, (-378908), 1239262⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.split 2, .split 4, .split 4, .clamp, .ext .unit 2 2 7 1 10 10 0 0 10000,
     .ext .unit 2 2 14 1 10 10 0 0 9758, .ext .unit 2 2 14 1 10 10 0 0 8931,
     .ext .unit 2 2 14 1 10 10 0 0 9444]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   4375436, 5000500, 3750374, 5000500, (-378908), 1240695⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.split 2, .clamp, .ext .unit 1 1 16 1 10 10 0 15370 10000, .splitAt 4 4687968, .clamp,
     .split 0, .split 1, .split 2, .clamp, .ext .unit 1 1 16 1 10 10 0 15370 10000, .split 4,
     .clamp, .split 2, .ext .unit 1 1 16 1 10 10 0 15370 10000,
     .ext .unit 1 1 16 1 10 10 0 15370 10000, .clamp, .ext .unit 1 1 16 1 10 10 0 15370 9851,
     .ext .unit 1 2 16 1 10 10 0 0 8706, .ext .unit 2 1 16 1 10 10 0 0 10761, .clamp,
     .ext .unit 1 1 16 1 10 10 0 15370 9643]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 87498750, 88748874,
   2500250, 5000500, 2500250, 5000500, (-2830936), (-475488)⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.split 4, .clamp, .split 1, .split 0, .splitAt 5 (-1605200),
     .ext .unit 1 2 13 1 5 5 13618 0 8154, .split 2, .split 5, .split 4, .clamp,
     .ext .corr 1 2 13 1 10 10 13149 0 8260, .ext .corr 1 2 13 1 10 5 13384 0 7853, .split 0,
     .ext .det 1 2 13 1 10 10 0 0 8003, .ext .det 1 2 13 1 10 10 0 0 8347, .split 3,
     .ext .corr 1 2 13 1 10 5 0 0 7944, .clamp, .ext .corr 1 2 13 1 5 5 0 0 8014,
     .ext .unit 2 2 13 1 5 5 0 0 8944, .ext .unit 1 3 13 1 5 5 0 0 7393, .clamp, .split 1, .split 0,
     .split 3, .split 2, .splitAt 5 (-1175338), .ext .unit 1 2 13 1 10 5 13384 0 6596, .split 4,
     .ext .corr 1 2 13 1 10 5 0 0 7074, .ext .corr 1 2 13 1 10 5 0 0 6040,
     .ext .unit 1 2 13 1 10 5 0 0 6411, .split 2, .clamp, .split 3,
     .ext .corr 1 2 14 1 10 10 0 0 7222, .clamp, .empty, .ext .unit 1 2 14 1 5 5 0 0 7399, .split 3,
     .ext .unit 2 2 13 1 10 5 0 0 7192, .ext .unit 2 2 14 1 10 10 0 0 8486, .split 3,
     .ext .unit 1 3 13 1 10 5 0 0 5400, .ext .unit 1 3 14 1 10 10 0 0 6246]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 87498750, 88748874,
   2500250, 3750374, 2500250, 5000500, (-475488), 1879832⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.split 1, .split 4, .split 0, .split 2, .split 1, .splitAt 5 631970, .split 5,
     .ext .det 1 0 13 1 10 10 0 0 8418, .split 4, .clamp, .ext .corr 1 0 13 2 10 10 0 0 8496,
     .split 0, .split 3, .ext .corr 1 0 13 2 10 10 0 0 7771, .split 3,
     .ext .corr 1 0 14 1 10 10 0 0 8038, .clamp, .ext .corr 1 0 14 1 10 10 0 0 8083,
     .ext .corr 1 0 13 2 10 10 0 0 8287, .splitAt 5 1185692, .split 3, .split 0, .split 4, .split 5,
     .ext .corr 1 0 13 2 10 10 0 13254 8330, .ext .corr 1 0 13 2 10 10 0 13254 8330, .split 2,
     .split 5, .ext .corr 1 0 13 2 3 10 0 13112 7787, .ext .unit 1 0 14 2 3 10 0 13859 7787,
     .ext .unit 1 0 14 2 3 10 0 0 7755, .split 4, .ext .unit 1 0 13 2 10 10 0 0 8671,
     .ext .unit 1 0 14 2 3 10 0 0 8097, .clamp, .split 2, .ext .unit 1 0 14 2 10 10 0 14001 8332,
     .ext .unit 1 0 14 2 10 10 0 0 8314, .ext .unit 1 0 14 2 3 3 0 13717 8418, .split 4, .clamp,
     .ext .unit 1 2 13 2 10 10 0 0 8018, .splitAt 5 569428, .ext .corr 1 2 13 1 10 10 0 0 7588,
     .ext .unit 1 2 14 2 3 10 0 0 7588, .split 4, .clamp, .ext .unit 1 2 13 2 10 10 0 0 8236,
     .split 3, .ext .unit 1 2 14 2 10 10 0 0 7607, .ext .unit 1 2 14 2 10 10 0 0 8014, .split 2,
     .ext .unit 2 2 13 2 10 10 0 0 8954, .ext .unit 2 2 14 2 10 10 0 0 8933, .split 0, .split 2,
     .split 4, .split 1, .split 0, .split 2, .split 3, .splitAt 5 461088,
     .ext .corr 1 0 13 1 3 10 0 0 7073, .split 4, .split 3, .splitAt 5 929132,
     .ext .corr 1 0 14 2 3 10 0 0 7200, .ext .unit 1 0 14 2 3 4 0 0 7200,
     .ext .unit 1 0 14 2 3 10 0 0 7344, .ext .unit 1 0 14 1 3 10 0 0 6863, .splitAt 5 379478,
     .ext .corr 1 0 14 1 10 10 0 0 7405, .ext .unit 1 0 14 1 3 10 0 0 7405, .split 5,
     .ext .unit 1 0 14 1 10 10 0 0 7167, .ext .unit 1 0 14 2 3 10 0 0 7167,
     .ext .unit 1 0 14 1 3 10 0 0 7521, .ext .unit 1 2 14 1 3 10 0 0 6783, .split 3, .split 2,
     .ext .unit 1 2 14 1 3 10 0 0 5964, .ext .unit 1 2 14 1 3 5 0 0 5848,
     .ext .unit 1 2 14 1 3 10 0 0 6199, .split 4, .ext .unit 1 2 14 2 10 10 0 0 6940,
     .ext .unit 1 2 14 1 3 5 0 0 5789, .ext .unit 2 2 14 1 3 10 0 0 7192, .split 4, .split 0,
     .ext .unit 1 3 14 2 10 10 0 0 7070, .ext .unit 2 3 14 2 10 10 0 0 7760,
     .ext .unit 1 3 14 1 3 10 0 0 5400]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 87498750, 88748874,
   3750374, 5000500, 2500250, 5000500, (-475488), 1879832⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.clamp, .split 1, .split 0, .split 3, .split 2, .split 4, .split 2,
     .ext .unit 1 2 14 1 10 10 0 0 7764, .ext .unit 1 2 14 1 10 10 0 0 7726,
     .ext .unit 1 2 14 1 10 10 0 0 6614, .ext .unit 1 2 14 1 10 10 0 0 7076, .clamp,
     .ext .unit 1 2 16 1 10 10 0 0 7139, .ext .unit 2 2 14 1 10 10 0 0 8486,
     .ext .unit 1 3 14 1 10 10 0 0 6246]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 88748874, 89999000,
   2500250, 5000500, 2500250, 5000500, (-2830936), 1921238⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.split 4, .clamp, .split 2, .ext .unit 1 3 13 2 5 5 0 0 7912, .ext .unit 1 3 14 2 5 5 0 0 7858,
     .clamp, .split 1, .split 3, .split 2, .ext .unit 1 2 14 1 10 5 0 0 6509,
     .ext .unit 1 2 14 1 10 5 0 0 6229, .clamp, .split 2, .ext .unit 1 2 14 1 5 5 0 0 7743,
     .ext .unit 1 2 16 1 5 5 0 0 7566, .ext .unit 1 3 14 1 5 5 0 0 5139]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 84998500, 89999000,
   5000500, 10001000, 0, 10001000, (-2830936), 2623785⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.clamp, .split 2, .clamp, .empty, .split 2, .clamp, .empty, .shep 5 1 1 16 1 2 10]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 89999000, 92499250,
   0, 5000500, 0, 2500250, (-3570500), (-355250)⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.clamp, .split 0, .split 1, .split 2, .split 0, .split 1, .splitAt 5 (-1779930), .split 4,
     .clamp, .ext .unit 1 1 5 10 13 13 14101 0 10000, .split 5,
     .ext .unit 1 1 5 3 13 13 13959 0 9700, .split 3, .split 2,
     .ext .unit 1 1 5 3 5 13 13561 0 9554, .ext .unit 1 1 5 3 13 13 0 0 9510, .split 4, .clamp,
     .ext .unit 1 1 5 3 13 13 13959 0 10000, .splitAt 5 (-2125056),
     .ext .unit 1 1 13 3 13 6 14357 0 9794, .split 2, .ext .corr 1 1 13 3 13 13 14357 0 9804,
     .split 3, .ext .corr 1 1 13 3 13 13 0 0 9610, .ext .corr 1 1 13 3 13 13 0 0 10000, .split 4,
     .clamp, .ext .corr 1 1 5 10 5 5 0 0 10000, .split 3, .split 2, .split 0,
     .ext .corr 1 1 5 10 5 13 0 0 9394, .ext .corr 1 1 5 10 5 13 0 0 9722,
     .ext .corr 1 1 13 10 5 13 0 0 9510, .split 2, .split 3, .split 0,
     .ext .corr 1 1 13 3 5 5 0 0 9667, .ext .corr 1 1 13 3 5 5 0 0 10022, .clamp,
     .ext .corr 1 1 13 3 5 5 0 0 10000, .ext .corr 1 1 13 3 13 13 0 0 10000, .split 2,
     .ext .unit 1 2 5 3 13 13 0 0 9277, .ext .unit 1 2 5 3 13 13 0 0 9274, .split 2,
     .ext .unit 2 1 5 3 13 13 0 0 10397, .ext .unit 2 1 5 3 13 13 0 0 10398, .split 4, .clamp,
     .ext .unit 1 1 5 10 13 13 0 0 10000, .split 1, .split 0, .split 3, .split 2,
     .ext .unit 1 1 13 10 13 13 0 0 9457, .ext .unit 1 1 13 10 13 14 0 0 9389, .split 4, .clamp,
     .ext .unit 1 1 13 10 13 13 0 0 10000, .split 2, .split 5, .ext .unit 1 1 13 3 13 13 0 0 9757,
     .ext .corr 1 1 13 3 13 13 0 0 9757, .split 2, .ext .unit 1 1 13 3 13 13 0 0 9733,
     .ext .unit 1 1 13 3 13 13 0 0 9714, .clamp, .ext .unit 2 1 13 3 13 13 0 0 10859, .split 0,
     .ext .unit 1 2 13 4 13 13 0 0 8879, .clamp, .ext .unit 2 2 13 10 13 13 0 0 9595, .split 2,
     .ext .unit 1 3 5 3 13 13 0 0 8370, .ext .unit 1 3 13 4 13 13 0 0 8353, .split 2,
     .ext .unit 3 2 5 3 13 13 0 0 11015, .ext .unit 3 2 13 4 13 13 0 0 11028]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 91249124,
   0, 2500250, 2500250, 3750374, (-3472709), (-355250)⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.clamp, .split 1, .split 0, .split 3, .clamp, .split 2, .splitAt 5 (-1569620), .split 5,
     .ext .unit 1 1 5 3 5 14 14308 0 8593, .splitAt 5 (-1873162),
     .ext .unit 1 1 13 3 5 14 14706 0 8593, .split 4, .ext .corr 1 1 13 3 5 13 13959 0 8889,
     .split 1, .ext .corr 1 1 13 3 10 14 14471 0 8444, .ext .unit 1 1 13 3 10 14 0 0 8057, .split 4,
     .ext .corr 1 1 13 3 10 13 0 0 8889, .split 0, .ext .corr 1 1 13 3 10 13 0 0 8104,
     .ext .corr 1 1 13 3 10 13 0 0 8408, .split 1, .split 5, .split 4,
     .ext .unit 1 1 13 3 5 14 0 0 8957, .ext .unit 1 1 13 3 5 14 0 0 8259,
     .ext .corr 1 1 13 3 5 13 0 0 8633, .ext .unit 1 1 13 3 5 14 0 0 8255, .splitAt 5 (-1777890),
     .split 2, .split 5, .ext .unit 1 1 13 2 5 13 13802 0 8994, .split 4, .split 3,
     .ext .unit 1 1 13 2 5 13 13802 0 9155, .ext .unit 1 1 13 2 5 13 13802 0 9490, .split 4,
     .ext .unit 1 1 13 2 5 13 13802 0 8822, .ext .unit 1 1 13 2 5 13 13802 0 8441, .clamp, .split 5,
     .ext .unit 1 1 13 2 13 14 14947 0 8881, .split 4, .split 2, .split 3,
     .ext .unit 1 1 13 3 5 13 0 0 9089, .ext .unit 1 1 13 2 13 13 0 0 9448,
     .ext .unit 1 1 13 3 13 13 0 0 9205, .split 2, .split 3, .ext .unit 1 1 13 2 5 13 0 0 8377,
     .ext .unit 1 1 13 2 5 13 0 0 8708, .ext .unit 1 1 13 2 5 13 0 0 8436, .split 2, .split 5,
     .split 4, .split 3, .ext .corr 1 1 13 3 5 13 0 0 9155, .split 0,
     .ext .corr 1 1 13 2 5 13 0 0 9308, .ext .corr 1 1 13 2 5 13 0 0 9682, .split 1, .split 3,
     .ext .corr 1 1 13 2 5 13 0 0 8698, .split 0, .ext .corr 1 1 13 2 5 13 0 0 8840,
     .ext .corr 1 1 13 2 5 13 0 0 9207, .ext .corr 1 1 13 2 5 13 0 0 8431,
     .ext .det 1 1 13 3 5 13 0 0 8994, .split 5, .split 4, .ext .corr 1 1 13 3 5 13 0 0 9227,
     .split 3, .ext .corr 1 1 13 3 5 13 0 0 8332, .ext .corr 1 1 14 2 5 13 0 0 8670,
     .ext .det 1 1 14 3 5 13 0 0 8881, .split 2, .ext .unit 2 1 13 3 5 13 0 0 9457,
     .ext .unit 2 1 13 3 5 13 0 0 9323, .split 2, .ext .unit 1 2 13 3 5 13 0 0 8246,
     .ext .unit 1 2 13 3 5 13 0 0 8102]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 91249124,
   0, 2500250, 3750374, 5000500, (-3472709), (-355250)⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.clamp, .split 1, .split 0, .split 3, .split 2, .split 4, .split 2, .splitAt 5 (-1449692),
     .ext .unit 1 1 13 2 10 14 14315 0 7482, .ext .corr 1 1 13 3 10 13 0 0 7482,
     .ext .unit 1 1 13 3 10 14 0 0 7350, .split 2, .ext .unit 1 1 13 2 10 14 0 0 6406,
     .ext .unit 1 1 13 2 10 14 0 0 6198, .split 4, .split 5, .ext .unit 1 1 13 3 5 14 0 0 7123,
     .ext .unit 1 1 13 3 10 14 0 0 7123, .ext .unit 1 1 13 3 10 14 0 0 5832, .clamp, .split 2,
     .split 4, .splitAt 5 (-1631296), .split 3, .ext .unit 1 1 13 2 5 14 14549 0 7640, .split 4,
     .ext .unit 1 1 13 2 5 13 13802 0 8166, .ext .unit 1 1 13 2 5 13 13802 0 7655, .split 1,
     .split 3, .ext .corr 1 1 14 2 10 13 0 0 7854, .ext .corr 1 1 14 2 5 13 0 0 8144,
     .ext .corr 1 1 14 2 10 13 0 0 7539, .split 1, .split 0, .split 2, .split 3,
     .ext .unit 1 1 14 2 10 13 0 0 6686, .ext .unit 1 1 14 2 10 13 0 0 6920,
     .ext .unit 1 1 14 2 10 13 0 0 6592, .ext .unit 1 1 14 2 10 13 0 0 7009,
     .ext .unit 1 1 14 2 10 13 0 0 6342, .split 4, .split 1, .split 0, .split 2, .split 3,
     .ext .unit 1 1 14 2 5 14 0 0 7496, .ext .unit 1 1 14 2 5 13 0 0 7786, .split 5,
     .ext .unit 1 1 13 2 5 14 0 0 7472, .ext .corr 1 1 14 3 5 13 0 0 7472,
     .ext .unit 1 1 14 2 5 13 0 0 7887, .ext .unit 1 1 14 2 5 13 0 0 7257, .split 1, .split 2,
     .ext .unit 1 1 14 2 5 14 0 0 6520, .ext .unit 1 1 7 2 5 14 0 0 6260,
     .ext .unit 1 1 14 2 5 14 0 0 5857, .split 2, .split 3, .ext .unit 2 1 13 2 10 14 0 0 7528,
     .ext .unit 2 1 14 2 5 13 0 0 7928, .split 3, .ext .unit 2 1 13 3 10 14 0 0 7156,
     .ext .unit 2 1 14 2 5 14 0 0 7576, .split 0, .split 2, .split 3,
     .ext .unit 1 2 13 2 10 14 0 0 5946, .ext .unit 1 2 14 2 5 13 0 0 6216, .split 4,
     .ext .unit 1 2 13 2 5 14 0 0 6313, .ext .unit 1 2 14 2 10 14 0 0 4792,
     .ext .unit 2 2 13 2 10 14 0 0 6438]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 91249124, 92499250,
   0, 2500250, 2500250, 3750374, (-3570500), (-355250)⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.split 3, .clamp, .split 1, .split 0, .split 2, .split 4, .ext .unit 1 1 13 3 5 14 0 0 8635,
     .ext .unit 1 1 13 3 5 7 0 0 7833, .split 4, .ext .unit 1 1 13 10 5 14 0 0 8457,
     .ext .unit 1 1 13 3 5 14 0 0 7531, .ext .unit 2 1 13 3 5 7 0 0 8842,
     .ext .unit 1 2 13 3 5 7 0 0 7646, .split 1, .split 0, .split 2, .split 4, .split 2,
     .ext .unit 1 1 13 3 13 13 0 0 9157, .ext .unit 1 1 13 3 13 13 0 0 9103, .split 1, .split 2,
     .ext .unit 1 1 14 3 5 13 0 0 8547, .split 3, .ext .unit 1 1 14 3 5 14 0 0 8263,
     .ext .unit 1 1 14 3 13 13 0 0 8655, .ext .unit 1 1 14 3 5 14 0 0 8067, .clamp, .split 4,
     .split 1, .split 2, .ext .unit 1 1 14 3 13 13 0 0 9242, .splitAt 5 (-1826584), .split 3,
     .ext .unit 1 1 13 3 13 14 0 0 8959, .ext .unit 1 1 13 3 13 14 0 0 9446,
     .ext .corr 1 1 14 3 13 13 0 0 9172, .ext .unit 1 1 14 3 13 14 0 0 8800, .split 3, .split 2,
     .ext .unit 1 1 14 3 13 14 0 0 7919, .ext .unit 1 1 14 3 13 14 0 0 7759, .split 2, .split 4,
     .ext .unit 1 1 14 3 13 14 0 0 8589, .ext .unit 1 1 14 3 13 14 0 0 8021, .split 5,
     .shep 5 1 1 13 2 13 13, .shep 5 1 1 14 3 5 13, .split 2, .ext .unit 2 1 13 3 13 13 0 0 9534,
     .split 4, .ext .unit 2 1 14 3 13 14 0 0 9832, .ext .unit 2 1 14 3 13 14 0 0 8811, .split 2,
     .ext .unit 1 2 13 3 13 13 0 0 8217, .split 4, .ext .unit 1 2 14 3 13 14 0 0 8509,
     .ext .unit 1 2 14 3 13 14 0 0 7431]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 91249124, 92499250,
   0, 2500250, 3750374, 5000500, (-3570500), (-355250)⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.split 3, .clamp, .split 1, .split 0, .split 2, .split 4, .ext .unit 1 1 13 3 5 14 0 0 6745,
     .ext .unit 1 1 14 3 10 14 0 0 5196, .split 4, .split 3, .ext .unit 1 1 14 3 5 16 0 0 6208,
     .ext .unit 1 1 14 3 5 14 0 0 6301, .split 4, .ext .unit 1 1 14 3 5 16 0 0 4869, .clamp,
     .ext .unit 1 1 14 3 5 16 0 0 3550, .split 2, .ext .unit 2 1 14 3 5 14 0 0 6678,
     .ext .unit 2 1 14 3 5 14 0 0 6032, .split 2, .ext .unit 1 2 14 3 5 14 0 0 5259,
     .ext .unit 1 2 14 3 5 14 0 0 5517, .split 1, .split 0, .clamp, .split 2, .split 4, .split 2,
     .split 3, .ext .unit 1 1 14 3 5 14 0 0 7093, .ext .unit 1 1 14 2 5 14 0 0 7406, .split 4,
     .ext .unit 1 1 14 3 5 14 0 0 7363, .ext .unit 1 1 14 2 5 14 0 0 6657, .clamp, .split 2,
     .split 3, .ext .unit 1 1 14 2 5 14 0 0 5566, .ext .unit 1 1 14 2 5 14 0 0 5812, .split 4,
     .ext .unit 1 1 14 2 5 14 0 0 5801, .split 5, .shep 5 1 1 13 1 5 14, .shep 5 1 1 14 2 10 13,
     .split 4, .split 3, .splitAt 5 (-1682408), .split 5, .shep 5 1 1 13 2 5 14,
     .shep 5 1 1 13 2 5 14, .shep 5 1 1 14 2 10 13, .split 5, .shep 5 1 1 13 2 5 14,
     .shep 5 1 1 14 2 5 13, .clamp, .split 5, .shep 5 1 1 13 1 5 14, .shep 5 1 1 14 2 10 13,
     .split 2, .split 4, .ext .unit 2 1 14 2 5 14 0 0 7870, .ext .unit 2 1 14 2 5 14 0 0 6199,
     .split 5, .shep 5 1 1 13 1 5 14, .shep 5 1 1 14 2 10 13, .split 2, .split 4,
     .ext .unit 1 2 14 2 5 14 0 0 6425, .ext .unit 1 2 14 2 5 14 0 0 4471, .split 5,
     .shep 5 1 1 13 1 5 14, .shep 5 1 1 14 2 10 13]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 91249124,
   2500250, 5000500, 2500250, 3750374, (-3570500), (-1962874)⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.clamp, .split 0, .split 1, .split 4, .clamp, .split 2,
     .ext .unit 1 1 13 2 13 13 14200 0 10000, .split 2, .ext .unit 1 1 13 2 6 6 14200 0 10000,
     .ext .unit 1 1 13 2 13 13 0 0 10000, .split 2, .split 3,
     .ext .unit 1 1 13 2 13 13 14200 0 9284, .ext .unit 1 1 13 1 13 13 18554 0 10000, .split 3,
     .split 1, .split 0, .split 5, .ext .unit 1 1 13 2 13 13 14200 0 9213, .split 2, .split 0,
     .ext .unit 1 1 13 2 13 13 14200 0 9138, .ext .unit 1 1 13 2 13 13 0 0 9340, .split 3,
     .ext .unit 1 1 14 2 13 13 0 0 9033, .ext .unit 1 1 14 2 13 13 0 0 9357,
     .ext .unit 1 1 13 2 13 13 0 0 9644, .ext .unit 1 1 13 2 13 13 0 0 8957, .splitAt 5 (-2553430),
     .ext .unit 1 1 14 1 13 13 20047 0 10000, .split 2, .split 3,
     .ext .unit 1 1 14 2 13 13 0 0 9770, .shep 5 1 1 14 1 13 13, .shep 5 1 1 13 1 13 13, .split 4,
     .clamp, .ext .unit 1 2 13 2 13 13 0 0 9097, .split 2, .ext .unit 1 2 13 1 13 13 0 0 8618,
     .ext .unit 1 2 14 2 13 13 0 0 8525, .split 1, .split 4, .clamp,
     .ext .unit 2 1 13 2 13 13 0 0 10993, .split 2, .ext .unit 2 1 13 1 13 13 0 0 10636,
     .ext .unit 2 1 14 2 13 13 0 0 10621, .ext .unit 2 2 13 2 13 13 0 0 10000]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 91249124,
   2500250, 5000500, 3750374, 5000500, (-3570500), (-1962874)⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.split 3, .split 1, .split 0, .split 2, .split 4, .split 3,
     .ext .unit 1 1 13 1 5 13 13735 0 8345, .split 2, .ext .unit 1 1 14 1 13 13 14880 0 9021,
     .ext .unit 1 1 14 1 13 13 14880 0 8953, .split 3, .ext .unit 1 1 14 1 5 13 14482 0 7094,
     .split 2, .ext .unit 1 1 14 1 5 13 14482 0 7724, .ext .unit 1 1 14 1 5 13 14482 0 7550,
     .split 4, .split 3, .split 1, .split 0, .splitAt 5 (-2519384),
     .ext .unit 1 1 14 1 13 14 15627 0 8168, .split 2, .split 3, .ext .unit 1 1 14 2 5 13 0 0 8101,
     .ext .unit 1 1 14 1 13 13 0 0 8373, .split 3, .shep 5 1 1 13 1 5 13, .shep 5 1 1 14 1 5 13,
     .ext .unit 1 1 14 2 13 13 0 0 8577, .ext .unit 1 1 14 1 13 13 0 0 7859, .split 2,
     .splitAt 5 (-2512442), .ext .unit 1 1 14 1 13 13 14880 0 8874, .shep 5 1 1 14 1 5 13, .split 5,
     .shep 5 1 1 13 1 13 13, .shep 5 1 1 14 1 5 13, .split 3, .clamp, .split 5,
     .shep 5 1 1 13 1 5 13, .shep 5 1 1 14 1 5 13, .clamp, .shep 5 1 1 14 1 5 13, .split 2,
     .split 4, .ext .unit 2 1 14 1 13 13 0 0 9603, .ext .unit 2 1 14 1 5 13 0 0 8235, .clamp,
     .split 4, .clamp, .split 5, .shep 5 1 1 13 1 5 13, .shep 5 1 1 13 1 5 13,
     .shep 5 1 1 13 1 5 13, .split 2, .split 4, .ext .unit 1 2 14 1 13 13 0 0 7960,
     .ext .unit 1 2 14 1 5 13 0 0 6459, .split 4, .split 0, .ext .unit 1 2 14 1 13 13 0 0 7302,
     .shep 5 1 1 13 1 5 13, .clamp, .shep 5 1 1 13 1 5 13, .split 3, .split 2, .clamp, .split 4,
     .split 0, .split 1, .split 3, .ext .unit 1 1 14 1 13 13 14880 0 9698, .clamp,
     .shep 5 1 1 14 1 5 13, .shep 5 1 1 13 1 5 13, .shep 5 1 1 13 1 5 13, .clamp,
     .shep 5 1 1 14 1 5 13, .split 5, .shep 5 1 1 13 1 13 13, .shep 5 1 1 14 1 5 13, .clamp,
     .shep 5 1 1 14 1 5 13]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 91249124, 92499250,
   2500250, 5000500, 2500250, 5000500, (-3570500), (-1962874)⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.split 3, .split 4, .split 0, .split 1, .split 2, .split 3, .clamp, .split 4, .split 2,
     .ext .unit 1 1 13 2 13 13 0 0 10000, .ext .unit 1 1 13 2 13 13 0 0 10000, .split 2, .split 3,
     .ext .unit 1 1 14 2 13 13 0 0 8939, .ext .unit 1 1 14 2 13 13 0 0 9290, .split 5,
     .shep 5 1 1 13 1 13 13, .shep 5 1 1 13 2 13 13, .clamp, .shep 5 1 1 13 1 13 13, .split 5,
     .shep 5 1 1 13 1 13 13, .shep 5 1 1 13 2 13 13, .split 5, .shep 5 1 1 13 1 13 13,
     .shep 5 1 1 13 1 13 13, .split 5, .shep 5 1 1 13 1 13 13, .shep 5 1 1 13 1 13 13, .split 2,
     .split 1, .split 0, .split 4, .clamp, .split 5, .shep 5 1 1 13 1 13 13, .shep 5 1 1 13 1 5 13,
     .split 5, .shep 5 1 1 13 1 5 13, .shep 5 1 1 14 1 5 13, .shep 5 1 1 13 1 5 13,
     .shep 5 1 1 13 1 5 13, .shep 5 1 1 13 1 5 13, .clamp, .shep 5 1 1 14 1 13 13]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 91249124,
   2500250, 5000500, 2500250, 5000500, (-1962874), (-355250)⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.split 4, .clamp, .split 0, .split 1, .split 2, .split 4, .clamp, .split 0, .split 2, .split 1,
     .ext .corr 1 1 13 2 5 5 0 0 10000, .ext .corr 1 1 13 2 5 5 0 0 9582,
     .ext .corr 1 1 14 2 5 5 0 0 9790, .ext .corr 1 1 13 2 5 5 0 0 10221, .split 5, .split 3,
     .split 5, .split 4, .ext .corr 1 1 13 2 5 13 13802 0 9482, .split 0,
     .ext .corr 1 1 14 2 5 13 14549 0 8876, .ext .corr 1 1 14 2 5 13 0 0 9282,
     .ext .corr 1 1 14 2 5 13 0 0 9284, .split 0, .split 3, .split 5,
     .ext .corr 1 1 14 2 13 13 14947 0 9563, .ext .det 1 1 14 2 5 13 0 0 9563, .clamp,
     .ext .corr 1 1 14 2 13 13 0 0 9747, .split 1, .ext .corr 1 1 14 2 13 13 0 0 10512,
     .ext .corr 1 1 14 2 13 13 0 0 10000, .ext .det 1 1 14 2 5 5 0 0 9605, .split 4, .clamp,
     .split 2, .ext .corr 1 1 14 2 13 13 0 0 10000, .ext .corr 1 1 14 3 13 13 0 0 10000, .split 3,
     .split 1, .split 2, .ext .corr 1 1 14 2 5 13 0 0 9445, .ext .corr 1 1 14 2 5 13 0 0 9397,
     .ext .corr 1 1 14 2 5 13 0 0 8957, .split 4, .clamp, .ext .corr 1 1 14 2 13 13 0 0 10000,
     .split 2, .ext .corr 1 1 14 2 13 13 0 0 9748, .ext .corr 1 1 14 2 13 13 0 0 9728, .split 2,
     .split 3, .ext .unit 1 2 14 2 5 13 0 0 8752, .ext .unit 1 2 14 2 5 5 0 0 8960, .split 3,
     .ext .unit 1 2 14 2 13 13 0 0 8683, .ext .unit 1 2 14 2 13 13 0 0 8910, .split 1, .split 2,
     .split 3, .ext .unit 2 1 14 2 5 13 0 0 10625, .ext .unit 2 1 14 2 5 5 0 0 11161, .split 3,
     .ext .unit 2 1 14 2 13 13 0 0 10610, .ext .unit 2 1 14 2 13 13 0 0 11223,
     .ext .unit 2 2 14 2 13 13 0 0 10000, .split 3, .split 1, .split 0, .split 2, .split 4,
     .split 3, .split 5, .split 1, .split 5, .split 4, .ext .corr 1 1 14 2 5 13 14549 0 8840,
     .ext .corr 1 1 14 1 5 13 14482 0 8313, .ext .corr 1 1 14 2 5 13 0 0 8585,
     .ext .unit 1 1 14 2 5 13 0 0 8098, .ext .det 1 1 14 2 5 13 0 0 8345, .split 1, .split 0,
     .split 2, .split 0, .ext .corr 1 1 14 1 5 13 0 0 8942, .ext .corr 1 1 14 1 5 13 0 0 9166,
     .ext .corr 1 1 14 2 5 13 0 0 8986, .ext .corr 1 1 14 2 5 13 0 0 9503, .split 2,
     .ext .corr 1 1 14 1 5 13 0 0 8753, .ext .corr 1 1 14 2 5 13 0 0 8678, .split 3, .split 1,
     .split 5, .split 0, .split 5, .split 2, .ext .unit 1 1 14 1 5 13 14482 0 7273,
     .ext .unit 1 1 14 1 5 13 0 0 7086, .ext .corr 1 1 14 1 5 13 0 0 7183,
     .ext .unit 1 1 14 1 5 13 0 0 7557, .ext .corr 1 1 14 2 10 13 0 0 7365,
     .ext .unit 1 1 14 2 5 13 0 0 6812, .split 1, .split 2, .split 4,
     .ext .corr 1 1 14 1 5 13 0 0 8369, .ext .corr 1 1 14 1 5 13 0 0 7635, .split 5,
     .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 10 5, .split 5, .shep 5 1 1 14 1 5 13,
     .shep 5 1 1 14 1 10 5, .split 4, .split 3, .split 1, .split 0, .split 2,
     .ext .corr 1 1 14 2 5 13 0 0 8230, .ext .corr 1 1 14 2 5 13 0 0 8102,
     .ext .corr 1 1 14 2 5 13 0 0 8577, .ext .unit 1 1 14 2 5 13 0 0 7859, .split 5, .split 5,
     .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 5 5, .split 3, .split 5,
     .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 10 13, .shep 5 1 1 14 1 10 5, .split 2, .split 4,
     .ext .unit 2 1 14 2 5 13 0 0 9603, .ext .unit 2 1 14 1 5 13 0 0 8235, .split 4, .split 5,
     .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 10 5, .shep 5 1 1 14 1 10 5, .split 2, .split 4,
     .ext .unit 1 2 14 2 5 13 0 0 7960, .ext .unit 1 2 14 1 5 13 0 0 6459, .split 4, .split 0,
     .ext .unit 1 2 14 2 5 13 0 0 7302, .shep 5 1 1 14 1 10 5, .shep 5 1 1 14 1 10 5, .split 2,
     .split 3, .split 1, .split 0, .split 4, .split 5, .split 5, .shep 5 1 1 14 1 5 5,
     .shep 5 1 1 14 1 5 5, .shep 5 1 1 14 1 5 5, .split 5, .shep 5 1 1 14 1 5 5,
     .shep 5 1 1 14 1 10 5, .split 5, .shep 5 1 1 14 1 5 5, .shep 5 1 1 14 1 10 5, .split 5,
     .shep 5 1 1 14 1 5 5, .shep 5 1 1 14 1 10 5, .clamp, .shep 5 1 1 14 1 5 5,
     .shep 5 1 1 14 1 5 5]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 91249124, 92499250,
   2500250, 5000500, 2500250, 5000500, (-1962874), (-355250)⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 3, .split 4, .split 3, .split 0, .split 1, .split 2, .split 4, .split 2,
     .ext .corr 1 1 14 3 13 13 0 0 10000, .ext .corr 1 1 14 3 13 13 0 0 10000, .split 5, .split 5,
     .shep 5 1 1 14 2 5 13, .shep 5 1 1 14 2 5 13, .shep 5 1 1 14 2 5 5, .split 5,
     .shep 5 1 1 14 2 13 13, .shep 5 1 1 14 2 5 13, .split 5, .shep 5 1 1 13 2 5 13,
     .shep 5 1 1 14 2 5 5, .split 5, .shep 5 1 1 13 2 5 13, .shep 5 1 1 14 2 5 5, .clamp,
     .shep 5 1 1 14 2 5 5, .split 5, .shep 5 1 1 14 1 5 13, .shep 5 1 1 14 1 10 5, .clamp,
     .shep 5 1 1 14 1 5 5]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 89999000, 92499250,
   0, 5000500, 2500250, 5000500, (-3570500), (-355250)⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 3, .split 2, .split 4, .ext .unit 1 3 13 3 5 13 0 0 6732, .split 1,
     .ext .unit 1 2 13 2 10 14 0 0 4889, .ext .unit 1 3 13 2 10 14 0 0 3194, .split 4,
     .ext .unit 1 3 14 3 5 13 0 0 6307, .clamp, .split 1, .split 4,
     .ext .unit 1 2 14 3 5 14 0 0 4678, .split 3, .ext .unit 1 2 14 3 10 16 0 0 4898,
     .shep 5 1 2 13 1 10 13, .ext .unit 1 3 14 3 5 14 0 0 5088, .split 5, .split 2, .split 3,
     .split 4, .ext .unit 1 3 13 2 13 13 0 0 7751, .split 2, .ext .unit 1 3 14 1 5 13 0 0 5026,
     .shep 5 1 2 13 1 5 13, .clamp, .shep 5 1 2 13 1 5 13, .shep 5 1 2 13 1 5 13, .split 2,
     .split 3, .split 4, .ext .unit 1 3 14 2 13 13 0 0 7751, .split 2,
     .ext .unit 1 3 14 2 5 13 0 0 5026, .shep 5 1 2 14 1 10 5, .clamp, .shep 5 1 2 14 1 10 5,
     .shep 5 1 2 13 1 10 5]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 89999000, 92499250,
   0, 5000500, 2500250, 5000500, (-3570500), (-355250)⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.split 1, .split 3, .split 2, .split 4, .ext .unit 3 1 13 3 5 13 0 0 10377,
     .ext .unit 3 1 13 2 10 14 0 0 8224, .split 4, .ext .unit 3 1 14 3 5 13 0 0 10033, .split 3,
     .ext .unit 3 1 14 3 5 14 0 0 6992, .split 5, .shep 5 2 1 13 1 10 13, .shep 5 2 1 13 2 10 13,
     .split 5, .split 2, .split 3, .split 4, .ext .unit 3 1 13 2 13 13 0 0 12902, .split 2,
     .ext .unit 3 1 14 1 5 13 0 0 10335, .shep 5 2 1 13 1 5 13, .clamp, .shep 5 2 1 13 1 5 13,
     .shep 5 2 1 13 1 5 13, .split 2, .split 3, .split 4, .ext .unit 3 1 14 2 13 13 0 0 12902,
     .split 2, .ext .unit 3 1 14 2 5 13 0 0 10335, .shep 5 2 1 14 1 10 5, .clamp,
     .shep 5 2 1 14 1 10 5, .shep 5 2 1 13 1 10 5, .split 2, .split 3,
     .ext .unit 3 3 13 2 5 13 0 0 7000, .split 5, .shep 5 2 2 5 1 5 13, .shep 5 2 2 13 1 10 5,
     .shep 0 2 2 5 1 10 5]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 92499250, 94999500,
   0, 5000500, 0, 5000500, (-3570500), (-355250)⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.split 0, .split 1, .split 2, .split 3, .split 4, .split 4, .clamp,
     .ext .unit 1 1 13 5 14 14 0 0 10000, .split 3, .split 1, .split 2,
     .ext .unit 1 1 13 10 13 14 0 0 9650, .split 0, .split 4, .ext .unit 1 1 13 5 13 14 0 0 9474,
     .split 3, .ext .unit 1 1 13 5 13 14 0 0 8770, .split 5, .ext .unit 1 1 13 10 13 14 0 0 8944,
     .ext .corr 1 1 14 5 13 14 0 0 8944, .shep 0 1 1 11 3 5 13, .ext .unit 1 2 13 10 13 14 0 0 8839,
     .split 0, .split 1, .split 2, .split 4, .clamp, .ext .unit 1 1 13 10 13 13 0 0 10000, .split 2,
     .ext .unit 1 1 14 10 13 13 0 0 9691, .split 3, .ext .unit 1 1 14 10 13 14 0 0 9407, .split 5,
     .shep 5 1 1 13 3 13 13, .shep 5 1 1 13 3 13 13, .split 4, .clamp, .split 5,
     .shep 5 1 1 13 3 13 14, .ext .corr 1 1 14 10 13 13 0 0 10000, .split 5, .shep 5 1 1 13 3 13 14,
     .shep 5 1 1 13 3 13 13, .split 2, .ext .unit 1 2 13 10 13 13 0 0 9186, .shep 0 1 1 11 3 13 13,
     .split 2, .ext .unit 2 1 13 10 13 13 0 0 10451, .shep 0 1 1 11 3 13 13, .split 5, .split 0,
     .split 1, .split 3, .split 4, .clamp, .split 2, .split 4, .ext .unit 1 1 13 3 13 14 0 0 8310,
     .split 3, .shep 6 1 1 13 3 5 14, .shep 5 1 1 13 3 5 14, .split 3, .shep 6 1 1 13 3 5 14,
     .shep 5 1 1 13 3 13 14, .split 2, .clamp, .shep 5 1 1 13 2 5 14, .shep 5 1 1 13 2 5 16,
     .split 4, .split 2, .split 4, .clamp, .split 5, .shep 5 1 1 13 2 13 14, .shep 5 1 1 13 3 13 13,
     .split 5, .shep 5 1 1 13 2 13 14, .shep 5 1 1 13 2 13 14, .shep 5 1 1 13 2 13 14,
     .shep 5 1 1 13 1 5 14, .split 0, .split 1, .split 2, .split 2, .split 4, .split 3,
     .ext .unit 1 2 13 3 13 16 0 0 7054, .shep 5 1 1 13 2 13 13, .split 3, .shep 5 1 1 13 2 5 14,
     .shep 5 1 1 13 2 5 14, .shep 0 1 1 6 2 5 13, .shep 0 1 1 6 2 5 14, .shep 0 1 2 6 1 5 13,
     .shep 0 1 1 6 1 5 13, .split 1, .split 0, .split 1, .split 2, .split 2, .split 4, .split 3,
     .ext .unit 2 1 13 3 13 16 0 0 8515, .shep 5 1 1 13 2 13 13, .split 3, .shep 5 1 1 13 2 5 14,
     .shep 5 1 1 13 2 5 14, .shep 0 1 1 6 2 5 13, .shep 0 1 1 6 2 5 14, .shep 0 1 1 6 1 5 13,
     .shep 0 2 1 6 1 5 13, .shep 0 1 1 6 1 5 13, .split 0, .split 1, .split 3, .split 4, .split 2,
     .split 4, .split 5, .ext .unit 1 1 13 10 13 14 0 0 8222, .ext .corr 1 1 14 10 5 14 0 0 8222,
     .split 2, .ext .unit 1 1 14 10 5 14 0 0 7240, .split 5, .shep 5 1 1 13 3 5 14,
     .shep 5 1 1 13 10 5 14, .split 4, .split 5, .shep 5 1 1 13 10 5 14, .shep 5 1 1 13 10 5 13,
     .shep 5 1 1 13 3 5 14, .split 5, .shep 5 1 1 13 3 10 14, .shep 5 1 1 14 3 10 14, .split 4,
     .split 2, .split 4, .split 3, .split 5, .shep 5 1 1 13 3 13 13, .shep 5 1 1 14 3 5 13,
     .shep 5 1 1 14 3 5 13, .split 5, .shep 5 1 1 14 3 5 13, .shep 5 1 1 14 3 5 13,
     .shep 5 1 1 14 3 5 13, .shep 5 1 1 14 2 10 13, .split 1, .split 2, .split 2, .split 4,
     .split 3, .ext .unit 1 2 14 4 5 14 0 0 7199, .shep 5 1 1 13 3 5 13, .split 3,
     .shep 5 1 1 13 3 10 14, .shep 5 1 1 14 2 10 13, .shep 0 1 1 11 2 10 13, .shep 0 1 1 11 2 10 13,
     .shep 0 1 2 6 2 10 13, .split 1, .split 0, .split 2, .split 2, .split 4, .split 3,
     .ext .unit 2 1 14 4 5 14 0 0 8314, .shep 5 1 1 13 3 5 13, .split 3, .shep 5 1 1 13 3 10 14,
     .shep 5 1 1 14 2 10 13, .shep 0 1 1 11 2 10 13, .shep 0 1 1 11 2 10 13, .shep 0 2 1 6 2 10 13,
     .shep 0 1 1 6 2 10 13, .clamp, .split 5, .shep 5 1 1 13 1 13 13, .shep 5 1 1 14 1 5 13,
     .shep 0 1 1 6 1 10 13, .shep 0 1 2 6 1 10 13, .shep 0 2 1 6 1 10 13]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94280000, 95710000, 94280000, 97140000, 89999000, 92499250,
   0, 2500250, 0, 2500250, (-355250), 2860000⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.split 1, .split 2, .split 0, .split 1, .split 4, .clamp, .split 5,
     .ext .det 1 1 13 5 5 5 0 0 10000, .split 5, .split 2, .ext .corr 1 1 13 5 10 10 0 0 10000,
     .ext .corr 1 1 13 5 5 5 0 0 10000, .ext .unit 1 1 13 5 10 10 0 13468 10000, .splitAt 5 1189226,
     .split 5, .ext .det 1 1 13 10 5 5 0 0 9700, .split 3, .ext .corr 1 1 13 10 10 5 0 0 9533,
     .split 4, .clamp, .ext .corr 1 1 13 10 5 5 0 0 10000, .split 2, .split 3,
     .ext .corr 1 1 14 10 10 5 0 0 9647, .split 2, .ext .corr 1 1 14 3 5 5 0 0 10000,
     .ext .corr 1 1 14 10 5 5 0 0 10000, .ext .corr 1 1 14 10 5 5 0 0 9783, .split 2,
     .splitAt 5 1906910, .split 3, .split 5, .ext .corr 1 1 13 10 10 5 0 0 9554, .split 0,
     .ext .corr 1 1 13 5 10 5 0 13703 9394, .ext .corr 1 1 13 5 10 5 0 0 9722, .split 0, .split 4,
     .clamp, .split 5, .ext .corr 1 1 13 10 10 10 0 0 9826, .ext .corr 1 1 14 10 10 10 0 13981 9826,
     .split 1, .split 5, .split 3, .ext .corr 1 1 14 10 10 5 0 0 9655, .split 3,
     .ext .corr 1 1 14 10 10 10 0 0 9899, .clamp, .split 2, .ext .corr 1 1 14 10 10 10 0 0 10000,
     .ext .corr 1 1 14 10 10 10 0 0 10000, .split 3, .ext .corr 1 1 14 10 10 10 0 13981 9655,
     .ext .unit 1 1 14 10 10 10 0 13981 10000, .split 3, .ext .unit 1 1 14 10 10 5 0 0 9294,
     .ext .unit 1 1 14 10 10 10 0 0 9622, .split 3, .split 1, .ext .unit 1 1 14 10 10 10 0 0 10205,
     .ext .unit 1 1 14 10 10 10 0 0 9836, .clamp, .ext .unit 1 1 14 10 10 10 0 0 10198,
     .ext .unit 1 1 14 5 10 10 0 14215 9714, .split 4, .clamp, .ext .unit 1 1 14 5 10 5 0 0 9754,
     .split 3, .ext .unit 1 1 14 5 10 5 0 0 9304, .split 3, .ext .unit 1 1 14 10 10 5 0 0 9610,
     .split 2, .ext .unit 1 1 14 10 10 10 0 0 10000, .ext .unit 1 1 14 10 5 5 0 0 10000, .split 2,
     .ext .unit 1 2 13 10 10 10 0 0 9277, .ext .unit 1 2 13 5 5 5 0 0 9274, .split 2,
     .ext .unit 2 1 13 10 10 10 0 0 10397, .ext .unit 2 1 13 5 5 5 0 0 10398, .split 4, .clamp,
     .ext .unit 1 1 13 13 5 5 0 0 10000, .split 1, .split 0, .split 3, .split 2,
     .ext .unit 1 1 14 5 10 5 0 0 9457, .ext .unit 1 1 14 5 5 13 0 0 9389, .split 2, .split 3,
     .ext .unit 1 1 14 10 5 5 0 0 9803, .clamp, .ext .unit 1 1 14 10 5 5 0 0 10000, .split 2,
     .ext .unit 1 1 14 5 5 5 0 0 10000, .split 0, .ext .unit 1 1 14 5 5 5 0 0 9812,
     .ext .unit 1 1 14 5 5 5 0 0 10199, .ext .unit 2 1 14 5 5 5 0 0 10403, .split 0,
     .ext .unit 1 2 14 5 5 5 0 0 8879, .ext .unit 2 2 14 5 5 5 0 0 9595, .split 2,
     .ext .unit 1 3 13 10 5 5 0 0 8370, .ext .unit 1 3 14 5 5 5 0 0 8353]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 89999000, 92499250,
   0, 2500250, 0, 2500250, (-355250), 2860000⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.split 2, .ext .unit 3 2 13 10 5 5 0 0 11015, .ext .unit 3 2 14 5 5 5 0 0 11028]
    (by decide +kernel)

private def leafBox_59 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89999000, 91249124,
   0, 1250124, 2500250, 3750374, (-355250), 2605469⟩

private theorem leafCert_59 : Certified leafBox_59 :=
  .of_steps []
    [.split 5, .split 2, .split 4, .ext .corr 1 1 13 10 10 13 0 0 8889,
     .ext .corr 1 1 13 10 10 13 0 0 8253, .ext .corr 1 1 14 10 10 13 0 0 8446, .split 2, .split 5,
     .split 1, .split 0, .split 4, .split 5, .ext .corr 1 1 14 10 10 5 0 0 8913,
     .ext .corr 1 1 14 10 3 5 0 14073 8913, .splitAt 5 1467896, .ext .corr 1 1 14 10 3 13 0 0 8292,
     .ext .unit 1 1 14 10 3 5 0 14073 8292, .ext .unit 1 1 14 10 3 5 0 0 8940,
     .ext .unit 1 1 14 10 3 5 0 0 8403, .ext .unit 1 1 14 10 3 5 0 14073 8593, .split 4,
     .ext .unit 1 1 14 5 10 5 0 0 8775, .ext .unit 1 1 14 10 3 13 0 0 8066]
    (by decide +kernel)

private def leafBox_60 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89999000, 90624062,
   1250124, 2500250, 2500250, 3750374, (-355250), 2389978⟩

private theorem leafCert_60 : Certified leafBox_60 :=
  .of_steps []
    [.splitAt 5 965382, .split 4, .split 2, .split 3, .ext .corr 1 1 14 3 10 5 0 0 9175,
     .ext .corr 1 1 14 3 10 5 0 0 9502, .ext .corr 1 1 14 3 10 5 0 0 9286, .split 5,
     .ext .det 1 1 14 3 10 13 0 0 8638, .split 1, .split 3, .ext .corr 1 1 14 3 10 5 0 0 8698,
     .split 2, .split 0, .ext .corr 1 1 14 3 10 5 0 0 8870, .ext .corr 1 1 14 3 10 5 0 0 9236,
     .ext .corr 1 1 14 3 10 5 0 0 8987, .split 0, .ext .corr 1 1 14 3 10 5 0 0 8268,
     .ext .corr 1 1 14 3 10 5 0 0 8602, .split 4, .split 1, .splitAt 5 1622656, .split 0, .split 3,
     .split 2, .split 5, .ext .corr 1 1 14 10 10 5 0 0 9193, .ext .corr 1 1 14 10 10 5 0 14215 9193,
     .ext .corr 1 1 14 10 10 5 0 0 9153, .split 2, .split 1, .split 5,
     .ext .corr 1 1 14 3 10 5 0 0 9610, .split 4, .ext .corr 1 1 14 10 10 10 0 13981 9744,
     .ext .unit 1 1 14 3 10 5 0 14073 9466, .ext .unit 1 1 14 3 10 5 0 0 9418, .split 5,
     .ext .corr 1 1 14 10 10 5 0 0 9489, .ext .unit 1 1 14 10 10 5 0 0 9489, .split 3,
     .ext .corr 1 1 14 10 10 5 0 0 9521, .ext .unit 1 1 14 10 10 5 0 0 9884, .split 3,
     .ext .unit 1 1 14 10 10 5 0 14215 9343, .ext .unit 1 1 14 10 10 10 0 13981 9688, .split 3,
     .ext .unit 1 1 14 10 10 5 0 0 8963, .ext .unit 1 1 14 10 10 5 0 0 9288, .clamp, .split 1,
     .split 0, .split 5, .split 2, .split 3, .split 4, .ext .corr 1 1 14 3 10 5 0 0 8743,
     .ext .unit 1 1 14 3 10 5 0 0 8388, .split 4, .split 3, .ext .unit 1 1 14 3 10 5 0 0 8959,
     .ext .unit 1 1 14 3 10 5 0 0 9147, .ext .unit 1 1 14 3 10 5 0 0 8680, .split 4, .split 3,
     .ext .corr 1 1 14 10 10 5 0 0 8678, .ext .unit 1 1 14 3 10 5 0 0 8996,
     .ext .unit 1 1 14 3 10 5 0 0 8438, .split 3, .ext .unit 1 1 14 10 10 5 0 14215 8535, .clamp,
     .ext .unit 1 1 16 3 10 5 0 15829 8840, .split 3, .ext .unit 1 1 14 10 10 5 0 0 8869, .clamp,
     .ext .unit 1 1 16 3 10 5 0 0 9207, .split 0, .ext .unit 1 1 14 3 10 5 0 0 8268,
     .ext .unit 1 1 14 3 10 5 0 0 8602]
    (by decide +kernel)

private def leafBox_61 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 90624062, 91249124,
   1250124, 2500250, 2500250, 3750374, (-355250), 2389978⟩

private theorem leafCert_61 : Certified leafBox_61 :=
  .of_steps []
    [.split 4, .split 1, .split 0, .split 5, .ext .corr 1 1 14 3 5 5 0 0 9244, .split 3,
     .ext .unit 1 1 14 10 10 5 0 0 9084, .split 2, .ext .unit 1 1 14 10 10 5 0 0 9460,
     .ext .unit 1 1 16 10 10 5 0 0 9428, .ext .unit 1 1 14 10 10 5 0 0 9610,
     .ext .unit 1 1 14 10 10 5 0 0 9028, .clamp, .split 1, .split 0, .split 2, .split 3,
     .ext .unit 1 1 14 10 10 5 0 0 8414, .split 5, .ext .corr 1 1 14 3 5 13 0 0 8739,
     .ext .unit 1 1 16 3 10 5 0 0 8739, .split 5, .ext .corr 1 1 14 3 5 13 0 0 8472, .split 3,
     .ext .unit 1 1 16 10 10 5 0 0 8321, .ext .unit 1 1 16 10 10 5 0 0 8661,
     .ext .unit 1 1 14 3 10 5 0 0 8868, .ext .unit 1 1 14 3 10 5 0 0 8270]
    (by decide +kernel)

private def leafBox_62 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 89999000, 91249124,
   0, 2500250, 2500250, 3750374, (-355250), 2611952⟩

private theorem leafCert_62 : Certified leafBox_62 :=
  .of_steps []
    [.clamp, .split 2, .split 3, .ext .unit 2 1 14 10 10 5 0 0 9280,
     .ext .unit 2 1 14 3 10 5 0 0 9774, .ext .unit 2 1 14 10 10 5 0 0 9323]
    (by decide +kernel)

private def leafBox_63 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 89999000, 91249124,
   0, 2500250, 2500250, 3750374, (-355250), 2616064⟩

private theorem leafCert_63 : Certified leafBox_63 :=
  .of_steps []
    [.split 2, .split 4, .ext .unit 1 2 14 10 10 5 0 0 8576, .ext .unit 1 2 7 10 10 5 0 0 7866,
     .ext .unit 1 2 14 10 10 5 0 0 8102]
    (by decide +kernel)

private def leafBox_64 : BoxI :=
  ⟨94280000, 95710000, 94280000, 94995000, 89999000, 91249124,
   0, 2500250, 3750374, 5000500, (-355250), 2397093⟩

private theorem leafCert_64 : Certified leafBox_64 :=
  .of_steps []
    [.split 0, .split 3, .split 2, .split 4, .split 2, .split 5, .ext .corr 1 1 14 3 3 13 0 0 7482,
     .ext .unit 1 1 14 10 3 13 0 0 7482, .ext .unit 1 1 14 10 3 13 0 0 7350, .split 2,
     .ext .unit 1 1 14 3 3 13 0 0 6406, .ext .unit 1 1 14 3 3 13 0 0 6198, .split 4,
     .ext .unit 1 1 14 10 3 13 0 0 7123, .ext .unit 1 1 14 3 3 13 0 0 5832, .clamp, .split 2,
     .split 4, .split 1, .split 0, .split 2, .split 3, .split 5, .ext .corr 1 1 7 3 10 13 0 0 7758,
     .split 5, .ext .unit 1 1 14 3 10 5 0 0 7758, .ext .unit 1 1 16 3 3 5 0 15686 7758, .split 4,
     .split 3, .ext .unit 1 1 14 3 10 5 0 0 8180, .ext .unit 1 1 14 3 10 5 0 0 8351,
     .ext .unit 1 1 14 3 10 5 0 0 7781, .split 3, .ext .unit 1 1 14 3 10 13 0 0 7635, .split 4,
     .ext .unit 1 1 14 3 10 5 0 0 8162, .ext .unit 1 1 16 3 10 13 0 0 7650, .split 3,
     .ext .unit 1 1 14 3 10 13 0 0 8018, .ext .unit 1 1 14 3 10 5 0 0 8323, .split 3,
     .ext .unit 1 1 14 3 10 13 0 0 7419, .ext .unit 1 1 14 3 4 5 0 0 7689, .split 3, .split 2,
     .ext .unit 1 1 14 3 3 13 0 0 6593, .ext .unit 1 1 16 3 10 13 0 0 6388, .split 1, .split 0,
     .split 2, .ext .unit 1 1 14 2 10 13 0 0 6920, .clamp, .ext .unit 1 1 16 3 10 13 0 0 6724,
     .ext .unit 1 1 16 2 10 13 0 0 7155, .ext .unit 1 1 16 2 10 13 0 0 6468, .clamp, .split 4,
     .split 5, .split 1, .split 0, .split 2, .split 3, .ext .corr 1 1 14 3 10 13 0 0 7496,
     .ext .unit 1 1 14 3 10 13 0 0 7786, .ext .unit 1 1 14 3 10 13 0 0 7472,
     .ext .unit 1 1 14 3 10 13 0 0 7887, .ext .unit 1 1 14 3 10 13 0 0 7257, .split 1, .split 0,
     .split 2, .split 3, .ext .unit 1 1 16 3 10 13 0 0 7496, .ext .unit 1 1 16 3 10 5 0 0 7786,
     .split 3, .ext .unit 1 1 16 10 10 13 0 0 7339, .shep 5 1 1 16 3 10 5,
     .ext .unit 1 1 16 3 10 13 0 0 7887, .ext .unit 1 1 16 3 10 13 0 0 7257, .split 2, .split 3,
     .ext .unit 1 1 16 3 10 6 0 0 6154, .ext .unit 1 1 16 3 4 13 0 0 6397, .split 3,
     .ext .unit 1 1 16 3 10 13 0 0 5883, .ext .unit 1 1 16 3 10 13 0 0 6129, .split 2, .split 4,
     .ext .unit 2 1 14 3 3 13 0 0 8212, .ext .unit 2 1 14 3 3 13 0 0 7043, .split 4,
     .ext .unit 2 1 14 3 10 13 0 0 7925, .ext .unit 2 1 16 3 10 13 0 0 6575]
    (by decide +kernel)

private def leafBox_65 : BoxI :=
  ⟨94280000, 95710000, 94995000, 95710000, 89999000, 91249124,
   0, 2500250, 3750374, 5000500, (-355250), 2397093⟩

private theorem leafCert_65 : Certified leafBox_65 :=
  .of_steps []
    [.split 0, .split 2, .split 4, .ext .unit 1 2 14 3 3 13 0 0 6630,
     .ext .unit 1 2 14 3 3 13 0 0 5343, .split 4, .ext .unit 1 2 14 3 10 13 0 0 6313,
     .ext .unit 1 2 16 3 10 13 0 0 4792, .ext .unit 2 2 14 3 3 13 0 0 6438]
    (by decide +kernel)

private def leafBox_66 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 91249124, 92499250,
   0, 2500250, 2500250, 5000500, (-355250), 2654265⟩

private theorem leafCert_66 : Certified leafBox_66 :=
  .of_steps []
    [.split 4, .split 3, .split 1, .split 0, .split 2, .splitAt 5 1123652,
     .ext .corr 1 1 14 10 10 13 0 0 8264, .ext .unit 1 1 14 5 10 13 0 0 8264, .split 4,
     .ext .unit 1 1 14 5 10 13 0 0 8457, .ext .unit 1 1 14 10 10 13 0 0 7531,
     .ext .unit 2 1 14 10 10 13 0 0 8842, .ext .unit 1 2 14 10 10 13 0 0 7646, .split 1, .split 0,
     .split 2, .split 4, .split 1, .split 2, .ext .unit 1 1 14 10 5 5 0 0 9355, .splitAt 5 951096,
     .ext .corr 1 1 14 10 5 13 0 0 9302, .ext .unit 1 1 16 10 10 5 0 0 9302,
     .ext .unit 1 1 14 10 5 5 0 0 8929, .clamp, .split 5, .split 1, .split 0, .split 2,
     .ext .corr 1 1 14 3 5 13 0 0 8374, .split 3, .ext .corr 1 1 14 10 5 13 0 0 8097,
     .ext .unit 1 1 16 3 5 13 0 0 8470, .ext .unit 1 1 14 3 5 13 0 0 8676,
     .ext .unit 1 1 14 3 5 13 0 0 8067, .split 3, .split 0, .ext .unit 1 1 16 10 10 13 0 0 7957,
     .ext .unit 1 1 16 10 10 13 0 0 8289, .clamp, .shep 5 1 1 14 3 10 5, .split 4, .split 5,
     .split 2, .ext .unit 1 1 14 10 5 13 0 0 9041, .split 5, .ext .corr 1 1 14 10 5 13 0 0 8969,
     .shep 5 1 1 14 10 5 5, .split 3, .ext .unit 1 1 16 5 5 13 0 0 8806, .shep 5 1 1 14 10 10 5,
     .clamp, .split 5, .split 5, .shep 5 1 1 14 3 10 13, .shep 5 1 1 14 3 10 5,
     .shep 5 1 1 14 3 10 5, .clamp, .split 2, .ext .unit 2 1 16 10 5 13 0 0 9534, .split 4,
     .ext .unit 2 1 16 10 5 13 0 0 9832, .ext .unit 2 1 16 10 5 13 0 0 8811, .clamp, .split 0,
     .split 2, .ext .unit 1 2 14 10 5 13 0 0 7875, .split 4, .ext .unit 1 2 16 10 5 13 0 0 8153,
     .ext .unit 1 2 16 10 5 13 0 0 7092, .ext .unit 2 2 16 10 5 13 0 0 8509, .clamp, .split 3,
     .split 1, .split 2, .split 4, .ext .unit 1 1 14 10 10 13 0 0 7051,
     .ext .unit 1 1 14 3 10 14 0 0 5495, .split 0, .split 4, .split 2,
     .ext .unit 1 1 16 10 10 13 0 0 6383, .ext .unit 1 1 16 10 10 14 0 0 6088, .split 3,
     .ext .unit 1 1 16 10 10 14 0 0 4248, .clamp, .shep 5 1 1 14 3 3 13,
     .ext .unit 2 1 16 10 10 14 0 0 6032, .split 2, .ext .unit 1 2 16 10 10 13 0 0 5259, .split 5,
     .ext .unit 1 2 16 10 10 14 0 0 4499, .shep 5 1 1 14 3 3 13, .split 1, .split 0, .split 2,
     .split 4, .split 3, .split 2, .ext .unit 1 1 16 3 10 13 0 0 7093,
     .ext .unit 1 1 16 10 10 13 0 0 6883, .split 5, .shep 5 1 1 14 2 10 13, .shep 5 1 1 16 3 10 5,
     .splitAt 5 614378, .shep 5 1 1 14 2 10 13, .shep 5 1 1 16 3 3 5, .split 5,
     .shep 5 1 1 14 2 10 13, .shep 5 1 1 16 3 3 5, .splitAt 5 674150, .shep 5 1 1 14 2 10 13,
     .shep 5 1 1 14 3 3 5, .splitAt 5 686942, .shep 5 1 1 14 2 10 13, .shep 5 1 1 14 3 3 5]
    (by decide +kernel)

private def leafBox_67 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 89999000, 90624062,
   2500250, 3750374, 2500250, 3750374, (-355250), 2027933⟩

private theorem leafCert_67 : Certified leafBox_67 :=
  .of_steps []
    [.split 3, .split 4, .split 0, .splitAt 5 812506, .split 2, .ext .corr 1 1 7 3 5 5 0 0 9793,
     .ext .corr 1 1 14 3 5 5 0 0 9790, .split 2, .split 1, .split 0, .split 1, .split 4, .clamp,
     .split 5, .ext .corr 1 1 14 3 10 10 0 0 10000, .ext .unit 1 1 14 3 10 10 0 0 10000, .clamp,
     .split 5, .split 3, .ext .corr 1 1 14 3 10 5 0 0 9713, .ext .corr 1 1 14 3 10 10 0 0 10000,
     .ext .unit 1 1 16 3 10 10 0 15594 9849, .ext .unit 1 1 14 3 10 10 0 0 9797,
     .ext .unit 1 1 14 3 10 10 0 0 10104, .ext .unit 1 1 14 3 10 10 0 0 9582, .split 4,
     .ext .unit 1 1 14 3 10 10 0 0 9797, .split 3, .ext .unit 1 1 16 3 10 5 0 0 9486,
     .ext .unit 1 1 16 3 10 10 0 0 9783, .split 2, .ext .unit 1 1 14 3 5 5 0 0 10220,
     .ext .unit 1 1 14 3 5 5 0 0 10223, .split 1, .clamp, .split 0, .split 5, .split 2, .split 5,
     .ext .det 1 1 14 2 5 5 0 0 9323, .ext .corr 1 1 14 3 10 5 0 0 9323,
     .ext .corr 1 1 14 3 5 5 0 0 9283, .split 2, .split 4, .split 2,
     .ext .unit 1 1 14 3 10 5 0 0 9516, .ext .unit 1 1 16 3 10 5 0 0 9503, .split 3,
     .ext .unit 1 1 16 3 10 5 0 0 8996, .ext .unit 1 1 16 3 10 5 0 0 9265, .split 3,
     .ext .unit 1 1 16 3 10 5 0 0 9146, .ext .unit 1 1 16 3 10 5 0 0 9435, .split 2,
     .ext .unit 1 1 14 3 10 5 0 0 9741, .ext .unit 1 1 16 3 10 5 0 0 9706, .split 2,
     .ext .unit 1 1 14 3 10 5 0 0 9078, .ext .unit 1 1 16 3 10 5 0 0 9034, .clamp, .split 0,
     .split 1, .split 2, .split 5, .split 3, .ext .corr 1 1 14 2 5 5 0 0 9804, .clamp,
     .ext .corr 1 1 16 2 5 5 0 0 10000, .split 4, .clamp, .ext .unit 1 1 16 3 10 10 0 0 10000,
     .split 5, .shep 5 1 1 14 2 10 10, .shep 5 1 1 16 2 10 10, .split 4, .clamp,
     .ext .unit 1 1 16 3 5 5 0 0 10000, .split 3, .ext .unit 1 1 16 2 5 5 0 0 9568,
     .ext .unit 1 1 16 2 5 5 0 0 10000, .split 2, .ext .unit 1 1 16 2 5 5 0 0 9518,
     .ext .unit 1 1 16 3 5 5 0 0 9507, .split 2, .ext .unit 1 1 16 2 5 5 0 0 10256,
     .ext .unit 1 1 16 3 5 5 0 0 10261]
    (by decide +kernel)

private def leafBox_68 : BoxI :=
  ⟨94280000, 94995000, 94280000, 94995000, 90624062, 91249124,
   2500250, 3750374, 2500250, 3750374, (-355250), 2027933⟩

private theorem leafCert_68 : Certified leafBox_68 :=
  .of_steps []
    [.split 4, .clamp, .split 5, .split 2, .ext .corr 1 1 14 3 5 5 0 0 10000,
     .ext .corr 1 1 14 3 5 5 0 0 10000, .split 2, .split 3, .ext .unit 1 1 16 10 10 5 0 0 9839,
     .ext .unit 1 1 16 3 5 5 0 0 10000, .ext .unit 1 1 16 10 5 5 0 0 10000, .clamp, .split 3,
     .split 2, .split 1, .split 0, .split 5, .ext .corr 1 1 14 3 5 5 0 0 9238, .split 3,
     .ext .unit 1 1 16 3 10 5 0 0 9093, .clamp, .shep 5 1 1 14 3 10 10,
     .ext .unit 1 1 16 3 5 5 0 0 9666, .ext .unit 1 1 16 3 5 5 0 0 8984, .split 4,
     .splitAt 5 650338, .ext .corr 1 1 16 3 5 5 0 0 9396, .shep 5 1 1 14 3 10 5,
     .ext .unit 1 1 16 3 5 5 0 0 8916, .splitAt 5 543202, .shep 5 1 1 14 2 5 5,
     .shep 5 1 1 16 2 10 10]
    (by decide +kernel)

private def leafBox_69 : BoxI :=
  ⟨94280000, 94995000, 94995000, 95710000, 89999000, 91249124,
   2500250, 3750374, 2500250, 3750374, (-355250), 2048062⟩

private theorem leafCert_69 : Certified leafBox_69 :=
  .of_steps []
    [.split 2, .split 3, .ext .unit 1 2 14 3 10 5 0 0 8752, .clamp,
     .ext .unit 1 2 16 2 5 5 0 0 8960, .split 3, .ext .unit 1 2 16 3 5 5 0 0 8683, .clamp,
     .shep 5 1 1 14 2 10 5]
    (by decide +kernel)

private def leafBox_70 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 89999000, 91249124,
   2500250, 3750374, 2500250, 3750374, (-355250), 2067309⟩

private theorem leafCert_70 : Certified leafBox_70 :=
  .of_steps []
    [.split 1, .split 2, .split 3, .ext .unit 2 1 14 3 10 5 0 0 10625, .clamp,
     .ext .unit 2 1 16 2 5 5 0 0 11161, .split 3, .ext .unit 2 1 16 3 5 5 0 0 10610, .clamp,
     .shep 5 1 1 14 2 10 5, .ext .unit 2 2 14 3 5 5 0 0 10000]
    (by decide +kernel)

private def leafBox_71 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 91249124,
   2500250, 3750374, 3750374, 5000500, (-355250), 2067309⟩

private theorem leafCert_71 : Certified leafBox_71 :=
  .of_steps []
    [.clamp, .split 1, .split 0, .split 2, .split 4, .split 3, .split 1, .clamp, .split 2, .split 0,
     .split 5, .split 4, .ext .corr 1 1 14 2 10 5 0 0 8683, .split 5,
     .ext .corr 1 1 14 2 10 5 0 0 8178, .ext .unit 1 1 16 2 10 5 0 0 8178, .split 4, .split 3,
     .ext .unit 1 1 16 3 10 5 0 0 8561, .ext .unit 1 1 16 3 10 5 0 0 8817,
     .ext .unit 1 1 16 3 10 5 0 0 8178, .ext .unit 1 1 16 2 10 5 0 0 8836, .split 4,
     .splitAt 5 564170, .ext .corr 1 1 16 2 5 5 0 0 8799, .ext .unit 1 1 16 3 10 5 0 0 8799,
     .ext .unit 1 1 16 2 10 5 0 0 8254, .ext .unit 1 1 14 2 10 5 0 0 8098, .clamp, .split 2,
     .split 1, .split 0, .split 4, .split 3, .split 5, .ext .corr 1 1 16 2 5 5 0 0 9130,
     .shep 5 1 1 16 2 10 10, .ext .unit 1 1 16 2 5 5 0 0 9517, .split 3,
     .ext .unit 1 1 16 2 10 5 0 0 8600, .clamp, .shep 5 1 1 14 1 10 5,
     .ext .unit 1 1 16 2 10 5 0 0 9530, .ext .unit 1 1 16 2 10 5 0 0 8753, .split 5,
     .shep 5 1 1 14 2 10 5, .shep 5 1 1 16 2 10 10, .split 3, .split 1, .clamp, .split 2, .split 4,
     .ext .unit 1 1 16 2 10 5 0 0 7782, .ext .unit 1 1 16 2 4 13 0 0 7100, .split 5,
     .shep 5 1 1 14 2 10 5, .shep 5 1 1 16 2 10 5, .clamp, .ext .unit 1 1 16 2 10 5 0 0 6812,
     .split 5, .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 2 10 5, .split 4, .split 3, .split 5, .split 5,
     .shep 5 1 1 14 2 10 5, .shep 5 1 1 14 2 10 5, .shep 5 1 1 16 2 10 5, .clamp,
     .shep 5 1 1 14 2 10 5, .split 5, .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 2 10 5, .split 2,
     .split 4, .split 3, .ext .unit 2 1 16 2 10 5 0 0 9227, .clamp, .shep 5 1 1 14 1 10 10,
     .split 5, .shep 5 1 1 14 1 10 5, .shep 5 1 1 14 2 3 5, .split 5, .shep 5 1 1 14 1 10 5,
     .shep 5 1 1 16 2 10 5, .split 2, .split 4, .split 3, .ext .unit 1 2 16 2 10 5 0 0 7684, .clamp,
     .shep 5 1 1 14 1 10 10, .clamp, .ext .unit 1 2 16 2 10 5 0 0 6459, .split 5,
     .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 2 10 5]
    (by decide +kernel)

private def leafBox_72 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 89999000, 91249124,
   3750374, 5000500, 2500250, 5000500, (-355250), 2067309⟩

private theorem leafCert_72 : Certified leafBox_72 :=
  .of_steps []
    [.clamp, .split 5, .shep 5 1 1 14 1 10 5, .shep 5 1 1 16 1 10 10]
    (by decide +kernel)

private def leafBox_73 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 91249124, 92499250,
   2500250, 5000500, 2500250, 5000500, (-355250), 2067309⟩

private theorem leafCert_73 : Certified leafBox_73 :=
  .of_steps []
    [.clamp, .split 3, .split 4, .split 3, .split 0, .split 1, .split 2, .split 4, .split 5,
     .split 5, .shep 5 1 1 14 3 5 5, .shep 5 1 1 14 3 5 5, .shep 5 1 1 14 3 10 5, .split 5,
     .shep 5 1 1 14 2 5 5, .shep 5 1 1 16 3 10 5, .split 5, .shep 5 1 1 14 3 5 5,
     .shep 5 1 1 16 3 10 5, .split 5, .shep 5 1 1 14 2 5 5, .shep 5 1 1 14 3 10 5, .split 5,
     .shep 5 1 1 14 2 5 5, .shep 5 1 1 14 3 10 5, .clamp, .shep 5 1 1 14 2 10 5, .clamp,
     .shep 5 1 1 14 2 10 5, .shep 5 1 1 16 1 10 5]
    (by decide +kernel)

private def leafBox_74 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 89999000, 92499250,
   0, 5000500, 2500250, 5000500, (-355250), 2663578⟩

private theorem leafCert_74 : Certified leafBox_74 :=
  .of_steps []
    [.clamp, .split 3, .split 2, .split 4, .ext .unit 1 3 14 10 10 5 0 0 6732, .split 1,
     .ext .unit 1 2 14 3 3 13 0 0 4889, .ext .unit 1 3 14 3 4 13 0 0 3194, .split 4, .split 0,
     .ext .unit 1 3 14 10 10 13 0 0 6041, .ext .unit 2 3 14 10 10 13 0 0 6601, .split 3, .split 1,
     .clamp, .ext .unit 1 2 16 10 10 13 0 0 3406, .shep 0 1 3 11 3 3 13, .shep 5 1 2 14 2 3 5,
     .clamp, .split 2, .split 3, .split 3, .split 4, .ext .unit 1 3 14 3 5 5 0 0 7480, .clamp,
     .shep 5 1 2 14 1 3 5, .clamp, .shep 5 1 2 14 1 10 10, .shep 5 1 2 14 1 10 10,
     .shep 5 1 2 14 1 10 5]
    (by decide +kernel)

private def leafBox_75 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 89999000, 92499250,
   0, 5000500, 2500250, 5000500, (-355250), 2672143⟩

private theorem leafCert_75 : Certified leafBox_75 :=
  .of_steps []
    [.clamp, .split 1, .split 3, .split 2, .split 4, .ext .unit 3 1 14 10 10 5 0 0 10377,
     .ext .unit 3 1 14 3 3 13 0 0 8224, .split 4, .ext .unit 3 1 14 10 10 13 0 0 10033, .split 3,
     .ext .unit 3 1 16 10 10 13 0 0 6992, .shep 5 2 1 14 2 3 5, .clamp, .split 2, .split 3,
     .split 3, .split 4, .ext .unit 3 1 14 3 5 5 0 0 12173, .clamp, .shep 5 2 1 14 1 3 5, .clamp,
     .shep 5 2 1 14 1 10 10, .shep 5 2 1 14 1 10 10, .shep 5 2 1 14 1 10 5, .split 3, .split 2,
     .ext .unit 3 3 14 3 4 13 0 0 7000, .shep 0 2 2 11 2 3 5, .shep 5 2 2 13 1 3 10]
    (by decide +kernel)

private def leafBox_76 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 92499250, 94999500,
   0, 5000500, 0, 5000500, (-355250), 2860000⟩

private theorem leafCert_76 : Certified leafBox_76 :=
  .of_steps []
    [.split 0, .split 1, .split 3, .split 2, .split 4, .split 4, .clamp,
     .ext .unit 1 1 14 13 13 13 0 0 10000, .split 3, .split 2, .ext .unit 1 1 14 5 5 13 0 0 9279,
     .split 0, .split 1, .split 4, .ext .unit 1 1 14 13 5 13 0 0 9474, .split 5,
     .ext .corr 1 1 14 5 5 13 0 0 8834, .split 5, .shep 5 1 1 14 5 10 13, .shep 5 1 1 14 5 10 5,
     .shep 0 1 1 13 10 10 5, .shep 0 1 1 13 10 10 5, .split 0, .split 1, .split 2, .split 4, .clamp,
     .ext .unit 1 1 14 5 5 5 0 0 10000, .clamp, .split 5, .split 5,
     .ext .det 1 1 14 10 13 13 0 0 9679, .shep 5 1 1 14 10 5 5, .shep 5 1 1 14 10 10 5, .split 3,
     .split 5, .split 5, .shep 5 1 1 14 10 5 13, .shep 5 1 1 14 10 5 13, .shep 5 1 1 14 5 5 5,
     .clamp, .shep 5 1 1 14 10 5 5, .split 2, .ext .unit 1 2 16 5 13 13 0 0 9186,
     .shep 0 1 1 13 10 5 5, .split 2, .ext .unit 2 1 16 5 13 13 0 0 10451, .shep 0 1 1 13 10 5 5,
     .clamp, .split 5, .split 0, .split 1, .split 3, .split 4, .split 2, .split 4,
     .ext .corr 1 1 14 5 5 13 0 0 8222, .split 5, .ext .corr 1 1 14 10 5 14 0 0 7126,
     .shep 5 1 1 7 10 10 13, .split 5, .shep 5 1 1 14 10 10 13, .shep 5 1 1 7 10 10 13, .split 5,
     .shep 5 1 1 14 3 10 13, .shep 5 1 1 14 10 3 13, .split 5, .split 4, .shep 5 1 1 14 3 5 13,
     .shep 5 1 1 14 3 10 13, .shep 5 1 1 14 3 10 5, .split 1, .split 3, .split 4, .split 2,
     .ext .unit 1 2 14 5 5 14 0 0 7110, .shep 0 1 1 13 10 10 13, .shep 5 1 1 14 3 3 13,
     .shep 5 1 1 14 3 10 5, .shep 0 1 2 11 3 3 5, .split 1, .split 0, .split 3, .split 4, .split 2,
     .ext .unit 2 1 14 5 5 14 0 0 8229, .shep 0 1 1 13 10 10 13, .shep 5 1 1 14 3 3 13,
     .shep 5 1 1 14 3 10 5, .shep 0 2 1 11 3 3 5, .shep 0 1 1 11 3 3 5, .split 3, .split 4,
     .split 2, .split 1, .split 4, .ext .unit 1 1 16 5 10 13 0 0 8557, .clamp,
     .shep 5 1 1 14 10 3 13, .clamp, .shep 5 1 1 14 10 3 5, .shep 5 1 1 14 10 10 13,
     .shep 5 1 1 16 10 3 13, .clamp, .shep 5 1 1 16 3 3 5, .shep 0 1 1 11 3 3 5, .clamp,
     .shep 5 1 1 14 2 10 5, .shep 0 1 2 6 2 3 5, .shep 0 2 1 6 2 3 5]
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
   ⟨leafBox_75, leafCert_75⟩, ⟨leafBox_76, leafCert_76⟩]

/-- Certified intermediate sub-box 2.0 of the 6D Gram domain. -/
@[expose] def midBox2b0 : BoxI :=
  ⟨94280000, 97140000, 97140000, 100000000, 79998000, 84998500,
   0, 5000500, 0, 5000500, (-2566558), 1746933⟩

theorem midCert_2_0 : Certified midBox2b0 :=
  .of_steps localSubs
    [.clamp, .split 2, .clamp, .split 3, .clamp, .split 1, .clamp, .split 4, .clamp, .split 0,
     .sub 0, .clamp, .splitAt 2 81248124, .sub 1, .clamp, .split 1, .clamp, .split 0, .sub 2,
     .clamp, .splitAt 3 1250124, .clamp, .splitAt 4 1250124, .sub 3, .sub 4, .sub 5, .sub 6, .sub 7,
     .sub 8, .sub 9, .clamp, .split 4, .clamp, .split 1, .clamp, .split 0, .clamp, .split 1,
     .sub 10, .sub 11, .sub 12, .sub 13, .clamp, .split 1, .clamp, .split 3, .clamp, .split 0,
     .clamp, .split 1, .clamp, .splitAt 5 (-191274), .sub 14, .clamp, .splitAt 4 3750374, .sub 15,
     .sub 16, .sub 17, .clamp, .split 1, .clamp, .splitAt 2 83748374, .sub 18, .sub 19, .sub 20,
     .sub 21, .sub 22]
    (by decide +kernel)

/-- Certified intermediate sub-box 2.1 of the 6D Gram domain. -/
@[expose] def midBox2b1 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 79998000, 84998500,
   5000500, 10001000, 0, 10001000, (-5000500), 1796875⟩

theorem midCert_2_1 : Certified midBox2b1 :=
  .of_steps localSubs
    [.sub 23]
    (by decide +kernel)

/-- Certified intermediate sub-box 2.2 of the 6D Gram domain. -/
@[expose] def midBox2b2 : BoxI :=
  ⟨94280000, 100000000, 94280000, 100000000, 84998500, 89999000,
   0, 10001000, 0, 10001000, (-8335425), (-2830936)⟩

theorem midCert_2_2 : Certified midBox2b2 :=
  .of_steps localSubs
    [.sub 24]
    (by decide +kernel)

/-- Certified intermediate sub-box 2.3 of the 6D Gram domain. -/
@[expose] def midBox2b3 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   3750374, 5000500, 3750374, 5000500, (-378908), 1577395⟩

theorem midCert_2_3 : Certified midBox2b3 :=
  .of_steps localSubs
    [.clamp, .splitAt 3 4375436, .clamp, .split 0, .clamp, .split 1, .clamp, .splitAt 4 4375436,
     .clamp, .splitAt 5 408672, .split 2, .sub 25, .splitAt 4 4062904, .sub 26, .sub 27, .sub 28,
     .clamp, .split 2, .sub 29, .clamp, .split 5, .split 0, .sub 30, .sub 31, .sub 32, .clamp,
     .split 2, .sub 33, .sub 34, .clamp, .split 1, .clamp, .split 2, .sub 35, .sub 36, .sub 37,
     .sub 38]
    (by decide +kernel)

/-- Certified intermediate sub-box 2.4 of the 6D Gram domain. -/
@[expose] def midBox2b4 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 87498750, 89999000,
   2500250, 5000500, 2500250, 5000500, (-2830936), 2099015⟩

theorem midCert_2_4 : Certified midBox2b4 :=
  .of_steps localSubs
    [.clamp, .splitAt 2 88748874, .clamp, .splitAt 5 (-475488), .sub 39, .clamp, .splitAt 3 3750374,
     .sub 40, .sub 41, .sub 42]
    (by decide +kernel)

/-- Certified intermediate sub-box 2.5 of the 6D Gram domain. -/
@[expose] def midBox2b5 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 84998500, 89999000,
   5000500, 10001000, 0, 10001000, (-2830936), 2623785⟩

theorem midCert_2_5 : Certified midBox2b5 :=
  .of_steps localSubs
    [.sub 43]
    (by decide +kernel)

/-- Certified intermediate sub-box 2.6 of the 6D Gram domain. -/
@[expose] def midBox2b6 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 89999000, 94999500,
   0, 5000500, 0, 5000500, (-3570500), 2860000⟩

theorem midCert_2_6 : Certified midBox2b6 :=
  .of_steps localSubs
    [.split 5, .split 2, .split 4, .sub 44, .split 0, .split 1, .split 3, .splitAt 2 91249124,
     .clamp, .splitAt 4 3750374, .sub 45, .sub 46, .splitAt 4 3750374, .sub 47, .sub 48,
     .splitAt 5 (-1962874), .splitAt 2 91249124, .splitAt 4 3750374, .sub 49, .sub 50, .sub 51,
     .splitAt 2 91249124, .sub 52, .sub 53, .sub 54, .sub 55, .sub 56, .split 2, .split 4, .clamp,
     .split 0, .sub 57, .sub 58, .clamp, .split 0, .clamp, .split 1, .clamp, .split 3,
     .splitAt 2 91249124, .clamp, .splitAt 4 3750374, .clamp, .split 1, .clamp, .split 0, .clamp,
     .splitAt 3 1250124, .sub 59, .clamp, .split 2, .sub 60, .sub 61, .sub 62, .sub 63, .clamp,
     .split 1, .sub 64, .sub 65, .sub 66, .clamp, .splitAt 2 91249124, .splitAt 3 3750374,
     .splitAt 4 3750374, .split 0, .clamp, .split 1, .clamp, .split 2, .sub 67, .sub 68, .sub 69,
     .sub 70, .sub 71, .sub 72, .sub 73, .sub 74, .sub 75, .sub 76]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
