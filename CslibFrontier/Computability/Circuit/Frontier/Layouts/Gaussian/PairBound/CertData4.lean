/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker

/-!
# Exact interval certificate shard 4 for matched-pair Gaussian majorant

Shard 4 of 8: subdivision proofs for 5 intermediate sub-boxes of the `6`-dimensional
matched-pair certificate, which refer to 73 separately certified leaf boxes.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midBox4b0` ..
  `midBox4b4`: intermediate sub-boxes for shard 4.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.midCert_4_0` ..
  `midCert_4_4`: the intermediate sub-boxes of shard 4 are `Certified`.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def leafBox_0 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 82498250, 84998500,
   2500250, 5000500, 0, 5000500, (-2526876), 1708836⟩

private theorem leafCert_0 : Certified leafBox_0 :=
  .of_steps []
    [.split 2, .clamp, .empty, .splitAt 4 3750374, .clamp, .split 3, .split 1, .split 0,
     .schur false, .split 2, .clamp, .ext .corr 3 1 5 1 2 2 0 14031 11986, .split 4, .split 0,
     .clamp, .split 1, .schur false, .split 4, .clamp, .int .det 2 2 5 1 3 3 7329 7329 11016,
     .clamp, .ext .det 2 2 5 1 3 3 0 12748 10936, .splitAt 5 647236, .split 3, .split 5, .split 1,
     .int .det 3 1 5 1 3 3 7329 7329 13374, .int .det 3 2 5 1 3 3 0 13279 12311,
     .int .corr 3 1 5 1 2 3 0 12841 12853, .clamp, .ext .corr 3 1 5 1 2 2 0 12684 13105,
     .ext .unit 3 1 5 1 2 2 0 14031 13025, .clamp, .ext .unit 3 1 13 1 2 3 0 15140 11755, .split 0,
     .clamp, .split 1, .clamp, .split 0, .schur false, .split 4, .split 4, .clamp,
     .int .det 2 2 5 1 3 3 0 14657 9080, .clamp, .ext .det 2 2 5 1 2 3 0 12591 8964, .clamp, .empty,
     .split 2, .clamp, .ext .corr 1 3 5 1 2 2 0 14031 7477, .split 4, .split 5, .split 3, .split 4,
     .split 5, .int .det 1 3 5 1 3 3 0 12997 7720, .ext .corr 1 3 5 1 3 3 0 12997 7720, .clamp,
     .ext .corr 1 3 5 1 2 3 0 14344 7508, .clamp, .ext .corr 1 3 5 1 2 2 0 12684 7631,
     .ext .unit 1 3 5 1 2 2 0 14031 7677, .clamp, .ext .unit 1 3 13 1 2 3 0 13239 7188, .split 4,
     .split 3, .split 5, .split 2, .clamp, .ext .corr 3 3 5 1 2 2 0 13496 9892, .split 5, .split 4,
     .split 5, .int .det 3 3 5 1 3 3 0 13809 10000, .ext .det 3 3 5 1 3 3 0 14657 10000, .clamp,
     .ext .corr 3 3 5 1 2 3 0 13653 9766, .split 1, .split 0, .ext .corr 2 2 5 1 2 3 0 14344 9897,
     .ext .corr 3 2 5 1 2 3 0 14344 11156, .split 0, .ext .corr 2 3 5 1 2 3 0 14344 8759,
     .ext .corr 3 3 5 1 2 3 0 0 9873, .split 0, .ext .unit 2 3 5 1 2 2 0 14031 9350,
     .ext .unit 3 3 5 1 2 2 0 13496 10533, .clamp, .ext .unit 3 3 5 1 2 2 0 14031 10000, .clamp,
     .ext .unit 3 3 5 1 2 2 0 14031 9473, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_1 : BoxI :=
  ⟨97140000, 98570000, 94280000, 95710000, 79998000, 82498250,
   0, 2500250, 0, 2500250, (-1438380), 1278303⟩

private theorem leafCert_1 : Certified leafBox_1 :=
  .of_steps []
    [.split 0, .clamp, .empty, .split 1, .clamp, .empty, .clamp, .split 0, .clamp,
     .ext .det 4 2 2 1 1 1 6702 6702 15614, .clamp, .ext .corr 4 2 2 1 1 1 6348 6348 17366]
    (by decide +kernel)

private def leafBox_2 : BoxI :=
  ⟨97140000, 98570000, 95710000, 97140000, 79998000, 81248124,
   0, 2500250, 0, 2500250, (-1419244), 1263013⟩

private theorem leafCert_2 : Certified leafBox_2 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .ext .det 3 3 2 1 1 1 6481 6481 12025, .clamp, .split 0, .clamp,
     .ext .corr 4 3 2 1 1 1 7587 7587 13640, .split 1, .clamp,
     .ext .det 4 2 2 1 1 1 6702 6702 15928, .ext .unit 4 3 2 1 1 1 6968 6968 14364]
    (by decide +kernel)

private def leafBox_3 : BoxI :=
  ⟨97140000, 97855000, 95710000, 96425000, 81248124, 82498250,
   0, 2500250, 0, 2500250, (-1328587), 1257491⟩

private theorem leafCert_3 : Certified leafBox_3 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .ext .det 3 2 3 1 2 2 6639 6639 12189, .split 3, .clamp,
     .ext .det 3 2 2 1 1 2 6415 6415 12910, .clamp, .split 1, .clamp,
     .ext .det 3 0 3 1 2 2 6313 6313 13624, .clamp, .ext .det 3 2 3 1 2 2 0 13277 12979]
    (by decide +kernel)

private def leafBox_4 : BoxI :=
  ⟨97140000, 97855000, 96425000, 97140000, 81248124, 82498250,
   0, 1250124, 0, 1250124, (-1282081), 1253528⟩

private theorem leafCert_4 : Certified leafBox_4 :=
  .of_steps []
    [.split 2, .clamp, .split 0, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 10963, .clamp,
     .ext .det 3 3 2 1 2 2 6481 6481 11785, .split 0, .clamp, .split 1, .clamp,
     .ext .det 3 3 2 1 2 2 6481 6481 11266, .split 0, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 10477,
     .split 1, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 10996, .clamp, .split 2, .clamp,
     .ext .det 3 3 2 1 2 2 0 0 10674, .ext .corr 3 3 2 1 2 2 0 0 10674, .split 1, .clamp, .split 0,
     .clamp, .ext .det 3 3 2 1 2 2 6481 6481 11882, .split 1, .clamp,
     .ext .det 4 3 2 1 2 2 7035 7035 12517, .clamp, .ext .corr 4 3 2 1 2 2 6482 6482 12189,
     .split 2, .clamp, .split 0, .clamp, .ext .det 3 3 2 1 2 2 6481 6481 11234, .clamp,
     .ext .corr 4 3 2 1 2 2 0 0 11680, .split 0, .clamp, .ext .corr 3 3 2 1 2 2 0 0 11234,
     .ext .unit 4 3 2 1 2 2 0 0 11680]
    (by decide +kernel)

private def leafBox_5 : BoxI :=
  ⟨97140000, 97855000, 96425000, 97140000, 81248124, 82498250,
   0, 1250124, 1250124, 2500250, (-1282081), 1253528⟩

private theorem leafCert_5 : Certified leafBox_5 :=
  .of_steps []
    [.split 2, .clamp, .split 0, .clamp, .ext .det 3 3 2 1 1 2 6448 6448 10612, .split 0, .clamp,
     .ext .det 3 3 2 1 1 2 6448 6448 11193, .clamp, .ext .corr 4 3 3 1 1 2 7587 7587 11639,
     .split 0, .clamp, .split 1, .clamp, .ext .det 3 3 3 1 1 2 6526 6526 10912, .split 2, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 10281, .split 0, .clamp, .split 4, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 10235, .clamp, .int .det 3 3 3 1 1 2 6526 6526 9950, .split 1,
     .clamp, .split 4, .clamp, .ext .det 3 3 3 1 1 2 0 0 10749, .clamp,
     .ext .det 3 3 3 1 1 2 0 0 10460, .clamp, .ext .corr 3 3 3 1 1 2 0 0 10285, .split 1, .clamp,
     .split 2, .clamp, .ext .det 3 3 3 1 1 2 6526 6526 11736, .split 0, .clamp, .split 4, .clamp,
     .ext .det 3 3 3 1 1 2 6526 6526 11638, .clamp, .ext .det 3 3 3 1 1 2 6526 6526 11351, .split 1,
     .clamp, .ext .det 4 3 3 1 1 2 0 0 12133, .clamp, .ext .corr 4 3 3 1 1 2 0 0 11795, .split 2,
     .clamp, .split 0, .clamp, .split 4, .clamp, .int .corr 3 3 3 1 1 2 6526 6526 10980, .clamp,
     .ext .corr 3 3 3 1 1 2 6526 6526 10683, .split 4, .clamp, .ext .corr 4 3 3 1 1 2 0 0 11417,
     .clamp, .ext .corr 4 3 3 1 1 2 0 0 11108, .split 0, .clamp, .split 4, .clamp,
     .ext .corr 3 3 3 1 1 2 0 0 10976, .clamp, .ext .corr 3 3 3 1 1 2 0 0 10673,
     .ext .unit 4 3 3 1 1 2 0 0 11270]
    (by decide +kernel)

private def leafBox_6 : BoxI :=
  ⟨97140000, 97855000, 96425000, 97140000, 81248124, 82498250,
   1250124, 2500250, 0, 2500250, (-1308152), 1253714⟩

private theorem leafCert_6 : Certified leafBox_6 :=
  .of_steps []
    [.clamp, .split 5, .split 5, .int .det 3 3 3 1 2 2 0 13119 11468,
     .ext .corr 3 3 3 1 1 1 0 12985 11468, .ext .unit 3 3 3 1 1 1 0 12985 11468]
    (by decide +kernel)

private def leafBox_7 : BoxI :=
  ⟨97855000, 98570000, 95710000, 97140000, 81248124, 82498250,
   0, 2500250, 0, 2500250, (-1419053), 1262892⟩

private theorem leafCert_7 : Certified leafBox_7 :=
  .of_steps []
    [.split 3, .split 0, .split 1, .clamp, .split 1, .clamp, .ext .det 4 0 2 1 1 2 6755 6755 14374,
     .split 0, .clamp, .ext .det 4 2 2 1 1 2 6736 6736 13413, .clamp, .split 4, .clamp,
     .ext .corr 4 2 2 1 2 2 6769 6769 14192, .ext .corr 4 2 3 1 1 2 6814 6814 13799, .split 4,
     .split 5, .splitAt 5 (-655136), .ext .unit 4 3 2 1 2 2 14069 0 12825,
     .ext .det 4 3 2 1 2 2 7035 7035 12825, .split 5, .ext .det 4 3 2 1 2 2 7035 7035 12825,
     .ext .unit 4 3 2 2 1 1 0 14002 12825, .split 5, .splitAt 5 (-628720),
     .ext .unit 4 3 2 1 2 2 14069 0 12412, .ext .det 4 3 2 1 1 2 7001 7001 12412, .split 5,
     .ext .corr 4 3 3 1 1 2 6572 6572 12412, .ext .unit 4 3 3 1 1 2 0 14159 12412, .split 1,
     .split 4, .ext .unit 4 2 2 1 2 2 6482 6482 15710, .split 1, .clamp,
     .ext .corr 4 0 3 1 1 2 6833 6833 15661, .ext .unit 4 2 3 1 1 2 6572 6572 14924,
     .ext .unit 4 3 2 1 1 2 6415 6415 14030, .splitAt 4 1875186, .clamp, .split 5, .split 1,
     .ext .corr 4 2 3 1 2 2 6639 6639 15230, .ext .corr 4 3 3 1 2 2 0 13277 13707,
     .ext .unit 4 3 3 1 1 1 0 14092 14488, .clamp, .ext .unit 4 3 10 1 1 1 0 14234 14478]
    (by decide +kernel)

private def leafBox_8 : BoxI :=
  ⟨97140000, 98570000, 94280000, 97140000, 79998000, 82498250,
   0, 2500250, 2500250, 5000500, (-1604345), 1286742⟩

private theorem leafCert_8 : Certified leafBox_8 :=
  .of_steps []
    [.split 2, .clamp, .empty, .split 3, .split 4, .split 2, .clamp, .empty, .split 3, .clamp,
     .split 4, .split 4, .split 2, .clamp, .empty, .split 0, .split 3, .clamp,
     .ext .det 3 2 3 1 1 3 6339 6339 12344, .clamp, .ext .corr 3 2 3 1 1 2 0 12522 12378, .split 1,
     .clamp, .ext .det 4 1 3 1 1 3 6752 6752 15945, .ext .corr 4 3 3 1 1 3 7158 7158 13205, .clamp,
     .ext .det 4 2 3 1 1 3 0 13785 13155, .clamp, .empty, .clamp,
     .ext .unit 4 2 10 1 1 2 0 14113 13205, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_9 : BoxI :=
  ⟨98570000, 100000000, 94280000, 97140000, 79998000, 82498250,
   0, 2500250, 0, 5000500, (-1627629), 1309207⟩

private theorem leafCert_9 : Certified leafBox_9 :=
  .of_steps []
    [.split 0, .split 0, .split 4, .ext .unit 4 2 2 1 1 1 6348 6348 19078, .clamp, .split 2, .clamp,
     .empty, .ext .unit 4 2 10 1 1 2 0 13428 17153, .ext .unit 5 2 3 1 1 2 6572 6572 22155,
     .ext .unit 5 2 3 1 1 2 6572 6572 38825]
    (by decide +kernel)

private def leafBox_10 : BoxI :=
  ⟨97140000, 100000000, 94280000, 97140000, 79998000, 82498250,
   2500250, 5000500, 0, 5000500, (-1952692), 1310353⟩

private theorem leafCert_10 : Certified leafBox_10 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_11 : BoxI :=
  ⟨97140000, 97855000, 94280000, 95710000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1906476), 1713825⟩

private theorem leafCert_11 : Certified leafBox_11 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 3 1 3 1 3 3 12620 0 14318, .split 5, .split 5,
     .ext .corr 3 1 3 1 3 3 12620 0 14318, .ext .corr 3 1 3 1 3 3 12620 0 14318, .split 1, .split 2,
     .clamp, .ext .det 3 1 3 1 2 2 13277 0 14826, .split 4, .clamp,
     .ext .det 3 1 3 2 3 3 12687 0 14688, .split 3, .int .det 3 1 3 2 2 3 13724 0 14348, .split 3,
     .int .det 3 1 10 1 3 3 12763 0 14844, .clamp, .ext .det 3 1 10 1 3 3 12763 0 15329, .split 4,
     .clamp, .ext .det 3 2 3 2 2 2 12656 0 13665, .split 0, .split 5,
     .ext .det 3 2 3 1 2 3 12745 0 13079, .ext .det 3 2 10 1 2 3 12887 0 13079,
     .ext .det 3 2 3 1 2 3 12745 0 14100, .splitAt 5 804572, .split 4, .clamp, .split 5, .split 0,
     .split 1, .ext .det 3 1 3 2 2 2 6706 6706 14182, .ext .det 3 2 3 2 2 2 6328 6328 13197,
     .ext .det 3 1 3 2 2 2 6187 6187 14727, .ext .det 3 1 3 2 2 2 0 13411 14185, .split 2, .split 1,
     .clamp, .split 0, .schur false, .clamp, .ext .det 3 1 3 1 2 2 6639 6639 15207, .split 5,
     .split 3, .split 4, .int .det 3 2 3 1 2 2 6639 6639 13446,
     .int .det 3 2 3 1 1 3 6339 6339 13192, .split 3, .split 0,
     .int .det 3 2 10 1 2 2 6365 6365 13248, .ext .det 3 2 10 1 2 2 6365 6365 14308, .clamp,
     .int .det 3 2 10 1 2 2 6781 6781 14129, .split 0, .clamp, .ext .det 3 2 10 1 2 2 0 12731 13083,
     .ext .corr 3 2 10 1 2 2 0 12731 14102, .split 5, .split 3, .split 0, .split 5, .split 1,
     .int .det 3 1 10 2 2 3 6337 6337 13854, .ext .det 3 2 10 2 2 3 6477 6477 12847,
     .ext .det 3 1 10 2 2 3 0 12673 13360, .ext .det 3 1 10 2 2 3 6337 6337 14366, .split 3,
     .split 0, .split 4, .split 1, .int .det 3 1 10 1 3 3 6381 6381 14419,
     .int .det 3 2 10 1 3 3 6522 6522 13381, .int .det 3 1 10 1 2 3 6303 6303 13643,
     .int .det 3 1 10 1 2 3 6303 6303 14899, .clamp, .split 5,
     .int .det 3 1 10 1 3 3 6381 6381 14763, .ext .det 3 1 10 1 3 3 0 12763 14763, .split 3,
     .split 1, .ext .corr 3 1 10 2 2 3 0 12673 14348, .ext .corr 3 2 10 2 2 3 0 12954 13305,
     .split 5, .split 1, .ext .det 3 1 10 1 2 2 0 13562 15126,
     .ext .corr 3 2 10 1 2 2 0 12731 14015, .ext .corr 3 1 10 1 2 2 0 13562 14581, .split 3,
     .split 2, .clamp, .ext .corr 3 1 3 2 2 2 0 12374 14063, .ext .unit 3 1 10 2 2 2 0 12517 14056,
     .clamp, .ext .unit 3 1 10 1 2 2 0 13562 14561]
    (by decide +kernel)

private def leafBox_12 : BoxI :=
  ⟨97855000, 98570000, 94280000, 95710000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1906476), 1713825⟩

private theorem leafCert_12 : Certified leafBox_12 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 4 1 3 1 3 3 13727 0 17109, .split 5, .split 5,
     .ext .unit 4 1 3 1 3 3 13727 0 17109, .ext .corr 4 1 3 1 3 3 13550 0 17109, .split 0, .split 1,
     .ext .det 4 1 3 1 2 2 6639 6639 16848, .ext .det 4 2 3 1 2 2 13277 0 15654,
     .ext .det 4 1 3 1 2 2 13414 0 18104, .split 5, .split 4, .clamp, .split 5,
     .ext .det 4 1 3 2 2 2 6740 6740 16823, .ext .corr 4 1 3 2 2 2 0 13481 16823, .split 3,
     .split 5, .split 1, .ext .det 4 1 3 1 2 3 6785 6785 17036,
     .ext .det 4 2 3 1 2 3 6795 6795 15800, .ext .corr 4 1 10 2 2 3 0 13550 16430, .split 5,
     .split 4, .clamp, .int .det 4 1 10 1 2 2 6775 6775 17340, .split 0, .split 1,
     .ext .det 4 1 10 1 2 2 6778 6778 17159, .ext .det 4 2 10 1 2 2 6781 6781 15876,
     .ext .det 4 1 10 1 2 2 6778 6778 18593, .split 0, .split 1,
     .ext .corr 4 1 10 1 2 2 0 13556 17319, .ext .corr 4 2 10 1 2 2 0 13562 16048,
     .ext .unit 4 1 10 1 2 2 0 13556 18778, .ext .unit 4 1 10 2 2 2 0 13623 17109]
    (by decide +kernel)

private def leafBox_13 : BoxI :=
  ⟨97140000, 97855000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1886375), 1699048⟩

private theorem leafCert_13 : Certified leafBox_13 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 3 3 3 1 3 3 13432 0 12039, .split 5, .split 4, .clamp,
     .ext .corr 3 3 3 2 3 3 13499 0 11973, .splitAt 5 (-763656), .split 1,
     .ext .corr 3 2 3 1 2 3 12745 0 12407, .ext .unit 3 3 3 1 2 3 13276 0 11135,
     .ext .corr 3 3 3 1 2 3 13276 0 11788, .split 4, .clamp, .split 1,
     .ext .det 3 2 3 2 2 2 12656 0 12563, .ext .det 3 3 3 2 2 2 13186 0 11354, .split 5,
     .ext .det 3 3 3 1 2 3 13276 0 11788, .split 3, .ext .det 3 3 3 1 2 3 13276 0 11581,
     .int .det 3 3 10 1 2 2 13262 0 12160, .splitAt 5 800008, .split 4, .clamp, .split 5, .split 3,
     .int .det 3 3 3 2 2 2 6593 6593 11922, .clamp, .int .det 3 3 3 2 2 2 6593 6593 12000,
     .ext .corr 3 3 3 2 2 2 0 13186 11973, .split 2, .split 5, .split 3, .split 5,
     .ext .det 3 3 3 1 2 3 6638 6638 11595, .ext .det 3 3 3 1 2 3 0 13276 11595, .split 4, .clamp,
     .int .det 3 3 3 1 2 2 6560 6560 12086, .split 5, .int .det 3 3 10 1 2 2 6631 6631 11987,
     .int .det 3 3 10 1 2 2 0 13262 11987, .split 3, .split 1, .ext .corr 3 2 3 1 1 2 0 12522 12201,
     .ext .corr 3 3 3 1 1 2 0 13052 10956, .split 4, .clamp, .int .corr 3 3 10 1 2 2 0 13262 12086,
     .split 5, .ext .corr 3 3 10 1 2 2 0 13262 11987, .ext .corr 3 3 10 1 2 2 0 13262 11987,
     .split 1, .split 2, .split 0, .split 1, .split 5, .ext .det 3 0 10 1 2 3 0 0 12251, .split 3,
     .ext .corr 3 0 10 2 2 3 0 12992 12044, .ext .corr 3 0 10 1 2 2 0 12769 12622,
     .ext .corr 3 2 10 1 2 3 0 0 11668, .ext .corr 3 2 10 1 2 3 0 0 12898,
     .ext .corr 3 2 10 2 2 3 0 0 12398, .ext .unit 3 3 10 2 2 3 0 0 11127,
     .ext .unit 3 3 10 2 2 2 0 13329 12039]
    (by decide +kernel)

private def leafBox_14 : BoxI :=
  ⟨97855000, 98570000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1886375), 1699048⟩

private theorem leafCert_14 : Certified leafBox_14 :=
  .of_steps []
    [.split 2, .split 1, .split 0, .split 2, .split 4, .split 1, .clamp, .split 0, .clamp,
     .ext .corr 4 0 2 2 2 2 6549 6549 14190, .split 2, .clamp, .ext .corr 4 0 2 1 2 2 0 0 14859,
     .clamp, .ext .corr 4 0 3 2 2 2 0 0 14860, .split 2, .clamp, .split 0, .clamp,
     .ext .corr 4 2 2 1 2 2 0 0 13554, .ext .unit 4 2 2 1 2 2 0 0 14194,
     .ext .unit 4 2 3 2 2 2 0 0 13864, .split 3, .split 5, .splitAt 5 (-733456),
     .ext .unit 4 2 3 1 2 3 13852 0 13796, .ext .det 4 2 3 1 2 3 13590 0 13796, .splitAt 5 653730,
     .split 1, .ext .det 4 0 3 1 1 2 6833 6833 14125, .ext .det 4 2 3 1 1 2 0 0 13458,
     .ext .unit 4 2 3 1 1 2 0 13628 13796, .clamp, .split 5, .ext .det 4 2 3 1 2 2 6848 6848 14640,
     .ext .unit 4 2 10 1 2 2 0 13837 14640, .split 3, .ext .unit 4 2 3 1 2 3 0 0 14041, .clamp,
     .ext .unit 4 2 10 1 2 2 0 0 14661, .split 3, .ext .unit 4 2 3 1 2 2 0 0 15550, .clamp,
     .ext .unit 4 2 10 1 2 2 0 0 16461, .ext .unit 4 3 3 1 2 2 0 0 13610,
     .ext .unit 4 3 4 2 3 3 0 0 14393]
    (by decide +kernel)

private def leafBox_15 : BoxI :=
  ⟨98570000, 100000000, 94280000, 97140000, 82498250, 84998500,
   0, 2500250, 0, 2500250, (-1929323), 1735936⟩

private theorem leafCert_15 : Certified leafBox_15 :=
  .of_steps []
    [.split 1, .split 0, .split 2, .split 0, .split 1, .ext .unit 4 1 3 1 2 2 6639 6639 21476,
     .ext .unit 4 2 3 1 2 2 6639 6639 19951, .ext .unit 5 1 3 1 2 2 6639 6639 25014,
     .ext .unit 5 1 4 2 3 3 0 0 22657, .ext .unit 5 1 3 1 2 2 0 0 44897,
     .ext .unit 5 3 3 1 2 2 0 0 23976]
    (by decide +kernel)

private def leafBox_16 : BoxI :=
  ⟨97140000, 97855000, 94280000, 95710000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-2010273), (-191196)⟩

private theorem leafCert_16 : Certified leafBox_16 :=
  .of_steps []
    [.split 5, .ext .unit 3 1 4 1 2 10 12748 0 12880, .split 4, .split 5, .split 5,
     .ext .corr 3 1 10 1 2 10 12748 0 13392, .ext .corr 3 1 10 1 2 3 13875 0 13392, .split 3,
     .split 1, .ext .det 3 1 10 1 2 10 14160 0 13684, .ext .det 3 2 10 1 2 10 13030 0 12594,
     .split 2, .clamp, .empty, .split 0, .ext .det 3 1 10 1 2 3 12606 0 13286,
     .ext .det 3 1 10 1 2 3 12606 0 14404, .split 2, .clamp, .empty, .split 3, .split 5,
     .ext .unit 3 1 10 1 1 10 12681 0 11929, .split 1, .ext .det 3 1 10 1 1 10 12681 0 12508,
     .ext .det 3 2 10 1 1 10 12963 0 11319, .clamp, .empty]
    (by decide +kernel)

private def leafBox_17 : BoxI :=
  ⟨97140000, 97855000, 94280000, 95710000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-191196), 1627880⟩

private theorem leafCert_17 : Certified leafBox_17 :=
  .of_steps []
    [.split 5, .split 4, .split 2, .split 1, .clamp, .split 3, .clamp,
     .ext .det 3 1 10 1 1 3 6870 6870 13722, .clamp, .ext .det 3 1 10 1 2 3 0 13875 14404, .split 3,
     .split 5, .int .det 3 2 10 1 1 3 6870 6870 12635, .ext .corr 3 2 10 1 1 3 0 13741 12635,
     .clamp, .split 3, .split 5, .split 0, .ext .det 3 2 10 1 1 3 0 13741 12555,
     .ext .det 3 2 10 1 1 3 6410 6410 13565, .ext .corr 3 2 10 1 1 3 0 12820 13031, .clamp,
     .ext .corr 3 2 10 1 1 2 0 12664 13532, .split 3, .split 5, .split 4, .split 1,
     .ext .det 3 1 10 1 2 3 6937 6937 13855, .ext .det 3 2 10 1 2 3 6444 6444 12777,
     .int .det 3 1 10 1 1 10 6341 6341 12858, .split 5, .ext .det 3 1 10 1 1 3 0 12539 13106,
     .ext .corr 3 1 10 1 1 3 0 12539 13106, .split 5, .split 1, .split 3, .split 0,
     .int .det 3 1 10 1 2 3 6937 6937 13595, .ext .det 3 1 10 1 2 3 6303 6303 14697, .split 4,
     .split 2, .ext .det 3 1 10 1 2 3 6937 6937 14941, .int .det 3 1 5 1 2 3 6420 6420 14957,
     .clamp, .ext .det 3 1 5 1 2 3 0 14344 14460, .split 3, .split 0,
     .int .det 3 2 10 1 2 3 6444 6444 12499, .ext .det 3 2 10 1 2 3 6444 6444 13512, .split 4,
     .split 2, .clamp, .ext .det 3 2 10 1 2 3 6444 6444 13767, .int .det 3 2 5 1 2 3 0 0 13774,
     .clamp, .int .det 3 2 5 1 2 3 0 13122 13245, .split 1, .split 5, .split 0,
     .ext .det 3 1 5 1 2 3 0 14344 13834, .ext .corr 3 1 5 1 2 3 0 12841 14999,
     .ext .corr 3 1 5 1 2 3 0 14344 14382, .split 5, .split 0, .ext .corr 3 2 5 1 2 3 0 13122 12716,
     .ext .corr 3 2 5 1 2 3 0 13122 13785, .split 0, .ext .corr 3 2 5 1 2 3 0 13122 12716,
     .ext .corr 3 2 5 1 2 3 0 13122 13785, .split 2, .split 3, .split 1, .clamp,
     .ext .det 3 1 10 1 1 10 6341 6341 12688, .splitAt 5 359094,
     .ext .det 3 2 10 1 1 10 7013 7013 11515, .ext .corr 3 2 10 1 1 3 0 12820 11515, .clamp, .empty,
     .split 3, .split 5, .split 1, .ext .det 3 1 5 1 1 10 6458 6458 12508,
     .ext .det 3 2 5 1 1 10 6599 6599 11319, .split 5, .ext .corr 3 1 5 1 1 4 0 12916 11929,
     .ext .corr 3 1 5 1 1 10 0 12916 11929, .clamp, .split 2, .clamp,
     .ext .unit 3 1 5 1 1 3 0 12774 12609, .split 4, .split 3, .split 5, .split 1,
     .ext .det 3 1 5 1 2 10 6491 6491 13248, .ext .det 3 2 5 1 2 10 0 13264 12038,
     .ext .corr 3 1 5 1 2 10 0 12983 12657, .clamp, .ext .unit 3 1 5 1 2 3 0 12841 13208, .clamp,
     .ext .unit 3 1 13 1 1 10 0 13314 12119, .split 4, .split 3,
     .ext .unit 3 1 10 1 1 3 0 13741 13150, .ext .unit 3 1 5 1 1 2 0 13897 13827,
     .ext .unit 3 1 5 1 1 3 0 14210 12248]
    (by decide +kernel)

private def leafBox_18 : BoxI :=
  ⟨97855000, 98570000, 94280000, 95710000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-2020193), 1637457⟩

private theorem leafCert_18 : Certified leafBox_18 :=
  .of_steps []
    [.split 5, .split 5, .ext .unit 4 1 4 1 2 10 13855 0 15415, .split 4, .split 5,
     .ext .unit 4 1 10 1 2 3 13713 0 16017, .split 5, .ext .corr 4 1 10 1 2 3 13713 0 16017,
     .ext .det 4 1 10 1 2 3 13713 0 16017, .split 3, .split 5,
     .ext .unit 4 1 10 1 1 10 13788 0 14300, .ext .corr 4 1 10 1 1 10 13788 0 14300, .clamp, .empty,
     .split 5, .split 4, .split 3, .split 5, .ext .det 4 1 10 1 1 3 6775 6775 15613, .split 1,
     .ext .corr 4 1 10 1 1 3 0 13646 16246, .ext .corr 4 2 10 1 1 3 0 13741 14953, .split 5,
     .split 0, .split 1, .ext .det 4 1 10 1 2 3 6856 6856 16513, .split 2,
     .ext .det 4 2 10 1 2 3 6997 6997 15193, .ext .det 4 2 5 1 2 3 0 0 15176,
     .ext .corr 4 1 10 1 2 3 6775 6775 17848, .split 0, .split 5,
     .ext .corr 4 1 10 1 2 3 0 13713 15862, .ext .unit 4 1 5 1 2 3 0 13947 15862,
     .ext .unit 4 1 10 1 2 3 0 13713 17848, .split 3, .split 5,
     .ext .det 4 1 10 1 1 10 6775 6775 14300, .split 1, .ext .corr 4 1 10 1 1 10 0 13788 14982,
     .ext .unit 4 2 10 1 1 10 0 14069 13584, .split 2, .clamp, .empty, .split 2, .clamp,
     .ext .unit 4 1 5 1 1 3 0 13880 15324, .split 2, .clamp, .ext .unit 4 1 5 1 1 3 0 13880 15269,
     .ext .unit 4 1 5 1 2 10 0 0 15230, .ext .unit 4 1 5 1 1 3 0 13880 15415]
    (by decide +kernel)

private def leafBox_19 : BoxI :=
  ⟨97140000, 97855000, 95710000, 97140000, 82498250, 83748374,
   0, 2500250, 2500250, 5000500, (-1989330), 1617594⟩

private theorem leafCert_19 : Certified leafBox_19 :=
  .of_steps []
    [.splitAt 4 3750374, .split 3, .split 1, .splitAt 5 71540, .splitAt 5 (-589292),
     .ext .unit 3 2 3 1 2 3 12745 0 11445, .split 5, .ext .det 3 2 3 1 1 3 12678 0 11445,
     .ext .det 3 2 10 1 1 3 6410 6410 11445, .splitAt 5 732312, .split 5,
     .ext .det 3 2 10 1 1 3 0 12820 11445, .ext .corr 3 2 10 1 1 3 0 12820 11445,
     .ext .unit 3 2 10 1 1 3 0 12820 11445, .split 2, .clamp, .split 5, .split 5, .split 0,
     .ext .det 3 3 3 1 1 3 13209 0 9788, .ext .det 3 3 3 1 1 3 0 0 10531,
     .ext .det 3 3 10 1 1 3 6481 6481 10140, .split 4, .split 5,
     .ext .corr 3 3 10 1 1 3 0 13351 10391, .ext .unit 3 3 10 1 1 2 0 13195 10391,
     .ext .unit 3 3 10 1 1 3 0 13351 9854, .split 1, .split 0, .split 2, .clamp, .split 5,
     .ext .corr 3 3 10 1 1 3 0 0 10090, .split 5, .ext .corr 3 3 10 1 1 3 0 0 10090,
     .ext .unit 3 3 10 1 1 3 0 13351 10090, .ext .unit 3 3 10 1 1 3 0 0 10066,
     .ext .unit 3 3 10 1 1 3 0 0 10843, .ext .unit 3 3 10 1 1 3 0 0 9730, .clamp, .split 2, .clamp,
     .ext .unit 3 3 10 1 1 2 0 13195 11332, .split 4, .split 5, .split 3, .split 5,
     .int .det 3 3 10 1 2 3 0 13418 11370, .ext .corr 3 3 10 1 2 3 0 13418 11370, .clamp,
     .ext .corr 3 3 10 1 2 2 0 13262 11807, .ext .unit 3 3 10 1 1 2 0 13195 11564, .clamp,
     .ext .unit 3 3 5 1 1 2 0 13429 11012, .split 3, .split 2, .clamp,
     .ext .unit 3 3 10 1 1 3 0 13351 9537, .split 1, .split 3, .split 3, .clamp,
     .ext .det 3 2 10 1 1 10 6481 6481 10102, .clamp, .ext .corr 3 2 10 1 1 10 0 12963 10131,
     .clamp, .ext .unit 3 2 5 1 1 3 0 13055 10230, .ext .unit 3 3 10 1 1 3 0 0 8646, .clamp, .empty]
    (by decide +kernel)

private def leafBox_20 : BoxI :=
  ⟨97140000, 97855000, 95710000, 97140000, 83748374, 84998500,
   0, 2500250, 2500250, 5000500, (-1989330), 1617594⟩

private theorem leafCert_20 : Certified leafBox_20 :=
  .of_steps []
    [.split 1, .split 2, .split 4, .split 0, .split 1, .split 3, .split 5, .splitAt 5 (-761114),
     .ext .unit 3 0 10 1 2 10 13068 0 11281, .split 3, .ext .det 3 0 10 1 2 10 0 0 11234,
     .ext .det 3 0 10 1 2 10 0 0 11361, .split 5, .split 5, .ext .det 3 0 10 1 1 3 0 0 11281,
     .ext .corr 3 0 10 1 1 3 0 12858 11281, .ext .unit 3 0 10 1 1 3 0 12858 11281, .clamp, .split 5,
     .split 3, .ext .det 3 0 10 1 2 3 0 0 11628, .ext .det 3 0 5 1 2 3 0 0 12067, .split 5,
     .split 5, .ext .corr 3 0 5 1 2 3 0 13160 11823, .ext .corr 3 0 5 1 2 3 0 13160 11823,
     .ext .unit 3 0 5 1 2 3 0 13160 11823, .split 3, .ext .unit 3 2 4 1 2 10 0 0 10673, .clamp,
     .split 5, .ext .det 3 2 10 1 2 3 0 0 11182, .ext .unit 3 2 5 1 2 3 0 0 11182,
     .ext .unit 3 2 10 1 2 3 0 0 12049, .clamp, .split 3, .split 5,
     .ext .corr 3 2 10 1 1 10 0 0 10048, .split 0, .ext .unit 3 2 5 1 1 10 0 14495 9694,
     .ext .unit 3 2 5 1 1 10 0 0 10442, .clamp, .ext .unit 3 2 5 1 1 3 0 13055 10565, .split 3,
     .ext .unit 3 2 10 1 2 10 0 0 10707, .ext .unit 3 2 5 1 2 3 0 0 11283,
     .ext .unit 3 3 10 1 2 4 0 0 9501]
    (by decide +kernel)

private def leafBox_21 : BoxI :=
  ⟨97855000, 98570000, 95710000, 97140000, 82498250, 84998500,
   0, 2500250, 2500250, 5000500, (-1996232), 1624156⟩

private theorem leafCert_21 : Certified leafBox_21 :=
  .of_steps []
    [.split 2, .clamp, .split 1, .split 0, .split 4, .split 2, .clamp, .split 5, .split 3,
     .ext .det 4 2 3 1 1 3 6892 6892 12967, .clamp, .empty, .ext .unit 4 2 10 1 1 2 0 13770 13248,
     .ext .unit 4 2 10 1 1 3 0 0 13211, .split 2, .clamp, .ext .unit 4 2 5 1 1 3 0 14161 11865,
     .ext .unit 4 2 5 1 1 3 0 0 11764, .ext .unit 4 2 10 1 1 3 0 0 14037,
     .ext .unit 4 3 10 1 1 3 0 0 11561, .ext .unit 4 3 10 1 2 4 0 0 12284]
    (by decide +kernel)

private def leafBox_22 : BoxI :=
  ⟨97140000, 98570000, 94280000, 97140000, 82498250, 84998500,
   2500250, 5000500, 2500250, 5000500, (-2411832), 1639960⟩

private theorem leafCert_22 : Certified leafBox_22 :=
  .of_steps []
    [.clamp, .split 4, .split 2, .clamp, .empty, .splitAt 3 3125312, .split 5, .split 4, .split 2,
     .clamp, .ext .unit 4 2 5 1 2 2 0 14031 15464, .split 1, .split 3, .split 0, .split 5, .split 1,
     .int .det 3 1 5 1 3 3 6499 6499 15653, .int .det 3 2 5 1 3 3 5950 5950 14403,
     .ext .corr 3 1 5 1 2 3 0 12841 15040, .split 2, .clamp, .ext .unit 4 1 5 1 2 3 0 13947 18883,
     .ext .unit 4 1 5 1 3 3 0 0 18946, .clamp, .ext .unit 4 1 5 1 2 2 0 13791 17301,
     .ext .unit 4 3 5 1 3 3 0 0 13920, .clamp, .ext .unit 4 2 5 1 2 3 0 14228 14860,
     .ext .unit 4 2 5 1 2 2 0 14031 15200, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_23 : BoxI :=
  ⟨98570000, 100000000, 94280000, 97140000, 82498250, 84998500,
   0, 5000500, 2500250, 5000500, (-2437788), 1664060⟩

private theorem leafCert_23 : Certified leafBox_23 :=
  .of_steps []
    [.split 0, .split 3, .split 1, .split 2, .clamp, .split 0, .split 3,
     .ext .unit 4 1 10 1 1 3 6823 6823 18124, .clamp, .ext .unit 4 1 5 1 1 3 0 13550 20047,
     .ext .unit 5 1 10 1 1 3 6870 6870 22678, .ext .unit 5 1 10 1 2 4 0 0 20348, .clamp,
     .ext .unit 5 3 10 1 1 3 0 0 16371, .clamp, .split 2, .clamp, .empty,
     .ext .unit 5 2 13 1 2 2 0 0 23134, .ext .unit 5 2 5 1 2 3 0 0 27282]
    (by decide +kernel)

private def leafBox_24 : BoxI :=
  ⟨97140000, 98570000, 97140000, 98570000, 79998000, 82498250,
   0, 2500250, 0, 5000500, (-1574943), 1271876⟩

private theorem leafCert_24 : Certified leafBox_24 :=
  .of_steps []
    [.split 4, .split 0, .split 1, .split 3, .split 2, .clamp, .split 0, .clamp,
     .ext .det 3 3 2 1 1 1 6414 6414 9518, .split 1, .clamp, .ext .det 3 3 2 1 1 1 6414 6414 10604,
     .split 4, .clamp, .ext .corr 3 3 2 1 1 1 6414 6414 10000, .clamp,
     .ext .corr 3 3 2 1 1 1 6414 6414 9580, .split 4, .split 5, .splitAt 5 (-653172),
     .ext .unit 3 3 2 1 2 2 12963 0 10000, .split 0, .ext .det 3 3 2 1 2 2 6481 6481 9658,
     .ext .det 3 3 2 1 2 2 6481 6481 10382, .split 5, .split 0,
     .ext .det 3 3 2 1 2 2 6481 6481 9658, .ext .det 3 3 2 1 2 2 6481 6481 10382,
     .ext .unit 3 3 2 2 1 1 0 12896 10000, .split 5, .splitAt 5 (-629694),
     .ext .unit 3 3 2 1 2 2 12963 0 9583, .split 1, .ext .det 3 3 2 1 1 2 6448 6448 9951,
     .ext .corr 3 3 2 1 1 2 6448 6448 9199, .split 5, .split 5,
     .ext .det 3 3 3 1 1 2 6526 6526 9583, .ext .corr 3 3 3 1 1 2 0 13052 9583,
     .ext .unit 3 3 3 1 1 2 0 13052 9583, .split 2, .clamp, .empty, .splitAt 5 588758,
     .splitAt 4 1875186, .clamp, .int .corr 3 3 3 1 2 2 0 13119 10000, .clamp, .empty,
     .ext .unit 3 3 3 1 1 1 0 12985 10000, .split 1, .split 3, .split 4,
     .ext .unit 3 4 2 1 1 1 6348 6348 8852, .split 2, .ext .unit 3 4 2 1 1 1 6968 6968 8411,
     .ext .unit 3 4 3 1 1 2 0 0 8380, .clamp, .ext .unit 3 4 3 1 1 1 0 13009 8746,
     .ext .unit 3 4 2 1 1 1 6348 6348 7927, .split 1, .split 0, .split 3, .split 2, .split 4,
     .ext .unit 4 3 2 1 1 1 6968 6968 11296, .ext .unit 4 3 2 1 1 1 6968 6968 10859,
     .ext .unit 4 3 2 1 1 2 0 0 11124, .clamp, .ext .unit 4 3 3 1 1 1 0 13009 11434,
     .ext .unit 4 3 2 1 1 1 6348 6348 12616, .ext .unit 4 4 2 1 1 1 6348 6348 10000, .split 2,
     .clamp, .empty, .split 4, .split 3, .split 1, .split 0, .split 3, .clamp, .split 1,
     .int .corr 3 3 3 1 1 3 6481 6481 9056, .ext .corr 3 3 3 1 1 3 6604 6604 8233, .clamp,
     .ext .unit 3 3 10 1 1 2 0 13195 8744, .ext .unit 4 3 3 1 1 2 0 0 10320,
     .ext .unit 4 4 3 1 1 2 0 0 7407, .clamp, .empty, .clamp, .empty]
    (by decide +kernel)

private def leafBox_25 : BoxI :=
  ⟨97140000, 98570000, 98570000, 100000000, 79998000, 82498250,
   0, 2500250, 0, 5000500, (-1574943), 1271876⟩

private theorem leafCert_25 : Certified leafBox_25 :=
  .of_steps []
    [.split 1, .split 4, .ext .unit 4 5 2 1 1 1 6348 6348 6903, .clamp, .split 2, .clamp, .empty,
     .ext .unit 4 5 10 1 1 2 0 0 2969, .ext .unit 4 5 3 1 1 2 0 0 5000]
    (by decide +kernel)

private def leafBox_26 : BoxI :=
  ⟨98570000, 100000000, 97140000, 100000000, 79998000, 82498250,
   0, 2500250, 0, 5000500, (-1576349), 1272583⟩

private theorem leafCert_26 : Certified leafBox_26 :=
  .of_steps []
    [.split 1, .split 2, .split 4, .split 0, .ext .unit 5 4 2 1 1 1 6348 6348 14476,
     .ext .unit 5 4 2 1 1 1 0 0 27833, .clamp, .empty, .ext .unit 5 4 3 1 1 2 0 0 16865,
     .ext .unit 5 5 3 1 1 2 0 0 7403]
    (by decide +kernel)

private def leafBox_27 : BoxI :=
  ⟨97140000, 100000000, 97140000, 100000000, 79998000, 82498250,
   2500250, 5000500, 0, 5000500, (-1886575), 1273547⟩

private theorem leafCert_27 : Certified leafBox_27 :=
  .of_steps []
    [.clamp, .empty]
    (by decide +kernel)

private def leafBox_28 : BoxI :=
  ⟨97140000, 100000000, 97140000, 100000000, 82498250, 84998500,
   0, 5000500, 0, 5000500, (-2283129), 1430000⟩

private theorem leafCert_28 : Certified leafBox_28 :=
  .of_steps []
    [.split 0, .split 1, .split 2, .split 3, .split 1, .split 0, .clamp, .split 4,
     .ext .unit 3 3 3 1 2 2 0 0 10000, .ext .unit 3 3 10 1 1 3 0 0 7981,
     .ext .unit 4 3 3 1 2 3 0 0 11110, .ext .unit 4 4 3 1 2 3 0 0 8167, .clamp, .empty,
     .ext .unit 4 4 4 1 3 3 0 0 10000, .ext .unit 4 5 4 1 3 3 0 0 4024,
     .ext .unit 5 4 4 1 3 3 0 0 18810]
    (by decide +kernel)

private def leafBox_29 : BoxI :=
  ⟨94280000, 94995000, 94280000, 95710000, 84998500, 86248624,
   0, 2500250, 0, 2500250, (-916215), 870400⟩

private theorem leafCert_29 : Certified leafBox_29 :=
  .of_steps []
    [.clamp, .split 1, .schur false, .split 2, .schur false, .split 0, .schur false, .split 1,
     .schur false, .split 2, .schur false, .split 0, .clamp, .empty, .clamp, .split 1, .schur false,
     .split 2, .clamp, .empty, .split 1, .clamp, .empty, .split 4, .clamp, .split 3,
     .int .det 1 2 10 3 3 3 6228 6228 9194, .clamp, .int .det 1 2 10 3 3 3 6228 6228 9211, .split 0,
     .clamp, .schur true, .clamp, .split 3, .split 4, .clamp,
     .int .det 1 2 10 2 3 10 7303 7303 9052, .int .det 1 2 10 2 3 4 6221 6221 8810, .split 4,
     .clamp, .int .det 1 2 5 2 3 3 6267 6267 9228, .clamp, .split 3,
     .int .det 1 2 5 2 3 10 6338 6338 8981, .clamp, .int .det 1 2 5 2 3 3 6267 6267 9190]
    (by decide +kernel)

private def leafBox_30 : BoxI :=
  ⟨94995000, 95710000, 94280000, 94995000, 84998500, 86248624,
   0, 2500250, 0, 2500250, (-913584), 869613⟩

private theorem leafCert_30 : Certified leafBox_30 :=
  .of_steps []
    [.clamp, .split 2, .schur false, .split 1, .schur false, .split 0, .schur false, .split 2,
     .schur false, .split 1, .clamp, .empty, .clamp, .split 0, .schur false, .split 2, .clamp,
     .empty, .split 0, .clamp, .empty, .split 4, .clamp, .split 3,
     .int .det 2 1 10 3 3 3 6228 6228 10814, .clamp, .int .det 2 1 10 3 3 3 6228 6228 10857,
     .split 1, .clamp, .schur true, .clamp, .split 3, .split 4, .clamp,
     .int .det 2 1 10 2 3 10 7303 7303 10594, .int .det 2 1 10 2 3 4 6221 6221 10353, .split 4,
     .clamp, .int .det 2 1 5 2 3 3 6267 6267 10836, .clamp, .split 3,
     .int .det 2 1 5 2 3 10 6338 6338 10590, .clamp, .int .det 2 1 5 2 3 3 6267 6267 10882]
    (by decide +kernel)

private def leafBox_31 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 84998500, 85623562,
   0, 1250124, 0, 1250124, (-857045), 846084⟩

private theorem leafCert_31 : Certified leafBox_31 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .empty, .split 1, .clamp, .empty, .split 2, .clamp, .empty, .split 4,
     .split 4, .clamp, .int .det 2 2 3 3 3 3 7175 7175 10000, .clamp, .split 3,
     .int .det 2 2 3 3 3 3 7175 7175 9981, .clamp, .split 3, .int .det 2 2 3 3 3 3 7175 7175 9993,
     .clamp, .int .det 2 2 3 3 3 3 7175 7175 10000, .split 3, .split 0, .clamp,
     .int .det 2 2 10 3 3 3 7318 7318 9826, .split 1, .clamp,
     .int .det 2 2 10 3 3 3 7318 7318 10126, .clamp, .split 4, .clamp, .split 3,
     .int .det 2 2 3 3 3 3 6297 6297 9942, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9961,
     .int .det 2 2 10 2 3 3 7161 7161 9891, .split 4, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 10000, .clamp, .split 3,
     .int .det 2 2 10 2 3 3 7161 7161 9942, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10000]
    (by decide +kernel)

private def leafBox_32 : BoxI :=
  ⟨94995000, 95352500, 94995000, 95710000, 85623562, 86248624,
   0, 1250124, 0, 1250124, (-856969), 846051⟩

private theorem leafCert_32 : Certified leafBox_32 :=
  .of_steps []
    [.clamp, .split 4, .clamp, .split 1, .clamp, .int .det 2 2 3 3 3 3 7175 7175 10000, .split 2,
     .clamp, .int .det 2 2 3 3 3 3 7175 7175 9622, .split 1, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 9718, .split 2, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9525,
     .split 3, .int .det 2 2 10 3 3 3 6368 6368 9518, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9524,
     .split 1, .clamp, .split 3, .int .det 2 2 10 3 3 3 7318 7318 9926, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 10000, .split 3, .split 2, .split 0, .clamp, .empty, .clamp,
     .int .det 2 2 10 3 3 3 7318 7318 9636, .split 1, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 9641, .split 0, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 9360, .clamp, .split 4, .clamp, .split 2, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 9563, .int .det 2 2 10 3 3 10 6440 6440 9562, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 9503, .split 2, .split 3, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9592, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9614, .split 3,
     .clamp, .split 1, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9688, .split 2, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 9493, .split 4, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9520,
     .int .det 2 2 10 3 3 3 6368 6368 9460, .split 1, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9711,
     .split 0, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9425, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 9606]
    (by decide +kernel)

private def leafBox_33 : BoxI :=
  ⟨95352500, 95710000, 94995000, 95352500, 85623562, 86248624,
   0, 1250124, 0, 1250124, (-856844), 846018⟩

private theorem leafCert_33 : Certified leafBox_33 :=
  .of_steps []
    [.split 4, .clamp, .split 2, .clamp, .int .det 2 2 3 3 3 3 7175 7175 10393, .split 0, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10290, .split 2, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10499, .split 3, .int .det 2 2 10 3 3 3 6368 6368 10491,
     .clamp, .int .det 2 2 10 3 3 3 6368 6368 10500, .split 3, .split 2, .clamp, .split 0, .clamp,
     .empty, .int .det 2 2 10 3 3 3 7318 7317 10423, .split 0, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 10214, .clamp, .split 2, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 10421, .split 4, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 10447, .int .det 2 2 10 3 3 10 6440 6440 10388, .split 2,
     .split 3, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10371, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10402, .split 3, .clamp, .split 0, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10267, .split 2, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10477, .split 4, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10504, .int .det 2 2 10 3 3 3 6368 6368 10445, .split 0,
     .clamp, .int .det 2 2 10 2 3 3 6290 6290 10297, .split 1, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10610, .clamp, .int .det 2 2 10 2 3 3 6290 6290 10410]
    (by decide +kernel)

private def leafBox_34 : BoxI :=
  ⟨95352500, 95710000, 95352500, 95710000, 85623562, 86248624,
   0, 1250124, 0, 625062, (-853952), 843137⟩

private theorem leafCert_34 : Certified leafBox_34 :=
  .of_steps []
    [.split 2, .split 0, .clamp, .split 1, .clamp, .int .det 2 2 3 3 3 3 7175 7175 10000, .split 2,
     .clamp, .int .det 2 2 3 3 3 3 6297 6297 9802, .split 3, .int .det 2 2 3 3 3 3 6297 6297 9795,
     .clamp, .int .det 2 2 10 3 3 3 6368 6368 9801, .split 1, .clamp, .split 2, .clamp,
     .int .det 2 2 3 3 3 3 6297 6297 10202, .split 3, .int .det 2 2 3 3 3 3 6297 6297 10195, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10203, .clamp, .split 2, .split 4, .clamp,
     .int .det 2 2 3 3 3 3 6297 6297 10000, .clamp, .split 3, .int .det 2 2 3 3 3 3 6297 6297 9980,
     .clamp, .split 0, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9949,
     .int .det 2 2 10 3 3 3 6368 6368 10052, .split 0, .split 3, .clamp,
     .int .det 2 2 3 3 3 3 0 0 9942, .clamp, .int .det 2 2 10 3 3 3 0 0 9949,
     .ext .det 2 2 3 3 3 3 0 0 10052, .split 0, .clamp, .split 1, .clamp, .split 2, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10000, .split 3, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 9993, .clamp, .int .det 2 2 10 3 3 3 6368 6368 10000,
     .split 2, .clamp, .split 1, .clamp, .split 3, .clamp, .int .det 2 2 3 3 3 3 6297 6297 9844,
     .clamp, .int .det 2 2 10 3 3 3 6368 6368 9851, .ext .det 2 2 10 3 3 3 0 0 9751,
     .ext .det 2 2 10 3 3 3 0 0 9802, .split 1, .clamp, .split 2, .clamp, .split 0, .clamp,
     .split 3, .clamp, .int .det 2 2 3 3 3 3 6297 6297 10143, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10151, .ext .det 2 2 10 3 3 3 0 0 10255,
     .ext .det 2 2 10 3 3 3 0 0 10202, .clamp, .int .det 2 2 10 3 3 3 0 0 10000]
    (by decide +kernel)

private def leafBox_35 : BoxI :=
  ⟨95352500, 95710000, 95352500, 95710000, 85623562, 85936092,
   0, 1250124, 625062, 1250124, (-853952), 842895⟩

private theorem leafCert_35 : Certified leafBox_35 :=
  .of_steps []
    [.clamp, .split 3, .split 1, .clamp, .split 0, .clamp, .int .det 2 2 10 3 3 3 7318 7318 9923,
     .split 4, .clamp, .split 3, .int .det 2 2 10 3 3 3 6368 6368 10144, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10164, .split 3, .int .det 2 2 10 3 3 10 6440 6440 10085,
     .clamp, .int .det 2 2 10 3 3 3 6368 6368 10105, .split 0, .clamp, .split 4, .clamp, .split 3,
     .int .det 2 2 10 3 3 3 6368 6368 9743, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9762, .split 3,
     .int .det 2 2 10 3 3 10 6440 6440 9684, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9703, .clamp,
     .split 2, .clamp, .split 4, .clamp, .split 3, .int .det 2 2 10 3 3 3 6368 6368 9941, .clamp,
     .split 0, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9910,
     .int .det 2 2 10 3 3 3 6368 6368 10012, .clamp, .split 3,
     .int .det 2 2 10 3 3 10 6440 6440 9881, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9901,
     .split 1, .clamp, .split 4, .clamp, .int .det 2 2 10 3 3 3 0 0 9999,
     .int .det 2 2 10 3 3 10 0 0 9939, .ext .det 2 2 10 3 3 3 0 0 9868, .split 4, .split 0, .clamp,
     .split 1, .clamp, .int .det 2 2 10 3 3 3 6368 6368 10000,
     .int .det 2 2 10 3 3 3 6368 6368 9799, .split 1, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10205, .clamp, .split 2, .clamp,
     .int .det 2 2 10 3 3 3 6368 6368 10000, .split 0, .clamp, .int .det 2 2 10 3 3 3 0 0 9949,
     .ext .det 2 2 10 3 3 3 0 0 10052, .split 0, .clamp, .split 1, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9968, .split 3, .int .det 2 2 10 2 3 3 6290 6290 9740, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 9797, .split 1, .clamp, .split 3,
     .int .det 2 2 10 2 3 3 6290 6290 10145, .clamp, .int .det 2 2 10 2 3 3 6290 6290 10207, .clamp,
     .split 2, .clamp, .split 3, .int .det 2 2 10 2 3 3 6290 6290 9940, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10000, .split 0, .clamp, .int .det 2 2 10 2 3 3 0 0 9916,
     .ext .det 2 2 10 2 3 3 0 0 10019]
    (by decide +kernel)

private def leafBox_36 : BoxI :=
  ⟨95352500, 95710000, 95352500, 95710000, 85936092, 86248624,
   0, 1250124, 625062, 1250124, (-853952), 842895⟩

private theorem leafCert_36 : Certified leafBox_36 :=
  .of_steps []
    [.split 3, .split 1, .clamp, .split 0, .clamp, .split 2, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 9922, .split 4, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 9948, .int .det 2 2 10 3 3 10 6440 6440 9888, .split 2,
     .clamp, .split 0, .clamp, .split 4, .clamp, .int .det 2 2 10 3 3 3 6368 6368 10099,
     .int .det 2 2 10 3 3 10 6440 6440 10039, .int .det 2 2 10 3 3 10 0 0 10175,
     .ext .det 2 2 10 3 3 10 0 0 10122, .split 0, .clamp, .split 2, .clamp, .split 1, .clamp,
     .split 4, .clamp, .int .det 2 2 10 3 3 3 6368 6368 9800,
     .int .det 2 2 10 3 3 10 6440 6440 9740, .int .det 2 2 10 3 3 10 0 0 9671,
     .ext .det 2 2 10 3 3 10 0 0 9721, .clamp, .int .det 2 2 10 3 3 10 0 0 9919, .split 5, .split 5,
     .clamp, .ext .det 2 2 10 2 10 10 12865 0 10000, .split 5, .ext .det 2 2 10 2 3 3 12580 0 10000,
     .split 3, .int .det 2 2 10 3 3 3 6368 6368 9972, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10000, .clamp, .split 5, .split 5, .split 3,
     .int .det 2 2 10 3 3 3 6368 6368 9972, .int .det 2 2 10 2 3 3 6290 6290 10000,
     .ext .det 2 2 10 3 3 3 0 12737 10000, .ext .det 2 2 10 3 3 3 0 12737 10000]
    (by decide +kernel)

private def leafBox_37 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 84998500, 85623562,
   0, 1250124, 1250124, 2500250, (-875722), 857045⟩

private theorem leafCert_37 : Certified leafBox_37 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .empty, .split 1, .clamp, .empty, .split 2, .clamp, .empty, .clamp,
     .split 4, .clamp, .split 3, .split 4, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9815,
     .int .det 2 2 10 2 2 10 7147 7147 9718, .clamp, .split 4, .clamp, .split 0, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9791, .int .det 2 2 10 2 3 3 7161 7161 9993,
     .int .det 2 2 10 2 3 3 7161 7161 9793, .split 4, .clamp, .split 3,
     .int .det 2 2 10 2 2 10 6283 6283 9600, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9674,
     .int .det 2 2 10 2 2 10 7147 7147 9488]
    (by decide +kernel)

private def leafBox_38 : BoxI :=
  ⟨94995000, 95352500, 94995000, 95710000, 85623562, 86248624,
   0, 1250124, 1250124, 2500250, (-875578), 856971⟩

private theorem leafCert_38 : Certified leafBox_38 :=
  .of_steps []
    [.clamp, .split 4, .clamp, .split 1, .clamp, .split 3, .int .det 2 2 10 2 3 10 7303 7303 9775,
     .clamp, .int .det 2 2 10 2 3 3 7161 7161 9849, .split 3, .split 2, .clamp,
     .int .det 2 2 10 2 3 10 7303 7303 9393, .split 4, .split 0, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 9347, .clamp, .int .det 2 2 10 3 3 10 6440 6440 9523,
     .int .det 2 2 10 2 3 10 6361 6361 9334, .clamp, .split 2, .split 0, .clamp, .empty, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9552, .split 4, .clamp, .split 1, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 9603, .split 3, .int .det 2 2 10 2 3 10 6361 6361 9381,
     .split 0, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9346, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 9525, .split 3, .int .det 2 2 10 2 3 10 6361 6361 9380,
     .split 0, .clamp, .int .det 2 2 10 2 3 10 6361 6361 9345, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9525, .clamp, .split 1, .clamp,
     .int .det 2 2 10 2 3 10 7303 7303 9572, .split 3, .split 4, .clamp,
     .int .det 2 2 10 2 2 10 7147 7147 9219, .int .det 2 2 10 2 2 10 6283 6283 9078, .clamp,
     .split 2, .clamp, .int .det 2 2 10 2 3 10 7303 7303 9225, .split 4, .clamp, .split 1, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9384, .int .det 2 2 10 2 3 10 6361 6361 9182,
     .int .det 2 2 5 2 3 10 6479 6479 9140]
    (by decide +kernel)

private def leafBox_39 : BoxI :=
  ⟨95352500, 95710000, 94995000, 95352500, 85623562, 86248624,
   0, 1250124, 1250124, 2500250, (-875298), 856844⟩

private theorem leafCert_39 : Certified leafBox_39 :=
  .of_steps []
    [.clamp, .split 4, .clamp, .split 3, .split 2, .clamp, .int .det 2 2 10 2 3 10 7303 7303 10164,
     .split 4, .split 0, .clamp, .int .det 2 2 10 3 3 10 6440 6440 10104, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 10310, .int .det 2 2 10 2 3 10 6361 6361 10107, .clamp,
     .split 2, .clamp, .split 0, .clamp, .empty, .int .det 2 2 10 2 3 3 7161 7161 10351, .split 4,
     .clamp, .split 0, .clamp, .int .det 2 2 10 2 3 3 6290 6290 10185, .split 3,
     .int .det 2 2 10 2 3 10 6361 6361 10366, .split 1, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10530, .clamp, .int .det 2 2 10 2 3 3 6290 6290 10330,
     .split 3, .int .det 2 2 10 2 3 10 6361 6361 10160, .clamp, .split 0, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 10119, .int .det 2 2 10 2 3 10 6361 6361 10330, .clamp,
     .split 3, .split 4, .split 5, .clamp, .int .det 2 2 10 2 3 10 6361 6361 9992, .clamp,
     .int .det 2 2 10 2 2 10 7147 7147 9992, .int .det 2 2 10 2 2 10 6283 6283 9852, .clamp,
     .split 2, .clamp, .int .det 2 2 10 2 3 10 7303 7303 10009, .split 4, .clamp, .split 3,
     .int .det 2 2 10 2 3 10 6361 6361 10040, .clamp, .int .det 2 2 10 2 3 10 6361 6361 10102,
     .int .det 2 2 5 2 3 10 6479 6479 9925]
    (by decide +kernel)

private def leafBox_40 : BoxI :=
  ⟨95352500, 95710000, 95352500, 95710000, 85623562, 85936092,
   0, 1250124, 1250124, 1875186, (-862247), 847501⟩

private theorem leafCert_40 : Certified leafBox_40 :=
  .of_steps []
    [.clamp, .split 3, .split 4, .split 1, .clamp, .int .det 2 2 10 3 3 10 6440 6440 9912, .split 0,
     .clamp, .int .det 2 2 10 2 3 10 6361 6361 9612, .clamp, .split 2, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9809, .int .det 2 2 10 3 3 10 0 0 9806, .split 1, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9813, .split 0, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9512, .clamp, .split 2, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9708, .int .det 2 2 10 2 3 10 0 0 9704, .split 0, .clamp,
     .split 1, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9843, .clamp, .split 4, .clamp, .split 3,
     .int .det 2 2 10 2 3 3 6290 6290 9661, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9717, .split 3,
     .int .det 2 2 10 2 3 10 6361 6361 9560, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9616,
     .split 1, .clamp, .split 4, .clamp, .split 3, .int .det 2 2 10 2 3 3 6290 6290 10066, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10127, .split 3, .int .det 2 2 10 2 3 10 6361 6361 9966,
     .clamp, .int .det 2 2 10 2 3 3 6290 6290 10026, .clamp, .split 2, .clamp, .split 4, .clamp,
     .split 3, .int .det 2 2 10 2 3 3 6290 6290 9860, .clamp, .int .det 2 2 10 2 3 3 6290 6290 9919,
     .int .det 2 2 10 2 3 3 6290 6290 9785, .split 1, .clamp, .split 3,
     .int .det 2 2 10 2 3 10 0 0 9862, .clamp, .int .det 2 2 10 2 3 3 0 0 9922,
     .ext .det 2 2 10 2 3 3 0 0 9784]
    (by decide +kernel)

private def leafBox_41 : BoxI :=
  ⟨95352500, 95710000, 95352500, 95710000, 85936092, 86248624,
   0, 1250124, 1250124, 1875186, (-862247), 847501⟩

private theorem leafCert_41 : Certified leafBox_41 :=
  .of_steps []
    [.split 3, .split 1, .clamp, .split 0, .clamp, .split 4, .clamp,
     .int .det 2 2 10 3 3 10 6440 6440 9809, .int .det 2 2 10 2 3 10 6361 6361 9709, .clamp,
     .split 2, .clamp, .split 4, .clamp, .int .det 2 2 10 3 3 10 6440 6440 10010,
     .int .det 2 2 10 2 3 10 6361 6361 9908, .int .det 2 2 10 3 3 10 0 0 9959, .split 0, .clamp,
     .split 2, .clamp, .split 4, .clamp, .int .det 2 2 10 3 3 10 6440 6440 9609,
     .int .det 2 2 10 2 3 10 6361 6361 9507, .int .det 2 2 10 3 3 10 0 0 9557, .clamp,
     .int .det 2 2 10 3 3 10 0 0 9754, .split 5, .split 5, .clamp,
     .ext .det 2 2 10 2 3 10 12723 0 9836, .split 4, .int .det 2 2 10 2 3 10 6361 6361 9885,
     .int .det 2 2 10 2 3 10 6361 6361 9782, .split 5, .split 5, .split 3,
     .int .det 2 2 10 2 3 10 6361 6361 9809, .int .det 2 2 10 2 3 3 6290 6290 9869,
     .ext .det 2 2 10 2 3 3 0 12580 9836, .clamp, .ext .det 2 2 10 3 3 3 0 12737 9836]
    (by decide +kernel)

private def leafBox_42 : BoxI :=
  ⟨95352500, 95710000, 95352500, 95710000, 85623562, 86248624,
   0, 1250124, 1875186, 2500250, (-872386), 853955⟩

private theorem leafCert_42 : Certified leafBox_42 :=
  .of_steps []
    [.split 2, .clamp, .split 3, .clamp, .split 1, .clamp, .int .det 2 2 10 2 2 10 7147 7147 9625,
     .split 4, .split 0, .clamp, .int .det 2 2 10 2 2 10 6283 6283 9391, .clamp,
     .int .det 2 2 10 2 2 10 6283 6283 9583, .int .det 2 2 10 2 2 10 6283 6283 9341, .clamp,
     .split 4, .split 1, .clamp, .int .det 2 2 10 2 3 10 6361 6361 9770, .split 0, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9464, .clamp, .split 2, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9662, .int .det 2 2 10 2 3 10 0 0 9658, .split 1, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9627, .split 3, .int .det 2 2 10 2 3 10 6361 6361 9389,
     .split 0, .clamp, .int .det 2 2 10 2 3 10 6361 6361 9349, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9544, .split 3, .split 1, .clamp, .split 0, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9517, .clamp, .split 2, .clamp,
     .int .det 2 2 10 2 3 10 6361 6361 9715, .ext .det 2 2 10 2 3 10 0 0 9709, .split 0, .clamp,
     .split 2, .clamp, .int .det 2 2 10 2 3 10 6361 6361 9313, .clamp,
     .int .det 2 2 10 2 3 10 0 0 9307, .clamp, .int .det 2 2 10 2 3 10 0 0 9501, .split 5, .split 5,
     .clamp, .ext .det 2 2 10 2 3 10 12723 0 9586, .int .det 2 2 10 2 3 10 6361 6361 9586, .split 5,
     .split 5, .int .det 2 2 5 2 3 10 6479 6479 9586, .ext .det 2 2 5 2 3 10 0 12957 9586, .clamp,
     .ext .det 2 2 5 2 3 10 0 12957 9586]
    (by decide +kernel)

private def leafBox_43 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 84998500, 85623562,
   1250124, 2500250, 1250124, 2500250, (-901894), 846596⟩

private theorem leafCert_43 : Certified leafBox_43 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .empty, .split 1, .clamp, .empty, .split 2, .clamp, .empty, .split 3,
     .clamp, .split 4, .split 3, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9953, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10000, .split 4, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9827, .int .det 2 2 5 1 3 3 6374 6374 9684, .split 3, .clamp,
     .int .det 2 2 5 1 3 3 6374 6374 9930, .clamp, .int .det 2 2 5 1 3 3 6374 6374 10000]
    (by decide +kernel)

private def leafBox_44 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 85623562, 86248624,
   1250124, 2500250, 1250124, 1875186, (-901651), 846565⟩

private theorem leafCert_44 : Certified leafBox_44 :=
  .of_steps []
    [.clamp, .split 0, .clamp, .split 1, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10000, .split 4,
     .split 4, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9609, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 9584, .split 0, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9459,
     .clamp, .split 1, .clamp, .int .det 2 2 10 2 3 3 7161 7161 9747, .split 2, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 9543, .split 3, .int .det 2 2 10 2 3 3 6290 6290 9497, .clamp,
     .int .det 2 2 5 2 3 3 6407 6407 9591, .split 1, .clamp, .split 4, .split 4, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 10407, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10386,
     .split 1, .clamp, .int .det 2 2 10 2 3 3 7161 7161 10461, .clamp, .split 0, .clamp,
     .int .det 2 2 10 2 3 3 7161 7161 10152, .split 2, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10368, .split 3, .int .det 2 2 10 2 3 3 6290 6290 10315,
     .clamp, .int .det 2 2 5 2 3 3 6407 6407 10427, .split 5, .split 5, .clamp,
     .ext .det 2 2 10 2 10 10 12865 0 10000, .split 4, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10000, .split 2, .int .det 2 2 10 2 3 3 6290 6290 9946,
     .int .det 2 2 10 2 3 3 6290 6290 9945, .clamp, .split 5, .split 5, .split 4, .clamp,
     .int .det 2 2 10 2 3 3 6290 6290 10000, .split 2, .int .det 2 2 10 2 3 3 6290 6290 9946,
     .int .det 2 2 5 2 3 3 6407 6407 9945, .ext .det 2 2 5 2 3 3 0 12815 10000,
     .ext .det 2 2 5 2 3 3 0 12815 10000]
    (by decide +kernel)

private def leafBox_45 : BoxI :=
  ⟨94995000, 95710000, 94995000, 95710000, 85623562, 86248624,
   1250124, 2500250, 1875186, 2500250, (-901651), 846565⟩

private theorem leafCert_45 : Certified leafBox_45 :=
  .of_steps []
    [.split 0, .split 3, .split 1, .clamp, .int .det 2 2 5 2 3 3 7396 7396 9765, .clamp, .split 2,
     .clamp, .int .det 2 2 5 2 3 3 7396 7396 9363, .split 4, .clamp, .split 3,
     .int .det 2 2 5 2 3 10 6479 6479 9383, .clamp, .int .det 2 2 5 2 3 3 6407 6407 9475, .split 3,
     .int .det 2 2 5 2 3 10 6479 6479 9238, .clamp, .int .det 2 2 5 2 3 10 6479 6479 9328, .split 1,
     .clamp, .int .det 2 2 5 1 3 3 7329 7329 10000, .split 3, .clamp, .split 4, .clamp, .split 2,
     .clamp, .int .det 2 2 5 2 3 3 6407 6407 9590, .int .det 2 2 5 2 3 3 6407 6407 9589,
     .int .det 2 2 5 1 3 3 7329 7329 9443, .clamp, .int .det 2 2 5 1 3 3 7329 7329 9577, .split 1,
     .clamp, .split 3, .split 2, .clamp, .int .det 2 2 5 2 3 3 7396 7396 10173, .split 4, .clamp,
     .split 3, .int .det 2 2 5 2 3 10 6479 6479 10186, .clamp,
     .int .det 2 2 5 2 3 3 6407 6407 10294, .split 3, .int .det 2 2 5 2 3 10 6479 6479 10041,
     .clamp, .int .det 2 2 5 2 3 10 6479 6479 10148, .split 3, .clamp, .split 4, .clamp, .split 2,
     .clamp, .int .det 2 2 5 2 3 3 6407 6407 10428, .int .det 2 2 5 2 3 3 6407 6407 10429,
     .int .det 2 2 5 1 3 3 7329 7329 10282, .clamp, .int .det 2 2 5 1 3 3 7329 7329 10442, .split 5,
     .split 5, .clamp, .ext .det 2 2 5 1 3 10 12890 0 9861, .split 5,
     .ext .det 2 2 5 1 3 10 12890 0 9861, .split 3, .int .det 2 2 5 2 3 10 6479 6479 9749,
     .int .det 2 2 5 1 3 3 6374 6374 10000, .clamp, .split 5, .split 5, .split 3, .split 4,
     .int .det 2 2 5 2 3 3 6407 6407 9820, .int .det 2 2 5 2 3 10 6479 6479 9671, .split 3,
     .int .det 2 2 5 2 3 3 6407 6407 9927, .int .det 2 2 5 1 3 3 6374 6374 10000,
     .int .det 2 2 5 2 3 3 0 12815 9861, .split 3, .ext .det 2 2 5 2 3 3 0 12815 9749, .clamp,
     .ext .det 2 2 5 2 3 3 0 14791 10000]
    (by decide +kernel)

private def leafBox_46 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 0, 2500250, (-2086847), (-1054992)⟩

private theorem leafCert_46 : Certified leafBox_46 :=
  .of_steps []
    [.split 5, .ext .unit 1 1 10 2 10 10 14891 0 10000, .split 5,
     .ext .corr 1 1 10 2 10 10 14891 0 10000, .ext .corr 1 1 10 2 10 10 14891 0 10000]
    (by decide +kernel)

private def leafBox_47 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 0, 2500250, (-1054992), (-539064)⟩

private theorem leafCert_47 : Certified leafBox_47 :=
  .of_steps []
    [.split 4, .clamp, .split 0, .ext .det 1 1 10 3 10 10 12459 0 9658,
     .ext .det 2 1 10 3 10 10 12740 0 10381, .split 5, .ext .det 1 1 10 2 10 10 14891 0 9797,
     .split 0, .ext .det 1 1 5 2 10 10 15360 0 9453, .split 1,
     .ext .det 2 1 5 2 10 10 12818 0 10565, .ext .det 2 2 5 2 10 10 13099 0 9785]
    (by decide +kernel)

private def leafBox_48 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 0, 1250124, (-539064), (-23138)⟩

private theorem leafCert_48 : Certified leafBox_48 :=
  .of_steps []
    [.clamp, .split 5, .int .det 1 1 10 3 10 10 12459 0 10000, .split 4, .clamp, .split 2, .split 0,
     .split 1, .schur true, .int .det 1 2 10 3 10 10 12740 0 9308,
     .int .det 2 1 10 3 10 10 12740 0 10378, .int .det 1 1 10 3 10 10 6229 6229 10000, .split 5,
     .int .det 1 1 10 3 10 10 12459 0 9951, .split 0, .split 1, .split 2, .schur true, .split 3,
     .int .det 1 1 10 3 10 10 6229 6229 9924, .int .det 1 1 10 3 10 10 6229 6229 10000, .split 2,
     .split 0, .int .det 1 2 10 3 3 10 14920 0 9104, .split 3, .int .det 1 2 10 3 3 10 12598 0 9390,
     .split 1, .int .det 1 2 10 3 10 10 7602 7602 9643, .int .det 1 2 10 3 10 10 12740 0 9272,
     .split 1, .int .det 1 2 10 3 10 10 12740 0 9433, .int .det 1 2 10 3 10 10 12740 0 9070,
     .split 2, .split 5, .int .det 2 1 10 3 3 10 12598 0 10331, .split 3,
     .int .det 2 1 4 3 3 10 12598 0 10300, .split 3, .int .det 2 1 10 3 3 10 12598 0 10355, .clamp,
     .int .det 2 1 10 3 10 10 6370 6370 10387, .split 3, .int .det 2 1 10 3 10 10 6370 6370 10296,
     .int .det 2 1 10 3 10 10 6370 6370 10385]
    (by decide +kernel)

private def leafBox_49 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 1250124, 1250124, 2500250, (-539064), (-23138)⟩

private theorem leafCert_49 : Certified leafBox_49 :=
  .of_steps []
    [.split 0, .split 1, .split 2, .schur true, .splitAt 5 (-253104), .clamp,
     .ext .det 1 1 5 3 3 10 12551 0 9689, .split 4, .split 3,
     .int .det 1 1 10 3 3 10 6158 6158 9769, .int .det 1 1 5 3 10 10 12693 0 9844, .split 4,
     .int .det 1 1 5 3 3 10 6276 6276 9628, .int .det 1 1 5 2 3 10 7538 7538 9488, .split 5,
     .ext .det 1 2 10 2 3 10 14607 0 8984, .split 4, .split 5, .int .det 1 2 10 3 3 10 12598 0 9095,
     .split 3, .split 4, .int .det 1 2 10 3 3 10 12598 0 9118, .int .det 1 2 10 3 3 10 12598 0 9018,
     .split 2, .split 4, .int .det 1 2 10 3 3 10 12598 0 9188, .int .det 1 2 10 2 3 10 12441 0 9090,
     .int .det 1 2 5 3 10 10 12975 0 9132, .split 5, .int .det 1 2 5 2 3 10 12676 0 8851, .split 2,
     .split 4, .split 0, .int .det 1 2 10 2 3 10 7303 7303 8783,
     .int .det 1 2 10 2 3 10 14607 0 9086, .int .det 1 2 5 2 3 10 12676 0 8790, .split 3,
     .int .det 1 2 5 3 3 10 6416 6416 8812, .int .det 1 2 5 2 3 10 12676 0 8879, .split 1, .split 5,
     .ext .det 2 1 10 2 3 10 14607 0 10430, .split 4, .split 5,
     .int .det 2 1 10 3 3 10 12598 0 10540, .split 3, .split 2,
     .int .det 2 1 10 3 3 10 12598 0 10513, .int .det 2 1 10 3 3 10 6299 6299 10500, .split 2,
     .split 4, .int .det 2 1 10 3 3 10 12598 0 10647, .int .det 2 1 10 2 3 10 12441 0 10549,
     .int .det 2 1 5 3 10 10 12975 0 10592, .split 5, .int .det 2 1 5 2 3 10 12676 0 10298,
     .split 3, .split 2, .int .det 2 1 10 2 3 10 12441 0 10278,
     .int .det 2 1 5 3 3 10 6416 6416 10251, .split 2, .split 0,
     .int .det 2 1 5 2 3 10 7538 7538 10164, .int .det 2 1 5 2 3 10 6338 6338 10574,
     .int .det 2 1 5 2 3 10 6338 6338 10341, .split 5, .ext .det 2 2 10 2 3 10 12723 0 9662,
     .split 4, .split 3, .int .det 2 2 10 3 3 10 12879 0 9749, .split 4,
     .int .det 2 2 10 3 3 10 12879 0 9881, .int .det 2 2 5 2 3 10 12957 0 9775, .split 3,
     .int .det 2 2 10 3 3 10 12879 0 9492, .split 2, .int .det 2 2 5 2 3 10 12957 0 9583,
     .int .det 2 2 5 2 3 10 6479 6479 9559]
    (by decide +kernel)

private def leafBox_50 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 1250124, 2500250, (-539064), (-23138)⟩

private theorem leafCert_50 : Certified leafBox_50 :=
  .of_steps []
    [.split 0, .split 1, .split 2, .schur true, .split 5, .clamp,
     .ext .det 1 1 5 2 10 10 15360 0 10000, .split 4, .clamp, .split 2, .clamp,
     .int .det 1 1 5 2 10 10 7680 7680 10000, .int .det 1 1 5 2 10 10 6268 6268 10000, .split 3,
     .split 4, .int .det 1 1 5 2 10 10 6268 6268 9827, .int .det 1 1 5 2 3 10 6197 6197 9684,
     .split 4, .clamp, .int .det 1 1 5 2 10 10 6268 6268 10000,
     .int .det 1 1 5 2 10 10 7680 7680 9924, .split 4, .clamp, .split 5,
     .ext .det 1 2 5 2 10 10 12818 0 9275, .split 4, .clamp, .int .det 1 2 5 2 10 10 12818 0 9281,
     .split 3, .int .det 1 2 5 2 10 10 12818 0 9179, .int .det 1 2 5 2 10 10 12818 0 9267, .split 3,
     .split 5, .ext .det 1 2 5 2 10 10 12818 0 9025, .split 5, .int .det 1 2 5 2 3 10 12676 0 9025,
     .split 2, .split 4, .int .det 1 2 5 2 3 10 12676 0 9102, .int .det 1 2 5 2 3 10 6338 6338 8959,
     .split 4, .int .det 1 2 5 2 10 4 6409 6409 9089, .int .det 1 2 5 2 3 10 6338 6338 8937,
     .split 5, .ext .det 1 2 5 2 10 10 12818 0 9238, .split 4, .clamp,
     .int .det 1 2 5 2 10 10 6409 6409 9248, .split 2, .int .det 1 2 5 2 3 10 6338 6338 9164,
     .int .det 1 2 5 2 10 10 6409 6409 9154, .split 4, .clamp, .split 5,
     .ext .det 2 1 5 2 10 10 12818 0 10398, .split 5, .int .det 2 1 5 2 10 10 12818 0 10398,
     .split 3, .split 4, .int .det 2 1 5 2 10 10 12818 0 10394,
     .int .det 2 1 5 2 10 10 12818 0 10289, .clamp, .int .det 2 1 5 2 10 10 12818 0 10403, .split 3,
     .split 5, .ext .det 2 1 5 2 10 10 12818 0 10143, .split 5,
     .int .det 2 1 5 2 3 10 12676 0 10143, .split 2, .split 4, .split 1,
     .int .det 2 1 5 2 3 10 6338 6338 10608, .int .det 2 2 5 2 3 10 6479 6479 9816,
     .int .det 2 1 5 2 3 10 6338 6338 10073, .split 4, .int .det 2 1 5 2 10 4 6409 6409 10210,
     .int .det 2 1 5 2 3 10 6338 6338 10055, .split 5, .ext .det 2 1 5 2 10 10 12818 0 10420,
     .split 2, .split 3, .split 0, .int .det 2 1 5 2 3 10 6338 6338 10130,
     .int .det 2 1 5 2 3 10 6338 6338 10566, .clamp, .int .det 2 1 5 2 10 10 6409 6409 10426,
     .split 3, .int .det 2 1 5 2 10 10 6409 6409 10339, .clamp,
     .int .det 2 1 5 2 10 10 6409 6409 10429]
    (by decide +kernel)

private def leafBox_51 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 0, 1250124, (-23138), 1009404⟩

private theorem leafCert_51 : Certified leafBox_51 :=
  .of_steps []
    [.clamp, .split 5, .split 0, .split 5, .split 1, .split 2, .schur false, .split 4, .clamp,
     .int .det 1 1 10 10 10 10 6301 6301 10000, .split 3, .int .det 1 1 10 3 3 10 6158 6158 9924,
     .split 2, .clamp, .int .det 1 1 10 3 10 10 6229 6229 10000,
     .int .det 1 1 5 3 10 10 6347 6347 10000, .split 4, .clamp, .split 4, .clamp,
     .int .det 1 2 10 10 10 10 6441 6441 9309, .split 2, .split 1,
     .int .det 1 2 10 3 3 10 6299 6299 9474, .int .det 1 2 10 3 3 10 6299 6299 9115,
     .int .det 1 2 10 3 10 10 6370 6370 9296, .split 5, .split 2, .split 0, .split 3,
     .int .det 1 2 10 3 3 10 7460 7460 9081, .int .det 1 2 10 3 3 3 7318 7318 9144, .split 3,
     .split 1, .int .det 1 2 10 3 3 10 6299 6299 9572, .int .det 1 2 10 3 3 10 6299 6299 9205,
     .split 1, .int .det 1 2 10 3 3 3 7318 7318 9643, .split 3,
     .int .det 1 2 10 3 3 10 6299 6299 9249, .int .det 1 2 10 3 3 3 6228 6228 9267, .split 3,
     .int .det 1 2 10 3 3 10 6299 6299 9227, .split 0, .int .det 1 2 10 3 10 10 6370 6370 9143,
     .int .det 1 2 10 3 10 10 6370 6370 9459, .int .det 1 2 10 3 3 10 0 12598 9255,
     .int .det 1 1 10 3 3 3 0 14635 9658, .split 5, .split 4, .clamp, .split 1, .split 4, .clamp,
     .int .det 2 1 10 10 10 10 6441 6441 10742, .split 2, .split 0,
     .int .det 2 1 10 3 3 10 6299 6299 10530, .int .det 2 1 10 3 3 10 6299 6299 10944,
     .int .det 2 1 10 3 10 10 6370 6370 10731, .int .det 2 2 10 3 10 10 6511 6511 10000, .split 1,
     .split 5, .split 2, .split 3, .split 0, .int .det 2 1 10 3 3 10 7460 7460 10467,
     .int .det 2 1 10 3 3 10 6299 6299 10879, .split 1, .int .det 2 1 10 3 3 3 7318 7318 10936,
     .split 0, .int .det 2 1 10 3 3 3 7318 7318 10370, .split 3,
     .int .det 2 1 10 3 3 10 6299 6299 10753, .int .det 2 1 10 3 3 3 6228 6228 10790, .split 3,
     .int .det 2 1 10 3 3 10 6299 6299 10663, .split 0, .int .det 2 1 10 3 10 10 6370 6370 10551,
     .int .det 2 1 10 3 10 10 6370 6370 10974, .int .det 2 1 10 3 3 10 0 12598 10699, .split 5,
     .split 3, .split 2, .int .det 2 2 10 3 3 10 6440 6440 9919,
     .int .det 2 2 10 3 3 10 6440 6440 9915, .split 3, .int .det 2 2 10 3 10 10 6511 6511 9971,
     .int .det 2 2 10 3 10 10 6511 6511 10000, .int .det 2 2 10 3 3 10 0 12879 9948,
     .int .det 2 1 10 3 3 3 0 12456 10381, .split 5, .ext .det 1 1 10 3 3 3 0 12174 10000,
     .ext .det 1 1 10 3 3 3 0 12174 10000]
    (by decide +kernel)

private def leafBox_52 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 1250124, 1250124, 2500250, (-23138), 1009404⟩

private theorem leafCert_52 : Certified leafBox_52 :=
  .of_steps []
    [.split 5, .split 1, .split 0, .split 2, .schur false, .split 5, .split 4, .split 3,
     .int .det 1 1 10 3 3 10 7460 7460 9769, .split 3, .int .det 1 1 5 3 3 10 6276 6276 9818,
     .int .det 1 1 5 3 10 10 6347 6347 9875, .split 3, .int .det 1 1 5 3 3 10 6276 6276 9533,
     .split 2, .clamp, .int .det 1 1 5 2 3 10 7538 7538 9612, .int .det 1 1 5 3 3 10 6276 6276 9600,
     .clamp, .ext .det 1 1 5 3 3 10 0 15389 9689, .split 5, .split 4, .split 3, .split 2, .split 4,
     .int .det 2 1 10 3 3 10 6299 6299 10559, .int .det 2 1 10 3 3 10 6299 6299 10462,
     .int .det 2 1 10 3 3 10 6299 6299 10500, .split 5, .split 2, .split 1,
     .int .det 2 1 10 3 3 10 7460 7460 10783, .split 0, .int .det 2 1 10 3 3 10 7460 7460 10215,
     .split 3, .int .det 2 1 10 3 3 10 6299 6299 10594, .int .det 2 1 10 2 3 10 6221 6221 10662,
     .split 0, .int .det 2 1 5 3 3 10 6416 6416 10389, .int .det 2 1 5 3 3 10 6416 6416 10807,
     .int .det 2 1 5 3 3 10 0 12832 10596, .split 3, .split 4,
     .int .det 2 1 5 3 3 10 6416 6416 10334, .int .det 2 1 5 3 3 10 6416 6416 10191, .split 5,
     .split 2, .split 4, .int .det 2 1 5 2 3 10 6338 6338 10431,
     .int .det 2 1 5 2 3 10 6338 6338 10291, .split 0, .int .det 2 1 5 3 3 10 6416 6416 10142,
     .int .det 2 1 5 3 3 10 6416 6416 10552, .int .det 2 1 5 2 3 10 0 12676 10352, .split 2,
     .ext .det 2 1 5 3 3 10 0 15389 10438, .ext .det 2 1 5 3 3 10 0 12832 10421, .split 0, .split 5,
     .split 4, .split 3, .split 2, .split 1, .int .det 1 2 10 3 3 10 7460 7460 9258, .split 0,
     .int .det 1 2 10 3 3 10 6299 6299 8746, .int .det 1 2 10 3 3 10 6299 6299 9045,
     .int .det 1 2 10 3 3 10 6299 6299 9064, .split 5, .split 2, .split 0,
     .int .det 1 2 10 3 3 10 7460 7460 8990, .split 1, .int .det 1 2 10 3 3 10 7460 7460 9488,
     .split 3, .int .det 1 2 10 3 3 10 6299 6299 9089, .int .det 1 2 10 2 3 10 6221 6221 9139,
     .split 1, .int .det 1 2 5 3 3 10 6416 6416 9315, .int .det 1 2 5 3 3 10 6416 6416 8945,
     .int .det 1 2 5 3 3 10 0 12832 9137, .split 2, .split 5, .split 3, .split 0,
     .int .det 1 2 10 3 3 10 7460 7460 8694, .int .det 1 2 10 3 3 10 6299 6299 8993, .split 4,
     .split 0, .int .det 1 2 5 2 3 10 6338 6338 8821, .int .det 1 2 5 2 3 10 6338 6338 9128,
     .int .det 1 2 5 2 3 10 6338 6338 8829, .int .det 1 2 5 2 3 10 0 12676 8863, .split 3,
     .int .det 1 2 5 3 3 10 6416 6416 8812, .split 4, .int .det 1 2 5 3 3 10 6416 6416 8951,
     .int .det 1 2 5 2 3 10 6338 6338 8801, .split 4, .ext .det 1 2 5 3 3 10 0 12832 9095,
     .int .det 1 2 5 3 3 10 0 12832 8851, .split 5, .split 4, .split 5, .split 3, .split 2,
     .int .det 2 2 10 3 3 10 6440 6440 9756, .int .det 2 2 10 3 3 10 6440 6440 9742, .split 2,
     .split 3, .int .det 2 2 10 3 3 10 6440 6440 9808, .int .det 2 2 10 2 3 10 6361 6361 9868,
     .int .det 2 2 5 3 3 10 6557 6557 9826, .int .det 2 2 10 3 3 10 0 12879 9780, .split 5,
     .split 3, .int .det 2 2 5 3 3 10 6557 6557 9492, .split 4,
     .int .det 2 2 5 2 3 10 6479 6479 9645, .int .det 2 2 5 2 3 10 6479 6479 9491,
     .int .det 2 2 5 3 3 10 0 13114 9521, .split 2, .ext .det 2 2 5 3 3 10 0 13114 9671,
     .ext .det 2 2 5 3 3 10 0 13114 9652, .split 1, .split 5, .ext .det 1 1 5 3 3 10 0 12551 10044,
     .ext .det 1 1 5 3 3 10 0 12551 10044, .split 5, .ext .det 1 2 5 3 3 10 0 12832 9305,
     .ext .det 1 2 5 3 3 10 0 12832 9305]
    (by decide +kernel)

private def leafBox_53 : BoxI :=
  ⟨94280000, 94995000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 1250124, 2500250, (-23138), 493132⟩

private theorem leafCert_53 : Certified leafBox_53 :=
  .of_steps []
    [.split 1, .split 2, .schur false, .split 4, .clamp, .split 5, .split 3,
     .int .det 1 1 5 3 10 10 6347 6347 9953, .clamp, .int .det 1 1 5 2 10 10 6268 6268 10000,
     .ext .det 1 1 5 3 10 10 0 12693 10000, .clamp, .split 3, .split 5, .split 0, .clamp,
     .int .det 1 1 5 2 3 10 7538 7538 9590, .split 4, .int .det 1 1 5 2 10 10 6268 6268 10004,
     .int .det 1 1 5 2 3 10 7538 7538 9860, .ext .det 1 1 5 2 3 10 0 15076 9758, .clamp, .split 5,
     .split 4, .clamp, .int .det 1 1 5 2 10 10 6268 6268 10000, .split 2, .clamp,
     .int .det 1 1 5 2 10 10 7680 7680 9925, .int .det 1 1 13 2 10 10 6467 6467 9923,
     .ext .det 1 1 13 2 10 10 0 16157 10000, .split 4, .clamp, .split 5, .split 5, .split 4, .clamp,
     .split 2, .int .det 1 2 5 2 3 3 6267 6267 9282, .int .det 1 2 5 3 10 10 6487 6487 9281,
     .split 2, .split 1, .int .det 1 2 5 2 3 10 7538 7538 9410,
     .int .det 1 2 5 2 3 10 6338 6338 9032, .int .det 1 2 5 2 10 10 6409 6409 9218,
     .int .det 1 2 5 2 10 10 0 12818 9275, .int .det 1 2 5 3 3 3 0 12690 9275, .split 3, .split 5,
     .split 2, .split 5, .split 0, .int .det 1 2 5 2 3 10 7538 7538 8878, .split 4,
     .int .det 1 2 5 2 3 10 6338 6338 9266, .int .det 1 2 5 2 3 10 6338 6338 9121,
     .int .det 1 2 5 2 3 10 0 12676 9033, .split 5, .split 4,
     .int .det 1 2 5 2 10 10 6409 6409 9089, .int .det 1 2 5 2 3 10 6338 6338 8937,
     .int .det 1 2 5 2 3 10 0 12676 9016, .int .det 1 2 5 2 3 10 0 12676 9025, .split 5, .split 2,
     .split 4, .clamp, .int .det 1 2 5 2 3 3 6267 6267 9250, .split 1,
     .int .det 1 2 5 2 3 10 7538 7538 9360, .int .det 1 2 5 2 3 10 0 12676 8962, .split 3, .split 2,
     .int .det 1 2 5 2 10 10 0 12818 9174, .int .det 1 2 5 2 10 10 6409 6409 9170, .clamp,
     .int .det 1 2 13 2 10 10 6608 6608 9223, .int .det 1 2 5 2 3 3 0 14791 9238]
    (by decide +kernel)

private def leafBox_54 : BoxI :=
  ⟨94995000, 95710000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 1250124, 2500250, (-23138), 493132⟩

private theorem leafCert_54 : Certified leafBox_54 :=
  .of_steps []
    [.split 1, .split 4, .clamp, .split 5, .split 5, .split 4, .clamp, .split 2,
     .int .det 2 1 5 2 3 3 6267 6267 10773, .int .det 2 1 5 3 10 10 6487 6487 10775, .split 2,
     .split 0, .int .det 2 1 5 2 3 10 7538 7538 10517, .int .det 2 1 5 2 3 10 6338 6338 10953,
     .int .det 2 1 5 2 10 10 6409 6409 10728, .int .det 2 1 5 2 10 10 0 12818 10782,
     .int .det 2 1 5 3 3 3 0 12690 10782, .split 3, .split 5, .split 2, .split 5, .split 1,
     .int .det 2 1 5 2 3 10 7538 7538 10730, .split 4, .int .det 2 1 5 2 3 10 6338 6338 10416,
     .int .det 2 1 5 2 3 10 6338 6338 10271, .int .det 2 1 5 2 3 10 0 12676 10540, .split 5,
     .split 4, .int .det 2 1 5 2 10 10 6409 6409 10600, .int .det 2 1 5 2 3 10 6338 6338 10449,
     .int .det 2 1 5 2 3 10 0 12676 10528, .int .det 2 1 5 2 3 10 0 12676 10534, .split 5, .split 2,
     .split 3, .split 4, .int .det 2 1 5 2 3 3 6267 6267 10811,
     .int .det 2 1 5 2 3 10 6338 6338 10666, .clamp, .int .det 2 1 5 2 3 3 6267 6267 10836,
     .split 3, .split 0, .int .det 2 1 5 2 10 10 6409 6409 10520,
     .int .det 2 1 5 2 10 10 6409 6409 10976, .clamp, .int .det 2 1 13 2 10 10 6608 6608 10842,
     .int .det 2 1 5 2 3 3 0 14791 10825, .split 4, .clamp, .split 5, .split 3, .split 4,
     .int .det 2 2 5 3 10 10 6628 6628 10000, .int .det 2 2 5 2 3 10 6479 6479 9892, .clamp,
     .int .det 2 2 5 2 10 10 6550 6550 10000, .ext .det 2 2 5 3 3 3 0 12971 10000, .split 3,
     .split 5, .split 5, .split 2, .split 4, .int .det 2 2 5 2 3 10 6479 6479 9816,
     .int .det 2 2 5 2 3 10 6479 6479 9665, .split 2, .int .det 2 2 5 2 3 10 6479 6479 9732,
     .ext .det 2 2 5 2 10 10 0 0 9724, .int .det 2 2 5 2 3 10 0 12957 9736,
     .int .det 2 2 5 2 3 10 0 12957 9736, .split 5, .split 4, .clamp,
     .int .det 2 2 5 2 10 10 6550 6550 10000, .split 5, .split 2,
     .int .det 2 2 5 2 3 10 6479 6479 9919, .int .det 2 2 5 2 10 10 6550 6550 9914,
     .int .det 2 2 5 2 3 10 0 12957 9917, .split 2, .int .det 2 2 5 2 3 3 0 12815 10000,
     .int .det 2 2 13 2 10 10 0 13498 10000]
    (by decide +kernel)

private def leafBox_55 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   1250124, 2500250, 1250124, 2500250, 493132, 1009404⟩

private theorem leafCert_55 : Certified leafBox_55 :=
  .of_steps []
    [.split 0, .split 1, .schur false, .split 5, .split 2, .clamp,
     .ext .det 1 2 5 2 3 3 0 12534 9260, .ext .det 1 2 5 2 3 3 0 14791 9256,
     .ext .corr 1 2 5 2 3 3 0 14791 9258, .split 1, .split 5, .split 2, .clamp,
     .ext .det 2 1 5 2 3 3 0 12534 10800, .ext .det 2 1 5 2 3 3 0 14791 10803,
     .ext .corr 2 1 5 2 3 3 0 14791 10801, .split 5, .split 3, .ext .det 2 2 5 2 3 3 0 12815 9880,
     .clamp, .int .det 2 2 13 2 3 3 0 13213 10000, .ext .corr 2 2 5 2 3 3 0 14791 10000]
    (by decide +kernel)

private def leafBox_56 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 86248624, 87498750,
   0, 2500250, 0, 2500250, 1009404, 2041949⟩

private theorem leafCert_56 : Certified leafBox_56 :=
  .of_steps []
    [.split 0, .clamp, .ext .corr 1 1 5 3 3 3 0 15104 9650, .split 1, .clamp,
     .ext .corr 2 1 5 3 3 3 0 15104 10767, .split 5, .split 4, .clamp,
     .ext .corr 2 2 5 10 3 3 0 13114 10000, .split 5, .ext .corr 2 2 5 3 3 3 0 15104 9785,
     .ext .unit 2 2 5 3 3 3 0 15104 9785, .ext .unit 2 2 5 3 3 3 0 12971 10000]
    (by decide +kernel)

private def leafBox_57 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 89999000,
   0, 2500250, 0, 2500250, (-2830936), (-1482668)⟩

private theorem leafCert_57 : Certified leafBox_57 :=
  .of_steps []
    [.split 5, .ext .unit 1 1 10 2 5 5 15829 0 10000, .split 2, .split 4, .clamp,
     .ext .unit 1 1 10 3 5 5 12928 0 10000, .split 4, .ext .unit 1 1 10 2 5 5 15829 0 9820,
     .ext .unit 1 1 5 2 10 5 15829 0 9619, .split 4, .splitAt 3 625062,
     .ext .unit 1 1 10 10 5 5 13070 0 9962, .clamp, .ext .unit 1 1 5 3 5 5 13162 0 10000, .split 3,
     .split 5, .ext .unit 1 1 5 3 5 13 13561 0 9586, .split 0, .ext .corr 1 1 5 3 5 13 13561 0 9253,
     .ext .corr 2 1 5 3 5 13 13842 0 9957, .split 5, .ext .unit 1 1 5 2 5 5 16298 0 10000, .split 4,
     .clamp, .ext .corr 1 1 5 3 5 5 13162 0 10000, .split 1, .split 0,
     .ext .corr 1 1 13 2 5 5 13404 0 9829, .ext .corr 2 1 13 2 5 5 13685 0 10640, .split 0,
     .ext .corr 1 2 13 2 5 5 13685 0 9060, .ext .corr 2 2 13 2 5 5 0 0 9808]
    (by decide +kernel)

private def leafBox_58 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 0, 2500250, (-1482668), (-134400)⟩

private theorem leafCert_58 : Certified leafBox_58 :=
  .of_steps []
    [.split 5, .split 4, .clamp, .split 5, .ext .corr 1 1 10 3 5 5 12928 0 10000,
     .ext .det 1 1 10 3 10 10 12459 0 10000, .split 3, .split 5, .split 0,
     .ext .corr 1 1 5 3 10 5 12928 0 9307, .ext .corr 2 1 5 3 10 5 13209 0 10012, .split 0,
     .ext .det 1 1 5 3 10 5 12928 0 9307, .ext .corr 2 1 5 3 10 5 13209 0 10012, .split 0, .split 5,
     .ext .corr 1 1 5 2 5 5 16298 0 9633, .split 1, .ext .det 1 1 5 2 10 10 12537 0 10000,
     .ext .det 1 2 5 2 10 10 12818 0 9251, .split 5, .split 1, .ext .corr 2 1 5 2 5 5 13287 0 10810,
     .ext .corr 2 2 5 2 5 5 13568 0 10000, .split 1, .ext .det 2 1 5 2 10 10 12818 0 10810,
     .ext .corr 2 2 5 2 10 10 13099 0 10000, .split 4, .clamp, .split 5,
     .ext .det 1 1 10 3 10 10 12459 0 10000, .split 2, .int .det 1 1 10 3 10 10 12459 0 10000,
     .int .det 1 1 5 10 10 10 12836 0 10000, .split 3, .split 5, .split 0,
     .ext .det 1 1 5 3 10 5 12928 0 9307, .ext .det 2 1 5 3 10 5 13209 0 10012, .split 4, .split 2,
     .int .det 1 1 5 3 10 10 12693 0 9773, .int .det 1 1 5 3 10 5 12928 0 9758, .split 4,
     .int .det 1 1 5 3 10 5 12928 0 9569, .split 0, .int .det 1 1 5 3 10 5 12928 0 9078,
     .int .det 2 1 5 3 10 5 13209 0 9771, .split 0, .split 1, .split 5, .split 2,
     .ext .det 1 1 5 2 10 10 12537 0 10000, .ext .det 1 1 5 2 10 10 12537 0 10000, .split 4, .clamp,
     .int .det 1 1 5 3 10 10 12693 0 10000, .split 3, .split 2,
     .int .det 1 1 5 2 10 10 12537 0 9742, .int .det 1 1 13 3 10 5 13326 0 9724, .split 3,
     .int .det 1 1 13 2 10 10 12935 0 9923, .clamp, .int .det 1 1 13 2 10 10 12935 0 10000,
     .split 2, .split 5, .ext .det 1 2 5 2 10 10 12818 0 9253, .split 3, .split 4,
     .ext .det 1 2 5 3 10 10 12975 0 9271, .int .det 1 2 5 2 10 10 12818 0 8997, .clamp,
     .int .det 1 2 13 2 10 10 13216 0 9230, .split 3, .ext .det 1 2 5 3 10 10 0 0 9135, .clamp,
     .ext .det 1 2 13 2 10 10 0 0 9225, .split 1, .split 2, .split 5,
     .ext .det 2 1 5 2 10 10 12818 0 10807, .split 3, .split 4,
     .ext .det 2 1 5 3 10 10 12975 0 10786, .int .det 2 1 5 2 10 10 12818 0 10514, .clamp,
     .int .det 2 1 13 2 10 10 13216 0 10834, .split 3, .ext .det 2 1 5 3 10 10 0 0 10657, .clamp,
     .ext .det 2 1 13 2 10 10 0 0 10841, .ext .det 2 2 5 2 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_59 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 0, 2500250, (-1482668), (-134400)⟩

private theorem leafCert_59 : Certified leafBox_59 :=
  .of_steps []
    [.split 0, .split 1, .split 4, .clamp, .split 5, .ext .corr 1 1 5 10 5 5 13305 0 10000,
     .split 3, .int .det 1 1 5 10 5 5 13305 0 9964, .clamp, .int .det 1 1 5 10 5 5 13305 0 10000,
     .split 5, .split 3, .split 5, .ext .corr 1 1 5 3 5 13 13561 0 9606,
     .ext .det 1 1 5 3 10 5 12928 0 9606, .split 5, .ext .corr 1 1 13 3 5 5 13561 0 10000, .split 2,
     .ext .det 1 1 13 3 5 5 13561 0 10000, .ext .det 1 1 13 3 5 5 13561 0 10000, .split 2, .split 0,
     .split 1, .split 5, .ext .det 1 1 5 3 10 5 12928 0 9764, .split 2, .split 3,
     .ext .det 1 1 5 3 10 5 12928 0 9636, .split 3, .split 4, .ext .det 1 1 5 3 10 10 0 0 10000,
     .ext .det 1 1 13 3 10 5 0 0 9715, .clamp, .ext .det 1 1 13 3 10 10 13092 0 10000,
     .ext .det 1 1 13 3 10 5 0 0 9759, .ext .det 1 1 5 3 10 5 0 0 9417,
     .ext .det 1 1 5 3 10 5 0 0 9933, .ext .det 1 1 13 3 5 5 0 0 9738, .split 4, .clamp,
     .ext .corr 1 2 5 10 5 5 0 0 9303, .split 2, .split 1, .split 3,
     .ext .corr 1 2 5 3 10 5 0 0 9087, .split 3, .split 5, .ext .corr 1 2 5 3 5 5 0 0 9313,
     .ext .det 1 2 13 3 10 5 0 0 9313, .clamp, .ext .det 1 2 13 2 5 5 0 0 9419,
     .ext .corr 1 2 5 3 10 5 0 0 8833, .ext .corr 1 2 13 3 5 5 0 0 9003, .split 1, .split 2,
     .split 4, .clamp, .ext .corr 2 1 5 10 5 5 0 0 10749, .split 3,
     .ext .corr 2 1 5 3 10 5 0 0 10351, .split 3, .split 5, .ext .corr 2 1 5 3 5 5 0 0 10650,
     .ext .det 2 1 13 3 10 5 0 0 10650, .clamp, .ext .corr 2 1 13 2 5 5 0 0 10849,
     .ext .corr 2 1 5 3 5 5 0 0 10776, .ext .corr 2 2 5 3 5 5 0 0 10000]
    (by decide +kernel)

private def leafBox_60 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 0, 1250124, (-134400), 1213802⟩

private theorem leafCert_60 : Certified leafBox_60 :=
  .of_steps []
    [.clamp, .split 5, .split 5, .split 4, .clamp, .int .det 1 1 10 10 10 10 6301 6301 10000,
     .split 3, .int .det 1 1 5 10 10 10 6418 6418 9912, .split 2,
     .int .det 1 1 5 3 10 10 6347 6347 10000, .int .det 1 1 5 10 10 10 6418 6418 10000, .split 0,
     .int .det 1 1 5 10 4 4 0 12836 9658, .int .det 2 1 5 10 4 4 0 13117 10381, .split 5,
     .ext .det 1 1 5 10 10 10 0 12836 10000, .ext .corr 1 1 5 10 10 10 0 12836 10000]
    (by decide +kernel)

private def leafBox_61 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 1250124, 1250124, 2500250, (-134400), 539700⟩

private theorem leafCert_61 : Certified leafBox_61 :=
  .of_steps []
    [.split 0, .split 1, .split 4, .split 5, .split 3, .int .det 1 1 5 3 10 5 6464 6464 9747,
     .split 2, .int .det 1 1 5 3 10 10 6347 6347 9835, .int .det 1 1 5 3 10 10 6347 6347 9823,
     .int .det 1 1 5 3 10 10 0 12693 9777, .split 5, .split 3, .int .det 1 1 5 3 3 5 6393 6393 9487,
     .split 4, .int .det 1 1 5 3 10 10 6347 6347 9641, .int .det 1 1 5 3 10 5 6464 6464 9486,
     .split 2, .int .det 1 1 5 3 3 10 0 12551 9532, .int .det 1 1 5 3 3 5 0 12786 9500, .split 2,
     .split 5, .split 4, .split 4, .int .det 1 2 5 3 10 10 6487 6487 9127,
     .int .det 1 2 5 3 10 10 6487 6487 9017, .split 4, .int .det 1 2 5 3 3 10 6416 6416 8883,
     .int .det 1 2 5 3 3 5 6533 6533 8725, .split 4, .ext .det 1 2 5 3 3 10 0 12832 9075,
     .ext .det 1 2 5 3 3 10 0 12832 8807, .ext .det 1 2 5 3 10 5 0 0 8929, .split 1, .split 2,
     .split 5, .split 4, .split 3, .int .det 2 1 5 3 3 10 6416 6416 10485,
     .int .det 2 1 5 3 10 10 6487 6487 10583, .split 3, .int .det 2 1 5 3 3 5 6533 6533 10220,
     .int .det 2 1 5 3 3 10 6416 6416 10315, .split 4, .ext .det 2 1 5 3 3 10 0 12832 10521,
     .ext .det 2 1 5 3 3 10 0 12832 10256, .ext .det 2 1 5 3 10 5 0 0 10378,
     .ext .det 2 2 5 3 10 10 0 0 9619]
    (by decide +kernel)

private def leafBox_62 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   1250124, 2500250, 1250124, 2500250, (-134400), 539700⟩

private theorem leafCert_62 : Certified leafBox_62 :=
  .of_steps []
    [.split 0, .split 1, .split 4, .clamp, .split 5, .split 3, .split 2,
     .int .det 1 1 5 3 10 10 6347 6347 9950, .int .det 1 1 5 3 10 10 6347 6347 9947, .clamp,
     .int .det 1 1 5 3 10 10 6347 6347 10000, .int .det 1 1 5 3 4 4 0 12693 10000, .split 5,
     .split 3, .split 2, .split 4, .int .det 1 1 5 3 10 10 6347 6347 9815, .split 0,
     .int .det 1 1 5 2 10 10 6268 6268 9496, .int .det 1 1 5 2 10 10 6268 6268 9839, .split 4,
     .int .det 1 1 13 3 10 10 6546 6546 9802, .split 0, .int .det 1 1 13 3 10 10 6546 6546 9471,
     .int .det 1 1 13 3 10 10 6546 6546 9815, .split 2, .split 3, .split 2,
     .int .det 1 1 13 2 10 10 6467 6467 9927, .int .det 1 1 13 2 10 10 6467 6467 9924, .clamp,
     .int .det 1 1 13 2 10 10 6467 6467 10000, .split 4, .clamp,
     .int .det 1 1 13 3 10 10 6546 6546 10000, .split 3, .int .det 1 1 13 3 10 10 6546 6546 9833,
     .split 0, .int .det 1 1 13 2 10 10 6467 6467 9815, .int .det 1 1 13 2 10 10 6467 6467 10196,
     .split 3, .split 2, .int .det 1 1 13 3 10 10 0 13092 9742,
     .int .det 1 1 13 3 10 10 0 13092 9724, .split 4, .clamp, .int .det 1 1 13 3 4 4 0 13092 10000,
     .split 2, .int .det 1 1 13 2 10 10 0 12935 9919, .split 0,
     .int .det 1 1 13 3 10 10 0 13092 9732, .int .det 1 1 13 3 10 10 0 13092 10104, .split 2,
     .split 4, .clamp, .split 5, .split 3, .int .det 1 2 5 3 10 10 6487 6487 9226,
     .int .det 1 2 5 3 10 10 6487 6487 9263, .ext .det 1 2 5 3 10 10 0 12975 9271, .split 3,
     .split 5, .split 4, .int .det 1 2 5 3 10 10 6487 6487 9075,
     .int .det 1 2 5 2 10 10 6409 6409 8913, .int .det 1 2 13 3 10 10 0 13373 8997, .split 5,
     .split 3, .split 4, .int .det 1 2 13 2 10 10 6608 6608 9242,
     .int .det 1 2 13 2 10 10 6608 6608 9077, .clamp, .int .det 1 2 13 2 10 10 6608 6608 9217,
     .split 3, .int .det 1 2 13 2 10 10 0 13216 9163, .clamp, .ext .det 1 2 13 2 10 10 0 13216 9217,
     .split 4, .clamp, .ext .det 1 2 5 3 10 10 0 0 9269, .split 3,
     .ext .det 1 2 13 3 10 10 0 0 8975, .split 2, .int .det 1 2 13 3 10 10 0 0 9226,
     .ext .det 1 2 13 3 10 10 0 0 9223, .split 1, .split 2, .split 4, .clamp, .split 5, .split 3,
     .int .det 2 1 5 3 10 10 6487 6487 10724, .int .det 2 1 5 3 10 10 6487 6487 10796,
     .ext .det 2 1 5 3 10 10 0 12975 10786, .split 3, .split 5, .split 4,
     .int .det 2 1 5 3 10 10 6487 6487 10591, .int .det 2 1 5 2 10 10 6409 6409 10430,
     .int .det 2 1 13 3 10 10 0 13373 10514, .split 5, .split 3, .split 4,
     .int .det 2 1 13 2 10 10 6608 6608 10820, .int .det 2 1 13 2 10 10 6608 6608 10655, .clamp,
     .int .det 2 1 13 2 10 10 6608 6608 10849, .split 3, .int .det 2 1 13 2 10 10 0 13216 10741,
     .clamp, .ext .det 2 1 13 2 10 10 0 13216 10849, .split 4, .clamp,
     .ext .det 2 1 5 3 10 10 0 0 10789, .split 3, .ext .det 2 1 13 3 10 10 0 0 10498, .split 2,
     .int .det 2 1 13 3 10 10 0 0 10839, .ext .det 2 1 13 3 10 10 0 0 10843, .split 2,
     .ext .det 2 2 5 3 10 10 0 0 10000, .ext .det 2 2 13 3 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_63 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 88748874,
   0, 2500250, 1250124, 2500250, 539700, 1213802⟩

private theorem leafCert_63 : Certified leafBox_63 :=
  .of_steps []
    [.split 3, .split 1, .split 5, .split 0, .ext .det 1 1 5 3 3 10 0 12551 9659,
     .ext .det 2 1 5 3 3 10 0 12832 10389, .split 0, .ext .corr 1 1 5 10 3 10 0 12693 9659,
     .ext .corr 2 1 5 10 3 10 0 12975 10389, .split 5, .split 0,
     .ext .det 1 2 5 3 3 10 0 12832 8942, .ext .det 2 2 5 3 3 10 0 13114 9619, .split 0,
     .ext .corr 1 2 5 10 3 10 0 12975 8942, .ext .corr 2 2 5 10 3 10 0 13256 9619, .split 0,
     .split 1, .split 5, .split 4, .clamp, .ext .det 1 1 13 3 10 10 0 13092 10000, .split 3,
     .ext .det 1 1 13 3 10 10 0 13092 9733, .split 3, .int .det 1 1 13 3 10 10 0 13092 9923, .clamp,
     .int .det 1 1 13 3 10 10 0 13092 10000, .split 3, .ext .corr 1 1 13 3 10 10 0 13092 9879,
     .clamp, .ext .corr 1 1 13 3 10 10 0 16470 10000, .split 5, .split 4, .clamp,
     .ext .det 1 2 13 3 10 10 0 13373 9270, .split 4, .clamp, .int .det 1 2 13 3 10 10 0 13373 9119,
     .split 5, .ext .det 1 2 13 3 10 10 0 13373 9006, .ext .corr 1 2 13 3 10 10 0 13373 9006,
     .split 3, .ext .corr 1 2 13 3 10 10 0 13373 9141, .clamp, .split 2,
     .ext .corr 1 2 6 3 10 10 0 13373 9230, .ext .corr 1 2 13 3 10 10 0 13373 9225, .split 1,
     .split 5, .split 4, .clamp, .ext .det 2 1 13 3 10 10 0 13373 10788, .split 3,
     .int .det 2 1 13 3 10 10 0 13373 10506, .split 5, .ext .det 2 1 13 3 10 10 0 13373 10837,
     .ext .corr 2 1 13 3 10 10 0 13373 10837, .split 3, .ext .corr 2 1 13 3 10 10 0 13373 10659,
     .clamp, .split 2, .ext .corr 2 1 6 3 10 10 0 13373 10834,
     .ext .corr 2 1 13 3 10 10 0 13373 10841, .split 2, .split 5, .split 4, .clamp,
     .ext .det 2 2 5 3 10 10 0 0 10000, .split 5, .ext .det 2 2 13 3 10 10 0 13654 9840,
     .ext .corr 2 2 13 3 10 10 0 13654 9840, .split 3, .ext .corr 2 2 13 3 3 10 0 13512 9868,
     .clamp, .ext .corr 2 2 6 3 10 10 0 13654 10000, .split 0, .ext .corr 2 2 13 3 10 10 0 0 9796,
     .ext .corr 2 2 13 3 10 10 0 0 10218]
    (by decide +kernel)

private def leafBox_64 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 88748874, 89999000,
   0, 2500250, 0, 2500250, (-134400), 1213802⟩

private theorem leafCert_64 : Certified leafBox_64 :=
  .of_steps []
    [.split 0, .split 1, .split 4, .clamp, .split 2, .split 5, .split 0,
     .int .det 1 1 5 10 10 10 0 0 9836, .ext .det 1 1 5 10 10 10 0 0 10173,
     .ext .det 1 1 5 10 10 10 0 12836 10000, .ext .det 1 1 5 10 10 10 0 0 10000, .split 5, .split 2,
     .split 3, .split 0, .split 1, .split 4, .int .det 1 1 5 10 10 5 0 0 9758, .split 5,
     .int .det 1 1 13 3 10 5 0 0 9475, .ext .det 1 1 13 10 10 5 0 13468 9475,
     .ext .det 1 1 5 10 10 5 0 0 9289, .ext .det 1 1 5 10 10 5 0 0 9789, .split 0, .split 1,
     .split 4, .clamp, .split 5, .int .det 1 1 13 3 10 10 0 0 10000,
     .ext .det 1 1 13 3 10 10 0 13092 10000, .split 2, .split 3, .split 5,
     .int .det 1 1 13 3 10 5 0 0 9715, .ext .det 1 1 13 3 10 10 0 13092 9715, .split 3, .split 5,
     .int .det 1 1 13 3 10 10 0 0 9917, .ext .det 1 1 13 3 10 10 0 13092 9917, .clamp,
     .int .det 1 1 13 3 10 10 0 0 10000, .ext .det 1 1 13 3 10 5 0 0 9836,
     .ext .det 1 1 13 3 10 10 0 0 9642, .split 1, .ext .det 1 1 13 3 10 10 0 0 10371,
     .ext .det 1 1 13 3 10 10 0 0 10000, .ext .det 1 1 13 10 10 5 0 0 9738, .split 3, .split 5,
     .split 2, .ext .det 1 1 13 10 10 5 0 13468 9621, .ext .det 1 1 13 10 10 5 0 0 9590,
     .ext .corr 1 1 13 10 10 5 0 13468 9606, .split 4, .clamp, .split 5,
     .ext .det 1 1 13 10 10 10 0 13234 10000, .ext .corr 1 1 13 10 10 10 0 13234 10000, .split 2,
     .split 5, .split 3, .ext .det 1 1 13 3 10 10 0 13092 9702, .split 5,
     .ext .det 1 1 13 3 10 10 0 13092 10000, .ext .corr 1 1 13 3 10 10 0 13092 10000, .split 5,
     .split 0, .ext .corr 1 1 13 3 10 10 0 13092 9660, .ext .corr 1 1 13 3 10 10 0 13092 10021,
     .ext .corr 1 1 13 3 10 10 0 13092 9835, .split 1, .split 0, .split 5, .split 2,
     .ext .det 1 1 13 3 10 10 0 0 9829, .ext .det 1 1 13 3 10 5 0 0 9821, .split 5, .split 3,
     .ext .det 1 1 13 10 10 5 0 0 9684, .ext .corr 1 1 14 3 10 10 0 13839 10000,
     .ext .corr 1 1 14 10 10 10 0 13981 9825, .ext .corr 1 1 13 3 10 10 0 0 10195, .split 0,
     .ext .corr 1 1 13 3 10 10 0 0 9460, .ext .corr 1 1 13 3 10 10 0 0 9817, .split 4, .clamp,
     .ext .det 1 2 5 10 10 10 0 0 9303, .split 2, .split 1, .split 3,
     .ext .det 1 2 13 10 10 5 0 0 9087, .split 4, .clamp, .ext .det 1 2 13 3 10 10 0 0 9454,
     .split 3, .ext .corr 1 2 13 3 10 10 0 0 9144, .split 3, .ext .corr 1 2 13 3 10 10 0 0 9339,
     .clamp, .ext .corr 1 2 13 3 10 10 0 0 9407, .ext .corr 1 2 13 3 10 10 0 0 8833,
     .ext .corr 1 2 13 10 10 5 0 0 9003, .split 1, .split 4, .clamp,
     .ext .det 2 1 5 10 10 10 0 0 10750, .split 2, .split 0, .split 3,
     .ext .det 2 1 13 10 10 5 0 0 10153, .split 4, .clamp, .ext .det 2 1 13 3 10 10 0 0 10577,
     .split 3, .ext .corr 2 1 13 3 10 10 0 0 10268, .split 3, .ext .corr 2 1 13 3 10 10 0 0 10515,
     .clamp, .ext .corr 2 1 13 3 10 10 0 0 10630, .ext .corr 2 1 13 3 10 10 0 0 10738,
     .ext .corr 2 1 13 10 10 5 0 0 10501, .ext .corr 2 2 13 10 10 10 0 0 10000]
    (by decide +kernel)

private def leafBox_65 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 87498750, 89999000,
   0, 2500250, 0, 2500250, 1213802, 2562007⟩

private theorem leafCert_65 : Certified leafBox_65 :=
  .of_steps []
    [.split 2, .splitAt 5 1778824, .split 4, .clamp, .split 0,
     .ext .corr 1 1 5 10 10 10 0 12836 9658, .ext .corr 2 1 5 10 10 10 0 13117 10381, .split 1,
     .split 5, .split 0, .ext .corr 1 1 13 3 3 10 0 16185 9783, .split 3,
     .ext .corr 2 1 13 10 3 10 0 13373 10389, .split 3, .ext .corr 2 1 13 3 3 10 0 13231 10659,
     .clamp, .ext .corr 2 1 13 3 10 10 0 13373 10837, .ext .unit 1 1 13 10 3 10 0 16470 10141,
     .split 3, .split 5, .ext .corr 1 2 13 10 3 10 0 13373 9262,
     .ext .unit 1 2 13 10 3 10 0 13373 9262, .split 5, .split 4, .clamp,
     .ext .corr 1 2 13 3 10 10 0 13373 9614, .split 0, .ext .corr 1 2 13 3 3 10 0 16185 9095,
     .split 2, .ext .unit 2 2 13 3 3 10 0 13512 9840, .ext .unit 2 2 13 3 10 10 0 13654 9829,
     .ext .unit 1 2 13 3 3 3 0 13088 9604, .ext .unit 1 1 13 10 3 3 0 12949 10000, .split 5,
     .split 4, .clamp, .split 5, .ext .corr 1 1 13 5 10 10 0 13468 10000,
     .ext .corr 1 1 13 5 10 10 0 13468 10000, .split 3, .split 0, .split 1, .split 5,
     .ext .corr 1 1 13 10 10 10 0 13234 9606, .ext .corr 1 1 13 10 3 10 0 13092 9606, .split 5,
     .ext .corr 1 2 13 10 10 10 0 13515 8886, .ext .unit 1 2 13 10 3 10 0 13373 8886, .split 1,
     .split 5, .ext .corr 2 1 13 10 10 10 0 13515 10336, .ext .unit 2 1 13 10 3 10 0 13373 10336,
     .ext .unit 2 2 13 10 3 10 0 0 9563, .split 0, .split 1, .split 4, .clamp, .split 5,
     .ext .corr 1 1 13 10 10 10 0 13234 10000, .ext .corr 1 1 13 10 10 10 0 13234 10000, .split 5,
     .split 3, .split 2, .ext .corr 1 1 13 10 10 10 0 13234 9702,
     .ext .corr 1 1 13 10 10 10 0 13234 9677, .split 2, .ext .corr 1 1 13 3 10 10 0 16470 10000,
     .split 5, .split 0, .ext .corr 1 1 14 10 10 10 0 13981 9815,
     .ext .corr 1 1 14 10 10 10 0 13981 10196, .ext .corr 1 1 14 10 10 10 0 13981 10000, .split 3,
     .ext .unit 1 1 14 10 10 10 0 13981 9690, .ext .unit 1 1 14 10 10 10 0 13981 10000, .split 2,
     .split 5, .split 3, .ext .corr 1 2 13 10 10 10 0 13515 9122, .clamp, .split 0,
     .ext .corr 1 2 13 3 10 10 0 13373 9049, .ext .unit 1 2 13 3 10 10 0 0 9396,
     .ext .unit 1 2 13 10 10 10 0 13515 9244, .split 3, .ext .unit 1 2 13 10 10 10 0 0 9107, .clamp,
     .ext .unit 1 2 14 10 10 10 0 0 9210, .split 1, .split 2, .split 5, .split 3,
     .ext .corr 2 1 13 10 10 10 0 13515 10650, .clamp, .split 0,
     .ext .corr 2 1 13 3 10 10 0 13373 10617, .ext .unit 2 1 13 3 10 10 0 0 11096,
     .ext .unit 2 1 13 10 10 10 0 13515 10817, .split 3, .ext .unit 2 1 13 10 10 10 0 0 10643,
     .clamp, .ext .unit 2 1 14 10 10 10 0 0 10858, .ext .unit 2 2 13 10 10 10 0 0 10000,
     .ext .unit 1 1 13 10 10 10 0 13234 10000]
    (by decide +kernel)

private def leafBox_66 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 87498750, 89999000,
   0, 2500250, 0, 2500250, (-2830936), 2570840⟩

private theorem leafCert_66 : Certified leafBox_66 :=
  .of_steps []
    [.split 2, .clamp, .split 1, .split 5, .split 5, .split 3, .ext .unit 1 2 10 3 5 5 13209 0 8706,
     .clamp, .ext .unit 1 2 5 2 5 5 13287 0 8761, .split 0, .split 5, .split 5,
     .ext .corr 1 2 5 3 5 5 13444 0 8510, .split 3, .ext .det 1 2 10 3 10 5 12975 0 8407, .clamp,
     .ext .det 1 2 5 2 10 10 12818 0 8439, .ext .det 1 2 5 3 10 10 0 0 8510,
     .ext .corr 2 2 5 3 10 10 0 0 9166, .split 0, .split 5, .split 2, .split 4, .clamp,
     .ext .det 1 2 5 10 10 10 0 0 8551, .split 1, .split 0, .split 5,
     .ext .det 1 0 5 3 10 10 0 0 8333, .split 5, .split 5, .ext .det 1 0 5 3 10 10 0 0 8333,
     .ext .det 1 0 5 3 3 10 0 12870 8333, .split 3, .ext .corr 1 0 5 3 3 10 0 12870 8237,
     .ext .corr 1 0 13 3 10 10 0 13411 8500, .ext .corr 1 0 5 3 10 10 0 0 8628,
     .ext .corr 1 2 5 3 10 10 0 0 8063, .ext .corr 1 2 5 3 10 10 0 0 8509, .split 5, .split 4,
     .clamp, .ext .corr 1 2 5 10 10 10 0 13117 8551, .split 5, .split 3,
     .ext .corr 1 2 13 10 3 10 0 13373 8162, .split 3, .ext .corr 1 2 13 3 3 10 0 13231 8340,
     .clamp, .split 2, .ext .corr 1 2 13 3 3 3 0 13088 8394, .ext .unit 1 2 13 3 10 10 0 0 8382,
     .ext .unit 1 2 13 3 3 10 0 13231 8263, .ext .unit 1 2 13 10 3 3 0 13231 8510, .split 2,
     .split 3, .ext .unit 2 2 5 10 3 10 0 0 9044, .clamp, .ext .unit 2 2 13 3 10 10 0 0 9125,
     .ext .unit 2 2 13 4 10 10 0 0 9165, .ext .unit 1 3 5 3 4 10 0 0 7939,
     .ext .unit 1 3 5 3 5 5 0 0 8382]
    (by decide +kernel)

private def leafBox_67 : BoxI :=
  ⟨95710000, 97140000, 94280000, 97140000, 87498750, 89999000,
   0, 2500250, 0, 2500250, (-2830936), 2571100⟩

private theorem leafCert_67 : Certified leafBox_67 :=
  .of_steps []
    [.split 1, .split 2, .clamp, .split 0, .split 5, .split 5, .split 3,
     .ext .unit 2 1 10 3 5 5 13209 0 11149, .clamp, .ext .unit 2 1 5 2 5 5 13287 0 11414, .split 1,
     .split 5, .split 5, .ext .corr 2 1 5 3 5 5 13444 0 11750, .split 3,
     .ext .det 2 1 10 3 10 5 12975 0 11553, .clamp, .ext .det 2 1 5 2 10 10 12818 0 11850,
     .ext .det 2 1 5 3 10 10 0 0 11750, .ext .corr 2 2 5 3 10 10 0 0 10909, .split 1, .split 5,
     .split 2, .split 4, .clamp, .ext .det 2 1 5 10 10 10 0 0 11695, .split 0, .split 1, .split 5,
     .ext .det 0 1 5 3 10 10 0 0 11445, .split 5, .split 2, .ext .det 0 1 5 3 3 10 0 0 11448,
     .ext .det 0 1 5 3 10 10 0 0 11442, .ext .corr 0 1 13 3 3 10 0 13268 11445,
     .ext .corr 0 1 5 3 10 10 0 0 11043, .ext .corr 2 1 5 3 10 10 0 0 11795,
     .ext .corr 2 1 5 3 10 10 0 0 11753, .split 5, .split 4, .clamp,
     .ext .corr 2 1 5 10 10 10 0 13117 11695, .split 5, .split 3,
     .ext .corr 2 1 13 10 3 10 0 13373 11312, .split 3, .ext .corr 2 1 13 3 3 10 0 13231 11657,
     .clamp, .split 2, .ext .corr 2 1 13 3 3 3 0 13088 11913, .ext .unit 2 1 13 3 10 10 0 0 11931,
     .ext .unit 2 1 13 3 3 10 0 13231 11505, .ext .unit 2 1 13 10 3 3 0 13231 11750, .split 2,
     .split 3, .ext .unit 2 2 5 10 3 10 0 0 10734, .clamp, .ext .unit 2 2 13 3 10 10 0 0 10959,
     .ext .unit 2 2 13 4 10 10 0 0 10911, .ext .unit 3 1 5 3 4 10 0 0 12597,
     .ext .unit 3 1 5 3 5 5 0 0 11930, .ext .unit 3 3 5 3 4 10 0 0 10000]
    (by decide +kernel)

private def leafBox_68 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-2805794), (-284692)⟩

private theorem leafCert_68 : Certified leafBox_68 :=
  .of_steps []
    [.split 1, .split 5, .split 4, .ext .unit 1 2 5 2 10 13 13451 0 7696,
     .ext .unit 1 2 5 1 10 13 13384 0 6166, .split 0, .split 4, .split 2, .split 5, .split 5,
     .split 3, .ext .corr 1 2 5 2 10 5 13053 0 7364, .ext .corr 1 2 5 1 10 5 12986 0 7606, .split 3,
     .ext .corr 1 2 5 2 3 5 12910 0 7364, .ext .corr 1 2 5 2 10 5 13053 0 7606, .split 3, .split 0,
     .ext .det 1 2 5 2 3 5 0 0 7238, .ext .det 1 2 5 2 3 5 0 0 7498,
     .ext .det 1 2 13 2 10 5 0 0 7606, .split 2, .split 4, .ext .corr 1 2 5 2 10 5 0 0 7660,
     .ext .unit 1 2 13 2 10 5 0 0 7087, .ext .unit 1 2 13 2 10 5 0 0 7351, .split 2, .split 1,
     .split 5, .split 4, .split 3, .ext .unit 1 0 5 2 3 13 13346 0 6625,
     .ext .corr 1 0 13 1 10 5 13422 0 6844, .ext .unit 1 0 13 1 3 13 13678 0 5799, .split 4,
     .split 3, .ext .det 1 0 13 2 3 13 0 0 6625, .ext .det 1 0 13 1 3 5 0 0 6844,
     .ext .corr 1 0 13 1 3 13 0 0 5799, .split 3, .ext .unit 1 2 13 2 3 13 0 0 5669,
     .ext .unit 1 2 13 1 3 5 0 0 5854, .split 3, .ext .unit 1 2 13 2 3 13 0 0 5736,
     .ext .unit 1 2 13 1 10 13 0 0 5936, .split 4, .split 3, .ext .unit 2 2 5 2 3 5 0 0 7900,
     .ext .unit 2 2 13 2 10 5 0 0 8206, .ext .unit 2 2 13 2 3 13 0 0 6442, .split 4,
     .ext .unit 1 3 5 2 10 5 0 0 6690, .ext .unit 1 3 13 1 3 13 0 0 4887]
    (by decide +kernel)

private def leafBox_69 : BoxI :=
  ⟨94280000, 95710000, 95710000, 96425000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-284692), 2235973⟩

private theorem leafCert_69 : Certified leafBox_69 :=
  .of_steps []
    [.split 0, .split 4, .split 5, .split 3, .split 2, .split 1, .split 2, .split 4,
     .ext .det 1 0 5 3 3 5 0 0 7842, .ext .corr 1 0 13 2 3 5 0 0 7330,
     .ext .corr 1 0 13 3 3 5 0 0 7565, .ext .corr 1 2 13 3 3 5 0 0 7138,
     .ext .corr 1 2 13 3 3 5 0 0 7280, .split 2, .split 5, .split 0,
     .ext .det 1 2 13 2 3 10 0 0 7468, .ext .det 1 2 13 2 3 10 0 0 7752, .split 1, .split 0,
     .split 4, .split 5, .ext .det 1 0 13 2 3 10 0 0 7941, .ext .corr 1 0 13 2 3 10 0 13112 7941,
     .split 2, .split 5, .ext .corr 1 0 13 2 3 10 0 0 7429, .split 3,
     .ext .corr 1 0 13 2 3 10 0 0 7348, .ext .corr 1 0 13 2 3 10 0 13112 7527,
     .ext .corr 1 0 13 2 3 10 0 0 7386, .split 4, .ext .corr 1 0 13 2 3 10 0 0 8238,
     .ext .corr 1 0 13 2 3 10 0 0 7693, .split 4, .ext .corr 1 2 13 2 3 10 0 0 7635,
     .ext .corr 1 2 13 2 3 10 0 0 7067, .split 4, .ext .corr 1 2 13 3 10 10 0 0 7813,
     .ext .unit 1 2 13 2 3 5 0 0 7216, .split 5, .split 3, .split 5, .split 4,
     .ext .corr 1 2 13 3 3 10 0 13231 7582, .split 2, .ext .corr 1 2 13 3 2 5 0 13309 7078,
     .ext .unit 1 2 13 3 3 5 0 0 6972, .ext .unit 1 2 13 3 3 10 0 13231 7324, .splitAt 5 1281376,
     .split 2, .split 4, .split 3, .ext .corr 1 2 13 3 3 10 0 13231 7775,
     .ext .unit 1 2 13 2 3 10 0 13074 7972, .ext .unit 1 2 13 2 3 10 0 13074 7311, .split 4,
     .split 1, .ext .corr 1 0 13 3 3 10 0 0 8037, .ext .unit 1 2 13 3 3 10 0 0 7582,
     .ext .unit 1 2 14 3 3 10 0 0 7216, .ext .unit 1 2 13 3 3 10 0 13231 7572,
     .ext .unit 1 2 13 3 3 10 0 13231 7414, .clamp, .split 2, .split 3, .split 1, .split 0,
     .splitAt 5 806462, .split 4, .ext .corr 1 0 13 2 3 5 0 0 6505,
     .ext .corr 1 0 13 2 2 5 0 0 5618, .split 4, .ext .unit 1 0 13 3 2 5 0 13346 6505,
     .ext .unit 1 0 13 2 2 5 0 13190 5618, .ext .unit 1 0 13 2 2 5 0 0 6332,
     .ext .unit 1 2 13 2 2 5 0 0 5669, .clamp, .split 1, .split 0, .split 4, .split 2,
     .splitAt 5 641726, .ext .corr 1 0 13 2 3 5 0 0 6747, .split 4, .split 3,
     .ext .unit 1 0 13 2 3 10 0 13112 6860, .ext .unit 1 0 14 2 3 10 0 13859 7027,
     .ext .unit 1 0 14 2 3 10 0 13859 6547, .ext .unit 1 0 13 2 3 5 0 0 6677, .splitAt 5 655418,
     .split 4, .ext .corr 1 0 13 2 3 5 0 0 6052, .ext .unit 1 0 13 1 3 5 0 0 5522,
     .ext .unit 1 0 14 2 2 5 0 13937 5798, .split 4, .ext .unit 1 0 13 2 3 5 0 0 6981,
     .ext .unit 1 0 14 2 3 5 0 0 6047, .ext .unit 1 2 13 2 3 5 0 0 5854, .split 4,
     .ext .unit 1 2 13 2 3 5 0 0 6288, .ext .unit 1 2 14 2 3 5 0 0 5245, .split 4, .split 3,
     .ext .unit 2 2 13 3 3 5 0 0 7900, .splitAt 5 851840, .ext .unit 2 2 13 2 10 10 0 0 8206,
     .ext .unit 2 2 13 3 3 10 0 0 8206, .ext .unit 2 2 13 2 3 5 0 0 6442]
    (by decide +kernel)

private def leafBox_70 : BoxI :=
  ⟨94280000, 95710000, 96425000, 97140000, 87498750, 88748874,
   0, 2500250, 2500250, 5000500, (-284692), 2235973⟩

private theorem leafCert_70 : Certified leafBox_70 :=
  .of_steps []
    [.split 4, .split 0, .ext .unit 1 3 13 3 3 10 0 0 6441, .ext .unit 2 3 13 3 3 10 0 0 6967,
     .ext .unit 1 3 13 2 3 5 0 0 4887]
    (by decide +kernel)

private def leafBox_71 : BoxI :=
  ⟨94280000, 95710000, 95710000, 97140000, 88748874, 89999000,
   0, 2500250, 2500250, 5000500, (-2830936), 2348769⟩

private theorem leafCert_71 : Certified leafBox_71 :=
  .of_steps []
    [.clamp, .split 1, .split 2, .split 4, .ext .unit 1 2 13 3 4 5 0 0 7562,
     .ext .unit 1 2 13 2 3 13 0 0 5806, .ext .unit 1 2 13 3 4 13 0 0 6630,
     .ext .unit 1 3 13 2 4 11 0 0 5569]
    (by decide +kernel)

private def leafBox_72 : BoxI :=
  ⟨95710000, 97140000, 95710000, 97140000, 87498750, 89999000,
   0, 2500250, 2500250, 5000500, (-2830936), 2354028⟩

private theorem leafCert_72 : Certified leafBox_72 :=
  .of_steps []
    [.split 2, .ext .unit 3 3 13 2 3 5 0 0 7856, .ext .unit 3 3 13 2 4 11 0 0 7504]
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
   ⟨leafBox_72, leafCert_72⟩]

/-- Certified intermediate sub-box 4.0 of the 6D Gram domain. -/
@[expose] def midBox4b0 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 82498250, 84998500,
   2500250, 5000500, 0, 5000500, (-2526876), 1708836⟩

theorem midCert_4_0 : Certified midBox4b0 :=
  .of_steps localSubs
    [.sub 0]
    (by decide +kernel)

/-- Certified intermediate sub-box 4.1 of the 6D Gram domain. -/
@[expose] def midBox4b1 : BoxI :=
  ⟨97140000, 100000000, 94280000, 100000000, 79998000, 84998500,
   0, 5000500, 0, 5000500, (-2573035), 1749495⟩

theorem midCert_4_1 : Certified midBox4b1 :=
  .of_steps localSubs
    [.clamp, .split 1, .clamp, .split 2, .clamp, .split 3, .clamp, .split 0, .clamp, .split 4,
     .clamp, .split 1, .sub 1, .clamp, .splitAt 2 81248124, .sub 2, .clamp, .split 0, .clamp,
     .split 1, .sub 3, .clamp, .splitAt 3 1250124, .clamp, .splitAt 4 1250124, .sub 4, .sub 5,
     .sub 6, .sub 7, .sub 8, .sub 9, .sub 10, .clamp, .split 4, .clamp, .split 0, .clamp, .split 1,
     .clamp, .split 0, .sub 11, .sub 12, .clamp, .split 0, .sub 13, .sub 14, .sub 15, .clamp,
     .split 0, .clamp, .split 3, .clamp, .split 1, .clamp, .split 0, .clamp, .splitAt 5 (-191196),
     .sub 16, .sub 17, .sub 18, .clamp, .split 0, .clamp, .splitAt 2 83748374, .sub 19, .sub 20,
     .sub 21, .sub 22, .sub 23, .clamp, .split 2, .clamp, .split 3, .clamp, .split 0, .clamp,
     .split 1, .sub 24, .sub 25, .sub 26, .sub 27, .sub 28]
    (by decide +kernel)

/-- Certified intermediate sub-box 4.2 of the 6D Gram domain. -/
@[expose] def midBox4b2 : BoxI :=
  ⟨94280000, 95710000, 94280000, 95710000, 84998500, 87498750,
   0, 2500250, 0, 2500250, (-2393706), 2134796⟩

theorem midCert_4_2 : Certified midBox4b2 :=
  .of_steps localSubs
    [.clamp, .splitAt 2 86248624, .clamp, .split 0, .sub 29, .clamp, .split 1, .sub 30, .clamp,
     .splitAt 4 1250124, .clamp, .split 2, .sub 31, .clamp, .split 0, .sub 32, .clamp, .split 1,
     .sub 33, .clamp, .split 4, .sub 34, .clamp, .splitAt 2 85936092, .sub 35, .sub 36, .clamp,
     .splitAt 3 1250124, .clamp, .split 2, .sub 37, .clamp, .split 0, .sub 38, .clamp, .split 1,
     .sub 39, .clamp, .splitAt 4 1875186, .clamp, .splitAt 2 85936092, .sub 40, .sub 41, .sub 42,
     .clamp, .split 2, .sub 43, .clamp, .splitAt 4 1875186, .sub 44, .sub 45, .clamp,
     .splitAt 5 (-23138), .clamp, .splitAt 5 (-1054992), .sub 46, .splitAt 5 (-539064), .sub 47,
     .splitAt 4 1250124, .sub 48, .splitAt 3 1250124, .sub 49, .sub 50, .clamp, .splitAt 5 1009404,
     .splitAt 4 1250124, .sub 51, .splitAt 3 1250124, .sub 52, .splitAt 5 493132, .split 0, .sub 53,
     .sub 54, .sub 55, .sub 56]
    (by decide +kernel)

/-- Certified intermediate sub-box 4.3 of the 6D Gram domain. -/
@[expose] def midBox4b3 : BoxI :=
  ⟨94280000, 97140000, 94280000, 97140000, 87498750, 89999000,
   0, 5000500, 0, 2500250, (-2830936), 2581413⟩

theorem midCert_4_3 : Certified midBox4b3 :=
  .of_steps localSubs
    [.clamp, .split 0, .clamp, .split 1, .clamp, .splitAt 5 (-134400), .split 5, .sub 57,
     .splitAt 2 88748874, .sub 58, .sub 59, .clamp, .splitAt 5 1213802, .splitAt 2 88748874,
     .splitAt 4 1250124, .sub 60, .splitAt 5 539700, .splitAt 3 1250124, .sub 61, .sub 62, .sub 63,
     .sub 64, .sub 65, .sub 66, .sub 67]
    (by decide +kernel)

/-- Certified intermediate sub-box 4.4 of the 6D Gram domain. -/
@[expose] def midBox4b4 : BoxI :=
  ⟨94280000, 97140000, 95710000, 97140000, 87498750, 89999000,
   0, 2500250, 2500250, 5000500, (-2830936), 2460522⟩

theorem midCert_4_4 : Certified midBox4b4 :=
  .of_steps localSubs
    [.clamp, .split 0, .clamp, .splitAt 2 88748874, .clamp, .splitAt 5 (-284692), .sub 68, .clamp,
     .split 1, .sub 69, .sub 70, .sub 71, .sub 72]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
