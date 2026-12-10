/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData0
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData1
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData2
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData3
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData4
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData5
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData6
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertData7

/-!
# Top-level certificate assembly for `rootBoxI`

Combines the eight independent certificate shards `CertData0`..`CertData7`
into a single subdivision proof for `rootBoxI`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.rootBoxI_certified`:
  `rootBoxI` is `Certified`, by a subdivision proof that refers to the intermediate sub-boxes.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def topSubs : List { c : BoxI // Certified c } :=
  [⟨midBox3b0, midCert_3_0⟩, ⟨midBox7b0, midCert_7_0⟩, ⟨midBox7b1, midCert_7_1⟩,
   ⟨midBox5b0, midCert_5_0⟩, ⟨midBox4b0, midCert_4_0⟩, ⟨midBox2b0, midCert_2_0⟩,
   ⟨midBox4b1, midCert_4_1⟩, ⟨midBox7b2, midCert_7_2⟩, ⟨midBox2b1, midCert_2_1⟩,
   ⟨midBox2b2, midCert_2_2⟩, ⟨midBox4b2, midCert_4_2⟩, ⟨midBox0b0, midCert_0_0⟩,
   ⟨midBox1b0, midCert_1_0⟩, ⟨midBox7b3, midCert_7_3⟩, ⟨midBox6b0, midCert_6_0⟩,
   ⟨midBox6b1, midCert_6_1⟩, ⟨midBox0b1, midCert_0_1⟩, ⟨midBox1b1, midCert_1_1⟩,
   ⟨midBox4b3, midCert_4_3⟩, ⟨midBox3b1, midCert_3_1⟩, ⟨midBox6b2, midCert_6_2⟩,
   ⟨midBox5b1, midCert_5_1⟩, ⟨midBox1b2, midCert_1_2⟩, ⟨midBox4b4, midCert_4_4⟩,
   ⟨midBox0b2, midCert_0_2⟩, ⟨midBox0b3, midCert_0_3⟩, ⟨midBox5b2, midCert_5_2⟩,
   ⟨midBox2b3, midCert_2_3⟩, ⟨midBox1b3, midCert_1_3⟩, ⟨midBox2b4, midCert_2_4⟩,
   ⟨midBox7b4, midCert_7_4⟩, ⟨midBox3b2, midCert_3_2⟩, ⟨midBox3b3, midCert_3_3⟩,
   ⟨midBox2b5, midCert_2_5⟩, ⟨midBox6b3, midCert_6_3⟩, ⟨midBox3b4, midCert_3_4⟩,
   ⟨midBox3b5, midCert_3_5⟩, ⟨midBox2b6, midCert_2_6⟩, ⟨midBox5b3, midCert_5_3⟩,
   ⟨midBox1b4, midCert_1_4⟩, ⟨midBox7b5, midCert_7_5⟩, ⟨midBox1b5, midCert_1_5⟩,
   ⟨midBox7b6, midCert_7_6⟩]

theorem rootBoxI_certified : Certified rootBoxI :=
  .of_steps topSubs
    [.split 2, .clamp, .split 2, .clamp, .split 3, .clamp, .split 4, .clamp, .split 0, .clamp,
     .split 1, .clamp, .split 2, .sub 0, .clamp, .split 3, .clamp, .split 4, .clamp, .split 0,
     .sub 1, .sub 2, .sub 3, .sub 4, .sub 5, .sub 6, .sub 7, .sub 8, .clamp, .split 5, .sub 9,
     .clamp, .split 0, .clamp, .split 1, .clamp, .split 3, .clamp, .split 4, .clamp, .split 2,
     .clamp, .split 4, .clamp, .split 0, .clamp, .split 1, .sub 10, .sub 11, .sub 12, .clamp,
     .split 3, .clamp, .split 1, .clamp, .split 0, .sub 13, .sub 14, .sub 15, .clamp, .split 0,
     .sub 16, .sub 17, .clamp, .split 4, .sub 18, .clamp, .split 3, .clamp, .split 1, .clamp,
     .split 0, .clamp, .split 5, .sub 19, .clamp, .splitAt 2 88748874, .sub 20, .sub 21, .sub 22,
     .sub 23, .clamp, .split 0, .clamp, .split 1, .clamp, .splitAt 5 (-378908), .sub 24, .clamp,
     .splitAt 2 88748874, .clamp, .splitAt 4 3750374, .sub 25, .clamp, .splitAt 3 3750374, .sub 26,
     .sub 27, .sub 28, .sub 29, .sub 30, .clamp, .split 2, .sub 31, .sub 32, .sub 33, .sub 34,
     .sub 35, .split 2, .clamp, .split 5, .sub 36, .split 0, .split 1, .split 3, .split 4, .sub 37,
     .sub 38, .sub 39, .sub 40, .sub 41, .sub 42]
    (by decide +kernel)

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
