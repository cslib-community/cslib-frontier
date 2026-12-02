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
into a single top-level witness discharging `rootBoxI`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Cert.rootBoxI_certified`:
  `rootBoxI` is discharged into `Certified2` sub-boxes.
-/

public section

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Cert

private def topSubs : SubTree :=
  .node 21
  (.node 10
  (.node 5
  (.node 2
  (.node 1
  (.leaf 0 midBox3b0)
  (.leaf 1 midBox7b0))
  (.node 3
  (.leaf 2 midBox7b1)
  (.node 4
  (.leaf 3 midBox5b0)
  (.leaf 4 midBox4b0))))
  (.node 7
  (.node 6
  (.leaf 5 midBox2b0)
  (.leaf 6 midBox4b1))
  (.node 8
  (.leaf 7 midBox7b2)
  (.node 9
  (.leaf 8 midBox2b1)
  (.leaf 9 midBox2b2)))))
  (.node 15
  (.node 12
  (.node 11
  (.leaf 10 midBox4b2)
  (.leaf 11 midBox0b0))
  (.node 13
  (.leaf 12 midBox1b0)
  (.node 14
  (.leaf 13 midBox7b3)
  (.leaf 14 midBox6b0))))
  (.node 18
  (.node 16
  (.leaf 15 midBox6b1)
  (.node 17
  (.leaf 16 midBox0b1)
  (.leaf 17 midBox1b1)))
  (.node 19
  (.leaf 18 midBox4b3)
  (.node 20
  (.leaf 19 midBox3b1)
  (.leaf 20 midBox6b2))))))
  (.node 32
  (.node 26
  (.node 23
  (.node 22
  (.leaf 21 midBox5b1)
  (.leaf 22 midBox1b2))
  (.node 24
  (.leaf 23 midBox4b4)
  (.node 25
  (.leaf 24 midBox0b2)
  (.leaf 25 midBox0b3))))
  (.node 29
  (.node 27
  (.leaf 26 midBox5b2)
  (.node 28
  (.leaf 27 midBox2b3)
  (.leaf 28 midBox1b3)))
  (.node 30
  (.leaf 29 midBox2b4)
  (.node 31
  (.leaf 30 midBox7b4)
  (.leaf 31 midBox3b2)))))
  (.node 37
  (.node 34
  (.node 33
  (.leaf 32 midBox3b3)
  (.leaf 33 midBox2b5))
  (.node 35
  (.leaf 34 midBox6b3)
  (.node 36
  (.leaf 35 midBox3b4)
  (.leaf 36 midBox3b5))))
  (.node 40
  (.node 38
  (.leaf 37 midBox2b6)
  (.node 39
  (.leaf 38 midBox5b3)
  (.leaf 39 midBox1b4)))
  (.node 41
  (.leaf 40 midBox7b5)
  (.node 42
  (.leaf 41 midBox1b5)
  (.leaf 42 midBox7b6))))))

private theorem topSubs_ok : SubTreeAll Certified2 topSubs :=
  ⟨⟨⟨⟨⟨midCert_3_0,
  midCert_7_0⟩,
  ⟨midCert_7_1,
  ⟨midCert_5_0,
  midCert_4_0⟩⟩⟩,
  ⟨⟨midCert_2_0,
  midCert_4_1⟩,
  ⟨midCert_7_2,
  ⟨midCert_2_1,
  midCert_2_2⟩⟩⟩⟩,
  ⟨⟨⟨midCert_4_2,
  midCert_0_0⟩,
  ⟨midCert_1_0,
  ⟨midCert_7_3,
  midCert_6_0⟩⟩⟩,
  ⟨⟨midCert_6_1,
  ⟨midCert_0_1,
  midCert_1_1⟩⟩,
  ⟨midCert_4_3,
  ⟨midCert_3_1,
  midCert_6_2⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨midCert_5_1,
  midCert_1_2⟩,
  ⟨midCert_4_4,
  ⟨midCert_0_2,
  midCert_0_3⟩⟩⟩,
  ⟨⟨midCert_5_2,
  ⟨midCert_2_3,
  midCert_1_3⟩⟩,
  ⟨midCert_2_4,
  ⟨midCert_7_4,
  midCert_3_2⟩⟩⟩⟩,
  ⟨⟨⟨midCert_3_3,
  midCert_2_5⟩,
  ⟨midCert_6_3,
  ⟨midCert_3_4,
  midCert_3_5⟩⟩⟩,
  ⟨⟨midCert_2_6,
  ⟨midCert_5_3,
  midCert_1_4⟩⟩,
  ⟨midCert_7_5,
  ⟨midCert_1_5,
  midCert_7_6⟩⟩⟩⟩⟩⟩

private def topCertificate : Certificate :=
  .split 2 89999000
    (.clamp
      (.split 2 84998500
        (.clamp
          (.split 3 5000500
            (.clamp
              (.split 4 5000500
                (.clamp
                  (.split 0 97140000
                    (.clamp
                      (.split 1 97140000
                        (.clamp
                          (.split 2 82498250
                            (.subbox 0)
                            (.clamp
                              (.split 3 2500250
                                (.clamp
                                  (.split 4 2500250
                                    (.clamp
                                      (.split 0 95710000
                                        (.subbox 1)
                                        (.subbox 2)))
                                    (.subbox 3)))
                                (.subbox 4)))))
                        (.subbox 5)))
                    (.subbox 6)))
                (.subbox 7)))
            (.subbox 8)))
        (.clamp
          (.split 5 (-2830936)
            (.subbox 9)
            (.clamp
              (.split 0 97140000
                (.clamp
                  (.split 1 97140000
                    (.clamp
                      (.split 3 5000500
                        (.clamp
                          (.split 4 5000500
                            (.clamp
                              (.split 2 87498750
                                (.clamp
                                  (.split 4 2500250
                                    (.clamp
                                      (.split 0 95710000
                                        (.clamp
                                          (.split 1 95710000
                                            (.subbox 10)
                                            (.subbox 11)))
                                        (.subbox 12)))
                                    (.clamp
                                      (.split 3 2500250
                                        (.clamp
                                          (.split 1 95710000
                                            (.clamp
                                              (.split 0 95710000
                                                (.subbox 13)
                                                (.subbox 14)))
                                            (.subbox 15)))
                                        (.clamp
                                          (.split 0 95710000
                                            (.subbox 16)
                                            (.subbox 17)))))))
                                (.clamp
                                  (.split 4 2500250
                                    (.subbox 18)
                                    (.clamp
                                      (.split 3 2500250
                                        (.clamp
                                          (.split 1 95710000
                                            (.clamp
                                              (.split 0 95710000
                                                (.clamp
                                                  (.split 5 (-194308)
                                                    (.subbox 19)
                                                    (.clamp
                                                      (.split 2 88748874
                                                        (.subbox 20)
                                                        (.subbox 21)))))
                                                (.subbox 22)))
                                            (.subbox 23)))
                                        (.clamp
                                          (.split 0 95710000
                                            (.clamp
                                              (.split 1 95710000
                                                (.clamp
                                                  (.split 5 (-378908)
                                                    (.subbox 24)
                                                    (.clamp
                                                      (.split 2 88748874
                                                        (.clamp
                                                          (.split 4 3750374
                                                            (.subbox 25)
                                                            (.clamp
                                                              (.split 3 3750374
                                                                (.subbox 26)
                                                                (.subbox 27)))))
                                                        (.subbox 28)))))
                                                (.subbox 29)))
                                            (.subbox 30)))))))))
                            (.clamp
                              (.split 2 87498750
                                (.subbox 31)
                                (.subbox 32)))))
                        (.subbox 33)))
                    (.subbox 34)))
                (.subbox 35)))))))
    (.split 2 94999500
      (.clamp
        (.split 5 (-3570500)
          (.subbox 36)
          (.split 0 97140000
            (.split 1 97140000
              (.split 3 5000500
                (.split 4 5000500
                  (.subbox 37)
                  (.subbox 38))
                (.subbox 39))
              (.subbox 40))
            (.subbox 41))))
      (.subbox 42))

theorem rootBoxI_certified :
    ∃ (subs : SubTree) (p : Certificate),
      SubTreeAll Certified2 subs ∧ checkBox subs p rootBoxI = true :=
  ⟨topSubs, topCertificate, topSubs_ok, by decide⟩

end Cslib.Circuits.Frontier.Gaussian.PairBound.Cert
