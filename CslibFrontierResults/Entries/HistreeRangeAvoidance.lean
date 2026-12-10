/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.S2P.Histree
import CslibFrontier.Computability.Complexity.Classes.S2P.RangeAvoidance
import CslibFrontier.Computability.Complexity.Classes.L2P.HistreeOrder

/-!
# Collected results: two-tree `Histree` Range Avoidance in `sv-FS₂P` and `LOP` (`Li2024`,
`KortenPitassi2024`)
-/

register_result "li-range-avoidance-sv-fs2p" where
  title := "Li: Cook–Levin-free two-tree Histree Range Avoidance in single-valued FS₂P"
  topic := "search problems"
  sources := [
    { paper := Li2024,
      theorem := "Single-valued FS₂P Range Avoidance via succinct GGM Histree descriptions",
      locator := "Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC \
        2024), pp. 2000–2007, DOI 10.1145/3618260.3649615; arXiv:2310.17762" }
  ]
  theorems := [
    Cslib.Complexity.rangeAvoidance_sv_FS2P,
    Cslib.Complexity.avoidSelectBits_spec,
    Cslib.Complexity.computableInPolyTime_avoidSelectBits
  ]
  corollaries := [
    Cslib.Complexity.selectDesc_honest,
    Cslib.Complexity.computableInPolyTime_selectDesc
  ]
  review := .recorded
  reviewNote := "Not yet checked against the primary source by a non-author."
  scope := "Unconditional polynomial-time deterministic symmetric selector \
    (avoidCircuitSelector, avoidSelectBits) for multi-output fan-in-two De Morgan circuits \
    C : {0, 1}^N → {0, 1}^{2N} (1 ≤ N). Uses two stacked height-4N GGM Histree selectors \
    (S2P.Histree) without Cook–Levin, CNF formulas, or randomness: for every length-doubling \
    circuit C, there exist a polynomial-length witness w* and a canonical non-image \
    y* ∉ Range(C) selected symmetrically against every challenger w' of the same length. \
    Formalizes the single-valued FS₂P Range Avoidance endpoint; downstream S₂E circuit lower \
    bounds of Li2024 are not formalized in this module."

register_result "korten-pitassi-two-tree-histree-linear-order" where
  title := "Korten–Pitassi: polynomial-time strict linear ordering for Range Avoidance via \
    two-tree Histree"
  topic := "search problems"
  sources := [
    { paper := KortenPitassi2024,
      theorem := "Polynomial-time strict linear order reducing Range Avoidance to LOP",
      locator := "2024 IEEE 65th Annual Symposium on Foundations of Computer Science (FOCS), \
        pp. 1388–1407, DOI 10.1109/FOCS61266.2024.00089; ECCC Report TR24-076" },
    { paper := Li2024,
      theorem := "Two-tree GGM Histree framework",
      locator := "Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC \
        2024), pp. 2000–2007, DOI 10.1145/3618260.3649615; arXiv:2310.17762" }
  ]
  theorems := [
    Cslib.Complexity.isStrictLinearOrder_twoTreeOrderLt,
    Cslib.Complexity.twoTreeExtract_min_spec,
    Cslib.Complexity.computableInPolyTime_twoTreeOrderLt,
    Cslib.Complexity.computableInPolyTime_twoTreeExtract
  ]
  corollaries := [
    Cslib.Complexity.isStrictLinearOrder_histreeBitsLt,
    Cslib.Complexity.exists_unique_min_of_isStrictLinearOrder
  ]
  review := .recorded
  reviewNote := "Not yet checked against the primary source by a non-author."
  scope := "Constructs a polynomial-time strict linear order twoTreeOrderLt on fixed-width \
    avoidWitnessLen N bit strings and a polynomial-time extractor twoTreeExtract for any \
    polynomial-time length-doubling map C : {0, 1}^N → {0, 1}^{2N} (1 ≤ N), proving that \
    twoTreeOrderLt is a strict linear order whose unique minimum extracts a 2N-bit string \
    outside Range(C). Formalizes the positive LOP reduction step for weak range avoidance \
    (factor 2 stretch); the separate depth-3 AC⁰ lower bound for strong range avoidance in \
    KortenPitassi2024 is not formalized here."
