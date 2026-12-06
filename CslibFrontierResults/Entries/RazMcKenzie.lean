/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
import CslibFrontier.Computability.Circuit.Monotone.PolyTimeDepthHierarchy

/-!
# Collected results: Raz–McKenzie monotone NC hierarchy and `mNC ⊊ mP/poly`
-/

register_result "monotone-nc-hierarchy" where
  title := "Raz–McKenzie: strict monotone NC depth hierarchy and separation mNC ⊊ mP/poly"
  topic := "circuit complexity"
  sources := [
    { paper := RazMcKenzie1999,
      theorem := unverified,
      locator := unverified },
    { paper := GoosPitassiWatson2018,
      theorem := "Theorem 3",
      locator := "SIAM J. Comput. 47(6):2435–2450, Theorem 3 (index-gadget lifting precursor)" },
    { paper := ChattopadhyayFilmusKorothMeirPitassi2021,
      theorem := unverified,
      locator := "arXiv:1904.13056v4, Lemma 3.9 and Section 4.1 (low-discrepancy lifting route; \
        main theorem locator unverified)" }
  ]
  theorems := [
    Cslib.Circuits.Monotone.MonotoneNC_ssubset_succ,
    Cslib.Circuits.Monotone.MonotoneNCAll_ssubset_MonotonePPoly
  ]
  corollaries := [
    Cslib.Circuits.Monotone.poly_depth_lower_monotonePolyLang,
    Cslib.Circuits.Monotone.exp_formulaSize_lower_monotonePolyLang,
    Cslib.Circuits.Monotone.le_mul_depth_of_computes_pyramidPebbleFn,
    Cslib.Circuits.Monotone.two_pow_lt_leafSize_pyramidPebbleFn
  ]
  review := .recorded
  scope := "Over the fan-in-two monotone basis Monotone.signature (constants, binary AND, binary \
    OR), MonotoneNC i is non-uniform mNC^i (polynomially bounded size, depth O((⌊log₂ n⌋ + 1)^i)), \
    MonotoneNCAll is ⋃ i, MonotoneNC i, and MonotonePPoly is non-uniform polynomial-size monotone \
    circuits. MonotoneNC_ssubset_succ proves MonotoneNC i ⊂ MonotoneNC (i + 1) for every i : ℕ \
    (including i = 0; Raz–McKenzie state i ≥ 1), and MonotoneNCAll_ssubset_MonotonePPoly proves \
    MonotoneNCAll ⊂ MonotonePPoly, witnessed by linear-size monotone circuits (≤ 3 * n + 1 gates) \
    requiring polynomial depth n ≤ C.depth ^ 12291 (poly_depth_lower_monotonePolyLang) and \
    exponential monotone formula leaf size 2 ^ (2 ^ t - 1) < F.leafSize \
    (exp_formulaSize_lower_monotonePolyLang) on infinitely many slices even for unbounded-size \
    circuits. Instead of Raz–McKenzie's DART/Gen index-gadget lifting, the proof lifts \
    PebblingSearch (pyramid h) with the inner-product-mod-2 low-discrepancy gadget via \
    BitStringLifting, Cook's pyramid pebbling bound, and monotone Spira balancing. Exact \
    theorem/page locators in RazMcKenzie1999 (Combinatorica 19(3):403–435) and the main theorem \
    number in ChattopadhyayFilmusKorothMeirPitassi2021 remain unverified pending primary-PDF \
    inspection."

register_result "monotone-nc-hierarchy-in-p" where
  title := "Raz–McKenzie monotone NC hierarchy and mNC ⊊ mP/poly witnessed by languages in P"
  topic := "circuit complexity"
  sources := [
    { paper := RazMcKenzie1999,
      theorem := unverified,
      locator := unverified },
    { paper := ChattopadhyayFilmusKorothMeirPitassi2021,
      theorem := unverified,
      locator := "arXiv:1904.13056v4, Lemma 3.9 and Section 4.1 (low-discrepancy lifting route; \
        main theorem locator unverified)" }
  ]
  theorems := [
    Cslib.Circuits.Monotone.P_inter_MonotoneNC_ssubset_succ,
    Cslib.Circuits.Monotone.P_inter_MonotoneNCAll_ssubset_MonotonePPoly
  ]
  corollaries := [
    Cslib.Circuits.Monotone.monotoneHierarchyLang_mem_P,
    Cslib.Circuits.Monotone.monotonePolyLang_mem_P
  ]
  review := .recorded
  scope := "Proves (P encBits ∩ MonotoneNC i) ⊂ (P encBits ∩ MonotoneNC (i + 1)) for every \
    i : ℕ and (P encBits ∩ MonotoneNCAll) ⊂ (P encBits ∩ MonotonePPoly), where P encBits is \
    canonical deterministic polynomial time on multi-tape Turing machines (no TimeM or smuggled \
    witnesses). Membership in P encBits is proved via a bottom-up polynomial-time pyramid \
    evaluator for monotoneHierarchyLang i and monotonePolyLang; the circuit classes MonotoneNC i, \
    MonotoneNCAll, and MonotonePPoly are non-uniform, so uniform circuit generation is not \
    asserted. Exact theorem/page locators in RazMcKenzie1999 (Combinatorica 19(3):403–435) remain \
    unverified pending direct inspection of the journal PDF."
