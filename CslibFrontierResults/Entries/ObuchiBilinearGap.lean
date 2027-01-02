/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BilinearGap

/-! # Obuchi (2026): bilinear maps in fewer AND gates than rank -/

register_result "obuchi-bilinear-mc-gap" where
  title := "Every bilinear map on F₂^(4^N) has multiplicative complexity at most 2·12^N, while \
    almost every one has rank at least n²/3 and quadratic multiplicative complexity at least n²/6"
  topic := "circuit complexity"
  sources := [
    { paper := Obuchi2026Bilinear,
      theorem := "Theorem 1, Lemma 6 and Theorem 2",
      locator := "PROOF.md §1 (statements), §2–§4 (frames, Lemmas 1–4, proof of Theorem 1), §5 \
        (Lemmas 5 and 6, proof of Theorem 2), repository commit e0ae1a343771" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Zhegalkin.exists_xorAndCircuit_size_eq_bilinearMap,
    Cslib.Circuits.Boolean.Zhegalkin.card_three_mul_rank_lt_mul_two_pow_le,
    Cslib.Circuits.Boolean.Zhegalkin.card_not_multiplicativeComplexity_lt_rank,
    Cslib.Circuits.Boolean.Zhegalkin.card_not_multiplicativeComplexity_lt_quadratic
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Zhegalkin.rank_le_two_mul_quadraticMultiplicativeComplexity
  ]
  scope := "n = 4^N. A bilinear map F₂ⁿ × F₂ⁿ → F₂ⁿ is its coefficient tensor \
    φ : Cslib.Tensor Bool, evaluated on the \
    2n circuit inputs with x first (bilinearMap). Theorem 1 holds for every φ: an XOR–AND circuit \
    in affine normal form with exactly 2·12^N AND gates computes all n outputs. Its AND-depth two \
    and the independence of its linear forms from φ are true of the construction but not stated, \
    and the bound 24 n^(log₄ 12) for arbitrary n is not formalized. The lower bounds count maps \
    (count × 2^n ≤ 2^(n³)): for N ≥ 7 all but at most 2^(n³ − n) maps satisfy \
    3·MC(φ) < n² ≤ 3·R(φ), and for N ≥ 9 all but at most 2^(n³ − n) satisfy \
    6·MC(φ) < n² ≤ 6·qMC(φ), with MC the {⊕, ∧, 1} multiplicative complexity, R the \
    tensor rank over F₂ (Cslib.Tensor.rank) and qMC (in ℕ∞) the least number of AND gates of \
    a quadratic circuit. \
    Lemma 6 is stated for every n. The ratio bound qMC/MC ≥ n^0.2075/12 is not stated \
    separately. No explicit map is given, as in the source. Values are in Bool instead of \
    ZMod 2."
