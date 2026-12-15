/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.RegularityConditions

/-! # Collected results: Regularity and finiteness conditions (Handbook 1.11) -/

register_result "jaffe-necessary-sufficient-pumping" where
  title := "Jaffe's necessary and sufficient pumping lemma for regular languages"
  topic := "automata theory"
  sources := [
    { paper := Jaffe1978, theorem := unverified, locator := "pp. 48–49" },
    { paper := Yu1997, theorem := "Lemma 4.3 and the remark after Lemma 4.4",
      locator := "Vol. 1, Ch. 2, §4.1, pp. 85–87" }
  ]
  theorems := [
    Cslib.Language.isRegular_iff_hasJaffePumping,
    Cslib.Language.isRegular_iff_hasJaffeCancellation
  ]
  corollaries := [
    Cslib.Language.HasJaffePumping.hasJaffeCancellation,
    Cslib.Language.HasJaffeCancellation.isRegular,
    Cslib.Language.exists_nerode_short_of_cancellation,
    Cslib.Language.IsRegular.hasJaffePumping,
    Cslib.Language.HasJaffePumping.hasPumpingProperty,
    Cslib.Language.exists_hasJaffePumping_not_isRegular,
    Cslib.Language.hasPumpingProperty_pumpingCounterexample,
    Cslib.Language.not_isRegular_pumpingCounterexample
  ]
  scope := "Over any finite alphabet `[Finite α]`, proves that `L : Language α` is regular iff \
    `HasJaffePumping L` (every word `y` of length ≥ m factors as `y = u ++ v ++ w` with `v ≠ []` \
    and every `u ++ v^k ++ w` Nerode-equivalent to `y`). Also proves necessity and the \
    implication to Mathlib's classical pumping property (`HasPumpingProperty`) over arbitrary \
    alphabets, sharpness of `[Finite α]` via `{ [n, n] | n : ℕ }`, and separation of \
    `HasPumpingProperty` from regularity over `Fin 3` (`pumpingCounterexample`). Yu1997 states \
    the lemma as Lemma 4.3 with proof (pp. 85–87) and remarks that a cancellation version holds; \
    the cancellation condition `HasJaffeCancellation` (pumping down only, k = 0) is proved to be \
    a third equivalent condition, since the sufficiency proof only uses k = 0 and shows that \
    every left quotient is that of a word shorter than the constant. The internal theorem \
    number in Jaffe1978 was not locally inspected. De Luca and Varricchio's chapter (Vol. 1, \
    Ch. 11) does not state Jaffe's lemma; its §4.1 treats block pumping instead."

register_result "ehrenfeucht-haussler-rozenberg-monotone-wqo" where
  title := "Ehrenfeucht–Haussler–Rozenberg monotone well-quasi-order characterization of \
    regular languages"
  topic := "automata theory"
  sources := [
    { paper := EhrenfeuchtHausslerRozenberg1983, theorem := unverified, locator := unverified },
    { paper := DeLucaVarricchio1997, theorem := "Theorem 5.3 (generalized Myhill–Nerode theorem)",
      locator := "Vol. 1, Ch. 11, §5.1, p. 797" }
  ]
  theorems := [
    Cslib.Language.isRegular_iff_exists_isMonotoneWQO_upward,
    Cslib.Language.isRegular_iff_exists_isMonotoneWQO_downward
  ]
  corollaries := [
    Cslib.Language.isMonotoneWQO_myhillCongruence,
    Cslib.Language.exists_rightMonotoneWQO_not_isRegular
  ]
  scope := "Over an arbitrary (possibly infinite) alphabet `α : Type u`, proves that `L : Language \
    α` is regular iff `L` is upward-closed (equivalently, downward-closed) under a two-sided \
    monotone well-quasi-order on `List α` (`IsMonotoneWQO`). Connects the forward witness on \
    `α : Type` directly to CSLib's `L.MyhillCongruence` (`isMonotoneWQO_myhillCongruence`), and \
    proves sharpness of two-sided monotonicity via the ballot-prefix language over `Bool` \
    (`exists_rightMonotoneWQO_not_isRegular`). De Luca and Varricchio state the theorem for \
    subsets of a semigroup (recognizable iff upward-closed under a monotone well-quasi-order); \
    here the semigroup is the free monoid `List α`, whose recognizable subsets are the regular \
    languages. The internal theorem number in EhrenfeuchtHausslerRozenberg1983 was not locally \
    inspected."

register_result "haines-subword-closed-regular" where
  title := "Haines's theorem: subword- and superword-closed languages over finite alphabets are \
    regular"
  topic := "automata theory"
  sources := [
    { paper := Haines1969, theorem := unverified, locator := unverified },
    { paper := DeLucaVarricchio1997,
      theorem := "Theorems 5.2 (Higman) and 5.3, from which it follows",
      locator := "Vol. 1, Ch. 11, §5.1, p. 797" }
  ]
  theorems := [
    Cslib.Language.IsRegular.of_sublist_upward,
    Cslib.Language.IsRegular.of_sublist_downward
  ]
  corollaries := [Cslib.Language.isMonotoneWQO_sublist]
  scope := "Over any finite alphabet `[Finite α]`, derives regularity of every language upward- or \
    downward-closed under scattered subwords (`List.Sublist`) by combining the \
    Ehrenfeucht–Haussler–Rozenberg theorem with Frontier's Higman subword lemma \
    (`wellQuasiOrdered_sublistForall₂_iff`). De Luca and Varricchio do not state Haines's \
    theorem; it combines their Theorem 5.2, for the subsequence order on a finite alphabet, \
    with Theorem 5.3. The internal theorem number in Haines1969 was not locally inspected."
