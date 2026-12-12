/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.MajorityApproximation

/-!
# Collected results: functions of low degree over `F₂` do not approximate majority
-/

register_result "chen-et-al-majority-low-degree-f2" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: functions of degree at most √n/4 \
    over F₂ do not approximate majority"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Lemma 40",
      locator := "ITCS 2020, Section 5.1.1, p. 70:27" }
  ]
  theorems := [
    Cslib.BitString.two_pow_le_four_mul_card_ne_majority
  ]
  scope := "Unconditional. For every n ≥ 1 and every function Q from n bits to ZMod 2 of degree \
    at most d with 16d² ≤ n, that is d ≤ √n/4: Q differs from the majority of the n bits on at \
    least a quarter of the 2^n inputs. Majority is true on ties; the source fixes no convention \
    on ties, and a strict-majority variant is not stated. At n = 0 majority is constantly true \
    and the bound fails."
