/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Computability.LowBasis

/-!
# Collected results: the Jockusch–Soare low basis theorem
-/

register_result "jockusch-soare-low-basis" where
  title := "Low basis theorem: every infinite computable binary tree has a path of low degree"
  topic := "computability"
  sources := [
    { paper := Odifreddi1989,
      theorem := "Theorem V.5.32 (with Definitions V.1.5, V.1.7, V.5.24, V.5.29)",
      locator := "printed pp. 450–451, 506–509; author PDF (CRT1.pdf) pp. 463–464, 519–522" },
    { paper := JockuschSoare1972, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Nat.RecursiveIn.exists_path_jump_turingEquivalent_halting
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by source-check-neon-6a8b-pr9952 at \
    e97f8e35, which read Odifreddi1989 directly in the author's CRT1.pdf (Definitions V.1.5, \
    V.1.7, V.5.24, V.5.29 and Theorem V.5.32 with its proof), opened jump, KleenePost.halting, \
    ComputablePred and TuringEquivalent, and found no defect: \
    https://github.com/cslib-community/cslib-frontier/pull/9952#issuecomment-7335482790. \
    JockuschSoare1972 was not read by that check (the AMS PDF was unavailable to it); its \
    theorem number (Theorem 2.1, as read by the author) and locators await a non-author check."
  scope := "Odifreddi's binary-tree formulation: T : Set (List Bool) with ComputablePred \
    membership, closed under prefixes, with a node of every length (Odifreddi's 'infinite'; \
    equivalent by König's lemma to the Π⁰₁ class of Definition V.5.24 being nonempty). The \
    branch x : ℕ → Bool is the oracle fun n => (x n).toNat; its jump is Nat.RecursiveIn.jump \
    over the oracle codes Nat.RecursiveIn.Code (Definitions V.1.5, V.1.7), and 0′ is the \
    diagonal halting set Nat.RecursiveIn.KleenePost.halting over Mathlib's Nat.Partrec.Code. \
    The conclusion is Mathlib's TuringEquivalent between the characteristic functions, matching \
    a′ = 0′."
