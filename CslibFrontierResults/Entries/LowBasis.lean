/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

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
    { paper := JockuschSoare1972, theorem := "Theorem 2.1",
      locator := "§2, p. 36 (proof pp. 36–37), Trans. Amer. Math. Soc. 173" },
    { paper := Odifreddi1989, theorem := "Theorem V.5.32", locator := unverified }
  ]
  theorems := [
    Nat.RecursiveIn.exists_path_jump_turingEquivalent_halting
  ]
  scope := "Binary case of the source's nonempty recursively bounded Π⁰₁ classes: T : Set \
    (List Bool) with ComputablePred membership, closed under prefixes and with a node of every \
    length (equivalent to nonemptiness of the class by König's lemma). The path x : ℕ → Bool is \
    the oracle fun n => (x n).toNat; its jump is Nat.RecursiveIn.jump over the oracle codes \
    Nat.RecursiveIn.Code, and 0′ is the diagonal ordinary-code halting set \
    Nat.RecursiveIn.KleenePost.halting. The conclusion is Mathlib's TuringEquivalent between \
    the characteristic functions, matching the source's f′ = 0′."
