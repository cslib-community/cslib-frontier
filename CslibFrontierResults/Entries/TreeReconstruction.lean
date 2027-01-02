/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.TreeReconstruction.Recognition

register_result "tree-reconstruction" where
  title := "Recursive reconstruction realizes every entry of a rational four-point pseudometric"
  topic := "metric geometry"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Lemma 4.3.6, constructive sufficiency over the rationals",
      locator := "11 August 2014 draft, §4.3, p. 173 (PDF 179)" }
  ]
  theorems := [Cslib.Algorithms.Lean.TreeReconstruction.reconstruct_spec]
  review := .agentReviewed
  reviewNote := "Independent Codex agent checked 359ce16c9675dda3825fc2fdd4dadbe6a3888d0e \
    against the draft, pp. 172–174, including the change to the induction step."
  scope := "Nonempty duplicate-free lists with rational symmetric zero-diagonal tables \
    satisfying triangle and ordered four-point inequalities. Distinct labels may coincide. \
    Shortening before recursion yields a rooted binary tree with nonnegative rational \
    lengths. No uniqueness, zero-edge contraction or invalid-input recognition."

register_result "tree-recognition" where
  title := "Rational tree distance recognition with rejection witnesses in at most n⁴ quartet tests"
  topic := "metric geometry"
  original := true
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Lemma 4.3.6 (background)",
      locator := "11 August 2014 draft, §4.3, p. 173 (PDF 179)" }
  ]
  theorems := [Cslib.Algorithms.Lean.TreeReconstruction.recognize_spec]
  review := .agentReviewed
  reviewNote := "Historical draft check: an independent Codex agent compared \
    a2fe522fd61b83e4d968f82e2175913b94dd70d5 with pp. 172–174 of the 11 August 2014 draft, \
    including repetitions and the scope of the count \
    (https://github.com/cslib-community/cslib-frontier/pull/25733). \
    Staleness baseline only: landed registry snapshot 8be338c42abd40c5aad3613895e8da54fbecf158, \
    not the reviewed PR commit."
  scope := "Arbitrary rational tables on a nonempty list of n distinct labels. Lemma 4.3.6 \
    gives the four-point criterion, not this scan, its rejection witness or its n⁴ test bound. \
    Each test checks a diagonal entry, symmetry and one ordered four-point inequality. \
    Acceptance after exactly n⁴ tests certifies that a separate call to reconstruct returns \
    a tree realizing the table. Failure returns a violating quartet within n⁴ tests and \
    excludes rooted binary realizations with exactly the input labels and nonnegative \
    rational edge lengths. The test count excludes reconstruction and is not a machine-cost \
    bound. No zero-edge contraction or uniqueness."
