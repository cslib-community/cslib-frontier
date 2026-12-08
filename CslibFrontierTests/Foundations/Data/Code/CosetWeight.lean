/-
Copyright (c) 2026 Daniel Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Borkhus
-/

module

import CslibFrontier.Foundations.Data.Code.CosetWeight
import CslibFrontier.Foundations.Data.Code.ParityCheck
import Mathlib.Data.ZMod.Basic

/-!
# Tests: the coset inequality for binary linear codes

Exercises `CslibFrontier.Foundations.Data.Code.CosetWeight` on the trivial code `⊥`, where the
coset `y + ⊥` is a single word, so the inequality says `λ ^ |y| ≤ 1`, and where the monotonicity
statement against `⊥` says `∑_{x ∈ C} λ ^ |x| ≤ |C|` for every code `C`. Both specializations hold
for every `λ ∈ [-1, 1]`, including negative `λ`, and are nontrivial (the code has `|C|` words).
The last example applies the coset inequality to a parity-check code `parityCheckCode H`.
-/

open Finset Cslib.Code

example {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℝ) (h0 : -1 ≤ lam) (h1 : lam ≤ 1)
    (y : ι → ZMod 2) : lam ^ hammingNorm y ≤ 1 := by
  classical
  simpa [Finset.filter_eq'] using
    sum_pow_hammingNorm_add_le (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) lam h0 h1 y

example {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule (ZMod 2) (ι → ZMod 2))
    [DecidablePred (· ∈ C)] (lam : ℝ) (h0 : -1 ≤ lam) (h1 : lam ≤ 1) :
    ∑ x ∈ univ.filter (· ∈ C), lam ^ hammingNorm x ≤ (univ.filter (· ∈ C)).card := by
  classical
  simpa [Finset.filter_eq'] using card_mul_sum_pow_hammingNorm_le C ⊥ bot_le lam h0 h1

example {κ ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix κ ι (ZMod 2))
    [DecidablePred (· ∈ parityCheckCode H)] (lam : ℝ) (h0 : -1 ≤ lam) (h1 : lam ≤ 1)
    (y : ι → ZMod 2) :
    ∑ x ∈ univ.filter (· ∈ parityCheckCode H), lam ^ hammingNorm (y + x) ≤
      ∑ x ∈ univ.filter (· ∈ parityCheckCode H), lam ^ hammingNorm x :=
  sum_pow_hammingNorm_add_le (parityCheckCode H) lam h0 h1 y
