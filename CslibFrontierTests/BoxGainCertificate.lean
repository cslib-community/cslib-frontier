/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the box gain checker)

import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate

/-! # Tests for the box gain checker: the modes and the input boundaries

A one-coordinate box `t ∈ [0, 1]` with the constant `X = 2`, the empty `Y` (so `Y = 0`) and
`γ = 1`, with one band piece `[0, ∞)` (in `u = ω²`) per cell. On every cell the anchor margin is
`C₀ = |X₀|² = 4`, and with `λ = κ = 1/4` (and `μ = β = κ' = 1`) the coordinate's polynomial
bound is `Ch = -λ C₀ = -1` and its a-priori bound is `M = (κ + λ) C₀ = 2`.

* `split_check`: the box split at `t = 1/2`, the left cell with the coordinate in mode `nonpos`
  (`Ch ≤ 0` is checked and the combination is `C₀ + Ch = 3`) and the right cell in mode
  `apriori` (the combination is `C₀ - M = 2`), is accepted. `split_sound` is the bound that
  `boxCheck_sound` derives from it.
* `missing_mode_rejected`: a missing mode entry means `lowerBound`. With the slack `ε = 1/4`,
  its sign check asks `RealRoot.nonnegOn` to certify `Ch + ε C₀ = 0`, the zero polynomial, which
  it rejects, so the whole check fails. `nonpos_accepted` is the same cell, unsplit, with the
  mode `nonpos` given.
* `coversFrom_tail`: the cover check stops at the first unbounded piece; pieces after it are not
  inspected by `coversFrom` (each is still checked by `cellCheck`).
* `val_undeclared`, `val_missing_endpoints`: a variable index beyond `BoxSpec.vars` reads as the
  coordinate `0` with shift `0`, and a coordinate beyond `at0`/`at1` has both endpoints `0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BoxGainCertificate

open Polynomial Complex Cslib.LinearAlgebra.BoxGain

/-- The constant `X = 2`. -/
def X2 : ParPoly := [⟨[], [2]⟩]

/-- The empty `Y`. -/
def Y0 : ParPoly := []

/-- The box `t ∈ [0, 1]` with no variables. -/
def box1 : BoxSpec where
  m := 1
  at0 := [0]
  at1 := [1]
  vars := []

/-- One weight for the term of `X`, none for `Y`. -/
def W1 : List Weights := [⟨[1], []⟩]

/-- The piece `[0, ∞)` with `λ = κ = 1/4`, `μ = β = κ' = 1`, the slack `eps` and the modes
`modes`. -/
def piece (eps : List ℚ) (modes : List Mode) : PieceCert where
  lo := 0
  hi := none
  ref := 0
  lam := [1 / 4]
  mu := [1]
  beta := [1]
  kap := [1 / 4]
  kapY := [1]
  eps := eps
  mode := modes

/-- The split box: `nonpos` on `[0, 1/2]`, `apriori` on `[1/2, 1]`. -/
def splitTree : BoxTree (List PieceCert) :=
  .split 0 (1 / 2) (.leaf [piece [] [.nonpos]]) (.leaf [piece [] [.apriori]])

/-- **The split check**, through the modes `nonpos` and `apriori`. -/
theorem split_check : boxCheck box1 X2 Y0 1 0 W1 splitTree = true := by decide +kernel

/-- The bound that `split_check` certifies. -/
theorem split_sound {t : ℕ → ℝ} (ht : ∀ i < box1.m, 0 ≤ t i ∧ t i ≤ 1) (ω : ℝ) :
    ((1 : ℚ) : ℝ) * normSq (Y0.eval (box1.val t) ((ω : ℂ) * I)) <
      normSq (X2.eval (box1.val t) ((ω : ℂ) * I)) :=
  boxCheck_sound split_check ht (by push_cast; positivity)

/-- **A missing mode is `lowerBound`**, whose sign check `Ch + ε C₀ = -1 + 1 = 0` is the zero
polynomial, which `nonnegOn` rejects. -/
theorem missing_mode_rejected :
    boxCheck box1 X2 Y0 1 0 W1 (.leaf [piece [1 / 4] []]) = false := by decide +kernel

/-- The same cell in mode `nonpos` is accepted without a split. -/
theorem nonpos_accepted :
    boxCheck box1 X2 Y0 1 0 W1 (.leaf [piece [] [.nonpos]]) = true := by decide +kernel

/-- `coversFrom` stops at the first unbounded piece: a tail after it is not inspected. -/
theorem coversFrom_tail :
    coversFrom 0 [piece [] [.nonpos], { piece [] [.nonpos] with lo := 5 }] = true := by
  decide +kernel

/-- A variable index beyond `vars` reads as the coordinate `0` with shift `0`. -/
theorem val_undeclared (t : ℕ → ℝ) : box1.val t 3 = t 0 := by
  simp [BoxSpec.val, box1]

/-- A coordinate beyond `at0` and `at1` has both endpoints `0`. -/
theorem val_missing_endpoints (t : ℕ → ℝ) :
    BoxSpec.val { box1 with vars := [⟨1, 0⟩] } t 0 = 0 := by
  simp [BoxSpec.val, box1]

end CslibFrontierTests.BoxGainCertificate
