/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the bounded-real certificates)

import CslibFrontier.Algorithms.LinearAlgebra.BoundedRealCertificate

/-! # Tests for bounded-real certificates and multichannel gain witnesses

A `module` client: every acceptance and rejection is closed by `decide +kernel`, and the real
statements come from the public soundness theorems.

* **Operator norm against entry bounds.** `H(s) = (s + 1)⁻¹ [[1, -1], [1, 1]]`, realized with
  `A = -I`, `C = I`, `D = 0`. Each entry has gain `1 / √(1 + ω²) ≤ 1`, attained at `ω = 0`, so the
  per-entry checks of `FrequencyCertificate` give at best `‖H‖² ≤ Σ |Hᵢⱼ|² ≤ 4`. Since
  `H(i ω)ᴴ H(i ω) = 2 / (1 + ω²) I`, the true peak is `‖H‖∞² = 2`, and a bounded-real certificate
  with `P = I` proves `‖H(i ω)‖ ≤ √2` for all `ω` (a singular, tight `LDLᵀ` witness). A
  multichannel witness at `ω = 0` refutes every `γ² < 2`, here `γ² = 199/100`.
* **A combined excitation.** `H(s) = (s + 1)⁻¹ [[1, 1], [1, 1]]`: each input alone has
  `‖H(i ω) eⱼ‖² = 2 / (1 + ω²) ≤ 2`, so no single-input witness refutes `‖H‖∞² ≤ 3`, but driving
  both inputs in phase gives `‖H(0) (1, 1)‖² = 8 > 3 ‖(1, 1)‖²`. In antiphase, `(1, -1)`, or in
  quadrature, `(1, i)`, the witness fails: the relative phase matters.
* **A nonsymmetric storage matrix.** The recomputed rows for `P = [[1, 2], [0, 1]]` have the
  lower-left block `-Bᵀ P`, which differs from `-(P B)ᵀ`.
* **Small gain.** `G₁ = 1 / (s + 1)` with `γ₁² = 1` and `G₂ = 2 / (s + 3)` with `γ₂² = 4/9`,
  both certified tightly; with `σ = -7/5`, `σ² γ₁² γ₂² = 196/225 < 1`, so the feedback loop is
  internally stable.
* **SISO witnesses lift.** The `violated` verdict of an entry check on the first model becomes an
  accepted multichannel witness.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BoundedRealCertificate

open Complex Matrix Cslib.LinearAlgebra

/-! ### Operator norm against entry bounds -/

/-- `ẋ = -x + B u`, `y = x` with `B = [[1, -1], [1, 1]]`. -/
def rot : RatLTI 2 2 2 :=
  ⟨[[-1, 0], [0, -1]], [[1, -1], [1, 1]], [[1, 0], [0, 1]], [[0, 0], [0, 0]]⟩

/-- `P = I`, its Lyapunov certificate, and the tight witness for the negated bounded-real matrix
`[[I, -B], [-Bᵀ, 2 I]]`, whose `LDLᵀ` diagonal is `(1, 1, 0, 0)`. -/
def rotCert : BoundedRealCert where
  stableP := [[1, 0], [0, 1]]
  stable := ⟨⟨[[1], [0, 1]], [1, 1]⟩, ⟨[[1], [0, 1]], [2, 2]⟩⟩
  P := [[1, 0], [0, 1]]
  storage := ⟨[[1], [0, 1]], [1, 1]⟩
  lmi := ⟨[[1], [0, 1], [-1, -1, 1], [1, -1, 0, 1]], [1, 1, 0, 0]⟩

theorem rot_check : rotCert.check rot 2 = true := by decide +kernel

open scoped Matrix.Norms.L2Operator in
/-- **`‖H‖∞ ≤ √2`** in the `ℓ²` operator norm. -/
example (ω : ℝ) : ‖rot.toSystem.transferFunction (ω * I)‖ ≤ Real.sqrt 2 := by
  simpa using BoundedRealCert.norm_transferFunction_le rot_check ω

/-- Every entry is bounded by `1` on the whole axis, and attains `1` at `ω = 0`. -/
example : rot.gainLe 0 0 ⟨0, none⟩ 1 = true ∧ rot.gainLe 0 1 ⟨0, none⟩ 1 = true ∧
    rot.gainLe 1 0 ⟨0, none⟩ 1 = true ∧ rot.gainLe 1 1 ⟨0, none⟩ 1 = true := by
  decide +kernel

example : rot.sqGainAt 0 1 0 = 1 := by decide +kernel

/-- Driving the first input alone at `ω = 0`: `‖H(0) e₀‖² = 2 > 199/100`. -/
def rotWitness : GainWitness := ⟨0, [1], []⟩

theorem rot_witness : rotWitness.check rot (199 / 100) = true := by decide +kernel

/-- The bound `√2` is tight: no certificate exists for `γ² = 199/100`. -/
example (c : BoundedRealCert) : c.check rot (199 / 100) = false :=
  rotWitness.check_eq_false rot_witness c

open scoped Matrix.Norms.L2Operator in
example : ((199 / 100 : ℚ) : ℝ) < ‖rot.toSystem.transferFunction (((0 : ℚ) : ℝ) * I)‖ ^ 2 :=
  rotWitness.lt_sq_norm_transferFunction rot_witness

/-- **A nonsymmetric storage matrix.** For `P = [[1, 2], [0, 1]]` the recomputed rows of
`-M = [[2 P - I, -P B], [-Bᵀ P, 2 I]]` have the lower-left block `-Bᵀ P = [[-1, -3], [1, 1]]`, as
in `LTISystem.boundedRealMatrix`, and not `-(P B)ᵀ = [[-3, -1], [-1, -1]]`. -/
example : rot.boundedRealRows [[1, 2], [0, 1]] 2 =
    [[1, 4, -3, -1], [0, 1, -1, -1], [-1, -3, 2, 0], [1, 1, 0, 2]] := by
  decide +kernel

/-! ### A combined excitation -/

/-- `ẋ = -x + B u`, `y = x` with `B = [[1, 1], [1, 1]]`. -/
def ones : RatLTI 2 2 2 :=
  ⟨[[-1, 0], [0, -1]], [[1, 1], [1, 1]], [[1, 0], [0, 1]], [[0, 0], [0, 0]]⟩

/-- Both inputs in phase at `ω = 0`. -/
def onesWitness : GainWitness := ⟨0, [1, 1], []⟩

theorem ones_witness : onesWitness.check ones 3 = true := by decide +kernel

/-- No single input refutes `γ² = 3` at `ω = 0`, nor do the antiphase and quadrature inputs. -/
example : (GainWitness.single 0 0).check ones 3 = false ∧
    (GainWitness.single 0 1).check ones 3 = false ∧
    (⟨0, [1, -1], []⟩ : GainWitness).check ones 3 = false ∧
    (⟨0, [1, 0], [0, 1]⟩ : GainWitness).check ones 3 = false := by
  decide +kernel

/-- The combined input exceeds the bound: `3 ‖v‖² < ‖H(0) v‖²` for `v = (1, 1)`. -/
example : ((3 : ℚ) : ℝ) * ‖WithLp.toLp 2 (onesWitness.vec 2)‖ ^ 2 <
    ‖WithLp.toLp 2 (ones.toSystem.transferFunction (((0 : ℚ) : ℝ) * I) *ᵥ
      onesWitness.vec 2)‖ ^ 2 :=
  (onesWitness.lt_sq_norm_transferFunction_mulVec ones_witness).2

/-! ### SISO witnesses lift -/

theorem rot_entry_violated : rot.gainLeVerdict 0 0 ⟨0, some 1⟩ (99 / 100) = .violated 0 := by
  decide +kernel

example : (GainWitness.single 0 ((0 : Fin 2) : ℕ)).check rot (99 / 100) = true :=
  GainWitness.check_single_of_gainLeVerdict rot_entry_violated

/-! ### Small gain -/

/-- `1 / (s + 1)`. -/
def g₁ : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1]], [[0]]⟩

/-- `2 / (s + 3)`. -/
def g₂ : RatLTI 1 1 1 := ⟨[[-3]], [[2]], [[1]], [[0]]⟩

/-- `|g₁| ≤ 1`, with `P = 1` and the negated matrix `[[1, -1], [-1, 1]]`. -/
def c₁ : BoundedRealCert :=
  ⟨[[1]], ⟨⟨[[1]], [1]⟩, ⟨[[1]], [2]⟩⟩, [[1]], ⟨[[1]], [1]⟩, ⟨[[1], [-1, 1]], [1, 0]⟩⟩

/-- `|g₂|² ≤ 4/9`, with `P = 1/3` and the negated matrix `[[1, -2/3], [-2/3, 4/9]]`. -/
def c₂ : BoundedRealCert :=
  ⟨[[1]], ⟨⟨[[1]], [1]⟩, ⟨[[1]], [6]⟩⟩, [[(1 / 3 : ℚ)]], ⟨[[1]], [(1 / 3 : ℚ)]⟩,
    ⟨[[1], [(-2 / 3 : ℚ), 1]], [1, 0]⟩⟩

theorem g₁_check : c₁.check g₁ 1 = true := by decide +kernel
theorem g₂_check : c₂.check g₂ (4 / 9) = true := by decide +kernel
theorem g₁_wf : g₁.check = true := by decide +kernel

/-- **The loop with gain `σ = -7/5` is internally stable**, by small gain:
`σ² γ₁² γ₂² = 196/225 < 1`. -/
example : (g₁.toSystem.feedback g₂.toSystem (-7 / 5 : ℚ)
    (LTISystem.wellPosed_of_D_eq_zero _ _ (g₁.toSystem_D g₁_wf))).A.IsHurwitz := by
  refine BoundedRealCert.feedback_isHurwitz g₁_check g₂_check (by norm_num) _

end CslibFrontierTests.BoundedRealCertificate
