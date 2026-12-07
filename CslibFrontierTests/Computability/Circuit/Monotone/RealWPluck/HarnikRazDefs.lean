/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs

/-!
# Tests for `RealWPluck.HarnikRazDefs`

Concrete checks for the Harnik–Raz integer parameter schedule, `padToN`, `hrColElem`,
`harnikRazFn`, `hrQ_pos`, and the `hrPolyProb` basic lemmas.
-/

public section

namespace CslibFrontierTests.RealWPluckHarnikRazDefs

open Cslib.Circuits.Monotone.RealWPluck

/-- Concrete evaluation of the Harnik–Raz integer parameter schedule at `k = 2, ℓ = 1`. -/
example :
    hrL 1 = 0 ∧ hrM 2 1 = 14 ∧ hrB 2 1 = 3 ∧ hrR 2 1 = 408 ∧
      hrBits 2 1 = 12 ∧ hrQ 2 1 = 4096 ∧ hrD 2 1 = 2 ∧
      hrCol 2 1 = 24 ∧ hrN 2 1 = 98304 ∧ hrEll 2 0 = 10 := by
  decide

/-- `padToN` embeds `(i, j)` at `i * q + j`, `hrColElem` preserves small indices, and
`harnikRazFn` is `False` below the threshold `hrN k (max 10 k)`. -/
example :
    padToN (m := 2) (q := 3) 6 {(0, 1), (1, 2)} = ({1, 5} : Finset (Fin 6)) ∧
      (hrColElem 2 1 ⟨5, by decide⟩).val = 5 ∧
      ¬ harnikRazFn 2 0 (∅ : Finset (Fin 0)) := by
  refine ⟨by decide, by decide, ?_⟩
  have hpos : 0 < hrN 2 10 := by
    unfold hrN hrCol
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by unfold hrBits; omega)) (hrQ_pos 2 10)
  simp [harnikRazFn, Nat.not_le.mpr hpos]

/-- Positivity of `hrQ` and basic `hrPolyProb` identities and union bounds. -/
example (E₁ E₂ : (Fin (hrD 2 1) → Fin (hrQ 2 1)) → Prop) :
    0 < hrQ 2 1 ∧
      0 ≤ hrPolyProb 2 1 E₁ ∧
      hrPolyProb 2 1 (fun _ => False) = 0 ∧
      hrPolyProb 2 1 (fun _ => True) = 1 ∧
      hrPolyProb 2 1 (fun P => E₁ P ∨ E₂ P) ≤ hrPolyProb 2 1 E₁ + hrPolyProb 2 1 E₂ ∧
      hrPolyProb 2 1 (fun P => ∃ b ∈ ({false, true} : Finset Bool), if b then E₁ P else E₂ P) ≤
        ∑ b ∈ ({false, true} : Finset Bool),
          hrPolyProb 2 1 (fun P => if b then E₁ P else E₂ P) :=
  ⟨hrQ_pos 2 1, hrPolyProb_nonneg 2 1 E₁, hrPolyProb_false 2 1, hrPolyProb_true 2 1,
    hrPolyProb_or_le 2 1 E₁ E₂,
    hrPolyProb_exists_finset_le 2 1 ({false, true} : Finset Bool)
      (fun b P => if b then E₁ P else E₂ P)⟩

/-- Monotonicity of `hrPolyProb` and `hrPolyEval` independence on degree-`0` polynomials. -/
example (P Q : Fin (hrD 0 1) → Fin (hrQ 0 1)) (x y : Fin (hrQ 0 1)) :
    hrPolyProb 2 1 (fun _ => False) ≤ hrPolyProb 2 1 (fun _ => True) ∧
      hrPolyEval 0 1 P x = hrPolyEval 0 1 Q y := by
  refine ⟨hrPolyProb_mono 2 1 (fun _ h => h.elim), ?_⟩
  unfold hrPolyEval
  have hzero (f : Fin (hrD 0 1) → GaloisField 2 (hrBits 0 1)) : (∑ j, f j) = 0 :=
    Finset.sum_eq_zero fun j _ => Fin.elim0 j
  simp only [hzero]
  rfl

end CslibFrontierTests.RealWPluckHarnikRazDefs
