/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# Tests for Dodis–Yampolskiy Pairing-Based VRF

Concrete executable checks (`decide` and `decide +kernel`) over `ZMod 7` and `ZMod 11`, exact
`PMF` uniformity point-mass evaluations, and negative boundary witnesses illustrating the
necessity of `s + x ≠ 0`, `Params.LeftNondegenerate`, and `Params.target ≠ 0`.
-/

public section

namespace CslibFrontierTests.Crypto.DodisYampolskiyVRF

open Cslib.Crypto.DodisYampolskiyVRF
open Cslib.Probability
open scoped ENNReal

/-- Concrete multiplicative pairing parameters over `ZMod q` with `g₁ = 1` and `g₂ = 1`. -/
@[expose] def multParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := LinearMap.mul (ZMod q) (ZMod q)
  g₁ := 1
  g₂ := 1

/-- Degenerate zero-pairing parameters over `ZMod q` (`pair = 0`, violating left
non-degeneracy). -/
@[expose] def zeroPairParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := 0
  g₁ := 1
  g₂ := 1

/-- Left-nondegenerate parameters over `ZMod q` with `g₁ = 0`, making `target = 0`. -/
@[expose] def zeroG1Params (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  pair := LinearMap.mul (ZMod q) (ZMod q)
  g₁ := 0
  g₂ := 1

private theorem multParams_leftNondegenerate (q : ℕ) : (multParams q).LeftNondegenerate := by
  intro a ha
  simpa [multParams] using ha

private theorem zeroG1Params_leftNondegenerate (q : ℕ) : (zeroG1Params q).LeftNondegenerate := by
  intro a ha
  simpa [zeroG1Params] using ha

private theorem multParams_target_ne_zero (q : ℕ) (hq : 1 < q) :
    (multParams q).target ≠ 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne'
  simp [multParams, Params.target]

/-! ### Exhaustive `ZMod 7` completeness, injectivity, and negative witnesses -/

/-- Exhaustive check over all `49` `(s, x)` pairs in `ZMod 7`: completeness of `verify` and
specification of `evalWithProof`. -/
theorem zmod7_exhaustive_completeness :
    ∀ s x : ZMod 7,
      (s + x ≠ 0 →
        (multParams 7).verify ((multParams 7).pk s) x ((multParams 7).eval s x)
            ((multParams 7).proof s x) ∧
          (multParams 7).evalWithProof s x =
            some ⟨(multParams 7).eval s x, (multParams 7).proof s x⟩) ∧
      (s + x = 0 →
        (multParams 7).evalWithProof s x = none ∧
          ∀ y π : ZMod 7, ¬ (multParams 7).verify ((multParams 7).pk s) x y π) := by
  decide +kernel

/-- Exhaustive check over `ZMod 7`: `eval s` is injective on `ZMod 7`. -/
theorem zmod7_exhaustive_injectivity :
    ∀ s x₁ x₂ : ZMod 7,
      (multParams 7).eval s x₁ = (multParams 7).eval s x₂ → x₁ = x₂ := by
  decide +kernel

/-- Exact `PMF` output uniformity over `ZMod 7`: `eval 3` maps uniform valid inputs to the
uniform distribution on `(ZMod 7) \ {0}` with mass `6⁻¹` on nonzero outputs and `0` on `0`. -/
theorem zmod7_pmf_uniformity :
    (((PMF.uniformOfFinset (validInputs (3 : ZMod 7))
          (@validInputs_nonempty 7 ⟨by decide⟩ 3)).map
        ((multParams 7).eval 3)) 4 = (6 : ℝ≥0∞)⁻¹) ∧
    (((PMF.uniformOfFinset (validInputs (3 : ZMod 7))
          (@validInputs_nonempty 7 ⟨by decide⟩ 3)).map
        ((multParams 7).eval 3)) 0 = 0) := by
  have hcard : ((Finset.univ : Finset (ZMod 7)).erase 0).card = 6 := by decide
  have h4' : (4 : ZMod 7) ∈ (Finset.univ : Finset (ZMod 7)).erase 0 := by decide
  have h0' : (0 : ZMod 7) ∉ (Finset.univ : Finset (ZMod 7)).erase 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz : (multParams 7).target ≠ 0 := multParams_target_ne_zero 7 (by decide)
  have hspan : (multParams 7).nonzeroTargetSpan = (Finset.univ : Finset (ZMod 7)).erase 0 :=
    (multParams 7).nonzeroTargetSpan_eq_erase_zero (ZMod.card 7) hz
  have hmap := (multParams 7).map_eval_validInputs hz (3 : ZMod 7)
  rw [hmap]
  constructor
  · have h4 : (4 : ZMod 7) ∈ (multParams 7).nonzeroTargetSpan := hspan ▸ h4'
    rw [PMF.uniformOfFinset_apply, ite_eq_left h4, hspan, hcard]
    norm_num
  · have h0 : (0 : ZMod 7) ∉ (multParams 7).nonzeroTargetSpan := hspan ▸ h0'
    rw [PMF.uniformOfFinset_apply, ite_eq_right h0]

/-! ### `ZMod 11` evaluations, witness checks, and secret-key `PMF` uniformity -/

/-- Exhaustive completeness over all `x : ZMod 11` at `s = 3`, concrete `eval`/`proof` values at
`x = 5` (`(3 + 5)⁻¹ = 7` in `ZMod 11`), and `q`-DBDHI / `q`-SDH algebraic witness identities. -/
theorem zmod11_completeness_and_witnesses :
    (∀ x : ZMod 11, x ≠ 8 →
      (multParams 11).verify ((multParams 11).pk 3) x ((multParams 11).eval 3 x)
        ((multParams 11).proof 3 x)) ∧
    (multParams 11).eval 3 5 = 7 ∧
    (multParams 11).proof 3 5 = 7 ∧
    ((3 + 5 : ZMod 11) • (multParams 11).eval 3 5 = (multParams 11).target) ∧
    ((3 + 5 : ZMod 11) • (multParams 11).proof 3 5 = (multParams 11).g₁) := by
  have hdec :
      (∀ x : ZMod 11, x ≠ 8 →
        (multParams 11).verify ((multParams 11).pk 3) x ((multParams 11).eval 3 x)
          ((multParams 11).proof 3 x)) ∧
      (multParams 11).eval 3 5 = 7 ∧
      (multParams 11).proof 3 5 = 7 := by
    decide +kernel
  refine ⟨hdec.left, hdec.right.left, hdec.right.right, ?_⟩
  have hv := hdec.left 5 (by decide)
  exact ⟨(multParams 11).dbdhi_witness_of_verify hv,
    (multParams 11).sdh_witness_of_verify (multParams_leftNondegenerate 11) hv⟩

/-- `PMF` output uniformity over secret keys for `ZMod 11` at input `x = 5`: uniform `s ≠ 6`
induces mass `10⁻¹` on `y = 2` and `0` on `y = 0`. -/
theorem zmod11_secret_pmf :
    (((PMF.uniformOfFinset (validInputs (5 : ZMod 11))
          (@validInputs_nonempty 11 ⟨by decide⟩ 5)).map
        (fun s => (multParams 11).eval s 5)) 2 = (10 : ℝ≥0∞)⁻¹) ∧
    (((PMF.uniformOfFinset (validInputs (5 : ZMod 11))
          (@validInputs_nonempty 11 ⟨by decide⟩ 5)).map
        (fun s => (multParams 11).eval s 5)) 0 = 0) := by
  have hcard : ((Finset.univ : Finset (ZMod 11)).erase 0).card = 10 := by decide
  have h2' : (2 : ZMod 11) ∈ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have h0' : (0 : ZMod 11) ∉ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz : (multParams 11).target ≠ 0 := multParams_target_ne_zero 11 (by decide)
  have hspan : (multParams 11).nonzeroTargetSpan = (Finset.univ : Finset (ZMod 11)).erase 0 :=
    (multParams 11).nonzeroTargetSpan_eq_erase_zero (ZMod.card 11) hz
  have hmap := (multParams 11).map_eval_validSecrets hz (5 : ZMod 11)
  rw [hmap]
  constructor
  · have h2 : (2 : ZMod 11) ∈ (multParams 11).nonzeroTargetSpan := hspan ▸ h2'
    rw [PMF.uniformOfFinset_apply, ite_eq_left h2, hspan, hcard]
    norm_num
  · have h0 : (0 : ZMod 11) ∉ (multParams 11).nonzeroTargetSpan := hspan ▸ h0'
    rw [PMF.uniformOfFinset_apply, ite_eq_right h0]

/-! ### Negative and boundary witnesses -/

/-- Negative witnesses in `ZMod 11`: forbidden point `s = 5, x = 6` (`5 + 6 = 0`) rejects all
`(y, π)`, and tampering with either `y` or `π` at `s = 3, x = 5` is rejected. -/
theorem zmod11_negative_witnesses :
    (multParams 11).evalWithProof 5 6 = none ∧
    (∀ y π : ZMod 11, ¬ (multParams 11).verify ((multParams 11).pk 5) 6 y π) ∧
    ¬ (multParams 11).verify ((multParams 11).pk 3) 5 6 7 ∧
    ¬ (multParams 11).verify ((multParams 11).pk 3) 5 7 6 := by
  decide +kernel

/-- Degenerate `zeroPairParams 7` fails `LeftNondegenerate` and breaks uniqueness even at an
admissible point `s = 1, x = 2` (`1 + 2 ≠ 0`): both `(0, 1)` and `(0, 2)` verify. -/
theorem zeroPair_breaks_uniqueness_at_admissible_input :
    ¬ (zeroPairParams 7).LeftNondegenerate ∧
    (zeroPairParams 7).verify ((zeroPairParams 7).pk 1) 2 0 1 ∧
    (zeroPairParams 7).verify ((zeroPairParams 7).pk 1) 2 0 2 := by
  refine ⟨?_, by decide, by decide⟩
  intro hnd
  have h1 : (1 : ZMod 7) = 0 := hnd 1 (by simp [zeroPairParams])
  exact (by decide : (1 : ZMod 7) ≠ 0) h1

/-- Left-nondegenerate `zeroG1Params 7` satisfies `LeftNondegenerate` with `target = 0` and breaks
uniqueness at the forbidden point `s = 3, x = 4` (`3 + 4 = 0`): both `(0, 0)` and `(1, 1)` verify,
demonstrating that `P.target ≠ 0` is strictly needed alongside `LeftNondegenerate`. -/
theorem zeroG1_leftNondegenerate_breaks_uniqueness_at_forbidden_input :
    (zeroG1Params 7).LeftNondegenerate ∧
    (zeroG1Params 7).target = 0 ∧
    (zeroG1Params 7).verify ((zeroG1Params 7).pk 3) 4 0 0 ∧
    (zeroG1Params 7).verify ((zeroG1Params 7).pk 3) 4 1 1 :=
  ⟨zeroG1Params_leftNondegenerate 7, by decide, by decide, by decide⟩

end CslibFrontierTests.Crypto.DodisYampolskiyVRF
