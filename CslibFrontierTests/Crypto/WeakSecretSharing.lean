/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.WeakSecretSharing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Conditional Shamir Reconstruction (`n > 3t`): Concrete Executable and Boundary Tests

Concrete verified instances and negative/tightness witnesses exercising the dispute-and-accusation
reconstruction interface in `Cslib.Crypto.Protocols.SecretSharing.WSS`:

* **`n = 4, t = 1` over `ZMod 7` (`3 * 1 < 4`):**
  - Executable `decide` checks of `acceptsSharing`, `honestCore`, `accuserCount`,
    `acceptedParties`, and `matchesCoeffs` for `f(X) = 2 + 3X` (`![5, 1, 4, 0]`) under a lying
    corrupt party `3` broadcasting `6` and falsely accusing honest party `0`.
  - Concrete `wssReconstruct` validity (`some 2`) and two-outcome witness (`v = ![5, 1, 5, 0]`,
    `disputed = {2}`) showing `committedSecret = 2` while two admissible accusation matrices yield
    `some 2` and `none` respectively.
  - **Non-collinear unfiltered Berlekamp–Welch refutation:** corrupt dealer sends `(1, 2, 4)` to
    honest `{0, 1, 2}`; corrupt party `3` flips `Cslib.Code.berlekampWelch` between `some 0`
    (`w₁ = ![1, 2, 4, 4]`, line `X`) and `some 3` (`w₂ = ![1, 2, 4, 2]`, line `3 + 5X`), proving no
    fixed `s*` satisfies weak binding without a sharing-phase core check.
  - **`t + 1 = 2` corruptions during reconstruction:** `{2, 3}` falsely accuse `{0, 1}` so
    `acceptedParties = {2, 3}` (card `2 < 3`, `decide`) and `wssReconstruct` aborts (`none`) on the
    honest broadcast; and `{2, 3}` hijack unfiltered `berlekampWelch` from `some 2` to `some 4` via
    `w = ![5, 1, 0, 1]` (matching line `4 + X` on `{0, 2, 3}`).
* **`n = 3, t = 1` (`n = 3t`) sharpness over `ZMod 5`:** `honestCore {2} {1} = {0}` has size `1`,
  and distinct lines `2X` (secret `0`, shares `![2, 4, 1]`) and `1 + X` (secret `1`, shares
  `![2, 3, 4]`) both match `v 0 = 2` on `{0}` (`decide`).
* **`n = 1, t = 0` boundary over `ZMod 5`:** `acceptsSharing` accepts only `∅`, and
  `wssReconstruct` returns `some 3` when `accuse 0 0 = false` vs. `none` when `accuse 0 0 = true`.
-/

public section

namespace CslibFrontierTests.Crypto.WeakSecretSharing

open Cslib.Code
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.WSS

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### `n = 4, t = 1` over `ZMod 7` -/

/-- 4-party `t = 1` Shamir parameters over `ZMod 7` (`3 * 1 < 4`, points `1, 2, 3, 4`). -/
@[expose] def params4 : Params (ZMod 7) (Fin 4) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Accusation matrix for `n = 4, t = 1`: honest `{0, 1, 2}` accuse lying party `3`, while corrupt
party `3` falsely accuses honest party `0`. -/
def accuseLie3 : Fin 4 → Fin 4 → Bool
  | 0, 3 => true
  | 1, 3 => true
  | 2, 3 => true
  | 3, 0 => true
  | _, _ => false

/-- Executable check of sharing acceptance boundary (`{3}` vs `{2, 3}`), `honestCore`, accusation
filtering under `accuseLie3`, and `matchesCoeffs` for `f(X) = 2 + 3X` on `![5, 1, 4, 6]`. -/
theorem wss_zmod7_n4_t1_filters_and_coeffs :
    acceptsSharing params4 ({3} : Finset (Fin 4)) ∧
    ¬ acceptsSharing params4 ({2, 3} : Finset (Fin 4)) ∧
    honestCore ({3} : Finset (Fin 4)) ({2} : Finset (Fin 4)) = {0, 1} ∧
    accuserCount accuseLie3 0 = 1 ∧
    accuserCount accuseLie3 3 = 3 ∧
    acceptedParties params4 accuseLie3 = {0, 1, 2} ∧
    matchesCoeffs params4 ({0, 1, 2} : Finset (Fin 4)) (![5, 1, 4, 6] : Fin 4 → ZMod 7) ![2, 3] ∧
    ¬ matchesCoeffs params4 (Finset.univ : Finset (Fin 4))
        (![5, 1, 4, 6] : Fin 4 → ZMod 7) ![2, 3] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [matchesCoeffs, params4]
    decide
  · simp only [matchesCoeffs, params4]
    decide

/-- Concrete `wssReconstruct` validity (`some 2` on `![5, 1, 4, 6]` under `accuseLie3`) and
two-outcome witness for an accepted corrupt-dealer vector (`v = ![5, 1, 5, 0]`, `disputed = {2}`:
`committedSecret = 2`, returning `some 2` when `2` is accused and `none` when `2` is not
accused). -/
theorem wss_zmod7_n4_t1_valid_and_separation :
    wssReconstruct params4 accuseLie3 (![5, 1, 4, 6] : Fin 4 → ZMod 7) = some 2 ∧
    committedSecret params4 ({3} : Finset (Fin 4)) (![5, 1, 5, 0] : Fin 4 → ZMod 7) {2} = 2 ∧
    wssReconstruct params4 (fun _ i => decide (i = 2)) (![5, 1, 5, 0] : Fin 4 → ZMod 7) = some 2 ∧
    wssReconstruct params4 (fun _ _ => false) (![5, 1, 5, 0] : Fin 4 → ZMod 7) = none := by
  have hacc1 : acceptedParties params4 accuseLie3 = {0, 1, 2} := by decide
  have hcard1 : 2 * params4.threshold + 1 ≤ ({0, 1, 2} : Finset (Fin 4)).card := by decide
  have hmc1 : matchesCoeffs params4 ({0, 1, 2} : Finset (Fin 4))
      (![5, 1, 4, 6] : Fin 4 → ZMod 7) ![2, 3] := by
    simp only [matchesCoeffs, params4]; decide
  have hpoly1 := (matchesCoeffs_iff_matchesPolyOn params4 {0, 1, 2}
    (![5, 1, 4, 6] : Fin 4 → ZMod 7) 2).mp ⟨![2, 3], hmc1, rfl⟩
  have hrec1 : wssReconstruct params4 accuseLie3 (![5, 1, 4, 6] : Fin 4 → ZMod 7) = some 2 := by
    rw [wssReconstruct, hacc1, reconstructFiltered_eq_some_iff]
    exact ⟨hcard1, hpoly1⟩
  have hacc2 : acceptedParties params4 (fun _ i => decide (i = 2)) = {0, 1, 3} := by decide
  have hcard2 : 2 * params4.threshold + 1 ≤ ({0, 1, 3} : Finset (Fin 4)).card := by decide
  have hmc2 : matchesCoeffs params4 ({0, 1, 3} : Finset (Fin 4))
      (![5, 1, 5, 0] : Fin 4 → ZMod 7) ![2, 3] := by
    simp only [matchesCoeffs, params4]; decide
  have hpoly2 := (matchesCoeffs_iff_matchesPolyOn params4 {0, 1, 3}
    (![5, 1, 5, 0] : Fin 4 → ZMod 7) 2).mp ⟨![2, 3], hmc2, rfl⟩
  have hrec2 : wssReconstruct params4 (fun _ i => decide (i = 2))
      (![5, 1, 5, 0] : Fin 4 → ZMod 7) = some 2 := by
    rw [wssReconstruct, hacc2, reconstructFiltered_eq_some_iff]
    exact ⟨hcard2, hpoly2⟩
  rcases hpoly2 with ⟨p, hp, hp0⟩
  have hcoreEq : honestCore ({3} : Finset (Fin 4)) {2} = {0, 1} := by decide
  have hcoreCard : params4.threshold + 1 ≤
      (honestCore ({3} : Finset (Fin 4)) {2}).card := by decide
  have hpCore : MatchesPolyOn params4 (honestCore ({3} : Finset (Fin 4)) {2})
      (![5, 1, 5, 0] : Fin 4 → ZMod 7) p := by
    refine ⟨hp.left, fun i hi => hp.right i ?_⟩
    rw [hcoreEq] at hi
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 3} := by decide
    exact hsub hi
  have hcomm : committedSecret params4 ({3} : Finset (Fin 4))
      (![5, 1, 5, 0] : Fin 4 → ZMod 7) {2} = 2 := by
    rw [committedSecret_eq_eval_zero params4 hcoreCard hpCore, hp0]
  have hacc3 : acceptedParties params4 (fun _ _ => false) = Finset.univ := by decide
  have hp2 : p.eval (params4.point 2) ≠ (![5, 1, 5, 0] : Fin 4 → ZMod 7) 2 := by
    have hline : p = _root_.Polynomial.C (2 : ZMod 7) +
        _root_.Polynomial.C (3 : ZMod 7) * _root_.Polynomial.X := by
      refine eq_of_matchesPolyOn params4 hcoreCard hpCore ⟨?_, ?_⟩
      · compute_degree!
      · intro i hi
        rw [hcoreEq] at hi
        fin_cases i <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
          try (simp only [params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
            _root_.Polynomial.eval_C, _root_.Polynomial.eval_X]; decide)
        · exact absurd hi (by decide)
    rw [hline]
    simp only [params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_X]
    decide
  have hrec3 : wssReconstruct params4 (fun _ _ => false)
      (![5, 1, 5, 0] : Fin 4 → ZMod 7) = none := by
    rw [wssReconstruct, hacc3]
    exact reconstructFiltered_eq_none_of_inconsistent params4 hcoreCard (Finset.subset_univ _)
      hpCore (Finset.mem_univ 2) hp2
  exact ⟨hrec1, hcomm, hrec2, hrec3⟩

/-- **Negative witness (unfiltered Berlekamp–Welch fails weak binding without a sharing check)**:
on `n = 4, t = 1` over `ZMod 7`, if a corrupt dealer gives non-collinear shares `(1, 2, 4)` to
honest `{0, 1, 2}`, then single corrupt party `3` flips `berlekampWelch` between `some 0`
(broadcasting `4`, matching `f₁(X) = X` at `{0, 1, 3}`) and `some 3` (broadcasting `2`, matching
`f₂(X) = 3 + 5X` at `{0, 2, 3}`), so no fixed `s*` satisfies weak binding. -/
theorem berlekampWelch_zmod7_n4_t1_noncollinear_breaks_weak_binding :
    let w₁ : Fin 4 → ZMod 7 := ![1, 2, 4, 4]
    let w₂ : Fin 4 → ZMod 7 := ![1, 2, 4, 2]
    (∀ i : Fin 4, i ∉ ({3} : Finset (Fin 4)) → w₁ i = w₂ i) ∧
    (berlekampWelch params4.point 1 2 w₁).map (fun p => p.eval 0) = some 0 ∧
    (berlekampWelch params4.point 1 2 w₂).map (fun p => p.eval 0) = some 3 ∧
    ¬ ∃ sStar : ZMod 7,
      ((berlekampWelch params4.point 1 2 w₁).map (fun p => p.eval 0) = some sStar ∨
        (berlekampWelch params4.point 1 2 w₁).map (fun p => p.eval 0) = none) ∧
      ((berlekampWelch params4.point 1 2 w₂).map (fun p => p.eval 0) = some sStar ∨
        (berlekampWelch params4.point 1 2 w₂).map (fun p => p.eval 0) = none) := by
  let w₁ : Fin 4 → ZMod 7 := ![1, 2, 4, 4]
  let w₂ : Fin 4 → ZMod 7 := ![1, 2, 4, 2]
  have hf1 : berlekampWelch params4.point 1 2 w₁ =
      some (_root_.Polynomial.X : _root_.Polynomial (ZMod 7)) := by
    refine berlekampWelch_eq_some params4.point_injective (by decide) (by compute_degree!) ?_
    have hsub : (Finset.univ.filter fun i : Fin 4 =>
        (_root_.Polynomial.X : _root_.Polynomial (ZMod 7)).eval (params4.point i) ≠ w₁ i) ⊆
          {2} := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).right
      fin_cases i
      · exact absurd (by simp only [params4, _root_.Polynomial.eval_X, w₁]; decide) hne
      · exact absurd (by simp only [params4, _root_.Polynomial.eval_X, w₁]; decide) hne
      · exact Finset.mem_singleton_self 2
      · exact absurd (by simp only [params4, _root_.Polynomial.eval_X, w₁]; decide) hne
    exact (Finset.card_le_card hsub).trans (by decide)
  let p₂ : _root_.Polynomial (ZMod 7) :=
    _root_.Polynomial.C 3 + _root_.Polynomial.C 5 * _root_.Polynomial.X
  have hf2 : berlekampWelch params4.point 1 2 w₂ = some p₂ := by
    refine berlekampWelch_eq_some params4.point_injective (by decide)
      (by dsimp only [p₂]; compute_degree!) ?_
    have hsub : (Finset.univ.filter fun i : Fin 4 => p₂.eval (params4.point i) ≠ w₂ i) ⊆ {1} := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).right
      fin_cases i
      · exact absurd (by
          simp only [p₂, params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
            _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, w₂]; decide) hne
      · exact Finset.mem_singleton_self 1
      · exact absurd (by
          simp only [p₂, params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
            _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, w₂]; decide) hne
      · exact absurd (by
          simp only [p₂, params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
            _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, w₂]; decide) hne
    exact (Finset.card_le_card hsub).trans (by decide)
  have hm1 : (berlekampWelch params4.point 1 2 w₁).map (fun p => p.eval 0) = some 0 := by
    rw [hf1]
    simp only [Option.map_some, _root_.Polynomial.eval_X]
  have hm2 : (berlekampWelch params4.point 1 2 w₂).map (fun p => p.eval 0) = some 3 := by
    rw [hf2]
    simp only [Option.map_some, p₂, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, mul_zero, add_zero]
  refine ⟨by decide, hm1, hm2, ?_⟩
  rintro ⟨sStar, hs1, hs2⟩
  rw [hm1] at hs1
  rw [hm2] at hs2
  rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
  · have h0 : (0 : ZMod 7) = sStar := Option.some_injective _ h1
    have h3 : (3 : ZMod 7) = sStar := Option.some_injective _ h2
    exact absurd (h0.trans h3.symm) (by decide)
  · exact Option.some_ne_none _ h2
  · exact Option.some_ne_none _ h1
  · exact Option.some_ne_none _ h1

/-- **`t + 1 = 2` corruptions over `ZMod 7` (`n = 4, t = 1`)**:
* Corrupt `{2, 3}` falsely accusing `{0, 1}` shrinks `acceptedParties` to `{2, 3}` (card `2 < 3`),
  forcing `wssReconstruct = none` on the honest broadcast `![5, 1, 4, 0]`.
* Corrupt `{2, 3}` broadcasting `(0, 1)` instead of `(4, 0)` (yielding `w = ![5, 1, 0, 1]`) hijacks
  unfiltered `berlekampWelch` from `some 2` (`2 + 3X`) to `some 4` (`4 + X`). -/
theorem wss_zmod7_n4_t1_two_corrupt_attack :
    let accuse2 : Fin 4 → Fin 4 → Bool :=
      fun j i => decide (j ∈ ({2, 3} : Finset (Fin 4)) ∧ i ∉ ({2, 3} : Finset (Fin 4)))
    let wHijack : Fin 4 → ZMod 7 := ![5, 1, 0, 1]
    acceptedParties params4 accuse2 = {2, 3} ∧
    wssReconstruct params4 accuse2 (![5, 1, 4, 0] : Fin 4 → ZMod 7) = none ∧
    (∀ i : Fin 4, i ∉ ({2, 3} : Finset (Fin 4)) →
      wHijack i = (![5, 1, 4, 0] : Fin 4 → ZMod 7) i) ∧
    (berlekampWelch params4.point 1 2 wHijack).map (fun p => p.eval 0) = some 4 := by
  let accuse2 : Fin 4 → Fin 4 → Bool :=
    fun j i => decide (j ∈ ({2, 3} : Finset (Fin 4)) ∧ i ∉ ({2, 3} : Finset (Fin 4)))
  let wHijack : Fin 4 → ZMod 7 := ![5, 1, 0, 1]
  have hacc : acceptedParties params4 accuse2 = {2, 3} := by decide
  have hnone : wssReconstruct params4 accuse2 (![5, 1, 4, 0] : Fin 4 → ZMod 7) = none := by
    cases h : wssReconstruct params4 accuse2 (![5, 1, 4, 0] : Fin 4 → ZMod 7) with
    | none => rfl
    | some s =>
      rw [wssReconstruct, hacc, reconstructFiltered_eq_some_iff] at h
      exact absurd h.left (by decide)
  let pBad : _root_.Polynomial (ZMod 7) := _root_.Polynomial.C 4 + _root_.Polynomial.X
  have hbw : berlekampWelch params4.point 1 2 wHijack = some pBad := by
    refine berlekampWelch_eq_some params4.point_injective (by decide)
      (by dsimp only [pBad]; compute_degree!) ?_
    have hsub : (Finset.univ.filter fun i : Fin 4 =>
        pBad.eval (params4.point i) ≠ wHijack i) ⊆ {1} := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).right
      fin_cases i
      · exact absurd (by
          simp only [pBad, params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_C,
            _root_.Polynomial.eval_X, wHijack]; decide) hne
      · exact Finset.mem_singleton_self 1
      · exact absurd (by
          simp only [pBad, params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_C,
            _root_.Polynomial.eval_X, wHijack]; decide) hne
      · exact absurd (by
          simp only [pBad, params4, _root_.Polynomial.eval_add, _root_.Polynomial.eval_C,
            _root_.Polynomial.eval_X, wHijack]; decide) hne
    exact (Finset.card_le_card hsub).trans (by decide)
  refine ⟨hacc, hnone, by decide, ?_⟩
  rw [hbw]
  simp only [Option.map_some, pBad, _root_.Polynomial.eval_add, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_X, add_zero]

/-! ### `n = 3, t = 1` (`n = 3t`) sharpness over `ZMod 5` -/

/-- 3-party `t = 1` Shamir parameters over `ZMod 5` (`n = 3t` boundary, points `1, 2, 3`). -/
@[expose] def params3 : Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- At `n = 3 = 3t` over `ZMod 5`, `corrupt = {2}` and `disputed = {1}` both pass size `≤ 1`, yet
`honestCore {2} {1} = {0}` has size `1 < 2`, and two distinct lines `2X` (secret `0`, shares
`![2, 4, 1]`) and `1 + X` (secret `1`, shares `![2, 3, 4]`) both match `v 0 = 2` on `{0}` and match
all of `{0, 2}` under their respective broadcasts. -/
theorem wss_zmod5_n3_t1_boundary_ambiguous :
    acceptsSharing params3 ({1} : Finset (Fin 3)) ∧
    honestCore ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) = {0} ∧
    (honestCore ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3))).card = 1 ∧
    matchesCoeffs params3 ({0, 2} : Finset (Fin 3)) (![2, 4, 1] : Fin 3 → ZMod 5) ![0, 2] ∧
    matchesCoeffs params3 ({0, 2} : Finset (Fin 3)) (![2, 3, 4] : Fin 3 → ZMod 5) ![1, 1] ∧
    (![2, 4, 1] : Fin 3 → ZMod 5) 0 = (![2, 3, 4] : Fin 3 → ZMod 5) 0 ∧
    (![0, 2] : Fin 2 → ZMod 5) 0 ≠ (![1, 1] : Fin 2 → ZMod 5) 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · simp only [matchesCoeffs, params3]; decide
  · simp only [matchesCoeffs, params3]; decide

/-! ### `n = 1, t = 0` boundary over `ZMod 5` -/

/-- 1-party `t = 0` Shamir parameters over `ZMod 5` (`3 * 0 < 1`, point `1`). -/
@[expose] def params1 : Params (ZMod 5) (Fin 1) where
  threshold := 0
  threshold_lt_card := by decide
  point _ := 1
  point_nonzero _ := by decide
  point_injective := by
    intro i j _
    fin_cases i; fin_cases j; rfl

/-- At `n = 1, t = 0` over `ZMod 5`, `acceptsSharing` holds for `∅` and fails for `{0}`, and
`wssReconstruct` returns `some 3` when unaccused vs. `none` when self-accused. -/
theorem wss_zmod5_n1_t0_boundary :
    acceptsSharing params1 (∅ : Finset (Fin 1)) ∧
    ¬ acceptsSharing params1 ({0} : Finset (Fin 1)) ∧
    wssReconstruct params1 (fun _ _ => false) (fun _ => (3 : ZMod 5)) = some 3 ∧
    wssReconstruct params1 (fun _ _ => true) (fun _ => (3 : ZMod 5)) = none := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have hacc : acceptedParties params1 (fun _ _ => false) = {0} := by decide
    rw [wssReconstruct, hacc, reconstructFiltered_eq_some_iff]
    refine ⟨by decide, _root_.Polynomial.C 3, ⟨by compute_degree!, fun _ _ => by
      simp only [_root_.Polynomial.eval_C]⟩, by simp only [_root_.Polynomial.eval_C]⟩
  · have hacc : acceptedParties params1 (fun _ _ => true) = ∅ := by decide
    cases h : wssReconstruct params1 (fun _ _ => true) (fun _ => (3 : ZMod 5)) with
    | none => rfl
    | some s =>
      rw [wssReconstruct, hacc, reconstructFiltered_eq_some_iff] at h
      exact absurd h.left (by decide)

end CslibFrontierTests.Crypto.WeakSecretSharing
