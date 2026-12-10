/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.KlivansServedio
import CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert
import CslibFrontier.Foundations.BooleanAnalysis.ParityPTF
import CslibFrontier.Foundations.BooleanAnalysis.ThresholdDegree
import Mathlib.Tactic.NormNum

/-!
# Tests for threshold degree, dual polynomials, orbit symmetrization, and Minsky–Papert bounds

Concrete instantiations of `CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert`,
`CslibFrontier.Foundations.BooleanAnalysis.KlivansServedio`, and
`CslibFrontier.Foundations.BooleanAnalysis.ThresholdDegree`:

* exact PTF degree witnesses for `parity`, `tribes`, and the Minsky–Papert family
  `tribes (4 * m ^ 2) m`;
* depth-2 `AC⁰` separation witnesses for `minskyPapertLang` and the strict PTF-degree hierarchy;
* concrete DNF and CNF PTF degree bounds via `isPTF_of_update`, `isPTF_dnf_of_width_le`,
  `isPTF_cnf_of_width_le`, `isPTF_dnf_of_card_le_cube`, `isPTF_cnf_of_card_le_cube`, and
  `exists_isPTF_dnf_rpow`;
* plain-`import` client tests of `Cslib.BooleanAnalysis.thresholdDegree`,
  `Cslib.BooleanAnalysis.HasPureHighDegree`, `Cslib.BooleanAnalysis.HasSignDual`,
  `Cslib.BooleanAnalysis.HasApproxDual`, `Cslib.BooleanAnalysis.orbitAverage`, and
  `Cslib.BooleanAnalysis.symmetrize` (exact values, restrictions, strict `thresholdDegree < degree`
  separation, sharp `ε = 1 / 2` boundary for `thresholdDegree_le_approxDegree`, zeros-allowed
  `signRound` bridge, explicit sign/approximate dual witnesses, and symmetric witnesses);
* `#guard_msgs in #print axioms` guards on the headline theorems.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.ThresholdDegree

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL

/-! ### Exact threshold degree of parity -/

example : IsPTF 3 (parity 3) ∧ ¬ IsPTF 2 (parity 3) :=
  ⟨by simpa only [Fintype.card_fin] using isPTF_card (parity 3),
    mt isPTF_parity_iff.mp (by decide)⟩

example : IsPTF 4 (parity 4) ∧ ¬ IsPTF 3 (parity 4) :=
  ⟨by simpa only [Fintype.card_fin] using isPTF_card (parity 4),
    mt isPTF_parity_iff.mp (by decide)⟩

/-! ### Exact Minsky–Papert threshold degree on tribes -/

example : IsPTF 1 (tribes (4 * 1 ^ 2) 1) ∧ ¬ IsPTF 0 (tribes (4 * 1 ^ 2) 1) :=
  ⟨isPTF_tribes (4 * 1 ^ 2) 1, not_isPTF_minskyPapert_of_lt (by decide)⟩

example : IsPTF 2 (tribes (4 * 2 ^ 2) 2) ∧ ¬ IsPTF 1 (tribes (4 * 2 ^ 2) 2) :=
  ⟨isPTF_tribes (4 * 2 ^ 2) 2, not_isPTF_minskyPapert_of_lt (by decide)⟩

example : IsPTF 3 (tribes (4 * 3 ^ 2) 3) ∧ ¬ IsPTF 2 (tribes (4 * 3 ^ 2) 3) :=
  ⟨isPTF_tribes (4 * 3 ^ 2) 3, not_isPTF_minskyPapert_of_lt (by decide)⟩

example {d : ℕ} (h : IsPTF d (tribes 9 5)) : 2 ≤ d := by
  have hle := min_sqrt_le_of_isPTF_tribes h
  have hsq : Nat.sqrt 9 = 3 := Nat.sqrt_eq' 3
  rw [hsq] at hle
  exact (show min 5 ((3 + 1) / 2) = 2 by decide) ▸ hle

/-! ### Depth-2 AC⁰ language separation and strict PTF-degree hierarchy -/

example : minskyPapertLang ∈ AC0GateDepth 2 :=
  minskyPapertLang_mem_AC0GateDepth_two

example : minskyPapertLang.slice (2 * (4 * 2 ^ 2)) = tribes (4 * 2 ^ 2) 2 :=
  minskyPapertLang_slice_cube 2

example : ¬ ∀ n, IsPTF 5 (minskyPapertLang.slice n) :=
  not_forall_isPTF_minskyPapertLang ⟨6, by decide⟩

example : ∃ L ∈ AC0GateDepth 2,
    (∀ n, IsPTF 3 (L.slice n)) ∧ ¬ (∀ n, IsPTF 2 (L.slice n)) :=
  exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF 2

/-! ### Concrete Klivans–Servedio DNF and CNF PTF bounds -/

example :
    DNF.eval ![true, false] ([[(0, true), (1, false)], [(0, false), (1, true)]] : DNF (Fin 2)) =
      true ∧
    DNF.eval ![true, true] ([[(0, true), (1, false)], [(0, false), (1, true)]] : DNF (Fin 2)) =
      false := by
  decide

example : IsPTF 6 fun x : Fin 2 → Bool =>
    DNF.eval x ([[(0, true), (1, false)], [(0, false), (1, true)]] : DNF (Fin 2)) := by
  let φ : DNF (Fin 2) := [[(0, true), (1, false)], [(0, false), (1, true)]]
  have h := isPTF_dnf_of_width_le (k := 2) (φ := φ) (by decide)
  have hsq : Nat.sqrt 2 = 1 :=
    le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 (by decide))) (Nat.le_sqrt.2 (by decide))
  have hlog : Nat.log 2 (2 * φ.length) = 2 := by
    rw [Nat.log_eq_iff (by decide)]
    decide
  rw [hsq, hlog] at h
  exact h

/-- Asymmetric literal branching directly yields the optimal degree `2` for 2-variable XOR. -/
example : IsPTF 2 (parity 2) ∧ ¬ IsPTF 1 (parity 2) := by
  refine ⟨?_, mt isPTF_parity_iff.mp (by decide)⟩
  have h0 : IsPTF 1 fun x : Fin 2 → Bool => parity 2 (Function.update x 0 (!true)) := by
    have hfun : (fun x : Fin 2 → Bool => parity 2 (Function.update x 0 (!true))) =
        fun x => false ^^ x 1 := by
      funext x
      cases h1 : x 1 <;>
        simp [parity, parityOn, Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton, h1]
    rw [hfun]
    exact isPTF_one_xor false 1
  have h1 : IsPTF 1 fun x : Fin 2 → Bool => parity 2 (Function.update x 0 true) := by
    have hfun : (fun x : Fin 2 → Bool => parity 2 (Function.update x 0 true)) =
        fun x => true ^^ x 1 := by
      funext x
      cases h1 : x 1 <;>
        simp [parity, parityOn, Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton, h1]
    rw [hfun]
    exact isPTF_one_xor true 1
  have hbranch := isPTF_of_update (i := (0 : Fin 2)) (b := true) h0 h1
  simpa using hbranch

example : IsPTF 6 fun x : Fin 2 → Bool =>
    CNF.eval x ([[(0, true), (1, true)], [(0, false), (1, false)]] : CNF (Fin 2)) := by
  let φ : CNF (Fin 2) := [[(0, true), (1, true)], [(0, false), (1, false)]]
  have h := isPTF_cnf_of_width_le (k := 2) (φ := φ) (by decide)
  have hsq : Nat.sqrt 2 = 1 :=
    le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 (by decide))) (Nat.le_sqrt.2 (by decide))
  have hlog : Nat.log 2 (2 * φ.length) = 2 := by
    rw [Nat.log_eq_iff (by decide)]
    decide
  rw [hsq, hlog] at h
  exact h

example : IsPTF 21 fun x : Fin 2 → Bool =>
    CNF.eval x ([[(0, true), (1, true)], [(0, false), (1, false)]] : CNF (Fin 2)) := by
  let φ : CNF (Fin 2) := [[(0, true), (1, true)], [(0, false), (1, false)]]
  have h := isPTF_cnf_of_card_le_cube (b := 2) (by decide) (by decide) φ
  have hlog : Nat.log 2 (2 * φ.length) = 2 := by
    rw [Nat.log_eq_iff (by decide)]
    decide
  rw [hlog] at h
  exact h

example : IsPTF 21 fun x : Fin 8 → Bool =>
    DNF.eval x ([ [(0, true), (1, true), (2, false)],
                  [(3, true), (4, false), (5, true)],
                  [(5, false), (6, true), (7, true)] ] : DNF (Fin 8)) := by
  let φ : DNF (Fin 8) :=
    [ [(0, true), (1, true), (2, false)],
      [(3, true), (4, false), (5, true)],
      [(5, false), (6, true), (7, true)] ]
  have h := isPTF_dnf_of_card_le_cube (b := 2) (by decide) (by decide) φ
  have hlog : Nat.log 2 (2 * φ.length) = 2 := by
    rw [Nat.log_eq_iff (by decide)]
    decide
  rw [hlog] at h
  exact h

example : ∃ d : ℕ,
    (d : ℝ) ≤ (3 * (8 : ℝ) ^ ((3 : ℝ)⁻¹) + 4) * (3 : ℕ) ∧
    IsPTF d fun x : Fin 8 → Bool =>
      DNF.eval x ([ [(0, true), (1, true), (2, false)],
                    [(3, true), (4, false), (5, true)],
                    [(5, false), (6, true), (7, true)] ] : DNF (Fin 8)) := by
  let φ : DNF (Fin 8) :=
    [ [(0, true), (1, true), (2, false)],
      [(3, true), (4, false), (5, true)],
      [(5, false), (6, true), (7, true)] ]
  obtain ⟨d, hd, hptf⟩ := exists_isPTF_dnf_rpow φ
  have hlog : Nat.log 2 (2 * φ.length) = 2 := by
    rw [Nat.log_eq_iff (by decide)]
    decide
  rw [Fintype.card_fin, hlog] at hd
  exact ⟨d, hd, hptf⟩

/-- Edge cases: empty DNF and tautological empty-term DNF. -/
example : IsPTF 1 fun x : Fin 3 → Bool => DNF.eval x ([] : DNF (Fin 3)) := by
  have h := isPTF_dnf_of_width_le (k := 0) (φ := ([] : DNF (Fin 3))) (by decide)
  simpa using h

example : IsPTF 2 fun x : Fin 3 → Bool => DNF.eval x ([[]] : DNF (Fin 3)) := by
  have h := isPTF_dnf_of_width_le (k := 0) (φ := ([[]] : DNF (Fin 3))) (by decide)
  have hlog : Nat.log 2 2 = 1 := by
    rw [Nat.log_eq_iff (by decide)]
    decide
  simpa [hlog] using h

/-! ### Axiom guards -/

/--
info: 'Cslib.BooleanAnalysis.thresholdDegree_parity' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BooleanAnalysis.thresholdDegree_parity

/--
info: 'Cslib.BitString.le_of_isPTF_tribes' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.le_of_isPTF_tribes

/--
info: 'Cslib.BitString.not_isPTF_minskyPapert_of_lt' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.not_isPTF_minskyPapert_of_lt

/--
info: 'Cslib.BitString.not_forall_isPTF_minskyPapertLang_of_littleO' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.not_forall_isPTF_minskyPapertLang_of_littleO

/--
info: 'Cslib.BitString.exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF

/--
info: 'Cslib.BitString.isPTF_of_update' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.isPTF_of_update

/--
info: 'Cslib.BitString.isPTF_dnf_of_width_le' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.isPTF_dnf_of_width_le

/--
info: 'Cslib.BitString.isPTF_dnf_of_card_le_cube' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.isPTF_dnf_of_card_le_cube

/--
info: 'Cslib.BitString.exists_isPTF_dnf_rpow' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.exists_isPTF_dnf_rpow

/--
info: 'Cslib.BitString.exists_isPTF_cnf_rpow' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.exists_isPTF_cnf_rpow

/-! ### `ThresholdDegree`, dual-polynomial LP certificates, and orbit symmetrization -/

section ThresholdDegreeAPI

open Cslib.BooleanAnalysis Cslib.QueryComplexity Finset
open scoped NNReal

/-! #### Exact values, invariances, restrictions, and boundary cases -/

example : thresholdDegree (fun _ : Fin 3 → Bool => true) = 0 ∧
    thresholdDegree (fun _ : Fin 3 → Bool => false) = 0 :=
  ⟨thresholdDegree_const true, thresholdDegree_const false⟩

example : thresholdDegree (parity 3) = 3 ∧
    thresholdDegree (parityOn ({0, 2} : Finset (Fin 4))) = 2 :=
  ⟨thresholdDegree_parity 3, by simp [thresholdDegree_parityOn]⟩

example : thresholdDegree (threshold 4 4) = 1 ∧
    thresholdDegree (threshold 4 1) = 1 ∧
    thresholdDegree (majority 5) = 1 ∧
    thresholdDegree (threshold 5 2) = 1 :=
  ⟨thresholdDegree_and_eq_one (by decide), thresholdDegree_or_eq_one (by decide),
    thresholdDegree_majority_eq_one (by decide), thresholdDegree_threshold_eq_one (by decide)
      (by decide)⟩

/-- Boundary cases: `n = 0` and cutoff `j > n` collapse to constant functions of degree `0`. -/
example : thresholdDegree (threshold 0 0) = 0 ∧
    thresholdDegree (parity 0) = 0 ∧
    thresholdDegree (threshold 3 4) = 0 := by
  refine ⟨thresholdDegree_eq_zero_iff.2 ⟨true, fun x => threshold_zero_right x⟩,
    thresholdDegree_parity 0,
    thresholdDegree_eq_zero_iff.2 ⟨false, fun x => threshold_eq_false_of_lt (by decide) x⟩⟩

example : thresholdDegree (fun x : Fin 3 → Bool => true ^^ x 1) = 1 :=
  thresholdDegree_xor_eq_one true 1

/-- Output negation, input negation, and coordinate reindexing preserve `thresholdDegree`. -/
example : thresholdDegree (fun x : Fin 3 → Bool => !parity 3 x) = 3 ∧
    thresholdDegree (fun x : Fin 3 → Bool => parity 3 fun i => !x i) = 3 ∧
    thresholdDegree (fun x : Fin 3 → Bool => parity 3 (x ∘ Equiv.swap (0 : Fin 3) 2)) = 3 := by
  rw [thresholdDegree_not, thresholdDegree_comp_not, thresholdDegree_comp_equiv,
    thresholdDegree_parity]
  exact ⟨rfl, rfl, rfl⟩

/-- Fixing coordinate `0` of `parity 3` to `false` strictly lowers its threshold degree from `3`
to `2`, confirming `thresholdDegree_le_of_restriction`. -/
example : thresholdDegree (fun x : Fin 3 → Bool => parity 3 (Function.update x 0 false)) = 2 ∧
    thresholdDegree (fun x : Fin 3 → Bool => parity 3 (Function.update x 0 false)) ≤
      thresholdDegree (parity 3) := by
  have hfun : (fun x : Fin 3 → Bool => parity 3 (Function.update x 0 false)) =
      parityOn ({1, 2} : Finset (Fin 3)) := by
    funext x
    revert x
    decide
  refine ⟨?_, thresholdDegree_le_of_restriction (parity 3) 0 false⟩
  rw [hfun, thresholdDegree_parityOn]
  decide

/-! #### Bridges to `degree`, `approxDegree`, and `signRound` -/

/-- Strict separation `thresholdDegree < degree` on `AND_4` (`threshold 4 4`). -/
example : thresholdDegree (threshold 4 4) = 1 ∧ degree (threshold 4 4) = 4 ∧
    thresholdDegree (threshold 4 4) ≤ degree (threshold 4 4) :=
  ⟨thresholdDegree_and_eq_one (by decide), degree_threshold_self,
    thresholdDegree_le_degree (threshold 4 4)⟩

/-- `thresholdDegree ≤ approxDegree` for `ε = 1 / 3 < 1 / 2`, and sharp failure at `ε = 1 / 2`. -/
example : thresholdDegree (parity 2) ≤ approxDegree (1 / 3 : ℝ≥0) (parity 2) ∧
    approxDegree (1 / 2 : ℝ≥0) (parity 2) < thresholdDegree (parity 2) := by
  refine ⟨thresholdDegree_le_approxDegree (by norm_num) (parity 2), ?_⟩
  rw [approxDegree_eq_zero_of_le (by norm_num), thresholdDegree_parity]
  decide

/-- Zeros-allowed `signRound` witness (`χ_{0} + χ_{1}` vanishes on `![false, true]`) still yields
`IsPTF 1` via `isPTF_iff_exists_signRound_weak`, and converts to a nowhere-vanishing witness via
`isPTF_iff_exists_signRound`. -/
example : IsPTF 1 (fun x : Fin 2 → Bool => x 0 && x 1) ∧
    ∃ p : BitString 2 → ℝ,
      (∀ S : Finset (Fin 2), 1 < #S → fourierCoeff p S = 0) ∧
      (∀ x, p x ≠ 0) ∧ ∀ x, signRound p x = (x 0 && x 1) := by
  have hptf : IsPTF 1 (fun x : Fin 2 → Bool => x 0 && x 1) := by
    refine isPTF_iff_exists_signRound_weak.2
      ⟨fun x => chi ℝ ({0} : Finset (Fin 2)) x + chi ℝ ({1} : Finset (Fin 2)) x, ?_, ?_⟩
    · intro S hS
      have hne (i : Fin 2) : ({i} : Finset (Fin 2)) ≠ S := by
        rintro rfl
        simp at hS
      simp only [fourierCoeff_add, fourierCoeff_chi, hne, ↓reduceIte, add_zero]
    · intro x
      rw [signRound_apply]
      cases h0 : x 0 <;> cases h1 : x 1 <;> norm_num [chi, h0, h1]
  exact ⟨hptf, isPTF_iff_exists_signRound.1 hptf⟩

/-! #### Dual polynomial LP certificates (`HasPureHighDegree`, `HasSignDual`, `HasApproxDual`) -/

/-- Explicit pure-high-degree, sign-dual, and approximate-dual witnesses for `parity 3`, plus
`ℓ¹`-unit normalization and completeness at `ε = 1 / 3`, and non-existence at `ε = 1 / 2`. -/
example : HasPureHighDegree 2 (chi ℝ (univ : Finset (Fin 3))) ∧
    HasSignDual 2 (parity 3) (chi ℝ (univ : Finset (Fin 3))) ∧
    2 < thresholdDegree (parity 3) ∧
    2 < approxDegree (1 / 3 : ℝ≥0) (parity 3) ∧
    (∃ ψ : BitString 3 → ℝ, HasApproxDual (1 / 3 : ℝ) 2 (parity 3) ψ ∧ ∑ x, |ψ x| = 1) ∧
    ¬ ∃ ψ : BitString 2 → ℝ, HasApproxDual (1 / 2 : ℝ) 0 (parity 2) ψ := by
  have hdual : HasSignDual 2 (parity 3) (chi ℝ (univ : Finset (Fin 3))) :=
    hasSignDual_parity (by decide)
  have happrox : HasApproxDual (1 / 3 : ℝ) 2 (parity 3)
      (fun x => -chi ℝ (univ : Finset (Fin 3)) x) :=
    hdual.hasApproxDual (by norm_num)
  refine ⟨hdual.pureHighDegree, hdual, hdual.lt_thresholdDegree,
    happrox.lt_approxDegree (ε := (1 / 3 : ℝ≥0)), happrox.exists_norm_one, ?_⟩
  rintro ⟨ψ, hψ⟩
  have hlt := hψ.lt_approxDegree (ε := (1 / 2 : ℝ≥0))
  rw [approxDegree_eq_zero_of_le (by norm_num)] at hlt
  omega

/-- Dual completeness round-trip for `thresholdDegree` and `approxDegree`. -/
example : (∃ ψ : BitString 2 → ℝ, HasSignDual 1 (parity 2) ψ) ∧
    (∃ ψ : BitString 2 → ℝ, HasApproxDual (1 / 3 : ℝ) 1 (parity 2) ψ) := by
  have htd : 1 < thresholdDegree (parity 2) := by
    rw [thresholdDegree_parity]
    decide
  have had : 1 < approxDegree (1 / 3 : ℝ≥0) (parity 2) :=
    lt_of_lt_of_le htd (thresholdDegree_le_approxDegree (by norm_num) (parity 2))
  exact ⟨lt_thresholdDegree_iff_exists_hasSignDual.1 htd,
    lt_approxDegree_iff_exists_hasApproxDual.1 had⟩

/-! #### Orbit averaging and full-group symmetrization -/

/-- Symmetrizing the single-coordinate indicator `x ↦ bitVal ℝ (x 0)` on `Fin 2` yields a
weight-dependent function taking value `1 / 2` on both weight-`1` inputs, and preserves degree
`≤ 1`. -/
example : symmetrize (fun x : BitString 2 => bitVal ℝ (x 0)) ![true, false] =
      symmetrize (fun x : BitString 2 => bitVal ℝ (x 0)) ![false, true] ∧
    symmetrize (fun x : BitString 2 => bitVal ℝ (x 0)) ![true, false] = 1 / 2 ∧
    orbitAverage (⊤ : Subgroup (Equiv.Perm (Fin 2)))
      (fun x : BitString 2 => bitVal ℝ (x 0)) ∈ lowDegree ℝ (Fin 2) 1 := by
  let p : BitString 2 → ℝ := fun x => bitVal ℝ (x 0)
  have hw : weight (![true, false] : BitString 2) = weight (![false, true] : BitString 2) := by
    decide
  have hval : symmetrize p ![true, false] = 1 / 2 := by
    rw [symmetrize_apply, expect_eq_sum_div_card]
    have hcard : (#(univ : Finset (Equiv.Perm (Fin 2))) : ℝ) = 2 := by
      simp [Fintype.card_perm]
    have hsum : ∑ π : Equiv.Perm (Fin 2), p (fun i => (![true, false] : BitString 2) (π i)) =
        1 := by
      have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [huniv, sum_pair (by decide)]
      norm_num [p, Equiv.swap_apply_left]
    rw [hsum, hcard]
  exact ⟨symmetrize_eq_of_weight_eq p hw, hval,
    orbitAverage_mem_lowDegree ⊤ (bitVal_mem_lowDegree 0)⟩

/-- Symmetric primal witnesses achieving `thresholdDegree` and `approxDegree` for `majority 3`, and
symmetric dual witnesses for `parity 3`. -/
example : (∃ p : BitString 3 → ℝ,
      (∀ x y, weight x = weight y → p x = p y) ∧
      (∀ S : Finset (Fin 3), thresholdDegree (majority 3) < #S → fourierCoeff p S = 0) ∧
      ∀ x, 0 < signVal (majority 3 x) * p x) ∧
    (∃ p : BitString 3 → ℝ,
      (∀ x y, weight x = weight y → p x = p y) ∧
      p ∈ lowDegree ℝ (Fin 3) (approxDegree (1 / 3 : ℝ≥0) (majority 3)) ∧
      ∀ x, |p x - bitVal ℝ (majority 3 x)| ≤ (1 / 3 : ℝ≥0)) ∧
    (∃ ψ : BitString 3 → ℝ,
      (∀ x y, weight x = weight y → ψ x = ψ y) ∧ HasSignDual 2 (parity 3) ψ) ∧
    (∃ ψ : BitString 3 → ℝ,
      (∀ x y, weight x = weight y → ψ x = ψ y) ∧
      HasApproxDual (1 / 3 : ℝ) 2 (parity 3) ψ) := by
  have hpar_sym : (parity 3).IsSymmetric := fun x y hw => by
    simp only [parity, parityOn]
    exact congrArg (fun k => decide (k % 2 = 1)) hw
  have htd : 2 < thresholdDegree (parity 3) := by
    rw [thresholdDegree_parity]
    decide
  have had : 2 < approxDegree (1 / 3 : ℝ≥0) (parity 3) :=
    lt_of_lt_of_le htd (thresholdDegree_le_approxDegree (by norm_num) (parity 3))
  exact ⟨exists_symmetric_ptf_thresholdDegree isSymmetric_majority,
    exists_symmetric_approx_approxDegree isSymmetric_majority,
    exists_symmetric_hasSignDual_of_lt_thresholdDegree hpar_sym htd,
    exists_symmetric_hasApproxDual_of_lt_approxDegree hpar_sym had⟩

/-- Proper subgroup orbit averaging (`⟨swap 0 1⟩ ≤ Perm (Fin 3)`): exercises `orbitAverage_perm`,
`orbitAverage_idempotent`, `orbitAverage_const`, `fourierCoeff_orbitAverage`, and dual-certificate
preservation under a nontrivial proper subgroup. -/
example :
    let G : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let f : BitString 3 → Bool := parityOn ({0, 1} : Finset (Fin 3))
    let p : BitString 3 → ℝ := fun x => bitVal ℝ (x 0)
    orbitAverage G p ![false, true, false] = orbitAverage G p ![true, false, false] ∧
    orbitAverage G (orbitAverage G p) = orbitAverage G p ∧
    orbitAverage G (fun _ => (3 : ℝ)) ![false, false, false] = 3 ∧
    HasSignDual 1 f (orbitAverage G (chi ℝ ({0, 1} : Finset (Fin 3)))) ∧
    HasApproxDual (1 / 3 : ℝ) 1 f
      (orbitAverage G (fun x => -chi ℝ ({0, 1} : Finset (Fin 3)) x)) := by
  intro G f p
  have hswap : Equiv.swap (0 : Fin 3) 1 ∈ G := Subgroup.mem_zpowers _
  have hperm_eq : (fun i : Fin 3 => (![true, false, false] : BitString 3) (Equiv.swap 0 1 i)) =
      ![false, true, false] := by
    funext i
    fin_cases i <;> decide
  have hf_inv : ∀ π ∈ G, ∀ x : BitString 3, f (fun i => x (π i)) = f x := by
    intro π hπ x
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hπ
    have hpow : ∀ n : ℤ,
        f (fun i => x (((Equiv.swap (0 : Fin 3) 1) ^ n) i)) = f x := by
      intro n
      have hsq : Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ) = 1 := by
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, Equiv.swap_mul_self]
      have hmod : Equiv.swap (0 : Fin 3) 1 ^ n =
          if n % 2 = 0 then 1 else Equiv.swap (0 : Fin 3) 1 := by
        have hdiv := Int.emod_add_mul_ediv n 2
        rw [← hdiv, zpow_add, zpow_mul, hsq, one_zpow, mul_one]
        rcases Int.emod_two_eq_zero_or_one n with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hmod]
      split_ifs
      · rfl
      · revert x
        decide
    exact hpow k
  have hdual : HasSignDual 1 f (chi ℝ ({0, 1} : Finset (Fin 3))) :=
    hasSignDual_parityOn (by decide)
  have happrox : HasApproxDual (1 / 3 : ℝ) 1 f (fun x => -chi ℝ ({0, 1} : Finset (Fin 3)) x) :=
    hdual.hasApproxDual (by norm_num)
  refine ⟨?_, orbitAverage_idempotent G p, orbitAverage_const G 3 _,
    hdual.orbitAverage G hf_inv, happrox.orbitAverage G (by norm_num) hf_inv⟩
  rw [← hperm_eq]
  exact orbitAverage_perm G p hswap ![true, false, false]

/-! #### Axiom guards for `Cslib.BooleanAnalysis` headline theorems -/

/--
info: 'Cslib.BooleanAnalysis.thresholdDegree_le_approxDegree' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BooleanAnalysis.thresholdDegree_le_approxDegree

/--
info: 'Cslib.BooleanAnalysis.lt_thresholdDegree_iff_exists_hasSignDual' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BooleanAnalysis.lt_thresholdDegree_iff_exists_hasSignDual

/--
info: 'Cslib.BooleanAnalysis.lt_approxDegree_iff_exists_hasApproxDual' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BooleanAnalysis.lt_approxDegree_iff_exists_hasApproxDual

/--
info: 'Cslib.BooleanAnalysis.exists_symmetric_ptf_thresholdDegree' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BooleanAnalysis.exists_symmetric_ptf_thresholdDegree

/--
info: 'Cslib.BooleanAnalysis.exists_symmetric_approx_approxDegree' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BooleanAnalysis.exists_symmetric_approx_approxDegree

end ThresholdDegreeAPI

end CslibFrontierTests.Foundations.BooleanAnalysis.ThresholdDegree
