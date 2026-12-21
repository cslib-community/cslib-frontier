/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazApprox
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazInterpolation
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazTriangleDAG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Harnik–Raz tests for `RealWPluck`

Concrete parameter schedule, `padToN` out-of-range truncation, degree-`0` (`k = 0`) boundary,
`IsValid` positive/negative witnesses, `approxWire` active vs. dummy coordinate evaluation,
YES/NO/inactive-regime (`k = 1`) boundaries for `harnikRazFn`, quantitative `10^6 < S` lower-bound
non-vacuity for `MonotoneRealCircuit` and `TriangleDAG`, and asymptotic slope positivity
(`1 / 10 < 1 / (4 √3)`, `1 / 20 < 1 / (8 √3)`) with a concrete active-regime witness for
`HarnikRazAsymptotics`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRaz

open Cslib.Circuits.Monotone.RealWPluck

/-! ### Parameter schedule, `padToN`, and `k = 0` boundary -/

example :
    hrL 1 = 0 ∧ hrM 2 1 = 14 ∧ hrB 2 1 = 3 ∧ hrR 2 1 = 408 ∧
      hrBits 2 1 = 12 ∧ hrQ 2 1 = 4096 ∧ hrD 2 1 = 2 ∧
      hrCol 2 1 = 24 ∧ hrN 2 1 = 98304 ∧ hrEll 2 0 = 10 ∧
      padToN (m := 2) (q := 3) 6 {(0, 1), (1, 2)} = ({1, 5} : Finset (Fin 6)) ∧
      padToN (m := 2) (q := 3) 4 {(0, 1), (1, 2)} = ({1} : Finset (Fin 4)) := by
  decide

example (P Q : Fin (hrD 0 1) → Fin (hrQ 0 1)) (x y : Fin (hrQ 0 1)) :
    hrPolyEval 0 1 P x = hrPolyEval 0 1 Q y ∧
      hrPolyProb 0 1 (fun R => hrGraph 0 1 R = ∅) = 1 := by
  constructor
  · unfold hrPolyEval
    have hzero (f : Fin (hrD 0 1) → GaloisField 2 (hrBits 0 1)) : (∑ j, f j) = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 j
    simp only [hzero]; rfl
  · have htrue : (fun R : Fin (hrD 0 1) → Fin (hrQ 0 1) => hrGraph 0 1 R = ∅) = fun _ => True := by
      funext R; apply propext
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      unfold hrGraph
      refine Finset.image_eq_empty.mpr ?_
      ext i; exact absurd i.isLt (by unfold hrCol; omega)
    rw [htrue, hrPolyProb_true]

/-! ### `IsValid` boundary and `2`-wise independence -/

example :
    IsValid ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∧
    ¬ IsValid ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∧
    (let T : Finset (Fin (hrCol 2 1) × Fin (hrQ 2 1)) :=
      {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)}
    hrPolyProb 2 1 (fun P => T ⊆ hrGraph 2 1 P) = ((4096 : ℝ) ^ 2)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hfst
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at hfst; exact absurd hfst (by decide)
    · rw [Finset.mem_singleton.mp ha'] at hfst ⊢
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd hfst (by decide)
      · rw [Finset.mem_singleton.mp hb']
  · intro h; exact absurd (h (0, 0) (by simp) (0, 1) (by simp) rfl) (by decide)
  · intro T
    have hvalid : IsValid T := fun a ha b hb hfst => by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · rw [Finset.mem_singleton.mp hb'] at hfst
          exact absurd (congrArg Fin.val hfst) (by decide)
      · rw [Finset.mem_singleton.mp ha'] at hfst ⊢
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd (congrArg Fin.val hfst) (by decide)
        · rw [Finset.mem_singleton.mp hb']
    have hcard : T.card = 2 := by
      rw [Finset.card_pair]
      intro h; exact absurd (congrArg (fun p : Fin (hrCol 2 1) × Fin (hrQ 2 1) => p.1.val) h)
        (by decide)
    rw [hrPolyProb_subset_hrGraph (k := 2) (ℓ := 1) (by decide) T hvalid (by rw [hcard]; decide),
      hcard, show hrQ 2 1 = 4096 by decide]
    norm_num

/-! ### `approxWire` active vs. dummy coordinate and interior `hrEll` -/

example :
    let N := hrN 2 1 + 1
    have hCol : 0 < hrCol 2 1 := Nat.mul_pos (by decide) (by unfold hrBits; omega)
    have hQ : 0 < hrQ 2 1 := hrQ_pos 2 1
    let F : Fin 0 → WeightedFamily (Fin (hrCol 2 1) × Fin (hrQ 2 1)) := Fin.elim0
    let z : Finset (Fin (hrCol 2 1) × Fin (hrQ 2 1)) := {(⟨0, hCol⟩, ⟨0, hQ⟩)}
    (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨0, by omega⟩)).eval z = 1 ∧
      (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨hrN 2 1, by omega⟩)).eval z = 0 ∧
      hrEll 2 (hrN 2 10 + 1) = 10 := by
  intro N hCol hQ F z
  refine ⟨?_, ?_, ?_⟩
  · rw [approxWire_eval_input]
    have hmem : (⟨0, by omega⟩ : Fin N) ∈ padToN N z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨0, hCol⟩, ⟨0, hQ⟩, Finset.mem_singleton_self _, by simp⟩
    split_ifs; rfl
  · rw [approxWire_eval_input]
    have hnot : (⟨hrN 2 1, by omega⟩ : Fin N) ∉ padToN N z := by
      unfold padToN; rw [Finset.mem_filter]
      rintro ⟨_, i, j, _, heq⟩
      have hlt : i.val * hrQ 2 1 + j.val < hrCol 2 1 * hrQ 2 1 :=
        calc i.val * hrQ 2 1 + j.val < i.val * hrQ 2 1 + hrQ 2 1 := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * hrQ 2 1 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ hrCol 2 1 * hrQ 2 1 := Nat.mul_le_mul_right _ i.isLt
      change i.val * hrQ 2 1 + j.val = hrCol 2 1 * hrQ 2 1 at heq; omega
    split_ifs; rfl
  · have hspec := hrEll_spec (k := 2) (N := hrN 2 10 + 1) (by decide) (Nat.le_succ _)
    have h10_le : 10 ≤ hrEll 2 (hrN 2 10 + 1) := hspec.left
    have hstep_gap : hrN 2 10 + 1 < hrN 2 11 := by
      have hb10 : hrBits 2 10 = 16 := by decide
      have hb11 : hrBits 2 11 = 16 := by decide
      unfold hrN hrCol hrQ; rw [hb10, hb11]; norm_num
    by_contra hne
    have h11 : 11 ≤ hrEll 2 (hrN 2 10 + 1) := by omega
    have hmono := hrN_mono_from (k := 2) (by decide) (by decide) h11
    omega

/-! ### YES/NO/inactive boundaries and quantitative `10^6 < S` non-vacuity -/

example :
    let N := hrN 2 10
    let P₀ : Fin (hrD 2 (hrEll 2 N)) → Fin (hrQ 2 (hrEll 2 N)) := fun _ => ⟨0, hrQ_pos 2 _⟩
    harnikRazFn 2 N (padToN N (hrGraph 2 (hrEll 2 N) P₀)) ∧
      ¬ harnikRazFn 2 N ∅ ∧ ¬ harnikRazFn 1 0 Finset.univ := by
  intro N P₀
  refine ⟨harnikRazFn_padToN_hrGraph (k := 2) (N := N) le_rfl
      (by decide : hrN 2 (max 10 2) ≤ N) P₀,
    not_harnikRazFn_empty 2 N, by unfold harnikRazFn; simp⟩

example {S : ℕ} (C : MonotoneRealCircuit 2 (hrN 2 10) S)
    (hcomp : ComputesBoolFn C (harnikRazFn 2 (hrN 2 10))) : 1000000 < S := by
  have hN : hrN 2 (max 10 2) ≤ hrN 2 10 := by rw [show max 10 2 = 10 by decide]
  have hlb := (harnikRaz_exact_size_lb (k := 2) le_rfl hN C hcomp).right
  rw [hrEll_hrN (k := 2) le_rfl (by omega)] at hlb
  have hnum : (1000000 : ℝ) < (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) := by norm_num
  exact_mod_cast lt_of_lt_of_le hnum hlb

example {S : ℕ}
    (T : TriangleDAG (hrN 2 (hrEll 2 (hrN 2 10))) S
      (hrYesSet (hrEll 2 (hrN 2 10))) (hrNoSet (hrEll 2 (hrN 2 10)))) : 1000000 < S := by
  have hlb := harnikRaz_triangleDAG_size_lb (N := hrN 2 10) le_rfl T
  have h20 := (hrP2_no_sound (k := 2) (ℓ := 10) le_rfl (by decide)).right
  rw [hrEll_hrN (k := 2) le_rfl (by omega)] at hlb
  have h1 : (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) ≤
      (1 - ((hrQ 2 10 : ℝ) ^ (hrD 2 10))⁻¹) * (4 : ℝ) ^ (10 : ℕ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnum : (1000000 : ℝ) < (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) := by norm_num
  exact_mod_cast lt_of_lt_of_le hnum (h1.trans hlb)

/-! ### Asymptotic slopes and active-regime witness (`HarnikRazAsymptotics`) -/

section HarnikRazAsymptotics

/-- The fan-in-2 base-2 asymptotic slope `1 / (4 √3)` strictly exceeds `1 / 10`, so the
`harnikRaz_asymptotic_kary_lb` exponent bound is strictly positive at `ε = 1 / 10`. -/
example : (1 : ℝ) / 10 < 1 / (4 * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 4 * Real.sqrt 3 := by
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- The exponentially-weak-advantage slope `1 / (8 √3)` strictly exceeds `1 / 20`. -/
example : (1 : ℝ) / 20 < 1 / (8 * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 8 * Real.sqrt 3 := by
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- In the active regime `N ≥ hrN 2 10`, `harnikRaz_asymptotic_kary_lb` and `eventually_hrEll_ge`
yield a concrete witness `N` with `100 ≤ hrEll 2 N` and strictly positive base-2 bound. -/
example : ∃ N : ℕ, hrN 2 10 ≤ N ∧ 100 ≤ hrEll 2 N ∧
    (0 : ℝ) < Real.logb 2 ((1 : ℝ) * (4 : ℝ) ^ hrEll 2 N) := by
  obtain ⟨N₁, hN₁⟩ := eventually_hrEll_ge (k := 2) le_rfl 100
  have hEv := harnikRaz_asymptotic_kary_lb.right 1 ((1 : ℝ) / 10) (by norm_num) (by norm_num)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₂, hN₂⟩ := hEv
  let N := max (max 2 (hrN 2 10)) (max N₁ N₂)
  refine ⟨N, le_trans (le_max_right _ _) (le_max_left _ _),
    hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  have hbound := (hN₂ N (le_trans (le_max_right _ _) (le_max_right _ _))).left
  have hslope : (0 : ℝ) < 1 / (4 * Real.sqrt 3) - 1 / 10 := by
    have hsq : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) < 4 * Real.sqrt 3 := by
      have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hlt : (1 : ℝ) / 10 < 1 / (4 * Real.sqrt 3) := by
      rw [div_lt_div_iff₀ (by norm_num) hpos]
      linarith
    linarith
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hlog_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) (Real.log_pos (by norm_num))
  have hrhs_pos : (0 : ℝ) < (1 / (4 * Real.sqrt 3) - 1 / 10) *
      (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) :=
    mul_pos hslope (div_pos hsqrt_pos hlog_pos)
  linarith

end HarnikRazAsymptotics

end CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRaz
