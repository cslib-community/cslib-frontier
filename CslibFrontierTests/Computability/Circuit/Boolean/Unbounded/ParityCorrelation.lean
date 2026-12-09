/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation`

Concrete non-vacuity witnesses exercising:
1. `abs_dens_agree_parity_sub_half_eq` on `n = 2` for `x 0 && x 1`;
2. `abs_expect_signVal_dnf_mul_parity_le` on a concrete width-`1` DNF on `17` bits;
3. `abs_expect_signVal_mul_parity_le_of_depthWith_le`,
   `abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le`, and
   `abs_expect_signVal_mul_parity_le_add_of_depthWith_le` on concrete `AND` circuits;
4. `eventually_abs_expect_signVal_mul_parity_le_of_polySize` for quadratic depth-`1` `AC⁰` circuits.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Unbounded.ParityCorrelation

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean.Unbounded Finset
open scoped BigOperators

/-- Exact agreement-density / parity-correlation identity on `n = 2` for `f x = x 0 && x 1`:
`f` agrees with `parity 2` on `1` of `4` inputs (`|1 / 4 - 1 / 2| = 1 / 4`). -/
example :
    let f : BooleanFunction 2 := fun x => x 0 && x 1
    |((#{x : BitString 2 | f x = parity 2 x} : ℝ) / (2 : ℝ) ^ 2) - 1 / 2| = 1 / 4 ∧
      |𝔼 x : BitString 2, signVal (f x) * signVal (parity 2 x)| = 1 / 2 := by
  intro f
  have hcard : #{x : BitString 2 | f x = parity 2 x} = 1 := by decide
  have hdens : |((#{x : BitString 2 | f x = parity 2 x} : ℝ) / (2 : ℝ) ^ 2) - 1 / 2| = 1 / 4 := by
    rw [hcard]
    norm_num
  have hrel := abs_dens_agree_parity_sub_half_eq f
  refine ⟨hdens, ?_⟩
  linarith

/-- Concrete width-`1` DNF (`x 0`) on `17` bits: `abs_expect_signVal_dnf_mul_parity_le` bounds its
parity correlation by `1 / 2 ^ (17 / 17) = 1 / 2`. -/
example :
    let D : DNF (Fin 17) := [[(0, true)]]
    D.eval (fun _ => true) = true ∧ D.eval (fun _ => false) = false ∧
      |𝔼 x : BitString 17, signVal (D.eval x) * signVal (parity 17 x)| ≤ 1 / 2 := by
  intro D
  have h := abs_expect_signVal_dnf_mul_parity_le (n := 17) (w := 1) D (by
    intro t ht
    rw [List.mem_singleton.mp ht]
    simp)
  refine ⟨rfl, rfl, ?_⟩
  norm_num at h
  exact h

/-- Concrete depth-`1` circuit (`x 0 && x 1` on `n = 578` bits): non-constant evaluation and
Håstad parity correlation bounds (`≤ 1 / 4` via `s = 2`, `≤ 2 / 2 ^ (578 / 17)` via real exponent
`1 / 1`, and two-parameter `d = 2` bound `≤ 1 / 4 + 1 / 4 = 1 / 2`). -/
example :
    let h2 : 2 ≤ 578 := by omega
    let C : Circuit signature 578 1 := Circuit.oneGate (σ := signature) (.and 2) (Fin.castLE h2)
    C.eval interpretation (fun _ => true) 0 = true ∧
      C.eval interpretation (fun _ => false) 0 = false ∧
      |𝔼 x : BitString 578,
        signVal (C.eval interpretation x 0) * signVal (parity 578 x)| ≤ 1 / 4 ∧
      |𝔼 x : BitString 578,
        signVal (C.eval interpretation x 0) * signVal (parity 578 x)| ≤
          2 / (2 : ℝ) ^ ((578 : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹) / 17) ∧
      |𝔼 x : BitString 578,
        signVal (C.eval interpretation x 0) * signVal (parity 578 x)| ≤ 1 / 2 := by
  intro h2 C
  have hd1 : C.depthWith andOrCost ≤ 1 :=
    (C.depthWith_le_depth andOrCost_le_one).trans
      (Circuit.depth_oneGate (σ := signature) (.and 2) (Fin.castLE h2)).le
  have hsz : C.size = 1 := Circuit.size_oneGate (σ := signature) (.and 2) (Fin.castLE h2)
  have h1 := abs_expect_signVal_mul_parity_le_of_depthWith_le (C := C) (s := 2) (d := 1)
    le_rfl le_rfl hd1 (by decide)
  rw [hsz] at h1
  norm_num at h1
  have h2r := abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le (C := C) (d := 1)
    le_rfl hd1 (by decide)
  rw [hsz] at h2r
  have h2r' :
      |𝔼 x : BitString 578, signVal (C.eval interpretation x 0) * signVal (parity 578 x)| ≤
        2 / (2 : ℝ) ^ ((578 : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹) / 17) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one] using h2r
  have hadd := abs_expect_signVal_mul_parity_le_add_of_depthWith_le (C := C) (s := 2) (d := 2)
    le_rfl le_rfl (hd1.trans (by omega)) (by decide)
  have handOr : #{k | (C.program.lines k).op ≠ .not} ≤ 1 :=
    (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin, hsz])
  have hadd' :
      (#{k | (C.program.lines k).op ≠ .not} : ℝ) / (2 : ℝ) ^ 2 +
        1 / (2 : ℝ) ^ (578 / 17 / (16 * 2 + 1) ^ (2 - 2) / (16 * (2 - 1) + 1)) ≤ 1 / 2 := by
    have hR : (#{k | (C.program.lines k).op ≠ .not} : ℝ) ≤ 1 := by exact_mod_cast handOr
    have hdiv : 578 / 17 / (16 * 2 + 1) ^ (2 - 2) / (16 * (2 - 1) + 1) = 2 := by decide
    rw [hdiv]
    linarith
  exact ⟨by decide, by decide, h1, h2r', hadd.trans hadd'⟩

/-- Asymptotic instantiation: quadratic-size depth-`1` circuits eventually have parity correlation
at most `2 ^ (-n / 34)`. -/
example :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ C : Circuit signature n 1,
      C.depthWith andOrCost ≤ 1 → C.size ≤ n ^ 2 →
      |𝔼 x : BitString n, signVal (C.eval interpretation x 0) * signVal (parity n x)| ≤
        (2 : ℝ) ^ (-((n : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹) / 34)) :=
  eventually_abs_expect_signVal_mul_parity_le_of_polySize (d := 1) le_rfl
    ⟨2, Filter.Eventually.of_forall fun _ => le_rfl⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Unbounded.ParityCorrelation
