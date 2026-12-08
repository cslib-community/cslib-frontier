/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.NOF.ExactlyNMulti

/-!
# Client tests for `k`-player NOF Exactly-N

Verifies concrete evaluation, `k`-player Chandra–Furst–Lipton converse instantiations (cube and
simplex colorings), non-vacuity of `lt_ecomplexityFun_multi_of_cornerFree_bound`, unconditional
`k`-player divergence via Hales–Jewett, `k`-player Behrend upper bounds, and `k ≥ 3` vs. `k = 2`
separations.
-/

namespace CslibFrontierTests.Computability.Communication.NOF.ExactlyNMulti

open Cslib.Communication.NOF
open Cslib.Communication.NOF.ExactlyN

/-! ### Concrete evaluation -/

example : exactlyNMulti 3 5 ![1, 2, 2] = true := by decide

example : exactlyNMulti 3 5 ![1, 2, 3] = false := by decide

example : exactlyNMulti 4 7 ![1, 2, 1, 3] = true := by decide

example : exactlyNMulti 4 7 ![1, 2, 2, 3] = false := by decide

example : exactlyNMulti 3 10 = exactlyN 10 := exactlyNMulti_three 10

/-! ### Concrete `k`-player CFL converse, Behrend upper bound, and `k = 2` vs. `k ≥ 3` witnesses -/

/-- Concrete `k = 4` vs. `k = 2` separation at `N = 2 ^ 30`. -/
example :
    Protocol.ecomplexityFun (exactlyNMulti 4 (2 ^ 30)) <
      Protocol.ecomplexityFun (exactlyNMulti 2 (2 ^ 30)) :=
  ecomplexityFun_multi_lt_two (by decide) le_rfl

/-- Concrete `k = 2` bracket up to one bit at `N = 15`: `4 ≤ D₂(Exactly-15) ≤ 5`. -/
example :
    (4 : ℕ∞) ≤ Protocol.ecomplexityFun (exactlyNMulti 2 15) ∧
      Protocol.ecomplexityFun (exactlyNMulti 2 15) ≤ (5 : ℕ∞) := by
  have hclog : Nat.clog 2 (15 + 1) = 4 := by decide
  have hlo := clog_le_ecomplexityFun_multi_two 15
  have hhi := ecomplexityFun_multi_two_le 15
  rw [hclog] at hlo hhi
  exact ⟨by simpa using hlo, by simpa using hhi⟩

/-- Concrete 4-player cube-coloring converse witness (`N = 1`, `d = 3`, parity coloring into `2`
`IsMultiCornerFree` classes): `D₄(Exactly-1) ≤ 4`. -/
example : Protocol.ecomplexityFun (exactlyNMulti 4 1) ≤ 4 := by
  let χ : (Fin 3 → ℕ) → Fin 2 := fun a => ⟨(a 0 + a 1 + a 2) % 2, Nat.mod_lt _ (by decide)⟩
  have hχ : ∀ c : Fin 2, IsMultiCornerFree {a : Fin 3 → ℕ | (∀ j, a j ≤ 1) ∧ χ a = c} := by
    rintro c a b ⟨⟨ha_le, hca⟩, haxis, hsum⟩
    have ha0 : a 0 ≤ 1 := ha_le 0
    have ha1 : a 1 ≤ 1 := ha_le 1
    have ha2 : a 2 ≤ 1 := ha_le 2
    have hb0 : b 0 ≤ 1 := by simpa [Function.update] using (haxis 0).1 0
    have hb1 : b 1 ≤ 1 := by simpa [Function.update] using (haxis 1).1 1
    have hb2 : b 2 ≤ 1 := by simpa [Function.update] using (haxis 2).1 2
    have hca' : (a 0 + a 1 + a 2) % 2 = c.val := congrArg Fin.val hca
    have hc0' : (b 0 + a 1 + a 2) % 2 = c.val := by
      have := congrArg Fin.val (haxis 0).2
      simpa [χ, Function.update] using this
    have hs01 : a 0 + b 1 = b 0 + a 1 := hsum 0 1
    have hs02 : a 0 + b 2 = b 0 + a 2 := hsum 0 2
    have h0 : a 0 = b 0 := by omega
    have h1 : a 1 = b 1 := by omega
    have h2 : a 2 = b 2 := by omega
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have h := ecomplexityFun_multi_le_of_cube_coloring (d := 3) (N := 1) (by decide) χ hχ
  have hclog : Nat.clog 2 2 + 3 = 4 := by decide
  simpa [hclog] using h

/-- Concrete 4-player simplex-coloring converse witness (`N = 1`, `d = 3`, origin vs. weight-1):
`D₄(Exactly-1) ≤ 5`. -/
example : Protocol.ecomplexityFun (exactlyNMulti 4 1) ≤ 5 := by
  let χ : (Fin 3 → ℕ) → Fin 2 := fun a => if a 0 + a 1 + a 2 = 0 then 0 else 1
  have hχ : ∀ c : Fin 2, IsMultiCornerFree {a : Fin 3 → ℕ | ∑ j, a j ≤ 1 ∧ χ a = c} := by
    rintro c a b ⟨⟨ha_sum, hca⟩, haxis, hsum⟩
    rw [Fin.sum_univ_three] at ha_sum
    have h0_sum : b 0 + a 1 + a 2 ≤ 1 := by
      simpa [Fin.sum_univ_three, Function.update] using (haxis 0).1
    have h1_sum : a 0 + b 1 + a 2 ≤ 1 := by
      simpa [Fin.sum_univ_three, Function.update] using (haxis 1).1
    have h2_sum : a 0 + a 1 + b 2 ≤ 1 := by
      simpa [Fin.sum_univ_three, Function.update] using (haxis 2).1
    have hc0 : (if b 0 + a 1 + a 2 = 0 then (0 : Fin 2) else 1) = c := by
      simpa [χ, Function.update] using (haxis 0).2
    have hs01 : a 0 + b 1 = b 0 + a 1 := hsum 0 1
    have hs02 : a 0 + b 2 = b 0 + a 2 := hsum 0 2
    dsimp only [χ] at hca
    have h0 : a 0 = b 0 := by split_ifs at hca hc0 <;> omega
    have h1 : a 1 = b 1 := by omega
    have h2 : a 2 = b 2 := by omega
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have h := ecomplexityFun_multi_le_of_simplex_coloring (d := 3) (N := 1) (by decide) χ hχ
  have hclog : Nat.clog 2 (2 + 1) + 3 = 5 := by decide
  simpa [hclog] using h

/-- Non-vacuity witness discharging the `hcorner` density premise of
`lt_ecomplexityFun_multi_of_cornerFree_bound` at `d = 1` for every `c` and `N ≥ 2 ^ c`
(`M = 2 ^ c + 1`): every `1`-dimensional corner-free set is subsingleton, so `#A ≤ 1`. -/
example (c N : ℕ) (hN : 2 ^ c ≤ N) :
    (c : ℕ∞) < Protocol.ecomplexityFun (exactlyNMulti 2 N) := by
  refine lt_ecomplexityFun_multi_of_cornerFree_bound (d := 1) (M := 2 ^ c + 1)
    (Nat.le_add_left 1 _) (by simpa using hN) fun A _ hcf => ?_
  have hcard : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    refine hcf ⟨ha, fun j => ?_, fun j₁ j₂ => ?_⟩
    · have hupd : Function.update a j (b j) = b := by
        funext i
        rw [Subsingleton.elim i j, Function.update_self]
      simpa [hupd] using hb
    · rw [Subsingleton.elim j₁ j₂, add_comm]
  have hA : (A.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < (2 ^ c : ℝ) := by positivity
  have hlt : (1 : ℝ) < (2 ^ c : ℝ)⁻¹ * ((2 ^ c + 1 : ℕ) : ℝ) ^ 1 := by
    rw [pow_one, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      mul_add, inv_mul_cancel₀ hpos.ne', mul_one]
    have hinv : (0 : ℝ) < (2 ^ c : ℝ)⁻¹ := inv_pos.mpr hpos
    linarith
  exact lt_of_le_of_lt hA hlt

/-- Unconditional 4-player NOF divergence witness via `tendsto_ecomplexityFun_multi`. -/
example :
    Filter.Tendsto (fun N => Protocol.ecomplexityFun (exactlyNMulti 4 N))
      Filter.atTop (nhds ⊤) :=
  tendsto_ecomplexityFun_multi (d := 3) (by decide)

end CslibFrontierTests.Computability.Communication.NOF.ExactlyNMulti
