/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: the LibreVNA client of the delta-sigma modulators)

public import CslibFrontier.Languages.Electrical.DeltaSigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The LibreVNA's MAX2871 synthesizers with a declared delta-sigma modulator

The client of #10441 milestone 4. The LibreVNA (jankae/LibreVNA, GPL-3.0, commit
`e21e2fe218b7cc61dca85f3897a945711118389d`) drives two MAX2871 fractional-N synthesizers. This
file uses only facts about its firmware, with the file and line locators recorded in #9978; it
contains no LibreVNA code or comments.

* Both synthesizers use a 100 MHz phase-detector reference, or 99 MHz to move integer-boundary
  spurs (`Hardware.hpp:43`, `VNA.cpp:53`).
* The VCO runs over 3.0–6.1 GHz, so the programmed divider is `N ∈ [30, 61]` (#9978, from
  `max2871.hpp:72` and `max2871.cpp:136–167`).
* The firmware enforces `19 ≤ N ≤ 4091` and a fraction `F / M` with `M ≤ 4095`
  (`max2871.cpp:187–200`).
* It runs the sigma-delta in low-noise mode, `SDN = 00` (`max2871.cpp:45`), and switches to
  integer mode when `F = 0` (`max2871.cpp:39–40`).

**The declared modulator.** The MAX2871 datasheet (19-7106 Rev 4) gives no modulator order or
architecture. Every row below therefore **declares** the modulator: a MASH 1-1-1 from the reset
state, with a second-order MASH as the alternative. The range row is repeated for every order
up to 4, to show that its conclusion does not depend on the declaration.

* **Programmed divider** (`programmed_N_mem`): for every VCO frequency in `[3000, 6100]` MHz and
  either reference, the integer part of the divide ratio lies in `[30, 61]`.
* **Instantaneous divider** (`divider_mem_of_order_le_four`, `divider_mem_mash111`): with any
  modulator of order at most 4, any fraction (or input sequence) with values at most `M`, seeds
  below `M` and cleared registers, `N + y n` stays in `[23, 69]`; with the declared MASH 1-1-1 it
  stays in `[27, 65]`. Both lie inside the frac-N limits `[19, 4091]` (datasheet pp. 14–15, and
  the firmware's limits), with margins of at least 4 and 8 at the low end. So the range is safe
  under either reading of the datasheet's limits.
* **Banerjee's guideline**, as a report, not a theorem: Banerjee's Table 21.6 (p. 177) recommends
  "at least 50 to use the 4th order modulator, 30 to use the 3rd Order Modulator, and 15 use the
  2nd order modulator". The LibreVNA's `N` starts at 30, so the declared MASH 1-1-1 meets it
  over the whole range, while a fourth-order modulator would not for `N < 50`.
* **Periods and line spacing** (`period_mash111_le`): for every fraction the firmware can
  program (`M ≤ 4095`), the state period of the declared MASH 1-1-1 is at most `24570`, so its
  spectral lines are spaced at least `100 MHz / 24570 ≈ 4.07 kHz` apart (`99 MHz / 24570` with
  the other reference). For a declared sample of VCO frequencies whose fraction is exact with
  `M ≤ 4095` the rows give the period and the line spacing `f_PFD / P` of both declared
  modulators. The firmware computes the fraction by a best rational approximation with
  `M ≤ 4095` (`max2871.cpp:187–222`, whose algorithm this file does not model); the sample
  assumes it returns the exact fraction when one exists with `M ≤ 4095`.
-/

public section

namespace CslibFrontierTests.DeltaSigmaLibreVNA

open Cslib.Electrical.DeltaSigma

/-- The integer part `N` of the divide ratio `f_VCO / r` lies in `[30, 61]` for every VCO
frequency in `[3000, 6100]` MHz and either reference, `r = 99` or `100` MHz. -/
theorem programmed_N_mem {r f : ℚ} (hr : r = 99 ∨ r = 100) (hf : 3000 ≤ f ∧ f ≤ 6100) {N : ℕ}
    (hN : (N : ℚ) * r ≤ f ∧ f < (N + 1) * r) : 30 ≤ N ∧ N ≤ 61 := by
  have h1 : (N : ℚ) < 62 := by rcases hr with rfl | rfl <;> nlinarith [hN.1, hf.2]
  have h2 : (29 : ℚ) < N := by rcases hr with rfl | rfl <;> nlinarith [hN.2, hf.1]
  constructor
  · exact_mod_cast (show (30 : ℚ) ≤ N by
      have : (29 : ℕ) < N := by exact_mod_cast h2
      exact_mod_cast this)
  · have : N < 62 := by exact_mod_cast h1
    omega

/-- **Divider row, any order up to 4.** With a MASH 1-1-…-1 of order at most 4, inputs at most
`M`, seeds below `M` and cleared registers, a programmed `N ∈ [30, 61]` keeps the instantaneous
ratio `N + y n` in `[23, 69] ⊆ [19, 4091]`. -/
theorem divider_mem_of_order_le_four {M k : ℕ} (hk : k ≤ 3) {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M)
    {s : List MASH.Stage} (hs : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M)
    (hreg : ∀ t ∈ s, t.reg = 0) {N : ℤ} (hN : 30 ≤ N ∧ N ≤ 61) (n : ℕ) :
    N + runOutput (MASH.step M) x s n ∈ Set.Icc (23 : ℤ) 69 := by
  have h := MASH.output_mem_Icc hx hs hacc hreg n
  have h8 : (2 : ℤ) ^ k ≤ 8 := by interval_cases k <;> norm_num
  simp only [Set.mem_Icc] at h ⊢
  constructor <;> linarith [h.1, h.2, hN.1, hN.2]

/-- **Divider row, declared MASH 1-1-1.** With the declared third-order MASH, `N + y n` stays
in `[27, 65]`, at least 8 above the frac-N minimum of 19. -/
theorem divider_mem_mash111 {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {s : List MASH.Stage}
    (hs : s.length = 3) (hacc : ∀ t ∈ s, t.acc < M) (hreg : ∀ t ∈ s, t.reg = 0) {N : ℤ}
    (hN : 30 ≤ N ∧ N ≤ 61) (n : ℕ) :
    N + runOutput (MASH.step M) x s n ∈ Set.Icc (27 : ℤ) 65 := by
  have h := MASH.output_mem_Icc (k := 2) hx hs hacc hreg n
  simp only [Set.mem_Icc] at h ⊢
  norm_num at h
  constructor <;> linarith [h.1, h.2, hN.1, hN.2]

/-- The rows lie inside the frac-N limits `[19, 4091]`. -/
example : Set.Icc (23 : ℤ) 69 ⊆ Set.Icc 19 4091 ∧ Set.Icc (27 : ℤ) 65 ⊆ Set.Icc 19 4091 :=
  ⟨Set.Icc_subset_Icc (by norm_num) (by norm_num), Set.Icc_subset_Icc (by norm_num) (by norm_num)⟩

/-- **Period row, every programmable fraction.** For every fraction `F / M` with
`0 < M ≤ 4095`, the declared MASH 1-1-1 has a state period of at most `6 · 4095 = 24570` from
reset, so its spectral lines are at multiples of at least `f_PFD / 24570`. -/
theorem period_mash111_le {F M : ℕ} (hM : 0 < M) (hM' : M ≤ 4095) :
    Function.minimalPeriod (fun s => (MASH.step M F s).2) (MASH.reset 3) ≤ 24570 := by
  rw [MASH.minimalPeriod_reset hM F (by norm_num), MASH.period]
  have h6 : Nat.lcmUpto 3 = 6 := by decide +kernel
  have hle : M / Nat.gcd F M ≤ M := Nat.div_le_self _ _
  have hg : Nat.gcd (Nat.lcmUpto 3) ((M / Nat.gcd F M) ^ 3) ≤ 6 := by
    rw [h6]; exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left _ _)
  calc M / Nat.gcd F M * Nat.gcd (Nat.lcmUpto 3) ((M / Nat.gcd F M) ^ 3)
      ≤ M * 6 := Nat.mul_le_mul hle hg
    _ ≤ 24570 := by omega

/-- In integer mode (`F = 0`) the modulator from reset is constant: period 1, no fractional
lines. -/
example {M : ℕ} (hM : 0 < M) :
    Function.minimalPeriod (fun s => (MASH.step M 0 s).2) (MASH.reset 3) = 1 := by
  rw [MASH.minimalPeriod_reset hM 0 (by norm_num), Nat.gcd_zero_left, Nat.div_self hM]
  decide +kernel

/-- **A declared sample of VCO frequencies** (MHz), each `(N + F / M) · r` exactly with
`M ≤ 4095`, and the periods `P₃` (declared MASH 1-1-1) and `P₂` (second-order MASH) of the
modulator state from reset:

| `f_VCO` | `r` | `N` | `F / M` | `P₃` | `P₂` |
|---|---|---|---|---|---|
| 3000.1 | 100 | 30 | 1/1000 | 2000 | 2000 |
| 3000 | 99 | 30 | 10/33 | 99 | 33 |
| 4321.5 | 100 | 43 | 43/200 | 400 | 400 |
| 6000.75 | 100 | 60 | 3/400 | 800 | 800 |

The line spacing is `r / P`: 50 kHz; 1 MHz (`P₃`) and 3 MHz (`P₂`); 250 kHz; 125 kHz. -/
example :
    ((30 : ℚ) + 1 / 1000) * 100 = 3000.1 ∧ ((30 : ℚ) + 10 / 33) * 99 = 3000 ∧
      ((43 : ℚ) + 43 / 200) * 100 = 4321.5 ∧ ((60 : ℚ) + 3 / 400) * 100 = 6000.75 := by
  norm_num

example :
    [(1, 1000), (10, 33), (43, 200), (3, 400)].map
        (fun p : ℕ × ℕ => (MASH.period 3 (p.2 / Nat.gcd p.1 p.2),
          MASH.period 2 (p.2 / Nat.gcd p.1 p.2))) =
      [(2000, 2000), (99, 33), (400, 400), (800, 800)] := by
  decide +kernel

/-- The periods of the table are the minimal periods of the declared modulators. -/
example : Function.minimalPeriod (fun s => (MASH.step 1000 1 s).2) (MASH.reset 3) = 2000 ∧
    Function.minimalPeriod (fun s => (MASH.step 33 10 s).2) (MASH.reset 3) = 99 ∧
    Function.minimalPeriod (fun s => (MASH.step 33 10 s).2) (MASH.reset 2) = 33 ∧
    Function.minimalPeriod (fun s => (MASH.step 200 43 s).2) (MASH.reset 3) = 400 ∧
    Function.minimalPeriod (fun s => (MASH.step 400 3 s).2) (MASH.reset 3) = 800 := by
  simp only [MASH.minimalPeriod_reset (by norm_num : 0 < 1000) 1 (by norm_num : 1 ≤ 3),
    MASH.minimalPeriod_reset (by norm_num : 0 < 33) 10 (by norm_num : 1 ≤ 3),
    MASH.minimalPeriod_reset (by norm_num : 0 < 33) 10 (by norm_num : 1 ≤ 2),
    MASH.minimalPeriod_reset (by norm_num : 0 < 200) 43 (by norm_num : 1 ≤ 3),
    MASH.minimalPeriod_reset (by norm_num : 0 < 400) 3 (by norm_num : 1 ≤ 3)]
  decide +kernel

end CslibFrontierTests.DeltaSigmaLibreVNA
