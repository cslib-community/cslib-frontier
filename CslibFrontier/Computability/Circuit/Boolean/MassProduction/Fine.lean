/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Basic
public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Schedule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Pipeline
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Scheduler
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Uhlig
import CslibFrontier.Foundations.Combinatorics.LineCode.HighRate
import CslibFrontier.Foundations.Combinatorics.LineCode.Menu
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield

/-!
# Fine mass production

For a rational copy exponent `γ = num / den < 1`, fine mass production bounds the cost of every
allowed batch by `(1 + 1 / P) / (1 - γ) · 2 ^ n / n` for every positive precision `P`, eventually
in `n`. The core form `FineMassProducesThrough` allows `2 ^ (⌊γ n⌋ + 1)` copies, including zero
copies; `FineMassProducesAt` is the source's statement over the floor budget `rationalCopyBudget`
and positive copy counts. The real-rate statement `RealFineMassProduction` quantifies over real
`0 ≤ γ < 1` and additive errors `ε > 0`, with copy counts at most `2 ^ (γ n)`.

*Fine* refers to the explicit leading coefficient `1 / (1 - γ)`, as opposed to the unspecified
constant of `MassProducesAt` (`4 den` via `FineMassProducesThrough.massProducesAt`); it does not
claim optimality. One copy of most functions already needs `(1 - o(1)) 2 ^ n / n` nonconstant
gates, by the counting argument of [Shannon1949] for gate circuits
[Jukna, Theorem 1.14][Jukna2012] (cslib's `Cslib.Circuits.Boolean.Shannon.lt_complexity` gives one
such function, counting constant gates, of which at most two are needed), so the coefficient is
optimal at `γ = 0`; no matching lower bound is claimed for `γ > 0`.

The construction for `2 ^ D` copies of a function on `p + w` inputs:

1. Store, for every suffix, the `2 ^ p` values of the prefixes in `copies` codewords of a
   high-rate line-parity code on `K ^ ℓ`, with `K` a field of `2 ^ b` elements
   (`LineCode.HighRate.exists_lineCode`). Every bit of every code coordinate is a resource
   function of the suffix; there are `copies * card K ^ ℓ * b` of them.
2. A scheduler circuit gives every request a punctured line through its information point, with
   the lines of distinct requests disjoint (`IsScheduler`). It exists, with near-linear size,
   whenever universal menus exist (`SchedulerSizeBound`), and they do under the direction budget
   (`LineCode.exists_isUniversalMenu`).
3. A pipeline looks up the information points, routes every suffix to the resources on its
   line, evaluates each resource once and sums the returned bits (`PipelineSizeBound`).

With the parameters in `MassProduction.Fine` (`Fine.prefixWidth`, `Fine.suffixWidth`,
`Fine.dimension`, `Fine.blockWidth`, `Fine.blocks`, `Fine.fieldWidth`, `Fine.depth`), the resource
bank costs `(1 + o(1)) / (1 - γ) · 2 ^ n / n` and every other circuit is exponentially smaller.

`SchedulerSizeBound` and `PipelineSizeBound` are the two circuit-size contracts; this module
derives the core fine theorem from them (`fineMassProducesThrough_of_bounds`), discharges both
(`schedulerSizeBound`, `pipelineSizeBound`), and derives `fineMassProducesAt`,
`exponentialMassProduction`, and `realFineMassProduction`. All statements bound circuit size or
`massComplexity` (which charges NOT, AND and OR once and constants never), not the running time of
any circuit constructor.

## Main definitions

* `Cslib.Circuits.Boolean.MassProduction.Fine.prefixWidth`,
  `Cslib.Circuits.Boolean.MassProduction.Fine.suffixWidth`,
  `Cslib.Circuits.Boolean.MassProduction.Fine.dimension`,
  `Cslib.Circuits.Boolean.MassProduction.Fine.blockWidth`,
  `Cslib.Circuits.Boolean.MassProduction.Fine.blocks`,
  `Cslib.Circuits.Boolean.MassProduction.Fine.fieldWidth`,
  `Cslib.Circuits.Boolean.MassProduction.Fine.depth`: parameter geometry and batch exponent.
* `Cslib.Circuits.Boolean.MassProduction.FineMassProducesThrough`,
  `Cslib.Circuits.Boolean.MassProduction.FineMassProducesAt`,
  `Cslib.Circuits.Boolean.MassProduction.RealFineMassProduction`: rational-rate and real-rate fine
  mass-production statements.
* `Cslib.Circuits.Boolean.MassProduction.SchedulerSizeBound`,
  `Cslib.Circuits.Boolean.MassProduction.PipelineSizeBound`: the scheduler and pipeline contracts.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.FineMassProducesThrough.massProducesAt`,
  `Cslib.Circuits.Boolean.MassProduction.exponentialMassProduction_of_fine`,
  `Cslib.Circuits.Boolean.MassProduction.realFineMassProduction_of_fine`: implications between
  mass-production statements.
* `Cslib.Circuits.Boolean.MassProduction.exists_complexity_le_of_bounds`: the finite bound at
  one input length.
* `Cslib.Circuits.Boolean.MassProduction.fineMassProducesThrough_of_bounds`: the core fine
  theorem from the two contracts.
* `Cslib.Circuits.Boolean.MassProduction.schedulerSizeBound`,
  `Cslib.Circuits.Boolean.MassProduction.pipelineSizeBound`: both contracts hold.
* `Cslib.Circuits.Boolean.MassProduction.fineMassProducesThrough`,
  `Cslib.Circuits.Boolean.MassProduction.fineMassProducesAt`: the fine coefficient
  `1 / (1 - γ) + o(1)` at every rational exponent below one.
* `Cslib.Circuits.Boolean.MassProduction.exponentialMassProduction`: the exponential copy range.
* `Cslib.Circuits.Boolean.MassProduction.realFineMassProduction`: real rates.

## References

* Adapted from MassProduction/Nonuniform/{GeometricSlopes,BlockParameters,CoefficientParameters,
  FiniteBound,LupanovRuntime,EventualParameters,OverheadPolynomial,LeadingCost,CodeQuantitative,
  SharpTheorem,RealParameters,RealTheorem}.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
* [C. E. Shannon, *The Synthesis of Two-Terminal Switching Circuits*][Shannon1949]
* [Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012], Theorem 1.14
-/

@[expose] public section

/-! ### Parameter geometry -/

namespace Cslib.Circuits.Boolean.MassProduction.Fine

open Filter

variable (num den X : ℕ)

/-- The prefix width `⌊n (den + num X) / ((X + 1) den)⌋`. -/
def prefixWidth (n : ℕ) : ℕ :=
  n * (den + num * X) / ((X + 1) * den)

/-- The suffix width, the rest of the input. -/
def suffixWidth (n : ℕ) : ℕ :=
  n - prefixWidth num den X n

/-- The dimension of the code geometry. -/
def dimension : ℕ :=
  4 * (den + num * X) + 3

/-- The block width of the field exponent: `dimension ≤ 2 ^ blockWidth`. -/
def blockWidth : ℕ :=
  Nat.clog 2 (dimension num den X)

/-- The number of blocks of the field exponent. -/
def blocks (n : ℕ) : ℕ :=
  (prefixWidth num den X n - 3 * Nat.log 2 (n + 2)) / (dimension num den X * blockWidth num den X)

/-- The field has `2 ^ fieldWidth n` elements. -/
def fieldWidth (n : ℕ) : ℕ :=
  blockWidth num den X * blocks num den X n

/-- Batches have `2 ^ depth n` requests. -/
def depth (n : ℕ) : ℕ :=
  num * n / den + 1

variable {num den X}

/-- When `num ≤ den`, the prefix width is at most the input length `n`. -/
theorem prefixWidth_le (hnd : num ≤ den) (n : ℕ) : prefixWidth num den X n ≤ n := by
  rcases Nat.eq_zero_or_pos den with rfl | hden
  · simp [prefixWidth]
  apply Nat.div_le_of_le_mul
  calc n * (den + num * X) ≤ n * ((X + 1) * den) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = (X + 1) * den * n := by ring

/-- When `num ≤ den`, the prefix width and suffix width sum to `n`. -/
theorem prefixWidth_add_suffixWidth (hnd : num ≤ den) (n : ℕ) :
    prefixWidth num den X n + suffixWidth num den X n = n :=
  Nat.add_sub_of_le (prefixWidth_le hnd n)

/-- The suffix keeps at least a `X / (X + 1)` fraction of `(1 - γ) n` bits. -/
theorem mul_le_suffixWidth (hnd : num ≤ den) (n : ℕ) :
    X * (den - num) * n ≤ (X + 1) * den * suffixWidth num den X n := by
  obtain ⟨e, rfl⟩ : ∃ e, den = num + e := ⟨den - num, by omega⟩
  rw [Nat.add_sub_cancel_left, suffixWidth, prefixWidth, Nat.mul_sub]
  exact le_tsub_of_add_le_right
    (by nlinarith [Nat.mul_div_le (n * (num + e + num * X)) ((X + 1) * (num + e))])

private theorem three_le_dimension : 3 ≤ dimension num den X := Nat.le_add_left 3 _

/-- The code dimension is at most `2 ^ blockWidth`. -/
theorem dimension_le_two_pow_blockWidth : dimension num den X ≤ 2 ^ blockWidth num den X :=
  Nat.le_pow_clog (by norm_num) _

/-- The block width is positive. -/
theorem blockWidth_pos : 0 < blockWidth num den X :=
  Nat.clog_pos one_lt_two (Nat.lt_of_lt_of_le (by norm_num) three_le_dimension)

/-- The code points use all but `3 log₂ (n + 2)` of the prefix bits. -/
theorem dimension_mul_fieldWidth_le (n : ℕ) :
    dimension num den X * fieldWidth num den X n + 3 * Nat.log 2 (n + 2) ≤
      prefixWidth num den X n ∨ fieldWidth num den X n = 0 := by
  by_cases h : 3 * Nat.log 2 (n + 2) ≤ prefixWidth num den X n
  · left
    have := Nat.div_mul_le_self (prefixWidth num den X n - 3 * Nat.log 2 (n + 2))
      (dimension num den X * blockWidth num den X)
    unfold fieldWidth blocks
    calc dimension num den X * (blockWidth num den X *
          ((prefixWidth num den X n - 3 * Nat.log 2 (n + 2)) /
            (dimension num den X * blockWidth num den X))) + 3 * Nat.log 2 (n + 2)
        = (prefixWidth num den X n - 3 * Nat.log 2 (n + 2)) /
            (dimension num den X * blockWidth num den X) *
            (dimension num den X * blockWidth num den X) + 3 * Nat.log 2 (n + 2) := by ring
      _ ≤ prefixWidth num den X n := by omega
  · exact Or.inr (by simp [fieldWidth, blocks, Nat.sub_eq_zero_of_le (not_le.mp h).le])

/-- The scheduler budget: `(dimension - 2) * fieldWidth n` eventually exceeds `depth n` by any
fixed amount. -/
theorem eventually_add_depth_le (hnd : num < den) (c : ℕ) :
    ∀ᶠ n in atTop, c + depth num den n ≤ (dimension num den X - 2) * fieldWidth num den X n := by
  set a := den + num * X with ha
  set ℓ := dimension num den X with hℓ
  set h := blockWidth num den X with hh
  set m := (X + 1) * den with hm
  have hℓa : ℓ = 4 * a + 3 := rfl
  have hhpos : 0 < h := blockWidth_pos
  have hmpos : 0 < m := Nat.mul_pos (by omega) (by omega)
  filter_upwards [Nat.eventually_add_mul_log_add_le (ℓ * m * c + ℓ * (X + 1) * den +
      (4 * a + 1) * (m + m * ℓ * h)) (3 * (4 * a + 1) * m) 2 one_lt_two] with n hn
  set p := prefixWidth num den X n with hp
  set L := Nat.log 2 (n + 2) with hL
  set F := fieldWidth num den X n with hF
  set D := depth num den n with hD
  -- Floor bounds.
  have F1 : n * a < m * (p + 1) := Nat.lt_mul_div_succ _ hmpos
  have F2 : p < ℓ * F + ℓ * h + 3 * L := by
    have := Nat.lt_mul_div_succ (p - 3 * L) (Nat.mul_pos (by omega : 0 < ℓ) hhpos)
    rw [mul_add, mul_one, mul_assoc] at this
    rw [hF, fieldWidth, blocks, ← hp, ← hL, ← hℓ, ← hh]
    omega
  have F3 : den * D ≤ num * n + den := by
    dsimp only [D, depth]; nlinarith [Nat.mul_div_le (num * n) den]
  have F4 : ℓ * ((X + 1) * num) + 2 * a + 3 ≤ (4 * a + 1) * a := by
    obtain ⟨e, rfl⟩ : ∃ e, den = num + 1 + e := ⟨den - num - 1, by omega⟩
    rw [ha]; nlinarith
  change c + D ≤ (4 * a + 1) * F
  -- Multiply the goal by `ℓ * m` and combine the scaled floor bounds.
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by omega : 0 < ℓ) hmpos)
  have R1 : ℓ * m * (c + D) = ℓ * m * c + ℓ * (X + 1) * (den * D) := by rw [hm]; ring
  have R7 : n ≤ (2 * a + 3) * n := Nat.le_mul_of_pos_left n (by omega)
  linarith [Nat.mul_le_mul_left (ℓ * (X + 1)) F3, Nat.mul_le_mul_right n F4,
    Nat.mul_le_mul_left (4 * a + 1) F1.le, Nat.mul_le_mul_left ((4 * a + 1) * m) F2.le]

/-- The prefix grows at least linearly: `n < (X + 1) * (prefixWidth n + 1)`. -/
private theorem lt_mul_prefixWidth_add_one (hden : 0 < den) (n : ℕ) :
    n < (X + 1) * (prefixWidth num den X n + 1) := by
  have F1 : n * (den + num * X) < (X + 1) * den * (prefixWidth num den X n + 1) :=
    Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.succ_pos _) hden)
  exact Nat.lt_of_mul_lt_mul_left (a := den) (by nlinarith [Nat.zero_le (n * (num * X))])

/-- Eventually the field exponent has at least `c` blocks. -/
theorem eventually_le_blocks (hden : 0 < den) (c : ℕ) :
    ∀ᶠ n in atTop, c ≤ blocks num den X n := by
  have hℓh : 0 < dimension num den X * blockWidth num den X :=
    Nat.mul_pos (by have := three_le_dimension (num := num) (den := den) (X := X); omega)
      blockWidth_pos
  filter_upwards [Nat.eventually_add_mul_log_add_le ((X + 1) * (c * (dimension num den X *
      blockWidth num den X) + 1)) (3 * (X + 1)) 2 one_lt_two] with n hn
  have : c * (dimension num den X * blockWidth num den X) + 1 + 3 * Nat.log 2 (n + 2) <
      prefixWidth num den X n + 1 := Nat.lt_of_mul_lt_mul_left (a := X + 1)
    (by linarith [lt_mul_prefixWidth_add_one (X := X) (num := num) hden n])
  exact (Nat.le_div_iff_mul_le hℓh).mpr (by omega)

/-- Eventually the suffix has at least `c` bits, when the slack is positive. -/
theorem eventually_le_suffixWidth (hnd : num < den) (hX : 0 < X) (c : ℕ) :
    ∀ᶠ n in atTop, c ≤ suffixWidth num den X n := by
  filter_upwards [eventually_ge_atTop ((X + 1) * den * c)] with n hn
  exact Nat.le_of_mul_le_mul_left (hn.trans ((Nat.le_mul_of_pos_left n
    (Nat.mul_pos hX (by omega))).trans (mul_le_suffixWidth hnd.le n)))
    (Nat.mul_pos (by omega) (by omega))

/-- Slack `X = 16 (P + 1)` in three factors costs less than `1 / (2 P)`. -/
theorem two_mul_slack_le (P : ℕ) :
    2 * P * ((16 * (P + 1) + 1) ^ 2 * (16 * (P + 1) + 2)) ≤ (2 * P + 1) * (16 * (P + 1)) ^ 3 := by
  nlinarith [Nat.zero_le (P ^ 3), Nat.zero_le (P ^ 2), Nat.zero_le P, Nat.zero_le (P ^ 4)]

/-- The leading-coefficient arithmetic of fine mass production. -/
theorem mul_add_le_of_slack {P n w p den num R L O : ℕ}
    (hsuffix : 16 * (P + 1) * (den - num) * n ≤ (16 * (P + 1) + 1) * den * w)
    (hsplit : n = p + w)
    (hR : 16 * (P + 1) * R ≤ (16 * (P + 1) + 2) * 2 ^ p)
    (hL : 16 * (P + 1) * w * L ≤ (16 * (P + 1) + 1) * 2 ^ w)
    (hO : 2 * P * (den - num) * n * O ≤ den * 2 ^ n) :
    P * (den - num) * n * (R * L + O) ≤ (P + 1) * den * 2 ^ n := by
  set X := 16 * (P + 1) with hX
  have hXpos : 0 < X := by omega
  have main : 2 * P * ((den - num) * n * (R * L)) ≤ (2 * P + 1) * (den * 2 ^ n) := by
    have h3 : X ^ 3 * ((den - num) * n * (R * L)) ≤
        (X + 1) ^ 2 * (X + 2) * (den * 2 ^ n) := by
      calc X ^ 3 * ((den - num) * n * (R * L)) = (X * (den - num) * n) * (X * R) * L * X := by
            ring
        _ ≤ ((X + 1) * den * w) * ((X + 2) * 2 ^ p) * L * X := by gcongr
        _ = (X + 1) * den * (X + 2) * 2 ^ p * (X * w * L) := by ring
        _ ≤ (X + 1) * den * (X + 2) * 2 ^ p * ((X + 1) * 2 ^ w) := by gcongr
        _ = (X + 1) ^ 2 * (X + 2) * (den * 2 ^ n) := by rw [hsplit, pow_add]; ring
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < X ^ 3 by positivity)
    calc X ^ 3 * (2 * P * ((den - num) * n * (R * L)))
        = 2 * P * (X ^ 3 * ((den - num) * n * (R * L))) := by ring
      _ ≤ 2 * P * ((X + 1) ^ 2 * (X + 2) * (den * 2 ^ n)) := Nat.mul_le_mul_left _ h3
      _ = 2 * P * ((X + 1) ^ 2 * (X + 2)) * (den * 2 ^ n) := by ring
      _ ≤ (2 * P + 1) * X ^ 3 * (den * 2 ^ n) :=
          Nat.mul_le_mul_right _ (hX ▸ two_mul_slack_le P)
      _ = X ^ 3 * ((2 * P + 1) * (den * 2 ^ n)) := by ring
  have e1 : 2 * (P * (den - num) * n * (R * L + O)) =
      2 * P * ((den - num) * n * (R * L)) + 2 * P * (den - num) * n * O := by ring
  have e2 : 2 * ((P + 1) * den * 2 ^ n) = (2 * P + 1) * (den * 2 ^ n) + den * 2 ^ n := by ring
  omega

/-- The last, partly filled code copy is negligible: eventually
`X' * fieldWidth n * 2 ^ (dimension * fieldWidth n) ≤ 2 ^ prefixWidth n`. -/
theorem eventually_mul_two_pow_dimension_le (hnd : num ≤ den) (X' : ℕ) :
    ∀ᶠ n in atTop, X' * fieldWidth num den X n *
      2 ^ (dimension num den X * fieldWidth num den X n) ≤ 2 ^ prefixWidth num den X n := by
  filter_upwards [eventually_ge_atTop (8 * X')] with n hn
  rcases dimension_mul_fieldWidth_le (num := num) (den := den) (X := X) n with h | h
  · have hd := three_le_dimension (num := num) (den := den) (X := X)
    have hF : fieldWidth num den X n ≤ n :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < dimension num den X)).trans
        ((Nat.le_add_right _ _).trans (h.trans (prefixWidth_le hnd n)))
    have hlog : n + 2 < 2 * 2 ^ Nat.log 2 (n + 2) := by
      simpa only [pow_succ'] using Nat.lt_pow_succ_log_self one_lt_two (n + 2)
    have h8 : X' * fieldWidth num den X n ≤ 2 ^ (3 * Nat.log 2 (n + 2)) := by
      have hcube : (n + 2) ^ 3 ≤ 8 * 2 ^ (3 * Nat.log 2 (n + 2)) := by
        calc (n + 2) ^ 3 ≤ (2 * 2 ^ Nat.log 2 (n + 2)) ^ 3 := by gcongr
          _ = 8 * 2 ^ (3 * Nat.log 2 (n + 2)) := by rw [mul_pow, ← pow_mul]; ring_nf
      have : 8 * (X' * fieldWidth num den X n) ≤ (n + 2) ^ 3 := by
        calc 8 * (X' * fieldWidth num den X n) ≤ 8 * X' * n := by
              rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hF
          _ ≤ n * n := Nat.mul_le_mul_right _ hn
          _ ≤ (n + 2) ^ 3 := by nlinarith
      omega
    calc X' * fieldWidth num den X n * 2 ^ (dimension num den X * fieldWidth num den X n)
        ≤ 2 ^ (3 * Nat.log 2 (n + 2)) * 2 ^ (dimension num den X * fieldWidth num den X n) :=
          Nat.mul_le_mul_right _ h8
      _ = 2 ^ (dimension num den X * fieldWidth num den X n + 3 * Nat.log 2 (n + 2)) := by
          rw [← pow_add, add_comm]
      _ ≤ 2 ^ prefixWidth num den X n := Nat.pow_le_pow_right (by norm_num) h
  · simp [h]

/-- The prefix leaves a linear number of suffix bits: `n / ((X + 1) den) ≤ suffixWidth n`. -/
private theorem div_le_suffixWidth (hnd : num < den) (hX : 0 < X) (n : ℕ) :
    n / ((X + 1) * den) ≤ suffixWidth num den X n := by
  have h := mul_le_suffixWidth (X := X) hnd.le n
  have h1 : n ≤ X * (den - num) * n := Nat.le_mul_of_pos_left n (Nat.mul_pos hX (by omega))
  exact Nat.div_le_of_le_mul (by linarith)

/-- The scheduler exponent leaves a linear number of bits:
`n / dimension + depth n + fieldWidth n ≤ n + 1`. -/
theorem div_le_sub_depth_add_fieldWidth (hnd : num < den) (n : ℕ) :
    n / dimension num den X + depth num den n + fieldWidth num den X n ≤ n + 1 := by
  have hℓ3 : 3 ≤ dimension num den X := three_le_dimension
  -- `dimension * fieldWidth n ≤ n`.
  have hF : dimension num den X * fieldWidth num den X n ≤ n :=
    (dimension_mul_fieldWidth_le n).elim
      (fun h => (Nat.le_add_right _ _).trans (h.trans (prefixWidth_le hnd.le n)))
      fun h => by simp [h]
  -- `den * depth n ≤ num * n + den`.
  have hD : den * depth num den n ≤ num * n + den := by
    dsimp only [depth]; nlinarith [Nat.mul_div_le (num * n) den]
  -- `2 den + dimension * num ≤ dimension * den`, since `num < den`.
  have h4 : 2 * den + dimension num den X * num ≤ dimension num den X * den := by
    obtain ⟨e, rfl⟩ : ∃ e, den = num + 1 + e := ⟨den - num - 1, by omega⟩
    dsimp only [dimension]; nlinarith [Nat.zero_le (num * X * e)]
  have hq : dimension num den X * (n / dimension num den X) ≤ n := Nat.mul_div_le n _
  generalize dimension num den X = ℓ at *
  -- Multiply the claim by `den * ℓ`.
  refine Nat.le_of_mul_le_mul_left (c := den * ℓ) ?_ (Nat.mul_pos (by omega) (by omega))
  linarith [Nat.mul_le_mul_left den hq, Nat.mul_le_mul_left ℓ hD, Nat.mul_le_mul_left den hF,
    Nat.mul_le_mul_right n h4]

/-- **The overhead is negligible.** For any polynomial factor `A (n + 1) ^ E`, eventually
`2 P (den - num) n · A (2 ^ prefixWidth n + 2 ^ (depth n + fieldWidth n)) (n + 1) ^ E` is at most
`den 2 ^ n`. -/
theorem eventually_overhead_le (hnd : num < den) (hX : 0 < X) (P A E : ℕ) :
    ∀ᶠ n in atTop, 2 * P * (den - num) * n *
      (A * (2 ^ prefixWidth num den X n + 2 ^ (depth num den n + fieldWidth num den X n)) *
        (n + 1) ^ E) ≤ den * 2 ^ n := by
  have hℓ3 : 3 ≤ dimension num den X := three_le_dimension
  set c := (X + 1) * den * dimension num den X with hc
  have hcpos : 0 < c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  filter_upwards [Nat.eventually_mul_add_one_pow_le_pow_div (8 * P * den * A) (E + 1) c one_lt_two
      hcpos]
    with n hn
  set p := prefixWidth num den X n
  set q := depth num den n + fieldWidth num den X n
  have hp : n / c + p ≤ n := by
    have : n / c ≤ suffixWidth num den X n := (Nat.div_le_div_left
      (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_pos (by omega) (by omega))).trans
      (div_le_suffixWidth hnd hX n)
    linarith [prefixWidth_add_suffixWidth (X := X) hnd.le n]
  have hq : n / c + q ≤ n + 1 := by
    have h1 := div_le_sub_depth_add_fieldWidth (X := X) hnd n
    have : n / c ≤ n / dimension num den X := Nat.div_le_div_left
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))) (by omega)
    omega
  have hpow : 2 ^ p + 2 ^ q ≤ 4 * 2 ^ (n - n / c) := by
    have h1 : 2 ^ p ≤ 2 ^ (n - n / c) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 : 2 ^ q ≤ 2 * 2 ^ (n - n / c) := by
      calc 2 ^ q ≤ 2 ^ (n - n / c + 1) := Nat.pow_le_pow_right two_pos (by omega)
        _ = 2 * 2 ^ (n - n / c) := by rw [pow_succ]; ring
    omega
  calc 2 * P * (den - num) * n * (A * (2 ^ p + 2 ^ q) * (n + 1) ^ E)
      ≤ 2 * P * den * (n + 1) * (A * (4 * 2 ^ (n - n / c)) * (n + 1) ^ E) := by gcongr <;> omega
    _ = 8 * P * den * A * (n + 1) ^ (E + 1) * 2 ^ (n - n / c) := by ring
    _ ≤ 2 ^ (n / c) * 2 ^ (n - n / c) := Nat.mul_le_mul_right _ hn
    _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self n c)]
    _ ≤ den * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)

end Cslib.Circuits.Boolean.MassProduction.Fine

/-! ### Statements of fine mass production -/

namespace Cslib.Circuits.Boolean.MassProduction

section Statements

open Filter

/-- The core fine bound at a proper rational exponent `num / den < 1`: `num < den`, and for every
precision `P`, eventually every function on `n` inputs has `k ≤ 2 ^ (⌊num n / den⌋ + 1)` copies
with `P (den - num) n · cost ≤ (P + 1) den 2 ^ n`. For `P > 0` this is the coefficient
`(1 + 1 / P) den / (den - num)`; `P = 0` holds trivially. -/
def FineMassProducesThrough (num den : ℕ) : Prop :=
  num < den ∧
    ∀ P : ℕ, ∀ᶠ n in atTop, ∀ (f : (Fin n → Bool) → Bool) (k : ℕ), k ≤ 2 ^ (num * n / den + 1) →
      ((P * (den - num) * n : ℕ) : ℕ∞) * massComplexity f k ≤ ((P + 1) * den * 2 ^ n : ℕ)

/-- The source's statement at a proper rational exponent `num / den < 1`, over the floor budget and
positive copy counts. -/
def FineMassProducesAt (num den : ℕ) : Prop :=
  num < den ∧
    ∀ P : ℕ, 0 < P → ∃ cutoff : ℕ, ∀ n, cutoff ≤ n →
      ∀ (f : (Fin n → Bool) → Bool) (k : ℕ), 0 < k → k ≤ rationalCopyBudget num den n →
        ((P * (den - num) * n : ℕ) : ℕ∞) * massComplexity f k ≤ ((P + 1) * den * 2 ^ n : ℕ)

/-- The source's real-rate statement: for every real `0 ≤ γ < 1` and every `ε > 0`, eventually
every positive copy count at most `2 ^ (γ n)` has a finite cost bound below
`(1 / (1 - γ) + ε) 2 ^ n / n`. -/
def RealFineMassProduction : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ, ∀ n, cutoff ≤ n →
    ∀ (f : (Fin n → Bool) → Bool) (k : ℕ), 0 < k → (k : ℝ) ≤ (2 : ℝ) ^ (γ * n) →
      ∃ bound : ℕ, massComplexity f k ≤ bound ∧
        (bound : ℝ) ≤ (1 / (1 - γ) + ε) * ((2 : ℝ) ^ n / n)

variable {num den : ℕ}

/-- The floor budget is within the core budget. -/
theorem rationalCopyBudget_le_two_pow (n : ℕ) :
    rationalCopyBudget num den n ≤ 2 ^ (num * n / den + 1) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)

/-- The core fine bound implies the rational-rate statement over `rationalCopyBudget`. -/
theorem FineMassProducesThrough.fineMassProducesAt (h : FineMassProducesThrough num den) :
    FineMassProducesAt num den := by
  refine ⟨h.1, fun P _ => ?_⟩
  obtain ⟨cutoff, hc⟩ := eventually_atTop.mp (h.2 P)
  exact ⟨cutoff, fun n hn f k _ hk => hc n hn f k (hk.trans (rationalCopyBudget_le_two_pow n))⟩

/-- At precision one the core bound gives the constant `4 den`: eventually every allowed batch
costs at most `4 den (2 ^ n / n)`. -/
theorem FineMassProducesThrough.massProducesAt (h : FineMassProducesThrough num den) :
    MassProducesAt num den := by
  have hnd : num < den := h.1
  have hden : 0 < den := by omega
  obtain ⟨cutoff, hc⟩ := eventually_atTop.mp (h.2 1)
  refine ⟨hden, 4 * den, max cutoff 1, fun n hn hcut => ⟨hden, fun f k _ hk => ?_⟩⟩
  have hbound := hc n (le_of_max_le_left hcut) f k
    (hk.trans (rationalCopyBudget_le_two_pow n))
  obtain ⟨c, hcost⟩ := ENat.ne_top_iff_exists.mp (massComplexity_ne_top (f := f) (k := k))
  rw [← hcost, ← Nat.cast_mul] at hbound
  rw [← hcost]
  have hfin : 1 * (den - num) * n * c ≤ (1 + 1) * den * 2 ^ n := ENat.natCast_le_natCast.mp hbound
  have hn1 : 1 ≤ n := le_of_max_le_right hcut
  have hq : 2 ^ n < n * (2 ^ n / n + 1) := by
    simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ (2 ^ n) (by omega : 0 < n)
  have hgap : 1 ≤ den - num := by omega
  have hc' : n * c ≤ n * (4 * den * (2 ^ n / n)) := by
    have h1 : n * c ≤ 1 * (den - num) * n * c := by
      calc n * c = 1 * 1 * n * c := by ring
        _ ≤ 1 * (den - num) * n * c := by gcongr
    have hq' : 2 ^ n / n + 1 ≤ 2 * (2 ^ n / n) := by
      have : 1 ≤ 2 ^ n / n := (Nat.le_div_iff_mul_le (by omega)).mpr
        (by simpa using (Nat.lt_two_pow_self (n := n)).le)
      omega
    calc n * c ≤ (1 + 1) * den * 2 ^ n := h1.trans hfin
      _ ≤ (1 + 1) * den * (n * (2 ^ n / n + 1)) := by gcongr
      _ ≤ (1 + 1) * den * (n * (2 * (2 ^ n / n))) := by gcongr
      _ = n * (4 * den * (2 ^ n / n)) := by ring
  exact ENat.natCast_le_natCast.mpr (Nat.le_of_mul_le_mul_left hc' (by omega))

/-- **Exponential-range mass production** from the core fine bound: every fixed rational
exponent below one has a constant coefficient at every positive input length. -/
theorem exponentialMassProduction_of_fine
    (h : ∀ num den : ℕ, num < den → FineMassProducesThrough num den) :
    ExponentialMassProduction :=
  fun num den _ hnd => (h num den hnd).massProducesAt.allLengths

/-- Real rates and additive errors admit a rational rate above `γ` and an integer precision
whose coefficient `(1 + 1 / P) den / (den - num)` is at most `1 / (1 - γ) + ε`. -/
theorem exists_rat_coefficient {γ ε : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) :
    ∃ num den P : ℕ, num < den ∧ 0 < P ∧ γ < (num : ℝ) / den ∧
      ((P : ℝ) + 1) * den ≤ (1 / (1 - γ) + ε) * P * ((den - num : ℕ) : ℝ) := by
  set target := 1 / (1 - γ) + ε with htarget
  have hgap : 0 < 1 - γ := by linarith
  obtain ⟨κ, hlow, hup⟩ := exists_rat_btwn (show 1 / (1 - γ) < target by rw [htarget]; linarith)
  have hκ : 0 < (κ : ℝ) := (one_div_pos.mpr hgap).trans hlow
  set ρ : ℚ := 1 - 1 / κ with hρ
  have hρv : (ρ : ℝ) = 1 - 1 / (κ : ℝ) := by simp [hρ]
  have hρlow : γ < (ρ : ℝ) := by linarith [hρv, (one_div_lt hκ hgap).mpr hlow]
  have hρup : (ρ : ℝ) < 1 := by linarith [hρv, one_div_pos.mpr hκ]
  have hnum : 0 ≤ ρ.num := Rat.num_nonneg.mpr (by exact_mod_cast hγ.trans hρlow.le)
  have hfrac : (ρ : ℝ) = (ρ.num.toNat : ℝ) / ρ.den := by
    rw [Rat.cast_def]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hnum).symm
  have hden : 0 < (ρ.den : ℝ) := by exact_mod_cast ρ.den_pos
  have hproper : ρ.num.toNat < ρ.den := by exact_mod_cast (div_lt_one hden).mp (hfrac ▸ hρup)
  have hident : (κ : ℝ) * ((ρ.den - ρ.num.toNat : ℕ) : ℝ) = ρ.den := by
    rw [Nat.cast_sub hproper.le, ← (eq_div_iff hden.ne').mp hfrac, hρv, sub_mul, one_mul,
      sub_sub_cancel, ← mul_assoc, mul_one_div_cancel hκ.ne', one_mul]
  have herr : 0 < target - (κ : ℝ) := sub_pos.mpr hup
  obtain ⟨P, hP⟩ := exists_nat_gt ((κ : ℝ) / (target - κ))
  have hP0 : 0 < P := by exact_mod_cast (div_pos hκ herr).trans hP
  have hPs := (div_lt_iff₀ herr).mp hP
  rw [mul_sub] at hPs
  refine ⟨ρ.num.toNat, ρ.den, P, hproper, hP0, by rwa [← hfrac], ?_⟩
  calc ((P : ℝ) + 1) * ρ.den = (((P : ℝ) + 1) * κ) * ((ρ.den - ρ.num.toNat : ℕ) : ℝ) := by
        rw [mul_assoc, hident]
    _ ≤ target * P * ((ρ.den - ρ.num.toNat : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- A real copy budget `2 ^ (γ n)` below a rational exponent `num / den` is within the core
budget `2 ^ (⌊num n / den⌋ + 1)`. -/
private theorem le_two_pow_of_real {γ : ℝ} {n k : ℕ} (hden : 0 < den) (hγ : γ ≤ (num : ℝ) / den)
    (hk : (k : ℝ) ≤ (2 : ℝ) ^ (γ * n)) : k ≤ 2 ^ (num * n / den + 1) := by
  have hpos : 0 < (den : ℝ) := by exact_mod_cast hden
  have hq : (num : ℝ) * n < ((num * n / den + 1 : ℕ) : ℝ) * den := by
    have h := Nat.lt_mul_div_succ (num * n) hden
    rw [Nat.mul_comm den] at h
    exact_mod_cast h
  have hexp : γ * n ≤ ((num * n / den + 1 : ℕ) : ℝ) := by
    calc γ * n ≤ ((num : ℝ) / den) * n := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
      _ = ((num : ℝ) * n) / den := by ring
      _ ≤ _ := ((div_lt_iff₀ hpos).mpr hq).le
  have := hk.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

/-- **Real-rate fine mass production** from the core fine bound at every rational exponent. -/
theorem realFineMassProduction_of_fine
    (h : ∀ num den : ℕ, num < den → FineMassProducesThrough num den) :
    RealFineMassProduction := by
  intro γ hγ hγ1 ε hε
  obtain ⟨num, den, P, hnd, hP, hrate, hcoef⟩ := exists_rat_coefficient hγ hγ1 hε
  obtain ⟨cutoff, hc⟩ := eventually_atTop.mp ((h num den hnd).2 P)
  refine ⟨max cutoff 1, fun n hn f k _ hk => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hbound := hc n (le_of_max_le_left hn) f k (le_two_pow_of_real (by omega) hrate.le hk)
  obtain ⟨c, hcost⟩ := ENat.ne_top_iff_exists.mp (massComplexity_ne_top (f := f) (k := k))
  refine ⟨c, hcost.ge, ?_⟩
  rw [← hcost, ← Nat.cast_mul] at hbound
  have hfinR : (P : ℝ) * ((den - num : ℕ) : ℝ) * n * c ≤ ((P : ℝ) + 1) * den * 2 ^ n := by
    exact_mod_cast ENat.natCast_le_natCast.mp hbound
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hscale : 0 < (P : ℝ) * ((den - num : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hP) (Nat.cast_pos.mpr (by omega))
  have hpow : (0 : ℝ) ≤ 2 ^ n := by positivity
  have key : (P : ℝ) * ((den - num : ℕ) : ℝ) * (n * c) ≤
      (P : ℝ) * ((den - num : ℕ) : ℝ) * ((1 / (1 - γ) + ε) * 2 ^ n) := by
    calc (P : ℝ) * ((den - num : ℕ) : ℝ) * (n * c) = (P : ℝ) * ((den - num : ℕ) : ℝ) * n * c := by
          ring
      _ ≤ ((P : ℝ) + 1) * den * 2 ^ n := hfinR
      _ ≤ (1 / (1 - γ) + ε) * P * ((den - num : ℕ) : ℝ) * 2 ^ n := by gcongr
      _ = (P : ℝ) * ((den - num : ℕ) : ℝ) * ((1 / (1 - γ) + ε) * 2 ^ n) := by ring
  have hnc := le_of_mul_le_mul_left key hscale
  rw [← mul_div_assoc, le_div_iff₀ hnR]
  linarith

end Statements

/-! ### Circuit contracts and main theorems -/

section Main

open Filter BitString LineCode

/-- Schedulers of size at most `A * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ E` exist for `2 ^ D`
requests whenever universal menus exist for every number of pending requests. -/
def SchedulerSizeBound (A E : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ℓ b s D : ℕ) (bits : K ≃+ BitString b)
    (scalar : Fin s ≃ {c : K // c ≠ 0}),
    (∀ k, 0 < k → k ≤ 2 ^ D → ∃ r, k * r ≤ 2 ^ D * (2 + 3 * (ℓ * b)) + 2 * k ∧
      ∃ menu : Fin r → Fin k → Fin ℓ → K, IsUniversalMenu (2 ^ D) menu) →
    ∃ c : Circuit Boolean.signature (2 ^ D * (ℓ * b)) (2 ^ D * (s * (ℓ * b))),
      IsScheduler bits scalar c ∧ c.size ≤ A * 2 ^ D * (s + 1) * (D + ℓ * b + 2) ^ E

/-- The finite composition bound: `t` copies of a function on `p + w` inputs cost a scheduler,
the resource bank and an overhead of at most
`A * (2 ^ p + t * (s + 1) + copies * (s + 1) ^ ℓ) * (p + w + ℓ * b + log₂ (t + copies) + 2) ^ E`
gates. -/
def PipelineSizeBound (A E : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ℓ b s t p w copies L : ℕ)
    (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0}) (C : LineCode K ℓ)
    (_ : BitString p ↪ Fin copies × C.info × Fin b)
    (sched : Circuit Boolean.signature (t * (ℓ * b)) (t * (s * (ℓ * b)))),
    IsScheduler bits scalar sched →
    (∀ g : BooleanFunction w, complexity Boolean.interpretation (single g) ≤ L) →
    ∀ f : BooleanFunction (p + w),
      complexity Boolean.interpretation (directProduct f t) ≤
        sched.size + copies * Fintype.card K ^ ℓ * b * L +
          A * (2 ^ p + t * (s + 1) + copies * (s + 1) ^ ℓ) *
            (p + w + ℓ * b + Nat.log 2 (t + copies) + 2) ^ E

/-- **The finite fine bound** at one input length. With a field of `2 ^ (h * m)` elements,
`ℓ ≤ 2 ^ h`, enough blocks for the rate precision `X`, the direction budget, a negligible last
code copy and single copies of size at most `L` on `w` inputs, the `2 ^ D` copies of every
function on `p + w` inputs cost a resource bank `R * L` with `X R ≤ (X + 2) 2 ^ p`, plus an
overhead `O ≤ (A₁ + 4 A₂) (2 ^ p + 2 ^ (D + h m)) (2 (p + w) + ℓ h m + D + 4) ^ (E₁ + E₂)`,
under the contracts `SchedulerSizeBound A₁ E₁` and `PipelineSizeBound A₂ E₂`. -/
theorem exists_complexity_le_of_bounds {A₁ E₁ A₂ E₂ : ℕ} (hS : SchedulerSizeBound A₁ E₁)
    (hP : PipelineSizeBound A₂ E₂) {X p w ℓ h m D L : ℕ} (hX : 0 < X) (hh : 0 < h) (hm : 0 < m)
    (hℓh : ℓ ≤ 2 ^ h) (hrate : X * (2 ^ (h * ℓ) - 1) ≤ m)
    (hbudget : 9 + D ≤ (ℓ - 2) * (h * m))
    (hloss : X * (h * m) * 2 ^ (ℓ * (h * m)) ≤ 2 ^ p)
    (hL : ∀ g : BooleanFunction w, complexity Boolean.interpretation (single g) ≤ L)
    (f : BooleanFunction (p + w)) :
    ∃ R O : ℕ, complexity Boolean.interpretation (directProduct f (2 ^ D)) ≤ R * L + O ∧
      X * R ≤ (X + 2) * 2 ^ p ∧
      O ≤ (A₁ + 4 * A₂) * (2 ^ p + 2 ^ (D + h * m)) *
        (2 * (p + w) + ℓ * (h * m) + D + 4) ^ (E₁ + E₂) := by
  set b := h * m with hbdef
  have hb : b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hℓ2 : 2 ≤ ℓ := by grind
  obtain ⟨K, _, _, _, hcard⟩ := exists_field_card_eq_two_pow hb
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hcard
  have hs : Fintype.card {c : K // c ≠ 0} = 2 ^ b - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
  let scalar : Fin (2 ^ b - 1) ≃ {c : K // c ≠ 0} := (Fintype.equivFinOfCardEq hs).symm
  have hs1 : 2 ^ b - 1 + 1 = 2 ^ b := Nat.sub_add_cancel Nat.one_le_two_pow
  -- The code and its rate.
  obtain ⟨C, hC⟩ := HighRate.exists_lineCode (K := K) h m hℓh hcard
  obtain ⟨N, hNdef⟩ : ∃ N, N = Fintype.card K ^ ℓ := ⟨_, rfl⟩
  have hNb : N = 2 ^ (ℓ * b) := by rw [hNdef, hcard, ← pow_mul, mul_comm]
  have hrate' : X * N ≤ (X + 1) * C.info.card := by
    rw [hNb, hbdef, ← mul_assoc, mul_comm ℓ h, pow_mul, hC]
    exact HighRate.retainedDimension_rate _ m X hm hrate
  have hNpos : 0 < N := by rw [hNb]; positivity
  have hKpos : 0 < C.info.card := Nat.pos_of_ne_zero fun h0 => by
    have := Nat.mul_pos hX hNpos
    rw [h0, Nat.mul_zero] at hrate'; omega
  set copies := HighRate.packingCopies (2 ^ p) C.info.card b with hcopies
  obtain ⟨emb⟩ := HighRate.nonempty_embedding_packingCopies (I := C.info) (2 ^ p) b
    (by rwa [Fintype.card_coe]) (by omega)
  rw [Fintype.card_coe] at emb
  let place : BitString p ↪ Fin copies × C.info × Fin b :=
    (BitString.equivFin p).toEmbedding.trans emb
  -- Menus and the scheduler.
  have hbudget' : 512 * 2 ^ D * Fintype.card K ≤ Fintype.card K ^ (ℓ - 1) := by
    have h512 : 512 = 2 ^ 9 := rfl
    have hℓ1 : ℓ - 1 = ℓ - 2 + 1 := by omega
    rw [hcard, ← pow_mul, h512, ← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    rw [hℓ1, Nat.mul_add, Nat.mul_one, Nat.mul_comm]; omega
  have hmenu : ∀ k, 0 < k → k ≤ 2 ^ D → ∃ r, k * r ≤ 2 ^ D * (2 + 3 * (ℓ * b)) + 2 * k ∧
      ∃ menu : Fin r → Fin k → Fin ℓ → K, IsUniversalMenu (2 ^ D) menu := fun k hk hkt =>
    ⟨menuLength (2 ^ D) k (ℓ * b), by nlinarith [mul_menuLength_le (2 ^ D) k (ℓ * b)],
      exists_isUniversalMenu hcard hbudget' hk hkt⟩
  obtain ⟨sched, hsched, hsize⟩ := hS K ℓ b (2 ^ b - 1) D bits scalar hmenu
  have hpipe := hP K ℓ b (2 ^ b - 1) (2 ^ D) p w copies L bits scalar C place sched hsched hL f
  rw [← hNdef, hs1, ← pow_mul, mul_comm b ℓ, ← hNb] at hpipe
  have hlossN : X * (N * b) ≤ 2 ^ p := by rw [hNb]; linarith
  refine ⟨copies * N * b, sched.size + A₂ * (2 ^ p + 2 ^ D * 2 ^ b + copies * N) *
      (p + w + ℓ * b + Nat.log 2 (2 ^ D + copies) + 2) ^ E₂,
    hpipe.trans (le_of_eq (by ring)), ?_, ?_⟩
  -- The resource bank.
  · linarith [HighRate.mul_packingCopies_mul_le (2 ^ p) C.info.card N b X hrate']
  -- The overhead.
  · have hcN : copies * N ≤ 3 * 2 ^ p := by
      have hN2 : N ≤ 2 * C.info.card := by nlinarith
      have hNp : N ≤ 2 ^ p :=
        ((Nat.le_mul_of_pos_right N (by omega)).trans (Nat.le_mul_of_pos_left _ hX)).trans hlossN
      have hq := Nat.div_mul_le_self (2 ^ p) (C.info.card * b)
      rw [hcopies, HighRate.packingCopies]
      linarith [Nat.mul_le_mul_left (2 ^ p / (C.info.card * b)) hN2,
        Nat.mul_le_mul_left (2 ^ p / (C.info.card * b))
          (Nat.le_mul_of_pos_right C.info.card (by omega : 0 < b))]
    have hcopies_le : copies ≤ 2 ^ p + 1 := by
      rw [hcopies, HighRate.packingCopies]
      linarith [Nat.div_le_self (2 ^ p) (C.info.card * b)]
    set B := 2 * (p + w) + ℓ * b + D + 4 with hB
    have hB1 : 1 ≤ B := by omega
    have hlog : Nat.log 2 (2 ^ D + copies) ≤ D + p + 1 :=
      Nat.le_of_lt_succ <| Nat.log_lt_of_lt_pow (by positivity) <| by
        have h1 : 2 ^ D ≤ 2 ^ (D + p) := Nat.pow_le_pow_right two_pos (by omega)
        have h2 : 2 ^ p ≤ 2 ^ (D + p) := Nat.pow_le_pow_right two_pos (by omega)
        rw [pow_add 2 (D + p) 2]
        linarith [@Nat.one_le_two_pow (D + p)]
    have hDb : 2 ^ D * 2 ^ b = 2 ^ (D + b) := (pow_add 2 D b).symm
    have hsched_le : sched.size ≤ A₁ * (2 ^ p + 2 ^ (D + b)) * B ^ (E₁ + E₂) := by
      calc sched.size ≤ A₁ * 2 ^ D * (2 ^ b - 1 + 1) * (D + ℓ * b + 2) ^ E₁ := hsize
        _ = A₁ * 2 ^ (D + b) * (D + ℓ * b + 2) ^ E₁ := by rw [hs1, ← hDb]; ring
        _ ≤ A₁ * (2 ^ p + 2 ^ (D + b)) * B ^ (E₁ + E₂) := by gcongr <;> omega
    have hmid : 2 ^ p + 2 ^ D * 2 ^ b + copies * N ≤ 4 * (2 ^ p + 2 ^ (D + b)) := by
      rw [hDb]; omega
    calc _ ≤ A₁ * (2 ^ p + 2 ^ (D + b)) * B ^ (E₁ + E₂) +
          A₂ * (4 * (2 ^ p + 2 ^ (D + b))) * B ^ (E₁ + E₂) :=
        Nat.add_le_add hsched_le <| Nat.mul_le_mul (Nat.mul_le_mul_left _ hmid)
          (pow_le_pow (by omega) hB1 (Nat.le_add_left _ _))
      _ = (A₁ + 4 * A₂) * (2 ^ p + 2 ^ (D + b)) * B ^ (E₁ + E₂) := by ring

/-- The pipeline of `MassProduction.Pipeline` satisfies the composition contract. -/
theorem pipelineSizeBound : PipelineSizeBound 1444 4 := by
  intro K _ _ _ ℓ b s t p w copies L bits scalar C place sched hsched hL f
  rw [Pipeline.succ_eq_card scalar]
  exact complexity_directProduct_le_explicit_of_isScheduler bits scalar C place sched hsched hL f

/-- **Fine mass production from the circuit contracts.** If schedulers and the pipeline obey
polynomial size bounds, then at every rational exponent `num / den < 1` and positive precision `P`,
eventually every function on `n` inputs has `k ≤ 2 ^ (⌊num n / den⌋ + 1)` copies of cost at most
`(1 + 1 / P) den / (den - num) · 2 ^ n / n`. -/
theorem fineMassProducesThrough_of_bounds {A₁ E₁ A₂ E₂ : ℕ} (hS : SchedulerSizeBound A₁ E₁)
    (hP : PipelineSizeBound A₂ E₂) {num den : ℕ} (hnd : num < den) :
    FineMassProducesThrough num den := by
  refine ⟨hnd, fun P => ?_⟩
  set X := 16 * (P + 1) with hXdef
  have hX : 0 < X := by omega
  have hden : 0 < den := by omega
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (eventually_mul_complexity_single_le X)
  set ℓ := Fine.dimension num den X with hℓ
  set h := Fine.blockWidth num den X with hh
  filter_upwards [Fine.eventually_add_depth_le (X := X) hnd 9,
    Fine.eventually_le_blocks (num := num) (X := X) hden (X * (2 ^ (h * ℓ) - 1) + 1),
    Fine.eventually_le_suffixWidth (X := X) hnd hX (m₀ + 1),
    Fine.eventually_mul_two_pow_dimension_le (X := X) hnd.le X,
    Fine.eventually_overhead_le (X := X) hnd hX P ((A₁ + 4 * A₂) * 5 ^ (E₁ + E₂)) (E₁ + E₂)]
    with n hbud hblocks hsuf hloss hover
  intro f k hk
  set p := Fine.prefixWidth num den X n with hp
  set w := Fine.suffixWidth num den X n with hw
  set m := Fine.blocks num den X n with hm
  set D := Fine.depth num den n with hD
  have hsplit : n = p + w := (Fine.prefixWidth_add_suffixWidth hnd.le n).symm
  -- Single copies on the suffix.
  set L := (X + 1) * 2 ^ w / (X * w) with hLdef
  have hXw : 0 < X * w := Nat.mul_pos hX (by omega)
  have hL : ∀ g : BooleanFunction w, complexity Boolean.interpretation (single g) ≤ L := fun g =>
    (Nat.le_div_iff_mul_le hXw).mpr ((mul_comm _ _).trans_le (hm₀ w (by omega) g))
  have hLspec : X * w * L ≤ (X + 1) * 2 ^ w := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  -- Transport `f` to the split input.
  let f' : BooleanFunction (p + w) := fun y => f (y ∘ Fin.cast hsplit)
  obtain ⟨R, O, hcomp, hR, hO⟩ := exists_complexity_le_of_bounds (D := D) (h := h) (ℓ := ℓ)
    (m := m) (p := p) (w := w) hS hP hX Fine.blockWidth_pos (by omega)
    Fine.dimension_le_two_pow_blockWidth (by omega) hbud hloss hL f'
  have hcost : massComplexity f k ≤ (R * L + O : ℕ) := by
    calc massComplexity f k = massComplexity (fun x : Fin n → Bool =>
          f' (x ∘ Fin.cast hsplit.symm)) k := rfl
      _ ≤ massComplexity f' k := massComplexity_comp_wiring_le _ k
      _ ≤ complexity Boolean.interpretation (directProduct f' k) := massComplexity_le_complexity
      _ ≤ complexity Boolean.interpretation (directProduct f' (2 ^ D)) := by
          exact_mod_cast complexity_directProduct_mono hk
      _ ≤ (R * L + O : ℕ) := by exact_mod_cast hcomp
  -- The overhead is negligible.
  have hbase : 2 * (p + w) + ℓ * (h * m) + D + 4 ≤ 5 * (n + 1) := by
    have h1 := Fine.dimension_mul_fieldWidth_le (num := num) (den := den) (X := X) n
    have h2 := Fine.prefixWidth_le (X := X) hnd.le n
    have h3 : D ≤ n + 1 := by
      rw [hD, Fine.depth]
      linarith [Nat.div_le_of_le_mul (Nat.mul_le_mul_right n hnd.le)]
    have h4 : ℓ * (h * m) ≤ n := by
      rcases h1 with h1 | h1
      · rw [← hℓ, ← hp] at h1; unfold Fine.fieldWidth at h1; rw [← hh, ← hm] at h1; omega
      · unfold Fine.fieldWidth at h1; rw [← hh, ← hm] at h1; rw [h1, Nat.mul_zero]; omega
    omega
  have hO' : 2 * P * (den - num) * n * O ≤ den * 2 ^ n := by
    refine (Nat.mul_le_mul_left _ ?_).trans hover
    calc O ≤ (A₁ + 4 * A₂) * (2 ^ p + 2 ^ (D + h * m)) *
          (2 * (p + w) + ℓ * (h * m) + D + 4) ^ (E₁ + E₂) := hO
      _ ≤ (A₁ + 4 * A₂) * (2 ^ p + 2 ^ (D + h * m)) * (5 * (n + 1)) ^ (E₁ + E₂) := by
          gcongr
      _ = (A₁ + 4 * A₂) * 5 ^ (E₁ + E₂) * (2 ^ p + 2 ^ (D + h * m)) * (n + 1) ^ (E₁ + E₂) := by
          rw [mul_pow]; ring
  -- The leading coefficient.
  have hfinal := Fine.mul_add_le_of_slack (P := P)
    (Fine.mul_le_suffixWidth (X := X) hnd.le n) hsplit hR hLspec hO'
  calc ((P * (den - num) * n : ℕ) : ℕ∞) * massComplexity f k
      ≤ ((P * (den - num) * n : ℕ) : ℕ∞) * (R * L + O : ℕ) := by gcongr
    _ = ((P * (den - num) * n * (R * L + O) : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ ((P + 1) * den * 2 ^ n : ℕ) := by exact_mod_cast hfinal

/-- The halving scheduler of `MassProduction.Scheduler` satisfies the scheduler contract. -/
theorem schedulerSizeBound : SchedulerSizeBound 524288 5 :=
  fun _ _ _ _ _ _ _ _ bits scalar hmenu => exists_isScheduler bits scalar hmenu

/-- **Fine mass production** at every rational exponent `num / den < 1`: for every precision
`P`, eventually every function on `n` inputs has `k ≤ 2 ^ (⌊num n / den⌋ + 1)` copies of cost
`c` with `P (den - num) n c ≤ (P + 1) den 2 ^ n`, that is, at most
`(1 + 1 / P) / (1 - num / den) · 2 ^ n / n` when `P > 0`. -/
theorem fineMassProducesThrough {num den : ℕ} (hnd : num < den) :
    FineMassProducesThrough num den :=
  fineMassProducesThrough_of_bounds schedulerSizeBound pipelineSizeBound hnd

/-- The source's statement at every rational exponent below one. -/
theorem fineMassProducesAt {num den : ℕ} (hnd : num < den) : FineMassProducesAt num den :=
  (fineMassProducesThrough hnd).fineMassProducesAt

/-- **Exponential-range mass production**: every fixed rational exponent below one has a
constant coefficient at every positive input length. -/
theorem exponentialMassProduction : ExponentialMassProduction :=
  exponentialMassProduction_of_fine fun _ _ hnd => fineMassProducesThrough hnd

/-- **Fine mass production for real rates**: for every real `0 ≤ γ < 1` and every `ε > 0`,
eventually every positive number of copies at most `2 ^ (γ n)` costs at most
`(1 / (1 - γ) + ε) 2 ^ n / n`. -/
theorem realFineMassProduction : RealFineMassProduction :=
  realFineMassProduction_of_fine fun _ _ hnd => fineMassProducesThrough hnd

end Main

end Cslib.Circuits.Boolean.MassProduction
