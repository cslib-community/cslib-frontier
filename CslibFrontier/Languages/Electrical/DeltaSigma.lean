/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Delta-sigma modulators for fractional-N synthesis

A fractional-N synthesizer divides its VCO by `N + y n` in reference cycle `n`, where `y` is the
integer output of a digital modulator driven by the fraction `F / M`. This module defines the
common modulators as exact integer state machines and proves the three properties that a
frequency plan relies on: the noise-transfer identity, the output range (hence the range of the
instantaneous divide ratio), and the period of the state for a constant input.

## The machines

A clocked machine is a map `f : α → σ → β × σ` from the input of a cycle and the current state to
the output of the cycle and the next state; `runState f x s n` is its state after `n` cycles of
the input sequence `x` from `s`, and `runOutput f x s n` its output in cycle `n`.

* `MASH.step M` is the MASH 1-1-…-1 modulator with modulus `M`; its order is the length of the
  state, a list of `MASH.Stage`s. In each cycle, stage `i` adds its input to its accumulator,
  keeps the residue modulo `M` and emits the carry; stage `1` adds the input `x n`, and stage
  `i + 1` adds the *updated* residue of stage `i` (the structure of Banerjee's Fig. 21.5,
  p. 178). The output is formed by the usual cascade of differentiators: with `y'` the output of
  stages `2, …, k`, the output is `c₁ + y' − y'(n − 1)`, and the register of stage `1` holds
  `y'(n − 1)`. Unrolled, `y = Σ_i (1 − z⁻¹)^(i−1) c_i`, which is the issue's and Banerjee's
  (Appendix B, p. 182) definition. `MASH.reset k` is the state of order `k` with every
  accumulator and register zero.
* `EFM1.step M` and `EFM2.step M` are the first- and second-order error-feedback modulators: the
  quantizer is `y = ⌊v / M⌋` with error `e = M y − v ∈ (−M, 0]`; `EFM1` has `v = x − e(n−1)` and
  `EFM2` has `v = x − 2 e(n−1) + e(n−2)`, the state holding the previous errors.

**Conventions.** The accumulators count up and start at their seeds, with no clock delays, as in
Banerjee's derivations (p. 171). The output range is then `[1 − 2^(k−1), 2^(k−1)]`; Banerjee's
Table 10.2 (p. 74) lists the mirror image `[−2^(k−1), 2^(k−1) − 1]`, which is the other sign
convention.

## Main results

* `MASH.noise_transfer`: from the reset state, for every input sequence `x`,
  `M · Y = X − (1 − z⁻¹)^k · E` as formal power series over `ℤ`, where `E` is the residue of the
  last accumulator after each cycle. Read coefficientwise, it is the identity of integer
  sequences `M y n = x n − ((1 − z⁻¹)^k e) n` with zero history; so the quantization error is
  `−e / M ∈ (−1, 0]`, shaped by exactly `(1 − z⁻¹)^k` (Banerjee's Eq. 10.4, p. 75, as an exact
  identity).
* `MASH.sum_output_sub` and `MASH.abs_sum_output_sub_le`: the accumulated deviation of the divide
  ratio, `Σ_{m ≤ n} (M y m − x m)`, is `−((1 − z⁻¹)^(k−1) e) n`, and for order `k + 2` its absolute
  value is at most `2^k (M − 1)`; that is, the divider phase error stays below `2^k` VCO cycles.
* `MASH.output_mem_Icc`: for order `k + 1`, any inputs `x n ≤ M`, any accumulator seeds below `M`
  and cleared registers, every output lies in `[1 − 2^k, 2^k]`. The bound is attained (test file).
  `MASH.output_mem_Icc_of_le` drops the condition on the registers from cycle `k + 1` on, through
  `MASH.runOutput_eq_of_map_acc`: from cycle `k` on, the output depends only on the accumulators.
* `MASH.minimalPeriod_reset`: for every order `k ≥ 1`, a constant input `F` and `0 < M`, the
  minimal period of the reset state under the next-state map is `MASH.period k (M / gcd F M)`,
  where `MASH.period k M = M · gcd(lcm(1, …, k), M^k)`, that is, `M` times `p^⌊log_p k⌋` for each
  prime `p ∣ M`. For a fraction in lowest terms this is `M`, `2M` for even `M` at order 2, and so
  on: Banerjee's Table 21.7 (p. 179) and the argument of Eqs. 21.6–21.14 (pp. 179–181), for every
  order and with the exact gcd conditions. `MASH.period_eq` spells the formula out for orders 1
  to 4, and `MASH.output_add_period` gives the periodicity of the output. The proof reduces the
  return of the state to `M ∣ C(t, j)` for `1 ≤ j ≤ k` (Vandermonde), and that to one prime power
  at a time, where Lucas's theorem gives the exact `p`-adic valuation of `C(t, p^m)`.
* Seeded states: `MASH.map_acc_runState_period` (from any seeds the accumulators return after
  `MASH.period k M`) and `MASH.minimalPeriod_runState_dvd` (from cycle `k` on the whole state is
  periodic, with minimal period dividing `MASH.period k M`).
* Odd first-stage seeds with modulus `2^n`, row by row of Hosseini and Kennedy's Table I
  (p. 2629):
  * order 1: the period is `M / gcd F M` whatever the seed
    (`MASH.map_acc_runState_eq_iff_order_one`);
  * order 2: the period is a multiple of `2^(n-1)` and divides `2^(n+1)`, and both ends are
    attained (`MASH.two_pow_dvd_of_map_acc_runState_order_two`,
    `MASH.map_acc_runState_eq_iff_order_two_two`, `MASH.map_acc_runState_eq_iff_order_two_odd`),
    so an odd seed alone does not force the maximal period;
  * order 3: the accumulators return exactly at the multiples of `2^(n+1)`, for every input and
    every other seed (`MASH.map_acc_runState_eq_iff_of_odd`);
  * order `≥ 3`: the period is a multiple of `2^(n+1)` (`MASH.two_pow_succ_dvd_of_odd`); at
    order 4 it divides `2^(n+2)`, the two ends of the table's row;
  * order 5: exactly the multiples of `2^(n+2)` (`MASH.map_acc_runState_eq_iff_of_odd_five`).
* `EFM1.runOutput_eq`: the first-order error-feedback modulator is the first-order MASH.
* `EFM2.noise_transfer` and `EFM2.output_mem_Icc`: `M · Y = X + (1 − z⁻¹)² · E`, and the output
  stays in `[−1, 2]`, the range of the second-order MASH.
* `EFM2.minimalPeriod_zero` and `EFM2.minimalPeriod_dvd`: from the zero state `EFM2` has the
  period of the second-order MASH, `MASH.period 2 (M / gcd F M)`, and from any errors in
  `(−M, 0]` its period divides `MASH.period 2 M`. Modulo `M`, `−e(n−1)` and `e(n−2) − e(n−1)`
  evolve like the two accumulators of a second-order MASH.

Only the offsets of the fractional spurs follow from these results: a sequence of period `P`
has spectral lines at multiples of `f_PFD / P` only. Their amplitudes and dithering are outside
this module; #10441 tracks them.

## References

* D. Banerjee, *PLL Performance, Simulation, and Design*, 5th ed., Texas Instruments SNAA106C,
  May 2017: Ch. 10, pp. 74–76 (Fig. 10.4, Eqs. 10.3–10.4, Tables 10.2–10.4); Ch. 21,
  pp. 170–182 (Table 21.2, Fig. 21.5, Eqs. 21.1–21.14, Table 21.7, Appendix B).
* B. Miller, R. J. Conley, "A multiple modulator fractional divider", *IEEE Trans. Instrum.
  Meas.* 40(3), 1991, pp. 578–583: the cascaded fractional divider (Fig. 8 and Eq. 5, p. 580)
  and its implementation with accumulators (Fig. 10, p. 581).
* K. Hosseini, M. P. Kennedy, "Maximum sequence length MASH digital delta-sigma modulators",
  *IEEE Trans. Circuits Syst. I* 54(12), 2007, pp. 2628–2638: Table I and the text below it
  (p. 2629), sequence lengths of the conventional MASH with an odd first-stage seed; the proofs
  for orders 1 to 3 are in their reference [13] (p. 2631).
-/

public section

namespace Cslib.Electrical.DeltaSigma

open PowerSeries

/-! ### Clocked machines -/

section Machine

variable {α σ β : Type*}

/-- The state of the clocked machine `f` after `n` cycles. In each cycle, `f` maps the input of
the cycle and the current state to the output of the cycle and the next state; the inputs are
`x 0, x 1, …` and the machine starts in `s`. -/
@[expose] def runState (f : α → σ → β × σ) (x : ℕ → α) (s : σ) : ℕ → σ
  | 0 => s
  | n + 1 => (f (x n) (runState f x s n)).2

/-- The output of the clocked machine `f` in cycle `n`, counting from `0` (see `runState`). -/
@[expose] def runOutput (f : α → σ → β × σ) (x : ℕ → α) (s : σ) (n : ℕ) : β :=
  (f (x n) (runState f x s n)).1

@[simp] theorem runState_zero (f : α → σ → β × σ) (x : ℕ → α) (s : σ) :
    runState f x s 0 = s := rfl

theorem runState_succ (f : α → σ → β × σ) (x : ℕ → α) (s : σ) (n : ℕ) :
    runState f x s (n + 1) = (f (x n) (runState f x s n)).2 := rfl

/-- With a constant input, the state after `n` cycles is the `n`-th iterate of the next-state
map. -/
theorem runState_const (f : α → σ → β × σ) (a : α) (s : σ) (n : ℕ) :
    runState f (fun _ => a) s n = (fun s => (f a s).2)^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, ih, Function.iterate_succ_apply']

end Machine

/-! ### Power series facts -/

private theorem coeff_zero_one_sub_X_mul (φ : ℤ⟦X⟧) : coeff 0 ((1 - X) * φ) = coeff 0 φ := by
  simp [sub_mul]

private theorem coeff_succ_one_sub_X_mul (φ : ℤ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - X) * φ) = coeff (n + 1) φ - coeff n φ := by
  simp [sub_mul, coeff_succ_X_mul]

/-- Summing the coefficients of `(1 - X) φ` up to `n` telescopes to the `n`-th coefficient of
`φ`. -/
private theorem sum_coeff_one_sub_X_mul (φ : ℤ⟦X⟧) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), coeff m ((1 - X) * φ) = coeff n φ := by
  induction n with
  | zero => simp [coeff_zero_one_sub_X_mul]
  | succ n ih => rw [Finset.sum_range_succ, ih, coeff_succ_one_sub_X_mul]; ring

/-- The coefficients of `(1 - X)^(j+1) φ` are bounded by `2^j B` when those of `φ` lie in
`[0, B]`. -/
private theorem abs_coeff_one_sub_X_pow_mul_le {φ : ℤ⟦X⟧} {B : ℤ}
    (h : ∀ n, 0 ≤ coeff n φ ∧ coeff n φ ≤ B) (j n : ℕ) :
    |coeff n ((1 - X) ^ (j + 1) * φ)| ≤ 2 ^ j * B := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [pow_one, coeff_zero_one_sub_X_mul, pow_zero, one_mul, abs_le]
      exact ⟨by linarith [h 0], (h 0).2⟩
    | succ n =>
      rw [pow_one, coeff_succ_one_sub_X_mul, abs_le]
      constructor <;> linarith [h n, h (n + 1)]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero =>
      rw [coeff_zero_one_sub_X_mul]
      have := ih 0
      have hB : 0 ≤ B := le_trans (h 0).1 (h 0).2
      rw [pow_succ (2 : ℤ) j]
      nlinarith [abs_nonneg (coeff 0 ((1 - X) ^ (j + 1) * φ)), pow_pos (two_pos : (0 : ℤ) < 2) j]
    | succ n =>
      rw [coeff_succ_one_sub_X_mul, pow_succ (2 : ℤ) j]
      have h1 := ih (n + 1)
      have h2 := ih n
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The `n`-th coefficient of `(1 - X)^j φ` vanishes when the coefficients `n - j, …, n` of `φ`
do. -/
private theorem coeff_one_sub_X_pow_mul_eq_zero {φ : ℤ⟦X⟧} (j n : ℕ)
    (h : ∀ m, m ≤ n → n ≤ m + j → coeff m φ = 0) : coeff n ((1 - X) ^ j * φ) = 0 := by
  induction j generalizing n with
  | zero => simpa using h n le_rfl (by omega)
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => rw [coeff_zero_one_sub_X_mul, ih 0 fun m hm _ => h m hm (by omega)]
    | succ n =>
      rw [coeff_succ_one_sub_X_mul, ih (n + 1) fun m hm hm' => h m hm (by omega),
        ih n fun m hm hm' => h m (by omega) (by omega), sub_zero]

/-! ### MASH 1-1-…-1 modulators -/

namespace MASH

/-- One stage of a MASH 1-1-…-1 modulator. -/
structure Stage where
  /-- The residue held by the accumulator (in `[0, M)` after the first cycle). -/
  acc : ℕ
  /-- The register of the differentiator after this stage: the output of the later stages in the
  previous cycle (zero in the reset state). -/
  reg : ℤ
deriving DecidableEq, Repr

/-- One clock cycle of the MASH 1-1-…-1 modulator with modulus `M`, input `x` and the state given
by its stages (the order is the number of stages). The first stage adds `x` to its accumulator,
keeps the residue `(acc + x) % M` and emits the carry `(acc + x) / M`; the later stages run as a
modulator of one order less on that updated residue, with output `y'`; the output is
`carry + y' − reg`, and `y'` becomes the new register. -/
@[expose] def step (M : ℕ) : ℕ → List Stage → ℤ × List Stage
  | _, [] => (0, [])
  | x, s :: ss =>
    let r := step M ((s.acc + x) % M) ss
    ((((s.acc + x) / M : ℕ) : ℤ) + r.1 - s.reg, ⟨(s.acc + x) % M, r.1⟩ :: r.2)

/-- The reset state of order `k`: every accumulator and register is zero. -/
@[expose] def reset (k : ℕ) : List Stage := List.replicate k ⟨0, 0⟩

/-- The residue held by the last accumulator of a state (`0` for order `0`). After cycle `n` it
is `−M` times the quantization error of that cycle. -/
def lastAcc (s : List Stage) : ℕ := (s.getLast?.map Stage.acc).getD 0

private theorem reset_succ (k : ℕ) : reset (k + 1) = ⟨0, 0⟩ :: reset k := rfl

private theorem runState_nil (M : ℕ) (x : ℕ → ℕ) (n : ℕ) : runState (step M) x [] n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, ih]; rfl

private theorem runOutput_nil (M : ℕ) (x : ℕ → ℕ) (n : ℕ) : runOutput (step M) x [] n = 0 := by
  rw [runOutput, runState_nil]; rfl

private theorem length_step (M x : ℕ) (ss : List Stage) : (step M x ss).2.length = ss.length := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih => simp [step, ih]

private theorem length_runState (M : ℕ) (x : ℕ → ℕ) (s : List Stage) (n : ℕ) :
    (runState (step M) x s n).length = s.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, length_step, ih]

private theorem step_acc_lt {M : ℕ} (hM : 0 < M) (x : ℕ) (ss : List Stage) :
    ∀ t ∈ (step M x ss).2, t.acc < M := by
  induction ss generalizing x with
  | nil => simp [step]
  | cons s ss ih =>
    simp only [step, List.mem_cons, forall_eq_or_imp]
    exact ⟨Nat.mod_lt _ hM, ih _⟩

private theorem runState_acc_lt {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) {s : List Stage}
    (hs : ∀ t ∈ s, t.acc < M) (n : ℕ) : ∀ t ∈ runState (step M) x s n, t.acc < M := by
  cases n with
  | zero => exact hs
  | succ n => exact step_acc_lt hM _ _

/-- The residue of an accumulator with seed `σ` after `n` cycles of the input `x`. -/
private def accum (M σ : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => σ
  | n + 1 => (accum M σ x n + x n) % M

/-- The register of the first stage in cycle `n`: its reset value `r`, then the previous output
`u (n - 1)` of the later stages. -/
private def prev (r : ℤ) (u : ℕ → ℤ) : ℕ → ℤ
  | 0 => r
  | n + 1 => u n

/-- The stage recursion: a run of `s :: ss` is the accumulator of `s` together with a run of
`ss` on the residues of that accumulator. -/
private theorem runState_cons (M : ℕ) (x : ℕ → ℕ) (s : Stage) (ss : List Stage) (n : ℕ) :
    runState (step M) x (s :: ss) n =
      ⟨accum M s.acc x n,
        prev s.reg (runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss) n⟩ ::
        runState (step M) (fun m => accum M s.acc x (m + 1)) ss n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, ih]; rfl

private theorem runOutput_cons (M : ℕ) (x : ℕ → ℕ) (s : Stage) (ss : List Stage) (n : ℕ) :
    runOutput (step M) x (s :: ss) n =
      (((accum M s.acc x n + x n) / M : ℕ) : ℤ) +
        runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss n -
        prev s.reg (runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss) n := by
  rw [runOutput, runState_cons]; rfl

private theorem lastAcc_cons (t : Stage) {ss : List Stage} (h : ss ≠ []) :
    lastAcc (t :: ss) = lastAcc ss := by
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [lastAcc, List.getLast?_cons_cons]

private theorem lastAcc_singleton (t : Stage) : lastAcc [t] = t.acc := rfl

private theorem lastAcc_lt {M : ℕ} (hM : 0 < M) {s : List Stage} (hs : ∀ t ∈ s, t.acc < M) :
    lastAcc s < M := by
  unfold lastAcc
  cases h : s.getLast? with
  | none => simpa using hM
  | some a => simpa using hs a (List.mem_of_getLast? h)

private theorem lastAcc_eq_zero {s : List Stage} (hs : ∀ t ∈ s, t.acc = 0) : lastAcc s = 0 := by
  unfold lastAcc
  cases h : s.getLast? with
  | none => rfl
  | some a => simpa using hs a (List.mem_of_getLast? h)

/-- One stage with zero seed: `M c = x − (1 − z⁻¹) a`, where `c` is its carry and `a` its residue
after each cycle. -/
private theorem mk_carry (M : ℕ) (x : ℕ → ℕ) :
    mk (fun n => (M : ℤ) * (((accum M 0 x n + x n) / M : ℕ) : ℤ)) =
      mk (fun n => (x n : ℤ)) - (1 - X) * mk (fun n => (accum M 0 x (n + 1) : ℤ)) := by
  ext n
  have key : ∀ m, (M : ℤ) * (((accum M 0 x m + x m) / M : ℕ) : ℤ) =
      (accum M 0 x m : ℤ) + x m - (accum M 0 x (m + 1) : ℤ) := by
    intro m
    have := Nat.div_add_mod (accum M 0 x m + x m) M
    simp only [accum]
    omega
  cases n with
  | zero =>
    rw [map_sub, coeff_zero_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk, key]
    simp [accum]
  | succ n =>
    rw [map_sub, coeff_succ_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk, coeff_mk, key]
    ring

/-- A cleared register: the output `c + y' − prev 0 y'` is `c + (1 − z⁻¹) y'`. -/
private theorem mk_prev (u : ℕ → ℤ) :
    mk (fun n => u n - prev 0 u n) = (1 - X) * mk u := by
  ext n
  cases n with
  | zero => simp [coeff_zero_one_sub_X_mul, prev]
  | succ n => simp [coeff_succ_one_sub_X_mul, prev]

/-- **Noise transfer of the MASH 1-1-…-1 modulator.** From the reset state of order `k + 1` and
for every input sequence `x`, `M Y = X − (1 − z⁻¹)^(k+1) E` as formal power series over `ℤ`,
where `E` has the residues of the last accumulator after each cycle. Coefficientwise,
`M y n = x n − ((1 − z⁻¹)^(k+1) e) n` with zero history: the quantization error `−e / M` is
shaped by exactly `(1 − z⁻¹)^(k+1)` (Banerjee, Eq. 10.4, p. 75). -/
theorem noise_transfer (M : ℕ) (x : ℕ → ℕ) (k : ℕ) :
    mk (fun n => (M : ℤ) * runOutput (step M) x (reset (k + 1)) n) =
      mk (fun n => (x n : ℤ)) - (1 - X) ^ (k + 1) *
        mk (fun n => (lastAcc (runState (step M) x (reset (k + 1)) (n + 1)) : ℤ)) := by
  induction k generalizing x with
  | zero =>
    have hy : ∀ n, runOutput (step M) x (reset 1) n =
        (((accum M 0 x n + x n) / M : ℕ) : ℤ) := by
      intro n
      rw [reset_succ, runOutput_cons, show reset 0 = [] from rfl, runOutput_nil]
      cases n <;> simp [prev, runOutput_nil]
    have he : ∀ n, lastAcc (runState (step M) x (reset 1) (n + 1)) = accum M 0 x (n + 1) := by
      intro n
      rw [reset_succ, runState_cons, reset, List.replicate_zero, runState_nil,
        lastAcc_singleton]
    simp only [hy, he, zero_add, pow_one]
    exact mk_carry M x
  | succ k ih =>
    set x' : ℕ → ℕ := fun m => accum M 0 x (m + 1) with hx'
    have hy : ∀ n, runOutput (step M) x (reset (k + 2)) n =
        (((accum M 0 x n + x n) / M : ℕ) : ℤ) +
          (runOutput (step M) x' (reset (k + 1)) n -
            prev 0 (runOutput (step M) x' (reset (k + 1))) n) := by
      intro n
      rw [reset_succ (k + 1), runOutput_cons]
      ring
    have he : ∀ n, lastAcc (runState (step M) x (reset (k + 2)) (n + 1)) =
        lastAcc (runState (step M) x' (reset (k + 1)) (n + 1)) := by
      intro n
      rw [reset_succ (k + 1), runState_cons, lastAcc_cons]
      rw [← List.length_pos_iff, length_runState]
      simp [reset]
    have hsplit : mk (fun n => (M : ℤ) * runOutput (step M) x (reset (k + 2)) n) =
        mk (fun n => (M : ℤ) * (((accum M 0 x n + x n) / M : ℕ) : ℤ)) +
          (1 - X) * mk (fun n => (M : ℤ) * runOutput (step M) x' (reset (k + 1)) n) := by
      have hp : mk (fun n => (M : ℤ) * runOutput (step M) x' (reset (k + 1)) n -
          prev 0 (fun n => (M : ℤ) * runOutput (step M) x' (reset (k + 1)) n) n) =
          (1 - X) * mk (fun n => (M : ℤ) * runOutput (step M) x' (reset (k + 1)) n) :=
        mk_prev _
      rw [← hp]
      ext n
      simp only [coeff_mk, map_add, hy]
      cases n <;> simp [prev] <;> ring
    rw [hsplit, mk_carry, ih x']
    simp only [he]
    ring

/-- **The divider phase error.** The accumulated deviation of the divide ratio from the
fraction, `Σ_{m ≤ n} (M y m − x m)`, equals `−((1 − z⁻¹)^k e) n`: one difference fewer than the
quantization error. -/
theorem sum_output_sub (M : ℕ) (x : ℕ → ℕ) (k n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), ((M : ℤ) * runOutput (step M) x (reset (k + 1)) m - x m) =
      -coeff n ((1 - X) ^ k *
        mk (fun n => (lastAcc (runState (step M) x (reset (k + 1)) (n + 1)) : ℤ))) := by
  have h := congrArg (fun φ => ∑ m ∈ Finset.range (n + 1), coeff m φ) (noise_transfer M x k)
  simp only [coeff_mk, map_sub] at h
  rw [Finset.sum_sub_distrib, h, Finset.sum_sub_distrib, pow_succ', mul_assoc,
    sum_coeff_one_sub_X_mul]
  ring

/-- **The divider phase error is bounded.** For order `k + 2`, `0 < M` and every input, the
accumulated deviation `Σ_{m ≤ n} (M y m − x m)` has absolute value at most `2^k (M − 1)`; in
VCO cycles, the divider phase error `Σ_{m ≤ n} (y m − x m / M)` stays below `2^k`. -/
theorem abs_sum_output_sub_le {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) (k n : ℕ) :
    |∑ m ∈ Finset.range (n + 1), ((M : ℤ) * runOutput (step M) x (reset (k + 2)) m - x m)| ≤
      2 ^ k * ((M : ℤ) - 1) := by
  rw [sum_output_sub, abs_neg]
  refine abs_coeff_one_sub_X_pow_mul_le (fun m => ?_) k n
  rw [coeff_mk]
  have hlt := lastAcc_lt hM (runState_acc_lt hM x (s := reset (k + 1 + 1))
    (by simp [reset, hM]) (m + 1))
  omega

/-- The carry of a stage with residues below `M` and inputs at most `M` is `0` or `1`. -/
private theorem carry_mem {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {σ : ℕ} (hσ : σ < M)
    (n : ℕ) : (((accum M σ x n + x n) / M : ℕ) : ℤ) ∈ Set.Icc (0 : ℤ) 1 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hσ
  have hA : accum M σ x n < M := by
    cases n with
    | zero => exact hσ
    | succ n => exact Nat.mod_lt _ hM
  have : (accum M σ x n + x n) / M < 2 :=
    (Nat.div_lt_iff_lt_mul hM).mpr (by have := hx n; omega)
  have h1 : (accum M σ x n + x n) / M ≤ 1 := by omega
  exact ⟨by positivity, by exact_mod_cast h1⟩

/-- **Output range of the MASH 1-1-…-1 modulator.** For order `k + 1`, any inputs `x n ≤ M`, any
accumulator seeds below `M` and cleared registers, every output lies in `[1 − 2^k, 2^k]`:
`[0, 1]`, `[−1, 2]`, `[−3, 4]` and `[−7, 8]` for orders 1 to 4. So the instantaneous divide ratio
`N + y n` stays in `[N + 1 − 2^k, N + 2^k]`. -/
theorem output_mem_Icc {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {k : ℕ} {s : List Stage}
    (hk : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M) (hreg : ∀ t ∈ s, t.reg = 0) (n : ℕ) :
    runOutput (step M) x s n ∈ Set.Icc (1 - 2 ^ k : ℤ) (2 ^ k) := by
  induction k generalizing s x n with
  | zero =>
    obtain ⟨t, rfl⟩ : ∃ t, s = [t] := List.length_eq_one_iff.mp hk
    have hc := carry_mem hx (hacc t (by simp)) n
    rw [runOutput_cons, hreg t (by simp)]
    cases n <;> simpa [prev, runOutput_nil] using hc
  | succ k ih =>
    obtain ⟨t, ss, rfl⟩ : ∃ t ss, s = t :: ss := List.exists_cons_of_length_eq_add_one hk
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hacc t (by simp))
    have hc := carry_mem hx (hacc t (by simp)) n
    have hy := fun m => ih (s := ss) (x := fun m => accum M t.acc x (m + 1))
      (fun m => (Nat.mod_lt _ hM).le) (by simpa using hk)
      (fun u hu => hacc u (by simp [hu])) (fun u hu => hreg u (by simp [hu])) m
    have hp : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [runOutput_cons, hreg t (by simp), pow_succ]
    simp only [Set.mem_Icc] at hc hy ⊢
    generalize (2 : ℤ) ^ k = p at hp hy ⊢
    cases n with
    | zero => simp only [prev]; have := hy 0; omega
    | succ n => simp only [prev]; have := hy n; have := hy (n + 1); omega

/-! ### Period for a constant input -/

/-- The accumulator after `n` cycles from seed `0` holds the sum of the inputs modulo `M`. -/
private theorem accum_zero_eq (M : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    accum M 0 x n = (∑ m ∈ Finset.range n, x m) % M := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, ih, Finset.sum_range_succ, Nat.mod_add_mod]

private theorem sum_range_add_choose' (t j : ℕ) :
    ∑ m ∈ Finset.range t, (m + j).choose j = (t + j).choose (j + 1) := by
  cases t with
  | zero => simp
  | succ t => rw [Nat.sum_range_add_choose, Nat.add_right_comm]

/-- The closed form of the accumulators (Banerjee, Eq. 21.4 and Table 21.7, p. 179): from the
reset state, if the input in cycle `m` is `F · C(m + j, j)` modulo `M`, then stage `i` (from `0`)
holds `F · C(t + j + i, j + i + 1) mod M` after `t` cycles. -/
private theorem map_acc_runState_reset (M F : ℕ) (k : ℕ) : ∀ (j : ℕ) (x : ℕ → ℕ),
    (∀ m, x m % M = F * (m + j).choose j % M) → ∀ t,
    (runState (step M) x (reset k) t).map Stage.acc =
      (List.range k).map fun i => F * (t + j + i).choose (j + i + 1) % M := by
  induction k with
  | zero => intro j x _ t; rw [reset, List.replicate_zero, runState_nil]; rfl
  | succ k ih =>
    intro j x hx t
    have hA : ∀ t, accum M 0 x t = F * (t + j).choose (j + 1) % M := by
      intro t
      rw [accum_zero_eq, Finset.sum_nat_mod, Finset.sum_congr rfl (fun m _ => hx m),
        ← Finset.sum_nat_mod, ← Finset.mul_sum, sum_range_add_choose']
    have hx' : ∀ m, accum M 0 x (m + 1) % M = F * (m + (j + 1)).choose (j + 1) % M := by
      intro m
      rw [hA, Nat.mod_mod, show m + 1 + j = m + (j + 1) by omega]
    rw [reset_succ, runState_cons, List.map_cons, ih (j + 1) _ hx' t, List.range_succ_eq_map,
      List.map_cons, List.map_map, hA]
    simp only [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    rw [show t + (j + 1) + i = t + j + (i + 1) by omega,
      show j + 1 + i + 1 = j + (i + 1) + 1 by omega]

/-- With input `0`, a stage keeps its residue; so if a cycle with input `0` ends with every
accumulator at zero, every accumulator was zero before it. -/
private theorem acc_eq_zero_of_step_zero {M : ℕ} {ss : List Stage} (hs : ∀ t ∈ ss, t.acc < M)
    (h : ∀ t ∈ (step M 0 ss).2, t.acc = 0) : ∀ t ∈ ss, t.acc = 0 := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [step, add_zero, List.mem_cons, forall_eq_or_imp] at h hs ⊢
    rw [Nat.mod_eq_of_lt hs.1] at h
    obtain ⟨h0, h1⟩ := h
    refine ⟨h0, ih hs.2 ?_⟩
    simpa [h0] using h1

/-- When every accumulator is zero at time `T`, the last one was already zero at the times
`T - j` for `j` below the order: zeros enter the cascade one stage per cycle. -/
private theorem lastAcc_runState_sub_eq_zero {M : ℕ} (hM : 0 < M) :
    ∀ (s : List Stage) (x : ℕ → ℕ), (∀ t ∈ s, t.acc < M) → ∀ (T j : ℕ), j < s.length →
      j ≤ T → (∀ t ∈ runState (step M) x s T, t.acc = 0) →
        lastAcc (runState (step M) x s (T - j)) = 0
  | [], _, _, _, j, hj, _, _ => by simp at hj
  | t0 :: ss, x, hs, T, j, hj, hjT, h => by
    rw [runState_cons] at h ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at h hs
    by_cases hss : ss = []
    · subst hss
      obtain rfl : j = 0 := by simpa using hj
      rw [runState_nil, lastAcc_singleton]
      exact h.1
    · have hne : runState (step M) (fun m => accum M t0.acc x (m + 1)) ss (T - j) ≠ [] := by
        rw [← List.length_pos_iff, length_runState]
        exact List.length_pos_iff.mpr hss
      rw [lastAcc_cons _ hne]
      cases j with
      | zero => exact lastAcc_eq_zero h.2
      | succ j =>
        obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
        have hzero : ∀ u ∈ runState (step M) (fun m => accum M t0.acc x (m + 1)) ss T,
            u.acc = 0 := by
          apply acc_eq_zero_of_step_zero (runState_acc_lt hM _ hs.2 T)
          have h2 := h.2
          simp only [runState_succ] at h2
          rwa [h.1] at h2
        have := lastAcc_runState_sub_eq_zero hM ss _ hs.2 T j (by simpa using hj) (by omega)
          hzero
        rwa [show T + 1 - (j + 1) = T - j by omega]

/-- From the reset state, for every input, the whole state (accumulators and registers) is back
at the reset state as soon as every accumulator is zero: the registers then hold outputs that
the noise-transfer identity shows to be zero. -/
private theorem runState_reset_eq_reset {M : ℕ} (hM : 0 < M) :
    ∀ (k : ℕ) (x : ℕ → ℕ) (t : ℕ), (∀ u ∈ runState (step M) x (reset k) t, u.acc = 0) →
      runState (step M) x (reset k) t = reset k
  | 0, x, t, _ => by rw [reset, List.replicate_zero, runState_nil]
  | k + 1, x, t, h => by
    rw [reset_succ, runState_cons] at h ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [runState_reset_eq_reset hM k _ t h.2]
    simp only [List.cons.injEq, Stage.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    cases t with
    | zero => rfl
    | succ t =>
      simp only [prev]
      cases k with
      | zero => exact runOutput_nil M _ t
      | succ k =>
        set x' : ℕ → ℕ := fun m => accum M 0 x (m + 1) with hx'
        have hx0 : x' t = 0 := h.1
        have hT : ∀ u ∈ runState (step M) x' (reset (k + 1)) t, u.acc = 0 := by
          apply acc_eq_zero_of_step_zero
            (runState_acc_lt hM _ (by simp [reset, hM]) t)
          have h2 := h.2
          rw [runState_succ, hx0] at h2
          exact h2
        have hc := congrArg (coeff t) (noise_transfer M x' k)
        simp only [coeff_mk, map_sub, hx0, Nat.cast_zero, zero_sub] at hc
        rw [coeff_one_sub_X_pow_mul_eq_zero (k + 1) t ?_, neg_zero] at hc
        · exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hM.ne')
        · intro m hm hm'
          rw [coeff_mk, Nat.cast_eq_zero]
          rcases Nat.lt_or_ge m t with hlt | hge
          · have := lastAcc_runState_sub_eq_zero hM (reset (k + 1)) x' (by simp [reset, hM])
              t (t - (m + 1)) (by simp [reset]; omega) (by omega) hT
            rwa [show t - (t - (m + 1)) = m + 1 by omega] at this
          · obtain rfl : m = t := le_antisymm hm hge
            exact lastAcc_eq_zero h.2

/-- The period of a MASH 1-1-…-1 modulator of order `k` for a fraction in lowest terms over the
modulus `M`: `M · gcd(lcm(1, …, k), M^k)`, that is, `M` times `p^⌊log_p k⌋` for each prime `p`
dividing `M`. `MASH.minimalPeriod_reset` proves that it is the period from the reset state, and
`MASH.period_eq` spells it out for orders 1 to 4. -/
@[expose] def period (k M : ℕ) : ℕ := M * Nat.gcd (Nat.lcmUpto k) (M ^ k)

/-- Vandermonde's identity turns the accumulator conditions `M ∣ C(t + i, i + 1)` for `i < k`
into `M ∣ C(t, j)` for `1 ≤ j ≤ k`. -/
private theorem dvd_choose_add_iff {M k t : ℕ} :
    (∀ i < k, M ∣ (t + i).choose (i + 1)) ↔ ∀ j, 1 ≤ j → j ≤ k → M ∣ t.choose j := by
  constructor
  · intro h j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj1 hjk
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hsum := h i (by omega)
      rw [Nat.add_choose_eq, ← Finset.add_sum_erase _ _
        (show (i + 1, 0) ∈ Finset.antidiagonal (i + 1) by simp),
        Nat.choose_zero_right, mul_one] at hsum
      have hrest : M ∣ ∑ ab ∈ (Finset.antidiagonal (i + 1)).erase (i + 1, 0),
          t.choose ab.1 * i.choose ab.2 := by
        apply Finset.dvd_sum
        intro ab hab
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hab
        obtain ⟨hab2, hab1⟩ := hab
        rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
        · rw [Nat.choose_eq_zero_of_lt (show i < ab.2 by omega), mul_zero]
          exact dvd_zero _
        · have : ab.1 < i + 1 := by
            by_contra hc
            exact hab2 (Prod.ext (by simp; omega) (by simp; omega))
          exact Dvd.dvd.mul_right (ih ab.1 this hpos (by omega)) _
      simpa using Nat.dvd_sub hsum hrest
  · intro h i hi
    rw [Nat.add_choose_eq]
    apply Finset.dvd_sum
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
    · rw [Nat.choose_eq_zero_of_lt (show i < ab.2 by omega), mul_zero]
      exact dvd_zero _
    · exact Dvd.dvd.mul_right (h ab.1 hpos (by omega)) _

/-- Lucas: `C(p^m s − 1, p^m − 1) ≡ 1 (mod p)` for `s ≥ 1`. -/
private theorem choose_pow_mul_sub_one_modEq {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    ∀ s, 1 ≤ s → (p ^ m * s - 1).choose (p ^ m - 1) ≡ 1 [MOD p] := by
  have hp0 : 0 < p := hp.out.pos
  have hmod : ∀ X, (p * X + (p - 1)) % p = p - 1 := fun X => by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hdiv : ∀ X, (p * X + (p - 1)) / p = X := fun X => by
    rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), add_zero]
  have hsplit : ∀ X, 1 ≤ X → p * X - 1 = p * (X - 1) + (p - 1) := fun X hX => by
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.add_sub_assoc (by omega)]
  induction m with
  | zero => intro s _; simp [Nat.ModEq]
  | succ m ih =>
    intro s hs
    have hX : 1 ≤ p ^ m * s := Nat.mul_pos (pow_pos hp0 m) hs
    rw [pow_succ', mul_assoc, hsplit _ hX, hsplit _ (pow_pos hp0 m)]
    have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := p * (p ^ m * s - 1) + (p - 1)) (k := p * (p ^ m - 1) + (p - 1))
    rw [hmod, hmod, hdiv, hdiv, Nat.choose_self, one_mul] at h1
    exact h1.trans (ih s hs)

/-- The prime-power core of the period theorem: for a prime `p`, `b ≥ 1` and `k ≥ 1`, `p^b`
divides `C(t, j)` for every `1 ≤ j ≤ k` iff `p^(b + ⌊log_p k⌋)` divides `t`. -/
private theorem prime_pow_dvd_choose_iff {p b k t : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hk : 1 ≤ k) :
    (∀ j, 1 ≤ j → j ≤ k → p ^ b ∣ t.choose j) ↔ p ^ (b + Nat.log p k) ∣ t := by
  have hp1 := hp.one_lt
  have hcop : ∀ c x, ¬ p ∣ x → Nat.Coprime (p ^ c) x := fun c x hx =>
    Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd hp).2 hx)
  have hsucc : ∀ t j, 1 ≤ t → 1 ≤ j → t * (t - 1).choose (j - 1) = t.choose j * j := by
    intro t j ht hj
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simpa using Nat.add_one_mul_choose_eq t j
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact dvd_zero _
    obtain ⟨w, a0, ha0, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' p hp.ne_one
    by_contra hcon
    have hw : w < b + Nat.log p k := by
      by_contra hw'
      exact hcon (Dvd.dvd.mul_right (Nat.pow_dvd_pow p (by omega)) _)
    set m := min w (Nat.log p k) with hm
    have hpm : p ^ m ≤ k := (Nat.pow_le_pow_right hp.pos (min_le_right _ _)).trans
      (Nat.pow_log_le_self p (by omega))
    have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
    have ha0pos : 0 < a0 := Nat.pos_of_ne_zero (by rintro rfl; exact ha0 (dvd_zero p))
    have hts : p ^ w * a0 = p ^ m * (p ^ (w - m) * a0) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (min_le_left _ _)]
    have hs1 : 1 ≤ p ^ (w - m) * a0 := Nat.mul_pos (pow_pos hp.pos _) ha0pos
    set C' := (p ^ m * (p ^ (w - m) * a0) - 1).choose (p ^ m - 1) with hC'
    have hC'p : ¬ p ∣ C' := by
      intro hd
      have h01 := (Nat.modEq_zero_iff_dvd.2 hd).symm.trans
        (choose_pow_mul_sub_one_modEq (hp := ⟨hp⟩) m _ hs1)
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one ((Nat.modEq_zero_iff_dvd.1 h01.symm)))
    have hid := hsucc (p ^ m * (p ^ (w - m) * a0)) (p ^ m) (Nat.mul_pos hpm1 hs1) hpm1
    have hCeq : (p ^ m * (p ^ (w - m) * a0)).choose (p ^ m) = p ^ (w - m) * a0 * C' := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m)
      calc p ^ m * (p ^ m * (p ^ (w - m) * a0)).choose (p ^ m)
          = (p ^ m * (p ^ (w - m) * a0)).choose (p ^ m) * p ^ m := mul_comm _ _
        _ = p ^ m * (p ^ (w - m) * a0) * C' := hid.symm
        _ = p ^ m * (p ^ (w - m) * a0 * C') := by rw [mul_assoc]
    have hC := h (p ^ m) hpm1 hpm
    rw [hts, hCeq, mul_assoc] at hC
    have h2 : p ^ (w - m + 1) ∣ p ^ (w - m) * (a0 * C') :=
      (Nat.pow_dvd_pow p (by omega)).trans hC
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h2
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
    · exact ha0 h3
    · exact hC'p h3
  · intro h j hj1 hjk
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact dvd_zero _
    obtain ⟨c, j', hj', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : j ≠ 0) p hp.ne_one
    have hj'pos : 0 < j' := Nat.pos_of_ne_zero (by rintro rfl; simp at hj1)
    have hc : c ≤ Nat.log p k :=
      Nat.le_log_of_pow_le hp1 ((Nat.le_mul_of_pos_right _ hj'pos).trans hjk)
    have hid := hsucc t (p ^ c * j') ht hj1
    have h2 : p ^ b * p ^ c ∣ t.choose (p ^ c * j') * j' * p ^ c := by
      have h3 : p ^ (b + c) ∣ t * (t - 1).choose (p ^ c * j' - 1) :=
        (Nat.pow_dvd_pow p (by omega)).trans (h.trans (Dvd.intro _ rfl))
      rw [hid, pow_add] at h3
      rwa [show t.choose (p ^ c * j') * (p ^ c * j') = t.choose (p ^ c * j') * j' * p ^ c by
        ring] at h3
    rw [Nat.mul_dvd_mul_iff_right (pow_pos hp.pos c)] at h2
    exact (hcop b j' hj').dvd_of_dvd_mul_right h2

/-- The prime-power form of `MASH.period k M ∣ t`. -/
private theorem period_dvd_iff {k M t : ℕ} (hM : 0 < M) (hk : 1 ≤ k) :
    period k M ∣ t ↔ ∀ p, p.Prime → p ∣ M → p ^ (M.factorization p + Nat.log p k) ∣ t := by
  have hg : Nat.gcd (Nat.lcmUpto k) (M ^ k) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.lcmUpto_pos k)).ne'
  have hP0 : period k M ≠ 0 := Nat.mul_ne_zero hM.ne' hg
  have hfac : ∀ p, p.Prime → (period k M).factorization p =
      if p ∣ M then M.factorization p + Nat.log p k else 0 := by
    intro p hp
    rw [period, Nat.factorization_mul hM.ne' hg,
      Nat.factorization_gcd (Nat.lcmUpto_ne_zero k) (pow_ne_zero _ hM.ne'), Finsupp.add_apply,
      Finsupp.inf_apply, Nat.factorization_lcmUpto k hp, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hpM
    · have h1 : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization hM.ne').1 hpM
      have h2 : Nat.log p k < k := Nat.log_lt_self p (by omega)
      rw [min_eq_left (by nlinarith)]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpM]
      simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  rw [← Nat.factorization_le_iff_dvd hP0 ht.ne', Finsupp.le_def]
  constructor
  · intro h p hp hpM
    rw [hp.pow_dvd_iff_le_factorization ht.ne']
    simpa [hfac p hp, hpM] using h p
  · intro h p
    by_cases hp : p.Prime
    · rw [hfac p hp]
      split_ifs with hpM
      · exact (hp.pow_dvd_iff_le_factorization ht.ne').1 (h p hp hpM)
      · exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

/-- The state returns to zero exactly at the multiples of `MASH.period k M`: for `1 ≤ k` and
`0 < M`, the binomials `C(t + i, i + 1)` for `i < k` are all divisible by `M` iff
`MASH.period k M ∣ t` (Banerjee, Eqs. 21.6–21.14, pp. 179–181, for every order). -/
private theorem dvd_choose_iff {M k : ℕ} (hM : 0 < M) (hk : 1 ≤ k) (t : ℕ) :
    (∀ i < k, M ∣ (t + i).choose (i + 1)) ↔ period k M ∣ t := by
  rw [dvd_choose_add_iff, period_dvd_iff hM hk]
  constructor
  · intro h p hp hpM
    have hb : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization hM.ne').1 hpM
    exact (prime_pow_dvd_choose_iff hp hb hk).1 fun j hj1 hjk =>
      (Nat.ordProj_dvd M p).trans (h j hj1 hjk)
  · intro h j hj1 hjk
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p c hp hpc
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    have hpM : p ∣ M := (dvd_pow_self p hc.ne').trans hpc
    have hcle : c ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization hM.ne').1 hpc
    have hb : 1 ≤ M.factorization p := by omega
    exact (Nat.pow_dvd_pow p hcle).trans
      ((prime_pow_dvd_choose_iff hp hb hk).2 (h p hp hpM) j hj1 hjk)

private theorem dvd_mul_iff_div_gcd {M : ℕ} (hM : 0 < M) (F c : ℕ) :
    M ∣ F * c ↔ M / Nat.gcd F M ∣ c := by
  set g := Nat.gcd F M with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right F hM
  have e1 : F / g * g = F := Nat.div_mul_cancel (Nat.gcd_dvd_left F M)
  have e2 : M / g * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right F M)
  calc M ∣ F * c ↔ M / g * g ∣ F / g * g * c := by rw [e1, e2]
    _ ↔ M / g ∣ F / g * c := by rw [mul_right_comm, Nat.mul_dvd_mul_iff_right hg0]
    _ ↔ M / g ∣ c :=
      Nat.Coprime.dvd_mul_left (Nat.Coprime.symm (Nat.coprime_div_gcd_div_gcd hg0))

/-- **Period of the MASH 1-1-…-1 modulator.** For every order `k ≥ 1`, `0 < M` and constant
input `F`, the reset state is periodic under the next-state map with minimal period
`MASH.period k (M / gcd F M)`: the whole state, accumulators and registers, returns to the reset
state first after that many cycles. This is Banerjee's Table 21.7 (p. 179) and the argument of
Eqs. 21.6–21.14 (pp. 179–181), for every order and with the exact gcd conditions; for
`gcd F M = 1` the period is `MASH.period k M`. -/
theorem minimalPeriod_reset {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Function.minimalPeriod (fun s => (step M F s).2) (reset k) =
      period k (M / Nat.gcd F M) := by
  have hM' : 0 < M / Nat.gcd F M :=
    Nat.div_pos (Nat.gcd_le_right _ hM) (Nat.gcd_pos_of_pos_right _ hM)
  have hper : ∀ t, Function.IsPeriodicPt (fun s => (step M F s).2) t (reset k) ↔
      period k (M / Nat.gcd F M) ∣ t := by
    intro t
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const,
      ← dvd_choose_iff hM' hk]
    have hmap := map_acc_runState_reset M F k 0 (fun _ => F) (fun m => by simp) t
    have hacc : (∀ u ∈ runState (step M) (fun _ => F) (reset k) t, u.acc = 0) ↔
        ∀ i < k, M / Nat.gcd F M ∣ (t + i).choose (i + 1) := by
      rw [← List.forall_mem_map (f := Stage.acc) (P := (· = 0)), hmap]
      simp only [List.forall_mem_map, List.mem_range, Nat.add_zero, Nat.zero_add]
      refine forall₂_congr fun i _ => ?_
      rw [← Nat.dvd_iff_mod_eq_zero, dvd_mul_iff_div_gcd hM]
    rw [← hacc]
    constructor
    · intro h u hu
      rw [h] at hu
      simp only [reset, List.mem_replicate] at hu
      rw [hu.2]
    · exact runState_reset_eq_reset hM k _ t
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((hper _).2 dvd_rfl)
  · exact (hper _).1 (Function.isPeriodicPt_minimalPeriod _ _)

/-- **The output is periodic** with the period of the state (its minimal period may be
smaller). -/
theorem output_add_period {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    runOutput (step M) (fun _ => F) (reset k) (n + period k (M / Nat.gcd F M)) =
      runOutput (step M) (fun _ => F) (reset k) n := by
  simp only [runOutput, runState_const]
  rw [← minimalPeriod_reset hM F hk, Function.iterate_add_minimalPeriod_eq]

private theorem gcd_pow_mod {L : ℕ} (k M m : ℕ) (hL : L ∣ m) :
    Nat.gcd L (M ^ k) = Nat.gcd L ((M % m) ^ k) := by
  rw [Nat.gcd_rec L, Nat.gcd_rec L ((M % m) ^ k), Nat.pow_mod, Nat.pow_mod (M % m),
    Nat.mod_mod_of_dvd _ hL]

/-- `MASH.period` for orders 1 to 4, as in Banerjee's Table 21.7 (p. 179) and the issue:
`P₁ = M`, `P₂ = 2M` for even `M`, `P₃ = M · (2 if 2 ∣ M) · (3 if 3 ∣ M)` and
`P₄ = M · (4 if 2 ∣ M) · (3 if 3 ∣ M)`. The extra factor `P / M` is the denominator of
Banerjee's sub-fractional spurs (Table 21.2, p. 171). -/
theorem period_eq {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (M : ℕ) :
    period k M = M * (if 2 ∣ M then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
      (if 3 ∣ M ∧ 3 ≤ k then 3 else 1) := by
  have hL : Nat.lcmUpto k ∣ 12 := by interval_cases k <;> decide +kernel
  have key : ∀ k ∈ [1, 2, 3, 4], ∀ a < 12,
      Nat.gcd (Nat.lcmUpto k) (a ^ k) =
        (if 2 ∣ a then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
          (if 3 ∣ a ∧ 3 ≤ k then 3 else 1) := by decide +kernel
  have hk : k ∈ [1, 2, 3, 4] := by interval_cases k <;> simp
  rw [period, mul_assoc, gcd_pow_mod k M 12 hL, key k hk (M % 12) (Nat.mod_lt _ (by norm_num))]
  simp only [Nat.dvd_mod_iff (by norm_num : 2 ∣ 12), Nat.dvd_mod_iff (by norm_num : 3 ∣ 12)]

/-! ### Seeded states -/

/-- An accumulator with seed `σ < M` holds `σ` plus the sum of its inputs, modulo `M`. -/
private theorem accum_eq {M σ : ℕ} (hσ : σ < M) (x : ℕ → ℕ) (n : ℕ) :
    accum M σ x n = (σ + ∑ m ∈ Finset.range n, x m) % M := by
  induction n with
  | zero => simp [accum, Nat.mod_eq_of_lt hσ]
  | succ n ih => rw [accum, ih, Finset.sum_range_succ, Nat.mod_add_mod, add_assoc]

/-- A stage fed `x m ≡ Σ_{j<L} f j · C(m + j, j)` holds `σ + Σ_{j<L} f j · C(t + j, j + 1)`
after `t` cycles, modulo `M`. -/
private theorem accum_binom {M σ L : ℕ} (hσ : σ < M) (f : ℕ → ℕ) {x : ℕ → ℕ}
    (hx : ∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) (t : ℕ) :
    accum M σ x t = (σ + ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1)) % M := by
  rw [accum_eq hσ]
  refine Nat.ModEq.add_left σ ?_
  calc ∑ m ∈ Finset.range t, x m
      ≡ ∑ m ∈ Finset.range t, ∑ j ∈ Finset.range L, f j * (m + j).choose j [MOD M] := by
        unfold Nat.ModEq
        rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun m _ => hx m), ← Finset.sum_nat_mod]
    _ = ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, sum_range_add_choose']

/-- From any seeds, the accumulators are back at their seeds at a time `t` where every
`C(t + j, j + 1)` that enters the closed form is divisible by `M`. -/
private theorem map_acc_runState_eq {M t : ℕ} :
    ∀ (s : List Stage) (L : ℕ) (f : ℕ → ℕ) (x : ℕ → ℕ), (∀ u ∈ s, u.acc < M) →
      (∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) →
      (∀ j, j + 1 < L + s.length → M ∣ (t + j).choose (j + 1)) →
      (runState (step M) x s t).map Stage.acc = s.map Stage.acc
  | [], _, _, _, _, _, _ => by rw [runState_nil]
  | u :: ss, L, f, x, hs, hx, ht => by
    simp only [List.mem_cons, forall_eq_or_imp] at hs
    rw [runState_cons, List.map_cons, List.map_cons]
    congr 1
    · have h0 : M ∣ ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1) :=
        Finset.dvd_sum fun j hj => Dvd.dvd.mul_left
          (ht j (by simp only [Finset.mem_range, List.length_cons] at hj ⊢; omega)) _
      obtain ⟨c, hc⟩ := h0
      change accum M u.acc x t = u.acc
      rw [accum_binom hs.1 f hx, hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs.1]
    · refine map_acc_runState_eq ss (L + 1) (fun j => if j = 0 then u.acc else f (j - 1)) _
        hs.2 (fun m => ?_) (fun j hj => ht j (by simp only [List.length_cons]; omega))
      rw [accum_binom hs.1 f hx, Nat.mod_mod, Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.choose_zero_right, mul_one, Nat.add_one_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel]
      rw [add_comm]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 + j = m + (j + 1) by omega]

/-- **From any seeds, the accumulators return after `MASH.period`.** For `0 < M`, a constant input
`F` and any state of order `k` whose accumulators are below `M` (registers arbitrary), the
accumulators are back at their seeds after every multiple of `MASH.period k M` cycles. -/
theorem map_acc_runState_period {M : ℕ} (hM : 0 < M) (F : ℕ) {s : List Stage}
    (hs : ∀ u ∈ s, u.acc < M) (q : ℕ) :
    (runState (step M) (fun _ => F) s (q * period s.length M)).map Stage.acc =
      s.map Stage.acc := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hk
  · rw [List.length_eq_zero_iff.1 h0, runState_nil]
  refine map_acc_runState_eq s 1 (fun _ => F) _ hs (fun m => by simp) fun j hj => ?_
  exact (dvd_choose_iff hM hk _).2 (dvd_mul_left _ q) j (by omega)

/-- **From cycle `k` on, the output depends only on the accumulators.** Two states of order `k`
with the same accumulators give the same outputs from cycle `k` on, whatever their registers. -/
theorem runOutput_eq_of_map_acc {M : ℕ} : ∀ (x : ℕ → ℕ) {s₁ s₂ : List Stage},
    s₁.map Stage.acc = s₂.map Stage.acc → ∀ n, s₁.length ≤ n →
      runOutput (step M) x s₁ n = runOutput (step M) x s₂ n
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, _, _ => by simp at h
  | _, _ :: _, [], h, _, _ => by simp at h
  | x, u₁ :: ss₁, u₂ :: ss₂, h, n, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.length_cons] at hn
    rw [runOutput_cons, runOutput_cons, h.1]
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [prev]
    rw [runOutput_eq_of_map_acc _ h.2 (n + 1) (by omega),
      runOutput_eq_of_map_acc _ h.2 n (by omega)]

private theorem runState_eq_of_map_acc {M : ℕ} : ∀ (x : ℕ → ℕ) {s₁ s₂ : List Stage},
    s₁.map Stage.acc = s₂.map Stage.acc → ∀ n, s₁.length ≤ n →
      runState (step M) x s₁ n = runState (step M) x s₂ n
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, _, _ => by simp at h
  | _, _ :: _, [], h, _, _ => by simp at h
  | x, u₁ :: ss₁, u₂ :: ss₂, h, n, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.length_cons] at hn
    rw [runState_cons, runState_cons, h.1, runState_eq_of_map_acc _ h.2 n (by omega)]
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [prev]
    rw [runOutput_eq_of_map_acc _ h.2 n (by omega)]

/-- **Output range with arbitrary registers.** For order `k + 1`, inputs `x n ≤ M` and
accumulators below `M`, every output from cycle `k + 1` on lies in `[1 − 2^k, 2^k]`, whatever the
registers hold. (Before that, a register can push the output out: the last register enters the
output up to cycle `k`.) -/
theorem output_mem_Icc_of_le {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {k : ℕ} {s : List Stage}
    (hk : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M) {n : ℕ} (hn : k + 1 ≤ n) :
    runOutput (step M) x s n ∈ Set.Icc (1 - 2 ^ k : ℤ) (2 ^ k) := by
  have hmap : s.map Stage.acc = (s.map fun u => (⟨u.acc, 0⟩ : Stage)).map Stage.acc := by
    simp [Function.comp_def]
  rw [runOutput_eq_of_map_acc x hmap n (by omega)]
  refine output_mem_Icc hx (by simpa using hk) ?_ ?_ n
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hacc u hu
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    rfl

/-- **From any seed, the period divides `MASH.period`.** For `0 < M`, a constant input `F` and any
state of order `k` with accumulators below `M` (registers arbitrary), the run is periodic from
cycle `k` on, and its minimal period divides `MASH.period k M`. -/
theorem minimalPeriod_runState_dvd {M : ℕ} (hM : 0 < M) (F : ℕ) {s : List Stage}
    (hs : ∀ u ∈ s, u.acc < M) {n : ℕ} (hn : s.length ≤ n) :
    Function.minimalPeriod (fun s => (step M F s).2) (runState (step M) (fun _ => F) s n) ∣
      period s.length M := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  have h := map_acc_runState_period hM F hs 1
  rw [one_mul] at h
  have hshift : runState (step M) (fun _ => F) s (n + period s.length M) =
      runState (step M) (fun _ => F)
        (runState (step M) (fun _ => F) s (period s.length M)) n := by
    simp only [runState_const]
    rw [Function.iterate_add_apply]
  have e : (fun s => (step M F s).2)^[period s.length M] (runState (step M) (fun _ => F) s n) =
      runState (step M) (fun _ => F) s (n + period s.length M) := by
    rw [runState_const, runState_const, add_comm n, Function.iterate_add_apply]
  change (fun s => (step M F s).2)^[period s.length M] (runState (step M) (fun _ => F) s n) = _
  rw [e, hshift]
  exact runState_eq_of_map_acc _ h n (by rwa [length_runState])

private theorem period_three_two_pow {n : ℕ} (hn : 1 ≤ n) : period 3 (2 ^ n) = 2 ^ (n + 1) := by
  have h3 : ¬ 3 ∣ 2 ^ n := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
    omega
  rw [period_eq (by norm_num) (by norm_num)]
  simp [h3, dvd_pow_self 2 (show n ≠ 0 by omega), pow_succ]

/-- The 2-adic core of the odd-seed theorem. -/
private theorem two_pow_dvd_of_odd {n F σ₁ σ₂ t : ℕ} (hn : 1 ≤ n) (hodd : Odd σ₁)
    (h1 : 2 ^ n ∣ F * t) (h2 : 2 ^ n ∣ σ₁ * t + F * (t + 1).choose 2)
    (h3 : 2 ^ n ∣ σ₂ * t + σ₁ * (t + 1).choose 2 + F * (t + 2).choose 3) :
    2 ^ (n + 1) ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact dvd_zero _
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 2 (by norm_num)
  have huodd : Odd u := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hu)
  by_contra hcon
  have ha : a ≤ n := by
    by_contra ha
    exact hcon (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) _)
  have hcop : ∀ c, Nat.Coprime (2 ^ c) u := fun c =>
    Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu)
  have e2 : (2 ^ a * u + 1).choose 2 * 2 = (2 ^ a * u + 1) * (2 ^ a * u) := by
    have := Nat.add_one_mul_choose_eq (2 ^ a * u) 1
    simp only [Nat.choose_one_right] at this
    linarith
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · -- `t` odd: `2^n ∣ F`, so `2^n ∣ σ₁ t`, impossible.
    simp only [pow_zero, one_mul] at h1 h2
    have hF : 2 ^ n ∣ F := (hcop n).dvd_of_dvd_mul_right h1
    have h4 : 2 ^ n ∣ σ₁ * u := (Nat.dvd_add_left (Dvd.dvd.mul_right hF _)).1 h2
    have h5 : 2 ∣ σ₁ * u := (dvd_pow_self 2 (by omega)).trans h4
    exact (Nat.not_even_iff_odd.2 (hodd.mul huodd)) (even_iff_two_dvd.2 h5)
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hF : 2 ^ (n - (b + 1)) ∣ F := by
      have h1' : 2 ^ (n - (b + 1)) * 2 ^ (b + 1) ∣ F * u * 2 ^ (b + 1) := by
        rw [← pow_add, Nat.sub_add_cancel ha]
        rwa [show F * u * 2 ^ (b + 1) = F * (2 ^ (b + 1) * u) by ring]
      rw [Nat.mul_dvd_mul_iff_right (pow_pos (by norm_num) _)] at h1'
      exact (hcop _).dvd_of_dvd_mul_right h1'
    -- `C(t + 1, 2) = (t + 1) 2^b u` and `2^(b+1) ∣ C(t + 2, 3)`.
    have hC2 : (2 ^ (b + 1) * u + 1).choose 2 = (2 ^ (b + 1) * u + 1) * (2 ^ b * u) := by
      apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
      rw [e2, pow_succ]
      ring
    have e3 : (2 ^ (b + 1) * u + 2).choose 3 * 3 =
        (2 ^ (b + 1) * u + 2) * (2 ^ (b + 1) * u + 1).choose 2 := by
      have := Nat.add_one_mul_choose_eq (2 ^ (b + 1) * u + 1) 2
      linarith
    have hC3 : 2 ^ (b + 1) ∣ (2 ^ (b + 1) * u + 2).choose 3 := by
      have h6 : 2 ^ (b + 1) ∣ (2 ^ (b + 1) * u + 2).choose 3 * 3 := by
        rw [e3, hC2]
        exact Dvd.intro ((2 ^ b * u + 1) * (2 ^ (b + 1) * u + 1) * u) (by rw [pow_succ]; ring)
      exact (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_right h6
    have hFC : 2 ^ n ∣ F * (2 ^ (b + 1) * u + 2).choose 3 := by
      rw [show n = n - (b + 1) + (b + 1) by omega, pow_add]
      exact Nat.mul_dvd_mul hF hC3
    have h7 : 2 ^ n ∣ σ₂ * (2 ^ (b + 1) * u) + σ₁ * (2 ^ (b + 1) * u + 1).choose 2 :=
      (Nat.dvd_add_left hFC).1 h3
    have h8 : 2 ^ (b + 1) ∣ σ₁ * (2 ^ (b + 1) * u + 1).choose 2 :=
      (Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.intro u rfl) σ₂)).1
        ((Nat.pow_dvd_pow 2 ha).trans h7)
    rw [hC2, show σ₁ * ((2 ^ (b + 1) * u + 1) * (2 ^ b * u)) =
      2 ^ b * (σ₁ * (2 ^ (b + 1) * u + 1) * u) by ring, pow_succ,
      Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) _)] at h8
    have hodd2 : Odd (2 ^ (b + 1) * u + 1) := ⟨2 ^ b * u, by rw [pow_succ]; ring⟩
    exact (Nat.not_even_iff_odd.2 ((hodd.mul hodd2).mul huodd)) (even_iff_two_dvd.2 h8)

/-- **An odd seed in the first stage forces the maximal period** (Hosseini and Kennedy, Table I
and the text below it, p. 2629, for the conventional MASH 1-1-1 with modulus `2^n`; proved in
their reference [13], p. 2631). For the third-order MASH with modulus `2^n`, any constant input
`F`, any seeds below `2^n` with the first one odd, and any registers, the accumulators are back at
their seeds exactly at the multiples of `2^(n+1)`, the largest possible period
(`MASH.period 3 (2^n) = 2^(n+1)`), whatever the input. -/
theorem map_acc_runState_eq_iff_of_odd {n : ℕ} (F : ℕ) {u₁ u₂ u₃ : Stage}
    (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (h₃ : u₃.acc < 2 ^ n) (hodd : Odd u₁.acc)
    (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂, u₃] t).map Stage.acc =
        [u₁.acc, u₂.acc, u₃.acc] ↔ 2 ^ (n + 1) ∣ t := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have h0 : u₁.acc = 0 := by simpa using h₁
      simp [h0] at hodd
    · exact h
  have hs : ∀ u ∈ [u₁, u₂, u₃], u.acc < 2 ^ n := by simp [h₁, h₂, h₃]
  constructor
  · intro h
    rw [runState_cons, runState_cons, runState_cons, runState_nil] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    obtain ⟨hA, hB, hC⟩ := h
    -- the closed forms of the three accumulators
    have x1 : ∀ m, (fun _ => F) m % 2 ^ n =
        (∑ j ∈ Finset.range 1, (fun _ => F) j * (m + j).choose j) % 2 ^ n := by simp
    have x2 : ∀ m, accum (2 ^ n) u₁.acc (fun _ => F) (m + 1) % 2 ^ n =
        (∑ j ∈ Finset.range 2,
          (fun j => match j with | 0 => u₁.acc | _ => F) j * (m + j).choose j) % 2 ^ n := by
      intro m
      rw [accum_binom h₁ _ x1, Nat.mod_mod]
      congr 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
        Nat.choose_zero_right, Nat.choose_one_right, mul_one]
    have x3 : ∀ m, accum (2 ^ n) u₂.acc
        (fun m => accum (2 ^ n) u₁.acc (fun _ => F) (m + 1)) (m + 1) % 2 ^ n =
        (∑ j ∈ Finset.range 3,
          (fun j => match j with | 0 => u₂.acc | 1 => u₁.acc | _ => F) j *
            (m + j).choose j) % 2 ^ n := by
      intro m
      rw [accum_binom h₂ _ x2, Nat.mod_mod]
      congr 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
        Nat.choose_zero_right, Nat.choose_one_right, mul_one]
      ring_nf
    have hA' : u₁.acc = (u₁.acc + F * t) % 2 ^ n := by
      have e := accum_binom h₁ _ x1 t
      rw [hA] at e
      refine e.trans ?_
      congr 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
        Nat.choose_one_right]
    have hB' : u₂.acc = (u₂.acc + (u₁.acc * t + F * (t + 1).choose 2)) % 2 ^ n := by
      have e := accum_binom h₂ _ x2 t
      rw [hB] at e
      refine e.trans ?_
      congr 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
        Nat.choose_one_right]
    have hC' : u₃.acc = (u₃.acc + (u₂.acc * t + u₁.acc * (t + 1).choose 2 +
        F * (t + 2).choose 3)) % 2 ^ n := by
      have e := accum_binom h₃ _ x3 t
      rw [hC] at e
      refine e.trans ?_
      congr 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
        Nat.choose_one_right]
    have cancel : ∀ {σ X : ℕ}, σ < 2 ^ n → σ = (σ + X) % 2 ^ n → 2 ^ n ∣ X := by
      intro σ X hσ hX
      have : σ + X ≡ σ + 0 [MOD 2 ^ n] := by
        unfold Nat.ModEq
        rw [add_zero, Nat.mod_eq_of_lt hσ]
        exact hX.symm
      exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' σ this)
    have d1 := cancel h₁ hA'
    have d2 := cancel h₂ hB'
    have d3 := cancel h₃ hC'
    exact two_pow_dvd_of_odd hn hodd d1 d2 d3
  · rintro ⟨q, rfl⟩
    have := map_acc_runState_period (M := 2 ^ n) (by positivity) F hs q
    rw [show [u₁, u₂, u₃].length = 3 from rfl, period_three_two_pow hn] at this
    rw [mul_comm]
    simpa using this


/-! ### Odd seeds at other orders -/

/-- Prepending a seed to a list of coefficients. -/
private def consF (σ : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => σ
  | j + 1 => f j

@[simp] private theorem consF_zero (σ : ℕ) (f : ℕ → ℕ) : consF σ f 0 = σ := rfl

@[simp] private theorem consF_succ (σ : ℕ) (f : ℕ → ℕ) (j : ℕ) : consF σ f (j + 1) = f j := rfl

/-- The input of the next stage: if a stage with seed `σ` is fed `x m ≡ Σ_{j<L} f j C(m + j, j)`,
its residue after cycle `m` is `Σ_{j<L+1} (consF σ f) j C(m + j, j)` modulo `M`. -/
private theorem accum_succ_binom {M σ L : ℕ} (hσ : σ < M) (f : ℕ → ℕ) {x : ℕ → ℕ}
    (hx : ∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) (m : ℕ) :
    accum M σ x (m + 1) % M =
      (∑ j ∈ Finset.range (L + 1), consF σ f j * (m + j).choose j) % M := by
  rw [accum_binom hσ f hx, Nat.mod_mod, Finset.sum_range_succ']
  simp only [consF_zero, consF_succ, Nat.add_zero, Nat.choose_zero_right, mul_one]
  rw [add_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show m + 1 + j = m + (j + 1) by omega]

/-- The accumulators of the first stages of a run are those of the run of the first stages. -/
private theorem take_map_acc_runState {M : ℕ} : ∀ (x : ℕ → ℕ) (s s' : List Stage) (t : ℕ),
    ((runState (step M) x (s ++ s') t).map Stage.acc).take s.length =
      (runState (step M) x s t).map Stage.acc
  | _, [], _, _ => by simp [runState_nil]
  | x, u :: s, s', t => by
    rw [List.cons_append, runState_cons, runState_cons, List.map_cons, List.map_cons,
      List.length_cons, List.take_succ_cons, take_map_acc_runState _ s s' t]

/-- **Order 1: the period does not depend on the seed.** For a single accumulator with seed
below `M`, the accumulator is back at its seed exactly at the multiples of `M / gcd F M`; an odd
seed does not help. -/
theorem map_acc_runState_eq_iff_order_one {M : ℕ} (F : ℕ) {u : Stage} (hu : u.acc < M) (t : ℕ) :
    (runState (step M) (fun _ => F) [u] t).map Stage.acc = [u.acc] ↔ M / Nat.gcd F M ∣ t := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hu
  have x1 : ∀ m, (fun _ => F) m % M =
      (∑ j ∈ Finset.range 1, (fun _ => F) j * (m + j).choose j) % M := by simp
  rw [runState_cons, runState_nil]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  rw [accum_binom hu _ x1]
  simp only [Finset.sum_range_one, Nat.add_zero, Nat.zero_add, Nat.choose_one_right]
  rw [← dvd_mul_iff_div_gcd hM]
  constructor
  · intro h
    have : u.acc + F * t ≡ u.acc + 0 [MOD M] := by
      unfold Nat.ModEq; rw [add_zero, Nat.mod_eq_of_lt hu]; exact h
    exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ this)
  · rintro ⟨c, hc⟩
    rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

/-- The 2-adic core at order 2. -/
private theorem two_pow_dvd_of_odd_two {n F σ₁ t : ℕ} (hn : 1 ≤ n) (hodd : Odd σ₁)
    (h1 : 2 ^ n ∣ F * t) (h2 : 2 ^ n ∣ σ₁ * t + F * (t + 1).choose 2) : 2 ^ (n - 1) ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact dvd_zero _
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 2 (by norm_num)
  have huodd : Odd u := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hu)
  have hcop : ∀ c, Nat.Coprime (2 ^ c) u := fun c =>
    Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu)
  by_contra hcon
  have ha : a + 2 ≤ n := by
    by_contra ha
    exact hcon (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) _)
  obtain ⟨c, rfl⟩ : ∃ c, n = a + c + 2 := ⟨n - a - 2, by omega⟩
  -- `2^(c+2) ∣ F`, so `F C(t + 1, 2)` is divisible by `2^(a+1)`, and `σ₁ t` is not.
  have hF : 2 ^ (c + 2) ∣ F := by
    have h1' : 2 ^ (c + 2) * 2 ^ a ∣ F * u * 2 ^ a := by
      rw [← pow_add, show c + 2 + a = a + c + 2 by ring]
      rwa [show F * u * 2 ^ a = F * (2 ^ a * u) by ring]
    rw [Nat.mul_dvd_mul_iff_right (pow_pos (by norm_num) _)] at h1'
    exact (hcop _).dvd_of_dvd_mul_right h1'
  obtain ⟨F', rfl⟩ := hF
  have e2 : (2 ^ a * u + 1).choose 2 * 2 = (2 ^ a * u + 1) * (2 ^ a * u) := by
    have := Nat.add_one_mul_choose_eq (2 ^ a * u) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hFC : 2 ^ (c + 2) * F' * (2 ^ a * u + 1).choose 2 =
      2 ^ (a + 1) * (2 ^ c * F' * (2 ^ a * u + 1) * u) := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
    rw [mul_assoc, e2]
    ring
  have h5 : 2 ^ (a + 1) ∣ σ₁ * (2 ^ a * u) :=
    (Nat.dvd_add_left (by rw [hFC]; exact Dvd.intro _ rfl)).1
      ((Nat.pow_dvd_pow 2 (by omega)).trans h2)
  rw [show σ₁ * (2 ^ a * u) = 2 ^ a * (σ₁ * u) by ring, pow_succ,
    Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) _)] at h5
  exact (Nat.not_even_iff_odd.2 (hodd.mul huodd)) (even_iff_two_dvd.2 h5)

/-- The two accumulators of a seeded second-order run, in closed form. -/
private theorem acc_two {M F : ℕ} {u₁ u₂ : Stage} (h₁ : u₁.acc < M) (h₂ : u₂.acc < M) (t : ℕ) :
    (runState (step M) (fun _ => F) [u₁, u₂] t).map Stage.acc =
      [(u₁.acc + F * t) % M, (u₂.acc + (u₁.acc * t + F * (t + 1).choose 2)) % M] := by
  have x1 : ∀ m, (fun _ => F) m % M =
      (∑ j ∈ Finset.range 1, (fun _ => F) j * (m + j).choose j) % M := by simp
  have x2 := accum_succ_binom h₁ _ x1
  rw [runState_cons, runState_cons, runState_nil]
  simp only [List.map_cons, List.map_nil]
  rw [accum_binom h₁ _ x1, accum_binom h₂ _ x2]
  congr 3
  · simp
  · simp [Finset.sum_range_succ]

private theorem eq_of_mod_eq {M σ X : ℕ} (hσ : σ < M) (h : (σ + X) % M = σ) : M ∣ X := by
  have : σ + X ≡ σ + 0 [MOD M] := by
    unfold Nat.ModEq; rw [add_zero, Nat.mod_eq_of_lt hσ]; exact h
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' σ this)

/-- **Order 2: an odd seed does not force the maximal period.** For the second-order MASH with
modulus `2^n`, an odd first seed only guarantees a period of at least `2^(n-1)`: every return of
the accumulators to their seeds is at a multiple of `2^(n-1)`, and they return at every multiple
of `2^(n+1)` (`MASH.map_acc_runState_period`). Both bounds are attained
(`MASH.map_acc_runState_eq_iff_order_two_two`, `MASH.map_acc_runState_eq_iff_order_two_odd`), as in
the order-2 row of Hosseini and Kennedy's Table I (p. 2629). -/
theorem two_pow_dvd_of_map_acc_runState_order_two {n : ℕ} (hn : 1 ≤ n) (F : ℕ) {u₁ u₂ : Stage}
    (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (hodd : Odd u₁.acc) {t : ℕ}
    (h : (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂] t).map Stage.acc = [u₁.acc, u₂.acc]) :
    2 ^ (n - 1) ∣ t := by
  rw [acc_two h₁ h₂] at h
  simp only [List.cons.injEq, and_true] at h
  exact two_pow_dvd_of_odd_two hn hodd (eq_of_mod_eq h₁ h.1) (eq_of_mod_eq h₂ h.2)

/-- The minimum of the order-2 row is attained: with input `2` and seeds `(1, 0)`, the
accumulators of the second-order MASH with modulus `2^n` (`n ≥ 2`) return exactly at the
multiples of `2^(n-1)`, a quarter of the maximal period `2^(n+1)`. -/
theorem map_acc_runState_eq_iff_order_two_two {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => 2) [⟨1, 0⟩, ⟨0, 0⟩] t).map Stage.acc = [1, 0] ↔
      2 ^ (n - 1) ∣ t := by
  have h1 : (1 : ℕ) < 2 ^ n := Nat.one_lt_two_pow (by omega)
  constructor
  · exact two_pow_dvd_of_map_acc_runState_order_two (by omega) 2 h1 (pow_pos (by norm_num) _)
      (by decide)
  · rintro ⟨w, rfl⟩
    rw [acc_two h1 (pow_pos (by norm_num) _)]
    have e2 : (2 ^ (n - 1) * w + 1).choose 2 * 2 = (2 ^ (n - 1) * w + 1) * (2 ^ (n - 1) * w) := by
      have := Nat.add_one_mul_choose_eq (2 ^ (n - 1) * w) 1
      simp only [Nat.choose_one_right] at this
      linarith
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [show m + 2 - 1 = m + 1 by omega] at e2 ⊢
    -- `2 t ≡ 0` and `t + 2 C(t + 1, 2) = t (t + 2) ≡ 0` modulo `2^(m+2)`.
    have k1 : 2 * (2 ^ (m + 1) * w) = 2 ^ (m + 2) * w := by ring
    have k2 : 1 * (2 ^ (m + 1) * w) + 2 * (2 ^ (m + 1) * w + 1).choose 2 =
        2 ^ (m + 2) * (w * (2 ^ m * w + 1)) := by
      rw [mul_comm 2, e2]; ring
    rw [k1, k2, Nat.add_mul_mod_self_left, zero_add, Nat.mul_mod_right, Nat.mod_eq_of_lt h1]

/-- The maximum of the order-2 row: with an odd input, the second-order MASH with modulus `2^n`
has the maximal period `2^(n+1)` from every seed. -/
theorem map_acc_runState_eq_iff_order_two_odd {n F : ℕ} (hn : 1 ≤ n) (hF : Odd F)
    {u₁ u₂ : Stage} (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂] t).map Stage.acc = [u₁.acc, u₂.acc] ↔
      2 ^ (n + 1) ∣ t := by
  constructor
  · intro h
    rw [acc_two h₁ h₂] at h
    simp only [List.cons.injEq, and_true] at h
    have d1 := eq_of_mod_eq h₁ h.1
    have d2 := eq_of_mod_eq h₂ h.2
    have hFc : Nat.Coprime (2 ^ n) F :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hF))
    obtain ⟨u, rfl⟩ := hFc.dvd_of_dvd_mul_left d1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e2 : (2 ^ (m + 1) * u + 1).choose 2 * 2 = (2 ^ (m + 1) * u + 1) * (2 ^ (m + 1) * u) := by
      have := Nat.add_one_mul_choose_eq (2 ^ (m + 1) * u) 1
      simp only [Nat.choose_one_right] at this
      linarith
    have hC : (2 ^ (m + 1) * u + 1).choose 2 = (2 ^ (m + 1) * u + 1) * (2 ^ m * u) := by
      apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2); rw [e2]; ring
    rw [hC, show F * ((2 ^ (m + 1) * u + 1) * (2 ^ m * u)) =
      2 ^ m * (F * (2 ^ (m + 1) * u + 1) * u) by ring] at d2
    have d3 : 2 ^ (m + 1) ∣ 2 ^ m * (F * (2 ^ (m + 1) * u + 1) * u) :=
      (Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.intro u rfl) _)).1 d2
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) _)] at d3
    have hodd2 : Odd (2 ^ (m + 1) * u + 1) := ⟨2 ^ m * u, by rw [pow_succ]; ring⟩
    have hu : 2 ∣ u := by
      by_contra hu
      exact (Nat.not_even_iff_odd.2 ((hF.mul hodd2).mul (Nat.odd_iff.2
        (Nat.two_dvd_ne_zero.1 hu)))) (even_iff_two_dvd.2 d3)
    obtain ⟨v, rfl⟩ := hu
    exact ⟨v, by ring⟩
  · rintro ⟨q, rfl⟩
    have := map_acc_runState_period (M := 2 ^ n) (by positivity) F
      (s := [u₁, u₂]) (by simp [h₁, h₂]) q
    rw [show [u₁, u₂].length = 2 from rfl] at this
    rw [show period 2 (2 ^ n) = 2 ^ (n + 1) by
      rw [period_eq (by norm_num) (by norm_num)]
      simp [dvd_pow_self 2 (show n ≠ 0 by omega), pow_succ]] at this
    rw [mul_comm]
    simpa using this

/-- **Orders `≥ 3`: an odd first seed guarantees at least `2^(n+1)`.** For any MASH of order at
least 3 with modulus `2^n` and an odd first seed, every return of the accumulators to their seeds
is at a multiple of `2^(n+1)`: the first three stages are a third-order MASH on their own
(`MASH.map_acc_runState_eq_iff_of_odd`). For order 4 this is the minimum of Hosseini and
Kennedy's Table I (p. 2629), and `MASH.map_acc_runState_period` gives their maximum `2^(n+2)`. -/
theorem two_pow_succ_dvd_of_odd {n F : ℕ} {u₁ u₂ u₃ : Stage} {rest : List Stage}
    (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (h₃ : u₃.acc < 2 ^ n) (hodd : Odd u₁.acc)
    {t : ℕ} (h : (runState (step (2 ^ n)) (fun _ => F) (u₁ :: u₂ :: u₃ :: rest) t).map
        Stage.acc = (u₁ :: u₂ :: u₃ :: rest).map Stage.acc) :
    2 ^ (n + 1) ∣ t := by
  have := take_map_acc_runState (M := 2 ^ n) (fun _ => F) [u₁, u₂, u₃] rest t
  rw [show [u₁, u₂, u₃] ++ rest = u₁ :: u₂ :: u₃ :: rest from rfl, h] at this
  exact (map_acc_runState_eq_iff_of_odd F h₁ h₂ h₃ hodd t).1 (by simpa using this.symm)

/-- The 2-adic core at order 5, once `2^(n+1) ∣ t`. -/
private theorem two_pow_dvd_of_odd_five {n F σ₁ σ₂ σ₃ σ₄ t : ℕ} (hn : 1 ≤ n) (hodd : Odd σ₁)
    (ht : 2 ^ (n + 1) ∣ t)
    (h5 : 2 ^ n ∣ σ₄ * t + σ₃ * (t + 1).choose 2 + σ₂ * (t + 2).choose 3 +
      σ₁ * (t + 3).choose 4 + F * (t + 4).choose 5) :
    2 ^ (n + 2) ∣ t := by
  by_contra hcon
  obtain ⟨u, htdef⟩ := ht
  have hu : ¬ 2 ∣ u := by
    rintro ⟨v, rfl⟩; exact hcon ⟨v, by rw [htdef]; ring⟩
  have huodd : Odd u := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hu)
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have e2 : (t + 1).choose 2 * 2 = (t + 1) * t := by
    have := Nat.add_one_mul_choose_eq t 1
    simp only [Nat.choose_one_right] at this
    linarith
  have e3 : (t + 2).choose 3 * 3 = (t + 2) * (t + 1).choose 2 := by
    have := Nat.add_one_mul_choose_eq (t + 1) 2
    linarith
  have e4 : (t + 3).choose 4 * 4 = (t + 3) * (t + 2).choose 3 := by
    have := Nat.add_one_mul_choose_eq (t + 2) 3
    linarith
  have e5 : (t + 4).choose 5 * 5 = (t + 4) * (t + 3).choose 4 := by
    have := Nat.add_one_mul_choose_eq (t + 3) 4
    linarith
  have hC2 : (t + 1).choose 2 = (t + 1) * (2 ^ (b + 1) * u) := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2); rw [e2, htdef]; ring
  set W := (2 ^ (b + 1) * u + 1) * (t + 1) * (t + 3) * u with hW
  have hWodd : Odd W := by
    have o1 : Odd (2 ^ (b + 1) * u + 1) := ⟨2 ^ b * u, by rw [pow_succ]; ring⟩
    have o2 : Odd (t + 1) := ⟨2 ^ (b + 1) * u, by rw [htdef, pow_succ]; ring⟩
    have o3 : Odd (t + 3) := ⟨2 ^ (b + 1) * u + 1, by rw [htdef, pow_succ]; ring⟩
    exact ((o1.mul o2).mul o3).mul huodd
  have hC3 : (t + 2).choose 3 * 3 = 2 ^ (b + 1) * (2 * (2 ^ (b + 1) * u + 1) * (t + 1) * u) := by
    rw [e3, hC2, htdef]; ring
  have hC4 : (t + 3).choose 4 * 3 = 2 ^ b * W := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4)
    rw [show (t + 3).choose 4 * 3 * 4 = (t + 3).choose 4 * 4 * 3 by ring, e4, mul_assoc, hC3, hW,
      htdef]
    ring
  have hC5 : (t + 4).choose 5 * 15 = 2 ^ (b + 1) * (2 * (2 ^ b * u + 1) * W) := by
    have : (t + 4).choose 5 * 15 = (t + 4) * ((t + 3).choose 4 * 3) := by
      rw [show (t + 4).choose 5 * 15 = (t + 4).choose 5 * 5 * 3 by ring, e5]; ring
    rw [this, hC4, htdef]; ring
  have cop3 : Nat.Coprime (2 ^ (b + 1)) 3 := Nat.Coprime.pow_left _ (by norm_num)
  have cop15 : Nat.Coprime (2 ^ (b + 1)) 15 := Nat.Coprime.pow_left _ (by norm_num)
  have d2 : 2 ^ (b + 1) ∣ (t + 1).choose 2 := by
    rw [hC2]; exact Dvd.intro_left ((t + 1) * u) (by ring)
  have d3 : 2 ^ (b + 1) ∣ (t + 2).choose 3 :=
    cop3.dvd_of_dvd_mul_right (by rw [hC3]; exact Dvd.intro _ rfl)
  have d5 : 2 ^ (b + 1) ∣ (t + 4).choose 5 :=
    cop15.dvd_of_dvd_mul_right (by rw [hC5]; exact Dvd.intro _ rfl)
  have d1 : 2 ^ (b + 1) ∣ t := by rw [htdef]; exact Dvd.intro (2 * u) (by ring)
  have h6 : 2 ^ (b + 1) ∣ σ₁ * (t + 3).choose 4 := by
    have hrest : 2 ^ (b + 1) ∣ σ₄ * t + σ₃ * (t + 1).choose 2 + σ₂ * (t + 2).choose 3 :=
      dvd_add (dvd_add (Dvd.dvd.mul_left d1 _) (Dvd.dvd.mul_left d2 _)) (Dvd.dvd.mul_left d3 _)
    have h7 := (Nat.dvd_add_left (Dvd.dvd.mul_left d5 F)).1 h5
    exact (Nat.dvd_add_right hrest).1 h7
  have h8 : 2 ^ (b + 1) ∣ σ₁ * W * 2 ^ b := by
    have := Dvd.dvd.mul_right h6 3
    rwa [mul_assoc, hC4, show σ₁ * (2 ^ b * W) = σ₁ * W * 2 ^ b by ring] at this
  rw [pow_succ, show σ₁ * W * 2 ^ b = 2 ^ b * (σ₁ * W) by ring,
    Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) _)] at h8
  exact (Nat.not_even_iff_odd.2 (hodd.mul hWodd)) (even_iff_two_dvd.2 h8)


/-- **Order 5: an odd first seed forces the maximal period.** For the fifth-order MASH with
modulus `2^n`, any constant input `F`, any seeds below `2^n` with the first one odd, and any
registers, the accumulators are back at their seeds exactly at the multiples of `2^(n+2)`, the
largest possible period (`MASH.period 5 (2^n)`). This is the order-5 row of Hosseini and
Kennedy's Table I (p. 2629), where minimum and maximum are both `2^(n₀+2)`. -/
theorem map_acc_runState_eq_iff_of_odd_five {n : ℕ} (F : ℕ) {u₁ u₂ u₃ u₄ u₅ : Stage}
    (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (h₃ : u₃.acc < 2 ^ n) (h₄ : u₄.acc < 2 ^ n)
    (h₅ : u₅.acc < 2 ^ n) (hodd : Odd u₁.acc) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂, u₃, u₄, u₅] t).map Stage.acc =
        [u₁.acc, u₂.acc, u₃.acc, u₄.acc, u₅.acc] ↔ 2 ^ (n + 2) ∣ t := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have h0 : u₁.acc = 0 := by simpa using h₁
      simp [h0] at hodd
    · exact h
  constructor
  · intro h
    have h3 := two_pow_succ_dvd_of_odd (rest := [u₄, u₅]) h₁ h₂ h₃ hodd h
    rw [runState_cons, runState_cons, runState_cons, runState_cons, runState_cons,
      runState_nil] at h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    have x1 : ∀ m, (fun _ => F) m % 2 ^ n =
        (∑ j ∈ Finset.range 1, (fun _ => F) j * (m + j).choose j) % 2 ^ n := by simp
    have x2 := accum_succ_binom h₁ _ x1
    have x3 := accum_succ_binom h₂ _ x2
    have x4 := accum_succ_binom h₃ _ x3
    have x5 := accum_succ_binom h₄ _ x4
    have e := accum_binom h₅ _ x5 t
    rw [h.2.2.2.2] at e
    have d := eq_of_mod_eq h₅ e.symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, consF_zero, consF_succ, zero_add,
      Nat.add_zero, Nat.choose_one_right] at d
    refine two_pow_dvd_of_odd_five (F := F) (σ₂ := u₂.acc) (σ₃ := u₃.acc) (σ₄ := u₄.acc) hn
      hodd h3 ?_
    convert d using 1
  · rintro ⟨q, rfl⟩
    have := map_acc_runState_period (M := 2 ^ n) (by positivity) F
      (s := [u₁, u₂, u₃, u₄, u₅]) (by simp [h₁, h₂, h₃, h₄, h₅]) q
    have hP : period 5 (2 ^ n) = 2 ^ (n + 2) := by
      have h60 : Nat.lcmUpto 5 = 4 * 15 := by decide +kernel
      rw [period, h60, Nat.Coprime.gcd_mul_right_cancel 4
        (Nat.Coprime.pow_right 5 (Nat.Coprime.pow_right n (by norm_num : Nat.Coprime 15 2))),
        Nat.gcd_eq_left (show 4 ∣ (2 ^ n) ^ 5 by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact Nat.pow_dvd_pow 2 (by omega)), pow_add]
      norm_num
    rw [show [u₁, u₂, u₃, u₄, u₅].length = 5 from rfl, hP] at this
    rw [mul_comm]
    simpa using this

end MASH

/-! ### Error-feedback modulators -/

namespace EFM1

/-- One clock cycle of the first-order error-feedback modulator with modulus `M` and input `x`;
the state is the previous error `e`. The quantizer input is `v = x − e`, the output is
`⌊v / M⌋`, and the new error is `M ⌊v / M⌋ − v ∈ (−M, 0]`. -/
@[expose] def step (M : ℕ) (x e : ℤ) : ℤ × ℤ :=
  ((x - e) / M, M * ((x - e) / M) - (x - e))

/-- **The first-order error-feedback modulator is the first-order MASH modulator**: started from
the error `−a`, it produces the outputs of the MASH stage with seed `a`, for every input
sequence. So it inherits `MASH.noise_transfer`, `MASH.output_mem_Icc` and
`MASH.minimalPeriod_reset`. -/
theorem runOutput_eq (M a : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    runOutput (step M) (fun n => (x n : ℤ)) (-(a : ℤ)) n =
      runOutput (MASH.step M) x [⟨a, 0⟩] n := by
  have hs : ∀ n, runState (step M) (fun n => (x n : ℤ)) (-(a : ℤ)) n =
      -(MASH.accum M a x n : ℤ) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runState_succ, ih, MASH.accum]
      simp only [step, sub_neg_eq_add]
      have hd := Nat.div_add_mod (MASH.accum M a x n + x n) M
      have hq : ((x n : ℤ) + MASH.accum M a x n) / M =
          (((MASH.accum M a x n + x n) / M : ℕ) : ℤ) := by
        rw [Int.natCast_div]; push_cast; ring_nf
      rw [hq]
      have : (M : ℤ) * (((MASH.accum M a x n + x n) / M : ℕ) : ℤ) +
          (((MASH.accum M a x n + x n) % M : ℕ) : ℤ) = MASH.accum M a x n + x n := by
        exact_mod_cast hd
      linarith
  rw [runOutput, hs, MASH.runOutput_cons, MASH.runOutput_nil]
  simp only [step, sub_neg_eq_add]
  rw [show ((x n : ℤ) + MASH.accum M a x n) = ((MASH.accum M a x n + x n : ℕ) : ℤ) by
    push_cast; ring, ← Int.natCast_div]
  cases n <;> simp [MASH.prev, MASH.runOutput_nil]

end EFM1

namespace EFM2

/-- The state of the second-order error-feedback modulator: the errors of the last two cycles. -/
structure State where
  /-- The error of the previous cycle, `e (n − 1)`. -/
  e1 : ℤ
  /-- The error of the cycle before, `e (n − 2)`. -/
  e2 : ℤ
deriving DecidableEq, Repr

/-- One clock cycle of the second-order error-feedback modulator with modulus `M` and input `x`.
The quantizer input is `v = x − 2 e(n−1) + e(n−2)`, the output is `⌊v / M⌋`, and the new error
is `M ⌊v / M⌋ − v ∈ (−M, 0]`. -/
@[expose] def step (M : ℕ) (x : ℤ) (s : State) : ℤ × State :=
  ((x - 2 * s.e1 + s.e2) / M, ⟨M * ((x - 2 * s.e1 + s.e2) / M) - (x - 2 * s.e1 + s.e2), s.e1⟩)

private theorem mul_runOutput (M : ℕ) (x : ℕ → ℤ) (s : State) (n : ℕ) :
    (M : ℤ) * runOutput (step M) x s n = x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2 + (runState (step M) x s (n + 1)).e1 := by
  simp only [runOutput, runState_succ, step]
  ring

/-- **Noise transfer of the second-order error-feedback modulator.** From the zero state and for
every input sequence, `M Y = X + (1 − z⁻¹)² E` as formal power series over `ℤ`, where `E` has
the errors of the cycles. -/
theorem noise_transfer (M : ℕ) (x : ℕ → ℤ) :
    mk (fun n => (M : ℤ) * runOutput (step M) x ⟨0, 0⟩ n) =
      mk x + (1 - X) ^ 2 * mk (fun n => (runState (step M) x ⟨0, 0⟩ (n + 1)).e1) := by
  ext n
  rw [pow_two, mul_assoc, coeff_mk, map_add, coeff_mk, mul_runOutput]
  rcases n with _ | _ | n
  · simp [coeff_zero_one_sub_X_mul]
  · simp only [coeff_succ_one_sub_X_mul, coeff_zero_one_sub_X_mul, coeff_mk]
    simp only [runState_succ, runState_zero, step]
    ring
  · simp only [coeff_succ_one_sub_X_mul, coeff_mk]
    simp only [runState_succ (n := n + 1), runState_succ (n := n)]
    simp only [step]
    ring

/-- The errors stay in `(−M, 0]`, whatever the input. -/
private theorem runState_mem {M : ℕ} (hM : 0 < M) (x : ℕ → ℤ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (n : ℕ) :
    (-(M : ℤ) < (runState (step M) x s n).e1 ∧ (runState (step M) x s n).e1 ≤ 0) ∧
      (-(M : ℤ) < (runState (step M) x s n).e2 ∧ (runState (step M) x s n).e2 ≤ 0) := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  induction n with
  | zero => exact ⟨hs1, hs2⟩
  | succ n ih =>
    refine ⟨?_, ih.1⟩
    simp only [runState_succ, step]
    have h1 := Int.emod_nonneg (x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2) hM'.ne'
    have h2 := Int.emod_lt_of_pos (x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2) hM'
    have h3 := Int.mul_ediv_add_emod (x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2) M
    constructor <;> linarith

/-- **Output range of the second-order error-feedback modulator.** For `0 < M`, inputs in
`[0, M]` and initial errors in `(−M, 0]`, every output lies in `[−1, 2]`, the range of the
second-order MASH modulator. -/
theorem output_mem_Icc {M : ℕ} (hM : 0 < M) {x : ℕ → ℤ} (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M)
    {s : State} (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (n : ℕ) :
    runOutput (step M) x s n ∈ Set.Icc (-1 : ℤ) 2 := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := runState_mem hM x hs1 hs2 n
  simp only [runOutput, step, Set.mem_Icc]
  constructor
  · rw [Int.le_ediv_iff_mul_le hM']
    linarith [(hx n).1]
  · have : (x n - 2 * (runState (step M) x s n).e1 + (runState (step M) x s n).e2) / M < 3 := by
      rw [Int.ediv_lt_iff_lt_mul hM']
      linarith [(hx n).2]
    omega


/-! ### Period of the second-order error-feedback modulator -/

/-- The closed form modulo `M`: with `a = −e(n−1)` and `d = e(n−2) − e(n−1)`, the state evolves
like the two accumulators of a second-order MASH, `d ↦ d + F` and `a ↦ a + d + F`. -/
private theorem cast_runState {M : ℕ} (F : ℕ) (s : State) (t : ℕ) :
    ((-(runState (step M) (fun _ => (F : ℤ)) s t).e1 : ℤ) : ZMod M) =
        ((-s.e1 : ℤ) : ZMod M) + t * ((s.e2 - s.e1 : ℤ) : ZMod M) + ((t + 1).choose 2 * F : ℕ) ∧
      (((runState (step M) (fun _ => (F : ℤ)) s t).e2 -
          (runState (step M) (fun _ => (F : ℤ)) s t).e1 : ℤ) : ZMod M) =
        ((s.e2 - s.e1 : ℤ) : ZMod M) + (t * F : ℕ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hM0 : ((M : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
    have hc : (t + 1 + 1).choose 2 = (t + 1).choose 2 + (t + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    simp only [runState_succ, step]
    constructor
    · push_cast [hM0] at ih1 ih2 ⊢
      rw [hc]
      push_cast
      linear_combination ih1 + ih2
    · push_cast [hM0] at ih1 ih2 ⊢
      linear_combination ih2

/-- Two errors in `(−M, 0]` that agree modulo `M` are equal. -/
private theorem eq_of_cast_eq {M : ℕ} {a b : ℤ} (ha : -(M : ℤ) < a ∧ a ≤ 0)
    (hb : -(M : ℤ) < b ∧ b ≤ 0) (h : ((-a : ℤ) : ZMod M) = ((-b : ℤ) : ZMod M)) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- From a state with errors in `(−M, 0]`, the state is back after `t` cycles iff
`t F ≡ 0` and `t d₀ + C(t + 1, 2) F ≡ 0` modulo `M`, where `d₀ = e₂ − e₁`. -/
private theorem runState_eq_iff {M : ℕ} (hM : 0 < M) (F : ℕ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (t : ℕ) :
    runState (step M) (fun _ => (F : ℤ)) s t = s ↔
      ((t * F : ℕ) : ZMod M) = 0 ∧
        (t : ZMod M) * ((s.e2 - s.e1 : ℤ) : ZMod M) + ((t + 1).choose 2 * F : ℕ) = 0 := by
  obtain ⟨c1, c2⟩ := cast_runState (M := M) F s t
  obtain ⟨m1, m2⟩ := runState_mem hM (fun _ => (F : ℤ)) hs1 hs2 t
  constructor
  · intro h
    rw [h] at c1 c2
    constructor
    · linear_combination -c2
    · linear_combination -c1
  · rintro ⟨h1, h2⟩
    have e1 : (runState (step M) (fun _ => (F : ℤ)) s t).e1 = s.e1 :=
      eq_of_cast_eq m1 hs1 (by rw [c1]; linear_combination h2)
    have e2 : (runState (step M) (fun _ => (F : ℤ)) s t).e2 = s.e2 := by
      have : (((runState (step M) (fun _ => (F : ℤ)) s t).e2 : ℤ) : ZMod M) = (s.e2 : ZMod M) := by
        have := c2; rw [e1] at this; push_cast at this h1 ⊢; linear_combination this + h1
      apply eq_of_cast_eq m2 hs2
      push_cast; rw [this]
    cases h : runState (step M) (fun _ => (F : ℤ)) s t
    rw [h] at e1 e2
    cases s
    simp_all

/-- **Period of the second-order error-feedback modulator.** For `0 < M` and a constant input
`F`, the zero state of `EFM2` has minimal period `MASH.period 2 (M / gcd F M)`, the period of the
second-order MASH: `M'` for odd `M'` and `2 M'` for even `M'`, with `M' = M / gcd F M`. -/
theorem minimalPeriod_zero {M : ℕ} (hM : 0 < M) (F : ℕ) :
    Function.minimalPeriod (fun s => (step M (F : ℤ) s).2) ⟨0, 0⟩ =
      MASH.period 2 (M / Nat.gcd F M) := by
  have hM' : 0 < M / Nat.gcd F M :=
    Nat.div_pos (Nat.gcd_le_right _ hM) (Nat.gcd_pos_of_pos_right _ hM)
  have hper : ∀ t, Function.IsPeriodicPt (fun s => (step M (F : ℤ) s).2) t ⟨0, 0⟩ ↔
      MASH.period 2 (M / Nat.gcd F M) ∣ t := by
    intro t
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const,
      runState_eq_iff hM F (by simp [hM]) (by simp [hM]) t, ← MASH.dvd_choose_iff hM' (by norm_num)]
    simp only [sub_self, Int.cast_zero, mul_zero, zero_add, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rw [← MASH.dvd_mul_iff_div_gcd hM]
      interval_cases i
      · simpa [mul_comm] using h1
      · simpa [mul_comm] using h2
    · intro h
      have h0 := (MASH.dvd_mul_iff_div_gcd hM F _).2 (h 0 (by norm_num))
      have h1 := (MASH.dvd_mul_iff_div_gcd hM F _).2 (h 1 (by norm_num))
      exact ⟨by simpa [mul_comm] using h0, by simpa [mul_comm] using h1⟩
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((hper _).2 dvd_rfl)
  · exact (hper _).1 (Function.isPeriodicPt_minimalPeriod _ _)

/-- **From any state, the period divides `MASH.period 2 M`.** For `0 < M`, a constant input `F`
and initial errors in `(−M, 0]`, the state of `EFM2` is periodic from the start, with minimal
period dividing `MASH.period 2 M` (`M` for odd `M`, `2 M` for even `M`). -/
theorem minimalPeriod_dvd {M : ℕ} (hM : 0 < M) (F : ℕ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) :
    Function.minimalPeriod (fun s => (step M (F : ℤ) s).2) s ∣ MASH.period 2 M := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const, runState_eq_iff hM F hs1 hs2]
  have h := (MASH.dvd_choose_iff hM (by norm_num : 1 ≤ 2) (MASH.period 2 M)).2 dvd_rfl
  have h0 : M ∣ MASH.period 2 M := by simpa using h 0 (by norm_num)
  have h1 : M ∣ (MASH.period 2 M + 1).choose 2 := by simpa using h 1 (by norm_num)
  have z0 : (MASH.period 2 M : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h0
  have z1 : ((MASH.period 2 M + 1).choose 2 : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h1
  push_cast
  rw [z0, z1]
  simp

end EFM2

end Cslib.Electrical.DeltaSigma
