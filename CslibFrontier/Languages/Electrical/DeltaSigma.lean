/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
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
* `MASH.minimalPeriod_reset`: for `1 ≤ k ≤ 4`, a constant input `F` and `0 < M`, the minimal
  period of the reset state under the next-state map is `MASH.period k (M / gcd F M)`, where
  `MASH.period k M = M · gcd(lcm(1, …, k), M^k)`. For a fraction in lowest terms this is `M`,
  `2M` for even `M` at order 2, and so on: Banerjee's Table 21.7 (p. 179) and the argument of
  Eqs. 21.6–21.14 (pp. 179–181), with the exact gcd conditions. `MASH.period_eq` spells the
  formula out, and `MASH.output_add_period` gives the periodicity of the output.
* `EFM1.runOutput_eq`: the first-order error-feedback modulator is the first-order MASH.
* `EFM2.noise_transfer` and `EFM2.output_mem_Icc`: `M · Y = X + (1 − z⁻¹)² · E`, and the output
  stays in `[−1, 2]`, the range of the second-order MASH.

Only the offsets of the fractional spurs follow from these results: a sequence of period `P`
has spectral lines at multiples of `f_PFD / P` only. Their amplitudes, dithering and the
period for larger orders (the formula `MASH.period` is conjectured for every order) are
outside this module; #10441 tracks them.

## References

* D. Banerjee, *PLL Performance, Simulation, and Design*, 5th ed., Texas Instruments SNAA106C,
  May 2017: Ch. 10, pp. 74–76 (Fig. 10.4, Eqs. 10.3–10.4, Tables 10.2–10.4); Ch. 21,
  pp. 170–182 (Table 21.2, Fig. 21.5, Eqs. 21.1–21.14, Table 21.7, Appendix B).
* B. Miller, R. J. Conley, "A multiple modulator fractional divider", *IEEE Trans. Instrum.
  Meas.* 40(3), 1991, pp. 578–583: the cascaded fractional divider (Fig. 8 and Eq. 5, p. 580)
  and its implementation with accumulators (Fig. 10, p. 581).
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
modulus `M`: `M · gcd(lcm(1, …, k), M^k)`, that is, `M` times the part of `lcm(1, …, k)` made of
the primes dividing `M`. `MASH.minimalPeriod_reset` proves that it is the period for orders 1 to
4, and `MASH.period_eq` spells it out there. -/
@[expose] def period (k M : ℕ) : ℕ := M * Nat.gcd ((List.range' 1 k).foldr Nat.lcm 1) (M ^ k)

/-- `u · (M u + 1) ⋯ (M u + i)`. -/
private def tail (M u : ℕ) : ℕ → ℕ
  | 0 => u
  | i + 1 => tail M u i * (M * u + i + 1)

private theorem ascFactorial_mul_eq (M u i : ℕ) :
    (M * u).ascFactorial (i + 1) = M * tail M u i := by
  induction i with
  | zero => simp [tail, Nat.ascFactorial_succ]
  | succ i ih => rw [Nat.ascFactorial_succ, ih, tail]; ring

private theorem tail_modEq (M u i m : ℕ) : tail M u i ≡ tail (M % m) (u % m) i [MOD m] := by
  induction i with
  | zero => exact (Nat.mod_modEq u m).symm
  | succ i ih =>
    exact ih.mul ((((Nat.mod_modEq M m).symm.mul (Nat.mod_modEq u m).symm).add_right i).add_right 1)

/-- The finite core of the period theorem: the divisibility conditions depend on `M` and `t / M`
only modulo `24`. -/
private theorem period_key : ∀ k ∈ [1, 2, 3, 4], ∀ a < 24, ∀ b < 24,
    ((∀ i < k, (i + 1).factorial ∣ tail a b i % 24) ↔
      Nat.gcd ((List.range' 1 k).foldr Nat.lcm 1) (a ^ k) ∣ b) := by
  decide +kernel

private theorem gcd_pow_mod {L : ℕ} (k M m : ℕ) (hL : L ∣ m) :
    Nat.gcd L (M ^ k) = Nat.gcd L ((M % m) ^ k) := by
  rw [Nat.gcd_rec L, Nat.gcd_rec L ((M % m) ^ k), Nat.pow_mod, Nat.pow_mod (M % m),
    Nat.mod_mod_of_dvd _ hL]

/-- The state returns to zero exactly at the multiples of `MASH.period k M`: for `1 ≤ k ≤ 4` and
`0 < M`, the binomials `C(t + i, i + 1)` for `i < k` are all divisible by `M` iff
`MASH.period k M ∣ t` (Banerjee, Eqs. 21.6–21.14, pp. 179–181). -/
private theorem dvd_choose_iff {M k : ℕ} (hM : 0 < M) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (t : ℕ) :
    (∀ i < k, M ∣ (t + i).choose (i + 1)) ↔ period k M ∣ t := by
  have hchoose : ∀ i, M ∣ (t + i).choose (i + 1) ↔
      M * (i + 1).factorial ∣ t.ascFactorial (i + 1) := by
    intro i
    rw [Nat.ascFactorial_eq_factorial_mul_choose', show t + (i + 1) - 1 = t + i by omega,
      mul_comm (i + 1).factorial]
    exact (Nat.mul_dvd_mul_iff_right (Nat.factorial_pos _)).symm
  have hL : (List.range' 1 k).foldr Nat.lcm 1 ∣ 24 := by interval_cases k <;> decide
  by_cases hMt : M ∣ t
  · obtain ⟨u, rfl⟩ := hMt
    rw [period, Nat.mul_dvd_mul_iff_left hM]
    have hi : ∀ i < k, M ∣ (M * u + i).choose (i + 1) ↔
        (i + 1).factorial ∣ tail (M % 24) (u % 24) i % 24 := by
      intro i hi
      have hd : (i + 1).factorial ∣ 24 := by interval_cases k <;> interval_cases i <;> decide
      rw [hchoose, ascFactorial_mul_eq, Nat.mul_dvd_mul_iff_left hM, ← Nat.dvd_mod_iff hd,
        tail_modEq M u i 24]
    have hk : k ∈ [1, 2, 3, 4] := by interval_cases k <;> simp
    rw [forall₂_congr hi, period_key k hk (M % 24) (Nat.mod_lt _ (by norm_num)) (u % 24)
      (Nat.mod_lt _ (by norm_num)), ← gcd_pow_mod k M 24 hL]
    exact Nat.dvd_mod_iff ((Nat.gcd_dvd_left _ _).trans hL)
  · constructor
    · intro h
      exact absurd (by simpa using h 0 (by omega)) hMt
    · intro h
      exact absurd ((Dvd.intro _ rfl).trans h) hMt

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

/-- **Period of the MASH 1-1-…-1 modulator.** For orders `1 ≤ k ≤ 4`, `0 < M` and a constant
input `F`, the reset state is periodic under the next-state map with minimal period
`MASH.period k (M / gcd F M)`: the whole state, accumulators and registers, returns to the reset
state first after that many cycles (Banerjee, Table 21.7, p. 179, and Eqs. 21.6–21.14,
pp. 179–181, with the exact gcd conditions; for `gcd F M = 1` the period is `MASH.period k M`).
-/
theorem minimalPeriod_reset {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    Function.minimalPeriod (fun s => (step M F s).2) (reset k) =
      period k (M / Nat.gcd F M) := by
  have hM' : 0 < M / Nat.gcd F M :=
    Nat.div_pos (Nat.gcd_le_right _ hM) (Nat.gcd_pos_of_pos_right _ hM)
  have hper : ∀ t, Function.IsPeriodicPt (fun s => (step M F s).2) t (reset k) ↔
      period k (M / Nat.gcd F M) ∣ t := by
    intro t
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const,
      ← dvd_choose_iff hM' hk1 hk4]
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
theorem output_add_period {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (n : ℕ) :
    runOutput (step M) (fun _ => F) (reset k) (n + period k (M / Nat.gcd F M)) =
      runOutput (step M) (fun _ => F) (reset k) n := by
  simp only [runOutput, runState_const]
  rw [← minimalPeriod_reset hM F hk1 hk4, Function.iterate_add_minimalPeriod_eq]

/-- `MASH.period` for orders 1 to 4, as in Banerjee's Table 21.7 (p. 179) and the issue:
`P₁ = M`, `P₂ = 2M` for even `M`, `P₃ = M · (2 if 2 ∣ M) · (3 if 3 ∣ M)` and
`P₄ = M · (4 if 2 ∣ M) · (3 if 3 ∣ M)`. The extra factor `P / M` is the denominator of
Banerjee's sub-fractional spurs (Table 21.2, p. 171). -/
theorem period_eq {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (M : ℕ) :
    period k M = M * (if 2 ∣ M then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
      (if 3 ∣ M ∧ 3 ≤ k then 3 else 1) := by
  have hL : (List.range' 1 k).foldr Nat.lcm 1 ∣ 12 := by interval_cases k <;> decide
  have key : ∀ k ∈ [1, 2, 3, 4], ∀ a < 12,
      Nat.gcd ((List.range' 1 k).foldr Nat.lcm 1) (a ^ k) =
        (if 2 ∣ a then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
          (if 3 ∣ a ∧ 3 ≤ k then 3 else 1) := by decide +kernel
  have hk : k ∈ [1, 2, 3, 4] := by interval_cases k <;> simp
  rw [period, mul_assoc, gcd_pow_mod k M 12 hL, key k hk (M % 12) (Nat.mod_lt _ (by norm_num))]
  simp only [Nat.dvd_mod_iff (by norm_num : 2 ∣ 12), Nat.dvd_mod_iff (by norm_num : 3 ∣ 12)]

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

/-- **Output range of the second-order error-feedback modulator.** For `0 < M`, inputs in
`[0, M]` and initial errors in `(−M, 0]`, every output lies in `[−1, 2]`, the range of the
second-order MASH modulator. -/
theorem output_mem_Icc {M : ℕ} (hM : 0 < M) {x : ℕ → ℤ} (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M)
    {s : State} (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (n : ℕ) :
    runOutput (step M) x s n ∈ Set.Icc (-1 : ℤ) 2 := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hinv : ∀ n, (-(M : ℤ) < (runState (step M) x s n).e1 ∧ (runState (step M) x s n).e1 ≤ 0) ∧
      (-(M : ℤ) < (runState (step M) x s n).e2 ∧ (runState (step M) x s n).e2 ≤ 0) := by
    intro n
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
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hinv n
  simp only [runOutput, step, Set.mem_Icc]
  constructor
  · rw [Int.le_ediv_iff_mul_le hM']
    linarith [(hx n).1]
  · have : (x n - 2 * (runState (step M) x s n).e1 + (runState (step M) x s n).e2) / M < 3 := by
      rw [Int.ediv_lt_iff_lt_mul hM']
      linarith [(hx n).2]
    omega

end EFM2

end Cslib.Electrical.DeltaSigma
