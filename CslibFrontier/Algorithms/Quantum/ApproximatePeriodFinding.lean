/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.PeriodFinding
public import CslibFrontier.Algorithms.Quantum.PeriodRecovery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import CslibFrontier.Foundations.Quantum.Bipartite
import CslibFrontier.Foundations.NumberTheory.TotientPrimeFactors

/-!
# Approximate quantum period finding

The quantum core of Shor's algorithm when the period `r` need not divide the size `N` of the
Fourier register ([Shor][Shor1997], §5; [de Wolf][deWolf2019], §5.3, "General case").

**Setting.** `f : ZMod N → S` has period `r` on values: `f x = f x'` exactly when
`x.val ≡ x'.val [MOD r]`. This is the promise met by `a ↦ x ^ a mod M` on `ZMod N` for the order
`r` of `x`, with no divisibility between `r` and `N`. The circuit and the measured distribution
`Cslib.Quantum.periodFindingOutcome f` are those of `Cslib.Quantum.periodState`.

**The analysis.** The amplitude of `|y, f x₀⟩` is `N⁻¹ ∑_{b < B} ω^{(x₁ + b r) y}` over the
arithmetic progression `x₁ + b r < N` of the period class of `x₀`. If `|r y - c N| ≤ r / 2`, this
is a geometric sum of `B ≈ N / r` roots of unity whose total phase is at most `3π / 2`, so its
modulus is at least `2B / (3π)` and the amplitude at least `1 / (3π r)`
(`Cslib.Quantum.norm_periodState_apply_ge`). Summing over the `r` values of `f`, such `y` is
measured with probability at least `1 / (9 π² r)` (`Cslib.Quantum.le_periodFindingOutcome`). Each
of the `φ(r)` fractions `c / r` with `c < r` coprime to `r` has a nearest `y`, so with probability
at least `φ(r) / (9 π² r)` the outcome lies within `1 / (2N)` of a reduced fraction with
denominator `r` (`Cslib.Quantum.le_periodFindingOutcome_close`). When `r ^ 2 < N`, continued
fractions then recover `r` (`Cslib.Quantum.le_periodFindingOutcome_convergent`), and
`φ(r) / r ≥ 1 / (4 ln ln r)` for `r ≥ 25` gives Shor's `Ω(1 / log log r)` success probability
(`Cslib.Quantum.le_periodFindingOutcome_convergent_log_log`).

**Scope.** Shor bounds the probability of each good state `|y, f x₀⟩` by `1 / (3 r²)` for
sufficiently large inputs, and the success probability by `φ(r) / (3r)`; here the bounds are
`1 / (9 π² r²)` and `φ(r) / (9 π² r)`, valid whenever `2r ≤ N`. Shor's `δ / log log r` cites
Hardy and Wright's Theorem 328; here `δ = 1 / (36 π²)` comes from the explicit bound
`Cslib.ForMathlib.NumberTheory.inv_four_log_log_le_totient_div`.

As in `Cslib.Quantum.HasExactPeriod.measure_period_circuit`, the Fourier transform and the oracle
are unitary matrices, not gate-level circuits: no gate counts, uniformity or approximation costs
are claimed, and nothing here proves that factoring is in `BQP`.

## Main results

* `Cslib.Quantum.norm_periodState_apply_ge`: the amplitude bound `1 / (3π r)`.
* `Cslib.Quantum.le_periodFindingOutcome_close`: probability `φ(r) / (9 π² r)` of an outcome within
  `1 / (2N)` of a reduced `c / r`.
* `Cslib.Quantum.le_periodFindingOutcome_convergent`: with `r ^ 2 < N`, probability
  `φ(r) / (9 π² r)` that `r` is a convergent denominator of `y / N`.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5 (arXiv quant-ph/9508027v2)
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019], §5.3
-/

public section

namespace Cslib.Quantum

open Complex Real Finset ZMod Cslib.NumberTheory.ContinuedFractionsAndNegPell

variable {N : ℕ} [NeZero N] {S : Type*}

/-- Jordan-type bound `sin x ≥ 2x / (3π)` on `[0, 3π/4]`. -/
private theorem two_div_three_pi_mul_le_sin {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3 * π / 4) :
    2 / (3 * π) * x ≤ Real.sin x := by
  rcases le_total x (π / 2) with h | h
  · have := Real.mul_le_sin hx h
    have hc : 2 / (3 * π) ≤ 2 / π :=
      div_le_div_of_nonneg_left (by norm_num) Real.pi_pos (by linarith [Real.pi_pos])
    nlinarith [mul_le_mul_of_nonneg_right hc hx]
  · have h1 := Real.mul_le_sin (x := π - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h1
    have hpi := Real.pi_pos
    have : 2 / (3 * π) * x ≤ 2 / π * (π - x) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpi]
      nlinarith
    linarith

/-- A geometric sum of `B` unit roots whose total phase `2π B |t|` is at most `3π/2` has modulus
at least `2B/(3π)`. -/
private theorem le_norm_sum_exp (B : ℕ) (t : ℝ) (ht : B * |t| ≤ 3 / 4) :
    2 / (3 * π) * B ≤ ‖∑ b ∈ range B, Complex.exp (2 * π * I * t) ^ b‖ := by
  have hpi := Real.pi_pos
  set z := Complex.exp (2 * π * I * t) with hz
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  by_cases ht0 : t = 0
  · subst ht0
    simp only [hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_pow, sum_const, card_range,
      nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have : 2 / (3 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    nlinarith [(Nat.cast_nonneg B : (0:ℝ) ≤ B)]
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  have htlt : |t| < 1 := by
    have : |t| ≤ 3/4 := by
      calc |t| = 1 * |t| := by ring
        _ ≤ B * |t| := by gcongr; exact_mod_cast hB
        _ ≤ 3/4 := ht
    linarith
  have hexp : ∀ s : ℝ, Complex.exp (2 * π * I * s) = Complex.exp (I * ((2 * π * s : ℝ))) := by
    intro s; congr 1; push_cast; ring
  have hz1 : z ≠ 1 := by
    intro h1
    rw [hz, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have : t = n := by
      have := congrArg (fun w => w / (2 * π * I)) hn
      field_simp at this
      exact_mod_cast this
    have hn0 : n ≠ 0 := by rintro rfl; exact ht0 (by simpa using this)
    have : (1:ℝ) ≤ |t| := by rw [this]; exact_mod_cast Int.one_le_abs hn0
    linarith
  have hzB : z ^ B = Complex.exp (I * ((2 * π * (B * t) : ℝ))) := by
    rw [hz, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hz' : z = Complex.exp (I * ((2 * π * t : ℝ))) := by rw [hz]; congr 1; push_cast; ring
  rw [geom_sum_eq hz1, norm_div, hzB, hz', Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have hden_pos : 0 < |Real.sin (2 * π * t / 2)| := by
    rw [abs_pos]
    have : 2 * π * t / 2 = π * t := by ring
    rw [this]
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have : t = n := by field_simp at hn; linarith
    have hn0 : n ≠ 0 := by rintro rfl; exact ht0 (by simpa using this)
    have : (1:ℝ) ≤ |t| := by rw [this]; exact_mod_cast Int.one_le_abs hn0
    linarith
  have hden_le : |Real.sin (2 * π * t / 2)| ≤ π * |t| := by
    calc |Real.sin (2 * π * t / 2)| ≤ |2 * π * t / 2| := Real.abs_sin_le_abs
      _ = π * |t| := by rw [abs_div, abs_mul, abs_mul]; simp [abs_of_pos hpi]; ring
  have hnum : 2 / (3 * π) * (π * B * |t|) ≤ |Real.sin (2 * π * (B * t) / 2)| := by
    have harg : |2 * π * (B * t) / 2| = π * B * |t| := by
      rw [abs_div, abs_mul, abs_mul, abs_mul]; simp [abs_of_pos hpi]; ring
    have hle : π * B * |t| ≤ 3 * π / 4 := by nlinarith
    have := two_div_three_pi_mul_le_sin (x := π * B * |t|) (by positivity) hle
    rw [← harg] at this ⊢
    rcases le_total 0 (2 * π * (B * t) / 2) with h | h
    · rw [abs_of_nonneg h] at this ⊢; exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h] at this ⊢
      rw [Real.sin_neg] at this; exact this.trans (neg_le_abs _)
  have h2 : (|(2:ℝ)| : ℝ) = 2 := abs_two
  rw [h2, le_div_iff₀ (by positivity)]
  have htpos : 0 < |t| := abs_pos.mpr ht0
  calc 2 / (3 * π) * B * (2 * |Real.sin (2 * π * t / 2)|)
      ≤ 2 / (3 * π) * B * (2 * (π * |t|)) := by gcongr
    _ = 2 * (2 / (3 * π) * (π * B * |t|)) := by ring
    _ ≤ 2 * |Real.sin (2 * π * (B * t) / 2)| := by gcongr

variable {N : ℕ} [NeZero N] {S : Type*}

private theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ v ∈ range N, F v := by
  refine sum_nbij' (fun x => x.val) (fun v => (v : ZMod N)) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
    (fun v hv => ZMod.val_natCast_of_lt (mem_range.mp hv))
    (fun x _ => by rw [ZMod.natCast_zmod_val])

omit [NeZero N] in
/-- The numbers below `N` congruent to `x₁ < r` modulo `r` are `x₁ + b r` for `b < B`. -/
private theorem sum_range_modEq {M : Type*} [AddCommMonoid M] {r x₁ : ℕ} (hr : 0 < r) (hx₁ : x₁ < r)
    (hx₁N : x₁ < N) (g : ℕ → M) :
    ∑ v ∈ range N, (if v ≡ x₁ [MOD r] then g v else 0) =
      ∑ b ∈ range ((N - x₁ + r - 1) / r), g (x₁ + b * r) := by
  have hiff : ∀ b, x₁ + b * r < N ↔ b < (N - x₁ + r - 1) / r := fun b => by
    rw [← Nat.add_one_le_iff (n := b), Nat.le_div_iff_mul_le hr, add_mul, one_mul]; omega
  rw [← sum_filter]
  refine sum_nbij' (fun v => v / r) (fun b => x₁ + b * r) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_range] at hv
    rw [mem_range, ← hiff]
    have : v % r = x₁ := by rw [hv.2, Nat.mod_eq_of_lt hx₁]
    have := Nat.mod_add_div v r
    rw [mul_comm] at this; omega
  · intro b hb
    simp only [mem_filter, mem_range]
    refine ⟨(hiff b).mpr (mem_range.mp hb), ?_⟩
    simp [Nat.ModEq, Nat.add_mul_mod_self_right]
  · intro v hv
    simp only [mem_filter, mem_range] at hv
    have : v % r = x₁ := by rw [hv.2, Nat.mod_eq_of_lt hx₁]
    have := Nat.mod_add_div v r
    rw [mul_comm] at this; omega
  · intro b _
    rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hx₁, zero_add]
  · intro v hv
    simp only [mem_filter, mem_range] at hv
    have h1 : v % r = x₁ := by rw [hv.2, Nat.mod_eq_of_lt hx₁]
    have := Nat.mod_add_div v r
    congr 1; rw [mul_comm] at this; omega


theorem norm_periodState_apply_ge [Fintype S] [DecidableEq S] {f : ZMod N → S} {r : ℕ}
    (hr : 0 < r) (h2r : 2 * r ≤ N) (hf : ∀ x x', f x = f x' ↔ x.val ≡ x'.val [MOD r])
    (x₀ y : ZMod N) {c : ℤ} (hc : 2 * |(r : ℤ) * y.val - c * N| ≤ r) :
    (3 * π * r)⁻¹ ≤ ‖(periodState f).ofLp (y, f x₀)‖ := by
  set x₁ := x₀.val % r with hx₁def
  have hx₁ : x₁ < r := Nat.mod_lt _ hr
  have hx₁N : x₁ < N := by omega
  set B := (N - x₁ + r - 1) / r with hB
  set δ : ℤ := (r : ℤ) * y.val - c * N with hδ
  have hBr_le : B * r ≤ N - x₁ + r - 1 := Nat.div_mul_le_self _ _
  have hBr_ge : N - x₁ ≤ B * r := by
    have := Nat.lt_mul_div_succ (N - x₁ + r - 1) hr
    rw [← hB] at this
    have : N - x₁ + r - 1 < B * r + r := by rw [mul_comm]; nlinarith [this]
    omega
  -- the period class of `x₀` is `x₁ + b r`, `b < B`
  have hsum : (∑ x : ZMod N, if f x = f x₀ then stdAddChar (x * y) else 0) =
      stdAddChar ((x₁ : ZMod N) * y) * ∑ b ∈ range B, (stdAddChar ((δ : ℤ) : ZMod N)) ^ b := by
    rw [sum_zmod_eq_sum_range]
    have hcond : ∀ v ∈ range N, (f (v : ZMod N) = f x₀ ↔ v ≡ x₁ [MOD r]) := by
      intro v hv
      rw [hf, ZMod.val_natCast_of_lt (mem_range.mp hv)]
      exact ⟨fun h => h.trans (Nat.mod_modEq _ _).symm, fun h => h.trans (Nat.mod_modEq _ _)⟩
    rw [sum_congr rfl fun v hv => by rw [if_congr (hcond v hv) rfl rfl],
      sum_range_modEq hr hx₁ hx₁N, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have hry : (r : ZMod N) * y = ((δ : ℤ) : ZMod N) := by
      rw [hδ]; push_cast; rw [ZMod.natCast_self, mul_zero, sub_zero, ZMod.natCast_zmod_val]
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, ← hry, nsmul_eq_mul]
    congr 1; push_cast; ring
  rw [periodState_apply, hsum, norm_mul, norm_mul, stdAddChar_apply, Circle.norm_coe, one_mul,
    norm_inv, Complex.norm_natCast]
  have hw : stdAddChar ((δ : ℤ) : ZMod N) = Complex.exp (2 * π * I * ((δ / N : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hw]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hδr : 2 * |(δ : ℝ)| ≤ r := by exact_mod_cast hc
  have hBrR : (B : ℝ) * r ≤ N + r := by
    have : B * r ≤ N + r := by omega
    exact_mod_cast this
  have hBrR' : (N : ℝ) ≤ 2 * (B * r) := by
    have : N ≤ 2 * (B * r) := by omega
    exact_mod_cast this
  have h2rR : 2 * (r : ℝ) ≤ N := by exact_mod_cast h2r
  have hBt : (B : ℝ) * |(δ / N : ℝ)| ≤ 3 / 4 := by
    rw [abs_div, abs_of_pos hNpos, mul_div_assoc', div_le_iff₀ hNpos]
    nlinarith [abs_nonneg (δ : ℝ), (Nat.cast_nonneg B : (0:ℝ) ≤ B)]
  have key := le_norm_sum_exp B (δ / N) hBt
  have hpi := Real.pi_pos
  calc (3 * π * r)⁻¹ ≤ (N : ℝ)⁻¹ * (2 / (3 * π) * B) := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        field_simp
        nlinarith
    _ ≤ (N : ℝ)⁻¹ * ‖∑ b ∈ range B, Complex.exp (2 * π * I * ((δ / N : ℝ) : ℂ)) ^ b‖ := by
        gcongr

/-- Each `y` near a multiple of `N / r` is measured with probability at least `1 / (9 π² r)`. -/
theorem le_periodFindingOutcome [Fintype S] [DecidableEq S] {f : ZMod N → S} {r : ℕ}
    (hr : 0 < r) (h2r : 2 * r ≤ N) (hf : ∀ x x', f x = f x' ↔ x.val ≡ x'.val [MOD r])
    (y : ZMod N) {c : ℤ} (hc : 2 * |(r : ℤ) * y.val - c * N| ≤ r) :
    ENNReal.ofReal (9 * π ^ 2 * r)⁻¹ ≤ periodFindingOutcome f y := by
  rw [periodFindingOutcome_apply]
  apply ENNReal.ofReal_le_ofReal
  -- the `r` values `f k`, `k < r`, are distinct
  have hinj : Set.InjOn (fun k : ℕ => f (k : ZMod N)) (range r) := by
    intro k hk k' hk' h
    simp only [coe_range, Set.mem_Iio] at hk hk'
    have := (hf _ _).mp h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  calc (9 * π ^ 2 * r)⁻¹ = ∑ _k ∈ range r, ((3 * π * r)⁻¹) ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp; ring
    _ ≤ ∑ k ∈ range r, ‖(periodState f).ofLp (y, f (k : ZMod N))‖ ^ 2 := by
        refine sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity)
          (norm_periodState_apply_ge hr h2r hf _ y hc) 2
    _ = ∑ s ∈ (range r).image (fun k : ℕ => f (k : ZMod N)), ‖(periodState f).ofLp (y, s)‖ ^ 2 := by
        rw [sum_image hinj]
    _ ≤ ∑ s, ‖(periodState f).ofLp (y, s)‖ ^ 2 :=
        sum_le_univ_sum_of_nonneg fun _ => by positivity

/-- The nearest integer `y_c` to `c N / r`. -/
private def nearest (N r c : ℕ) : ℕ := (2 * c * N + r) / (2 * r)

private theorem nearest_spec {N r c : ℕ} (hr : 0 < r) (h2r : 2 * r ≤ N) (hc : c < r) :
    nearest N r c < N ∧ 2 * |(r : ℤ) * (nearest N r c : ℕ) - (c : ℤ) * N| ≤ r := by
  have h2 : 0 < 2 * r := by omega
  have hlo := Nat.div_mul_le_self (2 * c * N + r) (2 * r)
  have hhi := Nat.lt_mul_div_succ (2 * c * N + r) h2
  set q := nearest N r c
  refine ⟨?_, ?_⟩
  · change (2 * c * N + r) / (2 * r) < N
    rw [Nat.div_lt_iff_lt_mul h2]
    nlinarith
  · have hlo' : (q : ℤ) * (2 * r) ≤ 2 * c * N + r := by exact_mod_cast hlo
    have hhi' : (2 * c * N + r : ℤ) < (2 * r) * (q + 1) := by exact_mod_cast hhi
    rw [show (2 : ℤ) * |(r : ℤ) * q - c * N| = |2 * ((r : ℤ) * q - c * N)| by
      rw [abs_mul, abs_two], abs_le]
    constructor <;> nlinarith

private theorem nearest_lt {N r c c' : ℕ} (hr : 0 < r) (h2r : 2 * r ≤ N) (hcc : c < c') :
    nearest N r c < nearest N r c' := by
  have h2 : 0 < 2 * r := by omega
  unfold nearest
  calc (2 * c * N + r) / (2 * r) < (2 * c * N + r) / (2 * r) + 1 := Nat.lt_succ_self _
    _ = (2 * c * N + r + 2 * r) / (2 * r) := (Nat.add_div_right _ h2).symm
    _ ≤ (2 * c' * N + r) / (2 * r) := Nat.div_le_div_right (by nlinarith)

/-- **Approximate period finding**: with probability at least `φ(r) / (9 π² r)`, the measured `y`
satisfies `|r y - c N| ≤ r / 2` for some `c` coprime to `r`. -/
theorem le_periodFindingOutcome_close [Fintype S] [DecidableEq S] {f : ZMod N → S} {r : ℕ}
    (hr : 0 < r) (h2r : 2 * r ≤ N) (hf : ∀ x x', f x = f x' ↔ x.val ≡ x'.val [MOD r]) :
    ENNReal.ofReal (Nat.totient r / (9 * π ^ 2 * r)) ≤ (periodFindingOutcome f).toOuterMeasure
      {y | ∃ c : ℕ, Nat.Coprime c r ∧ 2 * |(r : ℤ) * y.val - (c : ℤ) * N| ≤ r} := by
  classical
  set C := (range r).filter (Nat.Coprime r)
  set T : Finset (ZMod N) := C.image fun c => ((nearest N r c : ℕ) : ZMod N)
  have hval : ∀ c ∈ C, ((nearest N r c : ℕ) : ZMod N).val = nearest N r c := fun c hc =>
    ZMod.val_natCast_of_lt (nearest_spec hr h2r (mem_range.mp (mem_filter.mp hc).1)).1
  have hinj : Set.InjOn (fun c => ((nearest N r c : ℕ) : ZMod N)) C := by
    intro c hc c' hc' h
    have h' : nearest N r c = nearest N r c' := by
      have := congrArg ZMod.val h; simp only at this; rwa [hval c hc, hval c' hc'] at this
    rcases lt_trichotomy c c' with hlt | heq | hgt
    · exact absurd h' (nearest_lt hr h2r hlt).ne
    · exact heq
    · exact absurd h' (nearest_lt hr h2r hgt).ne'
  have hT : (T : Set (ZMod N)) ⊆
      {y | ∃ c : ℕ, Nat.Coprime c r ∧ 2 * |(r : ℤ) * y.val - (c : ℤ) * N| ≤ r} := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
    refine ⟨c, (mem_filter.mp hc).2.symm, ?_⟩
    rw [hval c hc]
    exact (nearest_spec hr h2r (mem_range.mp (mem_filter.mp hc).1)).2
  refine le_trans ?_ (MeasureTheory.measure_mono (μ := (periodFindingOutcome f).toOuterMeasure) hT)
  rw [PMF.toOuterMeasure_apply_finset, sum_image hinj]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  calc ENNReal.ofReal (Nat.totient r / (9 * π ^ 2 * r))
      = ∑ _c ∈ C, ENNReal.ofReal (9 * π ^ 2 * r)⁻¹ := by
        rw [sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
    _ ≤ ∑ c ∈ C, periodFindingOutcome f ((nearest N r c : ℕ) : ZMod N) := by
        gcongr with c hc
        refine le_periodFindingOutcome hr h2r hf _ (c := c) ?_
        rw [hval c hc]
        exact (nearest_spec hr h2r (mem_range.mp (mem_filter.mp hc).1)).2


/-- **Approximate period finding with continued-fraction recovery**: if `r ^ 2 < N`, then with
probability at least `φ(r) / (9 π² r)` the period `r` is the denominator of a convergent of the
measured `y / N` ([Shor][Shor1997], §5). -/
theorem le_periodFindingOutcome_convergent [Fintype S] [DecidableEq S] {f : ZMod N → S} {r : ℕ}
    (hr : 0 < r) (hrN : r ^ 2 < N) (hf : ∀ x x', f x = f x' ↔ x.val ≡ x'.val [MOD r]) :
    ENNReal.ofReal (Nat.totient r / (9 * π ^ 2 * r)) ≤ (periodFindingOutcome f).toOuterMeasure
      {y | ∃ k ≤ (ratCF (((y.val : ℤ) : ℚ) / N)).2.length,
        cfConvDen (ratCF (((y.val : ℤ) : ℚ) / N)).1 (ratCF (((y.val : ℤ) : ℚ) / N)).2 k = r} := by
  have h2r : 2 * r ≤ N := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r; omega
    · nlinarith
  refine (le_periodFindingOutcome_close hr h2r hf).trans (MeasureTheory.measure_mono ?_)
  rintro y ⟨c, hcop, hc⟩
  have hNpos : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr
  have hcQ : 2 * |(r : ℚ) * ((y.val : ℤ) : ℚ) - c * N| ≤ r := by exact_mod_cast hc
  have hclose : |((y.val : ℤ) : ℚ) / N - (c : ℚ) / r| ≤ (2 * (N : ℚ))⁻¹ := by
    have heq : ((y.val : ℤ) : ℚ) / N - (c : ℚ) / r =
        ((r : ℚ) * ((y.val : ℤ) : ℚ) - c * N) / (r * N) := by
      field_simp
    have hmul : (2 * (N : ℚ))⁻¹ * (r * N) = r / 2 := by field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < r * N), div_le_iff₀ (by positivity),
      hmul]
    linarith
  obtain ⟨k, hk, -, hden⟩ := exists_convergent_eq_of_abs_sub_le hr hcop hrN hclose
  exact ⟨k, hk, hden⟩

/-- **Approximate period finding** with Shor's `Ω(1 / log log r)` success probability
([Shor][Shor1997], §5): for `r ≥ 25` the continued-fraction recovery of
`Cslib.Quantum.le_periodFindingOutcome_convergent` succeeds with probability at least
`1 / (36 π² ln ln r)`, by `φ(r) / r ≥ 1 / (4 ln ln r)`. -/
theorem le_periodFindingOutcome_convergent_log_log [Fintype S] [DecidableEq S]
    {f : ZMod N → S} {r : ℕ} (hr : 25 ≤ r) (hrN : r ^ 2 < N)
    (hf : ∀ x x', f x = f x' ↔ x.val ≡ x'.val [MOD r]) :
    ENNReal.ofReal (36 * π ^ 2 * Real.log (Real.log r))⁻¹ ≤
      (periodFindingOutcome f).toOuterMeasure
        {y | ∃ k ≤ (ratCF (((y.val : ℤ) : ℚ) / N)).2.length,
          cfConvDen (ratCF (((y.val : ℤ) : ℚ) / N)).1 (ratCF (((y.val : ℤ) : ℚ) / N)).2 k = r} := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_periodFindingOutcome_convergent (by omega) hrN hf)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpi : (0 : ℝ) < 9 * π ^ 2 := by positivity
  have htot := Cslib.ForMathlib.NumberTheory.inv_four_log_log_le_totient_div hr
  rcases le_or_gt (Real.log (Real.log r)) 0 with hL | hL
  · exact (inv_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL)).trans
      (by positivity)
  calc (36 * π ^ 2 * Real.log (Real.log r))⁻¹ = 1 / (4 * Real.log (Real.log r)) / (9 * π ^ 2) := by
        field_simp; ring
    _ ≤ (Nat.totient r : ℝ) / r / (9 * π ^ 2) := div_le_div_of_nonneg_right htot hpi.le
    _ = Nat.totient r / (9 * π ^ 2 * r) := by rw [div_div, mul_comm (r : ℝ)]

end Cslib.Quantum
