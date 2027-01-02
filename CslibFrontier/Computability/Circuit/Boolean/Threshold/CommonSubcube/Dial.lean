/-
Copyright (c) 2026 Anthropic, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Turning
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The dial (Lemma 3.2)

Stand at distance `b` from the origin of a line and point at `t`: the pointer is the complex
number `t + b √-1`. The *dial* of power `u` has the `u + 1` hands `z ^ a * conj z ^ (u - a)`,
which move up to `u` times as fast as the pointer; scaled by `1 / √(u + 1)`, they form a vector of
`ℂ ^ (u + 1)` whose squared length is `(t² + b²) ^ u` (`CommonSubcube.norm_dial_sq`). As a
function of `t`, each hand is a polynomial of degree `u`, so a dial that follows a linear function
on the cube has degree at most `u` (`CommonSubcube.inner_dial_mem_lowDegree`). Near the origin,
every step of length at least `20 b / u` turns the dial through an angle with `sin² ≥ 3 / 4`
(`CommonSubcube.dial_turns`): the hands form a geometric series and nearly cancel.

This is Lemma 3.2 of the note on threshold circuits for parity
[AnthropicCryptoNotes2026ParityThreshold], with the same constants.

## Main definitions

* `Cslib.Circuits.Boolean.CommonSubcube.dial`: the dial `H_{b,u}(t)`.

## Main results

* `Cslib.Circuits.Boolean.CommonSubcube.norm_dial_sq`: its squared length.
* `Cslib.Circuits.Boolean.CommonSubcube.inner_dial_mem_lowDegree`: its degree.
* `Cslib.Circuits.Boolean.CommonSubcube.dial_turns`: Lemma 3.2.

## References

* [Anthropic, *How Many Threshold Gates Parity Needs*, Lemma 3.2]
  [AnthropicCryptoNotes2026ParityThreshold]
-/

public section

namespace Cslib.Circuits.Boolean.CommonSubcube

open Finset BitString Real ComplexConjugate InnerProductGeometry RealInnerProductSpace

/-- The pointer `t + b √-1`. -/
private def pointer (b t : ℝ) : ℂ := ⟨t, b⟩

/-- Hand number `a` of a dial of power `u` with pointer `z`. -/
private def hand (u a : ℕ) (z : ℂ) : ℂ := z ^ a * conj z ^ (u - a)

/-- The dial `H_{b,u}(t)` with scale `b` and power `u`: the vector of its `u + 1` hands
`z ^ a * conj z ^ (u - a)` for the pointer `z = t + b √-1`, divided by `√(u + 1)`. -/
noncomputable def dial (b : ℝ) (u : ℕ) (t : ℝ) : EuclideanSpace ℂ (Fin (u + 1)) :=
  WithLp.toLp 2 fun a => (((√(u + 1))⁻¹ : ℝ) : ℂ) * hand u a (pointer b t)

variable {b t t' : ℝ} {u : ℕ}

/-! ### Its degree -/

private theorem conj_pointer : conj (pointer b t) = pointer (-b) t := Complex.ext rfl rfl

section Degree

variable {ι : Type*}

/-- A complex function on the cube has degree at most `d` when its real and imaginary parts do. -/
private def ComplexLowDegree (F : (ι → Bool) → ℂ) (d : ℕ) : Prop :=
  (fun x => (F x).re) ∈ lowDegree ℝ ι d ∧ (fun x => (F x).im) ∈ lowDegree ℝ ι d

private theorem ComplexLowDegree.mul {F G : (ι → Bool) → ℂ} {d e : ℕ}
    (hF : ComplexLowDegree F d) (hG : ComplexLowDegree G e) :
    ComplexLowDegree (fun x => F x * G x) (d + e) := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re]
    exact Submodule.sub_mem _ (mul_mem_lowDegree hF.1 hG.1) (mul_mem_lowDegree hF.2 hG.2)
  · simp only [Complex.mul_im]
    exact Submodule.add_mem _ (mul_mem_lowDegree hF.1 hG.2) (mul_mem_lowDegree hF.2 hG.1)

private theorem ComplexLowDegree.pow {F : (ι → Bool) → ℂ} (hF : ComplexLowDegree F 1) :
    ∀ a, ComplexLowDegree (fun x => F x ^ a) a
  | 0 => by
    refine ⟨?_, ?_⟩ <;> simp only [pow_zero, Complex.one_re, Complex.one_im] <;>
      exact const_mem_lowDegree _ _
  | a + 1 => by simpa only [pow_succ] using (hF.pow a).mul hF

/-- **The degree of the dial**: if `ℓ` has degree at most one, every component of the dial
`x ↦ H_{b,u}(ℓ x)` has degree at most `u`. -/
theorem inner_dial_mem_lowDegree {ℓ : (ι → Bool) → ℝ} (hℓ : ℓ ∈ lowDegree ℝ ι 1) (b : ℝ)
    (u : ℕ) (v : EuclideanSpace ℂ (Fin (u + 1))) :
    (fun x => ⟪v, dial b u (ℓ x)⟫) ∈ lowDegree ℝ ι u := by
  have z (b : ℝ) : ComplexLowDegree (fun x => pointer b (ℓ x)) 1 :=
    ⟨hℓ, const_mem_lowDegree 1 b⟩
  have hands (a : Fin (u + 1)) : ComplexLowDegree (fun x => hand u a (pointer b (ℓ x))) u := by
    have h := ((z b).pow a).mul ((z (-b)).pow (u - a))
    rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)] at h
    have e : (fun x => hand u a (pointer b (ℓ x))) =
        fun x => pointer b (ℓ x) ^ (a : ℕ) * pointer (-b) (ℓ x) ^ (u - a) :=
      funext fun x => by rw [hand, conj_pointer]
    rw [e]
    exact h
  have expand (x : ι → Bool) : ⟪v, dial b u (ℓ x)⟫ = ∑ a : Fin (u + 1),
      ((v a).re * (√(u + 1))⁻¹ * (hand u a (pointer b (ℓ x))).re +
        (v a).im * (√(u + 1))⁻¹ * (hand u a (pointer b (ℓ x))).im) := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun a _ => ?_
    simp only [dial, PiLp.toLp_apply, Complex.inner, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have key (a : Fin (u + 1)) : (fun x => (v a).re * (√(u + 1))⁻¹ * (hand u a (pointer b (ℓ x))).re +
      (v a).im * (√(u + 1))⁻¹ * (hand u a (pointer b (ℓ x))).im) ∈ lowDegree ℝ ι u :=
    Submodule.add_mem _ (Submodule.smul_mem _ ((v a).re * (√(u + 1))⁻¹) (hands a).1)
      (Submodule.smul_mem _ ((v a).im * (√(u + 1))⁻¹) (hands a).2)
  convert sum_mem_lowDegree univ fun a _ => key a using 1
  funext x
  rw [expand, Finset.sum_apply]

end Degree

/-! ### Its length, and how it turns -/

private theorem norm_pointer_sq : ‖pointer b t‖ ^ 2 = t ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, pointer, Complex.normSq_mk, sq, sq]

private theorem inner_dial : ⟪dial b u t, dial b u t'⟫ =
    (∑ a ∈ range (u + 1), hand u a (pointer b t * conj (pointer b t'))).re / (u + 1) := by
  have mul (a : ℕ) (z z' : ℂ) : hand u a (z * conj z') = hand u a z * conj (hand u a z') := by
    simp only [hand, map_mul, map_pow, mul_pow, Complex.conj_conj]
    ring
  have hc : (√(u + 1))⁻¹ * (√(u + 1))⁻¹ = ((u : ℝ) + 1)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt (by positivity)]
  rw [PiLp.inner_apply, Complex.re_sum, sum_div, sum_range]
  refine sum_congr rfl fun a _ => ?_
  simp only [dial, PiLp.toLp_apply, Complex.inner, mul, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [div_eq_mul_inv, ← hc]
  ring

/-- **The length of the dial**: its squared length is `(t² + b²) ^ u`. -/
theorem norm_dial_sq : ‖dial b u t‖ ^ 2 = (t ^ 2 + b ^ 2) ^ u := by
  have each : ∀ a ∈ range (u + 1),
      (hand u a (pointer b t * conj (pointer b t))).re = (t ^ 2 + b ^ 2) ^ u := by
    intro a ha
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pointer_sq, hand, Complex.conj_ofReal,
      ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 ha)), ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [← real_inner_self_eq_norm_sq, inner_dial, Complex.re_sum, sum_congr rfl each, sum_const,
    card_range, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)]

private theorem norm_dial : ‖dial b u t‖ = ‖pointer b t‖ ^ u := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_dial_sq, ← pow_mul, mul_comm,
    pow_mul, norm_pointer_sq]

/-- The hands form a geometric series, so they nearly cancel unless `ω` is close to the real
line. -/
private theorem hands_cancel (u : ℕ) (ω : ℂ) :
    ‖∑ a ∈ range (u + 1), hand u a ω‖ * |ω.im| ≤ ‖ω‖ ^ (u + 1) := by
  have series : (∑ a ∈ range (u + 1), hand u a ω) * (ω - conj ω) =
      ω ^ (u + 1) - conj ω ^ (u + 1) :=
    geom_sum₂_mul ω (conj ω) (u + 1)
  have chord : ‖ω - conj ω‖ = 2 * |ω.im| := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_two]
  have := norm_sub_le (ω ^ (u + 1)) (conj ω ^ (u + 1))
  rw [← series, norm_mul, chord, norm_pow, norm_pow, Complex.norm_conj] at this
  linarith

/-- The pointer swings through an angle `θ` with `sin θ ≥ 2 / (u + 1)`. -/
private theorem pointer_swings (hu : 7 ≤ u) (hb : 0 < b) (near : |t| ≤ 2 * b)
    (step : 20 * b ≤ u * |t' - t|) :
    ‖pointer b t‖ * ‖pointer b t'‖ ≤ (u + 1) / 2 * (b * |t' - t|) := by
  have square : ‖pointer b t‖ ^ 2 ≤ 5 * b ^ 2 := by
    nlinarith [norm_pointer_sq (b := b) (t := t), pow_le_pow_left₀ (abs_nonneg t) near 2, sq_abs t]
  have short : ‖pointer b t‖ ≤ 9 / 4 * b :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith [sq_nonneg b])
  have triangle : ‖pointer b t'‖ ≤ ‖pointer b t‖ + |t' - t| := by
    have : pointer b t' = pointer b t + ((t' - t : ℝ) : ℂ) :=
      Complex.ext (by simp [pointer]) (by simp [pointer])
    rw [this, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact norm_add_le _ _
  have hu : (7 : ℝ) ≤ u := by exact_mod_cast hu
  calc ‖pointer b t‖ * ‖pointer b t'‖ ≤ ‖pointer b t‖ * (‖pointer b t‖ + |t' - t|) := by
        gcongr
    _ ≤ 5 * b ^ 2 + 9 / 4 * b * |t' - t| := by
        nlinarith [mul_le_mul_of_nonneg_right short (abs_nonneg (t' - t))]
    _ ≤ (u + 9) / 4 * (b * |t' - t|) := by nlinarith [mul_le_mul_of_nonneg_left step hb.le]
    _ ≤ (u + 1) / 2 * (b * |t' - t|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Lemma 3.2 (the dial turns)**: for `u ≥ 7` and `b > 0`, within `2 b` of the origin, every
step of length at least `20 b / u` turns the dial of scale `b` and power `u` through an angle with
`sin² ≥ 3 / 4` [AnthropicCryptoNotes2026ParityThreshold]. -/
theorem dial_turns (hu : 7 ≤ u) (hb : 0 < b) (near : |t| ≤ 2 * b)
    (step : 20 * b ≤ u * |t' - t|) :
    3 / 4 ≤ sin (angle (dial b u t) (dial b u t')) ^ 2 := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = pointer b t * conj (pointer b t') := ⟨_, rfl⟩
  have norm : ‖ω‖ = ‖pointer b t‖ * ‖pointer b t'‖ := by
    rw [hω, norm_mul, Complex.norm_conj]
  have area : |ω.im| = b * |t' - t| := by
    have : ω.im = b * (t' - t) := by simp [hω, pointer]; ring
    rw [this, abs_mul, abs_of_pos hb]
  have moved : 0 < |ω.im| :=
    area ▸ mul_pos hb (pos_of_mul_pos_right (by linarith) u.cast_nonneg)
  have swing : ‖ω‖ ≤ (u + 1) / 2 * |ω.im| := by
    rw [norm, area]; exact pointer_swings hu hb near step
  have half : ‖∑ a ∈ range (u + 1), hand u a ω‖ ≤ ‖ω‖ ^ u / 2 * (u + 1) := by
    refine le_of_mul_le_mul_right ((hands_cancel u ω).trans ?_) moved
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left swing (pow_nonneg (norm_nonneg ω) u)]
  have product : |⟪dial b u t, dial b u t'⟫| ≤ ‖ω‖ ^ u / 2 := by
    rw [inner_dial, ← hω, abs_div, abs_of_pos (by positivity : (0 : ℝ) < u + 1),
      div_le_iff₀ (by positivity)]
    exact (Complex.abs_re_le_norm _).trans half
  have cosine : |cos (angle (dial b u t) (dial b u t'))| ≤ 1 / 2 := by
    rw [cos_angle, norm_dial, norm_dial, ← mul_pow, ← norm, abs_div, abs_pow, abs_norm]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
  rw [sin_sq, ← sq_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) cosine 2]

end Cslib.Circuits.Boolean.CommonSubcube
