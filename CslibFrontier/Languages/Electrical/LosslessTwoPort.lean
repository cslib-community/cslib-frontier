/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PhasorCircuit
public import CslibFrontier.Languages.Electrical.Scattering

/-!
# Lossless two-ports between resistive terminations: the power balance `|Γ_in|² + G_T = 1`

On the imaginary axis `s = i ω`, a lossless netlist (`Cslib.Electrical.Netlist.isLC`) absorbs no
average power at its ports: `Re Σ_k V_k conj(J_k) = 0` for every phasor port behaviour
(`Netlist.PhasorPortBehavior.re_sum_mul_conj_eq_zero` of
`CslibFrontier.Languages.Electrical.PhasorCircuit`). Two consequences:

* **The power balance** (`Netlist.PhasorPortBehavior.feldtkeller`; the name Feldtkeller's
  equation is cited from memory, unchecked). A lossless
  two-port driven at port `0` by a source `E` with internal resistance `R_S`
  (`V₀ = E - R_S J₀`) and loaded at port `1` by `R_L` (`V₁ = -R_L J₁`) satisfies
  `|E - 2 R_S J₀|² + 4 R_S R_L |J₁|² = |E|²`, that is `|Γ_in|² + G_T = 1` with the input
  reflection coefficient `Γ_in = (E - 2 R_S J₀) / E = (Z_in - R_S) / (Z_in + R_S)` and the
  transducer gain `G_T = 4 R_S R_L |J₁|² / |E|²`, the ratio of the load power `R_L |J₁|² / 2` to
  the available power `|E|² / (8 R_S)` for peak phasors (`R_L |J₁|²` and `|E|² / (4 R_S)` for
  RMS phasors; the ratio is the same). Unequal terminations are allowed. Hence `G_T ≤ 1`
  (`Netlist.PhasorPortBehavior.transducerGain_le`): a specification demanding more than the
  available power is impossible for a lossless network.
* **Norm-preserving scattering** (`Netlist.norm_mulVec_eq_of_isLC`). If every port behaviour that
  satisfies a scattering matrix `S` (main's `SatisfiesScattering`, at a real reference impedance)
  is a phasor port behaviour of a lossless netlist, then `‖S a‖ = ‖a‖` for every incident wave
  `a`; for two ports and `a = e₀` this is `|S₁₁|² + |S₂₁|² = 1`. A data point with `‖S a‖ ≠ ‖a‖`
  (for example a matched attenuator) therefore refutes every lossless realization.

The parity of the numerator of `S₂₁` (transmission zeros symmetric about the origin), which needs
the rational-function form of `S`, is not proved here (cslib-community/cslib-frontier#11877).

## Main results

* `Cslib.Electrical.Netlist.PhasorPortBehavior.feldtkeller`,
  `Cslib.Electrical.Netlist.PhasorPortBehavior.transducerGain_le`.
* `Cslib.Electrical.Netlist.norm_mulVec_eq_of_isLC`.

## References

* [DesoerKuh1969], Ch. 9, §5.3 (p. 400): no average power is absorbed by an LC network.
* [Daniels1974], §16.2–§16.3, pp. 294–296: the available power `|V₀|² / (4 R₁)`, the
  transmission function and the remark that a passive coupling network delivers at most the
  available power. Feldtkeller's equation under that name is cited from memory (unchecked); the
  proof here is the energy identity.
-/

public section

open Complex ComplexConjugate Matrix

namespace Cslib.Electrical

namespace Netlist

variable {c : Netlist} {n : ℕ} {ports : Fin n → Port}

/-- **The power balance of a lossless two-port** (Feldtkeller's equation; the attribution is cited
from memory). A lossless two-port at `s = i ω`, driven at port
`0` by a source `E` with internal resistance `R_S` (`V₀ = E - R_S I₀`) and loaded at port `1` by
`R_L` (`V₁ = -R_L I₁`), satisfies

  `|E - 2 R_S I₀|² + 4 R_S R_L |I₁|² = |E|²`.

Dividing by `|E|²`: `|Γ_in|² + G_T = 1`, with the input reflection coefficient
`Γ_in = (Z_in - R_S)/(Z_in + R_S) = (E - 2 R_S I₀)/E` and the transducer gain
`G_T = P_L / P_avail = 4 R_S R_L |I₁|² / |E|²` (the same ratio for peak and RMS phasors). -/
theorem PhasorPortBehavior.feldtkeller (hc : c.isLC = true) {ports : Fin 2 → Port} {ω : ℝ}
    {V J : Fin 2 → ℂ} (h : c.PhasorPortBehavior ports (ω * I) V J) {E : ℂ} {RS RL : ℝ}
    (hS : V 0 = E - RS * J 0) (hL : V 1 = -(RL * J 1)) :
    ‖E - 2 * RS * J 0‖ ^ 2 + 4 * RS * RL * ‖J 1‖ ^ 2 = ‖E‖ ^ 2 := by
  have h0 := h.re_sum_mul_conj_eq_zero hc (by simp)
  rw [Fin.sum_univ_two, hS, hL] at h0
  simp only [Complex.sq_norm, normSq_apply, add_re, sub_re, mul_re, neg_re, conj_re, conj_im,
    ofReal_re, ofReal_im, sub_im, mul_im, neg_im, re_ofNat, im_ofNat] at h0 ⊢
  linear_combination (-4 * RS) * h0

/-- **A lossless two-port has transducer gain at most `1`**: `4 R_S R_L |I₁|² ≤ |E|²`, the power
in the load is at most the available power of the source. -/
theorem PhasorPortBehavior.transducerGain_le (hc : c.isLC = true) {ports : Fin 2 → Port}
    {ω : ℝ} {V J : Fin 2 → ℂ} (h : c.PhasorPortBehavior ports (ω * I) V J) {E : ℂ} {RS RL : ℝ}
    (hS : V 0 = E - RS * J 0) (hL : V 1 = -(RL * J 1)) :
    4 * RS * RL * ‖J 1‖ ^ 2 ≤ ‖E‖ ^ 2 := by
  have := h.feldtkeller hc hS hL
  nlinarith [sq_nonneg ‖E - 2 * RS * J 0‖]

/-- `‖V + z₀ J‖² - ‖V - z₀ J‖² = 4 z₀ Re Σ_k V_k conj(J_k)` for a real `z₀`. -/
private theorem norm_add_sq_sub_norm_sub_sq {n : ℕ} (z0 : ℝ) (V J : Fin n → ℂ) :
    ‖WithLp.toLp 2 (V + (z0 : ℂ) • J)‖ ^ 2 - ‖WithLp.toLp 2 (V - (z0 : ℂ) • J)‖ ^ 2 =
      4 * z0 * (∑ k, V k * conj (J k)).re := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm,
    normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
    conj_re, conj_im]
  ring

/-- **A lossless network has a norm-preserving scattering matrix.** If every port behaviour
`(V, J)` that satisfies the scattering matrix `S` at the real reference impedance `z₀ ≠ 0`
(`SatisfiesScattering`, `V - z₀ J = S (V + z₀ J)`) is a phasor port behaviour of a lossless
netlist at `s = i ω`, then `‖S a‖ = ‖a‖` for every incident wave `a`. For two ports and
`a = e₀` this is Feldtkeller's equation `|S₁₁|² + |S₂₁|² = 1`. -/
theorem norm_mulVec_eq_of_isLC (hc : c.isLC = true) {ω z0 : ℝ} (hz0 : z0 ≠ 0)
    {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : ∀ V J, SatisfiesScattering (z0 : ℂ) S V J → c.PhasorPortBehavior ports (ω * I) V J)
    (a : Fin n → ℂ) : ‖WithLp.toLp 2 (S *ᵥ a)‖ = ‖WithLp.toLp 2 a‖ := by
  obtain ⟨V, J, ha, hb⟩ := exists_add_smul_eq_sub_smul_eq (ofReal_ne_zero.2 hz0) S a
  have h0 := (hS V J (by rw [SatisfiesScattering, ha, hb])).re_sum_mul_conj_eq_zero hc (by simp)
  have e := norm_add_sq_sub_norm_sub_sq z0 V J
  rw [ha, hb, h0, mul_zero, sub_eq_zero] at e
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e).symm

/-! ### Witness -/

/-- A matched `6 dB` attenuator, `S = [[0, 1/2], [1/2, 0]]`, sends `e₀` to a wave of norm `1/2`,
so no lossless netlist has this scattering matrix, at any frequency and reference impedance. -/
private example {c : Netlist} (hc : c.isLC = true) {ports : Fin 2 → Port} {ω z0 : ℝ}
    (hz0 : z0 ≠ 0) :
    ¬ ∀ V J, SatisfiesScattering (z0 : ℂ) !![0, 1 / 2; 1 / 2, 0] V J →
      c.PhasorPortBehavior ports (ω * I) V J := by
  intro hS
  have h := norm_mulVec_eq_of_isLC hc hz0 hS ![1, 0]
  have h1 : ‖WithLp.toLp 2 ((!![0, 1 / 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0])‖ ^ 2 =
      1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, mulVec, dotProduct]
    norm_num
  have h2 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  rw [h] at h1
  linarith

/-- A positive witness: a `1 H` series inductor between the ports `(1, 0)` and `(2, 0)` has, at
every `s`, the port behaviour `V = (s, 0)`, `J = (1, -1)` (port 1 short-circuited). -/
private example (s : ℂ) :
    PhasorPortBehavior ⟨2, 0, [⟨1, 2, .inductor 1⟩]⟩ ![⟨1, 0⟩, ⟨2, 0⟩] s ![s, 0] ![1, -1] := by
  refine ⟨![s, 0, 1, -1], ![1, 1, -1], ⟨fun k => ?_, fun b => ?_⟩, fun k => ?_⟩
  · fin_cases k <;> erw [Fin.sum_univ_three] <;> simp +decide [Branch.incidence, portNode]
  · fin_cases b
    · change s - 0 = s * ((1 : ℚ) : ℂ) * 1
      push_cast
      ring
    · change (1 : ℂ) = ((1 : ℚ) : ℂ) * (1 - 0)
      push_cast
      ring
    · change (-1 : ℂ) = ((1 : ℚ) : ℂ) * (-1 - 0)
      push_cast
      ring
  · fin_cases k
    · change s = s - 0 ∧ (1 : ℂ) = 1
      simp
    · change (0 : ℂ) = 0 - 0 ∧ (-1 : ℂ) = -1
      simp

end Netlist

end Cslib.Electrical
