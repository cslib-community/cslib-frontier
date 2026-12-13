/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.TwoPort
import CslibFrontier.Languages.Electrical.TwoPortBounds

/-! # Enclosures of `ABCD` matrices along an RC ladder

Clients of `CslibFrontier.Languages.Electrical.TwoPortBounds` (#9014 milestone 2, the interval
product of `ABCD` enclosures). Every check is closed by `decide +kernel`.

## The section

An L-section of an RC ladder: a series resistor `R = 100 Ω` followed by a shunt capacitor
`C = 10 nF`, with time constant `t = R C = 1 µs`. Its transmission matrix is the product of the
series and shunt matrices,

  `[[1, R], [0, 1]] · [[1, 0], [s C, 1]] = [[1 + s t, R], [s C, 1]]`

(`rcSection`, entries polynomials in `s`). On the band `ω ∈ [10⁵, 10⁶] rad/s` its values lie in
`sectionBox`: `A ∈ 1 + i [0.1, 1]`, `B = 100`, `C ∈ i [10⁻³, 10⁻²]`, `D = 1`
(`section_checkOn`, the band check of each entry).

## Three sections: composed against direct

* **Composed** (`three_composed`): the transmission matrix of the cascade of three sections lies
  in `chain 24` of three copies of `sectionBox` at every `ω` of the band; nothing about the
  cascade was checked, only the section.
* **Direct** (`three_direct`): the cascade's matrix multiplied out as polynomials in `s`
  (`threeDirect`, equal to the product of the sections' matrices at every `s`:
  `threeDirect_eval`), checked on the band against `threeDirectBox`. With `x = ω t`, for instance
  `A = 1 - 5 x² + i (6 x - x³)`.
* The composed box contains the direct one (`three_composed_covers`) and is wider, because
  interval arithmetic forgets that the three sections see the same `ω`. Entry by entry, rounded
  to three digits (composed, then direct):

| entry | `Re` | `Im` |
|---|---|---|
| `A` | `[-4.000, 0.950]`, `[-4, 0.95]` | `[0.500, 5.990]`, `[0.599, 5]` |
| `B` | `[200, 299]`, `[200, 299]` | `[40.0, 400]`, `[40, 400]` |
| `C` | `[-0.0400, -0.0004]`, `[-0.04, -0.0004]` | `[0.00200, 0.0299]`, `[0.00299, 0.021]` |
| `D` | `[0, 0.990]`, `[0, 0.99]` | `[0.300, 3]`, `[0.3, 3]` |

  For two sections the composed and direct boxes agree up to rounding (by an untrusted exact
  computation, not a theorem here): there each real and imaginary part is a monotone function of
  `ω` on the band.
* **Gain bound** (`three_gain`): with port 2 open, `V₁ = A V₂`, and the composed box of `A` keeps
  `‖A‖² ≥ 4 / 25` (`three_normSqLo`), so `‖V₂‖ ≤ (5 / 2) ‖V₁‖` on the band.

## Six sections

`six_composed`: the cascade of six sections lies in the rounded chain product of six copies of
`sectionBox`, at every `ω` of the band, from the one section check. The rounding keeps every
bound a dyadic rational with about `24` significant bits. `six_normSqHi` evaluates the chain in
the kernel and bounds `‖A‖²` of the six-section cascade by `10100`.

## Kernel cost

The file takes about 10 s with eight threads; no single check takes more than 2.5 s.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TwoPortBounds

open Complex Matrix Polynomial Cslib Cslib.LinearAlgebra Cslib.Electrical Cslib.ComplexBox
  Cslib.Electrical.TwoPort

-- A negative endpoint uses a reciprocal dyadic scale here.
example : roundBelow 1 (-13 / 2) = -8 ∧ roundAbove 1 (-13 / 2) = -6 := by
  decide +kernel

example : Rat.roundDown 0 (-13 / 2) = 0 ∧ Rat.roundUp 0 (-13 / 2) = 0 := by
  decide +kernel

/-- The series resistance, `100 Ω`. -/
def R : ℚ := 100

/-- The shunt capacitance, `10 nF`. -/
def C : ℚ := 1 / 100000000

/-- The band `[10⁵, 10⁶] rad/s`. -/
def band : FreqBand := ⟨100000, some 1000000⟩

/-- The transmission matrix of one L-section, `[[1 + s R C, R], [s C, 1]]`. -/
def sectionEntries : Matrix (Fin 2) (Fin 2) Immittance :=
  !![⟨[1, R * C], [1]⟩, ⟨[R], [1]⟩; ⟨[0, C], [1]⟩, ⟨[1], [1]⟩]

/-- The enclosure of one section on `band`. -/
def sectionBox : Matrix (Fin 2) (Fin 2) ComplexBox :=
  !![⟨1, 1, 1 / 10, 1⟩, ⟨100, 100, 0, 0⟩; ⟨0, 0, 1 / 1000, 1 / 100⟩, ⟨1, 1, 0, 0⟩]

/-- One section with its enclosure. -/
def rcSection : ABCDEnclosure := ⟨sectionEntries, sectionBox⟩

/-- **The section check**: every entry of the section's matrix lies in its box on `band`. -/
theorem section_checkOn : rcSection.checkOn band = true := by decide +kernel

/-- Three sections. -/
def three : List ABCDEnclosure := [rcSection, rcSection, rcSection]

/-- **Three sections, composed**: the cascade's transmission matrix lies in the rounded interval
product of the sections' boxes, at every `ω` of the band. -/
theorem three_composed {ω : ℝ} (h0 : 0 ≤ ω) (hω : band.Mem ω) :
    MemMatrix (chain 24 (three.map (·.box)))
      (rcSection.eval (ω * I) * (rcSection.eval (ω * I) * rcSection.eval (ω * I))) := by
  have := ABCDEnclosure.memMatrix_chain_of_checkOn (Es := three)
    (by simp [three, section_checkOn]) 24 h0 hω
  simpa [three, mul_assoc] using this

/-- The cascade of three sections, multiplied out as polynomials in `s`. -/
def threeDirect : Matrix (Fin 2) (Fin 2) Immittance :=
  !![⟨[1, 3 / 500000, 1 / 200000000000, 1 / 1000000000000000000], [1]⟩,
      ⟨[300, 1 / 2500, 1 / 10000000000], [1]⟩;
    ⟨[0, 3 / 100000000, 1 / 25000000000000, 1 / 100000000000000000000], [1]⟩,
      ⟨[1, 3 / 1000000, 1 / 1000000000000], [1]⟩]

/-- The direct enclosure of the three-section cascade on `band`. With `x = ω t ∈ [0.1, 1]`, for
instance `A = 1 - 5 x² + i (6 x - x³)`; each bound is the value at an edge of the band. -/
def threeDirectBox : Matrix (Fin 2) (Fin 2) ComplexBox :=
  !![⟨-4, 19 / 20, 599 / 1000, 5⟩, ⟨200, 299, 40, 400⟩;
    ⟨-1 / 25, -1 / 2500, 299 / 100000, 21 / 1000⟩, ⟨0, 99 / 100, 3 / 10, 3⟩]

/-- `threeDirect` is the product of the sections' matrices at every `s`. -/
theorem threeDirect_eval (s : ℂ) :
    (⟨threeDirect, threeDirectBox⟩ : ABCDEnclosure).eval s =
      rcSection.eval s * (rcSection.eval s * rcSection.eval s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [threeDirect, rcSection, sectionEntries, ABCDEnclosure.eval_apply,
      Immittance.eval_def, R, C, ofCoeffList_cons, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Three sections, direct**: the band check of the multiplied-out cascade. -/
theorem three_direct_checkOn :
    (⟨threeDirect, threeDirectBox⟩ : ABCDEnclosure).checkOn band = true := by
  decide +kernel

/-- **Three sections, direct**: the cascade's transmission matrix lies in `threeDirectBox`. -/
theorem three_direct {ω : ℝ} (h0 : 0 ≤ ω) (hω : band.Mem ω) :
    MemMatrix threeDirectBox
      (rcSection.eval (ω * I) * (rcSection.eval (ω * I) * rcSection.eval (ω * I))) := by
  have := (ABCDEnclosure.memMatrix_of_checkOn three_direct_checkOn h0 hω).2
  rwa [threeDirect_eval] at this

/-- Box `p` contains box `q`. -/
def contains (p q : ComplexBox) : Bool :=
  decide (p.reLo ≤ q.reLo ∧ q.reHi ≤ p.reHi ∧ p.imLo ≤ q.imLo ∧ q.imHi ≤ p.imHi)

/-- **The composed enclosure contains the direct one**, and is strictly wider in the imaginary
part of `A`. -/
theorem three_composed_covers :
    (∀ i j, contains (chain 24 (three.map (·.box)) i j) (threeDirectBox i j) = true) ∧
      (chain 24 (three.map (·.box)) 0 0).imLo < 1 / 2 + 1 / 1000 ∧
      5 + 98 / 100 < (chain 24 (three.map (·.box)) 0 0).imHi := by
  decide +kernel

/-- `‖A‖² ≥ 4 / 25` on the composed box of `A`. -/
theorem three_normSqLo : 4 / 25 ≤ (chain 24 (three.map (·.box)) 0 0).normSqLo := by
  decide +kernel

/-- **Open-circuit gain of three sections, from the composed enclosure**: with port 2 open
(`I₂ = 0`), every port behaviour of the cascade has `‖V₂‖ ≤ (5 / 2) ‖V₁‖` on the band. -/
theorem three_gain {ω : ℝ} (h0 : 0 ≤ ω) (hω : band.Mem ω) {V J : Fin 2 → ℂ}
    (h : cascade (SatisfiesABCD (rcSection.eval (ω * I)))
      (cascade (SatisfiesABCD (rcSection.eval (ω * I))) (SatisfiesABCD (rcSection.eval (ω * I))))
      V J) (hJ : J 1 = 0) : ‖V 1‖ ≤ 5 / 2 * ‖V 0‖ := by
  set T := rcSection.eval (ω * I)
  have e : cascade (SatisfiesABCD T) (SatisfiesABCD T) = SatisfiesABCD (T * T) := by
    funext V J; exact propext (satisfiesABCD_mul_iff V J).symm
  rw [e, ← satisfiesABCD_mul_iff, satisfiesABCD_iff, hJ] at h
  set A := (T * (T * T)) 0 0
  have hA := ((three_composed h0 hω 0 0).normSq_mem).1
  have h4 : ((4 / 25 : ℚ) : ℝ) ≤ (chain 24 (three.map (·.box)) 0 0).normSqLo := by
    exact_mod_cast three_normSqLo
  have hV : ‖V 0‖ = ‖A‖ * ‖V 1‖ := by rw [h.1]; simp
  have hA2 : (2 / 5 : ℝ) ≤ ‖A‖ := by
    have : (2 / 5 : ℝ) ^ 2 ≤ ‖A‖ ^ 2 := by push_cast at h4; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 this
  rw [hV]
  nlinarith [norm_nonneg (V 1)]

/-- **Six sections, composed**: the cascade of six sections lies in the rounded chain product of
six copies of `sectionBox`, at every `ω` of the band. -/
theorem six_composed {ω : ℝ} (h0 : 0 ≤ ω) (hω : band.Mem ω) :
    MemMatrix (chain 24 (List.replicate 6 sectionBox))
      (List.replicate 6 (rcSection.eval (ω * I))).prod := by
  have := ABCDEnclosure.memMatrix_chain_of_checkOn (Es := List.replicate 6 rcSection)
    (by simp [section_checkOn]) 24 h0 hω
  simpa [List.map_replicate, rcSection] using this

/-- The rounded chain product of six sections, evaluated in the kernel: `‖A‖² ≤ 10100` on its
box of `A`. -/
theorem six_normSqHi : (chain 24 (List.replicate 6 sectionBox) 0 0).normSqHi ≤ 10100 := by
  decide +kernel

end CslibFrontierTests.TwoPortBounds
