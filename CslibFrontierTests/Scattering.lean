/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.Scattering
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith

/-! # Exact cascades of two-port data over the Gaussian rationals

Tests of `CslibFrontier.Languages.Electrical.Scattering` on two-port data at a few frequencies,
with every value an exact Gaussian rational (Mathlib's `QuadraticAlgebra` over the rationals with
`i² = -1`) and reference impedance `50 ohm`.

## The data

The two tables `padA` and `padB` are constructed for this test; they are not measurements and are
not copied from any file. Each is a resistive T attenuator (series arms `R₁`, shunt arm `R₂`) with a
small series reactance `X` in its arms and a small shunt susceptance `B`, evaluated by an untrusted
script in exact rational arithmetic and then rounded to six decimals (the Touchstone specification
sets no precision), as an `RI` Touchstone file lists decimals. `padA` has `R₁ = 8.55 ohm`,
`R₂ = 141.9 ohm` (about 3 dB) and reactance `X` in both arms; `padB` has `R₁ = 16.61 ohm`,
`R₂ = 66.93 ohm` (about 6 dB), reactance `X` in its first arm and `3 X` in its second, so it is not
symmetric. At the listed frequency `f`, `X` is about `2 pi f (0.1 nH)` and `B` about
`2 pi f (0.05 pF)`, rounded; the frequencies are labels, and only the listed values are used.

## The checks

* `cascade_eq_abcd`: at each listed frequency, the star product `star padA padB` equals the
  scattering matrix of the product of the two `ABCD` matrices, and of the two `T` matrices,
  computed exactly; the hypotheses of `Cslib.Electrical.TwoPort.star_eq_ofABCD_mul` (`S₂₁ ≠ 0`
  for both, a nonzero loop factor) hold at each point.
* `star_ne_swap`: the cascade depends on the order of the stages.
* `deembed_terminate_pad`: loading `padA` at its first point by a load and de-embedding the input
  reflection coefficient returns the load.

The last section checks that an ordinary `module` client (this file has no `import all`) can
unfold the defining equations of `SatisfiesScattering`, `scatteringOfImpedance`,
`scatteringOfAdmittance`, `impedanceOfScattering`, `TwoPort.SatisfiesABCD` and `TwoPort.cascade`.

The three `decide +kernel` checks are fast: the whole file takes about `3 s`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Scattering

open Cslib.Electrical TwoPort

/-- The Gaussian rationals, with `i² = -1`. -/
abbrev QI := QuadraticAlgebra ℚ (-1) 0

instance : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]⟩

/-- One frequency point of two-port data. -/
structure Point where
  /-- The frequency label, in hertz. -/
  freq : ℚ
  /-- The scattering matrix at `freq`, referenced to `50 ohm`. -/
  S : Matrix (Fin 2) (Fin 2) QI

/-- The constructed data of the 3 dB pad. -/
def padA : List Point := [
  ⟨100000000, !![⟨-0.000020, 0.000403⟩, ⟨0.707920, -0.001429⟩;
      ⟨0.707920, -0.001429⟩, ⟨-0.000020, 0.000403⟩]⟩,
  ⟨1000000000, !![⟨0.000018, 0.004033⟩, ⟨0.707763, -0.014293⟩;
      ⟨0.707763, -0.014293⟩, ⟨0.000018, 0.004033⟩]⟩,
  ⟨3000000000, !![⟨0.000319, 0.012081⟩, ⟨0.706493, -0.042849⟩;
      ⟨0.706493, -0.042849⟩, ⟨0.000319, 0.012081⟩]⟩,
  ⟨6000000000, !![⟨0.001324, 0.024015⟩, ⟨0.702214, -0.085501⟩;
      ⟨0.702214, -0.085501⟩, ⟨0.001324, 0.024015⟩]⟩]

/-- The constructed data of the asymmetric 6 dB pad. -/
def padB : List Point := [
  ⟨100000000, !![⟨-0.000050, 0.000751⟩, ⟨0.501221, -0.001609⟩;
      ⟨0.501221, -0.001609⟩, ⟨-0.000049, 0.001692⟩]⟩,
  ⟨1000000000, !![⟨0.000134, 0.007512⟩, ⟨0.500884, -0.016093⟩;
      ⟨0.500884, -0.016093⟩, ⟨0.000238, 0.016922⟩]⟩,
  ⟨3000000000, !![⟨0.001612, 0.022413⟩, ⟨0.498168, -0.048133⟩;
      ⟨0.498168, -0.048133⟩, ⟨0.002554, 0.050645⟩]⟩,
  ⟨6000000000, !![⟨0.006495, 0.044001⟩, ⟨0.489104, -0.095273⟩;
      ⟨0.489104, -0.095273⟩, ⟨0.010276, 0.100453⟩]⟩]

/-- At one frequency: the hypotheses of the cascade theorems hold, and the star product equals
the scattering matrix of the `ABCD` product and of the `T` product. -/
def cascadeAgrees (p q : Point) : Bool :=
  p.freq == q.freq && p.S 1 0 != 0 && q.S 1 0 != 0 && 1 - p.S 1 1 * q.S 0 0 != 0 &&
    decide (star p.S q.S = ofABCD 50 (toABCD 50 p.S * toABCD 50 q.S)) &&
    decide (star p.S q.S = ofTransfer (toTransfer p.S * toTransfer q.S))

/-- The cascade of the two pads agrees with the direct `ABCD` and `T` products at every listed
frequency. -/
theorem cascade_eq_abcd :
    padA.length = padB.length ∧ (padA.zip padB).all (fun pq => cascadeAgrees pq.1 pq.2) := by
  decide +kernel

/-- The order of the stages matters: at 1 GHz, `star padA padB ≠ star padB padA`. -/
theorem star_ne_swap :
    star (padA[1]'(by decide)).S (padB[1]'(by decide)).S ≠
      star (padB[1]'(by decide)).S (padA[1]'(by decide)).S := by
  decide +kernel

/-- Terminating `padA` at 100 MHz by the load `Γ = 0.2 + 0.1 i` and de-embedding the input
reflection coefficient returns the load. -/
theorem deembed_terminate_pad :
    deembed (padA[0]'(by decide)).S (terminate (padA[0]'(by decide)).S ⟨0.2, 0.1⟩) =
      ⟨0.2, 0.1⟩ := by
  decide +kernel

section Unfold

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `SatisfiesScattering` unfolds by `Iff.rfl` outside its module. -/
theorem satisfiesScattering_unfold (z0 : K) (S : Matrix n n K) (V I : n → K) :
    SatisfiesScattering z0 S V I ↔ V - z0 • I = S *ᵥ (V + z0 • I) :=
  Iff.rfl

/-- The three `n`-port conversions unfold to their closed forms outside their module. -/
theorem conversions_unfold (z0 : K) (M : Matrix n n K) :
    scatteringOfImpedance z0 M = (M - z0 • 1) * (M + z0 • 1)⁻¹ ∧
      scatteringOfAdmittance z0 M = (1 - z0 • M) * (1 + z0 • M)⁻¹ ∧
      impedanceOfScattering z0 M = z0 • (1 + M) * (1 - M)⁻¹ :=
  ⟨rfl, by rw [scatteringOfAdmittance], by unfold impedanceOfScattering; rfl⟩

/-- `TwoPort.SatisfiesABCD` unfolds by `Iff.rfl` outside its module. -/
theorem satisfiesABCD_unfold (M : Matrix (Fin 2) (Fin 2) K) (V I : Fin 2 → K) :
    SatisfiesABCD M V I ↔ ![V 0, I 0] = M *ᵥ ![V 1, -I 1] :=
  Iff.rfl

/-- `TwoPort.cascade` is built and destructured with anonymous-constructor syntax outside its
module: two through connections in cascade are a through connection. -/
theorem cascade_thru (V I : Fin 2 → K) :
    cascade (SatisfiesABCD 1) (SatisfiesABCD 1) V I ↔ SatisfiesABCD 1 V I := by
  constructor
  · rintro ⟨v, i, hP, hQ⟩
    simp only [SatisfiesABCD, Matrix.one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hP hQ ⊢
    exact hP.trans hQ
  · intro h
    refine ⟨V 1, I 1, ?_, ?_⟩
    · simpa only [SatisfiesABCD, Matrix.one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
        using h
    · simp only [SatisfiesABCD, Matrix.one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]

end Unfold

end CslibFrontierTests.Scattering
