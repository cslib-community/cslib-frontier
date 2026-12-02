/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Scattering parameters at one frequency: conversions and cascades

Measured or simulated RF data list, at finitely many frequencies, a complex scattering matrix
`S` referenced to an impedance `z0`. This file treats one such point: the entries lie in a field
`K` (the complex numbers for the semantics; the Gaussian rationals, Mathlib's
`QuadraticAlgebra` over the rationals with `i² = -1`, for exact computation on decimal data),
and nothing depends on a model of the device between points.

## The meaning of `S`

All ports share the reference impedance `z0 ≠ 0`. With port voltages `V` and port currents `I`
(each current flowing into its port), the incident and reflected waves are `a = V + z0 I` and
`b = V - z0 I`, and `S` describes the port behaviour `b = S a`
(`Cslib.Electrical.SatisfiesScattering`). The power-wave normalization `1 / (2 sqrt z0)` scales `a`
and `b` alike, so it does not change `S` and is omitted. Since `(a, b)` and `(V, I)` determine
each other when `2 z0 ≠ 0`, a port behaviour has at most one scattering matrix
(`Cslib.Electrical.scattering_ext`). Every conversion below is proved by showing that two
descriptions relate the same voltages and currents, not just by an algebraic identity.

## Impedance and admittance

For an `n`-port with impedance matrix `Z` (`V = Z I`) or admittance matrix `Y` (`I = Y V`):

* `S = (Z - z0 1) (Z + z0 1)⁻¹` when `det (Z + z0 1) ≠ 0`
  (`Cslib.Electrical.scatteringOfImpedance`, `satisfiesScattering_scatteringOfImpedance_iff`);
* `S = (1 - z0 Y) (1 + z0 Y)⁻¹` when `det (1 + z0 Y) ≠ 0`
  (`Cslib.Electrical.scatteringOfAdmittance`, `satisfiesScattering_scatteringOfAdmittance_iff`);
* `Z = z0 (1 + S) (1 - S)⁻¹` when `det (1 - S) ≠ 0`
  (`Cslib.Electrical.impedanceOfScattering`, `eq_impedanceOfScattering_mulVec_iff`),

with the two round trips `impedanceOfScattering_scatteringOfImpedance` and
`scatteringOfImpedance_impedanceOfScattering`.

## Two-ports

For two-ports (`Fin 2`; the engineering index `S₁₁` is `S 0 0`):

* **Transmission (`ABCD`) parameters**, with the current at port 2 taken outward:
  `(V₁, I₁) = M (V₂, -I₂)` (`Cslib.Electrical.TwoPort.SatisfiesABCD`). The closed forms
  `TwoPort.toABCD` (defined when `S₂₁ ≠ 0`) and `TwoPort.ofABCD` (defined when
  `A + B / z0 + C z0 + D ≠ 0`) describe the same port behaviour
  (`TwoPort.satisfiesABCD_toABCD_iff`, `TwoPort.satisfiesScattering_ofABCD_iff`).
* **Cascade.** `TwoPort.cascade P Q` joins port 2 of the behaviour `P` to port 1 of `Q`. The
  `ABCD` matrix of a cascade is the product (`TwoPort.satisfiesABCD_mul_iff`), and its scattering
  matrix is the **Redheffer star product** `TwoPort.star A B`, defined when
  `1 - A₂₂ B₁₁ ≠ 0` (`TwoPort.satisfiesScattering_star_iff`). Consequently
  `toABCD (star A B) = toABCD A * toABCD B` and `star A B = ofABCD (toABCD A * toABCD B)`
  (`TwoPort.toABCD_star`, `TwoPort.star_eq_ofABCD_mul`). The star product is associative where
  the three loop factors are nonzero (`TwoPort.star_assoc`).
* **Transfer (`T`) parameters** `(a₁, b₁) = T (b₂, a₂)`, so that the waves leaving one stage
  enter the next and cascading multiplies `T` matrices: `TwoPort.toTransfer` (defined when
  `S₂₁ ≠ 0`), `TwoPort.ofTransfer`, `TwoPort.ofTransfer_toTransfer` and
  `TwoPort.toTransfer_star`.
* **Termination.** A load with reflection coefficient `Γ` on port 2 (`a₂ = Γ b₂`) leaves the
  one-port `b₁ = Γ_in a₁` with `Γ_in = S₁₁ + S₁₂ S₂₁ Γ / (1 - S₂₂ Γ)`
  (`TwoPort.terminate`, `TwoPort.satisfiesScattering_terminate_iff`), a Möbius map in `Γ`. When
  `S₁₂ S₂₁ ≠ 0` it is invertible, and its inverse `TwoPort.deembed` recovers the load from
  `Γ_in` (`TwoPort.deembed_terminate`, `TwoPort.terminate_deembed`).

The closed forms are computable, so on rational data (Gaussian rationals) the cascades and
conversions are checked exactly by the kernel; see `CslibFrontierTests.Scattering`.

## Main definitions

* `Cslib.Electrical.SatisfiesScattering`, `scatteringOfImpedance`, `scatteringOfAdmittance`,
  `impedanceOfScattering`.
* `Cslib.Electrical.TwoPort.SatisfiesABCD`, `TwoPort.toABCD`, `TwoPort.ofABCD`,
  `TwoPort.toTransfer`, `TwoPort.ofTransfer`, `TwoPort.cascade`, `TwoPort.star`,
  `TwoPort.terminate`, `TwoPort.deembed`.

## Main results

* `Cslib.Electrical.scattering_ext`.
* `satisfiesScattering_scatteringOfImpedance_iff`, `satisfiesScattering_scatteringOfAdmittance_iff`,
  `eq_impedanceOfScattering_mulVec_iff` and the round trips.
* `TwoPort.satisfiesABCD_toABCD_iff`, `TwoPort.satisfiesScattering_ofABCD_iff`.
* `TwoPort.satisfiesABCD_mul_iff`, `TwoPort.satisfiesScattering_star_iff`, `TwoPort.toABCD_star`,
  `TwoPort.star_eq_ofABCD_mul`, `TwoPort.toTransfer_star`, `TwoPort.star_assoc`.
* `TwoPort.satisfiesScattering_terminate_iff`, `TwoPort.deembed_terminate`,
  `TwoPort.terminate_deembed`.

## References

The conversion formulas are the standard ones (for example D. M. Pozar, *Microwave Engineering*,
4th ed., Wiley, 2012, Chapter 4; cited from memory, locators not checked). The star product is
R. Redheffer's (cited from memory). The proofs here do not follow a source.
-/

public section

open Matrix

namespace Cslib.Electrical

variable {K : Type*} [Field K]

section NPort

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The port voltages `V` and currents `I` (each current into its port) **satisfy the scattering
matrix** `S` for the reference impedance `z0`: the reflected waves `V - z0 I` are `S` times the
incident waves `V + z0 I`. -/
def SatisfiesScattering (z0 : K) (S : Matrix n n K) (V I : n → K) : Prop :=
  V - z0 • I = S *ᵥ (V + z0 • I)

omit [DecidableEq n] in
/-- A port behaviour has at most one scattering matrix: every incident wave `a` is that of some
`(V, I)` satisfying `S`, namely `V = (a + S a) / 2`, `I = (a - S a) / (2 z0)`. -/
theorem scattering_ext [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0) {S S' : Matrix n n K}
    (h : ∀ V I, SatisfiesScattering z0 S V I ↔ SatisfiesScattering z0 S' V I) : S = S' := by
  classical
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine Matrix.toLin'.injective (LinearMap.ext fun a => ?_)
  simp only [Matrix.toLin'_apply]
  have ha : (2⁻¹ : K) • (a + S *ᵥ a) + z0 • ((2 * z0)⁻¹ • (a - S *ᵥ a)) = a := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hb : (2⁻¹ : K) • (a + S *ᵥ a) - z0 • ((2 * z0)⁻¹ • (a - S *ᵥ a)) = S *ᵥ a := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hS := (h ((2⁻¹ : K) • (a + S *ᵥ a)) ((2 * z0)⁻¹ • (a - S *ᵥ a))).1
    (by rw [SatisfiesScattering, ha, hb])
  rw [SatisfiesScattering, ha, hb] at hS
  exact hS

/-- The **scattering matrix of an impedance matrix** `Z`: `(Z - z0 1) (Z + z0 1)⁻¹`. -/
noncomputable def scatteringOfImpedance (z0 : K) (Z : Matrix n n K) : Matrix n n K :=
  (Z - z0 • 1) * (Z + z0 • 1)⁻¹

/-- The **scattering matrix of an admittance matrix** `Y`: `(1 - z0 Y) (1 + z0 Y)⁻¹`. -/
noncomputable def scatteringOfAdmittance (z0 : K) (Y : Matrix n n K) : Matrix n n K :=
  (1 - z0 • Y) * (1 + z0 • Y)⁻¹

/-- The **impedance matrix of a scattering matrix** `S`: `z0 (1 + S) (1 - S)⁻¹`. -/
noncomputable def impedanceOfScattering (z0 : K) (S : Matrix n n K) : Matrix n n K :=
  z0 • (1 + S) * (1 - S)⁻¹

/-- `scatteringOfImpedance z0 Z` describes the port behaviour `V = Z I`, when
`det (Z + z0 1) ≠ 0`. -/
theorem satisfiesScattering_scatteringOfImpedance_iff [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {Z : Matrix n n K} (hZ : (Z + z0 • 1).det ≠ 0) (V I : n → K) :
    SatisfiesScattering z0 (scatteringOfImpedance z0 Z) V I ↔ V = Z *ᵥ I := by
  have hu : IsUnit (Z + z0 • 1).det := isUnit_iff_ne_zero.2 hZ
  have h2z : (2 : K) * z0 ≠ 0 := mul_ne_zero two_ne_zero hz0
  rw [SatisfiesScattering, scatteringOfImpedance, ← Matrix.mulVec_mulVec]
  set w := (Z + z0 • 1)⁻¹ *ᵥ (V + z0 • I) with hw
  have hPw : (Z + z0 • 1) *ᵥ w = V + z0 • I := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hPw
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    have h0 : ((2 : K) * z0) • (w - I) = 0 := by linear_combination (norm := module) hPw + h
    have hwI : w = I := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left h2z)
    rw [hwI] at hPw
    exact (add_right_cancel hPw).symm
  · intro h
    have hwI : w = I := by
      rw [hw, show V + z0 • I = (Z + z0 • 1) *ᵥ I by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h],
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [hwI, h]

/-- `scatteringOfAdmittance z0 Y` describes the port behaviour `I = Y V`, when
`det (1 + z0 Y) ≠ 0`. -/
theorem satisfiesScattering_scatteringOfAdmittance_iff [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {Y : Matrix n n K} (hY : (1 + z0 • Y).det ≠ 0) (V I : n → K) :
    SatisfiesScattering z0 (scatteringOfAdmittance z0 Y) V I ↔ I = Y *ᵥ V := by
  have hu : IsUnit (1 + z0 • Y).det := isUnit_iff_ne_zero.2 hY
  have h2z : (2 : K) * z0 ≠ 0 := mul_ne_zero two_ne_zero hz0
  rw [SatisfiesScattering, scatteringOfAdmittance, ← Matrix.mulVec_mulVec]
  set w := (1 + z0 • Y)⁻¹ *ᵥ (V + z0 • I) with hw
  have hPw : (1 + z0 • Y) *ᵥ w = V + z0 • I := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hPw
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    have h0 : (2 : K) • (w - V) = 0 := by linear_combination (norm := module) hPw - h
    have hwV : w = V := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left two_ne_zero)
    rw [hwV] at hPw
    exact (smul_right_injective _ hz0 (add_left_cancel hPw)).symm
  · intro h
    have hwV : w = V := by
      rw [hw, show V + z0 • I = (1 + z0 • Y) *ᵥ V by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h],
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [hwV, h]

/-- `impedanceOfScattering z0 S` describes the same port behaviour as `S`, when
`det (1 - S) ≠ 0`. -/
theorem eq_impedanceOfScattering_mulVec_iff [NeZero (2 : K)] {z0 : K} {S : Matrix n n K}
    (hS : (1 - S).det ≠ 0) (V I : n → K) :
    V = impedanceOfScattering z0 S *ᵥ I ↔ SatisfiesScattering z0 S V I := by
  have hu : IsUnit (1 - S).det := isUnit_iff_ne_zero.2 hS
  set u := (1 - S)⁻¹ *ᵥ (z0 • I) with hu'
  have hQu : (1 - S) *ᵥ u = z0 • I := by
    rw [hu', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hQu
  have hZI : impedanceOfScattering z0 S *ᵥ I = u + S *ᵥ u := by
    rw [impedanceOfScattering, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← hu', Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hZI, SatisfiesScattering]
  constructor
  · intro h
    rw [h, show u + S *ᵥ u + z0 • I = (2 : K) • u by
        linear_combination (norm := module) -hQu,
      show u + S *ᵥ u - z0 • I = (2 : K) • S *ᵥ u by
        linear_combination (norm := module) hQu,
      Matrix.mulVec_smul]
  · intro h
    have ha : (1 - S) *ᵥ (V + z0 • I) = (2 : K) • (z0 • I) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← h]
      module
    have ha' : V + z0 • I = (2 : K) • u := by
      calc V + z0 • I = (1 - S)⁻¹ *ᵥ ((1 - S) *ᵥ (V + z0 • I)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
        _ = (2 : K) • u := by rw [ha, Matrix.mulVec_smul]
    rw [ha', Matrix.mulVec_smul] at h
    have h2V : (2 : K) • V = (2 : K) • (u + S *ᵥ u) := by
      linear_combination (norm := module) ha' + h
    exact smul_right_injective _ two_ne_zero h2V

/-- Converting an impedance matrix to a scattering matrix and back returns it. -/
theorem impedanceOfScattering_scatteringOfImpedance [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {Z : Matrix n n K} (hZ : (Z + z0 • 1).det ≠ 0) :
    impedanceOfScattering z0 (scatteringOfImpedance z0 Z) = Z := by
  have hu : IsUnit (Z + z0 • 1).det := isUnit_iff_ne_zero.2 hZ
  have h2z : (2 : K) * z0 ≠ 0 := mul_ne_zero two_ne_zero hz0
  have hdet : (1 - scatteringOfImpedance z0 Z).det ≠ 0 := by
    refine Matrix.det_ne_zero_of_right_inverse (B := ((2 : K) * z0)⁻¹ • (Z + z0 • 1)) ?_
    rw [scatteringOfImpedance, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
      show Z + z0 • 1 - (Z - z0 • 1) = ((2 : K) * z0) • (1 : Matrix n n K) by module,
      smul_smul, inv_mul_cancel₀ h2z, one_smul]
  refine Matrix.toLin'.injective (LinearMap.ext fun I => ?_)
  simp only [Matrix.toLin'_apply]
  exact ((satisfiesScattering_scatteringOfImpedance_iff hz0 hZ _ I).1
    ((eq_impedanceOfScattering_mulVec_iff hdet _ I).1 rfl))

/-- Converting a scattering matrix to an impedance matrix and back returns it. -/
theorem scatteringOfImpedance_impedanceOfScattering [NeZero (2 : K)] {z0 : K} (hz0 : z0 ≠ 0)
    {S : Matrix n n K} (hS : (1 - S).det ≠ 0) :
    scatteringOfImpedance z0 (impedanceOfScattering z0 S) = S := by
  have hu : IsUnit (1 - S).det := isUnit_iff_ne_zero.2 hS
  have h2z : (2 : K) * z0 ≠ 0 := mul_ne_zero two_ne_zero hz0
  have hdet : (impedanceOfScattering z0 S + z0 • 1).det ≠ 0 := by
    refine Matrix.det_ne_zero_of_right_inverse (B := ((2 : K) * z0)⁻¹ • (1 - S)) ?_
    rw [impedanceOfScattering, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
      show z0 • (1 + S) + z0 • (1 : Matrix n n K) * (1 - S) = ((2 : K) * z0) • 1 by
        rw [Matrix.smul_mul, Matrix.one_mul]; module,
      smul_smul, inv_mul_cancel₀ h2z, one_smul]
  refine scattering_ext hz0 fun V I => ?_
  rw [satisfiesScattering_scatteringOfImpedance_iff hz0 hdet,
    eq_impedanceOfScattering_mulVec_iff hS]

end NPort

namespace TwoPort

variable {z0 : K} {S A B C M N : Matrix (Fin 2) (Fin 2) K}

/-- The port voltages `V` and currents `I` of a two-port (currents into the ports) **satisfy the
transmission matrix** `M = [[A, B], [C, D]]`: `(V₁, I₁) = M (V₂, -I₂)`, with the current at port 2
taken outward. -/
def SatisfiesABCD (M : Matrix (Fin 2) (Fin 2) K) (V I : Fin 2 → K) : Prop :=
  ![V 0, I 0] = M *ᵥ ![V 1, -I 1]

/-- The **cascade** of two two-port behaviours: port 2 of `P` is joined to port 1 of `Q`, at a
common voltage `v`, with the current `i` into `P`'s port 2 leaving through `Q`'s port 1. -/
def cascade (P Q : (Fin 2 → K) → (Fin 2 → K) → Prop) (V I : Fin 2 → K) : Prop :=
  ∃ v i : K, P ![V 0, v] ![I 0, i] ∧ Q ![v, V 1] ![-i, I 1]

/-- The **transmission (`ABCD`) matrix of a scattering matrix**, defined when `S₂₁ ≠ 0`:
`A = ((1 + S₁₁)(1 - S₂₂) + S₁₂ S₂₁) / (2 S₂₁)`,
`B = z0 ((1 + S₁₁)(1 + S₂₂) - S₁₂ S₂₁) / (2 S₂₁)`,
`C = ((1 - S₁₁)(1 - S₂₂) - S₁₂ S₂₁) / (2 S₂₁ z0)`,
`D = ((1 - S₁₁)(1 + S₂₂) + S₁₂ S₂₁) / (2 S₂₁)`. -/
@[expose] def toABCD (z0 : K) (S : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (2 * S 1 0)⁻¹ • !![(1 + S 0 0) * (1 - S 1 1) + S 0 1 * S 1 0,
      z0 * ((1 + S 0 0) * (1 + S 1 1) - S 0 1 * S 1 0);
    ((1 - S 0 0) * (1 - S 1 1) - S 0 1 * S 1 0) / z0,
      (1 - S 0 0) * (1 + S 1 1) + S 0 1 * S 1 0]

/-- The **scattering matrix of a transmission matrix** `M = [[A, B], [C, D]]`, defined when
`d = A + B / z0 + C z0 + D ≠ 0`: `S₁₁ = (A + B / z0 - C z0 - D) / d`, `S₁₂ = 2 (A D - B C) / d`,
`S₂₁ = 2 / d`, `S₂₂ = (-A + B / z0 - C z0 + D) / d`. -/
@[expose] def ofABCD (z0 : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1)⁻¹ •
    !![M 0 0 + M 0 1 / z0 - M 1 0 * z0 - M 1 1, 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0);
      2, -M 0 0 + M 0 1 / z0 - M 1 0 * z0 + M 1 1]

/-- The **transfer (`T`) matrix of a scattering matrix**, defined when `S₂₁ ≠ 0`:
`T = (1 / S₂₁) [[1, -S₂₂], [S₁₁, -(S₁₁ S₂₂ - S₁₂ S₂₁)]]`, obtained by solving `b = S a` for the
waves at port 1 in terms of those at port 2, `(a₁, b₁) = T (b₂, a₂)`. Its property proved here is
that cascading multiplies transfer matrices (`toTransfer_star`). -/
@[expose] def toTransfer (S : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (S 1 0)⁻¹ • !![1, -S 1 1; S 0 0, -(S 0 0 * S 1 1 - S 0 1 * S 1 0)]

/-- The **scattering matrix of a transfer matrix**, defined when `T₁₁ ≠ 0`:
`S = (1 / T₁₁) [[T₂₁, T₁₁ T₂₂ - T₁₂ T₂₁], [1, -T₁₂]]`. -/
@[expose] def ofTransfer (T : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  (T 0 0)⁻¹ • !![T 1 0, T 0 0 * T 1 1 - T 0 1 * T 1 0; 1, -T 0 1]

/-- The **Redheffer star product** of two scattering matrices, the scattering matrix of their
cascade, defined when the loop factor `1 - A₂₂ B₁₁` is nonzero:
`S₁₁ = A₁₁ + A₁₂ B₁₁ A₂₁ / (1 - A₂₂ B₁₁)`, `S₁₂ = A₁₂ B₁₂ / (1 - A₂₂ B₁₁)`,
`S₂₁ = B₂₁ A₂₁ / (1 - A₂₂ B₁₁)`, `S₂₂ = B₂₂ + B₂₁ A₂₂ B₁₂ / (1 - A₂₂ B₁₁)`. -/
@[expose] def star (A B : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![A 0 0 + A 0 1 * B 0 0 * A 1 0 / (1 - A 1 1 * B 0 0), A 0 1 * B 0 1 / (1 - A 1 1 * B 0 0);
    B 1 0 * A 1 0 / (1 - A 1 1 * B 0 0), B 1 1 + B 1 0 * A 1 1 * B 0 1 / (1 - A 1 1 * B 0 0)]

/-- The input reflection coefficient of a two-port **terminated** at port 2 by a load with
reflection coefficient `Γ`: `S₁₁ + S₁₂ S₂₁ Γ / (1 - S₂₂ Γ)`, the Möbius map
`Γ ↦ (S₁₁ + (S₁₂ S₂₁ - S₁₁ S₂₂) Γ) / (1 - S₂₂ Γ)`. -/
@[expose] def terminate (S : Matrix (Fin 2) (Fin 2) K) (Γ : K) : K :=
  S 0 0 + S 0 1 * S 1 0 * Γ / (1 - S 1 1 * Γ)

/-- **De-embedding**: the load reflection coefficient that `terminate S` maps to `Γ`, the inverse
Möbius map `Γ ↦ (Γ - S₁₁) / (S₁₂ S₂₁ + S₂₂ (Γ - S₁₁))`. -/
@[expose] def deembed (S : Matrix (Fin 2) (Fin 2) K) (Γ : K) : K :=
  (Γ - S 0 0) / (S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0))

private theorem satisfiesScattering_iff {V I : Fin 2 → K} :
    SatisfiesScattering z0 S V I ↔
      V 0 - z0 * I 0 = S 0 0 * (V 0 + z0 * I 0) + S 0 1 * (V 1 + z0 * I 1) ∧
      V 1 - z0 * I 1 = S 1 0 * (V 0 + z0 * I 0) + S 1 1 * (V 1 + z0 * I 1) := by
  simp [SatisfiesScattering, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private theorem satisfiesABCD_iff {V I : Fin 2 → K} :
    SatisfiesABCD M V I ↔
      V 0 = M 0 0 * V 1 - M 0 1 * I 1 ∧ I 0 = M 1 0 * V 1 - M 1 1 * I 1 := by
  simp [SatisfiesABCD, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, sub_eq_add_neg]

/-- A two-port behaviour has at most one transmission matrix. -/
private theorem abcd_ext (h : ∀ V I, SatisfiesABCD M V I ↔ SatisfiesABCD N V I) : M = N := by
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  simp only [Matrix.toLin'_apply]
  have hx : ![x 0, -(-x 1)] = x := by ext i; fin_cases i <;> simp
  have hM := (h ![(M *ᵥ x) 0, x 0] ![(M *ᵥ x) 1, -x 1]).1 (by
    simp only [SatisfiesABCD, Matrix.cons_val_zero, Matrix.cons_val_one, hx]
    ext i; fin_cases i <;> simp)
  simp only [SatisfiesABCD, Matrix.cons_val_zero, Matrix.cons_val_one, hx] at hM
  rw [← hM]
  ext i; fin_cases i <;> simp

/-- A scattering matrix with `S₂₁ ≠ 0` satisfies its transmission matrix (one direction). -/
private theorem satisfiesABCD_toABCD_of [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hS : S 1 0 ≠ 0)
    {V I : Fin 2 → K} (h : SatisfiesScattering z0 S V I) : SatisfiesABCD (toABCD z0 S) V I := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨h1, h2'⟩ := satisfiesScattering_iff.1 h
  rw [satisfiesABCD_iff]
  simp only [toABCD, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    smul_eq_mul]
  constructor
  · linear_combination (norm := skip) (1 / 2 : K) * h1 - (1 + S 0 0) / (2 * S 1 0) * h2'
    field_simp
    ring
  · linear_combination (norm := skip)
      (-1 / (2 * z0)) * h1 - (1 - S 0 0) / (2 * S 1 0 * z0) * h2'
    field_simp
    ring

/-- A two-port satisfying a transmission matrix with `A + B / z0 + C z0 + D ≠ 0` satisfies its
scattering matrix (one direction). -/
private theorem satisfiesScattering_ofABCD_of (hz0 : z0 ≠ 0)
    (hM : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 ≠ 0) {V I : Fin 2 → K}
    (h : SatisfiesABCD M V I) : SatisfiesScattering z0 (ofABCD z0 M) V I := by
  obtain ⟨h1, h2⟩ := satisfiesABCD_iff.1 h
  rw [satisfiesScattering_iff]
  simp only [ofABCD, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    smul_eq_mul]
  generalize hΔ : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 = Δ at hM ⊢
  constructor
  · linear_combination (norm := skip)
      (1 - Δ⁻¹ * (M 0 0 + M 0 1 / z0 - M 1 0 * z0 - M 1 1)) * h1 -
        z0 * (1 + Δ⁻¹ * (M 0 0 + M 0 1 / z0 - M 1 0 * z0 - M 1 1)) * h2
    field_simp
    subst hΔ
    field_simp
    ring
  · linear_combination (norm := skip) (-(Δ⁻¹ * 2)) * h1 - Δ⁻¹ * 2 * z0 * h2
    field_simp
    subst hΔ
    field_simp
    ring

/-- The sum `A + B / z0 + C z0 + D` of `toABCD z0 S` is `2 / S₂₁`. -/
private theorem toABCD_delta [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hS : S 1 0 ≠ 0) :
    toABCD z0 S 0 0 + toABCD z0 S 0 1 / z0 + toABCD z0 S 1 0 * z0 + toABCD z0 S 1 1 =
      2 / S 1 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [toABCD, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    smul_eq_mul]
  field_simp
  ring

/-- Converting a scattering matrix with `S₂₁ ≠ 0` to its transmission matrix and back returns
it. -/
theorem ofABCD_toABCD [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hS : S 1 0 ≠ 0) :
    ofABCD z0 (toABCD z0 S) = S := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [ofABCD, toABCD_delta hz0 hS]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toABCD] <;> field_simp <;> ring

/-- Converting a transmission matrix with `A + B / z0 + C z0 + D ≠ 0` to its scattering matrix
and back returns it. -/
theorem toABCD_ofABCD [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    (hM : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 ≠ 0) : toABCD z0 (ofABCD z0 M) = M := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [toABCD, ofABCD, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    generalize hΔ : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 = Δ at hM ⊢
    field_simp
    subst hΔ
    field_simp
    ring

/-- **`S → ABCD`**: when `S₂₁ ≠ 0`, `toABCD z0 S` describes the same port behaviour as `S`. -/
theorem satisfiesABCD_toABCD_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hS : S 1 0 ≠ 0)
    (V I : Fin 2 → K) : SatisfiesABCD (toABCD z0 S) V I ↔ SatisfiesScattering z0 S V I := by
  refine ⟨fun h => ?_, satisfiesABCD_toABCD_of hz0 hS⟩
  have hΔ := toABCD_delta hz0 hS
  have := satisfiesScattering_ofABCD_of hz0
    (by rw [hΔ]; exact div_ne_zero two_ne_zero hS) h
  rwa [ofABCD_toABCD hz0 hS] at this

/-- **`ABCD → S`**: when `A + B / z0 + C z0 + D ≠ 0`, `ofABCD z0 M` describes the same port
behaviour as `M`. -/
theorem satisfiesScattering_ofABCD_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    (hM : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesScattering z0 (ofABCD z0 M) V I ↔ SatisfiesABCD M V I := by
  have hS : ofABCD z0 M 1 0 ≠ 0 := by
    simp only [ofABCD, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hM) two_ne_zero
  rw [← satisfiesABCD_toABCD_iff hz0 hS, toABCD_ofABCD hz0 hM]

/-- **The `ABCD` matrix of a cascade is the product** of the stages' matrices. -/
theorem satisfiesABCD_mul_iff (V I : Fin 2 → K) :
    SatisfiesABCD (M * N) V I ↔ cascade (SatisfiesABCD M) (SatisfiesABCD N) V I := by
  simp only [cascade, satisfiesABCD_iff, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨N 0 0 * V 1 - N 0 1 * I 1, -(N 1 0 * V 1 - N 1 1 * I 1), ⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · ring
    · ring
  · rintro ⟨v, i, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linear_combination h1 + M 0 0 * h3 + M 0 1 * h4,
      by linear_combination h2 + M 1 0 * h3 + M 1 1 * h4⟩

/-- **The scattering matrix of a cascade is the Redheffer star product**, when the loop factor
`1 - A₂₂ B₁₁` is nonzero. -/
theorem satisfiesScattering_star_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesScattering z0 (star A B) V I ↔
      cascade (SatisfiesScattering z0 A) (SatisfiesScattering z0 B) V I := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [cascade, satisfiesScattering_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    star, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one]
  generalize hD : 1 - A 1 1 * B 0 0 = d at hd ⊢
  constructor
  · rintro ⟨h1, h2'⟩
    -- `y`, the wave entering `B` at the junction, and `x`, the wave entering `A` there
    refine ⟨((B 0 0 * ((A 1 0 * (V 0 + z0 * I 0) + A 1 1 * B 0 1 * (V 1 + z0 * I 1)) / d) +
          B 0 1 * (V 1 + z0 * I 1)) +
        (A 1 0 * (V 0 + z0 * I 0) + A 1 1 * B 0 1 * (V 1 + z0 * I 1)) / d) / 2,
      ((B 0 0 * ((A 1 0 * (V 0 + z0 * I 0) + A 1 1 * B 0 1 * (V 1 + z0 * I 1)) / d) +
          B 0 1 * (V 1 + z0 * I 1)) -
        (A 1 0 * (V 0 + z0 * I 0) + A 1 1 * B 0 1 * (V 1 + z0 * I 1)) / d) / (2 * z0),
      ⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination (norm := skip) h1
      field_simp
      subst hD
      ring
    · field_simp
      subst hD
      ring
    · field_simp
      subst hD
      ring
    · linear_combination (norm := skip) h2'
      field_simp
      subst hD
      ring
  · rintro ⟨v, i, ⟨hA1, hA2⟩, hB1, hB2⟩
    constructor
    · linear_combination (norm := skip)
        hA1 + A 0 1 / d * hB1 + A 0 1 * B 0 0 / d * hA2
      field_simp
      subst hD
      ring
    · linear_combination (norm := skip)
        hB2 + B 1 0 / d * (hA2 + A 1 1 * hB1)
      field_simp
      subst hD
      ring

private theorem star_one_zero_ne_zero (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : star A B 1 0 ≠ 0 := by
  simp only [star, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
  exact div_ne_zero (mul_ne_zero hB hA) hd

/-- **Cascade in `ABCD` form**: the transmission matrix of `star A B` is the product of those of `A`
and `B`. -/
theorem toABCD_star [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : toABCD z0 (star A B) = toABCD z0 A * toABCD z0 B := by
  refine abcd_ext fun V I => ?_
  rw [satisfiesABCD_toABCD_iff hz0 (star_one_zero_ne_zero hA hB hd),
    satisfiesScattering_star_iff hz0 hd, satisfiesABCD_mul_iff]
  simp only [cascade, satisfiesABCD_toABCD_iff hz0 hA, satisfiesABCD_toABCD_iff hz0 hB]

/-- The star product is the `ABCD` product converted back. -/
theorem star_eq_ofABCD_mul [NeZero (2 : K)] (hz0 : z0 ≠ 0) (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : star A B = ofABCD z0 (toABCD z0 A * toABCD z0 B) := by
  rw [← toABCD_star hz0 hA hB hd, ofABCD_toABCD hz0 (star_one_zero_ne_zero hA hB hd)]

/-- Converting a scattering matrix with `S₂₁ ≠ 0` to its transfer matrix and back returns it. -/
theorem ofTransfer_toTransfer (hS : S 1 0 ≠ 0) : ofTransfer (toTransfer S) = S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [ofTransfer, toTransfer, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    field_simp
    first | done | ring

/-- **Cascade in `T` form**: the transfer matrix of `star A B` is the product of those of `A` and
`B`. -/
theorem toTransfer_star (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0) (hd : 1 - A 1 1 * B 0 0 ≠ 0) :
    toTransfer (star A B) = toTransfer A * toTransfer B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toTransfer, star, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The star product is the `T` product converted back. -/
theorem star_eq_ofTransfer_mul (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hd : 1 - A 1 1 * B 0 0 ≠ 0) : star A B = ofTransfer (toTransfer A * toTransfer B) := by
  rw [← toTransfer_star hA hB hd, ofTransfer_toTransfer (star_one_zero_ne_zero hA hB hd)]

/-- **Associativity of the star product** where the three loop factors are nonzero. (The fourth,
`1 - A₂₂ (star B C)₁₁`, is then nonzero too.) -/
theorem star_assoc (hAB : 1 - A 1 1 * B 0 0 ≠ 0) (hBC : 1 - B 1 1 * C 0 0 ≠ 0)
    (hABC : 1 - star A B 1 1 * C 0 0 ≠ 0) : star (star A B) C = star A (star B C) := by
  have e1 : 1 - (B 1 1 + B 1 0 * A 1 1 * B 0 1 / (1 - A 1 1 * B 0 0)) * C 0 0 =
      (1 - A 1 1 * B 0 0 - B 1 1 * C 0 0 +
        A 1 1 * C 0 0 * (B 0 0 * B 1 1 - B 0 1 * B 1 0)) /
        (1 - A 1 1 * B 0 0) := by
    generalize hd : 1 - A 1 1 * B 0 0 = d at hAB ⊢
    field_simp
    subst hd
    ring
  have e2 : 1 - A 1 1 * (B 0 0 + B 0 1 * C 0 0 * B 1 0 / (1 - B 1 1 * C 0 0)) =
      (1 - A 1 1 * B 0 0 - B 1 1 * C 0 0 +
        A 1 1 * C 0 0 * (B 0 0 * B 1 1 - B 0 1 * B 1 0)) /
        (1 - B 1 1 * C 0 0) := by
    generalize hd : 1 - B 1 1 * C 0 0 = d at hBC ⊢
    field_simp
    subst hd
    ring
  have hD : 1 - A 1 1 * B 0 0 - B 1 1 * C 0 0 +
      A 1 1 * C 0 0 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) ≠ 0 := by
    have h := hABC
    simp only [star, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.isValue] at h
    rw [e1] at h
    exact (div_ne_zero_iff.1 h).1
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [star, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue]
    simp only [e1, e2]
    generalize h3 : 1 - A 1 1 * B 0 0 - B 1 1 * C 0 0 +
        A 1 1 * C 0 0 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) = d3 at hD ⊢
    generalize h1 : 1 - A 1 1 * B 0 0 = d1 at hAB ⊢
    generalize h2 : 1 - B 1 1 * C 0 0 = d2 at hBC ⊢
    field_simp
    first | done | (subst h1 h2 h3; ring)

/-- **Termination**: loading port 2 by `Γ` (`a₂ = Γ b₂`) leaves the one-port with reflection
coefficient `terminate S Γ` at port 1, when `1 - S₂₂ Γ ≠ 0`. -/
theorem satisfiesScattering_terminate_iff [NeZero (2 : K)] (hz0 : z0 ≠ 0)
    {Γ : K} (hΓ : 1 - S 1 1 * Γ ≠ 0) (V I : K) :
    (∃ v i : K, SatisfiesScattering z0 S ![V, v] ![I, i] ∧ v + z0 * i = Γ * (v - z0 * i)) ↔
      V - z0 * I = terminate S Γ * (V + z0 * I) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [satisfiesScattering_iff, Matrix.cons_val_zero, Matrix.cons_val_one, terminate]
  generalize hD : 1 - S 1 1 * Γ = d at hΓ ⊢
  constructor
  · rintro ⟨v, i, ⟨h1, h2'⟩, hL⟩
    linear_combination (norm := skip) h1 + S 0 1 * hL + S 0 1 * Γ / d * (h2' + S 1 1 * hL)
    field_simp
    subst hD
    ring
  · intro h
    refine ⟨(Γ * (S 1 0 * (V + z0 * I) / d) + S 1 0 * (V + z0 * I) / d) / 2,
      (Γ * (S 1 0 * (V + z0 * I) / d) - S 1 0 * (V + z0 * I) / d) / (2 * z0), ⟨?_, ?_⟩, ?_⟩
    · linear_combination (norm := skip) h
      field_simp
      subst hD
      ring
    · field_simp
      subst hD
      ring
    · field_simp
      ring

/-- De-embedding inverts termination: `deembed S (terminate S Γ) = Γ` when `S₁₂ S₂₁ ≠ 0` and
`1 - S₂₂ Γ ≠ 0`. -/
theorem deembed_terminate (hS : S 0 1 * S 1 0 ≠ 0) {Γ : K} (hΓ : 1 - S 1 1 * Γ ≠ 0) :
    deembed S (terminate S Γ) = Γ := by
  obtain ⟨h01, h10⟩ := mul_ne_zero_iff.1 hS
  simp only [deembed, terminate]
  generalize hD : 1 - S 1 1 * Γ = d at hΓ ⊢
  have e : S 0 1 * S 1 0 + S 1 1 * (S 0 0 + S 0 1 * S 1 0 * Γ / d - S 0 0) =
      S 0 1 * S 1 0 / d := by
    field_simp
    subst hD
    ring
  rw [e]
  field_simp
  ring

/-- Termination inverts de-embedding: `terminate S (deembed S Γ) = Γ` when `S₁₂ S₂₁ ≠ 0` and the
denominator `S₁₂ S₂₁ + S₂₂ (Γ - S₁₁)` of `deembed S Γ` is nonzero. -/
theorem terminate_deembed (hS : S 0 1 * S 1 0 ≠ 0) {Γ : K}
    (hΓ : S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0) ≠ 0) : terminate S (deembed S Γ) = Γ := by
  obtain ⟨h01, h10⟩ := mul_ne_zero_iff.1 hS
  simp only [deembed, terminate]
  generalize hD : S 0 1 * S 1 0 + S 1 1 * (Γ - S 0 0) = d at hΓ ⊢
  have e : 1 - S 1 1 * ((Γ - S 0 0) / d) = S 0 1 * S 1 0 / d := by
    field_simp
    subst hD
    ring
  rw [e]
  field_simp
  ring

end TwoPort

end Cslib.Electrical
