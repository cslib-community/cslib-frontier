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

/-!
# Port parameters: impedance, admittance, hybrid and transmission relations

A port behaviour is a relation between the port voltages `V` and the port currents `I`, each
current flowing **into** its port; this file treats linear behaviours described by a matrix, with
entries in any field `K` (the reals for the DC semantics of
`CslibFrontier.Languages.Electrical.Port`, the rationals for exact computation, the complex
numbers at one frequency).

* **Impedance** `V = Z I` (`Cslib.Electrical.SatisfiesImpedance`) and **admittance** `I = Y V`
  (`Cslib.Electrical.SatisfiesAdmittance`), for any number of ports. `Y = Z⁻¹` when `det Z` is a
  unit (`satisfiesAdmittance_inv_iff`), and a behaviour has at most one impedance matrix and at
  most one admittance matrix (`impedance_ext`, `admittance_ext`); a two-port behaviour has at
  most one transmission matrix (`TwoPort.abcd_ext`).
* **Series and parallel connections** of two behaviours with the same ports
  (`Cslib.Electrical.seriesConn`, `Cslib.Electrical.parallelConn`). In a series connection both
  behaviours carry the port current `I` and their voltages add; in a parallel connection both see
  the port voltage `V` and their currents add. Impedances add in series and admittances in
  parallel (`seriesConn_satisfiesImpedance_iff`, `parallelConn_satisfiesAdmittance_iff`).
  Physically wiring two networks in series or parallel gives these connections only when each
  network's port currents stay paired (the current entering one terminal of a port leaves by the
  other), which is **Brune's condition**: the definitions build it in, so a physical connection
  that violates it is not a `seriesConn`. The tests show such a wiring, where `Z₁ + Z₂` is wrong.
* **Two-ports** (`Fin 2`; the engineering index `Z₁₂` is `Z 0 1`): the **hybrid** relation
  `(V₁, I₂) = H (I₁, V₂)` (`Cslib.Electrical.TwoPort.SatisfiesHybrid`) and the **transmission**
  relation `(V₁, I₁) = M (V₂, -I₂)` with `M = [[A, B], [C, D]]`
  (`Cslib.Electrical.TwoPort.SatisfiesABCD`), with the current at port 2 taken outward.
* **Conversions**, each an equivalence of relations under its invertibility hypothesis:
  `Z → ABCD` when `Z₂₁ ≠ 0`, `ABCD → Z` when `C ≠ 0`, `Y → ABCD` when `Y₂₁ ≠ 0`,
  `ABCD → Y` when `B ≠ 0`, and `Z ↔ H` when `Z₂₂ ≠ 0` (respectively `H₂₂ ≠ 0`). The hypothesis
  `Z₂₁ ≠ 0` cannot be dropped: an impedance behaviour with `Z₂₁ = 0` has no transmission matrix
  (`TwoPort.not_satisfiesABCD_iff_of_impedance`).
* **Cascade** (`Cslib.Electrical.TwoPort.cascade`): port 2 of one behaviour is joined to port 1
  of the next. The transmission matrix of a cascade is the product of the stages' matrices
  (`TwoPort.satisfiesABCD_mul_iff`). Loading is included: the second stage's input is whatever
  current it draws, not an open circuit.

`SatisfiesABCD`, `satisfiesABCD_iff`, `cascade` and the product theorem are shared with the
scattering parameters of `CslibFrontier.Languages.Electrical.Scattering`, which imports this file
for them.

## Main definitions

* `Cslib.Electrical.SatisfiesImpedance`, `Cslib.Electrical.SatisfiesAdmittance`,
  `Cslib.Electrical.seriesConn`, `Cslib.Electrical.parallelConn`.
* `Cslib.Electrical.TwoPort.SatisfiesHybrid`, `Cslib.Electrical.TwoPort.SatisfiesABCD`,
  `Cslib.Electrical.TwoPort.cascade`.
* `TwoPort.abcdOfImpedance`, `TwoPort.impedanceOfABCD`, `TwoPort.abcdOfAdmittance`,
  `TwoPort.admittanceOfABCD`, `TwoPort.hybridOfImpedance`, `TwoPort.impedanceOfHybrid`.

## Main results

* `satisfiesAdmittance_inv_iff`, `impedance_ext`, `admittance_ext`, `TwoPort.abcd_ext`.
* `seriesConn_satisfiesImpedance_iff`, `parallelConn_satisfiesAdmittance_iff`.
* `impedance_eq_add_of_le`, `admittance_eq_add_of_le`: a behaviour with a matrix that is
  contained in the series (parallel) connection of behaviours with matrices has their sum.
* `TwoPort.satisfiesABCD_abcdOfImpedance_iff`, `TwoPort.satisfiesImpedance_impedanceOfABCD_iff`,
  `TwoPort.satisfiesABCD_abcdOfAdmittance_iff`,
  `TwoPort.satisfiesAdmittance_admittanceOfABCD_iff`,
  `TwoPort.satisfiesHybrid_hybridOfImpedance_iff`,
  `TwoPort.satisfiesImpedance_impedanceOfHybrid_iff`,
  `TwoPort.not_satisfiesABCD_iff_of_impedance`.
* `TwoPort.satisfiesABCD_iff`: the transmission relation entry by entry.
* `TwoPort.satisfiesABCD_mul_iff`: the cascade product theorem.

## References

* [DesoerKuh1969], Ch. 17. A two-port is a four-terminal network whose two currents at each
  port are equal and opposite (§2, Eq. 2.1, pp. 715–716), each port current entering the
  two-port (p. 746). The impedance and admittance matrices are §5.1 (p. 735) and §5.2 (p. 738),
  with `Z = Y⁻¹` when the inverse exists (Eq. 5.7, p. 741; `satisfiesAdmittance_inv_iff`). The
  hybrid matrix is §6.1, Eq. 6.2a (pp. 744–745), and the transmission matrix §6.2, Eq. 6.7
  (p. 746), with `-I₂` the current leaving port 2. The conversions are Table 17.1 (p. 747); the
  book does not list their denominators as conditions, and states them here as the hypotheses.
  The cascade product is §6.2, Eqs. 6.8–6.9 (pp. 746–748). The book does not treat series and
  parallel connections of two-ports.

The proofs do not follow a source.
-/

public section

open Matrix

namespace Cslib.Electrical

variable {K : Type*} [Field K]

section NPort

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The port voltages `V` and currents `I` (each into its port) **satisfy the impedance matrix**
`Z`: `V = Z I`. -/
@[expose] def SatisfiesImpedance (Z : Matrix n n K) (V I : n → K) : Prop :=
  V = Z *ᵥ I

omit [DecidableEq n] in
/-- The port voltages `V` and currents `I` **satisfy the admittance matrix** `Y`: `I = Y V`. -/
@[expose] def SatisfiesAdmittance (Y : Matrix n n K) (V I : n → K) : Prop :=
  I = Y *ᵥ V

/-- The admittance matrix of a behaviour with an invertible impedance matrix is its inverse. -/
theorem satisfiesAdmittance_inv_iff {Z : Matrix n n K} (hZ : IsUnit Z.det) (V I : n → K) :
    SatisfiesAdmittance Z⁻¹ V I ↔ SatisfiesImpedance Z V I := by
  unfold SatisfiesAdmittance SatisfiesImpedance
  constructor
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv _ hZ, one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, nonsing_inv_mul _ hZ, one_mulVec]

omit [DecidableEq n] in
/-- A port behaviour has at most one impedance matrix. -/
theorem impedance_ext {Z Z' : Matrix n n K}
    (h : ∀ V I, SatisfiesImpedance Z V I ↔ SatisfiesImpedance Z' V I) : Z = Z' := by
  classical
  refine Matrix.mulVecLin_injective (LinearMap.ext fun I => ?_)
  simp only [Matrix.mulVecLin_apply]
  exact (h (Z *ᵥ I) I).1 rfl

omit [DecidableEq n] in
/-- A port behaviour has at most one admittance matrix. -/
theorem admittance_ext {Y Y' : Matrix n n K}
    (h : ∀ V I, SatisfiesAdmittance Y V I ↔ SatisfiesAdmittance Y' V I) : Y = Y' :=
  impedance_ext fun I V => h V I

omit [Fintype n] [DecidableEq n] in
/-- The **series connection** of two behaviours with the same ports: both carry the port
currents `I`, and the port voltages are the sums `V = V₁ + V₂`. -/
@[expose] def seriesConn (P Q : (n → K) → (n → K) → Prop) (V I : n → K) : Prop :=
  ∃ V₁ V₂, P V₁ I ∧ Q V₂ I ∧ V = V₁ + V₂

omit [Fintype n] [DecidableEq n] in
/-- The **parallel connection** of two behaviours with the same ports: both see the port
voltages `V`, and the port currents are the sums `I = I₁ + I₂`. -/
@[expose] def parallelConn (P Q : (n → K) → (n → K) → Prop) (V I : n → K) : Prop :=
  ∃ I₁ I₂, P V I₁ ∧ Q V I₂ ∧ I = I₁ + I₂

omit [DecidableEq n] in
/-- **Impedances add in series.** -/
theorem seriesConn_satisfiesImpedance_iff (Z₁ Z₂ : Matrix n n K) (V I : n → K) :
    seriesConn (SatisfiesImpedance Z₁) (SatisfiesImpedance Z₂) V I ↔
      SatisfiesImpedance (Z₁ + Z₂) V I := by
  unfold seriesConn SatisfiesImpedance
  constructor
  · rintro ⟨V₁, V₂, rfl, rfl, rfl⟩
    rw [add_mulVec]
  · rintro rfl
    exact ⟨_, _, rfl, rfl, add_mulVec _ _ _⟩

omit [DecidableEq n] in
/-- **Admittances add in parallel.** -/
theorem parallelConn_satisfiesAdmittance_iff (Y₁ Y₂ : Matrix n n K) (V I : n → K) :
    parallelConn (SatisfiesAdmittance Y₁) (SatisfiesAdmittance Y₂) V I ↔
      SatisfiesAdmittance (Y₁ + Y₂) V I := by
  unfold parallelConn SatisfiesAdmittance
  constructor
  · rintro ⟨I₁, I₂, rfl, rfl, rfl⟩
    rw [add_mulVec]
  · rintro rfl
    exact ⟨_, _, rfl, rfl, add_mulVec _ _ _⟩

omit [DecidableEq n] in
/-- **Impedances add when the behaviour is contained in the series connection.** If a behaviour
with impedance matrix `Z` is contained in the series connection of behaviours with impedance
matrices `ZA` and `ZB`, then `Z = ZA + ZB`. -/
theorem impedance_eq_add_of_le {Z ZA ZB : Matrix n n K} {R P Q : (n → K) → (n → K) → Prop}
    (hR : ∀ V I, R V I ↔ SatisfiesImpedance Z V I) (hP : ∀ V I, P V I ↔ SatisfiesImpedance ZA V I)
    (hQ : ∀ V I, Q V I ↔ SatisfiesImpedance ZB V I) (hle : ∀ V I, R V I → seriesConn P Q V I) :
    Z = ZA + ZB := by
  classical
  have hP' : P = SatisfiesImpedance ZA := funext fun V => funext fun I => propext (hP V I)
  have hQ' : Q = SatisfiesImpedance ZB := funext fun V => funext fun I => propext (hQ V I)
  refine Matrix.mulVecLin_injective (LinearMap.ext fun I => ?_)
  simp only [Matrix.mulVecLin_apply]
  have := hle (Z *ᵥ I) I ((hR _ _).2 rfl)
  rw [hP', hQ', seriesConn_satisfiesImpedance_iff] at this
  exact this

omit [DecidableEq n] in
/-- **Admittances add when the behaviour is contained in the parallel connection.** If a
behaviour with admittance matrix `Y` is contained in the parallel connection of behaviours with
admittance matrices `YA` and `YB`, then `Y = YA + YB`. -/
theorem admittance_eq_add_of_le {Y YA YB : Matrix n n K} {R P Q : (n → K) → (n → K) → Prop}
    (hR : ∀ V I, R V I ↔ SatisfiesAdmittance Y V I)
    (hP : ∀ V I, P V I ↔ SatisfiesAdmittance YA V I)
    (hQ : ∀ V I, Q V I ↔ SatisfiesAdmittance YB V I) (hle : ∀ V I, R V I → parallelConn P Q V I) :
    Y = YA + YB :=
  impedance_eq_add_of_le (R := fun I V => R V I) (P := fun I V => P V I) (Q := fun I V => Q V I)
    (fun I V => hR V I) (fun I V => hP V I) (fun I V => hQ V I) (fun I V => hle V I)

end NPort

namespace TwoPort

variable {M N Z Y H : Matrix (Fin 2) (Fin 2) K}

/-- The port voltages `V` and currents `I` of a two-port **satisfy the hybrid matrix** `H`:
`(V₁, I₂) = H (I₁, V₂)`. -/
@[expose] def SatisfiesHybrid (H : Matrix (Fin 2) (Fin 2) K) (V I : Fin 2 → K) : Prop :=
  ![V 0, I 1] = H *ᵥ ![I 0, V 1]

/-- The port voltages `V` and currents `I` of a two-port (currents into the ports) **satisfy the
transmission matrix** `M = [[A, B], [C, D]]`: `(V₁, I₁) = M (V₂, -I₂)`, with the current at port 2
taken outward. -/
@[expose] def SatisfiesABCD (M : Matrix (Fin 2) (Fin 2) K) (V I : Fin 2 → K) : Prop :=
  ![V 0, I 0] = M *ᵥ ![V 1, -I 1]

/-- The **cascade** of two two-port behaviours: port 2 of `P` is joined to port 1 of `Q`, at a
common voltage `v`, with the current `i` into `P`'s port 2 leaving through `Q`'s port 1. -/
@[expose] def cascade (P Q : (Fin 2 → K) → (Fin 2 → K) → Prop) (V I : Fin 2 → K) : Prop :=
  ∃ v i : K, P ![V 0, v] ![I 0, i] ∧ Q ![v, V 1] ![-i, I 1]

/-- The transmission matrix of an impedance matrix, defined when `Z₂₁ ≠ 0`:
`[[Z₁₁, det Z], [1, Z₂₂]] / Z₂₁`. -/
@[expose] def abcdOfImpedance (Z : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![Z 0 0 / Z 1 0, Z.det / Z 1 0; 1 / Z 1 0, Z 1 1 / Z 1 0]

/-- The impedance matrix of a transmission matrix, defined when `C ≠ 0`:
`[[A, det M], [1, D]] / C`. -/
@[expose] def impedanceOfABCD (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 0 0 / M 1 0, M.det / M 1 0; 1 / M 1 0, M 1 1 / M 1 0]

/-- The transmission matrix of an admittance matrix, defined when `Y₂₁ ≠ 0`:
`-[[Y₂₂, 1], [det Y, Y₁₁]] / Y₂₁`. -/
@[expose] def abcdOfAdmittance (Y : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![-(Y 1 1 / Y 1 0), -(1 / Y 1 0); -(Y.det / Y 1 0), -(Y 0 0 / Y 1 0)]

/-- The admittance matrix of a transmission matrix, defined when `B ≠ 0`:
`[[D, -det M], [-1, A]] / B`. -/
@[expose] def admittanceOfABCD (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 1 1 / M 0 1, -(M.det / M 0 1); -(1 / M 0 1), M 0 0 / M 0 1]

/-- The hybrid matrix of an impedance matrix, defined when `Z₂₂ ≠ 0`:
`[[det Z, Z₁₂], [-Z₂₁, 1]] / Z₂₂`. -/
@[expose] def hybridOfImpedance (Z : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![Z.det / Z 1 1, Z 0 1 / Z 1 1; -(Z 1 0 / Z 1 1), 1 / Z 1 1]

/-- The impedance matrix of a hybrid matrix, defined when `H₂₂ ≠ 0`; the same formula as
`hybridOfImpedance`: `[[det H, H₁₂], [-H₂₁, 1]] / H₂₂`. -/
@[expose] def impedanceOfHybrid (H : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  hybridOfImpedance H

private theorem satisfiesImpedance_iff {V I : Fin 2 → K} :
    SatisfiesImpedance Z V I ↔
      V 0 = Z 0 0 * I 0 + Z 0 1 * I 1 ∧ V 1 = Z 1 0 * I 0 + Z 1 1 * I 1 := by
  simp [SatisfiesImpedance, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private theorem satisfiesAdmittance_iff {V I : Fin 2 → K} :
    SatisfiesAdmittance Y V I ↔
      I 0 = Y 0 0 * V 0 + Y 0 1 * V 1 ∧ I 1 = Y 1 0 * V 0 + Y 1 1 * V 1 := by
  simp [SatisfiesAdmittance, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private theorem satisfiesHybrid_iff {V I : Fin 2 → K} :
    SatisfiesHybrid H V I ↔
      V 0 = H 0 0 * I 0 + H 0 1 * V 1 ∧ I 1 = H 1 0 * I 0 + H 1 1 * V 1 := by
  simp [SatisfiesHybrid, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The transmission relation entry by entry: `V₁ = A V₂ - B I₂` and `I₁ = C V₂ - D I₂`. -/
theorem satisfiesABCD_iff {V I : Fin 2 → K} :
    SatisfiesABCD M V I ↔
      V 0 = M 0 0 * V 1 - M 0 1 * I 1 ∧ I 0 = M 1 0 * V 1 - M 1 1 * I 1 := by
  simp [SatisfiesABCD, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, sub_eq_add_neg]

/-- A two-port behaviour has at most one transmission matrix. -/
theorem abcd_ext (h : ∀ V I, SatisfiesABCD M V I ↔ SatisfiesABCD N V I) : M = N := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x => ?_)
  simp only [Matrix.mulVecLin_apply]
  have hx : ![x 0, -(-x 1)] = x := by ext i; fin_cases i <;> simp
  have hM := (h ![(M *ᵥ x) 0, x 0] ![(M *ᵥ x) 1, -x 1]).1 (by
    simp only [SatisfiesABCD, Matrix.cons_val_zero, Matrix.cons_val_one, hx]
    ext i; fin_cases i <;> simp)
  simp only [SatisfiesABCD, Matrix.cons_val_zero, Matrix.cons_val_one, hx] at hM
  rw [← hM]
  ext i; fin_cases i <;> simp

/-- **Impedance to transmission parameters**, when `Z₂₁ ≠ 0`. -/
theorem satisfiesABCD_abcdOfImpedance_iff (hZ : Z 1 0 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesABCD (abcdOfImpedance Z) V I ↔ SatisfiesImpedance Z V I := by
  simp only [satisfiesABCD_iff, satisfiesImpedance_iff, abcdOfImpedance, det_fin_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring

/-- **Transmission to impedance parameters**, when `C ≠ 0`. -/
theorem satisfiesImpedance_impedanceOfABCD_iff (hM : M 1 0 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesImpedance (impedanceOfABCD M) V I ↔ SatisfiesABCD M V I := by
  simp only [satisfiesABCD_iff, satisfiesImpedance_iff, impedanceOfABCD, det_fin_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring

/-- **Admittance to transmission parameters**, when `Y₂₁ ≠ 0`. -/
theorem satisfiesABCD_abcdOfAdmittance_iff (hY : Y 1 0 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesABCD (abcdOfAdmittance Y) V I ↔ SatisfiesAdmittance Y V I := by
  simp only [satisfiesABCD_iff, satisfiesAdmittance_iff, abcdOfAdmittance, det_fin_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h1]; field_simp; ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h2]; field_simp; ring
    · rw [h1, h2]; field_simp; ring

/-- **Transmission to admittance parameters**, when `B ≠ 0`. -/
theorem satisfiesAdmittance_admittanceOfABCD_iff (hM : M 0 1 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesAdmittance (admittanceOfABCD M) V I ↔ SatisfiesABCD M V I := by
  simp only [satisfiesABCD_iff, satisfiesAdmittance_iff, admittanceOfABCD, det_fin_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h2]; field_simp; ring
    · rw [h1, h2]; field_simp; ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h1]; field_simp; ring

/-- **Impedance to hybrid parameters**, when `Z₂₂ ≠ 0`. -/
theorem satisfiesHybrid_hybridOfImpedance_iff (hZ : Z 1 1 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesHybrid (hybridOfImpedance Z) V I ↔ SatisfiesImpedance Z V I := by
  simp only [satisfiesHybrid_iff, satisfiesImpedance_iff, hybridOfImpedance, det_fin_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring

/-- **Hybrid to impedance parameters**, when `H₂₂ ≠ 0`. -/
theorem satisfiesImpedance_impedanceOfHybrid_iff (hH : H 1 1 ≠ 0) (V I : Fin 2 → K) :
    SatisfiesImpedance (impedanceOfHybrid H) V I ↔ SatisfiesHybrid H V I := by
  simp only [satisfiesHybrid_iff, satisfiesImpedance_iff, impedanceOfHybrid, hybridOfImpedance,
    det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp; ring
    · rw [h2]; field_simp; ring

/-- **The hypothesis `Z₂₁ ≠ 0` is needed.** An impedance behaviour with `Z₂₁ = 0` has no
transmission matrix: it fixes `V₂ = Z₂₂ I₂`, while every transmission relation allows every pair
`(V₂, I₂)`. -/
theorem not_satisfiesABCD_iff_of_impedance (hZ : Z 1 0 = 0) (M : Matrix (Fin 2) (Fin 2) K) :
    ¬ ∀ V I, SatisfiesABCD M V I ↔ SatisfiesImpedance Z V I := by
  intro h
  have := (h ![M 0 0 * 1 - M 0 1 * 0, 1] ![M 1 0 * 1 - M 1 1 * 0, 0]).1
    (satisfiesABCD_iff.2 (by simp))
  rw [satisfiesImpedance_iff] at this
  simp [hZ] at this

/-- **The transmission matrix of a cascade is the product** of the stages' matrices. The second
stage loads the first: the current `i` at the junction is whatever the second stage draws. -/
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
    constructor
    · linear_combination h1 + M 0 0 * h3 + M 0 1 * h4
    · linear_combination h2 + M 1 0 * h3 + M 1 1 * h4

end TwoPort

end Cslib.Electrical
