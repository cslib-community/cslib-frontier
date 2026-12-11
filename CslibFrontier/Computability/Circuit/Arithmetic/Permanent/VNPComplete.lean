/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.SelectorGadget
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Valiant's `VNP`-completeness of the permanent

Valiant's 1979 completeness theorem [Valiant1979Algebra], [Burgisser2000]: over every commutative
ring `K` in which `2` is invertible (in particular, over every field `K` of characteristic other
than two), the permanent family `permFamily K` is `VNP`-complete under `p`-projections
(`Cslib.Circuits.Arithmetic.permFamily_isVNPComplete_of_two_mul_eq_one`,
`Cslib.Circuits.Arithmetic.permFamily_isVNPComplete`).

The proof composes three verified components:

1. **Membership in `VNP` (`permFamily_mem_VNP`):** Ryser's formula places `permFamily K` in
   `VNP K` over every commutative ring `K` (`Permanent.lean`).
2. **`VP` witness-circuit to permanent-projection Boolean sum
   (`exists_booleanSum_isProjection_permanent_of_mem_VNP`):** Every family `f ∈ VNP K` is the
   Boolean sum of polynomially bounded projections of the generic permanent
   (`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness` and
   `CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Formula`).
3. **Repeated-selector elimination (`isProjection_booleanSum_permanent`):** Whenever `2 * half = 1`
   in `K`, summing `m` Boolean selectors out of a projection of the `d × d` generic permanent yields
   a projection of the `(4 * d ^ 2 + d + m) × (4 * d ^ 2 + d + m)` generic permanent
   (`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.SelectorGadget`).

Callers obtain `permFamily K ∈ VP K ↔ VNP K ⊆ VP K` directly via `IsVNPComplete.mem_VP_iff`.

## Main results

* `Cslib.Circuits.Arithmetic.isPProjection_permFamily_of_mem_VNP`: `VNP`-hardness of the permanent
  over any commutative ring with an inverse of `2`.
* `Cslib.Circuits.Arithmetic.permFamily_isVNPComplete_of_two_mul_eq_one`: `VNP`-completeness of
  `permFamily K` over any commutative ring with `2 * half = 1`.
* `Cslib.Circuits.Arithmetic.permFamily_isVNPComplete`: Valiant's theorem that `permFamily K` is
  `VNP`-complete over every field `K` with `(2 : K) ≠ 0`.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

universe u

/-- **`VNP`-hardness of the permanent** over every commutative ring `K` with `2 * half = 1`: every
family `f ∈ VNP K` is a `p`-projection of `permFamily K`. -/
theorem isPProjection_permFamily_of_mem_VNP {K : Type u} [CommRing K]
    {half : K} (hhalf : 2 * half = 1) {f : PolynomialFamily K} (hf : f ∈ VNP K) :
    f.IsPProjection (permFamily K) := by
  obtain ⟨M, D, Q, hM, hD, hQproj, hQsum⟩ := exists_booleanSum_isProjection_permanent_of_mem_VNP hf
  refine ⟨fun n => 4 * D n ^ 2 + D n + M n, ?_, fun n => ?_⟩
  · exact (((PolynomiallyBounded.const 4).mul (hD.pow 2)).add hD).add hM
  · rw [hQsum n]
    exact isProjection_booleanSum_permanent hhalf (hQproj n)

/-- **Valiant's `VNP`-completeness of the permanent (ring form):** over every commutative ring `K`
having an element `half : K` with `2 * half = 1`, `permFamily K` is `VNP`-complete under
`p`-projections. -/
theorem permFamily_isVNPComplete_of_two_mul_eq_one {K : Type u} [CommRing K]
    {half : K} (hhalf : 2 * half = 1) :
    IsVNPComplete (permFamily K) :=
  ⟨permFamily_mem_VNP, fun _ hf => isPProjection_permFamily_of_mem_VNP hhalf hf⟩

/-- **Valiant's `VNP`-completeness of the permanent:** over every field `K` of characteristic other
than two (`(2 : K) ≠ 0`), `permFamily K` is `VNP`-complete under `p`-projections
[Valiant1979Algebra], [Burgisser2000]. -/
theorem permFamily_isVNPComplete {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) :
    IsVNPComplete (permFamily K) :=
  permFamily_isVNPComplete_of_two_mul_eq_one (half := (2 : K)⁻¹) (mul_inv_cancel₀ h2)

end Cslib.Circuits.Arithmetic
