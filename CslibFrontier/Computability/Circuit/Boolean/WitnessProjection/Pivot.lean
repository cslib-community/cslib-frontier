/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Recovering witness coordinates by wiring

A linear interface with `N` outputs may have many more witness inputs. Select independent
columns spanning the image and set all other inputs to zero. This gives an original witness
with the same interface value by copying the selected coordinates and using one shared zero.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.exists_pivots` restricts a linear map to at most
  `N` input coordinates without changing its image.
-/

namespace Cslib.Circuits.Boolean.WitnessProjection

/-- Every output of `M` is attained by a map `B` on at most `N` coordinates.
A witness for `B` lifts to one for `M` by a fixed choice of a wire or zero at each input. -/
public theorem exists_pivots {K : Type*} [DivisionRing K] {m N : ℕ}
    (M : (Fin m → K) →ₗ[K] (Fin N → K)) :
    ∃ r : ℕ, r ≤ N ∧
      ∃ (B : (Fin r → K) →ₗ[K] (Fin N → K)) (lift : (Fin r → K) → (Fin m → K)),
        (∀ i, (∀ v, lift v i = 0) ∨ ∃ j, ∀ v, lift v i = v j) ∧
        (∀ v, M (lift v) = B v) ∧ ∀ y, ∃ v, B v = M y := by
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' K (M ∘ Pi.basisFun K (Fin m))
  let : Fintype ι := Fintype.ofInjective a ha
  let e := Fintype.equivFin ι
  let p := a ∘ e.symm
  have hp : Function.Injective p := ha.comp e.symm.injective
  let L := Function.ExtendByZero.linearMap K K p
  refine ⟨Fintype.card ι, ?_, M.comp L, L, ?_, fun _ => rfl, ?_⟩
  · simpa only [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
  · intro i
    by_cases hi : ∃ j, p j = i
    · obtain ⟨j, rfl⟩ := hi
      exact Or.inr ⟨j, fun v => hp.extend_apply v 0 j⟩
    · exact Or.inl fun v => Function.extend_apply' (f := p) v 0 i hi
  · have h : LinearMap.range M ≤ LinearMap.range (M.comp L) := by
      rw [← Submodule.map_top, ← (Pi.basisFun K (Fin m)).span_eq,
        Submodule.map_span, ← Set.range_comp, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single (e i) (1 : K), ?_⟩
      change M (Function.extend p (Pi.single (e i) (1 : K)) 0) =
        M (Pi.basisFun K (Fin m) (a i))
      rw [hp.extend_single, Pi.basisFun_apply]
      simp only [p, Function.comp_apply, Equiv.symm_apply_apply]
    exact fun y => h (LinearMap.mem_range_self M y)

end Cslib.Circuits.Boolean.WitnessProjection
