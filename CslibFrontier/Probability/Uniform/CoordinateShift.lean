/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Uniform

/-!
# Uniformity on a coordinate subset from shifts

A map from a finite uniform input whose coordinates are fixed outside a decidable subset `U`, and
whose translations on `U` are realized by permutations of the input, induces the uniform
distribution on `{i // U i} → L` extended by `z` off `U`.

Kept in a leaf module rather than `CslibFrontier.Probability.Uniform` so clients of this lemma do
not dirty that hub module.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_eq_of_shift`: coordinatewise shift criterion for
  uniformity on a predicate-selected subset of indices.
-/

public section

namespace Cslib.Probability.PMF

/-- A map from a uniform input whose values are fixed off a set `U` of coordinates, and whose
translations on `U` are realized by permutations of the input, is uniform on `U`. -/
theorem uniformOfFintype_map_eq_of_shift {Ω ι L : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [DecidableEq ι] [AddCommGroup L] [Fintype L]
    (U : ι → Prop) [DecidablePred U] (z : ι → L) (f : Ω → ι → L)
    (hout : ∀ ω i, ¬ U i → f ω i = z i)
    (hshift : ∀ c : ι → L, ∃ e : Equiv.Perm Ω, ∀ ω i, U i → f (e ω) i = f ω i + c i) :
    (PMF.uniformOfFintype Ω).map f =
      (PMF.uniformOfFintype ({i // U i} → L)).map fun u i =>
        if h : U i then u ⟨i, h⟩ else z i := by
  let extend : ({i // U i} → L) → ι → L := fun u i => if h : U i then u ⟨i, h⟩ else z i
  have hf : f = extend ∘ fun ω (i : {i // U i}) => f ω i := by
    funext ω i
    by_cases h : U i
    · simp [extend, h]
    · simp [extend, h, hout ω i h]
  rw [hf, ← PMF.map_comp, uniformOfFintype_map_of_shift]
  intro c
  obtain ⟨e, he⟩ := hshift (fun i => if h : U i then c ⟨i, h⟩ else 0)
  exact ⟨e, fun ω => funext fun i => by simp [he _ _ i.property, i.property]⟩

end Cslib.Probability.PMF
