/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear-equation characterization of additive subgroups over prime fields

For a finite index type `ι` and a prime `q`, every additive subgroup `W : AddSubgroup (ι → ZMod q)`
is a `ZMod q`-subspace via `AddSubgroup.toZModSubmodule`, so every vector outside `W` is separated
from `W` by a `ZMod q`-linear functional (`Submodule.exists_le_ker_of_notMem`). Expressing each
such functional on the standard basis `Pi.single i 1` exhibits `W` as the exact solution set of
finitely many homogeneous linear equations `∑ i, c i * v i = 0`.

## Main results

* `Cslib.ForMathlib.ZMod.addSubgroup_zmod_prime_eq_inter_dot_zero`: every additive subgroup of
  `ι → ZMod q` (finite `ι`, prime `q`) equals `{v | ∀ c ∈ s, ∑ i, c i * v i = 0}` for some
  `s : Finset (ι → ZMod q)`.
* `Cslib.ForMathlib.ZMod.exists_linear_extend_of_ker_trivial`: any additive homomorphism into
  `ZMod p` (`p` prime) factoring through a projection `proj : G →+ (ι → ZMod p)` on a subgroup `K`
  extends to a global `ZMod p`-linear functional `∑ j, μ j * proj z j`.
-/

public section

namespace Cslib.ForMathlib.ZMod

/-- Every additive subgroup `W` of `ι → ZMod q` (for finite `ι` and prime `q`) is the solution set
of finitely many homogeneous linear equations `∑ i, c i * v i = 0`. -/
theorem addSubgroup_zmod_prime_eq_inter_dot_zero {ι : Type*} [Fintype ι] {q : ℕ}
    (hq : q.Prime) (W : AddSubgroup (ι → ZMod q)) :
    ∃ s : Finset (ι → ZMod q), ∀ v : ι → ZMod q, v ∈ W ↔ ∀ c ∈ s, ∑ i : ι, c i * v i = 0 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let S : Submodule (ZMod q) (ι → ZMod q) := AddSubgroup.toZModSubmodule q W
  refine ⟨Finset.univ.filter fun c => ∀ w ∈ W, ∑ i : ι, c i * w i = 0, fun v =>
    ⟨fun hv c hc => (Finset.mem_filter.mp hc).2 v hv, fun hv => by_contra fun hvW => ?_⟩⟩
  obtain ⟨f, hfv, hker⟩ := Submodule.exists_le_ker_of_notMem (p := S) hvW
  have hdot (w : ι → ZMod q) : ∑ i : ι, f (Pi.single i 1) * w i = f w := by
    conv_rhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  exact hfv <| (hdot v).symm.trans <| hv _ <| Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun w hw => (hdot w).trans (LinearMap.mem_ker.mp (hker hw))⟩

/-- Extend an additive homomorphism `φ : G →+ ZMod p` (`p` prime) factoring through an additive
projection `proj : G →+ (ι → ZMod p)` on a subgroup `K` to a global `ZMod p`-linear functional
`∑ j, μ j * proj z j`. -/
theorem exists_linear_extend_of_ker_trivial {G ι : Type*} [AddGroup G] [Fintype ι]
    {p : ℕ} (hp : p.Prime) (K : AddSubgroup G) (proj : G →+ (ι → ZMod p))
    (φ : G →+ ZMod p) (hker : ∀ z ∈ K, proj z = 0 → φ z = 0) :
    ∃ μ : ι → ZMod p, ∀ z ∈ K, ∑ j : ι, μ j * proj z j = φ z := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let H_in := K.map proj
  let gIn : H_in →+ ZMod p :=
    { toFun := fun v => φ v.property.choose
      map_zero' := hker _ (0 : H_in).property.choose_spec.1 (0 : H_in).property.choose_spec.2
      map_add' := fun v₁ v₂ => by
        have h1 := v₁.property.choose_spec
        have h2 := v₂.property.choose_spec
        have h3 := (v₁ + v₂).property.choose_spec
        refine sub_eq_zero.mp ?_
        rw [← map_add, ← map_sub]
        exact hker _ (sub_mem h3.1 (add_mem h1.1 h2.1))
          (by rw [map_sub, map_add, h3.2, h1.2, h2.2, AddSubgroup.coe_add, sub_self]) }
  let V : Submodule (ZMod p) (ι → ZMod p) := AddSubgroup.toZModSubmodule p H_in
  let gL : V →ₗ[ZMod p] ZMod p :=
    { toFun := fun v => gIn ⟨v.val, v.property⟩
      map_add' := fun u v => gIn.map_add ⟨u.val, u.property⟩ ⟨v.val, v.property⟩
      map_smul' := fun r v => by
        have hr : (⟨r • v.val, V.smul_mem r v.property⟩ : H_in) = r.val • ⟨v.val, v.property⟩ :=
          Subtype.ext (funext fun j => by
            simp only [AddSubgroupClass.coe_nsmul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
              ZMod.natCast_zmod_val])
        change gIn ⟨r • v.val, V.smul_mem r v.property⟩ = r * gIn ⟨v.val, v.property⟩
        rw [hr, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend gL
  refine ⟨fun j => L (Pi.single j 1), fun z hz => ?_⟩
  have hv : proj z ∈ H_in := ⟨z, hz, rfl⟩
  have hLv : ∑ j : ι, L (Pi.single j 1) * proj z j = L (proj z) := by
    conv_rhs => rw [pi_eq_sum_univ' (proj z)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  refine hLv.trans <| (LinearMap.congr_fun hL ⟨proj z, hv⟩).trans <| sub_eq_zero.mp ?_
  change φ hv.choose - φ z = 0
  rw [← map_sub]
  exact hker _ (sub_mem hv.choose_spec.1 hz) (by rw [map_sub, hv.choose_spec.2, sub_self])

end Cslib.ForMathlib.ZMod

end
