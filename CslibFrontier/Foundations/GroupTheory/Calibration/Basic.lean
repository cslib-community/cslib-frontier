/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup

/-!
# Calibration as identification of an unknown instrument in a group

An unknown instrument is an element `g` of a known group `G` acting on the quantity of interest
`X`: measuring `x` reads `g • x`. Calibration measures standards `s : ι → X` of known values,
identifies `g` from the readings `g • s`, and corrects a reading by `g⁻¹`.

* **Identifiability.** The standards identify the instrument when their joint stabilizer
  `fixingSubgroup G (Set.range s)` is trivial: then two instruments with the same readings of
  the standards are equal (`Cslib.Calibration.eq_of_smul_eq`).
* **Solvers.** `Cslib.Calibration.IsSolver s solve` says that `solve`, a function from readings
  to instruments, returns `g` from the readings `g • s`, for every `g`. A solver exists iff the
  standards identify (`Cslib.Calibration.exists_isSolver_iff`); a function that reproduces the
  readings is one (`Cslib.Calibration.isSolver_of_smul_eq`). Instances supply computable solvers,
  so that clients run them in the kernel.
* **Exact recovery** (`Cslib.Calibration.IsSolver.inv_smul_smul`): correcting the reading of `x`
  with the identified instrument returns `x`.
* **Instrument-independence** (`Cslib.Calibration.inv_smul_smul_eq_smul`,
  `Cslib.Calibration.IsSolver.inv_smul_smul_eq_smul`). If the standards' true values are `s`
  but they are assumed to be `s'`, and `k • s = s'`, then the corrected value of the reading of
  `x` is `k • x`, whatever the instrument. The element `k` depends only on the true and the
  assumed standards, and is unique when they identify.
* **A criterion** (`Cslib.Calibration.fixingSubgroup_range_eq_bot_of_injective`). If `G` is
  `n`-transitive and one `n`-tuple of distinct points identifies, every one does. For such an
  action (sharply `n`-transitive), any `n` distinct standards identify, and any distinct true and
  assumed standards are related by some `k`.

The Möbius instance (`PGL(2, K)` on `OnePoint K`, three standards) is
`CslibFrontier.Foundations.Topology.Compactification.OnePoint.ProjectiveLine`; it is used by the
one-port VNA calibration. The affine instance (gain and offset, two standards) is
`CslibFrontier.Foundations.GroupTheory.Calibration.Affine`.

## Main definitions

* `Cslib.Calibration.IsSolver`.

## Main results

* `Cslib.Calibration.eq_of_smul_eq`, `Cslib.Calibration.exists_isSolver_iff`,
  `Cslib.Calibration.isSolver_of_smul_eq`.
* `Cslib.Calibration.IsSolver.inv_smul_smul`.
* `Cslib.Calibration.inv_smul_smul_eq_smul`, `Cslib.Calibration.IsSolver.inv_smul_smul_eq_smul`.
* `Cslib.Calibration.fixingSubgroup_range_eq_bot_of_injective`.

## References

The framework is original to this library, following issue #10574. It abstracts the one-port
VNA results of `CslibFrontier.Languages.Electrical.VNACalibration`.
-/

public section

namespace Cslib.Calibration

open MulAction
open scoped Pointwise

variable {G X ι : Type*} [Group G] [MulAction G X]

/-- **Identifiability**: if the standards `s` have a trivial joint stabilizer, two instruments
that read every standard alike are equal. -/
theorem eq_of_smul_eq {s : ι → X} (hs : fixingSubgroup G (Set.range s) = ⊥) {g g' : G}
    (h : ∀ i, g • s i = g' • s i) : g = g' := by
  rw [← inv_mul_eq_one, ← Subgroup.mem_bot, ← hs, mem_fixingSubgroup_iff]
  rintro _ ⟨i, rfl⟩
  rw [mul_smul, ← h i, inv_smul_smul]

/-- `solve` is a **calibration solver** for the standards `s`: from the readings `g • s` of the
standards through any instrument `g`, it returns `g`. -/
def IsSolver (s : ι → X) (solve : (ι → X) → G) : Prop :=
  ∀ g : G, solve (g • s) = g

/-- A solver exists only for standards that identify: an instrument fixing every standard has
the readings of the identity. -/
theorem IsSolver.fixingSubgroup_eq_bot {s : ι → X} {solve : (ι → X) → G} (h : IsSolver s solve) :
    fixingSubgroup G (Set.range s) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have hs : g • s = s := funext fun i => ((mem_fixingSubgroup_iff G).1 hg) (s i) ⟨i, rfl⟩
  rw [← h g, ← h 1, hs, one_smul]

/-- **A solver from reproduced readings**: when the standards identify, a function whose
instrument reproduces the readings of the standards is a solver. -/
theorem isSolver_of_smul_eq {s : ι → X} (hs : fixingSubgroup G (Set.range s) = ⊥)
    {solve : (ι → X) → G} (h : ∀ g : G, ∀ i, solve (g • s) • s i = g • s i) :
    IsSolver s solve :=
  fun g => eq_of_smul_eq hs (h g)

/-- A solver for the standards `s` exists **iff they identify** the instrument. -/
theorem exists_isSolver_iff {s : ι → X} :
    (∃ solve : (ι → X) → G, IsSolver s solve) ↔ fixingSubgroup G (Set.range s) = ⊥ := by
  classical
  refine ⟨fun ⟨_, h⟩ => h.fixingSubgroup_eq_bot, fun hs => ?_⟩
  refine ⟨fun m => if h : ∃ g : G, g • s = m then h.choose else 1, fun g => ?_⟩
  have h : ∃ g' : G, g' • s = g • s := ⟨g, rfl⟩
  dsimp only
  split_ifs
  exact eq_of_smul_eq hs fun i => congrFun h.choose_spec i

/-- **Exact recovery**: correcting the reading `g • x` with the instrument that a solver
identifies from the standards returns `x`. -/
theorem IsSolver.inv_smul_smul {s : ι → X} {solve : (ι → X) → G} (h : IsSolver s solve)
    (g : G) (x : X) : (solve (g • s))⁻¹ • g • x = x := by
  rw [h g, _root_.inv_smul_smul]

/-- **Instrument-independence.** The standards' true values are `s`, but they are assumed to be
`s'`, with `k • s = s'`. If an instrument `a` reads the assumed standards as `g` reads the true
ones, and the assumed standards identify, then correcting with `a` the reading `g • x` gives
`k • x`, whatever `g`. -/
theorem inv_smul_smul_eq_smul {s s' : ι → X} (hs' : fixingSubgroup G (Set.range s') = ⊥)
    {k a g : G} (hk : ∀ i, k • s i = s' i) (ha : ∀ i, a • s' i = g • s i) (x : X) :
    a⁻¹ • g • x = k • x := by
  have : a = g * k⁻¹ := eq_of_smul_eq hs' fun i => by rw [ha i, mul_smul, ← hk i, inv_smul_smul]
  rw [this, mul_inv_rev, inv_inv, mul_smul, _root_.inv_smul_smul]

/-- **Instrument-independence of a solver.** If `solve` is a solver for the assumed standards
`s'` and the true standards are `s`, with `k • s = s'`, then the corrected value of the reading
`g • x` is `k • x`, whatever the instrument `g`. -/
theorem IsSolver.inv_smul_smul_eq_smul {s s' : ι → X} {solve : (ι → X) → G}
    (h : IsSolver s' solve) {k : G} (hk : ∀ i, k • s i = s' i) (g : G) (x : X) :
    (solve (g • s))⁻¹ • g • x = k • x :=
  Calibration.inv_smul_smul_eq_smul h.fixingSubgroup_eq_bot hk (fun i => by
    rw [show g • s = (g * k⁻¹) • s' from funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, mul_smul, ← hk i, _root_.inv_smul_smul], h]
    rw [mul_smul, ← hk i, _root_.inv_smul_smul]) x

/-- **An identifiability criterion.** If `G` acts `n`-transitively and one `n`-tuple of distinct
points has a trivial joint stabilizer, then so does every `n`-tuple of distinct points. With the
transitivity, this makes the action sharply `n`-transitive: any `n` distinct standards identify
the instrument. The proof moves the first tuple onto the second and conjugates the stabilizer
(`SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj`). -/
theorem fixingSubgroup_range_eq_bot_of_injective {n : ℕ} [IsMultiplyPretransitive G X n]
    {s₀ : Fin n → X} (hs₀ : Function.Injective s₀) (h₀ : fixingSubgroup G (Set.range s₀) = ⊥)
    {s : Fin n → X} (hs : Function.Injective s) : fixingSubgroup G (Set.range s) = ⊥ := by
  obtain ⟨h, hh⟩ := exists_smul_eq G (⟨s₀, hs₀⟩ : Fin n ↪ X) ⟨s, hs⟩
  have hr : Set.range s = h • Set.range s₀ := by
    rw [← Set.range_smul]
    exact congrArg Set.range (funext fun i => (congrArg (· i) hh).symm)
  rw [hr, SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj, h₀, Subgroup.map_bot]

end Cslib.Calibration
