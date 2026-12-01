/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.MetricSmoothing
public import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Walks that translate the lamps

A step of the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1] (the passage to (5.5)). A
Markov kernel on reservoirs `R` and lamp arrays `Λ` (a finite additive group) is *equivariant*
(`Cslib.Probability.MarkovChain.Lamp.IsEquivariant`) if from `(u, s)` it moves as from `(u, 0)`
followed by a translation of the lamps by `s`: the lamps are only ever incremented. Equivariance
passes to products, powers and lazy versions. Started from a reservoir law times the uniform law
on the lamps, an equivariant walk moves a placement of the lamps by an independent random
translation `Z` (`Cslib.Probability.MarkovChain.Lamp.crossEnergy_lamps`): its energy is
`𝔼_s 𝔼_Z d(f(s), f(s + Z))²`.

## Main definitions

* `Cslib.Probability.MarkovChain.Lamp.IsEquivariant`, `Cslib.Probability.MarkovChain.Lamp.zLaw`.

## Main results

* `Cslib.Probability.MarkovChain.Lamp.IsEquivariant.pow`, `IsEquivariant.lazy`.
* `Cslib.Probability.MarkovChain.Lamp.crossEnergy_lamps`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Probability.MarkovChain.Lamp

variable {R Λ : Type} [AddCommGroup Λ]

/-- Translating the lamps by `s`. -/
@[expose] def shift (s : Λ) (p : R × Λ) : R × Λ := (p.1, s + p.2)

theorem shift_shift (s t : Λ) (p : R × Λ) : shift s (shift t p) = shift (s + t) p := by
  simp [shift, add_assoc]

/-- A kernel is *equivariant* if from `(u, s)` it moves as from `(u, 0)` followed by a translation
of the lamps by `s`. -/
@[expose] def IsEquivariant (K : MarkovChain (R × Λ)) : Prop :=
  ∀ u s, K (u, s) = (K (u, 0)).map (shift s)

theorem IsEquivariant.apply_shift {K : MarkovChain (R × Λ)} (hK : IsEquivariant K) (s : Λ)
    (p : R × Λ) : K (shift s p) = (K p).map (shift s) := by
  obtain ⟨u, t⟩ := p
  change K (u, s + t) = (K (u, t)).map (shift s)
  rw [hK u (s + t), hK u t, PMF.map_comp]
  congr 1
  funext p
  exact (shift_shift s t p).symm

theorem isEquivariant_one : IsEquivariant (1 : MarkovChain (R × Λ)) := by
  intro u s
  simp [PMF.pure_map, shift]

theorem IsEquivariant.mul {K K' : MarkovChain (R × Λ)} (hK : IsEquivariant K)
    (hK' : IsEquivariant K') : IsEquivariant (K * K') := by
  intro u s
  rw [MarkovChain.mul_apply, MarkovChain.mul_apply, hK u s, PMF.bind_map, PMF.map_bind]
  congr 1
  funext p
  exact hK'.apply_shift s p

theorem IsEquivariant.pow {K : MarkovChain (R × Λ)} (hK : IsEquivariant K) (t : ℕ) :
    IsEquivariant (K ^ t) := by
  induction t with
  | zero => exact isEquivariant_one
  | succ t ih => rw [pow_succ]; exact ih.mul hK

theorem map_shift_apply (μ : PMF (R × Λ)) (s : Λ) (q : R × Λ) :
    (μ.map (shift s)) q = μ (shift (-s) q) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (shift (-s) q)]
  · rw [ite_eq_left]; simp [shift]
  · intro b hb
    rw [ite_eq_right]
    rintro rfl
    exact hb (by simp [shift])

theorem IsEquivariant.lazy {K : MarkovChain (R × Λ)} (hK : IsEquivariant K) :
    IsEquivariant K.lazy := by
  classical
  intro u s
  ext q
  rw [MarkovChain.lazy_apply_eq, map_shift_apply, MarkovChain.lazy_apply_eq, hK u s,
    map_shift_apply, PMF.pure_apply, PMF.pure_apply]
  congr 2
  obtain ⟨a, b⟩ := q
  simp only [shift, Prod.mk.injEq, neg_add_eq_zero, eq_comm (a := s)]

variable [Fintype R] [Fintype Λ]

/-- The law of the reservoir with independent uniform lamps. -/
@[expose] noncomputable def withLamps (πR : PMF R) : PMF (R × Λ) :=
  πR.bind fun u => (PMF.uniformOfFintype Λ).map fun s => (u, s)

/-- The law of the translation of the lamps by a step of `K` from the reservoir law `πR`. -/
@[expose] noncomputable def zLaw (πR : PMF R) (K : MarkovChain (R × Λ)) : PMF Λ :=
  πR.bind fun u => (K (u, 0)).map Prod.snd

/-- **An equivariant walk translates the lamps**: from the reservoir law times uniform lamps, the
energy of a placement of the lamps is the mean square of a translation by an independent `Z`. -/
theorem crossEnergy_lamps {X : Type*} [MetricSpace X] {K : MarkovChain (R × Λ)}
    (hK : IsEquivariant K) (πR : PMF R) (f : Λ → X) :
    crossEnergy (withLamps πR) K (fun p => f p.2) (fun p => f p.2) =
      𝔼 s, ∑ z, (zLaw πR K z).toReal * dist (f s) (f (s + z)) ^ 2 := by
  classical
  simp only [crossEnergy, MarkovChain.stepOp_apply]
  rw [withLamps]
  rw [PMF.sum_bind_mul πR (fun u => (PMF.uniformOfFintype Λ).map fun s => (u, s))
    (fun p => ∑ q, (K p q).toReal * dist (f p.2) (f q.2) ^ 2)]
  simp only [PMF.sum_map_mul]
  have hinner : ∀ u s, ∑ q, (K (u, s) q).toReal * dist (f s) (f q.2) ^ 2 =
      ∑ p, (K (u, 0) p).toReal * dist (f s) (f (s + p.2)) ^ 2 := fun u s => by
    rw [hK u s, PMF.sum_map_mul]
    rfl
  simp only [hinner, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [zLaw]
  simp only [PMF.sum_bind_mul, PMF.sum_map_mul]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [mul_sum, sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => sum_congr rfl fun p _ => by ring

end Cslib.Probability.MarkovChain.Lamp
