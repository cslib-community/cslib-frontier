/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.Topology.Basic
import CslibFrontier.Probability.PMF.Map

/-!
# Continuity of finite marginals and their entropies

Both operations extend continuously to real weight vectors. On probability
laws this gives convergence along any filter, including at zero masses.
-/

public section

namespace Cslib.Probability.PMF

open Filter

section Weights

variable {Ω : Type*} [Fintype Ω]

/-- The finite entropy sum in bits is continuous on the whole space of real weights. -/
theorem continuous_vecEntropy :
    Continuous (fun q : Ω → ℝ => (∑ ω, Real.negMulLog (q ω)) / Real.log 2) :=
  (continuous_finsetSum _ fun ω _ =>
    Real.continuous_negMulLog.comp (continuous_apply ω)).div_const _

/-- Summing real weights along the fibers of a map is continuous. -/
theorem continuous_vecMarg {Ω' : Type*} [DecidableEq Ω'] (f : Ω → Ω') :
    Continuous (fun (q : Ω → ℝ) (a : Ω') => ∑ ω, if a = f ω then q ω else 0) :=
  continuous_pi fun _ => continuous_finsetSum _ fun ω _ => by
    split_ifs
    · exact continuous_apply ω
    · exact continuous_const

end Weights

section Limits

variable {Ω Ω' : Type*} {ι : Type*} {l : Filter ι} {Q : ι → PMF Ω} {P : PMF Ω}

/-- The marginals of a pointwise convergent family of distributions converge pointwise. -/
theorem tendsto_map_apply_toReal [Finite Ω]
    (hQ : ∀ ω, Tendsto (fun k => (Q k ω).toReal) l (nhds (P ω).toReal)) (f : Ω → Ω')
    (a : Ω') :
    Tendsto (fun k => (((Q k).map f) a).toReal) l (nhds (((P.map f) a).toReal)) := by
  classical
  have := Fintype.ofFinite Ω
  simp only [map_apply_toReal]
  exact tendsto_pi_nhds.mp (((continuous_vecMarg f).tendsto _).comp
    (tendsto_pi_nhds.mpr hQ)) a

/-- The entropies of the marginals of a pointwise convergent family of distributions
converge. -/
theorem tendsto_entropy_map [Finite Ω] [Finite Ω']
    (hQ : ∀ ω, Tendsto (fun k => (Q k ω).toReal) l (nhds (P ω).toReal)) (f : Ω → Ω') :
    Tendsto (fun k => entropy ((Q k).map f)) l (nhds (entropy (P.map f))) := by
  have := Fintype.ofFinite Ω'
  simp only [entropy_eq_sum]
  exact (continuous_vecEntropy.tendsto _).comp (tendsto_pi_nhds.mpr
    (tendsto_map_apply_toReal hQ f))

end Limits

end Cslib.Probability.PMF
