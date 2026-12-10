/-
Copyright (c) 2026 Edward Lockhart, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.PseudoDimension
import CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! # Tests for Pollard's pseudo-dimension and multiclass PAC unlearnability -/

set_option linter.privateModule false

namespace CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension

open Cslib.MachineLearning.PACLearning

private def constRealClass : Set (Unit → ℝ) :=
  Set.range fun c : ℝ => fun _ : Unit => c

theorem pseudoDim_constRealClass : pseudoDim constRealClass = 1 := by
  apply le_antisymm
  · refine pseudoDim_le_iff.mpr fun d x _ h => ?_
    have hcard : d ≤ 1 := by simpa using Fintype.card_le_of_injective x h.injective
    exact_mod_cast hcard
  · have h1 : PseudoShatters constRealClass (fun _ : Fin 1 => ()) (fun _ => 0) := fun b =>
      ⟨fun _ => if b 0 then 1 else -1, ⟨_, rfl⟩, fun i => by
        fin_cases i; cases hb : b 0 <;> simp [hb]⟩
    exact h1.le_pseudoDim

-- Negative 3-class witness: all functions `ℕ → Fin 3` have infinite Natarajan dimension and are
-- not randomized realizable PAC learnable.
example : ¬ IsRPACLearnable (Set.univ : ConceptClass ℕ (Fin 3))
    (realizableDistributions (Set.univ : ConceptClass ℕ (Fin 3))) := by
  rw [isRPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim, HasFiniteNatarajanDim]
  intro hfin
  obtain ⟨d, hd_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hshat : NatarajanShatters (Set.univ : ConceptClass ℕ (Fin 3)) ↑(Finset.range (d + 1)) := by
    refine ⟨fun _ => 0, fun _ => 1, fun _ _ => (by decide : (0 : Fin 3) ≠ 1), fun B _ => ?_⟩
    classical
    refine ⟨fun x => if x ∈ B then 0 else 1, Set.mem_univ _,
      fun x hx => by simp [hx], fun x hx => by simp [hx.2]⟩
  have hle := natarajanDim_le_iff.mp hd_eq.ge (Finset.range (d + 1)) hshat
  rw [Finset.card_range] at hle
  exact Nat.not_succ_le_self d (WithTop.coe_le_coe.mp hle)

end CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension

/-! ## MachineLearning/PACLearning/AgnosticLowerBound.lean (quantitative PAC lower bounds) -/

section
namespace CslibFrontierTests.MachineLearning.PACLearning.AgnosticLowerBound

open Cslib.MachineLearning.PACLearning
open scoped NNReal

example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 16) Bool)
      (realizableDistributions Set.univ)) :
    4 ≤ m := by
  have hshat : SetShatters (Set.univ : ConceptClass (Fin 16) Bool)
      ↑(Finset.univ : Finset (Fin 16)) := by
    classical
    intro f _
    exact ⟨fun x => decide (x ∈ f), Set.mem_univ _, by ext x; simp⟩
  have h := realizable_sample_complexity_lower_bound hshat (by decide)
    (by norm_num) (by norm_num) subset_rfl hlearn
  have hlog8 : Real.log (1 / (2 * (1 / 16 : ℝ))) = 3 * Real.log 2 := by
    rw [show (1 / (2 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog8] at h
  have hm : (3 : ℝ) < m := by linarith
  have hm' : 3 < m := by exact_mod_cast hm
  omega

example {m : ℕ}
    (hlearn : IsRPACLearnerFor.{_, _, 0} m ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 32) Bool) Set.univ) :
    2 ≤ m := by
  have hshat : SetShatters (Set.univ : ConceptClass (Fin 32) Bool)
      ↑(Finset.univ : Finset (Fin 32)) := by
    classical
    intro f _
    exact ⟨fun x => decide (x ∈ f), Set.mem_univ _, by ext x; simp⟩
  have h := agnostic_sample_complexity_lower_bound_randomized hshat Finset.univ_nonempty
    (by norm_num) (by norm_num) hlearn
  have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
    rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog4] at h
  have hm : (1 : ℝ) < m := by linarith
  have hm' : 1 < m := by exact_mod_cast hm
  omega

example {m : ℕ}
    (hlearn : IsPACLearnerFor m ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 16, by norm_num, by norm_num⟩ (Set.univ : ConceptClass (Fin 2) Bool) Set.univ) :
    3 ≤ m := by
  have h := agnostic_log_lower_bound (x₀ := (0 : Fin 2))
    (c₀ := fun _ => false) (c₁ := fun _ => true)
    (Set.mem_univ _) (Set.mem_univ _) (by decide) (by norm_num) hlearn
  have hlog4 : Real.log (1 / (4 * (1 / 16 : ℝ))) = 2 * Real.log 2 := by
    rw [show (1 / (4 * (1 / 16 : ℝ))) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [hlog4] at h
  norm_num at h
  have hm : (2 : ℝ) < m := by linarith
  have hm' : 2 < m := by exact_mod_cast hm
  omega

end CslibFrontierTests.MachineLearning.PACLearning.AgnosticLowerBound
end
