/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.AdditiveChannel
public import CslibFrontier.Probability.MutualInformation.Entropy
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Infinite
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Ring.BooleanRing

/-!
# Nonuniqueness of capacity-achieving laws

For the identity channel on integers, every law of infinite entropy attains infinite
information and is its own output. For a two-bit channel that masks only the first bit,
the second marginal alone determines optimality and fixes the entire optimal output.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Remark 5.3, p. 95.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Probability

open Cslib.Probability.PMF

/-- Infinite capacity permits distinct optimal outputs even for a noiseless channel. -/
theorem exists_ne_optimal_id :
    let κ : Kernel ℤ ℤ := Kernel.id
    ∃ p q : PMF ℤ, κ ∘ₘ p.toMeasure ≠ κ ∘ₘ q.toMeasure ∧
      measureMutualInfo (p.toMeasure ⊗ₘ κ) = ⊤ ∧
      measureMutualInfo (q.toMeasure ⊗ₘ κ) = ⊤ := by
  dsimp only
  obtain ⟨u, _, _, _, h⟩ := exists_logTail_extendedEntropy_eq_top
  let a := fun n : ℕ => (n : ℤ)
  let b := fun n : ℕ => -(n : ℤ) - 1
  refine ⟨u.map a, u.map b, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := u.support_nonempty
    simp only [Measure.id_comp]
    intro he
    have ha : a n ∈ (u.map a).support := by rw [PMF.support_map]; exact ⟨n, hn, rfl⟩
    rw [PMF.toMeasure_injective he, PMF.support_map] at ha
    obtain ⟨k, _, hk⟩ := ha
    unfold a b at hk
    omega
  all_goals
    rw [Measure.compProd_id, PMF.measureMutualInfo_diag,
      extendedEntropy_map_of_injOn _ (Function.Injective.injOn ?_), h,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne']
    intro i j hij
    dsimp [a, b] at hij
    omega

namespace PMF

local notation "fair" => uniformOfFintype Bool

/-- Mask the first input bit by an independent fair bit and transmit the second unchanged. -/
@[expose] noncomputable def maskFirstBit (x : Bool × Bool) := (fair).map (fun z => (x.1 ^^ z, x.2))

private theorem row (x : Bool × Bool) : maskFirstBit x = (fair).map (·, x.2) := by
  have h : (fair).map (x.1 ^^ ·) = fair := by
    change (fair).map (x.1 + ·) = _
    simp_rw [add_comm x.1]
    exact uniformOfFintype_map_add_right x.1
  exact (PMF.map_comp (x.1 ^^ ·) fair (·, x.2)).symm.trans (congrArg (PMF.map (·, x.2)) h)

private theorem out (p : PMF (Bool × Bool)) :
    p.bind maskFirstBit = (fair).bind fun z => (p.map Prod.snd).map (z, ·) := by
  simp only [PMF.map_comp, Function.comp_def]
  rw [show maskFirstBit = fun x => (fair).map (·, x.2) from funext row]
  exact PMF.bind_comm p fair (fun x z => PMF.pure (z, x.2))

private theorem reduction (p : PMF (Bool × Bool)) :
    mutualInfo (channelJoint p maskFirstBit) = entropy (p.map Prod.snd) := by
  have hr (x) : entropy (maskFirstBit x) = entropy fair := by
    rw [row, entropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  rw [mutualInfo_channelJoint_of_const_entropy hr, out, entropy_prod, add_sub_cancel_left]

private theorem opt (p : PMF (Bool × Bool)) :
    mutualInfo (channelJoint p maskFirstBit) ≤ 1 ∧
    (mutualInfo (channelJoint p maskFirstBit) = 1 ↔ p.map Prod.snd = fair) := by
  have h : Real.logb 2 (Fintype.card Bool) = 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  rw [reduction, ← h]
  exact ⟨entropy_le_log_card _, entropy_eq_logb_card_iff _ Finset.univ_nonempty
    (fun _ _ => Finset.mem_univ _)⟩

/-- Every first-bit law paired independently with a fair second bit attains one bit.
The first marginal recovers the parameter, so distinct choices give distinct inputs. -/
theorem maskFirstBit_product (p : PMF Bool) :
    let μ := p.bind fun x => (fair).map (x, ·)
    μ.map Prod.fst = p ∧ mutualInfo (channelJoint μ maskFirstBit) = 1 := by
  refine ⟨map_fst_bind_pair _ _, ?_⟩
  rw [(opt _).2, map_snd_bind_pair_const]

/-- The masked channel has capacity one bit. -/
theorem infoCapacity_maskFirstBit : infoCapacity maskFirstBit = 1 :=
  infoCapacity_eq_of_isGreatest _ (fun p => (opt p).1) (maskFirstBit_product fair).2

/-- All optimal input laws, including dependent ones, induce the same uniform output. -/
theorem maskFirstBit_optimal_iff (p : PMF (Bool × Bool)) :
    mutualInfo (channelJoint p maskFirstBit) = infoCapacity maskFirstBit ↔
      p.map Prod.snd = fair ∧ p.bind maskFirstBit = (fair).bind fun z => (fair).map (z, ·) := by
  rw [infoCapacity_maskFirstBit, (opt p).2, out]
  exact ⟨fun h => ⟨h, by rw [h]⟩, And.left⟩

end PMF

end Cslib.Probability
