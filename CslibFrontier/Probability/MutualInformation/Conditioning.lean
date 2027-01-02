/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Ring.BooleanRing

/-!
# How conditioning can change mutual information

Adding a uniform mask hides a group-valued variable. Conditioning on the mask
restores all its information. Conditioning instead on the observed variable itself
reduces mutual information to zero, a strict decrease only for positive initial
information. The two differences give opposite signs in the inclusion-exclusion
formula for interaction information.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Remarks 3.1 and 3.2,
  pp. 46 and 52–53, equation (3.5).
-/

public section

namespace Cslib.Probability.PMF

/-- For independent input and uniform mask, the sum reveals nothing about the input
until one conditions on the mask. Information is measured in bits. -/
theorem mutualInfo_add_uniform_mask {G : Type*} [Fintype G] [AddGroup G] (p : PMF G) :
    let q := uniformOfFintype G
    let μ := p.bind fun x => q.map (x, ·)
    mutualInfo (μ.map fun w => (w.1, w.1 + w.2)) = 0 ∧
      condMutualInfo (μ.map fun w => (w.2, w.1, w.1 + w.2)) = entropy p := by
  intro q μ
  constructor
  · suffices h : μ.map (fun w => (w.1, w.1 + w.2)) = μ by
      rw [h, mutualInfo_bind_map_prodMk]
    rw [PMF.map_bind]
    refine congrArg p.bind (funext fun x => ?_)
    rw [PMF.map_comp]
    exact (PMF.map_comp (x + ·) q (x, ·)).symm.trans
      (congrArg (PMF.map (x, ·)) (uniformOfFintype_map_add_left x))
  · have hi : Function.Injective (fun w : G × G => (w.2, w.1 + w.2)) := by
      rintro ⟨x, z⟩ ⟨y, t⟩ h
      obtain ⟨rfl, he⟩ := Prod.mk.inj h
      exact Prod.ext (add_right_cancel he) rfl
    have ht : Function.Injective (fun w : G × G => (w.2, w.1, w.1 + w.2)) := by
      intro v w h
      obtain ⟨hz, he⟩ := Prod.mk.inj h
      exact Prod.ext (Prod.mk.inj he).1 hz
    rw [condMutualInfo_map,
      entropy_map_of_injective μ (f := fun w => (w.2, w.1)) Prod.swap_injective,
      entropy_map_of_injective μ hi, entropy_map_of_injective μ ht,
      map_snd_bind_pair_const, entropy_prod]
    ring

/-- Conditioning changes the information by one bit in opposite directions for
independent fair bits with XOR and for three copies of one fair bit. In the second
example the identical observations ensure positive initial information. -/
theorem mutualInfo_conditioning_fairBits :
    let p := uniformOfFintype Bool
    let μ := p.bind fun x => p.map (x, ·)
    mutualInfo (μ.map fun w => (w.1, w.1 ^^ w.2)) = 0 ∧
      condMutualInfo (μ.map fun w => (w.2, w.1, w.1 ^^ w.2)) = 1 ∧
      mutualInfo (p.map fun x => (x, x)) = 1 ∧
      condMutualInfo (p.map fun x => (x, x, x)) = 0 := by
  intro p μ
  have hp : entropy p = 1 := by
    rw [entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  obtain ⟨hm, hc⟩ := mutualInfo_add_uniform_mask p
  refine ⟨hm, hc.trans hp, ?_,
    condMutualInfo_map_eq_zero_of_determined p id id id id fun _ _ => rfl⟩
  rw [mutualInfo_map, entropy_map_of_injective p (f := fun x => (x, x))
    (fun _ _ h => (Prod.mk.inj h).1)]
  rw [show p.map (fun x => x) = p from PMF.map_id p, hp, add_sub_cancel_right]

/-- Interaction information (3.5) in [PolyanskiyWu2025, Remark 3.1] is the
drop in mutual information on conditioning. In particular the two fair-bit
examples realize the values −1 and 1. -/
theorem mutualInfo_sub_condMutualInfo_map {Ω α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    mutualInfo (p.map fun w => (Y w, Z w)) -
      condMutualInfo (p.map fun w => (X w, Y w, Z w)) =
    entropy (p.map X) + entropy (p.map Y) + entropy (p.map Z) -
      entropy (p.map fun w => (X w, Y w)) - entropy (p.map fun w => (Y w, Z w)) -
      entropy (p.map fun w => (X w, Z w)) + entropy (p.map fun w => (X w, Y w, Z w)) := by
  rw [mutualInfo_map, condMutualInfo_map]
  ring

-- Setting the conditioning variable equal to the second observation need not
-- decrease information strictly. Independent fair bits give equality.
private example :
    let p := uniformOfFintype Bool
    let μ := p.bind fun x => p.map (x, ·)
    mutualInfo μ = 0 ∧ condMutualInfo (μ.map fun w => (w.2, w.1, w.2)) = 0 := by
  intro p μ
  exact ⟨mutualInfo_bind_map_prodMk p p,
    condMutualInfo_map_eq_zero_of_determined μ Prod.snd Prod.fst Prod.snd id fun _ _ => rfl⟩

-- The graph aside in Remark 3.2 is false for directed graph isomorphism.
-- On the same three-vertex path the fork has two outgoing edges at one vertex.
-- Neither the chain nor the collider has this property. The displayed ranks
-- certify acyclicity of all three adjacency relations.
private example :
    let chain := fun i j : Fin 3 => i.val + 1 = j.val
    let fork := fun i j : Fin 3 => i = 1 ∧ j ≠ 1
    let collider := fun i j : Fin 3 => j = 1 ∧ i ≠ 1
    WellFounded chain ∧ WellFounded fork ∧ WellFounded collider ∧
      IsEmpty (fork ≃r chain) ∧ IsEmpty (fork ≃r collider) := by
  intro chain fork collider
  have split (R : Fin 3 → Fin 3 → Prop) (h : ∀ i j k, R i j → R i k → j = k) :
      IsEmpty (fork ≃r R) := by
    refine ⟨fun e => ?_⟩
    have he (j : Fin 3) (hj : j ≠ 1) : R (e 1) (e j) := e.map_rel_iff.mpr ⟨rfl, hj⟩
    exact absurd (e.injective (h _ _ _ (he 0 (by decide)) (he 2 (by decide)))) (by decide)
  have ranked (R : Fin 3 → Fin 3 → Prop) (r : Fin 3 → ℕ)
      (h : ∀ i j, R i j → r i < r j) : WellFounded R :=
    Subrelation.wf (fun {_ _} => h _ _) (measure r).wf
  refine ⟨ranked chain Fin.val ?_, ranked fork (fun i => if i = 1 then 0 else 1) ?_,
    ranked collider (fun i => if i = 1 then 1 else 0) ?_, split chain ?_, split collider ?_⟩
  all_goals dsimp only [chain, fork, collider]; decide

end Cslib.Probability.PMF
