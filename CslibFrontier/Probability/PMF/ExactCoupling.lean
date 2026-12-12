/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map

/-!
# Exact couplings of discrete probability laws

`IsCoupling` specifies the first and second marginals of a joint PMF. The diagonal law couples a
PMF with itself, and swapping the coordinates swaps the marginals. The independent product law
provides a coupling of any two PMFs.
-/

public section

namespace Cslib.Probability.PMF

/-- Exact coupling of two discrete distributions `P : PMF β` and `Q : PMF γ`. -/
@[expose] def IsCoupling {β γ : Type*} (ω : PMF (β × γ)) (P : PMF β) (Q : PMF γ) : Prop :=
  ω.map Prod.fst = P ∧ ω.map Prod.snd = Q

/-- Independent product coupling `P ⊗ Q` of any two discrete distributions. -/
@[expose] noncomputable def indepCoupling {β γ : Type*} (P : PMF β) (Q : PMF γ) : PMF (β × γ) :=
  P.bind fun a => Q.map (a, ·)

theorem isCoupling_indepCoupling {β γ : Type*} (P : PMF β) (Q : PMF γ) :
    IsCoupling (indepCoupling P Q) P Q := by
  refine ⟨map_fst_bind_pair P fun _ => Q, ?_⟩
  simp only [indepCoupling, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id Q

theorem IsCoupling.refl {β : Type*} (P : PMF β) :
    IsCoupling (P.map fun a => (a, a)) P P :=
  ⟨by rw [PMF.map_comp]; exact PMF.map_id P, by rw [PMF.map_comp]; exact PMF.map_id P⟩

theorem IsCoupling.symm {β γ : Type*} {ω : PMF (β × γ)} {P : PMF β} {Q : PMF γ}
    (h : IsCoupling ω P Q) : IsCoupling (ω.map Prod.swap) Q P :=
  ⟨by rw [PMF.map_comp]; exact h.2, by rw [PMF.map_comp]; exact h.1⟩

end Cslib.Probability.PMF
