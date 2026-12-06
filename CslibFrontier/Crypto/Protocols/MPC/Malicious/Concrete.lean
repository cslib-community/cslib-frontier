/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Malicious
import CslibFrontier.Crypto.Game.CloseTo

/-!
# Concrete Games and Security Lifts for Malicious MPC

This module equips the malicious MPC framework of
`CslibFrontier/Crypto/Protocols/MPC/Malicious.lean` with resource-indexed `Game` wrappers and
direct lifts from `StatisticallyMaliciousSecure` and `PerfectDetectableFairSecure` into
`Game.IndistinguishableWithin` and `Game.SuccWithin` over caller-supplied admissibility classes,
together with a concrete-to-asymptotic bridge recovering `ComputationallyMaliciousSecure`.

The lifts choose a simulator family via `Classical.choice` from the underlying statistical or
perfect security hypotheses and transport the resulting statistical or event-probability bounds
uniformly over arbitrary `{Within}` predicates; concrete runtime and communication budgets are
left to protocol-specific instantiations.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Malicious.maliciousRealGame`,
  `Cslib.Crypto.Protocols.MPC.Malicious.maliciousIdealGame`: real and ideal malicious execution
  games paired with a caller-supplied distinguisher family.
* `Cslib.Crypto.Protocols.MPC.Malicious.maliciousAbortGame`,
  `Cslib.Crypto.Protocols.MPC.Malicious.maliciousUnfairGame`,
  `Cslib.Crypto.Protocols.MPC.Malicious.detectableFalseBlameGame`: concrete event-failure games
  for honest non-delivery, unfairness, and false accusation of honest parties.

## Main results

* `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.indistinguishableWithin`:
  lifts `ε`-statistical malicious security to concrete `(Within, fun lam _ => ε lam)`
  indistinguishability over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.MPC.Malicious.ComputationallyMaliciousSecure.of_indistinguishableWithin`:
  recovers `ComputationallyMaliciousSecure` from uniform concrete indistinguishability with
  negligible error along `PolyResource`.
* `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.abort_succWithin`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.unfair_succWithin`,
  `Cslib.Crypto.Protocols.MPC.Malicious.PerfectDetectableFairSecure.falseBlame_succWithin`:
  concrete `Game.SuccWithin` bounds for non-delivery, unfairness, and false blame.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Malicious

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete real-vs-ideal indistinguishability and asymptotic recovery -/

section Indistinguishability

variable {ι : Type} {In Out : ι → Type} [DecidableEq ι]

/-- Concrete real-world malicious execution game paired with a distinguisher `D`. -/
@[expose] noncomputable def maliciousRealGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
    (A : ∀ lam, (real lam).Adv C) (t : ∀ i, In i)
    (D : ∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).bind (D lam)

/-- Concrete ideal-world malicious execution game paired with simulator family `S` and `D`. -/
@[expose] noncomputable def maliciousIdealGame (g : OutputGuarantee) (f : OptFunctionality ι In Out)
    (C : Finset ι) (AdvOut : ℕ → Type)
    (S : ∀ lam, IdealSimulator g ι In Out C (AdvOut lam)) (t : ∀ i, In i)
    (D : ∀ lam, ExecutionOutcome ι Out C (AdvOut lam) → Game) (lam : ℕ) : Game :=
  (idealExec g f C (S lam) t).bind (D lam)

/-- Statistical malicious security with `ℝ≥0` error `ε` yields concrete
`Game.IndistinguishableWithin` over arbitrary `{Within}`. -/
theorem StatisticallyMaliciousSecure.indistinguishableWithin {g : OutputGuarantee} {k : ℕ}
    {ε : ℕ → ℝ≥0} {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyMaliciousSecure g k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (A : ∀ lam, (real lam).Adv C)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop) :
    ∃ S : ∀ lam, IdealSimulator g ι In Out C ((real lam).AdvOut (A lam)),
      ∀ t : ∀ i, In i,
        Game.IndistinguishableWithin (maliciousRealGame real C A t)
          (maliciousIdealGame g f C (fun lam => (real lam).AdvOut (A lam)) S t)
          Within (fun lam _ => ε lam) := by
  classical
  choose S hS using fun lam => hstat lam C hC (A lam)
  refine ⟨S, fun t lam _ D _ => ?_⟩
  exact Game.closeTo_iff_forall_advantage_bind_le.mp (hS lam t) (D lam)

/-- Concrete-to-asymptotic recovery: uniform concrete `Game.IndistinguishableWithin` security
with negligible error along `PolyResource` implies `ComputationallyMaliciousSecure`. -/
theorem ComputationallyMaliciousSecure.of_indistinguishableWithin {g : OutputGuarantee} {k : ℕ}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    {AdvAdm : (C : Finset ι) → ((lam : ℕ) → (real lam).Adv C) → Prop}
    {SimAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → IdealSimulator g ι In Out C ((real lam).AdvOut (A lam))) → Prop}
    {DistAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop}
    {Resource : Type*}
    (Within : (C : Finset ι) → (A : ∀ lam, (real lam).Adv C) →
      ℕ → Resource → (∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop)
    (ε : (C : Finset ι) → (A : ∀ lam, (real lam).Adv C) → ℕ → Resource → ℝ≥0)
    (PolyResource : (ℕ → Resource) → Prop)
    (hconc : ∀ (C : Finset ι), C.card ≤ k → ∀ (A : ∀ lam, (real lam).Adv C), AdvAdm C A →
      ∃ S : ∀ lam, IdealSimulator g ι In Out C ((real lam).AdvOut (A lam)),
        SimAdm C A S ∧ ∀ t : ∀ i, In i,
          Game.IndistinguishableWithin (maliciousRealGame real C A t)
            (maliciousIdealGame g f C (fun lam => (real lam).AdvOut (A lam)) S t)
            (Within C A) (ε C A))
    (hsched : ∀ C A D, DistAdm C A D →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ lam, Within C A lam (r lam) D)
    (hneg : ∀ C A r, PolyResource r → Negligible (fun lam => ε C A lam (r lam))) :
    ComputationallyMaliciousSecure g k real f AdvAdm SimAdm DistAdm := by
  intro C hC A hA
  obtain ⟨S, hS, hsec⟩ := hconc C hC A hA
  refine ⟨S, hS, fun t => ?_⟩
  exact Game.IndistinguishableWithin.indistinguishable PolyResource (hsec t) (hsched C A)
    (hneg C A)

end Indistinguishability

/-! ### 2. Concrete abort, unfairness, and false-blame `Game.SuccWithin` bounds -/

section SoundnessGames

variable {ι : Type} {In Out : ι → Type} [DecidableEq ι]

private theorem succProbability_map_decide_le {α : Type} (μ : PMF α) (p : α → Bool) {ε : ℝ≥0}
    (h : μ.toOuterMeasure {o | p o = true} ≤ ε) :
    Game.succProbability (μ.map p) ≤ ε := by
  rw [Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal ((μ.map p).apply_ne_top true),
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact h

open Classical in
/-- Concrete non-delivery (abort) game: adversary `A` executes `real lam` on `t` and succeeds iff
at least one honest party fails to receive an output (`¬ o.Delivered`). -/
@[expose] noncomputable def maliciousAbortGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
    (t : ∀ i, In i) (A : ∀ lam, (real lam).Adv C) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).map fun o => decide (¬ o.Delivered)

/-- Under statistical `.delivery` security, real executions fail to deliver all honest outputs with
probability at most `fun lam _ => ε lam` over arbitrary `{Within}`. -/
theorem StatisticallyMaliciousSecure.abort_succWithin {k : ℕ} {ε : ℕ → ℝ≥0}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyMaliciousSecure .delivery k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (t : ∀ i, In i)
    {Resource : Type*} (Within : ℕ → Resource → (∀ lam, (real lam).Adv C) → Prop) :
    Game.SuccWithin (maliciousAbortGame real C t) Within (fun lam _ => ε lam) := by
  intro lam _ A _
  refine succProbability_map_decide_le _ _ ?_
  simpa only [decide_eq_true_eq] using (hstat lam).prob_not_delivered_le hC (A lam) t

open Classical in
/-- Concrete unfairness game: adversary `A` executes `real lam` on `t` and succeeds iff some
honest parties receive output while another honest party aborts (`¬ o.IsFair`). -/
@[expose] noncomputable def maliciousUnfairGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
    (t : ∀ i, In i) (A : ∀ lam, (real lam).Adv C) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).map fun o => decide (¬ o.IsFair)

/-- Under statistical `.fair` security, real executions produce an unfair outcome with probability
at most `fun lam _ => ε lam` over arbitrary `{Within}`. -/
theorem StatisticallyMaliciousSecure.unfair_succWithin {k : ℕ} {ε : ℕ → ℝ≥0}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyMaliciousSecure .fair k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (t : ∀ i, In i)
    {Resource : Type*} (Within : ℕ → Resource → (∀ lam, (real lam).Adv C) → Prop) :
    Game.SuccWithin (maliciousUnfairGame real C t) Within (fun lam _ => ε lam) := by
  intro lam _ A _
  refine succProbability_map_decide_le _ _ ?_
  simpa only [decide_eq_true_eq] using (hstat lam).prob_unfair_le hC (A lam) t

open Classical in
/-- Concrete false-blame game for detectable-abort MPC: adversary `A` succeeds iff the protocol
outputs `d.blame = some p` with `p ∉ C`. -/
@[expose] noncomputable def detectableFalseBlameGame (real : ℕ → DetectableFairModel ι In Out)
    (C : Finset ι) (t : ∀ i, In i) (A : ∀ lam, (real lam).Adv C) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).map fun d =>
    decide (∃ p, d.blame = some p ∧ p ∉ C)

/-- Under perfect detectable-abort fair security, no honest party is ever blamed (`0` failure
probability over arbitrary `{Within}`). -/
theorem PerfectDetectableFairSecure.falseBlame_succWithin {k : ℕ}
    {real : ℕ → DetectableFairModel ι In Out} {f : OptFunctionality ι In Out}
    (hperf : ∀ lam, PerfectDetectableFairSecure k (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (t : ∀ i, In i)
    {Resource : Type*} (Within : ℕ → Resource → (∀ lam, (real lam).Adv C) → Prop) :
    Game.SuccWithin (detectableFalseBlameGame real C t) Within (fun _ _ => 0) := by
  intro lam _ A _
  refine succProbability_map_decide_le _ _ ?_
  rw [ENNReal.coe_zero, PMF.toOuterMeasure_apply, nonpos_iff_eq_zero, tsum_eq_zero_iff]
  intro d
  by_cases hd : d ∈ ((real lam).exec (A lam) t).support
  · have hno : ¬ ∃ p, d.blame = some p ∧ p ∉ C := by
      rintro ⟨p, hp, hnot⟩
      exact hnot ((hperf lam).blame_mem_of_some hC (A lam) t hd hp)
    simp [Set.indicator, hno]
  · rw [PMF.mem_support_iff, not_not] at hd
    simp [Set.indicator, hd]

end SoundnessGames

end Cslib.Crypto.Protocols.MPC.Malicious
