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
# Concrete Security and Dishonest-Majority Attacks for Malicious MPC

This module equips the malicious MPC framework of
`CslibFrontier/Crypto/Protocols/MPC/Malicious.lean` with concrete resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` theorems, concrete-to-asymptotic recovery,
and explicit `= 1` attack witnesses when delivery, fairness, output authentication, or identifiable
abort is omitted:

* **Real-vs-ideal concrete privacy and output delivery (`maliciousRealGame`,
  `maliciousIdealGame`, `StatisticallyMaliciousSecure.indistinguishableWithin`,
  `ComputationallyMaliciousSecure.of_indistinguishableWithin`):** `ε`-statistical malicious security
  gives concrete `(Within, fun lam _ => ε lam)`-indistinguishability over arbitrary `{Within}`;
  conversely, uniform concrete indistinguishability with negligible error along a schedule family
  recovers `ComputationallyMaliciousSecure`. The passive bridge from `PerfectSemiHonestPrivateLe`
  yields `0`-error `Game.IndistinguishableWithin`.
* **Abort, fairness, and blame soundness (`maliciousAbortGame`, `maliciousUnfairGame`,
  `detectableFalseBlameGame`):** statistical `.delivery` and `.fair` security bound real-world
  abort and unfairness probabilities by `fun lam _ => ε lam` over arbitrary `{Within}`, and
  `PerfectDetectableFairSecure` bounds false accusation of honest parties by `0`.
* **Explicit `= 1` cheating attacks over arbitrary `{Within}`:** concrete models omitting MAC
  authentication (`unauthenticatedMacRealModel` with `wireFlipAdversary` and
  `wrongBoolOutputDistinguisher`), guaranteed delivery (`selectiveAbortRealModel` with
  `unfairCheatAdversary`), fairness, and blame verification (`falseBlameRealModel` with
  `falseBlameAdversary`) yield explicit adversaries achieving advantage or failure probability
  `1`, refuting `< 1` bounds.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC.Malicious

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete real-vs-ideal indistinguishability and asymptotic recovery -/

section Indistinguishability

variable {ι : Type} {In Out : ι → Type} [DecidableEq ι]

/-- Concrete real-world malicious execution game paired with a distinguisher `D`. -/
noncomputable def maliciousRealGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
    (A : ∀ lam, (real lam).Adv C) (t : ∀ i, In i)
    (D : ∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).bind (D lam)

/-- Concrete ideal-world malicious execution game paired with simulator family `S` and `D`. -/
noncomputable def maliciousIdealGame (g : OutputGuarantee) (f : OptFunctionality ι In Out)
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

/-- Perfect malicious security yields `0`-error concrete `Game.IndistinguishableWithin` over
arbitrary `{Within}`. -/
theorem PerfectMaliciousSecure.indistinguishableWithin {g : OutputGuarantee} {k : ℕ}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    (hperf : ∀ lam, PerfectMaliciousSecure g k (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (A : ∀ lam, (real lam).Adv C)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop) :
    ∃ S : ∀ lam, IdealSimulator g ι In Out C ((real lam).AdvOut (A lam)),
      ∀ t : ∀ i, In i,
        Game.IndistinguishableWithin (maliciousRealGame real C A t)
          (maliciousIdealGame g f C (fun lam => (real lam).AdvOut (A lam)) S t)
          Within (fun _ _ => 0) :=
  StatisticallyMaliciousSecure.indistinguishableWithin
    (fun lam => (hperf lam).statisticallySecure) hC A Within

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

/-! ### 2. Passive bridge to concrete malicious delivery security -/

section PassiveBridge

/-- Any `k`-threshold perfectly semi-honest private `Protocol` yields `0`-error concrete malicious
`.delivery` indistinguishability in `Protocol.toPassiveRealModel` over arbitrary `{Within}`. -/
theorem PerfectSemiHonestPrivateLe.maliciousIndistinguishableWithin {m : ℕ}
    {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type} {k : ℕ}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : MPC.Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivateLe k proto W f S) (defaultIn : ∀ i, In i)
    {C : Finset (Fin m)} (hC : C.card ≤ k)
    (A : ∀ _lam, (Protocol.toPassiveRealModel proto W).Adv C)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin m) Out C
        ((Protocol.toPassiveRealModel proto W).AdvOut (A lam)) → Game) → Prop) :
    ∃ Sm : ∀ lam, IdealSimulator .delivery (Fin m) In Out C
        ((Protocol.toPassiveRealModel proto W).AdvOut (A lam)),
      ∀ t : ∀ i, In i,
        Game.IndistinguishableWithin
          (maliciousRealGame (fun _ => Protocol.toPassiveRealModel proto W) C A t)
          (maliciousIdealGame .delivery (OptFunctionality.ofTotalFunctionality defaultIn f) C
            (fun lam => (Protocol.toPassiveRealModel proto W).AdvOut (A lam)) Sm t)
          Within (fun _ _ => 0) :=
  PerfectMaliciousSecure.indistinguishableWithin
    (fun _ => PerfectSemiHonestPrivateLe.toPerfectMaliciousSecure h defaultIn) hC A Within

end PassiveBridge

/-! ### 3. Concrete abort, unfairness, and false-blame `Game.SuccWithin` bounds -/

section SoundnessGames

variable {ι : Type} {In Out : ι → Type} [DecidableEq ι]

private theorem succProbability_map_decide_le {α : Type} (μ : PMF α) (p : α → Bool) {ε : ℝ≥0}
    (h : μ.toOuterMeasure {o | p o = true} ≤ ε) :
    Game.succProbability (μ.map p) ≤ ε := by
  classical
  have hle : (μ.map p) true ≤ ε := by
    rw [PMF.map_apply]
    refine le_trans ?_ h
    rw [PMF.toOuterMeasure_apply]
    refine le_of_eq (tsum_congr fun o => ?_)
    cases hpo : p o <;> simp [Set.indicator, hpo]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ((μ.map p).apply_ne_top true)]
  exact hle

open Classical in
/-- Concrete non-delivery (abort) game: adversary `A` executes `real lam` on `t` and succeeds iff
at least one honest party fails to receive an output (`¬ o.Delivered`). -/
noncomputable def maliciousAbortGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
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
noncomputable def maliciousUnfairGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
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

/-- Statistical detectable-abort fair security likewise bounds real unfairness probability by
`fun lam _ => ε lam` over arbitrary `{Within}`. -/
theorem StatisticallyDetectableFairSecure.unfair_succWithin {k : ℕ} {ε : ℕ → ℝ≥0}
    {real : ℕ → DetectableFairModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyDetectableFairSecure k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (t : ∀ i, In i)
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ lam, (real lam).toRealModel.Adv C) → Prop) :
    Game.SuccWithin (maliciousUnfairGame (fun lam => (real lam).toRealModel) C t) Within
      (fun lam _ => ε lam) :=
  StatisticallyMaliciousSecure.unfair_succWithin (fun lam => (hstat lam).toFairSecure) hC t Within

open Classical in
/-- Concrete false-blame game for detectable-abort MPC: adversary `A` succeeds iff the protocol
outputs `d.blame = some p` with `p ∉ C`. -/
noncomputable def detectableFalseBlameGame (real : ℕ → DetectableFairModel ι In Out)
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

/-! ### 4. Concrete `= 1` unauthenticated-wire, abort, unfairness, and false-blame attacks -/

section ConcreteAttacks

/-- Unauthenticated two-party real model over `Bool` wires: when coalition `{0}` is corrupted, the
adversary supplies a wire flip flag `flip : Bool` applied directly to honest party `1`'s output
relative to `f` (`OptFunctionality`). -/
noncomputable def unauthenticatedMacRealModel (f : OptFunctionality (Fin 2) (fun _ => Bool)
    (fun _ => Bool)) : RealModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  AdvOut _ := Bool
  exec {C} flip t :=
    (f (fun i => some (t i))).map fun y =>
      ⟨fun i _ => if (0 : Fin 2) ∈ C then some (xor (y i) flip) else some (y i), flip⟩

/-- Active wire-flipping adversary `flip = true` for `unauthenticatedMacRealModel`. -/
def wireFlipAdversary (f : OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool)) :
    ∀ (_lam : ℕ), (unauthenticatedMacRealModel f).Adv {0} :=
  fun _ => true

/-- Distinguisher checking whether honest party `1` received `some (!expected)` instead of
`some expected`. -/
noncomputable def wrongBoolOutputDistinguisher (expected : Bool) :
    ∀ (_lam : ℕ), ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game :=
  fun _ o => PMF.pure (decide (o.honestOut 1 (by decide) = some (!expected)))

/-- Omitting MAC authentication lets corrupted party `0` flip honest party `1`'s deterministic
output with advantage `1` against any ideal simulator `S`, refuting any `< 1` bound over arbitrary
`{Within}` admitting `wrongBoolOutputDistinguisher`. -/
theorem not_unauthenticatedMac_indistinguishableWithin_lt (f : OptFunctionality (Fin 2)
    (fun _ => Bool) (fun _ => Bool)) (g : OutputGuarantee)
    (y : ∀ _i : Fin 2, Bool) (hy : ∀ a, f a = PMF.pure y)
    (S : ∀ _lam, IdealSimulator g (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ _lam, ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r (wrongBoolOutputDistinguisher (y 1))) (hε : ε lam r < 1) :
    ¬ Game.IndistinguishableWithin
        (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
          (fun _ => false))
        (maliciousIdealGame g f {0} (fun _ => Bool) S (fun _ => false))
        Within ε := by
  intro hsec
  have hreal : maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0}
      (wireFlipAdversary f) (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam =
      PMF.pure true := by
    simp [maliciousRealGame, unauthenticatedMacRealModel, wireFlipAdversary,
      wrongBoolOutputDistinguisher, hy, PMF.map, PMF.pure_bind]
  have hideal : maliciousIdealGame g f {0} (fun _ => Bool) S (fun _ => false)
      (wrongBoolOutputDistinguisher (y 1)) lam = PMF.pure false := by
    have hnone : ∀ o ∈ (idealExec g f {0} (S lam) (fun _ => false)).support,
        wrongBoolOutputDistinguisher (y 1) lam o = PMF.pure false := by
      intro o ho
      have heq : o.honestOut 1 (by decide) ≠ some (!(y 1)) := by
        cases g with
        | delivery =>
            rw [idealExec] at ho
            simp only [idealDelivery, hy, PMF.pure_bind, PMF.mem_support_bind_iff,
              PMF.mem_support_map_iff] at ho
            rcases ho with ⟨⟨_, _⟩, _, _, _, rfl⟩
            simp
        | fair =>
            rw [idealExec] at ho
            simp only [idealFair, hy, PMF.pure_bind, PMF.mem_support_bind_iff] at ho
            rcases ho with ⟨act, _, ho'⟩
            cases act with
            | inl _ =>
                simp only [PMF.mem_support_map_iff] at ho'
                rcases ho' with ⟨_, _, rfl⟩
                simp
            | inr _ =>
                simp only [PMF.mem_support_map_iff] at ho'
                rcases ho' with ⟨_, _, rfl⟩
                simp
        | withAbort =>
            rw [idealExec, idealWithAbort] at ho
            simp only [hy, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
            rcases ho with ⟨_, _, _, _, _, rfl⟩
            dsimp only
            split_ifs <;> simp
      simp [wrongBoolOutputDistinguisher, heq]
    have hex : (idealExec g f {0} (S lam) (fun _ => false)).bind
        (wrongBoolOutputDistinguisher (y 1) lam) =
        (idealExec g f {0} (S lam) (fun _ => false)).bind (fun _ => PMF.pure false) := by
      ext b
      simp only [PMF.bind_apply]
      refine tsum_congr fun o => ?_
      by_cases ho : o ∈ (idealExec g f {0} (S lam) (fun _ => false)).support
      · rw [hnone o ho]
      · rw [PMF.mem_support_iff, not_not] at ho
        simp [ho]
    exact hex.trans (PMF.bind_const _ _)
  have hadv : Game.advantage
      (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
        (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam)
      (maliciousIdealGame g f {0} (fun _ => Bool) S (fun _ => false)
        (wrongBoolOutputDistinguisher (y 1)) lam) = 1 := by
    rw [hreal, hideal]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Three-party model admitting selective abort by coalition `{0}` (`true` delivers all `false`,
`false` delivers to party `1` and aborts party `2`). -/
noncomputable def selectiveAbortRealModel : RealModel (Fin 3) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  AdvOut _ := PUnit
  exec {C} cheat _ :=
    PMF.pure
      ⟨fun i _ => if cheat ∧ (0 : Fin 3) ∈ C ∧ i = 2 then none else some false, PUnit.unit⟩

/-- Active unfair-abort adversary (`cheat = true`) for `selectiveAbortRealModel`. -/
def unfairCheatAdversary : ∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0} :=
  fun _ => true

/-- Selective-abort adversary violates both `.delivery` (`maliciousAbortGame = 1`) and `.fair`
(`maliciousUnfairGame = 1`), refuting any `< 1` bound over arbitrary `{Within}`. -/
theorem not_selectiveAbort_abort_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r unfairCheatAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) unfairCheatAdversary lam) = 1 := by
    have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
        if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
        ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).Delivered := by
      intro hd
      have h2 := hd 2 (by decide)
      simp at h2
    simp [maliciousAbortGame, selectiveAbortRealModel, unfairCheatAdversary, PMF.map,
      PMF.pure_bind, hnot, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Same adversary yields `maliciousUnfairGame = 1`, refuting `< 1` `.fair` bounds. -/
theorem not_selectiveAbort_unfair_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r unfairCheatAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) unfairCheatAdversary lam) = 1 := by
    have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
        if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
        ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).IsFair := by
      rintro (hd | ha)
      · have h2 := hd 2 (by decide); simp at h2
      · have h1' := ha 1 (by decide); simp at h1'
    simp [maliciousUnfairGame, selectiveAbortRealModel, unfairCheatAdversary, PMF.map,
      PMF.pure_bind, hnot, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Detectable-abort model whose adversary can falsely accuse an honest party `p : Fin 2`. -/
noncomputable def falseBlameRealModel :
    DetectableFairModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Fin 2
  AdvOut _ := PUnit
  exec target _ := PMF.pure ⟨⟨fun _ _ => none, PUnit.unit⟩, some target⟩

/-- Honest-party blaming adversary targeting honest party `1 ∉ {0}`. -/
def falseBlameAdversary : ∀ (_lam : ℕ), falseBlameRealModel.Adv {0} :=
  fun _ => (1 : Fin 2)

/-- Unverified abort blame (`blame = some 1` for `1 ∉ {0}`) succeeds with probability `1`, refuting
any `< 1` `detectableFalseBlameGame` bound over arbitrary `{Within}`. -/
theorem not_falseBlame_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), falseBlameRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r falseBlameAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0}
      (fun _ => false) falseBlameAdversary lam) = 1 := by
    have heq : detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false)
        falseBlameAdversary lam = PMF.pure true := by
      rw [detectableFalseBlameGame]
      simp only [falseBlameRealModel, falseBlameAdversary, PMF.map, PMF.pure_bind]
      exact congrArg PMF.pure (decide_eq_true ⟨(1 : Fin 2), rfl, by decide⟩)
    simp [heq, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

end ConcreteAttacks

end Cslib.Crypto.Protocols.MPC.Malicious
