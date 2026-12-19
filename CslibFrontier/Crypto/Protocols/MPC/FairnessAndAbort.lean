/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.CleveBridge
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge
public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimBothHonest
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Unified Malicious-MPC Fairness, Identifiable Abort, SPDZ, Cleve, and `OT`-Completeness Bridge

This module unifies four pillars of malicious multi-party computation (MPC) over the canonical
library spine, with all public probabilities stated in `ℝ` (`Pr[e]`, `Pr[μ, E]`) and all error and
advantage bounds stated in `ℝ≥0` (`Game.advantage`, `Game.succProbability`,
`Game.guessingAdvantage`):

1. **Output-delivery hierarchy & strict separations**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy`):
   `GuaranteedOutputDelivery → FairSecurity → IdentifiableAbort → SecureWithAbort .unanimous →
   SecureWithAbort .selective`, `NoFalseAccusation`, and all four concrete reverse separations.
2. **Cleve fairness-impossibility bridge**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.CleveBridge`):
   two-party and multiparty dishonest-majority (`k ≥ ⌈m / 2⌉`, `n = 2t`) impossibility of
   `GuaranteedOutputDelivery` and `FairSecurity` for fail-stop coin flipping, contrasted with
   dishonest-majority `IdentifiableAbort`.
3. **SPDZ `MACCheck` identifiable-abort bridge**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge`):
   honest completeness (`Pr[...] = 1`), deterministic zero false accusation, `≤ 2 / q` forged-output
   soundness, and dishonest-majority `IdentifiableAbort (m - 1) ((2 : ℝ≥0) / q)` over `ZMod q` in
   the static-shift single-batch withheld-output authenticated-preprocessing model (`#5293`).
4. **OT-completeness & hybrid malicious-upgrade bridge** (this module, `#1212`, `#6045`):
   * Bridges `UC.maliciousGMWAuthProtocol`, `UC.authGMW2Protocol`, and `MPC.MaliciousGMW` into
     `SecureWithAbort` and concrete `ℝ≥0` UC composition bounds.
   * Defines `BlameAuditLayer` and proves `BlameAuditLayer.hybridMaliciousUpgrade_identifiableAbort`
     composing any `SecureWithAbort .unanimous k ε_base` protocol with an `ε_audit`-sound
     blame-audit layer to yield `IdentifiableAbort k (ε_base + ε_audit)`.
   * Synthesizes the dishonest-majority MPC landscape contrasting Cleve's fairness barrier against
     SPDZ identifiable abort and `fAuthGMW`-hybrid SFE with abort
     (`dishonestMajority_mpc_landscape`).

## References

* [Y. Dodis and T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.1.1
  (Definition 8.1, pp. 183–185) and Section 8.4.2 (detectable abort, p. 194).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Chapter 7 (locator not verified beyond chapter level).
* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2 (pp. 364–367) and Sections 3.1–3.2 (pp. 367–368).
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.1, Fig. 10; App. D.3.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §23.5.3.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Probability
open scoped NNReal

universe v

/-! ### 1. Direct bridges from `OTCompleteness` (`UC` & `MPC.MaliciousGMW`) -/

section OTCompletenessBridge

/-- **OT-Completeness `fAuthGMW`-hybrid SFE-with-abort composition (`#1212`, `#6045`)**:
composing `UC.maliciousGMWAuthHybrid n wIn wOut C` with any protocol `πAuth` realizing
`fAuthGMW n (gmwCap n wIn wOut C)` within `εAuth : ℕ → ℕ → ℝ≥0` (e.g., an `F_OT` / `F_HComMul`
subroutine realization) yields a UC realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)`
with simulator call budget `ucCompSimBound (n + 2) (qAuth κ + 1)` and concrete `ℝ≥0` error
`εAuth κ (ucAbsorbBound (qZ κ r) (gmwHybridBudget n wIn wOut C))`. -/
theorem otCompleteness_gmw_compose_sfe_withAbort (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {NAuthQ NAuthR : Type} {Resource : Type*}
    (πAuth : UC.Protocol n (UC.AuthGMWInput n) UC.AuthGMWOutput NAuthQ NAuthR)
    (SAuth : UC.Adversary n (UC.RoutedNetQ n (UC.AuthGMWInput n) NAuthQ)
      (UC.RoutedNetR UC.AuthGMWOutput NAuthR)
      (UC.RoutedNetQ n (UC.AuthGMWInput n) (UC.AuthGMWBackQ n))
      (UC.RoutedNetR UC.AuthGMWOutput (UC.AuthGMWBackR n)))
    {qAuth : ℕ → ℕ} {εAuth : ℕ → ℕ → ℝ≥0}
    (hSAuth : ∀ κ Cset, (SAuth κ Cset).IsBounded (qAuth κ))
    (hAuth : Game.IndistinguishableWithin (UC.ucDummyGame πAuth)
      (UC.ucGame (UC.fAuthGMW n (UC.gmwCap n wIn wOut C)).toProtocol SAuth)
      UC.ucWithinCalls εAuth)
    (Within : ℕ → Resource →
      UC.UCTest n (UC.SFEInput (BitString wIn)) (UC.SFEOutput (BitString wOut))
        (UC.RoutedNetQ n (UC.SFEInput (BitString wIn))
          (Unit ⊕ UC.RoutedNetQ n (UC.AuthGMWInput n) NAuthQ))
        (UC.RoutedNetR (UC.SFEOutput (BitString wOut))
          (Unit ⊕ UC.RoutedNetR UC.AuthGMWOutput NAuthR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → UC.ucWithinCalls κ (qZ κ r) test) :
    (∀ κ Cset, ((UC.compSim (UC.maliciousGMWAuthSim n wIn wOut C) (UC.hybridSim SAuth)) κ
        Cset).IsBounded (UC.ucCompSimBound (n + 2) (qAuth κ + 1))) ∧
      Game.IndistinguishableWithin
        (UC.ucDummyGame (UC.compose (UC.maliciousGMWAuthHybrid n wIn wOut C) πAuth))
        (UC.ucGame (UC.fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
          (UC.compSim (UC.maliciousGMWAuthSim n wIn wOut C) (UC.hybridSim SAuth)))
        Within
        (fun κ r => εAuth κ (UC.ucAbsorbBound (qZ κ r) (UC.gmwHybridBudget n wIn wOut C))) :=
  UC.maliciousGMWAuth_compose_auth_dummy_indistinguishableWithin n wIn wOut C πAuth SAuth hSAuth
    hAuth Within qZ hW

/-- **Honest-run completeness (`Pr[...] = 1`) for `maliciousGMWAuthProtocol`**: with `C = ∅`,
every party `target` receives the exact circuit evaluation output with probability `1`. -/
theorem otCompleteness_gmw_honest_complete_prob (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (target : Fin n) (κ : ℕ) (z : List Bool) :
    Pr[UC.exec (UC.maliciousGMWAuthProtocol n wIn wOut C) (UC.dummyAdversary n _ _) ∅
      (UC.maliciousGMWAuthHonestEnv n wIn wOut C x target) κ z] = 1 := by
  have h := UC.eval_exec_maliciousGMWAuthHonestEnv n wIn wOut C x target κ z
  change (ProbComp.eval _ true).toReal = 1
  rw [h]
  simp

/-- **Zero distinguishing advantage for `authGMW2Protocol` (`fHComMul`-hybrid, `C = ∅`)**:
lifts `UC.eval_exec_authGMW2_bothHonest` directly to `Game.advantage = 0` in `ℝ≥0`. -/
theorem otCompleteness_authGMW2_bothHonest_advantage_zero (cap : ℕ → ℕ) (κ : ℕ)
    (Z : UC.Environment 2 (UC.AuthGMWInput 2) UC.AuthGMWOutput UC.AGMWRealQ UC.AGMWRealR)
    (z : List Bool) :
    Game.advantage
      (ProbComp.eval (UC.exec (UC.authGMW2Protocol cap) (UC.dummyAdversary 2 _ _) ∅ Z κ z))
      (ProbComp.eval
        (UC.exec (UC.fAuthGMW 2 cap).toProtocol (UC.authGMW2Sim cap) ∅ Z κ z)) = 0 := by
  rw [UC.eval_exec_authGMW2_bothHonest cap κ (by simp) (by simp) Z z, Game.advantage_self]

/-- **Bridge from `(F_CT, F_Com, F_ZK^Ω)`-hybrid `MPC.MaliciousGMW` to `SecureWithAbort`**:
any `t`-threshold statistically semi-honest private protocol (with `ℝ≥0` error `ε`) compiled via
`MPC.MaliciousGMW.idealHybridRealModel` achieves `SecureWithAbort .selective t ε` in `ℝ≥0`. -/
theorem mpcMaliciousGMW_to_secureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : MPC.Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (defaultIn : ∀ i, In i) {t : ℕ} {ε : ℝ≥0}
    (hsh : ∀ (I : Finset (Fin m)), I.card ≤ t → ∀ (x : (i : Fin m) → In i),
      StatDistLe (ProbComp.eval (idealJoint f I (S I) x)) (proto.realJoint W I x) ε) :
    SecureWithAbort .selective t ε
      (MaliciousGMW.idealHybridRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) := by
  have hsh' : StatisticallySemiHonestPrivateLe t proto W f S (ε : ENNReal) :=
    fun I hI x =>
      Game.closeTo_iff_forall_advantage_bind_le.mpr (hsh I hI x).advantage_bind_le
  have hstat := MaliciousGMW.idealHybrid_statisticallyMaliciousSecure proto W f
    (OptFunctionality.ofTotalFunctionality defaultIn f)
    (optAgreesOnSome_ofTotalFunctionality defaultIn f) S hsh'
  intro C hC A
  obtain ⟨Ssim, hS⟩ := hstat C hC A
  exact ⟨Ssim, fun x =>
    StatDistLe.of_forall_advantage_bind_le (Game.closeTo_iff_forall_advantage_bind_le.mp (hS x))⟩

/-- Exact (`0`-error) specialization of `mpcMaliciousGMW_to_secureWithAbort` from
`PerfectSemiHonestPrivateLe`. -/
theorem mpcMaliciousGMW_perfect_to_secureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : MPC.Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (defaultIn : ∀ i, In i) {t : ℕ}
    (hsh : PerfectSemiHonestPrivateLe t proto W f S) :
    SecureWithAbort .selective t 0
      (MaliciousGMW.idealHybridRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) :=
  mpcMaliciousGMW_to_secureWithAbort proto W f S defaultIn fun I hI x => by
    rw [hsh I hI x]
    exact StatDistLe.refl _

end OTCompletenessBridge

/-! ### 2. `BlameAuditLayer` and `HybridMaliciousUpgrade` (`UnanimousAbort → IdentifiableAbort`) -/

/-- Authenticated blame-audit layer attached to a base malicious execution model `base`: whenever
an execution aborts, `blameOnAbort` inspects the public adversary transcript/view and outputs a
candidate blamed party (`Option ι`). -/
structure BlameAuditLayer (ι : Type) (In Out : ι → Type) (base : RealModel.{0, v} ι In Out) where
  /-- Randomized or deterministic blame-audit procedure invoked upon abort. -/
  blameOnAbort : {C : Finset ι} → (A : base.Adv C) → base.AdvOut A → PMF (Option ι)

namespace BlameAuditLayer

variable {ι : Type} {In Out : ι → Type} {base : RealModel.{0, v} ι In Out}

/-- Soundness of a blame-audit layer with error `ε_audit : ℝ≥0`: for every nonempty coalition `C`,
every adversary `A`, and every adversary view `a`, `blameOnAbort` identifies a corrupted party
`cheater ∈ C` except with probability at most `ε_audit`. -/
@[expose] def Sound (audit : BlameAuditLayer ι In Out base) (ε_audit : ℝ≥0) : Prop :=
  ∀ {C : Finset ι}, C.Nonempty → ∀ (A : base.Adv C) (a : base.AdvOut A),
    Pr[audit.blameOnAbort A a, {b | ¬ ∃ c ∈ C, b = some c}] ≤ (ε_audit : ℝ)

open Classical in
/-- Upgrade a base `RealModel` into a `BlamedRealModel` by attaching `blame = none` on delivered
outcomes and running `audit.blameOnAbort` on aborted outcomes. -/
@[expose] noncomputable def upgrade (audit : BlameAuditLayer ι In Out base) :
    BlamedRealModel.{v} ι In Out where
  Adv := base.Adv
  AdvOut := base.AdvOut
  exec {_C} A t :=
    (base.exec A t).bind fun o =>
      if o.Delivered then
        PMF.pure ⟨o, none⟩
      else
        (audit.blameOnAbort A o.advOut).map fun b => ⟨o, b⟩

open Classical in
private noncomputable def upgradeAttach (audit : BlameAuditLayer ι In Out base)
    {C : Finset ι} (A : base.Adv C) (o : ExecutionOutcome ι Out C (base.AdvOut A)) :
    PMF (IdentifiableAbortOutcome ι Out C (base.AdvOut A)) :=
  if o.Delivered then PMF.pure ⟨o, none⟩
  else (audit.blameOnAbort A o.advOut).map fun b => ⟨o, b⟩

open Classical in
private noncomputable def upgradeDecDist [DecidableEq ι] (audit : BlameAuditLayer ι In Out base)
    {C : Finset ι} (A : base.Adv C) (deliv : Bool) (a : base.AdvOut A) :
    PMF (Sum (C × base.AdvOut A) (base.AdvOut A)) :=
  if hCne : C.Nonempty then
    if deliv then PMF.pure (.inr a)
    else if _ : ∃ i : ι, i ∉ C then
      (audit.blameOnAbort A a).map fun b =>
        match b with
        | some c =>
          if hc : c ∈ C then .inl (⟨c, hc⟩, a)
          else .inl (⟨hCne.choose, hCne.choose_spec⟩, a)
        | none => .inl (⟨hCne.choose, hCne.choose_spec⟩, a)
    else PMF.pure (.inr a)
  else PMF.pure (.inr a)

private theorem upgrade_step_close [DecidableEq ι] {ε_audit : ℝ≥0}
    (audit : BlameAuditLayer ι In Out base) (haudit : audit.Sound ε_audit)
    (C : Finset ι) (A : base.Adv C) (y : ∀ i, Out i) (deliv : Bool) (a : base.AdvOut A) :
    StatDistLe
      (audit.upgradeAttach A
        ⟨fun i _ => if C.Nonempty then (if deliv then some (y i) else none) else some (y i), a⟩)
      ((audit.upgradeDecDist A deliv a).map fun dec =>
        match dec with
        | .inl ⟨cheater, a'⟩ => ⟨⟨fun _ _ => none, a'⟩, some cheater.val⟩
        | .inr a' => ⟨⟨fun i _ => some (y i), a'⟩, none⟩)
      ε_audit := by
  set o : ExecutionOutcome ι Out C (base.AdvOut A) :=
    ⟨fun i _ => if C.Nonempty then (if deliv then some (y i) else none) else some (y i), a⟩
  set rhs : PMF (IdentifiableAbortOutcome ι Out C (base.AdvOut A)) :=
    (audit.upgradeDecDist A deliv a).map fun dec =>
      match dec with
      | .inl ⟨cheater, a'⟩ => ⟨⟨fun _ _ => none, a'⟩, some cheater.val⟩
      | .inr a' => ⟨⟨fun i _ => some (y i), a'⟩, none⟩
  by_cases hCne : C.Nonempty
  · by_cases hdel : deliv = true
    · have ho : o = ⟨fun i _ => some (y i), a⟩ := by simp [o, hCne, hdel]
      have hdeliv : o.Delivered := by rw [ho]; exact fun _ _ => rfl
      have hlr : audit.upgradeAttach A o = rhs := by
        rw [upgradeAttach, ite_eq_left hdeliv, ho]
        simp only [rhs, upgradeDecDist, dite_eq_left hCne, ite_eq_left hdel, pmf_norm]
      rw [hlr]; exact (StatDistLe.refl _).mono zero_le
    · have ho : o = ⟨fun _ _ => none, a⟩ := by simp [o, hCne, hdel]
      by_cases hH : ∃ i : ι, i ∉ C
      · obtain ⟨i₀, hi₀⟩ := hH
        have hnotDel : ¬ o.Delivered := fun hd => by rw [ho] at hd; simpa using hd i₀ hi₀
        have hl : audit.upgradeAttach A o =
            (audit.blameOnAbort A a).map fun b => ⟨⟨fun _ _ => none, a⟩, b⟩ := by
          rw [upgradeAttach, ite_eq_right hnotDel, ho]
        have hr : rhs = (audit.blameOnAbort A a).map (fun b =>
            match b with
            | some c =>
              if c ∈ C then ⟨⟨fun _ _ => none, a⟩, some c⟩
              else ⟨⟨fun _ _ => none, a⟩, some hCne.choose⟩
            | none => ⟨⟨fun _ _ => none, a⟩, some hCne.choose⟩) := by
          simp only [rhs, upgradeDecDist, dite_eq_left hCne, ite_eq_right hdel,
            dite_eq_left (show ∃ i : ι, i ∉ C from ⟨i₀, hi₀⟩), PMF.map_comp]
          refine congrArg (fun f => (audit.blameOnAbort A a).map f) (funext fun b => ?_)
          cases b with
          | none => rfl
          | some c => by_cases hc : c ∈ C <;> simp [hc]
        rw [hl, hr]
        refine StatDistLe.of_map_eq_off_bad (audit.blameOnAbort A a) _ _
          {b | ¬ ∃ c ∈ C, b = some c} (fun b hb => ?_) (haudit hCne A a)
        simp only [Set.mem_ofPred_eq, not_not] at hb
        rcases hb with ⟨c, hc, rfl⟩
        simp [hc]
      · have hdelVac : o.Delivered := fun i hi => (hH ⟨i, hi⟩).elim
        have heqOut : o = ⟨fun i _ => some (y i), a⟩ := by
          ext i hi
          · exact (hH ⟨i, hi⟩).elim
          · rfl
        have hlr : audit.upgradeAttach A o = rhs := by
          rw [upgradeAttach, ite_eq_left hdelVac, heqOut]
          simp only [rhs, upgradeDecDist, dite_eq_left hCne, ite_eq_right hdel,
            dite_eq_right hH, pmf_norm]
        rw [hlr]; exact (StatDistLe.refl _).mono zero_le
  · have ho : o = ⟨fun i _ => some (y i), a⟩ := by simp [o, hCne]
    have hdeliv : o.Delivered := by rw [ho]; exact fun _ _ => rfl
    have hlr : audit.upgradeAttach A o = rhs := by
      rw [upgradeAttach, ite_eq_left hdeliv, ho]
      simp only [rhs, upgradeDecDist, dite_eq_right hCne, pmf_norm]
    rw [hlr]; exact (StatDistLe.refl _).mono zero_le

/-- **Hybrid Malicious Upgrade Theorem**: composing any `SecureWithAbort .unanimous k ε_base` base
protocol (such as an `F_OT` / `F_HComMul`-hybrid protocol) with an `ε_audit`-sound blame-audit
layer (such as SPDZ `MACCheck` with `ε_audit = 2 / q`) yields
`IdentifiableAbort k (ε_base + ε_audit)` with exact additive error `ε_base + ε_audit : ℝ≥0`. -/
theorem hybridMaliciousUpgrade_identifiableAbort [DecidableEq ι]
    {k : ℕ} {ε_base ε_audit : ℝ≥0} {f : OptFunctionality ι In Out}
    (audit : BlameAuditLayer ι In Out base)
    (hbase : SecureWithAbort .unanimous k ε_base base f)
    (haudit : audit.Sound ε_audit) :
    IdentifiableAbort k (ε_base + ε_audit) audit.upgrade f := by
  intro C hC A
  obtain ⟨Sb, hSb⟩ := hbase C hC A
  let S_id : IdentifiableAbortSimulator ι In Out C (base.AdvOut A) :=
    { State := Sb.State
      chooseInput := Sb.chooseInput
      decideOutcome := fun st yC =>
        (Sb.decideUnanimous st yC).bind fun ⟨deliv, a⟩ => audit.upgradeDecDist A deliv a }
  refine ⟨S_id, fun t => ?_⟩
  have h1 : StatDistLe (audit.upgrade.exec A t)
      ((idealUnanimousAbort f C Sb t).bind (audit.upgradeAttach A)) ε_base :=
    (hSb t).bind_left (audit.upgradeAttach A)
  have h2 : StatDistLe ((idealUnanimousAbort f C Sb t).bind (audit.upgradeAttach A))
      (idealIdentifiableAbort f C S_id t) ε_audit := by
    simp only [idealUnanimousAbort, idealIdentifiableAbort, S_id, pmf_norm]
    refine StatDistLe.bind_right _ fun ⟨t'C, st⟩ _ =>
      StatDistLe.bind_right _ fun y _ =>
        StatDistLe.bind_right _ fun p _ => ?_
    have hstep := upgrade_step_close audit haudit C A y p.1 p.2
    convert hstep using 2
    funext dec
    rcases dec with ⟨cheater, a'⟩ | a' <;> rfl
  exact h1.trans h2

/-- Corollary: `BlameAuditLayer.upgrade` satisfies `NoFalseAccusation` up to `ε_base + ε_audit`
and `SecureWithAbort .selective` with error `ε_base + ε_audit`. -/
theorem hybridMaliciousUpgrade_noFalseAccusation_and_abort [DecidableEq ι]
    {k : ℕ} {ε_base ε_audit : ℝ≥0} {f : OptFunctionality ι In Out}
    (audit : BlameAuditLayer ι In Out base)
    (hbase : SecureWithAbort .unanimous k ε_base base f)
    (haudit : audit.Sound ε_audit) :
    (∀ {C : Finset ι}, C.card ≤ k → ∀ (A : base.Adv C) (t : ∀ i, In i),
        Pr[audit.upgrade.exec A t, {o | ¬ o.NoFalseAccusation}] ≤ (ε_base + ε_audit : ℝ≥0)) ∧
      SecureWithAbort .selective k (ε_base + ε_audit) audit.upgrade.toRealModel f :=
  let hid := audit.hybridMaliciousUpgrade_identifiableAbort hbase haudit
  ⟨fun hC A t => hid.prob_falseAccusation_le hC A t, hid.toSecureWithAbort⟩

end BlameAuditLayer

/-! ### 3. Unified Dishonest-Majority MPC Landscape Theorem -/

/-- **Unified Dishonest-Majority MPC Landscape Theorem**: for `m ≥ 2` parties and any
dishonest-majority corruption threshold `k` with `(m + 1) / 2 ≤ k ≤ m - 1`:
1. (*Cleve barrier*) No `sc.length`-message plain point-to-point coin-flipping protocol with
   agreement `agree` achieves `GuaranteedOutputDelivery k ε` for
   `ε < (agree - 1 / 2) / (2 * sc.length + 1)` nor `FairSecurity k ε` for
   `(3 / 2) * ε < (agree - 1 / 2) / (2 * sc.length + 1)`.
2. (*SPDZ identifiable abort*) Over any prime field `ZMod q`, `spdzIdAbortRealModel C owner`
   achieves `IdentifiableAbort k ((2 : ℝ≥0) / q)` (hence `NoFalseAccusation` up to `2 / q` and
   `SecureWithAbort .unanimous k ((2 : ℝ≥0) / q)`).
3. (*Dishonest-majority coin flipping with ID-Abort*) `coinFlipWithIdAbortModel m` achieves exact
   `IdentifiableAbort k 0` (contrasting directly with the Cleve fairness barrier). -/
theorem dishonestMajority_mpc_landscape {m q inCount outCount : ℕ} (hm : 2 ≤ m)
    [Fact (Nat.Prime q)] {k : ℕ} (hkLo : (m + 1) / 2 ≤ k) (hkHi : k ≤ m - 1)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (qMsg : QuitMsgs sc)
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    (∀ ε : ℝ≥0, (ε : ℝ) < (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) →
        ¬ GuaranteedOutputDelivery k ε (multipartyFailStopRealModel hm proto qMsg)
            (coinFlipFunctionality m)) ∧
      (∀ ε : ℝ≥0, (3 / 2 : ℝ) * (ε : ℝ) <
          (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) →
        ¬ FairSecurity k ε (multipartyFailStopRealModel hm proto qMsg)
            (coinFlipFunctionality m)) ∧
      IdentifiableAbort k ((2 : ℝ≥0) / q)
        (spdzIdAbortRealModel C owner) (spdzCircuitFunctionality C owner) ∧
      IdentifiableAbort k 0 (coinFlipWithIdAbortModel m) (coinFlipFunctionality m) := by
  have : NeZero m := ⟨by omega⟩
  exact ⟨fun ε hε => cleve_multiparty_dishonestMajority_god_impossibility hm proto qMsg hkLo hε,
    fun ε hε => cleve_multiparty_dishonestMajority_fair_impossibility hm proto qMsg hkLo hε,
    (spdzIdAbort_identifiableAbort C owner).mono hkHi le_rfl,
    (coinFlipWithIdAbort_identifiableAbort m k).1⟩

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
