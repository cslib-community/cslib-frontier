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
public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.Concrete

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Unified Malicious-MPC Fairness, Identifiable Abort, SPDZ, Cleve, and Hybrid GMW Bridge

This module unifies four pillars of malicious multi-party computation (MPC) over the canonical
library spine, with all public probabilities stated in `ℝ` (`Pr[e]`, `Pr[μ, E]`) and all error and
advantage bounds stated in `ℝ≥0` (`Game.advantage`, `Game.succProbability`,
`Game.guessingAdvantage`):

1. **Output-delivery hierarchy & strict separations**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy`):
   * Linear identifiable chain:
     `GuaranteedOutputDelivery → DetectableFairSecurity → IdentifiableAbort →`
     `SecureWithAbort .unanimous → SecureWithAbort .selective`.
   * Plain fairness branch:
     `GuaranteedOutputDelivery → PlainFairSecurity → SecureWithAbort .unanimous`
     (with `PlainFairSecurity` and `IdentifiableAbort` incomparable in general).
   * `NoFalseAccusation`, zero-loss unanimous promotion
     (`SecureWithAbort.toUnanimous_of_all_isFair`), and all four concrete reverse separations.
2. **Cleve non-aborting fairness-impossibility bridge & `F_Com`-hybrid coin-flip ID-abort**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.CleveBridge`):
   * Two-party and multiparty dishonest-majority (`k ≥ ⌈m / 2⌉`) impossibility of non-aborting
     `GuaranteedOutputDelivery`, `PlainFairSecurity`, and `DetectableFairSecurity` for fail-stop
     coin flipping (`not_nonAbortingFair_twoPartyCoinFlip`,
     `cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility`).
   * Contrasted with a genuine two-phase `F_Com`-hybrid commit-and-reveal `m`-party coin flip
     achieving exact dishonest-majority `IdentifiableAbort (m - 1) 0` via a purely public blame
     function (`fComCoinFlip_identifiableAbort`).
3. **Standard SPDZ unanimous abort & public-transcript per-party MAC identifiable abort**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge`):
   * Standard SPDZ `SPDZCircuit.Active` static-shift single-batch `MACCheck` achieves
     dishonest-majority `SecureWithAbort .unanimous (m - 1) ((2 : ℝ≥0) / q)` with honest
     completeness `Pr = 1` and forged-output soundness `≤ 2 / q`
     (`spdzActive_secureWithAbort_unanimous`, no blame oracle).
   * Public-transcript per-party MAC-authenticated broadcast opening achieves honest completeness
     `Pr = 1`, deterministic zero false accusation (`Pr = 0`), forged-output soundness `≤ 1 / q`,
     and dishonest-majority `IdentifiableAbort (m - 1) ((1 : ℝ≥0) / q)`
     (`perPartyMacIdAbort_identifiableAbort`, purely public `publicPerPartyMacBlame` taking zero
     coalition/adversary arguments).
4. **Public-transcript blame upgrade & `(F_CT, F_Com, F_ZK^Ω)` / Rabin-OT hybrid Malicious GMW
   bridge** (this module, `#1212`, `#6045`):
   * Proves every outcome of `MaliciousGMW.realHybridExec` is unanimously delivered or aborted
     (`realHybridExec_isFair`) and promotes `(F_CT, F_Com, F_ZK^Ω)`-hybrid `MPC.MaliciousGMW` to
     `SecureWithAbort .unanimous` with exact `ℝ≥0` error (`mpcMaliciousGMW_to_secureWithAbort`,
     `gmwRabinOT_secureWithAbort_unanimous` over Crépeau's `3 * k`-Rabin-OT for arbitrary Boolean
     circuits; note that the separate full UC `F_OT → fAuthGMW` compilation step in `#1212` remains
     tracked independently).
   * Defines `TranscriptRealModel` and `PublicBlameAuditLayer` (whose blame audit function
     `audit : model.Transcript → PMF (Option ι)` reads *only* the public broadcast transcript,
     with zero coalition or adversary oracle arguments) and proves
     `PublicBlameAuditLayer.upgrade_identifiableAbort` with exact additive error
     `ε_base + ε_audit : ℝ≥0`, instantiated non-trivially on the `F_Com`-hybrid coin flip
     (`fComPublicBlameLayer`).
   * Synthesizes the dishonest-majority MPC landscape in `dishonestMajority_mpc_landscape`.

## References

* [Y. Dodis and T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.1.1
  (Definition 8.1, pp. 183–185) and Section 8.4.2 (detectable abort, p. 194).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Chapter 7 (locator not verified beyond chapter level).
* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986],
  Sections 2.1–2.2 (pp. 364–367) and Sections 3.1–3.2 (pp. 367–368).
* [I. Damgård, V. Pastro, N. Smart, S. Zakarias, *Multiparty Computation from Somewhat Homomorphic
  Encryption*][DamgardPastroSmartZakarias2012], §2 and Fig. 1.
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.1, Fig. 10; App. D.3.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Probability
open scoped NNReal

universe v

/-! ### 1. `(F_CT, F_Com, F_ZK^Ω)`-Hybrid and Rabin-OT Malicious GMW Unanimous Abort -/

section MaliciousGMWUnanimousBridge

private theorem execSteps_isFair {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Extra State Out : Fin m → Type} {C : Finset (Fin m)} {AdvOut StA : Type}
    (verify : MaliciousGMW.StepVerify In Coins Extra) (steps : Steps State Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (strat : MaliciousGMW.ActiveStrategy Extra C AdvOut sc StA) (stA : StA)
    {o : ExecutionOutcome (Fin m) Out C AdvOut}
    (ho : o ∈ (MaliciousGMW.execSteps verify steps W comX comR recon strat stA).support) :
    o.IsFair := by
  induction steps generalizing StA with
  | done output =>
    cases strat with
    | done finish =>
      rw [MaliciousGMW.execSteps_done, PMF.mem_support_map_iff] at ho
      rcases ho with ⟨⟨finOk, a⟩, _, rfl⟩
      by_cases hok : MaliciousGMW.allCorruptTrue C finOk = true
      · exact Or.inl fun _ _ => by simp [hok]
      · exact Or.inr fun _ _ => by simp [hok]
  | message send next ih =>
    cases strat with
    | message act onAbort recvA nextStrat =>
      rw [MaliciousGMW.execSteps_message, PMF.mem_support_bind_iff] at ho
      rcases ho with ⟨⟨cont, cand, stMid⟩, _, ho⟩
      dsimp only at ho
      split_ifs at ho with hcond
      · rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨stNext, _, ho⟩
        exact ih _ nextStrat stNext ho
      · rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨a, _, rfl⟩
        exact Or.inr fun _ _ => rfl
  | oracle query next ih =>
    cases strat with
    | oracle act onAbort recvA nextStrat =>
      rw [MaliciousGMW.execSteps_oracle, PMF.mem_support_bind_iff] at ho
      rcases ho with ⟨⟨cont, cand, stMid⟩, _, ho⟩
      dsimp only at ho
      split_ifs at ho with hall
      · rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨ans, _, ho⟩
        rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨stNext, _, ho⟩
        exact ih _ nextStrat stNext ho
      · rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨a, _, rfl⟩
        exact Or.inr fun _ _ => rfl

/-- Every supported execution outcome of `(F_CT, F_Com, F_ZK^Ω)`-hybrid
`MaliciousGMW.realHybridExec` is unanimously delivered or unanimously aborted (`o.IsFair`). -/
theorem realHybridExec_isFair {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : MaliciousGMW.ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i)
    {o : ExecutionOutcome (Fin m) Out C AdvOut}
    (ho : o ∈ (MaliciousGMW.realHybridExec proto W C A x).support) :
    o.IsFair := by
  rw [MaliciousGMW.realHybridExec_eq, PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨⟨comC, st1⟩, _, ho⟩
  dsimp only at ho
  split_ifs at ho with hcom
  · rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨comR, _, ho⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨⟨ok2, st2⟩, _, ho⟩
    dsimp only at ho
    split_ifs at ho with hok
    · exact execSteps_isFair _ proto.steps W _ comR _ A.phase3 st2 ho
    · rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨a, _, rfl⟩
      exact Or.inr fun _ _ => rfl
  · rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨a, _, rfl⟩
    exact Or.inr fun _ _ => rfl

/-- **Bridge from `(F_CT, F_Com, F_ZK^Ω)`-hybrid `MPC.MaliciousGMW` to
`SecureWithAbort .unanimous`**: any `t`-threshold `ε`-statistically semi-honest private protocol
compiled via `MaliciousGMW.idealHybridRealModel` achieves `SecureWithAbort .unanimous t ε` (with
exact `ε : ℝ≥0`, zero factor of 2). -/
theorem mpcMaliciousGMW_to_secureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : MPC.Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (defaultIn : ∀ i, In i) {t : ℕ} {ε : ℝ≥0}
    (hsh : ∀ (I : Finset (Fin m)), I.card ≤ t → ∀ (x : (i : Fin m) → In i),
      StatDistLe (ProbComp.eval (idealJoint f I (S I) x)) (proto.realJoint W I x) ε) :
    SecureWithAbort .unanimous t ε
      (MaliciousGMW.idealHybridRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) := by
  have hsh' : StatisticallySemiHonestPrivateLe t proto W f S (ε : ENNReal) :=
    fun I hI x =>
      Game.closeTo_iff_forall_advantage_bind_le.mpr (hsh I hI x).advantage_bind_le
  have hstat := MaliciousGMW.idealHybrid_statisticallyMaliciousSecure proto W f
    (OptFunctionality.ofTotalFunctionality defaultIn f)
    (optAgreesOnSome_ofTotalFunctionality defaultIn f) S hsh'
  have hsel : SecureWithAbort .selective t ε
      (MaliciousGMW.idealHybridRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) := by
    intro C hC A
    obtain ⟨Ssim, hS⟩ := hstat C hC A
    exact ⟨Ssim, fun x =>
      StatDistLe.of_forall_advantage_bind_le
        (Game.closeTo_iff_forall_advantage_bind_le.mp (hS x))⟩
  exact hsel.toUnanimous_of_all_isFair fun _ A x _ ho => realHybridExec_isFair proto W _ A.2 x ho

/-- Exact (`0`-error) `SecureWithAbort .unanimous` specialization of
`mpcMaliciousGMW_to_secureWithAbort` from `PerfectSemiHonestPrivateLe`. -/
theorem mpcMaliciousGMW_perfect_to_secureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : MPC.Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (defaultIn : ∀ i, In i) {t : ℕ}
    (hsh : PerfectSemiHonestPrivateLe t proto W f S) :
    SecureWithAbort .unanimous t 0
      (MaliciousGMW.idealHybridRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) :=
  mpcMaliciousGMW_to_secureWithAbort proto W f S defaultIn fun I hI x => by
    rw [hsh I hI x]
    exact StatDistLe.refl _

/-- **Dishonest-majority `(F_RabinOT, F_CT, F_Com, F_ZK^Ω)`-hybrid GMW unanimous abort
(`#1212`, `#6045`)**: for any deterministic Boolean circuit `C` over `m` parties, compiling
Crépeau's `3 * k`-Rabin-OT GMW protocol (`MaliciousGMW.gmwRabinOTProtocol`) in `rabinOTWorld`
achieves `SecureWithAbort .unanimous m (gmwRabinOTError m n out k C)` (and `.selective`) with
explicit `ℝ≥0` error `oracleRounds * Real.toNNReal (2 * Real.exp (-k / 6))`. Note that the full UC
`F_OT → fAuthGMW` compilation step in `#1212` remains tracked separately; this theorem bridges the
standalone `(F_RabinOT, F_CT, F_Com, F_ZK^Ω)`-hybrid compiler directly into the unanimous-abort
hierarchy. -/
theorem gmwRabinOT_secureWithAbort_unanimous (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out))
    (defaultIn : (i : Fin m) → BitString n) :
    SecureWithAbort .unanimous m (MaliciousGMW.gmwRabinOTError m n out k C)
        (MaliciousGMW.idealHybridRealModel (gmwRabinOTProtocol m n out k C) rabinOTWorld)
        (OptFunctionality.ofTotalFunctionality defaultIn
          (Functionality.ofDeterministic (circuitFunctionality m n out C))) ∧
      SecureWithAbort .selective m (MaliciousGMW.gmwRabinOTError m n out k C)
        (MaliciousGMW.idealHybridRealModel (gmwRabinOTProtocol m n out k C) rabinOTWorld)
        (OptFunctionality.ofTotalFunctionality defaultIn
          (Functionality.ofDeterministic (circuitFunctionality m n out C))) := by
  have hstat := MaliciousGMW.idealHybrid_gmwRabinOT_maliciousSecure m n out k C defaultIn
  have hsel : SecureWithAbort .selective m (MaliciousGMW.gmwRabinOTError m n out k C)
      (MaliciousGMW.idealHybridRealModel (gmwRabinOTProtocol m n out k C) rabinOTWorld)
      (OptFunctionality.ofTotalFunctionality defaultIn
        (Functionality.ofDeterministic (circuitFunctionality m n out C))) := by
    intro I hI A
    obtain ⟨Ssim, hS⟩ := hstat I hI A
    exact ⟨Ssim, fun x =>
      StatDistLe.of_forall_advantage_bind_le
        (Game.closeTo_iff_forall_advantage_bind_le.mp (hS x))⟩
  have hunan := hsel.toUnanimous_of_all_isFair fun _ A x _ ho =>
    realHybridExec_isFair (gmwRabinOTProtocol m n out k C) rabinOTWorld _ A.2 x ho
  exact ⟨hunan, hsel⟩

end MaliciousGMWUnanimousBridge

/-! ### 2. `TranscriptRealModel` & `PublicBlameAuditLayer` (Zero Coalition Oracle) -/

/-- A malicious MPC execution model that emits an explicit public broadcast transcript `Transcript`
visible to all parties (and independent of coalition `C` and adversary `A`), together with a public
abort predicate `aborted : Transcript → Bool` consistent with unanimous delivery/abort on every
supported execution outcome. -/
structure TranscriptRealModel (ι : Type) (In Out : ι → Type) where
  /-- Public broadcast transcript visible to every party and any public blame verifier. -/
  Transcript : Type
  /-- Public abort indicator computed solely from the broadcast transcript. -/
  aborted : Transcript → Bool
  /-- Adversary type indexed by corrupted coalition `C`. -/
  Adv : Finset ι → Type v
  /-- Adversary auxiliary output type (before appending the public transcript). -/
  AdvOut : {C : Finset ι} → Adv C → Type
  /-- Real execution emitting both the party/adversary outcome and the public transcript. -/
  exec : {C : Finset ι} → (A : Adv C) → (∀ i, In i) →
    PMF (ExecutionOutcome ι Out C (AdvOut A) × Transcript)
  /-- On every supported run, `aborted tr = false` implies unanimous honest delivery (`o.Delivered`)
  and `aborted tr = true` implies unanimous honest abort (`o.Aborted`). -/
  aborted_iff_honest : ∀ {C : Finset ι} (A : Adv C) (t : ∀ i, In i) {o tr},
    (o, tr) ∈ (exec A t).support →
    (aborted tr = false → o.Delivered) ∧ (aborted tr = true → o.Aborted)

namespace TranscriptRealModel

variable {ι : Type} {In Out : ι → Type}

/-- Project a `TranscriptRealModel` to a `RealModel` whose adversary output includes `some tr`
whenever the corrupted coalition `C` is nonempty (and `none` when `C = ∅`). -/
@[expose] noncomputable def toPublicRealModel (model : TranscriptRealModel.{v} ι In Out) :
    RealModel.{0, v} ι In Out where
  Adv := model.Adv
  AdvOut A := model.AdvOut A × Option model.Transcript
  exec {C} A t :=
    (model.exec A t).map fun ⟨o, tr⟩ =>
      ⟨o.honestOut, (o.advOut, if C.Nonempty then some tr else none)⟩

end TranscriptRealModel

/-- **Public-transcript blame-audit layer** attached to a `TranscriptRealModel`: its sole field
`audit : model.Transcript → PMF (Option ι)` reads *only* the public broadcast transcript — taking
zero coalition `C`, zero adversary `A`, and zero adversary output parameters. -/
structure PublicBlameAuditLayer {ι : Type} {In Out : ι → Type}
    (model : TranscriptRealModel.{v} ι In Out) where
  /-- Purely public blame verification procedure invoked when `model.aborted tr = true`. -/
  audit : model.Transcript → PMF (Option ι)

namespace PublicBlameAuditLayer

variable {ι : Type} {In Out : ι → Type} {model : TranscriptRealModel.{v} ι In Out}

/-- Real-transcript soundness of a `PublicBlameAuditLayer` at threshold `k` with error
`ε_audit : ℝ≥0`: for every coalition `C` with `C.card ≤ k`, every adversary `A`, and every input
profile `t`, the probability under the real execution `model.exec A t` that the transcript aborts
without `layer.audit tr` identifying a corrupted party `c ∈ C` is at most `ε_audit`. -/
@[expose] def Sound (layer : PublicBlameAuditLayer model) (k : ℕ) (ε_audit : ℝ≥0) : Prop :=
  ∀ {C : Finset ι}, C.card ≤ k → ∀ (A : model.Adv C) (t : ∀ i, In i),
    Pr[(model.exec A t).bind fun ⟨_, tr⟩ =>
        if model.aborted tr then (layer.audit tr).map fun b => (true, b)
        else PMF.pure (false, none),
      {p | p.1 = true ∧ ¬ ∃ c ∈ C, p.2 = some c}] ≤ (ε_audit : ℝ)

/-- Upgrade `model` into a `BlamedRealModel` purely by post-processing the public transcript `tr`:
if `model.aborted tr = true`, attach `blame ← layer.audit tr`; otherwise attach `blame = none`. -/
@[expose] noncomputable def upgrade (layer : PublicBlameAuditLayer model) :
    BlamedRealModel.{v} ι In Out where
  Adv := model.Adv
  AdvOut A := model.AdvOut A × Option model.Transcript
  exec {C} A t :=
    (model.exec A t).bind fun ⟨o, tr⟩ =>
      let o' : ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript) :=
        ⟨o.honestOut, (o.advOut, if C.Nonempty then some tr else none)⟩
      if model.aborted tr then
        (layer.audit tr).map fun b => ⟨o', b⟩
      else
        PMF.pure ⟨o', none⟩

/-- Forgetting blame from `layer.upgrade` recovers `model.toPublicRealModel`. -/
theorem upgrade_toRealModel (layer : PublicBlameAuditLayer model) :
    layer.upgrade.toRealModel = model.toPublicRealModel := by
  unfold BlamedRealModel.toRealModel upgrade TranscriptRealModel.toPublicRealModel
  congr 1
  funext C A t
  simp only [PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun ⟨o, tr⟩ => ?_)).trans (PMF.bind_pure_comp _ _)
  by_cases hab : model.aborted tr = true
  · simp only [ite_eq_left hab, PMF.map_comp, Function.comp_def]
    exact PMF.map_const _ _
  · simp [hab]

private noncomputable def clampBlame [DecidableEq ι] {C : Finset ι} (hCne : C.Nonempty)
    (b : Option ι) : C :=
  match b with
  | some c => if hc : c ∈ C then ⟨c, hc⟩ else ⟨hCne.choose, hCne.choose_spec⟩
  | none => ⟨hCne.choose, hCne.choose_spec⟩

open Classical in
private noncomputable def attachClamped [DecidableEq ι] (layer : PublicBlameAuditLayer model)
    {C : Finset ι} (A : model.Adv C)
    (o' : ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)) :
    PMF (IdentifiableAbortOutcome ι Out C (model.AdvOut A × Option model.Transcript)) :=
  if hCne : C.Nonempty then
    if _ : ∃ i : ι, i ∉ C then
      if o'.Delivered then PMF.pure ⟨o', none⟩
      else
        match o'.advOut.2 with
        | some tr => (layer.audit tr).map fun b => ⟨o', some (clampBlame hCne b).val⟩
        | none => PMF.pure ⟨o', some hCne.choose⟩
    else
      match o'.advOut.2 with
      | some tr =>
        if model.aborted tr then
          (layer.audit tr).map fun b => ⟨o', some (clampBlame hCne b).val⟩
        else PMF.pure ⟨o', none⟩
      | none => PMF.pure ⟨o', none⟩
  else
    PMF.pure ⟨o', none⟩

open Classical in
private noncomputable def clampedDecDist [DecidableEq ι] (layer : PublicBlameAuditLayer model)
    {C : Finset ι} (A : model.Adv C) (deliv : Bool)
    (a' : model.AdvOut A × Option model.Transcript) :
    PMF (Sum (C × (model.AdvOut A × Option model.Transcript))
      (model.AdvOut A × Option model.Transcript)) :=
  if hCne : C.Nonempty then
    if _ : ∃ i : ι, i ∉ C then
      if deliv then PMF.pure (.inr a')
      else
        match a'.2 with
        | some tr => (layer.audit tr).map fun b => .inl (clampBlame hCne b, a')
        | none => PMF.pure (.inl (⟨hCne.choose, hCne.choose_spec⟩, a'))
    else
      match a'.2 with
      | some tr =>
        if model.aborted tr then
          (layer.audit tr).map fun b => .inl (clampBlame hCne b, a')
        else PMF.pure (.inr a')
      | none => PMF.pure (.inr a')
  else
    PMF.pure (.inr a')

private theorem real_bind_attachClamped_eq_joint_map [DecidableEq ι]
    (layer : PublicBlameAuditLayer model) {C : Finset ι} (A : model.Adv C) (t : ∀ i, In i) :
    (model.toPublicRealModel.exec A t).bind (layer.attachClamped A) =
      ((model.exec A t).bind fun ⟨o, tr⟩ =>
        if model.aborted tr then (layer.audit tr).map fun b => (o, tr, b)
        else PMF.pure (o, tr, none)).map fun ⟨o, tr, b⟩ =>
          if hCne : C.Nonempty then
            let o' : ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript) :=
              ⟨o.honestOut, (o.advOut, some tr)⟩
            if model.aborted tr then ⟨o', some (clampBlame hCne b).val⟩ else ⟨o', none⟩
          else
            ⟨⟨o.honestOut, (o.advOut, none)⟩, none⟩ := by
  simp only [TranscriptRealModel.toPublicRealModel, PMF.bind_map, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨o, tr⟩ hmem => ?_
  dsimp only [Function.comp_apply]
  have hcons := model.aborted_iff_honest A t hmem
  by_cases hCne : C.Nonempty
  · by_cases hab : model.aborted tr = true
    · have habort : o.Aborted := hcons.2 hab
      by_cases hH : ∃ i : ι, i ∉ C
      · obtain ⟨i₀, hi₀⟩ := hH
        have hnotDel : ¬ (⟨o.honestOut, (o.advOut, some tr)⟩ :
            ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)).Delivered :=
          fun hd => by simpa [habort i₀ hi₀] using hd i₀ hi₀
        simp only [ite_eq_left hCne]
        simp only [attachClamped, dite_eq_left hCne,
          dite_eq_left (show ∃ i : ι, i ∉ C from ⟨i₀, hi₀⟩), ite_eq_right hnotDel,
          ite_eq_left hab, PMF.map_comp, Function.comp_def]
      · simp only [attachClamped, dite_eq_left hCne, dite_eq_right hH, ite_eq_left hCne,
          ite_eq_left hab, PMF.map_comp, Function.comp_def]
    · have hfab : model.aborted tr = false := Bool.eq_false_iff.mpr hab
      have hdel : (⟨o.honestOut, (o.advOut, some tr)⟩ :
          ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)).Delivered :=
        hcons.1 hfab
      by_cases hH : ∃ i : ι, i ∉ C
      · simp only [ite_eq_left hCne]
        simp only [attachClamped, dite_eq_left hCne, dite_eq_left hH, ite_eq_left hdel,
          ite_eq_right hab, PMF.pure_map]
      · simp only [attachClamped, dite_eq_left hCne, dite_eq_right hH, ite_eq_left hCne,
          ite_eq_right hab, PMF.pure_map]
  · simp only [attachClamped, dite_eq_right hCne, ite_eq_right hCne]
    by_cases hab : model.aborted tr = true
    · simp only [ite_eq_left hab, PMF.map_comp, Function.comp_def]
      exact (PMF.map_const _ _).symm
    · simp only [ite_eq_right hab, PMF.pure_map]

private theorem upgrade_close_to_clamped [DecidableEq ι] {k : ℕ} {ε_audit : ℝ≥0}
    (layer : PublicBlameAuditLayer model) (haudit : layer.Sound k ε_audit)
    {C : Finset ι} (hC : C.card ≤ k) (A : model.Adv C) (t : ∀ i, In i) :
    StatDistLe (α := IdentifiableAbortOutcome ι Out C (model.AdvOut A × Option model.Transcript))
      (layer.upgrade.exec A t)
      ((model.toPublicRealModel.exec A t).bind (layer.attachClamped A)) ε_audit := by
  let joint : PMF (ExecutionOutcome ι Out C (model.AdvOut A) × model.Transcript × Option ι) :=
    (model.exec A t).bind fun ⟨o, tr⟩ =>
      if model.aborted tr then (layer.audit tr).map fun b => (o, tr, b)
      else PMF.pure (o, tr, none)
  let fReal : ExecutionOutcome ι Out C (model.AdvOut A) × model.Transcript × Option ι →
      IdentifiableAbortOutcome ι Out C (model.AdvOut A × Option model.Transcript) :=
    fun ⟨o, tr, b⟩ =>
      ⟨⟨o.honestOut, (o.advOut, if C.Nonempty then some tr else none)⟩,
        if model.aborted tr then b else none⟩
  let fClamp : ExecutionOutcome ι Out C (model.AdvOut A) × model.Transcript × Option ι →
      IdentifiableAbortOutcome ι Out C (model.AdvOut A × Option model.Transcript) :=
    fun ⟨o, tr, b⟩ =>
      if hCne : C.Nonempty then
        let o' : ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript) :=
          ⟨o.honestOut, (o.advOut, some tr)⟩
        if model.aborted tr then ⟨o', some (clampBlame hCne b).val⟩ else ⟨o', none⟩
      else
        ⟨⟨o.honestOut, (o.advOut, none)⟩, none⟩
  have hl : (layer.upgrade.exec A t :
      PMF (IdentifiableAbortOutcome ι Out C (model.AdvOut A × Option model.Transcript))) =
      joint.map fReal := by
    simp only [upgrade, joint, fReal, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨o, tr⟩ => ?_)
    by_cases hab : model.aborted tr = true
    · simp [hab, PMF.map_comp, Function.comp_def]
    · simp [hab]
  have hr : (model.toPublicRealModel.exec A t).bind (layer.attachClamped A) = joint.map fClamp :=
    real_bind_attachClamped_eq_joint_map layer A t
  have hmain : StatDistLe (joint.map fReal) (joint.map fClamp) ε_audit := by
    refine StatDistLe.of_map_eq_off_bad joint fReal fClamp
      {x | model.aborted x.2.1 = true ∧ ¬ ∃ c ∈ C, x.2.2 = some c} (fun ⟨o, tr, b⟩ hok => ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hok
      rcases hok with hnotAb | ⟨c, hc, rfl⟩
      · by_cases hCne : C.Nonempty
        · simp [fReal, fClamp, hCne, hnotAb]
        · simp [fReal, fClamp, hCne, hnotAb]
      · have hCne : C.Nonempty := ⟨c, hc⟩
        by_cases hab : model.aborted tr = true
        · simp [fReal, fClamp, hCne, hab, clampBlame, hc]
        · simp [fReal, fClamp, hCne, hab]
    · have hproj : joint.map (fun x => (model.aborted x.2.1, x.2.2)) =
          (model.exec A t).bind fun ⟨_, tr⟩ =>
            if model.aborted tr then (layer.audit tr).map fun b => (true, b)
            else PMF.pure (false, none) := by
        simp only [joint, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨_, tr⟩ => ?_)
        by_cases hab : model.aborted tr = true
        · simp [hab, PMF.map_comp, Function.comp_def]
        · simp [hab]
      have hpre : Pr[joint, {x | model.aborted x.2.1 = true ∧ ¬ ∃ c ∈ C, x.2.2 = some c}] =
          Pr[joint.map (fun x => (model.aborted x.2.1, x.2.2)),
            {p | p.1 = true ∧ ¬ ∃ c ∈ C, p.2 = some c}] := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [hpre, hproj]
      exact haudit hC A t
  rw [hl, hr]
  exact hmain

private theorem ideal_step_bind_attachClamped_eq [DecidableEq ι]
    (layer : PublicBlameAuditLayer model) {C : Finset ι} (A : model.Adv C)
    (y : ∀ i, Out i) (deliv : Bool) (a' : model.AdvOut A × Option model.Transcript) :
    layer.attachClamped A
        ⟨fun i _ => if C.Nonempty then (if deliv then some (y i) else none) else some (y i), a'⟩ =
      (layer.clampedDecDist A deliv a').map fun dec =>
        match dec with
        | .inl ⟨cheater, a''⟩ => ⟨⟨fun _ _ => none, a''⟩, some cheater.val⟩
        | .inr a'' => ⟨⟨fun i _ => some (y i), a''⟩, none⟩ := by
  by_cases hCne : C.Nonempty
  · by_cases hH : ∃ i : ι, i ∉ C
    · obtain ⟨i₀, hi₀⟩ := hH
      by_cases hdel : deliv = true
      · simp only [ite_eq_left hCne, ite_eq_left hdel]
        have hD : (⟨fun i _ => some (y i), a'⟩ :
            ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)).Delivered :=
          fun _ _ => rfl
        simp only [attachClamped, clampedDecDist, dite_eq_left hCne,
          dite_eq_left (show ∃ i : ι, i ∉ C from ⟨i₀, hi₀⟩), ite_eq_left hdel, ite_eq_left hD,
          PMF.pure_map]
      · simp only [ite_eq_left hCne, ite_eq_right hdel]
        have hND : ¬ (⟨fun _ _ => none, a'⟩ :
            ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)).Delivered :=
          fun hd => by simpa using hd i₀ hi₀
        simp only [attachClamped, clampedDecDist, dite_eq_left hCne,
          dite_eq_left (show ∃ i : ι, i ∉ C from ⟨i₀, hi₀⟩), ite_eq_right hdel, ite_eq_right hND]
        cases a'.2 with
        | none => simp
        | some tr => simp [PMF.map_comp, Function.comp_def]
    · have hOutNone : (⟨fun i _ => if deliv then some (y i) else none, a'⟩ :
          ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)) =
          ⟨fun _ _ => none, a'⟩ :=
        ExecutionOutcome.ext (funext fun i => funext fun hi => (hH ⟨i, hi⟩).elim) rfl
      have hOutSome : (⟨fun i _ => if deliv then some (y i) else none, a'⟩ :
          ExecutionOutcome ι Out C (model.AdvOut A × Option model.Transcript)) =
          ⟨fun i _ => some (y i), a'⟩ :=
        ExecutionOutcome.ext (funext fun i => funext fun hi => (hH ⟨i, hi⟩).elim) rfl
      simp only [attachClamped, clampedDecDist, dite_eq_left hCne, dite_eq_right hH,
        ite_eq_left hCne]
      cases htr : a'.2 with
      | none =>
        simp only [PMF.pure_map]
        rw [hOutSome]
      | some tr =>
        by_cases hab : model.aborted tr = true
        · simp only [ite_eq_left hab, PMF.map_comp, Function.comp_def]
          rw [hOutNone]
        · simp only [ite_eq_right hab, PMF.pure_map]
          rw [hOutSome]
  · simp only [attachClamped, clampedDecDist, dite_eq_right hCne, ite_eq_right hCne, PMF.pure_map]

/-- **Public-Transcript Blame Upgrade Theorem**: composing any `TranscriptRealModel` whose public
projection achieves `SecureWithAbort .unanimous k ε_base` with a purely public
`PublicBlameAuditLayer` (`audit : model.Transcript → PMF (Option ι)`, zero coalition/adversary
oracle!) that is `Sound k ε_audit` on real transcripts yields
`IdentifiableAbort k (ε_base + ε_audit)` with exact additive error `ε_base + ε_audit : ℝ≥0`. -/
theorem upgrade_identifiableAbort [DecidableEq ι]
    {k : ℕ} {ε_base ε_audit : ℝ≥0} {f : OptFunctionality ι In Out}
    (layer : PublicBlameAuditLayer model)
    (hbase : SecureWithAbort .unanimous k ε_base model.toPublicRealModel f)
    (haudit : layer.Sound k ε_audit) :
    IdentifiableAbort k (ε_base + ε_audit) layer.upgrade f := by
  intro C hC A
  change model.Adv C at A
  obtain ⟨Sb, hSb⟩ := hbase C hC A
  let Sb' : UnanimousAbortSimulator ι In Out C (model.AdvOut A × Option model.Transcript) := Sb
  let S_id : IdentifiableAbortSimulator ι In Out C (model.AdvOut A × Option model.Transcript) :=
    { State := Sb'.State
      chooseInput := Sb'.chooseInput
      decideOutcome := fun st yC =>
        (Sb'.decideUnanimous st yC).bind fun ⟨deliv, a'⟩ => layer.clampedDecDist A deliv a' }
  refine ⟨S_id, fun t => ?_⟩
  have h1 := upgrade_close_to_clamped layer haudit hC A t
  have h2 : StatDistLe ((model.toPublicRealModel.exec A t).bind (layer.attachClamped A))
      ((idealUnanimousAbort f C Sb' t).bind (layer.attachClamped A)) ε_base :=
    (hSb t).bind_left (layer.attachClamped A)
  have hEq : (idealUnanimousAbort f C Sb' t).bind (layer.attachClamped A) =
      idealIdentifiableAbort f C S_id t := by
    dsimp only [idealUnanimousAbort, idealIdentifiableAbort, S_id]
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨t'C, st⟩ => ?_)
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨deliv, a'⟩ => ?_)
    dsimp only [Function.comp_apply]
    simpa [PMF.map_comp, Function.comp_def] using
      (ideal_step_bind_attachClamped_eq layer A y deliv a').trans
        (congrArg (PMF.map · _) (funext fun dec => by rcases dec with ⟨c, a''⟩ | a'' <;> rfl))
  rw [add_comm]
  exact h1.trans (hEq ▸ h2)

/-- Corollary: `PublicBlameAuditLayer.upgrade` satisfies `NoFalseAccusation` up to
`ε_base + ε_audit` and `SecureWithAbort .selective` with error `ε_base + ε_audit`. -/
theorem upgrade_noFalseAccusation_and_abort [DecidableEq ι]
    {k : ℕ} {ε_base ε_audit : ℝ≥0} {f : OptFunctionality ι In Out}
    (layer : PublicBlameAuditLayer model)
    (hbase : SecureWithAbort .unanimous k ε_base model.toPublicRealModel f)
    (haudit : layer.Sound k ε_audit) :
    (∀ {C : Finset ι}, C.card ≤ k → ∀ (A : model.Adv C) (t : ∀ i, In i),
        Pr[layer.upgrade.exec A t, {o | ¬ o.NoFalseAccusation}] ≤ (ε_base + ε_audit : ℝ≥0)) ∧
      SecureWithAbort .selective k (ε_base + ε_audit) layer.upgrade.toRealModel f :=
  let hid := layer.upgrade_identifiableAbort hbase haudit
  ⟨fun hC A t => hid.prob_falseAccusation_le hC A t, hid.toSecureWithAbort⟩

end PublicBlameAuditLayer

/-! ### 3. Zero-Oracle Instantiation: `F_Com`-Hybrid Coin Flip as `PublicBlameAuditLayer` -/

section FComPublicBlameInstance

/-- The two-phase `F_Com`-hybrid `m`-party commit-and-reveal coin-flipping protocol packaged as a
`TranscriptRealModel` emitting the public reveal vector `Fin m → Option Bool` and public abort bit
`decide (∃ i, reveals i = none)`. -/
@[expose] noncomputable def fComCoinFlipTranscriptModel (m : ℕ) :
    TranscriptRealModel.{0} (Fin m) (fun _ => Unit) (fun _ => Bool) where
  Transcript := Fin m → Option Bool
  aborted reveals := decide (∃ i : Fin m, reveals i = none)
  Adv C := FComCoinFlipAdversary m C
  AdvOut _ := PUnit
  exec {C} A _ :=
    A.commit.bind fun bC =>
      (PMF.uniformOfFintype ({i : Fin m // i ∉ C} → Bool)).bind fun bH =>
        (A.decideOpen bC bH).map fun openOk =>
          let reveals := fComReveals bC bH openOk
          let dec := fComCoinFlipDecision reveals
          (⟨fun _ _ => dec.1, ()⟩, reveals)
  aborted_iff_honest := by
    intro C A _ o tr ho
    rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨bC, _, ho⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp ho with ⟨bH, _, ho⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp ho with ⟨openOk, _, hEq⟩
    cases hEq
    constructor
    · intro hfalse i _
      have hall : ∀ j : Fin m, (fComReveals bC bH openOk j).isSome := by
        intro j
        cases h : fComReveals bC bH openOk j with
        | some _ => rfl
        | none =>
          have htrue : decide (∃ k : Fin m, fComReveals bC bH openOk k = none) = true :=
            decide_eq_true ⟨j, h⟩
          simp [htrue] at hfalse
      simp [fComCoinFlipDecision, dite_eq_left hall]
    · intro htrue i _
      have hex : ∃ j : Fin m, fComReveals bC bH openOk j = none := of_decide_eq_true htrue
      rcases hex with ⟨j, hj⟩
      have hnotAll : ¬ ∀ k : Fin m, (fComReveals bC bH openOk k).isSome := by
        intro hall
        have := hall j
        simp [hj] at this
      simp only [fComCoinFlipDecision, dite_eq_right hnotAll]
      split_ifs <;> rfl

/-- Purely public blame-audit layer for `fComCoinFlipTranscriptModel m`: inspects *only* the public
reveal transcript `reveals : Fin m → Option Bool` via `(fComCoinFlipDecision reveals).2` (zero `{C}`
and zero `A` arguments!). -/
@[expose] noncomputable def fComPublicBlameLayer (m : ℕ) :
    PublicBlameAuditLayer (fComCoinFlipTranscriptModel m) where
  audit reveals := PMF.pure (fComCoinFlipDecision reveals).2

/-- Exact `0`-error soundness of `fComPublicBlameLayer m` for all coalitions `C` of size `≤ m - 1`
(including `C = ∅`, where honest parties never abort). -/
theorem fComPublicBlameLayer_sound (m : ℕ) :
    (fComPublicBlameLayer m).Sound (m - 1) 0 := by
  intro C _ A t
  have hz : (((fComCoinFlipTranscriptModel m).exec A t).bind fun ⟨_, tr⟩ =>
      if (fComCoinFlipTranscriptModel m).aborted tr then
        ((fComPublicBlameLayer m).audit tr).map fun b => (true, b)
      else PMF.pure (false, none)).toOuterMeasure
        {p | p.1 = true ∧ ¬ ∃ c ∈ C, p.2 = some c} = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun p hp hbad => ?_
    rcases (PMF.mem_support_bind_iff _ _ _).mp hp with ⟨⟨o, tr⟩, htr, hp⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp htr with ⟨bC, _, htr⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp htr with ⟨bH, _, htr⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp htr with ⟨openOk, _, hEq⟩
    cases hEq
    by_cases hab : (fComCoinFlipTranscriptModel m).aborted (fComReveals bC bH openOk) = true
    · simp only [hab, ↓reduceIte, fComPublicBlameLayer, PMF.pure_map,
        PMF.mem_support_pure_iff] at hp
      subst hp
      have hex : ∃ j : Fin m, fComReveals bC bH openOk j = none := of_decide_eq_true hab
      rcases hex with ⟨j, hj⟩
      have hnotAll : ¬ ∀ k : Fin m, (fComReveals bC bH openOk k).isSome := by
        intro hall
        have := hall j
        simp [hj] at this
      have hbadSet : (Finset.univ.filter fun k : Fin m =>
          (fComReveals bC bH openOk k).isNone).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩⟩
      have hbl : (fComCoinFlipDecision (fComReveals bC bH openOk)).2 =
          some ((Finset.univ.filter fun k : Fin m =>
            (fComReveals bC bH openOk k).isNone).min' hbadSet) := by
        rw [fComCoinFlipDecision, dite_eq_right hnotAll]
        dsimp only
        rw [dite_eq_left hbadSet]
      have hmem := fComCoinFlipDecision_blame_mem bC bH openOk hbl
      exact hbad.2 ⟨_, hmem, hbl⟩
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hp
      subst hp
      exact Bool.false_ne_true hbad.1
  change ((((fComCoinFlipTranscriptModel m).exec A t).bind _).toOuterMeasure _).toReal ≤ 0
  rw [hz, ENNReal.toReal_zero]

/-- The public projection of `fComCoinFlipTranscriptModel m` achieves exact
`SecureWithAbort .unanimous (m - 1) 0` (via `fComCoinFlip_identifiableAbort`). -/
theorem fComCoinFlipTranscriptModel_unanimous (m : ℕ) [NeZero m] :
    SecureWithAbort .unanimous (m - 1) 0
      (fComCoinFlipTranscriptModel m).toPublicRealModel (coinFlipFunctionality m) := by
  have hunan := (fComCoinFlip_identifiableAbort m).2
  intro C hC A
  change FComCoinFlipAdversary m C at A
  obtain ⟨S, hS⟩ := hunan C hC A
  let S0 : UnanimousAbortSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C
      (Option (Fin m → Option Bool)) := S
  let S' : UnanimousAbortSimulator (Fin m) (fun _ => Unit) (fun _ => Bool) C
      (PUnit × Option (Fin m → Option Bool)) :=
    { State := S0.State
      chooseInput := S0.chooseInput
      decideUnanimous := fun st yC =>
        (S0.decideUnanimous st yC).map fun ⟨d, a⟩ => (d, ((), a)) }
  refine ⟨S', fun t => ?_⟩
  let lift : ExecutionOutcome (Fin m) (fun _ => Bool) C (Option (Fin m → Option Bool)) →
      ExecutionOutcome (Fin m) (fun _ => Bool) C (PUnit × Option (Fin m → Option Bool)) :=
    fun o => ⟨o.honestOut, ((), o.advOut)⟩
  have hreal : ((fComCoinFlipTranscriptModel m).toPublicRealModel.exec A t :
      PMF (ExecutionOutcome (Fin m) (fun _ => Bool) C (PUnit × Option (Fin m → Option Bool)))) =
      ((fComCoinFlipRealModel m).toRealModel.exec A t).map lift := by
    simp [TranscriptRealModel.toPublicRealModel, fComCoinFlipTranscriptModel,
      BlamedRealModel.toRealModel, fComCoinFlipRealModel, lift, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have hideal : idealUnanimousAbort (coinFlipFunctionality m) C S' t =
      (idealUnanimousAbort (coinFlipFunctionality m) C S0 t).map lift := by
    dsimp only [idealUnanimousAbort, S']
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    simp [lift, PMF.map_comp, Function.comp_def]
  change StatDistLe
    (α := ExecutionOutcome (Fin m) (fun _ => Bool) C (PUnit × Option (Fin m → Option Bool)))
    ((fComCoinFlipTranscriptModel m).toPublicRealModel.exec A t)
    (idealUnanimousAbort (coinFlipFunctionality m) C S' t) 0
  rw [hreal, hideal]
  exact (hS t).map lift

end FComPublicBlameInstance

/-! ### 4. Unified Dishonest-Majority MPC Landscape Theorem -/

/-- **Unified Dishonest-Majority MPC Landscape Theorem**: for `m ≥ 2` parties and any
dishonest-majority corruption threshold `k` with `(m + 1) / 2 ≤ k ≤ m - 1`:
1. (*Cleve barrier — non-aborting GOD*) No `sc.length`-message plain point-to-point coin-flipping
   protocol with agreement `agree` achieves `GuaranteedOutputDelivery k ε` on the
   representative-party fail-stop model for `ε < (agree - 1 / 2) / (2 * sc.length + 1)`.
2. (*Cleve barrier — non-aborting plain and detectable fairness*) Nor does it achieve
   `PlainFairSecurity k ε` or `DetectableFairSecurity k ε` for
   `(3 / 2) * ε < (agree - 1 / 2) / (2 * sc.length + 1)`.
3. (*Standard SPDZ unanimous abort*) Over any prime field `ZMod q`, standard SPDZ
   (`spdzActiveRealModel C owner` over `SPDZCircuit.Active`, zero blame oracle) achieves
   `SecureWithAbort .unanimous k ((2 : ℝ≥0) / q)` for any arithmetic circuit `C`.
4. (*Public-transcript per-party MAC identifiable abort*) Over any prime field `ZMod q`,
   `perPartyMacIdAbortRealModel C owner` (purely public `publicPerPartyMacBlame`) achieves
   `IdentifiableAbort k ((1 : ℝ≥0) / q)` for any arithmetic circuit `C`.
5. (*`F_Com`-hybrid coin flipping with identifiable abort*) The two-phase commit-and-reveal coin
   flip `fComCoinFlipRealModel m` achieves exact `IdentifiableAbort k 0` (contrasting directly
   with the Cleve fairness barrier).
6. (*`(F_RabinOT, F_CT, F_Com, F_ZK^Ω)`-hybrid Malicious GMW unanimous abort*) For any deterministic
   Boolean circuit `Cbool`, Crépeau's `3 * secParam`-Rabin-OT GMW compiler achieves
   `SecureWithAbort .unanimous k (gmwRabinOTError m wIn wOut secParam Cbool)`. -/
theorem dishonestMajority_mpc_landscape {m q inCount outCount wIn wOut secParam : ℕ} (hm : 2 ≤ m)
    [NeZero m] [Fact (Nat.Prime q)] {k : ℕ} (hkLo : (m + 1) / 2 ≤ k) (hkHi : k ≤ m - 1)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (qMsg : QuitMsgs sc)
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (Cbool : Circuit Boolean.signature (m * wIn) (m * wOut))
    (defaultIn : (i : Fin m) → BitString wIn) :
    (∀ ε : ℝ≥0, (ε : ℝ) < (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) →
        ¬ GuaranteedOutputDelivery k ε (multipartyRepFailStopRealModel hm proto qMsg)
            (coinFlipFunctionality m)) ∧
      (∀ ε : ℝ≥0, (3 / 2 : ℝ) * (ε : ℝ) <
          (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) →
        ¬ PlainFairSecurity k ε (multipartyRepFailStopRealModel hm proto qMsg).toRealModel
            (coinFlipFunctionality m) ∧
          ¬ DetectableFairSecurity k ε (multipartyRepFailStopRealModel hm proto qMsg)
            (coinFlipFunctionality m)) ∧
      SecureWithAbort .unanimous k ((2 : ℝ≥0) / q)
        (spdzActiveRealModel C owner) (spdzCircuitFunctionality C owner) ∧
      IdentifiableAbort k ((1 : ℝ≥0) / q)
        (perPartyMacIdAbortRealModel C owner) (spdzCircuitFunctionality C owner) ∧
      IdentifiableAbort k 0 (fComCoinFlipRealModel m) (coinFlipFunctionality m) ∧
      SecureWithAbort .unanimous k (MaliciousGMW.gmwRabinOTError m wIn wOut secParam Cbool)
        (MaliciousGMW.idealHybridRealModel (gmwRabinOTProtocol m wIn wOut secParam Cbool)
          rabinOTWorld)
        (OptFunctionality.ofTotalFunctionality defaultIn
          (Functionality.ofDeterministic (circuitFunctionality m wIn wOut Cbool))) := by
  have hkm : k ≤ m := Nat.le_trans hkHi (Nat.sub_le m 1)
  exact ⟨fun ε hε => cleve_multiparty_dishonestMajority_god_impossibility hm proto qMsg hkLo hε,
    fun ε hε =>
      cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility hm proto qMsg hkLo hε,
    (spdzActive_secureWithAbort_unanimous C owner).1.mono hkHi le_rfl,
    (perPartyMacIdAbort_identifiableAbort C owner).1.mono hkHi le_rfl,
    (fComCoinFlip_identifiableAbort m).1.mono hkHi le_rfl,
    (gmwRabinOT_secureWithAbort_unanimous m wIn wOut secParam Cbool defaultIn).1.mono hkm le_rfl⟩

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
