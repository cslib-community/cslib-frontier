/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Converse
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Typed-Push Lift for `UCSignature` (`sigProtocol` vs. `fsig`)

Original library infrastructure (no cited theorem) lifting the two-party, single-session,
static-corruption UC signature construction (`UCSignature.{Realize,Concrete,ExecCut,Converse}`) onto
the statically typed single-token push runtime (`UC.TypedPush.{PullBridge,PullBridgeConcrete,
Concrete}`; advancing `#8377`, `#10521`, `#11047`).

## Scope and model boundary

Every theorem holds strictly for the **embedded** pull-model wrappers (`ucProtoComp`, `ucAdvComp`,
`ucEnvComp`) inside `ucTypedPushSystem` over the three-role `PushRole` wiring, with explicit
external-query bounds on `Z` and `A` and sufficient fuel `ucPullBridgeFuel`. No equivalence to
interactive Turing machine UC security ([Canetti2004], [Canetti2020]) or arbitrary native
`PushComponent` adversaries/environments is claimed. `UCSignature` boundaries remain in force:
three-step pull exchanges (`tickKeyGen`, `tickSign`, `tickVerify`); sealed `(pk, sk)` in
`sigResource S` for corrupt signer `0 ∈ C` (`#8377`); and `sigSource` / `sigExecCutSource`
(`AdversaryRequestCostBounded` and poly-time `WordInterface.requestCost` bounds on `Z`, `#5293`,
`#10521`) plus explicit external-query and fuel hypotheses.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision (ePrint 2003/239), Sections 2.2 and 2.3, Theorem 2.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. External-query and sampling budgets for `sigSim`, `sigProtocol`, and `fsig` -/

/-- Every activation of `sigSim S` makes at most `2` external queries to `fsig`'s routed network
port, independent of `S`, `κ`, `C`, and state. Private coin draws in `S.sign` are not counted. -/
theorem sigSim_isExtQueryBounded_two (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    (sigSim S κ C).IsExtQueryBounded 2 := by
  intro q keys
  rcases keys with ⟨pk, sk⟩
  rcases q with p | (_ | _ | _)
  · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure.mono (by omega)
  · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure.mono (by omega)
  · refine ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun r => ?_
    rcases r with _ | (_ | (_ | msg) | _ | _) <;>
      try exact OracleComp.IsCostBounded.pure _ 1
    exact ((ProbOracleComp.IsQueryBounded.sample (S.sign sk msg)).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (by omega)
  · refine ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun r => ?_
    rcases r with _ | (_ | _ | (_ | ⟨pk', msg, sig⟩) | _) <;>
      try exact OracleComp.IsCostBounded.pure _ 1
    exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem not_isCostBounded_zero_deliverSign (p : ProbComp (List Bool)) :
    ¬ OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ => 1)
      (ProbOracleComp.sample (spec := netSpec (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR)) p >>= fun sig =>
        queryNet (.inr (.deliverSign sig)) >>= fun _ =>
          pure ((.inr () : RoutedNetR SigOutput Unit), (([], []) : List Bool × List Bool))) 0 := by
  induction p using OracleComp.induction with
  | pure _ => exact fun hb => absurd (OracleComp.IsCostBounded.liftBind_iff.mp hb).1 (by simp)
  | query_bind _ _ ih =>
    exact fun hb => ih 0 ((OracleComp.IsCostBounded.liftBind_iff.mp hb).2 0)

/-- Exact tightness of `sigSim_isExtQueryBounded_two`: on `.inr .tickSign`, receiving a pending
message forces a second external query (`.deliverSign`). -/
theorem not_isExtQueryBounded_one_sigSim (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ (sigSim S κ C).IsExtQueryBounded 1 := by
  intro h
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (h (.inr .tickSign) ([], []))).2
    (Sum.inr (SigBackR.signPending (some [])))
  exact not_isCostBounded_zero_deliverSign (S.sign [] []) h1

/-- Composing `sigSim S` with any `qA`-external-query-bounded adversary yields external-query
budget `2 * qA` per activation. -/
theorem isExtQueryBounded_compSim_sigSim (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (κ qA : ℕ) (C : Finset (Fin 2)) (hA : (A κ C).IsExtQueryBounded qA) :
    ((compSim (sigSim S) A) κ C).IsExtQueryBounded (2 * qA) := by
  simpa only [compSim, Nat.mul_comm] using hA.comp (sigSim_isExtQueryBounded_two S κ C)

private theorem isQueryBounded_probSample {ι α : Type} {spec : ι → Type}
    {p : ProbComp α} {n : ℕ} (hp : OracleComp.IsQueryBounded p n) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) p) n := by
  induction hp with
  | pure _ _ => exact OracleComp.IsCostBounded.pure _ _
  | liftBind _ _ _ _ ih =>
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun a => (ih a).mono (by omega)⟩

private theorem sigProtocol_isBounded (S : WordSignatureScheme) (κ qK qS : ℕ) (C : Finset (Fin 2))
    (hK : (S.keyGen κ).IsQueryBounded qK) (hS : ∀ sk msg, (S.sign sk msg).IsQueryBounded qS) :
    (sigProtocol S κ C).IsBounded (max qK qS) := by
  refine ⟨?_, fun q ⟨slots, ⟨pk, sk⟩, reg⟩ => ?_⟩
  · have hinit : OracleComp.IsQueryBounded
        ((fun keys => (({} : SigSlots), keys, false)) <$> S.keyGen κ) qK :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr hK
    exact ((show (sigProtocol S κ C).init =
        (fun keys => (({} : SigSlots), keys, false)) <$> S.keyGen κ by
      simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        sigHybrid, sigResource, Machine.comp, map_eq_bind_pure_comp, bind_assoc, pure_bind]
      rfl) ▸ hinit).mono (le_max_left qK qS)
  · rcases q with ⟨i, x⟩ | (_ | _ | _)
    · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        sigHybrid, sigResource, Machine.comp, StateT.run]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    · cases hps : slots.pendingSign <;> cases reg <;>
        simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
          sigHybrid, sigResource, Machine.comp, StateT.run, hps, ↓reduceIte,
          Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Bool.false_eq_true]
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · exact ((isQueryBounded_probSample (hS sk _)).bind
          fun _ => OracleComp.IsCostBounded.pure _ 0).mono (le_max_right qK qS)
    · dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        sigHybrid, sigResource, Machine.comp, StateT.run]
      cases slots.pendingVerify <;> exact OracleComp.IsCostBounded.pure _ _

/-- Total sampling-call budget for a `fuel`-step `ucTypedPushSystem` run of `sigProtocol S`,
given per-call sampling bounds `qK` on `S.keyGen κ` and `qS` on `S.sign`. -/
theorem isQueryBounded_run_sigProtocol_typedPush (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R) (κ qK qS tA tZ fuel : ℕ) (z : List Bool)
    (hK : (S.keyGen κ).IsQueryBounded qK) (hS : ∀ sk msg, (S.sign sk msg).IsQueryBounded qS)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) :
    (run (ucTypedPushSystem (sigProtocol S) A C Z κ) z fuel).IsQueryBounded
      (tA + max qK qS + fuel * max tZ (max tA (max qK qS))) :=
  isQueryBounded_run_ucTypedPushSystem (sigProtocol_isBounded S κ qK qS C hK hS) hA hZ fuel

private theorem sigSim_isBounded (S : WordSignatureScheme) (κ qK qS : ℕ) (C : Finset (Fin 2))
    (hK : (S.keyGen κ).IsQueryBounded qK) (hS : ∀ sk msg, (S.sign sk msg).IsQueryBounded qS) :
    (sigSim S κ C).IsBounded (max qK (qS + 2)) := by
  refine ⟨hK.mono (le_max_left _ _), fun q ⟨pk, sk⟩ => ?_⟩
  have h1 : ∀ {ι α : Type} {spec : ι → Type} (u : ι) (f : spec u → α) (m : ℕ), 1 ≤ m →
      OracleComp.IsQueryBounded (ProbOracleComp.query u >>= fun r => pure (f r)) m :=
    fun _ _ _ hm =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hm, fun _ => OracleComp.IsCostBounded.pure _ _⟩
  have hmax : qS + 2 ≤ max qK (qS + 2) := le_max_right qK (qS + 2)
  rcases q with p | (_ | _ | _)
  · exact h1 _ _ _ (by omega)
  · exact h1 _ _ _ (by omega)
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun r => ?_⟩
    rcases r with _ | (_ | (_ | msg) | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ _
    exact ((isQueryBounded_probSample (hS sk msg)).bind fun _ => h1 _ _ 1 le_rfl).mono (by omega)
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by omega, fun r => ?_⟩
    rcases r with _ | (_ | _ | (_ | ⟨_, _, _⟩) | _) <;> try exact OracleComp.IsCostBounded.pure _ _
    exact h1 _ _ _ (by omega)

/-- Total sampling-call budget for a `fuel`-step `ucTypedPushSystem` run of `fsig.toProtocol`
with `compSim (sigSim S) A`, using `fsig_isBounded` (`0` protocol calls). -/
theorem isQueryBounded_run_fsig_typedPush (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R) (κ qK qS tA tZ fuel : ℕ) (z : List Bool)
    (hK : (S.keyGen κ).IsQueryBounded qK) (hS : ∀ sk msg, (S.sign sk msg).IsQueryBounded qS)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) :
    let tS := ucCompSimBound (max qK (qS + 2)) tA
    (run (ucTypedPushSystem fsig.toProtocol (compSim (sigSim S) A) C Z κ) z fuel).IsQueryBounded
      (tS + 0 + fuel * max tZ (max tS 0)) :=
  isQueryBounded_run_ucTypedPushSystem (fsig_isBounded κ C)
    (hA.comp (sigSim_isBounded S κ qK qS C hK hS)) hZ fuel

/-! ### 2. Concrete typed-push security (corrupt signer and EUF-CMA reduction) -/

/-- Exact `0`-advantage concrete `Game.IndistinguishableWithin` bound whenever `0 ∈ test.corrupted`
and both sides meet their `ucPullBridgeFuel` thresholds (`tA` real, `2 * tA` ideal). -/
theorem sig_typedPush_corrupt_indistinguishableWithin (S : WordSignatureScheme) {Q R : Type}
    {Resource : Type*} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (fuel₁ fuel₂ : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 SigInput SigOutput Q R → Prop}
    (hcor : ∀ κ r test, Within κ r test → (0 : Fin 2) ∈ test.corrupted)
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (2 * tA) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (sigProtocol S) A fuel₁)
      (ucTypedPushGame fsig.toProtocol (compSim (sigSim S) A) fuel₂) Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hfuel₁, hfuel₂⟩ := hsuff κ r test hw
  rw [ucTypedPushGame_eq_ucGame (sigProtocol S) A fuel₁ hZ hA hfuel₁,
    ucTypedPushGame_eq_ucGame fsig.toProtocol (compSim (sigSim S) A) fuel₂ hZ
      (isExtQueryBounded_compSim_sigSim S A κ tA test.corrupted hA) hfuel₂]
  have heq : ucGame (sigProtocol S) A test κ =
      ucGame fsig.toProtocol (compSim (sigSim S) A) test κ :=
    eval_exec_sigProtocol_of_mem S A (hcor κ r test hw) test.env κ test.aux
  rw [heq, Game.advantage_self]

/-- Absorbed signing-query upper bound `max tA 1 * bZ` for `ucForger`. -/
theorem sig_typedPush_ucForger_isQueryBounded (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R) (κ bZ tA : ℕ) (z pk : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA) :
    (ucForger S C (absorbAdversary C A Z) (fun _ => pure z) κ pk).IsQueryBounded
      (max tA 1 * bZ) := by
  refine isQueryBounded_ucForger S C (absorbAdversary C A Z) (fun _ => pure z) κ _ pk fun _ hz => ?_
  rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact Machine.isExtQueryBounded_link
    (Machine.isExtQueryBounded_liftRight (partySpec 2 SigInput SigOutput) hA) hZ

/-- Concrete honest-signer (`0 ∉ C`) EUF-CMA upper bound for `ucTypedPushSystem`. -/
theorem sig_typedPush_advantage_le_eufCma (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (Z : Environment 2 SigInput SigOutput Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (2 * tA) ≤ fuel₂) :
    Game.advantage (exec (ucTypedPushSystem (sigProtocol S) A C Z κ) z fuel₁).eval
        (exec (ucTypedPushSystem fsig.toProtocol (compSim (sigSim S) A) C Z κ) z fuel₂).eval ≤
      Game.succProbability
        (S.eufCmaGame (ucForger S C (absorbAdversary C A Z) (fun _ => pure z)) κ).eval := by
  rw [eval_exec_ucTypedPushSystem (sigProtocol S) A C Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem fsig.toProtocol (compSim (sigSim S) A) C Z κ z hZ
      (isExtQueryBounded_compSim_sigSim S A κ tA C hA) hfuel₂]
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using
    advantage_sigProtocol_le_eufCma S A h0 Z (fun _ => pure z) κ

/-! ### 3. Asymptotic `Computational.Close` and `Profile.execCut` lifts -/

/-- Lift `sig_close` to embedded `ucTypedPushSystem` executions with separate fuel schedules. -/
theorem sig_typedPush_close (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hZ : (absorbAdversary C A Z).IsPPT sigPartyPort sigRealNetPort)
    (hfit : Computational.ProtocolCap sigPartyPort sigTickPort (sigProtocol S) A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZqb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAqb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (sigProtocol S) A C Z κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem fsig.toProtocol (compSim (sigSim S) A) C Z κ) z
        (fuel₂ κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ _ C Z κ z
    (hZqb κ z) (hAqb κ) (hfuel₁ κ z)).trans <| (sig_close S hS A C Z hZ hfit).trans <|
    Computational.Close.of_eval_eq fun κ z => (eval_exec_ucTypedPushSystem _ _ C Z κ z
      (hZqb κ z) (isExtQueryBounded_compSim_sigSim S A κ (tA κ) C (hAqb κ)) (hfuel₂ κ z)).symm

/-- Lift `sig_execCut_witness` (from `sigExecCutSource ctl`) to `ucTypedPushSystem`. -/
theorem sig_typedPush_execCut_close (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput Q R}
    (hZ : (sigExecCutSource ctl).Tests sigPartyPort ctl A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZqb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAqb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (sigProtocol S) A C Z κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem fsig.toProtocol (compSim (sigSim S) A) C Z κ) z
        (fuel₂ κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ _ C Z κ z
    (hZqb κ z) (hAqb κ) (hfuel₁ κ z)).trans <|
    ((sig_execCut_witness S hS ctl hA).close C Z hZ).trans <|
    Computational.Close.of_eval_eq fun κ z => (eval_exec_ucTypedPushSystem _ _ C Z κ z
      (hZqb κ z) (isExtQueryBounded_compSim_sigSim S A κ (tA κ) C (hAqb κ)) (hfuel₂ κ z)).symm

/-- Dummy-adversary `Profile.execCut` typed-push lift using `sigSim S` directly. -/
theorem sig_typedPush_dummy_execCut_close (S : WordSignatureScheme) (hS : S.EUFCMA)
    (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)}
    (hZ : (sigExecCutSource sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)) C Z)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZqb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (sigProtocol S)
        (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit))
        C Z κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem fsig.toProtocol (sigSim S) C Z κ) z (fuel₂ κ z)) :=
  (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem (sigProtocol S)
    (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)) C Z κ z
    (hZqb κ z) (Machine.isExtQueryBounded_id _) (hfuel₁ κ z)).trans <|
    ((sig_execCut_dummy_witness S hS).close C Z hZ).trans <|
    Computational.Close.of_eval_eq fun κ z => (eval_exec_ucTypedPushSystem _ _ C Z κ z
      (hZqb κ z) (sigSim_isExtQueryBounded_two S κ C) (hfuel₂ κ z)).symm

/-- Closed uniform strict-PPT output law (`IsPPT encBool`) for the fueled typed-push real run. -/
theorem isPPT_real_exec_sig_typedPush_execCut (S : WordSignatureScheme) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput Q R}
    (hZ : (sigExecCutSource ctl).Tests sigPartyPort ctl A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZqb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAqb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => exec (ucTypedPushSystem (sigProtocol S) A C Z κ) z (fuel κ z)) :=
  (isPPT_real_exec_sig_execCut S ctl hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZqb κ z) (hAqb κ) (hfuel κ z)).symm

/-- Closed uniform strict-PPT output law (`IsPPT encBool`) for the fueled typed-push ideal run. -/
theorem isPPT_ideal_exec_sig_typedPush_execCut (S : WordSignatureScheme) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput Q R}
    (hZ : (sigExecCutSource ctl).Tests sigPartyPort ctl A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZqb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAqb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (ucTypedPushSystem fsig.toProtocol (compSim (sigSim S) A) C Z κ) z (fuel κ z)) :=
  (isPPT_ideal_exec_sig_execCut S ctl hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZqb κ z)
      (isExtQueryBounded_compSim_sigSim S A κ (tA κ) C (hAqb κ)) (hfuel κ z)).symm

/-! ### 4. Converse and unforgeability separation on `ucTypedPushSystem` -/

/-- Exact typed-push unforgeability separation at `C = ∅` against any `tS`-query simulator. -/
theorem sig_typedPush_advantage_sigForgerEnv_eq (S : WordSignatureScheme)
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit))
    (forger : Forger) (κ q tS fuel₁ fuel₂ : ℕ) (z : List Bool)
    (hf : ∀ pk, ProbOracleComp.IsQueryBounded (forger κ pk) q)
    (hsim : (sim κ ∅).IsExtQueryBounded tS)
    (hfuel₁ : ucPullBridgeFuel (3 * q + 6) 1 ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel (3 * q + 6) tS ≤ fuel₂) :
    Game.advantage
        (exec (ucTypedPushSystem (sigProtocol S)
          (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit))
          ∅ (sigForgerEnv forger) κ) z fuel₁).eval
        (exec (ucTypedPushSystem fsig.toProtocol sim ∅ (sigForgerEnv forger) κ) z fuel₂).eval =
      Game.succProbability (S.eufCmaGame forger κ).eval := by
  have hZ := sigForgerEnv_isQueryBounded forger κ q hf z
  rw [eval_exec_ucTypedPushSystem (sigProtocol S)
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)) ∅
      (sigForgerEnv forger) κ z hZ (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_exec_ucTypedPushSystem fsig.toProtocol sim ∅ (sigForgerEnv forger) κ z hZ hsim hfuel₂,
    eval_exec_sigProtocol_sigForgerEnv S forger κ z, eval_exec_fsig_sigForgerEnv sim forger κ z,
    Game.advantage_pure_false]

private def truncForger (K : ℕ → ℕ) (forger : Forger) : Forger :=
  fun κ pk => if pk.length ≤ K κ then forger κ pk else pure ([], [])

private theorem isOraclePPT_truncForger {K : ℕ → ℕ}
    (hK : ComputableInPolyTime K encUnary encUnary) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPT (encProd encBits encBits) (truncForger K forger) := by
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length ≤ K p.1))
      (encProd encUnary encBits) encBool := by realize_ppt
  have hite := IsOraclePPTOn.ite hcond hforger
    (ComputableInPolyTime.const ([], [])).isPPTOn.isOraclePPTOn
  rwa [show (fun p : ℕ × List Bool => if p.2.length ≤ K p.1 then forger p.1 p.2
      else ProbOracleComp.sample (pure ([], []))) = fun p => truncForger K forger p.1 p.2 from
    funext fun _ => by simp only [truncForger, ProbOracleComp.sample_pure]] at hite

/-- Necessity of `S.EUFCMA` from embedded typed-push dummy-adversary closeness with uniform
`pk`-independent forger query bounds (truncating keys outside `S.keyGen`'s length bound). -/
theorem eufCma_of_typedPush_dummy (S : WordSignatureScheme)
    (sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit))
    (tS : ℕ → ℕ) (hsim : ∀ κ, (sim κ ∅).IsExtQueryBounded (tS κ))
    (hclose : ∀ (forger : Forger), IsOraclePPT (encProd encBits encBits) forger →
      ∀ (qF : ℕ → ℕ), (∀ κ pk, ProbOracleComp.IsQueryBounded (forger κ pk) (qF κ)) →
      Computational.Close
        (fun κ z => exec (ucTypedPushSystem (sigProtocol S)
          (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit))
          ∅ (sigForgerEnv forger) κ) z (ucPullBridgeFuel (3 * qF κ + 6) 1))
        (fun κ z => exec (ucTypedPushSystem fsig.toProtocol sim
          ∅ (sigForgerEnv forger) κ) z (ucPullBridgeFuel (3 * qF κ + 6) (tS κ)))) :
    S.EUFCMA := by
  obtain ⟨ck, dk, hkeyLen⟩ := S.keyGen_ppt.length_le
  let K : ℕ → ℕ := fun κ => ck * (κ + 1) ^ dk
  have hK : ComputableInPolyTime K encUnary encUnary := by
    dsimp only [K]
    fun_prop
  refine WordSignatureScheme.EUFCMA.of_negligible fun forger hforger => ?_
  obtain ⟨cq, dq, hqBound⟩ := hforger.query_bounds
  let qF : ℕ → ℕ := fun κ => cq * (κ + K κ + 2) ^ dq
  have htruncQB : ∀ κ pk, ProbOracleComp.IsQueryBounded (truncForger K forger κ pk) (qF κ) := by
    intro κ pk
    dsimp only [truncForger]
    split_ifs with hlen
    · have hb : (forger κ pk).IsQueryBounded (cq * (κ + pk.length + 2) ^ dq) := by
        simpa only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] using
          (hqBound κ pk).1
      exact (hb.of_le fun q => by cases q <;> simp).mono
        (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
    · exact OracleComp.IsCostBounded.pure _ _
  have hcl := hclose (truncForger K forger) (isOraclePPT_truncForger hK hforger) qF htruncQB
    (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn
  refine negligible_of_le hcl fun κ => ?_
  have heval : (S.eufCmaGame (truncForger K forger) κ).eval = (S.eufCmaGame forger κ).eval := by
    simp only [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    have hk := hkeyLen κ keys hkeys
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at hk
    have hpk : keys.1.length ≤ K κ := by
      dsimp only [K]
      omega
    simp only [truncForger, hpk, ↓reduceIte]
  have hadv := sig_typedPush_advantage_sigForgerEnv_eq S sim (truncForger K forger) κ (qF κ)
    (tS κ) _ _ [] (htruncQB κ) (hsim κ) le_rfl le_rfl
  rw [heval] at hadv
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind, hadv] using
    (le_rfl : Game.succProbability (S.eufCmaGame forger κ).eval ≤ _)

/-! ### 5. Exact fuel-timeout sharpness and asymmetric fuel separation -/

/-- Minimal `1`-query environment scheduling `tickKeyGen` and deciding `true`. -/
@[expose] def sigTickKeyGenEnv :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) :=
  fun _ _ => queryAdv (.inr .tickKeyGen) >>= fun _ => pure true

/-- Minimal `4`-query environment exercising key generation and signing on signer `0`. -/
@[expose] def sigKeyAndSignEnv :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) :=
  fun _ _ => queryParty 0 .keyGen >>= fun _ => queryAdv (.inr .tickKeyGen) >>= fun _ =>
    queryParty 0 (.sign []) >>= fun _ => queryAdv (.inr .tickSign) >>= fun _ => pure true

section UCSt

variable {In Out NetQ NetR AdvQ AdvR : Type}
  {π : UC.Protocol 2 In Out NetQ NetR} {A : UC.ExecAdversary 2 In Out NetQ NetR AdvQ AdvR}
  {C : Finset (Fin 2)} {Z : UC.Environment 2 In Out AdvQ AdvR} {κ : ℕ}

private abbrev ucSt (sE : Option (UCEnvCont 2 In Out AdvQ AdvR))
    (sA : UCAdvState 2 In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    SystemState (ucTypedPushSystem π A C Z κ) :=
  ⟨sE, fun | .adv => sA | .proto => sP⟩

private theorem ucSt_updateAdv (sE : Option (UCEnvCont 2 In Out AdvQ AdvR))
    (sA sA' : UCAdvState 2 In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (ucSt (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sA sP).updateNode .adv sA' =
      ucSt sE sA' sP :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem ucSt_updateProto (sE : Option (UCEnvCont 2 In Out AdvQ AdvR))
    (sA : UCAdvState 2 In Out NetQ NetR AdvR (A κ C).State) (sP sP' : (π κ C).State) :
    (ucSt (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sA sP).updateNode .proto sP' =
      ucSt sE sA sP' :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private abbrev UCSched :=
  SchedulerState (ucEnvSig 2 In Out AdvQ AdvR) (ucNodeSig 2 In Out NetQ NetR AdvQ AdvR)

private theorem runFrom_env_ucSt {f : ℕ} {ts : UCSched (In := In) (Out := Out)
      (NetQ := NetQ) (NetR := NetR) (AdvQ := AdvQ) (AdvR := AdvR)}
    {d : EnvDelivery (ucEnvSig 2 In Out AdvQ AdvR)} {sE sE' : Option (UCEnvCont 2 In Out AdvQ AdvR)}
    {sA : UCAdvState 2 In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}
    {out : EnvOutcome (ucEnvSig 2 In Out AdvQ AdvR)} (ho : ts.output = none)
    (ht : ts.token = .env d) (hh : (ucEnvComp Z κ).handle d sE = pure (out, sE')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSt sE sA sP) =
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepEnv (ucWiring 2 In Out NetQ NetR AdvQ AdvR) out) (ucSt sE' sA sP) :=
  runFrom_succ_env_of_pure (ucTypedPushSystem π A C Z κ) f ho ht hh

private theorem runFrom_adv_ucSt {f : ℕ} {ts : UCSched (In := In) (Out := Out)
      (NetQ := NetQ) (NetR := NetR) (AdvQ := AdvQ) (AdvR := AdvR)}
    {input : PortInput (ucAdvSig 2 In Out NetQ NetR AdvQ AdvR)}
    {sE : Option (UCEnvCont 2 In Out AdvQ AdvR)}
    {sA sA' : UCAdvState 2 In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}
    {out : PushOutcome (ucAdvSig 2 In Out NetQ NetR AdvQ AdvR)} (ho : ts.output = none)
    (ht : ts.token = .node .adv input) (hn : PushRole.adv ∉ ts.halted)
    (hh : (ucAdvComp A κ C).handle input sA = pure (out, sA')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSt sE sA sP) =
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepNode (ucWiring 2 In Out NetQ NetR AdvQ AdvR) .adv out) (ucSt sE sA' sP) := by
  rw [runFrom_succ_node_of_pure (ucTypedPushSystem π A C Z κ) f ho ht hn
    (show ((ucTypedPushSystem π A C Z κ).comp .adv).handle input
      ((ucSt (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sA sP).node .adv) =
        pure (out, sA') from hh), ucSt_updateAdv]
  rfl

private theorem runFrom_proto_ucSt {f : ℕ} {ts : UCSched (In := In) (Out := Out)
      (NetQ := NetQ) (NetR := NetR) (AdvQ := AdvQ) (AdvR := AdvR)}
    {input : PortInput (ucProtoSig 2 In Out NetQ NetR)} {sE : Option (UCEnvCont 2 In Out AdvQ AdvR)}
    {sA : UCAdvState 2 In Out NetQ NetR AdvR (A κ C).State} {sP sP' : (π κ C).State}
    {out : PushOutcome (ucProtoSig 2 In Out NetQ NetR)} (ho : ts.output = none)
    (ht : ts.token = .node .proto input) (hn : PushRole.proto ∉ ts.halted)
    (hh : (ucProtoComp π κ C).handle input sP = pure (out, sP')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSt sE sA sP) =
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepNode (ucWiring 2 In Out NetQ NetR AdvQ AdvR) .proto out) (ucSt sE sA sP') := by
  rw [runFrom_succ_node_of_pure (ucTypedPushSystem π A C Z κ) f ho ht hn
    (show ((ucTypedPushSystem π A C Z κ).comp .proto).handle input
      ((ucSt (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sA sP).node .proto) =
        pure (out, sP') from hh), ucSt_updateProto]
  rfl

private theorem eval_run_eq_pure_of_init {fuel : ℕ} {z : List Bool} {b : Option Bool}
    (h : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support,
      ((fun x => x.1.output) <$> runFrom (ucTypedPushSystem π A C Z κ) fuel
        (SchedulerState.initial z) (ucSt none (.idle sA) sP)).eval = PMF.pure b) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = PMF.pure b := by
  rw [eval_run, eval_init_ucTypedPushSystem, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) fun sA hsA => ?_).trans
    (by simp [PMF.bind_const])
  rw [PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) fun sP hsP => ?_).trans
    (by simp [PMF.bind_const])
  dsimp only [Function.comp_def]
  change PMF.map (fun x => x.1.output) (runFrom (ucTypedPushSystem π A C Z κ) fuel
    (SchedulerState.initial z) ⟨none, fun i => PushRole.casesOn i (.idle sA) sP⟩).eval = PMF.pure b
  rw [show (⟨none, fun i => PushRole.casesOn i (UCAdvState.idle sA) sP⟩ :
      SystemState (ucTypedPushSystem π A C Z κ)) = ucSt none (.idle sA) sP from
    congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) none)
      (funext fun | PushRole.adv => rfl | PushRole.proto => rfl)]
  exact (ProbComp.eval_map _ _).symm.trans (h sA hsA sP hsP)

end UCSt

private theorem ucProtoComp_handle_net_inr {In Out NetQ NetR : Type}
    (π : UC.Protocol 2 In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin 2)) (q : NetQ)
    (sP : (π κ C).State) :
    (ucProtoComp π κ C).handle ⟨.netQuery, .inr q⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.netReply (Sum.inr y.1), y.2)) <$>
        Machine.closeProgram (((π κ C).handle (.inr q)).run sP) := by
  simp only [ucProtoComp, corruptRouter_handle_inr_inr]
  change (Machine.closeProgram
    (((π κ C).handle (.inr q)).run sP >>= fun y => pure (Sum.inr y.1, y.2)) >>=
    fun y : RoutedNetR Out NetR × (π κ C).State =>
      pure (PushOutcome.emit (sig := ucProtoSig 2 In Out NetQ NetR) .netReply y.1, y.2)) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]

private abbrev sigDummy :=
  dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)

private theorem sigTickKeyGen_runFrom_four (S : WordSignatureScheme) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) (sA : (sigDummy κ C).State) (sP : (sigProtocol S κ C).State) :
    (fun x => x.1.output) <$> runFrom (ucTypedPushSystem (sigProtocol S) sigDummy C
      sigTickKeyGenEnv κ) 4 (SchedulerState.initial z) (ucSt none (.idle sA) sP) = pure none := by
  rw [runFrom_env_ucSt rfl rfl (sE' := some ⟨.inr (.inr .tickKeyGen), fun _ => pure true⟩) rfl,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial])
      (sA' := .waiting fun r => pure (r, sA)) rfl]
  have hstep : ∃ sP' : (sigProtocol S κ C).State, (ucProtoComp (sigProtocol S) κ C).handle
      ⟨.netQuery, .inr .tickKeyGen⟩ sP = pure (.emit .netReply (.inr ()), sP') := by
    rw [ucProtoComp_handle_net_inr]
    rcases sP with ⟨slots, keys, reg⟩
    cases hkg : slots.keyGenPending <;> cases reg <;>
      exact ⟨_, by
        simp [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
          sigHybrid, sigResource, Machine.comp, StateT.run, hkg, Machine.runFrom_query,
          Machine.closeProgram_pure, map_pure]
        rfl⟩
  obtain ⟨sP', hproto⟩ := hstep
  rw [runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial]) hproto,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial, typed_push_simps])
      (sA' := .idle sA) rfl, runFrom_zero, map_pure]
  exact congrArg pure (by simp [SchedulerState.initial, typed_push_simps])

/-- Exact tightness of `ucPullBridgeFuel 1 1 = 5` on `sigProtocol S` with `sigTickKeyGenEnv`. -/
theorem sig_typedPush_fuel_sharpness (S : WordSignatureScheme) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) :
    let sys := ucTypedPushSystem (sigProtocol S)
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit))
      C sigTickKeyGenEnv κ
    ucPullBridgeFuel 1 1 = 5 ∧ (run sys z 4).eval none = 1 ∧ (run sys z 5).eval none = 0 ∧
      Game.advantage (exec sys z 4).eval (exec sys z 5).eval = 1 := by
  intro sys
  have hrun4 : (run sys z 4).eval = PMF.pure none := eval_run_eq_pure_of_init fun sA _ sP _ => by
    rw [sigTickKeyGen_runFrom_four S C κ z sA sP, ProbComp.eval_pure]
  have hZ1 : ProbOracleComp.IsQueryBounded (sigTickKeyGenEnv κ z) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_pure
  have hrun5 : (run sys z 5).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem (sigProtocol S) sigDummy C sigTickKeyGenEnv κ z hZ1
      (Machine.isExtQueryBounded_id _) le_rfl]
    have hexec : (UC.exec (sigProtocol S) sigDummy C sigTickKeyGenEnv κ z).eval =
        PMF.pure true := by
      rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
        (by simp [PMF.bind_const])
      simp only [sigTickKeyGenEnv, queryAdv, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind,
        PMF.pure_map, PMF.bind_const]
    rw [hexec, PMF.pure_map]
  have hex4 : (exec sys z 4).eval = PMF.pure false := by simp [eval_exec, hrun4]
  have hex5 : (exec sys z 5).eval = PMF.pure true := by simp [eval_exec, hrun5]
  refine ⟨rfl, by rw [hrun4, PMF.pure_apply_self], by simp [hrun5], ?_⟩
  rw [hex4, hex5, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply_self]
  rfl

private abbrev SigEnvProg :=
  ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
    (RoutedNetR SigOutput Unit)) Bool
private abbrev kSignCont : Option SigOutput → SigEnvProg :=
  fun _ => queryAdv (.inr .tickSign) >>= fun _ => pure true
private abbrev kKgCont : RoutedNetR SigOutput Unit → SigEnvProg :=
  fun _ => queryParty 0 (.sign []) >>= kSignCont
private abbrev kReqCont : Option SigOutput → SigEnvProg :=
  fun _ => queryAdv (.inr .tickKeyGen) >>= kKgCont
private def mkSigRealSt (S : WordSignatureScheme) (κ : ℕ) (slots : SigSlots)
    (keys : List Bool × List Bool) (reg : Bool) : (sigProtocol S κ ∅).State := (slots, keys, reg)
private def mkSigIdealA (S : WordSignatureScheme) (κ : ℕ) (keys : List Bool × List Bool) :
    (sigSim S κ ∅).State := keys
private def mkSigIdealP (κ : ℕ) (s : SigState) : (fsig.toProtocol κ ∅).State := s
private def unpairIdeal (S : WordSignatureScheme) (κ : ℕ) (ks : (sigSim S κ ∅).State) :
    List Bool × List Bool := ks

private theorem sigKeyAndSign_real_step (S : WordSignatureScheme) (κ : ℕ) (z : List Bool)
    (sA : (sigDummy κ ∅).State) (pk sk : List Bool) :
    (fun x => x.1.output) <$> runFrom (ucTypedPushSystem (sigProtocol S) sigDummy ∅
      sigKeyAndSignEnv κ) 13 (SchedulerState.initial z)
        (ucSt none (.idle sA) (mkSigRealSt S κ {} (pk, sk) false)) =
      (fun _ => some true) <$> S.sign sk [] := by
  let realSys := ucTypedPushSystem (sigProtocol S) sigDummy ∅ sigKeyAndSignEnv κ
  have hkg2 : (ucProtoComp (sigProtocol S) κ ∅).handle ⟨.netQuery, .inr .tickKeyGen⟩
      (mkSigRealSt S κ { keyGenPending := true } (pk, sk) false) =
      pure (.emit .netReply (.inr ()), mkSigRealSt S κ {} (pk, sk) true) := by
    rw [ucProtoComp_handle_net_inr]
    simp [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
      sigResource, Machine.comp, StateT.run, Machine.runFrom_query, Machine.closeProgram_pure,
      map_pure, mkSigRealSt]
    rfl
  rw [runFrom_env_ucSt rfl rfl (sE' := some ⟨.inl (0, .keyGen), kReqCont⟩) rfl,
    runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial])
      (sP' := mkSigRealSt S κ { keyGenPending := true } (pk, sk) false) rfl,
    runFrom_env_ucSt rfl rfl (sE' := some ⟨.inr (.inr .tickKeyGen), kKgCont⟩) rfl,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial])
      (sA' := .waiting fun r => pure (r, sA)) rfl,
    runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial]) hkg2,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial]) (sA' := .idle sA) rfl,
    runFrom_env_ucSt rfl rfl (sE' := some ⟨.inl (0, .sign []), kSignCont⟩) rfl,
    runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial, typed_push_simps])
      (sP' := mkSigRealSt S κ { pendingSign := some [] } (pk, sk) true) rfl,
    runFrom_env_ucSt rfl rfl (sE' := some ⟨.inr (.inr .tickSign), fun _ => pure true⟩) rfl,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial, typed_push_simps])
      (sA' := .waiting fun r => pure (r, sA)) rfl,
    runFrom_succ_node realSys 2 (i := .proto) (input := ⟨.netQuery, .inr .tickSign⟩)
      rfl rfl (by simp [SchedulerState.initial, typed_push_simps])]
  have hsign : (realSys.comp .proto).handle ⟨.netQuery, .inr .tickSign⟩
      (mkSigRealSt S κ { pendingSign := some [] } (pk, sk) true) =
      (fun sig => (.emit .netReply (.inr ()),
        mkSigRealSt S κ { sigOut := some sig } (pk, sk) true)) <$> S.sign sk [] := by
    change (ucProtoComp (sigProtocol S) κ ∅).handle ⟨.netQuery, .inr .tickSign⟩ _ = _
    rw [ucProtoComp_handle_net_inr]
    simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      sigHybrid, sigResource, Machine.comp, StateT.run, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_pure, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_def, ↓reduceIte, mkSigRealSt]
    rfl
  rw [show (ucSt _ _ _).node .proto = _ from rfl, hsign]
  uc_norm
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun _ => ?_
  rw [ucSt_updateProto,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial, typed_push_simps])
      (sA' := .idle sA) rfl,
    runFrom_env_ucSt rfl rfl (out := .decide true) (sE' := none) rfl, runFrom_zero]
  rfl

private theorem sigKeyAndSign_real_eval (S : WordSignatureScheme) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem (sigProtocol S) sigDummy ∅ sigKeyAndSignEnv κ) z 13).eval =
      PMF.pure (some true) :=
  eval_run_eq_pure_of_init fun sA _ sP hsP => by
    have h0 : (sigProtocol S κ ∅).init.eval =
        (S.keyGen κ).eval.map fun keys => mkSigRealSt S κ {} keys false := by
      uc_norm [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        Machine.comp, sigHybrid, sigResource, mkSigRealSt]
    rcases (PMF.support_map _ _ ▸ (h0 ▸ hsP : sP ∈ _)) with ⟨⟨pk, sk⟩, -, rfl⟩
    rw [sigKeyAndSign_real_step S κ z sA pk sk, ProbComp.eval_map]
    exact PMF.map_const (S.sign sk []).eval (some true)

private theorem advance_sample_query {ι α β : Type} {spec : ι → Type}
    (p : ProbComp α) (q : α → ι) (cont : ∀ a, spec (q a) → ProbOracleComp spec β) :
    advance (ProbOracleComp.sample p >>= fun a => ProbOracleComp.query (q a) >>= cont a) =
      p >>= fun a => pure (.wait (q a) (cont a)) := by
  induction p using OracleComp.induction with
  | pure _ =>
    rw [ProbOracleComp.sample_pure, pure_bind, pure_bind]
    rfl
  | query_bind k g ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind,
      show OracleComp.query k = ProbComp.unifFin k from rfl, ProbOracleComp.sample_unifFin,
      bind_assoc, bind_assoc, ← PFunctor.FreeM.bind_eq_bind, advance_sample]
    exact congrArg (ProbComp.unifFin k >>= ·) (funext ih)

private abbrev idealPollCont (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool) :
    RoutedNetR SigOutput SigBackR →
      ProbOracleComp (netSpec (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR))
        (RoutedNetR SigOutput Unit × (sigSim S κ ∅).State)
  | .inr (.signPending (some msg)) => ProbOracleComp.sample (S.sign sk msg) >>= fun sig =>
      queryNet (.inr (.deliverSign sig)) >>= fun _ => pure (.inr (), mkSigIdealA S κ (pk, sk))
  | _ => pure (.inr (), mkSigIdealA S κ (pk, sk))

private theorem sigKeyAndSign_ideal_phase11 (S : WordSignatureScheme) (κ f : ℕ)
    (z pk sk : List Bool) :
    let idealSys := ucTypedPushSystem fsig.toProtocol (sigSim S) ∅ sigKeyAndSignEnv κ
    ∃ ts, ts.output = none ∧ ts.token = .node .adv ⟨.netReply, .inr (.signPending (some []))⟩ ∧
      ts.halted = ∅ ∧ runFrom idealSys (f + 14) (SchedulerState.initial z)
        (ucSt none (.idle (mkSigIdealA S κ (pk, sk))) (mkSigIdealP κ { signerCorrupt := false })) =
      runFrom idealSys (f + 3) ts (ucSt (some ⟨.inr (.inr .tickSign), fun _ => pure true⟩)
        (.waiting (idealPollCont S κ pk sk))
        (mkSigIdealP κ { signerCorrupt := false, vk := some pk, pendingSign := some [] })) := by
  intro idealSys
  let H := (ucProtoComp fsig.toProtocol κ ∅).handle
  let P := mkSigIdealP κ
  let s0 : SigState := { signerCorrupt := false }
  have ⟨h1, h3⟩ :
      H ⟨.partyQuery, (0, .keyGen)⟩ (P s0) =
        pure (.emit .partyReply none, P { s0 with keyGenPending := true }) ∧
      H ⟨.partyQuery, (0, .sign [])⟩ (P { s0 with vk := some pk }) =
        pure (.emit .partyReply none, P { s0 with vk := some pk, pendingSign := some [] }) := by
    simp [H, P, s0, ucProtoComp, corruptRouter, IdealFunctionality.toProtocol, fsig, fsigOnInput,
      SigSlots.onInput, SigSlots.onSigner, StateT.run, mkSigIdealP]
  have ⟨h2, h4⟩ :
      H ⟨.netQuery, .inr (.deliverKeyGen pk)⟩ (P { s0 with keyGenPending := true }) =
        pure (.emit .netReply (.inr .ack), P { s0 with vk := some pk }) ∧
      H ⟨.netQuery, .inr .pollSign⟩ (P { s0 with vk := some pk, pendingSign := some [] }) =
        pure (.emit .netReply (.inr (.signPending (some []))),
          P { s0 with vk := some pk, pendingSign := some [] }) := by
    refine ⟨?_, ?_⟩
    · simp [H, P, IdealFunctionality.toProtocol, fsig, fsigOnBackdoor,
        SigState.acceptsKey, hasAcceptedPk, StateT.run, mkSigIdealP]
      rfl
    · simp only [fsig, Fin.isValue, fsigOnBackdoor, mkSigIdealP,
        IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, H, P]
      rfl
  rw [runFrom_env_ucSt rfl rfl (sE' := some ⟨.inl (0, .keyGen), kReqCont⟩) rfl,
    runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial]) h1,
    runFrom_env_ucSt rfl rfl (sE' := some ⟨.inr (.inr .tickKeyGen), kKgCont⟩) rfl,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial])
      (sA' := .waiting fun _ => pure (Sum.inr (), mkSigIdealA S κ (pk, sk))) rfl,
    runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial]) h2,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial])
      (sA' := .idle (mkSigIdealA S κ (pk, sk))) rfl,
    runFrom_env_ucSt rfl rfl (sE' := some ⟨.inl (0, .sign []), kSignCont⟩) rfl,
    runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial, typed_push_simps]) h3,
    runFrom_env_ucSt rfl rfl (sE' := some ⟨.inr (.inr .tickSign), fun _ => pure true⟩) rfl,
    runFrom_adv_ucSt rfl rfl (by simp [SchedulerState.initial, typed_push_simps])
      (sA' := .waiting (idealPollCont S κ pk sk)) rfl,
    runFrom_proto_ucSt rfl rfl (by simp [SchedulerState.initial, typed_push_simps]) h4]
  exact ⟨_, rfl, rfl, by simp [SchedulerState.initial, typed_push_simps], rfl⟩

private theorem sigKeyAndSign_ideal_prefix (S : WordSignatureScheme) (κ f : ℕ)
    (z pk sk : List Bool) :
    let idealSys := ucTypedPushSystem fsig.toProtocol (sigSim S) ∅ sigKeyAndSignEnv κ
    ∃ ts : List Bool → _,
      (∀ sig, (ts sig).output = none ∧ (ts sig).token = .env (.deliver ⟨.advReply, .inr ()⟩) ∧
        (ts sig).halted = ∅) ∧
      (fun x => x.1.output) <$> runFrom idealSys (f + 14) (SchedulerState.initial z)
          (ucSt none (.idle (mkSigIdealA S κ (pk, sk)))
            (mkSigIdealP κ { signerCorrupt := false })) =
        S.sign sk [] >>= fun sig => (fun x => x.1.output) <$> runFrom idealSys f (ts sig)
          (ucSt (some ⟨.inr (.inr .tickSign), fun _ => pure true⟩)
            (.idle (mkSigIdealA S κ (pk, sk))) (mkSigIdealP κ
              { signerCorrupt := false, vk := some pk, sigOut := some sig,
                signedPairs := [(sig, [])] })) := by
  intro idealSys
  obtain ⟨ts0, ho0, ht0, hh0, hpre⟩ := sigKeyAndSign_ideal_phase11 S κ f z pk sk
  rw [hpre, runFrom_succ_node idealSys (f + 2) (i := .adv)
    (input := ⟨.netReply, .inr (.signPending (some []))⟩) ho0 ht0 (by simp [hh0])]
  have hsim : (idealSys.comp .adv).handle ⟨.netReply, .inr (.signPending (some []))⟩
      (.waiting (idealPollCont S κ pk sk)) =
      (fun sig => (.emit .netQuery (.inr (SigBackQ.deliverSign sig)),
        .waiting fun _ => pure (.inr (), mkSigIdealA S κ (pk, sk)))) <$> S.sign sk [] := by
    change ucAdvAction <$> advance (ProbOracleComp.sample (S.sign sk []) >>= fun sig =>
      queryNet (Sum.inr (SigBackQ.deliverSign sig)) >>= fun _ =>
        pure ((Sum.inr () : RoutedNetR SigOutput Unit), (pk, sk))) = _
    rw [advance_sample_query]
    uc_norm [ucAdvAction, mkSigIdealA]
    rw [map_eq_bind_pure_comp]
    rfl
  rw [show (ucSt _ _ _).node .adv = _ from rfl, hsim]
  uc_norm
  let tsOf (sig : List Bool) :=
    ((ts0.stepNode idealSys.wiring .adv (.emit .netQuery (.inr (.deliverSign sig)))).stepNode
      idealSys.wiring .proto (.emit .netReply (.inr .ack))).stepNode
      idealSys.wiring .adv (.emit .advReply (.inr ()))
  refine ⟨tsOf, fun _ => ⟨by simp [tsOf, ho0, typed_push_simps], rfl,
    by simp [tsOf, hh0, typed_push_simps]⟩, bind_congr fun sig => ?_⟩
  have hp5 : (ucProtoComp fsig.toProtocol κ ∅).handle ⟨.netQuery, .inr (.deliverSign sig)⟩
      (mkSigIdealP κ { signerCorrupt := false, vk := some pk, pendingSign := some [] }) =
      pure (.emit .netReply (.inr .ack), mkSigIdealP κ
        { signerCorrupt := false, vk := some pk, sigOut := some sig,
          signedPairs := [(sig, [])] }) := by
    simp [IdealFunctionality.toProtocol, fsig, fsigOnBackdoor, SigState.acceptsSig,
      StateT.run, mkSigIdealP]
    rfl
  rw [ucSt_updateAdv,
    runFrom_proto_ucSt (by simp [ho0, typed_push_simps]) rfl (by simp [hh0, typed_push_simps]) hp5,
    runFrom_adv_ucSt (by simp [ho0, typed_push_simps]) rfl (by simp [hh0, typed_push_simps])
      (sA' := .idle (mkSigIdealA S κ (pk, sk))) rfl]
  rfl

private theorem sigKeyAndSign_ideal_eval (S : WordSignatureScheme) (κ : ℕ) (z : List Bool) :
    let idealSys := ucTypedPushSystem fsig.toProtocol (sigSim S) ∅ sigKeyAndSignEnv κ
    (run idealSys z 14).eval = PMF.pure none ∧ (run idealSys z 15).eval = PMF.pure (some true) := by
  intro idealSys
  have hinit : ∀ sP ∈ (fsig.toProtocol κ ∅).init.eval.support,
      sP = mkSigIdealP κ { signerCorrupt := false } := fun sP hsP =>
    (PMF.mem_support_pure_iff _ _).mp <| (show (fsig.toProtocol κ ∅).init.eval =
        PMF.pure (mkSigIdealP κ { signerCorrupt := false }) by
      uc_norm [IdealFunctionality.toProtocol, fsig, mkSigIdealP]) ▸ hsP
  refine ⟨eval_run_eq_pure_of_init fun ks _ sP hsP => ?_,
    eval_run_eq_pure_of_init fun ks _ sP hsP => ?_⟩
  · obtain rfl := hinit sP hsP
    obtain ⟨ts, hts, hp⟩ :=
      sigKeyAndSign_ideal_prefix S κ 0 z (unpairIdeal S κ ks).1 (unpairIdeal S κ ks).2
    rw [show ks = mkSigIdealA S κ ((unpairIdeal S κ ks).1, (unpairIdeal S κ ks).2) from rfl,
      hp, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure none) fun _ _ => ?_).trans
      (by simp [PMF.bind_const])
    simp only [runFrom_zero, (hts _).1, map_pure, ProbComp.eval_pure]
  · obtain rfl := hinit sP hsP
    obtain ⟨ts, hts, hp⟩ :=
      sigKeyAndSign_ideal_prefix S κ 1 z (unpairIdeal S κ ks).1 (unpairIdeal S κ ks).2
    rw [show ks = mkSigIdealA S κ ((unpairIdeal S κ ks).1, (unpairIdeal S κ ks).2) from rfl,
      hp, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (some true)) fun sig _ => ?_).trans
      (by simp [PMF.bind_const])
    obtain ⟨ho, ht, -⟩ := hts sig
    have hend : (ucEnvComp sigKeyAndSignEnv κ).handle (.deliver ⟨.advReply, .inr ()⟩)
        (some ⟨.inr (.inr .tickSign), fun _ => pure true⟩) = pure (.decide true, none) := rfl
    rw [runFrom_env_ucSt ho ht hend, runFrom_zero, map_pure, ProbComp.eval_pure]
    rfl

/-- Exact asymmetric real-vs.-ideal fuel separation on `sigKeyAndSignEnv` for every `S` at
`C = ∅`: real finishes in `13` steps (`true`), ideal with `sigSim S` times out at `14` (advantage
`1`), and matches at `15` (advantage `0`). -/
theorem sig_typedPush_asym_fuel_separation (S : WordSignatureScheme) (κ : ℕ) (z : List Bool) :
    let realSys := ucTypedPushSystem (sigProtocol S)
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit))
      ∅ sigKeyAndSignEnv κ
    let idealSys := ucTypedPushSystem fsig.toProtocol (sigSim S) ∅ sigKeyAndSignEnv κ
    (run realSys z 13).eval none = 0 ∧ (run idealSys z 14).eval none = 1 ∧
      (run idealSys z 15).eval none = 0 ∧
      Game.advantage (exec realSys z 13).eval (exec idealSys z 14).eval = 1 ∧
      Game.advantage (exec realSys z 13).eval (exec idealSys z 15).eval = 0 := by
  intro realSys idealSys
  have hr : (run realSys z 13).eval = PMF.pure (some true) := sigKeyAndSign_real_eval S κ z
  obtain ⟨hi14, hi15⟩ : (run idealSys z 14).eval = PMF.pure none ∧
      (run idealSys z 15).eval = PMF.pure (some true) := sigKeyAndSign_ideal_eval S κ z
  have hrex : (exec realSys z 13).eval = PMF.pure true := by simp [eval_exec, hr]
  have hiex14 : (exec idealSys z 14).eval = PMF.pure false := by simp [eval_exec, hi14]
  have hiex15 : (exec idealSys z 15).eval = PMF.pure true := by simp [eval_exec, hi15]
  refine ⟨by simp [hr], by rw [hi14, PMF.pure_apply_self], by simp [hi15], ?_, ?_⟩
  · rw [hrex, hiex14, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self]
    rfl
  · rw [hrex, hiex15, Game.advantage_self]

/-! ### 6. Closed non-vacuous inline examples -/

private def trivialSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

private example :
    let sys := ucTypedPushSystem (sigProtocol trivialSig) sigDummy ∅ sigTickKeyGenEnv 0
    (run sys [] 4).eval none = 1 ∧ (run sys [] 5).eval none = 0 ∧
      Game.advantage (exec sys [] 4).eval (exec sys [] 5).eval = 1 :=
  (sig_typedPush_fuel_sharpness trivialSig ∅ 0 []).2

private example :
    (sigSim trivialSig 0 ∅).IsExtQueryBounded 2 ∧ ¬ (sigSim trivialSig 0 ∅).IsExtQueryBounded 1 ∧
      (run (ucTypedPushSystem (sigProtocol trivialSig) sigDummy ∅ sigKeyAndSignEnv 0) [] 13).eval
        none = 0 ∧
      Game.advantage (exec (ucTypedPushSystem (sigProtocol trivialSig) sigDummy ∅
          sigKeyAndSignEnv 0) [] 13).eval
        (exec (ucTypedPushSystem fsig.toProtocol (sigSim trivialSig) ∅ sigKeyAndSignEnv 0)
          [] 14).eval = 1 := by
  obtain ⟨hreal, -, -, hadv, -⟩ := sig_typedPush_asym_fuel_separation trivialSig 0 []
  exact ⟨sigSim_isExtQueryBounded_two trivialSig 0 ∅,
    not_isExtQueryBounded_one_sigSim trivialSig 0 ∅, hreal, hadv⟩

private example :
    Game.advantage (exec (ucTypedPushSystem (sigProtocol trivialSig) sigDummy ∅
        (sigForgerEnv (fun _ _ => pure ([], []))) 0) [] (ucPullBridgeFuel 6 1)).eval
      (exec (ucTypedPushSystem fsig.toProtocol (sigSim trivialSig) ∅
        (sigForgerEnv (fun _ _ => pure ([], []))) 0) [] (ucPullBridgeFuel 6 2)).eval = 1 := by
  rw [sig_typedPush_advantage_sigForgerEnv_eq trivialSig (sigSim trivialSig)
    (fun _ _ => pure ([], [])) 0 0 2 _ _ [] (fun _ => OracleComp.IsCostBounded.pure _ 0)
    (sigSim_isExtQueryBounded_two trivialSig 0 ∅) le_rfl le_rfl]
  simp [WordSignatureScheme.eufCmaGame, trivialSig, Game.succProbability]

end Cslib.Crypto.Protocols.UC.TypedPush
