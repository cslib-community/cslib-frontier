/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState.Defs
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState
import CslibFrontier.Probability.PMF.Bind

/-!
# Push-Semantics (`UC.TypedPush`) Realization of Joint-State Signatures

Lifts the `fsig`-hybrid joint-state signature protocol `jucSigProtocol m` realizing
`fsig.multiSession (Fin m)` via `jucSigSim m` and `compSim (jucSigSim m) A` into the embedded
three-role pull-to-push bridge `ucTypedPushSystem` and `TypedPush.JointState`. Original library
infrastructure; no cited theorem and no hardness assumption.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.jucSigSimBudget`: exact worst-case per-activation
  external-query (and total-call) count of `jucSigSim m` (`0` if `m = 0`, `1` if `m > 0 ∧ 0 ∈ C`,
  `2` if `m > 0 ∧ 0 ∉ C`).
* `Cslib.Crypto.Protocols.UC.TypedPush.jucSigHonestEnv`: 20-query environment testing key
  generation on `j₀`, shared-key reuse on `j₁`, signing and verification on `j₀` (proposed `false`),
  and verification of the same signature on `j₁` (proposed `true`).
* `Cslib.Crypto.Protocols.UC.TypedPush.jucSigRepeatEnv`: `bZ`-query probe repeating `queryAdv q` and
  deciding `true`.

## Main results

* **Budgets and completion:** `jucSigProtocol_isBounded`, `jucSigSim_isBounded`,
  `jucSigSim_isExtQueryBounded_iff`, `isQueryBounded_run_jucSig_typedPush`,
  `isQueryBounded_run_multiSig_typedPush`, `eval_run_multiSig_compSim_typedPush_none_eq_zero`.
* **Zero-error, concrete, and composition lifts:** `eval_run_jucSig_dummy_typedPush_eq`,
  `eval_run_jucSig_compSim_typedPush_eq`, `eval_run_jucSig_pushMultiSession_eq`,
  `jucSig_dummy_typedPush_indistinguishableWithin`,
  `jucSig_compSim_typedPush_indistinguishableWithin`,
  `jucSig_compose_toJoint_typedPush_indistinguishableWithin`, `jucSig_typedPush_of_polyBounded`,
  `jucSig_typedPush_indistinguishable`.
* **Execution-capped (`Profile.execCut`) and closed `IsPPT` lifts:**
  `isPPT_exec_jucSig_typedPush_of_cost`, `jucSig_execCut_dummy_typedPush_concrete`,
  `jucSig_execCut_typedPush_concrete`, `jucSig_execCut_dummy_typedPush_close`,
  `jucSig_execCut_typedPush_close`.
* **Honest-run completion and fuel sharpness:** `eval_run_jucSig_honest_typedPush`,
  `jucSig_typedPush_fuel_sharpness`, `jucSig_typedPush_ideal_fuel_sharpness`,
  `not_jucSig_typedPush_indistinguishableWithin_of_lt_fuel`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.TypedPush.jucSigHonestEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.TypedPush.jucSigRepeatEnv_isQueryBounded`: total-call budgets (`20`,
  `bZ`).

## Scope and model boundary

* **Embedded pull-bridge only.** Covers `ucTypedPushSystem` (and `ucUntagJointProto` over
  `pushMultiSession`) with pull wrappers `ucProtoComp`, `ucAdvComp`, `ucEnvComp`, not native
  `PushComponent` or `EnvComponent` machines; honest-party blocking uses the runtime `i ∈ C` check
  in `UC.corruptRouter`. Real-side zero timeout follows from
  `eval_run_ucTypedPushSystem_none_eq_zero`. No equivalence with ITM UC [Canetti2020] or
  [CanettiRabin2003] is claimed.
* **Fixed sessions, static corruption, ideal shared `fsig`.** Two parties (`0` signer, `1`
  verifier), fixed `m` (`[NeZero m]` for word-port `Profile.execCut` and `IsPPT`), static `C` shared
  across sessions, adversary-scheduled pull exchanges with untagged outputs and no automatic `ssid`
  notifications, and one shared ideal `fsig`. `JointStateSignature/Composed/` (plain-model EUF-CMA)
  is separate and not lifted here.
* **Strict-PPT and `Profile.execCut`.** `jucSigExecCutSource` retains `JucSigAdversaryAdmissible`
  (`.steady`, `.sends`) on general `A` and a polytime-computable `WordInterface.requestCost` bound
  on `Z`, targeting `jucSigExecCutTarget`. `isPPT_exec_jucSig_typedPush_of_cost` drops `.steady` and
  bound computability, certifying output laws via `eval_exec_ucTypedPushSystem` (not a TM running
  `TypedPush`). `Computational.Close` quantifies over uniform strict-PPT samplers. General-adversary
  lifts take an explicit request-uniform `Machine.IsExtQueryBounded` bound `tA` (since `.sends`
  depends on query length) and derive `tA * jucSigSimBudget m C`.
* **Fuel tightness.** `ucPullBridgeFuel bZ 1 = 4 * bZ + 1` is single-step sharp on the real side
  (all `m, C, bZ`) and on the ideal side for `m > 0` (exact when `0 ∈ C`); `ucPullBridgeFuel bZ 0 =
  2 * bZ + 1` is single-step sharp on the ideal side (exact when `m = 0`). For `m > 0, 0 ∉ C`,
  `jucSigSimBudget m C = 2` is exact per activation (attained in reachable
  `{ signerCorrupt := false, vk := some [] }`), while `ucPullBridgeFuel bZ 2 = 6 * bZ + 1` is
  sufficient and not claimed tight from initialization.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729; [R. Canetti, *Universally Composable Security*][Canetti2020]: context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open _root_.Cslib.Crypto.Protocols.UC.Computational (RuntimeBudget Sampler sampled)
open scoped NNReal

/-! ### 1. Exact per-activation budgets, sampling budgets, and zero-timeout completion -/

/-- Exact worst-case per-activation external-query (and total-call) count of `jucSigSim m` at static
corruption set `C`: `0` if `m = 0`, `1` if `m > 0` and `0 ∈ C`, `2` if `m > 0` and `0 ∉ C`. -/
@[expose] def jucSigSimBudget (m : ℕ) (C : Finset (Fin 2)) : ℕ :=
  if m = 0 then 0 else if (0 : Fin 2) ∈ C then 1 else 2

private theorem one_le_jucSigSimBudget (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    1 ≤ jucSigSimBudget m C := by
  simp only [jucSigSimBudget, NeZero.ne m, ↓reduceIte]
  split_ifs <;> omega

/-- `jucSigProtocol m` is deterministic (`0` sampling and external calls) for all `m`, `κ`, `C`. -/
theorem jucSigProtocol_isBounded (m κ : ℕ) (C : Finset (Fin 2)) :
    (jucSigProtocol m κ C).IsBounded 0 := by
  refine ⟨.pure _ 0, fun q ⟨s, e⟩ => ?_⟩
  rcases q with ⟨i, req⟩ | nq
  · by_cases hi : i ∈ C
    · have h := jucRealMachine_handle_net m κ C (.inl (i, req)) s e
      dsimp only [jucRealMachine] at h
      rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at h
      have h' := (StateT.run_map (Sum.inl : Option SigOutput → JucRoutedR)
        ((jucSigProtocol m κ C).handle (.inl (i, req))) (s, e)).symm.trans h
      exact (OracleComp.isCostBounded_map_iff _ _ _).mp
        (Eq.mpr (congrArg (OracleComp.IsQueryBounded · 0) h') (.pure _ 0))
    · have h := jucRealMachine_handle_inl_of_notMem m κ C hi req s e
      dsimp only [jucRealMachine] at h
      rw [corruptRouter_handle_inl_of_notMem C _ hi] at h
      exact h ▸ .pure _ 0
  · have h := jucRealMachine_handle_net m κ C (.inr nq) s e
    dsimp only [jucRealMachine] at h
    rw [corruptRouter_handle_inr_inr] at h
    have h' := (StateT.run_map (Sum.inr : _ → JucRoutedR)
      ((jucSigProtocol m κ C).handle (.inr nq)) (s, e)).symm.trans h
    exact (OracleComp.isCostBounded_map_iff _ _ _).mp
      (Eq.mpr (congrArg (OracleComp.IsQueryBounded · 0) h') (.pure _ 0))

private theorem jucForward_zero (C : Finset (Fin 2)) (e : SigState)
    (q : RoutedNetQ 2 SigInput SigBackQ) : jucForward (m := 0) C e q = none := by
  have hu (w : List Bool) : untagSession (m := 0) w = none := by
    unfold untagSession
    cases splitSessionTag w <;> simp
  rcases q with _ | (_ | _ | _ | _ | _ | _) <;> simp only [jucForward] <;>
    repeat' first | rfl | split | rw [hu]

/-- `jucSigSim m` makes at most `jucSigSimBudget m C` total calls at init and per activation. -/
theorem jucSigSim_isBounded (m κ : ℕ) (C : Finset (Fin 2)) :
    (jucSigSim m κ C).IsBounded (jucSigSimBudget m C) := by
  by_cases hm : m = 0
  · subst hm
    simp only [jucSigSimBudget, ↓reduceIte]
    refine ⟨.pure _ 0, fun q e => ?_⟩
    rcases q with ⟨_, ⟨j, _⟩⟩ | (j | ⟨_, j⟩) | q
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · dsimp only [jucSigSim, StateT.run]
      rw [jucForward_zero C e q, pure_bind]
      exact .pure _ 0
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [jucSigSimBudget, hm, h0, ↓reduceIte]
      refine ⟨.pure _ 1, fun q e => ?_⟩
      rcases q with p | (j | ⟨i, j⟩) | q
      · exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
      · dsimp only [jucSigSim, StateT.run]
        refine ((OracleComp.IsCostBounded.query _).bind fun _ => ?_).mono (Nat.add_comm 1 0).le
        simp only [sigRoutedCall, h0, ↓reduceIte, sigKeyOf_none, pure_bind]
        split_ifs <;> exact .pure _ 0
      · dsimp only [jucSigSim, StateT.run]
        split_ifs
        · exact .pure _ 1
        · exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
      · dsimp only [jucSigSim, StateT.run]
        cases jucForward (m := m) C e q with
        | none => exact (congrArg (OracleComp.IsQueryBounded · 1) (pure_bind _ _)).mpr (.pure _ 1)
        | some _ =>
          simp only [bind_assoc, pure_bind]
          exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    · simp only [jucSigSimBudget, hm, h0, ↓reduceIte]
      simpa only [Polynomial.eval_ofNat] using jucSigSim_polyBounded m κ C

/-- Exact per-activation external-query budget of `jucSigSim m` across all three regimes. -/
theorem jucSigSim_isExtQueryBounded_iff (m κ t : ℕ) (C : Finset (Fin 2)) :
    (jucSigSim m κ C).IsExtQueryBounded t ↔ jucSigSimBudget m C ≤ t := by
  refine ⟨fun ht => ?_, fun hle => (jucSigSim_isBounded m κ C).isExtQueryBounded.mono hle⟩
  by_cases hm : m = 0
  · simp [jucSigSimBudget, hm]
  · let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [jucSigSimBudget, hm, h0, ↓reduceIte]
      simpa only [Sum.elim_inr] using (OracleComp.IsCostBounded.liftBind_iff.mp
        (ht (.inr (.inl (.key j))) { signerCorrupt := true })).1
    · simp only [jucSigSimBudget, hm, h0, ↓reduceIte]
      obtain ⟨h1, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp
        (ht (.inr (.inl (.key j))) { signerCorrupt := false, vk := some [] })
      have hk' := hk (.inr (.keyGenPending true))
      simp only [↓reduceIte, sigRoutedCall, h0, fsigOnInput_zero, SigSlots.onSigner,
        Option.isNone_some, Bool.false_and, Bool.false_eq_true, Option.map_some,
        sigKeyOf_some_key, bind_assoc, pure_bind, queryNet, ProbOracleComp.query] at hk'
      have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp hk').1
      simp only [Sum.elim_inr] at h1 h2
      omega

section RunsAndLifts
variable (m : ℕ) {AdvQ AdvR : Type}
  {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) AdvQ AdvR}
  {C : Finset (Fin 2)} {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput AdvQ AdvR}
  {κ : ℕ} {z : List Bool}

/-- Reachable-run sampling-call budget for `(jucSigProtocol m, A)` with no protocol overhead. -/
theorem isQueryBounded_run_jucSig_typedPush {tA tZ : ℕ} (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (jucSigProtocol m) A C Z κ) z fuel).IsQueryBounded
      (tA + fuel * max tZ tA) := by
  simpa only [Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem (jucSigProtocol_isBounded m κ C) hA hZ fuel

/-- Reachable-run sampling-call budget for `(fsig.multiSession (Fin m)).toProtocol` with any
`tS`-call ideal adversary `S` (no protocol-side overhead). -/
theorem isQueryBounded_run_multiSig_typedPush
    {S : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR AdvQ AdvR} {tS tZ : ℕ}
    (hS : (S κ C).IsBounded tS) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol S C Z κ) z fuel).IsQueryBounded
      (tS + fuel * max tZ tS) := by
  have hF : ((fsig.multiSession (Fin m)).toProtocol κ C).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using
      IdealFunctionality.multiSession_polyBounded_of_zero (Fin m) fsig_polyBounded κ C
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem hF hS hZ fuel

/-- Zero ideal-side timeout for `compSim (jucSigSim m) A` at sufficient `ucPullBridgeFuel`. -/
theorem eval_run_multiSig_compSim_typedPush_none_eq_zero {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (tA * jucSigSimBudget m C) ≤ fuel) :
    (run (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
      (compSim (jucSigSim m) A) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (hA.comp (jucSigSim_isBounded m κ C).isExtQueryBounded) hfuel

/-! ### 2. Exact zero-error, `pushMultiSession`, concrete, and composition lifts -/

/-- Exact `Option Bool` run equality for `(dummyAdversary, jucSigSim m)` in `ucTypedPushSystem`. -/
theorem eval_run_jucSig_dummy_typedPush_eq (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)
    (κ : ℕ) (z : List Bool) {bZ fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ 1 ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (jucSigSimBudget m C) ≤ fuel₂) :
    (run (ucTypedPushSystem (jucSigProtocol m) (dummyAdversary 2 _ _) C Z κ) z fuel₁).eval =
      (run (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z κ)
        z fuel₂).eval := by
  rw [eval_run_ucTypedPushSystem _ (dummyAdversary 2 _ _) C Z κ z hZ
      (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_run_ucTypedPushSystem _ (jucSigSim m) C Z κ z hZ
      (jucSigSim_isBounded m κ C).isExtQueryBounded hfuel₂, eval_exec_jucSig_eq]

/-- Zero-error `Game.IndistinguishableWithin` for `(dummyAdversary, jucSigSim m)`, per-test `bZ`. -/
theorem jucSig_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        ucPullBridgeFuel bZ 1 ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (jucSigSimBudget m test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (jucSigProtocol m) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) fuel₂)
      Within (fun _ _ => 0) := fun κ r t hw => by
  obtain ⟨bZ, hZ, hf₁, hf₂⟩ := hsuff κ r t hw
  simp only [ucTypedPushGame, typedPushGame, eval_exec,
    eval_run_jucSig_dummy_typedPush_eq m t.corrupted t.env κ t.aux hZ hf₁ hf₂,
    Game.advantage_self, le_rfl]

variable (A C Z κ z)

/-- Exact `Option Bool` run equality for `(A, compSim (jucSigSim m) A)` in `ucTypedPushSystem`. -/
theorem eval_run_jucSig_compSim_typedPush_eq {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * jucSigSimBudget m C) ≤ fuel₂) :
    (run (ucTypedPushSystem (jucSigProtocol m) A C Z κ) z fuel₁).eval =
      (run (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigSim m) A) C Z κ) z fuel₂).eval := by
  rw [eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem _ (compSim (jucSigSim m) A) C Z κ z hZ
      (hA.comp (jucSigSim_isBounded m κ C).isExtQueryBounded) hfuel₂, eval_exec_jucSig_compSim_eq]

/-- Exact zero-error `Option Bool` run equality linking `(jucSigProtocol m, A)` to
`ucUntagJointProto (pushMultiSession (Fin m) (ucProtoComp fsig.toProtocol κ C))`. -/
theorem eval_run_jucSig_pushMultiSession_eq {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * jucSigSimBudget m C) ≤ fuel₂) :
    (run (ucTypedPushSystem (jucSigProtocol m) A C Z κ) z fuel₁).eval = (run (execSystem
      (ucUntagJointProto (pushMultiSession (Fin m) (ucProtoComp fsig.toProtocol κ C)))
      (ucAdvComp (compSim (jucSigSim m) A) κ C) (ucEnvComp Z κ)) z fuel₂).eval :=
  (eval_run_jucSig_compSim_typedPush_eq m A C Z κ z hZ hA hfuel₁ hfuel₂).trans
    (eval_run_execSystem_ucUntagJointProto_pushMultiSession fsig κ C _ _ z fuel₂).symm

/-- Zero-error `Game.IndistinguishableWithin` for `compSim (jucSigSim m) A`, per-test `bZ, tA`. -/
theorem jucSig_compSim_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput (Fin m) SigInput) SigOutput AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * jucSigSimBudget m test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (jucSigProtocol m) A fuel₁)
      (ucTypedPushGame (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) fuel₂)
      Within (fun _ _ => 0) := fun κ r t hw => by
  obtain ⟨bZ, tA, hZ, hA, hf₁, hf₂⟩ := hsuff κ r t hw
  simp only [ucTypedPushGame, typedPushGame, eval_exec,
    eval_run_jucSig_compSim_typedPush_eq m A t.corrupted t.env κ t.aux hZ hA hf₁ hf₂,
    Game.advantage_self, le_rfl]

/-- Polynomial-call-bounded lift: `compSim (jucSigSim m) A` has budget `pA * 3 + 2`
(`SimPolyBound (compSimPoly 2)`) and zero advantage at sufficient fuel. -/
theorem jucSig_typedPush_of_polyBounded {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    (compSim (jucSigSim m) A).PolyBounded (pA * 3 + 2) ∧
      SimPolyBound (compSimPoly 2) pA (pA * 3 + 2) ∧ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput AdvQ AdvR)
        {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
          ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuel₁ →
          ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * jucSigSimBudget m C) ≤ fuel₂ →
          Game.advantage (exec (ucTypedPushSystem (jucSigProtocol m) A C Z κ) z fuel₁).eval
            (exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
              (compSim (jucSigSim m) A) C Z κ) z fuel₂).eval = 0 := by
  have hpoly : pA * (2 + 1) + 2 = pA * 3 + 2 := by norm_num
  refine ⟨hpoly ▸ compSim_polyBounded (jucSigSim_polyBounded m) hA,
    hpoly ▸ simPolyBound_compSim 2 pA, fun C Z _ hZ κ z _ _ hf₁ hf₂ => ?_⟩
  rw [eval_exec, eval_exec, eval_run_jucSig_compSim_typedPush_eq m A C Z κ z
      ((hZ κ z).of_le fun q => by cases q <;> simp) (hA κ C).isExtQueryBounded hf₁ hf₂,
    Game.advantage_self]

/-- Asymptotic `Game.Indistinguishable` lift for `pA`-bounded `A` over tests with a polynomial
environment call budget `pZ` and eventually sufficient `(fuel₁, fuel₂)`. -/
theorem jucSig_typedPush_indistinguishable {pA : Polynomial ℕ} (hA : A.PolyBounded pA)
    (fuel₁ fuel₂ : ℕ → List Bool → ℕ) :
    Game.Indistinguishable (ucTypedPushGame (jucSigProtocol m) A fuel₁)
      (ucTypedPushGame (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) fuel₂)
      (fun test => ∃ pZ : Polynomial ℕ, test.env.PolyBounded pZ ∧ ∀ᶠ κ in Filter.atTop,
        ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuel₁ κ test.aux ∧
          ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * jucSigSimBudget m test.corrupted) ≤
            fuel₂ κ test.aux) := by
  obtain ⟨_, _, hadv⟩ := jucSig_typedPush_of_polyBounded m A hA
  rintro test ⟨pZ, hZ, hfuel⟩ c
  refine (negligible_zero c).congr' ?_
  filter_upwards [hfuel] with κ ⟨hf₁, hf₂⟩
  dsimp only [ucTypedPushGame, typedPushGame]
  rw [hadv test.corrupted test.env hZ κ test.aux hf₁ hf₂]
end RunsAndLifts

private theorem hybridSim_jucSigSim_isExtQueryBounded (m κ : ℕ) (C : Finset (Fin 2))
    {In Out NetQ NetR : Type} : (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (jucSigSim m) κ C).IsExtQueryBounded (max 1 (jucSigSimBudget m C)) := by
  intro q s
  have hfwd (rq : RoutedNetQ 2 In (NetQ ⊕ JucIdealQ m)) :
      ProbOracleComp.IsQueryBounded ((StateT.lift (outerReply (OuterR₁ := JucRoutedR) <$>
        queryNet (NetR := RoutedNetR Out (NetR ⊕ RoutedNetR SigOutput SigBackR)) rq)).run s)
        (max 1 (jucSigSimBudget m C)) := by
    simp only [StateT.run_lift, bind_pure_comp, Functor.map_map, OracleComp.isCostBounded_map_iff]
    exact (ProbOracleComp.IsQueryBounded.query rq).mono (le_max_left _ _)
  rcases q with p | q | q
  · exact hfwd (.inl p)
  · exact hfwd (.inr (.inl q))
  · let emb : JucRoutedR → RoutedNetR Out (NetR ⊕ JucRoutedR) := fun r => .inr (.inr r)
    have hmap := (congrArg (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR))
      (StateT.run_map emb ((jucSigSim m κ C).handle q) s)).trans (OracleComp.interpret_map _ _ _)
    change ProbOracleComp.IsQueryBounded (liftSubNet ((emb <$> (jucSigSim m κ C).handle q).run s)) _
    rw [hmap]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((((jucSigSim_isBounded m κ C).isExtQueryBounded q s).interpret fun
        | .inl _ => OracleComp.IsCostBounded.query _
        | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.query _)).mono (le_max_right _ _))

/-- Concrete zero-error joint-state multi-session composition in `ucTypedPushGame` for any
`m`-session hybrid `ρ` (no call bound on `ρ`), with budget `tA * max 1 (jucSigSimBudget m C)`. -/
theorem jucSig_compose_toJoint_typedPush_indistinguishableWithin {m : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR SigInput SigOutput)
    (A : ExecAdversary 2 In Out (NetQ ⊕ JucRoutedQ m) (NetR ⊕ JucRoutedR) AdvQ AdvR)
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * max 1 (jucSigSimBudget m test.corrupted)) ≤ fuel₂ κ test.aux) :
    let S := jointDemux (compSim (hybridSim (jucSigSim m)) A)
    (∀ κ C tA, (A κ C).IsExtQueryBounded tA →
      (S κ C).IsExtQueryBounded (tA * max 1 (jucSigSimBudget m C))) ∧ Game.IndistinguishableWithin
        (ucTypedPushGame (UC.compose ρ.toJoint (jucSigProtocol m)) A fuel₁)
        (ucTypedPushGame (UC.composeMulti ρ fsig.toProtocol) S fuel₂) Within (fun _ _ => 0) := by
  intro S
  refine ⟨fun κ C _ hA q => UC.jointDemux_handle_isCostBounded
      ((hA.comp (hybridSim_jucSigSim_isExtQueryBounded m κ C)) q), fun κ r test hw => ?_⟩
  obtain ⟨bZ, tA, hZ, hA, hf₁, hf₂⟩ := hsuff κ r test hw
  have hB : (compSim (hybridSim (jucSigSim m)) A κ test.corrupted).IsExtQueryBounded
      (tA * max 1 (jucSigSimBudget m test.corrupted)) :=
    hA.comp (hybridSim_jucSigSim_isExtQueryBounded m κ test.corrupted)
  have hpull : (UC.exec (UC.compose ρ.toJoint (jucSigProtocol m)) A
        test.corrupted test.env κ test.aux).eval =
      (UC.exec (UC.compose ρ.toJoint (fsig.multiSession (Fin m)).toProtocol)
        (compSim (hybridSim (jucSigSim m)) A) test.corrupted test.env κ test.aux).eval := by
    rw [exec_eq_exec_dummy, exec_compose_dummy, eval_exec_jucSig_eq,
      ← eval_exec_compose_hybridSim, ← exec_compSim]
  dsimp only [ucTypedPushGame, typedPushGame, S]
  rw [eval_exec_ucTypedPushSystem _ A _ _ κ _ hZ hA hf₁, hpull,
    ← eval_exec_ucTypedPushSystem _ (compSim (hybridSim (jucSigSim m)) A) _ _ κ _ hZ hB hf₂,
    eval_exec_ucTypedPushSystem_compose_toJoint ρ fsig _ _ _ κ _ hZ hB hf₂, Game.advantage_self]

/-! ### 3. Execution-capped (`Profile.execCut`) and closed strict-PPT lifts -/

section ExecCut
variable (m : ℕ) [NeZero m]

section Dummy
variable (C : Finset (Fin 2))
  (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)

/-- Concrete `RuntimeBudget` `Profile.execCut` lift for `(dummyAdversary, jucSigSim m)`, with query
and fuel bounds only on `(draw κ).eval.support`. -/
theorem jucSig_execCut_dummy_typedPush_concrete (κ : ℕ) (r : RuntimeBudget) (draw : Sampler)
    (hTest : (jucSigExecCutRuntimeSource m (jucRealNetPort m)).tester
      κ r (dummyAdversary 2 _ _) C Z draw) {bZ : List Bool → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZext : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 1 ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (jucSigSimBudget m C) ≤ fuel₂ κ z) :
    (jucSigExecCutTarget m (jucRealNetPort m)).Eligible (jucRealNetPort m) (jucSigSim m) ∧
      (jucSigExecCutRuntimeTarget m (jucRealNetPort m)).tester κ r (jucSigSim m) C Z draw ∧
      Game.advantage (sampled (fun κ' z => exec (ucTypedPushSystem (jucSigProtocol m)
          (dummyAdversary 2 _ _) C Z κ') z (fuel₁ κ' z)) draw κ)
        (sampled (fun κ' z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
          (jucSigSim m) C Z κ') z (fuel₂ κ' z)) draw κ) = 0 := by
  refine ⟨(jucSig_execCut_dummy_witness m).eligible,
    ⟨⟨((isPPT_jucSigSim m).liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hTest.1,
      protocolCap_multiSig_jucSigSim_of_cost m C Z hTest.1⟩, hTest.2⟩, ?_⟩
  refine (congrArg (Game.advantage · _) (PMF.bind_congr_on_support (draw κ).eval _ _
    fun z hz => ?_)).trans (Game.advantage_self _)
  rw [eval_exec, eval_exec, eval_run_jucSig_dummy_typedPush_eq m C Z κ z
    (hZext z hz) (hfuel₁ z hz) (hfuel₂ z hz)]

/-- Asymptotic `Profile.execCut` lift for `(dummyAdversary, jucSigSim m)`, extracting a
polytime-computable `bZ` from the `requestCost` bound. -/
theorem jucSig_execCut_dummy_typedPush_close
    (hTest : (jucSigExecCutSource m (jucRealNetPort m)).Tests
      (jucPartyPort m) (jucRealNetPort m) (dummyAdversary 2 _ _) C Z) :
    (jucSigExecCutTarget m (jucRealNetPort m)).Eligible (jucRealNetPort m) (jucSigSim m) ∧
      (jucSigExecCutTarget m (jucRealNetPort m)).Tests
        (jucPartyPort m) (jucRealNetPort m) (jucSigSim m) C Z ∧
      (∃ bZ : ℕ × List Bool → ℕ, ComputableInPolyTime bZ (encProd encUnary encBits) encUnary ∧
        ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ (κ, z))) ∧
      ∀ {bZ fuel : ℕ → List Bool → ℕ}, (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (jucSigSimBudget m C) ≤ fuel κ z) →
        UC.Computational.Close (fun κ z => exec (ucTypedPushSystem (jucSigProtocol m)
            (dummyAdversary 2 _ _) C Z κ) z (fuel κ z))
          (fun κ z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
            (jucSigSim m) C Z κ) z (fuel κ z)) := by
  have ⟨_, bZ₀, hbZ₀, hcost⟩ := hTest
  have w := jucSig_execCut_dummy_witness m
  have h1 := one_le_jucSigSimBudget m C
  exact ⟨w.eligible, w.carry C Z hTest, ⟨bZ₀, hbZ₀, fun κ z => (hcost κ z).of_le fun
      | .inl _ => le_rfl | .inr _ => Nat.succ_le_succ (Nat.zero_le _)⟩,
    fun hZext hfuel => typedPush_of_close (w.close C Z hTest) hZext
      (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => (jucSigSim_isBounded m κ C).isExtQueryBounded)
      (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
      hfuel⟩
end Dummy

section General
variable {Q R : Type} {control : WordPort Q R}
  {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}

/-- Steadiness-free uniform closed strict-PPT output laws for sufficiently fueled embedded real and
ideal executions, certified via `eval_exec_ucTypedPushSystem` (not a TM running `TypedPush`). -/
theorem isPPT_exec_jucSig_typedPush_of_cost (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control) (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧ ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z)))
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZext : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * jucSigSimBudget m C) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => exec (ucTypedPushSystem (jucSigProtocol m) A C Z κ) z (fuel₁ κ z)) ∧
      IsPPT encBool (fun κ z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigSim m) A) C Z κ) z (fuel₂ κ z)) :=
  ⟨(isPPT_real_exec_jucSig_of_cost m hA hAcost C hZ hCost).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ A C Z κ z (hZext κ z) (hAext κ) (hfuel₁ κ z)).symm,
    (isPPT_ideal_exec_jucSig_of_cost m hA hAcost C hZ hCost).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ (compSim (jucSigSim m) A) C Z κ z (hZext κ z)
        ((hAext κ).comp (jucSigSim_isBounded m κ C).isExtQueryBounded) (hfuel₂ κ z)).symm⟩

variable (control) (hA : (jucSigExecCutSource m control).Eligible control A)
  (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
include hA

/-- Concrete `RuntimeBudget` `Profile.execCut` lift for eligible `A` and `compSim (jucSigSim m) A`,
with query and fuel bounds only on `(draw κ).eval.support`. -/
theorem jucSig_execCut_typedPush_concrete (κ : ℕ) (r : RuntimeBudget) (draw : Sampler)
    (hTest : (jucSigExecCutRuntimeSource m control).tester κ r A C Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZext : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAext : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * jucSigSimBudget m C) ≤ fuel₂ κ z) :
    (jucSigExecCutTarget m control).Eligible control (compSim (jucSigSim m) A) ∧
      (jucSigExecCutRuntimeTarget m control).tester κ r (compSim (jucSigSim m) A) C Z draw ∧
      Game.advantage (sampled (fun κ' z => exec (ucTypedPushSystem (jucSigProtocol m) A C Z κ')
          z (fuel₁ κ' z)) draw κ)
        (sampled (fun κ' z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
          (compSim (jucSigSim m) A) C Z κ') z (fuel₂ κ' z)) draw κ) = 0 := by
  have w := jucSig_execCut_concreteWitness m control hA
  refine ⟨w.eligible, w.carry κ r C Z draw hTest, ?_⟩
  refine (congrArg (Game.advantage · _) (PMF.bind_congr_on_support (draw κ).eval _ _
    fun z hz => ?_)).trans (Game.advantage_self _)
  rw [eval_exec, eval_exec, eval_run_jucSig_compSim_typedPush_eq m A C Z κ z
    (hZext z hz) hAext (hfuel₁ z hz) (hfuel₂ z hz)]

/-- Asymptotic `Profile.execCut` lift for eligible `A` and `compSim (jucSigSim m) A`, taking
explicit `bZ` and request-uniform `tA`. -/
theorem jucSig_execCut_typedPush_close
    (hTest : (jucSigExecCutSource m control).Tests (jucPartyPort m) control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZext : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * jucSigSimBudget m C) ≤ fuel κ z) :
    (jucSigExecCutTarget m control).Eligible control (compSim (jucSigSim m) A) ∧
      (jucSigExecCutTarget m control).Tests (jucPartyPort m) control (compSim (jucSigSim m) A) C Z ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem (jucSigProtocol m) A C Z κ) z (fuel κ z))
        (fun κ z => exec (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol
          (compSim (jucSigSim m) A) C Z κ) z (fuel κ z)) := by
  have w := jucSig_execCut_admissible_witness m control A hA
  exact ⟨w.eligible, w.carry C Z hTest, typedPush_of_close (w.close C Z hTest) hZext hAext
    (fun κ => (hAext κ).comp (jucSigSim_isBounded m κ C).isExtQueryBounded) (fun κ z =>
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.le_mul_of_pos_right _ (one_le_jucSigSimBudget m C)) 1)) 1).trans (hfuel κ z)) hfuel⟩
end General
end ExecCut

/-! ### 4. Honest-run completion, shared-key reuse, and cross-session isolation -/

/-- Deterministic 20-query honest-execution environment for `j₀, j₁ : Fin m`: registers `pk` in
`j₀`, fetches the shared `pk` in `j₁` without a second `deliverKeyGen`, signs `msg` as `sig` in
`j₀`, verifies `(pk, msg, sig)` in `j₀` against proposed `false` (expecting `true`), and verifies
`(pk, msg, sig)` in `j₁` against proposed `true` (expecting `decide (j₀ = j₁)`). -/
@[expose] def jucSigHonestEnv {m : ℕ} (j₀ j₁ : Fin m) (pk msg sig : List Bool) :
    Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR :=
  fun _ _ => do
    let _ ← queryParty 0 ⟨j₀, .keyGen⟩
    let _ ← queryAdv (.inr (.inl (.key j₀)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverKeyGen pk))))
    let _ ← queryAdv (.inr (.inl (.key j₀)))
    let k₀ ← queryParty 0 ⟨j₀, .pollKey⟩
    let _ ← queryParty 0 ⟨j₁, .keyGen⟩
    let _ ← queryAdv (.inr (.inl (.key j₁)))
    let k₁ ← queryParty 0 ⟨j₁, .pollKey⟩
    let _ ← queryParty 0 ⟨j₀, .sign msg⟩
    let _ ← queryAdv (.inr (.inl (.submit 0 j₀)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverSign sig))))
    let s₀ ← queryParty 0 ⟨j₀, .pollSign⟩
    let _ ← queryParty 1 ⟨j₀, .verify pk msg sig⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 j₀)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify false))))
    let v₀ ← queryParty 1 ⟨j₀, .pollVerify⟩
    let _ ← queryParty 1 ⟨j₁, .verify pk msg sig⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 j₁)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify true))))
    let v₁ ← queryParty 1 ⟨j₁, .pollVerify⟩
    return decide (k₀ = some (.key pk) ∧ k₁ = some (.key pk) ∧ s₀ = some (.signature sig) ∧
      v₀ = some (.verified true) ∧ v₁ = some (.verified (decide (j₀ = j₁))))

/-- `jucSigHonestEnv` makes at most `20` total calls (all external queries). -/
theorem jucSigHonestEnv_isQueryBounded {m : ℕ} (j₀ j₁ : Fin m) (pk msg sig : List Bool)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (jucSigHonestEnv j₀ j₁ pk msg sig κ z) 20 := by
  dsimp only [jucSigHonestEnv, queryParty, queryAdv]
  repeat' refine ((OracleComp.IsCostBounded.query _).bind fun _ => ?_).mono (Nat.add_comm 1 _).le
  exact .pure _ 0

private noncomputable def jucRun {m : ℕ} (κ : ℕ)
    (p : ProbOracleComp (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucRoutedQ m) JucRoutedR) Bool) (st : JucState m × SigState) : PMF Bool :=
  (Machine.closeProgram (Prod.fst <$> (jucRealMachine m κ ∅).runFrom p st)).eval

private theorem jucRun_query {m κ : ℕ}
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucRoutedQ m)
    (k : execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR q → _)
    (st : JucState m × SigState) {y} (hh : ((jucRealMachine m κ ∅).handle q).run st = pure y) :
    jucRun κ (ProbOracleComp.query q >>= k) st = jucRun κ (k y.1) y.2 :=
  congrArg (fun x => (Machine.closeProgram (Prod.fst <$> x)).eval) <|
    (Machine.runFrom_bind (jucRealMachine m κ ∅) (ProbOracleComp.query q) k st).trans
      ((congrArg (· >>= _) ((Machine.runFrom_query (jucRealMachine m κ ∅) q st).trans hh)).trans
        (pure_bind _ _))

private theorem jucReal_verify_step {m : ℕ} (j : Fin m) (pk msg sig : List Bool) (ok : Bool)
    (s : JucState m) (e : SigState) (hact : (s.side 1).active = none)
    (hpv : ((s.side 1).slots j).pendingVerify = none) (he : e.pendingVerify = none) :
    let vd := e.verdict pk (tagSession j msg) sig ok
    let sl : SigSlots := { (s.side 1).slots j with pendingVerify := none, verifyOut := some vd.1 }
    let d₁ : JucSide m := { slots := Function.update (s.side 1).slots j sl, active := none }
    jucRealParty ∅ 1 ⟨j, .pollVerify⟩ (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify ok))))
      (jucRealNet ∅ (.inr (.inl (.submit 1 j)))
        (jucRealParty ∅ 1 ⟨j, .verify pk msg sig⟩ (s, e)).2).2).2 =
      (some (.verified vd.1), ({ s with side := Function.update s.side 1 d₁ },
        { e with pendingVerify := none, verifyOut := some vd.1, verifyTable := vd.2 })) := by
  simp [jucRealParty, JucState.onParty, jucRealNet, routeNet, sigPolled_one, sigRoutedCall,
    sigRoutedNet_inr, hact, SigSlots.onInput, SigSlots.onVerifier, hpv, fsigOnInput_one, he,
    fsigOnBackdoor, SigState.verdict, Function.update_idem]

private theorem eval_exec_jucSigHonestEnv {m : ℕ} (j₀ j₁ : Fin m) (pk msg sig : List Bool)
    (κ : ℕ) (z : List Bool) : (UC.exec (jucSigProtocol m) (dummyAdversary 2 _ _) ∅
      (jucSigHonestEnv j₀ j₁ pk msg sig) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  change jucRun κ (jucSigHonestEnv j₀ j₁ pk msg sig κ z) ({}, { signerCorrupt := false }) = _
  let keys₀ := Function.update (fun _ : Fin m => (none : Option (List Bool))) j₀ (some pk)
  let keys₁ := Function.update keys₀ j₁ (some pk)
  let e₁ : SigState := { signerCorrupt := false, vk := some pk }
  let d₀ : JucSide m := { slots := Function.update (fun _ => {}) j₀ { sigOut := some sig } }
  let s₂ : JucState m := { keys := keys₁, side := Function.update (fun _ => {}) 0 d₀ }
  let e₂ : SigState := { e₁ with sigOut := some sig, signedPairs := [(sig, tagSession j₀ msg)] }
  have hk0 : keys₁ j₀ = some pk := by by_cases hj : j₀ = j₁ <;> simp [keys₁, keys₀, hj]
  have hK0 : jucRealParty ∅ 0 ⟨j₀, .pollKey⟩ (jucRealNet ∅ (.inr (.inl (.key j₀)))
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen pk)))) (jucRealNet ∅ (.inr (.inl (.key j₀)))
        (jucRealParty ∅ 0 ⟨j₀, .keyGen⟩ ({}, { signerCorrupt := false })).2).2).2).2 =
      (some (.key pk), ({ keys := keys₀ }, e₁)) := by
    simp [jucRealParty, JucState.onParty, jucRealNet, routeNet, sigPolled_zero, sigRoutedCall,
      sigRoutedNet_inr, SigSlots.onInput, SigSlots.onSigner, fsigOnInput_zero, fsigOnBackdoor,
      SigState.acceptsKey, hasAcceptedPk, keys₀, e₁, Function.update_idem, Function.update_eq_self]
  have hK1 : jucRealParty ∅ 0 ⟨j₁, .pollKey⟩ (jucRealNet ∅ (.inr (.inl (.key j₁)))
      (jucRealParty ∅ 0 ⟨j₁, .keyGen⟩ ({ keys := keys₀ }, e₁)).2).2 =
      (some (.key pk), ({ keys := keys₁ }, e₁)) := by
    by_cases hj : j₁ = j₀ <;>
      simp [hj, jucRealParty, JucState.onParty, jucRealNet, routeNet, sigPolled_zero, sigRoutedCall,
        SigSlots.onInput, SigSlots.onSigner, fsigOnInput_zero, keys₀, keys₁, e₁,
        Function.update_idem, Function.update_eq_self]
  have hS : jucRealParty ∅ 0 ⟨j₀, .pollSign⟩ (jucRealNet ∅ (.inr (.inr (.inr (.deliverSign sig))))
      (jucRealNet ∅ (.inr (.inl (.submit 0 j₀)))
        (jucRealParty ∅ 0 ⟨j₀, .sign msg⟩ ({ keys := keys₁ }, e₁)).2).2).2 =
      (some (.signature sig), (s₂, e₂)) := by
    simp [jucRealParty, JucState.onParty, jucRealNet, routeNet, sigPolled_zero, sigRoutedCall,
      sigRoutedNet_inr, SigSlots.onInput, SigSlots.onSigner, fsigOnInput_zero, fsigOnBackdoor,
      SigState.acceptsSig, lookupVerify, d₀, s₂, e₁, e₂, hk0, Function.update_idem]
  have hV0 := jucReal_verify_step j₀ pk msg sig false s₂ e₂ rfl rfl rfl
  have hv0 : e₂.verdict pk (tagSession j₀ msg) sig false = (true, []) := by
    simp [SigState.verdict, e₂, e₁, hasSignedPair]
  have hp (i req k st) := jucRun_query (.inl (i, req)) k st (y := jucRealParty ∅ i req st)
    (jucRealMachine_handle_inl_of_notMem m κ ∅ (Finset.notMem_empty i) req st.1 st.2)
  have hn (q k st) := jucRun_query (.inr q) k st (y := jucRealNet ∅ q st)
    (jucRealMachine_handle_net m κ ∅ q st.1 st.2)
  simp only [hv0] at hV0
  simp only [jucSigHonestEnv, queryParty, queryAdv, hp, hn, hK0, hK1, hS, hV0]
  rw [jucReal_verify_step j₁ pk msg sig true _ _ (by simp)
    (by by_cases hj : j₁ = j₀ <;> simp [s₂, hj]) rfl]
  let e₃ : SigState := { e₂ with pendingVerify := none, verifyOut := some true, verifyTable := [] }
  have hv1 : (e₃.verdict pk (tagSession j₁ msg) sig true).1 = decide (j₀ = j₁) := by
    by_cases hj : j₀ = j₁ <;>
      simp [SigState.verdict, e₃, e₂, e₁, hasSignedPair, hasSignedMsg, hj, tagSession_inj]
  dsimp only [e₃] at hv1
  have hret (b : Bool) (st : JucState m × SigState) : jucRun κ (pure b) st = PMF.pure b :=
    (congrArg (fun x => (Machine.closeProgram (Prod.fst <$> x)).eval)
      (Machine.runFrom_pure (jucRealMachine m κ ∅) b st)).trans
      (by simp [Machine.closeProgram_pure])
  simp [hv1, hret]

/-- Honest-run completion with shared-key reuse and cross-session isolation at `C = ∅`: both real
(fuel `≥ ucPullBridgeFuel 20 1 = 81`) and ideal (fuel `≥ ucPullBridgeFuel 20 2 = 121`) output
`some true` with probability `1` for all `j₀, j₁ : Fin m` and `pk, msg, sig`. -/
theorem eval_run_jucSig_honest_typedPush {m : ℕ} (j₀ j₁ : Fin m) (pk msg sig : List Bool)
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : ucPullBridgeFuel 20 1 ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel 20 2 ≤ fuel₂) :
    (run (ucTypedPushSystem (jucSigProtocol m) (dummyAdversary 2 _ _) ∅
        (jucSigHonestEnv j₀ j₁ pk msg sig) κ) z fuel₁).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) ∅
        (jucSigHonestEnv j₀ j₁ pk msg sig) κ) z fuel₂).eval = PMF.pure (some true) := by
  have hZ : ProbOracleComp.IsQueryBounded (jucSigHonestEnv j₀ j₁ pk msg sig κ z) 20 :=
    (jucSigHonestEnv_isQueryBounded j₀ j₁ pk msg sig κ z).of_le fun q => by cases q <;> simp
  have hreal := (eval_run_ucTypedPushSystem _ (dummyAdversary 2 _ _) ∅ _ κ z hZ
    (Machine.isExtQueryBounded_id _) hfuel₁).trans
    (by rw [eval_exec_jucSigHonestEnv, PMF.pure_map])
  have hb : jucSigSimBudget m ∅ = 2 := by simp [jucSigSimBudget, j₀.pos.ne']
  exact ⟨hreal, (eval_run_jucSig_dummy_typedPush_eq m ∅ _ κ z hZ hfuel₁
    (hb.symm ▸ hfuel₂)).symm.trans hreal⟩

/-! ### 5. Sharp fuel lower bounds and truncation separations -/

/-- Deterministic `bZ`-query probe issuing `bZ` copies of `queryAdv q` and then deciding `true`. -/
@[expose] def jucSigRepeatEnv (m : ℕ) (q : JucRoutedQ m) : ℕ →
    Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z => queryAdv q >>= fun _ => jucSigRepeatEnv m q k κ z

/-- `jucSigRepeatEnv m q bZ` makes at most `bZ` total calls (all external queries). -/
theorem jucSigRepeatEnv_isQueryBounded (m : ℕ) (q : JucRoutedQ m) (bZ κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (jucSigRepeatEnv m q bZ κ z) bZ := by
  induction bZ with
  | zero => exact .pure true 0
  | succ _ ih =>
    exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (Nat.add_comm 1 _).le

private theorem advantage_typedPushGame_pure {e₁ e₂ : PortSig} {n₁ n₂ : PushRole → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {z : List Bool} {f₁ f₂ : ℕ}
    {o₁ o₂ : Option Bool} (h₁ : (run S₁ z f₁).eval = PMF.pure o₁)
    (h₂ : (run S₂ z f₂).eval = PMF.pure o₂) :
    Game.advantage (typedPushGame S₁ z f₁) (typedPushGame S₂ z f₂) =
      if o₁.getD false = o₂.getD false then 0 else 1 := by
  rw [typedPushGame, typedPushGame, eval_exec, eval_exec, h₁, h₂, PMF.pure_map, PMF.pure_map]
  cases o₁.getD false <;> cases o₂.getD false <;> simp [Game.advantage, Game.succProbability]

private abbrev JucSched (m : ℕ) (NQ NR : Type) :=
  SchedulerState (ucEnvSig 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)
    (ucNodeSig 2 (SubSessionInput (Fin m) SigInput) SigOutput NQ NR (JucRoutedQ m) JucRoutedR)

section Repeat
variable {m κ bZ : ℕ} {NQ NR : Type}
  {π : UC.Protocol 2 (SubSessionInput (Fin m) SigInput) SigOutput NQ NR}
  {A : UC.ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput NQ NR
    (JucRoutedQ m) JucRoutedR} {C : Finset (Fin 2)} {q : JucRoutedQ m}

private theorem round_one_hop {Inv : (π κ C).State → Prop} (ts : JucSched m NQ NR)
    (st : SystemState (ucTypedPushSystem π A C (jucSigRepeatEnv m q bZ) κ))
    {sA sA' : (A κ C).State} {rq : RoutedNetQ 2 (SubSessionInput (Fin m) SigInput) NQ}
    {kA : RoutedNetR SigOutput NR → _} {y : RoutedNetR SigOutput NR × (π κ C).State}
    {r : JucRoutedR} (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨.advQuery, q⟩) (hA : st.node .adv = .idle sA)
    (h1 : ((A κ C).handle q).run sA = queryNet rq >>= kA)
    (hP : ((corruptRouter C (π κ C)).handle (.inr rq)).run (st.node .proto) = pure y)
    (h2 : kA y.1 = pure (r, sA')) (hI' : Inv y.2) :
    let S := ucTypedPushSystem π A C (jucSigRepeatEnv m q bZ) κ
    ∃ ts' st' r' sA'', runFrom S 3 ts st = pure (ts', st') ∧ ts'.output = none ∧
      ts'.halted = ∅ ∧ st'.env = st.env ∧ ts'.token = .env (.deliver ⟨.advReply, r'⟩) ∧
      st'.node .adv = .idle sA'' ∧ Inv (st'.node .proto) := by
  intro S
  have hA₁ : (S.comp .adv).handle ⟨.advQuery, q⟩ (st.node .adv) =
      pure (.emit .netQuery rq, .waiting kA) :=
    (congrArg _ hA).trans (congrArg (fun x => ucAdvAction <$> UC.advance x) h1)
  let st₁ := st.updateNode .adv (.waiting kA)
  have hPh : (S.comp .proto).handle ⟨.netQuery, rq⟩ (st₁.node .proto) =
      pure (.emit .netReply y.1, y.2) := by
    rw [show st₁.node .proto = st.node .proto from SystemState.updateNode_node_ne st (by decide) _]
    dsimp only [S, ucTypedPushSystem, execSystem, ucProtoComp]
    rw [hP]
    rfl
  let st₂ := st₁.updateNode .proto y.2
  have hA₂ : (S.comp .adv).handle ⟨.netReply, y.1⟩ (st₂.node .adv) =
      pure (.emit .advReply r, .idle sA') :=
    (congrArg _ ((SystemState.updateNode_node_ne st₁ (by decide) _).trans
      (SystemState.updateNode_node_self _ _ _))).trans
      (congrArg (fun x => ucAdvAction <$> UC.advance x) h2)
  let ts₁ := ts.stepNode S.wiring .adv (.emit .netQuery rq)
  let ts₂ := ts₁.stepNode S.wiring .proto (.emit .netReply y.1)
  refine ⟨ts₂.stepNode S.wiring .adv (.emit .advReply r), st₂.updateNode .adv (.idle sA'), r, sA',
    ?_, ho, by simp [ts₂, ts₁, hh], rfl, rfl, SystemState.updateNode_node_self _ _ _, ?_⟩
  · rw [runFrom_succ_node_of_pure S 2 ho ht (by simp [hh]) hA₁,
      runFrom_succ_node_of_pure S 1 (ts := ts₁) (i := .proto) (input := ⟨.netQuery, rq⟩)
        ho rfl (by simp [ts₁, hh]) hPh,
      runFrom_succ_node_of_pure S 0 (ts := ts₂) (i := .adv) (input := ⟨.netReply, y.1⟩)
        ho rfl (by simp [ts₂, ts₁, hh]) hA₂, runFrom_zero]
  · exact Eq.mpr (congrArg Inv ((SystemState.updateNode_node_ne st₂ (by decide) _).trans
      (SystemState.updateNode_node_self st₁ .proto y.2))) hI'

variable (π A C q) in
private theorem eval_run_repeat (z : List Bool) (c : ℕ) (Inv : (π κ C).State → Prop)
    {sA₀ : (A κ C).State} {sP₀ : (π κ C).State}
    (hA₀ : (A κ C).init = pure sA₀) (hP₀ : (π κ C).init = pure sP₀) (hInv₀ : Inv sP₀)
    (hround : let S := ucTypedPushSystem π A C (jucSigRepeatEnv m q bZ) κ
      ∀ (ts : JucSched m NQ NR) (st : SystemState S) (sA : (A κ C).State),
        ts.output = none → ts.halted = ∅ → ts.token = .node .adv ⟨.advQuery, q⟩ →
        st.node .adv = .idle sA → Inv (st.node .proto) →
        ∃ ts' st' r sA', runFrom S c ts st = pure (ts', st') ∧ ts'.output = none ∧
          ts'.halted = ∅ ∧ st'.env = st.env ∧ ts'.token = .env (.deliver ⟨.advReply, r⟩) ∧
          st'.node .adv = .idle sA' ∧ Inv (st'.node .proto)) :
    (∀ f, f < (c + 1) * bZ + 1 →
        (run (ucTypedPushSystem π A C (jucSigRepeatEnv m q bZ) κ) z f).eval = PMF.pure none) ∧
      (∀ f, (c + 1) * bZ + 1 ≤ f →
        (run (ucTypedPushSystem π A C (jucSigRepeatEnv m q bZ) κ) z f).eval =
          PMF.pure (some true)) := by
  let S := ucTypedPushSystem π A C (jucSigRepeatEnv m q bZ) κ
  have hloop (done : Bool) (k : ℕ) : ∀ (ts : JucSched m NQ NR) (st : SystemState S) d sA,
      ts.output = none → ts.halted = ∅ → ts.token = .env d →
      S.env.handle d st.env = ucEnvAction <$> UC.advance (jucSigRepeatEnv m q k κ z) →
      st.node .adv = .idle sA → Inv (st.node .proto) →
      (fun x => x.1.output) <$> runFrom S ((c + 1) * k + done.toNat) ts st =
        pure (if done then some true else none) := by
    induction k with
    | zero =>
      intro ts st d _ ho _ ht hE _ _
      cases done with
      | false => simp [runFrom_zero, ho]
      | true =>
        rw [Nat.mul_zero, Nat.zero_add, Bool.toNat_true, runFrom_succ_env_of_pure S 0 ho ht hE,
          runFrom_zero]
        rfl
    | succ k ih =>
      intro ts st d sA ho hh ht hE hA hI
      let e' : S.env.State := some ⟨.inr q, fun _ => jucSigRepeatEnv m q k κ z⟩
      rw [show (c + 1) * (k + 1) + done.toNat = (c + ((c + 1) * k + done.toNat)) + 1 by ring,
        runFrom_succ_env_of_pure S _ (out := .emit .advQuery q) (e' := e') ho ht hE, runFrom_add]
      obtain ⟨ts', st', _, sA', hr, ho', hh', he', ht', hA', hI'⟩ :=
        hround (ts.stepEnv S.wiring (.emit .advQuery q)) { st with env := e' } sA
          ho (by simp [hh]) rfl hA hI
      rw [hr, pure_bind]
      exact ih ts' st' _ sA' ho' hh' ht' ((congrArg _ he').trans rfl) hA' hI'
  have hat (done : Bool) : (run S z ((c + 1) * bZ + done.toNat)).eval =
      PMF.pure (if done then some true else none) := by
    rw [eval_run, eval_init_ucTypedPushSystem, hA₀, hP₀]
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
    simpa only [ProbComp.eval_map, ProbComp.eval_pure] using congrArg ProbComp.eval
      (hloop done bZ (SchedulerState.initial z)
        ⟨none, fun i => PushRole.casesOn i (.idle sA₀) sP₀⟩ (.start z) sA₀
        rfl rfl rfl rfl rfl hInv₀)
  refine ⟨fun f hf => ?_, fun f hf => (eval_run_eq_of_none_eq_zero S z (fuel₀ := (c + 1) * bZ + 1)
    (by simp [show (run S z ((c + 1) * bZ + 1)).eval = PMF.pure (some true) from hat true])
    hf).trans (hat true)⟩
  have h1 : (run S z f).eval none = 1 := le_antisymm (PMF.coe_le_one _ _)
    (by simpa [show (run S z ((c + 1) * bZ)).eval = PMF.pure none from hat false] using
      eval_run_none_antitone S z (by omega : f ≤ (c + 1) * bZ))
  change (run S z f).eval = PMF.pure none
  ext (_ | b')
  · simpa using h1
  · simpa using (PMF.apply_eq_zero_iff _ _).mpr (by simp [(PMF.apply_eq_one_iff _ _).mp h1])
end Repeat

private theorem eval_run_jucReal_repeat (m κ bZ : ℕ) (C : Finset (Fin 2)) (q : JucRoutedQ m)
    (z : List Bool) :
    (∀ f, f < 4 * bZ + 1 → (run (ucTypedPushSystem (jucSigProtocol m) (dummyAdversary 2 _ _) C
        (jucSigRepeatEnv m q bZ) κ) z f).eval = PMF.pure none) ∧
      (∀ f, 4 * bZ + 1 ≤ f → (run (ucTypedPushSystem (jucSigProtocol m) (dummyAdversary 2 _ _) C
        (jucSigRepeatEnv m q bZ) κ) z f).eval = PMF.pure (some true)) :=
  eval_run_repeat (jucSigProtocol m) (dummyAdversary 2 _ _) C q z 3 (fun _ => True)
    (sA₀ := PUnit.unit) (sP₀ := ({}, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }))
    rfl rfl trivial fun ts st ⟨⟩ ho hh ht hA _ => round_one_hop (Inv := fun _ => True) ts st ho hh
      ht hA rfl (jucRealMachine_handle_net m κ C q (st.node .proto).1 (st.node .proto).2)
      rfl trivial

/-- Exact real-side fuel sharpness (and ideal-side at `m = 0`) on `pollSign`: real decides
`some true` at `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`, ideal at `ucPullBridgeFuel bZ 0 = 2 * bZ + 1`,
giving advantage `1` on `2 * bZ + 1 ≤ f < 4 * bZ + 1` and `0` at `4 * bZ + 1`. -/
theorem jucSig_typedPush_fuel_sharpness (m : ℕ) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    (bZ : ℕ) :
    let Z := jucSigRepeatEnv m (.inr (.inr (.inr .pollSign))) bZ
    let Sr := ucTypedPushSystem (jucSigProtocol m) (dummyAdversary 2 _ _) C Z κ
    let Si := ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (run Sr z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run Sr z f).eval = PMF.pure (some true)) ∧
      (∀ f, f < ucPullBridgeFuel bZ 0 → (run Si z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (run Si z f).eval = PMF.pure (some true)) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → f < ucPullBridgeFuel bZ 1 →
        Game.advantage (typedPushGame Sr z f) (typedPushGame Si z f) = 1) ∧
      Game.advantage (typedPushGame Sr z (ucPullBridgeFuel bZ 1))
        (typedPushGame Si z (ucPullBridgeFuel bZ 1)) = 0 := by
  intro Z Sr Si
  obtain ⟨hRlt, hRge⟩ := eval_run_jucReal_repeat m κ bZ C (.inr (.inr (.inr .pollSign))) z
  obtain ⟨hIlt, hIge⟩ := eval_run_repeat (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C
    (.inr (.inr (.inr .pollSign))) z 1 (fun _ => True)
    (sA₀ := { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
    (sP₀ := { secParam := κ, corrupted := C, sessions := fun _ => none }) rfl rfl trivial
    fun ts st sA ho hh ht hA _ => by
      let r : JucRoutedR := .inr (.inr (.inr (.signPending sA.pendingSign)))
      have hA₁ : (Si.comp .adv).handle ⟨.advQuery, .inr (.inr (.inr .pollSign))⟩ (st.node .adv) =
          pure (.emit .advReply r, .idle sA) := (congrArg _ hA).trans rfl
      exact ⟨ts.stepNode Si.wiring .adv (.emit .advReply r), st.updateNode .adv (.idle sA),
        r, sA, by rw [runFrom_succ_node_of_pure Si 0 ho ht (by simp [hh]) hA₁, runFrom_zero],
        ho, by simp [hh], rfl, rfl, SystemState.updateNode_node_self _ _ _, trivial⟩
  have hf1 : ucPullBridgeFuel bZ 1 = 4 * bZ + 1 := show 2 * bZ * (1 + 1) + 1 = _ by omega
  have hf0 : ucPullBridgeFuel bZ 0 = 2 * bZ + 1 := show 2 * bZ * (0 + 1) + 1 = _ by omega
  exact ⟨hf1 ▸ hRlt, hf1 ▸ hRge, hf0 ▸ hIlt, hf0 ▸ hIge,
    fun f hlo hhi => (advantage_typedPushGame_pure (hRlt f (hf1 ▸ hhi))
      (hIge f (hf0 ▸ hlo))).trans rfl,
    (advantage_typedPushGame_pure (hRge _ hf1.ge)
      (hIge (ucPullBridgeFuel bZ 1) (by omega))).trans rfl⟩

/-- Exact ideal-side `4 * bZ + 1` fuel lower bound for `m > 0` on `JucNetQ.key j` (exact match to
`jucSigSimBudget m C` when `0 ∈ C`), giving advantage `1` for `f₂ < ucPullBridgeFuel bZ 1 ≤ f₁`. -/
theorem jucSig_typedPush_ideal_fuel_sharpness {m : ℕ} (j : Fin m) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let Z := jucSigRepeatEnv m (.inr (.inl (.key j))) bZ
    let Sr := ucTypedPushSystem (jucSigProtocol m) (dummyAdversary 2 _ _) C Z κ
    let Si := ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (run Si z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (run Si z f).eval = PMF.pure (some true)) ∧
      (∀ f₁ f₂, ucPullBridgeFuel bZ 1 ≤ f₁ → f₂ < ucPullBridgeFuel bZ 1 →
        Game.advantage (typedPushGame Sr z f₁) (typedPushGame Si z f₂) = 1) := by
  intro Z Sr Si
  obtain ⟨_, hRge⟩ := eval_run_jucReal_repeat m κ bZ C (.inr (.inl (.key j))) z
  obtain ⟨hIlt, hIge⟩ := eval_run_repeat (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C
    (.inr (.inl (.key j))) z 3 (fun t => (jucCopy t j).keyGenPending = false)
    (sA₀ := { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
    (sP₀ := { secParam := κ, corrupted := C, sessions := fun _ => none }) rfl rfl rfl
    fun ts st sA ho hh ht hA hkg => by
      refine round_one_hop (Inv := fun t => (jucCopy t j).keyGenPending = false)
        (r := .inr (.inl ())) (sA' := sA) ts st ho hh ht hA rfl
        (multi_router_net m κ C (.inr ⟨j, .pollKeyGen⟩) (st.node .proto)) ?_ ?_
      · exact ite_eq_right (by
          change (Sum.inr (.keyGenPending (jucCopy (st.node .proto) j).keyGenPending) :
            RoutedNetR SigOutput SigBackR) ≠ _
          simp [hkg])
      · let t : MultiSessionState 2 (Fin m) SigState := st.node .proto
        change (jucCopy { t with sessions := Function.update t.sessions j (some (jucCopy t j)) }
          j).keyGenPending = false
        simpa [jucCopy, t] using hkg
  have hf1 : ucPullBridgeFuel bZ 1 = 4 * bZ + 1 := show 2 * bZ * (1 + 1) + 1 = _ by omega
  exact ⟨hf1 ▸ hIlt, hf1 ▸ hIge, fun f₁ f₂ h1 h2 =>
    (advantage_typedPushGame_pure (hRge f₁ (hf1 ▸ h1)) (hIlt f₂ (hf1 ▸ h2))).trans rfl⟩

/-- Under-fueling the real side (below `ucPullBridgeFuel bZ 1`) or the ideal side (below
`ucPullBridgeFuel bZ (min m 1)`) while the other finishes refutes `ucWithinCalls` with `ε < 1`. -/
theorem not_jucSig_typedPush_indistinguishableWithin_of_lt_fuel (m : ℕ)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ bZ : ℕ} {z : List Bool}
    (hfuel : (fuel₁ κ z < ucPullBridgeFuel bZ 1 ∧ ucPullBridgeFuel bZ 0 ≤ fuel₂ κ z) ∨
      (ucPullBridgeFuel bZ 1 ≤ fuel₁ κ z ∧ fuel₂ κ z < ucPullBridgeFuel bZ (min m 1)))
    (hε : ε κ bZ < 1) : ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (jucSigProtocol m) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) fuel₂)
      ucWithinCalls ε := by
  intro h
  have hcontra (q : JucRoutedQ m) (hsep : Game.advantage
      (typedPushGame (ucTypedPushSystem (jucSigProtocol m) (dummyAdversary 2 _ _) ∅
        (jucSigRepeatEnv m q bZ) κ) z (fuel₁ κ z))
      (typedPushGame (ucTypedPushSystem (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) ∅
        (jucSigRepeatEnv m q bZ) κ) z (fuel₂ κ z)) = 1) : False :=
    hε.not_ge (hsep ▸ h κ bZ ⟨∅, jucSigRepeatEnv m q bZ, z⟩
      (jucSigRepeatEnv_isQueryBounded m q bZ κ z))
  obtain ⟨hRlt, hRge, hIlt, hIge, _, _⟩ := jucSig_typedPush_fuel_sharpness m ∅ κ z bZ
  rcases hfuel with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcontra _ ((advantage_typedPushGame_pure (hRlt _ h1) (hIge _ h2)).trans rfl)
  · by_cases hm : m = 0
    · subst hm
      exact hcontra _ ((advantage_typedPushGame_pure (hRge _ h1)
        (hIlt _ (by simpa using h2))).trans rfl)
    · let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hmin : min m 1 = 1 := Nat.min_eq_right (Nat.pos_of_ne_zero hm)
      obtain ⟨_, _, hsep⟩ := jucSig_typedPush_ideal_fuel_sharpness j ∅ κ z bZ
      exact hcontra _ (hsep _ _ h1 (hmin ▸ h2))

/-! ### 6. Inline closed non-vacuity and boundary witnesses -/

-- Witness 1: all three `jucSigSimBudget` regimes, reachability of the 2-query simulator state,
-- honest-run completion (`m = 2` via `pushMultiSession`), and `composeMulti`.
private example :
    let Z₂ := jucSigHonestEnv (0 : Fin 2) 1 [true] [false, true] [true, true]
    let D₂ := dummyAdversary 2 (JucRoutedQ 2) JucRoutedR
    let ρ : MultiHybridProtocol 2 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit
        SigInput SigOutput := fun _ _ => { State := Unit, init := pure (), handle := fun
      | .inl (i, req) => fun () => (·, ()) <$> ProbOracleComp.query ⟨req.ssid, i, req.input⟩
      | .inr () => fun () => pure ((), ()) }
    let t₀ : MultiSessionState 2 (Fin 2) SigState :=
      (jucMultiInput 0 ⟨0, .keyGen⟩ { secParam := 0, corrupted := ∅, sessions := fun _ => none }).2
    let st₁ := (jucIdealNet (m := 2) ∅ (.inr (.inl (.key 0))) ({ signerCorrupt := false }, t₀)).2
    let st₂ := (jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverKeyGen [])))) st₁).2
    st₂.1 = { signerCorrupt := false, vk := some [] } ∧
      (jucSigSim 0 0 ∅).IsExtQueryBounded 0 ∧ (jucSigSim 2 0 {0}).IsExtQueryBounded 1 ∧
      ¬ (jucSigSim 2 0 {0}).IsExtQueryBounded 0 ∧ ¬ (jucSigSim 2 0 ∅).IsExtQueryBounded 1 ∧
      (run (execSystem (ucUntagJointProto (pushMultiSession (Fin 2)
        (ucProtoComp fsig.toProtocol 0 ∅))) (ucAdvComp (compSim (jucSigSim 2) D₂) 0 ∅)
        (ucEnvComp Z₂ 0)) [] 121).eval = PMF.pure (some true) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (UC.compose ρ.toJoint (jucSigProtocol 2)) (dummyAdversary 2 _ _)
          fun _ _ => 5) (ucTypedPushGame (UC.composeMulti ρ fsig.toProtocol)
          (jointDemux (compSim (hybridSim (jucSigSim 2)) (dummyAdversary 2 _ _))) fun _ _ => 7)
        (fun κ (_ : Unit) t => ProbOracleComp.IsQueryBounded (t.env κ t.aux) 1) (fun _ _ => 0) := by
  intro Z₂ D₂ ρ _ _ _
  have hZ₂ := jucSigHonestEnv_isQueryBounded (0 : Fin 2) 1 [true] [false, true] [true, true] 0 []
  have hh2 := (eval_run_jucSig_honest_typedPush (0 : Fin 2) 1 [true] [false, true] [true, true]
    0 [] (fuel₁ := 81) (fuel₂ := 121) (by decide) (by decide)).1
  have hpm := eval_run_jucSig_pushMultiSession_eq 2 D₂ ∅ Z₂ 0 []
    (hZ₂.of_le fun q => by cases q <;> simp) (Machine.isExtQueryBounded_id _)
    (fuel₁ := 81) (fuel₂ := 121) (by decide) (by decide)
  exact ⟨rfl, (jucSigSim_isExtQueryBounded_iff 0 0 0 ∅).mpr (by decide),
    (jucSigSim_isExtQueryBounded_iff 2 0 1 {0}).mpr (by decide),
    fun h => absurd ((jucSigSim_isExtQueryBounded_iff 2 0 0 {0}).mp h) (by decide),
    fun h => absurd ((jucSigSim_isExtQueryBounded_iff 2 0 1 ∅).mp h) (by decide),
    hpm.symm.trans hh2, (jucSig_compose_toJoint_typedPush_indistinguishableWithin ρ
      (dummyAdversary 2 _ _) fun _ _ _ ht => ⟨1, 1, ht, Machine.isExtQueryBounded_id _, by decide,
        by
          dsimp only [ucPullBridgeFuel, jucSigSimBudget]
          split_ifs <;> omega⟩).2⟩

-- Witness 2: interacting, input-reading strict-PPT environment at `m = 2` (all `C`), exercising
-- `Profile.execCut` asymptotic, `RuntimeBudget` concrete, and closed `IsPPT` lifts.
private example (C : Finset (Fin 2)) :
    let P := jucRealNetPort 2
    let D := dummyAdversary 2 (JucRoutedQ 2) JucRoutedR
    let F := (fsig.multiSession (Fin 2)).toProtocol
    let Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucRoutedQ 2) JucRoutedR := fun _ z => (fun r => decide (P.reply r = z)) <$>
      ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inr (Sum.inr SigBackQ.pollKeyGen))))
    let draw : Sampler := fun _ => pure [true]
    let R f κ z := exec (ucTypedPushSystem (jucSigProtocol 2) D C Z κ) z f
    UC.Computational.Close (R 7) (fun κ z => exec (ucTypedPushSystem F (jucSigSim 2) C Z κ) z 7) ∧
      UC.Computational.Close (R 7)
        (fun κ z => exec (ucTypedPushSystem F (compSim (jucSigSim 2) D) C Z κ) z 7) ∧
      IsPPT encBool (R 5) ∧
      ∃ r : RuntimeBudget, (jucSigExecCutRuntimeTarget 2 P).tester 0 r (jucSigSim 2) C Z draw ∧
        (jucSigExecCutRuntimeTarget 2 P).tester 0 r (compSim (jucSigSim 2) D) C Z draw := by
  intro P D F Z draw R
  let iE := WordInterface.exec (jucPartyPort 2) P
  let qp : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2 :=
    .inr (.inr (.inr (.inr .pollKeyGen)))
  have haux : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by fun_prop
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam) (query := fun _ => qp)
    (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)
  have hZ : Z.IsPPT (jucPartyPort 2) P :=
    (hq.map_with (f := fun e w => decide (w = e.aux))
      ((ComputableInPolyTime.snd _ _).decide_eq' (haux.comp (.fst _ _)))).congr fun e _ o s =>
      congrArg (fun p => ProbOracleComp.runWith o p s) <| by
        simp only [Z, qp, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
          ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
        rfl
  let B0 := iE.requestCost (.inr qp)
  have hcost : ∀ κ z, OracleComp.IsCostBounded iE.requestCost (Z κ z) B0 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  have hZc : (jucSigExecCutSource 2 P).tester D C Z := ⟨fun _ => B0, .const _, hcost⟩
  have hZe : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hf7 : ucPullBridgeFuel 1 (jucSigSimBudget 2 C) ≤ 7 := by
    dsimp only [ucPullBridgeFuel, jucSigSimBudget]
    split_ifs <;> omega
  have hD : (jucSigExecCutSource 2 P).Eligible P D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, jucSigAdversaryAdmissible_dummy 2⟩
  have hId := fun _ : ℕ => Machine.isExtQueryBounded_id (netSpec (JucRoutedQ 2) JucRoutedR)
  obtain ⟨sched, _, hle, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ
    (ComputableInPolyTime.const [true]).isPPTOn (fun _ => 0) (.const 0)
  obtain ⟨_, _, _, hcd⟩ := jucSig_execCut_dummy_typedPush_close 2 C Z ⟨hZ, hZc⟩
  obtain ⟨_, _, hcg⟩ := jucSig_execCut_typedPush_close 2 P hD C Z ⟨hZ, hZc⟩
    (fuel := fun _ _ => 7) hZe hId (fun _ _ => (Nat.one_mul _).symm ▸ hf7)
  obtain ⟨_, htd, _⟩ := jucSig_execCut_dummy_typedPush_concrete 2 C Z 0 (sched 0) draw
    ⟨hZc, hle 0, hrun 0⟩ (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 7)
    (fun z _ => hZe 0 z) (fun _ _ => by decide) (fun _ _ => hf7)
  obtain ⟨_, htg, _⟩ := jucSig_execCut_typedPush_concrete 2 P hD C Z 0 (sched 0) draw
    ⟨hZc, hle 0, hrun 0⟩ (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 7)
    (fun z _ => hZe 0 z) (hId 0) (fun _ _ => by decide) (fun _ _ => (Nat.one_mul _).symm ▸ hf7)
  exact ⟨hcd hZe (fun _ _ => hf7), hcg, (isPPT_exec_jucSig_typedPush_of_cost 2 hD.1
    (adversaryRequestCostBounded_dummyAdversary 2 P) C hZ ⟨fun _ => B0, .const B0, hcost⟩ hZe hId
    (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 7) (fun _ _ => by decide)
    (fun _ _ => (Nat.one_mul _).symm ▸ hf7)).1, ⟨sched 0, htd, htg⟩⟩

-- Witness 3: fuel sharpness (`4` vs `5`) and two-sided `ucWithinCalls` refutation at `ε = 1 / 2`.
private example :
    let Zp := jucSigRepeatEnv 2 (.inr (.inr (.inr .pollSign))) 1
    let D := dummyAdversary 2 (JucRoutedQ 2) JucRoutedR
    let F := (fsig.multiSession (Fin 2)).toProtocol
    let Sr := ucTypedPushSystem (jucSigProtocol 2) D ∅ Zp 0
    let Si := ucTypedPushSystem F (jucSigSim 2) ∅ Zp 0
    Game.succProbability (typedPushTimeoutGame Sr [] 4) = 1 ∧
      Game.advantage (typedPushGame Sr [] 4) (typedPushGame Si [] 4) = 1 ∧
      Game.advantage (typedPushGame Sr [] 5) (typedPushGame Si [] 5) = 0 ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame (jucSigProtocol 2) D fun _ _ => 4)
        (ucTypedPushGame F (jucSigSim 2) fun _ _ => 4) ucWithinCalls (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame (jucSigProtocol 2) D fun _ _ => 5)
        (ucTypedPushGame F (jucSigSim 2) fun _ _ => 4) ucWithinCalls (fun _ _ => 1 / 2) := by
  intro Zp D F Sr Si
  generalize h4 : (4 : ℕ) = f4, h5 : (5 : ℕ) = f5
  obtain ⟨hRlt, _, _, _, ha1, ha0⟩ := jucSig_typedPush_fuel_sharpness 2 ∅ 0 [] 1
  refine ⟨?_, ha1 f4 (show 3 ≤ f4 by omega) (show f4 < 5 by omega),
    (show ucPullBridgeFuel 1 1 = f5 from h5) ▸ ha0,
    not_jucSig_typedPush_indistinguishableWithin_of_lt_fuel 2 (κ := 0) (bZ := 1) (z := [])
      (.inl ⟨show f4 < 5 by omega, show 3 ≤ f4 by omega⟩) (by norm_num),
    not_jucSig_typedPush_indistinguishableWithin_of_lt_fuel 2 (κ := 0) (bZ := 1) (z := [])
      (.inr ⟨show 5 ≤ f5 by omega, show f4 < 5 by omega⟩) (by norm_num)⟩
  rw [Game.succProbability, eval_typedPushTimeoutGame_true,
    show (run Sr [] f4).eval = PMF.pure none from hRlt f4 (show f4 < 5 by omega),
    PMF.pure_apply, ite_eq_left rfl, ENNReal.toNNReal_one]

end Cslib.Crypto.Protocols.UC.TypedPush

end
