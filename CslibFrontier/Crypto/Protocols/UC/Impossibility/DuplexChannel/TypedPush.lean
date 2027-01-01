/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Probability.PMF.Bind

/-!
# `UC.TypedPush` Pull-Bridge Lift for Duplex Channel MITM Impossibility

Lifts the plain-model unauthenticated MITM forgery and substitution bounds of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/DuplexChannel.lean` into `UC.TypedPush` via
`ucTypedPushGame` (`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`).

The real-side equalities use external-query bounds (`Machine.isExtQueryBounded_id` and
`isExtQueryBounded_mitmForgeEnv` / `isExtQueryBounded_mitmTamperEnv`) together with
`ucPullBridgeFuel`. On the ideal side (`fauthDuplex dom`), both `mitmForgeEnv` and `mitmTamperEnv`
evaluate to `PMF.pure false` unconditionally via
`eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false` for every simulator `S` and every
scheduler fuel `fuelI`, with no simulator query bound or fuel hypothesis needed.

Scope: this lifts strictly through the embedded pull-bridge wrappers (`ucAdvComp`, `ucEnvComp`);
arbitrary native `PushComponent` adversaries and environments outside the pull-bridge embedding
are not covered.

## Main results

* `ucTypedPushGame_real_mitmForge_eq`, `ucTypedPushGame_fauthDuplex_mitmForge_eq_pure_false`,
  `deliverProb_le_typedPush_advantage_mitmForge`,
  `deliverProb_le_of_typedPush_indistinguishableWithin_mitmForge`,
  `not_typedPush_indistinguishableWithin_fauthDuplex_forge`,
  `not_typedPush_realizes_fauthDuplex_forge`:
  `UC.TypedPush` forgery bounds and concrete/asymptotic impossibility (all in
  `Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush`).
* `ucTypedPushGame_real_mitmTamper_eq`, `ucTypedPushGame_fauthDuplex_mitmTamper_eq_pure_false`,
  `deliverProb_le_typedPush_advantage_mitmTamper`,
  `deliverProb_le_of_typedPush_indistinguishableWithin_mitmTamper`,
  `not_typedPush_indistinguishableWithin_fauthDuplex_tamper`,
  `not_typedPush_realizes_fauthDuplex_tamper`:
  `UC.TypedPush` substitution bounds and concrete/asymptotic impossibility.
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush

open Polynomial
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal

/-- Adversary type matching `fauthDuplex` and the unauthenticated network interface. -/
public abbrev DuplexAdv (Msg : Type) :=
  ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
    (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
    (RoutedNetR (List Bool) (DuplexNetR Msg))

/-! ### Forgery `UC.TypedPush` bounds and impossibility -/

/-- Exact pull-to-push equality for the real execution of `mitmForgeEnv` using `IsExtQueryBounded`
and `ucPullBridgeFuel`. -/
public theorem ucTypedPushGame_real_mitmForge_eq {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (fuel : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hfuel : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuel κ z) :
    ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuel
        ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ =
      deliverGame P dir (inp κ) (w κ) κ := by
  rw [ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuel
    (isExtQueryBounded_mitmForgeEnv P dir inp w κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_real_mitmForgeEnv P dir inp w κ z

/-- Unconditional ideal-world `PMF.pure false` law for `mitmForgeEnv` in `UC.TypedPush`, holding
for every domain `dom`, simulator `S`, scheduler fuel `fuelI`, `kappa`, and `z`. -/
public theorem ucTypedPushGame_fauthDuplex_mitmForge_eq_pure_false {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) :
    ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ = PMF.pure false :=
  eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false
    (fauthDuplex dom).toProtocol S ∅ (mitmForgeEnv P dir inp w) κ z
    (eval_exec_fauthDuplex_mitmForgeEnv_eq_pure_false dom P dir inp w S κ z) (fuelI κ z)

/-- Quantitative `UC.TypedPush` advantage bound from `mitmForgeEnv` (no simulator query bound or
ideal-side fuel hypothesis). -/
public theorem deliverProb_le_typedPush_advantage_mitmForge {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ z) :
    deliverProb P dir (inp κ) (w κ) κ ≤
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ)
        (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
          ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ) := by
  have h := Game.succProbability_le_add_of_advantage_le
    (g₀ := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
      ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ)
    (g₁ := ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
      ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ) le_rfl
  rw [show Game.succProbability (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ) = 0 by
      rw [ucTypedPushGame_fauthDuplex_mitmForge_eq_pure_false dom P dir inp w S fuelI κ z,
        Game.succProbability_pure_false], zero_add] at h
  rw [deliverProb, ← ucTypedPushGame_real_mitmForge_eq P dir inp w fuelR κ z hfuelR]
  exact h

/-- Concrete `Game.IndistinguishableWithin` bound for `ucTypedPushGame` from `mitmForgeEnv`. -/
public theorem deliverProb_le_of_typedPush_indistinguishableWithin_mitmForge {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmForgeEnv P dir inp w, z⟩)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε) :
    deliverProb P dir (inp κ) (w κ) κ ≤ ε κ r :=
  (deliverProb_le_typedPush_advantage_mitmForge dom P dir inp w S fuelR fuelI κ z hfuelR).trans
    (hInd κ r _ hW)

/-- Concrete `UC.TypedPush` forgery impossibility against `fauthDuplex dom`. -/
public theorem not_typedPush_indistinguishableWithin_fauthDuplex_forge {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmForgeEnv P dir inp w, z⟩)
    (hgap : ε κ r < deliverProb P dir (inp κ) (w κ) κ) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε :=
  fun hInd => not_lt_of_ge
    (deliverProb_le_of_typedPush_indistinguishableWithin_mitmForge
      dom P dir inp w S fuelR fuelI z hfuelR hW hInd)
    hgap

/-- Asymptotic `UC.TypedPush` forgery impossibility using the per-`(C, Z)` quantifier order
(`forall C Z, Z.PolyBounded pZ -> exists eps, Negligible eps /\ ...`), requiring no simulator
query bound or ideal-side fuel hypothesis. -/
public theorem not_typedPush_realizes_fauthDuplex_forge {Msg : Type}
    (dom : ℕ → List Bool → Bool) {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ}
    (hP : ∀ κ, P.IsBounded κ (pP.eval κ)) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfuelR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ [])
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ deliverProb P dir (inp κ) (w κ) κ) :
    ¬ ∃ (S : DuplexAdv Msg), ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv Msg),
      Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
        Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
          (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ε κ := by
  rintro ⟨S, hsim⟩
  obtain ⟨ε, hε_neg, hε⟩ := hsim (pP + Polynomial.C P.sched.length * (pP + 1) + 1)
    ∅ (mitmForgeEnv P dir inp w) (mitmForgeEnv_polyBounded hP inp w)
  obtain ⟨κ, ⟨hκ_complete, hκ_fuel⟩, hκ_lt⟩ := ((hcomplete.and hfuelR).and
    (by simpa only [pow_zero, one_mul] using (hε_neg 0).eventually_lt_const hc)).exists
  exact not_lt_of_ge
    (hκ_complete.trans
      ((deliverProb_le_typedPush_advantage_mitmForge dom P dir inp w S fuelR fuelI κ []
          hκ_fuel).trans
        (hε κ [])))
    hκ_lt

/-! ### Substitution `UC.TypedPush` bounds and impossibility -/

/-- Exact pull-to-push equality for the real execution of `mitmTamperEnv` using
`IsExtQueryBounded` and `ucPullBridgeFuel`. -/
public theorem ucTypedPushGame_real_mitmTamper_eq {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (fuel : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hfuel : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuel κ z) :
    ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuel
        ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ =
      deliverGame P dir (inp κ) (w₁ κ) κ := by
  rw [ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuel
    (isExtQueryBounded_mitmTamperEnv P dir w₀ inp w₁ κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_real_mitmTamperEnv P dir w₀ inp w₁ κ z

private theorem eval_exec_fauthDuplex_mitmTamperEnv_eq_pure_false_of_not_dom {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (κ : ℕ) (z : List Bool) (hdom : dom κ (w₀ κ) = false) :
    (exec (fauthDuplex dom).toProtocol S ∅ (mitmTamperEnv P dir w₀ inp w₁) κ z).eval =
      PMF.pure false := by
  let M := execMachine (fauthDuplex dom).toProtocol S κ ∅
  have hsend (s : M.State) (hs : s.2 = { secParam := κ }) :
      M.runFrom (queryParty dir (.send (w₀ κ))) s = pure (none, s) := by
    have hon : ((fauthDuplex dom).onInput dir (.send (w₀ κ))).run s.2 = pure (none, s.2) := by
      rw [hs]
      fin_cases dir <;>
        simp [fauthDuplex, StateT.run, DuplexState.input, AuthSlot.submit, hdom] <;> rfl
    have hhandle := execMachine_ideal_handle_inl_of_pure (fauthDuplex dom) S κ ∅
      (Finset.notMem_empty dir) (.send (w₀ κ)) s hon
    rw [show (s.1, s.2) = s from rfl] at hhandle
    change M.runFrom (ProbOracleComp.query (.inl (dir, .send (w₀ κ)))) s = _
    rw [Machine.runFrom_query, hhandle]
    rfl
  have heq :
      (exec (fauthDuplex dom).toProtocol S ∅ (mitmTamperEnv P dir w₀ inp w₁) κ z).eval =
        (exec (fauthDuplex dom).toProtocol S ∅ (mitmForgeEnv P dir inp w₁) κ z).eval := by
    change Machine.closeEval (M.link (mitmTamperEnv P dir w₀ inp w₁ κ z)) =
      Machine.closeEval (M.link (mitmForgeEnv P dir inp w₁ κ z))
    simp only [Machine.link, mitmTamperEnv, mitmForgeEnv, Machine.closeEval_bind,
      Machine.closeEval_sample]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    have hs2 : s.2 = { secParam := κ } :=
      mem_support_execMachine_ideal_init_of_pure (F := fauthDuplex dom) (A := S) rfl hs
    simp only [Machine.runFrom_bind, hsend s hs2, pure_bind]
  rw [heq]
  exact eval_exec_fauthDuplex_mitmForgeEnv_eq_pure_false dom P dir inp w₁ S κ z

/-- Unconditional ideal-world `PMF.pure false` law for `mitmTamperEnv` in `UC.TypedPush`, holding
for every domain `dom`, simulator `S`, and scheduler fuel `fuelI` when `w1 kappa != w0 kappa`. -/
public theorem ucTypedPushGame_fauthDuplex_mitmTamper_eq_pure_false {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hne : w₁ κ ≠ w₀ κ) :
    ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ = PMF.pure false := by
  refine eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false
    (fauthDuplex dom).toProtocol S ∅ (mitmTamperEnv P dir w₀ inp w₁) κ z ?_ (fuelI κ z)
  cases hdom : dom κ (w₀ κ) with
  | false =>
    exact eval_exec_fauthDuplex_mitmTamperEnv_eq_pure_false_of_not_dom
      dom P dir w₀ inp w₁ S κ z hdom
  | true =>
    exact eval_exec_fauthDuplex_mitmTamperEnv_eq_pure_false
      dom P dir w₀ inp w₁ S κ z hdom hne

/-- Quantitative `UC.TypedPush` advantage bound from `mitmTamperEnv`. -/
public theorem deliverProb_le_typedPush_advantage_mitmTamper {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hne : w₁ κ ≠ w₀ κ)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ z) :
    deliverProb P dir (inp κ) (w₁ κ) κ ≤
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ)
        (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
          ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ) := by
  have h := Game.succProbability_le_add_of_advantage_le
    (g₀ := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
      ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ)
    (g₁ := ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
      ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ) le_rfl
  rw [show Game.succProbability (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ) = 0 by
      rw [ucTypedPushGame_fauthDuplex_mitmTamper_eq_pure_false
          dom P dir w₀ inp w₁ S fuelI κ z hne,
        Game.succProbability_pure_false], zero_add] at h
  rw [deliverProb, ← ucTypedPushGame_real_mitmTamper_eq P dir w₀ inp w₁ fuelR κ z hfuelR]
  exact h

/-- Concrete `Game.IndistinguishableWithin` bound for `ucTypedPushGame` from `mitmTamperEnv`. -/
public theorem deliverProb_le_of_typedPush_indistinguishableWithin_mitmTamper {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hne : w₁ κ ≠ w₀ κ)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε) :
    deliverProb P dir (inp κ) (w₁ κ) κ ≤ ε κ r :=
  (deliverProb_le_typedPush_advantage_mitmTamper
      dom P dir w₀ inp w₁ S fuelR fuelI κ z hne hfuelR).trans
    (hInd κ r _ hW)

/-- Concrete `UC.TypedPush` substitution impossibility against `fauthDuplex dom`. -/
public theorem not_typedPush_indistinguishableWithin_fauthDuplex_tamper {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hne : w₁ κ ≠ w₀ κ)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩)
    (hgap : ε κ r < deliverProb P dir (inp κ) (w₁ κ) κ) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε :=
  fun hInd => not_lt_of_ge
    (deliverProb_le_of_typedPush_indistinguishableWithin_mitmTamper
      dom P dir w₀ inp w₁ S fuelR fuelI z hne hfuelR hW hInd)
    hgap

/-- Asymptotic `UC.TypedPush` substitution impossibility using the per-`(C, Z)` quantifier order
(`forall C Z, Z.PolyBounded pZ -> exists eps, Negligible eps /\ ...`), requiring no simulator
query bound or ideal-side fuel hypothesis. -/
public theorem not_typedPush_realizes_fauthDuplex_tamper {Msg : Type}
    (dom : ℕ → List Bool → Bool) {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ}
    (hP : ∀ κ, P.IsBounded κ (pP.eval κ)) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfuelR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ [])
    {c : ℝ≥0} (hc : 0 < c)
    (hne : ∀ᶠ κ in Filter.atTop, w₁ κ ≠ w₀ κ)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ deliverProb P dir (inp κ) (w₁ κ) κ) :
    ¬ ∃ (S : DuplexAdv Msg), ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv Msg),
      Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
        Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
          (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ε κ := by
  rintro ⟨S, hsim⟩
  obtain ⟨ε, hε_neg, hε⟩ := hsim (pP + Polynomial.C P.sched.length * (pP + 1) + 2)
    ∅ (mitmTamperEnv P dir w₀ inp w₁) (mitmTamperEnv_polyBounded hP w₀ inp w₁)
  obtain ⟨κ, ⟨⟨hκ_ne, hκ_complete⟩, hκ_fuel⟩, hκ_lt⟩ :=
    (((hne.and hcomplete).and hfuelR).and
      (by simpa only [pow_zero, one_mul] using (hε_neg 0).eventually_lt_const hc)).exists
  exact not_lt_of_ge
    (hκ_complete.trans
      ((deliverProb_le_typedPush_advantage_mitmTamper dom P dir w₀ inp w₁ S fuelR fuelI κ []
          hκ_ne hκ_fuel).trans
        (hε κ [])))
    hκ_lt

/-! ### Non-vacuous concrete `UC.TypedPush` witnesses -/

private def tpTrivialParty : PlainDuplexParty (List Bool) :=
  ⟨Unit, fun _ => pure (),
    fun _ x _ => match x with | .send w => pure (none, some w, ()) | .recv => pure (none, none, ()),
    fun _ m _ => pure (some m, none, ())⟩
private def tpTrivialProtocol (dir : Fin 2) : PlainDuplexProtocol (List Bool) :=
  ⟨tpTrivialParty, tpTrivialParty, [.input dir, .relay dir]⟩
private theorem tpTrivialProtocol_isBounded (dir : Fin 2) (κ : ℕ) :
    (tpTrivialProtocol dir).IsBounded κ 0 := by
  have hp : tpTrivialParty.IsBounded κ 0 := ⟨OracleComp.IsCostBounded.pure _ 0,
    fun x _ => by cases x <;> exact OracleComp.IsCostBounded.pure _ 0,
    fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  exact ⟨hp, hp⟩
private theorem deliverProb_tpTrivialProtocol (dir : Fin 2) (w : List Bool) (κ : ℕ) :
    deliverProb (tpTrivialProtocol dir) dir (duplexInputs dir w) w κ = 1 := by
  rw [deliverProb, Game.succProbability_eq_one_iff]
  have h : honestDuplexRun (tpTrivialProtocol dir) dir (duplexInputs dir w) κ = pure (some w) := by
    fin_cases dir <;> rfl
  simp [deliverGame, h, ProbComp.eval_pure]
private example :
    ∀ (fuelI : ℕ → List Bool → ℕ),
      ¬ ∃ (S : DuplexAdv (List Bool)),
        ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv (List Bool)),
          Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
            Game.advantage
              (ucTypedPushGame (tpTrivialProtocol 0).toProtocol (dummyAdversary 2 _ _)
                (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 0).sched.length + 1) 1)
                ⟨C, Z, z⟩ κ)
              (ucTypedPushGame (fauthDuplex (fun _ _ => true)).toProtocol S
                fuelI ⟨C, Z, z⟩ κ) ≤ ε κ :=
  fun fuelI => not_typedPush_realizes_fauthDuplex_forge (fun _ _ => true) (pP := 0)
    (fun κ => by simpa using tpTrivialProtocol_isBounded 0 κ) 0
    (fun _ => duplexInputs 0 [true]) (fun _ => [true])
    (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 0).sched.length + 1) 1)
    fuelI (Filter.Eventually.of_forall fun _ => le_rfl) zero_lt_one
    (Filter.Eventually.of_forall fun κ => by rw [deliverProb_tpTrivialProtocol])
private example :
    ∀ (fuelI : ℕ → List Bool → ℕ),
      ¬ ∃ (S : DuplexAdv (List Bool)),
        ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv (List Bool)),
          Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
            Game.advantage
              (ucTypedPushGame (tpTrivialProtocol 1).toProtocol (dummyAdversary 2 _ _)
                (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 1).sched.length + 2) 1)
                ⟨C, Z, z⟩ κ)
              (ucTypedPushGame (fauthDuplex (fun _ _ => true)).toProtocol S
                fuelI ⟨C, Z, z⟩ κ) ≤ ε κ :=
  fun fuelI => not_typedPush_realizes_fauthDuplex_tamper (fun _ _ => true) (pP := 0)
    (fun κ => by simpa using tpTrivialProtocol_isBounded 1 κ) 1
    (fun _ => [false]) (fun _ => duplexInputs 1 [true]) (fun _ => [true])
    (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 1).sched.length + 2) 1)
    fuelI (Filter.Eventually.of_forall fun _ => le_rfl) zero_lt_one
    (Filter.Eventually.of_forall fun _ => by decide)
    (Filter.Eventually.of_forall fun κ => by rw [deliverProb_tpTrivialProtocol])
end Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush
