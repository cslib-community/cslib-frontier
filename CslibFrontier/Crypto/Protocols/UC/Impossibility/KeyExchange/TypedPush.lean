/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.KeyExchange
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Typed-Push Lift of Plain-Model UC Key Exchange MITM Impossibility

This module lifts the plain-model unauthenticated key-exchange MITM impossibility and concrete
quantitative trade-offs of `CslibFrontier/Crypto/Protocols/UC/Impossibility/KeyExchange.lean`
into the statically typed single-token push runtime `UC.TypedPush` via the pull-to-push bridge
`ucTypedPushGame` (`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`,
`PullBridge.lean`, and `PullBridgeConcrete.lean`).

## Model and scope

Every theorem here quantifies over pull-embedded typed-push executions (`ucTypedPushSystem`,
built from `ucEnvComp`, `ucAdvComp`, and `ucProtoComp`) equipped with explicit sufficient scheduler
step budgets `ucPullBridgeFuel bZ tA`:
- `mitmImpersonateRealFuel len t := ucPullBridgeFuel (2 * t + len * (t + 1) + 1) 1`
- `mitmImpersonateIdealFuel len t tS := ucPullBridgeFuel (2 * t + len * (t + 1) + 1) tS`
- `mitmSplitRealFuel len t := ucPullBridgeFuel (4 * t + 2 * len * (t + 1) + 2) 1`
- `mitmSplitIdealFuel len t tS := ucPullBridgeFuel (4 * t + 2 * len * (t + 1) + 2) tS`

These results are original library theorems (no cited external theorem). Because `ucTypedPushGame`
embeds `UC.Protocol` through `UC.corruptRouter`, the lift does not claim impossibility against
arbitrary native `PushComponent` adversaries or environments outside the pull-bridge embedding.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.mitmImpersonateRealFuel`,
  `Cslib.Crypto.Protocols.UC.TypedPush.mitmImpersonateIdealFuel`,
  `Cslib.Crypto.Protocols.UC.TypedPush.mitmSplitRealFuel`,
  `Cslib.Crypto.Protocols.UC.TypedPush.mitmSplitIdealFuel`: sufficient typed-push scheduler step
  budgets for active impersonation and two-session MITM disagreement against `dummyAdversary` and
  a `tS`-call-bounded simulator `S`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_real_mitmImpersonate_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_fke_mitmImpersonate_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_real_mitmSplit_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_fke_mitmSplit_eq`: exact pull-to-push game
  identities (and `PMF.pure false` for ideal two-session disagreement).
* `Cslib.Crypto.Protocols.UC.TypedPush.agreeProb_le_add_typedPush_advantage_mitmImpersonate`,
  `agreeProb_le_of_typedPush_indistinguishableWithin_mitmImpersonate`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_fke`:
  typed-push active-impersonation quantitative bounds and concrete impossibility.
* `Cslib.Crypto.Protocols.UC.TypedPush.agreeProb_sq_le_coll_add_typedPush_advantage_mitmSplit`,
  `agreeProb_sq_le_coll_add_of_typedPush_indistinguishableWithin_mitmSplit`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_indistinguishableWithin_fke_of_coll`:
  typed-push two-session MITM disagreement quantitative bounds and concrete impossibility (holding
  for every `keyGen` and `dom`).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Sufficient scheduler fuels for the MITM environments -/

/-- Sufficient typed-push scheduler fuel for `mitmImpersonateEnv` against `dummyAdversary`
(per-activation external query bound `1`). -/
def mitmImpersonateRealFuel (len t : ℕ) : ℕ :=
  ucPullBridgeFuel (2 * t + len * (t + 1) + 1) 1

/-- Sufficient typed-push scheduler fuel for `mitmImpersonateEnv` against a `tS`-bounded
simulator `S`. -/
def mitmImpersonateIdealFuel (len t tS : ℕ) : ℕ :=
  ucPullBridgeFuel (2 * t + len * (t + 1) + 1) tS

/-- Sufficient typed-push scheduler fuel for `mitmSplitEnv` against `dummyAdversary`
(per-activation external query bound `1`). -/
def mitmSplitRealFuel (len t : ℕ) : ℕ :=
  ucPullBridgeFuel (4 * t + 2 * len * (t + 1) + 2) 1

/-- Sufficient typed-push scheduler fuel for `mitmSplitEnv` against a `tS`-bounded simulator `S`. -/
def mitmSplitIdealFuel (len t tS : ℕ) : ℕ :=
  ucPullBridgeFuel (4 * t + 2 * len * (t + 1) + 2) tS

private theorem extQueryBounded_of_total {α : Type} {ι : Type} {spec : ι → Type}
    {m : ProbOracleComp spec α} {b : ℕ} (hm : OracleComp.IsQueryBounded m b) :
    ProbOracleComp.IsQueryBounded m b :=
  hm.of_le fun q => by cases q <;> simp

private theorem extQueryBounded_dummy {Msg : Type} (κ : ℕ) (C : Finset (Fin 2)) :
    ∀ q s, ProbOracleComp.IsQueryBounded
      (((dummyAdversary 2 (PlainKeNetQ Msg) (PlainKeNetR Msg) κ C).handle q).run s) 1 :=
  fun q s => extQueryBounded_of_total ((Machine.isBounded_id _).2 q s)

/-! ### Exact pull-to-push equalities for both MITM tests -/

section PullPushIdentities

variable {Msg : Type}

/-- Pointwise typed-push equality for `mitmImpersonateEnv` in the real world (`C = empty`,
`dummyAdversary`), matching `honestAgreeDist`. -/
theorem ucTypedPushGame_real_mitmImpersonate_eq {π : PlainKeProtocol Msg}
    {sched : List RelayStep} {κ t : ℕ} {fuel₁ : ℕ → List Bool → ℕ} (z : List Bool)
    (hπ : π.IsBounded κ t) (hf₁ : mitmImpersonateRealFuel sched.length t ≤ fuel₁ κ z) :
    ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁
      ⟨∅, mitmImpersonateEnv π sched, z⟩ κ = (honestAgreeDist π κ sched).eval := by
  rw [ucTypedPushGame_eq_ucGame _ _ _
    (extQueryBounded_of_total (isQueryBounded_mitmImpersonateEnv hπ sched z))
    (extQueryBounded_dummy κ ∅) hf₁]
  exact eval_exec_real_mitmImpersonateEnv π sched κ z

/-- Pointwise typed-push equality for `mitmImpersonateEnv` in the ideal world against `fke` and
any `tS`-bounded simulator `S`. -/
theorem ucTypedPushGame_fke_mitmImpersonate_eq {π : PlainKeProtocol Msg}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t tS : ℕ} {fuel₂ : ℕ → List Bool → ℕ} (z : List Bool)
    (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hf₂ : mitmImpersonateIdealFuel sched.length t tS ≤ fuel₂ κ z) :
    ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂
      ⟨∅, mitmImpersonateEnv π sched, z⟩ κ =
      ucGame (fke keyGen dom).toProtocol S ⟨∅, mitmImpersonateEnv π sched, z⟩ κ :=
  ucTypedPushGame_eq_ucGame _ _ _
    (extQueryBounded_of_total (isQueryBounded_mitmImpersonateEnv hπ sched z))
    (fun q s => extQueryBounded_of_total (hS.2 q s)) hf₂

/-- Pointwise typed-push equality for `mitmSplitEnv` in the real world (`C = empty`,
`dummyAdversary`). -/
theorem ucTypedPushGame_real_mitmSplit_eq {π : PlainKeProtocol Msg}
    {sched : List RelayStep} {κ t : ℕ} {fuel₁ : ℕ → List Bool → ℕ} (z : List Bool)
    (hπ : π.IsBounded κ t) (hf₁ : mitmSplitRealFuel sched.length t ≤ fuel₁ κ z) :
    ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁
      ⟨∅, mitmSplitEnv π sched, z⟩ κ =
      ucGame π.toProtocol (dummyAdversary 2 _ _) ⟨∅, mitmSplitEnv π sched, z⟩ κ :=
  ucTypedPushGame_eq_ucGame _ _ _
    (extQueryBounded_of_total (isQueryBounded_mitmSplitEnv hπ sched z))
    (extQueryBounded_dummy κ ∅) hf₁

/-- Pointwise typed-push equality for `mitmSplitEnv` in the ideal world against `fke` and any
`tS`-bounded simulator `S`: identically `PMF.pure false`. -/
theorem ucTypedPushGame_fke_mitmSplit_eq {π : PlainKeProtocol Msg}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t tS : ℕ} {fuel₂ : ℕ → List Bool → ℕ} (z : List Bool)
    (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hf₂ : mitmSplitIdealFuel sched.length t tS ≤ fuel₂ κ z) :
    ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂
      ⟨∅, mitmSplitEnv π sched, z⟩ κ = PMF.pure false := by
  rw [ucTypedPushGame_eq_ucGame _ _ _
    (extQueryBounded_of_total (isQueryBounded_mitmSplitEnv hπ sched z))
    (fun q s => extQueryBounded_of_total (hS.2 q s)) hf₂]
  exact eval_exec_fke_mitmSplitEnv_eq_pure_false π keyGen dom S sched κ z

/-! ### Typed-push quantitative MITM trade-offs and concrete impossibility -/

/-- **Typed-push active-impersonation quantitative trade-off:** at sufficient scheduler fuels,
`agreeProb <= mu + Game.advantage (ucTypedPushGame real) (ucTypedPushGame fke)`. -/
theorem agreeProb_le_add_typedPush_advantage_mitmImpersonate {π : PlainKeProtocol Msg}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t tS : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (z : List Bool)
    {μ : ℝ≥0} (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hμ : ∀ k, (keyGen κ).eval k ≤ μ)
    (hf₁ : mitmImpersonateRealFuel sched.length t ≤ fuel₁ κ z)
    (hf₂ : mitmImpersonateIdealFuel sched.length t tS ≤ fuel₂ κ z) :
    agreeProb π κ sched ≤
      μ + Game.advantage
        (ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁
          ⟨∅, mitmImpersonateEnv π sched, z⟩ κ)
        (ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂
          ⟨∅, mitmImpersonateEnv π sched, z⟩ κ) := by
  rw [ucTypedPushGame_real_mitmImpersonate_eq z hπ hf₁,
    ucTypedPushGame_fke_mitmImpersonate_eq keyGen dom z hπ hS hf₂,
    ← eval_exec_real_mitmImpersonateEnv π sched κ z]
  exact agreeProb_le_add_advantage_mitmImpersonate π keyGen dom S sched κ z hμ

/-- **Typed-push concrete `Game.IndistinguishableWithin` impersonation lower bound** over arbitrary
`{Resource : Type*}` and `Within` admitting `mitmImpersonateEnv`. -/
theorem agreeProb_le_of_typedPush_indistinguishableWithin_mitmImpersonate {Resource : Type*}
    {π : PlainKeProtocol Msg} {keyGen : ℕ → ProbComp (List Bool)}
    {dom : ℕ → List Bool → Bool}
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {Within : ℕ → Resource →
      UCTest 2 Unit (List Bool) (PlainKeNetQ Msg) (PlainKeNetR Msg) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {sched : List RelayStep} {κ t tS : ℕ} {r : Resource} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (z : List Bool) {μ : ℝ≥0}
    (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hμ : ∀ k, (keyGen κ).eval k ≤ μ)
    (hf₁ : mitmImpersonateRealFuel sched.length t ≤ fuel₁ κ z)
    (hf₂ : mitmImpersonateIdealFuel sched.length t tS ≤ fuel₂ κ z)
    (hw : Within κ r ⟨∅, mitmImpersonateEnv π sched, z⟩)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂) Within ε) :
    agreeProb π κ sched ≤ μ + ε κ r :=
  (agreeProb_le_add_typedPush_advantage_mitmImpersonate keyGen dom z hπ hS hμ hf₁ hf₂).trans
    (add_le_add le_rfl (hInd κ r ⟨∅, mitmImpersonateEnv π sched, z⟩ hw))

/-- **Concrete typed-push impossibility (impersonation):** no `tS`-bounded simulator achieves
`Game.IndistinguishableWithin` under `ucWithinCalls` with error `eps` whenever
`mu + eps kappa (2 * t + sched.length * (t + 1) + 1) < agreeProb`. -/
theorem not_typedPush_indistinguishableWithin_fke {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t tS : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    {ε : ℕ → ℕ → ℝ≥0} {μ : ℝ≥0}
    (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hμ : ∀ k, (keyGen κ).eval k ≤ μ)
    (hf₁ : mitmImpersonateRealFuel sched.length t ≤ fuel₁ κ [])
    (hf₂ : mitmImpersonateIdealFuel sched.length t tS ≤ fuel₂ κ [])
    (hgap : μ + ε κ (2 * t + sched.length * (t + 1) + 1) < agreeProb π κ sched) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂) ucWithinCalls ε :=
  fun hInd => not_lt_of_ge
    (agreeProb_le_of_typedPush_indistinguishableWithin_mitmImpersonate [] hπ hS hμ hf₁ hf₂
      (isQueryBounded_mitmImpersonateEnv hπ sched []) hInd) hgap

/-- **Typed-push two-session MITM quantitative trade-off (independent of `keyGen` and `dom`):** at
sufficient scheduler fuels,
`agreeProb ^ 2 <= agreeCollProb + Game.advantage (ucTypedPushGame real) (ucTypedPushGame fke)`. -/
theorem agreeProb_sq_le_coll_add_typedPush_advantage_mitmSplit {π : PlainKeProtocol Msg}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t tS : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ} (z : List Bool)
    (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hf₁ : mitmSplitRealFuel sched.length t ≤ fuel₁ κ z)
    (hf₂ : mitmSplitIdealFuel sched.length t tS ≤ fuel₂ κ z) :
    agreeProb π κ sched ^ 2 ≤
      agreeCollProb π κ sched + Game.advantage
        (ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁
          ⟨∅, mitmSplitEnv π sched, z⟩ κ)
        (ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂
          ⟨∅, mitmSplitEnv π sched, z⟩ κ) := by
  rw [ucTypedPushGame_real_mitmSplit_eq z hπ hf₁,
    ucTypedPushGame_fke_mitmSplit_eq keyGen dom z hπ hS hf₂,
    ← eval_exec_fke_mitmSplitEnv_eq_pure_false π keyGen dom S sched κ z]
  exact agreeProb_sq_le_coll_add_advantage_mitmSplit π keyGen dom S sched κ z

/-- **Typed-push concrete `Game.IndistinguishableWithin` two-session MITM lower bound** over
arbitrary `{Resource : Type*}` and `Within` admitting `mitmSplitEnv`. -/
theorem agreeProb_sq_le_coll_add_of_typedPush_indistinguishableWithin_mitmSplit {Resource : Type*}
    {π : PlainKeProtocol Msg} {keyGen : ℕ → ProbComp (List Bool)}
    {dom : ℕ → List Bool → Bool}
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {Within : ℕ → Resource →
      UCTest 2 Unit (List Bool) (PlainKeNetQ Msg) (PlainKeNetR Msg) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {sched : List RelayStep} {κ t tS : ℕ} {r : Resource} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (z : List Bool)
    (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hf₁ : mitmSplitRealFuel sched.length t ≤ fuel₁ κ z)
    (hf₂ : mitmSplitIdealFuel sched.length t tS ≤ fuel₂ κ z)
    (hw : Within κ r ⟨∅, mitmSplitEnv π sched, z⟩)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂) Within ε) :
    agreeProb π κ sched ^ 2 ≤ agreeCollProb π κ sched + ε κ r :=
  (agreeProb_sq_le_coll_add_typedPush_advantage_mitmSplit keyGen dom z hπ hS hf₁ hf₂).trans
    (add_le_add le_rfl (hInd κ r ⟨∅, mitmSplitEnv π sched, z⟩ hw))

/-- **Concrete typed-push impossibility (two-session MITM disagreement, any `keyGen`).** -/
theorem not_typedPush_indistinguishableWithin_fke_of_coll {π : PlainKeProtocol Msg}
    {keyGen : ℕ → ProbComp (List Bool)} {dom : ℕ → List Bool → Bool}
    {S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
      (PlainKeNetQ Msg) (PlainKeNetR Msg)}
    {sched : List RelayStep} {κ t tS : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    {ε : ℕ → ℕ → ℝ≥0}
    (hπ : π.IsBounded κ t) (hS : (S κ ∅).IsBounded tS)
    (hf₁ : mitmSplitRealFuel sched.length t ≤ fuel₁ κ [])
    (hf₂ : mitmSplitIdealFuel sched.length t tS ≤ fuel₂ κ [])
    (hgap : agreeCollProb π κ sched + ε κ (4 * t + 2 * sched.length * (t + 1) + 2) <
      agreeProb π κ sched ^ 2) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame π.toProtocol (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame (fke keyGen dom).toProtocol S fuel₂) ucWithinCalls ε :=
  fun hInd => not_lt_of_ge
    (agreeProb_sq_le_coll_add_of_typedPush_indistinguishableWithin_mitmSplit [] hπ hS hf₁ hf₂
      (isQueryBounded_mitmSplitEnv hπ sched []) hInd) hgap

end PullPushIdentities

/-! ### Closed non-vacuous typed-push witnesses -/

private noncomputable def pushToyParty0 : PlainKeParty Bool where
  State := Option Bool
  init _ := return none
  onInput _
    | none => do
      let b ← ProbComp.uniform Bool
      return (some [b], some b, some b)
    | some b => return (some [b], none, some b)
  onDeliver _ _ s := return (s.map fun b => [b], none, s)

private def pushToyParty1 : PlainKeParty Bool where
  State := Option Bool
  init _ := return none
  onInput _ s := return (s.map fun b => [b], none, s)
  onDeliver _ b _ := return (some [b], none, some b)

private noncomputable def pushToyKe : PlainKeProtocol Bool := ⟨pushToyParty0, pushToyParty1⟩

private def pushToySched : List RelayStep := [.input 0, .relay 0]

private theorem pushToyKe_isBounded (κ : ℕ) : pushToyKe.IsBounded κ 1 := by
  refine ⟨⟨.pure _ 1, fun s => ?_, fun _ _ => .pure _ 1⟩,
    ⟨.pure _ 1, fun _ => .pure _ 1, fun _ _ => .pure _ 1⟩⟩
  cases s with
  | none => exact (OracleComp.IsCostBounded.query _).bind_pure
  | some _ => exact .pure _ 1

private theorem pushToyKe_honestKeyLaw (κ : ℕ) :
    (honestKeyLaw pushToyKe κ pushToySched).eval =
      (ProbComp.uniform Bool).eval.map (fun b => some [b]) := by
  uc_norm [honestKeyLaw, honestSession, honestRunFrom, honestStep, pushToyKe, pushToySched,
    pushToyParty0, pushToyParty1, PlainKeParty.stepInput, PlainKeParty.stepDeliver,
    PlainKeParty.popPending]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  simp [agreedKeyOf]

private theorem pushToyKe_agreeProb (κ : ℕ) : agreeProb pushToyKe κ pushToySched = 1 := by
  rw [agreeProb, honestAgreeDist, ProbComp.eval_map, pushToyKe_honestKeyLaw, PMF.map_comp,
    Game.succProbability, PMF.map_apply, tsum_eq_add_tsum_ite true]
  simp [Function.comp, ENNReal.inv_two_add_inv_two]

private theorem pushToyKe_agreeCollProb_le (κ : ℕ) :
    agreeCollProb pushToyKe κ pushToySched ≤ (2 : ℝ≥0)⁻¹ := by
  refine agreeCollProb_le_of_eval_le pushToyKe κ pushToySched fun k => ?_
  rw [pushToyKe_honestKeyLaw, PMF.map_apply]
  cases k with
  | nil => simp
  | cons b bs =>
    cases bs with
    | cons _ _ => simp
    | nil =>
      rw [tsum_eq_single b]
      · simp
      · intro b' hb'
        simp [hb'.symm]

/-- Closed witness refuting typed-push `Game.IndistinguishableWithin` with error `< 1/2` via
`not_typedPush_indistinguishableWithin_fke_of_coll`, even for constant `keyGen`. -/
private example (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
    (PlainKeNetQ Bool) (PlainKeNetR Bool)) {tS : ℕ} (hS : (S 0 ∅).IsBounded tS) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame pushToyKe.toProtocol (dummyAdversary 2 _ _)
        (fun _ _ => mitmSplitRealFuel pushToySched.length 1))
      (ucTypedPushGame (fke (fun _ => pure []) (fun _ _ => true)).toProtocol S
        (fun _ _ => mitmSplitIdealFuel pushToySched.length 1 tS))
      ucWithinCalls (fun _ _ => (4 : ℝ≥0)⁻¹) := by
  refine not_typedPush_indistinguishableWithin_fke_of_coll (κ := 0) (pushToyKe_isBounded 0) hS
    le_rfl le_rfl ?_
  rw [pushToyKe_agreeProb]
  have hcoll := pushToyKe_agreeCollProb_le 0
  calc
    agreeCollProb pushToyKe 0 pushToySched + (4 : ℝ≥0)⁻¹ ≤ (2 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ :=
      add_le_add hcoll le_rfl
    _ < 1 ^ 2 := by norm_num

/-- Closed witness refuting typed-push `Game.IndistinguishableWithin` with error `< 1/2` via
`not_typedPush_indistinguishableWithin_fke` against uniform-bit `fke`. -/
private example (S : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool)
    (PlainKeNetQ Bool) (PlainKeNetR Bool)) {tS : ℕ} (hS : (S 0 ∅).IsBounded tS) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame pushToyKe.toProtocol (dummyAdversary 2 _ _)
        (fun _ _ => mitmImpersonateRealFuel pushToySched.length 1))
      (ucTypedPushGame
        (fke (fun _ => (fun b => [b]) <$> ProbComp.uniform Bool) (fun _ _ => true)).toProtocol S
        (fun _ _ => mitmImpersonateIdealFuel pushToySched.length 1 tS))
      ucWithinCalls (fun _ _ => (4 : ℝ≥0)⁻¹) := by
  refine not_typedPush_indistinguishableWithin_fke (κ := 0) (pushToyKe_isBounded 0) hS
    (μ := (2 : ℝ≥0)⁻¹) (fun k => ?_) le_rfl le_rfl ?_
  · rw [ProbComp.eval_map, PMF.map_apply]
    cases k with
    | nil => simp
    | cons b bs =>
      cases bs with
      | cons _ _ => simp
      | nil =>
        rw [tsum_eq_single b]
        · simp
        · intro b' hb'
          simp [hb'.symm]
  · rw [pushToyKe_agreeProb]
    norm_num

end Cslib.Crypto.Protocols.UC.TypedPush
