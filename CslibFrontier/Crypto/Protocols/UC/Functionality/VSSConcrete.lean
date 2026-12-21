/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VSS
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Pointwise deal-phase privacy for `fvss`

Original library infrastructure (no cited theorem) refining the deal-phase privacy theorem
`fvss_deal_privacy` of `fvss` (`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`,
background in `[Canetti2020]`) to executions against an arbitrary adversary and to concrete
`Game.IndistinguishableWithin` bounds.

All statements live in the static-corruption, pull-based, call-bounded statistical UC execution
model (`Execution.lean`): `ucGame` tests carry a corruption set, an environment, and an auxiliary
input, and local computation is unbounded.

The pointwise core is `fvss_dealPrivacy_eq`: for every adversary and every environment whose run
at the chosen `(κ, z)` satisfies `NoHonestOpenReq C`, the post-deal functionality `fvssAfterDeal`
gives the same execution for dealer submissions with equal leakage. `QueriesSatisfy` constrains
every syntactic continuation of the program tree, not only reachable ones. The query condition is
transported through `liftAdversary` by `queriesSatisfy_liftAdversary_runFrom` (`Execution.lean`).
`exec_fvss_dealEnv_eq` reduces an explicit `.deal` prefix to this core for an honest dealer, while
for a corrupt dealer the prefix is discarded and the executions coincide for arbitrary secrets.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fvssAfterDeal`: `fvss` initialized right after the dealer's
  submission.
* `Cslib.Crypto.Protocols.UC.vssDealEnv`: deal-phase challenge environment with an explicit
  `.deal` prefix.

## Main results

* `Cslib.Crypto.Protocols.UC.fvss_dealPrivacy_eq`,
  `Cslib.Crypto.Protocols.UC.fvssAfterDeal_indistinguishableWithin`: pointwise and `0`-advantage
  deal privacy of the preloaded functionality against every adversary.
* `Cslib.Crypto.Protocols.UC.exec_fvss_dealEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fvss_dealPrivacy_indistinguishableWithin`: the same for the explicitly
  prefixed executions, including the corrupt-dealer case.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Post-deal `fvss` functionality, initialized right after dealer `dealer` submits `s`. -/
@[expose] def fvssAfterDeal (n : ℕ) (dealer : Fin n) (S L : Type) (leak : S → L) (s : S) :
    IdealFunctionality n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) :=
  { fvss n dealer S L leak with
    init := fun _ C => pure (VSSState.onInput dealer dealer (.deal s) { corrupt := C }).2 }

/-- Deal-phase challenge environment: `dealer` submits `s κ`, then `body κ z` interacts. -/
@[expose] def vssDealEnv {n : ℕ} {S AdvQ AdvR : Type} (dealer : Fin n) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) :
    Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR :=
  fun κ z => do
    let _ ← queryParty dealer (.deal (s κ))
    body κ z

private theorem queriesSatisfy_absorbAdversary_noHonestOpenReq {n : ℕ} {S L AdvQ AdvR : Type}
    (C : Finset (Fin n))
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (Z κ z)) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (absorbAdversary C A Z κ z) := by
  dsimp only [absorbAdversary, Machine.link]
  refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun s => ?_
  rw [← bind_pure_comp Prod.fst]
  refine OracleComp.QueriesSatisfy.bind ?_ fun _ => OracleComp.QueriesSatisfy.pure _
  exact queriesSatisfy_liftAdversary_runFrom (A κ C) (Q := NoHonestOpenReq C)
    (fun ⟨i, x⟩ h => by cases x <;> trivial) (fun _ => trivial) (Z κ z) hZ s

private theorem exec_fvssAfterDeal_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n)
    (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ)
    (z : List Bool) (s : S) :
    exec (fvssAfterDeal n dealer S L leak s).toProtocol A C Z κ z =
      Machine.closeProgram (Prod.fst <$>
        (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).runFrom
          (absorbAdversary C A Z κ z)
          (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s)).2) := by
  have hinit : (corruptRouter C ((fvssAfterDeal n dealer S L leak s).toProtocol κ C)).init =
      pure (({ corrupt := C } : VSSState n S).onInput dealer dealer (.deal s)).2 := rfl
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, hinit]

/-- **Pointwise deal privacy of `fvss`:** for every adversary `A`, corruption set `C`, and
environment `Z` whose syntactic program tree at `(κ, z)` satisfies `NoHonestOpenReq C` (every
syntactic continuation avoids honest `.openReq` queries), post-deal executions (`fvssAfterDeal`)
from dealer submissions with equal leakage coincide. This holds whether or not the dealer is
corrupt, since the submission is already preloaded. -/
theorem fvss_dealPrivacy_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {s₁ s₂ : S} (hleak : leak s₁ = leak s₂)
    (hZ : ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (Z κ z)) :
    exec (fvssAfterDeal n dealer S L leak s₁).toProtocol A C Z κ z =
      exec (fvssAfterDeal n dealer S L leak s₂).toProtocol A C Z κ z := by
  rw [exec_fvssAfterDeal_eq, exec_fvssAfterDeal_eq, fvss_deal_privacy dealer leak κ C hleak _
    (queriesSatisfy_absorbAdversary_noHonestOpenReq C A Z κ z hZ)]

/-- Concrete `0`-advantage deal privacy of the preloaded functionality `fvssAfterDeal` for every
adversary `A` and every test whose syntactic environment program avoids honest `.openReq`
queries. -/
theorem fvssAfterDeal_indistinguishableWithin {n : ℕ} {S L AdvQ AdvR : Type}
    {Resource : Type*} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {s₁ s₂ : S} (hleak : leak s₁ = leak s₂) :
    Game.IndistinguishableWithin
      (ucGame (fvssAfterDeal n dealer S L leak s₁).toProtocol A)
      (ucGame (fvssAfterDeal n dealer S L leak s₂).toProtocol A)
      (fun κ (_ : Resource) test => ProbOracleComp.QueriesSatisfy
        (NoHonestOpenReq test.corrupted) (test.env κ test.aux))
      (fun _ _ => 0) := by
  intro κ _ test hnoOpen
  simp only [ucGame]
  rw [fvss_dealPrivacy_eq dealer leak A test.corrupted test.env κ test.aux hleak hnoOpen,
    Game.advantage_self]

private theorem exec_fvss_dealEnv_eq_afterDeal {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n)
    (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} (hd : dealer ∉ C) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s body) κ z =
      exec (fvssAfterDeal n dealer S L leak (s κ)).toProtocol A C body κ z := by
  have hinit : (corruptRouter C ((fvss n dealer S L leak).toProtocol κ C)).init =
      pure ({ corrupt := C } : VSSState n S) := rfl
  rw [exec_fvssAfterDeal_eq, exec_eq_exec_dummy, exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, vssDealEnv, absorbAdversary, liftAdversary,
    Machine.liftRight, hinit, corruptRouter_handle_inl_of_notMem C _ hd,
    IdealFunctionality.toProtocol, fvss, StateT.run]

private theorem exec_fvss_dealEnv_of_mem {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n)
    (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} (hd : dealer ∈ C) (s : ℕ → S)
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s body) κ z =
      exec (fvss n dealer S L leak).toProtocol A C body κ z := by
  uc_norm [exec, Machine.run, Machine.link, vssDealEnv, execMachine_handle_inl_of_mem _ A κ C hd]

/-- **Deal-phase privacy of `fvss` with an explicit `.deal` prefix:** for every adversary `A`, if
the honest-dealer case has `leak (s₀ κ) = leak (s₁ κ)` and every syntactic continuation of
`body κ z` satisfies `NoHonestOpenReq C`, both challenge executions coincide (via
`fvss_dealPrivacy_eq`). For a corrupt dealer, `corruptRouter` discards the `.deal` prefix without
invoking the adversary, so the executions coincide for arbitrary secrets. -/
theorem exec_fvss_dealEnv_eq {n : ℕ} {S L AdvQ AdvR : Type} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} {s₀ s₁ : ℕ → S}
    (body : Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hbody : ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (body κ z))
    (hleak : dealer ∉ C → leak (s₀ κ) = leak (s₁ κ)) :
    exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s₀ body) κ z =
      exec (fvss n dealer S L leak).toProtocol A C (vssDealEnv dealer s₁ body) κ z := by
  by_cases hd : dealer ∈ C
  · rw [exec_fvss_dealEnv_of_mem dealer leak A hd, exec_fvss_dealEnv_of_mem dealer leak A hd]
  · rw [exec_fvss_dealEnv_eq_afterDeal dealer leak A hd,
      exec_fvss_dealEnv_eq_afterDeal dealer leak A hd]
    exact fvss_dealPrivacy_eq dealer leak A C body κ z (hleak hd) hbody

/-- **Concrete `0`-error deal-phase privacy of `fvss` (`Game.IndistinguishableWithin`):** whenever
the honest-dealer secrets have equal leakage (`dealer ∉ C → leak (s₀ κ) = leak (s₁ κ)`,
automatically true for `fvssHiding`), every admitted body whose syntactic program tree at `(κ, z)`
satisfies `NoHonestOpenReq C` has distinguishing advantage `0` over arbitrary `{Resource}`,
`Within`, and `A`. -/
theorem fvss_dealPrivacy_indistinguishableWithin {n : ℕ} {S L AdvQ AdvR : Type}
    {Resource : Type*} (dealer : Fin n) (leak : S → L)
    (A : ExecAdversary n (VSSInput S) (VSSOutput S) (VSSBackQ n S) (VSSBackR n S L) AdvQ AdvR)
    {C : Finset (Fin n)} {s₀ s₁ : ℕ → S}
    (hleak : ∀ κ, dealer ∉ C → leak (s₀ κ) = leak (s₁ κ))
    (Within : ℕ → Resource → Environment n (VSSInput S) (VSSOutput S) AdvQ AdvR → Prop)
    (z : List Bool)
    (hWithin : ∀ κ r body, Within κ r body →
      ProbOracleComp.QueriesSatisfy (NoHonestOpenReq C) (body κ z)) :
    Game.IndistinguishableWithin
      (fun body => ucGame (fvss n dealer S L leak).toProtocol A ⟨C, vssDealEnv dealer s₀ body, z⟩)
      (fun body => ucGame (fvss n dealer S L leak).toProtocol A ⟨C, vssDealEnv dealer s₁ body, z⟩)
      Within (fun _ _ => 0) :=
  fun κ r body hW => by
    dsimp only [ucGame]
    rw [exec_fvss_dealEnv_eq dealer leak A body κ z (hWithin κ r body hW) (hleak κ)]
    exact (Game.advantage_self _).le

end Cslib.Crypto.Protocols.UC
