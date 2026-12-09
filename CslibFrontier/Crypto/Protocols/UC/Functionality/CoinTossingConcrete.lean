/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Security Bounds and Separations for `fcoin`

This module is **original library infrastructure** (no cited result entry) characterizing the ideal
single-bit two-party coin-tossing functionality `fcoin`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing`) via unconditional `Game.SuccWithin`
and `Game.IndistinguishableWithin` bounds and sharp minimal-query separations:

* **Two-party agreement (`fcoinMonitor`, `coinAgreementGame`):** `fcoinMonitor false` passively
  monitors `fcoin` without altering execution (`exec_fcoinMonitor_false_eq`). Honest and
  adversarial executions never observe disagreeing coin bits
  (`coinAgreementGame_false_eq_pure_false`, `fcoin_agreement_succWithin` with error `0` for all
  `A`, `C`, `{Resource}`, `Within`, `z`). Setting `equivocate = true` flips party `1`'s coin on
  `.query`, letting `6`-query `coinEquivAttack` force disagreement with probability `1`
  (`succProbability_coinEquivAttack_eq_one`).
* **Bit-flip symmetry (`flipCoinPartyEnv`, `flipCoinAdv`):** Inverting coin outputs on both the
  party and routed-backdoor ports leaves `exec fcoin.toProtocol` identically distributed for every
  `A`, `C : Finset (Fin 2)`, `Z`, `κ`, `z` (`exec_fcoin_bitFlip_eq`,
  `fcoin_bitFlip_indistinguishableWithin`).
* **Pre-delivery `1 / 2` unpredictability (`fcoinWith`, `coinGuessGame`):** When committer `0` is
  honest (`0 ∉ C`, allowing `1 ∈ C`), no adversary or environment can guess `s.coin` before
  `deliver0` with probability above `1 / 2` (`succProbability_coinGuessGame_le_half`,
  `fcoin_guess_succWithin`, tight via `succProbability_coinGuessAttack_unifBool_eq_half`).
  Replacing `unifBool` with a constant `pure b` coin lets `2`-query `coinGuessAttack b` win with
  probability `1` (`succProbability_coinGuessAttack_biased_eq_one`).

## Scope and model conventions

Results live in the static-corruption, pull-port UC model (`#6043`) with unbounded local
computation. Positive theorems hold for arbitrary `{Resource : Type*}` and `Within` without
`IsPPT` or call-budget hypotheses; separation attacks expose exact `succProbability = 1` theorems
so callers refute bounds below `1` directly via `Game.SuccWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.CoinTossMonitorState`,
  `Cslib.Crypto.Protocols.UC.CoinTossMonitorState.input`,
  `Cslib.Crypto.Protocols.UC.fcoinMonitor`,
  `Cslib.Crypto.Protocols.UC.coinAgreementGame`: agreement monitor for `fcoin` and its
  disagreement game.
* `Cslib.Crypto.Protocols.UC.coinEquivAttack`: `6`-query agreement-breaking environment against
  `fcoinMonitor true`.
* `Cslib.Crypto.Protocols.UC.flipCoinOutput`, `Cslib.Crypto.Protocols.UC.flipCoinStatus`,
  `Cslib.Crypto.Protocols.UC.flipCoinNetR`, `Cslib.Crypto.Protocols.UC.flipCoinPartyEnv`,
  `Cslib.Crypto.Protocols.UC.flipCoinAdv`: bit-flip symmetry transforms on `fcoin` ports.
* `Cslib.Crypto.Protocols.UC.fcoinWith`, `Cslib.Crypto.Protocols.UC.coinGuessGame`,
  `Cslib.Crypto.Protocols.UC.coinGuessAttack`: parameterized coin-draw functionality, pre-delivery
  guessing game, and `2`-query guessing strategy.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fcoinMonitor_false_eq`,
  `Cslib.Crypto.Protocols.UC.coinAgreementGame_false_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fcoin_agreement_succWithin`: passive monitor faithfulness and
  unconditional `0`-error agreement across all `A`, `C`, `{Resource : Type*}`, `Within`, `z`.
* `Cslib.Crypto.Protocols.UC.coinEquivAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_coinEquivAttack_eq_one`: `6`-query probability-`1`
  disagreement attack on `fcoinMonitor true`.
* `Cslib.Crypto.Protocols.UC.exec_fcoin_bitFlip_eq`,
  `Cslib.Crypto.Protocols.UC.fcoin_bitFlip_indistinguishableWithin`: exact bit-flip execution
  symmetry (`0`-error `Game.IndistinguishableWithin` for all `A`, `C`, `{Resource : Type*}`,
  `Within`, `z`).
* `Cslib.Crypto.Protocols.UC.fcoinWith_unifBool_eq`,
  `Cslib.Crypto.Protocols.UC.succProbability_coinGuessGame_le_half`,
  `Cslib.Crypto.Protocols.UC.fcoin_guess_succWithin`: `1 / 2` pre-delivery unpredictability bound
  whenever `(0 : Fin 2) ∉ C`.
* `Cslib.Crypto.Protocols.UC.coinGuessAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_coinGuessAttack_unifBool_eq_half`,
  `Cslib.Crypto.Protocols.UC.succProbability_coinGuessAttack_biased_eq_one`: `2`-query `1 / 2`
  tightness on `fcoin` vs. probability-`1` guessing break on constant-coin `fcoinWith (pure b)`.

## References

* [M. Blum, *Coin Flipping by Telephone*][Blum1983]: coin-flipping ideal-functionality context.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open OracleComp (sumHandler)
open scoped ENNReal NNReal

/-! ### Agreement monitoring and equivocation separation (`fcoinMonitor`, `coinAgreementGame`) -/

/-- State of `fcoinMonitor`: wraps `fcoin`'s state `base` with the first observed coin bit for
each party (`coin0`, `coin1`) and a sticky flag recording any inconsistent coin output. -/
structure CoinTossMonitorState : Type where
  /-- Underlying `fcoin` state. -/
  base : CoinTossState
  /-- First coin bit output by party `0`, if any. -/
  coin0 : Option Bool := none
  /-- First coin bit output by party `1`, if any. -/
  coin1 : Option Bool := none
  /-- Whether any party output a coin bit disagreeing with an earlier output on either party. -/
  disagreed : Bool := false
  deriving DecidableEq, Repr

/-- Party-port transition of `fcoinMonitor equivocate`: runs `fcoin.onInput`, optionally flips party
`1`'s coin on `.query` when `equivocate = true`, and flags `disagreed` if a coin bit differs from
either party's previously observed bit. -/
@[expose] def CoinTossMonitorState.input (equivocate : Bool) (i : Fin 2) (x : CoinTossInput)
    (s : CoinTossMonitorState) : ProbComp (Option CoinTossOutput × CoinTossMonitorState) := do
  let (r, base') ← (fcoin.onInput i x).run s.base
  let r' := if equivocate && i == 1 && x == .query then
      r.map fun | .coin b => .coin (!b) | .abort => .abort
    else r
  let disagreed' := match r' with
    | some (.coin b) => s.disagreed || s.coin0.any (· != b) || s.coin1.any (· != b)
    | _ => s.disagreed
  let coin0' := if i == 0 && s.coin0.isNone then
      match r' with | some (.coin b) => some b | _ => none
    else s.coin0
  let coin1' := if i == 1 && s.coin1.isNone then
      match r' with | some (.coin b) => some b | _ => none
    else s.coin1
  return (r', { base := base', coin0 := coin0', coin1 := coin1', disagreed := disagreed' })

/-- Passive (`equivocate = false`) or equivocating (`equivocate = true`) monitored version of
`fcoin`. -/
@[expose] def fcoinMonitor (equivocate : Bool) :
    IdealFunctionality 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) where
  State := CoinTossMonitorState
  init κ C := do
    let b ← fcoin.init κ C
    return { base := b }
  onInput i x := StateT.mk (CoinTossMonitorState.input equivocate i x)
  onBackdoor q := StateT.mk fun s => do
    let (r, base') ← (fcoin.onBackdoor q).run s.base
    return (r, { s with base := base' })

private theorem fcoinMonitor_false_step (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : CoinTossMonitorState) :
    ((fcoin.toProtocol κ C).handle q).run s.base =
      Prod.map _root_.id CoinTossMonitorState.base <$>
        (((fcoinMonitor false).toProtocol κ C).handle q).run s := by
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [IdealFunctionality.toProtocol, fcoinMonitor, StateT.run, StateT.mk]
    rw [← ProbOracleComp.sample_map (f := Prod.map _root_.id CoinTossMonitorState.base)]
    congr 1
    dsimp only [CoinTossMonitorState.input]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure_comp, Functor.map_map]
    exact (id_map _).symm
  · dsimp only [IdealFunctionality.toProtocol, fcoinMonitor, StateT.run, StateT.mk]
    rw [← ProbOracleComp.sample_map (f := Prod.map _root_.id CoinTossMonitorState.base)]
    congr 1
    simp only [bind_pure_comp, Functor.map_map]
    exact (id_map _).symm

/-- **Passive monitor faithfulness.** Running `fcoinMonitor false` produces the exact same
`ProbComp Bool` execution as `fcoin` for every adversary `A`, corruption set `C`, and environment
`Z`. -/
theorem exec_fcoinMonitor_false_eq {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fcoinMonitor false).toProtocol A C Z κ z = exec fcoin.toProtocol A C Z κ z := by
  symm
  let f : (execMachine (fcoinMonitor false).toProtocol A κ C).State →
      (execMachine fcoin.toProtocol A κ C).State :=
    Prod.map _root_.id CoinTossMonitorState.base
  have hinit : f <$> (execMachine (fcoinMonitor false).toProtocol A κ C).init =
      (execMachine fcoin.toProtocol A κ C).init := by
    dsimp only [f, execMachine, Machine.comp, corruptRouter, fcoinMonitor, fcoin,
      IdealFunctionality.toProtocol]
    simp only [map_bind, pure_bind, map_pure]
    rfl
  have hstep : ∀ q s,
      ((execMachine fcoin.toProtocol A κ C).handle q).run (f s) =
        Prod.map _root_.id f <$>
          ((execMachine (fcoinMonitor false).toProtocol A κ C).handle q).run s :=
    fun q s => Machine.comp_handle_map_state (liftAdversary (A κ C))
      (corruptRouter C (fcoin.toProtocol κ C))
      (corruptRouter C ((fcoinMonitor false).toProtocol κ C))
      CoinTossMonitorState.base
      (handle_corruptRouter_map_state C (fcoin.toProtocol κ C) ((fcoinMonitor false).toProtocol κ C)
        CoinTossMonitorState.base (fcoinMonitor_false_step κ C)) q s
  rw [exec, exec, Machine.run, Machine.run]
  congr 1
  simp only [Machine.link, ← hinit, ProbOracleComp.sample_map, bind_map_left]
  congr 1 with s : 1
  rw [Machine.runFrom_map_state _ _ f hstep (Z κ z) s, Functor.map_map]
  rfl

/-- Agreement game for `fcoinMonitor equivocate`: outputs `true` iff party `0` and party `1` (or
repeated polls) ever emit disagreeing coin bits during execution. -/
@[expose] noncomputable def coinAgreementGame (equivocate : Bool) {AdvQ AdvR : Type}
    (A : FcoinAdversary AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeEval do
    let s ← ProbOracleComp.sample
      (execMachine (fcoinMonitor equivocate).toProtocol A κ C).init
    (execMachine (fcoinMonitor equivocate).toProtocol A κ C).runFrom (Z κ z) s).map
    fun ⟨_, _, sF⟩ => sF.disagreed

private theorem fcoin_onInput_support_inv (i : Fin 2) (x : CoinTossInput) (s : CoinTossState)
    {r : Option CoinTossOutput} {s' : CoinTossState}
    (hp : (r, s') ∈ (ProbComp.eval ((fcoin.onInput i x).run s)).support) :
    s'.corrupt0 = s.corrupt0 ∧ s'.deliv0 = s.deliv0 ∧ s'.deliv1 = s.deliv1 ∧
      (∀ b, s.coin = some b → s'.coin = some b) ∧
      (x = .toss → r = none) ∧
      (x = .query → s' = s ∧ ∀ b, r = some (.coin b) → s.coin = some b) := by
  fin_cases i <;> cases x <;> dsimp only [fcoin, StateT.run, StateT.pure] at hp <;>
    split_ifs at hp
  all_goals try
    (erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
     cases hp
     cases s.coin <;> simp)
  all_goals
    (erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
     rcases hp with ⟨c, _, hp⟩
     erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
     cases hp
     refine ⟨rfl, rfl, rfl, fun b hb => ?_, fun _ => rfl, fun h => nomatch h⟩
     cases hc : s.coin <;> simp_all)

private def CoinMonitorInv (s : CoinTossMonitorState) : Prop :=
  s.disagreed = false ∧
    (∀ b, s.coin0 = some b → s.base.coin = some b) ∧
    (∀ b, s.coin1 = some b → s.base.coin = some b)

private theorem CoinMonitorInv.input (i : Fin 2) (x : CoinTossInput) {s : CoinTossMonitorState}
    (h : CoinMonitorInv s) {p : Option CoinTossOutput × CoinTossMonitorState}
    (hp : p ∈ (ProbComp.eval (CoinTossMonitorState.input false i x s)).support) :
    CoinMonitorInv p.2 := by
  rcases h with ⟨hdis, h0, h1⟩
  dsimp only [CoinTossMonitorState.input] at hp
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  rcases hp with ⟨⟨r, (base' : CoinTossState)⟩, hrb, hp⟩
  have hinv := fcoin_onInput_support_inv i x s.base hrb
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  cases hp
  by_cases hcoin : ∃ c, r = some (.coin c)
  · rcases hcoin with ⟨c, rfl⟩
    cases x with
    | toss => exact absurd (hinv.2.2.2.2.1 rfl) (by simp)
    | query =>
      obtain ⟨rfl, hr⟩ := hinv.2.2.2.2.2 rfl
      have hsc : s.base.coin = some c := hr c rfl
      have hc0 : s.coin0.any (· != c) = false := by cases h0s : s.coin0 <;> simp_all
      have hc1 : s.coin1.any (· != c) = false := by cases h1s : s.coin1 <;> simp_all
      refine ⟨by simp [hdis, hc0, hc1], fun b hb => ?_, fun b hb => ?_⟩
      · by_cases hi : i == 0 && s.coin0.isNone <;> simp_all
      · by_cases hi : i == 1 && s.coin1.isNone <;> simp_all
  · have hr' : r = none ∨ r = some .abort := by
      cases r with
      | none => exact Or.inl rfl
      | some out => cases out with
        | coin c => exact absurd ⟨c, rfl⟩ hcoin
        | abort => exact Or.inr rfl
    rcases hr' with rfl | rfl <;>
      refine ⟨hdis, fun b hb => ?_, fun b hb => ?_⟩ <;>
      split_ifs at hb <;>
      first | cases hb | exact hinv.2.2.2.1 b (h0 b hb) | exact hinv.2.2.2.1 b (h1 b hb)

private theorem CoinMonitorInv.backdoor (q : CoinTossBackdoor) {s : CoinTossMonitorState}
    (h : CoinMonitorInv s) {p : Option CoinTossStatus × CoinTossState}
    (hp : p ∈ (ProbComp.eval ((fcoin.onBackdoor q).run s.base)).support) :
    CoinMonitorInv { s with base := p.2 } := by
  rcases h with ⟨hdis, h0, h1⟩
  cases q <;> dsimp only [fcoin, StateT.run, StateT.pure] at hp
  · erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp; cases hp; exact ⟨hdis, h0, h1⟩
  all_goals (split_ifs at hp <;> erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp <;>
    cases hp <;> exact ⟨hdis, h0, h1⟩)

private theorem coinMonitorInv_single (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor)
    (s : ((fcoinMonitor false).toProtocol κ C).State)
    (r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q ×
      ((fcoinMonitor false).toProtocol κ C).State)
    (hr : r ∈ (Machine.closeEval ((((fcoinMonitor false).toProtocol κ C).handle q).run s)).support)
    (hs : CoinMonitorInv s) : CoinMonitorInv r.2 := by
  rcases q with ⟨i, x⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, fcoinMonitor, StateT.run, StateT.mk] at hr <;>
    rw [Machine.closeEval_sample] at hr
  · exact CoinMonitorInv.input i x hs hr
  · erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨p, hp, hr⟩
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    have hr2 : r.2 = { s with base := p.2 } := congrArg Prod.snd hr
    rw [hr2]
    exact CoinMonitorInv.backdoor q hs hp

/-- **Agreement of `fcoin` (`coinAgreementGame`).** Under `fcoinMonitor false`, `coinAgreementGame`
evaluates to `PMF.pure false` for every adversary `A`, corruption set `C`, and environment `Z`. -/
theorem coinAgreementGame_false_eq_pure_false {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) :
    coinAgreementGame false A C z Z κ = PMF.pure false := by
  refine PMF.map_eq_pure_iff.2 fun res hres => ?_
  erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hres
  rcases hres with ⟨st₀, hst₀, hres⟩
  erw [Machine.closeEval_sample] at hst₀
  have hInv₀ : CoinMonitorInv st₀.2 := by
    dsimp only [execMachine, Machine.comp, corruptRouter, fcoinMonitor, fcoin,
      IdealFunctionality.toProtocol] at hst₀
    erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst₀
    rcases hst₀ with ⟨sA, hsA, hst₀⟩
    erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst₀
    rcases hst₀ with ⟨sB, _, hst₀⟩
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst₀
    erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsA
    rcases hsA with ⟨b, _, hsA⟩
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsA
    have hst : st₀.2 = { base := b } := (congrArg Prod.snd hst₀).trans hsA
    rw [hst]
    exact ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  exact (execMachine_invariant_of_mem_support_runFrom ((fcoinMonitor false).toProtocol) A κ C
    (fun a b => CoinMonitorInv a → CoinMonitorInv b) (fun _ h => h)
    (fun h₁ h₂ h => h₂ (h₁ h)) (fun q s r hr hs => coinMonitorInv_single κ C q s r hr hs)
    (Z κ z) st₀ hres hInv₀).1

/-- **Concrete `0`-error agreement.** `coinAgreementGame false A C z` satisfies `Game.SuccWithin`
with error `0` for every adversary `A`, corruption set `C`, universe-polymorphic `Resource`, and
resource predicate `Within`. -/
theorem fcoin_agreement_succWithin {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin (coinAgreementGame false A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by simp [coinAgreementGame_false_eq_pure_false, Game.succProbability]

/-- Six-query environment against `fcoinMonitor` (facing `dummyAdversary`): submits `toss` for
both parties, triggers `deliver0` and `deliver1` via the backdoor, and polls both parties. -/
@[expose] def coinEquivAttack :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv (.inr .deliver0)
    let _ ← queryAdv (.inr .deliver1)
    let _ ← queryParty 0 .query
    let _ ← queryParty 1 .query
    pure true

/-- `coinEquivAttack` makes at most `6` oracle queries. -/
theorem coinEquivAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (coinEquivAttack κ z).IsQueryBounded 6 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0

private theorem closeEval_runFrom_query_of_pure {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {q : ι} {s s' : M.State} {r : E q}
    {cont : E q → ProbOracleComp E α} (h : (M.handle q).run s = pure (r, s')) :
    Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
      Machine.closeEval (M.runFrom (cont r) s') :=
  Machine.closeEval_runFrom_query_pure M q s r s' cont (congrArg Machine.closeEval h)

private theorem coinEquivAttack_tail_eq (κ : ℕ) (c : Bool) :
    let M := execMachine (fcoinMonitor true).toProtocol (dummyAdversary 2 _ _) κ ∅
    let s2 : CoinTossState :=
      { corrupt0 := false, corrupt1 := false, started0 := true, started1 := true, coin := some c }
    (Machine.closeEval (M.runFrom (do
      let _ ← queryAdv (.inr .deliver0)
      let _ ← queryAdv (.inr .deliver1)
      let _ ← queryParty 0 .query
      let _ ← queryParty 1 .query
      pure true) ((), { base := s2 }))).map (fun res => res.2.2.disagreed) = PMF.pure true := by
  intro M s2
  let s3 : CoinTossState := { s2 with deliv0 := true }
  let s4 : CoinTossState := { s3 with deliv1 := true }
  have hd0 : (M.handle (.inr (.inr .deliver0))).run ((), { base := s2 }) =
      pure (.inr none, ((), { base := s3 })) := rfl
  have hd1 : (M.handle (.inr (.inr .deliver1))).run ((), { base := s3 }) =
      pure (.inr none, ((), { base := s4 })) := rfl
  have hq0 : (M.handle (.inl (0, .query))).run ((), { base := s4 }) =
      pure (some (.coin c), ((), { base := s4, coin0 := some c })) := rfl
  have hq1 : (M.handle (.inl (1, .query))).run ((), { base := s4, coin0 := some c }) =
      pure (some (.coin (!c)),
        ((), { base := s4, coin0 := some c, coin1 := some (!c), disagreed := true })) := by
    cases c <;> rfl
  erw [closeEval_runFrom_query_of_pure M hd0, closeEval_runFrom_query_of_pure M hd1,
    closeEval_runFrom_query_of_pure M hq0, closeEval_runFrom_query_of_pure M hq1,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- Against the equivocating variant `fcoinMonitor true` (with `dummyAdversary` at `C = ∅`),
`coinEquivAttack` forces disagreement with probability `1`. -/
theorem succProbability_coinEquivAttack_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (coinAgreementGame true (dummyAdversary 2 _ _) ∅ z coinEquivAttack κ) = 1 := by
  let M := execMachine (fcoinMonitor true).toProtocol (dummyAdversary 2 _ _) κ ∅
  let s0 : CoinTossState := { corrupt0 := false, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  have hrun :
      coinAgreementGame true (dummyAdversary 2 _ _) ∅ z coinEquivAttack κ = PMF.pure true := by
    dsimp only [coinAgreementGame, coinEquivAttack]
    change (Machine.closeEval do
      let s ← ProbOracleComp.sample M.init
      M.runFrom _ s).map (fun res => res.2.2.disagreed) = PMF.pure true
    have hinit : M.init = pure ((), { base := s0 }) := by
      dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinMonitor, fcoin,
        IdealFunctionality.toProtocol, dummyAdversary, liftAdversary]
      simp only [pure_bind]; rfl
    erw [Machine.closeEval_bind, hinit, Machine.closeEval_sample, ProbComp.eval_pure,
      PMF.pure_bind]
    have hs1 : (M.handle (.inl (0, .toss))).run ((), { base := s0 }) =
        pure (none, ((), { base := s1 })) := rfl
    erw [closeEval_runFrom_query_of_pure M hs1, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.closeEval_bind]
    have hs2 :
        Machine.closeEval ((M.handle (.inl (1, .toss))).run ((), { base := s1 })) =
          unifBool.eval.map fun c =>
            (none, ((), { base := { s1 with started1 := true, coin := some c } })) := by
      dsimp only [M]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ (by simp), Machine.closeEval_map]
      dsimp only [IdealFunctionality.toProtocol, fcoinMonitor, CoinTossMonitorState.input, fcoin,
        StateT.run, StateT.mk]
      erw [Machine.closeEval_sample]
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      have h10b : ((1 : Fin 2) == 0) = false := by decide
      have h11b : ((1 : Fin 2) == 1) = true := by decide
      have htq : (CoinTossInput.toss == CoinTossInput.query) = false := by decide
      simp only [s0, s1, h10, h10b, h11b, htq, Option.isNone_none, Option.any, ↓reduceIte,
        Bool.false_eq_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
        PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      rfl
    erw [hs2, PMF.bind_map, PMF.map_bind]
    rw [← PMF.bind_const unifBool.eval (PMF.pure true)]
    refine PMF.bind_congr_on_support unifBool.eval _ (fun _ => PMF.pure true) fun c _ => ?_
    dsimp only [M, Function.comp, s0, s1]
    exact coinEquivAttack_tail_eq κ c
  simp [hrun, Game.succProbability]

/-! ### Unconditional `0`-error bit-flip symmetry (`flipCoinPartyEnv`, `flipCoinAdv`) -/

/-- Invert the Boolean bit of `CoinTossOutput.coin`, preserving `.abort`. -/
@[expose] def flipCoinOutput : CoinTossOutput → CoinTossOutput
  | .coin b => .coin (!b)
  | .abort => .abort

/-- Invert the optional Boolean coin inside `CoinTossStatus`. -/
@[expose] def flipCoinStatus (st : CoinTossStatus) : CoinTossStatus :=
  { st with coin := st.coin.map Bool.not }

/-- Invert coin outputs on both routed party replies and backdoor status replies. -/
@[expose] def flipCoinNetR :
    RoutedNetR CoinTossOutput (Option CoinTossStatus) →
      RoutedNetR CoinTossOutput (Option CoinTossStatus)
  | .inl r => .inl (r.map flipCoinOutput)
  | .inr s => .inr (s.map flipCoinStatus)

/-- Transform an environment `Z` by inverting coin bits returned from the party port. -/
@[expose] def flipCoinPartyEnv {AdvQ AdvR : Type}
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) :
    Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (sumHandler
        (fun k => OracleComp.query
          (spec := probOracleSpec (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR)) (.inl k))
        (fun
          | .inl (i, x) => Option.map flipCoinOutput <$>
              ProbOracleComp.query (spec := execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR)
                (.inl (i, x))
          | .inr a => ProbOracleComp.query
              (spec := execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) (.inr a)))
      (Z κ z)

/-- Transform an adversary `A` by inverting coin bits returned from `fcoin`'s routed backdoor. -/
@[expose] def flipCoinAdv {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR) :
    FcoinAdversary AdvQ AdvR :=
  fun κ C =>
    { State := (A κ C).State
      init := (A κ C).init
      handle := fun a s =>
        OracleComp.interpret
          (sumHandler
            (fun k => OracleComp.query (spec := probOracleSpec
              (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
                (RoutedNetR CoinTossOutput (Option CoinTossStatus)))) (.inl k))
            (fun q => flipCoinNetR <$> ProbOracleComp.query (spec :=
              netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
                (RoutedNetR CoinTossOutput (Option CoinTossStatus))) q))
          (((A κ C).handle a).run s) }

private def flipCoinBaseState (s : CoinTossState) : CoinTossState :=
  { s with coin := s.coin.map Bool.not }

private theorem flipCoinBaseState_involutive (s : CoinTossState) :
    flipCoinBaseState (flipCoinBaseState s) = s := by
  cases s
  simp [flipCoinBaseState, Option.map_map, Function.comp_def, Bool.not_not]

private theorem flipCoin_draw_xor (f : Bool → CoinTossState) :
    (unifBool.eval.bind fun c =>
      PMF.pure ((none : Option CoinTossOutput), f (!c))) =
    unifBool.eval.bind fun c =>
      PMF.pure ((none : Option CoinTossOutput), f c) := by
  have hxor : ∀ c : Bool, (!c) = (c ^^ true) := by decide
  simp only [hxor]
  exact eval_unifBool_bind_xor true fun c =>
    PMF.pure ((none : Option CoinTossOutput), f c)

private theorem flipCoin_onInput_eval (i : Fin 2) (x : CoinTossInput) (s : CoinTossState) :
    (ProbComp.eval ((fcoin.onInput i x).run s)).map
        (fun p => (p.1.map flipCoinOutput, flipCoinBaseState p.2)) =
      ProbComp.eval ((fcoin.onInput i x).run (flipCoinBaseState s)) := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> cases x <;> dsimp only [fcoin, StateT.run, StateT.pure,
    flipCoinBaseState]
  · cases hs0 : s.started0 <;> cases hs1 : s.started1 <;> cases hc : s.coin
    case false.true.none =>
      simp only [↓reduceIte, Option.isNone_none, Option.map_none, Option.map_some,
        Bool.and_true, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact flipCoin_draw_xor fun c => { s with started0 := true, started1 := true, coin := some c }
    all_goals simp [hs0, hs1, hc]
  · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    cases s.started0 <;> cases s.aborted0 <;> cases s.deliv0 <;> cases s.coin <;>
      simp [flipCoinOutput]
  · cases hs1 : s.started1 <;> cases hs0 : s.started0 <;> cases hc : s.coin
    case false.true.none =>
      simp only [one_ne_zero, ↓reduceIte, Option.isNone_none, Option.map_none, Option.map_some,
        Bool.and_true, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact flipCoin_draw_xor fun c => { s with started0 := true, started1 := true, coin := some c }
    all_goals simp [hs1, hs0, hc]
  · simp only [one_ne_zero, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    cases s.started1 <;> cases s.aborted1 <;> cases s.deliv1 <;> cases s.coin <;>
      simp [flipCoinOutput]

private theorem flipCoin_onBackdoor_eval (q : CoinTossBackdoor) (s : CoinTossState) :
    (ProbComp.eval ((fcoin.onBackdoor q).run s)).map
        (fun p => (p.1.map flipCoinStatus, flipCoinBaseState p.2)) =
      ProbComp.eval ((fcoin.onBackdoor q).run (flipCoinBaseState s)) := by
  cases q <;> dsimp only [fcoin, StateT.run, flipCoinBaseState] <;> simp only [ProbComp.eval_pure,
    PMF.pure_map]
  · cases s.corrupt0 <;> cases s.deliv0 <;> cases s.coin <;> simp [flipCoinStatus]
  all_goals (split_ifs <;> rfl)

private theorem flipCoin_sample_sum {α : Type}
    (inj : α → RoutedNetR CoinTossOutput (Option CoinTossStatus)) (f : α → α)
    (prog : StateT CoinTossState ProbComp α) (s : CoinTossState)
    (hinj : ∀ x, flipCoinNetR (inj x) = inj (f x))
    (heval : (ProbComp.eval (prog.run s)).map (fun p => (f p.1, flipCoinBaseState p.2)) =
      ProbComp.eval (prog.run (flipCoinBaseState s))) :
    ((Machine.closeEval (ProbOracleComp.sample (prog.run s))).map
        (fun p => (inj p.1, p.2))).map (fun p => (flipCoinNetR p.1, flipCoinBaseState p.2)) =
      (Machine.closeEval (ProbOracleComp.sample (prog.run (flipCoinBaseState s)))).map
        (fun p => (inj p.1, p.2)) := by
  erw [Machine.closeEval_sample, Machine.closeEval_sample]
  have hmap := congrArg (PMF.map fun p : α × CoinTossState => (inj p.1, p.2)) heval
  rw [PMF.map_comp]
  rw [PMF.map_comp] at hmap
  simp only [Function.comp_def, hinj] at hmap ⊢
  exact hmap

private theorem flipCoin_corruptRouter_inr_eval (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 CoinTossInput CoinTossBackdoor) (s : CoinTossState) :
    (Machine.closeEval (((corruptRouter C (fcoin.toProtocol κ C)).handle (.inr q)).run s)).map
        (fun p => (flipCoinNetR p.1, flipCoinBaseState p.2)) =
      Machine.closeEval
        (((corruptRouter C (fcoin.toProtocol κ C)).handle (.inr q)).run
          (flipCoinBaseState s)) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi,
        closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi]
      exact flipCoin_sample_sum Sum.inl (Option.map flipCoinOutput) _ s (fun _ => rfl)
        (flipCoin_onInput_eval i x s)
    · erw [closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi,
        closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi, PMF.pure_map]
      rfl
  · erw [closeEval_corruptRouter_inr_inr, closeEval_corruptRouter_inr_inr]
    exact flipCoin_sample_sum Sum.inr (Option.map flipCoinStatus) _ s (fun _ => rfl)
      (flipCoin_onBackdoor_eval q s)

private theorem flipCoin_liftNet_eval {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (s : CoinTossState) :
    (Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom
      (liftNet (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec
          (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
            (RoutedNetR CoinTossOutput (Option CoinTossStatus)))) (.inl k))
          (fun q => flipCoinNetR <$> ProbOracleComp.query (spec :=
            netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
              (RoutedNetR CoinTossOutput (Option CoinTossStatus))) q)) prog)) s)).map
        (fun p => (p.1, flipCoinBaseState p.2)) =
      Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom
        (liftNet prog) (flipCoinBaseState s)) := by
  erw [closeEval_runFrom_liftNet, closeEval_runFrom_liftNet]
  have hs : (fun k => OracleComp.query (spec := probOracleSpec
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus)))) (.inl k)) =
      fun k => ProbOracleComp.sample (ProbComp.unifFin k) :=
    funext fun k => (ProbOracleComp.sample_unifFin k).symm
  rw [hs]
  let o : (q : RoutedNetQ 2 CoinTossInput CoinTossBackdoor) → StateT CoinTossState PMF
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
    fun q t => Machine.closeEval (((corruptRouter C (fcoin.toProtocol κ C)).handle (.inr q)).run t)
  change (ProbOracleComp.runWith o (OracleComp.interpret _ prog) s).map
      (fun p => (p.1, flipCoinBaseState p.2)) =
    ProbOracleComp.runWith o prog (flipCoinBaseState s)
  exact ProbOracleComp.runWith_map_response_state (fun _ => flipCoinNetR) o o flipCoinBaseState
    (fun q t => flipCoin_corruptRouter_inr_eval κ C q t) prog s

private theorem flipCoin_exec_runFrom_eval {AdvQ AdvR α : Type}
    (A : FcoinAdversary AdvQ AdvR) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (sA : (A κ C).State) (sF : CoinTossState) :
    (Machine.closeEval ((execMachine fcoin.toProtocol (flipCoinAdv A) κ C).runFrom
      (OracleComp.interpret
        (sumHandler
          (fun k => OracleComp.query
            (spec := probOracleSpec (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR)) (.inl k))
          (fun
            | .inl (i, x) => Option.map flipCoinOutput <$>
                ProbOracleComp.query (spec := execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR)
                  (.inl (i, x))
            | .inr a => ProbOracleComp.query
                (spec := execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) (.inr a)))
        prog) (sA, sF))).map (fun p => (p.1, (p.2.1, flipCoinBaseState p.2.2))) =
      Machine.closeEval ((execMachine fcoin.toProtocol A κ C).runFrom
        prog (sA, flipCoinBaseState sF)) := by
  let resp : (q : (Fin 2 × CoinTossInput) ⊕ AdvQ) →
      execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR q →
      execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR q
    | .inl _ => Option.map flipCoinOutput
    | .inr _ => _root_.id
  have hinterp :
      sumHandler
          (fun k => OracleComp.query
            (spec := probOracleSpec (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR)) (.inl k))
          (fun q : (Fin 2 × CoinTossInput) ⊕ AdvQ => match q with
            | .inl (i, x) => Option.map flipCoinOutput <$>
                ProbOracleComp.query (Sum.inl (i, x))
            | .inr a => ProbOracleComp.query
                (spec := execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) (Sum.inr a)) =
        sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (fun q => resp q <$> ProbOracleComp.query q) := by
    funext q
    rcases q with k | ⟨i, x⟩ | a
    · exact (ProbOracleComp.sample_unifFin k).symm
    · rfl
    · exact (id_map _).symm
  rw [hinterp]
  erw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  let o1 := fun q t => Machine.closeEval
    (((execMachine fcoin.toProtocol (flipCoinAdv A) κ C).handle q).run t)
  let o2 := fun q t => Machine.closeEval (((execMachine fcoin.toProtocol A κ C).handle q).run t)
  change (ProbOracleComp.runWith o1 (OracleComp.interpret _ prog) (sA, sF)).map
      (fun p => (p.1, (p.2.1, flipCoinBaseState p.2.2))) =
    ProbOracleComp.runWith o2 prog (sA, flipCoinBaseState sF)
  refine ProbOracleComp.runWith_map_response_state resp o1 o2
    (Prod.map _root_.id flipCoinBaseState) (fun q ⟨sA', sF'⟩ => ?_) prog (sA, sF)
  rcases q with ⟨i, x⟩ | a
  · dsimp only [o1, o2, resp]
    by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure, StateT.run_pure,
        Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map]
      rfl
    · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map, PMF.map_comp,
        execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
      dsimp only [IdealFunctionality.toProtocol, StateT.run]
      erw [Machine.closeEval_sample, Machine.closeEval_sample]
      have hfi := congrArg (PMF.map fun p : Option CoinTossOutput × CoinTossState =>
        (p.1, (sA', p.2))) (flipCoin_onInput_eval i x sF')
      dsimp only [StateT.run] at hfi
      rw [PMF.map_comp] at hfi
      dsimp only [Function.comp, Prod.map] at hfi ⊢
      exact hfi
  · dsimp only [o1, o2, resp]
    erw [execMachine_handle_inr, Machine.closeEval_map, PMF.map_comp,
      execMachine_handle_inr, Machine.closeEval_map]
    have hln := congrArg (PMF.map (fun x :
        (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR (.inr a) × (A κ C).State) ×
          CoinTossState => (x.1.1, x.1.2, x.2)))
      (flipCoin_liftNet_eval κ C (((A κ C).handle a).run sA') sF')
    rw [PMF.map_comp] at hln
    dsimp only [flipCoinAdv, liftAdversary, StateT.run, Function.comp, Prod.map, _root_.id] at hln ⊢
    exact hln

/-- **Exact bit-flip symmetry of `fcoin`.** Inverting coin outputs on both the party port
(`flipCoinPartyEnv Z`) and the routed backdoor (`flipCoinAdv A`) leaves the `PMF Bool` execution of
`fcoin` identically equal for every `A`, `C : Finset (Fin 2)`, `Z`, `κ`, and `z`. -/
theorem exec_fcoin_bitFlip_eq {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol (flipCoinAdv A) C (flipCoinPartyEnv Z) κ z).eval =
      (exec fcoin.toProtocol A C Z κ z).eval := by
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  have hinit :
      (ProbComp.eval (execMachine fcoin.toProtocol (flipCoinAdv A) κ C).init).map
          (Prod.map _root_.id flipCoinBaseState :
            (execMachine fcoin.toProtocol (flipCoinAdv A) κ C).State →
              (execMachine fcoin.toProtocol A κ C).State) =
        ProbComp.eval (execMachine fcoin.toProtocol A κ C).init := by
    dsimp only [execMachine, Machine.comp, corruptRouter, fcoin, IdealFunctionality.toProtocol,
      liftAdversary, Machine.liftRight, flipCoinAdv]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, Prod.map, _root_.id_eq, Option.map_none, flipCoinBaseState]
  rw [← hinit]
  erw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun st _ => ?_
  rcases st with ⟨sA, sF⟩
  have h := congrArg (PMF.map Prod.fst) (flipCoin_exec_runFrom_eval A C κ (Z κ z) sA sF)
  erw [PMF.map_comp] at h
  exact h

/-- **Unconditional `0`-error bit-flip indistinguishability.** For every adversary `A`, corruption
set `C`, universe-polymorphic `Resource`, and predicate `Within`, `fcoin` is `0`-indistinguishable
between `(A, Z)` and `(flipCoinAdv A, flipCoinPartyEnv Z)`. -/
theorem fcoin_bitFlip_indistinguishableWithin {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec fcoin.toProtocol A C Z κ z).eval)
      (fun Z κ => (exec fcoin.toProtocol (flipCoinAdv A) C (flipCoinPartyEnv Z) κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fcoin_bitFlip_eq A C Z κ z, Game.advantage_self]

/-! ### Pre-delivery `1 / 2` unpredictability (`fcoinWith`, `coinGuessGame`, `coinGuessAttack`) -/

/-- Parameterized single-bit two-party coin-tossing functionality sampling its bit from
`coinDraw : ProbComp Bool`; `fcoinWith unifBool` equals `fcoin` definitionally. -/
@[expose] def fcoinWith (coinDraw : ProbComp Bool) :
    IdealFunctionality 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) where
  State := CoinTossState
  init := fcoin.init
  onInput i x s :=
    if i = 0 then match x with
      | .toss =>
        if s.started0 then pure (none, s)
        else if s.started1 && s.coin.isNone then do
          let c ← coinDraw; return (none, { s with started0 := true, coin := some c })
        else pure (none, { s with started0 := true })
      | .query => (fcoin.onInput 0 .query).run s
    else match x with
      | .toss =>
        if s.started1 then pure (none, s)
        else if s.started0 && s.coin.isNone then do
          let c ← coinDraw; return (none, { s with started1 := true, coin := some c })
        else pure (none, { s with started1 := true })
      | .query => (fcoin.onInput 1 .query).run s
  onBackdoor := fcoin.onBackdoor

/-- `fcoinWith unifBool` is definitionally equal to `fcoin`. -/
theorem fcoinWith_unifBool_eq : fcoinWith unifBool = fcoin := rfl

/-- Pre-delivery coin-guessing game for `fcoinWith coinDraw`: the environment interacts with `A`
and `C`, then outputs a Boolean guess `g`, winning iff `coin = some g` while `deliv0 = false`. -/
@[expose] noncomputable def coinGuessGame (coinDraw : ProbComp Bool) {AdvQ AdvR : Type}
    (A : FcoinAdversary AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeEval do
    let s ← ProbOracleComp.sample
      (execMachine (fcoinWith coinDraw).toProtocol A κ C).init
    (execMachine (fcoinWith coinDraw).toProtocol A κ C).runFrom (Z κ z) s).map
    fun ⟨g, _, sF⟩ => match sF.coin with
      | some c => decide (g = c && !sF.deliv0)
      | none => false

private def maskBeforeDeliv0 {α sA : Type} (res : α × (sA × CoinTossState)) :
    Option (α × Option Bool) :=
  if res.2.2.deliv0 then none else some (res.1, res.2.2.coin)

private def maskNetBeforeDeliv0 {α : Type} (res : α × CoinTossState) :
    Option (α × CoinTossState) :=
  if res.2.deliv0 then none else some res

private theorem fcoin_onBackdoor_preserves_deliv0 (q : CoinTossBackdoor) (s : CoinTossState)
    (hs : s.deliv0 = true) (r : Option CoinTossStatus × CoinTossState)
    (hr : r ∈ (ProbComp.eval ((fcoin.onBackdoor q).run s)).support) : r.2.deliv0 = true := by
  cases q <;> dsimp only [fcoin, StateT.run, StateT.pure] at hr
  · erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr; cases hr; exact hs
  all_goals (split_ifs at hr <;> erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr <;>
    cases hr <;> first | exact hs | rfl)

private theorem fcoin_single_preserves_deliv0 (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : (fcoin.toProtocol κ C).State)
    (r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q ×
      (fcoin.toProtocol κ C).State)
    (hr : r ∈ (Machine.closeEval (((fcoin.toProtocol κ C).handle q).run s)).support)
    (hd : s.deliv0 = true) : r.2.deliv0 = true := by
  rcases q with ⟨i, x⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, StateT.run] at hr <;>
    erw [Machine.closeEval_sample] at hr
  · have hr' : (r.1, r.2) ∈ (ProbComp.eval ((fcoin.onInput i x).run s)).support := hr
    exact (fcoin_onInput_support_inv i x s hr').2.1.trans hd
  · have hr' : (r.1, r.2) ∈ (ProbComp.eval ((fcoin.onBackdoor q).run s)).support := hr
    exact fcoin_onBackdoor_preserves_deliv0 q s hd r hr'

private theorem maskNetBeforeDeliv0_of_deliv0 {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (sF : CoinTossState) (hs : sF.deliv0 = true) :
    (Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet prog) sF)).map
        maskNetBeforeDeliv0 =
      PMF.pure none := by
  refine PMF.map_eq_pure_iff.2 fun res hres => ?_
  have hInv := corruptRouter_invariant_of_mem_support_runFrom C (fcoin.toProtocol κ C)
    (fun a b => a.deliv0 = true → b.deliv0 = true) (fun _ h => h)
    (fun h₁ h₂ h => h₂ (h₁ h)) (fun q s r hr hd => fcoin_single_preserves_deliv0 κ C q s r hr hd)
    (liftNet prog) sF hres hs
  simp [maskNetBeforeDeliv0, hInv]

private theorem maskBeforeDeliv0_of_deliv0 {AdvQ AdvR α : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (sA : (A κ C).State) (sF : CoinTossState) (hs : sF.deliv0 = true) :
    (Machine.closeEval ((execMachine fcoin.toProtocol A κ C).runFrom prog (sA, sF))).map
        maskBeforeDeliv0 =
      PMF.pure none := by
  refine PMF.map_eq_pure_iff.2 fun res hres => ?_
  have hInv := execMachine_invariant_of_mem_support_runFrom fcoin.toProtocol A κ C
    (fun a b => a.deliv0 = true → b.deliv0 = true) (fun _ h => h)
    (fun h₁ h₂ h => h₂ (h₁ h)) (fun q s r hr hd => fcoin_single_preserves_deliv0 κ C q s r hr hd)
    prog (sA, sF) hres hs
  simp [maskBeforeDeliv0, hInv]

private def PreDelivInv (s : CoinTossState) : Prop :=
  s.corrupt0 = false ∧ s.deliv0 = false ∧ s.deliv1 = false

private def CoinSafeInv (s : CoinTossState) : Prop :=
  s.corrupt0 = false ∧ (s.deliv1 = true → s.deliv0 = true)

private theorem CoinSafeInv.of_preDeliv {s : CoinTossState} (hs : PreDelivInv s) : CoinSafeInv s :=
  ⟨hs.1, fun h => by simp [hs.2.2] at h⟩

private theorem CoinSafeInv.to_preDeliv {s : CoinTossState} (hs : CoinSafeInv s)
    (hd0 : s.deliv0 = false) : PreDelivInv s :=
  ⟨hs.1, hd0, Bool.eq_false_iff.mpr fun h => absurd (hs.2 h) (by simp [hd0])⟩

private theorem preDeliv_onInput_eq (i : Fin 2) (x : CoinTossInput) {s : CoinTossState}
    (hd0 : s.deliv0 = false) (hd1 : s.deliv1 = false) :
    ProbComp.eval ((fcoin.onInput i x).run s) =
      (ProbComp.eval ((fcoin.onInput i x).run (flipCoinBaseState s))).map
        (fun p => (p.1, flipCoinBaseState p.2)) := by
  rw [← flipCoinBaseState_involutive s, ← flipCoin_onInput_eval i x (flipCoinBaseState s),
    flipCoinBaseState_involutive s, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hr => ?_
  have hinv := fcoin_onInput_support_inv i x (flipCoinBaseState s) hr
  cases x
  · simp [hinv.2.2.2.2.1 rfl]
  · cases r with
    | none => rfl
    | some out =>
      cases out with
      | abort => rfl
      | coin c =>
        exfalso
        have hf : (flipCoinBaseState s).deliv0 = false ∧ (flipCoinBaseState s).deliv1 = false :=
          ⟨hd0, hd1⟩
        fin_cases i <;> dsimp only [fcoin, StateT.run, StateT.pure] at hr <;>
          split_ifs at hr <;> erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr <;>
          have hr1 := congrArg Prod.fst hr <;> simp_all

private theorem preDeliv_protocol_inl {κ : ℕ} {C : Finset (Fin 2)} (i : Fin 2)
    (x : CoinTossInput) {s : CoinTossState} (hs : PreDelivInv s) :
    Machine.closeEval (((fcoin.toProtocol κ C).handle (.inl (i, x))).run s) =
      (Machine.closeEval (((fcoin.toProtocol κ C).handle (.inl (i, x))).run
        (flipCoinBaseState s))).map (fun p => (p.1, flipCoinBaseState p.2)) := by
  dsimp only [IdealFunctionality.toProtocol, StateT.run]
  erw [Machine.closeEval_sample, Machine.closeEval_sample]
  exact preDeliv_onInput_eq i x hs.2.1 hs.2.2

private theorem fcoin_coinSafeInv_single (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossBackdoor) (s : (fcoin.toProtocol κ C).State)
    (r : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) q ×
      (fcoin.toProtocol κ C).State)
    (hr : r ∈ (Machine.closeEval (((fcoin.toProtocol κ C).handle q).run s)).support)
    (hs : CoinSafeInv s) : CoinSafeInv r.2 := by
  rcases hs with ⟨hc0, hd1⟩
  rcases q with ⟨i, x⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, StateT.run] at hr <;>
    erw [Machine.closeEval_sample] at hr
  · have hinv := fcoin_onInput_support_inv i x s hr
    exact ⟨hinv.1.trans hc0, fun h => hinv.2.1.trans (hd1 (hinv.2.2.1 ▸ h))⟩
  · cases q <;> dsimp only [fcoin, StateT.run, StateT.pure] at hr <;>
      erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr <;>
      rw [congrArg Prod.snd hr] <;> dsimp only
    · exact ⟨hc0, hd1⟩
    · cases hdel : s.started0 && s.started1 && !s.aborted0 <;>
        simp only [↓reduceIte, Bool.false_eq_true]
      · exact ⟨hc0, hd1⟩
      · exact ⟨hc0, fun _ => rfl⟩
    · cases hdel : !s.aborted1 && (s.corrupt0 && s.started0 || !s.corrupt0 && s.deliv0) <;>
        simp only [↓reduceIte, Bool.false_eq_true]
      · exact ⟨hc0, hd1⟩
      · simp only [hc0, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          Bool.and_eq_true] at hdel
        exact ⟨hc0, fun _ => hdel.2⟩
    · cases hab : s.corrupt1 && !s.deliv0 <;>
        simp only [↓reduceIte, Bool.false_eq_true] <;> exact ⟨hc0, hd1⟩
    · cases hab : s.corrupt0 && !s.deliv1 <;>
        simp only [↓reduceIte, Bool.false_eq_true] <;> exact ⟨hc0, hd1⟩

private theorem corruptRouter_inr_coinSafeInv {κ : ℕ} {C : Finset (Fin 2)}
    (q : RoutedNetQ 2 CoinTossInput CoinTossBackdoor) {s : CoinTossState} (hs : CoinSafeInv s)
    {p : RoutedNetR CoinTossOutput (Option CoinTossStatus) × CoinTossState}
    (hp : p ∈ (Machine.closeEval (((corruptRouter C (fcoin.toProtocol κ C)).handle
      (.inr q)).run s)).support) : CoinSafeInv p.2 := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C (fcoin.toProtocol κ C) hi,
        PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p', hp', rfl⟩
      exact fcoin_coinSafeInv_single κ C (.inl (i, x)) s p' hp' hs
    · erw [closeEval_corruptRouter_inr_inl_notMem C (fcoin.toProtocol κ C) hi,
        PMF.mem_support_pure_iff] at hp
      cases hp
      exact hs
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨p', hp', rfl⟩
    exact fcoin_coinSafeInv_single κ C (.inr bq) s p' hp' hs

private theorem mask_runWith_flip {ι : Type} {E : ι → Type} {S β : Type}
    (h : (q : ι) → StateT S PMF (E q))
    (done : S → Bool) (Inv : S → Prop) (obs : S → β) (flip : S → S) (flipObs : β → β)
    (hflip : ∀ s, flip (flip s) = s)
    (hdone : ∀ s, done (flip s) = done s)
    (hobs : ∀ s, obs (flip s) = flipObs (obs s))
    (hflipObs : ∀ y, flipObs (flipObs y) = y)
    (hinv_step : ∀ q s r s', done s = false → Inv s →
      (r, s') ∈ (h q s).support → done s' = false → Inv s')
    (hmask_done : ∀ {α : Type} (p : ProbOracleComp E α) (s : S), done s = true →
      (ProbOracleComp.runWith h p s).map
        (fun res => if done res.2 then none else some (res.1, obs res.2)) = PMF.pure none)
    (hstep : ∀ q s, done s = false → Inv s →
      (h q s).map (fun p => if done p.2 then none else some p) =
        (h q (flip s)).map (fun p => if done p.2 then none else some (p.1, flip p.2)))
    {α : Type} (prog : ProbOracleComp E α) (s : S) (hd : done s = false) (hs : Inv s) :
    (ProbOracleComp.runWith h prog s).map
        (fun res => if done res.2 then none else some (res.1, obs res.2)) =
      ((ProbOracleComp.runWith h prog (flip s)).map
        (fun res => if done res.2 then none else some (res.1, obs res.2))).map
        (Option.map (Prod.map _root_.id flipObs)) := by
  let mask : α × S → Option (α × β) := fun res =>
    if done res.2 then none else some (res.1, obs res.2)
  have hwrap (q : ι) (cont : E q → ProbOracleComp E α) (t : S) (g : S → S)
      (hgg : ∀ u, g (g u) = u) :
      (ProbOracleComp.runWith h (ProbOracleComp.query q >>= cont) t).map mask =
        ((h q t).map fun p => if done p.2 then none else some (p.1, g p.2)).bind fun
          | none => PMF.pure none
          | some (r, s') => (ProbOracleComp.runWith h (cont r) (g s')).map mask := by
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ _ => ?_
    dsimp only [Function.comp_def]
    by_cases hds' : done s'
    · simp only [hds', ↓reduceIte]
      exact hmask_done (cont r) s' hds'
    · simp only [hds', Bool.false_eq_true, ↓reduceIte, hgg]
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    simp [ProbOracleComp.runWith_pure, hd, hdone, hobs, hflipObs]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · rw [← ProbOracleComp.sample_unifFin k, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind]
      simp only [PMF.map_bind]
      congr 1
      funext r
      exact ih r s hd hs
    · erw [hwrap q cont s _root_.id (fun _ => rfl), hwrap q cont (flip s) flip hflip,
        ← hstep q s hd hs, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      cases x with
      | none => simp
      | some rs =>
        rcases rs with ⟨r, s'⟩
        rw [PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨r₀, s₀⟩, hmem, hpx⟩
        by_cases hds₀ : done s₀
        · simp [hds₀] at hpx
        · simp only [hds₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hpx
          rcases hpx with ⟨rfl, rfl⟩
          exact ih r₀ s₀ (Bool.eq_false_iff.mpr hds₀)
            (hinv_step q s r₀ s₀ hd hs hmem (Bool.eq_false_iff.mpr hds₀))

private theorem maskNetBeforeDeliv0_sym {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
        (RoutedNetR CoinTossOutput (Option CoinTossStatus))) α)
    (sF : CoinTossState) (hs : PreDelivInv sF) :
    (Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet prog) sF)).map
        maskNetBeforeDeliv0 =
      ((Machine.closeEval ((corruptRouter C (fcoin.toProtocol κ C)).runFrom (liftNet prog)
          (flipCoinBaseState sF))).map maskNetBeforeDeliv0).map
        (Option.map (Prod.map _root_.id flipCoinBaseState)) := by
  erw [closeEval_runFrom_liftNet, closeEval_runFrom_liftNet]
  refine mask_runWith_flip
    (fun q t => Machine.closeEval (((corruptRouter C (fcoin.toProtocol κ C)).handle
      (.inr q)).run t))
    CoinTossState.deliv0 PreDelivInv _root_.id flipCoinBaseState flipCoinBaseState
    flipCoinBaseState_involutive (fun _ => rfl) (fun _ => rfl) flipCoinBaseState_involutive
    (fun q _ _ _ _ hs hmem hd' =>
      (corruptRouter_inr_coinSafeInv q (CoinSafeInv.of_preDeliv hs) hmem).to_preDeliv hd')
    (fun p s hds =>
      (closeEval_runFrom_liftNet _ p s).symm ▸ maskNetBeforeDeliv0_of_deliv0 κ C p s hds)
    (fun q s _ hpre => ?_) prog sF hs.2.1 hs
  rcases hpre with ⟨hc0, hd0, hd1⟩
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, closeEval_corruptRouter_inr_inl_mem _ _ hi,
        PMF.map_comp, Machine.closeEval_sample, Machine.closeEval_sample,
        preDeliv_onInput_eq _ _ hd0 hd1, PMF.map_comp, PMF.map_comp]
      rfl
    · erw [closeEval_corruptRouter_inr_inl_notMem _ _ hi,
        closeEval_corruptRouter_inr_inl_notMem _ _ hi, PMF.pure_map, PMF.pure_map,
        flipCoinBaseState_involutive]
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, flipCoinBaseState]
      simp only [hd0, Bool.false_eq_true, ↓reduceIte]
  · erw [closeEval_corruptRouter_inr_inr, closeEval_corruptRouter_inr_inr]
    dsimp only [corruptRouter, IdealFunctionality.toProtocol, StateT.run]
    erw [Machine.closeEval_sample, Machine.closeEval_sample]
    rcases s with ⟨c0, c1, st0, st1, mc, d0, d1, ab0, ab1⟩
    obtain ⟨rfl, rfl⟩ := And.intro hc0 hd0
    have hmc : (mc.map Bool.not).map Bool.not = mc := by cases mc <;> simp
    cases bq <;> dsimp only [fcoin, StateT.run, flipCoinBaseState] <;>
      simp only [ProbComp.eval_pure, PMF.pure_map, Bool.false_or, Bool.false_eq_true,
        Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte] <;>
      (try split_ifs) <;> (try rw [hmc]) <;> rfl

private theorem execMachine_coinSafeInv {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) (q : (Fin 2 × CoinTossInput) ⊕ AdvQ)
    (t : (A κ C).State × CoinTossState) (r : execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR q)
    (t' : (A κ C).State × CoinTossState) (ht : PreDelivInv t.2)
    (hmem : (r, t') ∈
      (Machine.closeEval (((execMachine fcoin.toProtocol A κ C).handle q).run t)).support)
    (hd' : t'.2.deliv0 = false) : PreDelivInv t'.2 := by
  rcases q with ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure, Machine.closeEval_pure,
        PMF.mem_support_pure_iff] at hmem
      exact (Prod.mk.inj hmem).2 ▸ ht
    · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map,
        PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨p', hp', rfl, rfl⟩
      exact (fcoin_coinSafeInv_single _ _ _ _ _ hp' (.of_preDeliv ht)).to_preDeliv hd'
  · erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨⟨_, _⟩, sP₀⟩, hp', hmk⟩
    exact ((show sP₀ = t'.2 from congrArg Prod.snd (Prod.mk.inj hmk).2) ▸
      corruptRouter_invariant_of_mem_support_runFrom C (fcoin.toProtocol κ C)
        (fun s s' => CoinSafeInv s → CoinSafeInv s') (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
        (fcoin_coinSafeInv_single κ C) _ t.2 hp' (.of_preDeliv ht)).to_preDeliv hd'

private theorem maskBeforeDeliv0_sym {AdvQ AdvR α : Type} (A : FcoinAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput AdvQ AdvR) α)
    (sA : (A κ C).State) (sF : CoinTossState) (hs : PreDelivInv sF) :
    (Machine.closeEval ((execMachine fcoin.toProtocol A κ C).runFrom prog (sA, sF))).map
        maskBeforeDeliv0 =
      ((Machine.closeEval ((execMachine fcoin.toProtocol A κ C).runFrom prog
          (sA, flipCoinBaseState sF))).map maskBeforeDeliv0).map
        (Option.map (Prod.map _root_.id (Option.map Bool.not))) := by
  erw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  refine mask_runWith_flip
    (fun q t => Machine.closeEval (((execMachine fcoin.toProtocol A κ C).handle q).run t))
    (fun t => t.2.deliv0) (fun t => PreDelivInv t.2) (fun t => t.2.coin)
    (Prod.map _root_.id flipCoinBaseState) (Option.map Bool.not)
    (fun t => Prod.ext rfl (flipCoinBaseState_involutive t.2)) (fun _ => rfl) (fun _ => rfl)
    (fun mc => by cases mc <;> simp)
    (fun q t r t' _ ht hmem hd' => execMachine_coinSafeInv A C κ q t r t' ht hmem hd')
    (fun p t hdt =>
      (Machine.closeEval_runFrom _ p t).symm ▸ maskBeforeDeliv0_of_deliv0 A C κ p t.1 t.2 hdt)
    (fun q t _ ht => ?_) prog (sA, sF) hs.2.1 hs
  rcases t with ⟨tA, tF⟩
  rcases q with ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure, StateT.run_pure,
        Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map,
        Prod.map_apply, Prod.map_apply, flipCoinBaseState_involutive]
      rfl
    · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, execMachine_handle_inl_of_notMem _ _ _ _ hi,
        Machine.closeEval_map, Machine.closeEval_map, preDeliv_protocol_inl i x ht, PMF.map_comp,
        PMF.map_comp, PMF.map_comp]
      rfl
  · erw [execMachine_handle_inr, execMachine_handle_inr, Machine.closeEval_map,
      Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
    have hln := congrArg (PMF.map (Option.map fun p : (_ × _) × _ => (p.1.1, (p.1.2, p.2))))
      (maskNetBeforeDeliv0_sym κ C (((A κ C).handle a).run tA) tF ht)
    erw [PMF.map_comp, PMF.map_comp, PMF.map_comp] at hln
    refine (congrArg (fun f => PMF.map f _) (funext fun ⟨⟨_, _⟩, sF'⟩ => ?_)).trans
      (hln.trans (congrArg (fun f => PMF.map f _) (funext fun ⟨⟨_, _⟩, sF'⟩ => ?_))) <;>
      · cases h : sF'.deliv0 <;> simp only [Function.comp_def, maskNetBeforeDeliv0, h]
        all_goals rfl

private theorem preDeliv_coinGuess_eq_flip {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    {C : Finset (Fin 2)} (hC0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (g c : Bool) :
    let run := Machine.closeEval do
      let s ← ProbOracleComp.sample (execMachine fcoin.toProtocol A κ C).init
      (execMachine fcoin.toProtocol A κ C).runFrom (Z κ z) s
    (run.map maskBeforeDeliv0) (some (g, some c)) =
      (run.map maskBeforeDeliv0) (some (g, some (!c))) := by
  intro run
  have hrun : run.map maskBeforeDeliv0 = (run.map maskBeforeDeliv0).map
      (Option.map (Prod.map _root_.id (Option.map Bool.not))) := by
    dsimp only [run]
    erw [Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨sA, sF⟩ hs => ?_
    have hsF : sF = { corrupt0 := false, corrupt1 := decide ((1 : Fin 2) ∈ C) } := by
      simp only [execMachine, Machine.comp, corruptRouter, fcoin, IdealFunctionality.toProtocol,
        liftAdversary, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        decide_eq_false hC0] at hs
      rcases (PMF.mem_support_bind_iff _ _ _).mp hs with ⟨_, _, hw⟩
      exact congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hw)
    subst hsF
    exact maskBeforeDeliv0_sym A C κ (Z κ z) sA _ ⟨rfl, rfl, rfl⟩
  have hpt := congrArg (fun p => p (some (g, some (!c)))) hrun
  rw [PMF.map_apply, tsum_eq_single (some (g, some c))] at hpt
  · simpa using hpt.symm
  · rintro (_ | ⟨g', _ | c'⟩) hx <;> split_ifs with heq <;> try rfl
    all_goals simp only [Option.map_none, Option.map_some, Prod.map_apply, _root_.id_eq,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at heq
    exact absurd (congrArg₂ (fun a b => some (a, some b)) heq.1 (Bool.not_inj heq.2)).symm hx

/-- **Unconditional `1 / 2` pre-delivery unpredictability.** Whenever committer `0` is honest
(`(0 : Fin 2) ∉ C`, allowing party `1 ∈ C`), every adversary `A` and environment `Z` succeeds in
`coinGuessGame unifBool` with probability at most `1 / 2`. -/
theorem succProbability_coinGuessGame_le_half {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    {C : Finset (Fin 2)} (hC0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) :
    Game.succProbability (coinGuessGame unifBool A C z Z κ) ≤ 1 / 2 := by
  let run := Machine.closeEval do
    let s ← ProbOracleComp.sample (execMachine fcoin.toProtocol A κ C).init
    (execMachine fcoin.toProtocol A κ C).runFrom (Z κ z) s
  let μ := run.map maskBeforeDeliv0
  let test : Option (Bool × Option Bool) → Bool
    | some (b, some c) => decide (b = c)
    | _ => false
  have hGame : coinGuessGame unifBool A C z Z κ = μ.map test := by
    dsimp only [coinGuessGame, μ, run]
    erw [PMF.map_comp]
    congr 1
    funext ⟨g, sA, sF⟩
    dsimp only [Function.comp_def, maskBeforeDeliv0, test]
    cases hc : sF.coin <;> cases hd : sF.deliv0 <;> simp
  have hμ : (μ.map test) true = μ (some (true, some true)) + μ (some (false, some false)) := by
    rw [PMF.map_apply, tsum_fintype]
    simp [Fintype.sum_option, Fintype.sum_prod_type, test]
  have hsum_le :
      μ (some (true, some true)) + μ (some (true, some false)) +
        μ (some (false, some false)) + μ (some (false, some true)) ≤ 1 := by
    let S : Finset (Option (Bool × Option Bool)) :=
      {some (true, some true), some (true, some false), some (false, some false),
        some (false, some true)}
    have hS : (∑ x ∈ S, μ x) ≤ ∑' x, μ x := sum_le_tsum S
    rw [μ.tsum_coe] at hS
    simpa [S, add_assoc] using hS
  have h2 : 2 * (μ.map test) true ≤ 1 := by
    rw [hμ, two_mul]
    have htf := preDeliv_coinGuess_eq_flip A hC0 Z κ z true true
    have hff := preDeliv_coinGuess_eq_flip A hC0 Z κ z false false
    simp only [Bool.not_true, Bool.not_false] at htf hff
    dsimp only [μ]
    calc (run.map maskBeforeDeliv0 (some (true, some true)) +
            run.map maskBeforeDeliv0 (some (false, some false))) +
          (run.map maskBeforeDeliv0 (some (true, some true)) +
            run.map maskBeforeDeliv0 (some (false, some false)))
        = (run.map maskBeforeDeliv0 (some (true, some true)) +
            run.map maskBeforeDeliv0 (some (true, some false))) +
            (run.map maskBeforeDeliv0 (some (false, some false)) +
            run.map maskBeforeDeliv0 (some (false, some true))) := by
          rw [← htf, ← hff]; abel
      _ ≤ 1 := by simpa [μ, add_assoc] using hsum_le
  have hle_enn : (coinGuessGame unifBool A C z Z κ) true ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [hGame]
    calc (μ.map test) true
        = (2 : ℝ≥0∞)⁻¹ * (2 * (μ.map test) true) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ := mul_one _
  change ((coinGuessGame unifBool A C z Z κ) true).toNNReal ≤ 1 / 2
  have hle_to : ((coinGuessGame unifBool A C z Z κ) true).toNNReal ≤ ((2 : ℝ≥0∞)⁻¹).toNNReal :=
    ENNReal.toNNReal_mono (by simp) hle_enn
  simpa [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] using hle_to

/-- **Concrete `1 / 2` pre-delivery unpredictability.** Whenever `(0 : Fin 2) ∉ C`,
`coinGuessGame unifBool A C z` satisfies `Game.SuccWithin` with bound `1 / 2` over arbitrary
`{Resource : Type*}` and `Within`. -/
theorem fcoin_guess_succWithin {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    {C : Finset (Fin 2)} (hC0 : (0 : Fin 2) ∉ C) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin (coinGuessGame unifBool A C z) Within (fun _ _ => (1 / 2 : ℝ≥0)) :=
  fun κ _ Z _ => succProbability_coinGuessGame_le_half A hC0 z Z κ

/-- Two-query guessing environment against `fcoinWith`: triggers `toss` on party `0` and party
`1`, then immediately outputs constant guess `b` before any delivery. -/
@[expose] def coinGuessAttack (b : Bool) :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    pure b

/-- `coinGuessAttack b` makes at most `2` oracle queries. -/
theorem coinGuessAttack_isQueryBounded (b : Bool) (κ : ℕ) (z : List Bool) :
    (coinGuessAttack b κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem coinGuessAttack_run_eq (coinDraw : ProbComp Bool) (b : Bool) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) (hC0 : (0 : Fin 2) ∉ C) (hC1 : (1 : Fin 2) ∉ C) :
    coinGuessGame coinDraw (dummyAdversary 2 _ _) C z (coinGuessAttack b) κ =
      coinDraw.eval.map (fun c => decide (b = c)) := by
  let M := execMachine (fcoinWith coinDraw).toProtocol (dummyAdversary 2 _ _) κ C
  let s0 : CoinTossState := { corrupt0 := false, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  dsimp only [coinGuessGame, coinGuessAttack]
  have hc0 : decide ((0 : Fin 2) ∈ C) = false := decide_eq_false hC0
  have hc1 : decide ((1 : Fin 2) ∈ C) = false := decide_eq_false hC1
  have hinit : M.init = pure ((), s0) := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
      IdealFunctionality.toProtocol, dummyAdversary, liftAdversary]
    simp only [hc0, hc1, pure_bind]
    rfl
  erw [Machine.closeEval_bind, hinit, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind]
  have hs1 : Machine.closeEval ((M.handle (.inl (0, .toss))).run ((), s0)) =
      PMF.pure (none, ((), s1)) := by
    dsimp only [M]
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hC0, Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run]
    erw [Machine.closeEval_sample]
    simp only [s0, s1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  erw [Machine.closeEval_runFrom_query_pure M (.inl (0, .toss)) ((), s0) none ((), s1) _ hs1,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  have hs2 :
      Machine.closeEval ((M.handle (.inl (1, .toss))).run ((), s1)) =
        coinDraw.eval.map fun c => (none, ((), { s1 with started1 := true, coin := some c })) := by
    dsimp only [M]
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hC1, Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run]
    erw [Machine.closeEval_sample]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [s0, s1, h10, Option.isNone_none, ↓reduceIte, Bool.false_eq_true, Bool.true_and,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl
  erw [hs2, PMF.bind_map]
  simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind]
  dsimp only [M, Function.comp]
  simp only [PMF.pure_map, s1, s0, Bool.not_false, Bool.and_true]
  rw [← PMF.bind_pure_comp]
  rfl

/-- Tightness at `1 / 2`: against honest `fcoin`, `coinGuessAttack b` achieves guessing probability
exactly `1 / 2` whenever `C = ∅`. -/
theorem succProbability_coinGuessAttack_unifBool_eq_half (b : Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability (coinGuessGame unifBool (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) =
      1 / 2 := by
  have hrun := coinGuessAttack_run_eq unifBool b ∅ κ z (by simp) (by simp)
  have hprob : (coinGuessGame unifBool (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) true =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [hrun, PMF.map_apply, tsum_eq_single b]
    · simp
    · intro c hc
      simp [Ne.symm hc]
  change ((coinGuessGame unifBool (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) true).toNNReal =
    1 / 2
  rw [hprob, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

/-- **Sharp `2`-query guessing break against constant-coin `fcoinWith (pure b)`.** With
`dummyAdversary` at `C = ∅`, `coinGuessAttack b` guesses the coin bit before delivery with
probability `1` (breaking any bound below `1`, including `1 / 2`). -/
theorem succProbability_coinGuessAttack_biased_eq_one (b : Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (coinGuessGame (pure b) (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) = 1 := by
  have hrun := coinGuessAttack_run_eq (pure b) b ∅ κ z (by simp) (by simp)
  simp [hrun, ProbComp.eval_pure, PMF.pure_map, Game.succProbability]

end Cslib.Crypto.Protocols.UC
