/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.IdealWorld
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RealWorld
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Plain-Model Unauthenticated-Network Impossibility for Ideal Local Random Oracle (`fro`)

This module proves original concrete quantitative trade-offs and statistical call-bounded UC
impossibility theorems at `C = empty` (both parties `0` and `1` honest) for any plain-model
unauthenticated-network protocol `PlainROProtocol` (`Defs.lean`) targeting `fro 2 sample` or
`froDyadic 2 Query bits` (`CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`).

## Split-view consistency vs. unpredictability trade-off

Combining the exact real-world execution laws (`RealWorld.lean`) and exact ideal-world laws
against `fro 2 sample` (`IdealWorld.lean`) for `splitViewROEnv` and `predictROEnv` eliminates
`P.splitAgreeProb` exactly (with no completeness assumption on `P`), yielding
`1 - pMax <= adv(splitViewROEnv) + adv(predictROEnv)` for every plain-model protocol `P` and every
unbounded simulator `S` (`one_sub_le_advantage_splitViewROEnv_add_predictROEnv`). In particular,
`froDyadic 2 Query bits` cannot be UC-realized whenever `1 <= bits kappa` infinitely often
(`not_realizes_froDyadic`, which is sharp since its negation `bits kappa = 0` eventually makes
`froDyadic` eventually deterministic and constant `0`).

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries (`isQueryBounded_splitViewROEnv`, `isQueryBounded_predictROEnv`), and `TypedPush` counts
  only external queries (`isExtQueryBounded_splitViewROEnv`, `isExtQueryBounded_predictROEnv`).
- If `P` is PPT, both environments are also PPT, so the attack carries over conceptually to
  computational UC; only the statistical call-bounded theorem is formalized here.
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `PlainROProtocol.toProtocol` uses independent per-party initializers, `O(1)` pair state, and
  never overwrites an honest party's local I/O output.
- Closed non-vacuous `private example` witnesses instantiate:
  - an honest-relaying uniform protocol (`honestAgreeProb = 1`, refuting `Realizes` against
    `froDyadic` with `bits kappa = kappa + 1`),
  - a constant-zero protocol (`splitAgreeProb = 1`, `splitDisagreeProb = 0`, achieving exact
    equality in the `1 - pMax` trade-off and showing `predictROEnv` is indispensable),
  - a rejecting protocol (`splitAgreeProb = 0`, `splitDisagreeProb = 1`),
  - a fractional coin-flip protocol (`0 < splitAgreeProb = 1/4 < 1`, refuting
    `EmulatesDummyWithin` at error `1/4` against `froDyadic` with `bits = 3`), and
  - a two-phase random-mask handshake protocol with non-trivial `recv0`, achieving
    `honestAgreeProb = 1` along `([.toParty1, .toParty0], [.toParty1])`, instantiating the
    non-empty-schedule trade-off, and refuting `Realizes` against `froDyadic`.

## Main results

* `Cslib.Crypto.Protocols.UC.RO.advantage_splitViewROEnv_eq_splitDisagreeProb`: exact advantage
  identity for `splitViewROEnv` against `fro 2 sample` for every unbounded simulator `S`.
* `Cslib.Crypto.Protocols.UC.RO.one_sub_le_advantage_splitViewROEnv_add_predictROEnv`:
  completeness-free quantitative consistency-vs-unpredictability trade-off
  `1 - pMax <= adv(splitViewROEnv) + adv(predictROEnv)`.
* `Cslib.Crypto.Protocols.UC.RO.not_emulatesDummyWithin_fro`, `not_realizesWithin_fro`,
  `not_realizes_fro`, `not_realizes_froDyadic`: concrete single-`kappa` and asymptotic statistical
  UC impossibility theorems against `fro 2 sample` and `froDyadic 2 Query bits`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework, static
  corruptions, and plain-model unauthenticated-network setup limitations.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background context on ideal random-oracle setup in UC.
-/

namespace Cslib.Crypto.Protocols.UC.RO

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Quantitative consistency-vs-unpredictability trade-off and UC impossibility -/

/-- Exact distinguishing advantage of `splitViewROEnv` at `C = empty` equals `P.splitDisagreeProb`
for every simulator `S` (even computationally unbounded). -/
public theorem advantage_splitViewROEnv_eq_splitDisagreeProb {Query Value S0 S1 Msg : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (splitViewROEnv P preSched midSched q) κ z =
      P.splitDisagreeProb κ (preSched κ) (midSched κ) (q κ) := by
  rw [advantage, eval_exec_real_splitViewROEnv, eval_exec_fro_splitViewROEnv_eq_pure_false,
    Game.advantage_pure_false, PlainROProtocol.splitDisagreeProb]

/-- **Concrete quantitative consistency-vs-unpredictability trade-off**: for every plain-model
unauthenticated-network protocol `P` (with no completeness assumption), every unbounded simulator
`S`, and any upper bound `pMax` on the point masses of `(sample kappa (q kappa)).eval`, the sum
of distinguishing advantages of `splitViewROEnv` and `predictROEnv` against `fro 2 sample` at
`C = empty` is at least `1 - pMax`. -/
public theorem one_sub_le_advantage_splitViewROEnv_add_predictROEnv {Query Value S0 S1 Msg : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (preSched midSched : ℕ → List RORelayDir)
    (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) {pMax : ℝ≥0} (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    1 - pMax ≤
      advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (splitViewROEnv P preSched midSched q) κ z +
      advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (predictROEnv P preSched midSched q) κ z := by
  have hsplit := advantage_splitViewROEnv_eq_splitDisagreeProb sample P preSched midSched q S κ z
  have hpred : P.splitAgreeProb κ (preSched κ) (midSched κ) (q κ) ≤
      pMax + advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (predictROEnv P preSched midSched q) κ z := by
    have htri := Game.succProbability_le_add_of_advantage_le
      (g₀ := (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (predictROEnv P preSched midSched q) κ z).eval)
      (g₁ := (exec (fro 2 sample).toProtocol S ∅
        (predictROEnv P preSched midSched q) κ z).eval)
      (B := advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (predictROEnv P preSched midSched q) κ z) le_rfl
    rw [eval_exec_real_predictROEnv] at htri
    exact htri.trans (add_le_add
      (succProbability_exec_fro_predictROEnv_le sample P preSched midSched q S κ z hpMax) le_rfl)
  refine tsub_le_iff_right.mpr ?_
  calc
    (1 : ℝ≥0) = P.splitAgreeProb κ (preSched κ) (midSched κ) (q κ) +
        P.splitDisagreeProb κ (preSched κ) (midSched κ) (q κ) :=
      (splitAgreeProb_add_splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ)).symm
    _ ≤ (pMax + advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (predictROEnv P preSched midSched q) κ z) +
        advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (splitViewROEnv P preSched midSched q) κ z :=
      add_le_add hpred hsplit.ge
    _ = advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (splitViewROEnv P preSched midSched q) κ z +
        advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (predictROEnv P preSched midSched q) κ z + pMax := by ring

/-- Concrete statistical impossibility against the dummy adversary for `P.toProtocol` realizing
`fro 2 sample` at a single security parameter `kappa`. -/
public theorem not_emulatesDummyWithin_fro {Query Value S0 S1 Msg : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (q0 : Query) (pD qSplit qPred : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {t0 t1 tStep : ℕ} {pMax : ℝ≥0}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ s, (P.onInput0 κ q0 s).IsQueryBounded tStep)
    (hIn1 : ∀ s, (P.onInput1 κ q0 s).IsQueryBounded tStep)
    (hqSplit : t0 + t1 + tStep + 2 ≤ qSplit.eval κ)
    (hqPred : t0 + 2 * t1 + 2 * tStep + 1 ≤ qPred.eval κ)
    (hpMax : ∀ y, ((sample κ q0).eval y).toNNReal ≤ pMax)
    (hgap : err qSplit κ + err qPred κ + pMax < 1) :
    ¬ EmulatesDummyWithin P.toProtocol (fro 2 sample).toProtocol pD err := by
  classical
  rintro ⟨S, _, hadv⟩
  let ZSplit : Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z =>
      if κ' = κ then splitViewROEnv P (fun _ => []) (fun _ => []) (fun _ => q0) κ' z
      else pure false
  let ZPred : Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z =>
      if κ' = κ then predictROEnv P (fun _ => []) (fun _ => []) (fun _ => q0) κ' z
      else pure false
  have hZSplit : ZSplit.PolyBounded qSplit := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [ZSplit, ↓reduceIte] using
        (isQueryBounded_splitViewROEnv_nil P (fun _ => q0) κ' z' h0 h1 hIn0).mono hqSplit
    · simp only [ZSplit, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hZPred : ZPred.PolyBounded qPred := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [ZPred, ↓reduceIte] using
        (isQueryBounded_predictROEnv_nil P (fun _ => q0) κ' z' h0 h1 hIn0 hIn1).mono hqPred
    · simp only [ZPred, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hle1 : advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
      (splitViewROEnv P (fun _ => []) (fun _ => []) (fun _ => q0)) κ [] ≤ err qSplit κ := by
    simpa only [ZSplit, advantage, exec, ↓reduceIte] using hadv ∅ ZSplit qSplit hZSplit κ []
  have hle2 : advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
      (predictROEnv P (fun _ => []) (fun _ => []) (fun _ => q0)) κ [] ≤ err qPred κ := by
    simpa only [ZPred, advantage, exec, ↓reduceIte] using hadv ∅ ZPred qPred hZPred κ []
  have htr := tsub_le_iff_right.mp
    (one_sub_le_advantage_splitViewROEnv_add_predictROEnv sample P (fun _ => []) (fun _ => [])
      (fun _ => q0) S κ [] hpMax)
  exact not_lt_of_ge (htr.trans (add_le_add (add_le_add hle1 hle2) le_rfl)) hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `P.toProtocol` realizing
`fro 2 sample`. -/
public theorem not_realizesWithin_fro {Query Value S0 S1 Msg : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (q0 : Query) (g qSplit qPred : Polynomial ℕ)
    (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {t0 t1 tStep : ℕ} {pMax : ℝ≥0}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ s, (P.onInput0 κ q0 s).IsQueryBounded tStep)
    (hIn1 : ∀ s, (P.onInput1 κ q0 s).IsQueryBounded tStep)
    (hqSplit : t0 + t1 + tStep + 2 ≤ qSplit.eval κ)
    (hqPred : t0 + 2 * t1 + 2 * tStep + 1 ≤ qPred.eval κ)
    (hpMax : ∀ y, ((sample κ q0).eval y).toNNReal ≤ pMax)
    (hgap : err 1 qSplit κ + err 1 qPred κ + pMax < 1) :
    ¬ RealizesWithin P.toProtocol (fro 2 sample) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fro sample P q0 pD qSplit qPred (err 1) κ
      h0 h1 hIn0 hIn1 hqSplit hqPred hpMax hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `P.toProtocol` realizing
`fro 2 sample`: no polynomial-call plain-model unauthenticated-network protocol can statistically
UC-realize `fro 2 sample` whenever `fun kappa => 1 - pMax kappa` is non-negligible. -/
public theorem not_realizes_fro {Query Value S0 S1 Msg : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value)
    (P : PlainROProtocol Query Value S0 S1 Msg) (q : ℕ → Query) (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ᶠ κ in Filter.atTop, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ᶠ κ in Filter.atTop, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput1 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (pMax : ℕ → ℝ≥0)
    (hpMax : ∀ᶠ κ in Filter.atTop, ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax κ)
    (hnonneg : ¬ Negligible (fun κ => 1 - pMax κ)) :
    ¬ Realizes P.toProtocol (fro 2 sample) := by
  classical
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.and (h1.and (hIn0.and hIn1)))
  let qEnv : Polynomial ℕ := p0 + 2 * p1 + 2 * pStep + 2
  let ZSplit : Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z =>
      if N ≤ κ' then splitViewROEnv P (fun _ => []) (fun _ => []) q κ' z else pure false
  let ZPred : Environment 2 Query Value
      (RoutedNetQ 2 Query (PlainRONetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z =>
      if N ≤ κ' then predictROEnv P (fun _ => []) (fun _ => []) q κ' z else pure false
  have hqS : ZSplit.PolyBounded qEnv := fun κ' z' => by
    by_cases hκ : N ≤ κ'
    · obtain ⟨h0', h1', hIn0', _⟩ := hN κ' hκ
      simpa only [ZSplit, hκ, ↓reduceIte] using
        (isQueryBounded_splitViewROEnv_nil P q κ' z' h0' h1' hIn0').mono <| by
          simp only [qEnv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
          omega
    · simp only [ZSplit, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hqP : ZPred.PolyBounded qEnv := fun κ' z' => by
    by_cases hκ : N ≤ κ'
    · obtain ⟨h0', h1', hIn0', hIn1'⟩ := hN κ' hκ
      simpa only [ZPred, hκ, ↓reduceIte] using
        (isQueryBounded_predictROEnv_nil P q κ' z' h0' h1' hIn0' hIn1').mono <| by
          simp only [qEnv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
          omega
    · simp only [ZPred, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  obtain ⟨ν, hν, hadv⟩ := hsim qEnv
  have hle : (fun κ => 1 - pMax κ) ≤ᶠ[Filter.atTop] (fun κ => ν κ + ν κ) := by
    filter_upwards [Filter.eventually_ge_atTop N, hpMax] with κ hκ hpm
    have hle1 : advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (splitViewROEnv P (fun _ => []) (fun _ => []) q) κ [] ≤ ν κ := by
      simpa only [ZSplit, advantage, exec, hκ, ↓reduceIte] using hadv ∅ ZSplit hqS κ []
    have hle2 : advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (predictROEnv P (fun _ => []) (fun _ => []) q) κ [] ≤ ν κ := by
      simpa only [ZPred, advantage, exec, hκ, ↓reduceIte] using hadv ∅ ZPred hqP κ []
    exact (one_sub_le_advantage_splitViewROEnv_add_predictROEnv sample P (fun _ => [])
      (fun _ => []) q S κ [] hpm).trans (add_le_add hle1 hle2)
  exact hnonneg (negligible_of_eventually_le (hν.add hν) hle)

/-- Sharp asymptotic statistical UC impossibility for `froDyadic 2 Query bits`: no polynomial-call
plain-model unauthenticated-network protocol statistically UC-realizes `froDyadic 2 Query bits`
whenever `1 <= bits kappa` infinitely often (exact negation `bits kappa = 0` eventually makes
`froDyadic` eventually deterministic and constant `0`). -/
public theorem not_realizes_froDyadic {Query S0 S1 Msg : Type} [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (P : PlainROProtocol Query ℕ S0 S1 Msg) (q : ℕ → Query)
    (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ᶠ κ in Filter.atTop, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ᶠ κ in Filter.atTop, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput0 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ᶠ κ in Filter.atTop, ∀ s, (P.onInput1 κ (q κ) s).IsQueryBounded (pStep.eval κ))
    (hbits : ∃ᶠ κ in Filter.atTop, 1 ≤ bits κ) :
    ¬ Realizes P.toProtocol (froDyadic 2 Query bits) := by
  refine not_realizes_fro (fun κ _ => dyadicSample bits κ) P q p0 p1 pStep h0 h1 hIn0 hIn1
    (fun κ => ((2 : ℝ≥0) ^ bits κ)⁻¹)
    (Filter.Eventually.of_forall fun κ y => ?_) ?_
  · have hle : (dyadicSample bits κ).eval y ≤ ((((2 : ℝ≥0) ^ bits κ)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simpa only [ENNReal.coe_inv (pow_ne_zero (bits κ) (by norm_num : (2 : ℝ≥0) ≠ 0)),
        ENNReal.coe_pow, ENNReal.coe_ofNat] using eval_dyadicSample_le bits κ y
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)
  · intro hneg
    have hsmall : ∀ᶠ κ in Filter.atTop, 1 - ((2 : ℝ≥0) ^ bits κ)⁻¹ < (1 / 2 : ℝ≥0) := by
      simpa only [pow_zero, one_mul] using
        (hneg 0).eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2)
    obtain ⟨κ, hκ, hlt⟩ := (hbits.and_eventually hsmall).exists
    have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ bits κ := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
    have hinv : ((2 : ℝ≥0) ^ bits κ)⁻¹ ≤ (1 / 2 : ℝ≥0) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) hpow
    have hge : (1 / 2 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
      refine le_tsub_of_add_le_left ?_
      have hadd : ((2 : ℝ≥0) ^ bits κ)⁻¹ + (1 / 2 : ℝ≥0) ≤ 1 / 2 + 1 / 2 :=
        add_le_add hinv le_rfl
      simpa only [add_halves] using hadd
    exact not_lt_of_ge hge hlt

/-! ### Concrete witness protocols and closed non-vacuous examples -/

/-- Honest-consistent uniform protocol: party `0` lazily samples `dyadicSample bits kappa` and
relays `(q, v)` to party `1`, achieving `honestAgreeProb = 1` along `([], [.toParty1])`. -/
private def relayROProtocol (Query : Type) [BEq Query] (bits : ℕ → ℕ) :
    PlainROProtocol Query ℕ (List (Query × ℕ) × Option (Query × ℕ)) (List (Query × ℕ))
      (Query × ℕ) where
  init0 _ := pure ([], none)
  init1 _ := pure []
  onInput0 κ q s :=
    match s.1.lookup q with
    | some v => pure (some v, (s.1, some (q, v)))
    | none => do
      let v ← dyadicSample bits κ
      pure (some v, ((q, v) :: s.1, some (q, v)))
  onInput1 κ q s :=
    match s.lookup q with
    | some v => pure (some v, s)
    | none => do
      let v ← dyadicSample bits κ
      pure (some v, (q, v) :: s)
  send0 _ s := pure (s.2, (s.1, none))
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m s := pure (m :: s)

/-- Constant-zero protocol (`splitAgreeProb = 1`, `splitDisagreeProb = 0`): achieves exact
equality in the `1 - pMax` trade-off with `adv(splitViewROEnv) = 0`. -/
private def constZeroROProtocol (Query : Type) : PlainROProtocol Query ℕ Unit Unit Unit where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ _ _ := pure (some 0, ())
  onInput1 _ _ _ := pure (some 0, ())
  send0 _ _ := pure (none, ())
  recv0 _ _ _ := pure ()
  send1 _ _ := pure (none, ())
  recv1 _ _ _ := pure ()

/-- Always-rejecting protocol (`splitAgreeProb = 0`, `splitDisagreeProb = 1`). -/
private def rejectROProtocol (Query : Type) : PlainROProtocol Query ℕ Unit Unit Unit where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ _ _ := pure (none, ())
  onInput1 _ _ _ := pure (none, ())
  send0 _ _ := pure (none, ())
  recv0 _ _ _ := pure ()
  send1 _ _ := pure (none, ())
  recv1 _ _ _ := pure ()

/-- Fractional coin-flip protocol (`0 < splitAgreeProb = 1/4 < 1`). -/
private noncomputable def halfConstROProtocol (Query : Type) :
    PlainROProtocol Query ℕ Unit Unit Unit where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ _ _ := do
    let b ← ProbComp.uniform Bool
    pure (if b then some 0 else none, ())
  onInput1 _ _ _ := do
    let b ← ProbComp.uniform Bool
    pure (if b then some 0 else none, ())
  send0 _ _ := pure (none, ())
  recv0 _ _ _ := pure ()
  send1 _ _ := pure (none, ())
  recv1 _ _ _ := pure ()

/-- Two-phase random-mask handshake protocol with non-trivial `recv0`, achieving
`honestAgreeProb = 1` along `preSched = [.toParty1, .toParty0]` and `midSched = [.toParty1]`. -/
private noncomputable def handshakeROProtocol (Query : Type) (bits : ℕ → ℕ) :
    PlainROProtocol Query ℕ ((Option Bool × Bool) × Option ℕ) (Option Bool × Option ℕ)
      (Bool × Bool × ℕ) where
  init0 _ := pure ((none, false), none)
  init1 _ := pure (none, none)
  onInput0 κ _ s := do
    let v ← dyadicSample bits κ
    pure (some v, (s.1, some v))
  onInput1 κ _ s :=
    match s.2 with
    | some v => pure (some v, s)
    | none => do
      let v ← dyadicSample bits κ
      pure (some v, s)
  send0 _ s :=
    match s.1, s.2 with
    | (none, _), _ => do
      let k ← ProbComp.uniform Bool
      pure (some (false, k, 0), ((some k, false), s.2))
    | (some k, true), some v => pure (some (true, k, v), ((some k, true), none))
    | _, _ => pure (none, s)
  recv0 _ msg s :=
    if !msg.1 && s.1.1 = some msg.2.1 then pure ((s.1.1, true), s.2) else pure s
  send1 _ s :=
    match s.1 with
    | some k => pure (some (false, k, 0), s)
    | none => pure (none, s)
  recv1 _ msg s :=
    match msg.1 with
    | false => pure (some msg.2.1, s.2)
    | true => pure (s.1, if s.1 = some msg.2.1 then some msg.2.2 else none)

private theorem pure_poly_qb {α : Type} (a : α) (n : ℕ) (κ : ℕ) :
    (pure a : ProbComp α).IsQueryBounded ((Polynomial.C n).eval κ) := by
  rw [Polynomial.eval_C]
  exact OracleComp.IsCostBounded.pure a n

private theorem halfConstROProtocol_splitAgreeProb (κ : ℕ) :
    (halfConstROProtocol Unit).splitAgreeProb κ [] [] () = (1 / 4 : ℝ≥0) := by
  rw [PlainROProtocol.splitAgreeProb, PlainROProtocol.splitAgreeGame]
  have h : (ProbComp.eval do
      let v0? ← (halfConstROProtocol Unit).party0Out κ [] ()
      let v1? ← (halfConstROProtocol Unit).party1Out κ [] [] ()
      pure (decide (v0?.isSome ∧ v0? = v1?))) true = (4 : ℝ≥0∞)⁻¹ := by
    simp only [PlainROProtocol.party0Out, PlainROProtocol.party1Out, halfConstROProtocol,
      runDirectSched, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_apply, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
    simp only [tsum_bool, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some,
      reduceCtorEq, false_and, true_and, decide_false, decide_true, PMF.pure_apply,
      mul_zero, zero_add, add_zero, mul_one]
    have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one, h4]
  rw [Game.succProbability, h, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Closed witness 1: honest-relaying uniform protocol achieves `honestAgreeProb = 1` yet fails
-- `Realizes` against `froDyadic` with `bits kappa = kappa + 1`.
private example :
    (∀ κ, (relayROProtocol Unit (fun k => k + 1)).honestAgreeProb κ [] [.toParty1] () = 1) ∧
      ¬ Realizes (relayROProtocol Unit (fun k => k + 1)).toProtocol
          (froDyadic 2 Unit (fun k => k + 1)) := by
  refine ⟨fun κ => ?_, not_realizes_froDyadic (fun k => k + 1)
    (relayROProtocol Unit (fun k => k + 1)) (fun _ => ())
    (Polynomial.C 0) (Polynomial.C 0) (Polynomial.C 1)
    (Filter.Eventually.of_forall fun κ => pure_poly_qb ([], none) 0 κ)
    (Filter.Eventually.of_forall fun κ => pure_poly_qb [] 0 κ)
    (Filter.Eventually.of_forall fun κ s => by
      simp only [Polynomial.eval_C, relayROProtocol]
      cases s.1.lookup () with
      | some _ => exact OracleComp.IsCostBounded.pure _ 1
      | none => exact (dyadicSample_isQueryBounded _ κ).bind_pure)
    (Filter.Eventually.of_forall fun κ s => by
      simp only [Polynomial.eval_C, relayROProtocol]
      cases s.lookup () with
      | some _ => exact OracleComp.IsCostBounded.pure _ 1
      | none => exact (dyadicSample_isQueryBounded _ κ).bind_pure)
    (Filter.Eventually.of_forall fun κ => by omega).frequently⟩
  rw [PlainROProtocol.honestAgreeProb, PlainROProtocol.honestAgreeGame]
  have h : (ProbComp.eval do
      let s0 ← (relayROProtocol Unit (fun k => k + 1)).init0 κ
      let s1 ← (relayROProtocol Unit (fun k => k + 1)).init1 κ
      let (s0, s1) ← runDirectSched (relayROProtocol Unit (fun k => k + 1)) κ [] s0 s1
      let (v0?, s0) ← (relayROProtocol Unit (fun k => k + 1)).onInput0 κ () s0
      let (_, s1) ← runDirectSched (relayROProtocol Unit (fun k => k + 1)) κ [.toParty1] s0 s1
      let (v1?, _) ← (relayROProtocol Unit (fun k => k + 1)).onInput1 κ () s1
      pure (decide (v0?.isSome ∧ v0? = v1?))) = PMF.pure true := by
    simp only [relayROProtocol, runDirectSched, List.lookup_nil, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.lookup_cons_self,
      Option.isSome_some, true_and, decide_true]
    exact PMF.bind_const _ _
  rw [h]
  exact Game.succProbability_pure_true

-- Closed witness 2: constant-zero protocol has `splitDisagreeProb = 0`, `splitAgreeProb = 1`,
-- yet fails `Realizes` against 1-bit `froDyadic` (`bits kappa = 1`, sharp threshold).
private example :
    (constZeroROProtocol Unit).splitDisagreeProb 0 [] [] () = 0 ∧
      (constZeroROProtocol Unit).splitAgreeProb 0 [] [] () = 1 ∧
      ¬ Realizes (constZeroROProtocol Unit).toProtocol (froDyadic 2 Unit (fun _ => 1)) := by
  refine ⟨?_, ?_, not_realizes_froDyadic (fun _ => 1) (constZeroROProtocol Unit)
    (fun _ => ()) (Polynomial.C 0) (Polynomial.C 0) (Polynomial.C 0)
    (Filter.Eventually.of_forall fun κ => pure_poly_qb () 0 κ)
    (Filter.Eventually.of_forall fun κ => pure_poly_qb () 0 κ)
    (Filter.Eventually.of_forall fun κ _ => pure_poly_qb (some 0, ()) 0 κ)
    (Filter.Eventually.of_forall fun κ _ => pure_poly_qb (some 0, ()) 0 κ)
    (Filter.Eventually.of_forall fun _ => le_rfl).frequently⟩
  · rw [PlainROProtocol.splitDisagreeProb, PlainROProtocol.splitDisagreeGame]
    simp [PlainROProtocol.party0Out, PlainROProtocol.party1Out, constZeroROProtocol,
      runDirectSched, Game.succProbability_pure_false]
  · rw [PlainROProtocol.splitAgreeProb, PlainROProtocol.splitAgreeGame]
    simp [PlainROProtocol.party0Out, PlainROProtocol.party1Out, constZeroROProtocol,
      runDirectSched, Game.succProbability_pure_true]

-- Closed witness 3: rejecting protocol (`splitAgreeProb = 0`, `splitDisagreeProb = 1`).
private example :
    (rejectROProtocol Unit).splitAgreeProb 0 [] [] () = 0 ∧
      (rejectROProtocol Unit).splitDisagreeProb 0 [] [] () = 1 :=
  ⟨by
    rw [PlainROProtocol.splitAgreeProb, PlainROProtocol.splitAgreeGame]
    simp [PlainROProtocol.party0Out, PlainROProtocol.party1Out, rejectROProtocol,
      runDirectSched, Game.succProbability_pure_false],
   by
    rw [PlainROProtocol.splitDisagreeProb, PlainROProtocol.splitDisagreeGame]
    simp [PlainROProtocol.party0Out, PlainROProtocol.party1Out, rejectROProtocol,
      runDirectSched, Game.succProbability_pure_true]⟩

-- Closed witness 4: fractional witness (`0 < splitAgreeProb = 1/4 < 1`), refuting concrete
-- `EmulatesDummyWithin` at error `1/4` against `froDyadic` with `bits = 3` (`pMax = 1/8`).
private example :
    0 < (halfConstROProtocol Unit).splitAgreeProb 0 [] [] () ∧
      (halfConstROProtocol Unit).splitAgreeProb 0 [] [] () < 1 ∧
      ¬ EmulatesDummyWithin (halfConstROProtocol Unit).toProtocol
          (froDyadic 2 Unit (fun _ => 3)).toProtocol 0 (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by
    rw [halfConstROProtocol_splitAgreeProb]
    norm_num,
   by
    rw [halfConstROProtocol_splitAgreeProb]
    norm_num,
   not_emulatesDummyWithin_fro (fun κ _ => dyadicSample (fun _ => 3) κ)
     (halfConstROProtocol Unit) () 0 (3 : Polynomial ℕ) (3 : Polynomial ℕ)
     (fun _ _ => (1 / 4 : ℝ≥0)) 0 (t0 := 0) (t1 := 0) (tStep := 1) (pMax := (1 / 8 : ℝ≥0))
     (OracleComp.IsCostBounded.pure _ 0) (OracleComp.IsCostBounded.pure _ 0)
     (fun _ => ((OracleComp.isCostBounded_map_iff _ _ _).mpr
       (OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1) _)).bind_pure)
     (fun _ => ((OracleComp.isCostBounded_map_iff _ _ _).mpr
       (OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1) _)).bind_pure)
     (by simp) (by simp)
     (fun y => (ENNReal.toNNReal_mono ENNReal.coe_ne_top <|
       (eval_dyadicSample_le (fun _ => 3) 0 y).trans
         (by norm_num : ((2 : ℝ≥0∞) ^ 3)⁻¹ ≤ ((1 / 8 : ℝ≥0) : ℝ≥0∞))).trans_eq
       (ENNReal.toNNReal_coe _))
     (by norm_num)⟩

-- Closed witness 5: two-phase random-mask handshake protocol with non-trivial `recv0`, achieving
-- `honestAgreeProb = 1` along `([.toParty1, .toParty0], [.toParty1])`, instantiating the
-- non-empty-schedule trade-off, and refuting `Realizes` against `froDyadic`.
private example :
    (∀ κ, (handshakeROProtocol Unit (fun k => k + 1)).honestAgreeProb κ
        [.toParty1, .toParty0] [.toParty1] () = 1) ∧
      (∀ (S : ExecAdversary 2 Unit ℕ Unit ℕ
            (RoutedNetQ 2 Unit (PlainRONetQ (Bool × Bool × ℕ)))
            (RoutedNetR ℕ (Option (Bool × Bool × ℕ)))) (κ : ℕ) (z : List Bool),
        1 - (1 / 2 : ℝ≥0) ≤
          advantage (handshakeROProtocol Unit (fun k => k + 1)).toProtocol
            (froDyadic 2 Unit (fun k => k + 1)).toProtocol (dummyAdversary 2 _ _) S ∅
            (splitViewROEnv (handshakeROProtocol Unit (fun k => k + 1))
              (fun _ => [.toParty1, .toParty0]) (fun _ => [.toParty1]) (fun _ => ())) κ z +
          advantage (handshakeROProtocol Unit (fun k => k + 1)).toProtocol
            (froDyadic 2 Unit (fun k => k + 1)).toProtocol (dummyAdversary 2 _ _) S ∅
            (predictROEnv (handshakeROProtocol Unit (fun k => k + 1))
              (fun _ => [.toParty1, .toParty0]) (fun _ => [.toParty1]) (fun _ => ())) κ z) ∧
      ¬ Realizes (handshakeROProtocol Unit (fun k => k + 1)).toProtocol
          (froDyadic 2 Unit (fun k => k + 1)) := by
  refine ⟨fun κ => ?_, fun S κ z => ?_, not_realizes_froDyadic (fun k => k + 1)
    (handshakeROProtocol Unit (fun k => k + 1)) (fun _ => ())
    (Polynomial.C 0) (Polynomial.C 0) (Polynomial.C 1)
    (Filter.Eventually.of_forall fun κ => pure_poly_qb ((none, false), none) 0 κ)
    (Filter.Eventually.of_forall fun κ => pure_poly_qb (none, none) 0 κ)
    (Filter.Eventually.of_forall fun κ _ => by
      simp only [Polynomial.eval_C, handshakeROProtocol]
      exact (dyadicSample_isQueryBounded _ κ).bind_pure)
    (Filter.Eventually.of_forall fun κ s => by
      simp only [Polynomial.eval_C, handshakeROProtocol]
      cases s.2 with
      | some _ => exact OracleComp.IsCostBounded.pure _ 1
      | none => exact (dyadicSample_isQueryBounded _ κ).bind_pure)
    (Filter.Eventually.of_forall fun κ => by omega).frequently⟩
  · rw [PlainROProtocol.honestAgreeProb, PlainROProtocol.honestAgreeGame]
    have h : (ProbComp.eval do
        let s0 ← (handshakeROProtocol Unit (fun k => k + 1)).init0 κ
        let s1 ← (handshakeROProtocol Unit (fun k => k + 1)).init1 κ
        let (s0, s1) ← runDirectSched (handshakeROProtocol Unit (fun k => k + 1)) κ
          [.toParty1, .toParty0] s0 s1
        let (v0?, s0) ← (handshakeROProtocol Unit (fun k => k + 1)).onInput0 κ () s0
        let (_, s1) ← runDirectSched (handshakeROProtocol Unit (fun k => k + 1)) κ
          [.toParty1] s0 s1
        let (v1?, _) ← (handshakeROProtocol Unit (fun k => k + 1)).onInput1 κ () s1
        pure (decide (v0?.isSome ∧ v0? = v1?))) = PMF.pure true := by
      simp only [handshakeROProtocol, runDirectSched, Bool.not_false, Bool.true_and,
        decide_true, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, ↓reduceIte, Option.isSome_some, true_and]
      exact (congrArg (PMF.bind _) (funext fun _ => PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)
    rw [h]
    exact Game.succProbability_pure_true
  · refine one_sub_le_advantage_splitViewROEnv_add_predictROEnv
      (fun κ _ => dyadicSample (fun k => k + 1) κ)
      (handshakeROProtocol Unit (fun k => k + 1))
      (fun _ => [.toParty1, .toParty0]) (fun _ => [.toParty1]) (fun _ => ()) S κ z
      fun y => ?_
    have hpow : (2 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (κ + 1) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by omega : 1 ≤ κ + 1)
    have hle : (dyadicSample (fun k => k + 1) κ).eval y ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      refine (eval_dyadicSample_le (fun k => k + 1) κ y).trans ?_
      have hinv : ((2 : ℝ≥0∞) ^ (κ + 1))⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hpow
      simpa only [one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
        using hinv
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

end Cslib.Crypto.Protocols.UC.RO
