/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security, output correctness, and separations for the empty MPC coalition

This module develops finite-resource concrete-security bounds, `CloseTo` output-correctness lifts,
and sharp separation witnesses for the empty coalition (`∅`) of `ProtocolFamily`:

1. **Concrete budgets and `Game.IndistinguishableWithin` lifts:** `SimulatorFamily.empty` uses
   `0` coin-sampling calls under every cost function (`isCostBounded_emptySimulator`), and
   `Environment.forgetViews` transports concrete `Game.advantage`, `CloseTo`,
   `Game.IndistinguishableWithin`, and `ProtocolFamily.SemiHonestWithin` bounds from any coalition
   `I` to `∅` over arbitrary `{ResourceEmpty ResourceI}` and `{WithinEmpty WithinI}` without
   requiring `S.IsPPT E` or an efficiency certificate for `Environment.forgetViews`.
2. **Output-correctness characterization:** at coalition `∅`, `Protocol.realJoint` and `idealJoint`
   are deterministic lifts of the output distributions (`realJoint_empty_eq_map_outputs`,
   `idealJoint_empty_eq_map_outputs`), so `δ`-closeness between real protocol outputs and
   functionality outputs yields concrete `CloseTo` and `SemiHonestWithin` security against `∅`
   (`closeTo_emptyGame_of_output_closeTo`, `semiHonestWithin_empty_of_output_closeTo`,
   `semiHonestWithin_empty_of_output_eq`).
3. **Sharp separation witnesses:**
   * `wrongOutputFamily` refutes empty-coalition correctness against every `SimulatorFamily` with
     exact advantage `1` (`not_wrongOutputFamily_empty_indistinguishableWithin_lt_one`,
     `not_wrongOutputFamily_empty_semiHonestWithin_lt_one`).
   * `leakyCorrectFamily k` achieves exact `0`-error `SemiHonestWithin` at `∅` for every
     `Resource`, `Within`, and `Encoding` (`leakyCorrectFamily_empty_semiHonestWithin_zero`), yet
     leaks party `0`'s secret `Fin (k + 1)` input to party `1`, giving universal advantage
     `k / (k + 1)` against every simulator (`not_leakyCorrectFamily_indistinguishableWithin_lt`,
     `not_leakyCorrectFamily_semiHonestWithin_lt`) and exact advantage `1` against the constant
     simulator `leakyZeroSim` (`not_leakyCorrectFamily_fixed_indistinguishableWithin_lt_one`).

## Scope and gaps

* Preserves `MPC.EmptyCoalition` and `MPC.Asymptotic` untouched. Like `EmptyCoalition`, the lifts
  from coalition `I` to `∅` transport `Environment.forgetViews` predicates without attaching a
  machine-level PPT certificate to `Environment.forgetViews`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.wrongOutputFamily`, `Cslib.Crypto.Protocols.MPC.wrongOutputEnv`:
  `2`-party protocol family returning wrong outputs (`false` vs `true`) detected at coalition `∅`.
* `Cslib.Crypto.Protocols.MPC.leakyCorrectFamily`, `Cslib.Crypto.Protocols.MPC.leakyCorrectEnv`,
  `Cslib.Crypto.Protocols.MPC.leakyFixedEnv`, `Cslib.Crypto.Protocols.MPC.leakyZeroSim`:
  output-correct `2`-party protocol family (`0`-error secure at `∅`) leaking party `0`'s private
  `Fin (k + 1)` value to coalition `{1}`.

## Main results

* `Cslib.Crypto.Protocols.MPC.isCostBounded_emptySimulator`: `SimulatorFamily.empty` has `0` cost.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.advantage_empty_eq_forgetViews`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.closeTo_emptyGame_of_forgetViews`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.indistinguishableWithin_empty_of_forgetViews`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.indistinguishableWithin_empty_of_forall`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.semiHonestWithin_empty_of_forgetViews`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.semiHonestWithin_empty_of_forall`: concrete `∅`
  transfers from `Environment.forgetViews` over arbitrary resource classes.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.realJoint_empty_eq_map_outputs`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.idealJoint_empty_eq_map_outputs`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.closeTo_emptyGame_of_output_closeTo`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.semiHonestWithin_empty_of_output_closeTo`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.semiHonestWithin_empty_of_output_eq`: empty-coalition
  security from output closeness and exact output correctness.
* `Cslib.Crypto.Protocols.MPC.advantage_wrongOutputFamily_empty_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_wrongOutputFamily_empty_indistinguishableWithin_lt_one`,
  `Cslib.Crypto.Protocols.MPC.not_wrongOutputFamily_empty_semiHonestWithin_lt_one`: exact `1`
  empty-coalition failure separation.
* `Cslib.Crypto.Protocols.MPC.leakyCorrectFamily_empty_semiHonestWithin_zero`,
  `Cslib.Crypto.Protocols.MPC.realGame_leakyCorrectEnv_eq_pure_true`,
  `Cslib.Crypto.Protocols.MPC.idealGame_leakyCorrectEnv_succProbability`,
  `Cslib.Crypto.Protocols.MPC.advantage_leakyCorrectEnv_eq`,
  `Cslib.Crypto.Protocols.MPC.not_leakyCorrectFamily_indistinguishableWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.not_leakyCorrectFamily_semiHonestWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.advantage_leakyFixedEnv_zeroSim_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_leakyCorrectFamily_fixed_indistinguishableWithin_lt_one`:
  `0`-error empty-coalition security alongside `k / (k + 1)` universal and `1` fixed-simulator
  non-lifting separations at `{1}`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

section ConcreteLifts

variable {m : ℕ}

/-- `SimulatorFamily.empty P` makes zero coin-sampling calls under every cost assignment. -/
theorem isCostBounded_emptySimulator (P : ProtocolFamily m) (n : ℕ) (d : P.Desc)
    (xI : (i : (∅ : Finset (Fin m))) → P.In n d i)
    (yI : (i : (∅ : Finset (Fin m))) → P.Out n d i) (cost : ℕ → ℕ) :
    OracleComp.IsCostBounded cost (SimulatorFamily.empty P n d xI yI) 0 :=
  OracleComp.IsCostBounded.pure _ 0

namespace ProtocolFamily

/-- The real-vs-ideal distinguishing advantage against `∅` equals that of `Z.forgetViews I`
against any coalition `I` and simulator family `S`. -/
theorem advantage_empty_eq_forgetViews {P : ProtocolFamily m} (setup : ℕ → PMF P.Desc)
    {I : Finset (Fin m)} (S : SimulatorFamily P I) (Z : Environment P ∅) (n : ℕ) :
    Game.advantage (P.realGame setup ∅ Z n) (P.idealGame setup ∅ (SimulatorFamily.empty P) Z n) =
      Game.advantage (P.realGame setup I (Z.forgetViews I) n)
        (P.idealGame setup I S (Z.forgetViews I) n) := by
  rw [realGame_forgetViews, idealGame_forgetViews]

/-- Statistical closeness `CloseTo` at `Z.forgetViews I` against coalition `I` transfers verbatim to
`∅` with `SimulatorFamily.empty P`. -/
theorem closeTo_emptyGame_of_forgetViews {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc}
    {I : Finset (Fin m)} {S : SimulatorFamily P I} {Z : Environment P ∅} {n : ℕ} {δ : ℝ≥0∞}
    (h : CloseTo (P.realGame setup I (Z.forgetViews I) n)
      (P.idealGame setup I S (Z.forgetViews I) n) δ) :
    CloseTo (P.realGame setup ∅ Z n) (P.idealGame setup ∅ (SimulatorFamily.empty P) Z n) δ := by
  rwa [realGame_forgetViews, idealGame_forgetViews] at h

/-- **Concrete `Game.IndistinguishableWithin` transfer from coalition `I` to `∅`:** over arbitrary
resource predicates `WithinEmpty` and `WithinI`, whenever `WithinEmpty n r Z` implies
`WithinI n (mapRes n r) (Z.forgetViews I)`, concrete `I`-coalition security yields concrete
`∅`-coalition security with `SimulatorFamily.empty P`. -/
theorem indistinguishableWithin_empty_of_forgetViews {ResourceEmpty ResourceI : Type*}
    {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)}
    {S : SimulatorFamily P I}
    {WithinEmpty : ℕ → ResourceEmpty → Environment P ∅ → Prop}
    {WithinI : ℕ → ResourceI → Environment P I → Prop}
    {εI : ℕ → ResourceI → ℝ≥0} (mapRes : ℕ → ResourceEmpty → ResourceI)
    (hforget : ∀ n r Z, WithinEmpty n r Z → WithinI n (mapRes n r) (Z.forgetViews I))
    (hI : Game.IndistinguishableWithin (P.realGame setup I) (P.idealGame setup I S) WithinI εI) :
    Game.IndistinguishableWithin (P.realGame setup ∅)
      (P.idealGame setup ∅ (SimulatorFamily.empty P)) WithinEmpty (fun n r => εI n (mapRes n r)) :=
  fun n r Z hZ => by
    rw [advantage_empty_eq_forgetViews setup S Z n]
    exact hI n (mapRes n r) (Z.forgetViews I) (hforget n r Z hZ)

/-- Unconstrained `Game.IndistinguishableWithin` against coalition `I` (requiring no restriction
on `Z : Environment P I`) transfers to `∅` for every resource type and predicate `WithinEmpty`. -/
theorem indistinguishableWithin_empty_of_forall {ResourceEmpty ResourceI : Type*}
    {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)}
    {S : SimulatorFamily P I}
    (WithinEmpty : ℕ → ResourceEmpty → Environment P ∅ → Prop)
    (rI : ℕ → ResourceEmpty → ResourceI) {εI : ℕ → ResourceI → ℝ≥0}
    (hI : Game.IndistinguishableWithin (P.realGame setup I) (P.idealGame setup I S)
      (fun _ (_ : ResourceI) _ => True) εI) :
    Game.IndistinguishableWithin (P.realGame setup ∅)
      (P.idealGame setup ∅ (SimulatorFamily.empty P)) WithinEmpty
      (fun n r => εI n (rI n r)) :=
  indistinguishableWithin_empty_of_forgetViews rI (fun _ _ _ _ => trivial) hI

/-- Concrete `SemiHonestWithin` against `∅` for any encoding `E`, induced from `I`-coalition
indistinguishability without requiring `S.IsPPT E` or `IsPPT` of `Environment.forgetViews`. -/
theorem semiHonestWithin_empty_of_forgetViews {ResourceEmpty ResourceI : Type*}
    {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)}
    {S : SimulatorFamily P I} (E : P.Encoding)
    {WithinEmpty : ℕ → ResourceEmpty → Environment P ∅ → Prop}
    {WithinI : ℕ → ResourceI → Environment P I → Prop}
    {εI : ℕ → ResourceI → ℝ≥0} (mapRes : ℕ → ResourceEmpty → ResourceI)
    (hforget : ∀ n r Z, WithinEmpty n r Z → WithinI n (mapRes n r) (Z.forgetViews I))
    (hI : Game.IndistinguishableWithin (P.realGame setup I) (P.idealGame setup I S) WithinI εI) :
    P.SemiHonestWithin setup ∅ E WithinEmpty (fun n r => εI n (mapRes n r)) :=
  ⟨SimulatorFamily.empty P, SimulatorFamily.isPPT_empty E,
    indistinguishableWithin_empty_of_forgetViews mapRes hforget hI⟩

/-- Unconstrained `Game.IndistinguishableWithin` at coalition `I` implies concrete
`SemiHonestWithin` against `∅` for every `WithinEmpty` and `Encoding`. -/
theorem semiHonestWithin_empty_of_forall {ResourceEmpty ResourceI : Type*}
    {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)}
    {S : SimulatorFamily P I} (E : P.Encoding)
    (WithinEmpty : ℕ → ResourceEmpty → Environment P ∅ → Prop)
    (rI : ℕ → ResourceEmpty → ResourceI) {εI : ℕ → ResourceI → ℝ≥0}
    (hI : Game.IndistinguishableWithin (P.realGame setup I) (P.idealGame setup I S)
      (fun _ (_ : ResourceI) _ => True) εI) :
    P.SemiHonestWithin setup ∅ E WithinEmpty (fun n r => εI n (rI n r)) :=
  semiHonestWithin_empty_of_forgetViews E rI (fun _ _ _ _ => trivial) hI

/-! ### Empty-coalition output correctness equivalence -/

/-- At `∅`, `proto.realJoint W ∅ x` is determined by its output marginal. -/
theorem realJoint_empty_eq_map_outputs {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (x : (i : Fin m) → In i) :
    proto.realJoint W ∅ x =
      ((proto.realJoint W ∅ x).map Prod.snd).map (fun out => (fun i => isEmptyElim i, out)) := by
  rw [PMF.map_comp]
  have hfn :
      ((fun out : (i : Fin m) → Out i =>
          (fun i : (∅ : Finset (Fin m)) => (isEmptyElim i : PartyView In Coins sc i), out)) ∘
        Prod.snd) = id :=
    funext fun r => Prod.ext (funext fun i => isEmptyElim i) rfl
  rw [hfn, PMF.map_id]

/-- At `∅`, `idealJoint f ∅ S x` is determined solely by `ProbComp.eval (f x)`. -/
theorem idealJoint_empty_eq_map_outputs {spec : MultiOracleSpec} {sc : Schedule m spec}
    {X In Coins Out : Fin m → Type} (f : Functionality m X Out)
    (S : SetupSimulator sc X In Coins Out ∅) (x : (i : Fin m) → X i) :
    ProbComp.eval (idealJoint f ∅ S x) =
      (ProbComp.eval (f x)).map
        (fun out =>
          (fun i : (∅ : Finset (Fin m)) => (isEmptyElim i : PartyView In Coins sc i), out)) := by
  rw [eval_idealJoint]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  have hS : ProbComp.eval (S ((∅ : Finset (Fin m)).restrict x) ((∅ : Finset (Fin m)).restrict y)) =
      PMF.pure (fun i : (∅ : Finset (Fin m)) => (isEmptyElim i : PartyView In Coins sc i)) := by
    ext v
    have hv : v = fun i => isEmptyElim i := funext fun i => isEmptyElim i
    subst hv
    simp only [PMF.pure_apply, ↓reduceIte]
    have hsum : (∑' w, (ProbComp.eval (S ((∅ : Finset (Fin m)).restrict x)
        ((∅ : Finset (Fin m)).restrict y))) w) = 1 := PMF.tsum_coe _
    rwa [tsum_eq_single (fun i => isEmptyElim i) (fun w hw =>
      False.elim (hw (funext fun i => isEmptyElim i)))] at hsum
  simp [hS, PMF.pure_map]

/-- Output closeness (`CloseTo` between protocol and functionality outputs) implies `CloseTo`
between the real and ideal empty-coalition games for every environment `Z : Environment P ∅`. -/
theorem closeTo_emptyGame_of_output_closeTo {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc}
    {n : ℕ} {δ : ℝ≥0∞}
    (h : ∀ d x, CloseTo (((P.protocol n d).realJoint (P.world n d) ∅ x).map Prod.snd)
      (ProbComp.eval (P.functionality n d x)) δ)
    (Z : Environment P ∅) :
    CloseTo (P.realGame setup ∅ Z n) (P.idealGame setup ∅ (SimulatorFamily.empty P) Z n) δ := by
  simp only [realGame, idealGame, PMF.monad_bind_eq_bind]
  peel_binds
  rw [realJoint_empty_eq_map_outputs (P.protocol n d),
    idealJoint_empty_eq_map_outputs (P.functionality n d)]
  exact CloseTo.bind_left
    ((h d c.inputs).map (fun out =>
      (fun i : (∅ : Finset (Fin m)) =>
        (isEmptyElim i : PartyView (P.In n d) (P.Coins n d) (P.sc n d) i), out)))
    fun r => ProbComp.eval (Z.guess n d c.state r)

/-- **Concrete `SemiHonestWithin` from output closeness:** if at each `(n, d, x)` the protocol's
output distribution is within statistical distance `ε n` of the functionality output, then `P` is
`SemiHonestWithin setup ∅ E Within (fun n _ => ε n)` for every `{Resource}` and `{Within}`. -/
theorem semiHonestWithin_empty_of_output_closeTo {Resource : Type*} {P : ProtocolFamily m}
    (setup : ℕ → PMF P.Desc) (E : P.Encoding)
    (Within : ℕ → Resource → Environment P ∅ → Prop) (ε : ℕ → ℝ≥0)
    (h : ∀ n d x, CloseTo (((P.protocol n d).realJoint (P.world n d) ∅ x).map Prod.snd)
      (ProbComp.eval (P.functionality n d x)) (ε n : ℝ≥0∞)) :
    P.SemiHonestWithin setup ∅ E Within (fun n _ => ε n) :=
  ⟨SimulatorFamily.empty P, SimulatorFamily.isPPT_empty E, fun n _ Z _ =>
    Game.closeTo_iff_advantage_le.mp
      (closeTo_emptyGame_of_output_closeTo (setup := setup) (h n) Z)⟩

/-- Exact equality of real and ideal output distributions yields `0`-error concrete
`SemiHonestWithin` against `∅` for every `{Resource}`, `{Within}`, and `Encoding`. -/
theorem semiHonestWithin_empty_of_output_eq {Resource : Type*} {P : ProtocolFamily m}
    (setup : ℕ → PMF P.Desc) (E : P.Encoding)
    (Within : ℕ → Resource → Environment P ∅ → Prop)
    (h : ∀ n d x, ((P.protocol n d).realJoint (P.world n d) ∅ x).map Prod.snd =
      ProbComp.eval (P.functionality n d x)) :
    P.SemiHonestWithin setup ∅ E Within (fun _ _ => 0) :=
  semiHonestWithin_empty_of_output_closeTo setup E Within (fun _ => 0) fun n d x => by
    rw [h n d x]; exact CloseTo.refl _

end ProtocolFamily

end ConcreteLifts

/-! ### Concrete empty-coalition failure and non-lifting separations -/

section Separations

/-- Canonical `2`-party protocol family whose parties always output `false` while the
functionality outputs `true`. -/
@[expose] def wrongOutputFamily : ProtocolFamily 2 where
  Desc := Unit
  spec _ _ := noOracleSpec
  sc _ _ := []
  In _ _ _ := Bool
  Coins _ _ _ := Unit
  Out _ _ _ := Bool
  protocol _ _ :=
    { sampleCoins _ := pure ()
      steps := .done fun _ _ => false }
  world _ _ := noOracleWorld
  functionality _ _ := Functionality.ofDeterministic fun _ _ => true

/-- Deterministic `∅`-environment checking party `0`'s output on `wrongOutputFamily`. -/
@[expose] def wrongOutputEnv : Environment wrongOutputFamily ∅ where
  choose _ _ := pure ⟨fun _ => false, []⟩
  guess _ _ _ r := pure (r.2 0)

/-- Against every `SimulatorFamily` for `∅`, `wrongOutputEnv` distinguishes real from ideal
execution with exact advantage `1`. -/
theorem advantage_wrongOutputFamily_empty_eq_one (setup : ℕ → PMF Unit)
    (S : SimulatorFamily wrongOutputFamily ∅) (n : ℕ) :
    Game.advantage (wrongOutputFamily.realGame setup ∅ wrongOutputEnv n)
      (wrongOutputFamily.idealGame setup ∅ S wrongOutputEnv n) = 1 := by
  have hreal : wrongOutputFamily.realGame setup ∅ wrongOutputEnv n = PMF.pure false := by
    simp only [ProtocolFamily.realGame]
    simp_rw [Protocol.realJoint, Protocol.evalWith_eq]
    dsimp only [wrongOutputFamily]
    simp only [pmf_norm]
    drop_uniform with d
    cases d
    simp [wrongOutputFamily, wrongOutputEnv, Steps.evalWith_done, Protocol.outputOfView,
      Steps.outputAt]
  have hideal : wrongOutputFamily.idealGame setup ∅ S wrongOutputEnv n = PMF.pure true := by
    simp only [ProtocolFamily.idealGame]
    simp_rw [ProtocolFamily.idealJoint_empty_eq_map_outputs]
    dsimp only [wrongOutputFamily]
    simp only [pmf_norm]
    drop_uniform with d
    cases d
    simp [wrongOutputFamily, wrongOutputEnv, Functionality.ofDeterministic]
  rw [hreal, hideal]
  simp [Game.advantage, Game.succProbability]

/-- No `Game.IndistinguishableWithin` bound strictly below `1` holds at `∅` on `wrongOutputFamily`
over any `{Resource}` and `{Within}` admitting `wrongOutputEnv`. -/
theorem not_wrongOutputFamily_empty_indistinguishableWithin_lt_one {Resource : Type*}
    (setup : ℕ → PMF Unit) (S : SimulatorFamily wrongOutputFamily ∅)
    (Within : ℕ → Resource → Environment wrongOutputFamily ∅ → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (hw : Within n₀ r₀ wrongOutputEnv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (wrongOutputFamily.realGame setup ∅)
      (wrongOutputFamily.idealGame setup ∅ S) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ wrongOutputEnv hw ?_
  rwa [advantage_wrongOutputFamily_empty_eq_one]

/-- No `SemiHonestWithin` bound strictly below `1` holds at `∅` on `wrongOutputFamily` for any
encoding `E` and `{Within}` admitting `wrongOutputEnv`. -/
theorem not_wrongOutputFamily_empty_semiHonestWithin_lt_one {Resource : Type*}
    (setup : ℕ → PMF Unit) (E : wrongOutputFamily.Encoding)
    (Within : ℕ → Resource → Environment wrongOutputFamily ∅ → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (hw : Within n₀ r₀ wrongOutputEnv) (hε : ε n₀ r₀ < 1) :
    ¬ wrongOutputFamily.SemiHonestWithin setup ∅ E Within ε := by
  rintro ⟨S, _, hind⟩
  exact not_wrongOutputFamily_empty_indistinguishableWithin_lt_one setup S Within ε n₀ r₀ hw hε hind

/-- `2`-party protocol family over `Fin (k + 1)` that computes `![x 0, 0]` faithfully (hence is
`0`-error secure against `∅`) while sending `x 0` in the clear to party `1`. -/
@[expose] def leakyCorrectFamily (k : ℕ) : ProtocolFamily 2 where
  Desc := Unit
  spec _ _ := noOracleSpec
  sc _ _ := [.message 0 1 (Fin (k + 1))]
  In _ _ _ := Fin (k + 1)
  Coins _ _ _ := Unit
  Out _ _ _ := Fin (k + 1)
  protocol _ _ :=
    { sampleCoins _ := pure ()
      steps := .message (sender := 0) (receiver := 1) (fun st => st.1)
        (.done fun i ⟨⟨x, _⟩, _⟩ => if i = 0 then x else 0) }
  world _ _ := noOracleWorld
  functionality _ _ := Functionality.ofDeterministic fun x i => if i = 0 then x 0 else 0

/-- **Empty-coalition `0`-error security of `leakyCorrectFamily k`:** for every `k`, `setup`, `E`,
and `{Within}`, `leakyCorrectFamily k` is `0`-error `SemiHonestWithin` at `∅`. -/
theorem leakyCorrectFamily_empty_semiHonestWithin_zero {Resource : Type*} (k : ℕ)
    (setup : ℕ → PMF Unit) (E : (leakyCorrectFamily k).Encoding)
    (Within : ℕ → Resource → Environment (leakyCorrectFamily k) ∅ → Prop) :
    (leakyCorrectFamily k).SemiHonestWithin setup ∅ E Within (fun _ _ => 0) := by
  refine ProtocolFamily.semiHonestWithin_empty_of_output_eq setup E Within fun _ d x => ?_
  cases d
  rw [Protocol.realJoint, Protocol.evalWith_eq]
  simp only [leakyCorrectFamily, Steps.evalWith_message, Steps.evalWith_done,
    Protocol.outputOfView, Steps.outputAt, Functionality.ofDeterministic,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq] at x ⊢
  have hconst : (fun i : Fin 2 => if i = 0 then x i else 0) =
      (fun i : Fin 2 => if i = 0 then x 0 else 0) :=
    funext fun i => by split_ifs with hi <;> simp [hi]
  simp only [hconst, PMF.bind_const]

/-- `{1}`-coalition environment sampling a uniform `b : Fin (k + 1)` for party `0` and checking
whether party `1`'s received message equals party `0`'s output. -/
@[expose] noncomputable def leakyCorrectEnv (k : ℕ) : Environment (leakyCorrectFamily k) {1} where
  choose _ _ := do
    let b ← $ᵗ Fin (k + 1)
    return ⟨![b, 0], []⟩
  guess _ _ _ r :=
    let recv : Fin (k + 1) := (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
    let out0 : Fin (k + 1) := r.2 0
    pure (decide (recv = out0))

/-- In the real execution of `leakyCorrectFamily k`, `leakyCorrectEnv k` accepts with probability
`1`. -/
theorem realGame_leakyCorrectEnv_eq_pure_true (k : ℕ) (setup : ℕ → PMF Unit) (n : ℕ) :
    (leakyCorrectFamily k).realGame setup {1} (leakyCorrectEnv k) n = PMF.pure true := by
  simp only [ProtocolFamily.realGame]
  simp_rw [Protocol.realJoint, Protocol.evalWith_eq]
  simp only [leakyCorrectFamily, leakyCorrectEnv, Steps.evalWith_message, Steps.evalWith_done,
    Protocol.outputOfView, Steps.outputAt, bind_pure_comp, ProbComp.eval_uniform, pmf_norm]
  drop_uniform with d
  simp

private noncomputable def leakyZeroInputSim {k : ℕ}
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    ProbComp ((i : ({1} : Finset (Fin 2))) →
      PartyView ((leakyCorrectFamily k).In n ()) ((leakyCorrectFamily k).Coins n ())
        ((leakyCorrectFamily k).sc n ()) i) :=
  S n () (fun _ => show (leakyCorrectFamily k).In n () _ from (0 : Fin (k + 1)))
    (fun _ => show (leakyCorrectFamily k).Out n () _ from (0 : Fin (k + 1)))

private theorem idealGame_leakyCorrectEnv_eq (k : ℕ) (setup : ℕ → PMF Unit)
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    (leakyCorrectFamily k).idealGame setup {1} S (leakyCorrectEnv k) n =
      (ProbComp.eval (leakyZeroInputSim S n)).bind fun v =>
        (PMF.uniformOfFintype (Fin (k + 1))).map fun b =>
          decide ((v ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl = b) := by
  have hSim : ∀ b : Fin (k + 1),
      S n () (({1} : Finset (Fin 2)).restrict ![b, (0 : Fin (k + 1))])
        (({1} : Finset (Fin 2)).restrict fun i : Fin 2 =>
          if i = 0 then ![b, (0 : Fin (k + 1))] 0 else (0 : Fin (k + 1))) =
        leakyZeroInputSim S n := by
    intro b
    refine congrArg₂ (S n ()) ?_ ?_ <;>
      (funext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl)
  simp only [ProtocolFamily.idealGame]
  simp_rw [eval_idealJoint]
  dsimp only [leakyCorrectFamily]
  simp only [pmf_norm]
  drop_uniform with d
  cases d
  simp only [leakyCorrectFamily, leakyCorrectEnv, Functionality.ofDeterministic,
    ProbComp.eval_uniform, pmf_norm]
  refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (by pmf_swap)
  have heq :
      S n PUnit.unit (({1} : Finset (Fin 2)).restrict ![b, (0 : Fin (k + 1))])
        (({1} : Finset (Fin 2)).restrict fun i : Fin 2 =>
          if i = 0 then ![b, (0 : Fin (k + 1))] 0 else (0 : Fin (k + 1))) =
        leakyZeroInputSim S n := hSim b
  simp only [Matrix.cons_val_zero, ↓reduceIte]
  exact congrArg (fun p => (ProbComp.eval p).bind _) heq

/-- Against **every** simulator `S`, `leakyCorrectEnv k` accepts in the ideal game with exact
probability `(k + 1)⁻¹`. -/
theorem idealGame_leakyCorrectEnv_succProbability (k : ℕ) (setup : ℕ → PMF Unit)
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    Game.succProbability
        ((leakyCorrectFamily k).idealGame setup {1} S (leakyCorrectEnv k) n) =
      ((k : ℝ≥0) + 1)⁻¹ := by
  have heval :
      ((leakyCorrectFamily k).idealGame setup {1} S (leakyCorrectEnv k) n) true =
        ((k : ℝ≥0∞) + 1)⁻¹ := by
    rw [idealGame_leakyCorrectEnv_eq, PMF.bind_apply]
    have hrow : ∀ v : (i : ({1} : Finset (Fin 2))) →
        PartyView ((leakyCorrectFamily k).In n ()) ((leakyCorrectFamily k).Coins n ())
          ((leakyCorrectFamily k).sc n ()) i,
        ((PMF.uniformOfFintype (Fin (k + 1))).map fun b : Fin (k + 1) =>
          decide ((v ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl = b)) true =
          ((k : ℝ≥0∞) + 1)⁻¹ := by
      intro v
      let g : Fin (k + 1) := (v ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
      rw [PMF.map_apply, tsum_eq_single g (fun b hb => by simp [g, hb.symm])]
      simp [g, PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp_rw [hrow]
    rw [ENNReal.tsum_mul_right, (ProbComp.eval (leakyZeroInputSim S n)).tsum_coe, one_mul]
  have hnn := congrArg ENNReal.toNNReal heval
  simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_add
    (ENNReal.natCast_ne_top k) ENNReal.one_ne_top, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_one] using hnn

/-- Universal `{1}`-coalition distinguishing advantage `k / (k + 1)` on `leakyCorrectFamily k`
against every simulator `S` (`1 / 2` for `k = 1`, approaching `1` as `k` grows). -/
theorem advantage_leakyCorrectEnv_eq (k : ℕ) (setup : ℕ → PMF Unit)
    (S : SimulatorFamily (leakyCorrectFamily k) {1}) (n : ℕ) :
    Game.advantage ((leakyCorrectFamily k).realGame setup {1} (leakyCorrectEnv k) n)
        ((leakyCorrectFamily k).idealGame setup {1} S (leakyCorrectEnv k) n) =
      (k : ℝ≥0) / ((k : ℝ≥0) + 1) := by
  rw [realGame_leakyCorrectEnv_eq_pure_true, Game.advantage,
    idealGame_leakyCorrectEnv_succProbability]
  have hreal : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [hreal, NNReal.nnDist_eq]
  have hle : ((k : ℝ≥0) + 1)⁻¹ ≤ (1 : ℝ≥0) := inv_le_one_of_one_le₀ (by simp)
  have h0 : (0 : ℝ≥0) ≤ (1 : ℝ≥0) - ((k : ℝ≥0) + 1)⁻¹ := bot_le
  rw [tsub_eq_zero_of_le hle, max_eq_left h0]
  have hpos : (0 : ℝ≥0) < (k : ℝ≥0) + 1 := by positivity
  rw [eq_div_iff hpos.ne']
  rw [tsub_mul, one_mul, inv_mul_cancel₀ hpos.ne', add_tsub_cancel_right]

/-- **Non-lifting separation (`{1}` vs `∅`):** although `leakyCorrectFamily k` is `0`-error
secure against `∅`, no `Game.IndistinguishableWithin` bound `< k / (k + 1)` holds at `{1}`
over any `{Within}` admitting `leakyCorrectEnv k`. -/
theorem not_leakyCorrectFamily_indistinguishableWithin_lt {Resource : Type*} (k : ℕ)
    (setup : ℕ → PMF Unit) (S : SimulatorFamily (leakyCorrectFamily k) {1})
    (Within : ℕ → Resource → Environment (leakyCorrectFamily k) {1} → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) (hw : Within n₀ r₀ (leakyCorrectEnv k))
    (hε : ε n₀ r₀ < (k : ℝ≥0) / ((k : ℝ≥0) + 1)) :
    ¬ Game.IndistinguishableWithin ((leakyCorrectFamily k).realGame setup {1})
      ((leakyCorrectFamily k).idealGame setup {1} S) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ (leakyCorrectEnv k) hw ?_
  rwa [advantage_leakyCorrectEnv_eq]

/-- No `SemiHonestWithin` bound `< k / (k + 1)` holds at `{1}` on `leakyCorrectFamily k` for any
encoding `E` and `{Within}` admitting `leakyCorrectEnv k`. -/
theorem not_leakyCorrectFamily_semiHonestWithin_lt {Resource : Type*} (k : ℕ)
    (setup : ℕ → PMF Unit) (E : (leakyCorrectFamily k).Encoding)
    (Within : ℕ → Resource → Environment (leakyCorrectFamily k) {1} → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) (hw : Within n₀ r₀ (leakyCorrectEnv k))
    (hε : ε n₀ r₀ < (k : ℝ≥0) / ((k : ℝ≥0) + 1)) :
    ¬ (leakyCorrectFamily k).SemiHonestWithin setup {1} E Within ε := by
  rintro ⟨S, _, hind⟩
  exact not_leakyCorrectFamily_indistinguishableWithin_lt k setup S Within ε n₀ r₀ hw hε hind

/-- Fixed non-zero input environment (`x 0 = 1`) for `leakyCorrectFamily k` (`1 ≤ k`). -/
@[expose] def leakyFixedEnv (k : ℕ) : Environment (leakyCorrectFamily k) {1} where
  choose _ _ := pure ⟨![⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, 0], []⟩
  guess _ _ _ r :=
    let recv : Fin (k + 1) := (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
    pure (decide (recv = ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))

/-- Constant zero-view simulator for `leakyCorrectFamily k`. -/
@[expose] def leakyZeroSim (k : ℕ) : SimulatorFamily (leakyCorrectFamily k) {1} :=
  fun _ _ _ _ => pure fun _ => ⟨(0 : Fin (k + 1)), (), (fun _ => (0 : Fin (k + 1)), ())⟩

/-- Against `leakyZeroSim k` (`1 ≤ k`), `leakyFixedEnv k` distinguishes real from ideal with exact
advantage `1`. -/
theorem advantage_leakyFixedEnv_zeroSim_eq_one {k : ℕ} (hk : 1 ≤ k) (setup : ℕ → PMF Unit)
    (n : ℕ) :
    Game.advantage ((leakyCorrectFamily k).realGame setup {1} (leakyFixedEnv k) n)
      ((leakyCorrectFamily k).idealGame setup {1} (leakyZeroSim k) (leakyFixedEnv k) n) = 1 := by
  have h1 : (0 : Fin (k + 1)) ≠ ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)] at hv
  have hreal : (leakyCorrectFamily k).realGame setup {1} (leakyFixedEnv k) n = PMF.pure true := by
    simp only [ProtocolFamily.realGame]
    simp_rw [Protocol.realJoint, Protocol.evalWith_eq]
    simp [leakyCorrectFamily, leakyFixedEnv, Steps.evalWith_message, Steps.evalWith_done,
      Round.deliverMessage, Protocol.outputOfView, Steps.outputAt]
  have hideal : (leakyCorrectFamily k).idealGame setup {1} (leakyZeroSim k) (leakyFixedEnv k) n =
      PMF.pure false := by
    simp only [ProtocolFamily.idealGame]
    simp_rw [eval_idealJoint]
    simp [leakyCorrectFamily, leakyZeroSim, leakyFixedEnv, h1]
  rw [hreal, hideal]
  simp [Game.advantage, Game.succProbability]

/-- Exact `= 1` impossibility refutation for `leakyZeroSim k` (`1 ≤ k`) over any `{Within}`
admitting `leakyFixedEnv k`. -/
theorem not_leakyCorrectFamily_fixed_indistinguishableWithin_lt_one {Resource : Type*}
    {k : ℕ} (hk : 1 ≤ k) (setup : ℕ → PMF Unit)
    (Within : ℕ → Resource → Environment (leakyCorrectFamily k) {1} → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource) (hw : Within n₀ r₀ (leakyFixedEnv k))
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin ((leakyCorrectFamily k).realGame setup {1})
      ((leakyCorrectFamily k).idealGame setup {1} (leakyZeroSim k)) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ (leakyFixedEnv k) hw ?_
  rwa [advantage_leakyFixedEnv_zeroSim_eq_one hk]

end Separations

end Cslib.Crypto.Protocols.MPC
