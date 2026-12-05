/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Game.Transport
public import CslibFrontier.Crypto.Protocols.UC.Adaptive
public import CslibFrontier.Crypto.Protocols.UC.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontierTests.Crypto.UCCoinTossingPPT

/-!
# Client Tests for Concrete Machine-Polymorphic UC Security and Model-Independent Transport

Exercises `UCBudget`, `UCBudget.ofAttackResources`, `CallBudget`, `Game.CostTransformer` (Mathlib
`OrderHom`), `Game.GameTransport`, `ClockOutputBudget`, `ConcreteProfile`, `ConcreteWitness`,
`ConcreteEmulatesWith`, concrete composition (`ConcreteEmulatesWith.trans`,
`oneChild_of_emulatesWith`, `EmulatesWithin.trans`), and both unification bridges:

1. Componentwise `UCBudget.Fits` coordinate-rejection checks, `AttackResources.Fits` bridge
   requiring explicit full-reply-length bounds (`replyBits` prefix separation), and
   `Game.CostTransformer` (`OrderHom`) composition.
2. `ClockOutputBudget.IsPolynomial` growing-degree rejection, finite-control boundary checks, and
   end-to-end strict-PPT Coin Tossing (`coinTossProtocol` -> `fcoin.toProtocol`) recovering
   `Computational.EmulatesOn` via the one-way bridge and driving `coinToss_nonvacuous_fairCoin`.
3. Call-bounded unification (`callConcreteProfile` over `CallBudget`, separate from per-port
   `UCBudget.queries` via private-sample rejection witness), strengthened `EmulatesWithin.trans`
   (without `hmono`), and concrete one-child composition (`oneChild_of_emulatesWith` + `trans`)
   instantiating `roCommitProtocol` inside `coinTossHybrid`.
4. Checked non-static consumers of `Game.GameTransport` against adaptive UC
   (`UC.AdaptiveEmulatesWithin`, `adaptiveExec`) and global-setup UC (`UC.GEmulatesWithin`,
   `GlobalExec`), plus parameter-, budget-, and hop-indexed `GameTransport.hybrid`.
5. Non-vacuity advantage-1 negative witnesses proving `Game.GameTransport`, `ConcreteWitness`, and
   `ConcreteEmulatesWith` fail whenever `ε < 1`.
-/

public section

namespace CslibFrontierTests.Crypto.UCConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Crypto.Protocols.UC Cslib.Probability
open Polynomial Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Componentwise `UCBudget.Fits`, `AttackResources` bridge, and `OrderHom` transformers -/

/-- Sample two-port budget fixture used for componentwise `Fits` checks. -/
@[expose] def sampleBudget : UCBudget Bool :=
  ⟨10, 4, 8, fun b => if b then 3 else 5, fun b => if b then 16 else 32⟩

example : (⟨10, 4, 8, fun b => if b then 3 else 5, fun b => if b then 16 else 32⟩ :
    UCBudget Bool).Fits sampleBudget := by
  refine ⟨le_rfl, le_rfl, le_rfl, fun b => by cases b <;> simp [sampleBudget],
    fun b => by cases b <;> simp [sampleBudget]⟩

-- Slack in every other coordinate (1000 vs 0/1) cannot compensate for excess `time` (11 > 10).
example : ¬ (⟨11, 0, 0, fun _ => 0, fun _ => 0⟩ : UCBudget Bool).Fits
    ⟨10, 1000, 1000, fun _ => 1000, fun _ => 1000⟩ := by
  intro h
  have : (11 : ℕ) ≤ 10 := h.time
  omega

-- Excess `codeSize` (5 > 4) fails `Fits`.
example : ¬ (⟨0, 5, 0, fun _ => 0, fun _ => 0⟩ : UCBudget Bool).Fits sampleBudget := by
  intro h
  have : (5 : ℕ) ≤ 4 := h.codeSize
  omega

-- Excess `workspace` (9 > 8) fails `Fits`.
example : ¬ (⟨0, 0, 9, fun _ => 0, fun _ => 0⟩ : UCBudget Bool).Fits sampleBudget := by
  intro h
  have : (9 : ℕ) ≤ 8 := h.workspace
  omega

-- Excess `queries false` (6 > 5) fails `Fits` even when `queries true` has slack.
example : ¬ (⟨0, 0, 0, fun b => if b then 0 else 6, fun _ => 0⟩ : UCBudget Bool).Fits
    sampleBudget := by
  intro h
  have : (6 : ℕ) ≤ 5 := by simpa [sampleBudget] using h.queries false
  omega

-- Excess `maxMsgLen true` (17 > 16) fails `Fits` even when `maxMsgLen false` has slack.
example : ¬ (⟨0, 0, 0, fun _ => 0, fun b => if b then 17 else 0⟩ : UCBudget Bool).Fits
    sampleBudget := by
  intro h
  have : (17 : ℕ) ≤ 16 := by simpa [sampleBudget] using h.maxMsgLen true
  omega

-- Explicit bridge from `Game.AttackResources.Fits` together with explicit full-reply bounds
-- to `UCBudget.Fits`, keeping `replyBits` (attack-read prefix) distinct from full message length.
example (used budget : Game.AttackResources) {usedFullReply budgetFullReply : ℕ}
    (h : used.Fits budget) (hrep : usedFullReply ≤ budgetFullReply) :
    (UCBudget.ofAttackResources Bool used usedFullReply).Fits
      (UCBudget.ofAttackResources Bool budget budgetFullReply) :=
  UCBudget.fits_of_attackResources_fits Bool h hrep

-- A small `AttackResources.execution.replyBits` (`1`) does not bound a longer full reply (`8`)
-- under `UCBudget.ofAttackResources`, even when `used.Fits budget` holds with `replyBits = 1`.
example (used budget : Game.AttackResources) (hreq : used.execution.requestBits = 0)
    (hbreq : budget.execution.requestBits = 0) :
    ¬ (UCBudget.ofAttackResources Bool used 8).Fits
        (UCBudget.ofAttackResources Bool budget 1) := by
  intro h
  have hlen : (8 : ℕ) ≤ 1 := by
    simpa [UCBudget.ofAttackResources, hreq, hbreq] using h.maxMsgLen true
  omega

/-- Constant two-port overhead budget used in transformer composition tests. -/
@[expose] def shiftBudget : UCBudget Bool :=
  ⟨2, 1, 3, fun b => if b then 1 else 2, fun _ => 4⟩

/-- Composite cost transformer `scale 2 ∘ addConst shiftBudget` on two-port budgets. -/
@[expose] def testTransformer : CostTransformer (UCBudget Bool) (UCBudget Bool) :=
  (CostTransformer.scale (fun _ => 2)).comp (CostTransformer.addConst (fun _ => shiftBudget))

example : (testTransformer 7 sampleBudget).time = 24 ∧
    (testTransformer 7 sampleBudget).codeSize = 10 ∧
    (testTransformer 7 sampleBudget).queries true = 8 ∧
    (testTransformer 7 sampleBudget).maxMsgLen false = 72 := by
  simp only [testTransformer, CostTransformer.comp_apply, CostTransformer.scale,
    CostTransformer.addConst, sampleBudget, shiftBudget]
  decide

theorem testTransformer_preserves_isPolynomial :
    testTransformer.Preserves UCBudget.IsPolynomial UCBudget.IsPolynomial :=
  CostTransformer.Preserves.comp
    (CostTransformer.preserves_scale (PolynomiallyBounded.const 2))
    (CostTransformer.preserves_addConst (UCBudget.IsPolynomial.const shiftBudget))

example : UCBudget.IsPolynomial
    (fun κ => (testTransformer κ ⟨κ ^ 2, 1, κ, fun _ => κ, fun _ => 2 * κ⟩)) := by
  refine testTransformer_preserves_isPolynomial _ ?_
  exact ⟨.pow .id 2, .const 1, .id, fun _ => .id, fun _ => (PolynomiallyBounded.const 2).mul .id⟩

-- `ClockOutputBudget.IsPolynomial` keeps the oracle-clock degree exponent and all four
-- finite-control dimensions uniformly bounded, rejecting growing degree or growing state counts.
example : ¬ ClockOutputBudget.IsPolynomial (fun κ => ⟨κ, κ, 0, 0, 0, 0, 0, 0⟩) := by
  intro h
  obtain ⟨D, hD⟩ := h.testerDegree
  exact absurd (hD (D + 1)) (by simp)

example : ¬ ClockOutputBudget.IsPolynomial (fun κ => ⟨0, 0, 0, κ, 0, 0, 0, 0⟩) := by
  intro h
  obtain ⟨S, hS⟩ := h.testerStates
  exact absurd (hS (S + 1)) (by simp)

example : ¬ ClockOutputBudget.IsPolynomial (fun κ => ⟨0, 0, 0, 0, 0, 0, 0, κ⟩) := by
  intro h
  obtain ⟨S, hS⟩ := h.samplerStates
  exact absurd (hS (S + 1)) (by simp)

-- Coordinatewise `≤` on `ClockOutputBudget` rejects insufficient finite-control state bounds even
-- when all clock and tape coordinates have slack.
example : ¬ (⟨0, 0, 0, 5, 0, 0, 0, 0⟩ : ClockOutputBudget) ≤
    ⟨1000, 1000, 1000, 4, 1000, 1000, 1000, 1000⟩ := by
  intro h
  have : (5 : ℕ) ≤ 4 := h.2.2.2.1
  omega

example : ¬ (⟨0, 0, 0, 0, 0, 0, 0, 5⟩ : ClockOutputBudget) ≤
    ⟨1000, 1000, 1000, 1000, 1000, 1000, 1000, 4⟩ := by
  intro h
  have : (5 : ℕ) ≤ 4 := h.2.2.2.2.2.2.2
  omega

-- `computationalConcreteProfile` enforces `Nat.card Control ≤ b.testerStates` and
-- `Nat.card State ≤ b.samplerStates`: because every realizing `MultiTapePTM` has an initial state
-- (`Nonempty`), zero finite-control states reject both tester and sampler admission even with
-- clock and tape slack.
example {n : ℕ} {I O N₁ R₁ Q R : Type}
    (p : Computational.Profile n I O N₁ R₁ Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ : ℕ) (A : ExecAdversary n I O N₁ R₁ Q R) (C : Finset (Fin n))
    (Z : Environment n I O Q R) :
    ¬ (computationalConcreteProfile p party control).tester κ
        ⟨1000, 10, 100, 0, 0, 0, 0, 0⟩ A C Z := by
  rintro ⟨_, _, _, Control, hfin, machine, _, hctrl, _⟩
  have : Nonempty Control := ⟨machine.initial⟩
  exact absurd Nat.card_pos (Nat.not_lt_of_ge hctrl)

example {n : ℕ} {I O N₁ R₁ Q R : Type}
    (p : Computational.Profile n I O N₁ R₁ Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ : ℕ) (draw : Computational.Sampler) :
    ¬ (computationalConcreteProfile p party control).sampler κ
        ⟨0, 0, 0, 0, 1000, 1000, 100, 0⟩ draw := by
  rintro ⟨_, _, State, hfin, machine, _, hst, _⟩
  have : Nonempty State := ⟨machine.initial⟩
  exact absurd Nat.card_pos (Nat.not_lt_of_ge hst)

/-! ### 2. Concrete Coin Tossing (`ClockOutputBudget`) and one-way asymptotic bridge -/

/-- Exact zero-error concrete emulation of `fcoin.toProtocol` by `coinTossProtocol` over
`computationalConcreteProfile` (`ClockOutputBudget`) for any control port `ctl`. -/
theorem coinToss_concreteEmulatesWith {Q R : Type} (ctl : WordPort Q R) :
    ConcreteEmulatesWith
      (computationalConcreteProfile (coinTossSource Q R) coinTossPartyPort ctl)
      (computationalConcreteProfile (coinTossTarget Q R) coinTossPartyPort ctl)
      coinTossProtocol fcoin.toProtocol CostTransformer.id (fun _ _ => 0) := by
  intro A hA
  refine ⟨compSim coinTossSim A, ⟨isPPT_compSim_coinTossSim ctl hA.1, trivial⟩,
    fun _ _ _ _ hz => hz, fun _ _ _ hs => hs, fun κ _ ctx _ => ?_⟩
  simp only [Computational.sampled, eval_exec_coinToss_compSim_eq A ctx.corrupted ctx.env κ,
    Game.advantage_self, le_rfl]

/-- Asymptotic `UC.Computational.EmulatesOn` for Blum coin tossing recovered directly from
`coinToss_concreteEmulatesWith` via the one-way `computationalConcreteProfile_toEmulatesOn` bridge.
-/
theorem coinToss_emulatesOn_via_concrete {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn coinTossPartyPort ctl
      (coinTossSource Q R) (coinTossTarget Q R) coinTossProtocol fcoin.toProtocol :=
  computationalConcreteProfile_toEmulatesOn (coinToss_concreteEmulatesWith ctl)
    (fun _ _ => negligible_zero)

/-- End-to-end concrete witness instantiation driving the non-dummy strict-PPT adversary and
environment from `coinToss_nonvacuous_fairCoin`. -/
theorem coinToss_concrete_nonvacuous :
    let ctl : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩
    ∃ (A : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossFullNetQ CoinTossFullNetR Bool Bool)
      (S : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossBackdoor (Option CoinTossStatus) Bool Bool)
      (Z : Bool → Environment 2 CoinTossInput CoinTossOutput Bool Bool),
      ConcreteWitness
        (computationalConcreteProfile (coinTossSource Bool Bool) coinTossPartyPort ctl)
        (computationalConcreteProfile (coinTossTarget Bool Bool) coinTossPartyPort ctl)
        coinTossProtocol fcoin.toProtocol A S CostTransformer.id (fun _ _ => 0) ∧
      ∀ target, Computational.Close
        (exec coinTossProtocol A ∅ (Z target))
        (exec fcoin.toProtocol S ∅ (Z target)) := by
  obtain ⟨A, _, Z, hA, _, hrest⟩ := UCCoinTossingPPT.coinToss_nonvacuous_fairCoin
  obtain ⟨S, w⟩ := coinToss_concreteEmulatesWith
    (⟨encBool, Decoder.bool, encBool, Decoder.bool⟩ : WordPort Bool Bool) A hA
  have w_asymp := computationalConcreteProfile_toWitness w (fun _ _ => negligible_zero)
  exact ⟨A, S, Z, w, fun target => w_asymp.close ∅ (Z target) (hrest target 0 []).1⟩

/-! ### 3. Call-bounded unification, shared transitivity, and `oneChild_of_emulatesWith` -/

/-- `realizesWithin_roCommit` lifted directly to `ConcreteEmulatesWith` over `callConcreteProfile`
(`CallBudget`). -/
theorem roCommit_callConcrete (saltBits outBits : ℕ → ℕ)
    (AdvQ AdvR : Type) (pA : Polynomial ℕ) :
    ConcreteEmulatesWith
      (callConcreteProfile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
        AdvQ AdvR pA)
      (callConcreteProfile 2 CommitmentInput CommitmentOutput
        CommitmentBackdoor (Option CommitmentOutput) AdvQ AdvR
        ((compSimPoly 3).comp (Polynomial.X + pA)))
      (roCommitProtocol saltBits outBits) fcom.toProtocol CostTransformer.id
      (fun κ r => roCommitError saltBits outBits pA r.poly κ) :=
  (realizesWithin_roCommit saltBits outBits).toConcreteEmulatesWith AdvQ AdvR pA

-- Keep `roCommit_callConcrete` over `CallBudget`; drop `roCommit_ucBudgetConcrete` over conflated
-- `UCBudget Unit` and replace with an explicit private-sample separation witness below.

private noncomputable def roCommitDummyProfile :
    ConcreteProfile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) CallBudget :=
  { callConcreteProfile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR) 1 with
    adversary := fun A => A = dummyAdversary 2 _ _ }

private theorem roCommitDummyChild (saltBits outBits : ℕ → ℕ) :
    ConcreteEmulatesWith
      roCommitDummyProfile
      (callConcreteProfile 2 CommitmentInput CommitmentOutput
        CommitmentBackdoor (Option CommitmentOutput)
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) 3)
      (roCommitProtocol saltBits outBits) fcom.toProtocol CostTransformer.id
      (fun κ r => roCommitDummyError saltBits outBits r.poly κ) := by
  rintro _ rfl
  refine ⟨roCommitSim saltBits outBits, roCommitSim_polyBounded saltBits outBits,
    fun _ _ _ _ hz => hz, fun _ _ _ hs => hs, fun κ r ctx ⟨hZ, _⟩ => ?_⟩
  exact Game.advantage_bind_le_nnreal (ctx.sampler κ).eval _ _
    fun z => advantage_roCommitSim_le saltBits outBits ctx.corrupted hZ κ z

private noncomputable def coinTossAbsorbTransformer (pA : Polynomial ℕ) :
    CostTransformer CallBudget CallBudget :=
  fun _ =>
    ⟨fun r => ⟨absorbPoly (absorbPoly r.poly pA) 3⟩,
      fun _ _ h κ => eval_absorbPoly_mono (eval_absorbPoly_mono (h κ) le_rfl) le_rfl⟩

/-- Concrete single-child replacement (`oneChild_of_emulatesWith`) of `fcom` by `roCommitProtocol`
inside `coinTossHybrid` over `callConcreteProfile`. -/
theorem coinTossHybrid_roCommit_to_coinTossProtocol (saltBits outBits : ℕ → ℕ)
    (Q R : Type) (pA : Polynomial ℕ) :
    ConcreteEmulatesWith
      (callConcreteProfile 2 CoinTossInput CoinTossOutput
        (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) Q R pA)
      (callConcreteProfile 2 CoinTossInput CoinTossOutput
        (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (CoinTossNetR ⊕ RoutedNetR CommitmentOutput (Option CommitmentOutput)) Q R
        ((compSimPoly 4).comp (Polynomial.X + pA)))
      (compose coinTossHybrid (roCommitProtocol saltBits outBits)) coinTossProtocol
      CostTransformer.id
      (fun κ r => roCommitDummyError saltBits outBits (absorbPoly (absorbPoly r.poly pA) 3) κ) := by
  refine oneChild_of_emulatesWith coinTossHybrid (roCommitProtocol saltBits outBits) fcom.toProtocol
    (callConcreteProfile 2 CoinTossInput CoinTossOutput _ _ Q R pA)
    (callConcreteProfile 2 CoinTossInput CoinTossOutput _ _ Q R
      ((compSimPoly 4).comp (Polynomial.X + pA)))
    roCommitDummyProfile _ (roCommitDummyChild saltBits outBits) rfl
    (coinTossAbsorbTransformer pA) CostTransformer.id ?_ ?_ (fun _ _ _ hs => hs)
    (fun _ _ _ _ _ _ _ _ hZ _ => hZ) (fun _ _ _ _ _ => trivial)
  · intro D w A hA
    have hD4 : (hybridSim (In := CoinTossInput) (Out := CoinTossOutput)
        (NetQ := CoinTossNetQ) (NetR := CoinTossNetR) D).PolyBounded 4 := by
      simpa only [show (3 + 1 : Polynomial ℕ) = 4 by norm_num] using
        hybridSim_polyBounded (In := CoinTossInput) (Out := CoinTossOutput)
          (NetQ := CoinTossNetQ) (NetR := CoinTossNetR) (w.eligible : D.PolyBounded 3)
    exact (compSim_polyBounded hD4 hA).mono (simPolyBound_compSim 4 pA).le_eval_comp
  · intro A hA κ r _ _ hZ
    dsimp only [roCommitDummyProfile, callConcreteProfile, coinTossAbsorbTransformer,
      OrderHom.coe_mk]
    exact absorbHybrid_polyBounded (NQ := ROCommitFullNetQ) (NR := ROCommitFullNetR)
      (C := _) coinTossHybrid_polyBounded (absorbAdversary_polyBounded _ hA hZ)

/-- Full concrete composition (`oneChild_of_emulatesWith` followed by
`ConcreteEmulatesWith.trans`) certifying
`compose coinTossHybrid (roCommitProtocol saltBits outBits)` realizing `fcoin.toProtocol` with
explicit concrete error `roCommitDummyError`. -/
theorem coinTossHybrid_roCommit_to_fcoin (saltBits outBits : ℕ → ℕ)
    (Q R : Type) (pA : Polynomial ℕ) :
    ConcreteEmulatesWith
      (callConcreteProfile 2 CoinTossInput CoinTossOutput
        (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) Q R pA)
      (callConcreteProfile 2 CoinTossInput CoinTossOutput
        CoinTossBackdoor (Option CoinTossStatus) Q R
        ((compSimPoly 4).comp
          (Polynomial.X + (compSimPoly 4).comp (Polynomial.X + pA))))
      (compose coinTossHybrid (roCommitProtocol saltBits outBits)) fcoin.toProtocol
      (CostTransformer.id.comp CostTransformer.id)
      (fun κ r => roCommitDummyError saltBits outBits (absorbPoly (absorbPoly r.poly pA) 3) κ) := by
  simpa only [add_zero] using
    (coinTossHybrid_roCommit_to_coinTossProtocol saltBits outBits Q R pA).trans
      (realizesWithin_coinToss.toConcreteEmulatesWith Q R
        ((compSimPoly 4).comp (Polynomial.X + pA)))

-- `emulatesWithin_trans_via_concrete` removed; strengthened `EmulatesWithin.trans` replaces it.
example (saltBits outBits : ℕ → ℕ) :
    EmulatesWithin (compose coinTossHybrid (roCommitProtocol saltBits outBits)) fcoin.toProtocol
      ((compSimPoly 4).comp (Polynomial.X + compSimPoly 4))
      (fun pA pZ κ =>
        roCommitDummyError saltBits outBits (absorbPoly (absorbPoly pZ pA) 3) κ + 0) :=
  (concreteEmulatesWith_callProfile_to_emulatesWithin
    (coinTossHybrid_roCommit_to_coinTossProtocol saltBits outBits)).trans realizesWithin_coinToss

/-! ### 4. Checked non-static consumers of `GameTransport` (Adaptive UC and Global-Setup UC) -/

/-- Checked Adaptive-UC consumer of model-independent `GameTransport` and `CallBudget`:
`AdaptiveEmulatesWithin` (over `AdaptiveEnvironment × List Bool` and `adaptiveExec`, without
static `Finset (Fin n)` or `Computational.Sampler`) lifts to `GameTransport` with normalized
simulator budget `g.comp (Polynomial.X + pA)`. -/
theorem adaptiveEmulatesWithin_toGameTransport {n : ℕ}
    {In Out NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ AdvQ AdvR : Type}
    {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin mode P Q g ε)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (pA : Polynomial ℕ) (hA : A.PolyBounded pA) :
    ∃ S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      S.PolyBounded (g.comp (Polynomial.X + pA)) ∧
      GameTransport
        (Test := AdaptiveEnvironment n In Out AdvQ AdvR × List Bool)
        (Res₁ := CallBudget) (Res₂ := CallBudget)
        (fun test κ => (adaptiveExec mode P A test.1 κ test.2).eval)
        (fun test κ => (adaptiveExec mode Q S test.1 κ test.2).eval)
        (fun _ r test => test.1.PolyBounded r.poly)
        (fun _ r test => test.1.PolyBounded r.poly)
        CostTransformer.id (fun κ r => ε pA r.poly κ) := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  exact ⟨S, hS.mono hSg.le_eval_comp, fun _ _ _ ht => ht,
    fun κ r test ht => hadv test.1 r.poly ht κ test.2⟩

/-- Adaptive-UC transitivity derived through the shared model-independent `GameTransport.trans`
law (without needing any monotonicity hypothesis on `ε₂₃`). -/
theorem adaptiveEmulatesWithin_trans_via_gameTransport {n : ℕ}
    {In Out NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ NetQ₃ NetR₃ View₃ : Type}
    {mode : CorruptionMode}
    {P₁ : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {P₂ : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {P₃ : AdaptiveProtocol n In Out NetQ₃ NetR₃ View₃}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : AdaptiveEmulatesWithin mode P₁ P₂ g₁₂ ε₁₂)
    (h₂₃ : AdaptiveEmulatesWithin mode P₂ P₃ g₂₃ ε₂₃) :
    AdaptiveEmulatesWithin mode P₁ P₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, hS₂, gt₁⟩ := adaptiveEmulatesWithin_toGameTransport h₁₂ A pA hA
  obtain ⟨S₃, hS₃, gt₂⟩ :=
    adaptiveEmulatesWithin_toGameTransport h₂₃ S₂ (g₁₂.comp (Polynomial.X + pA)) hS₂
  have gt := gt₁.trans gt₂
  have hbound : SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA
      (g₂₃.comp (Polynomial.X + g₁₂.comp (Polynomial.X + pA))) :=
    SimPolyBound.trans (pS₂ := g₁₂.comp (Polynomial.X + pA))
      (fun κ => by simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
      (fun κ => by simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
  exact ⟨S₃, g₂₃.comp (Polynomial.X + g₁₂.comp (Polynomial.X + pA)), hS₃, hbound,
    fun Z pZ hZ κ z => gt.close κ ⟨pZ⟩ (Z, z) hZ⟩

/-- Checked Global-Setup UC consumer of model-independent `GameTransport` and `CallBudget`:
`GEmulatesWithin` (over `GlobalSetup GSpec` and `GlobalExec`, preserving `pA` quantified before
selecting `S` and error dependence on `pA`) lifts directly to `GameTransport`. -/
theorem gEmulatesWithin_toGameTransport {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR ιG : Type} {GSpec : ιG → Type}
    {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesWithin G π φ g ε)
    (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    (pA : Polynomial ℕ) (hA : A.PolyBounded pA) :
    ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
      S.PolyBounded (g.comp (Polynomial.X + pA)) ∧
      GameTransport
        (Test := Finset (Fin n) × GlobalEnvironment n In Out AdvQ AdvR GSpec × List Bool)
        (Res₁ := CallBudget) (Res₂ := CallBudget)
        (fun ⟨C, Z, z⟩ κ => (GlobalExec G π A C Z κ z).eval)
        (fun ⟨C, Z, z⟩ κ => (GlobalExec G φ S C Z κ z).eval)
        (fun _ r ⟨_, Z, _⟩ => Z.PolyBounded r.poly)
        (fun _ r ⟨_, Z, _⟩ => Z.PolyBounded r.poly)
        CostTransformer.id (fun κ r => ε pA r.poly κ) := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, fun κ C => (hS κ C).mono (hSg.le_eval_comp κ), fun _ _ _ ht => ht, ?_⟩
  rintro κ r ⟨C, Z, z⟩ ht
  exact hadv C Z r.poly ht κ z

/-- Global-Setup UC transitivity derived through the shared model-independent
`GameTransport.trans` law. -/
theorem gEmulatesWithin_trans_via_gameTransport {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ ιG : Type} {GSpec : ιG → Type}
    {G : GlobalSetup GSpec}
    {π₁ : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {π₂ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {π₃ : GlobalProtocol n In Out NetQ₃ NetR₃ GSpec}
    {g₁₂ g₂₃ : Polynomial ℕ} {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : GEmulatesWithin G π₁ π₂ g₁₂ ε₁₂)
    (h₂₃ : GEmulatesWithin G π₂ π₃ g₂₃ ε₂₃) :
    GEmulatesWithin G π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, hS₂, gt₁⟩ := gEmulatesWithin_toGameTransport h₁₂ A pA hA
  obtain ⟨S₃, hS₃, gt₂⟩ :=
    gEmulatesWithin_toGameTransport h₂₃ S₂ (g₁₂.comp (Polynomial.X + pA)) hS₂
  have gt := gt₁.trans gt₂
  have hbound : SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA
      (g₂₃.comp (Polynomial.X + g₁₂.comp (Polynomial.X + pA))) :=
    SimPolyBound.trans (pS₂ := g₁₂.comp (Polynomial.X + pA))
      (fun κ => by simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
      (fun κ => by simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
  exact ⟨S₃, g₂₃.comp (Polynomial.X + g₁₂.comp (Polynomial.X + pA)), hS₃, hbound,
    fun C Z pZ hZ κ z => gt.close κ ⟨pZ⟩ (C, Z, z) hZ⟩

-- Check parameter-, budget-, and hop-indexed `GameTransport.hybrid` (matching dynamic-session
-- hopping where the test transformation depends on `(κ, r, i)`).
example {Test TestHop : Type*} (hyb : ℕ → Test → ℕ → Game) (hops : ℕ → ℕ)
    (Admits : ℕ → CallBudget → Test → Prop) (AdmitsHop : ℕ → ℕ → CallBudget → TestHop → Prop)
    (exec₁ exec₂ : ℕ → TestHop → ℕ → Game)
    (mapTest : ℕ → CallBudget → ℕ → Test → TestHop)
    (Φ_hop : ℕ → CostTransformer CallBudget CallBudget)
    (ε_hop : ℕ → ℕ → CallBudget → ℝ≥0)
    (hstep : ∀ i, Game.IndistinguishableWithin (exec₁ i) (exec₂ i) (AdmitsHop i) (ε_hop i))
    (habsorb : ∀ κ r i, i < hops κ → ∀ test, Admits κ r test →
      AdmitsHop i κ (Φ_hop i κ r) (mapTest κ r i test))
    (hreal : ∀ κ r i, i < hops κ → ∀ test, Admits κ r test →
      hyb i test κ = exec₁ i (mapTest κ r i test) κ)
    (hideal : ∀ κ r i, i < hops κ → ∀ test, Admits κ r test →
      hyb (i + 1) test κ = exec₂ i (mapTest κ r i test) κ) :
    Game.IndistinguishableWithin (hyb 0) (fun test κ => hyb (hops κ) test κ) Admits
      (fun κ r => ∑ i ∈ Finset.range (hops κ), ε_hop i κ (Φ_hop i κ r)) :=
  GameTransport.hybrid hyb hops Admits AdmitsHop exec₁ exec₂ mapTest Φ_hop ε_hop
    hstep habsorb hreal hideal

/-! ### 5. Non-vacuity advantage-1 negative witnesses -/

/-- Constant boolean ideal functionality outputting `some b` on every honest activation. -/
@[expose] noncomputable def constBoolIdeal (b : Bool) :
    IdealFunctionality 1 Unit Bool Empty Empty where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some b)
  onBackdoor q := nomatch q

/-- Routed network query type for `constBoolIdeal`. -/
abbrev ConstAdvQ := RoutedNetQ 1 Unit Empty
/-- Routed network reply type for `constBoolIdeal`. -/
abbrev ConstAdvR := RoutedNetR Bool Empty

private def constCheckEnv : Environment 1 Unit Bool ConstAdvQ ConstAdvR := fun _ _ => do
  let out ← queryParty (0 : Fin 1) ()
  return (out == some true)

private theorem constCheckEnv_polyBounded : constCheckEnv.PolyBounded 1 := fun _ _ => by
  dsimp only [constCheckEnv]
  rw [Polynomial.eval_one]
  exact OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (spec := _) _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0)
    (by simp)

private theorem eval_exec_constBool (b : Bool)
    (S : ExecAdversary 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (constBoolIdeal b).toProtocol S ∅ constCheckEnv κ z).eval = PMF.pure b := by
  have hstep : ∀ s : (execMachine (constBoolIdeal b).toProtocol S κ ∅).State,
      ((execMachine (constBoolIdeal b).toProtocol S κ ∅).handle (.inl (0, ()))).run s =
        pure (some b, s) := fun s => by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0)]
    simp only [IdealFunctionality.toProtocol, constBoolIdeal, StateT.run_pure,
      ProbOracleComp.sample_pure]
    rfl
  change ((execMachine (constBoolIdeal b).toProtocol S κ ∅).run (constCheckEnv κ z)).eval = _
  simp only [constCheckEnv, Machine.run, Machine.link, Machine.runFrom_bind,
    Machine.runFrom_query, hstep, Machine.runFrom_pure,
    Machine.closeProgram_bind, ProbComp.eval_bind]
  cases b <;> simp [PMF.bind_const]

/-- Environment that only samples one private coin bit and makes zero external port queries. -/
@[expose] def privateBitEnv : Environment 1 Unit Bool ConstAdvQ ConstAdvR := fun _ _ => do
  let _ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  return false

/-- Separation witness between external port-only queries (`ProbOracleComp.IsQueryBounded`) and
all-call `CallBudget` (`OracleComp.IsQueryBounded`): `privateBitEnv` issues 0 external port queries,
yet `CallBudget` charges its private coin sample and rejects it at budget `0` while admitting it at
budget `1`. -/
theorem privateBitEnv_unit_separation (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (privateBitEnv κ z) 0 ∧
      ¬ (callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 0).tester κ
        ⟨0⟩ (dummyAdversary 1 _ _) ∅ privateBitEnv ∧
      (callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 0).tester κ
        ⟨1⟩ (dummyAdversary 1 _ _) ∅ privateBitEnv := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [privateBitEnv]
    exact (ProbOracleComp.isCostBounded_sample (spec := _) _ (ProbComp.unifFin 1)).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0
  · intro h
    have h0 := h κ []
    dsimp only [privateBitEnv] at h0
    have hq : OracleComp.IsQueryBounded
        (OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool ConstAdvQ ConstAdvR))
            (Sum.inl 1) >>=
          fun _ => (pure false : ProbOracleComp (execSpec 1 Unit Bool ConstAdvQ ConstAdvR) Bool))
        0 := by
      have hsub : ProbOracleComp.sample (spec := execSpec 1 Unit Bool ConstAdvQ ConstAdvR)
            (ProbComp.unifFin 1) =
          OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool ConstAdvQ ConstAdvR))
            (Sum.inl 1) :=
        OracleComp.substitute_query _ _
      simpa only [Polynomial.eval_zero, hsub] using h0
    have hle : (1 : ℕ) ≤ 0 := (OracleComp.IsCostBounded.liftBind_iff.mp hq).1
    omega
  · intro κ' z'
    dsimp only [privateBitEnv]
    have hsub : ProbOracleComp.sample (spec := execSpec 1 Unit Bool ConstAdvQ ConstAdvR)
          (ProbComp.unifFin 1) =
        OracleComp.query (spec := probOracleSpec (execSpec 1 Unit Bool ConstAdvQ ConstAdvR))
          (Sum.inl 1) :=
      OracleComp.substitute_query _ _
    simpa only [Polynomial.eval_one, hsub] using
      OracleComp.IsCostBounded.mono
        ((OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inl 1)).bind
          fun _ => OracleComp.IsCostBounded.pure _ 0)
        (by simp)

/-- Non-vacuity negative witness for model-independent `GameTransport`: whenever `ε κ b < 1` at
the 1-call `CallBudget`, no `GameTransport` relates `(constBoolIdeal true).toProtocol` and
`(constBoolIdeal false).toProtocol`. -/
theorem constBool_not_gameTransport
    {Φ : CostTransformer CallBudget CallBudget}
    {ε : ℕ → CallBudget → ℝ≥0} {κ : ℕ}
    (hε : ε κ ⟨1⟩ < 1)
    (S : ExecAdversary 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR) :
    ¬ GameTransport
      (fun ctx κ => Computational.sampled
        (exec (constBoolIdeal true).toProtocol (dummyAdversary 1 _ _) ctx.corrupted ctx.env)
        ctx.sampler κ)
      (fun ctx κ => Computational.sampled
        (exec (constBoolIdeal false).toProtocol S ctx.corrupted ctx.env)
        ctx.sampler κ)
      ((callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1).Admits
        (dummyAdversary 1 _ _))
      ((callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1).Admits S)
      Φ ε := by
  intro gt
  let b : CallBudget := ⟨1⟩
  have hZ : (callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1).tester
      κ b (dummyAdversary 1 _ _) ∅ constCheckEnv :=
    constCheckEnv_polyBounded
  have had := gt.close κ b ⟨∅, constCheckEnv, fun _ => pure []⟩ ⟨hZ, trivial⟩
  have h1 : Game.advantage
      (Computational.sampled (exec (constBoolIdeal true).toProtocol (dummyAdversary 1 _ _) ∅
        constCheckEnv) (fun _ => pure []) κ)
      (Computational.sampled (exec (constBoolIdeal false).toProtocol S ∅ constCheckEnv)
        (fun _ => pure []) κ) = 1 := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_exec_constBool, Game.advantage]
    ext
    simp [Game.succProbability]
  exact absurd (h1 ▸ had) (not_le_of_gt hε)

/-- Non-vacuity negative witness: whenever `ε κ ⟨1⟩ < 1` for the constant-`1` `CallBudget`, no
simulator `S` and cost transformer `Φ` can make `(constBoolIdeal true).toProtocol` concretely
emulate `(constBoolIdeal false).toProtocol` with error `ε`. -/
theorem constBool_not_concreteWitness
    {Φ : CostTransformer CallBudget CallBudget}
    {ε : ℕ → CallBudget → ℝ≥0} {κ : ℕ}
    (hε : ε κ ⟨1⟩ < 1)
    (S : ExecAdversary 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR) :
    ¬ ConcreteWitness
      (callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (constBoolIdeal true).toProtocol (constBoolIdeal false).toProtocol
      (dummyAdversary 1 _ _) S Φ ε :=
  fun w => constBool_not_gameTransport hε S w.toGameTransport

/-- Non-vacuity at the `ConcreteEmulatesWith` level: no simulator exists when `ε κ ⟨1⟩ < 1`. -/
theorem constBool_not_concreteEmulatesWith
    {Φ : CostTransformer CallBudget CallBudget}
    {ε : ℕ → CallBudget → ℝ≥0} {κ : ℕ}
    (hε : ε κ ⟨1⟩ < 1) :
    ¬ ConcreteEmulatesWith
      (callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (callConcreteProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (constBoolIdeal true).toProtocol (constBoolIdeal false).toProtocol Φ ε := by
  intro h
  obtain ⟨S, w⟩ := h (dummyAdversary 1 _ _) (dummyAdversary_polyBounded 1 _ _)
  exact constBool_not_concreteWitness hε S w

end CslibFrontierTests.Crypto.UCConcrete

end
