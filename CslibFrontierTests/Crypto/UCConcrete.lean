/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment
public import CslibFrontierTests.Crypto.UCCoinTossingPPT

/-!
# Client Tests for Concrete Machine-Polymorphic UC Security

Exercises `UCBudget`, `CostTransformer`, `ConcreteProfile`, `ConcreteWitness`,
`ConcreteEmulatesWith`, concrete composition (`ConcreteEmulatesWith.trans` and
`oneChild_of_emulatesWith`), and both unification bridges
(`computationalConcreteProfile_toEmulatesOn` and
`EmulatesWithin.toConcreteEmulatesWith` / `EmulatesWithin.toUCBudgetConcreteEmulatesWith`),
including:

1. Componentwise `UCBudget.Fits` arithmetic checks demonstrating that excess in any single
   coordinate rejects the budget even with arbitrary slack in all remaining coordinates.
2. Concrete `CostTransformer` composition and uniform polynomial schedule bounds over finite ports.
3. End-to-end concrete UC security on `coinTossProtocol` -> `fcoin.toProtocol`, deriving
   `Computational.EmulatesOn` back through the asymptotic bridge and testing the non-dummy
   `scheduleAdv` / `scheduleEnv` execution.
4. Call-bounded unification and concrete one-child composition (`oneChild_of_emulatesWith` +
   `trans`) instantiating `roCommitProtocol` inside `coinTossHybrid` to realize `fcoin` with
   explicit concrete error.
5. Non-vacuity negative witnesses proving `ConcreteWitness` fails when `ε` lies below the
   actual distinguishing advantage.
-/

public section

namespace CslibFrontierTests.Crypto.UCConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Polynomial Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Componentwise `UCBudget.Fits` arithmetic and `CostTransformer` algebra -/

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

theorem testTransformer_preservesPolynomial :
    testTransformer.PreservesPolynomial :=
  CostTransformer.PreservesPolynomial.comp
    (CostTransformer.preservesPolynomial_scale (PolynomiallyBounded.const 2))
    (CostTransformer.preservesPolynomial_addConst (UCBudget.IsPolynomial.const shiftBudget))

example : UCBudget.IsUniformPolynomial
    (fun κ => (testTransformer κ ⟨κ ^ 2, 1, κ, fun _ => κ, fun _ => 2 * κ⟩)) := by
  refine (testTransformer_preservesPolynomial _ ?_).isUniformPolynomial
  exact ⟨.pow .id 2, .const 1, .id, fun _ => .id, fun _ => (PolynomiallyBounded.const 2).mul .id⟩

-- `ComputationalBudget.IsPolynomial` keeps the oracle-clock degree exponent uniformly bounded,
-- rejecting non-constant degree growth `degree := κ` that would allow exponential tester clocks.
example : ¬ ComputationalBudget.IsPolynomial
    (fun κ => (⟨⟨κ, 0, 0, fun _ => 0, fun _ => 0⟩, κ⟩ : ComputationalBudget Bool)) := by
  rintro ⟨_, D, hD⟩
  exact absurd (hD (D + 1)) (by simp)

/-! ### 2. Concrete Coin Tossing (`UCBudget`) and asymptotic bridge -/

/-- Exact zero-error concrete emulation of `fcoin.toProtocol` by `coinTossProtocol` over
`computationalConcreteProfile` for any control port `ctl`. -/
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

/-- Transitive composition of `coinToss_concreteEmulatesWith` with reflexive padding transformer,
tracking exact composed transformer and `0 + 0` error. -/
theorem coinToss_concreteEmulatesWith_trans {Q R : Type} (ctl : WordPort Q R) :
    ConcreteEmulatesWith
      (computationalConcreteProfile (coinTossSource Q R) coinTossPartyPort ctl)
      (computationalConcreteProfile (coinTossTarget Q R) coinTossPartyPort ctl)
      coinTossProtocol fcoin.toProtocol
      (CostTransformer.id.comp CostTransformer.id) (fun _ _ => 0) := by
  simpa only [add_zero] using
    (coinToss_concreteEmulatesWith ctl).trans (ConcreteEmulatesWith.refl _ _)

/-- Asymptotic `UC.Computational.EmulatesOn` for Blum coin tossing recovered directly from
`coinToss_concreteEmulatesWith` via the `computationalConcreteProfile_toEmulatesOn` bridge. -/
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

/-! ### 3. Call-bounded unification and `oneChild_of_emulatesWith` composition -/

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

/-- `realizesWithin_roCommit` lifted directly to `ConcreteEmulatesWith` over `callBudgetProfile`
(`UCBudget Unit`), where `b.queries ()` bounds environment queries at `κ`. -/
theorem roCommit_ucBudgetConcrete (saltBits outBits : ℕ → ℕ)
    (AdvQ AdvR : Type) (pA : Polynomial ℕ) :
    ConcreteEmulatesWith
      (callBudgetProfile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
        AdvQ AdvR pA)
      (callBudgetProfile 2 CommitmentInput CommitmentOutput
        CommitmentBackdoor (Option CommitmentOutput) AdvQ AdvR
        ((compSimPoly 3).comp (Polynomial.X + pA)))
      (roCommitProtocol saltBits outBits) fcom.toProtocol CostTransformer.id
      (fun κ b =>
        roCommitDummyError saltBits outBits (absorbPoly (Polynomial.C (b.queries ())) pA) κ) := by
  have h : EmulatesWithin (roCommitProtocol saltBits outBits) fcom.toProtocol (compSimPoly 3)
      (fun pA pZ κ =>
        roCommitDummyError saltBits outBits (absorbPoly (Polynomial.C (pZ.eval κ)) pA) κ) := by
    intro Q' R' A pA' hA'
    obtain ⟨S, pS, hS, hSg, hadv⟩ := realizesWithin_roCommit saltBits outBits Q' R' A pA' hA'
    refine ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z => ?_⟩
    let Z' : Environment 2 CommitmentInput CommitmentOutput Q' R' := fun _ z' => Z κ z'
    have hZ' : Z'.PolyBounded (Polynomial.C (pZ.eval κ)) := fun _ z' => by
      simpa only [Z', Polynomial.eval_C] using hZ κ z'
    exact hadv C Z' (Polynomial.C (pZ.eval κ)) hZ' κ z
  exact h.toUCBudgetConcreteEmulatesWith
    (δ := fun pA q κ => roCommitDummyError saltBits outBits (absorbPoly (Polynomial.C q) pA) κ)
    AdvQ AdvR pA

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
    CostTransformer CallBudget CallBudget where
  toFun _ r := ⟨absorbPoly (absorbPoly r.poly pA) 3⟩
  mono' _ _ _ h κ := eval_absorbPoly_mono (eval_absorbPoly_mono (h κ) le_rfl) le_rfl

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
    dsimp only [roCommitDummyProfile, callConcreteProfile, coinTossAbsorbTransformer]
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

/-! ### 4. Non-vacuity negative witness -/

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

/-- Non-vacuity negative witness: whenever `ε κ b < 1` for the constant-`1` budget `b`, no
simulator `S` and cost transformer `Φ` can make `(constBoolIdeal true).toProtocol` concretely
emulate `(constBoolIdeal false).toProtocol` with error `ε`. -/
theorem constBool_not_concreteWitness
    {Φ : CostTransformer (UCBudget Unit) (UCBudget Unit)}
    {ε : ℕ → UCBudget Unit → ℝ≥0} {κ : ℕ}
    (hε : ε κ ⟨0, 0, 0, fun _ => 1, fun _ => 0⟩ < 1)
    (S : ExecAdversary 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR) :
    ¬ ConcreteWitness
      (callBudgetProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (callBudgetProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (constBoolIdeal true).toProtocol (constBoolIdeal false).toProtocol
      (dummyAdversary 1 _ _) S Φ ε := by
  intro w
  let b : UCBudget Unit := ⟨0, 0, 0, fun _ => 1, fun _ => 0⟩
  have hZ : (callBudgetProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1).tester
      κ b (dummyAdversary 1 _ _) ∅ constCheckEnv := fun z' => by
    simpa only [b, Polynomial.eval_one] using constCheckEnv_polyBounded κ z'
  have had := w.close_for ∅ constCheckEnv (fun _ => pure []) κ b hZ trivial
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

/-- Non-vacuity at the `ConcreteEmulatesWith` level: no simulator exists when `ε κ b < 1`. -/
theorem constBool_not_concreteEmulatesWith
    {Φ : CostTransformer (UCBudget Unit) (UCBudget Unit)}
    {ε : ℕ → UCBudget Unit → ℝ≥0} {κ : ℕ}
    (hε : ε κ ⟨0, 0, 0, fun _ => 1, fun _ => 0⟩ < 1) :
    ¬ ConcreteEmulatesWith
      (callBudgetProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (callBudgetProfile 1 Unit Bool Empty Empty ConstAdvQ ConstAdvR 1)
      (constBoolIdeal true).toProtocol (constBoolIdeal false).toProtocol Φ ε := by
  intro h
  obtain ⟨S, w⟩ := h (dummyAdversary 1 _ _) (dummyAdversary_polyBounded 1 _ _)
  exact constBool_not_concreteWitness hε S w

end CslibFrontierTests.Crypto.UCConcrete

end
