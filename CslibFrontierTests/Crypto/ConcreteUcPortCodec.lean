/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.PortCodecConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `PortCodecConcrete`

Checks on `CslibFrontier/Crypto/Protocols/UC/PortCodecConcrete.lean` exercising consequences its
lemmas do not already state:

* concrete `Decoder.bool` and `boolWordCodec` clamping round-trips (`WordCodec.decode_clampWord_eq`)
  and strict inequality above the length bound;
* composition of `isQueryBounded_lowerQuery`, `isQueryBounded_lowerQuery_ext`,
  `isCostBounded_lowerWith`, `isQueryBounded_netCall`, `lowerWith`, `normalizeRequests`
  (`isQueryBounded_normalizeRequests_total`), and `adapt` on a multi-query program, plus
  `WordInterface.isQueryBounded_wordHandle` and `WordInterface.isQueryBounded_wordStep` on concrete
  `1`-state / closed machines;
* concrete UC protocol + non-reflexive adversary transport (`ucLoweredGame_indistinguishableWithin`
  and `ucLoweredGame_indistinguishableWithin_of_ucGame` between `dummyAdversary` and `bitFlipAdv`)
  with reply cap `limit := fun _ => 3`;
* `{Resource : Type*}`-general `WordInterface.indistinguishableWithin_lowerWith`,
  `WordInterface.indistinguishableWithin_lowerWith_vs_typed`,
  `WordInterface.indistinguishableWithin_encodeOracle_normalizeRequests`, and
  `WordInterface.indistinguishableWithin_clampWord_of_le` alongside concrete `PMF.pure` evaluation
  and `eval_lowerWith_truncOracle_eq` collapse;
* `Game.IndistinguishableWithin.not_of_lt` refutations under `Game.WithinQueries` at budget `1`
  for clamping overflow (`bound + 1`), reply truncation (`limit` vs `limit + 1`), `0`-vs-`1`
  query separation, and un-normalized off-image queries.

Every check is a `private` helper or `example`; the module exports nothing.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcPortCodec

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Turing.MultiTapeTM
open scoped NNReal

private def boolPort : WordPort Bool Bool :=
  WordPort.ofDecoder Decoder.bool Decoder.bool

private def unitInterface : WordInterface (fun _ : Unit => Bool) :=
  WordInterface.net (WordPort.ofDecoder Decoder.unit Decoder.bool)

private def boolWordCodec : WordCodec Bool :=
  WordCodec.ofDecoder Decoder.bool

private def twoQueryProg : ProbOracleComp (netSpec Bool Bool) Bool := do
  let a ← queryNet true
  let b ← queryNet false
  return a && b

private def echoStep : Bool → StateT Bool ProbComp Bool :=
  fun q s => pure (q ^^ s, !s)

private def echoFunc : IdealFunctionality 1 Bool Bool Unit Bool where
  State := Bool
  init _ _ := pure false
  onInput _ x s := pure (some (x ^^ s), !s)
  onBackdoor _ s := pure (s, s)

private def trivialClosedMachine : Machine OracleSpec.empty (netSpec Unit Bool) where
  State := Unit
  init := pure ()
  handle _ s := pure (true, s)

private def partyPort : WordPort (Fin 1 × Bool) (Option Bool) :=
  WordPort.ofDecoder (Decoder.pair (WordPort.finDecoder 1) Decoder.bool)
    (Decoder.option Decoder.bool)

private def advPort : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
  WordPort.sum partyPort (WordPort.ofDecoder Decoder.unit Decoder.bool)

private def bitFlipAdv :
    Adversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)
      (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle := fun q b => (·, !b) <$> ProbOracleComp.query q }

/-- Concrete `boolPort` and `boolWordCodec` clamping fit in `1` bit, while `clampWordSepWord 2`
fails at bound `2`. -/
example (b : Bool) :
    clampWord 1 (boolPort.query b) = boolPort.query b ∧
      boolPort.queryDecoder.decode (clampWord 1 (boolPort.query b)) = b ∧
      boolPort.replyDecoder.decode (clampWord 1 (boolPort.reply b)) = b ∧
      boolWordCodec.decode (clampWord 1 (boolWordCodec.enc b)) = b ∧
      clampWord 2 (clampWordSepWord 2) ≠ clampWordSepWord 2 := by
  have hqLen : (boolPort.query b).length ≤ 1 := by cases b <;> decide
  have hrLen : (boolPort.reply b).length ≤ 1 := by cases b <;> decide
  have hwcLen : (boolWordCodec.enc b).length ≤ 1 := by cases b <;> decide
  have hlt : 2 < (clampWordSepWord 2).length := by decide
  refine ⟨(clampWord_eq_self_iff 1 (boolPort.query b)).mpr hqLen,
    WordPort.decode_clampWord_query_eq boolPort hqLen,
    WordPort.decode_clampWord_reply_eq boolPort hrLen,
    WordCodec.decode_clampWord_eq boolWordCodec hwcLen,
    clampWord_ne_self_of_lt hlt⟩

/-- Single `lowerQuery` / `queryNet` lowering, weighted cost bounds under
`isCostBounded_lowerWith`, multi-query `lowerWith`, `normalizeRequests`, and `toOracleCodec.adapt`
compose across `twoQueryProg`. -/
example :
    OracleComp.IsQueryBounded ((WordInterface.net boolPort).lowerQuery 4 true) 1 ∧
      ProbOracleComp.IsQueryBounded ((WordInterface.net boolPort).lowerQuery 4 false) 1 ∧
      OracleComp.IsQueryBounded (ProbOracleComp.lowerWith (WordInterface.net boolPort) 4
        (queryNet (NetQ := Bool) (NetR := Bool) true)) 1 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 2) fun _ => 1)
        (twoQueryProg.lowerWith (WordInterface.net boolPort) 4) 3 ∧
      OracleComp.IsQueryBounded (twoQueryProg.lowerWith (WordInterface.net boolPort) 4) 2 ∧
      (twoQueryProg.lowerWith (WordInterface.net boolPort) 4).IsQueryBounded 2 ∧
      OracleComp.IsQueryBounded
        ((WordInterface.net boolPort).normalizeRequests
          (twoQueryProg.lowerWith (WordInterface.net boolPort) 4)) 2 ∧
      OracleComp.IsQueryBounded
        ((WordInterface.net boolPort).toOracleCodec.adapt
          ((WordInterface.net boolPort).normalizeRequests
            (twoQueryProg.lowerWith (WordInterface.net boolPort) 4))) 2 := by
  have h1 : OracleComp.IsQueryBounded twoQueryProg 2 := by
    dsimp only [twoQueryProg, queryNet, ProbOracleComp.query]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr true)).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr false)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have h2 : twoQueryProg.IsQueryBounded 2 := by
    dsimp only [twoQueryProg, queryNet]
    exact (ProbOracleComp.isCostBounded_query (fun _ => 1) true).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (fun _ => 1) false).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hCost : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 2) (fun b : Bool => if b then 1 else 2)) twoQueryProg 3 := by
    dsimp only [twoQueryProg, queryNet, ProbOracleComp.query]
    exact (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 2) (fun b : Bool => if b then 1 else 2))
        (Sum.inr true)).bind fun _ =>
      (OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => 2) (fun b : Bool => if b then 1 else 2))
          (Sum.inr false)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hCostBound : ∀ q : Bool,
      (fun _ => 1) ((WordInterface.net boolPort).channel q,
        (WordInterface.net boolPort).request q) ≤ if q then 1 else 2 := fun q => by
    cases q <;> decide
  have hLow : OracleComp.IsQueryBounded
      (twoQueryProg.lowerWith (WordInterface.net boolPort) 4) 2 :=
    (WordInterface.net boolPort).isQueryBounded_lowerWith 4 h1
  refine ⟨WordInterface.isQueryBounded_lowerQuery (WordInterface.net boolPort) 4 true,
    WordInterface.isQueryBounded_lowerQuery_ext (WordInterface.net boolPort) 4 false,
    (WordInterface.isQueryBounded_netCall boolPort 4 true).1,
    (WordInterface.net boolPort).isCostBounded_lowerWith 4 hCostBound hCost,
    hLow, (WordInterface.net boolPort).isQueryBounded_lowerWith_ext 4 h2,
    (WordInterface.net boolPort).isQueryBounded_normalizeRequests_total hLow,
    (WordInterface.net boolPort).isQueryBounded_adapt_normalizeRequests hLow⟩

/-- Concrete `wordHandle` (`0`-call `trivialClosedMachine`) and `wordStep` (`0`-external-query
`echoStep` over `boolWordCodec`) preserve activation budgets across `(request, state)` pairs. -/
example (req : unitInterface.Channel × List Bool) (state : List Bool) (p : List Bool × List Bool) :
    OracleComp.IsQueryBounded
        (wordHandle (fun (_ : ℕ) (_ : Finset (Fin 1)) => trivialClosedMachine)
          WordInterface.empty unitInterface (fun _ _ => punitWordCodec)
          { secParam := 0, replyBound := 1, corrupted := (∅ : Finset (Fin 1)) } req state) 0 ∧
      (IdealFunctionality.wordStep boolPort boolWordCodec echoStep p).IsQueryBounded 0 := by
  have hM : trivialClosedMachine.IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure () 0, fun _ s => OracleComp.IsCostBounded.pure (true, s) 0⟩
  have hStep : ∀ q s, ((echoStep q).run s).IsQueryBounded 0 := fun q s =>
    OracleComp.IsCostBounded.pure (q ^^ s, !s) 0
  exact ⟨WordInterface.isQueryBounded_wordHandle (n := 1)
      (M := fun _ _ => trivialClosedMachine) (fun _ _ => punitWordCodec) hM req state,
    WordInterface.isQueryBounded_wordStep boolPort boolWordCodec hStep p⟩

private theorem echo_ucGame_dummy_eq_bitFlip
    (test : UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) (κ : ℕ) :
    ucGame echoFunc.toProtocol
        (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) test κ =
      ucGame echoFunc.toProtocol bitFlipAdv test κ := by
  let P := corruptRouter test.corrupted (echoFunc.toProtocol κ test.corrupted)
  let M₂ := execMachine echoFunc.toProtocol bitFlipAdv κ test.corrupted
  have hdum : ucGame echoFunc.toProtocol
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) test κ =
      (P.run (test.env κ test.aux)).eval := by
    dsimp only [ucGame, P]; rw [exec_dummyAdversary]
  rw [hdum]
  dsimp only [ucGame, exec]
  rw [Machine.eval_run_eq_bind_closeEval P, Machine.eval_run_eq_bind_closeEval M₂]
  change P.init.eval.bind (fun sP => (Machine.closeEval (P.runFrom (test.env κ test.aux) sP)).map
      Prod.fst) =
    (P.init >>= fun sP => (pure false : ProbComp Bool) >>= fun b => pure (b, sP)).eval.bind
      fun s => (Machine.closeEval (M₂.runFrom (test.env κ test.aux) s)).map Prod.fst
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext sP
  have hrun : (P.runFrom (test.env κ test.aux) sP >>= fun x => pure x.1) =
      (M₂.runFrom (test.env κ test.aux) (false, sP) >>= fun x => pure x.1) := by
    refine Machine.runFrom_intertwine P M₂ (fun _ => True) (fun s₁ s₂ => s₁ = s₂.2)
      (test.env κ test.aux) (.of_forall (fun q => by cases q <;> trivial) _)
      sP (false, sP) rfl (fun x => pure x.1) (fun x => pure x.1)
      (fun _ _ _ _ => rfl) fun q s₁ s₂ k₁ k₂ _ hR hcont => ?_
    rcases s₂ with ⟨b, sP₂⟩; dsimp only at hR; subst hR
    rcases q with ⟨i, x⟩ | q
    · change (P.handle (.inl (i, x))).run s₁ >>= k₁ =
        (Equiv.prodAssoc _ _ _ <$> P.runFrom ((·, b) <$> ProbOracleComp.query (.inl (i, x)))
          s₁) >>= k₂
      rw [Machine.runFrom_map, Machine.runFrom_query]
      simp only [← bind_pure_comp, Equiv.prodAssoc_apply]
      conv_rhs =>
        erw [bind_assoc (m := ProbOracleComp OracleSpec.empty),
          bind_assoc (m := ProbOracleComp OracleSpec.empty)]
      refine @bind_congr (ProbOracleComp OracleSpec.empty) _ _ _ _ _ _ fun a => ?_
      erw [pure_bind, pure_bind]; exact hcont a.1 a.2 (b, a.2) rfl
    · change (P.handle (.inr q)).run s₁ >>= k₁ =
        (Equiv.prodAssoc _ _ _ <$> P.runFrom (Machine.liftRightProgram (partySpec 1 Bool Bool)
          ((·, !b) <$> ProbOracleComp.query q)) s₁) >>= k₂
      rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
        Machine.runFrom_query]
      simp only [← bind_pure_comp, Equiv.prodAssoc_apply]
      conv_rhs =>
        erw [bind_assoc (m := ProbOracleComp OracleSpec.empty),
          bind_assoc (m := ProbOracleComp OracleSpec.empty)]
      refine @bind_congr (ProbOracleComp OracleSpec.empty) _ _ _ _ _ _ fun a => ?_
      erw [pure_bind, pure_bind]; exact hcont a.1 a.2 (!b, a.2) rfl
  have hclose : (Machine.closeEval (P.runFrom (test.env κ test.aux) sP)).bind
        (fun x => PMF.pure x.1) =
      (Machine.closeEval (M₂.runFrom (test.env κ test.aux) (false, sP))).bind
        (fun x => PMF.pure x.1) := by
    simpa only [Machine.closeEval_bind, Machine.closeEval_pure] using
      congrArg Machine.closeEval hrun
  exact hclose

/-- Concrete UC lowering (`limit := fun _ => 3`) is indistinguishable with advantage `0` from
`ucGame` for `echoFunc.toProtocol` against `dummyAdversary` over arbitrary `Within`, and lowers
`ucWithinCalls` environments cleanly against the distinct state-toggling adversary `bitFlipAdv`. -/
example {Resource : Type*} (Within : ℕ → Resource →
    UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) → Prop) :
    Game.IndistinguishableWithin
        (ucLoweredGame echoFunc.toProtocol
          (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool))
          partyPort advPort (fun _ => 3))
        (ucGame echoFunc.toProtocol
          (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)))
        Within (fun _ _ => 0) ∧
      ((∀ κ qZ test, ucWithinCalls κ qZ test →
        OracleComp.IsQueryBounded
          (ProbOracleComp.lowerWith (WordInterface.exec partyPort advPort) 3
            (test.env κ test.aux)) qZ) ∧
        Game.IndistinguishableWithin
          (ucLoweredGame echoFunc.toProtocol
            (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool))
            partyPort advPort (fun _ => 3))
          (ucLoweredGame echoFunc.toProtocol bitFlipAdv partyPort advPort (fun _ => 3))
          Within (fun _ _ => 0)) := by
  have hfit : ∀ (A : ExecAdversary 1 Bool Bool Unit Bool (RoutedNetQ 1 Bool Unit)
        (RoutedNetR Bool Bool)) κ r
      (test : UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)),
      Within κ r test → ∀ q s,
        ∀ x ∈ (Machine.closeEval (((execMachine echoFunc.toProtocol A κ
          test.corrupted).handle q).run s)).support,
          ((WordInterface.exec partyPort advPort).reply q x.1).length ≤ 3 := by
    intro _ _ _ _ _ q _ x _
    rcases q with ⟨i, b⟩ | q
    · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, partyPort,
        WordPort.ofDecoder, Decoder.option, Decoder.bool]
      rcases x with ⟨_ | (_ | _), _⟩ <;> dsimp only <;> exact of_decide_eq_true rfl
    · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, advPort, partyPort,
        WordPort.sum, WordPort.ofDecoder, Decoder.option, Decoder.bool]
      rcases x with ⟨(_ | (_ | _)) | (_ | _), _⟩ <;> dsimp only <;> exact of_decide_eq_true rfl
  refine ⟨ucLoweredGame_indistinguishableWithin echoFunc.toProtocol
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool))
      partyPort advPort (fun _ => 3) Within (hfit _),
    ucLoweredGame_indistinguishableWithin_of_ucGame partyPort advPort (fun _ => 3)
      (hfit _) (hfit bitFlipAdv) fun κ _ test _ => by
        rw [echo_ucGame_dummy_eq_bitFlip test κ, Game.advantage_self]⟩

/-- Under `Game.WithinQueries`, `1`-query `clampWordSepDist bound` refutes every error bound `< 1`
between the unclamped and `clampWord bound` bitstring oracles. -/
example (bound : ℕ) :
    ¬ Game.IndistinguishableWithin
      (clampWordOracleGame (fun _ => id) (fun _ => constWordOracle (clampWordSepWord bound))
        (fun adv κ => adv κ []) (fun _ => ()))
      (clampWordOracleGame clampWord (fun _ => constWordOracle (clampWordSepWord bound))
        (fun adv κ => adv κ []) (fun _ => ()))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt bound 1 (fun _ _ => clampWordSepDist bound)
    (isQueryBounded_clampWordSepDist bound).2
    (lt_of_lt_of_eq (by norm_num) (advantage_clampWord_exceed_eq_one bound).symm)

/-- Concrete `{Resource : Type*}`-general `WordInterface.indistinguishableWithin_lowerWith` across
distinct state spaces (`Unit` vs state-toggling `Bool`). -/
example {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbOracleComp (netSpec Bool Bool) Bool) → Prop) :
    Game.IndistinguishableWithin
        (wordOracleGame (WordInterface.net boolPort) (fun _ _ s => PMF.pure (true, s))
          (fun adv κ => (adv κ).lowerWith (WordInterface.net boolPort) 1) (fun _ => ()))
        (wordOracleGame (WordInterface.net boolPort) (fun _ _ b => PMF.pure (true, !b))
          (fun adv κ => (adv κ).lowerWith (WordInterface.net boolPort) 1) (fun _ => false))
        Within (fun _ _ => 0) := by
  have hfit₁ : ∀ (κ : ℕ) (q : Bool) (s : Unit) x, x ∈ (PMF.pure (true, s)).support →
      ((WordInterface.net boolPort).reply q x.1).length ≤ 1 := by
    intro _ q _ x hx
    rw [PMF.mem_support_pure_iff] at hx
    rw [hx]
    dsimp only
    cases q <;> decide
  have hfit₂ : ∀ (κ : ℕ) (q : Bool) (b : Bool) x, x ∈ (PMF.pure (true, !b)).support →
      ((WordInterface.net boolPort).reply q x.1).length ≤ 1 := by
    intro _ q _ x hx
    rw [PMF.mem_support_pure_iff] at hx
    rw [hx]
    dsimp only
    cases q <;> decide
  have hrun : ∀ (p : ProbOracleComp (netSpec Bool Bool) Bool) (b : Bool),
      (ProbOracleComp.runWith (fun _ => fun () => PMF.pure (true, ())) p ()).map Prod.fst =
        (ProbOracleComp.runWith (fun _ (s : Bool) => PMF.pure (true, !s)) p b).map Prod.fst := by
    intro p
    induction p using OracleComp.induction with
    | pure a =>
      intro b
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    | query_bind q _ ih =>
      intro b
      rcases q with k | q
      · simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
          OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.sumHandler]
        dsimp only [StateT.lift, MonadLift.monadLift, Bind.bind, Pure.pure, Functor.map, PMF.map]
        simp only [PMF.bind_bind, PMF.pure_bind]
        congr 1
        funext a
        simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.map] using ih a b
      · simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
          OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.sumHandler]
        dsimp only [Bind.bind, Pure.pure]
        simp only [PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih true (!b)
  have htyped : Game.IndistinguishableWithin
      (wordTypedGame (fun _ _ s => PMF.pure (true, s)) (fun adv κ => adv κ) (fun _ => ()))
      (wordTypedGame (fun _ _ b => PMF.pure (true, !b)) (fun adv κ => adv κ) (fun _ => false))
      Within (fun _ _ => 0) := by
    intro κ r adv _
    dsimp only [wordTypedGame]
    rw [hrun (adv κ) false, Game.advantage_self]
  exact @WordInterface.indistinguishableWithin_lowerWith Bool Unit Bool
    (ℕ → ProbOracleComp (netSpec Bool Bool) Bool) Resource (netSpec Bool Bool)
    (WordInterface.net boolPort) (fun _ _ s => PMF.pure (true, s))
    (fun _ _ b => PMF.pure (true, !b)) (fun adv κ => adv κ) (fun _ => ()) (fun _ => false)
    (fun _ => 1) hfit₁ hfit₂ Within (fun _ _ => 0) htyped

/-- Concrete `{Resource : Type*}`-general `WordInterface.indistinguishableWithin_lowerWith_vs_typed`
on a state-toggling `Bool` oracle, together with exact `PMF.pure true` evaluation on
`twoQueryProg`. -/
example {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbOracleComp (netSpec Bool Bool) Bool) → Prop) :
    Game.IndistinguishableWithin
        (wordOracleGame (WordInterface.net boolPort) (fun _ _ b => PMF.pure (true, !b))
          (fun adv κ => (adv κ).lowerWith (WordInterface.net boolPort) 1) (fun _ => false))
        (wordTypedGame (fun _ _ b => PMF.pure (true, !b)) (fun adv κ => adv κ) (fun _ => false))
        Within (fun _ _ => 0) ∧
      wordOracleGame (WordInterface.net boolPort) (fun _ _ b => PMF.pure (true, !b))
          (fun _ _ => twoQueryProg.lowerWith (WordInterface.net boolPort) 1)
          (fun _ => false) () 0 = PMF.pure true := by
  have hfit : ∀ (κ : ℕ) (q : Bool) (b : Bool) x, x ∈ (PMF.pure (true, !b)).support →
      ((WordInterface.net boolPort).reply q x.1).length ≤ 1 := by
    intro _ q _ x hx
    rw [PMF.mem_support_pure_iff] at hx
    rw [hx]
    dsimp only
    cases q <;> decide
  have h2eval : wordOracleGame (WordInterface.net boolPort) (fun _ _ b => PMF.pure (true, !b))
      (fun _ _ => twoQueryProg.lowerWith (WordInterface.net boolPort) 1)
      (fun _ => false) () 0 = PMF.pure true := by
    rw [(WordInterface.net boolPort).eval_wordOracleGame_lowerWith_eq
      (fun _ _ b => PMF.pure (true, !b)) (fun _ _ => twoQueryProg) (fun _ => false) (fun _ => 1)
      hfit () 0]
    let M₂ : Machine OracleSpec.empty (netSpec Bool Bool) :=
      { State := Bool, init := pure false, handle := fun _ s => pure (true, !s) }
    have h2q : ProbOracleComp.runWith (fun _ (s : Bool) => PMF.pure (true, !s))
        twoQueryProg false = Machine.closeEval (M₂.runFrom twoQueryProg false) := by
      rw [Machine.closeEval_runFrom]
      rfl
    dsimp only [wordTypedGame]
    rw [h2q]
    dsimp only [twoQueryProg, queryNet]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [M₂, StateT.run]
    rw [pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [StateT.run]
    rw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  exact And.intro
    (@WordInterface.indistinguishableWithin_lowerWith_vs_typed Bool Bool
      (ℕ → ProbOracleComp (netSpec Bool Bool) Bool) Resource (netSpec Bool Bool)
      (WordInterface.net boolPort) (fun _ _ b => PMF.pure (true, !b)) (fun adv κ => adv κ)
      (fun _ => false) (fun _ => 1) hfit Within)
    h2eval

/-- Concrete `{Resource : Type*}`-general
`WordInterface.indistinguishableWithin_encodeOracle_normalizeRequests` on `unaryBoolInterface`
(reconciling off-image `[true, true]` queries) and
`WordInterface.indistinguishableWithin_clampWord_of_le` at `bound = 1`, contrasted with the
`2`-bit `clampWordSepWord 1` refutation. -/
example {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → Probability.WordOracleComp unaryBoolInterface.Channel Bool) → Prop)
    (WithinC : ℕ → Resource →
      (ℕ → ProbOracleComp (fun _ : Unit => List Bool) Bool) → Prop) :
    Game.IndistinguishableWithin
        (wordOracleGame unaryBoolInterface (fun _ _ (s : Bool) => PMF.pure (!s, !s))
          (fun adv κ => adv κ) (fun _ => false))
        (wordCodecOracleGame unaryBoolInterface (fun _ _ (s : Bool) => PMF.pure (!s, !s))
          (fun adv κ => unaryBoolInterface.normalizeRequests (adv κ)) (fun _ => false))
        Within (fun _ _ => 0) ∧
      wordOracleGame unaryBoolInterface (fun _ _ (s : Bool) => PMF.pure (!s, !s))
          (fun _ _ => offImageWordDist) (fun _ => false) () 0 =
        wordCodecOracleGame unaryBoolInterface (fun _ _ (s : Bool) => PMF.pure (!s, !s))
          (fun _ _ => unaryBoolInterface.normalizeRequests offImageWordDist)
          (fun _ => false) () 0 ∧
      Game.IndistinguishableWithin
        (clampWordOracleGame (fun _ => id)
          (fun _ _ (s : Unit) => PMF.pure ([false], s)) (fun adv κ => adv κ) (fun _ => ()))
        (clampWordOracleGame (fun _ => clampWord 1)
          (fun _ _ (s : Unit) => PMF.pure ([false], s)) (fun adv κ => adv κ) (fun _ => ()))
        WithinC (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (clampWordOracleGame (fun _ => id) (fun _ => constWordOracle (clampWordSepWord 1))
          (fun adv κ => adv κ []) (fun _ => ()))
        (clampWordOracleGame clampWord (fun _ => constWordOracle (clampWordSepWord 1))
          (fun adv κ => adv κ []) (fun _ => ()))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hfitC : ∀ (κ : ℕ) (q : Unit) (s : Unit) x, x ∈ (PMF.pure ([false], s)).support →
      x.1.length ≤ 1 := by
    intro _ _ _ x hx
    rw [PMF.mem_support_pure_iff] at hx
    rw [hx]
    dsimp only
    decide
  have hen := WordInterface.indistinguishableWithin_encodeOracle_normalizeRequests
    unaryBoolInterface (fun _ _ (s : Bool) => PMF.pure (!s, !s)) (fun adv κ => adv κ)
    (fun _ => false) Within
  have heval : wordOracleGame unaryBoolInterface (fun _ _ (s : Bool) => PMF.pure (!s, !s))
        (fun _ _ => offImageWordDist) (fun _ => false) () 0 =
      wordCodecOracleGame unaryBoolInterface (fun _ _ (s : Bool) => PMF.pure (!s, !s))
        (fun _ _ => unaryBoolInterface.normalizeRequests offImageWordDist)
        (fun _ => false) () 0 := by
    dsimp only [wordOracleGame, wordCodecOracleGame]
    exact congrArg (PMF.map Prod.fst)
      (unaryBoolInterface.runWith_encodeOracle_eq_wordOracle_normalizeRequests
        (fun _ (s : Bool) => PMF.pure (!s, !s)) offImageWordDist false)
  have hcw := WordInterface.indistinguishableWithin_clampWord_of_le
    (fun _ _ (s : Unit) => PMF.pure ([false], s)) (fun adv κ => adv κ) (fun _ => ())
    (fun _ => 1) hfitC WithinC
  have hsep : ¬ Game.IndistinguishableWithin
      (clampWordOracleGame (fun _ => id) (fun _ => constWordOracle (clampWordSepWord 1))
        (fun adv κ => adv κ []) (fun _ => ()))
      (clampWordOracleGame clampWord (fun _ => constWordOracle (clampWordSepWord 1))
        (fun adv κ => adv κ []) (fun _ => ()))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
    Game.IndistinguishableWithin.not_of_lt 1 1 (fun _ _ => clampWordSepDist 1)
      (isQueryBounded_clampWordSepDist 1).2
      (lt_of_lt_of_eq (by norm_num) (advantage_clampWord_exceed_eq_one 1).symm)
  exact ⟨hen, heval, hcw, hsep⟩

/-- Under `Game.WithinQueries`, `1`-query `truncTypedDist limit` refutes every error bound `< 1`
against the `limit`-truncated lowered oracle (`truncWord1 limit` has `limit + 1` bits), whereas
after `limit = 2` truncation `truncWord0 2` and `truncWord1 2` have advantage `0`. -/
example (limit κ : ℕ) :
    Game.advantage
        (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord0 2))
          (fun _ _ => (truncTypedDist 2).lowerWith bitWordInterface 2) (fun _ => ()) () 0)
        (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 2))
          (fun _ _ => (truncTypedDist 2).lowerWith bitWordInterface 2) (fun _ => ()) () 0) =
        0 ∧
      ¬ Game.IndistinguishableWithin
        (wordTypedGame (fun _ => constWordOracle (truncWord1 limit))
          (fun adv κ => adv κ []) (fun _ => ()))
        (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 limit))
          (fun adv κ => (adv κ []).lowerWith bitWordInterface limit) (fun _ => ()))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨by rw [eval_lowerWith_truncOracle_eq 2 0, Game.advantage_self],
    Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ _ => truncTypedDist limit)
      (isQueryBounded_truncTypedDist limit).2
      (lt_of_lt_of_eq (by norm_num) (advantage_truncOracle_lowerWith_eq_one limit κ).symm)⟩

/-- Comparing `0` vs `1` queries: while `indistinguishableWithin_zeroQuery_encodeOracle` gives `0`
advantage at `q = 0`, at `q = 1` under `Game.WithinQueries` no error bound `< 1` holds. -/
example (κ : ℕ) :
    Game.IndistinguishableWithin
        (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord0 0))
          (fun adv _ => adv) (fun _ => ()))
        (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 0))
          (fun adv _ => adv) (fun _ => ()))
        (fun _ (q : ℕ) adv => ProbOracleComp.IsQueryBounded adv q ∧ q = 0) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord0 0))
          (fun adv κ => (adv κ []).lowerWith bitWordInterface 1) (fun _ => ()))
        (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 0))
          (fun adv κ => (adv κ []).lowerWith bitWordInterface 1) (fun _ => ()))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨indistinguishableWithin_zeroQuery_encodeOracle bitWordInterface _ _ _ _
      (fun _ _ _ h => by rw [h.2] at h; exact h.1), ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ _ => truncTypedDist 0)
    (isQueryBounded_truncTypedDist 0).2
    (lt_of_lt_of_eq (by norm_num) (advantage_oneQuery_bitWord_eq_one κ).symm)

/-- Off-image sharpness under `Game.WithinQueries`: without `normalizeRequests`, `1`-query
`offImageWordDist` refutes every error bound `< 1` between `encodeOracle` and `wordOracle`. -/
example (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
      (wordOracleGame unaryBoolInterface (fun _ _ s => PMF.pure (true, s))
        (fun adv κ => adv κ []) (fun _ => ()))
      (wordCodecOracleGame unaryBoolInterface (fun _ _ s => PMF.pure (true, s))
        (fun adv κ => adv κ []) (fun _ => ()))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ _ => offImageWordDist)
    isQueryBounded_offImageWordDist.2
    (lt_of_lt_of_eq (by norm_num) (advantage_offImage_encodeOracle_vs_wordCodec_eq_one κ).symm)

end CslibFrontierTests.Crypto.ConcreteUcPortCodec
