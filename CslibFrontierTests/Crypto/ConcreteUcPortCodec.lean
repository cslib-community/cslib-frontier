/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PortCodecConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `PortCodecConcrete`

Checks on `CslibFrontier/Crypto/Protocols/UC/PortCodecConcrete.lean` exercising consequences its
lemmas do not already state:

* concrete `boolPort` and `boolWordCodec` clamping round-trips via `clampWord_eq_self_iff` /
  `clampWord_of_le` and strict inequality above the length bound;
* composition of `isQueryBounded_lowerQuery`, `isQueryBounded_lowerQuery_ext`,
  `isCostBounded_lowerWith`, `lowerWith`, `normalizeRequests`
  (`isQueryBounded_normalizeRequests_total`), and `Cslib.OracleCodec.isQueryBounded_adapt_total`
  (both with and without `normalizeRequests`) across `twoQueryProg`;
* concrete `wordHandle` (`1`-call `oneCallMachine` over non-empty `unitInterface`) and `wordStep`
  (`1`-sample `sampleStep` calling `ProbComp.unifFin 1` over `boolWordCodec`) preserving budget `1`;
* concrete UC protocol + non-reflexive adversary transport (`ucLoweredGame_eq_ucGame` and
  `ucLoweredGame_indistinguishableWithin_of_ucGame` between `dummyAdversary` and `bitFlipAdv`)
  with reply cap `limit := fun _ => 3`;
* `{Resource : Type*}`-general `WordInterface.indistinguishableWithin_lowerWith`,
  `WordInterface.eval_wordOracleGame_lowerWith_eq`,
  `WordInterface.runWith_encodeOracle_eq_wordOracle_normalizeRequests`, and
  `WordInterface.indistinguishableWithin_clampWord_of_le` alongside concrete `PMF.pure`
  evaluations on `twoQueryProg` and normalized off-image `((), [false])`;
* `Game.IndistinguishableWithin.not_of_lt` refutations under `Game.WithinQueries` at budget `1`
  via `exists_clampWord_exceed_advantage_one`,
  `exists_truncOracle_lowerWith_collapse_and_separation`,
  `exists_oneQuery_wordOracle_advantage_one` (paired with distinct-state
  `indistinguishableWithin_zeroQuery_encodeOracle`), and
  `exists_offImage_encodeOracle_vs_wordCodec_advantage_one`.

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

private def sampleStep : Bool → StateT Bool ProbComp Bool :=
  fun q s => do
    let r ← ProbComp.unifFin 1
    return (q ^^ s ^^ (r.val == 0), !s)

private def echoFunc : IdealFunctionality 1 Bool Bool Unit Bool where
  State := Bool
  init _ _ := pure false
  onInput _ x s := pure (some (x ^^ s), !s)
  onBackdoor _ s := pure (s, s)

private def oneCallMachine : Machine (netSpec Unit Bool) (netSpec Bool Bool) where
  State := Unit
  init := pure ()
  handle _ s := queryNet () >>= fun b => pure (b, s)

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

/-- Concrete `boolPort` and `boolWordCodec` clamping fit in `1` bit, while `List.replicate 3 true`
is not fixed at bound `2`. -/
example (b : Bool) :
    clampWord 1 (boolPort.query b) = boolPort.query b ∧
      boolPort.queryDecoder.decode (clampWord 1 (boolPort.query b)) = b ∧
      boolPort.replyDecoder.decode (clampWord 1 (boolPort.reply b)) = b ∧
      boolWordCodec.decode (clampWord 1 (boolWordCodec.enc b)) = b ∧
      clampWord 2 (List.replicate 3 true) ≠ List.replicate 3 true := by
  have hqLen : (boolPort.query b).length ≤ 1 := by cases b <;> decide
  have hrLen : (boolPort.reply b).length ≤ 1 := by cases b <;> decide
  have hwcLen : (boolWordCodec.enc b).length ≤ 1 := by cases b <;> decide
  refine ⟨(clampWord_eq_self_iff 1 (boolPort.query b)).mpr hqLen, ?_, ?_, ?_, ?_⟩
  · rw [clampWord_of_le hqLen, boolPort.queryDecoder.decode_enc]
  · rw [clampWord_of_le hrLen, boolPort.replyDecoder.decode_enc]
  · rw [clampWord_of_le hwcLen, boolWordCodec.decode_enc]
  · exact (clampWord_eq_self_iff 2 (List.replicate 3 true)).not.mpr (by decide)

/-- Single `lowerQuery` lowering, weighted cost bounds under `isCostBounded_lowerWith`, multi-query
`lowerWith`, `normalizeRequests`, and `Cslib.OracleCodec.isQueryBounded_adapt_total` (both directly
on un-normalized lowered programs and after `normalizeRequests`) compose across `twoQueryProg`. -/
example :
    OracleComp.IsQueryBounded ((WordInterface.net boolPort).lowerQuery 4 true) 1 ∧
      ProbOracleComp.IsQueryBounded ((WordInterface.net boolPort).lowerQuery 4 false) 1 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 2) fun _ => 1)
        (twoQueryProg.lowerWith (WordInterface.net boolPort) 4) 3 ∧
      OracleComp.IsQueryBounded (twoQueryProg.lowerWith (WordInterface.net boolPort) 4) 2 ∧
      (twoQueryProg.lowerWith (WordInterface.net boolPort) 4).IsQueryBounded 2 ∧
      OracleComp.IsQueryBounded
        ((WordInterface.net boolPort).toOracleCodec.adapt
          (twoQueryProg.lowerWith (WordInterface.net boolPort) 4)) 2 ∧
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
  have hNorm : OracleComp.IsQueryBounded
      ((WordInterface.net boolPort).normalizeRequests
        (twoQueryProg.lowerWith (WordInterface.net boolPort) 4)) 2 :=
    (WordInterface.net boolPort).isQueryBounded_normalizeRequests_total hLow
  refine ⟨WordInterface.isQueryBounded_lowerQuery (WordInterface.net boolPort) 4 true,
    WordInterface.isQueryBounded_lowerQuery_ext (WordInterface.net boolPort) 4 false,
    (WordInterface.net boolPort).isCostBounded_lowerWith 4 hCostBound hCost,
    hLow, (WordInterface.net boolPort).isCostBounded_lowerWith 4 (fun _ => le_rfl) h2,
    (WordInterface.net boolPort).toOracleCodec.isQueryBounded_adapt_total hLow,
    hNorm,
    (WordInterface.net boolPort).toOracleCodec.isQueryBounded_adapt_total hNorm⟩

/-- Concrete `wordHandle` (`1`-query `oneCallMachine` over non-empty `unitInterface`) and `wordStep`
(`1`-sample `sampleStep` calling `ProbComp.unifFin 1` over `boolWordCodec`) preserve budget `1`. -/
example (req : (WordInterface.net boolPort).Channel × List Bool) (state : List Bool)
    (p : List Bool × List Bool) :
    OracleComp.IsQueryBounded
        (wordHandle (fun (_ : ℕ) (_ : Finset (Fin 1)) => oneCallMachine)
          unitInterface (WordInterface.net boolPort) (fun _ _ => punitWordCodec)
          { secParam := 0, replyBound := 1, corrupted := (∅ : Finset (Fin 1)) } req state) 1 ∧
      (IdealFunctionality.wordStep boolPort boolWordCodec sampleStep p).IsQueryBounded 1 := by
  have hM : oneCallMachine.IsBounded 1 := by
    refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun _ s => ?_⟩
    dsimp only [oneCallMachine, queryNet, ProbOracleComp.query, OracleComp.IsQueryBounded]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr ())).bind (m := 0)
      fun r => OracleComp.IsCostBounded.pure (r, s) 0
  have hStep : ∀ q s, ((sampleStep q).run s).IsQueryBounded 1 := by
    intro q s
    dsimp only [sampleStep, StateT.run, ProbComp.unifFin, OracleComp.IsQueryBounded]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) 1).bind (m := 0)
      fun (r : Fin 2) => OracleComp.IsCostBounded.pure (q ^^ s ^^ (r.val == 0), !s) 0
  exact ⟨WordInterface.isQueryBounded_wordHandle (n := 1)
      (M := fun _ _ => oneCallMachine) (fun _ _ => punitWordCodec) hM req state,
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
      uc_norm
      refine @bind_congr (ProbOracleComp OracleSpec.empty) _ _ _ _ _ _ fun a => ?_
      exact hcont a.1 a.2 (b, a.2) rfl
    · change (P.handle (.inr q)).run s₁ >>= k₁ =
        (Equiv.prodAssoc _ _ _ <$> P.runFrom (Machine.liftRightProgram (partySpec 1 Bool Bool)
          ((·, !b) <$> ProbOracleComp.query q)) s₁) >>= k₂
      rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
        Machine.runFrom_query]
      simp only [← bind_pure_comp, Equiv.prodAssoc_apply]
      uc_norm
      refine @bind_congr (ProbOracleComp OracleSpec.empty) _ _ _ _ _ _ fun a => ?_
      exact hcont a.1 a.2 (!b, a.2) rfl
  have hclose : (Machine.closeEval (P.runFrom (test.env κ test.aux) sP)).bind
        (fun x => PMF.pure x.1) =
      (Machine.closeEval (M₂.runFrom (test.env κ test.aux) (false, sP))).bind
        (fun x => PMF.pure x.1) := by
    simpa only [Machine.closeEval_bind, Machine.closeEval_pure] using
      congrArg Machine.closeEval hrun
  exact hclose

/-- Concrete UC lowering (`limit := fun _ => 3`) matches `ucGame` exactly via
`ucLoweredGame_eq_ucGame` for `echoFunc.toProtocol` against `dummyAdversary`, and transfers
`Game.IndistinguishableWithin` against the distinct state-toggling adversary `bitFlipAdv` over
arbitrary `Within`. -/
example {Resource : Type*} (Within : ℕ → Resource →
    UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool) → Prop) :
    (∀ test κ,
      ucLoweredGame echoFunc.toProtocol
          (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool))
          partyPort advPort (fun _ => 3) test κ =
        ucGame echoFunc.toProtocol
          (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) test κ) ∧
      Game.IndistinguishableWithin
        (ucLoweredGame echoFunc.toProtocol
          (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool))
          partyPort advPort (fun _ => 3))
        (ucLoweredGame echoFunc.toProtocol bitFlipAdv partyPort advPort (fun _ => 3))
        Within (fun _ _ => 0) := by
  have hfit : ∀ (A : ExecAdversary 1 Bool Bool Unit Bool (RoutedNetQ 1 Bool Unit)
        (RoutedNetR Bool Bool)) κ
      (test : UCTest 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool)) q s,
        ∀ x ∈ (Machine.closeEval (((execMachine echoFunc.toProtocol A κ
          test.corrupted).handle q).run s)).support,
          ((WordInterface.exec partyPort advPort).reply q x.1).length ≤ 3 := by
    intro _ _ _ q _ x _
    rcases q with ⟨i, b⟩ | q
    · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, partyPort,
        WordPort.ofDecoder, Decoder.option, Decoder.bool]
      rcases x with ⟨_ | (_ | _), _⟩ <;> dsimp only <;> exact of_decide_eq_true rfl
    · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, advPort, partyPort,
        WordPort.sum, WordPort.ofDecoder, Decoder.option, Decoder.bool]
      rcases x with ⟨(_ | (_ | _)) | (_ | _), _⟩ <;> dsimp only <;> exact of_decide_eq_true rfl
  refine ⟨fun test κ => ucLoweredGame_eq_ucGame echoFunc.toProtocol
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Bool))
      partyPort advPort (fun _ => 3) test κ (hfit _ κ test),
    ucLoweredGame_indistinguishableWithin_of_ucGame partyPort advPort (fun _ => 3)
      (fun κ _ test _ => hfit _ κ test) (fun κ _ test _ => hfit bitFlipAdv κ test)
      fun κ _ test _ => by
        rw [echo_ucGame_dummy_eq_bitFlip test κ, Game.advantage_self]⟩

/-- Under `Game.WithinQueries`, `exists_clampWord_exceed_advantage_one bound` exhibits a
`(bound + 1)`-bit oracle and `1`-query adversary refuting every error bound `< 1` between the
unclamped and `clampWord bound` bitstring oracles. -/
example (bound : ℕ) :
    ∃ (oracle : ℕ → Unit → StateT Unit PMF (List Bool)),
      (∀ κ q s, ∀ x ∈ (oracle κ q s).support, x.1.length = bound + 1) ∧
      ¬ Game.IndistinguishableWithin
        (clampWordOracleGame (fun _ => id) oracle (fun adv κ => adv κ []) (fun _ => ()))
        (clampWordOracleGame clampWord oracle (fun adv κ => adv κ []) (fun _ => ()))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨oracle, dist, hlen, hq, hadv⟩ := exists_clampWord_exceed_advantage_one bound
  exact ⟨oracle, hlen, Game.IndistinguishableWithin.not_of_lt bound 1 (fun _ _ => dist) hq
    (lt_of_lt_of_eq (by norm_num) hadv.symm)⟩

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

/-- Concrete `WordInterface.eval_wordOracleGame_lowerWith_eq` reduction followed by exact
`PMF.pure true` evaluation on `twoQueryProg` against a state-toggling `Bool` oracle. -/
example :
    wordOracleGame (WordInterface.net boolPort) (fun _ _ b => PMF.pure (true, !b))
        (fun _ _ => twoQueryProg.lowerWith (WordInterface.net boolPort) 1)
        (fun _ => false) () 0 = PMF.pure true := by
  have hfit : ∀ (q b : Bool) x, x ∈ (PMF.pure (true, !b)).support →
      ((WordInterface.net boolPort).reply q x.1).length ≤ 1 := by
    intro q _ x hx
    rw [PMF.mem_support_pure_iff] at hx
    rw [hx]
    dsimp only
    cases q <;> decide
  rw [(WordInterface.net boolPort).eval_wordOracleGame_lowerWith_eq
    (fun _ _ b => PMF.pure (true, !b)) (fun _ _ => twoQueryProg) (fun _ => false) (fun _ => 1)
    hfit]
  dsimp only [wordTypedGame, twoQueryProg, queryNet]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [PMF.pure_bind]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [PMF.pure_bind, Bool.and_self, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Off-image request normalization (`runWith_encodeOracle_eq_wordOracle_normalizeRequests`)
evaluated explicitly to `PMF.pure true` on `((), [false])` against a state-toggling `Bool` oracle,
together with `{Resource : Type*}`-general `WordInterface.indistinguishableWithin_clampWord_of_le`
at `bound = 1` vs a `2`-bit clamping refutation. -/
example {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp (fun _ : Unit => List Bool) Bool) → Prop) :
    let uI := WordInterface.net (WordPort.ofDecoder Decoder.unary Decoder.bool)
    let offDist : Probability.WordOracleComp uI.Channel Bool := do
      let r : List Bool ← ProbOracleComp.query (uI.channel 0, [false])
      return r.headD false
    wordOracleGame uI (fun _ _ (s : Bool) => PMF.pure (!s, !s))
        (fun _ _ => offDist) (fun _ => false) () 0 = PMF.pure true ∧
      wordCodecOracleGame uI (fun _ _ (s : Bool) => PMF.pure (!s, !s))
        (fun _ _ => uI.normalizeRequests offDist) (fun _ => false) () 0 = PMF.pure true ∧
      Game.IndistinguishableWithin
        (clampWordOracleGame (fun _ => id)
          (fun _ _ (s : Unit) => PMF.pure ([false], s)) (fun adv κ => adv κ) (fun _ => ()))
        (clampWordOracleGame (fun _ => clampWord 1)
          (fun _ _ (s : Unit) => PMF.pure ([false], s)) (fun adv κ => adv κ) (fun _ => ()))
        Within (fun _ _ => 0) ∧
      ∃ (oracle : ℕ → Unit → StateT Unit PMF (List Bool)),
        ¬ Game.IndistinguishableWithin
          (clampWordOracleGame (fun _ => id) oracle (fun adv κ => adv κ []) (fun _ => ()))
          (clampWordOracleGame clampWord oracle (fun adv κ => adv κ []) (fun _ => ()))
          Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro uI offDist
  have hfitC : ∀ (κ : ℕ) (q : Unit) (s : Unit) x, x ∈ (PMF.pure ([false], s)).support →
      x.1.length ≤ 1 := by
    intro _ _ _ x hx
    rw [PMF.mem_support_pure_iff] at hx
    rw [hx]
    dsimp only
    decide
  have hevalL : wordOracleGame uI (fun _ _ (s : Bool) => PMF.pure (!s, !s))
      (fun _ _ => offDist) (fun _ => false) () 0 = PMF.pure true := by
    have hstep :
        uI.encodeOracle (fun _ (s : Bool) => PMF.pure (!s, !s))
          (uI.channel 0, [false]) false =
          PMF.pure ([true], true) := by
      simpa [uI, WordInterface.net, WordPort.ofDecoder, Decoder.unary, Decoder.bool,
        encBool_apply] using
        WordInterface.encodeOracle_apply uI (fun _ (s : Bool) => PMF.pure (!s, !s))
          (uI.channel 0) [false] false
    dsimp only [wordOracleGame, wordTypedGame, offDist]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep]
    simp only [PMF.pure_bind, List.headD_cons, ProbOracleComp.runWith_pure, PMF.pure_map]
  have hevalR : wordCodecOracleGame uI (fun _ _ (s : Bool) => PMF.pure (!s, !s))
      (fun _ _ => uI.normalizeRequests offDist) (fun _ => false) () 0 = PMF.pure true := by
    dsimp only [wordCodecOracleGame, wordTypedGame]
    rw [← uI.runWith_encodeOracle_eq_wordOracle_normalizeRequests
      (fun _ (s : Bool) => PMF.pure (!s, !s)) offDist false]
    exact hevalL
  have hcw := WordInterface.indistinguishableWithin_clampWord_of_le
    (fun _ _ (s : Unit) => PMF.pure ([false], s)) (fun adv κ => adv κ) (fun _ => ())
    (fun _ => 1) hfitC Within
  obtain ⟨oracle, dist, _, hq, hadv⟩ := exists_clampWord_exceed_advantage_one 1
  have hsep : ¬ Game.IndistinguishableWithin
      (clampWordOracleGame (fun _ => id) oracle (fun adv κ => adv κ []) (fun _ => ()))
      (clampWordOracleGame clampWord oracle (fun adv κ => adv κ []) (fun _ => ()))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
    Game.IndistinguishableWithin.not_of_lt 1 1 (fun _ _ => dist) hq
      (lt_of_lt_of_eq (by norm_num) hadv.symm)
  exact ⟨hevalL, hevalR, hcw, oracle, hsep⟩

/-- Under `Game.WithinQueries`, `exists_truncOracle_lowerWith_collapse_and_separation limit κ`
exhibits two deterministic `(limit + 1)`-bit oracles that collapse to `0` advantage under
`lowerWith ... limit` while refuting every error bound `< 1` between the typed game and the
`limit`-truncated lowered game. -/
example (limit κ : ℕ) :
    ∃ (iface : WordInterface (netSpec Unit (List Bool)))
      (oracle₀ oracle₁ : ℕ → Unit → StateT Unit PMF (List Bool))
      (dist : ProbOracleComp (netSpec Unit (List Bool)) Bool),
      Game.advantage
          (wordOracleGame iface oracle₀ (fun _ _ => dist.lowerWith iface limit)
            (fun _ => ()) () κ)
          (wordOracleGame iface oracle₁ (fun _ _ => dist.lowerWith iface limit)
            (fun _ => ()) () κ) = 0 ∧
        ¬ Game.IndistinguishableWithin
          (wordTypedGame oracle₁ (fun adv κ => adv κ []) (fun _ => ()))
          (wordOracleGame iface oracle₁ (fun adv κ => (adv κ []).lowerWith iface limit)
            (fun _ => ()))
          Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨iface, oracle₀, oracle₁, dist, hq, _, _, hcoll, hadv⟩ :=
    exists_truncOracle_lowerWith_collapse_and_separation limit κ
  exact ⟨iface, oracle₀, oracle₁, dist, by rw [hcoll, Game.advantage_self],
    Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ _ => dist) hq
      (lt_of_lt_of_eq (by norm_num) hadv.symm)⟩

/-- Comparing `0` vs `1` queries across distinct state spaces (`Unit` vs `Bool`): while
`indistinguishableWithin_zeroQuery_encodeOracle` gives `0` advantage at `q = 0`, at `q = 1`
`exists_oneQuery_wordOracle_advantage_one κ` refutes every error bound `< 1`. -/
example (κ : ℕ) :
    ∃ (iface : WordInterface (netSpec Unit (List Bool)))
      (oracle₀ oracle₁ : ℕ → Unit → StateT Unit PMF (List Bool)),
      Game.IndistinguishableWithin
          (wordOracleGame iface oracle₀ (fun adv _ => adv) (fun _ => ()))
          (wordOracleGame iface (fun k q (b : Bool) => (oracle₁ k q ()).map (·.1, !b))
            (fun adv _ => adv) (fun _ => false))
          (fun _ (q : ℕ) adv => ProbOracleComp.IsQueryBounded adv q ∧ q = 0) (fun _ _ => 0) ∧
        ¬ Game.IndistinguishableWithin
          (wordOracleGame iface oracle₀ (fun adv κ => (adv κ []).lowerWith iface 1)
            (fun _ => ()))
          (wordOracleGame iface oracle₁ (fun adv κ => (adv κ []).lowerWith iface 1)
            (fun _ => ()))
          Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨iface, oracle₀, oracle₁, dist, hq, hadv⟩ := exists_oneQuery_wordOracle_advantage_one κ
  exists iface, oracle₀, oracle₁
  constructor
  · apply indistinguishableWithin_zeroQuery_encodeOracle
    exact fun _ _ _ h => by rw [h.2] at h; exact h.1
  · exact Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ _ => dist) hq
      (lt_of_lt_of_eq (by norm_num) hadv.symm)

/-- Off-image sharpness under `Game.WithinQueries`: without `normalizeRequests`,
`exists_offImage_encodeOracle_vs_wordCodec_advantage_one κ` refutes every error bound `< 1` between
`encodeOracle` and `wordOracle`. -/
example (κ : ℕ) :
    ∃ (iface : WordInterface (netSpec ℕ Bool)),
      ¬ Game.IndistinguishableWithin
        (wordOracleGame iface (fun _ _ s => PMF.pure (true, s))
          (fun adv κ => adv κ []) (fun _ => ()))
        (wordCodecOracleGame iface (fun _ _ s => PMF.pure (true, s))
          (fun adv κ => adv κ []) (fun _ => ()))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨iface, dist, hq, hadv⟩ := exists_offImage_encodeOracle_vs_wordCodec_advantage_one κ
  exact ⟨iface, Game.IndistinguishableWithin.not_of_lt κ 1 (fun _ _ => dist) hq
    (lt_of_lt_of_eq (by norm_num) hadv.symm)⟩

end CslibFrontierTests.Crypto.ConcreteUcPortCodec
