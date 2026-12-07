/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GGM.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKeyConcrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Checked tests for concrete GGM and multi-key PRF security

Exercises:
* an unconditional non-vacuous `Game.WithinQueries` witness (`xorMaskPRF`, exact `0` error at
  `q ≤ 1` and trivial `1` error at `q ≥ 2`), propagated to `t = 4` keys via
  `indistinguishableWithin_multiKey_withinQueries` (yielding `0` multi-key advantage at `q = 1`);
* `GGM.advantage_le_doubleHybrid` together with a `1 / 2`-advantage attack on `constZeroGen`,
  forcing a `≥ 1 / 2` PRG advantage on `GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1`;
* non-vacuity checks showing that `constZeroGen` and `constZeroPRF` achieve concrete advantage
  `1 / 2` at `n = 1` with `1` query.
-/

set_option linter.privateModule false

namespace Cslib.Tests.ConcreteGGMMultiKeyPRF

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal

/-! ### 1. Non-vacuous `Game.WithinQueries` multi-key witness (`xorMaskPRF`) -/

private def xorMaskPRF (key query : List Bool) : List Bool :=
  List.zipWith Bool.xor key query

private theorem xorMaskPRF_length (key query : List Bool) (h : query.length = key.length) :
    (xorMaskPRF key query).length = key.length := by
  simp [xorMaskPRF, h]

private theorem interpret_zero_pmf {α : Type}
    (o₁ o₂ : Unit × List Bool → PMF (List Bool)) (c : WordOracleComp Unit α)
    {r : ℕ} (hr : r = 0) (hc : c.IsQueryBounded r) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₁) c =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂) c := by
  induction hc with
  | pure _ _ => rfl
  | liftBind q _ m _ ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
        PMF.monad_bind_eq_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      exact ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr)
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private theorem interpret_zero_state_pmf {σ α : Type}
    (o₁ : Unit × List Bool → StateT σ PMF (List Bool))
    (o₂ : Unit × List Bool → PMF (List Bool))
    (c : WordOracleComp Unit α) {r : ℕ} (hr : r = 0) (hc : c.IsQueryBounded r) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) o₁) c).run s).map
        Prod.fst =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂) c := by
  induction hc generalizing s with
  | pure _ _ => simp
  | liftBind q _ m _ ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      exact ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr) s
    | inr _ =>
      simp only [Sum.elim_inr] at hr
      omega

private theorem eval_prfReal_xorMask_eq_lazy (n : ℕ) {α : Type}
    (prog : WordOracleComp Unit α) {r : ℕ} (hr : r ≤ 1) (hc : prog.IsQueryBounded r) :
    (BitString.uniformList n).bind (fun key =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => PMF.pure (prfOracle xorMaskPRF n key req.2)))
        prog) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req => lazyRandomFunctionOracle n n req.2))
        prog).run (fun _ => none)).map Prod.fst := by
  induction hc with
  | pure a _ =>
    simp [PMF.monad_pure_eq_pure, PMF.bind_const]
  | liftBind q cont m hcont ih =>
    cases q with
    | inl k =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      exact ih b (by simp only [Sum.elim_inl, add_zero] at hr; exact hr)
    | inr req =>
      rcases req with ⟨⟨⟩, query⟩
      have hm0 : m = 0 := by
        simp only [Sum.elim_inr] at hr
        omega
      let dummy : Unit × List Bool → PMF (List Bool) := fun _ => PMF.pure []
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, PMF.map_bind, PMF.monad_bind_eq_bind, PMF.pure_bind]
      have hlhs : (BitString.uniformList n).bind (fun key =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
            (fun r => PMF.pure (prfOracle xorMaskPRF n key r.2)))
            (cont (prfOracle xorMaskPRF n key query))) =
          (BitString.uniformList n).bind (fun key =>
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
              (cont (prfOracle xorMaskPRF n key query))) := by
        refine congrArg (PMF.bind _) (funext fun key => ?_)
        exact interpret_zero_pmf _ dummy (cont _) hm0 (hcont _)
      have hrhs : ∀ p : List Bool × RandomOracle.Cache (fun _ : BitString n => BitString n),
          ((OracleComp.interpret (OracleComp.sumHandler
            (fun k => StateT.lift (ProbComp.unifOracle k))
            (fun r => lazyRandomFunctionOracle n n r.2)) (cont p.1)).run p.2).map Prod.fst =
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy) (cont p.1) :=
        fun p => interpret_zero_state_pmf _ dummy (cont p.1) hm0 (hcont p.1) p.2
      rw [hlhs]
      simp_rw [hrhs]
      by_cases hlen : query.length = n
      · have hlhsXor : (BitString.uniformList n).bind (fun key =>
            OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
              (cont (prfOracle xorMaskPRF n key query))) =
            (BitString.uniformList n).bind (fun reply =>
              OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle dummy)
                (cont reply)) := by
          simp only [prfOracle, hlen, ↓reduceIte, xorMaskPRF]
          rw [← hlen]
          conv_rhs => rw [← BitString.uniformList_map_zipWith_xor query, PMF.bind_map]
          rfl
        have hlazy : (lazyRandomFunctionOracle n n query).run (fun _ => none) =
            (PMF.uniformOfFintype (BitString n)).map
              (fun w => (List.ofFn w,
                Function.update (fun _ : BitString n => (none : Option (BitString n)))
                  (BitString.ofList n query) (some w))) := by
          simp only [lazyRandomFunctionOracle, randomFunctionQuery, hlen, ↓reduceIte,
            ProbOracleComp.query, OracleComp.interpret_map, OracleComp.interpret_query]
          dsimp [OracleComp.sumHandler, Functor.map, StateT.map, StateT.run]
          rw [RandomOracle.answer_of_none _ _ _ rfl, PMF.bind_map]
          rfl
        rw [hlhsXor, hlazy, PMF.bind_map, BitString.uniformList, PMF.bind_map]
        rfl
      · simp only [prfOracle, hlen, ↓reduceIte, PMF.bind_const, lazyRandomFunctionOracle,
          randomFunctionQuery, OracleComp.interpret_pure, StateT.run_pure,
          PMF.monad_pure_eq_pure, PMF.pure_bind]

private theorem xorMaskPRF_withinQueries :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id xorMaskPRF a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) := by
  intro n q adversary hq
  by_cases hq1 : q ≤ 1
  · simp only [hq1, ↓reduceIte]
    have heq : ProbComp.eval (prfRealGame id xorMaskPRF adversary n) =
        ProbComp.eval (prfIdealGame id id adversary n) := by
      simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, prfIdealGame_eq_lazy,
        ← ProbOracleComp.interpret_pure_eq_eval_run]
      exact eval_prfReal_xorMask_eq_lazy n (adversary n []) hq1 hq
    rw [heq, Game.advantage_self]
  · simp only [hq1, ↓reduceIte]
    exact Game.advantage_le_one _ _

/-- Propagating the non-vacuous `xorMaskPRF` bound to `t = 4` keys via
`indistinguishableWithin_multiKey_withinQueries` gives exact `0` advantage for any `1`-query
adversary (`q = 1`) and `≤ 4` for `q ≥ 2`. -/
private theorem test_multiKey_xorMask_withinQueries :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfMultiRealGame xorMaskPRF 4 a n))
      (fun a n => ProbComp.eval (prfMultiIdealGame 4 a n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 4) ∧
    (∀ (n : ℕ) (adversary : MultiKeyDistinguisher 4),
      Game.WithinQueries n 1 adversary →
        Game.advantage (ProbComp.eval (prfMultiRealGame xorMaskPRF 4 adversary n))
          (ProbComp.eval (prfMultiIdealGame 4 adversary n)) = 0) := by
  have hmult : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfMultiRealGame xorMaskPRF 4 a n))
      (fun a n => ProbComp.eval (prfMultiIdealGame 4 a n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 4) := by
    refine (indistinguishableWithin_multiKey_withinQueries xorMaskPRF_length 4
      xorMaskPRF_withinQueries).mono fun _ q => ?_
    by_cases hq : q ≤ 1 <;> simp [hq]
  refine ⟨hmult, fun n adversary hq => le_antisymm ?_ bot_le⟩
  exact (hmult n 1 adversary hq).trans_eq (by simp)

/-! ### 2. Non-vacuity and double-hybrid checks (`constZeroGen`, `constZeroPRF`) -/

private def constZeroGen (seed : List Bool) : List Bool :=
  List.replicate (2 * seed.length) false

private def zeroQueryTester : OracleDistinguisher := fun n _ => do
  let reply ← ProbOracleComp.query ((), List.replicate n false)
  pure (decide (reply = List.replicate n false))

private theorem prfReal_constZeroGen_true (n : ℕ) :
    ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester n) true = 1 := by
  have heval1 : ∀ (m : ℕ) (seed : List Bool),
      GGM.eval constZeroGen seed (List.replicate (m + 1) false) =
        List.replicate seed.length false := by
    intro m
    induction m with
    | zero =>
      intro seed
      rw [List.replicate_succ, GGM.eval_cons]
      simp [GGM.eval, GGM.child, GGM.selectChild, constZeroGen, List.take_replicate,
        Nat.min_eq_left (by omega : seed.length ≤ 2 * seed.length)]
    | succ m ih =>
      intro seed
      rw [List.replicate_succ, GGM.eval_cons, ih]
      simp [GGM.child, GGM.selectChild, constZeroGen, List.take_replicate,
        Nat.min_eq_left (by omega : seed.length ≤ 2 * seed.length)]
  simp only [prfRealGame, zeroQueryTester, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, pure_bind, prfOracle, List.length_replicate, ↓reduceIte, id_eq]
  simp_rw [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [_root_.PMF.bind_apply]
  have hterm : ∀ key : List Bool, (BitString.uniformList n) key *
      _root_.PMF.pure (decide (GGM.eval constZeroGen key (List.replicate n false) =
        List.replicate n false)) true = (BitString.uniformList n) key := by
    intro key
    by_cases hk : key ∈ (BitString.uniformList n).support
    · have hlen := BitString.length_of_mem_support_uniformList hk
      cases n with
      | zero =>
        simp only [List.length_eq_zero_iff] at hlen
        subst hlen
        simp [GGM.eval]
      | succ m =>
        rw [heval1 m key, hlen]
        simp
    · rw [_root_.PMF.mem_support_iff, not_not] at hk
      simp [hk]
  rw [tsum_congr hterm, _root_.PMF.tsum_coe]

private theorem eval_singlePoint_eq_uniform {n : ℕ} (q0 : BitString n) :
    (Probability.PMF.uniformOfFintype (BitString n → BitString n)).map (fun f => f q0) =
      Probability.PMF.uniformOfFintype (BitString n) := by
  let e : Unit ↪ BitString n := ⟨fun _ => q0, fun _ _ _ => rfl⟩
  have hemb := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString n) e
  have heq : (fun f : BitString n → BitString n => f q0) =
      ⇑(Equiv.funUnique Unit (BitString n)) ∘ (fun f (i : Unit) => f (e i)) := rfl
  rw [heq, ← _root_.PMF.map_comp, hemb, Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.funUnique Unit (BitString n))]

private theorem prfIdeal_zeroQueryTester_true (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGame id id zeroQueryTester n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  let q0 : BitString n := BitString.ofList n (List.replicate n false)
  let zeroWord : BitString n := fun _ => false
  have hcheck : ∀ w : BitString n,
      decide (List.ofFn w = List.replicate n false) = decide (w = zeroWord) := by
    intro w
    simp only [decide_eq_decide, zeroWord]
    constructor
    · intro h
      funext i
      simpa using congrArg (fun l => l.getD i.val false) h
    · intro h
      rw [h]
      simp
  have heval : ProbComp.eval (prfIdealGame id id zeroQueryTester n) =
      (Probability.PMF.uniformOfFintype (BitString n)).map (fun w => decide (w = zeroWord)) := by
    simp only [prfIdealGame, zeroQueryTester, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, pure_bind, randomFunctionOracle, List.length_replicate, ↓reduceIte,
      id_eq, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hcomp : (fun f : BitString n → BitString n =>
        _root_.PMF.pure (decide (List.ofFn (f (BitString.ofList n (List.replicate n false))) =
          List.replicate n false))) =
        _root_.PMF.pure ∘ ((fun w : BitString n =>
          decide (List.ofFn w = List.replicate n false)) ∘ (fun f => f q0)) := rfl
    rw [hcomp, _root_.PMF.bind_pure_comp, ← _root_.PMF.map_comp, eval_singlePoint_eq_uniform q0]
    congr 1 with w : 1
    exact hcheck w
  unfold Game.succProbability
  rw [heval, Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Non-vacuity check: `constZeroGen` achieves concrete advantage `1 / 2` with `1` query at
`n = 1`. -/
private theorem not_constZeroGen_ggm_at_one :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester 1))
      (ProbComp.eval (prfIdealGame id id zeroQueryTester 1)) = (2 : ℝ≥0)⁻¹ := by
  have h1 : ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester 1) =
      _root_.PMF.pure true := by
    ext b
    cases b
    · simp only [_root_.PMF.pure_apply, Bool.false_eq_true, ↓reduceIte]
      have ht := prfReal_constZeroGen_true 1
      have hsum := _root_.PMF.tsum_coe (ProbComp.eval (prfRealGame id (GGM.eval constZeroGen)
        zeroQueryTester 1))
      rw [tsum_bool, ht] at hsum
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hsum)
    · simpa [_root_.PMF.pure_apply] using prfReal_constZeroGen_true 1
  have h2 := prfIdeal_zeroQueryTester_true 1
  rw [h1, Game.advantage_pure_true_left, Game.failProbability_eq, h2]
  exact tsub_eq_of_eq_add (by norm_num)

/-- Applying `GGM.advantage_le_doubleHybrid` at `n = 1, q = 1` together with
`not_constZeroGen_ggm_at_one` shows `GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1`
attains PRG advantage at least `1 / 2`. -/
private theorem test_constZeroGen_doubleHybrid_splice_ge :
    (2 : ℝ≥0)⁻¹ ≤ Game.advantage
      (ProbComp.eval (prgRealGame constZeroGen
        (GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1) 1))
      (ProbComp.eval (prgIdealGame (fun m => 2 * m)
        (GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1) 1)) := by
  have hq : (zeroQueryTester 1 []).IsQueryBounded 1 := by
    unfold zeroQueryTester
    exact (ProbOracleComp.IsQueryBounded.query ((), List.replicate 1 false)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have hdb := GGM.advantage_le_doubleHybrid constZeroGen zeroQueryTester 1 1 hq
  rw [not_constZeroGen_ggm_at_one] at hdb
  simpa using hdb

example (m : ℕ) (challenge : List Bool) :
    GGM.spliceDistinguisher constZeroGen zeroQueryTester 0 0 1 m challenge =
      spliceTest (BitString.sampleList (2 * m)) (constZeroGen <$> BitString.sampleList m)
        0 0 (GGM.sampleGame constZeroGen zeroQueryTester m 0) challenge :=
  rfl

example (aux : List Bool) :
    (prfMultiReduction xorMaskPRF 4 0
      (fun (_ : ℕ) (a : List Bool) => do
        let reply ← ProbOracleComp.query ((⟨0, by decide⟩ : Fin 4), a)
        pure (decide (reply = a))) 1 aux).IsQueryBounded 1 := by
  let adv : MultiKeyDistinguisher 4 := fun _ a => do
    let reply ← ProbOracleComp.query ((⟨0, by decide⟩ : Fin 4), a)
    pure (decide (reply = a))
  refine isQueryBounded_prfMultiReduction xorMaskPRF 4 0 1 1 adv aux ?_
  exact (ProbOracleComp.IsQueryBounded.query ((⟨0, by decide⟩ : Fin 4), aux)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private def constZeroPRF (_ query : List Bool) : List Bool :=
  List.replicate query.length false

private def zeroMultiQueryTester : MultiKeyDistinguisher 3 := fun n _ => do
  let reply ← ProbOracleComp.query (⟨0, by decide⟩, List.replicate n false)
  pure (decide (reply = List.replicate n false))

private theorem prfIdeal_zeroMultiQueryTester_true :
    Game.succProbability (ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1)) =
      (2 : ℝ≥0)⁻¹ := by
  let q0 : BitString 1 := BitString.ofList 1 [false]
  let zeroWord : BitString 1 := fun _ => false
  have heval : ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1) =
      (Probability.PMF.uniformOfFintype (BitString 1)).map (fun w => decide (w = zeroWord)) := by
    simp only [prfMultiIdealGame, zeroMultiQueryTester, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, randomFunctionOracle,
      List.length_replicate, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [show (fun x : Fin 3 → BitString 1 → BitString 1 =>
        _root_.PMF.pure (decide (List.ofFn (x ⟨0, by decide⟩
          (BitString.ofList 1 (List.replicate 1 false))) = List.replicate 1 false))) =
        _root_.PMF.pure ∘ (fun x : Fin 3 → BitString 1 → BitString 1 =>
          decide (List.ofFn (x ⟨0, by decide⟩ q0) = [false])) from rfl,
      _root_.PMF.bind_pure_comp]
    let e0 : Unit ↪ Fin 3 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩
    have h0 := Probability.PMF.uniformOfFintype_pi_map_comp_embedding
      (α := BitString 1 → BitString 1) e0
    have hproj : (Probability.PMF.uniformOfFintype (Fin 3 → BitString 1 → BitString 1)).map
        (fun x => x ⟨0, by decide⟩ q0) = Probability.PMF.uniformOfFintype (BitString 1) := by
      have h1 : (fun x : Fin 3 → BitString 1 → BitString 1 => x ⟨0, by decide⟩ q0) =
          ((fun w : BitString 1 → BitString 1 => w q0) ∘
            ⇑(Equiv.funUnique Unit (BitString 1 → BitString 1))) ∘
            (fun x (i : Unit) => x (e0 i)) := rfl
      rw [h1, ← _root_.PMF.map_comp, h0, ← _root_.PMF.map_comp,
        Probability.PMF.uniformOfFintype_map_equiv
          (Equiv.funUnique Unit (BitString 1 → BitString 1)),
        eval_singlePoint_eq_uniform q0]
    have hcomp : (fun x : Fin 3 → BitString 1 → BitString 1 =>
        decide (List.ofFn (x ⟨0, by decide⟩ q0) = [false])) =
        (fun w : BitString 1 => decide (List.ofFn w = [false])) ∘
          (fun x => x ⟨0, by decide⟩ q0) := rfl
    rw [hcomp, ← _root_.PMF.map_comp, hproj]
    congr 1 with w : 1
    simp only [decide_eq_decide, zeroWord]
    constructor
    · intro h; funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi]
      simpa using congrArg (fun l => l.getD 0 false) h
    · intro h; rw [h]; simp
  unfold Game.succProbability
  rw [heval, Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

/-- Non-vacuity check for multi-key PRF: `constZeroPRF` achieves distinguishing advantage
`1 / 2` with `1` query at `n = 1` across `t = 3` keys. -/
private theorem not_constZeroPRF_multiKey_at_one :
    Game.advantage (ProbComp.eval (prfMultiRealGame constZeroPRF 3 zeroMultiQueryTester 1))
      (ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1)) = (2 : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (prfMultiRealGame constZeroPRF 3 zeroMultiQueryTester 1) =
      _root_.PMF.pure true := by
    simp only [prfMultiRealGame, zeroMultiQueryTester, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, prfOracle,
      List.length_replicate, ↓reduceIte, constZeroPRF]
    ext b
    cases b <;> simp [_root_.PMF.tsum_coe]
  have hideal := prfIdeal_zeroMultiQueryTester_true
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]
  exact tsub_eq_of_eq_add (by norm_num)

end Cslib.Tests.ConcreteGGMMultiKeyPRF
