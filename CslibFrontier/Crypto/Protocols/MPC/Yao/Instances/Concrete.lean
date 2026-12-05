/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.Instances
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security and breaks for Yao's protocol instances

This module packages `CslibFrontier/Crypto/Protocols/MPC/Yao/Instances.lean` and
`CslibFrontier/Crypto/Protocols/MPC/Yao/Security.lean` into finite-parameter concrete security
theorems (`Cslib.Crypto.Game.IndistinguishableWithin`) and an explicit concrete counterexample
against degenerate constant-key garbling.

## Main definitions

* `Cslib.Crypto.YaoConcrete.constZeroCircuit`: valid `2`-input, `1`-gate constant-false
  conventional circuit used to separate degenerate constant-PRF point-and-permute garbling from
  its simulator.
* `Cslib.Crypto.YaoConcrete.rowCollisionEnv`: explicit deterministic distinguishing environment
  testing whether rows `0` and `1` of the evaluator's received garbled gate table coincide
  (admitted via `hw`).

## Main results

* `Cslib.Crypto.YaoConcrete.indistinguishableWithin_oneSidedYao_garbler`,
  `Cslib.Crypto.YaoConcrete.indistinguishableWithin_yao_garbler`: unconditional `0`-error
  concrete security against corrupted garblers (`I = {0}`) at `0 < n` over arbitrary `{Within}`.
* `Cslib.Crypto.YaoConcrete.indistinguishableWithin_oneSidedYao_pointPermute_of_prfLabel`,
  `Cslib.Crypto.YaoConcrete.indistinguishableWithin_yao_pointPermute_of_prfLabel`: concrete
  PRF-label-to-Yao step transfers for `PointPermute.scheme family` with loss `dyadicSize (P n)`
  when `8 * P n ≤ 2 ^ n`.
* `Cslib.Crypto.YaoConcrete.indistinguishableWithin_oneSidedYao_halfGates_of_ccr`,
  `Cslib.Crypto.YaoConcrete.indistinguishableWithin_yao_halfGates_of_ccr`: concrete CCR-to-Yao
  step transfers for `HalfGates.scheme hash` when `2 * q ≤ 2 ^ n`.
* `Cslib.Crypto.YaoConcrete.not_indistinguishableWithin_oneSidedYao_of_env`,
  `Cslib.Crypto.YaoConcrete.not_indistinguishableWithin_oneSidedYao_constZeroPRF`:
  arbitrary-`Within` concrete refutations and an explicit break of
  `PointPermute.scheme (fun _ _ => [])`.
-/

public section

namespace Cslib.Crypto.YaoConcrete

open Cslib.Crypto Garbling Protocols.MPC Protocols.MPC.Yao Probability
open scoped NNReal ENNReal

section GarblerZeroError

/-- Unconditional `0`-error concrete security of `Yao.oneSidedFamily G` against a corrupted
garbler (`I = {0}`) at every `n ≥ 1` over arbitrary `{Within}` whenever `G` is correct and
uses `projectiveEncode`. -/
theorem indistinguishableWithin_oneSidedYao_garbler {Fn : Type} {G : Scheme Fn}
    {Resource : Type*}
    {Within : ℕ → Resource → Environment (oneSidedFamily G) {0} → Prop}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (samp : ℕ → ProbComp (Yao.Params G)) :
    Game.IndistinguishableWithin
      (fun Z n => (oneSidedFamily G).realGame (fun k => ProbComp.eval (samp k)) {0} Z n)
      (fun Z n => (oneSidedFamily G).idealGame (fun k => ProbComp.eval (samp k)) {0}
        (oneSidedGarblerSim G) Z n)
      (fun n r Z => 0 < n ∧ Within n r Z) (fun _ _ => 0) := by
  rintro n r Z ⟨hn, _⟩
  have heq : (oneSidedFamily G).realGame (fun k => ProbComp.eval (samp k)) {0} Z n =
      (oneSidedFamily G).idealGame (fun k => ProbComp.eval (samp k)) {0}
        (oneSidedGarblerSim G) Z n := by
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
      idealJoint_oneSidedGarblerSim hproj hcorrect hn]
  dsimp only
  rw [heq, Game.advantage_self]

/-- Unconditional `0`-error concrete security of `Yao.family G` against a corrupted garbler
(`I = {0}`) at every `n ≥ 1` over arbitrary `{Within}` whenever `G` is correct and uses
`projectiveEncode`. -/
theorem indistinguishableWithin_yao_garbler {Fn : Type} {G : Scheme Fn}
    {Resource : Type*}
    {Within : ℕ → Resource → Environment (Yao.family G) {0} → Prop}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (samp : ℕ → ProbComp (Yao.Params G)) :
    Game.IndistinguishableWithin
      (fun Z n => (Yao.family G).realGame (fun k => ProbComp.eval (samp k)) {0} Z n)
      (fun Z n => (Yao.family G).idealGame (fun k => ProbComp.eval (samp k)) {0}
        (garblerSim G) Z n)
      (fun n r Z => 0 < n ∧ Within n r Z) (fun _ _ => 0) := by
  rintro n r Z ⟨hn, _⟩
  have heq : (Yao.family G).realGame (fun k => ProbComp.eval (samp k)) {0} Z n =
      (Yao.family G).idealGame (fun k => ProbComp.eval (samp k)) {0} (garblerSim G) Z n := by
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
      idealJoint_garblerSim hproj hcorrect hn]
  dsimp only
  rw [heq, Game.advantage_self]

end GarblerZeroError

section EvaluatorConcreteTransfers

/-- Step helper (Rule-2 reduction lift, #4088/#11047) for
`oneSidedFamily (PointPermute.scheme family)` against a corrupted evaluator (`I = {1}`): transfers
a concrete PRF-label advantage bound `ε` on `PointPermute.prvSimReduction` (via resource map
`mapRes`, leaving explicit reduction-efficiency certification to finite-control PRs under #11047) to
a `dyadicSize (P n) * ε n (mapRes n r)` bound when every query chosen by
`oneSidedEvaluatorToPrvSim samp Z` has at most `P n` wires and `8 * P n ≤ 2 ^ n`. -/
theorem indistinguishableWithin_oneSidedYao_pointPermute_of_prfLabel
    {family : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme family))} {P : ℕ → ℕ}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → WordOracleComp Unit Bool) → Prop}
    {WithinTgt : ℕ → TgtRes → Environment (oneSidedFamily (PointPermute.scheme family)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hprf : ∀ n r A, WithinSrc n r A →
      PRF.advantage (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (PointPermute.prvSimReduction family (oneSidedEvaluatorToPrvSim samp Z) P))
    (hP : ∀ n Z query state,
      (query, state) ∈ (ProbComp.eval ((oneSidedEvaluatorToPrvSim samp Z n).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ P n)
    (hpow : ∀ n, 8 * P n ≤ 2 ^ n) :
    Game.IndistinguishableWithin
      (fun Z n => (oneSidedFamily (PointPermute.scheme family)).realGame
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (oneSidedFamily (PointPermute.scheme family)).idealGame
        (fun k => ProbComp.eval (samp k)) {1}
        (oneSidedEvaluatorSim _ phiTopo (PointPermute.simWord family)) Z n)
      (fun n r Z => 0 < n ∧ WithinTgt n r Z)
      (fun n r => dyadicSize (P n) * ε n (mapRes n r)) := by
  rintro n r Z ⟨hn, hw⟩
  rw [Yao.advantage_oneSidedEvaluator_eq rfl (PointPermute.scheme_isValid family).correct hn,
    PointPermute.prvSimAdvantage_simWord_eq family _ P n (hP n Z) (hpow n)]
  exact mul_le_mul_of_nonneg_left (hprf n (mapRes n r) _ (hred n r Z hw)) zero_le

/-- Step helper (Rule-2 reduction lift, #4088/#11047) for two-output
`Yao.family (PointPermute.scheme family)` against a corrupted evaluator (`I = {1}`): transfers a
concrete PRF-label advantage bound `ε` on `PointPermute.prvSimReduction` (via resource map
`mapRes`, leaving explicit reduction-efficiency certification to finite-control PRs under #11047).
-/
theorem indistinguishableWithin_yao_pointPermute_of_prfLabel
    {family : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme family))} {P : ℕ → ℕ}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → WordOracleComp Unit Bool) → Prop}
    {WithinTgt : ℕ → TgtRes → Environment (Yao.family (PointPermute.scheme family)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hprf : ∀ n r A, WithinSrc n r A →
      PRF.advantage (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (PointPermute.prvSimReduction family (evaluatorToPrvSim samp Z) P))
    (hP : ∀ n Z query state,
      (query, state) ∈ (ProbComp.eval ((evaluatorToPrvSim samp Z n).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ P n)
    (hpow : ∀ n, 8 * P n ≤ 2 ^ n) :
    Game.IndistinguishableWithin
      (fun Z n => (Yao.family (PointPermute.scheme family)).realGame
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (Yao.family (PointPermute.scheme family)).idealGame
        (fun k => ProbComp.eval (samp k)) {1}
        (evaluatorSim _ phiTopo (PointPermute.simWord family)) Z n)
      (fun n r Z => 0 < n ∧ WithinTgt n r Z)
      (fun n r => dyadicSize (P n) * ε n (mapRes n r)) := by
  rintro n r Z ⟨hn, hw⟩
  rw [Yao.advantage_evaluator_eq rfl (PointPermute.scheme_isValid family).correct hn,
    PointPermute.prvSimAdvantage_simWord_eq family _ P n (hP n Z) (hpow n)]
  exact mul_le_mul_of_nonneg_left (hprf n (mapRes n r) _ (hred n r Z hw)) zero_le

/-- Step helper (Rule-2 reduction lift, #4088/#11047) for `oneSidedFamily (HalfGates.scheme hash)`
against a corrupted evaluator (`I = {1}`): transfers a concrete CCR advantage bound `ε` on
`HalfGates.prvSimReduction` (loss `1`, leaving explicit reduction-efficiency certification to
finite-control PRs under #11047) whenever every chosen circuit satisfies `2 * q ≤ 2 ^ n`. -/
theorem indistinguishableWithin_oneSidedYao_halfGates_of_ccr
    {hash : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (HalfGates.scheme hash))}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → WordOracleComp Unit Bool) → Prop}
    {WithinTgt : ℕ → TgtRes → Environment (oneSidedFamily (HalfGates.scheme hash)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hccr : ∀ n r A, WithinSrc n r A →
      (∀ k, CCR.IsTweakUnique ((CCR.codec k).adapt (A k []))) →
      CCR.advantage (CCR.atLevel hash n) CCR.offset CCR.offset
        ((CCR.codec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (HalfGates.prvSimReduction hash (oneSidedEvaluatorToPrvSim samp Z)))
    (hq : ∀ n Z query state,
      (query, state) ∈ (ProbComp.eval ((oneSidedEvaluatorToPrvSim samp Z n).choose ())).support →
        query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ n) :
    Game.IndistinguishableWithin
      (fun Z n => (oneSidedFamily (HalfGates.scheme hash)).realGame
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (oneSidedFamily (HalfGates.scheme hash)).idealGame
        (fun k => ProbComp.eval (samp k)) {1}
        (oneSidedEvaluatorSim (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
          (HalfGates.simWord hash)) Z n)
      (fun n r Z => 0 < n ∧ WithinTgt n r Z)
      (fun n r => ε n (mapRes n r)) := by
  rintro n r Z ⟨hn, hw⟩
  rw [Yao.advantage_oneSidedEvaluator_eq rfl (HalfGates.scheme_correct hash) hn,
    HalfGates.prvSimAdvantage_simWord_eq hash _ n (hq n Z)]
  exact hccr n (mapRes n r) _ (hred n r Z hw)
    (HalfGates.isTweakUnique_prvSimReduction hash (oneSidedEvaluatorToPrvSim samp Z))

/-- Step helper (Rule-2 reduction lift, #4088/#11047) for two-output
`Yao.family (HalfGates.scheme hash)` against a corrupted evaluator (`I = {1}`): transfers a
concrete CCR advantage bound `ε` on `HalfGates.prvSimReduction` (loss `1`, leaving explicit
reduction-efficiency certification to finite-control PRs under #11047). -/
theorem indistinguishableWithin_yao_halfGates_of_ccr
    {hash : List Bool → List Bool → List Bool}
    {samp : ℕ → ProbComp (Yao.Params (HalfGates.scheme hash))}
    {SrcRes TgtRes : Type*}
    {WithinSrc : ℕ → SrcRes → (ℕ → List Bool → WordOracleComp Unit Bool) → Prop}
    {WithinTgt : ℕ → TgtRes → Environment (Yao.family (HalfGates.scheme hash)) {1} → Prop}
    {ε : ℕ → SrcRes → ℝ≥0}
    (hccr : ∀ n r A, WithinSrc n r A →
      (∀ k, CCR.IsTweakUnique ((CCR.codec k).adapt (A k []))) →
      CCR.advantage (CCR.atLevel hash n) CCR.offset CCR.offset
        ((CCR.codec n).adapt (A n [])) ≤ ε n r)
    (mapRes : ℕ → TgtRes → SrcRes)
    (hred : ∀ n r Z, WithinTgt n r Z →
      WithinSrc n (mapRes n r)
        (HalfGates.prvSimReduction hash (evaluatorToPrvSim samp Z)))
    (hq : ∀ n Z query state,
      (query, state) ∈ (ProbComp.eval ((evaluatorToPrvSim samp Z n).choose ())).support →
        query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ n) :
    Game.IndistinguishableWithin
      (fun Z n => (Yao.family (HalfGates.scheme hash)).realGame
        (fun k => ProbComp.eval (samp k)) {1} Z n)
      (fun Z n => (Yao.family (HalfGates.scheme hash)).idealGame
        (fun k => ProbComp.eval (samp k)) {1}
        (evaluatorSim (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
          (HalfGates.simWord hash)) Z n)
      (fun n r Z => 0 < n ∧ WithinTgt n r Z)
      (fun n r => ε n (mapRes n r)) := by
  rintro n r Z ⟨hn, hw⟩
  rw [Yao.advantage_evaluator_eq rfl (HalfGates.scheme_correct hash) hn,
    HalfGates.prvSimAdvantage_simWord_eq hash _ n (hq n Z)]
  exact hccr n (mapRes n r) _ (hred n r Z hw)
    (HalfGates.isTweakUnique_prvSimReduction hash (evaluatorToPrvSim samp Z))

end EvaluatorConcreteTransfers

section SharpnessAndBreaks

/-- General concrete refutation helper for `Yao.oneSidedFamily G` over arbitrary `{Within}` from
any explicit environment `Z` whose advantage exceeds `ε n r`. -/
theorem not_indistinguishableWithin_oneSidedYao_of_env {Fn : Type} {G : Scheme Fn}
    {I : Finset (Fin 2)} {setup : ℕ → PMF (Yao.Params G)} {S : SimulatorFamily (oneSidedFamily G) I}
    {Resource : Type*} {Within : ℕ → Resource → Environment (oneSidedFamily G) I → Prop}
    {ε : ℕ → Resource → ℝ≥0} {Z : Environment (oneSidedFamily G) I} {n : ℕ} {r : Resource}
    (hw : Within n r Z)
    (hlt : ε n r < Game.advantage ((oneSidedFamily G).realGame setup I Z n)
      ((oneSidedFamily G).idealGame setup I S Z n)) :
    ¬ Game.IndistinguishableWithin
        (fun Z' k => (oneSidedFamily G).realGame setup I Z' k)
        (fun Z' k => (oneSidedFamily G).idealGame setup I S Z' k) Within ε := by
  intro hind
  exact not_lt_of_ge (hind n r Z hw) hlt

/-- Valid `2`-input, `1`-output, `1`-gate constant-false conventional circuit. -/
@[expose] def constZeroCircuit : ValidCircuit where
  val :=
    { n := 2
      m := 1
      q := 1
      A := fun _ => 1
      B := fun _ => 2
      G := fun _ _ _ => false }
  property := by decide

/-- Constant public parameters for `constZeroCircuit` (`garblerLen = 1`). -/
@[expose] def constZeroParams (family : List Bool → List Bool → List Bool) :
    Yao.Params (PointPermute.scheme family) where
  fn := constZeroCircuit
  garblerLen := 1
  garblerLen_le := by change 1 ≤ constZeroCircuit.val.n; decide

/-- Extract rows `0` and `1` of gate `0` from the evaluator's garbled circuit `fn` at parameter
`k`, and test equality `row 0 == row 1`. -/
@[expose] def gateZeroRowsEqual (k : ℕ) (fn : List Bool) : Bool :=
  let body := (PointPermute.fnDecoder.decode fn).snd.drop (2 * PointPermute.wireWidth 2 1)
  decide (BitString.listRow (k + 2) 0 body = BitString.listRow (k + 2) 1 body)

/-- All-false input tuple for `oneSidedFamily (PointPermute.scheme family)`. -/
@[expose] def allFalseInput {family : List Bool → List Bool → List Bool}
    (c : Yao.Params (PointPermute.scheme family)) : (i : Fin 2) → Input c i
  | ⟨0, _⟩ => fun _ => false
  | ⟨1, _⟩ => fun _ => false

/-- Explicit deterministic distinguishing environment (admitted via `hw`) separating
`PointPermute.scheme (fun _ _ => [])` from any simulator whose row `0` and row `1` do not always
collide, by checking `gateZeroRowsEqual`. -/
@[expose] def rowCollisionEnv (family : List Bool → List Bool → List Bool) :
    Environment (oneSidedFamily (PointPermute.scheme family)) {1} where
  choose _ c := pure ⟨allFalseInput c, []⟩
  guess k _ _ views :=
    pure (gateZeroRowsEqual k ((views.fst ⟨1, Finset.mem_singleton_self 1⟩).received.fst rfl).fn)

@[simp]
private theorem labelWord_constNil (k : ℕ) (key t : List Bool) :
    PointPermute.labelWord (fun _ _ => []) k key t = List.replicate (k + 2) false := by
  simp only [PointPermute.labelWord, List.nil_append, List.take_replicate,
    min_self, List.getD_nil, ← List.replicate_succ']

private theorem zipWith_xor_replicate_false (w : List Bool) (m : ℕ) (hw : w.length = m) :
    List.zipWith xor w (List.replicate m false) = w := by
  subst hw
  induction w with
  | nil => rfl
  | cons a t ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Bool.xor_false, ih]

private theorem rowWord_constZeroCircuit_constNil (k : ℕ) (coins : List Bool)
    (g : Fin constZeroCircuit.val.q) (i : ℕ) :
    PointPermute.rowWord (fun _ _ => []) k constZeroCircuit.val coins g i =
      PointPermute.labelOf k 3 coins 2 (PointPermute.permOf coins 2) := by
  have hg : g = ⟨0, by change 0 < 1; decide⟩ := Fin.ext (by
    have hlt : g.val < 1 := g.isLt
    change g.val = 0
    omega)
  subst hg
  simp only [PointPermute.rowWord, constZeroCircuit, add_zero, Bool.false_xor]
  rw [labelWord_constNil, labelWord_constNil]
  have hrep : List.zipWith xor (List.replicate (k + 2) false) (List.replicate (k + 2) false) =
      List.replicate (k + 2) false := by
    rw [zipWith_xor_replicate_false _ (k + 2) (List.length_replicate)]
  have hlen : (PointPermute.labelOf k 3 coins 2 (PointPermute.permOf coins 2)).length = k + 2 := by
    simp only [PointPermute.labelOf, PointPermute.keyOf, List.length_append,
      BitString.length_listRow, List.length_singleton]
  rw [hrep, zipWith_xor_replicate_false _ (k + 2) hlen]

private theorem gateZeroRowsEqual_real (k : ℕ) (coins : List Bool) :
    gateZeroRowsEqual k
        ((PointPermute.scheme (fun _ _ => [])).gb k constZeroCircuit coins).fn =
      true := by
  dsimp only [PointPermute.scheme, PointPermute.fnWord, gateZeroRowsEqual]
  rw [decide_eq_true_eq, PointPermute.fnDecoder.decode_enc]
  set r := PointPermute.labelOf k 3 coins 2 (PointPermute.permOf coins 2)
  have hrow0 : ∀ (g : Fin constZeroCircuit.val.q) (i : ℕ),
      PointPermute.rowWord (fun _ _ => []) k constZeroCircuit.val coins g i = r :=
    fun g i => rowWord_constZeroCircuit_constNil k coins g i
  dsimp only [constZeroCircuit] at hrow0 ⊢
  have hlen1 : (BitString.lowBits (PointPermute.wireWidth 2 1) 1).length =
      PointPermute.wireWidth 2 1 := BitString.length_lowBits _ _
  have hlen2 : (BitString.lowBits (PointPermute.wireWidth 2 1) 2).length =
      PointPermute.wireWidth 2 1 := BitString.length_lowBits _ _
  have hlen12 : (BitString.lowBits (PointPermute.wireWidth 2 1) 1 ++
      BitString.lowBits (PointPermute.wireWidth 2 1) 2).length =
      2 * PointPermute.wireWidth 2 1 := by
    rw [List.length_append, hlen1, hlen2]; ring
  have hrlen : r.length = k + 2 := by
    simp only [r, PointPermute.labelOf, PointPermute.keyOf, List.length_append,
      BitString.length_listRow, List.length_singleton]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, hrow0, List.append_assoc]
  rw [← List.append_assoc (BitString.lowBits (PointPermute.wireWidth 2 1) 1),
    List.drop_left' hlen12]
  simp only [BitString.listRow, Nat.zero_mul, Nat.one_mul, List.drop_zero,
    List.drop_left' hrlen, List.append_assoc, List.take_left' hrlen]

private theorem eval_prvSimExperiment_constZero_true (k : ℕ) (S : PrvSimulator ValidTopo)
    {samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme (fun _ _ => [])))}
    (hsamp : ∀ m, ProbComp.eval (samp m) = PMF.pure (constZeroParams (fun _ _ => []))) :
    ProbComp.eval (prvSimExperiment (PointPermute.scheme (fun _ _ => [])) phiTopo k S
      (oneSidedEvaluatorToPrvSim samp (rowCollisionEnv (fun _ _ => [])) k) true) =
      PMF.pure true := by
  simp only [prvSimExperiment, oneSidedEvaluatorToPrvSim, rowCollisionEnv, allFalseInput,
    constZeroParams, ProbComp.eval_bind, hsamp k, PMF.pure_bind, ProbComp.eval_pure]
  simp only [length_circuitInput, ↓reduceIte, Scheme.prvView, Scheme.eval_garble,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_bind,
    PMF.pure_bind, oneSidedViewOfPrvView, oneSidedEvaluatorView, singletonView, Option.getD_some]
  simp only [gateZeroRowsEqual_real, PMF.bind_const]

/-- Real-game success probability of `rowCollisionEnv` against constant-empty PRF
`PointPermute.scheme (fun _ _ => [])` at every `k ≥ 1` is `1`. -/
theorem succProbability_realGame_rowCollisionEnv_eq_one (k : ℕ) (hk : 0 < k) :
    Game.succProbability
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).realGame
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (rowCollisionEnv (fun _ _ => [])) k) = 1 := by
  let samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme (fun _ _ => []))) :=
    fun _ => pure (constZeroParams (fun _ _ => []))
  have hsamp : (fun m => ProbComp.eval (samp m)) =
      fun _ => PMF.pure (constZeroParams (fun _ _ => [])) :=
    funext fun _ => ProbComp.eval_pure _
  rw [← hsamp, Yao.realGame_oneSidedEvaluator_eq rfl
      (PointPermute.scheme_isValid (fun _ _ => [])).correct hk samp _ phiTopo
      (PointPermute.simWord (fun _ _ => [])),
    eval_prvSimExperiment_constZero_true k _ fun _ => ProbComp.eval_pure _,
    Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

private theorem simLabel_constZero_eq_ofList (k : ℕ) (coins : List Bool) (v : ℕ) :
    PointPermute.simLabel k coins v =
      List.ofFn (BitString.ofList (k + 2) (BitString.listRow (k + 2) v coins)) :=
  (BitString.ofFn_ofList (PointPermute.length_simLabel k coins v)).symm

private abbrev constZeroTopo : Topo :=
  { n := 2, m := 1, q := 1, A := fun _ => 1, B := fun _ => 2 }

private theorem simRow_constNil_eq_imp (k : ℕ) (coins : List Bool)
    (heq : PointPermute.simRow (fun _ _ => []) k constZeroTopo coins 0 0 =
      PointPermute.simRow (fun _ _ => []) k constZeroTopo coins 0 1) :
    PointPermute.simLabel k coins 2 = PointPermute.simLabel k coins 4 ∨
      PointPermute.simLabel k coins 3 = PointPermute.simLabel k coins 2 ∨
      PointPermute.simLabel k coins 3 = PointPermute.simLabel k coins 4 := by
  dsimp only [PointPermute.simRow, constZeroTopo] at heq
  simp only [Fin.val_zero, add_zero, mul_zero, labelWord_constNil,
    zipWith_xor_replicate_false _ (k + 2) List.length_replicate,
    zipWith_xor_replicate_false _ (k + 2) (PointPermute.length_simLabel k coins _)] at heq
  cases hA : (PointPermute.simLabel k coins 0).getD (k + 1) false <;>
    cases hB : (PointPermute.simLabel k coins 1).getD (k + 1) false
  · simp only [hA, hB, Bool.false_eq_true, ↓reduceIte, zero_add] at heq; exact Or.inl heq
  · simp only [hA, hB, Bool.false_eq_true, ↓reduceIte, zero_add] at heq; exact Or.inr (Or.inl heq)
  · simp only [hA, hB, Bool.false_eq_true, ↓reduceIte, add_zero] at heq; exact Or.inr (Or.inr heq)
  · simp only [hA, hB, ↓reduceIte] at heq; exact Or.inr (Or.inr heq)

private theorem gateZeroRowsEqual_simViewWord_imp (k : ℕ) (y : List Bool) (coins : List Bool)
    (heq : gateZeroRowsEqual k
      (PointPermute.simViewWord (fun _ _ => []) k y constZeroCircuit.val.topo coins).fn = true) :
    BitString.ofList (k + 2) (BitString.listRow (k + 2) 2 coins) =
        BitString.ofList (k + 2) (BitString.listRow (k + 2) 4 coins) ∨
      BitString.ofList (k + 2) (BitString.listRow (k + 2) 3 coins) =
        BitString.ofList (k + 2) (BitString.listRow (k + 2) 2 coins) ∨
      BitString.ofList (k + 2) (BitString.listRow (k + 2) 3 coins) =
        BitString.ofList (k + 2) (BitString.listRow (k + 2) 4 coins) := by
  have htopo : constZeroCircuit.val.topo = constZeroTopo := rfl
  rw [htopo] at heq
  have hrow : PointPermute.simRow (fun _ _ => []) k constZeroTopo coins 0 0 =
      PointPermute.simRow (fun _ _ => []) k constZeroTopo coins 0 1 := by
    dsimp only [gateZeroRowsEqual, PointPermute.simViewWord] at heq
    rw [decide_eq_true_eq, PointPermute.fnDecoder.decode_enc] at heq
    have hlen1 : (BitString.lowBits (PointPermute.wireWidth 2 1) 1).length =
        PointPermute.wireWidth 2 1 := BitString.length_lowBits _ _
    have hlen2 : (BitString.lowBits (PointPermute.wireWidth 2 1) 2).length =
        PointPermute.wireWidth 2 1 := BitString.length_lowBits _ _
    have hlen12 : (BitString.lowBits (PointPermute.wireWidth 2 1) 1 ++
        BitString.lowBits (PointPermute.wireWidth 2 1) 2).length =
        2 * PointPermute.wireWidth 2 1 := by
      rw [List.length_append, hlen1, hlen2]
      ring
    have hrl : ∀ (g : Fin constZeroTopo.q) (i : ℕ),
        (PointPermute.simRow (fun _ _ => []) k constZeroTopo coins g i).length =
          k + 2 := by
      intro g i
      have hg : g = 0 := Fin.ext (Nat.lt_one_iff.mp g.isLt)
      subst hg
      dsimp only [PointPermute.simRow, constZeroTopo, Fin.val_zero, add_zero, mul_zero]
      rw [labelWord_constNil, labelWord_constNil, zipWith_xor_replicate_false _ (k + 2)
        (List.length_replicate), zipWith_xor_replicate_false _ (k + 2)
        (PointPermute.length_simLabel k coins 2)]
      split_ifs <;> exact PointPermute.length_simLabel k coins _
    dsimp only [constZeroTopo] at heq hrl
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc, Fin.isValue, Fin.val_zero, Fin.val_succ] at heq
    rw [← List.append_assoc (BitString.lowBits (PointPermute.wireWidth 2 1) 1),
      List.drop_left' hlen12] at heq
    simpa only [BitString.listRow, Nat.zero_mul, Nat.one_mul, List.drop_zero,
      List.drop_left' (hrl 0 0), List.append_assoc,
      List.take_left' (hrl 0 0), List.take_left' (hrl 0 1)] using heq
  have himp := simRow_constNil_eq_imp k coins hrow
  have hinj := List.ofFn_injective (α := Bool) (n := k + 2)
  rcases himp with h | h | h
  · left
    exact hinj (by
      rw [← simLabel_constZero_eq_ofList, ← simLabel_constZero_eq_ofList]
      exact h)
  · right
    left
    exact hinj (by
      rw [← simLabel_constZero_eq_ofList, ← simLabel_constZero_eq_ofList]
      exact h)
  · right
    right
    exact hinj (by
      rw [← simLabel_constZero_eq_ofList, ← simLabel_constZero_eq_ofList]
      exact h)

private theorem toOuterMeasure_uniformOfFintype_coord_eq {I α : Type} [Fintype I] [DecidableEq I]
    [Fintype α] [Nonempty α] {i₁ i₂ : I} (hne : i₁ ≠ i₂) :
    (PMF.uniformOfFintype (I → α)).toOuterMeasure {f | f i₁ = f i₂} =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have heqv : {f : I → α // f i₁ = f i₂} ≃ ({j : I // j ≠ i₂} → α) :=
    { toFun := fun f j => f.val j.val
      invFun := fun g =>
        ⟨fun j => if h : j = i₂ then g ⟨i₁, hne⟩ else g ⟨j, h⟩, by
          simp only [hne, ↓reduceDIte]⟩
      left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun j => by
        by_cases hj : j = i₂
        · subst hj; simp only [↓reduceDIte, hf]
        · simp only [hj, ↓reduceDIte])
      right_inv := fun g => funext fun ⟨j, hj⟩ => by simp only [hj, ↓reduceDIte] }
  have hcard : ({x : I → α | x ∈ {f : I → α | f i₁ = f i₂}} : Finset (I → α)).card =
      Fintype.card ({j : I // j ≠ i₂} → α) := by
    simp only [Set.mem_ofPred_eq]
    rw [← Fintype.card_subtype, Fintype.card_congr heqv]
  have hi2 : Fintype.card {j : I // j ≠ i₂} + 1 = Fintype.card I := by
    have hcompl : Fintype.card {j : I // j ≠ i₂} =
        Fintype.card I - Fintype.card {j : I // j = i₂} :=
      Fintype.card_subtype_compl (fun j : I => j = i₂)
    have huniq : Fintype.card {j : I // j = i₂} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i₂⟩
    omega
  rw [hcard, Fintype.card_fun, Fintype.card_fun, ← hi2, pow_succ, Nat.cast_mul, Nat.cast_pow,
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
      (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
    ← mul_assoc, ENNReal.mul_inv_cancel
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    one_mul]

private theorem eval_simWord_eq_uniformList (family : List Bool → List Bool → List Bool)
    (k : ℕ) (f : ValidCircuit) (y : List Bool) :
    ProbComp.eval (PointPermute.simWord family k y (phiTopo.phi f)) =
      (BitString.uniformList (PointPermute.simCoinLen k f.val.n f.val.q)).map
        (fun coins => PointPermute.simViewWord family k y f.val.topo coins) := by
  rw [PointPermute.eval_simWord]
  have hview : PointPermute.simViewWord family k y f.val.topo =
      (fun p : (Cslib.Circuits.Wire f.val.n (ConventionalCircuit.toCircuit f).size →
            BitString (k + 1) × Bool) ×
          (Row (ConventionalCircuit.toCircuit f).topology → BitString (k + 1) × Bool) =>
        PointPermute.viewWord k _ (simulateWith _ _ _ _ p.fst p.snd)) ∘
        fun coins => (PointPermute.simWireLabels k coins,
          PointPermute.simFillerRows k _ coins) :=
    funext fun coins => PointPermute.simViewWord_eq family k f y coins
  have hcoins : PointPermute.simCoinLen k f.val.n f.val.q =
      PointPermute.simCoinLen k f.val.n (ConventionalCircuit.toCircuit f).size := by
    rw [ConventionalCircuit.size_toCircuit]
  rw [hview, ← PMF.map_comp, hcoins,
    PointPermute.uniformList_map_simCoins k _ (ConventionalCircuit.arity_topology_toCircuit f)]
  simp only [simulate, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
    ← Probability.PMF.uniformOfFintype_prod]

private theorem toOuterMeasure_simViewWord_gateZeroRowsEqual_le (k : ℕ) (y : List Bool) :
    ((BitString.uniformList (PointPermute.simCoinLen k constZeroCircuit.val.n
          constZeroCircuit.val.q)).bind fun coins =>
        ProbComp.eval (pure (gateZeroRowsEqual k (PointPermute.simViewWord (fun _ _ => []) k y
          (phiTopo.phi constZeroCircuit).val coins).fn) : ProbComp Bool)).toOuterMeasure
            {true} ≤
      ↑(3 * (2 ^ (k + 2) : ℝ≥0)⁻¹) := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hcoinLen : PointPermute.simCoinLen k constZeroCircuit.val.n constZeroCircuit.val.q =
      7 * (k + 2) := by
    simp only [PointPermute.simCoinLen, constZeroCircuit]
  rw [hcoinLen]
  let E : Set (Fin 7 → BitString (k + 2)) :=
    {f | f ⟨2, by decide⟩ = f ⟨4, by decide⟩} ∪
      ({f | f ⟨3, by decide⟩ = f ⟨2, by decide⟩} ∪ {f | f ⟨3, by decide⟩ = f ⟨4, by decide⟩})
  let toFun (coins : List Bool) : Fin 7 → BitString (k + 2) :=
    fun v => BitString.ofList (k + 2) (BitString.listRow (k + 2) v coins)
  have hpt : ∀ coins : List Bool,
      (ProbComp.eval (pure (gateZeroRowsEqual k (PointPermute.simViewWord (fun _ _ => []) k y
        (phiTopo.phi constZeroCircuit).val coins).fn) : ProbComp Bool)).toOuterMeasure {true} ≤
        E.indicator 1 (toFun coins) := by
    intro coins
    rw [ProbComp.eval_pure]
    by_cases hgt : gateZeroRowsEqual k (PointPermute.simViewWord (fun _ _ => []) k y
        constZeroCircuit.val.topo coins).fn = true
    · have hmem : toFun coins ∈ E := by
        simpa only [E, toFun, Set.mem_union, Set.mem_ofPred_eq, or_assoc] using
          gateZeroRowsEqual_simViewWord_imp k y coins hgt
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, phiTopo, hgt, ↓reduceIte,
        Set.indicator_of_mem hmem, Pi.one_apply, le_refl]
    · simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, phiTopo, hgt,
        Bool.false_eq_true, ↓reduceIte, zero_le]
  refine (tsum_le_tsum fun coins => mul_le_mul_of_nonneg_left (hpt coins) zero_le).trans ?_
  have hsum : (∑' coins, (BitString.uniformList (7 * (k + 2))) coins *
      E.indicator 1 (toFun coins)) =
      ∑' coins, (toFun ⁻¹' E).indicator
        (BitString.uniformList (7 * (k + 2))) coins :=
    tsum_congr fun coins => by
      by_cases h : toFun coins ∈ E <;>
        simp only [Set.mem_preimage, h, Set.indicator_of_mem, Set.indicator_of_notMem,
          not_false_eq_true, Pi.one_apply, mul_one, mul_zero]
  rw [hsum, ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_map_apply]
  have hmap : (BitString.uniformList (7 * (k + 2))).map toFun =
      PMF.uniformOfFintype (Fin 7 → BitString (k + 2)) := by
    simpa only [toFun, Equiv.refl_apply] using
      BitString.uniformList_map_listRow_equiv (Equiv.refl (Fin 7)) (k + 2)
  rw [hmap]
  have hle3 : (PMF.uniformOfFintype (Fin 7 → BitString (k + 2))).toOuterMeasure E ≤
      3 * (Fintype.card (BitString (k + 2)) : ℝ≥0∞)⁻¹ := by
    have h24 := (toOuterMeasure_uniformOfFintype_coord_eq (I := Fin 7) (α := BitString (k + 2))
      (by decide : (⟨2, by decide⟩ : Fin 7) ≠ ⟨4, by decide⟩)).le
    have h32 := (toOuterMeasure_uniformOfFintype_coord_eq (I := Fin 7) (α := BitString (k + 2))
      (by decide : (⟨3, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩)).le
    have h34 := (toOuterMeasure_uniformOfFintype_coord_eq (I := Fin 7) (α := BitString (k + 2))
      (by decide : (⟨3, by decide⟩ : Fin 7) ≠ ⟨4, by decide⟩)).le
    exact (MeasureTheory.measure_union_le _ _).trans
      ((add_le_add h24 ((MeasureTheory.measure_union_le _ _).trans (add_le_add h32 h34))).trans_eq
        (by ring))
  refine hle3.trans ?_
  have hcard : Fintype.card (BitString (k + 2)) = 2 ^ (k + 2) := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  simp only [ENNReal.coe_mul, ENNReal.coe_ofNat,
    ENNReal.coe_inv (pow_ne_zero (k + 2) two_ne_zero), ENNReal.coe_pow, Nat.cast_pow,
    Nat.cast_ofNat, le_refl]

/-- Simulated-game success probability of `rowCollisionEnv` against `PointPermute.simWord` is at
most `3 * (2 ^ (k + 2))⁻¹` for every `k`. -/
theorem succProbability_idealGame_rowCollisionEnv_le (k : ℕ) :
    Game.succProbability
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).idealGame
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (oneSidedEvaluatorSim _ phiTopo (PointPermute.simWord (fun _ _ => [])))
        (rowCollisionEnv (fun _ _ => [])) k) ≤ 3 * (2 ^ (k + 2) : ℝ≥0)⁻¹ := by
  let samp : ℕ → ProbComp (Yao.Params (PointPermute.scheme (fun _ _ => []))) :=
    fun _ => pure (constZeroParams (fun _ _ => []))
  have hsamp : (fun m => ProbComp.eval (samp m)) =
      fun _ => PMF.pure (constZeroParams (fun _ _ => [])) :=
    funext fun _ => ProbComp.eval_pure _
  rw [← hsamp, Yao.idealGame_oneSidedEvaluator_eq samp _ phiTopo
    (PointPermute.simWord (fun _ _ => [])) k]
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
    ← PMF.toOuterMeasure_apply_singleton]
  simp only [prvSimExperiment, oneSidedEvaluatorToPrvSim, rowCollisionEnv, allFalseInput,
    constZeroParams, ProbComp.eval_bind, congr_fun hsamp k, PMF.pure_bind, ProbComp.eval_pure,
    length_circuitInput, ↓reduceIte, Bool.false_eq_true,
    oneSidedViewOfPrvView, oneSidedEvaluatorView, singletonView]
  rw [eval_simWord_eq_uniformList]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  exact toOuterMeasure_simViewWord_gateZeroRowsEqual_le k _

/-- Explicit concrete refutation against degenerate constant-empty PRF point-and-permute Yao
garbling: at every `1 ≤ n`, `rowCollisionEnv` achieves advantage at least `1 - 3 * (2 ^ (n + 2))⁻¹`
(`≥ 5 / 8`), refuting `Game.IndistinguishableWithin` over arbitrary `{Within}` (assuming
`hw : Within n r (rowCollisionEnv (fun _ _ => []))`) when `ε n r < 5 / 8`. -/
theorem not_indistinguishableWithin_oneSidedYao_constZeroPRF {Resource : Type*}
    {Within : ℕ → Resource →
      Environment (oneSidedFamily (PointPermute.scheme (fun _ _ => []))) {1} → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hw : Within n r (rowCollisionEnv (fun _ _ => []))) (hlt : ε n r < 5 / 8) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (oneSidedFamily (PointPermute.scheme (fun _ _ => []))).realGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1} Z k)
        (fun Z k => (oneSidedFamily (PointPermute.scheme (fun _ _ => []))).idealGame
          (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
          (oneSidedEvaluatorSim _ phiTopo (PointPermute.simWord (fun _ _ => []))) Z k)
        Within ε := by
  refine not_indistinguishableWithin_oneSidedYao_of_env hw (lt_of_lt_of_le hlt ?_)
  have hreal := succProbability_realGame_rowCollisionEnv_eq_one n hn
  have hideal := succProbability_idealGame_rowCollisionEnv_le n
  have hpow : (8 : ℝ≥0) ≤ 2 ^ (n + 2) := by
    have : 2 ^ 3 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hinv : (2 ^ (n + 2) : ℝ≥0)⁻¹ ≤ 8⁻¹ := by
    exact inv_anti₀ (by norm_num) hpow
  have hideal' : Game.succProbability
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).idealGame
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (oneSidedEvaluatorSim _ phiTopo (PointPermute.simWord (fun _ _ => [])))
        (rowCollisionEnv (fun _ _ => [])) n) ≤ 3 / 8 := by
    calc _ ≤ 3 * (2 ^ (n + 2) : ℝ≥0)⁻¹ := hideal
      _ ≤ 3 * (8 : ℝ≥0)⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le
      _ = 3 / 8 := by ring
  rw [Game.advantage, hreal, NNReal.nndist_eq]
  have hdist : (5 / 8 : ℝ≥0) ≤ 1 - Game.succProbability
      ((oneSidedFamily (PointPermute.scheme (fun _ _ => []))).idealGame
        (fun _ => PMF.pure (constZeroParams (fun _ _ => []))) {1}
        (oneSidedEvaluatorSim _ phiTopo (PointPermute.simWord (fun _ _ => [])))
        (rowCollisionEnv (fun _ _ => [])) n) := by
    calc (5 / 8 : ℝ≥0) = 1 - 3 / 8 := eq_tsub_of_add_eq (by norm_num)
      _ ≤ 1 - Game.succProbability _ := tsub_le_tsub_left hideal' 1
  exact hdist.trans (show (1 - Game.succProbability _ : ℝ≥0) ≤ _ from le_max_left _ _)

end SharpnessAndBreaks

end Cslib.Crypto.YaoConcrete
