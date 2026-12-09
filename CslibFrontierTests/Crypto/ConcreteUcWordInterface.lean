/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.WordInterfaceConcrete
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo

/-!
# Concrete tests for `UC.WordInterfaceConcrete`

Standalone verified witnesses exercising every public declaration in
`CslibFrontier.Crypto.Protocols.UC.WordInterfaceConcrete`:

1. Unconditional truncated oracle semantics (`runWith_encodeOracle_lowerWith`,
   `runWith_wordOracle_lowerWith`) verified against `truncOracle`, global `1 / 4` overflow tail
   bounds (`closeTo_runWith_lowerWith`), invariant-guarded `1 / 4` tail bounds on a stateful
   oracle whose bad state overflows with probability `1` (`closeTo_runWith_lowerWith_of_inv`,
   `wordInterfaceLoweredGame_*_indistinguishableWithin_of_tail`), and exact `0`-error equivalences
   (`wordInterfaceLoweredGame_*_indistinguishableWithin_of_fit`).
2. Non-reflexive canonical-request normalization transfers between two distinct oracles
   (`quarterCoinOracle` vs `constFalseOracle`) in both directions
   (`wordProgramGame_encodeOracle_eq_wordOracle`, `wordProgramGame_wordOracle_to_encodeOracle`,
   `wordProgramGame_encodeOracle_to_wordOracle`) with `< 1` concrete error `q * (1 / 4)`.
3. Concrete UC word-vs-typed execution transfers (`ucWordGame`, `ucWordDummyGame`,
   `ucWithinCalls_to_isQueryBounded`, `ucWordGame_indistinguishableWithin_of_fit`,
   `ucWordGame_indistinguishableWithin_of_tail` on a non-trivial stateful invariant, non-reflexive
   `ucWordGame_transfer` between distinct protocols in the `< 1` regime `1 / 4 + 1 / 4 + 0 = 1 / 2`,
   `ucWordRunGame`, `ucWordRunGame_indistinguishableWithin_of_replyCap`, and
   `ucWordRun_sampled_indistinguishableWithin_of_replyCap` at non-empty corruption `C = {0}`).
4. Direct `Game.IndistinguishableWithin.not_of_lt` refutations at `1` query (`sharpnessEnv`,
   `sharpnessUcTest` with non-empty `C = {0}` and `aux = [true]`, `limit = L` and `limit = 0`),
   plus a composite 2-call bound built from `sharpnessEnv_totalCallsBounded`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcWordInterface

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private def testInterface : WordInterface (netSpec Unit (List Bool)) :=
  WordInterface.net WordInterface.sharpnessPort

private noncomputable def quarterCoinOracle : (q : Unit) → StateT PUnit PMF (List Bool)
  | (), s => do
    let c ← ProbComp.eval (ProbComp.unifFin 3)
    if c = 0 then
      PMF.pure ([true, true, true], s)
    else
      PMF.pure ([false], s)

private noncomputable def constFalseOracle : (q : Unit) → StateT PUnit PMF (List Bool)
  | (), s => PMF.pure ([false], s)

private noncomputable def invOverflowOracle : (q : Unit) → StateT Bool PMF (List Bool)
  | (), false => do
    let c ← ProbComp.eval (ProbComp.unifFin 3)
    if c = 0 then
      PMF.pure ([true, true, true], false)
    else
      PMF.pure ([false], false)
  | (), true => PMF.pure ([true, true, true], true)

private def mixedCoinQueryProg : ProbOracleComp (netSpec Unit (List Bool)) Bool := do
  let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let r ← ProbOracleComp.query ()
  return decide (c = 0) ^^ decide (r.length = 3)

private def ucQuarterOverflowProtocol (L : ℕ) : Protocol 1 Unit Bool Unit (List Bool) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => do
        let c ← ProbOracleComp.sample (ProbComp.unifFin 3)
        if c = 0 then
          pure (List.replicate (L + 1) true, s)
        else
          pure ([], s) }

private def ucEmptyProtocol : Protocol 1 Unit Bool Unit (List Bool) :=
  fun _ _ => {
    State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure ([], s) }

private def ucInvOverflowProtocol (L : ℕ) : Protocol 1 Unit Bool Unit (List Bool) :=
  fun _ _ => {
    State := Bool
    init := pure false
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun
        | false => do
          let c ← ProbOracleComp.sample (ProbComp.unifFin 3)
          if c = 0 then
            pure (List.replicate (L + 1) true, false)
          else
            pure ([], false)
        | true => pure (List.replicate (L + 1) true, true) }

private theorem closeTo_runWith_of_step {ι α σ : Type} {E : ι → Type}
    (o₁ o₂ : (q : ι) → StateT σ PMF (E q)) {δ : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo (o₁ q s) (o₂ q s) δ)
    {program : ProbOracleComp E α} {Q : ℕ} (hQ : program.IsQueryBounded Q) (s : σ) :
    CloseTo (ProbOracleComp.runWith o₁ program s) (ProbOracleComp.runWith o₂ program s)
      (Q * δ) := by
  have h := OracleComp.closeTo_run_interpret_simulation (Sum.elim (fun _ => 0) fun _ => 1)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₁)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₂)
    PMF.pure δ (fun q t => ?_) program hQ s
  · rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
    simpa only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using h
  · rcases q with m | q
    · dsimp only [OracleComp.sumHandler, Sum.elim_inl]
      simpa only [Nat.cast_zero, zero_mul, PMF.pure_bind, PMF.pure_map, Prod.mk.eta,
        PMF.bind_pure] using Probability.CloseTo.refl _
    · dsimp only [OracleComp.sumHandler, Sum.elim_inr]
      simpa only [Nat.cast_one, one_mul, PMF.pure_bind, PMF.pure_map, Prod.mk.eta,
        PMF.bind_pure] using hstep q t

private theorem closeTo_unifFin3_branch {α : Type} (a b : α) :
    CloseTo ((ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        if c = 0 then PMF.pure a else PMF.pure b)
      (PMF.pure b) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  intro E
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Fin.sum_univ_four]
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h30 : ((3 : Fin 4) = 0) = False := by decide
  simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Fin.isValue, ↓reduceIte, h10, h20, h30, PMF.toOuterMeasure_pure_apply]
  have h31 : ((3 + 1 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  have hquarter : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ := by
    simp [one_div, ENNReal.coe_inv]
  rw [h31, hquarter]
  by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;> simp only [ha, hb, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add, zero_le]
  · calc (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
        = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      _ ≤ 1 + (4 : ℝ≥0∞)⁻¹ := le_self_add
  · exact le_rfl
  · calc (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
        ≤ (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := le_self_add
      _ = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      _ ≤ 1 + (4 : ℝ≥0∞)⁻¹ := le_self_add

private theorem unifFin3_overflow_tail {α : Type} (p : α → Prop) (a b : α) (hb : ¬ p b) :
    ((ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        if c = 0 then PMF.pure a else PMF.pure b).toOuterMeasure {x | p x} ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Fin.sum_univ_four]
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h30 : ((3 : Fin 4) = 0) = False := by decide
  simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Fin.isValue, ↓reduceIte, h10, h20, h30, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hb,
    mul_zero, add_zero]
  by_cases ha : p a
  · simp [ha, one_div, ENNReal.coe_inv]
  · simp [ha]

private theorem quarterCoinOracle_tail (q : Unit) (s : PUnit) :
    (quarterCoinOracle q s).toOuterMeasure
        {x | 2 < (testInterface.reply q x.1).length} ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rcases q with ⟨⟩
  exact unifFin3_overflow_tail _ ([true, true, true], s) ([false], s) (by
    simp [testInterface, WordInterface.net, WordInterface.sharpnessPort])

private theorem invOverflowOracle_preserves (q : Unit) (s : Bool) (hs : s = false)
    (x : List Bool × Bool) (hx : x ∈ (invOverflowOracle q s).support) : x.2 = false := by
  subst hs
  rcases q with ⟨⟩
  change x ∈ ((ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
    if c = 0 then PMF.pure ([true, true, true], false) else PMF.pure ([false], false)).support at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨c, _, hc⟩ := hx
  split_ifs at hc <;> exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2

private theorem invOverflowOracle_tail (q : Unit) (s : Bool) (hs : s = false) :
    (invOverflowOracle q s).toOuterMeasure
        {x | 2 < (testInterface.reply q x.1).length} ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  subst hs
  rcases q with ⟨⟩
  exact unifFin3_overflow_tail _ ([true, true, true], false) ([false], false) (by
    simp [testInterface, WordInterface.net, WordInterface.sharpnessPort])

/-- Exercise unconditional truncated oracle semantics, exact `0`-error equivalences, global `1 / 4`
overflow tail bounds, and invariant-guarded `1 / 4` tail bounds on a stateful oracle whose bad
state overflows with probability `1`. -/
private theorem concrete_word_truncation_and_tail_bounds :
    (ProbOracleComp.runWith (testInterface.encodeOracle quarterCoinOracle)
        (mixedCoinQueryProg.lowerWith testInterface 2) PUnit.unit =
      ProbOracleComp.runWith (testInterface.truncOracle 2 quarterCoinOracle)
        mixedCoinQueryProg PUnit.unit) ∧
      (ProbOracleComp.runWith (testInterface.toOracleCodec.wordOracle quarterCoinOracle)
          (mixedCoinQueryProg.lowerWith testInterface 2) PUnit.unit =
        ProbOracleComp.runWith (testInterface.truncOracle 2 quarterCoinOracle)
          mixedCoinQueryProg PUnit.unit) ∧
      CloseTo (ProbOracleComp.runWith quarterCoinOracle mixedCoinQueryProg PUnit.unit)
        (ProbOracleComp.runWith (testInterface.encodeOracle quarterCoinOracle)
          (mixedCoinQueryProg.lowerWith testInterface 2) PUnit.unit)
        (1 * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
      ((invOverflowOracle () true).toOuterMeasure
          {x | 2 < (testInterface.reply () x.1).length} = 1) ∧
      CloseTo (ProbOracleComp.runWith invOverflowOracle mixedCoinQueryProg false)
        (ProbOracleComp.runWith (testInterface.encodeOracle invOverflowOracle)
          (mixedCoinQueryProg.lowerWith testInterface 2) false)
        (1 * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) ∧
      Game.IndistinguishableWithin
        (wordInterfaceLoweredGame testInterface
          (fun _ => testInterface.encodeOracle (fun _q s => PMF.pure ([true, false], s)))
          (fun _ => PMF.pure PUnit.unit) (fun _ => 2) [])
        (typedOracleGame (fun _ _q s => PMF.pure ([true, false], s))
          (fun _ => PMF.pure PUnit.unit) [])
        (WithinOracleQueries []) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (wordInterfaceLoweredGame testInterface
          (fun _ => testInterface.toOracleCodec.wordOracle
            (fun _q s => PMF.pure ([true, false], s)))
          (fun _ => PMF.pure PUnit.unit) (fun _ => 2) [])
        (typedOracleGame (fun _ _q s => PMF.pure ([true, false], s))
          (fun _ => PMF.pure PUnit.unit) [])
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (typedOracleGame (fun _ => invOverflowOracle) (fun _ => PMF.pure false) [])
        (wordInterfaceLoweredGame testInterface
          (fun _ => testInterface.encodeOracle invOverflowOracle)
          (fun _ => PMF.pure false) (fun _ => 2) [])
        Game.WithinQueries (fun _ q => q * (1 / 4 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (typedOracleGame (fun _ => invOverflowOracle) (fun _ => PMF.pure false) [])
        (wordInterfaceLoweredGame testInterface
          (fun _ => testInterface.toOracleCodec.wordOracle invOverflowOracle)
          (fun _ => PMF.pure false) (fun _ => 2) [])
        Game.WithinQueries (fun _ q => q * (1 / 4 : ℝ≥0)) := by
  have hq : mixedCoinQueryProg.IsQueryBounded 1 := by
    unfold mixedCoinQueryProg
    simpa using (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 1)).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query ()).bind fun _ => .pure _ 0
  have hfit : ∀ (κ : ℕ) (q : Unit) (s : (PUnit : Type)) (x : List Bool × (PUnit : Type)),
      x ∈ (PMF.pure ([true, false], s)).support → (testInterface.reply q x.1).length ≤ 2 := by
    rintro _ ⟨⟩ ⟨⟩ ⟨r, ⟨⟩⟩ hx
    obtain ⟨rfl, _⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hx)
    simp [testInterface, WordInterface.net, WordInterface.sharpnessPort]
  have hbad : (invOverflowOracle () true).toOuterMeasure
      {x | 2 < (testInterface.reply () x.1).length} = 1 := by
    simp [invOverflowOracle, testInterface, WordInterface.net, WordInterface.sharpnessPort]
  have hclose : CloseTo (ProbOracleComp.runWith quarterCoinOracle mixedCoinQueryProg PUnit.unit)
      (ProbOracleComp.runWith (testInterface.encodeOracle quarterCoinOracle)
        (mixedCoinQueryProg.lowerWith testInterface 2) PUnit.unit)
      (1 * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
    simpa only [Nat.cast_one] using
      ProbOracleComp.closeTo_runWith_lowerWith testInterface 2
        quarterCoinOracle quarterCoinOracle_tail hq PUnit.unit
  have hcloseInv : CloseTo (ProbOracleComp.runWith invOverflowOracle mixedCoinQueryProg false)
      (ProbOracleComp.runWith (testInterface.encodeOracle invOverflowOracle)
        (mixedCoinQueryProg.lowerWith testInterface 2) false)
      (1 * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
    simpa only [Nat.cast_one] using
      ProbOracleComp.closeTo_runWith_lowerWith_of_inv testInterface 2
        invOverflowOracle (fun s => s = false) invOverflowOracle_preserves
        invOverflowOracle_tail hq (s := false) rfl
  have hinitInv : ∀ (_ : ℕ), ∀ s ∈ (PMF.pure false).support, s = false := fun _ _ hs =>
    (PMF.mem_support_pure_iff _ _).mp hs
  refine ⟨ProbOracleComp.runWith_encodeOracle_lowerWith _ 2 _ _ PUnit.unit,
    ProbOracleComp.runWith_wordOracle_lowerWith _ 2 _ _ PUnit.unit, hclose, hbad, hcloseInv,
    wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_fit _ _ _ _ _ _ hfit,
    wordInterfaceLoweredGame_wordOracle_indistinguishableWithin_of_fit _ _ _ _ _ _ hfit,
    wordInterfaceLoweredGame_encodeOracle_indistinguishableWithin_of_tail testInterface
      (fun _ => invOverflowOracle) (fun _ => PMF.pure false) (fun _ s => s = false) hinitInv
      (fun _ => invOverflowOracle_preserves) (fun _ => 2) (fun _ => 1 / 4)
      (fun _ => invOverflowOracle_tail) [],
    wordInterfaceLoweredGame_wordOracle_indistinguishableWithin_of_tail testInterface
      (fun _ => invOverflowOracle) (fun _ => PMF.pure false) (fun _ s => s = false) hinitInv
      (fun _ => invOverflowOracle_preserves) (fun _ => 2) (fun _ => 1 / 4)
      (fun _ => invOverflowOracle_tail) []⟩

/-- Exercise `wordProgramGame` normalization transfers (`wordOracle ↔ encodeOracle`) between two
distinct oracles (`quarterCoinOracle` vs `constFalseOracle`) with concrete `< 1` error
`q * (1 / 4)`. -/
private theorem concrete_wordProgram_normalization_transfers :
    (wordProgramGame (fun _ => testInterface.encodeOracle quarterCoinOracle)
        (fun _ => PMF.pure PUnit.unit) []
        (fun _ _ => mixedCoinQueryProg.lowerWith testInterface 2) 0 =
      wordProgramGame (fun _ => testInterface.toOracleCodec.wordOracle quarterCoinOracle)
        (fun _ => PMF.pure PUnit.unit) []
        (fun _ _ => testInterface.normalizeRequests
          (mixedCoinQueryProg.lowerWith testInterface 2)) 0) ∧
      Game.IndistinguishableWithin
        (wordProgramEncodeGame testInterface (fun _ => quarterCoinOracle)
          (fun _ => PMF.pure PUnit.unit) [])
        (wordProgramEncodeGame testInterface (fun _ => constFalseOracle)
          (fun _ => PMF.pure PUnit.unit) [])
        (WithinOracleQueries []) (fun _ q => q * (1 / 4 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (wordProgramWordOracleGame testInterface (fun _ => quarterCoinOracle)
          (fun _ => PMF.pure PUnit.unit) [])
        (wordProgramWordOracleGame testInterface (fun _ => constFalseOracle)
          (fun _ => PMF.pure PUnit.unit) [])
        (fun κ q W => (W κ []).IsQueryBounded q ∧ ∀ z, (W κ z).QueriesSatisfy fun cw =>
          ∃ q' : Unit, cw = (testInterface.channel q', testInterface.request q'))
        (fun _ q => q * (1 / 4 : ℝ≥0)) := by
  have hstep : ∀ q s, CloseTo (quarterCoinOracle q s) (constFalseOracle q s)
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rintro ⟨⟩ ⟨⟩
    exact closeTo_unifFin3_branch ([true, true, true], PUnit.unit) ([false], PUnit.unit)
  have hwordClose : Game.IndistinguishableWithin
      (wordProgramWordOracleGame testInterface (fun _ => quarterCoinOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (wordProgramWordOracleGame testInterface (fun _ => constFalseOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (WithinOracleQueries []) (fun _ q => q * (1 / 4 : ℝ≥0)) := by
    intro κ q W hq
    refine Game.closeTo_iff_advantage_le.mp ?_
    unfold wordProgramWordOracleGame wordProgramGame
    refine Probability.CloseTo.bind_right _ fun s _ => ?_
    have hstepW : ∀ cw t,
        CloseTo (testInterface.toOracleCodec.wordOracle quarterCoinOracle cw t)
          (testInterface.toOracleCodec.wordOracle constFalseOracle cw t)
          ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      intro cw t
      unfold OracleCodec.wordOracle
      cases testInterface.toOracleCodec.decodeQuery cw with
      | none => exact (Probability.CloseTo.refl _).mono zero_le
      | some q' => exact (hstep q' t).map _
    simpa only [Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (closeTo_runWith_of_step _ _ hstepW hq s).map Prod.fst
  have hencClose : Game.IndistinguishableWithin
      (wordProgramEncodeGame testInterface (fun _ => quarterCoinOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (wordProgramEncodeGame testInterface (fun _ => constFalseOracle)
        (fun _ => PMF.pure PUnit.unit) [])
      (fun κ q W => (W κ []).IsQueryBounded q ∧ ∀ z, (W κ z).QueriesSatisfy fun cw =>
        ∃ q' : Unit, cw = (testInterface.channel q', testInterface.request q'))
      (fun _ q => q * (1 / 4 : ℝ≥0)) := by
    intro κ q W hw
    refine Game.closeTo_iff_advantage_le.mp ?_
    unfold wordProgramEncodeGame wordProgramGame
    refine Probability.CloseTo.bind_right _ fun s _ => ?_
    have hstepE : ∀ cw t,
        CloseTo (testInterface.encodeOracle quarterCoinOracle cw t)
          (testInterface.encodeOracle constFalseOracle cw t)
          ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      intro cw t
      rw [WordInterface.encodeOracle_apply, WordInterface.encodeOracle_apply]
      exact (hstep _ t).map _
    simpa only [Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (closeTo_runWith_of_step _ _ hstepE hw.1 s).map Prod.fst
  exact ⟨wordProgramGame_encodeOracle_eq_wordOracle testInterface
      (fun _ => quarterCoinOracle) (fun _ => PMF.pure PUnit.unit) []
      (fun _ _ => mixedCoinQueryProg.lowerWith testInterface 2) 0,
    wordProgramGame_wordOracle_to_encodeOracle testInterface
      (fun _ => quarterCoinOracle) (fun _ => constFalseOracle)
      (fun _ => PMF.pure PUnit.unit) (fun _ => PMF.pure PUnit.unit) [] hwordClose,
    wordProgramGame_encodeOracle_to_wordOracle testInterface
      (fun _ => quarterCoinOracle) (fun _ => constFalseOracle)
      (fun _ => PMF.pure PUnit.unit) (fun _ => PMF.pure PUnit.unit)
      (fun κ q W => (W κ []).IsQueryBounded q ∧ ∀ z, (W κ z).QueriesSatisfy fun cw =>
        ∃ q' : Unit, cw = (testInterface.channel q', testInterface.request q'))
      (fun _ _ _ hw => hw.2) [] hencClose⟩

private def punitExecCodec (L : ℕ) :
    StateCodec (fun κ C => execMachine (WordInterface.sharpnessUcProtocol L)
      WordInterface.sharpnessUcAdv κ C) :=
  fun _ _ => {
    enc := ⟨fun _ => [], fun a b _ => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩
      rcases b with ⟨⟨⟩, ⟨⟩⟩
      rfl⟩
    decode := fun _ => (PUnit.unit, PUnit.unit)
    decode_enc := fun ⟨⟨⟩, ⟨⟩⟩ => rfl }

private theorem ucSharpness_reply_length_le (L : ℕ) (κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine (WordInterface.sharpnessUcProtocol L)
      WordInterface.sharpnessUcAdv κ C).State)
    (x : execSpec 1 Unit Bool Unit (List Bool) q ×
      (execMachine (WordInterface.sharpnessUcProtocol L)
        WordInterface.sharpnessUcAdv κ C).State)
    (hx : x ∈ (Machine.closeEval
      (((execMachine (WordInterface.sharpnessUcProtocol L)
        WordInterface.sharpnessUcAdv κ C).handle q).run s)).support) :
    ((WordInterface.exec (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
      WordInterface.sharpnessPort).reply q x.1).length ≤ L + 1 := by
  revert x hx
  rcases q with ⟨i, u⟩ | u
  · cases u
    intro x hx
    rcases x with ⟨xr, xs⟩
    by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
    · rw [execMachine_handle_inl_of_notMem (hi := hi), Machine.mem_support_closeEval_map] at hx
      obtain ⟨⟨r, s'⟩, hr, heq⟩ := hx
      change (r, s') ∈ (Machine.closeEval (Pure.pure (none, s.2))).support at hr
      erw [Machine.mem_support_closeEval_pure] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
  · cases u
    intro x hx
    rcases x with ⟨xr, xs⟩
    rcases s with ⟨⟨⟩, ⟨⟩⟩
    have hrep : Machine.closeEval
        (((execMachine (WordInterface.sharpnessUcProtocol L)
          WordInterface.sharpnessUcAdv κ C).handle (.inr ())).run ((), ())) =
        PMF.pure ((List.replicate (L + 1) true : execSpec 1 Unit Bool Unit (List Bool) (.inr ())),
          ((), ())) := rfl
    rw [hrep] at hx
    erw [PMF.mem_support_pure_iff] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.sharpnessPort]

private theorem punitExec_repliesFit (L : ℕ) (C : Finset (Fin 1)) (aux : List Bool) (e : EnvParam)
    (State : Type)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State)
    (s0 : (execMachine (WordInterface.sharpnessUcProtocol L)
      WordInterface.sharpnessUcAdv e.secParam C).State) :
    RepliesFitOn
      (execMachine (WordInterface.sharpnessUcProtocol L)
        WordInterface.sharpnessUcAdv e.secParam C)
      WordInterface.empty
      (WordInterface.exec (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
        WordInterface.sharpnessPort)
      e.replyBound (L + 1) oracle
      ((WordInterface.sharpnessUcTest L C aux).env e.secParam e.aux) s0 sO := by
  have heq :
      ((execMachine (WordInterface.sharpnessUcProtocol L)
        WordInterface.sharpnessUcAdv e.secParam C).handle (.inr ())).run s0 =
        Pure.pure (List.replicate (L + 1) true, s0) := by
    rcases s0 with ⟨⟨⟩, ⟨⟩⟩
    rfl
  have hlen :
      ((WordInterface.exec (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
        WordInterface.sharpnessPort).reply (.inr ()) (List.replicate (L + 1) true)).length ≤
        L + 1 := by
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.sharpnessPort]
  change RepliesFitOn _ _ _ _ _ _
    (ProbOracleComp.query (Sum.inr ()) >>= fun r => pure (decide (r.length = L + 1))) s0 sO
  exact RepliesFitOn.query_of_run_eq_pure
    (k := fun r : List Bool => pure (decide (r.length = L + 1))) (.inr ()) s0 s0 heq hlen
    (.pure _ s0 sO)

private theorem ucQuarterOverflow_handle_inr (L κ : ℕ) (C : Finset (Fin 1))
    (s : (execMachine (ucQuarterOverflowProtocol L) WordInterface.sharpnessUcAdv κ C).State) :
    Machine.closeEval
        (((execMachine (ucQuarterOverflowProtocol L)
          WordInterface.sharpnessUcAdv κ C).handle (.inr ())).run s) =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        if c = 0 then PMF.pure (List.replicate (L + 1) true, s) else PMF.pure ([], s) := by
  have hproto : Machine.closeEval (((ucQuarterOverflowProtocol L κ C).handle (.inr ())).run s.2) =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        if c = 0 then PMF.pure (List.replicate (L + 1) true, s.2) else PMF.pure ([], s.2) := by
    have hsam : (((ucQuarterOverflowProtocol L κ C).handle (.inr ())).run s.2) =
        ProbOracleComp.sample (do
          let c ← ProbComp.unifFin 3
          if c = 0 then pure (List.replicate (L + 1) true, s.2) else pure ([], s.2)) := by
      simp only [ucQuarterOverflowProtocol, StateT.run, ProbOracleComp.sample_bind]
      refine congrArg (ProbOracleComp.sample (ProbComp.unifFin 3) >>= ·) (funext fun c => ?_)
      split_ifs <;> rfl
    rw [hsam]
    erw [Machine.closeEval_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
    split_ifs <;> rfl
  rw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
  have hadv : ((WordInterface.sharpnessUcAdv κ C).handle ()).run s.1 =
      (fun x => (x, s.1)) <$> (ProbOracleComp.query (.inr ()) >>= fun r =>
        match r with
        | .inl _ => pure []
        | .inr bits => pure bits) :=
    (StateT.run_lift _ _).trans (bind_pure_comp _ _)
  erw [hadv, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, closeEval_corruptRouter_inr_inr, hproto]
  erw [PMF.map_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
  have hunif : ProbComp.unifOracle 3 = ProbComp.eval (ProbComp.unifFin 3) := by
    rw [ProbComp.eval_unifFin]
    rfl
  rw [hunif]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
  have hbranch : ∀ bits : List Bool,
      ((PMF.map (fun p : List Bool × (ucQuarterOverflowProtocol L κ C).State =>
          ((Sum.inr p.1 : RoutedNetR Bool (List Bool)), p.2))
          (PMF.pure (bits, s.2))).bind fun x =>
        (ProbOracleComp.runWith
          (fun q t => Machine.closeEval (((corruptRouter C (ucQuarterOverflowProtocol L κ C)).handle
            (.inr q)).run t))
          (match x.1 with
          | .inl _ => pure []
          | .inr r => pure r) x.2).bind fun a =>
          PMF.map (fun y => (y.1.1, y.1.2, y.2))
            ((PMF.pure ∘ Prod.map (fun x => (x, s.1)) id) a)) = PMF.pure (bits, s) := by
    intro bits
    erw [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
    rfl
  dsimp only [Function.comp_def]
  split_ifs
  · exact hbranch (List.replicate (L + 1) true)
  · exact hbranch []

private theorem ucInvOverflow_handle_inr_false (L κ : ℕ) (C : Finset (Fin 1))
    (s : (execMachine (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv κ C).State)
    (hs : s.2 = false) :
    Machine.closeEval
        (((execMachine (ucInvOverflowProtocol L)
          WordInterface.sharpnessUcAdv κ C).handle (.inr ())).run s) =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        if c = 0 then PMF.pure (List.replicate (L + 1) true, s) else PMF.pure ([], s) := by
  rcases s with ⟨⟨⟩, s2⟩
  dsimp only at hs
  subst hs
  have hproto : Machine.closeEval (((ucInvOverflowProtocol L κ C).handle (.inr ())).run false) =
      (ProbComp.eval (ProbComp.unifFin 3)).bind fun c =>
        if c = 0 then PMF.pure (List.replicate (L + 1) true, false) else PMF.pure ([], false) := by
    have hsam : (((ucInvOverflowProtocol L κ C).handle (.inr ())).run false) =
        ProbOracleComp.sample (do
          let c ← ProbComp.unifFin 3
          if c = 0 then pure (List.replicate (L + 1) true, false) else pure ([], false)) := by
      simp only [ucInvOverflowProtocol, StateT.run, ProbOracleComp.sample_bind]
      refine congrArg (ProbOracleComp.sample (ProbComp.unifFin 3) >>= ·) (funext fun c => ?_)
      split_ifs <;> rfl
    rw [hsam]
    erw [Machine.closeEval_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
    split_ifs <;> rfl
  erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
  have hadv : ((WordInterface.sharpnessUcAdv κ C).handle ()).run PUnit.unit =
      (fun x => (x, PUnit.unit)) <$> (ProbOracleComp.query (.inr ()) >>= fun r =>
        match r with
        | .inl _ => pure []
        | .inr bits => pure bits) :=
    (StateT.run_lift _ _).trans (bind_pure_comp _ _)
  erw [hadv, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, closeEval_corruptRouter_inr_inr, hproto]
  erw [PMF.map_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
  have hunif : ProbComp.unifOracle 3 = ProbComp.eval (ProbComp.unifFin 3) := by
    rw [ProbComp.eval_unifFin]
    rfl
  rw [hunif]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin 3))) (funext fun c => ?_)
  have hbranch : ∀ bits : List Bool,
      ((PMF.map (fun p : List Bool × (ucInvOverflowProtocol L κ C).State =>
          ((Sum.inr p.1 : RoutedNetR Bool (List Bool)), p.2))
          (PMF.pure (bits, false))).bind fun x =>
        (ProbOracleComp.runWith
          (fun q t => Machine.closeEval (((corruptRouter C (ucInvOverflowProtocol L κ C)).handle
            (.inr q)).run t))
          (match x.1 with
          | .inl _ => pure []
          | .inr r => pure r) x.2).bind fun a =>
          PMF.map (fun y => (y.1.1, y.1.2, y.2))
            ((PMF.pure ∘ Prod.map (fun x => (x, PUnit.unit)) id) a)) =
        PMF.pure (bits, (PUnit.unit, false)) := by
    intro bits
    erw [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
    rfl
  dsimp only [Function.comp_def]
  split_ifs
  · exact hbranch (List.replicate (L + 1) true)
  · exact hbranch []

private theorem ucQuarterOverflow_tail (L limit κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine (ucQuarterOverflowProtocol L) WordInterface.sharpnessUcAdv κ C).State) :
    (Machine.closeEval
        (((execMachine (ucQuarterOverflowProtocol L)
          WordInterface.sharpnessUcAdv κ C).handle q).run s)).toOuterMeasure
        {x | limit <
          ((WordInterface.exec (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
            WordInterface.sharpnessPort).reply q x.1).length} ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure, Machine.closeEval_pure,
        PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
    · rw [execMachine_handle_inl_of_notMem (hi := hi)]
      have hpure : (((ucQuarterOverflowProtocol L κ C).handle (.inl (i, ()))).run s.2) =
          Pure.pure (none, s.2) := rfl
      rw [hpure]
      erw [map_pure, Machine.closeEval_pure, PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
  · rw [ucQuarterOverflow_handle_inr]
    exact unifFin3_overflow_tail _ (List.replicate (L + 1) true, s) ([], s) (by
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.sharpnessPort])

private theorem ucEmpty_tail (limit κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine ucEmptyProtocol WordInterface.sharpnessUcAdv κ C).State) :
    (Machine.closeEval
        (((execMachine ucEmptyProtocol WordInterface.sharpnessUcAdv κ C).handle q).run s)
      ).toOuterMeasure
        {x | limit <
          ((WordInterface.exec (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
            WordInterface.sharpnessPort).reply q x.1).length} ≤
      ((0 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure, Machine.closeEval_pure,
        PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
    · rw [execMachine_handle_inl_of_notMem (hi := hi)]
      have hpure : (((ucEmptyProtocol κ C).handle (.inl (i, ()))).run s.2) =
          Pure.pure (none, s.2) := rfl
      rw [hpure]
      erw [map_pure, Machine.closeEval_pure, PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
  · have hrep : Machine.closeEval
        (((execMachine ucEmptyProtocol WordInterface.sharpnessUcAdv κ C).handle
          (.inr ())).run s) =
        PMF.pure (([], s) : execSpec 1 Unit Bool Unit (List Bool) (.inr ()) ×
          (execMachine ucEmptyProtocol WordInterface.sharpnessUcAdv κ C).State) := by
      rcases s with ⟨⟨⟩, ⟨⟩⟩
      rfl
    rw [hrep, PMF.toOuterMeasure_pure_apply]
    simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.sharpnessPort]

private theorem ucInvOverflow_preserves (L κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv κ C).State)
    (hs : s.2 = false) (r : execSpec 1 Unit Bool Unit (List Bool) q)
    (s' : (execMachine (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv κ C).State)
    (hx : (r, s') ∈ (Machine.closeEval
      (((execMachine (ucInvOverflowProtocol L)
        WordInterface.sharpnessUcAdv κ C).handle q).run s)).support) : s'.2 = false := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hx
      obtain ⟨_, rfl⟩ := Prod.mk.inj hx
      exact hs
    · rw [execMachine_handle_inl_of_notMem (hi := hi), Machine.mem_support_closeEval_map] at hx
      obtain ⟨⟨r₀, s₀⟩, hr, heq⟩ := hx
      change (r₀, s₀) ∈ (Machine.closeEval (Pure.pure (none, s.2))).support at hr
      erw [Machine.mem_support_closeEval_pure] at hr
      obtain ⟨_, rfl⟩ := Prod.mk.inj hr
      obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact hs
  · rw [ucInvOverflow_handle_inr_false L κ C s hs, PMF.mem_support_bind_iff] at hx
    obtain ⟨c, _, hc⟩ := hx
    split_ifs at hc <;> exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2 ▸ hs

private theorem ucInvOverflow_tail (L limit κ : ℕ) (C : Finset (Fin 1))
    (q : (Fin 1 × Unit) ⊕ Unit)
    (s : (execMachine (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv κ C).State)
    (hs : s.2 = false) :
    (Machine.closeEval
        (((execMachine (ucInvOverflowProtocol L)
          WordInterface.sharpnessUcAdv κ C).handle q).run s)).toOuterMeasure
        {x | limit <
          ((WordInterface.exec (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
            WordInterface.sharpnessPort).reply q x.1).length} ≤
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure, Machine.closeEval_pure,
        PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
    · rw [execMachine_handle_inl_of_notMem (hi := hi)]
      have hpure : (((ucInvOverflowProtocol L κ C).handle (.inl (i, ()))).run s.2) =
          Pure.pure (none, s.2) := rfl
      rw [hpure]
      erw [map_pure, Machine.closeEval_pure, PMF.toOuterMeasure_pure_apply]
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party,
        WordInterface.sharpnessBoolPort]
  · rw [ucInvOverflow_handle_inr_false L κ C s hs]
    exact unifFin3_overflow_tail _ (List.replicate (L + 1) true, s) ([], s) (by
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.sharpnessPort])

private theorem ucQuarterOverflow_vs_ucEmpty (L : ℕ) :
    Game.IndistinguishableWithin
      (ucGame (ucQuarterOverflowProtocol L) WordInterface.sharpnessUcAdv)
      (ucGame ucEmptyProtocol WordInterface.sharpnessUcAdv)
      ucWithinCalls (fun _ qZ => qZ * (1 / 4 : ℝ≥0)) := by
  intro κ qZ test hZ
  refine Game.closeTo_iff_advantage_le.mp ?_
  let o₁ : (q : (Fin 1 × Unit) ⊕ Unit) →
      StateT (PUnit × PUnit) PMF (execSpec 1 Unit Bool Unit (List Bool) q) :=
    fun q s => Machine.closeEval (((execMachine (ucQuarterOverflowProtocol L)
      WordInterface.sharpnessUcAdv κ test.corrupted).handle q).run s)
  let o₂ : (q : (Fin 1 × Unit) ⊕ Unit) →
      StateT (PUnit × PUnit) PMF (execSpec 1 Unit Bool Unit (List Bool) q) :=
    fun q s => Machine.closeEval (((execMachine ucEmptyProtocol
      WordInterface.sharpnessUcAdv κ test.corrupted).handle q).run s)
  have hrun1 : ucGame (ucQuarterOverflowProtocol L) WordInterface.sharpnessUcAdv test κ =
      PMF.map Prod.fst
        (ProbOracleComp.runWith o₁ (test.env κ test.aux) (PUnit.unit, PUnit.unit)) := by
    unfold ucGame exec
    rw [Machine.eval_run_eq_bind_closeEval]
    have hinit : (execMachine (ucQuarterOverflowProtocol L) WordInterface.sharpnessUcAdv
        κ test.corrupted).init.eval = PMF.pure (PUnit.unit, PUnit.unit) := rfl
    erw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    rfl
  have hrun2 : ucGame ucEmptyProtocol WordInterface.sharpnessUcAdv test κ =
      PMF.map Prod.fst
        (ProbOracleComp.runWith o₂ (test.env κ test.aux) (PUnit.unit, PUnit.unit)) := by
    unfold ucGame exec
    rw [Machine.eval_run_eq_bind_closeEval]
    have hinit : (execMachine ucEmptyProtocol WordInterface.sharpnessUcAdv
        κ test.corrupted).init.eval = PMF.pure (PUnit.unit, PUnit.unit) := rfl
    erw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    rfl
  rw [hrun1, hrun2]
  have hstep : ∀ q (s : PUnit × PUnit), CloseTo (o₁ q s) (o₂ q s) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    intro q s
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
    · have heq : o₁ (.inl (i, ())) s = o₂ (.inl (i, ())) s := by
        dsimp only [o₁, o₂]
        by_cases hi : i ∈ test.corrupted
        · erw [execMachine_handle_inl_of_mem (hi := hi)]
          rfl
        · erw [execMachine_handle_inl_of_notMem (hi := hi)]
      rw [heq]
      exact (Probability.CloseTo.refl _).mono zero_le
    · dsimp only [o₁, o₂]
      erw [ucQuarterOverflow_handle_inr]
      rcases s with ⟨⟨⟩, ⟨⟩⟩
      have hrep : Machine.closeEval
          (((execMachine ucEmptyProtocol WordInterface.sharpnessUcAdv κ test.corrupted).handle
            (.inr ())).run ((), ())) =
          PMF.pure (([] : execSpec 1 Unit Bool Unit (List Bool) (.inr ())), ((), ())) := rfl
      erw [hrep]
      exact closeTo_unifFin3_branch (List.replicate (L + 1) true, ((), ())) ([], ((), ()))
  simpa only [Nat.cast_mul, ENNReal.coe_mul, ENNReal.coe_natCast] using
    (closeTo_runWith_of_step o₁ o₂ hstep (ucWithinCalls_to_isQueryBounded hZ)
      (PUnit.unit, PUnit.unit)).map Prod.fst

/-- Exercise concrete UC word-to-typed transfers (`ucWordGame`, `ucWordDummyGame`,
`ucWithinCalls_to_isQueryBounded`, `ucWordGame_indistinguishableWithin_of_fit`,
`ucWordGame_indistinguishableWithin_of_tail` on a non-trivial stateful invariant, non-reflexive
`ucWordGame_transfer` in a `< 1` total error regime, `ucWordRunGame`,
`ucWordRunGame_indistinguishableWithin_of_replyCap`, and
`ucWordRun_sampled_indistinguishableWithin_of_replyCap` at non-empty corruption `C = {0}`). -/
private theorem concrete_uc_word_transfers (L : ℕ) (κ : ℕ) :
    ((WordInterface.sharpnessUcTest L ({0} : Finset (Fin 1)) [true]).env κ [true]).IsQueryBounded
        1 ∧
      Game.IndistinguishableWithin
        (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (fun n => n + L + 1)
          (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv)
        (ucGame (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv)
        ucWithinCalls (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (ucWordDummyGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (fun n => n + L + 2)
          (WordInterface.sharpnessUcProtocol L))
        (ucDummyGame (WordInterface.sharpnessUcProtocol L))
        ucWithinCalls (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (ucGame (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv)
        (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (fun _ => L)
          (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv)
        ucWithinCalls (fun _ qZ => qZ * (1 / 4 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (fun _ => L)
          (ucQuarterOverflowProtocol L) WordInterface.sharpnessUcAdv)
        (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (fun _ => L)
          ucEmptyProtocol WordInterface.sharpnessUcAdv)
        ucWithinCalls (fun _ qZ => qZ * (1 / 4 : ℝ≥0) + qZ * (1 / 4 : ℝ≥0) + qZ * 0) ∧
      (((1 : ℕ) * (1 / 4 : ℝ≥0) + (1 : ℕ) * (1 / 4 : ℝ≥0) + (1 : ℕ) * 0 : ℝ≥0) < 1) ∧
      Game.IndistinguishableWithin
        (ucWordRunGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (WordInterface.sharpnessUcProtocol L)
          WordInterface.sharpnessUcAdv (punitExecCodec L) (fun _ => L + 1))
        (ucGame (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv)
        (fun _ (_ : Unit) test => test = WordInterface.sharpnessUcTest L ({0} : Finset (Fin 1))
          [true])
        (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun draw n => (draw n).eval.bind fun z =>
          ucWordRunGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
            WordInterface.sharpnessPort (WordInterface.sharpnessUcProtocol L)
            WordInterface.sharpnessUcAdv (punitExecCodec L) (fun _ => L + 1)
            ⟨{0}, (WordInterface.sharpnessUcTest L ({0} : Finset (Fin 1)) [true]).env, z⟩ n)
        (Computational.sampled
          (exec (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv
            {0} (WordInterface.sharpnessUcTest L ({0} : Finset (Fin 1)) [true]).env))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  let party := WordPort.party (n := 1) WordInterface.sharpnessBoolPort
  let adv := WordInterface.sharpnessPort
  have hqb : ((WordInterface.sharpnessUcTest L ({0} : Finset (Fin 1)) [true]).env κ
      [true]).IsQueryBounded 1 :=
    ucWithinCalls_to_isQueryBounded (WordInterface.sharpnessUcTest_ucWithinCalls L κ {0} [true])
  have hfit1 : ∀ κ' (qZ : ℕ) (test : UCTest 1 Unit Bool Unit (List Bool)),
      ucWithinCalls κ' qZ test → ∀ q s x,
        x ∈ (Machine.closeEval
          (((execMachine (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv
            κ' test.corrupted).handle q).run s)).support →
        ((WordInterface.exec party adv).reply q x.1).length ≤ κ' + L + 1 := by
    intro κ' _ test _ q s x hx
    exact (ucSharpness_reply_length_le L κ' test.corrupted q s x hx).trans (by omega)
  have hfitDum : ∀ κ' (qZ : ℕ)
      (test : UCTest 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool (List Bool))),
      ucWithinCalls κ' qZ test → ∀ q s x,
        x ∈ (Machine.closeEval
          (((execMachine (WordInterface.sharpnessUcProtocol L) (dummyAdversary 1 _ _)
            κ' test.corrupted).handle q).run s)).support →
        ((WordInterface.exec party (WordPort.sum party adv)).reply q x.1).length ≤ κ' + L + 2 := by
    intro κ' _ test _ q s x hx
    revert x hx
    rcases q with ⟨i, u⟩ | (⟨i, u⟩ | u)
    · cases u
      intro x hx
      rcases x with ⟨xr, xs⟩
      by_cases hi : i ∈ test.corrupted
      · rw [execMachine_handle_inl_of_mem (hi := hi), StateT.run_pure,
          Machine.mem_support_closeEval_pure] at hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party, party,
          WordInterface.sharpnessBoolPort]
      · rw [execMachine_handle_inl_of_notMem (hi := hi), Machine.mem_support_closeEval_map] at hx
        obtain ⟨⟨r, s'⟩, hr, heq⟩ := hx
        change (r, s') ∈ (Machine.closeEval (Pure.pure (none, s.2))).support at hr
        erw [Machine.mem_support_closeEval_pure] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.party, party,
          WordInterface.sharpnessBoolPort]
    · cases u
      intro x hx
      rcases x with ⟨xr, xs⟩
      have hcr : Machine.closeEval
          (((corruptRouter test.corrupted
            (WordInterface.sharpnessUcProtocol L κ' test.corrupted)).handle
            (.inr (.inl (i, ())))).run s.2) = PMF.pure (.inl none, s.2) := by
        by_cases hi : i ∈ test.corrupted
        · erw [closeEval_corruptRouter_inr_inl_mem (hi := hi)]
          have hp : ((WordInterface.sharpnessUcProtocol L κ' test.corrupted).handle
              (.inl (i, ()))).run s.2 = Pure.pure (none, s.2) := rfl
          erw [hp, Machine.closeEval_pure, PMF.pure_map]
          rfl
        · exact closeEval_corruptRouter_inr_inl_notMem test.corrupted
            (WordInterface.sharpnessUcProtocol L κ' test.corrupted) hi () s.2
      have hpure : Machine.closeEval
          (((execMachine (WordInterface.sharpnessUcProtocol L) (dummyAdversary 1 _ _)
            κ' test.corrupted).handle (.inr (.inl (i, ())))).run s) =
          PMF.pure (.inl none, s) := by
        rw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
        have hadv : ((dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool (List Bool))
            κ' test.corrupted).handle (.inl (i, ()))).run s.1 =
            (fun r => (r, s.1)) <$> ProbOracleComp.query (.inl (i, ())) := rfl
        erw [hadv, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hcr]
        erw [PMF.pure_map, PMF.pure_map]
        rfl
      rw [hpure] at hx
      rw [PMF.mem_support_pure_iff] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      simp [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.sum,
        WordPort.party, party, WordInterface.sharpnessBoolPort]
    · cases u
      intro x hx
      rcases x with ⟨xr, xs⟩
      have hpure : Machine.closeEval
          (((execMachine (WordInterface.sharpnessUcProtocol L) (dummyAdversary 1 _ _)
            κ' test.corrupted).handle (.inr (.inr ()))).run s) =
          PMF.pure (.inr (List.replicate (L + 1) true), s) := by
        rw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
        have hadv : ((dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool (List Bool))
            κ' test.corrupted).handle (.inr ())).run s.1 =
            (fun r => (r, s.1)) <$> ProbOracleComp.query (.inr ()) := rfl
        have hproto : ((WordInterface.sharpnessUcProtocol L κ' test.corrupted).handle
            (.inr ())).run s.2 = Pure.pure (List.replicate (L + 1) true, s.2) := rfl
        erw [hadv, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          closeEval_corruptRouter_inr_inr, hproto, Machine.closeEval_pure, PMF.pure_map]
        erw [PMF.pure_map, PMF.pure_map]
        rfl
      rw [hpure] at hx
      rw [PMF.mem_support_pure_iff] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.sum, adv,
        WordInterface.sharpnessPort, encSum_inr, encBits_apply,
        List.length_cons, List.length_replicate]
      omega
  have h1 := ucWordGame_indistinguishableWithin_of_fit party adv (fun n => n + L + 1)
    (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv ucWithinCalls hfit1
  have hdum := ucWordGame_indistinguishableWithin_of_fit party (WordPort.sum party adv)
    (fun n => n + L + 2) (WordInterface.sharpnessUcProtocol L) (dummyAdversary 1 _ _)
    ucWithinCalls hfitDum
  have hinitInv : ∀ κ' C, ∀ s ∈ (execMachine (ucInvOverflowProtocol L)
      WordInterface.sharpnessUcAdv κ' C).init.eval.support, s.2 = false := by
    intro κ' C s hs
    have hinit : (execMachine (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv κ' C).init.eval
        = PMF.pure (PUnit.unit, false) := rfl
    erw [hinit, PMF.mem_support_pure_iff] at hs
    exact (Prod.mk.inj hs).2
  have htail := ucWordGame_indistinguishableWithin_of_tail party adv (fun _ => L)
    (ucInvOverflowProtocol L) WordInterface.sharpnessUcAdv
    (fun _ _ s => s.2 = false) hinitInv (ucInvOverflow_preserves L)
    (fun _ => 1 / 4) (fun κ' C q s hs => ucInvOverflow_tail L L κ' C q s hs)
  have htrans := ucWordGame_transfer party adv (fun _ => L) (fun _ => L)
    (ucQuarterOverflow_vs_ucEmpty L)
    (fun _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ => 1 / 4) (fun κ' C q s _ => ucQuarterOverflow_tail L L κ' C q s)
    (fun _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ => 0) (fun κ' C q s _ => ucEmpty_tail L κ' C q s)
  have hlt1 : ((1 : ℕ) * (1 / 4 : ℝ≥0) + (1 : ℕ) * (1 / 4 : ℝ≥0) + (1 : ℕ) * 0 : ℝ≥0) < 1 := by
    norm_num
  have hrun := ucWordRunGame_indistinguishableWithin_of_replyCap party adv
    (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv
    (punitExecCodec L) (fun _ => L + 1)
    (fun _ (_ : Unit) test => test = WordInterface.sharpnessUcTest L {0} [true])
    fun _ _ test htest s0 _ => by
      subst htest
      exact punitExec_repliesFit L {0} [true] ⟨_, 0, _⟩ PUnit _ PUnit.unit s0
  have hsamp := ucWordRun_sampled_indistinguishableWithin_of_replyCap party adv
    (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv
    (punitExecCodec L) {0} (WordInterface.sharpnessUcTest L {0} [true]).env (fun _ => L + 1)
    (fun e State oracle sO s0 _ => punitExec_repliesFit L {0} [true] e State oracle sO s0)
    (fun _ (_ : Unit) _ => True)
  exact ⟨hqb, h1, hdum, htail, htrans, hlt1, hrun, hsamp⟩

/-- Exercise `sharpnessEnv_totalCallsBounded` in a 2-call composite program, concrete `1` vs `0`
success-probability separations (`typedOracleGame_sharpnessEnv`,
`wordInterfaceLoweredGame_sharpnessEnv_eq_false`, `ucGame_sharpnessUcTest`,
`ucWordGame_sharpnessUcTest_eq_false`), and direct `Game.IndistinguishableWithin.not_of_lt`
refutations at `limit = L`, `limit = 0`, and non-empty corruption `C = {0}`, `aux = [true]`. -/
private theorem concrete_word_sharpness_refutations (L : ℕ) {limit : ℕ} (hlim : limit ≤ L)
    (κ : ℕ) :
    OracleComp.IsQueryBounded
        (do
          let b ← WordInterface.sharpnessEnv L κ [true]
          let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
          pure (b && decide (c = 0))) 2 ∧
      (Game.succProbability
          (typedOracleGame (fun _ => WordInterface.sharpnessOracle 3)
            (fun _ => PMF.pure PUnit.unit) [true] (WordInterface.sharpnessEnv 3) κ) = 1 ∧
        Game.succProbability
          (wordInterfaceLoweredGame testInterface
            (fun _ => testInterface.encodeOracle (WordInterface.sharpnessOracle 3))
            (fun _ => PMF.pure PUnit.unit) (fun _ => 3) [true]
            (WordInterface.sharpnessEnv 3) κ) = 0) ∧
      ¬ Game.IndistinguishableWithin
        (typedOracleGame (fun _ => WordInterface.sharpnessOracle L)
          (fun _ => PMF.pure PUnit.unit) [true])
        (wordInterfaceLoweredGame testInterface
          (fun _ => testInterface.encodeOracle (WordInterface.sharpnessOracle L))
          (fun _ => PMF.pure PUnit.unit) (fun _ => limit) [true])
        (WithinOracleQueries [true]) (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin
        (typedOracleGame (fun _ => WordInterface.sharpnessOracle 3)
          (fun _ => PMF.pure PUnit.unit) [])
        (wordInterfaceLoweredGame testInterface
          (fun _ => testInterface.encodeOracle (WordInterface.sharpnessOracle 3))
          (fun _ => PMF.pure PUnit.unit) (fun _ => 0) [])
        Game.WithinQueries (fun _ _ => 3 / 4) ∧
      (Game.succProbability
          (ucGame (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv
            (WordInterface.sharpnessUcTest 3 {0} [true]) κ) = 1 ∧
        Game.succProbability
          (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
            WordInterface.sharpnessPort (fun _ => 3)
            (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv
            (WordInterface.sharpnessUcTest 3 {0} [true]) κ) = 0) ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv)
        (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (fun _ => limit)
          (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv)
        ucWithinCalls (fun _ _ => 3 / 4) ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv)
        (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
          WordInterface.sharpnessPort (fun _ => 0)
          (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv)
        ucWithinCalls (fun _ _ => 3 / 4) := by
  have hcomp : OracleComp.IsQueryBounded
      (do
        let b ← WordInterface.sharpnessEnv L κ [true]
        let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
        pure (b && decide (c = 0))) 2 := by
    have hsam : OracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := netSpec Unit (List Bool)) (ProbComp.unifFin 1)) 1 := by
      change OracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := netSpec Unit (List Bool)) (OracleComp.query 1)) 1
      rw [ProbOracleComp.sample, OracleComp.substitute_query]
      exact OracleComp.IsCostBounded.query (Sum.inl 1)
    exact (WordInterface.sharpnessEnv_totalCallsBounded L κ [true]).bind fun _ =>
      hsam.bind fun _ => .pure _ 0
  have hsuccO :
      Game.succProbability
          (typedOracleGame (fun _ => WordInterface.sharpnessOracle 3)
            (fun _ => PMF.pure PUnit.unit) [true] (WordInterface.sharpnessEnv 3) κ) = 1 ∧
        Game.succProbability
          (wordInterfaceLoweredGame testInterface
            (fun _ => testInterface.encodeOracle (WordInterface.sharpnessOracle 3))
            (fun _ => PMF.pure PUnit.unit) (fun _ => 3) [true]
            (WordInterface.sharpnessEnv 3) κ) = 0 := by
    rw [WordInterface.typedOracleGame_sharpnessEnv,
      testInterface, WordInterface.wordInterfaceLoweredGame_sharpnessEnv_eq_false 3 le_rfl]
    simp [Game.succProbability]
  have hnot1 : ¬ Game.IndistinguishableWithin
      (typedOracleGame (fun _ => WordInterface.sharpnessOracle L)
        (fun _ => PMF.pure PUnit.unit) [true])
      (wordInterfaceLoweredGame testInterface
        (fun _ => testInterface.encodeOracle (WordInterface.sharpnessOracle L))
        (fun _ => PMF.pure PUnit.unit) (fun _ => limit) [true])
      (WithinOracleQueries [true]) (fun _ _ => 1 / 2) :=
    Game.IndistinguishableWithin.not_of_lt κ 1 (WordInterface.sharpnessEnv L)
      (WordInterface.sharpnessEnv_isQueryBounded L κ [true])
      (by
        rw [testInterface, WordInterface.advantage_sharpnessEnv L hlim]
        norm_num)
  have hnot1Zero : ¬ Game.IndistinguishableWithin
      (typedOracleGame (fun _ => WordInterface.sharpnessOracle 3)
        (fun _ => PMF.pure PUnit.unit) [])
      (wordInterfaceLoweredGame testInterface
        (fun _ => testInterface.encodeOracle (WordInterface.sharpnessOracle 3))
        (fun _ => PMF.pure PUnit.unit) (fun _ => 0) [])
      Game.WithinQueries (fun _ _ => 3 / 4) :=
    Game.IndistinguishableWithin.not_of_lt κ 1 (WordInterface.sharpnessEnv 3)
      (WordInterface.sharpnessEnv_isQueryBounded 3 κ [])
      (by
        rw [testInterface, WordInterface.advantage_sharpnessEnv 3 (Nat.zero_le 3)]
        norm_num)
  have hsuccU :
      Game.succProbability
          (ucGame (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv
            (WordInterface.sharpnessUcTest 3 {0} [true]) κ) = 1 ∧
        Game.succProbability
          (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
            WordInterface.sharpnessPort (fun _ => 3)
            (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv
            (WordInterface.sharpnessUcTest 3 {0} [true]) κ) = 0 := by
    rw [WordInterface.ucGame_sharpnessUcTest,
      WordInterface.ucWordGame_sharpnessUcTest_eq_false 3 le_rfl]
    simp [Game.succProbability]
  have hnot2 : ¬ Game.IndistinguishableWithin
      (ucGame (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv)
      (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
        WordInterface.sharpnessPort (fun _ => limit)
        (WordInterface.sharpnessUcProtocol L) WordInterface.sharpnessUcAdv)
      ucWithinCalls (fun _ _ => 3 / 4) :=
    Game.IndistinguishableWithin.not_of_lt κ 1 (WordInterface.sharpnessUcTest L {0} [true])
      (WordInterface.sharpnessUcTest_ucWithinCalls L κ {0} [true])
      (by
        rw [WordInterface.advantage_uc_sharpnessEnv L hlim]
        norm_num)
  have hnot2Zero : ¬ Game.IndistinguishableWithin
      (ucGame (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv)
      (ucWordGame (WordPort.party (n := 1) WordInterface.sharpnessBoolPort)
        WordInterface.sharpnessPort (fun _ => 0)
        (WordInterface.sharpnessUcProtocol 3) WordInterface.sharpnessUcAdv)
      ucWithinCalls (fun _ _ => 3 / 4) :=
    Game.IndistinguishableWithin.not_of_lt κ 1 (WordInterface.sharpnessUcTest 3 {0} [true])
      (WordInterface.sharpnessUcTest_ucWithinCalls 3 κ {0} [true])
      (by
        rw [WordInterface.advantage_uc_sharpnessEnv 3 (Nat.zero_le 3)]
        norm_num)
  exact ⟨hcomp, hsuccO, hnot1, hnot1Zero, hsuccU, hnot2, hnot2Zero⟩

end CslibFrontierTests.Crypto.ConcreteUcWordInterface
