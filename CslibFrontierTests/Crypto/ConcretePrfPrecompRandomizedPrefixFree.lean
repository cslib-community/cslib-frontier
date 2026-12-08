/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete tests for PRF precomposition and randomized prefix-free encodings

Non-vacuity and sharpness sanity checks for `Precomposition.Concrete` and
`RandomizedPrefixFree.Concrete`: genuinely non-vacuous (`0 < 1`) query-bounded `1`-query
injective/`pad10star` transfers, `PRF.reduction` and `guardedReduction` /
`guardedConflictDistinguisher` certificates, two-query collision and extension breaks, outer-measure
prefix collisions (`1 / 4 < 1`), randomized prefix-free `2 * δ + (q.choose 2) * ε` transfers with
nonempty conflict sets, and small-randomness (`r = 0` via `_of_seedCollisionProb` and `p = 1 / 2`)
attacks over `Game.WithinQueries`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrfPrecompRandomizedPrefixFree

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Genuine 1-query zero-advantage PRF witness (`F k _ := k`, `outLen := id`) -/

private theorem eval_run_eq_runWith_of_zero {O : Unit × List Bool → ProbComp (List Bool)}
    {valid : List Bool → Bool} {n : ℕ}
    {prog : WordOracleComp Unit Bool} (hQ : prog.IsQueryBounded 0)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (prog.run O) =
      (ProbOracleComp.runWith
        (fun req => cachedDistOracle valid (BitString.uniformList n) req.2)
        prog cache).map Prod.fst := by
  induction prog using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind m cont ih =>
    rw [ProbOracleComp.sample_unifFin] at hQ
    obtain ⟨_, hcont⟩ := (OracleComp.IsCostBounded.liftBind_iff).mp hQ
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ih i (by simpa using hcont i)
  | query_bind q cont _ =>
    obtain ⟨hle, _⟩ := (OracleComp.IsCostBounded.liftBind_iff (q := Sum.inr q)).mp hQ
    simp at hle

private theorem eval_prfRealGameOn_constKey_eq_ideal
    {valid : ℕ → List Bool → Bool} {B : OracleDistinguisher} {n : ℕ}
    (hQ : (B n []).IsQueryBounded 1) :
    ProbComp.eval (prfRealGameOn valid (fun k _ => k) B n) =
      ProbComp.eval (prfIdealGameOn valid id B n) := by
  have hrun : ∀ prog : WordOracleComp Unit Bool, prog.IsQueryBounded 1 →
      ((BitString.uniformList n).bind fun k =>
        ProbComp.eval (prog.run fun req => pure (if valid n req.2 then k else []))) =
      (ProbOracleComp.runWith
        (fun req => cachedDistOracle (valid n) (BitString.uniformList n) req.2)
        prog []).map Prod.fst := by
    intro prog hprog
    induction prog using ProbOracleComp.induction with
    | pure a => simp
    | sample_bind m cont ih =>
      rw [ProbOracleComp.sample_unifFin] at hprog
      obtain ⟨_, hcont⟩ := (OracleComp.IsCostBounded.liftBind_iff).mp hprog
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      rw [PMF.bind_comm]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ih i (by simpa using hcont i)
    | query_bind q cont _ =>
      obtain ⟨_, hcont⟩ := (OracleComp.IsCostBounded.liftBind_iff (q := Sum.inr q)).mp hprog
      have h0 : ∀ a, (cont a).IsQueryBounded 0 := fun a => by simpa using hcont a
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, PMF.map_bind]
      by_cases hv : valid n q.2 = true
      · simp only [cachedDistOracle, hv, ite_true, memoize, List.lookup_nil]
        change _ = ((BitString.uniformList n).bind fun value =>
          PMF.pure (value, [(q.2, value)])).bind _
        rw [PMF.bind_bind]
        simp only [PMF.pure_bind]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun k _ =>
          eval_run_eq_runWith_of_zero (h0 k) [(q.2, k)]
      · simp only [cachedDistOracle, ite_eq_right hv, PMF.pure_bind]
        rw [← eval_run_eq_runWith_of_zero
          (O := fun req => pure (if valid n req.2 then [] else [])) (valid := valid n) (n := n)
          (h0 []) []]
        trans ((BitString.uniformList n).bind fun _ => ProbComp.eval ((cont []).run
          fun req => pure (if valid n req.2 then [] else [])))
        · exact Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => by
            rw [eval_run_eq_runWith_of_zero (valid := valid n) (n := n) (h0 []) [],
              eval_run_eq_runWith_of_zero (valid := valid n) (n := n) (h0 []) []]
        · exact PMF.bind_const _ _
  have hideal :
      ProbComp.eval (prfIdealGameOn valid id B n) =
        (ProbOracleComp.runWith
          (fun req => cachedDistOracle (valid n) (BitString.uniformList n) req.2)
          (B n []) []).map Prod.fst := by
    rw [prfIdealGameOn, ProbComp.eval_map]
    change (ProbComp.eval (((B n []).runState
      fun req => cachedRandomFunctionOracle (valid n) (id n) req.2).run [])).map Prod.fst = _
    simp only [ProbOracleComp.eval_runState, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
      BitString.eval_sampleList, id_eq]
  rw [hideal, prfRealGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
  simpa only [prfOracleOn, ite_self] using hrun (B n []) hQ

private theorem indistinguishableWithin_constKey_queries (valid : ℕ → List Bool → Bool) :
    Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn valid (fun k _ => k) B n))
      (fun B n => ProbComp.eval (prfIdealGameOn valid id B n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) := by
  intro n q B hq
  by_cases h1 : q ≤ 1
  · simp only [h1, ↓reduceIte]
    rw [eval_prfRealGameOn_constKey_eq_ideal (hq.mono h1), Game.advantage_self]
  · simp only [h1, ↓reduceIte]
    exact Game.advantage_le_one _ _

/-! ### 2. `Precomposition.Concrete` transfers, certificates, and collision/extension breaks -/

private def tagEncode : ℕ → List Bool → List Bool :=
  fun _ w => [true] ++ w ++ [false]

private theorem computableInPolyTime_tagEncode :
    ComputableInPolyTime (fun p : ℕ × List Bool => tagEncode p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hp := ComputableInPolyTime.snd encUnary encBits
  exact ((ComputableInPolyTime.const [true]).bitsAppend hp).bitsAppend
    (ComputableInPolyTime.const [false])

private theorem tagEncode_inj (n : ℕ) :
    Set.InjOn (tagEncode n) {q | decide (q.length ≤ n) = true} := by
  intro x _ y _ hxy
  simpa [tagEncode] using hxy

private theorem computableInPolyTime_boundedLen :
    ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length ≤ p.1))
      (encProd encUnary encBits) encBool := by
  have hfst := ComputableInPolyTime.fst encUnary encBits
  have hsnd := ComputableInPolyTime.snd encUnary encBits
  exact hsnd.length_bits_comp.unary_le' hfst

/-- Genuine non-vacuous `Game.WithinQueries` injective precomposition transfer with `0 < 1`
advantage at every `(n, q)` for `q ≤ 1`, instantiated with `F k _ := k`, `outLen := id`, and
`tagEncode`. -/
private theorem test_precompose_injective_queries :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (fun n w => decide (w.length ≤ n))
          (fun k q => (fun k _ => k) k (tagEncode k.length q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (fun n w => decide (w.length ≤ n)) id A n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) ∧
    ((fun (_ : ℕ) (q : ℕ) => if q ≤ 1 then (0 : ℝ≥0) else 1) 2 1 = 0 ∧ (0 : ℝ≥0) < 1) := by
  refine ⟨precompose_injective_indistinguishableWithin_queries
    (valid := fun n w => decide (w.length ≤ n)) (encode := tagEncode) (outLen := id)
    (F := fun k _ => k) (ε := fun _ q => if q ≤ 1 then 0 else 1)
    (targetValid := fun n w => decide (w.length ≤ n + 2))
    (indistinguishableWithin_constKey_queries _)
    (fun _ q hq => by
      simp only [decide_eq_true_eq, tagEncode, List.length_append, List.length_singleton] at hq ⊢
      omega)
    tagEncode_inj (fun _ _ _ => le_rfl), rfl, zero_lt_one⟩

/-- Genuine non-vacuous `Game.WithinQueries` bitwise (`BitString.pad10star`) transfer with `0 < 1`
at every `(n, q)` for `q ≤ 1`, instantiated with `F k _ := k` and `outLen := id`. -/
private theorem test_toBitwise_queries :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid (fun _ => 2) (fun _ => 1))
          (fun k q => (fun k _ => k) k (BitString.pad10star 2 q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid (fun _ => 2) (fun _ => 1)) id A n))
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) ∧
    ((fun (_ : ℕ) (q : ℕ) => if q ≤ 1 then (0 : ℝ≥0) else 1) 2 1 = 0 ∧ (0 : ℝ≥0) < 1) :=
  ⟨toBitwise_indistinguishableWithin_queries (F := fun k _ => k) (outLen := id)
    (indistinguishableWithin_constKey_queries _) (fun _ _ _ => le_rfl), rfl, zero_lt_one⟩

/-- Uniform strict `IsOraclePPT` and query-budget checks for promoted `PRF.reduction` and
`twoQueryRelationDistinguisher`. -/
private theorem test_reduction_certificates :
    IsOraclePPT (Operation := Unit) encBool
      (PRF.reduction (fun n w => decide (w.length ≤ n)) tagEncode (fun _ => 2)
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y))) ∧
    ∀ n aux, (PRF.reduction (fun n w => decide (w.length ≤ n)) tagEncode (fun _ => 2)
      (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
        (fun _ y => y)) n aux).IsQueryBounded 2 := by
  have h2 : IsOraclePPT (Operation := Unit) encBool
      (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
        (fun _ y => y)) :=
    isOraclePPT_twoQueryRelationDistinguisher (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.snd encUnary encBits)
  exact ⟨PRF.isOraclePPT_reduction computableInPolyTime_boundedLen computableInPolyTime_tagEncode
      (ComputableInPolyTime.const 2) h2,
    fun n aux => PRF.isQueryBounded_reduction _ _ _ _
      (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ n aux)⟩

/-- Exact concrete collision advantage `1 - 2 ^ (-2) = 3 / 4` when `encode` collapses distinct
valid inputs `[false]` and `[true]`, with no redundant `hlen` hypothesis. -/
private theorem test_precompose_collision_advantage :
    Game.advantage
      (ProbComp.eval (prfRealGameOn (fun _ w => decide (w.length ≤ 2))
        (fun k q => (fun _ _ => [true, false]) k
          ((fun _ (_ : List Bool) => ([] : List Bool)) k.length q))
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y)) 2))
      (ProbComp.eval (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2)
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y)) 2)) = 3 / 4 := by
  have hadv := advantage_twoQueryCollision_precompose_eq
    (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ (_ : List Bool) => ([] : List Bool)) (outLen := fun _ => 2)
    (F := fun _ _ => [true, false]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true]) (n := 2)
    (by decide) (by decide) (by decide) rfl
  norm_num at hadv
  have hrhs : (1 - 1 / 4 : ℝ≥0) = 3 / 4 := NNReal.coe_injective (by
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num)
  dsimp only at hadv ⊢
  exact hadv.trans hrhs

/-- Concrete collision break refuting `Game.IndistinguishableWithin` over `Game.WithinQueries`
below `3 / 4`. -/
private theorem test_precompose_collision_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (prfRealGameOn (fun _ w => decide (w.length ≤ 2))
            (fun k q => (fun _ _ => [true, false]) k
              ((fun _ (_ : List Bool) => ([] : List Bool)) k.length q)) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        Game.WithinQueries (fun _ _ => 1 / 2) :=
  not_precompose_indistinguishableWithin_of_collision
    (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ (_ : List Bool) => ([] : List Bool)) (outLen := fun _ => 2)
    (F := fun _ _ => [true, false]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true]) (n := 2)
    (r := 2) (by decide) (by decide) (by decide) rfl
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 2 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Concrete extension break (`F k [true, false] = F k [true]`, `outLen = 1`) refuting
`Game.IndistinguishableWithin` over `Game.WithinQueries` below `1 / 2`. -/
private theorem test_precompose_extension_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (prfRealGameOn (fun _ w => decide (0 < w.length))
            (fun k q => (fun _ w => w.take 1) k ((fun _ w => w) k.length q)) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (0 < w.length)) (fun _ => 1) A m))
        Game.WithinQueries (fun _ _ => 1 / 4) :=
  not_precompose_indistinguishableWithin_of_extension
    (valid := fun _ w => decide (0 < w.length)) (encode := fun _ w => w) (outLen := fun _ => 1)
    (F := fun _ w => w.take 1) (x₀ := fun _ => [true]) (x₁ := fun _ => [true, false])
    (ext := fun _ y => y) (n := 1) (r := 2)
    (by decide) (by decide) (by decide) (fun _ _ => by simp) (fun _ _ => rfl)
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 1 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-! ### 3. `RandomizedPrefixFree.Concrete` bounds, transfers, and collision breaks -/

/-- Non-vacuous finite `2 ^ (-2)` prefix-collision outer-measure check on a genuine `2`-query
program using `toOuterMeasure_prefixCompatible_cachedIdealQueries_le` and
`isRandPrefixFreeEncoding_append_singleton`. -/
private theorem test_cachedIdealPrefixConflict_pow_two :
    let program : WordOracleComp Unit Bool := do
      let _ ← ProbOracleComp.query ((), [false, false])
      let _ ← ProbOracleComp.query ((), [true, true])
      return true
    let valid : List Bool → Bool := fun w => decide (w.length = 2)
    let enc : {w : List Bool // valid w = true} → List (BitString 2) := fun m =>
      [fun i => m.val[i.val]'(by
        have h := m.property
        simp only [valid, decide_eq_true_eq] at h
        omega)]
    let rpf : BitString 2 → {w : List Bool // valid w = true} → List (BitString 2) :=
      fun k msg => enc msg ++ [k]
    let queries := (ProbComp.eval ((program.runState fun req =>
      cachedRandomFunctionOracle valid 2 req.2).run [])).map
      (fun result => (result.2.map Prod.fst).toFinset.subtype (fun w => valid w = true))
    (queries.bind fun s => (PMF.uniformOfFintype (BitString 2)).map (s, ·)).toOuterMeasure
      {outcome | ∃ a ∈ outcome.1, ∃ b ∈ outcome.1, a ≠ b ∧
        PrefixCompatible (rpf outcome.2 a) (rpf outcome.2 b)} ≤
      ((2 : ℕ).choose 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 2)⁻¹ := by
  intro program valid enc rpf
  have hinj : Function.Injective enc := by
    intro a b hab
    have ha : a.val.length = 2 := by simpa [valid] using a.property
    have hb : b.val.length = 2 := by simpa [valid] using b.property
    have hget : (fun i : Fin 2 => a.val[i.val]'(by omega)) =
        (fun i : Fin 2 => b.val[i.val]'(by omega)) := by
      simpa [enc] using hab
    apply Subtype.ext
    refine List.ext_getElem (ha.trans hb.symm) fun i hi _ => ?_
    exact congrFun hget ⟨i, hi.trans_eq ha⟩
  have hbase : IsRandPrefixFreeEncoding (PMF.uniformOfFintype (BitString 2))
      (fun k (m : List (BitString 2)) => m ++ [k]) ((2 : ℝ≥0∞) ^ 2)⁻¹ := by
    have h := isRandPrefixFreeEncoding_append_singleton (BitString 2)
    rw [show (Fintype.card (BitString 2) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 by
      simp [Fintype.card_bool, Fintype.card_fin]
      norm_num] at h
    exact h
  have hQ : program.IsQueryBounded 2 :=
    ((ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), [false, false])).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), [true, true])).bind fun _ => .pure _ 0).mono (by decide)
  exact toOuterMeasure_prefixCompatible_cachedIdealQueries_le valid (hbase.comp_injective hinj) 2 hQ

private def randBlockValid : ℕ → List Bool → Bool :=
  fun _ w => (w == []) || (w == [false, false])

private def randBlockRpf (n : ℕ) (seed : List Bool)
    (msg : {w : List Bool // randBlockValid n w = true}) :
    {blocks : List (BitString 2) // blocks.length ≤ 2} :=
  ⟨(if msg.val == [] then [] else [fun _ => false]) ++ [fun i : Fin 2 => seed.getD i.val false],
    by split_ifs <;> simp⟩

private def randBlockEncode (_ : ℕ) (seed w : List Bool) : List Bool :=
  (if w == [] then [] else [false, false]) ++ [seed.getD 0 false, seed.getD 1 false]

private theorem randBlockEncode_eq_flatMap (n : ℕ) (seed : List Bool)
    (msg : {w : List Bool // randBlockValid n w = true}) :
    randBlockEncode n seed msg.val = (randBlockRpf n seed msg).val.flatMap List.ofFn := by
  unfold randBlockEncode randBlockRpf
  by_cases h : msg.val == []
  · simp [h, List.ofFn_succ]
  · simp [h, List.ofFn_succ]

private theorem isRandPrefixFreeEncoding_randBlockRpf (n : ℕ) :
    IsRandPrefixFreeEncoding (ProbComp.eval (BitString.sampleList 2))
      (fun seed msg => (randBlockRpf n seed msg).val)
      ((((1 / 4 : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
  refine ⟨fun seed msg => ?_, fun {m₀ m₁} hne => ?_⟩
  · simp only [randBlockRpf]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  · have hmem : ∀ {s : List Bool}, PrefixCompatible (randBlockRpf n s m₀).val
        (randBlockRpf n s m₁).val →
        s.length = 2 → s = [false, false] := by
      intro s hpc hslen
      have hm₀ := m₀.property
      have hm₁ := m₁.property
      simp only [randBlockValid, Bool.or_eq_true, beq_iff_eq] at hm₀ hm₁
      have h0neq1 : m₀.val ≠ m₁.val := fun h => hne (Subtype.ext h)
      have hk : (fun i : Fin 2 => s.getD i.val false) = fun _ => false := by
        rcases hm₀ with h0 | h0 <;> rcases hm₁ with h1 | h1
        · exact (h0neq1 (h0.trans h1.symm)).elim
        · simp only [randBlockRpf, h0, h1, beq_self_eq_true, ↓reduceIte, List.nil_append] at hpc
          rcases hpc with ⟨t, ht⟩ | hp
          · simpa using congrArg List.head? ht
          · have hlen := hp.length_le
            simp at hlen
        · simp only [randBlockRpf, h0, h1, beq_self_eq_true, ↓reduceIte, List.nil_append] at hpc
          rcases hpc with hp | ⟨t, ht⟩
          · have hlen := hp.length_le
            simp at hlen
          · simpa using congrArg List.head? ht
        · exact (h0neq1 (h0.trans h1.symm)).elim
      rcases s with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> simp at hslen
      have ha : a = false := by simpa using congrFun hk 0
      have hb : b = false := by simpa using congrFun hk 1
      subst ha; subst hb; rfl
    have hsub : {seed : List Bool | PrefixCompatible (randBlockRpf n seed m₀).val
        (randBlockRpf n seed m₁).val} ∩ (ProbComp.eval (BitString.sampleList 2)).support ⊆
        {[false, false]} := by
      intro s ⟨hpc, hs⟩
      rw [BitString.eval_sampleList] at hs
      exact hmem hpc (BitString.length_of_mem_support_uniformList hs)
    rw [← PMF.toOuterMeasure_apply_inter_support]
    refine ((PMF.toOuterMeasure _).mono hsub).trans ?_
    change (ProbComp.eval (BitString.sampleList 2)).toOuterMeasure {[false, false]} ≤ _
    rw [PMF.toOuterMeasure_apply_singleton, BitString.eval_sampleList, BitString.uniformList_apply]
    norm_num

/-- Genuine non-vacuous `Game.WithinQueries` randomized precomposition and bounded-block
transfers (`0 < 1` at `q ≤ 1` with `F k _ := k`, `outLen := id`) using a genuinely randomized
prefix-free block encoding with nonempty conflict set `{[false, false]}` (error `1 / 4`), plus
`IsPrefixFreeOraclePPT` certificates for `guardedReduction` and `guardedConflictDistinguisher`. -/
private theorem test_randomizedBlockPrecomposition_queries :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 2)
          randBlockValid randBlockEncode (fun k _ => k) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn randBlockValid id A n))
      Game.WithinQueries (fun _ q => 2 * (if q ≤ 1 then 0 else 1) + (q.choose 2 : ℝ≥0) * (1 / 4)) ∧
    ((fun (_ : ℕ) (q : ℕ) => 2 * (if q ≤ 1 then (0 : ℝ≥0) else 1) +
        (q.choose 2 : ℝ≥0) * (1 / 4)) 2 1 = 0 ∧ (0 : ℝ≥0) < 1) ∧
    (IsPrefixFreeOraclePPT (fun n word => decide (0 < word.length) &&
        boundedBlockWordValid (fun _ => 2) (fun _ => 2) n word) id
      (guardedReduction (fun _ => BitString.sampleList 2) randBlockValid randBlockEncode id
        (twoQueryRelationDistinguisher id (fun _ => []) (fun _ => [false, false]) (fun _ y => y))) ∧
    IsPrefixFreeOraclePPT (fun n word => decide (0 < word.length) &&
        boundedBlockWordValid (fun _ => 2) (fun _ => 2) n word) id
      (guardedConflictDistinguisher (fun _ => BitString.sampleList 2)
        randBlockValid randBlockEncode id
        (twoQueryRelationDistinguisher id (fun _ => []) (fun _ => [false, false])
          (fun _ y => y)))) := by
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => randBlockValid p.1 p.2)
      (encProd encUnary encBits) encBool := by
    unfold randBlockValid
    polytime
  have heval : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      randBlockEncode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits := by
    unfold randBlockEncode
    polytime
  have hA : IsOraclePPT (Operation := Unit) encBool
      (twoQueryRelationDistinguisher id (fun _ => []) (fun _ => [false, false]) (fun _ y => y)) :=
    isOraclePPT_twoQueryRelationDistinguisher .id' (ComputableInPolyTime.const [])
      (ComputableInPolyTime.const [false, false]) (ComputableInPolyTime.snd encUnary encBits)
  have hseed : IsPPTOn encUnary encBits (fun _ => BitString.sampleList 2) := by
    change IsPPTOn encUnary encBits (fun _ => BitString.sampleList 2)
    ppt
  refine ⟨randomizedBlockPrecomposition_indistinguishableWithin_of_reduction_within
    (WithinSrc := Game.WithinQueries) (WithinPfx := Game.WithinQueries)
    (mapRes := fun _ q => q) (qBound := fun _ q => q)
    (blockWidth := fun _ => 2) (maxBlocks := fun _ => 2) (outLen := id)
    (fun _ _ _ => by decide) (rpf := randBlockRpf) (encode := randBlockEncode)
    (F := fun k _ => k) (ε := fun _ => 1 / 4) (δ := fun _ q => if q ≤ 1 then 0 else 1)
    isRandPrefixFreeEncoding_randBlockRpf randBlockEncode_eq_flatMap
    (fun _ _ _ => le_rfl) (fun _ _ _ h => h)
    (fun _ _ _ h => isQueryBounded_guardedReduction _ _ _ _ _ h)
    (fun _ _ _ h => isQueryBounded_guardedConflictDistinguisher _ _ _ _ _ h)
    (indistinguishableWithin_constKey_queries _),
    ⟨by norm_num, zero_lt_one⟩,
    isPrefixFreeOraclePPT_guardedReduction hseed hvalid heval .id' hA _ _,
    isPrefixFreeOraclePPT_guardedConflictDistinguisher hseed hvalid heval .id' hA _ _⟩

/-- Direct test of `randomizedPrecomposition_indistinguishableWithin_of_reduction_within` with
`0 < 1` at `q ≤ 1` on `Game.WithinQueries`. -/
private theorem test_randomizedPrecomposition_queries :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 2)
          randBlockValid randBlockEncode (fun k _ => k) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn randBlockValid id A n))
      Game.WithinQueries (fun _ q => 2 * (if q ≤ 1 then 0 else 1) + (q.choose 2 : ℝ≥0) * (1 / 4)) :=
  let hflat := fun n => isRandPrefixFreeEncoding_flatMap_ofFn (fun _ _ => by decide)
    (isRandPrefixFreeEncoding_randBlockRpf n) (randBlockEncode_eq_flatMap n)
  randomizedPrecomposition_indistinguishableWithin_of_reduction_within
    (WithinSrc := Game.WithinQueries) (WithinPfx := Game.WithinQueries)
    (mapRes := fun _ q => q) (qBound := fun _ q => q)
    (seed := fun _ => BitString.sampleList 2) (valid := randBlockValid)
    (targetValid := fun n word => decide (0 < word.length) &&
      boundedBlockWordValid (fun _ => 2) (fun _ => 2) n word)
    (encode := randBlockEncode) (outLen := id) (F := fun k _ => k)
    (ε := fun _ => 1 / 4) (δ := fun _ q => if q ≤ 1 then 0 else 1)
    hflat
    (fun n _ _ msg hmsg => targetValid_flatMap_ofFn (hflat n) (randBlockEncode_eq_flatMap n)
      _ msg hmsg)
    (fun _ _ _ => le_rfl) (fun _ _ _ h => h)
    (fun _ _ _ h => isQueryBounded_guardedReduction _ _ _ _ _ h)
    (fun _ _ _ h => isQueryBounded_guardedConflictDistinguisher _ _ _ _ _ h)
    (indistinguishableWithin_constKey_queries _)

/-- Concrete extension break against `randomizedPrecompositionRealGame` over `Game.WithinQueries`
below `1 / 2`. -/
private theorem test_randomizedPrecomposition_extension_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 1)
            (fun _ w => decide (0 < w.length)) (fun _ _ x => x)
            (fun _ w => w.take 1) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (0 < w.length)) (fun _ => 1) A m))
        Game.WithinQueries (fun _ _ => 1 / 4) :=
  not_randomizedPrecomposition_indistinguishableWithin_of_extension
    (seed := fun _ => BitString.sampleList 1) (valid := fun _ w => decide (0 < w.length))
    (encode := fun _ _ x => x) (outLen := fun _ => 1)
    (F := fun _ w => w.take 1) (x₀ := fun _ => [true]) (x₁ := fun _ => [true, false])
    (ext := fun _ y => y) (n := 1) (r := 2)
    (by decide) (by decide) (by decide)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => rfl)
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 1 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Zero-randomness (`r = 0`) deterministic collision break against
`randomizedPrecompositionRealGame` over `Game.WithinQueries`, via
`not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb` at `p = 1`. -/
private theorem test_randomizedPrecomposition_r0_collision_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 0)
            (fun _ w => decide (w.length ≤ 2)) (fun _ _ _ => [true])
            (fun _ _ => [false, true]) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        Game.WithinQueries (fun _ _ => 1 / 2) :=
  not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb
    (seed := fun _ => BitString.sampleList 0) (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ _ _ => [true]) (outLen := fun _ => 2)
    (F := fun _ _ => [false, true]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true])
    (p := 1) (n := 2) (r := 2)
    (by decide) (by decide) (by decide) (by simp)
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 2 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Probabilistic `50%` (`1`-bit seed) collision break refuting `Game.IndistinguishableWithin` over
`Game.WithinQueries` below `1 / 2 - 1 / 4 = 1 / 4`. -/
private theorem test_randomizedPrecomposition_seedCollision_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 1)
            (fun _ w => decide (w.length ≤ 2))
            (fun _ key x => if key == [false] then [true] else x)
            (fun _ _ => [false, true]) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        Game.WithinQueries (fun _ _ => 1 / 8) := by
  have hprob : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ ((ProbComp.eval (BitString.sampleList 1)).map fun key =>
      decide ((if key == [false] then [true] else [false]) =
        if key == [false] then [true] else [true])) true := by
    rw [BitString.eval_sampleList, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ [false])
    rw [BitString.uniformList_apply]
    norm_num
  exact not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb
    (seed := fun _ => BitString.sampleList 1) (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ key x => if key == [false] then [true] else x) (outLen := fun _ => 2)
    (F := fun _ _ => [false, true]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true])
    (p := 1 / 2) (n := 2) (r := 2)
    (by decide) (by decide) (by decide) hprob
    (isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ 2 [])
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

end CslibFrontierTests.Crypto.ConcretePrfPrecompRandomizedPrefixFree
