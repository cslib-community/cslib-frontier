/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DictionarySearch
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Concrete Query Bounds and Tightness for Dictionary Search

Resource-indexed concrete `Game.SuccWithin` bounds, query-count sharpness, batch-query separation,
and random-oracle inversion upper bounds built on
`CslibFrontier.Crypto.Computational.DictionarySearch`:

1. **Deterministic/weak-secret dictionary search (`dictionaryOracleInversionGame`):**
   - `dictionaryOracleInverter` lifts `dictionaryPreimageSearch` into a query-bounded oracle
     adversary satisfying `WithinDictQueries n q` for `q ≥ (D n).length`, achieving winning
     probability at least `(μ n).toOuterMeasure {pw | pw ∈ D n}`.
   - `not_dictionaryOracleInversionGame_succWithin_lt` refutes any `Game.SuccWithin` bound below
     `μ {pw | pw ∈ D n}` under arbitrary resource predicate `Within` admitting
     `dictionaryOracleInverter`.
   - `not_withinDictQueries_dictionaryOracleInverter_of_lt` shows exact query-budget sharpness
     (`q < (D n).length` is impossible when `Nontrivial (Y n)`).
   - `dictionaryBatchQueries_separation` compares `D.length` batch table construction against
     `F.length * D.length` separate searches and component `< D.length` lower bounds.
2. **Random-oracle inversion upper bound (`roDictInversionGame`):**
   - Against a uniform random oracle `H ← uniformOfFintype (X n → Y n)` and input distribution
     `μ n` with per-input mass at most `B_x n`, any `q`-query adversary `WithinDictQueries n q A`
     succeeds with probability at most
     `((q + 1 : ℕ) : ℝ≥0) * B_x n + ((q + 1 : ℕ) : ℝ≥0) / |Y n|`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Query-bounded oracle dictionary inversion and exact `|D|` sharpness -/

section DeterministicOracle

/-- Oracle-evaluated inversion game for weak-secret family `μ`, hash family `H`, derived input
`input`, and deterministic oracle adversary `A`. -/
@[expose] noncomputable def dictionaryOracleInversionGame {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n)) (n : ℕ) : Game :=
  inversionExperiment (μ n) (fun pw => H n (input n pw))
    (fun vk => PMF.pure ((A n vk).evalPure (H n)))

/-- At parameter `n`, every challenge query `vk` of oracle adversary `A` uses at most `q` oracle
queries on every execution path. -/
@[expose] def WithinDictQueries {P X Y : ℕ → Type}
    (n q : ℕ) (A : ∀ k, Y k → OracleComp (fun _ : X k => Y k) (P k)) : Prop :=
  ∀ vk : Y n, (A n vk).IsQueryBounded q

/-- Preimage dictionary search lifted to a query-bounded oracle inverter returning `default` on
`none`. -/
@[expose] def dictionaryOracleInverter {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) (n : ℕ) (vk : Y n) :
    OracleComp (fun _ : X n => Y n) (P n) :=
  (Option.getD · default) <$> dictionaryPreimageSearch (input n) vk (D n)

/-- `dictionaryOracleInverter` fits inside any query budget `q ≥ (D n).length`. -/
theorem withinDictQueries_dictionaryOracleInverter {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) (n q : ℕ) (hq : (D n).length ≤ q) :
    WithinDictQueries n q (dictionaryOracleInverter (Y := Y) input D) := fun vk =>
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_dictionarySearch (input n) (fun y => decide (y = vk)) (D n))).mono hq

/-- Whenever `Y n` is nontrivial, no budget `q < (D n).length` bounds `dictionaryOracleInverter`. -/
theorem not_withinDictQueries_dictionaryOracleInverter_of_lt {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)] [∀ n, Nontrivial (Y n)]
    (input : ∀ n, P n → X n) (D : ∀ n, List (P n)) {n q : ℕ} (hq : q < (D n).length) :
    ¬ WithinDictQueries n q (dictionaryOracleInverter (Y := Y) input D) := by
  intro hw
  obtain ⟨vk, y₀, hne⟩ := exists_pair_ne (Y n)
  have hqb : (dictionaryPreimageSearch (input n) vk (D n)).IsQueryBounded q :=
    (OracleComp.isCostBounded_map_iff (cost := fun _ => 1) (Option.getD · default)
      (dictionaryPreimageSearch (input n) vk (D n)) q).mp (hw vk)
  exact not_isQueryBounded_dictionarySearch (y₀ := y₀) (decide_eq_false hne.symm) hq hqb

/-- `dictionaryOracleInverter` wins `dictionaryOracleInversionGame` with probability at least
`(μ n).toOuterMeasure {pw | pw ∈ D n}`. -/
theorem succProbability_dictionaryOracleInversionGame_ge {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n)
    (D : ∀ n, List (P n)) (n : ℕ) :
    ((μ n).toOuterMeasure {pw | pw ∈ D n}).toNNReal ≤
      Game.succProbability
        (dictionaryOracleInversionGame μ H input (dictionaryOracleInverter input D) n) := by
  have hfun : (fun vk => PMF.pure ((dictionaryOracleInverter input D n vk).evalPure (H n))) =
      dictionaryInverter (H n) (input n) (D n) := by
    funext vk
    simp [dictionaryOracleInverter, OracleComp.evalPure_map, dictionaryInverter_apply]
  have hle := le_inversionExperiment_dictionaryInverter (μ n) (H n) (input n) (D n)
  rw [← hfun] at hle
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- Any `Game.SuccWithin` bound on `dictionaryOracleInversionGame` admitting
`dictionaryOracleInverter input D` at `(n, r)` cannot fall below `μ {pw | pw ∈ D n}`. -/
theorem not_dictionaryOracleInversionGame_succWithin_lt {P X Y : ℕ → Type} {Resource : Type*}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n) (D : ∀ n, List (P n))
    (Within : ℕ → Resource → (∀ k, Y k → OracleComp (fun _ : X k => Y k) (P k)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r (dictionaryOracleInverter input D))
    (hε : ε n r < ((μ n).toOuterMeasure {pw | pw ∈ D n}).toNNReal) :
    ¬ Game.SuccWithin (dictionaryOracleInversionGame μ H input) Within ε := by
  intro hsucc
  have hle := (succProbability_dictionaryOracleInversionGame_ge μ H input D n).trans
    (hsucc n r (dictionaryOracleInverter input D) hw)
  exact absurd (hle.trans_lt hε) (lt_irrefl _)

/-- Specialization to `WithinDictQueries`: for any query budget `q ≥ (D n).length`, no concrete
`Game.SuccWithin` bound below `μ {pw | pw ∈ D n}` holds. -/
theorem not_dictionaryOracleInversionGame_withinDictQueries_lt {P X Y : ℕ → Type}
    [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (P n)]
    (μ : ∀ n, PMF (P n)) (H : ∀ n, X n → Y n) (input : ∀ n, P n → X n) (D : ∀ n, List (P n))
    (ε : ℕ → ℕ → ℝ≥0) (n q : ℕ) (hq : (D n).length ≤ q)
    (hε : ε n q < ((μ n).toOuterMeasure {pw | pw ∈ D n}).toNNReal) :
    ¬ Game.SuccWithin (dictionaryOracleInversionGame μ H input) WithinDictQueries ε :=
  not_dictionaryOracleInversionGame_succWithin_lt μ H input D WithinDictQueries ε n q
    (withinDictQueries_dictionaryOracleInverter input D n q hq) hε

/-- Concrete batch-search query comparison (`(18.3)` vs separate `(18.1)` searches):
`dictionaryBatchSearch` requires at most `D.length` queries regardless of `F₁.length`, separate
preimage searches require at most `F₂.length * D.length` queries, and each individual preimage
search fails any budget below `D.length` whenever `Y` is nontrivial. -/
theorem dictionaryBatchQueries_separation {P X Y E : Type} [DecidableEq Y] [Nontrivial Y]
    (input : P → X) (D : List P) (inputOf : E → P → X) (vkOf : E → Y)
    (F₁ : List Y) (F₂ : List E) :
    OracleComp.IsQueryBounded (dictionaryBatchSearch input D F₁) D.length ∧
      OracleComp.IsQueryBounded (F₂.mapM fun e => dictionaryPreimageSearch (inputOf e) (vkOf e) D)
        (F₂.length * D.length) ∧
      (∀ e : E, ∀ q < D.length,
        ¬ OracleComp.IsQueryBounded (dictionaryPreimageSearch (inputOf e) (vkOf e) D) q) := by
  refine ⟨isQueryBounded_dictionaryBatchSearch input D F₁,
    isQueryBounded_mapM_dictionaryPreimageSearch D inputOf vkOf F₂, fun e q hq => ?_⟩
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let ybad : Y := if vkOf e = y₀ then y₁ else y₀
  have hybad : decide (ybad = vkOf e) = false := by
    by_cases hvk : vkOf e = y₀
    · simp [ybad, hvk, hy.symm]
    · simp [ybad, hvk, Ne.symm hvk]
  exact not_isQueryBounded_dictionarySearch (y₀ := ybad) hybad hq

end DeterministicOracle

/-! ### Random-oracle `q`-query inversion upper bound (`Game.SuccWithin`) -/

section RandomOracleBound

/-- Random-oracle inversion game: draw a uniform hash function `H ← uniformOfFintype (X n → Y n)`
and challenge oracle adversary `A n` against weak-secret distribution `μ n`. -/
@[expose] noncomputable def roDictInversionGame {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n)) (n : ℕ) : Game :=
  (uniformOfFintype (X n → Y n)).bind fun H =>
    inversionExperiment (μ n) (fun pw => H (input n pw))
      (fun vk => PMF.pure ((A n vk).evalPure H))

/-- Deterministic list of queries issued by `prog.evalPure H`. -/
private def evalPureQueries {X Y α : Type} (H : X → Y) :
    OracleComp (fun _ : X => Y) α → List X
  | .pure _ => []
  | .liftBind q cont => q :: evalPureQueries H (cont (H q))

private theorem evalPureQueries_query_bind {X Y α : Type} (H : X → Y)
    (q₀ : X) (cont : Y → OracleComp (fun _ : X => Y) α) :
    evalPureQueries H (OracleComp.query q₀ >>= cont) =
      q₀ :: evalPureQueries H (cont (H q₀)) := rfl

private theorem evalPureQueries_length_le {X Y α : Type} (H : X → Y)
    {prog : OracleComp (fun _ : X => Y) α} {q : ℕ} (hq : prog.IsQueryBounded q) :
    (evalPureQueries H prog).length ≤ q := by
  induction hq with
  | pure _ _ => exact Nat.zero_le _
  | liftBind q₀ cont n _ ih =>
    rw [evalPureQueries_query_bind, List.length_cons]
    exact Nat.succ_le_succ (ih (H q₀))

private theorem evalPure_update_eq_of_notMem {X Y α : Type} [DecidableEq X]
    (H : X → Y) (x₀ : X) (y₀ : Y) (prog : OracleComp (fun _ : X => Y) α) :
    x₀ ∉ evalPureQueries H prog →
      prog.evalPure (Function.update H x₀ y₀) = prog.evalPure H := by
  induction prog using OracleComp.induction with
  | pure _ => intro _; rfl
  | query_bind q₀ cont ih =>
    intro hnot
    change x₀ ∉ evalPureQueries H (OracleComp.query q₀ >>= cont) at hnot
    change OracleComp.evalPure (Function.update H x₀ y₀) (OracleComp.query q₀ >>= cont) =
      OracleComp.evalPure H (OracleComp.query q₀ >>= cont)
    rw [evalPureQueries_query_bind, List.mem_cons, not_or] at hnot
    simp only [OracleComp.evalPure_bind, OracleComp.evalPure_query]
    rw [Function.update_of_ne (fun h => hnot.1 h.symm)]
    exact ih (H q₀) hnot.2

private theorem toOuterMeasure_map_mem_list_le {P X : Type}
    (μ : PMF P) (input : P → X) {B : ℝ≥0}
    (hB : ∀ x, μ.toOuterMeasure {pw | input pw = x} ≤ B) (L : List X) :
    μ.toOuterMeasure {pw | input pw ∈ L} ≤ (L.length : ℝ≥0∞) * B := by
  induction L with
  | nil =>
    simp only [List.not_mem_nil, List.length_nil, Nat.cast_zero, zero_mul]
    rw [PMF.toOuterMeasure_apply]
    simp
  | cons x xs ih =>
    have hsub : {pw | input pw ∈ x :: xs} ⊆
        {pw | input pw = x} ∪ {pw | input pw ∈ xs} := fun pw hp => by
      simpa only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union] using hp
    calc μ.toOuterMeasure {pw | input pw ∈ x :: xs}
        ≤ μ.toOuterMeasure ({pw | input pw = x} ∪ {pw | input pw ∈ xs}) :=
          μ.toOuterMeasure.mono hsub
      _ ≤ μ.toOuterMeasure {pw | input pw = x} + μ.toOuterMeasure {pw | input pw ∈ xs} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ B + (xs.length : ℝ≥0∞) * B := add_le_add (hB x) ih
      _ = ((x :: xs).length : ℝ≥0∞) * B := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

private theorem interpret_answer_none_hit_le {Y : Type} [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (y₀ : Y) (n : ℕ) (f : Y → ℝ≥0∞)
    (hf : ∀ v : Y, f v ≤ if v = y₀ then 1 else (n : ℝ≥0∞) / Fintype.card Y) :
    (∑' v : Y, (uniformOfFintype Y) v * f v) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  have hsingle : (uniformOfFintype Y) y₀ * 1 =
      ∑' v : Y, if v = y₀ then (uniformOfFintype Y) y₀ * 1 else 0 :=
    (tsum_ite_eq y₀ fun _ => (uniformOfFintype Y) y₀ * 1).symm
  calc ∑' v : Y, (uniformOfFintype Y) v * f v
      ≤ ∑' v : Y, (uniformOfFintype Y) v *
          (if v = y₀ then (1 : ℝ≥0∞) else (n : ℝ≥0∞) / Fintype.card Y) :=
        tsum_le_tsum fun v => mul_le_mul_of_nonneg_left (hf v) zero_le
    _ ≤ ((uniformOfFintype Y) y₀ * 1) +
          (∑' v : Y, (uniformOfFintype Y) v * ((n : ℝ≥0∞) / Fintype.card Y)) := by
        rw [hsingle, ← tsum_add]
        refine tsum_le_tsum fun v => ?_
        by_cases hv : v = y₀
        · subst hv; simp
        · simp [hv]
    _ = ((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        simp only [uniformOfFintype_apply, mul_one, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, add_comm]

private theorem interpret_answer_hit_target_le {X Y α : Type} [DecidableEq X]
    [Fintype Y] [Nonempty Y] (y₀ : Y) (prog : OracleComp (fun _ : X => Y) α) (q : ℕ)
    (hq : prog.IsQueryBounded q) (c : RandomOracle.Cache (fun _ : X => Y))
    (hc : ∀ x, c x ≠ some y₀) :
    PMF.toOuterMeasure
      ((OracleComp.interpret (RandomOracle.answer (fun _ : X => uniformOfFintype Y)) prog).run c)
      {z | ∃ x, z.2 x = some y₀} ≤
        (q : ℝ≥0∞) / Fintype.card Y := by
  classical
  induction hq generalizing c with
  | pure a n =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure]
    simp [PMF.toOuterMeasure_pure_apply, hc]
  | liftBind q₀ cont n _ ih =>
    have hrun : (OracleComp.interpret (RandomOracle.answer fun _ : X => uniformOfFintype Y)
        (OracleComp.query q₀ >>= cont)).run c =
        (RandomOracle.answer (fun _ => uniformOfFintype Y) q₀ c).bind fun ans =>
          (OracleComp.interpret (RandomOracle.answer fun _ => uniformOfFintype Y)
            (cont ans.1)).run ans.2 := by
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      rfl
    rw [hrun, PMF.toOuterMeasure_bind_apply]
    cases hc0 : c q₀ with
    | some v =>
      rw [RandomOracle.answer_of_some _ c q₀ v hc0, tsum_eq_single (v, c)]
      · simp only [PMF.pure_apply, ↓reduceIte, one_mul]
        exact (ih v c hc).trans (by gcongr; omega)
      · intro b hb; simp [PMF.pure_apply, hb]
    | none =>
      rw [RandomOracle.answer_of_none _ c q₀ hc0, ← PMF.toOuterMeasure_bind_apply, PMF.bind_map,
        PMF.toOuterMeasure_bind_apply]
      dsimp only [Function.comp_def]
      refine interpret_answer_none_hit_le y₀ n _ fun v => ?_
      split_ifs with hv
      · exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
      · refine ih v (Function.update c q₀ (some v)) fun x => ?_
        rcases eq_or_ne x q₀ with rfl | hne
        · simp [Function.update_self, hv]
        · simp [Function.update_of_ne hne, hc x]

private theorem complete_hit_target_le {P X Y : Type} [Fintype X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (input : P → X) (y₀ : Y)
    (z : P × RandomOracle.Cache (fun _ : X => Y)) :
    ((RandomOracle.complete (fun _ => uniformOfFintype Y) z.2).map
        fun H => decide (H (input z.1) = y₀)) true ≤
      if (∃ x, z.2 x = some y₀) then 1 else (1 : ℝ≥0∞) / Fintype.card Y := by
  rcases Classical.em (∃ x, z.2 x = some y₀) with hz | hz
  · simp only [hz, ↓reduceIte]
    exact PMF.coe_le_one _ _
  · simp only [hz, ↓reduceIte]
    push Not at hz
    rw [PMF.map_apply, RandomOracle.complete]
    cases hcz : z.2 (input z.1) with
    | some v =>
      have hv : v ≠ y₀ := by simpa [hcz] using hz (input z.1)
      refine le_trans (le_of_eq ?_) zero_le
      rw [tsum_eq_zero_iff]
      intro H
      by_cases hH : H (input z.1) = y₀
      · have hfac : ((z.2 (input z.1)).elim (uniformOfFintype Y) PMF.pure)
            (H (input z.1)) = 0 := by
          rw [hcz, hH, Option.elim_some, PMF.pure_apply]
          simpa using hv.symm
        have hpi : (PMF.pi fun q =>
            (z.2 q).elim (uniformOfFintype Y) PMF.pure) H = 0 := by
          rw [PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ (input z.1)) hfac
        simp [hpi]
      · simp [hH]
    | none =>
      have hproj := PMF.pi_map_eval
        (fun x => (z.2 x).elim (uniformOfFintype Y) PMF.pure) (input z.1)
      have hval := congrArg (· y₀) hproj
      rw [hcz, Option.elim_none, PMF.map_apply] at hval
      refine le_trans (le_of_eq (tsum_congr fun H => ?_))
        (hval.le.trans (by rw [uniformOfFintype_apply, one_div]))
      by_cases h : H (input z.1) = y₀
      · simp [h]
      · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte]
        exact (ite_eq_right_iff.mpr fun h' => absurd h'.symm h).symm

private theorem interpret_pure_eq_evalPure {X Y α : Type}
    (H : X → Y) (prog : OracleComp (fun _ : X => Y) α) :
    OracleComp.interpret (fun q => PMF.pure (H q)) prog = PMF.pure (prog.evalPure H) := by
  induction prog using OracleComp.induction with
  | pure _ => rfl
  | query_bind q₀ cont ih =>
    change OracleComp.interpret (fun q => PMF.pure (H q)) (OracleComp.query q₀ >>= cont) =
      PMF.pure ((OracleComp.query q₀ >>= cont).evalPure H)
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind,
      OracleComp.evalPure_bind, OracleComp.evalPure_query]
    exact ih (H q₀)

private theorem eager_evalPure_eq_run_complete {P X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (input : P → X) (y₀ : Y)
    (prog : OracleComp (fun _ : X => Y) P) :
    (uniformOfFintype (X → Y)).bind
        (fun H => PMF.pure (decide (H (input (prog.evalPure H)) = y₀))) =
      ((OracleComp.interpret (RandomOracle.answer fun _ : X => uniformOfFintype Y) prog).run
          (fun _ => none)).bind
        fun z => (RandomOracle.complete (fun _ : X => uniformOfFintype Y) z.2).map
          fun H => decide (H (input z.1) = y₀) := by
  let d : X → PMF Y := fun _ => uniformOfFintype Y
  have hcomp := RandomOracle.run_interpret_answer_complete d prog (fun _ => none)
  have hproj := congrArg (PMF.map fun (p : P × (X → Y)) =>
    decide (p.2 (input p.1) = y₀)) hcomp
  simp only [RandomOracle.complete_empty, PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.monad_bind_eq_bind] at hproj
  simpa only [interpret_pure_eq_evalPure _ prog, PMF.pure_map, Function.comp_def, d,
    PMF.pi_uniformOfFintype] using hproj.symm

private theorem eager_evalPure_hit_target_le {P X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (input : P → X) (y₀ : Y)
    (prog : OracleComp (fun _ : X => Y) P) (q : ℕ) (hq : prog.IsQueryBounded q) :
    ((uniformOfFintype (X → Y)).map fun H => decide (H (input (prog.evalPure H)) = y₀)) true ≤
      ((q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  let d : X → PMF Y := fun _ => uniformOfFintype Y
  change ((uniformOfFintype (X → Y)).bind fun H =>
      PMF.pure (decide (H (input (prog.evalPure H)) = y₀))) true ≤ _
  rw [eager_evalPure_eq_run_complete input y₀ prog, PMF.bind_apply]
  calc ∑' z : P × RandomOracle.Cache (fun _ : X => Y),
          ((OracleComp.interpret (RandomOracle.answer d) prog).run (fun _ => none)) z *
            ((RandomOracle.complete d z.2).map fun H => decide (H (input z.1) = y₀)) true
      ≤ ∑' z : P × RandomOracle.Cache (fun _ : X => Y),
          ((OracleComp.interpret (RandomOracle.answer d) prog).run (fun _ => none)) z *
            (if (∃ x, z.2 x = some y₀) then 1 else (1 : ℝ≥0∞) / Fintype.card Y) :=
        tsum_le_tsum fun z => mul_le_mul_of_nonneg_left (complete_hit_target_le input y₀ z) zero_le
    _ ≤ PMF.toOuterMeasure
          ((OracleComp.interpret (RandomOracle.answer d) prog).run (fun _ => none))
          {z | ∃ x, z.2 x = some y₀} + (1 : ℝ≥0∞) / Fintype.card Y := by
        have hadd : ∀ z : P × RandomOracle.Cache (fun _ : X => Y),
            ((OracleComp.interpret (RandomOracle.answer d) prog).run (fun _ => none)) z *
              (if (∃ x, z.2 x = some y₀) then 1 else (1 : ℝ≥0∞) / Fintype.card Y) ≤
            (if (∃ x, z.2 x = some y₀) then
              ((OracleComp.interpret (RandomOracle.answer d) prog).run (fun _ => none)) z else 0) +
              ((OracleComp.interpret (RandomOracle.answer d) prog).run (fun _ => none)) z *
                ((1 : ℝ≥0∞) / Fintype.card Y) := fun z => by split_ifs <;> simp
        refine (tsum_le_tsum hadd).trans ?_
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
        gcongr with a
        by_cases ha : ∃ x, a.2 x = some y₀ <;> simp [ha]
    _ ≤ (q : ℝ≥0∞) / Fintype.card Y + (1 : ℝ≥0∞) / Fintype.card Y := by
        gcongr
        exact interpret_answer_hit_target_le y₀ prog q hq (fun _ => none) (fun _ => by simp)
    _ = ((q + 1 : ℕ) : ℝ≥0∞) / Fintype.card Y := by
        simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul]

private theorem roDictInversion_eq_adaptiveUpdate {P X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (μ : PMF P) (input : P → X) (A : Y → OracleComp (fun _ : X => Y) P) :
    (uniformOfFintype (X → Y)).bind (fun H =>
      inversionExperiment μ (fun pw => H (input pw)) (fun vk => PMF.pure ((A vk).evalPure H))) =
      (uniformOfFintype (X → Y)).bind fun H' =>
        (uniformOfFintype Y).bind fun y₀ =>
          μ.bind fun pw =>
            PMF.pure (Function.update H' (input pw) y₀
              (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀) := by
  have hcomm :
      (uniformOfFintype (X → Y)).bind (fun H =>
        inversionExperiment μ (fun pw => H (input pw)) (fun vk => PMF.pure ((A vk).evalPure H))) =
      μ.bind fun pw => (uniformOfFintype (X → Y)).bind fun H =>
        PMF.pure (H (input ((A (H (input pw))).evalPure H)) == H (input pw)) := by
    rw [PMF.bind_comm]
    congr 1 with pw : 1
    simp only [inversionExperiment, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  rw [hcomm]
  have hstep : ∀ pw : P,
      ((uniformOfFintype (X → Y)).bind fun H =>
        PMF.pure (H (input ((A (H (input pw))).evalPure H)) == H (input pw))) =
      ((uniformOfFintype (X → Y)).bind fun H' =>
        (uniformOfFintype Y).bind fun y₀ =>
          PMF.pure (Function.update H' (input pw) y₀
            (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀)) := fun pw => by
    rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => input pw) (fun _ _ => rfl)]
    congr 1 with H' : 1
    congr 1 with y₀ : 1
    simp [Function.update_self]
  simp_rw [hstep]
  rw [PMF.bind_comm]
  congr 1 with H' : 1
  rw [PMF.bind_comm]

private theorem roDictInversion_pointwise_hit_le {P X Y : Type} [DecidableEq X] [DecidableEq Y]
    (μ : PMF P) (input : P → X) (A : Y → OracleComp (fun _ : X => Y) P)
    {q : ℕ} {B_x : ℝ≥0} (hB : ∀ x, μ.toOuterMeasure {pw | input pw = x} ≤ B_x)
    (hw : ∀ y₀, (A y₀).IsQueryBounded q) (H' : X → Y) (y₀ : Y) :
    (μ.bind fun pw => PMF.pure (Function.update H' (input pw) y₀
        (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀)) true ≤
      (((q + 1 : ℕ) : ℝ≥0∞) * B_x) +
        if H' (input ((A y₀).evalPure H')) = y₀ then 1 else 0 := by
  let L : List X := evalPureQueries H' (A y₀)
  let w' : P := (A y₀).evalPure H'
  have hL : (input w' :: L).length ≤ q + 1 :=
    Nat.succ_le_succ (evalPureQueries_length_le H' (hw y₀))
  have hsub :
      μ.toOuterMeasure {pw | Function.update H' (input pw) y₀
          (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀} ≤
        μ.toOuterMeasure {pw | input pw ∈ input w' :: L} +
          if H' (input w') = y₀ then 1 else 0 := by
    by_cases hhit : H' (input w') = y₀
    · simp only [hhit, ↓reduceIte]
      exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans le_add_self
    · simp only [hhit, ↓reduceIte, add_zero]
      refine μ.toOuterMeasure.mono fun pw hpw => ?_
      by_contra hnot
      simp only [List.mem_cons, Set.mem_ofPred_eq, not_or] at hnot
      have heval : (A y₀).evalPure (Function.update H' (input pw) y₀) = w' :=
        evalPure_update_eq_of_notMem H' (input pw) y₀ (A y₀) hnot.2
      simp only [Set.mem_ofPred_eq, beq_iff_eq] at hpw
      rw [heval, Function.update_of_ne (fun h => hnot.1 h.symm)] at hpw
      exact hhit hpw
  rw [PMF.bind_apply]
  have hmeas : ∑' pw : P, μ pw * (PMF.pure (Function.update H' (input pw) y₀
      (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀)) true =
      μ.toOuterMeasure {pw | Function.update H' (input pw) y₀
        (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) == y₀} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun pw => ?_
    by_cases hcond : Function.update H' (input pw) y₀
        (input ((A y₀).evalPure (Function.update H' (input pw) y₀))) = y₀ <;>
      simp [hcond]
  rw [hmeas]
  refine hsub.trans (add_le_add ?_ le_rfl)
  refine (toOuterMeasure_map_mem_list_le μ input hB (input w' :: L)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le

private theorem roDictInversion_sum_rhs_eq {P X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (input : P → X) (A : Y → OracleComp (fun _ : X => Y) P) (c : ℝ≥0∞) :
    (∑' H' : X → Y, (uniformOfFintype (X → Y)) H' *
        ∑' y₀ : Y, (uniformOfFintype Y) y₀ *
          (c + if H' (input ((A y₀).evalPure H')) = y₀ then (1 : ℝ≥0∞) else 0)) =
      c + ∑' y₀ : Y, (uniformOfFintype Y) y₀ *
        ((uniformOfFintype (X → Y)).map fun H' =>
          decide (H' (input ((A y₀).evalPure H')) = y₀)) true := by
  have h1 : ∀ H' : X → Y,
      (∑' y₀ : Y, (uniformOfFintype Y) y₀ *
        (c + if H' (input ((A y₀).evalPure H')) = y₀ then (1 : ℝ≥0∞) else 0)) =
      c + ∑' y₀ : Y, (uniformOfFintype Y) y₀ *
        (if H' (input ((A y₀).evalPure H')) = y₀ then (1 : ℝ≥0∞) else 0) := fun H' => by
    simp_rw [mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [h1, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y₀ => ?_
  rw [PMF.map_apply]
  have hpull : ∀ H' : X → Y,
      (uniformOfFintype (X → Y)) H' * ((uniformOfFintype Y) y₀ *
        (if H' (input ((A y₀).evalPure H')) = y₀ then (1 : ℝ≥0∞) else 0)) =
      (uniformOfFintype Y) y₀ *
        (if true = decide (H' (input ((A y₀).evalPure H')) = y₀) then
          (uniformOfFintype (X → Y)) H' else 0) := fun H' => by
    by_cases hH : H' (input ((A y₀).evalPure H')) = y₀ <;> simp [hH, mul_comm]
  simp_rw [hpull]
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun H' => by
    by_cases hc : true = decide (H' (input ((A y₀).evalPure H')) = y₀) <;> simp [hc]

/-- Random-oracle inversion bound: against a uniform random function
`H ← uniformOfFintype (X n → Y n)` and input distribution `μ n` whose per-input collision
probability `(μ n).toOuterMeasure {pw | input n pw = x}` is at most `B_x`, any `q`-query
adversary `WithinDictQueries n q A` succeeds in `roDictInversionGame` with probability at most
`((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / |Y n|`. -/
theorem succProbability_roDictInversionGame_le {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n)
    (A : ∀ n, Y n → OracleComp (fun _ : X n => Y n) (P n))
    (n q : ℕ) (B_x : ℝ≥0)
    (hB : ∀ x : X n, (μ n).toOuterMeasure {pw | input n pw = x} ≤ B_x)
    (hw : WithinDictQueries n q A) :
    Game.succProbability (roDictInversionGame μ input A n) ≤
      ((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0) := by
  have hrhs : (roDictInversionGame μ input A n) true ≤
      ((((q + 1 : ℕ) : ℝ≥0) * B_x + ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0) : ℝ≥0) :
        ℝ≥0∞) := by
    rw [roDictInversionGame, roDictInversion_eq_adaptiveUpdate (μ n) (input n) (A n),
      PMF.bind_apply]
    simp only [PMF.bind_apply]
    calc ∑' H' : X n → Y n, (uniformOfFintype (X n → Y n)) H' *
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ * _
        ≤ ∑' H' : X n → Y n, (uniformOfFintype (X n → Y n)) H' *
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ *
              ((((q + 1 : ℕ) : ℝ≥0∞) * B_x) +
                if H' (input n ((A n y₀).evalPure H')) = y₀ then 1 else 0) :=
          tsum_le_tsum fun H' => mul_le_mul_of_nonneg_left (tsum_le_tsum fun y₀ =>
            mul_le_mul_of_nonneg_left
              (roDictInversion_pointwise_hit_le (μ n) (input n) (A n) hB hw H' y₀) zero_le) zero_le
      _ = ((q + 1 : ℕ) : ℝ≥0∞) * B_x +
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ *
              ((uniformOfFintype (X n → Y n)).map fun H' =>
                decide (H' (input n ((A n y₀).evalPure H')) = y₀)) true :=
          roDictInversion_sum_rhs_eq (input n) (A n) (((q + 1 : ℕ) : ℝ≥0∞) * B_x)
      _ ≤ ((q + 1 : ℕ) : ℝ≥0∞) * B_x +
            ∑' y₀ : Y n, (uniformOfFintype (Y n)) y₀ *
              (((q + 1 : ℕ) : ℝ≥0∞) / Fintype.card (Y n)) := by
          gcongr with y₀
          exact eager_evalPure_hit_target_le (input n) y₀ (A n y₀) q (hw y₀)
      _ = ((((q + 1 : ℕ) : ℝ≥0) * B_x +
            ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          simp [ENNReal.coe_div, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hrhs).trans_eq (ENNReal.toNNReal_coe _)

/-- Random-oracle inversion upper bound in `Game.SuccWithin` over `WithinDictQueries`. -/
theorem roDictInversionGame_succWithin {P X Y : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (μ : ∀ n, PMF (P n)) (input : ∀ n, P n → X n) (B_x : ℕ → ℝ≥0)
    (hB : ∀ n, ∀ x : X n, (μ n).toOuterMeasure {pw | input n pw = x} ≤ B_x n) :
    Game.SuccWithin (roDictInversionGame (P := P) (X := X) (Y := Y) μ input)
      (WithinDictQueries (P := P) (X := X) (Y := Y))
      (fun n q => ((q + 1 : ℕ) : ℝ≥0) * B_x n +
        ((q + 1 : ℕ) : ℝ≥0) / (Fintype.card (Y n) : ℝ≥0)) :=
  fun n q _ hw => succProbability_roDictInversionGame_le μ input _ n q (B_x n) (hB n) hw

end RandomOracleBound

end Cslib.Crypto
