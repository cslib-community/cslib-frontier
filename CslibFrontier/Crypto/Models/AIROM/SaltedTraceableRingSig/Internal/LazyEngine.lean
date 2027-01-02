/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Lazy-Planting and Fresh-Miss Latch Engine for Salted TRS

Internal helper module (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
providing single-point lazy planting (`lazyPlantOracle`, `bind_lazyPlant_eq_memoize`), the adaptive
`memoize` fresh-miss latch (`memoizeFreshLatch`, `prob_memoizeFreshLatch_le`,
`runWith_memoizeFreshLatch_map_drop`, `mem_support_memoizeFreshLatch_inv`,
`prob_memoize_le_of_latch_flag`), and lookup monotonicity (`mem_support_memoize_lookup_mono`).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private theorem runWith_qbind_inl {Query State α : Type} {spec : Query → Type}
    (oracle : (q : Query) → State → PMF (spec q × State)) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec α) (s : State) :
    ProbOracleComp.runWith oracle (OracleComp.query (Sum.inl m) >>= cont) s =
      (PMF.uniformOfFintype (Fin (m + 1))).bind fun i =>
        ProbOracleComp.runWith oracle (cont i) s := by
  have heq : (OracleComp.query (Sum.inl m) >>= cont : ProbOracleComp spec α) =
      ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := rfl
  rw [heq, ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin]

private theorem runWith_qbind_inr {Query State α : Type} {spec : Query → Type}
    (oracle : (q : Query) → State → PMF (spec q × State)) (q : Query)
    (cont : spec q → ProbOracleComp spec α) (s : State) :
    ProbOracleComp.runWith oracle (OracleComp.query (Sum.inr q) >>= cont) s =
      (oracle q s).bind fun x => ProbOracleComp.runWith oracle (cont x.1) x.2 := by
  have heq : (OracleComp.query (Sum.inr q) >>= cont : ProbOracleComp spec α) =
      ProbOracleComp.query q >>= cont := rfl
  rw [heq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

/-! ### Single-Point Lazy Planting for `memoize` -/

section LazyPlant

/-- Lazy random oracle that answers the `idx`-th distinct query with the externally supplied value
`y`, and all other distinct queries with independent draws from `dist`. -/
@[expose] public noncomputable def lazyPlantOracle {K V : Type} [DecidableEq K]
    (dist : PMF V) (y : V) (idx : ℕ) : (k : K) → StateT (List (K × V)) PMF V :=
  fun k cache =>
    match cache.lookup k with
    | some v => PMF.pure (v, cache)
    | none =>
      if cache.length = idx then PMF.pure (y, (k, y) :: cache)
      else dist.map fun v => (v, (k, v) :: cache)

private theorem runWith_lazyPlant_of_gt {K V α : Type} [DecidableEq K] (dist : PMF V) (y : V)
    (idx : ℕ) (prog : ProbOracleComp (fun _ : K => V) α) :
    ∀ (cache : List (K × V)), idx < cache.length →
      ProbOracleComp.runWith (lazyPlantOracle dist y idx) prog cache =
        ProbOracleComp.runWith (memoize fun _ : K => dist) prog cache := by
  induction prog using OracleComp.induction with
  | pure _ => intro _ _; rfl
  | query_bind r cont ih =>
    intro cache hgt
    cases r with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl, runWith_qbind_inl, runWith_qbind_inl]
      exact congrArg _ (funext fun i => ih i cache hgt)
    | inr k =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr k)) cont =
        OracleComp.query (Sum.inr k) >>= cont from rfl, runWith_qbind_inr, runWith_qbind_inr]
      cases hl : cache.lookup k with
      | some v =>
        simp only [lazyPlantOracle, hl, memoize_of_some _ _ _ _ hl, pmf_norm]
        exact ih v cache hgt
      | none =>
        simp only [lazyPlantOracle, hl, Nat.ne_of_gt hgt, ↓reduceIte, memoize_of_none _ _ _ hl,
          pmf_norm]
        exact congrArg _ (funext fun v => ih v ((k, v) :: cache) (by simp; omega))

/-- Sampling the planted value `y` from `dist` recovers `memoize` identically for every target
index `idx` and initial cache `cache`. -/
public theorem bind_lazyPlant_eq_memoize {K V α : Type} [DecidableEq K] (dist : PMF V) (idx : ℕ)
    (prog : ProbOracleComp (fun _ : K => V) α) :
    ∀ (cache : List (K × V)),
      (dist.bind fun y => ProbOracleComp.runWith (lazyPlantOracle dist y idx) prog cache) =
        ProbOracleComp.runWith (memoize fun _ : K => dist) prog cache := by
  induction prog using OracleComp.induction with
  | pure _ => intro _; simp [ProbOracleComp.runWith_pure]
  | query_bind r cont ih =>
    intro cache
    cases r with
    | inl m =>
      have hL : (dist.bind fun y => ProbOracleComp.runWith (lazyPlantOracle dist y idx)
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) cache) =
          dist.bind fun y => (PMF.uniformOfFintype (Fin (m + 1))).bind fun i =>
            ProbOracleComp.runWith (lazyPlantOracle dist y idx) (cont i) cache :=
        congrArg (dist.bind ·) (funext fun y => by
          rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
            OracleComp.query (Sum.inl m) >>= cont from rfl, runWith_qbind_inl])
      rw [hL, show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl, runWith_qbind_inl, PMF.bind_comm]
      exact congrArg _ (funext fun i => ih i cache)
    | inr k =>
      have hL : (dist.bind fun y => ProbOracleComp.runWith (lazyPlantOracle dist y idx)
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr k)) cont) cache) =
          dist.bind fun y => (lazyPlantOracle dist y idx k cache).bind fun x =>
            ProbOracleComp.runWith (lazyPlantOracle dist y idx) (cont x.1) x.2 :=
        congrArg (dist.bind ·) (funext fun y => by
          rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr k)) cont =
            OracleComp.query (Sum.inr k) >>= cont from rfl, runWith_qbind_inr])
      rw [hL, show PFunctor.FreeM.bind (OracleComp.query (Sum.inr k)) cont =
        OracleComp.query (Sum.inr k) >>= cont from rfl, runWith_qbind_inr]
      cases hl : cache.lookup k with
      | some v =>
        simp only [lazyPlantOracle, hl, memoize_of_some _ _ _ _ hl, pmf_norm]
        exact ih v cache
      | none =>
        by_cases heq : cache.length = idx
        · simp only [lazyPlantOracle, hl, heq, ↓reduceIte, memoize_of_none _ _ _ hl, pmf_norm]
          exact congrArg _ (funext fun y =>
            runWith_lazyPlant_of_gt dist y idx (cont y) ((k, y) :: cache) (by simp [heq]))
        · simp only [lazyPlantOracle, hl, heq, ↓reduceIte, memoize_of_none _ _ _ hl, pmf_norm]
          rw [PMF.bind_comm]
          exact congrArg _ (funext fun v => ih v ((k, v) :: cache))

end LazyPlant

/-! ### Adaptive `memoize` Fresh-Miss Latch Bound -/

section FreshLatch

/-- Lazy uniform random oracle wrapped with `OracleComp.withLatch` checking `bad` on every fresh
cache miss. -/
@[expose] public noncomputable def memoizeFreshLatch {K V : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (bad : List (K × V) → K → V → Bool) :
    (k : K) → StateT (List (K × V) × Bool) PMF V :=
  OracleComp.withLatch (memoize fun _ : K => PMF.uniformOfFintype V)
    (fun c k v _ => decide (c.lookup k = none) && bad c k v)

private theorem sum_inv_ite_le {V : Type} [Fintype V] [Nonempty V] (p : V → Bool) {d : ℝ}
    (hp : ((PMF.uniformOfFintype V).toOuterMeasure {v | p v = true}).toReal ≤ d) :
    ∑ v : V, (Fintype.card V : ℝ)⁻¹ * (if p v = true then (1 : ℝ) else 0) ≤ d := by
  have h1 : ((PMF.uniformOfFintype V).toOuterMeasure {v | p v = true}).toReal =
      (Fintype.card V : ℝ)⁻¹ * (({v : V | p v = true}.toFinset).card : ℝ) := by
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, mul_comm]
    exact congrArg ((Fintype.card V : ℝ)⁻¹ * ·)
      (congrArg Nat.cast (congrArg Finset.card (Finset.ext fun v => by simp)))
  rw [h1] at hp
  have hrew : ∑ v : V, (Fintype.card V : ℝ)⁻¹ * (if p v = true then (1 : ℝ) else 0) =
      (Fintype.card V : ℝ)⁻¹ * (({v : V | p v = true}.toFinset).card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole]
    exact congrArg ((Fintype.card V : ℝ)⁻¹ * ·)
      (congrArg Nat.cast (congrArg Finset.card (Finset.ext fun v => by simp)))
  rwa [hrew]

private theorem runWith_memoizeFreshLatch_step_none {K V α : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (bad : List (K × V) → K → V → Bool) {δ : ℕ → ℝ} (hδ0 : ∀ m, 0 ≤ δ m)
    {cache : List (K × V)} {k : K} (hl : cache.lookup k = none) {Q' : ℕ}
    (hstep : Pr[PMF.uniformOfFintype V, {v | bad cache k v = true}] ≤ δ cache.length)
    (cont : V → ProbOracleComp (fun _ : K => V) α)
    (ih : ∀ v, ((ProbOracleComp.runWith (memoizeFreshLatch bad) (cont v)
      ((k, v) :: cache, false)).map (fun | (_, (_, b)) => b) true).toReal ≤
      ∑ j ∈ Finset.range Q', δ (cache.length + 1 + j)) :
    ((ProbOracleComp.runWith (memoizeFreshLatch bad) (OracleComp.query (Sum.inr k) >>= cont)
      (cache, false)).map (fun | (_, (_, b)) => b) true).toReal ≤
      ∑ j ∈ Finset.range (Q' + 1), δ (cache.length + j) := by
  have hlhs : ((ProbOracleComp.runWith (memoizeFreshLatch bad)
        (OracleComp.query (Sum.inr k) >>= cont) (cache, false)).map
        (fun | (_, (_, b)) => b) true).toReal =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        ((ProbOracleComp.runWith (memoizeFreshLatch bad) (cont v)
          ((k, v) :: cache, bad cache k v)).map (fun | (_, (_, b)) => b) true).toReal := by
    rw [runWith_qbind_inr]
    change (((memoizeFreshLatch bad k (cache, false)).bind fun x =>
        ProbOracleComp.runWith (memoizeFreshLatch bad) (cont x.1) x.2).map
        (fun | (_, (_, b)) => b) true).toReal = _
    simp only [memoizeFreshLatch, OracleComp.withLatch_apply, memoize_of_none _ _ _ hl, hl,
      decide_true, Bool.true_and, Bool.false_or, pmf_norm, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [hlhs]
  have hpt (v : V) :
      ((ProbOracleComp.runWith (memoizeFreshLatch bad) (cont v)
        ((k, v) :: cache, bad cache k v)).map (fun | (_, (_, b)) => b) true).toReal ≤
        (if bad cache k v = true then (1 : ℝ) else 0) +
          ∑ j ∈ Finset.range Q', δ (cache.length + 1 + j) := by
    by_cases hb : bad cache k v = true
    · simp only [hb, ↓reduceIte]
      linarith [Probability.PMF.toReal_apply_le_one
        ((ProbOracleComp.runWith (memoizeFreshLatch bad) (cont v)
          ((k, v) :: cache, true)).map (fun | (_, (_, b)) => b)) true,
        Finset.sum_nonneg fun j (_ : j ∈ Finset.range Q') => hδ0 (cache.length + 1 + j)]
    · rw [Bool.eq_false_iff.mpr hb]
      simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using ih v
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt v) hinv_nn
  have hhit := sum_inv_ite_le (bad cache k) hstep
  rw [← Finset.mul_sum] at hhit
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hV] at hsum
  rw [Finset.sum_range_succ', Nat.add_zero]
  have hshift : ∑ j ∈ Finset.range Q', δ (cache.length + 1 + j) =
      ∑ j ∈ Finset.range Q', δ (cache.length + (j + 1)) :=
    Finset.sum_congr rfl fun _ _ => congrArg δ (by omega)
  linarith

private theorem runWith_memoizeFreshLatch_le {K V α : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (bad : List (K × V) → K → V → Bool) {δ : ℕ → ℝ} (hδ0 : ∀ m, 0 ≤ δ m)
    (hstep : ∀ cache k,
      Pr[PMF.uniformOfFintype V, {v | bad cache k v = true}] ≤ δ cache.length)
    {Q : ℕ} {prog : ProbOracleComp (fun _ : K => V) α} (hQ : prog.IsQueryBounded Q) :
    ∀ (cache : List (K × V)),
      ((ProbOracleComp.runWith (memoizeFreshLatch bad) prog (cache, false)).map
        (fun | (_, (_, b)) => b) true).toReal ≤
        ∑ j ∈ Finset.range Q, δ (cache.length + j) := by
  induction hQ with
  | pure _ _ =>
    intro _
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toReal_zero]
    exact Finset.sum_nonneg fun _ _ => hδ0 _
  | liftBind r cont Q' _ ih =>
    intro cache
    cases r with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero]
      rw [runWith_qbind_inl, PMF.map_bind, Probability.PMF.bind_apply_toReal]
      simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
      have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have havg : (∑ i : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ *
          ((ProbOracleComp.runWith (memoizeFreshLatch bad) (cont i) (cache, false)).map
            (fun | (_, (_, b)) => b) true).toReal) ≤
          ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range Q', δ (cache.length + j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i cache) hnn
      refine havg.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel_left₀ hne]
    | inr k =>
      simp only [Sum.elim_inr]
      cases hl : cache.lookup k with
      | some v =>
        rw [runWith_qbind_inr]
        simp only [memoizeFreshLatch, OracleComp.withLatch_apply, memoize_of_some _ _ _ _ hl, hl,
          Option.some_ne_none, decide_false, Bool.false_and, Bool.or_false, pmf_norm]
        exact (ih v cache).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ _)) fun _ _ _ => hδ0 _)
      | none =>
        refine runWith_memoizeFreshLatch_step_none bad hδ0 hl (hstep cache k) cont fun v => ?_
        simpa only [List.length_cons] using ih v ((k, v) :: cache)

/-- Any `Q`-query program against a lazy uniform oracle triggers `bad` on a fresh miss with
probability at most `sum_{j < Q} delta j`. -/
public theorem prob_memoizeFreshLatch_le {K V α : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (bad : List (K × V) → K → V → Bool) {δ : ℕ → ℝ} (hδ0 : ∀ m, 0 ≤ δ m)
    (hstep : ∀ cache k,
      Pr[PMF.uniformOfFintype V, {v | bad cache k v = true}] ≤ δ cache.length)
    {Q : ℕ} (prog : ProbOracleComp (fun _ : K => V) α) (hQ : prog.IsQueryBounded Q) :
    (Game.succProbability ((ProbOracleComp.runWith (memoizeFreshLatch bad) prog ([], false)).map
      (fun | (_, (_, b)) => b)) : ℝ) ≤ ∑ j ∈ Finset.range Q, δ j := by
  simpa only [Game.coe_succProbability, List.length_nil, Nat.zero_add] using
    runWith_memoizeFreshLatch_le bad hδ0 hstep hQ []

/-- Dropping the latch flag from `memoizeFreshLatch` recovers `memoize`. -/
public theorem runWith_memoizeFreshLatch_map_drop {K V α : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (bad : List (K × V) → K → V → Bool)
    (prog : ProbOracleComp (fun _ : K => V) α) :
    ∀ (cache : List (K × V)) (b : Bool),
      (ProbOracleComp.runWith (memoizeFreshLatch bad) prog (cache, b)).map
        (fun | (a, (c, _)) => (a, c)) =
        ProbOracleComp.runWith (memoize fun _ : K => PMF.uniformOfFintype V) prog cache := by
  induction prog using OracleComp.induction with
  | pure _ => intro _ _; simp [ProbOracleComp.runWith_pure]
  | query_bind r cont ih =>
    intro cache b
    cases r with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl, runWith_qbind_inl, runWith_qbind_inl,
        PMF.map_bind]
      exact congrArg _ (funext fun i => ih i cache b)
    | inr k =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr k)) cont =
        OracleComp.query (Sum.inr k) >>= cont from rfl, runWith_qbind_inr, runWith_qbind_inr]
      cases hl : cache.lookup k with
      | some v =>
        simp only [memoizeFreshLatch, OracleComp.withLatch_apply, memoize_of_some _ _ _ _ hl,
          pmf_norm]
        exact ih v cache _
      | none =>
        simp only [memoizeFreshLatch, OracleComp.withLatch_apply, memoize_of_none _ _ _ hl,
          pmf_norm]
        exact congrArg _ (funext fun v => ih v ((k, v) :: cache) _)

/-- If `prog` returns `(a, (cache', false))` under `memoizeFreshLatch bad`, and `inv` holds on the
initial cache and is preserved whenever `bad c k v = false`, then `inv cache'` holds. -/
public theorem mem_support_memoizeFreshLatch_inv {K V α : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (bad : List (K × V) → K → V → Bool)
    (inv : List (K × V) → Prop)
    (hpres : ∀ c k v, inv c → c.lookup k = none → bad c k v = false → inv ((k, v) :: c))
    (prog : ProbOracleComp (fun _ : K => V) α) :
    ∀ (c : List (K × V)) (b : Bool) {a : α} {c' : List (K × V)},
      (b = false → inv c) →
      (a, (c', false)) ∈ (ProbOracleComp.runWith (memoizeFreshLatch bad) prog (c, b)).support →
      inv c' := by
  induction prog using OracleComp.induction with
  | pure _ =>
    intro _ _ _ _ hinv hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    obtain ⟨_, hc, hb⟩ := hmem
    exact hc ▸ hinv hb.symm
  | query_bind r cont ih =>
    intro c b _ _ hinv hmem
    cases r with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl, runWith_qbind_inl,
        PMF.mem_support_bind_iff] at hmem
      obtain ⟨i, -, hi⟩ := hmem
      exact ih i c b hinv hi
    | inr k =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr k)) cont =
        OracleComp.query (Sum.inr k) >>= cont from rfl, runWith_qbind_inr] at hmem
      cases hl : c.lookup k with
      | some v =>
        simp only [memoizeFreshLatch, OracleComp.withLatch_apply, memoize_of_some _ _ _ _ hl, hl,
          Option.some_ne_none, decide_false, Bool.false_and, Bool.or_false, pmf_norm] at hmem
        exact ih v c b hinv hmem
      | none =>
        simp only [memoizeFreshLatch, OracleComp.withLatch_apply, memoize_of_none _ _ _ hl, hl,
          decide_true, Bool.true_and, pmf_norm, PMF.mem_support_bind_iff] at hmem
        obtain ⟨v, -, hv⟩ := hmem
        exact ih v ((k, v) :: c) (b || bad c k v) (fun hbf => by
          rw [Bool.or_eq_false_iff] at hbf; exact hpres c k v (hinv hbf.1) hl hbf.2) hv

/-- If every supported output `(a, (c', false))` makes `check a c' = false`, then `Pr[check a c']`
under `memoize` is bounded by the `memoizeFreshLatch` firing probability. -/
public theorem prob_memoize_le_of_latch_flag {K V α : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] (bad : List (K × V) → K → V → Bool)
    (check : α → List (K × V) → Bool) (prog : ProbOracleComp (fun _ : K => V) α)
    (himp : ∀ a c', (a, (c', false)) ∈
      (ProbOracleComp.runWith (memoizeFreshLatch bad) prog ([], false)).support →
      check a c' = false) :
    (Game.succProbability ((ProbOracleComp.runWith (memoize fun _ : K => PMF.uniformOfFintype V)
        prog []).map fun p => check p.1 p.2) : ℝ) ≤
      (Game.succProbability ((ProbOracleComp.runWith (memoizeFreshLatch bad) prog ([], false)).map
        fun | (_, (_, b)) => b) : ℝ) := by
  simp only [Game.coe_succProbability]
  rw [← runWith_memoizeFreshLatch_map_drop bad prog [] false, PMF.map_comp]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨a, ⟨c', flag⟩⟩ hmem => ?_
  cases flag with
  | true =>
    dsimp only [Function.comp_def]
    cases check a c' <;> simp
  | false => simp [Function.comp_def, himp a c' hmem]

/-- `memoize` preserves lookup hits (no key is ever overwritten or removed). -/
public theorem mem_support_memoize_lookup_mono {K V α : Type} [DecidableEq K]
    [Fintype V] [Nonempty V] {k₀ : K} {v₀ : V} (prog : ProbOracleComp (fun _ : K => V) α) :
    ∀ (c : List (K × V)) {a : α} {c' : List (K × V)},
      c.lookup k₀ = some v₀ →
      (a, c') ∈ (ProbOracleComp.runWith (memoize fun _ : K => PMF.uniformOfFintype V)
        prog c).support →
      c'.lookup k₀ = some v₀ := by
  induction prog using OracleComp.induction with
  | pure _ =>
    intro _ _ _ hl hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hl
  | query_bind r cont ih =>
    intro c _ _ hl hmem
    cases r with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl, runWith_qbind_inl,
        PMF.mem_support_bind_iff] at hmem
      obtain ⟨i, -, hi⟩ := hmem
      exact ih i c hl hi
    | inr k =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr k)) cont =
        OracleComp.query (Sum.inr k) >>= cont from rfl, runWith_qbind_inr] at hmem
      cases hk : c.lookup k with
      | some v =>
        simp only [memoize_of_some _ _ _ _ hk, pmf_norm] at hmem
        exact ih v c hl hmem
      | none =>
        simp only [memoize_of_none _ _ _ hk, pmf_norm, PMF.mem_support_bind_iff] at hmem
        obtain ⟨v, -, hv⟩ := hmem
        have hne : k₀ ≠ k := fun h => by rw [h, hk] at hl; cases hl
        exact ih v ((k, v) :: c) (by simp [List.lookup, beq_false_of_ne hne, hl]) hv

/-- A single `memoize` step in support records the returned value under `k` in the output cache. -/
public theorem mem_support_memoize_single {K V : Type} [DecidableEq K] [Fintype V] [Nonempty V]
    {k : K} {c : List (K × V)} {v : V} {c' : List (K × V)}
    (h : (v, c') ∈ (memoize (fun _ : K => PMF.uniformOfFintype V) k c).support) :
    c'.lookup k = some v := by
  cases hl : c.lookup k with
  | some w =>
    rw [memoize_of_some _ _ _ _ hl, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at h
    rw [h.2, hl, h.1]
  | none =>
    rw [memoize_of_none _ _ _ hl, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨w, -, hw⟩ := h
    rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw
    rw [hw.2, hw.1]
    simp only [List.lookup, beq_self_eq_true]

end FreshLatch

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
