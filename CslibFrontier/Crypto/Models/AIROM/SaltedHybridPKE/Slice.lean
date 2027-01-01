/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Logging Reduction and Slice-Patching Engine for Salted Hybrid KEM-DEM PKE

This internal module collects the shared helpers used by
`CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Security`:

* `prob_runLog_eq_tsum`, `summable_prob_mul_le_one`: `tsum`-based probability helpers avoiding
  `Fintype` on query logs.
* `hybridInvRed`: the uniform `2 * T`-query inversion reduction (independent of `P`, `O`, advice,
  message selector, and trapdoor `sk`).
* `bad_prob_le_mul_inv`: upper-bounds the bad-query probability of a two-stage random run by
  `2 * T` times the inversion probability of `hybridInvRed`.
* `sum_uniform_update_eq`, `patchSlice`, `eval_uniform_patchSlice`, `eval_runLog_eq_of_good`,
  `prob_bad_eq_of_agree`: uniform coordinate resampling and good-log agreement lemmas built on
  `ProbOracleComp.eval_runLog_apply_eq_of_agree`.
* `avg_salt_pk_bound`, `avg_salt_pk_uniform_bound`, `bfrom_owfInv_eq_avg`: `(a, pk)` averaging
  helpers for arbitrary and uniform `pkGen`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section InternalHelpers

variable {Salt PK X State Req β : Type} {n : ℕ}

/-- Any `[0, 1]`-valued weighting of a `ProbComp` distribution is summable. -/
public theorem summable_prob_mul_le_one {α : Type} (p : ProbComp α) (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) :
    Summable (fun a => (ProbComp.eval p a).toReal * g a) :=
  Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hg a).1)
    (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg a).2)
    (Probability.PMF.summable_toReal (ProbComp.eval p))

/-- Expand a postprocessed oracle run over its `runLog` distribution as a `tsum`. -/
public theorem prob_runLog_eq_tsum {Q R α : Type}
    (prog : ProbOracleComp (fun _ : Q => R) α) (H : Q → R) (post : α → Bool) :
    Pr[(prog >>= fun v => pure (post v)).run fun q => pure (H q)] =
      ∑' z, (ProbComp.eval (prog.runLog fun q => pure (H q)) z).toReal *
        (if post z.1 then (1 : ℝ) else 0) := by
  rw [run_bind, ProbComp.eval_bind, ← ProbOracleComp.map_fst_eval_runLog, PMF.bind_map,
    PMF.bind_apply, ENNReal.tsum_toReal_eq
      (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine tsum_congr fun z => ?_
  rw [ENNReal.toReal_mul]
  cases hp : post z.1 <;> simp [hp, ProbComp.eval_pure]

private noncomputable def runLogMAux {Q R α : Type}
    (p : ProbOracleComp (fun _ : Q => R) α) (log : List (Q × R)) :
    ProbOracleComp (fun _ : Q => R) (α × List (Q × R)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (OracleComp.query (Sum.inl m)))
      (fun q s => ProbOracleComp.query q >>= fun r => pure (r, s ++ [(q, r)])))
    p).run log

private theorem run_runLogMAux {Q R α : Type} (H : Q → R)
    (p : ProbOracleComp (fun _ : Q => R) α) (log : List (Q × R)) :
    (runLogMAux p log).run (fun x => pure (H x)) =
      (p.runState fun q s => (fun r => (r, s ++ [(q, r)])) <$> (pure (H q) : ProbComp R)).run
        log := by
  induction p using OracleComp.induction generalizing log with
  | pure a => rfl
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change ProbOracleComp.run
          ((OracleComp.query (Sum.inl m) : ProbOracleComp (fun _ : Q => R) _) >>=
            fun a => runLogMAux (cont a) log) (fun x => pure (H x)) =
        ProbComp.unifFin m >>= fun a =>
          (ProbOracleComp.runState (cont a)
            (fun q s => (fun r => (r, s ++ [(q, r)])) <$> (pure (H q) : ProbComp R))).run log
      rw [run_bind]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun a => ih a log)
    | inr q =>
      let cont' : R → ProbOracleComp (fun _ : Q => R) α := cont
      let O : (q' : Q) → StateT (List (Q × R)) ProbComp R :=
        fun q' s => (fun r => (r, s ++ [(q', r)])) <$> (pure (H q') : ProbComp R)
      change ProbOracleComp.run
          (ProbOracleComp.query q >>= fun r => runLogMAux (cont' r) (log ++ [(q, r)]))
            (fun x => pure (H x)) =
        (ProbOracleComp.runState (ProbOracleComp.query q >>= cont') O).run log
      rw [run_bind, run_query, pure_bind, ih (H q) (log ++ [(q, H q)]),
        runState_bind, runState_query, StateT.run_bind]
      simp only [O, map_pure, StateT.run, pure_bind]
      rfl

private theorem isQueryBounded_runLogMAux {Q R α : Type} {k : ℕ}
    {p : ProbOracleComp (fun _ : Q => R) α} (hp : p.IsQueryBounded k) (log : List (Q × R)) :
    (runLogMAux p log).IsQueryBounded k := by
  induction hp generalizing log with
  | pure a m => exact .pure (a, log) m
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      have hsub : ∀ a, (runLogMAux (cont a) log).IsQueryBounded m := fun a => ih a log
      exact ((IsQueryBounded.sample (ProbComp.unifFin d)).bind (m := m) fun a =>
        hsub a).mono (by simp)
    | inr q =>
      have hsub : ∀ r, (runLogMAux (cont r) (log ++ [(q, r)])).IsQueryBounded m :=
        fun r => ih r (log ++ [(q, r)])
      rw [show m + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr q) = 1 + m by
        simp [Nat.add_comm]]
      exact (IsQueryBounded.query q).bind (m := m) fun r => hsub r

/-- Predicate marking oracle queries on slice `(a, pk)` with encapsulated seed `x`. -/
@[expose] public def hybridBad (a : Salt) (pk : PK) (x : X) :
    SaltedHybridDomain Salt PK X n → Prop
  | (a', pk', inp) => a' = a ∧ pk' = pk ∧ Sum.elim id Prod.fst inp = x

public instance instDecidableHybridBad [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (a : Salt) (pk : PK) (x : X) (q : SaltedHybridDomain Salt PK X n) :
    Decidable (hybridBad a pk x q) := by
  rcases q with ⟨a', pk', inp⟩
  exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Boolean check whether any logged query satisfies `hybridBad a pk x`. -/
@[expose] public def hybridBadLog [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (a : Salt) (pk : PK) (x : X)
    (log : List (SaltedHybridDomain Salt PK X n × BitString n)) : Bool :=
  log.any fun p => decide (hybridBad a pk x p.1)

/-- Extract the seed component of the `i`-th logged query on slice `(a, pk)`. -/
@[expose] public noncomputable def extractCand [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    (a : Salt) (pk : PK)
    (log : List (SaltedHybridDomain Salt PK X n × BitString n)) (i : ℕ) : X :=
  match log[i]? with
  | some ((a', pk', inp), _) =>
    if a' = a ∧ pk' = pk then Sum.elim id Prod.fst inp else Classical.choice ‹Nonempty X›
  | none => Classical.choice ‹Nonempty X›

/-- Uniform `2 * T`-query inversion reduction for two-stage salted hybrid KEM-DEM adversaries. -/
public noncomputable def hybridInvRed [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    (T : ℕ) (B : SaltedHybridOnline Salt PK X State Req β n) :
    Salt × PK × X → ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X :=
  fun (a, pk, y) =>
    runLogMAux (B (a, pk, none)) [] >>= fun (resp, log₁) =>
      (match resp with
        | .inr _ => pure log₁
        | .inl (_, st) =>
          ProbOracleComp.sample ($ᵗ BitString n) >>= fun c₁ =>
            ProbOracleComp.sample ($ᵗ BitString n) >>= fun tag =>
              runLogMAux (B (a, pk, some (st, ⟨y, c₁, tag⟩))) [] >>= fun (_, log₂) =>
                pure (log₁ ++ log₂)) >>= fun log =>
        match T with
        | 0 => pure (Classical.choice ‹Nonempty X›)
        | T' + 1 =>
          ProbOracleComp.sample ($ᵗ Fin (2 * (T' + 1))) >>= fun idx =>
            pure (extractCand a pk log idx.val)

/-- `hybridInvRed T B` makes at most `2 * T` oracle queries on every input. -/
public theorem isQueryBounded_hybridInvRed [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    {T : ℕ} {B : SaltedHybridOnline Salt PK X State Req β n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (hybridInvRed T B c).IsQueryBounded (2 * T) := fun (a, pk, y) => by
  unfold hybridInvRed
  refine ((isQueryBounded_runLogMAux (hB (a, pk, none)) []).bind (m := T)
    fun (resp, log₁) => ?_).mono (by omega)
  have hmid : (match resp with
      | .inr _ => pure log₁
      | .inl (_, st) =>
        ProbOracleComp.sample ($ᵗ BitString n) >>= fun c₁ =>
          ProbOracleComp.sample ($ᵗ BitString n) >>= fun tag =>
            runLogMAux (B (a, pk, some (st, ⟨y, c₁, tag⟩))) [] >>= fun (_, log₂) =>
              pure (log₁ ++ log₂) :
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) _).IsQueryBounded T :=
    match resp with
    | .inr _ => .pure log₁ T
    | .inl (_, st) =>
      ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := T) fun c₁ =>
        ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := T) fun tag =>
          ((isQueryBounded_runLogMAux (hB (a, pk, some (st, ⟨y, c₁, tag⟩))) []).bind (m := 0)
            fun (_, log₂) => .pure (log₁ ++ log₂) 0).mono (Nat.add_zero T).le).mono
          (Nat.zero_add T).le).mono (Nat.zero_add T).le
  refine (hmid.bind (m := 0) fun log => ?_).mono (Nat.add_zero T).le
  cases T with
  | zero => exact .pure _ 0
  | succ T' => exact (IsQueryBounded.sample ($ᵗ Fin (2 * (T' + 1)))).bind fun _ => .pure _ 0

/-- Query log distribution of the two-stage ideal run against a fixed oracle `H`. -/
@[expose] public noncomputable def randLogProb
    (a : Salt) (pk : PK) (y : X) (B : SaltedHybridOnline Salt PK X State Req β n)
    (H : SaltedHybridDomain Salt PK X n → BitString n) :
    ProbComp (List (SaltedHybridDomain Salt PK X n × BitString n)) := do
  let (resp, log₁) ← (B (a, pk, none)).runLog fun q => pure (H q)
  match resp with
  | .inr _ => pure log₁
  | .inl (_, st) => do
    let c₁ ← $ᵗ BitString n
    let tag ← $ᵗ BitString n
    let (_, log₂) ← (B (a, pk, some (st, ⟨y, c₁, tag⟩))).runLog fun q => pure (H q)
    pure (log₁ ++ log₂)

/-- Running `hybridInvRed` against `H` factors through `randLogProb`. -/
public theorem run_hybridInvRed_eq [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    (T : ℕ) (B : SaltedHybridOnline Salt PK X State Req β n)
    (a : Salt) (pk : PK) (y : X) (H : SaltedHybridDomain Salt PK X n → BitString n) :
    ((hybridInvRed T B (a, pk, y)).run fun q => pure (H q)) =
      randLogProb a pk y B H >>= fun log =>
        match T with
        | 0 => pure (Classical.choice ‹Nonempty X›)
        | T' + 1 => ($ᵗ Fin (2 * (T' + 1))) >>= fun idx => pure (extractCand a pk log idx.val) := by
  unfold hybridInvRed randLogProb
  simp only [run_bind, run_runLogMAux, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun (resp, log₁) => ?_)
  cases resp with
  | inr _ =>
    cases T <;> simp [run_sample, run_pure]
  | inl _ =>
    cases T <;> simp [runLog, run_sample, run_bind, run_runLogMAux, run_pure, map_pure, bind_assoc]

private theorem bad_log_le_mul_extract [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    [DecidableEq X] {T : ℕ} (a : Salt) (pk : PK) (x : X)
    {log : List (SaltedHybridDomain Salt PK X n × BitString n)} (hlen : log.length ≤ 2 * T) :
    (if hybridBadLog a pk x log then (1 : ℝ) else 0) ≤
      (2 * T : ℝ) *
        Pr[match T with
          | 0 => pure (decide (Classical.choice ‹Nonempty X› = x))
          | T' + 1 => ($ᵗ Fin (2 * (T' + 1))) >>= fun idx =>
              pure (decide (extractCand a pk log idx.val = x))] := by
  by_cases hex : hybridBadLog a pk x log = true
  · cases T with
    | zero =>
      have hnil : log = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hnil, hybridBadLog] at hex
    | succ T' =>
      rw [ite_eq_left hex]
      obtain ⟨p, hp, hbad⟩ := List.any_eq_true.mp hex
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hidx_lt : i < 2 * (T' + 1) := lt_of_lt_of_le hi hlen
      have hmatch : extractCand a pk log i = x := by
        rcases hq : log[i] with ⟨⟨a', pk', inp⟩, r⟩
        have hb : a' = a ∧ pk' = pk ∧ Sum.elim id Prod.fst inp = x := by
          simpa [hq, hybridBad] using hbad
        simp [extractCand, List.getElem?_eq_getElem hi, hq, hb.1, hb.2.1, hb.2.2]
      have hcard : (Fintype.card (Fin (2 * (T' + 1))) : ℝ) = (2 * (T' + 1 : ℕ) : ℝ) := by
        simp [Nat.cast_mul]
      have hpos : (0 : ℝ) < (2 * (T' + 1 : ℕ) : ℝ) := by positivity
      simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard, div_eq_inv_mul]
      calc (1 : ℝ) = (2 * (T' + 1 : ℕ) : ℝ) * ((2 * (T' + 1 : ℕ) : ℝ)⁻¹ * 1) := by
              rw [mul_one, mul_inv_cancel₀ hpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((by simp [hmatch, ProbComp.eval_pure] :
                  Pr[pure (decide (extractCand a pk log i = x))] = 1).symm.trans_le
                (Finset.single_le_sum (f := fun idx : Fin (2 * (T' + 1)) =>
                    Pr[pure (decide (extractCand a pk log idx.val = x))])
                  (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ⟨i, hidx_lt⟩)))
              (by positivity)) hpos.le
  · rw [ite_eq_right hex]
    positivity

/-- The bad-query probability of `randLogProb` is at most `2 * T` times `hybridInvRed`'s win
probability. -/
public theorem bad_prob_le_mul_inv [Nonempty X] [DecidableEq Salt] [DecidableEq PK]
    [DecidableEq X] {T : ℕ} {B : SaltedHybridOnline Salt PK X State Req β n}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (pk : PK) (fwd : PK → X → X) (x : X)
    (H : SaltedHybridDomain Salt PK X n → BitString n) :
    Pr[randLogProb a pk (fwd pk x) B H >>= fun log => pure (hybridBadLog a pk x log)] ≤
      (2 * T : ℝ) * Pr[((hybridInvRed T B (a, pk, fwd pk x)).run fun q => pure (H q)) >>=
        fun x' => pure (decide (x' = x))] := by
  have hsupp : ∀ log ∈ (ProbComp.eval (randLogProb a pk (fwd pk x) B H)).support,
      log.length ≤ 2 * T := fun log hlog => by
    unfold randLogProb at hlog
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hlog
    obtain ⟨⟨resp, log₁⟩, h1, h2⟩ := hlog
    have hlen1 : log₁.length ≤ T := (hB (a, pk, none)).length_runLog_le (fun q => pure (H q)) _ h1
    cases resp with
    | inr _ =>
      have heq : log = log₁ := by simpa [ProbComp.eval_pure] using h2
      rw [heq]
      omega
    | inl p =>
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at h2
      obtain ⟨c₁, _, tag, _, ⟨_, log₂⟩, hl2, rfl⟩ := h2
      have hlen2 : log₂.length ≤ T :=
        (hB (a, pk, some (p.2, ⟨fwd pk x, c₁, tag⟩))).length_runLog_le (fun q => pure (H q)) _ hl2
      rw [List.length_append]
      change log₁.length + log₂.length ≤ 2 * T
      omega
  have hbind : ∀ {α : Type} (p : ProbComp α) (f : α → ProbComp Bool),
      Pr[p >>= f] = ∑' a, (ProbComp.eval p a).toReal * Pr[f a] := fun p f => by
    rw [ProbComp.eval_bind]
    exact Probability.PMF.bind_apply_toReal_tsum (ProbComp.eval p) (fun a => ProbComp.eval (f a))
      true
  rw [run_hybridInvRed_eq, bind_assoc, hbind, hbind, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun log => ?_)
    (summable_prob_mul_le_one _ _ fun _ => ⟨ENNReal.toReal_nonneg,
      Probability.PMF.toReal_apply_le_one _ _⟩)
    ((summable_prob_mul_le_one _ _ fun _ => ⟨ENNReal.toReal_nonneg,
      Probability.PMF.toReal_apply_le_one _ _⟩).mul_left _)
  by_cases hmem : log ∈ (ProbComp.eval (randLogProb a pk (fwd pk x) B H)).support
  · rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hprob := bad_log_le_mul_extract (T := T) a pk x (hsupp log hmem)
    have hlhs : Pr[pure (hybridBadLog a pk x log)] =
        if hybridBadLog a pk x log then (1 : ℝ) else 0 := by
      cases hybridBadLog a pk x log <;> simp [ProbComp.eval_pure]
    rw [hlhs]
    refine hprob.trans_eq (congrArg ((2 * T : ℝ) * ·) ?_)
    cases T <;> simp
  · rw [(ProbComp.eval _).apply_eq_zero_iff log |>.mpr hmem, ENNReal.toReal_zero,
      zero_mul, zero_mul, mul_zero]

/-- Re-sample a single coordinate `i` of a uniform oracle `iota -> BitString n`. -/
public theorem sum_uniform_update_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : (ι → BitString n) → ℝ) :
    ∑ f : ι → BitString n, (uniformOracle ι (BitString n) f).toReal * g f =
      (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ v : BitString n,
        ∑ f : ι → BitString n,
          (uniformOracle ι (BitString n) f).toReal * g (Function.update f i v) := by
  have hpt (y : ι → BitString n) :
      (uniformOracle ι (BitString n) y).toReal =
        (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ v : BitString n, ∑ f : ι → BitString n,
          if y = Function.update f i v then (uniformOracle ι (BitString n) f).toReal else 0 := by
    have heq : uniformOracle ι (BitString n) y =
        ((PMF.uniformOfFintype (BitString n)).bind fun v =>
          (PMF.uniformOfFintype (ι → BitString n)).map fun f => Function.update f i v) y :=
      congrFun (congrArg DFunLike.coe (Probability.PMF.uniformOfFintype_update i).symm) y
    rw [heq, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ENNReal.toReal_mul, Probability.PMF.uniformOfFintype_apply_toReal, PMF.map_apply,
      tsum_fintype, ENNReal.toReal_sum (fun f _ => by
        by_cases hy : y = Function.update f i v
        · simp only [hy, ↓reduceIte]
          exact PMF.apply_ne_top _ _
        · simp only [hy, ↓reduceIte]
          exact ENNReal.zero_ne_top)]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hy : y = Function.update f i v
    · simp only [hy, ↓reduceIte, uniformOracle]
    · simp only [hy, ↓reduceIte, ENNReal.toReal_zero]
  conv_lhs =>
    arg 2
    ext y
    rw [hpt y]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (Function.update f i v)]
  · simp [mul_assoc]
  · exact fun y _ hy => by simp [hy]
  · exact fun h0 => absurd (Finset.mem_univ _) h0

/-- Override the mask and challenge-tag coordinates of slice `f` at seed `x`. -/
@[expose] public def patchSlice [DecidableEq X]
    (f : SaltedHybridInput X n → BitString n) (x : X) (m c₁ tag : BitString n) :
    SaltedHybridInput X n → BitString n :=
  Function.update (Function.update f (Sum.inl x) (m + c₁)) (Sum.inr (x, c₁)) tag

/-- Patching `f` at seed `x` does not change `plantOracle a pk H0 f` outside `hybridBad a pk x`. -/
public theorem patchSlice_agree [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (H₀ : SaltedHybridDomain Salt PK X n → BitString n) (f : SaltedHybridInput X n → BitString n)
    (a : Salt) (pk : PK) (x : X) (m c₁ tag : BitString n)
    (q : SaltedHybridDomain Salt PK X n) (hq : ¬ hybridBad a pk x q) :
    plantOracle a pk H₀ (patchSlice f x m c₁ tag) q = plantOracle a pk H₀ f q := by
  rcases q with ⟨a', pk', inp⟩
  by_cases h : a' = a ∧ pk' = pk
  · have hx : Sum.elim id Prod.fst inp ≠ x := fun he => hq ⟨h.1, h.2, he⟩
    have h1 : inp ≠ Sum.inl x := fun he => hx (by simp [he])
    have h2 : inp ≠ Sum.inr (x, c₁) := fun he => hx (by simp [he])
    simp [plantOracle, h.1, h.2, patchSlice, h1, h2]
  · simp [plantOracle, h]

/-- Simultaneously re-sample both patched coordinates `(Sum.inl x, Sum.inr (x, c1))`. -/
public theorem eval_uniform_patchSlice [Fintype X] [DecidableEq X]
    (x : X) (m : BitString n) (g : (SaltedHybridInput X n → BitString n) → ℝ) :
    ∑ f : SaltedHybridInput X n → BitString n,
      (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal * g f =
    (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ c₁ : BitString n,
      (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ tag : BitString n,
        ∑ f : SaltedHybridInput X n → BitString n,
          (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal *
            g (patchSlice f x m c₁ tag) := by
  rw [sum_uniform_update_eq (Sum.inl x), ← Equiv.sum_comp (Equiv.addLeft m)]
  congr 1
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [sum_uniform_update_eq (Sum.inr (x, c₁))]
  congr 1
  refine Finset.sum_congr rfl fun tag _ => Finset.sum_congr rfl fun f _ => ?_
  have hcomm : Function.update (Function.update f (Sum.inr (x, c₁)) tag) (Sum.inl x) (m + c₁) =
      patchSlice f x m c₁ tag :=
    Function.update_comm (by simp) _ _ _
  simp [hcomm]

/-- Two oracles agreeing outside `hybridBad a pk x` give equal probability to every good log. -/
public theorem eval_runLog_eq_of_good [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    {α : Type} (H₁ H₂ : SaltedHybridDomain Salt PK X n → BitString n)
    (a : Salt) (pk : PK) (x : X) (hagree : ∀ q, ¬ hybridBad a pk x q → H₁ q = H₂ q)
    (prog : ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) α)
    {z : α × List (SaltedHybridDomain Salt PK X n × BitString n)}
    (hgood : hybridBadLog a pk x z.2 = false) :
    (ProbComp.eval (prog.runLog fun q => pure (H₁ q)) z).toReal =
      (ProbComp.eval (prog.runLog fun q => pure (H₂ q)) z).toReal :=
  congrArg ENNReal.toReal <| ProbOracleComp.eval_runLog_apply_eq_of_agree
    (bad := hybridBad a pk x)
    (fun q hq => by rw [ProbComp.eval_pure, ProbComp.eval_pure, hagree q hq]) prog
    (fun p hp ht => by
      simp only [hybridBadLog, List.any_eq_false, decide_eq_true_eq] at hgood
      exact hgood p hp ht)

/-- Two oracles agreeing outside `hybridBad a pk x` trigger `hybridBadLog` with equal chance. -/
public theorem prob_bad_eq_of_agree [DecidableEq Salt] [DecidableEq PK] [DecidableEq X] {α : Type}
    (H₁ H₂ : SaltedHybridDomain Salt PK X n → BitString n)
    (a : Salt) (pk : PK) (x : X) (hagree : ∀ q, ¬ hybridBad a pk x q → H₁ q = H₂ q)
    (prog : ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) α) :
    Pr[prog.runLog (fun q => pure (H₁ q)) >>= fun z => pure (hybridBadLog a pk x z.2)] =
      Pr[prog.runLog (fun q => pure (H₂ q)) >>= fun z => pure (hybridBadLog a pk x z.2)] := by
  have hcomp (H : SaltedHybridDomain Salt PK X n → BitString n) :
      Pr[prog.runLog (fun q => pure (H q)) >>= fun z => pure (hybridBadLog a pk x z.2)] =
        1 - ((ProbComp.eval (prog.runLog fun q => pure (H q))).toOuterMeasure
          {z | hybridBadLog a pk x z.2 = false}).toReal := by
    have hbad : Pr[prog.runLog (fun q => pure (H q)) >>= fun z =>
          pure (hybridBadLog a pk x z.2)] =
        ((ProbComp.eval (prog.runLog fun q => pure (H q))).toOuterMeasure
          {z | hybridBadLog a pk x z.2 = false}ᶜ).toReal := by
      rw [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum, PMF.toOuterMeasure_apply,
        ENNReal.tsum_toReal_eq (fun _ =>
          ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_apply_le fun _ => le_rfl))]
      refine tsum_congr fun z => ?_
      cases hz : hybridBadLog a pk x z.2 <;> simp [hz, ProbComp.eval_pure]
    linarith [hbad, Probability.PMF.toOuterMeasure_toReal_add_compl
      (ProbComp.eval (prog.runLog fun q => pure (H q))) {z | hybridBadLog a pk x z.2 = false}]
  rw [hcomp H₁, hcomp H₂]
  congr 2
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : hybridBadLog a pk x z.2 = false
  · simp only [Set.mem_ofPred_eq, hz, Set.indicator_of_mem]
    exact ProbOracleComp.eval_runLog_apply_eq_of_agree (bad := hybridBad a pk x)
      (fun q hq => by rw [ProbComp.eval_pure, ProbComp.eval_pure, hagree q hq]) prog
      (fun p hp ht => by
        simp only [hybridBadLog, List.any_eq_false, decide_eq_true_eq] at hz
        exact hz p hp ht)
  · simp [hz]

/-- Exchange an expectation over `f` with two uniform averages over `(c1, tag)`. -/
public theorem swap_unif_two {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (u w : ι₃ → ℝ) (g : ι₁ → ι₂ → ι₃ → ℝ) :
    ∑ f, u f * (w f * ((Fintype.card ι₁ : ℝ)⁻¹ * ∑ c₁,
        (Fintype.card ι₂ : ℝ)⁻¹ * ∑ tag, g c₁ tag f)) =
      (Fintype.card ι₁ : ℝ)⁻¹ * ∑ c₁, (Fintype.card ι₂ : ℝ)⁻¹ * ∑ tag,
        ∑ f, u f * (w f * g c₁ tag f) := by
  simp_rw [mul_left_comm (w _) (Fintype.card ι₁ : ℝ)⁻¹, mul_left_comm (u _) (Fintype.card ι₁ : ℝ)⁻¹,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Decompose the bad-query probability of `randLogProb` by round-1 outcome. -/
public theorem sum_randLogProb_eq [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (H₀ : SaltedHybridDomain Salt PK X n → BitString n)
    (a : Salt) (pk : PK) (fwd : PK → X → X) (x : X)
    (B : SaltedHybridOnline Salt PK X State Req β n)
    (f : SaltedHybridInput X n → BitString n) :
    Pr[randLogProb a pk (fwd pk x) B (plantOracle a pk H₀ f) >>= fun log =>
        pure (hybridBadLog a pk x log)] =
      ∑' z, (ProbComp.eval ((B (a, pk, none)).runLog
          fun q => pure (plantOracle a pk H₀ f q)) z).toReal *
        if hybridBadLog a pk x z.2 then 1
        else match z.1 with
          | .inr _ => 0
          | .inl (_, st) =>
            (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ c₁,
              (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ tag,
                Pr[(B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩))).runLog
                  (fun q => pure (plantOracle a pk H₀ f q)) >>= fun z₂ =>
                    pure (hybridBadLog a pk x z₂.2)] := by
  unfold randLogProb
  rw [bind_assoc, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  refine tsum_congr fun z => congrArg _ ?_
  cases hz : hybridBadLog a pk x z.2 with
  | true =>
    simp only [↓reduceIte]
    cases z.1 with
    | inr _ => simp [hz, ProbComp.eval_pure]
    | inl _ =>
      have hany (l : List (SaltedHybridDomain Salt PK X n × BitString n)) :
          hybridBadLog a pk x (z.2 ++ l) = true := by
        simpa [hybridBadLog, List.any_append] using Or.inl hz
      simp only [bind_assoc, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      have hone (p : ProbComp ((Req × State ⊕ β) × List (SaltedHybridDomain Salt PK X n ×
          BitString n))) : Pr[p >>= fun x₂ => pure (hybridBadLog a pk x (z.2 ++ x₂.2))] = 1 := by
        rw [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
        simp_rw [hany, ProbComp.eval_pure, PMF.pure_apply, ite_true, ENNReal.toReal_one,
          mul_one]
        exact Probability.PMF.tsum_toReal (ProbComp.eval p)
      simp_rw [hone]
      simp [Finset.sum_const]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases z.1 with
    | inr _ => simp [hz, ProbComp.eval_pure]
    | inl _ =>
      have hany (l : List (SaltedHybridDomain Salt PK X n × BitString n)) :
          hybridBadLog a pk x (z.2 ++ l) = hybridBadLog a pk x l := by
        rw [hybridBadLog, List.any_append, show (z.2.any _) = false from hz, Bool.false_or,
          ← hybridBadLog]
      simp only [bind_assoc, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, hany]

private theorem avg_salt_pk_per_pk_le [Fintype Salt] [Nonempty Salt] {P : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (diff invT : Salt → PK → ℝ) (hdiff_le : ∀ a pk, diff a pk ≤ 1)
    (hinv_nn : ∀ a pk, 0 ≤ invT a pk)
    (hgood : ∀ a pk, (∀ inp, (a, pk, inp) ∉ O.fixed) → diff a pk ≤ invT a pk) (pk : PK) :
    let _ := Classical.decEq Salt
    let _ := Classical.decEq PK
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, diff a pk ≤
      (((O.fixed.filter fun q => q.2.1 = pk).image Prod.fst).card : ℝ) /
        (Fintype.card Salt : ℝ) +
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, invT a pk := by
  classical
  let badA : Finset Salt := (O.fixed.filter fun q => q.2.1 = pk).image Prod.fst
  have hstep (a : Salt) : diff a pk ≤ (if a ∈ badA then (1 : ℝ) else 0) + invT a pk := by
    by_cases ha : a ∈ badA
    · simp only [ha, ↓reduceIte]
      linarith [hdiff_le a pk, hinv_nn a pk]
    · simp only [ha, ↓reduceIte, zero_add]
      exact hgood a pk fun inp hin => ha (Finset.mem_image.mpr
        ⟨(a, pk, inp), Finset.mem_filter.mpr ⟨hin, rfl⟩, rfl⟩)
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun a _ => hstep a)
    (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, mul_add, inv_mul_eq_div] using hsum

/-- Average a good-slice bound over `(a, pk)` for arbitrary `pkGen`, charging `P / |Salt|`. -/
public theorem avg_salt_pk_bound [Fintype Salt] [Nonempty Salt] [Fintype PK] {P : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (diff invT : Salt → PK → ℝ)
    (hdiff_le : ∀ a pk, diff a pk ≤ 1) (hinv_nn : ∀ a pk, 0 ≤ invT a pk)
    (hgood : ∀ a pk, (∀ inp, (a, pk, inp) ∉ O.fixed) → diff a pk ≤ invT a pk) :
    ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
        ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, diff a pk) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
          ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, invT a pk) := by
  classical
  calc _ ≤ ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, invT a pk) :=
        Finset.sum_le_sum fun pk _ => mul_le_mul_of_nonneg_left
          ((avg_salt_pk_per_pk_le O diff invT hdiff_le hinv_nn hgood pk).trans
            (add_le_add (div_le_div_of_nonneg_right
              (Nat.cast_le.mpr ((Finset.card_image_le.trans
                (Finset.card_filter_le _ _)).trans O.card_le)) (by positivity)) le_rfl))
          ENNReal.toReal_nonneg
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Probability.PMF.sum_toReal (ProbComp.eval pkGen), one_mul]

/-- Average a good-slice bound over `(a, pk)` for uniform `pkGen`,
charging `P / (|Salt| * |PK|)`. -/
public theorem avg_salt_pk_uniform_bound [Fintype Salt] [Nonempty Salt] [Fintype PK] [Nonempty PK]
    {P : ℕ} (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (hunif : ProbComp.eval pkGen = PMF.uniformOfFintype PK)
    (diff invT : Salt → PK → ℝ)
    (hdiff_le : ∀ a pk, diff a pk ≤ 1) (hinv_nn : ∀ a pk, 0 ≤ invT a pk)
    (hgood : ∀ a pk, (∀ inp, (a, pk, inp) ∉ O.fixed) → diff a pk ≤ invT a pk) :
    ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
        ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, diff a pk) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card PK : ℝ)) +
        ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
          ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, invT a pk) := by
  classical
  have hbad_sum : ∑ pk : PK, ((O.fixed.filter fun q => q.2.1 = pk).image Prod.fst).card ≤ P :=
    ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm).trans O.card_le
  calc _ ≤ ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
          ((((O.fixed.filter fun q => q.2.1 = pk).image Prod.fst).card : ℝ) /
            (Fintype.card Salt : ℝ) +
            (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, invT a pk) :=
        Finset.sum_le_sum fun pk _ => mul_le_mul_of_nonneg_left
          (avg_salt_pk_per_pk_le O diff invT hdiff_le hinv_nn hgood pk) ENNReal.toReal_nonneg
    _ = (∑ pk : PK, ((O.fixed.filter fun q => q.2.1 = pk).image Prod.fst).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card PK : ℝ)) +
        ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
          ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, invT a pk) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [hunif]
        simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum,
          ← Finset.sum_div, inv_mul_eq_div, div_div]
    _ ≤ _ := by
        gcongr
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr hbad_sum

/-- Reorder a three-fold finite weighted sum from `(i, j, k)` to `(k, j, i)`. -/
public theorem sum_reorder_avg {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (w₁ : ι₁ → ℝ) (c₂ : ℝ) (w₃ : ι₃ → ℝ) (f : ι₁ → ι₂ → ι₃ → ℝ) :
    ∑ i, w₁ i * (c₂ * ∑ j, ∑ k, w₃ k * f i j k) =
      ∑ k, w₃ k * (c₂ * ∑ j, ∑ i, w₁ i * f i j k) := by
  have hL : ∑ i, w₁ i * (c₂ * ∑ j, ∑ k, w₃ k * f i j k) =
      ∑ i, ∑ j, ∑ k, w₁ i * (c₂ * (w₃ k * f i j k)) :=
    Finset.sum_congr rfl fun _ _ => by simp_rw [Finset.mul_sum]
  rw [hL, Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Expand the `BF-ROM` `saltedOWFInvExp` win probability as an average over `(pk, a, H, x)`. -/
public theorem bfrom_owfInv_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (inv : Salt × PK × X →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X) :
    (Game.succProbability (bfromGame O (saltedOWFInvExp pkGen fwd) inv) : ℝ) =
      ∑ pk : PK, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            Pr[(inv (a, pk, fwd pk x)).run (fun q => pure (H q)) >>=
              fun x' => pure (decide (x' = x))])) := by
  let _ : Fintype (SaltedHybridDomain Salt PK X n → BitString n) := Pi.instFintype
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [tsum_fintype, saltedOWFInvExp, run_bind, run_sample, run_pure,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  exact sum_reorder_avg (fun H => (O.toPMF H).toReal) (Fintype.card Salt : ℝ)⁻¹
    (fun pk => (ProbComp.eval pkGen pk).toReal) _

end InternalHelpers

end Cslib.Crypto.AIROM
