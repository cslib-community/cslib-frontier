/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Planting
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stateful Lazy-Unlocking Handlers and Pre-Depth-`d` Decoupling

Defines `chainBad`, `realStep`, `stubStep`, and `stubNoYStep`, couples `realStep` and `stubStep`
via `OracleComp.withLatch` and `ProbOracleComp.identicalUntilBad_withLatch`, and proves the sharp
`T / |X|` decoupling bound `abs_plantChain_sub_stubNoY_le` (no factor of `d`, no collision term).
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section LazyUnlock

variable {Salt X : Type} {mLen d : ℕ}

private theorem runWith_inl_bind {Q R σ α : Type}
    (h : (q : Q) → StateT σ PMF R) (m : ℕ)
    (cont : unifSpec m → ProbOracleComp (fun _ : Q => R) α) (s : σ) :
    runWith h (OracleComp.query (Sum.inl m) >>= cont) s =
      (PMF.uniformOfFintype (unifSpec m)).bind fun r => runWith h (cont r) s := by
  rw [runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
  simp only [OracleComp.sumHandler, ProbComp.unifOracle, PMF.bind_map, Function.comp_def]
  rfl

private theorem runWith_inr_bind {Q R σ α : Type}
    (h : (q : Q) → StateT σ PMF R) (q : Q)
    (cont : R → ProbOracleComp (fun _ : Q => R) α) (s : σ) :
    runWith h (OracleComp.query (Sum.inr q) >>= cont) s =
      (h q s).bind fun p => runWith h (cont p.1) p.2 := by
  rw [runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
  rfl

private theorem runWith_withLatch_inr_pure {Q R σ α : Type}
    (h : (q : Q) → StateT σ PMF R) (bad : σ → Q → R → σ → Bool)
    {q : Q} (cont : R → ProbOracleComp (fun _ : Q => R) α)
    (s s' : σ) (b : Bool) (r : R)
    (hs : h q s = PMF.pure (r, s')) :
    runWith (OracleComp.withLatch h bad) (OracleComp.query (Sum.inr q) >>= cont) (s, b) =
      runWith (OracleComp.withLatch h bad) (cont r) (s', b || bad s q r s') := by
  rw [runWith_inr_bind, OracleComp.withLatch_apply, hs, PMF.monad_map_eq_map, PMF.pure_map,
    PMF.pure_bind]

/-- Sticky bad-query predicate: triggers when the adversary queries step `i > u` with the secret
chain input `x i.castSucc`, or queries `Sum.inr (x last)` while `u < d`. -/
@[expose] public def chainBad [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (x : Fin (d + 1) → X) (u : ℕ)
    (q : VdeDomain Salt X d) (_r : VdeRange X mLen) (_u' : ℕ) : Bool :=
  match q with
  | (a', Sum.inl (i, xi)) => decide (a' = a ∧ u < i.val ∧ xi = x i.castSucc)
  | (a', Sum.inr xd) => decide (a' = a ∧ u < d ∧ xd = x ⟨d, Nat.lt_succ_self d⟩)

/-- Stateful handler realizing `plantChain H a x y` while tracking the unlocked prefix length
`u`. -/
public noncomputable def realStep [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) :
    (q : VdeDomain Salt X d) → StateT ℕ PMF (VdeRange X mLen)
  | (a', Sum.inl (i, xi)), u =>
    if a' = a ∧ xi = x i.castSucc then
      PMF.pure ((x i.succ, (H (a', Sum.inl (i, xi))).2), max u (i.val + 1))
    else PMF.pure (H (a', Sum.inl (i, xi)), u)
  | (a', Sum.inr xd), u =>
    if a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩ then
      PMF.pure (((H (a', Sum.inr xd)).1, y), u)
    else PMF.pure (H (a', Sum.inr xd), u)

/-- Stateful handler that only exposes planted chain outputs at unlocked indices `i <= u` (and `y`
only when `d <= u`), returning `H q` everywhere else. -/
public noncomputable def stubStep [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) :
    (q : VdeDomain Salt X d) → StateT ℕ PMF (VdeRange X mLen)
  | (a', Sum.inl (i, xi)), u =>
    if a' = a ∧ i.val ≤ u ∧ xi = x i.castSucc then
      PMF.pure ((x i.succ, (H (a', Sum.inl (i, xi))).2), max u (i.val + 1))
    else PMF.pure (H (a', Sum.inl (i, xi)), u)
  | (a', Sum.inr xd), u =>
    if a' = a ∧ d ≤ u ∧ xd = x ⟨d, Nat.lt_succ_self d⟩ then
      PMF.pure (((H (a', Sum.inr xd)).1, y), u)
    else PMF.pure (H (a', Sum.inr xd), u)

/-- Mask-free variant of `stubStep` that never reads `y`. -/
@[expose] public noncomputable def stubNoYStep [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) :
    (q : VdeDomain Salt X d) → StateT ℕ PMF (VdeRange X mLen)
  | (a', Sum.inl (i, xi)), u =>
    if a' = a ∧ i.val ≤ u ∧ xi = x i.castSucc then
      PMF.pure ((x i.succ, (H (a', Sum.inl (i, xi))).2), max u (i.val + 1))
    else PMF.pure (H (a', Sum.inl (i, xi)), u)
  | (a', Sum.inr xd), u =>
    PMF.pure (H (a', Sum.inr xd), u)

public theorem runWith_realStep_map_fst {α : Type} [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α) (u : ℕ) :
    (runWith (realStep H a x y) p u).map Prod.fst =
      ProbComp.eval (p.run fun q => pure (plantChain H a x y q)) := by
  induction p using OracleComp.induction generalizing u with
  | pure v => simp [runWith_pure, run_pure, ProbComp.eval_pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      have hl : ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
            (fun q => pure (plantChain H a x y q)) =
          ProbComp.unifFin m >>= fun r =>
            ProbOracleComp.run (cont r) (fun q => pure (plantChain H a x y q)) := by
        rw [ProbOracleComp.run, OracleComp.interpret_bind, OracleComp.interpret_query]
        rfl
      rw [runWith_inl_bind, hl, ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r u)
    | inr dq =>
      rcases dq with ⟨a', body⟩
      have hr : ProbOracleComp.run (OracleComp.query (Sum.inr (a', body)) >>= cont)
            (fun q => pure (plantChain H a x y q)) =
          ProbOracleComp.run (cont (plantChain H a x y (a', body)))
            (fun q => pure (plantChain H a x y q)) := by
        rw [ProbOracleComp.run, OracleComp.interpret_bind, OracleComp.interpret_query]
        simp only [OracleComp.sumHandler, pure_bind]
        rfl
      rw [runWith_inr_bind, hr]
      cases body with
      | inl ip =>
        rcases ip with ⟨i, xi⟩
        by_cases h : a' = a ∧ xi = x i.castSucc
        · simp only [realStep, plantChain, h, and_self, ↓reduceIte, PMF.pure_bind, ih]
        · simp only [realStep, plantChain, h, ↓reduceIte, PMF.pure_bind, ih]
      | inr xd =>
        by_cases h : a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩
        · simp only [realStep, plantChain, h, and_self, ↓reduceIte, PMF.pure_bind, ih]
        · simp only [realStep, plantChain, h, ↓reduceIte, PMF.pure_bind, ih]

public theorem identicalUntilBad_realStep_stubStep [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) :
    IdenticalUntilBad
      (OracleComp.withLatch (realStep H a x y) (chainBad a x))
      (OracleComp.withLatch (stubStep H a x y) (chainBad a x)) OracleComp.FlagBad :=
  identicalUntilBad_withLatch _ _ _ fun q u r u' hbad => by
    rcases q with ⟨a', body⟩
    cases body with
    | inl ip =>
      rcases ip with ⟨i, xi⟩
      simp only [chainBad, decide_eq_false_iff_not] at hbad
      by_cases h : a' = a ∧ xi = x i.castSucc
      · have hle : i.val ≤ u := Nat.le_of_not_lt fun hlt => hbad ⟨h.1, hlt, h.2⟩
        simp [realStep, stubStep, h.1, h.2, hle]
      · have h' : ¬(a' = a ∧ i.val ≤ u ∧ xi = x i.castSucc) := fun ⟨h1, _, h3⟩ => h ⟨h1, h3⟩
        simp [realStep, stubStep, h, h']
    | inr xd =>
      simp only [chainBad, decide_eq_false_iff_not] at hbad
      by_cases h : a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩
      · have hle : d ≤ u := Nat.le_of_not_lt fun hlt => hbad ⟨h.1, hlt, h.2⟩
        simp [realStep, stubStep, h.1, h.2, hle]
      · have h' : ¬(a' = a ∧ d ≤ u ∧ xd = x ⟨d, Nat.lt_succ_self d⟩) :=
          fun ⟨h1, _, h3⟩ => h ⟨h1, h3⟩
        simp [realStep, stubStep, h, h']

public theorem runWith_stubStep_eq_noY {α : Type} [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen)
    {T u : ℕ} {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α}
    (hp : p.IsQueryBounded T) (hu : u + T ≤ d) (b : Bool) :
    runWith (OracleComp.withLatch (stubStep H a x y) (chainBad a x)) p (u, b) =
      runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (u, b) := by
  induction hp generalizing u b with
  | pure v n => simp [runWith_pure]
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      rw [runWith_inl_bind, runWith_inl_bind]
      exact congrArg _ (funext fun r => ih r (by simpa using hu) b)
    | inr dq =>
      have hlt : u < d := by simp only [Sum.elim_inr] at hu; omega
      rcases dq with ⟨a', body⟩
      cases body with
      | inl ip =>
        rcases ip with ⟨i, xi⟩
        by_cases h : a' = a ∧ i.val ≤ u ∧ xi = x i.castSucc
        · have hu' : max u (i.val + 1) + n ≤ d := by simp only [Sum.elim_inr] at hu; omega
          have h1 := runWith_withLatch_inr_pure (stubStep H a x y) (chainBad a x)
            (q := (a', Sum.inl (i, xi))) cont u (max u (i.val + 1)) b
            (x i.succ, (H (a', Sum.inl (i, xi))).2) (by simp [stubStep, h])
          have h2 := runWith_withLatch_inr_pure (stubNoYStep H a x) (chainBad a x)
            (q := (a', Sum.inl (i, xi))) cont u (max u (i.val + 1)) b
            (x i.succ, (H (a', Sum.inl (i, xi))).2) (by simp [stubNoYStep, h])
          exact h1.trans ((ih _ hu' _).trans h2.symm)
        · have h1 := runWith_withLatch_inr_pure (stubStep H a x y) (chainBad a x)
            (q := (a', Sum.inl (i, xi))) cont u u b (H (a', Sum.inl (i, xi)))
            (by simp [stubStep, h])
          have h2 := runWith_withLatch_inr_pure (stubNoYStep H a x) (chainBad a x)
            (q := (a', Sum.inl (i, xi))) cont u u b (H (a', Sum.inl (i, xi)))
            (by simp [stubNoYStep, h])
          exact h1.trans ((ih _ (by simp only [Sum.elim_inr] at hu; omega) _).trans h2.symm)
      | inr xd =>
        have hnot : ¬(a' = a ∧ d ≤ u ∧ xd = x ⟨d, Nat.lt_succ_self d⟩) :=
          fun ⟨_, hle, _⟩ => by omega
        have h1 := runWith_withLatch_inr_pure (stubStep H a x y) (chainBad a x)
          (q := (a', Sum.inr xd)) cont u u b (H (a', Sum.inr xd)) (by simp [stubStep, hnot])
        have h2 := runWith_withLatch_inr_pure (stubNoYStep H a x) (chainBad a x)
          (q := (a', Sum.inr xd)) cont u u b (H (a', Sum.inr xd)) (by simp [stubNoYStep])
        exact h1.trans ((ih _ (by simp only [Sum.elim_inr] at hu; omega) _).trans h2.symm)

/-- Bad-event mass averaged over the unlocked chain suffix `rest` under `stubNoYStep`. -/
@[expose] public noncomputable def stubBadMass {α : Type}
    [Fintype X] [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (u : ℕ) (pref : Fin d → X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α) : ℝ :=
  (Fintype.card (Fin d → X) : ℝ)⁻¹ *
    ∑ rest : Fin d → X,
      ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
          (chainBad a (chainVec x0 (mergeTail u pref rest)))) p (u, false)).toOuterMeasure
        {z : α × ℕ × Bool | match z with | (_, (_, flag)) => flag = true}).toReal

private theorem latch_bad_toReal_eq_one {α : Type} [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : Fin (d + 1) → X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α) (u : ℕ) :
    ((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (u, true)).toOuterMeasure
      {z | z.2.2 = true}).toReal = 1 := by
  let μ := runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (u, true)
  have hsup : ∀ z ∈ μ.support, z.2.2 = true := fun z hz =>
    runWith_withLatch_invariant (stubNoYStep H a x) (chainBad a x) (fun _ b => b = true)
      (fun _ _ _ hb _ _ _ => by simp [hb]) p rfl hz
  have h1 : μ.toOuterMeasure {z | z.2.2 = true} = 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' z, Set.indicator {z | z.2.2 = true} (fun z => μ z) z
        = ∑' z, μ z := tsum_congr fun z => by
          by_cases hz : z ∈ μ.support
          · exact Set.indicator_of_mem (hsup z hz) _
          · simp [(μ.apply_eq_zero_iff z).mpr hz]
      _ = 1 := μ.tsum_coe
  rw [h1]
  exact ENNReal.toReal_one

private theorem stubBadMass_le_of_not_hit {α : Type} [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (u : ℕ) (pref : Fin d → X) (idx : Fin d) (target : X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    {B : ℝ} (hB : stubBadMass H a x0 u pref p ≤ B) :
    (Fintype.card (Fin d → X) : ℝ)⁻¹ *
      ∑ rest : Fin d → X,
        ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
            (chainBad a (chainVec x0 (mergeTail u pref rest)))) p
          (u, decide (target = rest idx))).toOuterMeasure {z | z.2.2 = true}).toReal ≤
      (Fintype.card X : ℝ)⁻¹ + B := by
  have hterm : ∀ rest : Fin d → X,
      ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
          (chainBad a (chainVec x0 (mergeTail u pref rest)))) p
        (u, decide (target = rest idx))).toOuterMeasure {z | z.2.2 = true}).toReal ≤
      (if target = rest idx then (1 : ℝ) else 0) +
        ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
            (chainBad a (chainVec x0 (mergeTail u pref rest)))) p
          (u, false)).toOuterMeasure {z | z.2.2 = true}).toReal := fun rest => by
    by_cases heq : target = rest idx
    · simp only [heq, decide_true, ↓reduceIte, latch_bad_toReal_eq_one]
      have hnn : 0 ≤ ((runWith
          (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
            (chainBad a (chainVec x0 (mergeTail u pref rest)))) p
          (u, false)).toOuterMeasure {z | z.2.2 = true}).toReal := ENNReal.toReal_nonneg
      linarith
    · simp [heq]
  have hsum :
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
          ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
              (chainBad a (chainVec x0 (mergeTail u pref rest)))) p
            (u, decide (target = rest idx))).toOuterMeasure {z | z.2.2 = true}).toReal ≤
        (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
          ((if target = rest idx then (1 : ℝ) else 0) +
            ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
                (chainBad a (chainVec x0 (mergeTail u pref rest)))) p
              (u, false)).toOuterMeasure {z | z.2.2 = true}).toReal) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rest _ => hterm rest) (by positivity)
  rw [Finset.sum_add_distrib, mul_add, avg_eq_coord_eq idx target] at hsum
  exact hsum.trans (add_le_add le_rfl hB)

private theorem stubNoY_withLatch_query_eq {α : Type} [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : Fin (d + 1) → X)
    (q : VdeDomain Salt X d)
    (cont : VdeRange X mLen → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (u u' : ℕ) (r : VdeRange X mLen) (flag : Bool)
    (hs : stubNoYStep H a x q u = PMF.pure (r, u'))
    (hb : chainBad a x u q r u' = flag) :
    runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x))
        (OracleComp.query (Sum.inr q) >>= cont) (u, false) =
      runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x))
        (cont r) (u', flag) := by
  simpa [hb] using runWith_withLatch_inr_pure (stubNoYStep H a x) (chainBad a x)
    cont u u' false r hs

/-- Averaged evaluation of a functional `eval` over the unlocked chain suffix `rest` under
`OracleComp.withLatch (stubNoYStep ...) (chainBad ...)`. -/
@[expose] public noncomputable def stubLatchAvg {α : Type}
    [Fintype X] [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ) (u : ℕ) (pref : Fin d → X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α) : ℝ :=
  (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
    eval rest (runWith (OracleComp.withLatch
      (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
      (chainBad a (chainVec x0 (mergeTail u pref rest)))) p (u, false))

private theorem stubLatchAvg_step_eq {α : Type} [Fintype X] [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ) (u : ℕ) (pref : Fin d → X)
    (q : VdeDomain Salt X d) (r : VdeRange X mLen)
    (cont : VdeRange X mLen → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (hs : ∀ rest, stubNoYStep H a (chainVec x0 (mergeTail u pref rest)) q u = PMF.pure (r, u))
    (hb : ∀ rest, chainBad a (chainVec x0 (mergeTail u pref rest)) u q r u = false) :
    stubLatchAvg H a x0 eval u pref (OracleComp.query (Sum.inr q) >>= cont) =
      stubLatchAvg H a x0 eval u pref (cont r) :=
  congrArg ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun rest _ => by
    rw [stubNoY_withLatch_query_eq H a _ q cont u u r false (hs rest) (hb rest)])

private theorem stubLatchAvg_flag_le {α : Type} [Fintype X] [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ) (u : ℕ) (pref : Fin d → X)
    (q : VdeDomain Salt X d) (idx : Fin d) (target : X)
    (cont : VdeRange X mLen → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (hs : ∀ rest, stubNoYStep H a (chainVec x0 (mergeTail u pref rest)) q u = PMF.pure (H q, u))
    (hb : ∀ rest, chainBad a (chainVec x0 (mergeTail u pref rest)) u q (H q) u =
      decide (target = rest idx))
    {step B : ℝ}
    (h_flag : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
      eval rest (runWith (OracleComp.withLatch
        (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
        (chainBad a (chainVec x0 (mergeTail u pref rest))))
        (cont (H q)) (u, decide (target = rest idx))) ≤ step + B) :
    stubLatchAvg H a x0 eval u pref (OracleComp.query (Sum.inr q) >>= cont) ≤ step + B :=
  (congrArg ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun rest _ => by
    rw [stubNoY_withLatch_query_eq H a _ q cont u u (H q) (decide (target = rest idx))
      (hs rest) (hb rest)])).le.trans h_flag

private theorem avg_le_of_forall {β : Type} [Fintype β] [Nonempty β] (f : β → ℝ) {B : ℝ}
    (h : ∀ b, f b ≤ B) : (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f b ≤ B := by
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul Finset.univ _ B fun b _ => h b)
    (inv_nonneg.mpr hβ.le)).trans_eq (by simp [nsmul_eq_mul])

private theorem stubLatchAvg_inl_unlock_le {α : Type} [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ)
    {u guard : ℕ} (_hgu : u < guard) (_hgd : guard ≤ d) (pref : Fin d → X)
    (i : Fin d) (hi : i.val = u) (xi : X) (hxi : xi = chainVec x0 pref i.castSucc)
    (cont : VdeRange X mLen → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (h_upd : ∀ rest r μ, eval (Function.update rest ⟨u, by omega⟩ r) μ = eval rest μ)
    {B : ℝ} (hih : ∀ r pref', stubLatchAvg H a x0 eval (u + 1) pref' (cont r) ≤ B) :
    stubLatchAvg H a x0 eval u pref (OracleComp.query (Sum.inr (a, Sum.inl (i, xi))) >>= cont) ≤
      B := by
  let idx : Fin d := ⟨u, by omega⟩
  unfold stubLatchAvg
  conv_lhs =>
    arg 2
    arg 2
    ext rest
    rw [stubNoY_withLatch_query_eq H a _ (a, Sum.inl (i, xi)) cont u (u + 1)
      (rest idx, (H (a, Sum.inl (i, xi))).2) false
      (by
        have hci := chainVec_castSucc_eq_of_le x0 u pref rest (by omega : i.val ≤ u)
        have hsucc : chainVec x0 (mergeTail u pref rest) i.succ = rest idx := by
          have hi_eq : i = idx := Fin.ext hi
          change mergeTail u pref rest i = rest idx
          simp [mergeTail, hi_eq, idx]
        simp [stubNoYStep, hci, hxi, show i.val ≤ u by omega, hsucc,
          show max u (i.val + 1) = u + 1 by omega])
      (by simp [chainBad, show ¬ u < i.val by omega]),
      ← mergeTail_succ_update (by omega) pref rest]
  rw [sum_pi_eq_avg_update idx]
  dsimp only [idx]
  simp_rw [Function.update_self, mergeTail_update_eq (by omega : u < d) pref _ _, h_upd]
  exact avg_le_of_forall _ fun r => hih _ _

/-- Unified query-bounded induction engine for `stubNoYStep` under `OracleComp.withLatch`. -/
public theorem stubLatchAvg_le {α : Type} [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ)
    {guard T u : ℕ} (hgd : guard ≤ d) (base step : ℝ) (hstep_nn : 0 ≤ step)
    (h_pure : ∀ u' (_pref' : Fin d → X) v, u' ≤ guard →
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
        eval rest (PMF.pure (v, u', false)) ≤ base)
    (h_sample : ∀ rest m (μ : unifSpec m → PMF (α × ℕ × Bool)),
      eval rest ((PMF.uniformOfFintype (unifSpec m)).bind μ) =
        (Fintype.card (unifSpec m) : ℝ)⁻¹ * ∑ r : unifSpec m, eval rest (μ r))
    (h_upd : ∀ u' (hu' : u' < guard) rest r μ,
      eval (Function.update rest ⟨u', Nat.lt_of_lt_of_le hu' hgd⟩ r) μ = eval rest μ)
    (h_flag : ∀ u' pref' (idx : Fin d) target q B, u' ≤ guard →
      stubLatchAvg H a x0 eval u' pref' q ≤ B →
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
        eval rest (runWith (OracleComp.withLatch
          (stubNoYStep H a (chainVec x0 (mergeTail u' pref' rest)))
          (chainBad a (chainVec x0 (mergeTail u' pref' rest))))
          q (u', decide (target = rest idx))) ≤ step + B)
    (pref : Fin d → X)
    {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α}
    (hp : p.IsQueryBounded T) (hu : u + T ≤ guard) :
    stubLatchAvg H a x0 eval u pref p ≤ base + (T : ℝ) * step := by
  induction hp generalizing u pref with
  | pure v n =>
    exact (show stubLatchAvg H a x0 eval u pref (pure v) ≤ base by
      simpa [stubLatchAvg, runWith_pure] using h_pure u pref v (by omega)).trans
      (by linarith [mul_nonneg (Nat.cast_nonneg n) hstep_nn])
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      unfold stubLatchAvg
      rw [Finset.sum_congr rfl fun rest _ => by rw [runWith_inl_bind, h_sample]]
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm, Finset.sum_comm, Finset.mul_sum]
      simp only [Sum.elim_inl, add_zero]
      exact avg_le_of_forall _ fun r => ih r pref (by simpa using hu)
    | inr dq =>
      simp only [Sum.elim_inr] at hu ⊢
      have hmono : base + (n : ℝ) * step ≤ base + ((n + 1 : ℕ) : ℝ) * step := by
        push_cast
        linarith
      have hadd : step + (base + (n : ℝ) * step) = base + ((n + 1 : ℕ) : ℝ) * step := by
        push_cast
        ring
      rcases dq with ⟨a', body⟩
      by_cases ha : a' = a
      · subst ha
        rcases body with ⟨i, xi⟩ | xd
        · by_cases hle : i.val ≤ u
          · by_cases hxi : xi = chainVec x0 pref i.castSucc
            · by_cases hlt : i.val < u
              · rw [stubLatchAvg_step_eq H a' x0 eval u pref _
                  (chainVec x0 pref i.succ, (H (a', Sum.inl (i, xi))).2) cont
                  (fun r => by
                    rw [stubNoYStep, ite_eq_left ⟨rfl, hle, by
                      rw [chainVec_castSucc_eq_of_le x0 u pref r hle, hxi]⟩,
                      max_eq_left (by omega : i.val + 1 ≤ u)]
                    simp [chainVec, mergeTail, hlt])
                  (fun _ => by simp [chainBad, show ¬ u < i.val by omega])]
                exact (ih _ pref (by omega)).trans hmono
              · exact (stubLatchAvg_inl_unlock_le H a' x0 eval (by omega) hgd pref i (by omega)
                  xi hxi cont (h_upd u (by omega)) fun r pref' => ih r pref' (by omega)).trans hmono
            · rw [stubLatchAvg_step_eq H a' x0 eval u pref _ (H (a', Sum.inl (i, xi))) cont
                (fun r => by simp [stubNoYStep, chainVec_castSucc_eq_of_le x0 u pref r hle, hxi])
                (fun _ => by simp [chainBad, show ¬ u < i.val by omega])]
              exact (ih _ pref (by omega)).trans hmono
          · exact (stubLatchAvg_flag_le H a' x0 eval u pref _ ⟨i.val - 1, by omega⟩ xi cont
              (fun _ => by simp [stubNoYStep, hle])
              (fun r => by simp [chainBad, Nat.lt_of_not_ge hle,
                chainVec_castSucc_eq_rest_of_gt x0 u pref r (Nat.lt_of_not_ge hle)])
              (h_flag u pref ⟨i.val - 1, by omega⟩ xi _ _ (by omega)
                (ih _ pref (by omega)))).trans_eq hadd
        · exact (stubLatchAvg_flag_le H a' x0 eval u pref _ ⟨d - 1, by omega⟩ xd cont
            (fun _ => by simp [stubNoYStep])
            (fun r => by simp [chainBad, show u < d by omega,
              chainVec_last_eq_rest_of_lt x0 u pref r (by omega)])
            (h_flag u pref ⟨d - 1, by omega⟩ xd _ _ (by omega)
              (ih _ pref (by omega)))).trans_eq hadd
      · rw [stubLatchAvg_step_eq H a x0 eval u pref _ (H (a', body)) cont
          (fun _ => by cases body <;> simp [stubNoYStep, ha])
          (fun _ => by cases body <;> simp [chainBad, ha])]
        exact (ih _ pref (by omega)).trans hmono

/-- **Sharp `T / |X|` bad-latch bound.** For any `T`-query program with `u + T <= d`, the
probability of latching `chainBad` under `stubNoYStep` is at most `T / |X|` (no factor of `d`,
no collision term). -/
public theorem stubBadMass_le {α : Type} [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    {T u : ℕ} (pref : Fin d → X)
    {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α}
    (hp : p.IsQueryBounded T) (hu : u + T ≤ d) :
    stubBadMass H a x0 u pref p ≤ (T : ℝ) / (Fintype.card X : ℝ) := by
  let eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ :=
    fun _ μ => (μ.toOuterMeasure {z | z.2.2 = true}).toReal
  have h := stubLatchAvg_le H a x0 eval (guard := d) le_rfl 0 (Fintype.card X : ℝ)⁻¹
    (by positivity)
    (fun u' _ v _ => by
      have hz : ∀ rest : Fin d → X, eval rest (PMF.pure (v, u', false)) = 0 := fun rest => by
        rw [show eval rest _ = ((PMF.pure (v, u', false)).toOuterMeasure {z | z.2.2 = true}).toReal
          from rfl, PMF.toOuterMeasure_apply, tsum_eq_single (v, u', false)]
        · simp
        · intro z hz; simp [PMF.pure_apply, hz]
      simp [hz])
    (fun _ m μ => by
      dsimp only [eval]
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (ne_top_of_le_ne_top ENNReal.one_ne_top (by
            rw [PMF.toOuterMeasure_apply]
            exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq (PMF.tsum_coe _)))]
      simp_rw [ENNReal.toReal_mul]
      rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul])
    (fun _ _ _ _ _ => rfl)
    (fun u' pref' idx target q _ _ hB => stubBadMass_le_of_not_hit H a x0 u' pref' idx target q hB)
    pref hp hu
  simpa only [stubLatchAvg, stubBadMass, eval, zero_add, div_eq_mul_inv] using h

/-- Pointwise decoupling bound comparing `plantChain` with `stubNoYStep` for any post-processing
`k : alpha -> PMF Bool`. -/
public theorem abs_plantChain_bind_sub_stubNoY_le {α : Type}
    [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : Fin (d + 1) → X)
    (y : BitString mLen)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (k : α → PMF Bool) (hp : p.IsQueryBounded T) (hTd : T ≤ d) :
    |((ProbComp.eval (p.run fun q => pure (plantChain H a x y q))).bind k true).toReal -
        (((runWith (stubNoYStep H a x) p 0).map Prod.fst).bind k true).toReal| ≤
      ((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p
          (0, false)).toOuterMeasure {z | match z with | (_, _, flag) => flag = true}).toReal := by
  have hiub := identicalUntilBad_realStep_stubStep H a x y
  have hdiff := hiub.abs_sub_le p (0, false) (fun z => k z.1) true
  have hbind (h : (q : VdeDomain Salt X d) → StateT ℕ PMF (VdeRange X mLen)) :
      ((runWith (OracleComp.withLatch h (chainBad a x)) p (0, false)).bind fun z => k z.1) =
        ((runWith h p 0).map Prod.fst).bind k := by
    have hm : ((runWith (OracleComp.withLatch h (chainBad a x)) p (0, false)).bind
        fun z => k z.1) =
        (((runWith (OracleComp.withLatch h (chainBad a x)) p (0, false)).map
          (Prod.map id Prod.fst)).map Prod.fst).bind k := by
      rw [PMF.map_comp, PMF.bind_map]; rfl
    rw [hm, runWith_withLatch_map_fst]
  rw [hbind (realStep H a x y), runWith_realStep_map_fst,
    runWith_stubStep_eq_noY H a x y hp (by omega) false,
    hbind (stubNoYStep H a x), hiub.bad_eq p (0, false),
    runWith_stubStep_eq_noY H a x y hp (by omega) false] at hdiff
  exact hdiff

/-- **Core pre-depth-`d` decoupling lemma.** For any `T`-query Boolean program with `T <= d`,
replacing `plantChain H a (chainVec x0 tail) y` with the mask-free lazy oracle `stubNoYStep`
shifts the acceptance probability (averaged over uniform `tail : Fin d -> X`) by at most
`T / |X|`. -/
public theorem abs_plantChain_sub_stubNoY_le [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X] {T : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (y : BitString mLen)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool)
    (hp : p.IsQueryBounded T) (hTd : T ≤ d) :
    |((Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          Pr[p.run fun q => pure (plantChain H a (chainVec x0 tail) y q)]) -
        ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
          (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst) true).toReal)| ≤
      (T : ℝ) / (Fintype.card X : ℝ) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun tail _ => by
      simpa only [PMF.bind_pure] using
        abs_plantChain_bind_sub_stubNoY_le H a (chainVec x0 tail) y p PMF.pure hp hTd))
    (by positivity)).trans ?_
  have heq : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
        ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
            (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
          {z | z.2.2 = true}).toReal =
      stubBadMass H a x0 0 (fun _ => x0) p := by
    unfold stubBadMass; simp_rw [mergeTail_zero]
  exact heq.le.trans (stubBadMass_le H a x0 (fun _ => x0) hp (by omega))


end LazyUnlock

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
