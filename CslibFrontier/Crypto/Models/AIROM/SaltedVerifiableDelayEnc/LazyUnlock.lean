/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Planting
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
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

private theorem stubBadMass_inl_le {α : Type} [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    {u T : ℕ} (pref : Fin d → X) (a' : Salt) (i : Fin d) (xi : X)
    (cont : VdeRange X mLen → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (ih : ∀ r u' pref', u' + (T - 1) ≤ d → stubBadMass H a x0 u' pref' (cont r) ≤
      ((T - 1 : ℕ) : ℝ) / (Fintype.card X : ℝ))
    (hT : 1 ≤ T) (hu : u + T ≤ d) :
    stubBadMass H a x0 u pref (ProbOracleComp.query (a', Sum.inl (i, xi)) >>= cont) ≤
      (T : ℝ) / (Fintype.card X : ℝ) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hstep : ((T - 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) ≤ (T : ℝ) / (Fintype.card X : ℝ) := by
    gcongr; omega
  have hadd : (Fintype.card X : ℝ)⁻¹ + ((T - 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) =
      (T : ℝ) / (Fintype.card X : ℝ) := by
    rw [inv_eq_one_div, ← add_div]
    congr 1
    exact_mod_cast (by omega : 1 + (T - 1) = T)
  by_cases ha : a' = a
  · subst ha
    by_cases hle : i.val ≤ u
    · have hci := fun rest => chainVec_castSucc_eq_of_le x0 u pref rest hle
      by_cases hxi : xi = chainVec x0 pref i.castSucc
      · by_cases hlt : i.val < u
        · have hmax : max u (i.val + 1) = u := max_eq_left (by omega)
          have heq : stubBadMass H a' x0 u pref
              (ProbOracleComp.query (a', Sum.inl (i, xi)) >>= cont) =
              stubBadMass H a' x0 u pref
                (cont (chainVec x0 pref i.succ, (H (a', Sum.inl (i, xi))).2)) := by
            unfold stubBadMass
            congr 1
            refine Finset.sum_congr rfl fun rest _ => ?_
            have hsucc : chainVec x0 (mergeTail u pref rest) i.succ = chainVec x0 pref i.succ := by
              simp [chainVec, mergeTail, hlt]
            simp [OracleComp.withLatch_apply, stubNoYStep, chainBad, hci, hxi, hle, hsucc, hmax,
              show ¬ u < i.val by omega]
          exact heq.le.trans ((ih _ u pref (by omega)).trans hstep)
        · have hne : i.val = u := by omega
          have hi_eq : i = ⟨u, by omega⟩ := Fin.ext hne
          have hmax : max u (i.val + 1) = u + 1 := by omega
          unfold stubBadMass
          have hrew : ∀ rest : Fin d → X,
              ((runWith (OracleComp.withLatch
                  (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
                  (chainBad a' (chainVec x0 (mergeTail u pref rest))))
                (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont)
                (u, false)).toOuterMeasure {z | z.2.2 = true}).toReal =
              ((runWith (OracleComp.withLatch (stubNoYStep H a' (chainVec x0 (mergeTail (u + 1)
                    (Function.update pref ⟨u, by omega⟩ (rest ⟨u, by omega⟩)) rest)))
                  (chainBad a' (chainVec x0 (mergeTail (u + 1)
                    (Function.update pref ⟨u, by omega⟩ (rest ⟨u, by omega⟩)) rest))))
                (cont (rest ⟨u, by omega⟩, (H (a', Sum.inl (i, xi))).2))
                (u + 1, false)).toOuterMeasure {z | z.2.2 = true}).toReal := fun rest => by
            have hsucc : chainVec x0 (mergeTail u pref rest) i.succ = rest ⟨u, by omega⟩ := by
              change mergeTail u pref rest i = rest ⟨u, by omega⟩
              simp [mergeTail, hi_eq]
            have hstep' := runWith_withLatch_inr_pure
              (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
              (chainBad a' (chainVec x0 (mergeTail u pref rest)))
              (q := (a', Sum.inl (i, xi))) cont u (u + 1) false
              (rest ⟨u, by omega⟩, (H (a', Sum.inl (i, xi))).2)
              (by simp [stubNoYStep, hci, hxi, hle, hsucc, hmax])
            have hbad0 : chainBad a' (chainVec x0 (mergeTail u pref rest)) u
                (a', Sum.inl (i, xi))
                (rest ⟨u, by omega⟩, (H (a', Sum.inl (i, xi))).2) (u + 1) = false := by
              simp [chainBad, show ¬ u < i.val by omega]
            rw [hbad0, Bool.false_or] at hstep'
            rw [show (runWith (OracleComp.withLatch
                    (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
                    (chainBad a' (chainVec x0 (mergeTail u pref rest))))
                  (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont)
                  (u, false)).toOuterMeasure {z | z.2.2 = true} = _ from
                congrArg (fun μ => μ.toOuterMeasure {z | z.2.2 = true}) hstep',
              mergeTail_succ_update (by omega) pref rest]
          refine (congrArg ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ·)
            (Finset.sum_congr rfl fun rest _ => hrew rest)).le.trans ?_
          rw [sum_pi_eq_avg_update ⟨u, by omega⟩]
          have hsimp : ∀ r : X,
              (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
                ((runWith (OracleComp.withLatch (stubNoYStep H a' (chainVec x0 (mergeTail (u + 1)
                      (Function.update pref ⟨u, by omega⟩ (Function.update rest ⟨u, by omega⟩ r
                        ⟨u, by omega⟩)) (Function.update rest ⟨u, by omega⟩ r))))
                    (chainBad a' (chainVec x0 (mergeTail (u + 1)
                      (Function.update pref ⟨u, by omega⟩ (Function.update rest ⟨u, by omega⟩ r
                        ⟨u, by omega⟩)) (Function.update rest ⟨u, by omega⟩ r)))))
                  (cont (Function.update rest ⟨u, by omega⟩ r ⟨u, by omega⟩,
                    (H (a', Sum.inl (i, xi))).2))
                  (u + 1, false)).toOuterMeasure {z | z.2.2 = true}).toReal =
              stubBadMass H a' x0 (u + 1) (Function.update pref ⟨u, by omega⟩ r)
                (cont (r, (H (a', Sum.inl (i, xi))).2)) := fun r => by
            unfold stubBadMass
            refine congrArg ((Fintype.card (Fin d → X) : ℝ)⁻¹ * ·)
              (Finset.sum_congr rfl fun rest _ => ?_)
            have hmt : mergeTail (u + 1) (Function.update pref ⟨u, by omega⟩ r)
                (Function.update rest ⟨u, by omega⟩ r) =
                mergeTail (u + 1) (Function.update pref ⟨u, by omega⟩ r) rest := by
              funext j
              by_cases hj : j.val < u + 1
              · simp [mergeTail, hj]
              · have hne' : j ≠ ⟨u, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; simp only at this; omega
                simp [mergeTail, hj, Function.update_of_ne hne']
            rw [Function.update_self, hmt]
          simp_rw [hsimp]
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
            (ih _ (u + 1) _ (by omega)).trans hstep) (by positivity)).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hX.ne']
      · have heq : stubBadMass H a' x0 u pref
            (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont) =
            stubBadMass H a' x0 u pref (cont (H (a', Sum.inl (i, xi)))) := by
          unfold stubBadMass
          congr 1
          refine Finset.sum_congr rfl fun rest _ => ?_
          have hstep' := runWith_withLatch_inr_pure
            (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
            (chainBad a' (chainVec x0 (mergeTail u pref rest)))
            (q := (a', Sum.inl (i, xi))) cont u u false (H (a', Sum.inl (i, xi)))
            (by simp [stubNoYStep, hci, hxi])
          have hbad0 : chainBad a' (chainVec x0 (mergeTail u pref rest)) u
              (a', Sum.inl (i, xi)) (H (a', Sum.inl (i, xi))) u = false := by
            simp [chainBad, show ¬ u < i.val by omega]
          rw [hbad0, Bool.false_or] at hstep'
          exact congrArg (fun μ => (μ.toOuterMeasure {z | z.2.2 = true}).toReal) hstep'
        exact heq.le.trans ((ih _ u pref (by omega)).trans hstep)
    · have hgt : u < i.val := Nat.lt_of_not_ge hle
      have heq : stubBadMass H a' x0 u pref
          (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont) =
          (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
            ((runWith (OracleComp.withLatch (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
                (chainBad a' (chainVec x0 (mergeTail u pref rest))))
              (cont (H (a', Sum.inl (i, xi))))
              (u, decide (xi = rest ⟨i.val - 1, by omega⟩))).toOuterMeasure
                {z | z.2.2 = true}).toReal := by
        unfold stubBadMass
        congr 1
        refine Finset.sum_congr rfl fun rest _ => ?_
        have hci := chainVec_castSucc_eq_rest_of_gt x0 u pref rest hgt
        have hstep' := runWith_withLatch_inr_pure
          (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
          (chainBad a' (chainVec x0 (mergeTail u pref rest)))
          (q := (a', Sum.inl (i, xi))) cont u u false (H (a', Sum.inl (i, xi)))
          (by simp [stubNoYStep, hle])
        have hbad1 : chainBad a' (chainVec x0 (mergeTail u pref rest)) u
            (a', Sum.inl (i, xi)) (H (a', Sum.inl (i, xi))) u =
            decide (xi = rest ⟨i.val - 1, by omega⟩) := by
          simp [chainBad, hgt, hci]
        rw [hbad1, Bool.false_or] at hstep'
        exact congrArg (fun μ => (μ.toOuterMeasure {z | z.2.2 = true}).toReal) hstep'
      exact heq.le.trans ((stubBadMass_le_of_not_hit H a' x0 u pref ⟨i.val - 1, by omega⟩ xi
        (cont (H (a', Sum.inl (i, xi)))) (ih _ u pref (by omega))).trans_eq hadd)
  · have heq : stubBadMass H a x0 u pref
        (OracleComp.query (Sum.inr (a', Sum.inl (i, xi))) >>= cont) =
        stubBadMass H a x0 u pref (cont (H (a', Sum.inl (i, xi)))) := by
      unfold stubBadMass
      congr 1
      refine Finset.sum_congr rfl fun rest _ => ?_
      have hstep' := runWith_withLatch_inr_pure
        (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
        (chainBad a (chainVec x0 (mergeTail u pref rest)))
        (q := (a', Sum.inl (i, xi))) cont u u false (H (a', Sum.inl (i, xi)))
        (by simp [stubNoYStep, ha])
      have hbad0 : chainBad a (chainVec x0 (mergeTail u pref rest)) u
          (a', Sum.inl (i, xi)) (H (a', Sum.inl (i, xi))) u = false := by
        simp [chainBad, ha]
      rw [hbad0, Bool.false_or] at hstep'
      exact congrArg (fun μ => (μ.toOuterMeasure {z | z.2.2 = true}).toReal) hstep'
    exact heq.le.trans ((ih _ u pref (by omega)).trans hstep)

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
  induction hp generalizing u pref with
  | pure v n =>
    have hz : stubBadMass H a x0 u pref (pure v) = 0 := by
      unfold stubBadMass
      have h0 : ∀ rest : Fin d → X,
          (runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
            (chainBad a (chainVec x0 (mergeTail u pref rest)))) (pure v) (u, false)).toOuterMeasure
              {z | z.2.2 = true} = 0 := fun rest => by
        rw [runWith_pure, PMF.toOuterMeasure_apply]
        simp [PMF.pure_apply]
      simp only [h0, ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero]
    rw [hz]
    positivity
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      have hcard : (0 : ℝ) < Fintype.card (unifSpec m) := by
        exact_mod_cast Fintype.card_pos (α := unifSpec m)
      have hrew : stubBadMass H a x0 u pref (OracleComp.query (Sum.inl m) >>= cont) =
          (Fintype.card (unifSpec m) : ℝ)⁻¹ * ∑ r : unifSpec m,
            stubBadMass H a x0 u pref (cont r) := by
        unfold stubBadMass
        have hterm : ∀ rest : Fin d → X,
            ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
                (chainBad a (chainVec x0 (mergeTail u pref rest))))
              (OracleComp.query (Sum.inl m) >>= cont) (u, false)).toOuterMeasure
                {z | z.2.2 = true}).toReal =
            (Fintype.card (unifSpec m) : ℝ)⁻¹ * ∑ r : unifSpec m,
              ((runWith (OracleComp.withLatch
                  (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
                  (chainBad a (chainVec x0 (mergeTail u pref rest))))
                (cont r) (u, false)).toOuterMeasure {z | z.2.2 = true}).toReal := fun rest => by
          rw [runWith_inl_bind, PMF.toOuterMeasure_bind_apply, tsum_fintype,
            ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (ne_top_of_le_ne_top ENNReal.one_ne_top (by
                rw [PMF.toOuterMeasure_apply]
                exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq
                  (PMF.tsum_coe _)))]
          simp_rw [ENNReal.toReal_mul]
          rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        simp_rw [hterm, ← Finset.mul_sum, mul_left_comm (Fintype.card (Fin d → X) : ℝ)⁻¹]
        rw [Finset.sum_comm]
      rw [hrew]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
        ih r pref (by simpa using hu)) (by positivity)).trans_eq ?_
      simp only [Sum.elim_inl, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ hcard.ne']
    | inr dq =>
      simp only [Sum.elim_inr] at hu ⊢
      rcases dq with ⟨a', body⟩
      cases body with
      | inl ip =>
        exact stubBadMass_inl_le H a x0 pref a' ip.1 ip.2 cont
          (fun r u' pref' hu' => ih r pref' (by omega)) (by omega) hu
      | inr xd =>
        have hlt : u < d := by omega
        have hadd : (Fintype.card X : ℝ)⁻¹ + (n : ℝ) / (Fintype.card X : ℝ) =
            ((n + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
          rw [inv_eq_one_div, ← add_div]
          push_cast; ring
        by_cases ha : a' = a
        · subst ha
          have heq : stubBadMass H a' x0 u pref
              (OracleComp.query (Sum.inr (a', Sum.inr xd)) >>= cont) =
              (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X,
                ((runWith (OracleComp.withLatch
                    (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
                    (chainBad a' (chainVec x0 (mergeTail u pref rest))))
                  (cont (H (a', Sum.inr xd)))
                  (u, decide (xd = rest ⟨d - 1, by omega⟩))).toOuterMeasure
                    {z | z.2.2 = true}).toReal := by
            unfold stubBadMass
            congr 1
            refine Finset.sum_congr rfl fun rest _ => ?_
            have hlast := chainVec_last_eq_rest_of_lt x0 u pref rest hlt
            have hstep' := runWith_withLatch_inr_pure
              (stubNoYStep H a' (chainVec x0 (mergeTail u pref rest)))
              (chainBad a' (chainVec x0 (mergeTail u pref rest)))
              (q := (a', Sum.inr xd)) cont u u false (H (a', Sum.inr xd))
              (by simp [stubNoYStep])
            have hbad1 : chainBad a' (chainVec x0 (mergeTail u pref rest)) u
                (a', Sum.inr xd) (H (a', Sum.inr xd)) u =
                decide (xd = rest ⟨d - 1, by omega⟩) := by
              simp [chainBad, hlt, hlast]
            rw [hbad1, Bool.false_or] at hstep'
            exact congrArg (fun μ => (μ.toOuterMeasure {z | z.2.2 = true}).toReal) hstep'
          exact heq.le.trans ((stubBadMass_le_of_not_hit H a' x0 u pref ⟨d - 1, by omega⟩ xd
            (cont (H (a', Sum.inr xd))) (ih _ pref (by omega))).trans_eq hadd)
        · have heq : stubBadMass H a x0 u pref
              (OracleComp.query (Sum.inr (a', Sum.inr xd)) >>= cont) =
              stubBadMass H a x0 u pref (cont (H (a', Sum.inr xd))) := by
            unfold stubBadMass
            congr 1
            refine Finset.sum_congr rfl fun rest _ => ?_
            have hstep' := runWith_withLatch_inr_pure
              (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
              (chainBad a (chainVec x0 (mergeTail u pref rest)))
              (q := (a', Sum.inr xd)) cont u u false (H (a', Sum.inr xd))
              (by simp [stubNoYStep])
            have hbad0 : chainBad a (chainVec x0 (mergeTail u pref rest)) u
                (a', Sum.inr xd) (H (a', Sum.inr xd)) u = false := by
              simp [chainBad, ha]
            rw [hbad0, Bool.false_or] at hstep'
            exact congrArg (fun μ => (μ.toOuterMeasure {z | z.2.2 = true}).toReal) hstep'
          have hstep : (n : ℝ) / (Fintype.card X : ℝ) ≤
              ((n + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
            gcongr; omega
          exact heq.le.trans ((ih _ pref (by omega)).trans hstep)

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
  have hpoint : ∀ tail : Fin d → X,
      |Pr[p.run fun q => pure (plantChain H a (chainVec x0 tail) y q)] -
          (((runWith (stubNoYStep H a (chainVec x0 tail)) p 0).map Prod.fst) true).toReal| ≤
        ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
            (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
          {z | z.2.2 = true}).toReal := fun tail => by
    let x := chainVec x0 tail
    have hiub := identicalUntilBad_realStep_stubStep H a x y
    have hdiff := hiub.abs_sub_le p (0, false) (fun z => PMF.pure z.1) true
    have hreal : ((runWith (OracleComp.withLatch (realStep H a x y) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure z.1) =
        ProbComp.eval (p.run fun q => pure (plantChain H a x y q)) := by
      have hm : ((runWith (OracleComp.withLatch (realStep H a x y) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure z.1) =
          ((runWith (OracleComp.withLatch (realStep H a x y) (chainBad a x)) p (0, false)).map
            (Prod.map id Prod.fst)).map Prod.fst := by
        rw [PMF.map_comp]
        rfl
      rw [hm, runWith_withLatch_map_fst, runWith_realStep_map_fst]
    have hstub : ((runWith (OracleComp.withLatch (stubStep H a x y) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure z.1) =
        (runWith (stubNoYStep H a x) p 0).map Prod.fst := by
      rw [runWith_stubStep_eq_noY H a x y hp (by omega) false]
      have hm : ((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p
          (0, false)).bind fun z => PMF.pure z.1) =
          ((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (0, false)).map
            (Prod.map id Prod.fst)).map Prod.fst := by
        rw [PMF.map_comp]
        rfl
      rw [hm, runWith_withLatch_map_fst]
    rw [hreal, hstub, hiub.bad_eq p (0, false),
      runWith_stubStep_eq_noY H a x y hp (by omega) false] at hdiff
    exact hdiff
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun tail _ => hpoint tail))
    (by positivity)).trans ?_
  have heq : (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ tail : Fin d → X,
        ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 tail))
            (chainBad a (chainVec x0 tail))) p (0, false)).toOuterMeasure
          {z | z.2.2 = true}).toReal =
      stubBadMass H a x0 0 (fun _ => x0) p := by
    unfold stubBadMass
    simp_rw [mergeTail_zero]
  exact heq.le.trans (stubBadMass_le H a x0 (fun _ => x0) hp (by omega))


end LazyUnlock

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
