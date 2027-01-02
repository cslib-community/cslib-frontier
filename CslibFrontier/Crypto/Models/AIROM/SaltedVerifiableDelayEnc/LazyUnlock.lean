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
open scoped Probability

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
private noncomputable def realStep [DecidableEq Salt] [DecidableEq X]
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
private noncomputable def stubStep [DecidableEq Salt] [DecidableEq X]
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

private theorem runWith_realStep_map_fst {α : Type} [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : Fin (d + 1) → X)
    (y : BitString mLen) (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (u : ℕ) : (runWith (realStep H a x y) p u).map Prod.fst =
      ProbComp.eval (p.run fun q => pure (plantChain H a x y q)) := by
  induction p using OracleComp.induction generalizing u with
  | pure v => simp [runWith_pure, run_pure, ProbComp.eval_pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | ⟨a', body⟩
    · rw [runWith_inl_bind, ProbOracleComp.run, OracleComp.interpret_bind,
        OracleComp.interpret_query, ProbComp.eval_bind, PMF.map_bind]
      simpa only [OracleComp.sumHandler, ProbComp.eval_unifFin, ProbOracleComp.run] using
        congrArg _ (funext fun r => ih r u)
    · rw [runWith_inr_bind, ProbOracleComp.run, OracleComp.interpret_bind,
        OracleComp.interpret_query]
      simp only [OracleComp.sumHandler, pure_bind]
      rcases body with ⟨i, xi⟩ | xd
      · by_cases h : a' = a ∧ xi = x i.castSucc <;>
          simp only [realStep, plantChain, h, and_self, ↓reduceIte, PMF.pure_bind,
            ProbOracleComp.run, ih]
      · by_cases h : a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩ <;>
          simp only [realStep, plantChain, h, and_self, ↓reduceIte, PMF.pure_bind,
            ProbOracleComp.run, ih]

private theorem identicalUntilBad_realStep_stubStep [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : Fin (d + 1) → X)
    (y : BitString mLen) :
    IdenticalUntilBad (OracleComp.withLatch (realStep H a x y) (chainBad a x))
      (OracleComp.withLatch (stubStep H a x y) (chainBad a x)) OracleComp.FlagBad :=
  identicalUntilBad_withLatch _ _ _ fun ⟨a', body⟩ u r u' hbad => by
    rcases body with ⟨i, xi⟩ | xd
    · simp only [chainBad, decide_eq_false_iff_not] at hbad
      by_cases h : a' = a ∧ xi = x i.castSucc
      · simp [realStep, stubStep, h.1, h.2, Nat.le_of_not_lt fun hlt => hbad ⟨h.1, hlt, h.2⟩]
      · have h' : ¬(a' = a ∧ i.val ≤ u ∧ xi = x i.castSucc) := fun ⟨h1, _, h3⟩ => h ⟨h1, h3⟩
        simp [realStep, stubStep, h, h']
    · simp only [chainBad, decide_eq_false_iff_not] at hbad
      by_cases h : a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩
      · simp [realStep, stubStep, h.1, h.2, Nat.le_of_not_lt fun hlt => hbad ⟨h.1, hlt, h.2⟩]
      · have h' : ¬(a' = a ∧ d ≤ u ∧ xd = x ⟨d, Nat.lt_succ_self d⟩) :=
          fun ⟨h1, _, h3⟩ => h ⟨h1, h3⟩
        simp [realStep, stubStep, h, h']

private theorem runWith_stubStep_eq_noY {α : Type} [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : Fin (d + 1) → X)
    (y : BitString mLen) {T u : ℕ}
    {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α}
    (hp : p.IsQueryBounded T) (hu : u + T ≤ d) (b : Bool) :
    runWith (OracleComp.withLatch (stubStep H a x y) (chainBad a x)) p (u, b) =
      runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (u, b) := by
  induction hp generalizing u b with
  | pure v n => simp [runWith_pure]
  | liftBind q cont n hcont ih =>
    rcases q with m | ⟨a', body⟩
    · exact (runWith_inl_bind ..).trans ((congrArg _ (funext fun r =>
        ih r (by simpa using hu) b)).trans (runWith_inl_bind ..).symm)
    · simp only [Sum.elim_inr] at hu
      rw [runWith_inr_bind, runWith_inr_bind, OracleComp.withLatch_apply,
        OracleComp.withLatch_apply, show stubStep H a x y (a', body) u =
          stubNoYStep H a x (a', body) u by cases body <;>
            simp [stubStep, stubNoYStep, show ¬ d ≤ u by omega]]
      cases body <;> dsimp only [stubNoYStep] <;>
        (try split_ifs) <;> simp only [PMF.monad_map_eq_map, PMF.pure_map, PMF.pure_bind] <;>
        exact ih _ (by omega) _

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
        {z | OracleComp.FlagBad z.2}).toReal

private theorem latch_bad_toReal_eq_one {α : Type} [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : Fin (d + 1) → X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α) (u : ℕ) :
    ((runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (u, true)).toOuterMeasure
      {z | OracleComp.FlagBad z.2}).toReal = 1 := by
  let μ := runWith (OracleComp.withLatch (stubNoYStep H a x) (chainBad a x)) p (u, true)
  have hsup : ∀ z ∈ μ.support, OracleComp.FlagBad z.2 := fun z hz =>
    runWith_withLatch_invariant (stubNoYStep H a x) (chainBad a x) (fun _ b => b = true)
      (fun _ _ _ hb _ _ _ => by simp [hb]) p rfl hz
  rw [show μ.toOuterMeasure {z | OracleComp.FlagBad z.2} = 1 by
    rw [PMF.toOuterMeasure_apply]
    refine (tsum_congr fun z => ?_).trans μ.tsum_coe
    by_cases hz : z ∈ μ.support
    · exact Set.indicator_of_mem (hsup z hz) _
    · simp [(μ.apply_eq_zero_iff z).mpr hz]]
  exact ENNReal.toReal_one

private theorem stubBadMass_le_of_not_hit {α : Type} [Fintype X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (u : ℕ) (pref : Fin d → X) (idx : Fin d) (target : X)
    (p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    {B : ℝ} (hB : stubBadMass H a x0 u pref p ≤ B) :
    let m := fun (rest : Fin d → X) (b : Bool) =>
      ((runWith (OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
          (chainBad a (chainVec x0 (mergeTail u pref rest)))) p (u, b)).toOuterMeasure
        {z | OracleComp.FlagBad z.2}).toReal
    (Fintype.card (Fin d → X) : ℝ)⁻¹ *
      ∑ rest : Fin d → X, m rest (decide (target = rest idx)) ≤
      (Fintype.card X : ℝ)⁻¹ + B := by
  intro m
  have hterm : ∀ rest : Fin d → X,
      m rest (decide (target = rest idx)) ≤
        (if target = rest idx then (1 : ℝ) else 0) + m rest false := fun rest => by
    by_cases heq : target = rest idx
    · simp only [heq, decide_true, ↓reduceIte, m, latch_bad_toReal_eq_one]
      linarith [ENNReal.toReal_nonneg (a := (runWith (OracleComp.withLatch
        (stubNoYStep H a (chainVec x0 (mergeTail u pref rest)))
        (chainBad a (chainVec x0 (mergeTail u pref rest)))) p (u, false)).toOuterMeasure
        {z | OracleComp.FlagBad z.2})]
    · simp [heq]
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun rest _ => hterm rest)
    (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin d → X) : ℝ)⁻¹)
  rw [Finset.sum_add_distrib, mul_add, avg_eq_coord_eq idx target] at hsum
  exact hsum.trans (add_le_add le_rfl hB)

private noncomputable abbrev stubLatch [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (u : ℕ) (pref r : Fin d → X) :=
  OracleComp.withLatch (stubNoYStep H a (chainVec x0 (mergeTail u pref r)))
    (chainBad a (chainVec x0 (mergeTail u pref r)))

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

private theorem stubLatchAvg_query_eq {α : Type} [Fintype X] [DecidableEq Salt] [DecidableEq X]
    {H : VdeDomain Salt X d → VdeRange X mLen} {a : Salt} {x0 : X} {u u' : ℕ}
    {eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ} {pref : Fin d → X} {q : VdeDomain Salt X d}
    {r : (Fin d → X) → VdeRange X mLen} {flag : (Fin d → X) → Bool}
    {cont : VdeRange X mLen → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α}
    (hs : ∀ r', stubNoYStep H a (chainVec x0 (mergeTail u pref r')) q u = PMF.pure (r r', u'))
    (hb : ∀ r', chainBad a (chainVec x0 (mergeTail u pref r')) u q (r r') u' = flag r') :
    stubLatchAvg H a x0 eval u pref (OracleComp.query (.inr q) >>= cont) =
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest,
        eval rest (runWith (stubLatch H a x0 u pref rest) (cont (r rest)) (u', flag rest)) :=
  congrArg _ (Finset.sum_congr rfl fun rest _ => by
    rw [runWith_inr_bind, OracleComp.withLatch_apply, hs rest, PMF.monad_map_eq_map,
      PMF.pure_map, PMF.pure_bind]
    dsimp only
    rw [hb rest, Bool.false_or])

private theorem avg_le_of_forall {β : Type} [Fintype β] [Nonempty β] (f : β → ℝ) {B : ℝ}
    (h : ∀ b, f b ≤ B) : (Fintype.card β : ℝ)⁻¹ * ∑ b, f b ≤ B :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul Finset.univ _ B fun b _ => h b)
    (by positivity)).trans_eq (by simp [nsmul_eq_mul,
      (by exact_mod_cast Fintype.card_pos (α := β) : (0 : ℝ) < Fintype.card β).ne'])

private theorem stubLatchAvg_inl_unlock_le {α : Type} [Fintype X] [DecidableEq Salt] [DecidableEq X]
    {H : VdeDomain Salt X d → VdeRange X mLen} {a : Salt} {x0 : X} {u : ℕ} {pref : Fin d → X}
    {eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ} {i : Fin d} (hi : i.val = u) {xi : X}
    (hxi : xi = chainVec x0 pref i.castSucc) {B : ℝ}
    (cont : VdeRange X mLen → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α)
    (h_upd : ∀ rest r μ, eval (Function.update rest ⟨u, by omega⟩ r) μ = eval rest μ)
    (hih : ∀ r pref', stubLatchAvg H a x0 eval (u + 1) pref' (cont r) ≤ B) :
    stubLatchAvg H a x0 eval u pref (OracleComp.query (.inr (a, .inl (i, xi))) >>= cont) ≤ B := by
  have : Nonempty X := ⟨x0⟩
  rw [stubLatchAvg_query_eq (u' := u + 1) (flag := fun _ => false)
    (r := fun rest => (rest ⟨u, by omega⟩, (H (a, .inl (i, xi))).2)) (fun rest => by
      simp [stubNoYStep, hxi, show i.val ≤ u by omega, show max u (i.val + 1) = u + 1 by omega,
        chainVec_castSucc_eq_of_le x0 u pref rest (by omega : i.val ≤ u),
        show chainVec x0 (mergeTail u pref rest) i.succ = rest ⟨u, by omega⟩ from
          show mergeTail u pref rest i = rest ⟨u, by omega⟩ by
            simp [mergeTail, show i = ⟨u, by omega⟩ from Fin.ext hi]])
    (fun _ => by simp [chainBad, show ¬ u < i.val by omega])]
  simp_rw [stubLatch, ← mergeTail_succ_update (by omega : u < d) pref _]
  rw [sum_pi_eq_avg_update ⟨u, by omega⟩]
  simp_rw [Function.update_self, mergeTail_update_eq (by omega : u < d) pref _ _, h_upd]
  exact avg_le_of_forall _ fun r => hih _ _

/-- Unified query-bounded induction engine for `stubNoYStep` under `OracleComp.withLatch`. -/
public theorem stubLatchAvg_le {α : Type} [Fintype X] [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    (eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ) {guard T u : ℕ} (hgd : guard ≤ d)
    (base step : ℝ) (hstep_nn : 0 ≤ step) (h_pure : ∀ u' v, u' ≤ guard →
      (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest, eval rest (PMF.pure (v, u', false)) ≤ base)
    (h_sample : ∀ rest m (μ : unifSpec m → PMF (α × ℕ × Bool)), eval rest
      ((PMF.uniformOfFintype (unifSpec m)).bind μ) = (Fintype.card (unifSpec m) : ℝ)⁻¹ * ∑ r,
        eval rest (μ r))
    (h_upd : ∀ u' (hu' : u' < guard) rest r μ, eval (Function.update rest
      ⟨u', Nat.lt_of_lt_of_le hu' hgd⟩ r) μ = eval rest μ)
    (h_flag : ∀ u' pref' (idx : Fin d) target q B, u' ≤ guard → stubLatchAvg H a x0 eval u' pref'
      q ≤ B → (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest, eval rest (runWith (OracleComp.withLatch
        (stubNoYStep H a (chainVec x0 (mergeTail u' pref' rest)))
        (chainBad a (chainVec x0 (mergeTail u' pref' rest)))) q
        (u', decide (target = rest idx))) ≤ step + B)
    (pref : Fin d → X) {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α}
    (hp : p.IsQueryBounded T) (hu : u + T ≤ guard) :
    stubLatchAvg H a x0 eval u pref p ≤ base + (T : ℝ) * step := by
  have : Nonempty X := ⟨x0⟩
  induction hp generalizing u pref with
  | pure v n =>
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hstep_nn))
    simpa [stubLatchAvg, runWith_pure] using h_pure u v (by omega)
  | liftBind q cont n hcont ih =>
    rcases q with m | ⟨a', body⟩
    · unfold stubLatchAvg
      rw [Finset.sum_congr rfl fun _ _ => by rw [runWith_inl_bind, h_sample]]
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm, Finset.sum_comm, Finset.mul_sum]
      exact avg_le_of_forall _ fun r => ih r pref (by simpa using hu)
    · simp only [Sum.elim_inr] at hu ⊢
      have hmono : base + (n : ℝ) * step ≤ base + ((n + 1 : ℕ) : ℝ) * step := by
        linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.le_succ n)) hstep_nn]
      have hadd : step + (base + (n : ℝ) * step) = base + ((n + 1 : ℕ) : ℝ) * step := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_left_comm, add_comm step]
      have hpass {r} (hs : ∀ rest, stubNoYStep H a (chainVec x0 (mergeTail u pref rest))
          (a', body) u = PMF.pure (r, u)) (hb : ∀ rest, chainBad a (chainVec x0
          (mergeTail u pref rest)) u (a', body) r u = false) := (stubLatchAvg_query_eq (u' := u)
          (r := fun _ => r) (flag := fun _ => false) hs hb).trans_le ((ih r pref (by omega)).trans
            hmono)
      have hbad (idx : Fin d) (target : X) (hs : ∀ rest, stubNoYStep H a
          (chainVec x0 (mergeTail u pref rest)) (a', body) u = PMF.pure (H (a', body), u))
          (hb : ∀ rest, chainBad a (chainVec x0 (mergeTail u pref rest)) u (a', body)
            (H (a', body)) u = decide (target = rest idx)) := (stubLatchAvg_query_eq (u' := u)
          (r := fun _ => H (a', body)) hs hb).trans_le ((h_flag u pref idx target _ _ (by omega)
            (ih _ pref (by omega))).trans_eq hadd)
      by_cases ha : a' = a
      · subst ha
        rcases body with ⟨i, xi⟩ | xd
        · by_cases hle : i.val ≤ u
          · by_cases hxi : xi = chainVec x0 pref i.castSucc
            · by_cases hlt : i.val < u
              · exact hpass (r := (chainVec x0 pref i.succ, (H (a', .inl (i, xi))).2))
                  (fun r => by
                    rw [stubNoYStep, ite_eq_left ⟨rfl, hle,
                      (chainVec_castSucc_eq_of_le x0 u pref r hle).symm ▸ hxi⟩,
                      max_eq_left (by omega)]
                    simp [chainVec, mergeTail, hlt])
                  fun _ => by simp [chainBad, show ¬ u < i.val by omega]
              · exact (stubLatchAvg_inl_unlock_le (by omega) hxi cont (h_upd u (by omega))
                  fun r pref' => ih r pref' (by omega)).trans hmono
            · exact hpass (r := H (a', .inl (i, xi))) (fun r => by simp [stubNoYStep, hxi,
                chainVec_castSucc_eq_of_le x0 u pref r hle])
                fun _ => by simp [chainBad, show ¬ u < i.val by omega]
          · exact hbad ⟨i.val - 1, by omega⟩ xi (fun _ => by simp [stubNoYStep, hle]) fun r => by
              simp [chainBad, Nat.lt_of_not_ge hle,
                chainVec_castSucc_eq_rest_of_gt x0 u pref r (Nat.lt_of_not_ge hle)]
        · exact hbad ⟨d - 1, by omega⟩ xd (fun _ => by simp [stubNoYStep]) fun r => by
            simp [chainBad, show u < d by omega, chainVec_last_eq_rest_of_lt x0 u pref r (by omega)]
      · exact hpass (r := H (a', body)) (fun _ => by cases body <;> simp [stubNoYStep, ha])
          fun _ => by cases body <;> simp [chainBad, ha]

/-- **Sharp `T / |X|` bad-latch bound.** For any `T`-query program with `u + T <= d`, the
probability of latching `chainBad` under `stubNoYStep` is at most `T / |X|` (no factor of `d`,
no collision term). -/
public theorem stubBadMass_le {α : Type} [Fintype X]
    [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X)
    {T u : ℕ} (pref : Fin d → X)
    {p : ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) α}
    (hp : p.IsQueryBounded T) (hu : u + T ≤ d) :
    stubBadMass H a x0 u pref p ≤ (T : ℝ) / (Fintype.card X : ℝ) := by
  let eval : (Fin d → X) → PMF (α × ℕ × Bool) → ℝ :=
    fun _ μ => (μ.toOuterMeasure {z | OracleComp.FlagBad z.2}).toReal
  have h := stubLatchAvg_le H a x0 eval (guard := d) le_rfl 0 (Fintype.card X : ℝ)⁻¹
    (by positivity)
    (fun u' v _ => by
      have hz : ∀ rest : Fin d → X, eval rest (PMF.pure (v, u', false)) = 0 := fun _ => by
        dsimp only [eval]
        rw [PMF.toOuterMeasure_apply, tsum_eq_single (v, u', false)]
        · simp [OracleComp.FlagBad]
        · exact fun z hz => by simp [PMF.pure_apply, hz]
      simp_rw [hz]
      simp)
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
          (0, false)).toOuterMeasure {z | OracleComp.FlagBad z.2}).toReal := by
  have hiub := identicalUntilBad_realStep_stubStep H a x y
  have hdiff := hiub.abs_sub_le p (0, false) (fun z => k z.1) true
  have hbind (h : (q : VdeDomain Salt X d) → StateT ℕ PMF (VdeRange X mLen)) :
      ((runWith (OracleComp.withLatch h (chainBad a x)) p (0, false)).bind fun z => k z.1) =
        ((runWith h p 0).map Prod.fst).bind k := by
    rw [show ((runWith (OracleComp.withLatch h (chainBad a x)) p (0, false)).bind
        fun z => k z.1) = (((runWith (OracleComp.withLatch h (chainBad a x)) p (0, false)).map
          (Prod.map id Prod.fst)).map Prod.fst).bind k by
        rw [PMF.map_comp, PMF.bind_map]
        rfl, runWith_withLatch_map_fst]
  rw [hbind (realStep H a x y), runWith_realStep_map_fst,
    runWith_stubStep_eq_noY H a x y hp (by omega) false,
    hbind (stubNoYStep H a x), hiub.bad_eq p (0, false),
    runWith_stubStep_eq_noY H a x y hp (by omega) false] at hdiff
  exact hdiff

/-- **Core pre-depth-`d` decoupling lemma.** For any `T`-query Boolean program with `T <= d`,
replacing `plantChain H a (chainVec x0 tail) y` with the mask-free lazy oracle `stubNoYStep`
shifts the acceptance probability (averaged over uniform `tail : Fin d -> X`) by at most
`T / |X|`. -/
public theorem abs_plantChain_sub_stubNoY_le [Fintype X]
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
  have hbad := stubBadMass_le H a x0 (u := 0) (fun _ => x0) hp (by omega)
  simp only [stubBadMass, mergeTail_zero] at hbad
  exact hbad

end LazyUnlock

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
