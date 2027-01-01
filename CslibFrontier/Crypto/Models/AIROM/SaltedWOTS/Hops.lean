/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.ChainPlant
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `latchHandler` Difference Lemma and Adaptive Query-Hit Bounds

Provides `evalBad` (reusing `OracleComp.latchHandler`), `abs_run_diff_le_evalBad`, the adaptive
query-hit bound `avg_patch_evalBad_le`, and helper averaging lemmas used by `BelowCut`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `latchHandler` Difference Lemma and Adaptive Query-Hit Bounds -/

/-- Run `p` against deterministic oracle `H₀` while latching `true` on any query satisfying
`bad`, reusing `OracleComp.latchHandler`. -/
@[expose] public def evalBad {D R α : Type} (H₀ : D → R) (bad : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) α) : ProbComp Bool :=
  (ProbOracleComp.runState p
    (OracleComp.latchHandler (fun q => (pure (H₀ q) : ProbComp R)) (fun q _ => bad q))).run false
    >>= fun vb => pure vb.2

private theorem prob_evalBad_query_inl {D R α : Type} (H₀ : D → R) (bad : D → Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) α) :
    Pr[evalBad H₀ bad (OracleComp.query (Sum.inl m) >>= cont)] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalBad H₀ bad (cont c)] := by
  have heq : evalBad H₀ bad (OracleComp.query (Sum.inl m) >>= cont) =
      ProbComp.unifFin m >>= fun c => evalBad H₀ bad (cont c) := by
    simp only [evalBad, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem prob_evalBad_state {D R α : Type} (H₀ : D → R) (bad : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) α) (s : Bool) :
    (ProbOracleComp.runState p
      (OracleComp.latchHandler (fun x => (pure (H₀ x) : ProbComp R)) (fun x _ => bad x))).run s
      >>= (fun vb => pure vb.2) =
    (ProbOracleComp.runState p
      (OracleComp.latchHandler (fun x => (pure (H₀ x) : ProbComp R)) (fun x _ => bad x))).run false
      >>= (fun vb => pure (s || vb.2)) := by
  induction p using OracleComp.induction generalizing s with
  | pure v => simp [runState_pure]
  | query_bind q' cont' ih =>
    cases q' with
    | inl m =>
      change (ProbComp.unifFin m >>= fun c => _) = (ProbComp.unifFin m >>= fun c => _)
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c s)
    | inr x =>
      have h1 : (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont') =
          (ProbOracleComp.query (spec := fun _ : D => R) x >>= cont') := rfl
      rw [h1, runState_bind, runState_query, StateT.run_bind, StateT.run_bind]
      simp only [StateT.run, OracleComp.latchHandler_apply, map_pure, pure_bind, Bool.false_or]
      rw [show (runState (cont' (H₀ x)) _ (s || bad x)) =
          (runState (cont' (H₀ x)) _).run (s || bad x) from rfl,
        show (runState (cont' (H₀ x)) _ (bad x)) =
          (runState (cont' (H₀ x)) _).run (bad x) from rfl,
        ih (H₀ x) (s || bad x)]
      have hr := congrArg (· >>= fun b => pure (s || b)) (ih (H₀ x) (bad x))
      simp only [bind_assoc, pure_bind] at hr
      rw [hr]
      simp [Bool.or_assoc]

private theorem prob_evalBad_query_inr {D R α : Type} (H₀ : D → R) (bad : D → Bool) (q : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α) :
    Pr[evalBad H₀ bad (OracleComp.query (Sum.inr q) >>= cont)] =
      if bad q then 1 else Pr[evalBad H₀ bad (cont (H₀ q))] := by
  have h1 : (OracleComp.query (Sum.inr q) >>= cont) =
      (ProbOracleComp.query (spec := fun _ : D => R) q >>= cont) := rfl
  by_cases hbq : bad q = true
  · have heq : evalBad H₀ bad (OracleComp.query (Sum.inr q) >>= cont) =
        (ProbOracleComp.runState (cont (H₀ q))
          (OracleComp.latchHandler (fun x => (pure (H₀ x) : ProbComp R))
            (fun x _ => bad x))).run true >>= fun vb => pure vb.2 := by
      rw [evalBad, h1, runState_bind, runState_query, StateT.run_bind]
      simp [StateT.run, OracleComp.latchHandler_apply, hbq]
    rw [heq, prob_evalBad_state, ite_eq_left hbq]
    have hconst : Pr[((ProbOracleComp.runState (cont (H₀ q))
          (OracleComp.latchHandler (fun x => (pure (H₀ x) : ProbComp R))
            (fun x _ => bad x))).run false >>= fun vb => pure (true || vb.2))] = 1 := by
      simp only [Bool.true_or]
      have : ProbComp.eval ((ProbOracleComp.runState (cont (H₀ q))
          (OracleComp.latchHandler (fun x => (pure (H₀ x) : ProbComp R))
            (fun x _ => bad x))).run false >>= fun _ => (pure true : ProbComp Bool)) =
          PMF.pure true := by
        rw [ProbComp.eval_bind]
        exact PMF.bind_const _ _
      exact (congrArg ENNReal.toReal (congrFun (congrArg DFunLike.coe this) true)).trans
        (by simp)
    exact hconst
  · have hbf : bad q = false := Bool.eq_false_iff.mpr hbq
    have heq : evalBad H₀ bad (OracleComp.query (Sum.inr q) >>= cont) =
        evalBad H₀ bad (cont (H₀ q)) := by
      rw [evalBad, h1, runState_bind, runState_query, StateT.run_bind]
      simp [evalBad, StateT.run, OracleComp.latchHandler_apply, hbf]
    rw [heq, ite_eq_right hbq]

/-- Two oracles agreeing wherever `bad = false` induce runs of `p >>= c` differing in acceptance
probability by at most `Pr[evalBad H₂ bad p]`. -/
public theorem abs_run_diff_le_evalBad {D R α : Type}
    (H₁ H₂ : D → R) (bad : D → Bool)
    (hagree : ∀ q : D, bad q = false → H₁ q = H₂ q)
    (p : ProbOracleComp (fun _ : D => R) α) (c : α → ProbComp Bool) :
    |Pr[ProbOracleComp.run p (fun q => pure (H₁ q)) >>= c] -
      Pr[ProbOracleComp.run p (fun q => pure (H₂ q)) >>= c]| ≤
      Pr[evalBad H₂ bad p] := by
  induction p using OracleComp.induction with
  | pure v => simp [evalBad, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hstep (H : D → R) :
          Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
              (fun q => pure (H q)) >>= c] =
            ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1),
              Pr[ProbOracleComp.run (cont a) (fun q => pure (H q)) >>= c] := by
        change Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
          (fun q => pure (H q)) >>= c] = _
        rw [run_bind]
        change Pr[(ProbComp.unifFin m >>= fun a =>
          ProbOracleComp.run (cont a) fun q => pure (H q)) >>= c] = _
        rw [bind_assoc, ProbComp.probability_bind, ProbComp.eval_unifFin,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
      rw [hstep H₁, hstep H₂]
      change _ ≤ Pr[evalBad H₂ bad (OracleComp.query (Sum.inl m) >>= cont)]
      rw [prob_evalBad_query_inl, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ih a)) (by positivity)
    | inr x =>
      have hstep (H : D → R) :
          Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont)
              (fun q => pure (H q)) >>= c] =
            Pr[ProbOracleComp.run (cont (H x)) (fun q => pure (H q)) >>= c] := by
        change Pr[ProbOracleComp.run (ProbOracleComp.query (spec := fun _ : D => R) x >>= cont)
          (fun q => pure (H q)) >>= c] = _
        simp
      rw [hstep H₁, hstep H₂]
      change _ ≤ Pr[evalBad H₂ bad (OracleComp.query (Sum.inr x) >>= cont)]
      rw [prob_evalBad_query_inr]
      by_cases hbx : bad x = true
      · rw [ite_eq_left hbx]
        have h1 := Probability.PMF.toReal_apply_le_one
          (ProbComp.eval (ProbOracleComp.run (cont (H₁ x)) (fun q => pure (H₁ q)) >>= c)) true
        have h2 := Probability.PMF.toReal_apply_le_one
          (ProbComp.eval (ProbOracleComp.run (cont (H₂ x)) (fun q => pure (H₂ q)) >>= c)) true
        exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := ProbComp.eval
          (ProbOracleComp.run (cont (H₂ x)) (fun q => pure (H₂ q)) >>= c) true)],
          by linarith [ENNReal.toReal_nonneg (a := ProbComp.eval
          (ProbOracleComp.run (cont (H₁ x)) (fun q => pure (H₁ q)) >>= c) true)]⟩
      · rw [ite_eq_right hbx, hagree x (Bool.eq_false_iff.mpr hbx)]
        exact ih (H₂ x)

/-- Hit predicate detecting queries `(a, i, r, k (i, r))` with `(i, r) ∈ S`. -/
@[expose] public def hitOn {Salt X : Type} {L w : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (S : Finset (Fin L × Fin w)) (k : Fin L × Fin w → X) :
    WotsDom Salt X L w → Bool
  | (a', i', r', x') => decide (a' = a ∧ (i', r') ∈ S ∧ x' = k (i', r'))

private theorem avg_hitOn_query_le {Salt X : Type} {L w : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (S : Finset (Fin L × Fin w))
    (k_hi : {u : Fin L × Fin w // u ∉ S} → X) (q : WotsDom Salt X L w) :
    ∑ k_lo : {u : Fin L × Fin w // u ∈ S} → X,
      (uniformOracle {u : Fin L × Fin w // u ∈ S} X k_lo).toReal *
        (if hitOn a S (patchTable S k_hi k_lo) q then (1 : ℝ) else 0) ≤
      1 / (Fintype.card X : ℝ) := by
  by_cases hq : q.1 = a ∧ (q.2.1, q.2.2.1) ∈ S
  · have heq (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
        (if hitOn a S (patchTable S k_hi k_lo) q then (1 : ℝ) else 0) =
          if k_lo ⟨(q.2.1, q.2.2.1), hq.2⟩ = q.2.2.2 then 1 else 0 := by
      simp [hitOn, hq.1, hq.2, patchTable, eq_comm]
    simp_rw [heq]
    exact (avg_uniform_coord_eq
      (⟨(q.2.1, q.2.2.1), hq.2⟩ : {u : Fin L × Fin w // u ∈ S}) q.2.2.2).le
  · have hz (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
        hitOn a S (patchTable S k_hi k_lo) q = false := by
      simp only [hitOn, decide_eq_false_iff_not]
      exact fun ⟨h1, h2, _⟩ => hq ⟨h1, h2⟩
    simp only [hz, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity

/-- For any `T`-query program running against a fixed oracle `H₀` independent of `k_lo`, the
probability of querying any `(a, i, r, k_lo (i, r))` with `(i, r) ∈ S` is at most `T / |X|`. -/
public theorem avg_patch_evalBad_le {Salt X α : Type} {L w T : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (S : Finset (Fin L × Fin w))
    (k_hi : {u : Fin L × Fin w // u ∉ S} → X)
    {p : ProbOracleComp (fun _ : WotsDom Salt X L w => X) α} (hp : p.IsQueryBounded T) :
    ∑ k_lo : {u : Fin L × Fin w // u ∈ S} → X,
      (uniformOracle {u : Fin L × Fin w // u ∈ S} X k_lo).toReal *
        Pr[evalBad H₀ (hitOn a S (patchTable S k_hi k_lo)) p] ≤
      (T : ℝ) / (Fintype.card X : ℝ) := by
  induction hp with
  | pure _ n =>
    simp only [evalBad, runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure,
      PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero,
      Finset.sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      have hstep (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
          Pr[evalBad H₀ (hitOn a S (patchTable S k_hi k_lo))
              (OracleComp.query (Sum.inl m) >>= cont)] =
            ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
              Pr[evalBad H₀ (hitOn a S (patchTable S k_hi k_lo)) (cont c)] :=
        prob_evalBad_query_inl H₀ _ m cont
      simp_rw [hstep, mul_left_comm _ (((m + 1 : ℕ) : ℝ)⁻¹), Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      rw [show (∑ x, (uniformOracle {u : Fin L × Fin w // u ∈ S} X x).toReal *
            ∑ i, Pr[evalBad H₀ (hitOn a S (patchTable S k_hi x)) (cont i)]) =
          ∑ i, ∑ x, (uniformOracle {u : Fin L × Fin w // u ∈ S} X x).toReal *
            Pr[evalBad H₀ (hitOn a S (patchTable S k_hi x)) (cont i)] by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      simp only [Sum.elim_inr]
      rw [Finset.sum_congr rfl fun k_lo _ => congrArg _ (prob_evalBad_query_inr H₀ _ q cont)]
      calc _ ≤ ∑ k_lo, (uniformOracle _ X k_lo).toReal *
                ((if hitOn a S (patchTable S k_hi k_lo) q then (1 : ℝ) else 0) +
                  Pr[evalBad H₀ (hitOn a S (patchTable S k_hi k_lo)) (cont (H₀ q))]) :=
              Finset.sum_le_sum fun k_lo _ => mul_le_mul_of_nonneg_left
                (by split_ifs <;> linarith [ENNReal.toReal_nonneg (a := ProbComp.eval
                  (evalBad H₀ (hitOn a S (patchTable S k_hi k_lo)) (cont (H₀ q))) true)])
                ENNReal.toReal_nonneg
        _ = (∑ k_lo, (uniformOracle _ X k_lo).toReal *
                (if hitOn a S (patchTable S k_hi k_lo) q then 1 else 0)) +
              ∑ k_lo, (uniformOracle _ X k_lo).toReal *
                Pr[evalBad H₀ (hitOn a S (patchTable S k_hi k_lo)) (cont (H₀ q))] := by
              simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ 1 / (Fintype.card X : ℝ) + (n : ℝ) / (Fintype.card X : ℝ) :=
              add_le_add (avg_hitOn_query_le a S k_hi q) (ih (H₀ q))
        _ = ((n + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
              rw [← add_div, Nat.cast_add, Nat.cast_one, add_comm]

/-! ### Subset-Splitting and Bind Averaging Helpers -/

/-- Condition a uniform expectation over `S0` on the coordinates in `S0 \ S` when `S ⊆ S0`. -/
public theorem avg_split_subset {α R : Type} [Finite α] [DecidableEq α]
    [Fintype R] [Nonempty R] {S S0 : Finset α} (hsub : S ⊆ S0)
    (k_hi0 : {u : α // u ∉ S0} → R)
    (g : (α → R) → ({u : α // u ∉ S} → R) → ℝ) {B : ℝ}
    (h : ∀ (k_hi : {u : α // u ∉ S} → R),
      ∑ k_lo : {u : α // u ∈ S} → R, (uniformOracle {u : α // u ∈ S} R k_lo).toReal *
        g (patchTable S k_hi k_lo) k_hi ≤ B) :
    ∑ k_lo0 : {u : α // u ∈ S0} → R, (uniformOracle {u : α // u ∈ S0} R k_lo0).toReal *
      g (patchTable S0 k_hi0 k_lo0) (fun u => patchTable S0 k_hi0 k_lo0 u.val) ≤ B := by
  have : Fintype α := Fintype.ofFinite α
  let Sdiff : Finset {u : α // u ∈ S0} := Finset.univ.filter fun u => u.val ∈ S
  rw [sum_uniform_split Sdiff]
  refine (Finset.sum_le_sum fun k_mid _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ R), one_mul])
  let k_hi : {u : α // u ∉ S} → R := fun ⟨u, hu⟩ =>
    if h0 : u ∈ S0 then k_mid ⟨⟨u, h0⟩, by simp [Sdiff, hu]⟩ else k_hi0 ⟨u, h0⟩
  let eS : {u : {v : α // v ∈ S0} // u ∈ Sdiff} ≃ {u : α // u ∈ S} :=
    { toFun := fun ⟨⟨u, _⟩, hs⟩ => ⟨u, (Finset.mem_filter.mp hs).2⟩
      invFun := fun ⟨u, hs⟩ => ⟨⟨u, hsub hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eT : ({u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) ≃ ({u : α // u ∈ S} → R) :=
    Equiv.arrowCongr eS (Equiv.refl R)
  have hmatch (kl : {u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) :
      patchTable S0 k_hi0 (patchTable Sdiff k_mid kl) = patchTable S k_hi (eT kl) :=
    funext fun u => by
      by_cases h0 : u ∈ S0
      · by_cases hs : u ∈ S
        · have hsd : (⟨u, h0⟩ : {v : α // v ∈ S0}) ∈ Sdiff :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          simp only [patchTable, dite_eq_left h0, dite_eq_left hs, dite_eq_left hsd, eT, eS,
            Equiv.arrowCongr_apply, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.refl_apply]
        · simp only [patchTable, dite_eq_left h0, dite_eq_right hs,
            dite_eq_right (show (⟨u, h0⟩ : {v // v ∈ S0}) ∉ Sdiff by simp [Sdiff, hs]), k_hi]
      · simp only [patchTable, dite_eq_right h0,
          dite_eq_right (show u ∉ S from fun h' => h0 (hsub h')), k_hi]
  have hhi (kl : {u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) :
      (fun u : {u : α // u ∉ S} => patchTable S k_hi (eT kl) u.val) = k_hi :=
    funext fun u => by simp [patchTable, u.property]
  simp_rw [hmatch, hhi]
  have hcard : Fintype.card ({u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) =
      Fintype.card ({u : α // u ∈ S} → R) := Fintype.card_congr eT
  have hsum :
      ∑ kl, (uniformOracle {u : {v : α // v ∈ S0} // u ∈ Sdiff} R kl).toReal *
        g (patchTable S k_hi (eT kl)) k_hi =
      ∑ kl, (uniformOracle {u : α // u ∈ S} R kl).toReal *
        g (patchTable S k_hi kl) k_hi := by
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard]
    exact Fintype.sum_equiv eT _ _ fun _ => rfl
  exact hsum.trans_le (h k_hi)

/-- Lift a uniform-table bound on the difference of two continuations across a fixed-oracle
program `p`. -/
public theorem avg_prob_bind_le {D R α β : Type} [Fintype β] [DecidableEq β]
    [Fintype R] [Nonempty R] (H : D → R) (p : ProbOracleComp (fun _ : D => R) α)
    (f₁ f₂ : (β → R) → α → ProbComp Bool) {B : ℝ}
    (hbase : ∀ v : α, ∑ k : β → R, (uniformOracle β R k).toReal *
      (Pr[f₁ k v] - Pr[f₂ k v]) ≤ B) :
    ∑ k : β → R, (uniformOracle β R k).toReal *
      (Pr[ProbOracleComp.run p (fun q => pure (H q)) >>= f₁ k] -
        Pr[ProbOracleComp.run p (fun q => pure (H q)) >>= f₂ k]) ≤ B := by
  induction p using OracleComp.induction with
  | pure v => simpa using hbase v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hrew (k : β → R) (f : α → ProbComp Bool) :
          Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
              (fun q => pure (H q)) >>= f] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
            Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f] := by
        change Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
          (fun q => pure (H q)) >>= f] = _
        rw [run_bind]
        change Pr[(ProbComp.unifFin m >>= fun c =>
          ProbOracleComp.run (cont c) fun q => pure (H q)) >>= f] = _
        rw [bind_assoc, ProbComp.probability_bind, ProbComp.eval_unifFin,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
      have hrew' (k : β → R) :
          Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
              (fun q => pure (H q)) >>= f₁ k] -
            Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
              (fun q => pure (H q)) >>= f₂ k] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
            (Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₁ k] -
              Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₂ k]) := by
        rw [hrew k (f₁ k), hrew k (f₂ k), ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hrew', mul_left_comm _ (((m + 1 : ℕ) : ℝ)⁻¹), Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      rw [show (∑ i : β → R, (uniformOracle β R i).toReal *
            ∑ c : Fin (m + 1),
              (Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₁ i] -
                Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₂ i])) =
          ∑ c : Fin (m + 1), ∑ i : β → R, (uniformOracle β R i).toReal *
            (Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₁ i] -
              Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₂ i]) by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr x =>
      have hrew (f : α → ProbComp Bool) :
          Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont)
              (fun q => pure (H q)) >>= f] =
          Pr[ProbOracleComp.run (cont (H x)) (fun q => pure (H q)) >>= f] := by
        change Pr[ProbOracleComp.run (ProbOracleComp.query (spec := fun _ : D => R) x >>= cont)
          (fun q => pure (H q)) >>= f] = _
        simp
      simp_rw [hrew]
      exact ih (H x)

end Cslib.Crypto.AIROM.SaltedWOTS
