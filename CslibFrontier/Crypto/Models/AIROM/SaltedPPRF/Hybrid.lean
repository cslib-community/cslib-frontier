/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Binary-Tree GGM Puncturable PRF: Hybrid Construction and Step Bound

This module defines the two-sided path hybrid `pprfHybridExp` for the depth-`d` salted binary-tree
GGM PPRF and proves the adjacent-hop `BF-ROM` bound `eval_pprfHybridExp_step_le` via slice
planting (`bfrom_slice_avg_le`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Hybrids

variable {Salt K : Type}

/-- Walk the last `rem` levels along `xstar` starting from node `u` at index `d - rem`, writing
each sibling into `acc` and returning `(finalAcc, finalNode)`. -/
private noncomputable def fillPprfM {d : ℕ} (a : Salt) (xstar : Fin d → Bool) :
    (rem : ℕ) → rem ≤ d → (Fin d → K) → K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) ((Fin d → K) × K)
  | 0, _, acc, u => pure (acc, u)
  | r + 1, hle, acc, u => do
    let idx : Fin d := ⟨d - (r + 1), by omega⟩
    let sib ← ProbOracleComp.query (a, u, !xstar idx)
    let next ← ProbOracleComp.query (a, u, xstar idx)
    fillPprfM a xstar r (by omega) (Function.update acc idx sib) next

private theorem fillPprfM_succ {d : ℕ} (a : Salt) (xstar : Fin d → Bool)
    {rem : ℕ} (hle : rem ≤ d) {r : ℕ} (hrem : rem = r + 1) (acc : Fin d → K) (u : K) :
    let idx : Fin d := ⟨d - (r + 1), by omega⟩
    fillPprfM a xstar rem hle acc u =
      ProbOracleComp.query (a, u, !xstar idx) >>= fun sib =>
        ProbOracleComp.query (a, u, xstar idx) >>= fun next =>
          fillPprfM a xstar r (by omega) (Function.update acc idx sib) next := by
  subst hrem
  rfl

/-- Pure specification of `fillPprfM` against a fixed oracle `H`. -/
private def fillPprf {d : ℕ} (H : Salt × K × Bool → K) (a : Salt) (xstar : Fin d → Bool) :
    (rem : ℕ) → rem ≤ d → (Fin d → K) → K → (Fin d → K) × K
  | 0, _, acc, u => (acc, u)
  | r + 1, hle, acc, u =>
    let idx : Fin d := ⟨d - (r + 1), by omega⟩
    fillPprf H a xstar r (by omega)
      (Function.update acc idx (H (a, u, !xstar idx))) (H (a, u, xstar idx))

private theorem run_fillPprfM (H : Salt × K × Bool → K) {d : ℕ} (a : Salt) (xstar : Fin d → Bool) :
    ∀ (rem : ℕ) (hle : rem ≤ d) (acc : Fin d → K) (u : K),
      (fillPprfM a xstar rem hle acc u).run (fun q => pure (H q)) =
        pure (fillPprf H a xstar rem hle acc u)
  | 0, _, _, _ => rfl
  | r + 1, hle, acc, u => by
    simp only [fillPprfM, fillPprf, run_bind, run_query, pure_bind]
    exact run_fillPprfM H a xstar r (by omega) _ _

/-- `fillPprf` matches `puncturePPRF` and `evalPPRF` on the last `rem` coordinates. -/
private theorem fillPprf_eq_puncture_eval (H : Salt × K × Bool → K) (a : Salt) :
    ∀ {d : ℕ} (xstar : Fin d → Bool) (rem : ℕ) (hle : rem ≤ d) (acc : Fin d → K) (u : K),
      let res := fillPprf H a xstar rem hle acc u
      let suf : Fin rem → Bool := fun j => xstar ⟨d - rem + j.val, by omega⟩
      (∀ (j : Fin d), j.val < d - rem → res.1 j = acc j) ∧
      (∀ (j : Fin rem), res.1 ⟨d - rem + j.val, by omega⟩ = puncturePPRF H a u suf j) ∧
      res.2 = evalPPRF H a u suf
  | _, _, 0, _, _, _ => ⟨fun _ _ => rfl, fun j => Fin.elim0 j, rfl⟩
  | d, xstar, r + 1, hle, acc, u => by
    let idx : Fin d := ⟨d - (r + 1), by omega⟩
    let suf : Fin (r + 1) → Bool := fun j => xstar ⟨d - (r + 1) + j.val, by omega⟩
    have htail : (fun j : Fin r => xstar ⟨d - r + j.val, by omega⟩) = Fin.tail suf := by
      funext j
      refine congrArg xstar (Fin.ext ?_)
      change d - r + j.val = d - (r + 1) + (j.val + 1)
      omega
    have ih := fillPprf_eq_puncture_eval H a xstar r (by omega)
      (Function.update acc idx (H (a, u, !xstar idx))) (H (a, u, xstar idx))
    refine ⟨fun j hj => ?_, fun j => ?_, ?_⟩
    · rw [fillPprf, ih.1 j (by omega), Function.update_of_ne (fun heq => by
        have hv : j.val = d - (r + 1) := congrArg Fin.val heq
        omega)]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · have hpos : (⟨d - (r + 1) + (0 : Fin (r + 1)).val, by omega⟩ : Fin d) = idx :=
          Fin.ext (by simp [idx])
        rw [fillPprf, hpos]
        dsimp only [idx] at ih ⊢
        rw [ih.1 ⟨d - (r + 1), by omega⟩ (by
          dsimp only
          omega), Function.update_self]
        simp [puncturePPRF]
      · have hpos : (⟨d - (r + 1) + j'.succ.val, by omega⟩ : Fin d) =
            ⟨d - r + j'.val, by omega⟩ := Fin.ext (by
          dsimp only [Fin.val_succ]
          omega)
        rw [fillPprf, hpos]
        dsimp only [idx] at ih ⊢
        rw [ih.2.1 j', htail, puncturePPRF, Fin.cons_succ]
        rfl
    · rw [fillPprf]
      dsimp only [idx] at ih ⊢
      rw [ih.2.2, htail]
      simp [evalPPRF, suf]

private theorem fillPprf_self_eq (H : Salt × K × Bool → K) (a : Salt) {d : ℕ}
    (xstar : Fin d → Bool) (acc : Fin d → K) (k : K) :
    fillPprf H a xstar d le_rfl acc k = (puncturePPRF H a k xstar, evalPPRF H a k xstar) := by
  have h := fillPprf_eq_puncture_eval H a xstar d le_rfl acc k
  have hsuf : (fun j : Fin d => xstar ⟨d - d + j.val, by omega⟩) = xstar :=
    funext fun j => congrArg xstar (Fin.ext (by simp))
  refine Prod.ext (funext fun j => ?_) (by simpa [hsuf] using h.2.2)
  have hj := h.2.1 j
  rw [hsuf] at hj
  simpa using hj

/-- Continuation after level `d - r`: fill the remaining `r` sibling nodes, pick either the real
tree output or a uniform `K`, and invoke `B`. -/
private noncomputable def pprfTailM [Fintype K] [Nonempty K] {d : ℕ}
    (a : Salt) (useRealY : Bool) (xstar : Fin d → Bool) (r : ℕ) (hle : r ≤ d)
    (acc : Fin d → K) (u : K)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    ProbOracleComp (fun _ : Salt × K × Bool => K) Bool := do
  let (copath, yReal) ← fillPprfM a xstar r hle acc u
  let y ← if useRealY then pure yReal else ProbOracleComp.sample ($ᵗ K)
  B (a, ⟨xstar, copath⟩, y)

/-- Hybrid `i` (`0 <= i <= d`) for either the real branch (`useRealY = true`) or the ideal branch
(`useRealY = false`). The first `i` siblings in `acc` are uniform and the remaining `d - i` are
derived from a uniform node `u` at depth `i`. -/
public noncomputable def pprfHybridExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {d : ℕ} (useRealY : Bool) (xstar : Fin d → Bool) (i : ℕ)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    ProbOracleComp (fun _ : Salt × K × Bool => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let acc ← ProbOracleComp.sample ($ᵗ (Fin d → K))
  let u ← ProbOracleComp.sample ($ᵗ K)
  if i ≤ d then pprfTailM a useRealY xstar (d - i) (Nat.sub_le d i) acc u B
  else B (a, ⟨xstar, acc⟩, u)

private theorem pprfTailM_full_eq [Fintype K] [Nonempty K] {d : ℕ}
    (H : Salt × K × Bool → K) (a : Salt) (useRealY : Bool) (xstar : Fin d → Bool)
    (acc : Fin d → K) (k : K)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    (pprfTailM a useRealY xstar d le_rfl acc k B).run (fun q => pure (H q)) =
      (if useRealY then
        B (a, ⟨xstar, puncturePPRF H a k xstar⟩, evalPPRF H a k xstar)
      else
        ProbOracleComp.sample ($ᵗ K) >>= fun y =>
          B (a, ⟨xstar, puncturePPRF H a k xstar⟩, y)).run (fun q => pure (H q)) := by
  simp only [pprfTailM, run_bind, run_fillPprfM, fillPprf_self_eq, pure_bind]

/-- At `i = 0`, `pprfHybridExp` matches `saltedPprfRealExp` or `saltedPprfIdealExp`. -/
public theorem prob_pprfHybridExp_zero [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {d : ℕ} (H : Salt × K × Bool → K) (useRealY : Bool) (xstar : Fin d → Bool)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    Pr[(pprfHybridExp useRealY xstar 0 B).run fun q => pure (H q)] =
      Pr[(if useRealY then saltedPprfRealExp xstar B else saltedPprfIdealExp xstar B).run
        fun q => pure (H q)] := by
  simp only [pprfHybridExp, Nat.zero_le, ↓reduceIte, Nat.sub_zero, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform]
  simp_rw [pprfTailM_full_eq]
  have hdrop (a : Salt) :
      ∑ acc : Fin d → K, (PMF.uniformOfFintype (Fin d → K) acc).toReal *
        (∑ k : K, (PMF.uniformOfFintype K k).toReal *
          Pr[(if useRealY then B (a, ⟨xstar, puncturePPRF H a k xstar⟩, evalPPRF H a k xstar)
              else ProbOracleComp.sample ($ᵗ K) >>= fun y =>
                B (a, ⟨xstar, puncturePPRF H a k xstar⟩, y)).run fun q => pure (H q)]) =
      ∑ k : K, (PMF.uniformOfFintype K k).toReal *
        Pr[(if useRealY then B (a, ⟨xstar, puncturePPRF H a k xstar⟩, evalPPRF H a k xstar)
            else ProbOracleComp.sample ($ᵗ K) >>= fun y =>
              B (a, ⟨xstar, puncturePPRF H a k xstar⟩, y)).run fun q => pure (H q)] := by
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal (PMF.uniformOfFintype (Fin d → K)), one_mul]
  simp_rw [hdrop]
  cases useRealY
  · simp only [Bool.false_eq_true, ↓reduceIte, saltedPprfIdealExp, run_bind, run_sample,
      run_punctureAndEvalM, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform]
  · simp only [↓reduceIte, saltedPprfRealExp, run_bind, run_sample, run_punctureAndEvalM,
      pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform]

/-- At `i = d`, the real and ideal hybrid branches coincide identically. -/
public theorem prob_pprfHybridExp_self [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {d : ℕ} (H : Salt × K × Bool → K) (xstar : Fin d → Bool)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    Pr[(pprfHybridExp true xstar d B).run fun q => pure (H q)] =
      Pr[(pprfHybridExp false xstar d B).run fun q => pure (H q)] := by
  simp only [pprfHybridExp, le_rfl, ↓reduceIte, Nat.sub_self, pprfTailM, fillPprfM,
    pure_bind, Bool.false_eq_true, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun acc _ => ?_)
  congr 1
  symm
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal (PMF.uniformOfFintype K), one_mul]

private theorem eval_bool_pair_eq [Fintype K] [Nonempty K] (b : Bool) (g : K → K → ℝ) :
    ∑ f : Bool → K, (uniformOracle Bool K f).toReal * g (f (!b)) (f b) =
      (Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u : K, g s u := by
  let e : (Bool → K) ≃ K × K :=
    { toFun := fun f => (f (!b), f b)
      invFun := fun p c => if c = b then p.2 else p.1
      left_inv := fun f => funext fun c => by cases b <;> cases c <;> simp
      right_inv := fun ⟨s, u⟩ => by cases b <;> simp }
  have hunif (f : Bool → K) :
      (uniformOracle Bool K f).toReal = (Fintype.card K : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ := by
    rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
      Fintype.card_bool, Nat.cast_pow, sq, mul_inv]
  simp_rw [hunif]
  have hsum : ∑ f : Bool → K, g (f (!b)) (f b) = ∑ p : K × K, g p.1 p.2 :=
    Fintype.sum_equiv e (fun f => g (f (!b)) (f b)) (fun p => g p.1 p.2) fun _ => rfl
  rw [← Finset.mul_sum, hsum, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring

private theorem sum_evalFlag_fillPprfM_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × Bool → K) (a : Salt) {d : ℕ} (xstar : Fin d → Bool) :
    ∀ (r : ℕ) (hle : r ≤ d) (acc : Fin d → K) (u : K)
      (next : K → (Fin d → K) × K → ProbComp Bool) {C : ℝ},
      (∀ v, ∑ k : K, Pr[next k v] ≤ C) →
      ∑ k : K, Pr[evalFlag H a k false (fillPprfM a xstar r hle acc u) (next k)] ≤
        C + (r : ℝ)
  | 0, _, acc, u, next, C, hnext => by
    have hrew (k : K) :
        Pr[evalFlag H a k false (pure (acc, u)) (next k)] = Pr[next k (acc, u)] := by
      simp [evalFlag, runState_pure, pure_bind]
    simp_rw [fillPprfM, hrew]
    simpa using hnext (acc, u)
  | r + 1, hle, acc, u, next, C, hnext => by
    let idx : Fin d := ⟨d - (r + 1), by omega⟩
    let acc' := Function.update acc idx (H (a, u, !xstar idx))
    let u' := H (a, u, xstar idx)
    have hrew (k : K) :
        Pr[evalFlag H a k false (fillPprfM a xstar (r + 1) hle acc u) (next k)] =
          if u = k then 1
          else Pr[evalFlag H a k false (fillPprfM a xstar r (by omega) acc' u') (next k)] := by
      rw [fillPprfM_succ a xstar hle rfl acc u]
      change Pr[evalFlag H a k false
        (OracleComp.query (Sum.inr (a, u, !xstar idx)) >>= _) _] = _
      rw [prob_evalFlag_inr]
      by_cases hk : u = k
      · simp [hk]
      · simp only [hk, and_false, ↓reduceIte]
        change Pr[evalFlag H a k false
          (OracleComp.query (Sum.inr (a, u, xstar idx)) >>= _) _] = _
        rw [prob_evalFlag_inr]
        simp only [hk, and_false, ↓reduceIte, acc', u', idx]
    simp_rw [hrew]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ite_eq_left rfl]
    have hrest : ∑ k ∈ Finset.univ.erase u,
        (if u = k then (1 : ℝ)
         else Pr[evalFlag H a k false (fillPprfM a xstar r (by omega) acc' u') (next k)]) ≤
        C + (r : ℝ) :=
      (Finset.sum_congr rfl fun k hk => by
        simp only [Ne.symm (Finset.ne_of_mem_erase hk), ↓reduceIte]).trans_le <|
        (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans
          (sum_evalFlag_fillPprfM_le H a xstar r (by omega) acc' u' next hnext)
    cast_linarith

private theorem sum_evalFlag_pprfTailM_le [Fintype K] [Nonempty K] [DecidableEq Salt]
    [DecidableEq K] {d T : ℕ} (H : Salt × K × Bool → K) (a : Salt) (useRealY : Bool)
    (xstar : Fin d → Bool) (r : ℕ) (hle : r ≤ d) (acc : Fin d → K) (u : K)
    {B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∑ k : K, Pr[evalFlag H a k false (pprfTailM a useRealY xstar r hle acc u B)
      (fun _ => pure false)] ≤ (T + r : ℕ) := by
  let rest (p : (Fin d → K) × K) :=
    (if useRealY then pure p.2 else ProbOracleComp.sample ($ᵗ K)) >>= fun y =>
      B (a, ⟨xstar, p.1⟩, y)
  have hprob (k : K) :
      Pr[evalFlag H a k false (pprfTailM a useRealY xstar r hle acc u B) (fun _ => pure false)] =
        Pr[evalFlag H a k false (fillPprfM a xstar r hle acc u) fun p =>
          evalFlag H a k false (rest p) (fun _ => pure false)] := by
    have hcomp :
        evalFlag H a k false (pprfTailM a useRealY xstar r hle acc u B) (fun _ => pure false) =
          (ProbOracleComp.runState (fillPprfM a xstar r hle acc u)
            (flagKeyOracle H a k)).run false >>= fun vh =>
            evalFlag H a k vh.2 (rest vh.1) (fun _ => pure false) := by
      unfold pprfTailM evalFlag
      rw [runState_bind, StateT.run_bind, bind_assoc]
      refine congrArg (_ >>= ·) (funext fun ⟨p, hit⟩ => ?_)
      simp only [rest]
      cases useRealY <;> simp
    rw [hcomp, ProbComp.probability_bind]
    unfold evalFlag
    rw [ProbComp.probability_bind]
    refine Finset.sum_congr rfl fun ⟨p, hit⟩ _ => ?_
    cases hit
    · simp
    · simp only [↓reduceIte]
      have h1 := evalFlag_true H a k (rest p) (fun _ => pure false)
      unfold evalFlag at h1
      rw [h1]
      simp
  simp_rw [hprob]
  have hnext (p : (Fin d → K) × K) :
      ∑ k : K, Pr[evalFlag H a k false (rest p) (fun _ => pure false)] ≤ (T : ℝ) := by
    have hq : (rest p).IsQueryBounded T := by
      cases useRealY
      · simpa [rest] using (IsQueryBounded.sample ($ᵗ K)).bind fun y => hB (a, ⟨xstar, p.1⟩, y)
      · simpa [rest] using hB (a, ⟨xstar, p.1⟩, p.2)
    simpa using sum_evalFlag_le H a hq (fun _ _ => pure false) (C := 0) (by simp)
  exact (sum_evalFlag_fillPprfM_le H a xstar r hle acc u _ hnext).trans_eq (by
    push_cast
    ring)

private theorem avg_update_uniform_eq [Fintype K] [Nonempty K] {d : ℕ} (idx : Fin d)
    (g : (Fin d → K) → ℝ) :
    ∑ acc : Fin d → K, (PMF.uniformOfFintype (Fin d → K) acc).toReal *
      ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, g (Function.update acc idx s)) =
    ∑ acc : Fin d → K, (PMF.uniformOfFintype (Fin d → K) acc).toReal * g acc := by
  let swap : K × (Fin d → K) ≃ K × (Fin d → K) :=
    { toFun := fun p => (p.2 idx, Function.update p.2 idx p.1)
      invFun := fun p => (p.2 idx, Function.update p.2 idx p.1)
      left_inv := fun ⟨s, acc⟩ => by
        simp [Function.update_self, Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨s, acc⟩ => by
        simp [Function.update_self, Function.update_idem, Function.update_eq_self] }
  have hsum : ∑ p : K × (Fin d → K), g (Function.update p.2 idx p.1) =
      ∑ p : K × (Fin d → K), g p.2 :=
    Fintype.sum_equiv swap (fun p => g (Function.update p.2 idx p.1)) (fun p => g p.2)
      fun _ => rfl
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hunif (acc : Fin d → K) :
      (PMF.uniformOfFintype (Fin d → K) acc).toReal = (Fintype.card (Fin d → K) : ℝ)⁻¹ :=
    Probability.PMF.uniformOfFintype_apply_toReal acc
  simp_rw [hunif]
  calc ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ *
          ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, g (Function.update acc idx s))
      = (Fintype.card (Fin d → K) : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ *
          ∑ p : K × (Fin d → K), g (Function.update p.2 idx p.1) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun acc _ => Finset.sum_congr rfl fun s _ => by ring
    _ = (Fintype.card (Fin d → K) : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ *
          ∑ p : K × (Fin d → K), g p.2 := by rw [hsum]
    _ = ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ * g acc := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [← mul_assoc, mul_assoc _ (Fintype.card K : ℝ)⁻¹, inv_mul_cancel₀ hK.ne', mul_one,
          Finset.mul_sum]

private theorem pprfHybridExp_i_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {d P : ℕ}
    (O : BitFixingOracle (Salt × K × Bool) K P) (useRealY : Bool) (xstar : Fin d → Bool)
    {i : ℕ} (hi : i < d)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    (Game.succProbability (evalAgainstOracle O.toPMF (pprfHybridExp useRealY xstar i B)) : ℝ) =
      ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ *
        ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ u : K,
          ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
            Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
              (Function.update acc ⟨i, hi⟩ (H (a, u, !xstar ⟨i, hi⟩)))
              (H (a, u, xstar ⟨i, hi⟩)) B).run fun q => pure (H q)]) := by
  have hreal_eq (H : Salt × K × Bool → K) (a : Salt) (acc : Fin d → K) (u : K) :
      Pr[(pprfTailM a useRealY xstar (d - i) (Nat.sub_le d i) acc u B).run
        fun q => pure (H q)] =
      Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
        (Function.update acc ⟨i, hi⟩ (H (a, u, !xstar ⟨i, hi⟩)))
        (H (a, u, xstar ⟨i, hi⟩)) B).run fun q => pure (H q)] := by
    unfold pprfTailM
    rw [fillPprfM_succ a xstar (Nat.sub_le d i) (r := d - (i + 1)) (by omega) acc u]
    have hidx : (⟨d - (d - (i + 1) + 1), by omega⟩ : Fin d) = ⟨i, hi⟩ :=
      Fin.ext (by
        dsimp only
        omega)
    rw [hidx]
    simp only [bind_assoc, run_bind, run_query, pure_bind]
  simp only [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    pprfHybridExp, hi.le, ↓reduceIte, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, hreal_eq, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun acc _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun H _ => by ring

private theorem pprfHybridExp_next_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {d P : ℕ}
    (O : BitFixingOracle (Salt × K × Bool) K P) (useRealY : Bool) (xstar : Fin d → Bool)
    {i : ℕ} (hi : i < d)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool) :
    (Game.succProbability
      (evalAgainstOracle O.toPMF (pprfHybridExp useRealY xstar (i + 1) B)) : ℝ) =
      ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ *
        ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _u : K,
          ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
            ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
              Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
                (Function.update acc ⟨i, hi⟩ s) u' B).run fun q => pure (H q)])) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hswap (a : Salt) (H : Salt × K × Bool → K) :
      ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ *
        ((Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
          Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1)) acc u' B).run
            fun q => pure (H q)]) =
      ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ *
        ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
          Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
            (Function.update acc ⟨i, hi⟩ s) u' B).run fun q => pure (H q)]) := by
    have h := avg_update_uniform_eq ⟨i, hi⟩ fun acc =>
      (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
        Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1)) acc u' B).run
          fun q => pure (H q)]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal] at h
    exact h.symm
  simp only [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    pprfHybridExp, show i + 1 ≤ d from hi, ↓reduceIte, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
  have hstep : ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
      ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
        ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ *
          ∑ u' : K, (Fintype.card K : ℝ)⁻¹ *
            Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1)) acc u' B).run
              fun q => pure (H q)] =
      ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
        ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ acc : Fin d → K, (Fintype.card (Fin d → K) : ℝ)⁻¹ *
            ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
              Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
                (Function.update acc ⟨i, hi⟩ s) u' B).run fun q => pure (H q)]) :=
    Finset.sum_congr rfl fun H _ => congrArg _ (Finset.sum_congr rfl fun a _ =>
      congrArg _ (by simpa only [Finset.mul_sum] using hswap a H))
  rw [hstep]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun acc _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun u' _ => by ring

private theorem pprfHybridExp_slice_step_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {d P T : ℕ}
    (O : BitFixingOracle (Salt × K × Bool) K P) (useRealY : Bool) (xstar : Fin d → Bool)
    {i : ℕ} (hi : i < d) (acc : Fin d → K)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let idx : Fin d := ⟨i, hi⟩
    let tail (a : Salt) (sib u : K) :=
      pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
        (Function.update acc idx sib) u B
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ u : K,
        ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
          (Pr[(tail a (H (a, u, !xstar idx)) (H (a, u, xstar idx))).run fun q => pure (H q)] -
            (Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
              Pr[(tail a s u').run fun q => pure (H q)])| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((T + (d - (i + 1)) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  intro idx tail
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hslice := bfrom_slice_avg_le O
    (fun a u H => Pr[(tail a (H (a, u, !xstar idx)) (H (a, u, xstar idx))).run
      fun q => pure (H q)])
    (fun a H f => Pr[(tail a (f (!xstar idx)) (f (xstar idx))).run fun q => pure (H q)])
    (fun a u H f => Pr[evalFlag H a u false (tail a (f (!xstar idx)) (f (xstar idx)))
      (fun _ => pure false)])
    (fun a H => (Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
      Pr[(tail a s u').run fun q => pure (H q)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a H => ⟨by positivity, (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u' _ =>
        Probability.PMF.toReal_apply_le_one _ _) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hK.ne'])) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hK.ne'])⟩)
    (fun a u H f => by
      have hpl : plantOracle a u H f (a, u, !xstar idx) = f (!xstar idx) ∧
          plantOracle a u H f (a, u, xstar idx) = f (xstar idx) := by simp [plantOracle]
      rw [hpl.1, hpl.2]
      have hstep := abs_plant_step_le H f a u (p := tail a (f (!xstar idx)) (f (xstar idx)))
        pure pure (fun _ => pure false) (fun b => by simp [run_pure])
      simpa only [bind_pure] using hstep)
    (fun a H f => sum_evalFlag_pprfTailM_le H a useRealY xstar (d - (i + 1))
      (Nat.sub_le d (i + 1)) (Function.update acc idx (f (!xstar idx))) (f (xstar idx)) hB)
    (fun a H => by
      rw [eval_bool_pair_eq (xstar idx) fun s u' => Pr[(tail a s u').run fun q => pure (H q)],
        sub_self, abs_zero])
  simpa only [add_zero] using hslice

/-- Adjacent-hop `BF-ROM` bound for `pprfHybridExp`: replacing the `i`-th on-path evaluation
`(H (a, u, !xstar i), H (a, u, xstar i))` with uniform independent `(sib, next)` incurs advantage
at most `P / (|Salt| * |K|) + (T + (d - (i + 1))) / |K|`. -/
public theorem eval_pprfHybridExp_step_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {d P T : ℕ}
    (O : BitFixingOracle (Salt × K × Bool) K P) (useRealY : Bool) (xstar : Fin d → Bool)
    {i : ℕ} (hi : i < d)
    (B : Salt × PuncturedPPRFKey K d × K →
      ProbOracleComp (fun _ : Salt × K × Bool => K) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (pprfHybridExp useRealY xstar i B))
      (evalAgainstOracle O.toPMF (pprfHybridExp useRealY xstar (i + 1) B)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((T + (d - (i + 1)) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card (Fin d → K) := by
    exact_mod_cast Fintype.card_pos (α := Fin d → K)
  rw [Game.coe_advantage,
    pprfHybridExp_i_eq O useRealY xstar hi B, pprfHybridExp_next_eq O useRealY xstar hi B,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun acc _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard.ne', one_mul])
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have heq :
      (∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ u : K,
        ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
          Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
            (Function.update acc ⟨i, hi⟩ (H (a, u, !xstar ⟨i, hi⟩)))
            (H (a, u, xstar ⟨i, hi⟩)) B).run fun q => pure (H q)]) -
      (∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _u : K,
        ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
            Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
              (Function.update acc ⟨i, hi⟩ s) u' B).run fun q => pure (H q)])) =
      ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ u : K,
        ∑ H : Salt × K × Bool → K, (O.toPMF H).toReal *
          (Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
            (Function.update acc ⟨i, hi⟩ (H (a, u, !xstar ⟨i, hi⟩)))
            (H (a, u, xstar ⟨i, hi⟩)) B).run fun q => pure (H q)] -
            (Fintype.card K : ℝ)⁻¹ * ∑ s : K, (Fintype.card K : ℝ)⁻¹ * ∑ u' : K,
              Pr[(pprfTailM a useRealY xstar (d - (i + 1)) (Nat.sub_le d (i + 1))
                (Function.update acc ⟨i, hi⟩ s) u' B).run fun q => pure (H q)]) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun H _ => by ring
  rw [heq]
  exact pprfHybridExp_slice_step_le O useRealY xstar hi acc B hB

end Hybrids

end Cslib.Crypto.AIROM
