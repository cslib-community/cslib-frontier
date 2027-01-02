/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import Mathlib.Tactic.Positivity

/-!
# Generic Empty-Oracle Unique-Bad-Challenge `BF-ROM` Bound

Internal helper module proving `bfrom_empty_unique_bad_le`: against an empty bit-fixing oracle
(uniform random oracle `D -> R`), any `T`-query program choosing a target `x : D` whose oracle
value `r = H x` satisfies a unique-bad predicate `bad x r` succeeds with probability at most
`(T + 1) / |R|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_empty_unique_bad_le`: empty-oracle unique-bad
  `BF-ROM` bound `(T + 1) / |R|`.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

private theorem cylinderAcc_unique_bad_le {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] (r0 : R) (bad : D → R → Prop)
    (huniq : ∀ d r₁ r₂, bad d r₁ → bad d r₂ → r₁ = r₂)
    {B : ProbOracleComp (fun _ : D => R) D} {T : ℕ} (hB : B.IsQueryBounded T) :
    let O₀ : BitFixingOracle D R 0 := ⟨∅, le_rfl, fun _ => r0⟩
    ∀ (J : Finset D) (z : D → R), (∀ x ∈ J, ¬ bad x (z x)) →
      cylinderAcc O₀.toPMF J z (B >>= fun x => ProbOracleComp.query x >>= fun r =>
          pure (@decide (bad x r) (Classical.propDecidable _))) ≤
        (((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  intro O₀
  classical
  let chk (x : D) : ProbOracleComp (fun _ : D => R) Bool :=
    ProbOracleComp.query x >>= fun r => pure (@decide (bad x r) (Classical.propDecidable _))
  change ∀ J z, (∀ x ∈ J, ¬ bad x (z x)) → cylinderAcc O₀.toPMF J z (B >>= chk) ≤ _
  induction hB with
  | pure x n =>
    intro J z hz
    rw [pure_bind]
    change cylinderAcc O₀.toPMF J z (OracleComp.query (Sum.inr x) >>= _) ≤ _
    by_cases hx : x ∈ J
    · rw [cylinderAcc_query_inr_mem O₀.toPMF z hx, decide_eq_false (hz x hx),
        cylinderAcc_pure_false]
      positivity
    · rw [show (OracleComp.query (spec := probOracleSpec (fun _ : D => R)) (Sum.inr x) >>= fun r =>
          pure (@decide (bad x r) (Classical.propDecidable _))) =
          OracleComp.query (Sum.inr x) >>= fun r => if bad x r then pure true else pure false from
        congrArg (_ >>= ·) (funext fun r => by by_cases h : bad x r <;> simp [h])]
      exact (cylinderAcc_query_inr_hit_le (n := 0) (z := z) O₀ (Finset.disjoint_empty_right J)
        (Finset.notMem_empty x) hx (bad x) (huniq x) (fun _ => pure false) fun _ _ => by
          rw [cylinderAcc_pure_false]
          positivity).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) (Nat.cast_nonneg _)) (by positivity))
  | liftBind q cont m _ ih =>
    intro J z hz
    cases q with
    | inl k =>
      simp only [Sum.elim_inl, add_zero]
      rw [bind_assoc]
      exact cylinderAcc_query_inl_le O₀.toPMF J z k _ fun i => ih i J z hz
    | inr d =>
      simp only [Sum.elim_inr]
      rw [bind_assoc]
      by_cases hd : d ∈ J
      · rw [cylinderAcc_query_inr_mem O₀.toPMF z hd]
        exact (ih (z d) J z hz).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_succ (Nat.le_succ m)) (Nat.cast_nonneg _)) (by positivity))
      · refine (Finset.sum_le_sum (g := fun H => if ∀ x ∈ J, H x = z x then (O₀.toPMF H).toReal *
            Pr[ProbOracleComp.run (OracleComp.query (spec := probOracleSpec (fun _ : D => R))
              (Sum.inr d) >>= fun r => if bad d r then pure true else cont r >>= chk)
              fun x => pure (H x)] else 0) fun H _ => ?_).trans
          (cylinderAcc_query_inr_hit_le (n := m + 1) (z := z) O₀ (Finset.disjoint_empty_right J)
            (Finset.notMem_empty d) hd (bad d) (huniq d) _ fun r hr => ?_)
        · split_ifs with hJ
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [prob_run_query_inr, prob_run_query_inr]
            by_cases hbd : bad d (H d)
            · rw [ite_eq_left hbd, run_pure, ProbComp.eval_pure, PMF.pure_apply_self,
                ENNReal.toReal_one]
              exact Probability.PMF.toReal_apply_le_one _ _
            · rw [ite_eq_right hbd]
          · exact le_rfl
        · rw [show J.card + 1 = (insert d J).card from (Finset.card_insert_of_notMem hd).symm]
          exact ih r (insert d J) (Function.update z d r) fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | huJ
            · simpa [Function.update_self] using hr
            · simpa [Function.update_of_ne (ne_of_mem_of_not_mem huJ hd)] using hz u huJ

/-- Empty-oracle (`P = 0`) `BF-ROM` bound for any `T`-query program choosing a coordinate whose
oracle response satisfies a unique-bad predicate: succeeds with probability at most
`(T + 1) / |R|`. -/
public theorem bfrom_empty_unique_bad_le {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (r0 : R) (bad : D → R → Prop)
    (huniq : ∀ d r₁ r₂, bad d r₁ → bad d r₂ → r₁ = r₂)
    {B : ProbOracleComp (fun _ : D => R) D} {T : ℕ} (hB : B.IsQueryBounded T) :
    let O₀ : BitFixingOracle D R 0 := ⟨∅, le_rfl, fun _ => r0⟩
    (Game.succProbability (bfromGame O₀ (fun B' => do
      let x ← B' ()
      let r ← ProbOracleComp.query x
      return @decide (bad x r) (Classical.propDecidable _)) (fun _ : Unit => B)) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  classical
  intro O₀
  simpa only [bfromGame, Game.coe_succProbability, cylinderAcc_empty, Finset.card_empty, pow_zero,
    div_one, mul_one] using
    cylinderAcc_unique_bad_le r0 bad huniq hB ∅ (fun _ => r0)
      (fun _ hx => (Finset.notMem_empty _ hx).elim)

end Cslib.Crypto.AIROM.SaltedConfirmerSig
