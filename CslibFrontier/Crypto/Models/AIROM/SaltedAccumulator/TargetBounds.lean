/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator.Comp
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Hash-Tree Accumulator: Target-Digest `BF-ROM` and `AI-ROM` Soundness

This module defines the target-digest preimage, membership, and non-membership soundness games
for the salted interval-partition hash-tree accumulator and proves sharp `(P, T)`-`BF-ROM` bounds
`P / (|Salt| * |Out|) + (T + maxDepth + 1) / |Out|` together with `(S, T)`-`AI-ROM` presampling
lifts valid for arbitrary real `slack`.

It also exposes shared internal presampling helpers (`airom_search_of_le_any_slack`,
`airom_search_two_any_slack`, `evalAgainstOracle_mono_run`) reused by
`CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator.CollisionBounds`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedAccumulator

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Shared Game-Monotonicity and Any-Slack Presampling Helpers -/

/-- Pointwise run-probability monotonicity on `mu.support` lifts to `evalAgainstOracle mu`. -/
theorem evalAgainstOracle_mono_run {D R : Type} (μ : PMF (D → R))
    {p₁ p₂ : ProbOracleComp (fun _ : D => R) Bool}
    (h : ∀ H ∈ μ.support, Pr[p₁.run fun q => pure (H q)] ≤ Pr[p₂.run fun q => pure (H q)]) :
    Pr[evalAgainstOracle μ p₁] ≤ Pr[evalAgainstOracle μ p₂] := by
  have hle : evalAgainstOracle μ p₁ true ≤ evalAgainstOracle μ p₂ true :=
    Cslib.Probability.PMF.bind_apply_mono_on_support μ true fun H hH => by
      have h1 := h H hH
      exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h1
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

/-- Presampling lift valid for arbitrary real `slack` (no `0 < slack` assumption needed). -/
theorem airom_search_of_le_any_slack {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (slack : ℝ) {ε : ℝ}
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      Pr[bfromGame O exp (A.online σ)] ≤ ε) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) * ε +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · exact airom_to_bfrom_search_of_le exp hexp A hA hP hslack hbf
  · have hε : 0 ≤ ε :=
      ENNReal.toReal_nonneg.trans
        (hbf ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩ (fun _ => false))
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hg : (Game.succProbability (airomGame exp A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have hmul : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) * ε :=
      mul_nonneg (Real.exp_pos _).le hε
    linarith

/-- Factor-2 presampling lift valid for arbitrary real `slack` when `1 <= T_exp`. -/
theorem airom_search_two_any_slack {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : ∀ B, (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (hTexp : 1 ≤ T_exp) (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (slack : ℝ) (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) {ε : ℝ}
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      Pr[bfromGame O exp (A.online σ)] ≤ ε) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤ 2 * ε + (2 : ℝ) ^ (-slack) := by
  have hε : 0 ≤ ε :=
    ENNReal.toReal_nonneg.trans
      (hbf ⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩ (fun _ => false))
  by_cases hslack : 0 < slack
  · have hT_pos : (0 : ℝ) < T_exp := by exact_mod_cast hTexp
    have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le : Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    exact (airom_to_bfrom_search_of_le exp hexp A hA hP hslack hbf).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le hε) le_rfl)
  · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hg : (Game.succProbability (airomGame exp A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    linarith

/-! ### Target-Digest Experiments and Games -/

/-- Salted target-preimage experiment: sample uniform `a : Salt` and `acc : Out`, run
`u <- B (a, acc)`, query `H (a, u)`, and accept iff `H (a, u) = acc`. -/
@[expose] noncomputable def saltedAccTargetPreimageExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out)) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let acc ← ProbOracleComp.sample ($ᵗ Out)
  let u ← B (a, acc)
  let d ← ProbOracleComp.query (a, u)
  return decide (d = acc)

/-- Target-digest membership soundness experiment with depth parameter `maxDepth`. -/
@[expose] noncomputable def saltedAccTargetMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let acc ← ProbOracleComp.sample ($ᵗ Out)
  let (x, wit) ← B (a, acc)
  verifyMemBoundedComp maxDepth a acc x wit

/-- Target-digest non-membership soundness experiment with depth parameter `maxDepth`. -/
@[expose] noncomputable def saltedAccTargetNonMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let acc ← ProbOracleComp.sample ($ᵗ Out)
  let (x, wit) ← B (a, acc)
  verifyNonMemBoundedComp maxDepth a acc x wit

/-- `AI-ROM` game for salted target-digest preimage search. -/
@[expose] noncomputable def saltedAccTargetPreimageGame {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Elem] [DecidableEq Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out) (AccInput Elem Out)) : Game :=
  airomGame saltedAccTargetPreimageExp A

/-- `AI-ROM` game for target-digest membership soundness. -/
@[expose] noncomputable def saltedAccTargetMemGame {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ} (maxDepth : ℕ)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out)
      (Elem × AccWitness Elem Out)) : Game :=
  airomGame (saltedAccTargetMemExp maxDepth) A

/-- `AI-ROM` game for target-digest non-membership soundness. -/
@[expose] noncomputable def saltedAccTargetNonMemGame {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ} (maxDepth : ℕ)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out)
      (Elem × AccWitness Elem Out)) : Game :=
  airomGame (saltedAccTargetNonMemExp maxDepth) A

/-- Query bound for `saltedAccTargetPreimageExp`. -/
theorem isQueryBounded_saltedAccTargetPreimageExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq Out] {T : ℕ}
    {B : Salt × Out → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAccTargetPreimageExp B).IsQueryBounded (T + 1) := by
  unfold saltedAccTargetPreimageExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Out)).bind fun acc =>
      (hB (a, acc)).bind fun u =>
        (IsQueryBounded.query (a, u)).bind fun _ => .pure _ 0).mono (by omega)

/-- Query bound for `saltedAccTargetMemExp`. -/
theorem isQueryBounded_saltedAccTargetMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {maxDepth T : ℕ}
    {B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAccTargetMemExp maxDepth B).IsQueryBounded (T + maxDepth + 1) := by
  unfold saltedAccTargetMemExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Out)).bind fun acc =>
      (hB (a, acc)).bind fun p =>
        isQueryBounded_verifyMemBoundedComp maxDepth a acc p.1 p.2).mono (by omega)

/-- Query bound for `saltedAccTargetNonMemExp`. -/
theorem isQueryBounded_saltedAccTargetNonMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {maxDepth T : ℕ}
    {B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAccTargetNonMemExp maxDepth B).IsQueryBounded (T + maxDepth + 1) := by
  unfold saltedAccTargetNonMemExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Out)).bind fun acc =>
      (hB (a, acc)).bind fun p =>
        isQueryBounded_verifyNonMemBoundedComp maxDepth a acc p.1 p.2).mono (by omega)

/-! ### Cylinder-Level Target-Preimage Analysis -/

/-- Wrap a preimage-finding oracle program `p` with a final query on `(a, u)` and check whether
the returned digest equals `y`. -/
@[expose] noncomputable def saltHitProg {Salt Elem Out : Type} [DecidableEq Out]
    (a : Salt) (y : Out)
    (p : ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out)) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool := do
  let u ← p
  let d ← ProbOracleComp.query (a, u)
  return decide (d = y)

section TargetCylinder

variable {Salt Elem Out : Type} [Fintype Salt] [DecidableEq Salt]
  [Fintype Elem] [DecidableEq Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]

private theorem cylinderAcc_saltHit_pure_le {P : ℕ}
    (O : BitFixingOracle (Salt × AccInput Elem Out) Out P) {a : Salt} {y : Out}
    (hyI : ∀ q ∈ O.fixed, q.1 = a → O.vals q ≠ y) (u : AccInput Elem Out) (n : ℕ)
    {J : Finset (Salt × AccInput Elem Out)} (hJI : Disjoint J O.fixed)
    {z : Salt × AccInput Elem Out → Out} (hyJ : ∀ q ∈ J, q.1 = a → z q ≠ y) :
    cylinderAcc O.toPMF J z (saltHitProg a y (pure u)) ≤
      (((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
        (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  rw [show saltHitProg a y (pure u) =
      OracleComp.query (Sum.inr (a, u)) >>= fun d => pure (decide (d = y)) by
    simp [saltHitProg, ProbOracleComp.query]]
  by_cases hxI : (a, u) ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun H hH => (O.mem_support_toPMF_iff H).mp hH)
      hxI, decide_eq_false (hyI (a, u) hxI rfl), cylinderAcc_pure_false]
    positivity
  · by_cases hxJ : (a, u) ∈ J
    · rw [cylinderAcc_query_inr_mem O.toPMF z hxJ, decide_eq_false (hyJ (a, u) hxJ rfl),
        cylinderAcc_pure_false]
      positivity
    · rw [cylinderAcc_split_coord O.toPMF z hxJ, Finset.sum_eq_single y]
      · have hJI' : Disjoint (insert (a, u) J) O.fixed :=
          Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩
        rw [decide_eq_true rfl, cylinderAcc_pure_true,
          O.toPMF_cylinder_toReal hJI' (Function.update z (a, u) y),
          Finset.card_insert_of_notMem hxJ, pow_succ,
          show 1 / ((Fintype.card Out : ℝ) ^ J.card * (Fintype.card Out : ℝ)) =
            (1 / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) by ring]
        have h1le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        gcongr
      · exact fun r _ hne => by rw [decide_eq_false hne, cylinderAcc_pure_false]
      · exact fun h => absurd (Finset.mem_univ _) h

private theorem cylinderAcc_saltHit_step_le {P : ℕ}
    (O : BitFixingOracle (Salt × AccInput Elem Out) Out P) {a : Salt} {y : Out}
    (n : ℕ) (q : Salt × AccInput Elem Out)
    (cont : Out → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out))
    {J : Finset (Salt × AccInput Elem Out)} (hJI : Disjoint J O.fixed)
    {z : Salt × AccInput Elem Out → Out} (hyJ : ∀ q' ∈ J, q'.1 = a → z q' ≠ y)
    (ih : ∀ r, ∀ J', Disjoint J' O.fixed → ∀ z', (∀ q' ∈ J', q'.1 = a → z' q' ≠ y) →
      cylinderAcc O.toPMF J' z' (saltHitProg a y (cont r)) ≤
        (((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
          (1 / (Fintype.card Out : ℝ) ^ J'.card)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= fun r => saltHitProg a y (cont r)) ≤
      (((n + 2 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
        (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hmono : (((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
      (1 / (Fintype.card Out : ℝ) ^ J.card) ≤
      (((n + 2 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hR_pos.le) (by positivity)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun H hH => (O.mem_support_toPMF_iff H).mp hH)
      hqI]
    exact (ih (O.vals q) J hJI z hyJ).trans hmono
  · by_cases hqJ : q ∈ J
    · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
      exact (ih (z q) J hJI z hyJ).trans hmono
    · have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
      have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
      have hupd (r : Out) (hr : q.1 = a → r ≠ y) :
          cylinderAcc O.toPMF (insert q J) (Function.update z q r) (saltHitProg a y (cont r)) ≤
            (((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
              (1 / (Fintype.card Out : ℝ) ^ (J.card + 1)) := by
        rw [← hcard']
        refine ih r (insert q J) hJI' (Function.update z q r) fun q' hq' hq'a => ?_
        rcases Finset.mem_insert.mp hq' with rfl | hq'J
        · simpa using hr hq'a
        · simp [show q' ≠ q from fun h => hqJ (h ▸ hq'J), hyJ q' hq'J hq'a]
      rw [cylinderAcc_split_coord O.toPMF z hqJ fun r => saltHitProg a y (cont r)]
      by_cases hqa : q.1 = a
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
        have hy_le : cylinderAcc O.toPMF (insert q J) (Function.update z q y)
            (saltHitProg a y (cont y)) ≤ 1 / (Fintype.card Out : ℝ) ^ (J.card + 1) := by
          simpa only [O.toPMF_cylinder_toReal hJI', hcard'] using
            cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q y)
              (saltHitProg a y (cont y))
        have hrest : ∑ r ∈ Finset.univ.erase y,
            cylinderAcc O.toPMF (insert q J) (Function.update z q r) (saltHitProg a y (cont r)) ≤
              (Fintype.card Out : ℝ) * ((((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
                (1 / (Fintype.card Out : ℝ) ^ (J.card + 1))) :=
          calc _ ≤ ∑ _r ∈ Finset.univ.erase y, ((((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
                (1 / (Fintype.card Out : ℝ) ^ (J.card + 1))) :=
                Finset.sum_le_sum fun r hr => hupd r fun _ => Finset.ne_of_mem_erase hr
            _ ≤ ∑ _r : Out, ((((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
                (1 / (Fintype.card Out : ℝ) ^ (J.card + 1))) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        refine (add_le_add hy_le hrest).trans_eq ?_
        rw [pow_succ]
        push_cast
        field_simp [hR_pos.ne']
        ring
      · refine (Finset.sum_le_sum fun r _ => hupd r fun h => absurd h hqa).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
        exact (le_of_eq (by field_simp [hR_pos.ne'])).trans hmono

/-- Cylinder acceptance bound for `saltHitProg`: if no fixed or conditioned query on salt `a`
evaluates to `y`, any `k`-query program hits `y` under salt `a` with conditional probability at
most `(k + 1) / |Out|`. -/
theorem cylinderAcc_saltHit_le {P : ℕ}
    (O : BitFixingOracle (Salt × AccInput Elem Out) Out P) {a : Salt} {y : Out}
    (hyI : ∀ q ∈ O.fixed, q.1 = a → O.vals q ≠ y)
    {p : ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out)} {k : ℕ}
    (hp : p.IsQueryBounded k) :
    ∀ J, Disjoint J O.fixed → ∀ z, (∀ q ∈ J, q.1 = a → z q ≠ y) →
      cylinderAcc O.toPMF J z (saltHitProg a y p) ≤
        (((k + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) *
          (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  induction hp with
  | pure u n => exact fun _ hJI _ hyJ => cylinderAcc_saltHit_pure_le O hyI u n hJI hyJ
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    cases q with
    | inl m =>
      rw [show saltHitProg a y (OracleComp.query (Sum.inl m) >>= cont) =
          OracleComp.query (Sum.inl m) >>= fun r => saltHitProg a y (cont r) by
        simp [saltHitProg, bind_assoc], cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ih r J hJI z hyJ)
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul])
    | inr q =>
      rw [show saltHitProg a y (OracleComp.query (Sum.inr q) >>= cont) =
          OracleComp.query (Sum.inr q) >>= fun r => saltHitProg a y (cont r) by
        simp [saltHitProg, bind_assoc]]
      exact cylinderAcc_saltHit_step_le O n q cont hJI hyJ ih

end TargetCylinder

/-! ### Sharp `(P, T)`-`BF-ROM` Target-Digest Bounds -/

/-- **Sharp `BF-ROM` Salted Target-Preimage Bound.** Valid for all `P, T : Nat` (including `0`). -/
theorem bfrom_saltedAccTargetPreimage_le {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Elem] [DecidableEq Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P T : ℕ} (O : BitFixingOracle (Salt × AccInput Elem Out) Out P)
    (B : Salt × Out → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedAccTargetPreimageExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hR_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hsplit : (Game.succProbability (bfromGame O saltedAccTargetPreimageExp B) : ℝ) =
      ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))⁻¹ * ∑ p : Salt × Out,
        Pr[evalAgainstOracle O.toPMF (saltHitProg p.1 p.2 (B p))] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun (H : Salt × AccInput Elem Out → Out) :
        Pr[(saltedAccTargetPreimageExp B).run fun q => pure (H q)] =
          ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))⁻¹ * ∑ p : Salt × Out,
            Pr[(saltHitProg p.1 p.2 (B p)).run fun q => pure (H q)] := by
      unfold saltedAccTargetPreimageExp saltHitProg
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.sum_prod_type, mul_inv,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun H _ => by ring
  let bad : Finset (Salt × Out) := O.fixed.image fun q => (q.1, O.vals q)
  set c : ℝ := ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  rw [hsplit]
  calc ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))⁻¹ * ∑ p : Salt × Out,
          Pr[evalAgainstOracle O.toPMF (saltHitProg p.1 p.2 (B p))]
      ≤ ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))⁻¹ * ∑ p : Salt × Out,
          (if p ∈ bad then (1 : ℝ) else c) := by
        gcongr with p
        by_cases hp : p ∈ bad
        · rw [ite_eq_left hp]
          exact Probability.PMF.toReal_apply_le_one _ _
        · rw [ite_eq_right hp]
          have hno : ∀ q ∈ O.fixed, q.1 = p.1 → O.vals q ≠ p.2 := fun q hq ha hv =>
            hp (Finset.mem_image.mpr ⟨q, hq, Prod.ext ha hv⟩)
          simpa only [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one, c] using
            cylinderAcc_saltHit_le O hno (hB p) ∅ (Finset.disjoint_empty_left _) O.vals
              (fun _ hq => absurd hq (Finset.notMem_empty _))
    _ = ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))⁻¹ *
          ((bad.card : ℝ) * 1 + ((Fintype.card (Salt × Out) : ℝ) - (bad.card : ℝ)) * c) := by
        rw [Fintype.sum_ite_mem_const bad (1 : ℝ) c]
    _ ≤ ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ))⁻¹ *
          ((P : ℝ) + (Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ) * c) := by
        have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans O.card_le
        rw [Fintype.card_prod, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [Nat.cast_nonneg (α := ℝ) bad.card]) (by positivity)
    _ = (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) + c := by
        field_simp [hS_pos.ne', hR_pos.ne']

private noncomputable def targetMemToPreimage {Salt Elem Out : Type} [LinearOrder Elem]
    (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (c : Salt × Out) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out) := do
  let (x, wit) ← B c
  if wit.steps.length ≤ maxDepth ∧ wit.lo = (x : WithBot Elem) then
    let opt ← evalLastInputComp c.1 x wit
    return opt.getD (.leaf ⊥ ⊤)
  else return .leaf ⊥ ⊤

private noncomputable def targetNonMemToPreimage {Salt Elem Out : Type} [LinearOrder Elem]
    (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (c : Salt × Out) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccInput Elem Out) := do
  let (x, wit) ← B c
  if wit.steps.length ≤ maxDepth ∧ wit.lo < (x : WithBot Elem) ∧ (x : WithTop Elem) < wit.hi then
    let opt ← evalLastInputComp c.1 x wit
    return opt.getD (.leaf ⊥ ⊤)
  else return .leaf ⊥ ⊤

/-- **Sharp `BF-ROM` Target-Digest Membership Soundness Bound.** -/
theorem bfrom_saltedAccTargetMem_le {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Elem] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P maxDepth T : ℕ} (O : BitFixingOracle (Salt × AccInput Elem Out) Out P)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAccTargetMemExp maxDepth) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((T + maxDepth + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  have hq : ∀ c, (targetMemToPreimage maxDepth B c).IsQueryBounded (T + maxDepth) := fun c => by
    unfold targetMemToPreimage
    refine (hB c).bind (m := maxDepth) fun ⟨x, wit⟩ => ?_
    dsimp only
    split_ifs with h
    · exact ((isQueryBounded_evalLastInputComp c.1 x wit).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ maxDepth
  have hle : Pr[bfromGame O (saltedAccTargetMemExp maxDepth) B] ≤
      Pr[bfromGame O saltedAccTargetPreimageExp (targetMemToPreimage maxDepth B)] :=
    evalAgainstOracle_mono_run O.toPMF fun H _ => by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      unfold saltedAccTargetMemExp saltedAccTargetPreimageExp targetMemToPreimage
      simp only [bind_assoc, run_bind, run_sample, ProbComp.eval_bind]
      refine Cslib.Probability.PMF.bind_apply_mono_on_support
        (ProbComp.eval ($ᵗ Salt)) true fun a _ =>
        Cslib.Probability.PMF.bind_apply_mono_on_support
          (ProbComp.eval ($ᵗ Out)) true fun acc _ =>
          Cslib.Probability.PMF.bind_apply_mono_on_support
            (ProbComp.eval ((B (a, acc)).run fun q => pure (H q))) true fun ⟨x, wit⟩ _ => ?_
      dsimp only
      unfold verifyMemBoundedComp
      split_ifs with h
      · simp only [run_bind, run_query, run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_bind]
        exact Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun opt _ => by
          cases opt with
          | none => simp
          | some u => simp [run_query]
      · simp [run_pure]
  simpa only [Game.coe_succProbability] using
    hle.trans (bfrom_saltedAccTargetPreimage_le O (targetMemToPreimage maxDepth B) hq)

/-- **Sharp `BF-ROM` Target-Digest Non-Membership Soundness Bound.** -/
theorem bfrom_saltedAccTargetNonMem_le {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Elem] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P maxDepth T : ℕ} (O : BitFixingOracle (Salt × AccInput Elem Out) Out P)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAccTargetNonMemExp maxDepth) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((T + maxDepth + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  have hq : ∀ c, (targetNonMemToPreimage maxDepth B c).IsQueryBounded (T + maxDepth) := fun c => by
    unfold targetNonMemToPreimage
    refine (hB c).bind (m := maxDepth) fun ⟨x, wit⟩ => ?_
    dsimp only
    split_ifs with h
    · exact ((isQueryBounded_evalLastInputComp c.1 x wit).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ maxDepth
  have hle : Pr[bfromGame O (saltedAccTargetNonMemExp maxDepth) B] ≤
      Pr[bfromGame O saltedAccTargetPreimageExp (targetNonMemToPreimage maxDepth B)] :=
    evalAgainstOracle_mono_run O.toPMF fun H _ => by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      unfold saltedAccTargetNonMemExp saltedAccTargetPreimageExp targetNonMemToPreimage
      simp only [bind_assoc, run_bind, run_sample, ProbComp.eval_bind]
      refine Cslib.Probability.PMF.bind_apply_mono_on_support
        (ProbComp.eval ($ᵗ Salt)) true fun a _ =>
        Cslib.Probability.PMF.bind_apply_mono_on_support
          (ProbComp.eval ($ᵗ Out)) true fun acc _ =>
          Cslib.Probability.PMF.bind_apply_mono_on_support
            (ProbComp.eval ((B (a, acc)).run fun q => pure (H q))) true fun ⟨x, wit⟩ _ => ?_
      dsimp only
      unfold verifyNonMemBoundedComp
      split_ifs with h
      · simp only [run_bind, run_query, run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_bind]
        exact Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun opt _ => by
          cases opt with
          | none => simp
          | some u => simp [run_query]
      · simp [run_pure]
  simpa only [Game.coe_succProbability] using
    hle.trans (bfrom_saltedAccTargetPreimage_le O (targetNonMemToPreimage maxDepth B) hq)

/-! ### `(S, T)`-`AI-ROM` Target-Digest Presampling Lifts (Arbitrary Real `slack`) -/

section AIROMLifts

variable {Salt Elem Out : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]

/-- **`AI-ROM` Salted Target-Preimage Bound** (valid for arbitrary real `slack`). -/
theorem airom_saltedAccTargetPreimage_le [DecidableEq Elem] {S T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out) (AccInput Elem Out))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedAccTargetPreimageGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_of_le_any_slack saltedAccTargetPreimageExp
    (fun _ hB => isQueryBounded_saltedAccTargetPreimageExp hB) A hA hP slack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccTargetPreimage_le O (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Salted Target-Preimage Bound** in the regime `(S + slack) * (T + 1) <= P`
(valid for arbitrary real `slack`). -/
theorem airom_saltedAccTargetPreimage_le_two [DecidableEq Elem] {S T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out) (AccInput Elem Out))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedAccTargetPreimageGame A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_two_any_slack saltedAccTargetPreimageExp
    (fun _ hB => isQueryBounded_saltedAccTargetPreimageExp hB) (Nat.succ_pos T) A hA slack
    hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccTargetPreimage_le O (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Target-Digest Membership Soundness Bound** (valid for arbitrary real `slack`). -/
theorem airom_saltedAccTargetMem_le [LinearOrder Elem] {S maxDepth T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedAccTargetMemGame maxDepth A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + maxDepth + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
            ((T + maxDepth + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_of_le_any_slack (saltedAccTargetMemExp maxDepth)
    (fun _ hB => isQueryBounded_saltedAccTargetMemExp hB) A hA hP slack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccTargetMem_le O (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Target-Digest Membership Soundness Bound** in the regime
`(S + slack) * (T + maxDepth + 1) <= P` (valid for arbitrary real `slack`). -/
theorem airom_saltedAccTargetMem_le_two [LinearOrder Elem] {S maxDepth T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + maxDepth + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedAccTargetMemGame maxDepth A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
            ((T + maxDepth + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_two_any_slack (saltedAccTargetMemExp maxDepth)
    (fun _ hB => isQueryBounded_saltedAccTargetMemExp hB) (Nat.succ_pos _) A hA slack
    hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccTargetMem_le O (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Target-Digest Non-Membership Soundness Bound** (valid for arbitrary real
`slack`). -/
theorem airom_saltedAccTargetNonMem_le [LinearOrder Elem] {S maxDepth T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedAccTargetNonMemGame maxDepth A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + maxDepth + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
            ((T + maxDepth + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_of_le_any_slack (saltedAccTargetNonMemExp maxDepth)
    (fun _ hB => isQueryBounded_saltedAccTargetNonMemExp hB) A hA hP slack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccTargetNonMem_le O (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Target-Digest Non-Membership Soundness Bound** in the regime
`(S + slack) * (T + maxDepth + 1) <= P` (valid for arbitrary real `slack`). -/
theorem airom_saltedAccTargetNonMem_le_two [LinearOrder Elem] {S maxDepth T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + maxDepth + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedAccTargetNonMemGame maxDepth A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
            ((T + maxDepth + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_two_any_slack (saltedAccTargetNonMemExp maxDepth)
    (fun _ hB => isQueryBounded_saltedAccTargetNonMemExp hB) (Nat.succ_pos _) A hA slack
    hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccTargetNonMem_le O (A.online σ) (hA.online_bounded σ)

end AIROMLifts

end Cslib.Crypto.AIROM.SaltedAccumulator
