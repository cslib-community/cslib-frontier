/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Game.Linear
import Mathlib.Tactic.Positivity

/-!
# Salted `BF-ROM` Unique-Bad-Challenge Cylinder Engine

Reusable cylinder-acceptance induction and salted `BF-ROM` bounds for experiments that accept only
when a final oracle query on an unfixed salt slice hits a unique bad challenge response.

## Main results

* `Cslib.Crypto.AIROM.cylinderAcc_mono_prog`: pointwise acceptance monotonicity lifts to
  `cylinderAcc`.
* `Cslib.Crypto.AIROM.cylinderAcc_badHit_le`: `((k + 1) / |R|) / |R| ^ |J|` cylinder bound for a
  `k`-query program followed by a unique-bad-challenge query outside `O.fixed`.
* `Cslib.Crypto.AIROM.bfrom_salted_uniqueBad_le`: `P / |Salt| + (T + 1) / |R|` salted `BF-ROM`
  bound for any unique-bad-challenge experiment.
* `Cslib.Crypto.AIROM.bfrom_salted_zmod_uniqueBad_le`: `ZMod q` specialization.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Pointwise acceptance monotonicity against every fixed oracle lifts to `cylinderAcc`. -/
public theorem cylinderAcc_mono_prog {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    {p₁ p₂ : ProbOracleComp (fun _ : D => R) Bool}
    (h : ∀ H : D → R, Pr[p₁.run fun x => pure (H x)] ≤ Pr[p₂.run fun x => pure (H x)]) :
    cylinderAcc μ J z p₁ ≤ cylinderAcc μ J z p₂ := by
  refine Finset.sum_le_sum fun H _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h H) ENNReal.toReal_nonneg
  · exact le_rfl

private theorem cylinderAcc_badHit_pure_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P k : ℕ} (O : BitFixingOracle D R P)
    (bad : D → R → Bool) (huniq : ∀ q r₁ r₂, bad q r₁ = true → bad q r₂ = true → r₁ = r₂)
    {d : D} (hd : d ∉ O.fixed) {J : Finset D} {z : D → R}
    (hJI : Disjoint J O.fixed) (hinv : ∀ q ∈ J, bad q (z q) = false) :
    cylinderAcc O.toPMF J z (ProbOracleComp.query d >>= fun c => pure (bad d c)) ≤
      (((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr d) >>= _) ≤ _
  by_cases hm : d ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hm, hinv d hm, cylinderAcc_pure_false]
    positivity
  · rw [show (OracleComp.query (Sum.inr d) >>= fun c =>
        (pure (bad d c) : ProbOracleComp (fun _ : D => R) Bool)) =
        (OracleComp.query (Sum.inr d) >>= fun r => @ite _ (bad d r = true)
          (Classical.propDecidable _) (pure true) (pure false)) from
      congrArg _ (funext fun r => by cases bad d r <;> simp)]
    have hle : ((0 + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact (cylinderAcc_query_inr_hit_le O (n := 0) (z := z) hJI hd hm
      (fun r => bad d r = true) (huniq d)
      (fun _ => pure false) fun _ _ => by simp [cylinderAcc_pure_false]).trans (by gcongr)

private theorem cylinderAcc_badHit_inr_step_le {D R α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P rem : ℕ} (O : BitFixingOracle D R P)
    (bad : D → R → Bool) (huniq : ∀ q r₁ r₂, bad q r₁ = true → bad q r₂ = true → r₁ = r₂)
    (target : α → D) (x : D) (cont : R → ProbOracleComp (fun _ : D => R) α)
    {J : Finset D} {z : D → R} (hJI : Disjoint J O.fixed) (hfix : x ∉ O.fixed) (hm : x ∉ J)
    (hinv : ∀ q ∈ J, bad q (z q) = false)
    (ih : ∀ r J' z', Disjoint J' O.fixed → (∀ q ∈ J', bad q (z' q) = false) →
      cylinderAcc O.toPMF J' z' (cont r >>= fun out =>
        ProbOracleComp.query (target out) >>= fun c => pure (bad (target out) c)) ≤
      (((rem + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J'.card)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr x) >>= fun r =>
      cont r >>= fun out => ProbOracleComp.query (target out) >>= fun c =>
        pure (bad (target out) c)) ≤
      (((rem + 1 + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  refine (cylinderAcc_mono_prog O.toPMF J z fun H => ?_).trans <|
    cylinderAcc_query_inr_hit_le O (n := rem + 1) (z := z) hJI hfix hm
      (fun r => bad x r = true) (huniq x)
      (fun r => cont r >>= fun out => ProbOracleComp.query (target out) >>= fun c =>
        pure (bad (target out) c)) fun r hr => ?_
  · rw [prob_run_query_inr, prob_run_query_inr]
    split_ifs
    · simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one]
      exact PMF.toReal_apply_le_one _ _
    · exact le_rfl
  · rw [← Finset.card_insert_of_notMem hm]
    refine ih r (insert x J) (Function.update z x r)
      (Finset.disjoint_insert_left.mpr ⟨hfix, hJI⟩) fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hyJ
    · simpa only [Function.update_self] using Bool.eq_false_iff.mpr hr
    · rw [Function.update_of_ne (show y ≠ x from fun h => hm (h ▸ hyJ))]
      exact hinv y hyJ

/-- Cylinder-acceptance bound for a `k`-query program followed by a single unique-bad-challenge
query whose target lies outside `O.fixed`. -/
public theorem cylinderAcc_badHit_le {D R α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle D R P)
    (bad : D → R → Bool) (huniq : ∀ q r₁ r₂, bad q r₁ = true → bad q r₂ = true → r₁ = r₂)
    (target : α → D) (htarget : ∀ out, target out ∉ O.fixed) :
    ∀ {k : ℕ} {p : ProbOracleComp (fun _ : D => R) α}, p.IsQueryBounded k →
      ∀ (J : Finset D) (z : D → R), Disjoint J O.fixed → (∀ q ∈ J, bad q (z q) = false) →
        cylinderAcc O.toPMF J z
          (p >>= fun out => ProbOracleComp.query (target out) >>= fun c =>
            pure (bad (target out) c)) ≤
          (((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  intro k p hp
  induction hp with
  | pure a k =>
    intro J z hJI hinv
    simpa only [pure_bind] using cylinderAcc_badHit_pure_le O bad huniq (htarget a) hJI hinv
  | liftBind q cont rem _ ih =>
    intro J z hJI hinv
    cases q with
    | inl m =>
      change cylinderAcc _ _ _ (OracleComp.query (Sum.inl m) >>= fun r => _) ≤ _
      exact cylinderAcc_query_inl_le _ J z m _ fun i => ih i J z hJI hinv
    | inr x =>
      change cylinderAcc _ _ _ (OracleComp.query (Sum.inr x) >>= fun r => _) ≤ _
      simp only [Sum.elim_inr]
      have hle : ((rem + 1 : ℕ) : ℝ) ≤ ((rem + 1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      by_cases hm : x ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hm]
        exact (ih (z x) J z hJI hinv).trans (by gcongr)
      · by_cases hfix : x ∈ O.fixed
        · rw [cylinderAcc_query_inr_fixed O.toPMF J z
            (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hfix]
          exact (ih (O.vals x) J z hJI hinv).trans (by gcongr)
        · exact cylinderAcc_badHit_inr_step_le O bad huniq target x cont hJI hfix hm hinv ih

/-- **Salted `BF-ROM` Unique-Bad-Challenge Bound.** Any `T`-query adversary against a
`P`-bit-fixing oracle over `Salt x X -> R` triggers a unique-bad-challenge winning condition on a
uniformly sampled salt with probability at most `P / |Salt| + (T + 1) / |R|`. -/
public theorem bfrom_salted_uniqueBad_le {Salt X R α : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P T : ℕ} (O : BitFixingOracle (Salt × X) R P)
    (B : Salt → ProbOracleComp (fun _ : Salt × X => R) α)
    (hB : ∀ a, (B a).IsQueryBounded T)
    (target : α → X) (win : α → R → Bool) (bad : X → R → Bool)
    (hwin : ∀ out c, win out c = true → bad (target out) c = true)
    (huniq : ∀ x r₁ r₂, bad x r₁ = true → bad x r₂ = true → r₁ = r₂) :
    (Game.succProbability (bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let out ← B' a
      let c ← ProbOracleComp.query (a, target out)
      pure (win out c)) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  classical
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  let z₀ : Salt × X → R := fun _ => Classical.arbitrary R
  rw [Game.coe_succProbability, bfromGame_eq, ← cylinderAcc_empty O.toPMF z₀,
    cylinderAcc_sample_unif_eq, ← div_eq_inv_mul]
  have hterm (a : Salt) :
      cylinderAcc O.toPMF ∅ z₀ (B a >>= fun out => ProbOracleComp.query (a, target out) >>=
          fun c => pure (win out c)) ≤
        (if a ∈ O.fixed.image Prod.fst then (1 : ℝ) else 0) +
          ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    by_cases ha : a ∈ O.fixed.image Prod.fst
    · simp only [ha, ↓reduceIte]
      exact ((cylinderAcc_le_cylinder O.toPMF ∅ z₀ _).trans_eq
        (by simpa using O.toPMF_cylinder_toReal (Finset.disjoint_empty_left O.fixed) z₀)).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [ha, ↓reduceIte, zero_add]
      refine (cylinderAcc_mono_prog O.toPMF ∅ z₀ fun H => ?_).trans <|
        (cylinderAcc_badHit_le O (fun (_, x) c => bad x c) (fun (_, x) => huniq x)
          (fun out => (a, target out)) (fun out hx => ha (Finset.mem_image.mpr ⟨_, hx, rfl⟩))
          (hB a) ∅ z₀ (Finset.disjoint_empty_left _) (fun _ h => absurd h (Finset.notMem_empty _))
        ).trans_eq (by simp)
      simp only [run_bind, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind]
      rw [← Game.coe_succProbability, ← Game.coe_succProbability]
      refine NNReal.coe_le_coe.mpr (Game.succProbability_bind_mono_on_support _ fun out _ => ?_)
      by_cases hw : win out (H (a, target out)) = true
      · simp [hw, hwin out _ hw]
      · simp [Bool.eq_false_iff.mpr hw, Game.succProbability]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hterm a) hSalt_pos.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hSalt_pos.ne', Finset.sum_boole]
  refine add_le_add (div_le_div_of_nonneg_right ?_ hSalt_pos.le) le_rfl
  exact_mod_cast (Finset.card_le_card (s := Finset.univ.filter (· ∈ O.fixed.image Prod.fst))
    (t := O.fixed.image Prod.fst) fun _ ha => (Finset.mem_filter.mp ha).2).trans
    (Finset.card_image_le.trans O.card_le)

/-- `ZMod q` specialization of `bfrom_salted_uniqueBad_le`. -/
public theorem bfrom_salted_zmod_uniqueBad_le {q P T : ℕ} [Fact q.Prime] {Salt X α : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X]
    (O : BitFixingOracle (Salt × X) (ZMod q) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × X => ZMod q) α)
    (hB : ∀ a, (B a).IsQueryBounded T)
    (target : α → X) (win : α → ZMod q → Bool) (bad : X → ZMod q → Bool)
    (hwin : ∀ out c, win out c = true → bad (target out) c = true)
    (huniq : ∀ x c₁ c₂, bad x c₁ = true → bad x c₂ = true → c₁ = c₂) :
    (Game.succProbability (bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let out ← B' a
      let c ← ProbOracleComp.query (a, target out)
      pure (win out c)) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (q : ℝ) := by
  simpa only [ZMod.card] using bfrom_salted_uniqueBad_le O B hB target win bad hwin huniq

end Cslib.Crypto.AIROM
