/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Algebra
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` Batching-Soundness and Evaluation-Binding Reductions

Proves concrete `(P, T)`-`BF-ROM` bounds for salted random-oracle KZG batch polynomial commitments:

1. **Unconditional batching soundness (`bfrom_polyBatchSound_le`)**: against every
   `P`-bit-fixing oracle `O` on `Salt x BatchStatement G1 F m` and every fixed SRS (honest or
   malformed), any `T`-query adversary satisfies
   `Pr[bfromGame O (polyBatchSoundExp e g1 g2 srs) B] <= P / |Salt| + (T + 1) * m / |F|`.
2. **Batch evaluation-binding reduction (`bfrom_polyBatchBind_le`)**: against every
   `P`-bit-fixing oracle `O`, any `T`-query adversary satisfies
   `Pr[bfromGame O (polyBatchBindExp e g1 g2) B] <= P / |Salt| + (T + 1) * m / |F| +
   Pr[polySingleBindGame e g1 g2 O B]`, and the conditional corollary
   `bfrom_polyBatchBind_le_of_singleBind_le`.

All theorems take the adversary variable `B` directly without exposing any constructed reduction
wrapper (zero `SecurityPremises.lean --reductions` rows). Bounding `polySingleBindGame` directly
is a conditional intermediate reduction step (no adversary efficiency class or reduction efficiency
certificate).
-/

namespace Cslib.Crypto.AIROM.SaltedPolyCommit

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Private Fresh-Slice Schwartz-Zippel Hitting Lemma -/

private theorem cylinderAcc_empty_eq_eval {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (z : D → R)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ ∅ z prog = Pr[evalAgainstOracle μ prog] := by
  unfold cylinderAcc evalAgainstOracle
  rw [Probability.PMF.bind_apply_toReal]
  exact Finset.sum_congr rfl fun H _ => by simp

private theorem cylinderAcc_badHit_base {Stmt F : Type}
    [Fintype Stmt] [DecidableEq Stmt] [Fintype F] [Nonempty F] [DecidableEq F]
    (bad : Stmt → Prop) [DecidablePred bad] (acc : Stmt → F → Bool) {m T : ℕ}
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    (s : Stmt) (J : Finset Stmt) (z : Stmt → F)
    (hgood : ∀ x ∈ J, bad x → acc x (z x) = false) :
    cylinderAcc (uniformOracle Stmt F) J z
      (ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ)) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  by_cases hs_bad : bad s
  · by_cases hsJ : s ∈ J
    · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr s) >>= _) ≤ _
      rw [cylinderAcc_query_inr_mem _ z hsJ, hgood s hsJ hs_bad, Bool.and_false,
        cylinderAcc_pure_false]
      positivity
    · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr s) >>= _) ≤ _
      rw [cylinderAcc_split_coord _ z hsJ]
      have hterm (γ : F) :
          cylinderAcc (uniformOracle Stmt F) (insert s J) (Function.update z s γ)
            (pure (decide (bad s) && acc s γ)) =
          if acc s γ = true then 1 / (Fintype.card F : ℝ) ^ (J.card + 1) else 0 := by
        simp only [decide_eq_true hs_bad, Bool.true_and]
        cases hγ : acc s γ
        · simp [cylinderAcc_pure_false]
        · rw [ite_eq_left rfl, cylinderAcc_pure_true, uniformOracle_cylinder_toReal,
            Finset.card_insert_of_notMem hsJ]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun γ : F => acc s γ = true).card : ℝ) ≤
          ((T + 1) * m : ℕ) := by
        exact_mod_cast (hSZ s hs_bad).trans (Nat.le_mul_of_pos_left m (Nat.succ_pos T))
      calc ((Finset.univ.filter fun γ : F => acc s γ = true).card : ℝ) *
              (1 / (Fintype.card F : ℝ) ^ (J.card + 1))
          = ((Finset.univ.filter fun γ : F => acc s γ = true).card : ℝ) /
              (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
              rw [pow_succ]
              field_simp [hF.ne']
        _ ≤ (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) *
              (1 / (Fintype.card F : ℝ) ^ J.card) := by gcongr
  · have hfalse : (ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ)) =
        (ProbOracleComp.query (spec := fun _ : Stmt => F) s >>= fun _ => pure false) := by
      simp [hs_bad]
    rw [hfalse]
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr s) >>= _) ≤ _
    by_cases hsJ : s ∈ J
    · rw [cylinderAcc_query_inr_mem _ z hsJ, cylinderAcc_pure_false]
      positivity
    · rw [cylinderAcc_split_coord _ z hsJ]
      simp only [cylinderAcc_pure_false, Finset.sum_const_zero]
      positivity

private theorem cylinderAcc_badHit_step {Stmt F : Type}
    [Fintype Stmt] [DecidableEq Stmt] [Fintype F] [Nonempty F] [DecidableEq F]
    (bad : Stmt → Prop) (acc : Stmt → F → Bool) {m k : ℕ}
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    (q : Stmt) (cont : F → ProbOracleComp (fun _ : Stmt => F) Bool)
    (J : Finset Stmt) (z : Stmt → F) (hqJ : q ∉ J)
    (hgood : ∀ x ∈ J, bad x → acc x (z x) = false)
    (ih : ∀ γ : F, (∀ x ∈ insert q J, bad x → acc x (Function.update z q γ x) = false) →
      cylinderAcc (uniformOracle Stmt F) (insert q J) (Function.update z q γ) (cont γ) ≤
        (((k + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ (J.card + 1))) :
    cylinderAcc (uniformOracle Stmt F) J z (OracleComp.query (Sum.inr q) >>= cont) ≤
      (((k + 2) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
  classical
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  set base : ℝ := 1 / (Fintype.card F : ℝ) ^ (J.card + 1)
  set tail : ℝ := (((k + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * base
  rw [cylinderAcc_split_coord _ z hqJ]
  have hterm (γ : F) :
      cylinderAcc (uniformOracle Stmt F) (insert q J) (Function.update z q γ) (cont γ) ≤
      (if bad q ∧ acc q γ = true then base else 0) + tail := by
    by_cases hhit : bad q ∧ acc q γ = true
    · rw [ite_eq_left hhit]
      have h1 := cylinderAcc_le_cylinder (uniformOracle Stmt F) (insert q J)
        (Function.update z q γ) (cont γ)
      rw [uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hqJ] at h1
      linarith [show 0 ≤ tail by positivity]
    · rw [ite_eq_right hhit, zero_add]
      refine ih γ fun x hx hbx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · simp only [Function.update_self]
        cases hγ : acc x γ
        · rfl
        · exact absurd ⟨hbx, hγ⟩ hhit
      · rw [Function.update_of_ne (fun h : x = q => hqJ (h ▸ hxJ))]
        exact hgood x hxJ hbx
  have hhit_sum : ∑ γ : F, (if bad q ∧ acc q γ = true then base else 0) ≤ (m : ℝ) * base := by
    by_cases hbq : bad q
    · simp only [hbq, true_and, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSZ q hbq) (by positivity)
    · simp only [hbq, false_and, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc ∑ γ : F, cylinderAcc (uniformOracle Stmt F) (insert q J) (Function.update z q γ) (cont γ)
      ≤ ∑ γ : F, ((if bad q ∧ acc q γ = true then base else 0) + tail) :=
          Finset.sum_le_sum fun γ _ => hterm γ
    _ = (∑ γ : F, if bad q ∧ acc q γ = true then base else 0) + (Fintype.card F : ℝ) * tail := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (m : ℝ) * base + (Fintype.card F : ℝ) * tail := add_le_add hhit_sum le_rfl
    _ = (((k + 2) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ J.card) := by
          dsimp only [base, tail]
          rw [pow_succ]
          push_cast
          field_simp [hF.ne']
          ring

private theorem cylinderAcc_badHit_le {Stmt F : Type}
    [Fintype Stmt] [DecidableEq Stmt] [Fintype F] [Nonempty F] [DecidableEq F]
    (bad : Stmt → Prop) [DecidablePred bad] (acc : Stmt → F → Bool) {m : ℕ}
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    {T : ℕ} {p : ProbOracleComp (fun _ : Stmt => F) Stmt} (hp : p.IsQueryBounded T)
    (J : Finset Stmt) (z : Stmt → F)
    (hgood : ∀ x ∈ J, bad x → acc x (z x) = false) :
    cylinderAcc (uniformOracle Stmt F) J z
      (p >>= fun s => ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ)) ≤
      (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
  let tail : Stmt → ProbOracleComp (fun _ : Stmt => F) Bool :=
    fun s => ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ)
  induction hp generalizing J z with
  | pure s k =>
    simpa only [pure_bind] using cylinderAcc_badHit_base bad acc hSZ s J z hgood
  | liftBind q cont k _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      change cylinderAcc (uniformOracle Stmt F) J z
        (OracleComp.query (Sum.inl d) >>= fun a => cont a >>= tail) ≤ _
      rw [cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => ih a J z hgood) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr s =>
      simp only [Sum.elim_inr]
      change cylinderAcc (uniformOracle Stmt F) J z
        (OracleComp.query (Sum.inr s) >>= fun γ => cont γ >>= tail) ≤ _
      by_cases hsJ : s ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hsJ]
        refine (ih (z s) J z hgood).trans ?_
        have hle : (k + 1) * m ≤ (k + 1 + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ _)
        gcongr
      · refine cylinderAcc_badHit_step bad acc hSZ s _ J z hsJ hgood fun γ hgood' => ?_
        have h := ih γ (insert s J) (Function.update z s γ) hgood'
        rwa [Finset.card_insert_of_notMem hsJ] at h

private def sliceSim {Salt Stmt F : Type} [DecidableEq Salt]
    (a : Salt) (H : Salt × Stmt → F) :
    (Salt × Stmt) → ProbOracleComp (fun _ : Stmt => F) F :=
  fun x => if x.1 = a then ProbOracleComp.query x.2 else pure (H x)

private theorem run_simulate_sliceSim {Salt Stmt F α : Type} [DecidableEq Salt]
    (a : Salt) (H : Salt × Stmt → F) (f : Stmt → F)
    (p : ProbOracleComp (fun _ : Salt × Stmt => F) α) :
    (p.simulate (sliceSim a H)).run (fun s => pure (f s)) =
      p.run (fun x => pure (Function.extend (fun s : Stmt => (a, s)) f H x)) := by
  have he : Function.Injective (fun s : Stmt => (a, s)) := fun _ _ h => by simpa using h
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext x
  by_cases hxa : x.1 = a
  · rcases x with ⟨a', s⟩
    subst hxa
    simp only [sliceSim, ↓reduceIte, run_query, he.extend_apply]
  · have hnot : ¬ ∃ s : Stmt, (a, s) = x := fun ⟨s, hs⟩ => hxa (by rw [← hs])
    simp only [sliceSim, hxa, ↓reduceIte, run_pure, Function.extend_apply' _ _ _ hnot]

private theorem prob_slice_badHit_le {Salt Stmt F : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype F] [Nonempty F]
    {P T m : ℕ} (O : BitFixingOracle (Salt × Stmt) F P)
    (a : Salt) (hfree : ∀ s : Stmt, (a, s) ∉ O.fixed)
    (bad : Stmt → Prop) [DecidablePred bad] (acc : Stmt → F → Bool)
    (hSZ : ∀ s, bad s → (Finset.univ.filter fun γ : F => acc s γ = true).card ≤ m)
    (p : ProbOracleComp (fun _ : Salt × Stmt => F) Stmt) (hp : p.IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (do
      let s ← p
      let γ ← ProbOracleComp.query (a, s)
      return decide (bad s) && acc s γ)] ≤ (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let prog := do
    let s ← p
    let γ ← ProbOracleComp.query (a, s)
    return decide (bad s) && acc s γ
  have he : Function.Injective (fun s : Stmt => (a, s)) := fun _ _ h => by simpa using h
  have hrew : evalAgainstOracle O.toPMF prog =
      O.toPMF.bind fun H => (uniformOracle Stmt F).bind fun f =>
        ProbComp.eval (prog.run fun x => pure (Function.extend (fun s => (a, s)) f H x)) :=
    (O.toPMF_bind_bind_extend he hfree fun H' =>
      ProbComp.eval (prog.run fun x => pure (H' x))).symm
  have hbound (H : Salt × Stmt → F) :
      Pr[evalAgainstOracle (uniformOracle Stmt F) (prog.simulate (sliceSim a H))] ≤
        (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have hsim : prog.simulate (sliceSim a H) =
        p.simulate (sliceSim a H) >>= fun s =>
          ProbOracleComp.query s >>= fun γ => pure (decide (bad s) && acc s γ) := by
      simp [prog, ProbOracleComp.simulate_bind, sliceSim]
    have hq : (p.simulate (sliceSim a H)).IsQueryBounded T :=
      hp.simulate (handler := sliceSim a H) fun x => by
        by_cases hx : x.1 = a
        · simp only [sliceSim, hx, ↓reduceIte]
          exact IsQueryBounded.query x.2
        · simp only [sliceSim, hx, ↓reduceIte]
          exact .pure _ 1
    rw [hsim, ← cylinderAcc_empty_eq_eval (uniformOracle Stmt F) (fun _ => Classical.arbitrary F)]
    simpa only [Finset.card_empty, pow_zero, div_one, mul_one] using
      cylinderAcc_badHit_le bad acc hSZ hq ∅ (fun _ => Classical.arbitrary F) (by simp)
  change Pr[evalAgainstOracle O.toPMF prog] ≤ _
  rw [hrew, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le O.toPMF _ _ fun H => ?_
  have hinner : Pr[(uniformOracle Stmt F).bind fun f =>
        ProbComp.eval (prog.run fun x => pure (Function.extend (fun s => (a, s)) f H x))] =
      Pr[evalAgainstOracle (uniformOracle Stmt F) (prog.simulate (sliceSim a H))] := by
    simp only [evalAgainstOracle, run_simulate_sliceSim]
  rw [hinner]
  exact hbound H

private theorem prob_bind_le_add_of_imp {α : Type} (p : ProbComp α) (f g h : α → Bool)
    (himp : ∀ x, f x = true → (g x || h x) = true) :
    Pr[ProbComp.eval (p >>= fun x => pure (f x))] ≤
      Pr[ProbComp.eval (p >>= fun x => pure (g x))] +
        Pr[ProbComp.eval (p >>= fun x => pure (h x))] := by
  have henn : (ProbComp.eval (p >>= fun x => pure (f x))) true ≤
      (ProbComp.eval (p >>= fun x => pure (g x))) true +
        (ProbComp.eval (p >>= fun x => pure (h x))) true := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, ← tsum_add,
      ← mul_add]
    refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
    cases hf : f x
    · simp
    · cases hg : g x <;> cases hh : h x
      · exact absurd (himp x hf) (by simp [hg, hh])
      · simp
      · simp
      · simp
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) henn
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hle

/-! ### Main `BF-ROM` Theorems -/

section MainBFROM

variable {F G₁ G₂ Gₜ Salt : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- **Unconditional `(P, T)`-`BF-ROM` Batching-Soundness Bound.**
For any `P`-bit-fixing oracle `O`, any fixed SRS `srs` (honest or malformed), and any `T`-query
adversary `B`, the probability that `B` outputs a batch statement with at least one failing
individual opening whose salted Fiat-Shamir batch check still accepts is at most
`P / |Salt| + (T + 1) * m / |F|`. -/
public theorem bfrom_polyBatchSound_le {d m P T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P)
    (B : BatchSoundOnline G₁ F Salt m) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (polyBatchSoundExp e g₁ g₂ srs) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hbad_card : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast Finset.card_image_le.trans O.card_le
  have hswap : bfromGame O (polyBatchSoundExp e g₁ g₂ srs) B =
      (PMF.uniformOfFintype Salt).bind fun a =>
        evalAgainstOracle O.toPMF (do
          let stmt ← B a
          let γ ← ProbOracleComp.query (a, stmt)
          return batchHasFalse e g₁ g₂ srs stmt && polyBatchVerify e g₁ g₂ srs stmt γ) := by
    unfold bfromGame evalAgainstOracle polyBatchSoundExp
    simp_rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  rw [Game.coe_succProbability, hswap, Probability.PMF.bind_apply_toReal]
  have hterm (a : Salt) :
      Pr[evalAgainstOracle O.toPMF (do
        let stmt ← B a
        let γ ← ProbOracleComp.query (a, stmt)
        return batchHasFalse e g₁ g₂ srs stmt && polyBatchVerify e g₁ g₂ srs stmt γ)] ≤
      (if a ∈ badSalts then (1 : ℝ) else 0) +
        (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have h1 : Pr[evalAgainstOracle O.toPMF (do
        let stmt ← B a
        let γ ← ProbOracleComp.query (a, stmt)
        return batchHasFalse e g₁ g₂ srs stmt && polyBatchVerify e g₁ g₂ srs stmt γ)] ≤ 1 :=
        Probability.PMF.toReal_apply_le_one _ _
      linarith [show (0 : ℝ) ≤ (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      have hfree : ∀ s, (a, s) ∉ O.fixed := fun s hs =>
        ha (Finset.mem_image.mpr ⟨(a, s), hs, rfl⟩)
      have hsz (s : BatchStatement G₁ F m) (hs : batchHasFalse e g₁ g₂ srs s = true) :=
        card_polyBatchVerify_true_le e g₁ g₂ srs s hs
      have hbd := prob_slice_badHit_le O a hfree
        (fun s => batchHasFalse e g₁ g₂ srs s = true) (polyBatchVerify e g₁ g₂ srs)
        hsz (B a) (hB a)
      exact hbd
  calc ∑ a : Salt, (PMF.uniformOfFintype Salt a).toReal * _
      ≤ ∑ a : Salt, (PMF.uniformOfFintype Salt a).toReal *
          ((if a ∈ badSalts then (1 : ℝ) else 0) +
            (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hterm a) ENNReal.toReal_nonneg
    _ = (badSalts.card : ℝ) / (Fintype.card Salt : ℝ) +
          (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
          simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, mul_add, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one]
          field_simp [hSalt.ne']
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) +
          (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) := by gcongr

private def singleWinBool {d m : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (srs : PolyCommitSrs G₁ G₂ d) (out : BatchBindOutput G₁ F m) : Bool :=
  match out.alt with
  | none => false
  | some (i, y', π') =>
    decide (y' ≠ out.stmt.evals i) &&
      polyVerify e g₁ g₂ srs (out.stmt.commits i) (out.stmt.points i)
        (out.stmt.evals i) (out.stmt.proofs i) &&
      polyVerify e g₁ g₂ srs (out.stmt.commits i) (out.stmt.points i) y' π'

private def batchWinBool {d m : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (srs : PolyCommitSrs G₁ G₂ d) (H : Salt × BatchStatement G₁ F m → F)
    (a : Salt) (out : BatchBindOutput G₁ F m) : Bool :=
  match out.alt with
  | none => false
  | some (i, y', π') =>
    polyBatchVerify e g₁ g₂ srs out.stmt (H (a, out.stmt)) &&
      decide (y' ≠ out.stmt.evals i) &&
      polyVerify e g₁ g₂ srs (out.stmt.commits i) (out.stmt.points i) y' π'

private theorem batchBind_tau_le {d m P T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P)
    (B : BatchBindOnline G₁ G₂ F Salt d m) (hB : ∀ c, (B c).IsQueryBounded T) (τ : F) :
    let srs := PolyCommitSrs.setup g₁ g₂ d τ
    Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
      ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
        pure (batchWinBool e g₁ g₂ srs H a out))] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
            pure (singleWinBool e g₁ g₂ srs out))] := by
  intro srs
  let soundWin (H : Salt × BatchStatement G₁ F m → F) (a : Salt)
      (out : BatchBindOutput G₁ F m) : Bool :=
    batchHasFalse e g₁ g₂ srs out.stmt && polyBatchVerify e g₁ g₂ srs out.stmt (H (a, out.stmt))
  have hpoint (H : Salt × BatchStatement G₁ F m → F) (a : Salt) (out : BatchBindOutput G₁ F m) :
      batchWinBool e g₁ g₂ srs H a out = true →
        (soundWin H a out || singleWinBool e g₁ g₂ srs out) = true := by
    cases halt : out.alt with
    | none => simp [batchWinBool, halt]
    | some p =>
      rcases p with ⟨i, y', π'⟩
      simp only [batchWinBool, soundWin, singleWinBool, halt, Bool.and_eq_true, Bool.or_eq_true]
      rintro ⟨⟨hbv, hne⟩, hv'⟩
      cases hv : polyVerify e g₁ g₂ srs (out.stmt.commits i) (out.stmt.points i)
          (out.stmt.evals i) (out.stmt.proofs i)
      · exact Or.inl ⟨by rw [batchHasFalse, decide_eq_true_eq]; exact ⟨i, hv⟩, hbv⟩
      · exact Or.inr ⟨⟨hne, rfl⟩, hv'⟩
  have hsound := bfrom_polyBatchSound_le e g₁ g₂ srs O
    (fun a => BatchBindOutput.stmt <$> B (srs, a)) fun a => by
      simpa [map_eq_bind_pure_comp] using (hB (srs, a)).bind (m := 0) fun _ => .pure _ 0
  have hsound_eq :
      (Game.succProbability (bfromGame O (polyBatchSoundExp e g₁ g₂ srs)
        fun a => BatchBindOutput.stmt <$> B (srs, a)) : ℝ) =
      Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
          pure (soundWin H a out))] := by
    rw [Game.coe_succProbability]
    refine congrArg (fun ν : Game => (ν true).toReal) ?_
    unfold bfromGame evalAgainstOracle polyBatchSoundExp
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    simp_rw [map_eq_bind_pure_comp, run_bind, run_sample, run_query, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_bind, Function.comp_apply, run_pure, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  have hsplit : Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
          pure (batchWinBool e g₁ g₂ srs H a out))] ≤
      Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
          pure (soundWin H a out))] +
      Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
          pure (singleWinBool e g₁ g₂ srs out))] := by
    simp_rw [Probability.PMF.bind_apply_toReal]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun H _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) ENNReal.toReal_nonneg
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (prob_bind_le_add_of_imp _ _ _ _ (hpoint H a)) ENNReal.toReal_nonneg
  rw [hsound_eq] at hsound
  linarith

/-- **Unconditional `(P, T)`-`BF-ROM` Batch Evaluation-Binding Reduction.**
Reduces `polyBatchBindExp` directly to `polySingleBindGame` with loss
`P / |Salt| + (T + 1) * m / |F|`, valid for all `P`, `d`, `m`, `T`, and `|Salt|`. -/
public theorem bfrom_polyBatchBind_le {d m P T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P)
    (B : BatchBindOnline G₁ G₂ F Salt d m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (polyBatchBindExp e g₁ g₂) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        (Game.succProbability (polySingleBindGame e g₁ g₂ O B) : ℝ) := by
  set C : ℝ := (P : ℝ) / (Fintype.card Salt : ℝ) + (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ)
  have hlhs : bfromGame O (polyBatchBindExp e g₁ g₂) B =
      (PMF.uniformOfFintype F).bind fun τ =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((B (PolyCommitSrs.setup g₁ g₂ d τ, a)).run (fun x => pure (H x)) >>=
            fun out => pure (batchWinBool e g₁ g₂ (PolyCommitSrs.setup g₁ g₂ d τ) H a out)) := by
    unfold bfromGame evalAgainstOracle polyBatchBindExp
    simp_rw [run_bind, run_sample, run_query, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun τ =>
      congrArg (PMF.bind _) (funext fun a => ?_)))).trans (PMF.bind_comm _ _ _)
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, batchWinBool]
    refine congrArg (PMF.bind _) (funext fun out => congrArg PMF.pure ?_)
    cases out.alt with
    | none => rfl
    | some p =>
      rcases p with ⟨i, y', π'⟩
      rfl
  have hrhs : polySingleBindGame e g₁ g₂ O B =
      (PMF.uniformOfFintype F).bind fun τ =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((B (PolyCommitSrs.setup g₁ g₂ d τ, a)).run (fun x => pure (H x)) >>=
            fun out => pure (singleWinBool e g₁ g₂ (PolyCommitSrs.setup g₁ g₂ d τ) out)) := by
    unfold polySingleBindGame bfromGame evalAgainstOracle polySingleBindExp
    simp_rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  rw [Game.coe_succProbability, Game.coe_succProbability, hlhs, hrhs,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  calc ∑ τ : F, (PMF.uniformOfFintype F τ).toReal * _
      ≤ ∑ τ : F, (PMF.uniformOfFintype F τ).toReal *
          (C + Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
            ProbComp.eval ((B (PolyCommitSrs.setup g₁ g₂ d τ, a)).run (fun x => pure (H x)) >>=
              fun out => pure (singleWinBool e g₁ g₂ (PolyCommitSrs.setup g₁ g₂ d τ) out))]) :=
          Finset.sum_le_sum fun τ _ =>
            mul_le_mul_of_nonneg_left (batchBind_tau_le e g₁ g₂ O B hB τ) ENNReal.toReal_nonneg
    _ = C + ∑ τ : F, (PMF.uniformOfFintype F τ).toReal * _ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- Conditional reduction step: corollary of `bfrom_polyBatchBind_le` assuming an explicit bound
`eps` on `polySingleBindGame` (no adversary efficiency class or reduction efficiency
certificate). -/
public theorem bfrom_polyBatchBind_le_of_singleBind_le {d m P T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P)
    (B : BatchBindOnline G₁ G₂ F Salt d m) (hB : ∀ c, (B c).IsQueryBounded T)
    {eps : ℝ} (hSingle : (Game.succProbability (polySingleBindGame e g₁ g₂ O B) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (polyBatchBindExp e g₁ g₂) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((T + 1) * m : ℕ) : ℝ) / (Fintype.card F : ℝ) + eps :=
  (bfrom_polyBatchBind_le e g₁ g₂ O B hB).trans (by linarith)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedPolyCommit
