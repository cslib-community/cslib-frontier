/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Algebra
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.SliceHit
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.Union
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

/-! ### Main `BF-ROM` Theorems -/

private theorem prob_bind_le_add_of_imp {α : Type} (p : ProbComp α) (f g h : α → Bool)
    (himp : ∀ x, f x = true → (g x || h x) = true) :
    Pr[p >>= fun x => pure (f x)] ≤
      Pr[p >>= fun x => pure (g x)] + Pr[p >>= fun x => pure (h x)] := by
  have hev (q : α → Bool) :
      Pr[p >>= fun x => pure (q x)] =
        ((ProbComp.eval p).toOuterMeasure {x | q x = true}).toReal := by
    rw [← ProbComp.probability_map_decide_mem]
    simp [map_eq_bind_pure_comp]
  rw [hev f, hev g, hev h]
  exact Probability.PMF.toOuterMeasure_toReal_le_add (ProbComp.eval p) fun x hx =>
    (Bool.or_eq_true _ _).mp (himp x hx)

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
      · exact Or.inl ⟨decide_eq_true ⟨i, hv⟩, hbv⟩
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
  rw [hsound_eq] at hsound
  have hsplit : Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
          pure (batchWinBool e g₁ g₂ srs H a out))] ≤
      Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
          pure (soundWin H a out))] +
      Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((B (srs, a)).run (fun x => pure (H x)) >>= fun out =>
          pure (singleWinBool e g₁ g₂ srs out))] := by
    simp_rw [Probability.PMF.bind_apply_toReal, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (prob_bind_le_add_of_imp _ _ _ _ (hpoint H a)) ENNReal.toReal_nonneg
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
