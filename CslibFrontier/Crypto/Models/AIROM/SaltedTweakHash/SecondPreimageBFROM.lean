/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Preimage
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Tweakable Multi-Target Second-Preimage Resistance in the `BF-ROM`

This module proves concrete `(P, T)`-`BF-ROM` multi-target second-preimage resistance bounds for
a salted tweakable random oracle `H : Salt × Tweak × X → R` over an injective tuple of tweaks
`tw : Fin m → Tweak`, both when the adversary receives `(a, xs)` and when it receives
`(a, xs, ys)` with `ys i = H (a, tw i, xs i)` supplied upfront.

The reduction resamples the `m` distinct challenge coordinates `(a, tw i, xs i)` via
`BitFixingOracle.toPMF_bind_bind_extend`, intercepts queries to those challenge coordinates with
`ys i`, and reduces directly to `cylinderAcc_mtHitTarget_le` and `avg_exists_tweak_eq_le`.
This yields the `m`-free bound `P / (|Salt| * |X|) + P / (|Salt| * |R|) + (T + 1) / |R|` (and
exact `0` at `m = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedTweakHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Oracle-Point Interception Helper -/

section Interception

variable {ι R : Type} [DecidableEq ι]

/-- Intercept oracle queries matching any point `e i` (`i : Fin m`) by returning `ys i` directly,
leaving all other oracle queries unchanged. -/
public noncomputable def interceptProg {α : Type} {m : ℕ}
    (e : Fin m → ι) (ys : Fin m → R)
    (p : ProbOracleComp (fun _ : ι => R) α) :
    ProbOracleComp (fun _ : ι => R) α :=
  OracleComp.substitute
    (fun q => match q with
      | Sum.inl n => OracleComp.query (Sum.inl n)
      | Sum.inr q =>
        open scoped Classical in
        if h : ∃ i : Fin m, e i = q then pure (ys h.choose)
        else OracleComp.query (Sum.inr q)) p

/-- `interceptProg` preserves any query bound `k`. -/
public theorem isQueryBounded_interceptProg {α : Type} {m k : ℕ}
    (e : Fin m → ι) (ys : Fin m → R)
    {p : ProbOracleComp (fun _ : ι => R) α} (hp : p.IsQueryBounded k) :
    (interceptProg e ys p).IsQueryBounded k := by
  classical
  induction hp with
  | pure v n =>
    unfold interceptProg
    simpa [OracleComp.substitute_pure] using (.pure v n)
  | liftBind q cont n _ ih =>
    unfold interceptProg at ih ⊢
    change IsQueryBounded
      (OracleComp.substitute _ (PFunctor.FreeM.bind (OracleComp.query q) cont)) _
    rw [OracleComp.substitute_bind]
    cases q with
    | inl d =>
      rw [OracleComp.substitute_query]
      exact .liftBind (Sum.inl d) _ n ih
    | inr q =>
      simp only [Sum.elim_inr]
      rw [OracleComp.substitute_query]
      dsimp only
      by_cases h : ∃ i : Fin m, e i = q
      · rw [dite_eq_left h]
        exact (ih (ys h.choose)).mono (by omega)
      · rw [dite_eq_right h]
        exact .liftBind (Sum.inr q) _ n ih

/-- Running `interceptProg e ys p` against `H` equals running `p` against
`Function.extend e ys H`. -/
public theorem run_interceptProg {α : Type} {m : ℕ}
    (H : ι → R) (e : Fin m → ι) (ys : Fin m → R)
    (p : ProbOracleComp (fun _ : ι => R) α) :
    (interceptProg e ys p).run (fun q => pure (H q)) =
      p.run (fun q => pure (Function.extend e ys H q)) := by
  classical
  induction p using OracleComp.induction with
  | pure v => simp [interceptProg, OracleComp.substitute_pure]
  | query_bind q cont ih =>
    unfold interceptProg at ih ⊢
    change ProbOracleComp.run
        (OracleComp.substitute _ (PFunctor.FreeM.bind (OracleComp.query q) cont)) _ =
      ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query q) cont) _
    rw [OracleComp.substitute_bind]
    cases q with
    | inl d =>
      rw [OracleComp.substitute_query]
      dsimp only
      change ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= fun c => _) _ =
        ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= fun c => _) _
      simp only [run_bind]
      congr 1
      funext c
      exact ih c
    | inr q =>
      have hq (k : probOracleSpec (fun _ : ι => R) (Sum.inr q) →
          ProbOracleComp (fun _ : ι => R) α) (G : ι → R) :
          ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) k)
            (fun x => pure (G x)) = ProbOracleComp.run (k (G q)) (fun x => pure (G x)) := by
        rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) k =
          (ProbOracleComp.query q >>= (k : R → _)) from rfl, run_bind, run_query, pure_bind]
      rw [OracleComp.substitute_query]
      dsimp only
      by_cases h : ∃ i : Fin m, e i = q
      · rw [dite_eq_left h, hq, Function.extend_def, dite_eq_left h]
        exact ih (ys h.choose)
      · rw [dite_eq_right h, hq, hq, Function.extend_apply' _ _ _ h]
        exact ih (H q)

variable {Salt Tweak X : Type} [DecidableEq Salt] [DecidableEq Tweak] [DecidableEq X]

private noncomputable def secHitBody [DecidableEq R] {m : ℕ}
    (tw : Fin m → Tweak) (a : Salt) (xs : Fin m → X) (ys : Fin m → R)
    (p : ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))) :
    ProbOracleComp (fun _ : Salt × Tweak × X => R) Bool := do
  match ← p with
  | none => return false
  | some (i, x') =>
    let y' ← ProbOracleComp.query (a, tw i, x')
    return decide (x' ≠ xs i ∧ y' = ys i)

private theorem prob_run_secHitBody_extend_le [Finite X] [DecidableEq R] {m : ℕ}
    (H : Salt × Tweak × X → R) (a : Salt) {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (xs : Fin m → X) (ys : Fin m → R)
    (p : ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))) :
    Pr[(secHitBody tw a xs ys p).run
        fun q => pure (Function.extend (fun i => (a, tw i, xs i)) ys H q)] ≤
      Pr[(mtHitTarget tw a ys (interceptProg (fun i => (a, tw i, xs i)) ys p)).run
        fun q => pure (H q)] := by
  cases nonempty_fintype X
  have hnot (i : Fin m) (x' : X) (hne : x' ≠ xs i) :
      ¬ ∃ j : Fin m, (a, tw j, xs j) = (a, tw i, x') := fun ⟨j, hj⟩ =>
    hne <| by rw [← (Prod.mk.inj (Prod.mk.inj hj).2).2, htw (Prod.mk.inj (Prod.mk.inj hj).2).1]
  unfold secHitBody mtHitTarget
  rw [run_bind, run_bind, run_interceptProg, ProbComp.probability_bind, ProbComp.probability_bind]
  refine Finset.sum_le_sum fun res _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  cases res with
  | none => simp
  | some pair =>
    simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure, PMF.pure_apply]
    by_cases hne : pair.2 ≠ xs pair.1
    · simp [hne, Function.extend_apply' _ _ _ (hnot pair.1 pair.2 hne)]
    · simp [hne]

end Interception

/-! ### `BF-ROM` Multi-Target Second-Preimage Bounds -/

section BFROM

variable {Salt Tweak X R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Tweak] [DecidableEq Tweak]
  [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]

/-- Exact `0` success probability in the `BF-ROM` multi-target second-preimage game with digests
when `m = 0`. -/
public theorem bfrom_saltedTweakMtSecPreimageWithDigests_zero_targets {P : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P) (tw : Fin 0 → Tweak)
    (B : Salt × (Fin 0 → X) × (Fin 0 → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin 0 × X))) :
    Game.succProbability (bfromGame O (saltedTweakMtSecPreimageWithDigestsExperiment tw) B) =
      0 := by
  rw [← NNReal.coe_eq_zero, Game.coe_succProbability, bfromGame, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_eq_zero fun H _ => mul_eq_zero_of_right _ ?_
  unfold saltedTweakMtSecPreimageWithDigestsExperiment
  simp only [run_bind, run_sample, run_evalTweaksM, pure_bind, ProbComp.probability_bind,
    ProbComp.eval_uniform]
  refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ <|
    Finset.sum_eq_zero fun xs _ => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun res _ => ?_
  cases res with
  | none => simp
  | some pair => exact pair.1.elim0

/-- Exact `0` success probability in the `BF-ROM` multi-target second-preimage game when `m = 0`. -/
public theorem bfrom_saltedTweakMtSecPreimage_zero_targets {P : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P) (tw : Fin 0 → Tweak)
    (B : Salt × (Fin 0 → X) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin 0 × X))) :
    Game.succProbability (bfromGame O (saltedTweakMtSecPreimageExperiment tw) B) = 0 := by
  have heq : bfromGame O (saltedTweakMtSecPreimageExperiment tw) B =
      bfromGame O (saltedTweakMtSecPreimageWithDigestsExperiment tw)
        (fun p => B (p.1, p.2.1)) := by
    unfold bfromGame evalAgainstOracle saltedTweakMtSecPreimageExperiment
      saltedTweakMtSecPreimageWithDigestsExperiment
    refine congrArg (O.toPMF.bind ·) (funext fun H => congrArg ProbComp.eval ?_)
    simp only [run_bind, run_sample, run_evalTweaksM, pure_bind]
    refine bind_congr fun a => bind_congr fun xs => bind_congr fun res => ?_
    cases res with
    | none => simp
    | some pair => exact pair.1.elim0
  rw [heq]
  exact bfrom_saltedTweakMtSecPreimageWithDigests_zero_targets O tw _

private theorem avg_prob_le_one {α : Type} [Fintype α] (μ : PMF α) (f : α → PMF Bool) :
    ∑ a, (μ a).toReal * (f a true).toReal ≤ 1 :=
  (Finset.sum_le_sum fun a _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
    (Probability.PMF.toReal_apply_le_one (f a) true)).trans_eq (Probability.PMF.sum_toReal μ)

omit [Nonempty Salt] [Nonempty X] in
private theorem secPreimage_extend_ys_le {m P T : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (B : Salt × (Fin m → X) × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X)))
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (xs : Fin m → X) (ys : Fin m → R) :
    ∑ H, (O.toPMF H).toReal *
        Pr[(secHitBody tw a xs ys (B (a, xs, ys))).run
          fun q => pure (Function.extend (fun i => (a, tw i, xs i)) ys H q)] ≤
      (if ∃ u ∈ O.fixed, ∃ i : Fin m,
          match u with | (s, t, x) => s = a ∧ t = tw i ∧ O.vals (s, t, x) = ys i
        then (1 : ℝ) else 0) + ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  by_cases hbad : ∃ u ∈ O.fixed, ∃ i : Fin m,
      match u with | (s, t, x) => s = a ∧ t = tw i ∧ O.vals (s, t, x) = ys i
  · rw [ite_eq_left hbad]
    linarith [avg_prob_le_one O.toPMF fun H =>
        ProbComp.eval ((secHitBody tw a xs ys (B (a, xs, ys))).run
          fun q => pure (Function.extend (fun i => (a, tw i, xs i)) ys H q)),
      show (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) by positivity]
  · rw [ite_eq_right hbad, zero_add]
    let p' := interceptProg (fun i => (a, tw i, xs i)) ys (B (a, xs, ys))
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
      (prob_run_secHitBody_extend_le H a htw xs ys (B (a, xs, ys)))
      ENNReal.toReal_nonneg).trans ?_
    rw [show (∑ H, (O.toPMF H).toReal * Pr[(mtHitTarget tw a ys p').run fun q => pure (H q)]) =
        cylinderAcc O.toPMF ∅ O.vals (mtHitTarget tw a ys p') by
      rw [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal]]
    simpa only [Finset.card_empty, zero_add, pow_one] using
      cylinderAcc_mtHitTarget_le O htw
        (fun s t x hu i h1 h2 h3 => hbad ⟨(s, t, x), hu, i, h1, h2, h3⟩)
        (isQueryBounded_interceptProg _ ys (hB (a, xs, ys)))
        ∅ (Finset.disjoint_empty_left _) O.vals
        (fun _ _ _ h => absurd h (Finset.notMem_empty _))

private theorem sum_mul_sum_comm {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (c : ℝ) (f : α → β → ℝ) :
    ∑ a : α, w a * ∑ b : β, c * f a b = c * ∑ b : β, ∑ a : α, w a * f a b := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Nonempty Salt] [Nonempty X] in
private theorem secPreimage_slice_le {m P T : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (B : Salt × (Fin m → X) × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X)))
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (xs : Fin m → X) :
    ∑ H : Salt × Tweak × X → R, (O.toPMF H).toReal *
        Pr[(secHitBody tw a xs (fun i => H (a, tw i, xs i))
          (B (a, xs, fun i => H (a, tw i, xs i)))).run fun q => pure (H q)] ≤
      (if ∃ u ∈ O.fixed, ∃ i : Fin m,
          match u with | (s, t, x) => s = a ∧ t = tw i ∧ x = xs i
        then (1 : ℝ) else 0) +
      ((Fintype.card (Fin m → R) : ℝ)⁻¹ * ∑ ys : Fin m → R,
        if ∃ u ∈ O.fixed, ∃ i : Fin m,
            match u with | (s, t, x) => s = a ∧ t = tw i ∧ O.vals (s, t, x) = ys i
        then (1 : ℝ) else 0) +
      ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hRm_pos : (0 : ℝ) < Fintype.card (Fin m → R) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → R)
  by_cases hch : ∃ u ∈ O.fixed, ∃ i : Fin m,
      match u with | (s, t, x) => s = a ∧ t = tw i ∧ x = xs i
  · rw [ite_eq_left hch]
    have hnn : (0 : ℝ) ≤ (Fintype.card (Fin m → R) : ℝ)⁻¹ * ∑ ys : Fin m → R,
        if ∃ u ∈ O.fixed, ∃ i : Fin m,
            match u with | (s, t, x) => s = a ∧ t = tw i ∧ O.vals (s, t, x) = ys i
        then (1 : ℝ) else 0 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    linarith [avg_prob_le_one O.toPMF fun H =>
        ProbComp.eval ((secHitBody tw a xs (fun i => H (a, tw i, xs i))
          (B (a, xs, fun i => H (a, tw i, xs i)))).run fun q => pure (H q)),
      show (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) by positivity]
  · rw [ite_eq_right hch, zero_add]
    let e : Fin m → Salt × Tweak × X := fun i => (a, tw i, xs i)
    have he : Function.Injective e := fun _ _ h => htw (Prod.mk.inj (Prod.mk.inj h).2).1
    have hfree : ∀ i : Fin m, e i ∉ O.fixed :=
      fun i hi => hch ⟨(a, tw i, xs i), hi, i, rfl, rfl, rfl⟩
    let g (H : Salt × Tweak × X → R) : PMF Bool :=
      ProbComp.eval ((secHitBody tw a xs (fun i => H (e i))
        (B (a, xs, fun i => H (e i)))).run fun q => pure (H q))
    have hresamp := congrArg (fun ν : PMF Bool => (ν true).toReal)
      (O.toPMF_bind_bind_extend he hfree g).symm
    have hcomp (ys : Fin m → R) (H : Salt × Tweak × X → R) :
        (fun i => Function.extend e ys H (e i)) = ys := funext fun i => he.extend_apply ys H i
    simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
      uniformOracle, g, hcomp] at hresamp
    rw [hresamp, sum_mul_sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ys _ =>
      secPreimage_extend_ys_le O htw B hB a xs ys) (by positivity)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_add, inv_mul_cancel_left₀ hRm_pos.ne']

/-- **BF-ROM Salted Tweakable Multi-Target Second-Preimage Bound (with digests supplied).**
Against any `P`-bit-fixing oracle `O` on `Salt × Tweak × X → R` and any injective tuple
`tw : Fin m → Tweak`, every `T`-query adversary given `(a, xs, ys)` wins with probability at most
`P / (|Salt| * |X|) + P / (|Salt| * |R|) + (T + 1) / |R|`, with no `m` factor. -/
public theorem bfrom_saltedTweakMtSecPreimageWithDigests_le {m P T : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (B : Salt × (Fin m → X) × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedTweakMtSecPreimageWithDigestsExperiment tw) B) :
        ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hXm_pos : (0 : ℝ) < Fintype.card (Fin m → X) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → X)
  have hrun (H : Salt × Tweak × X → R) :
      Pr[(saltedTweakMtSecPreimageWithDigestsExperiment tw B).run fun q => pure (H q)] =
        ∑ a, (Fintype.card Salt : ℝ)⁻¹ * ∑ xs, (Fintype.card (Fin m → X) : ℝ)⁻¹ *
          Pr[(secHitBody tw a xs (fun i => H (a, tw i, xs i))
            (B (a, xs, fun i => H (a, tw i, xs i)))).run fun q => pure (H q)] := by
    unfold saltedTweakMtSecPreimageWithDigestsExperiment
    rw [run_bind, ProbComp.probability_bind]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [run_sample, ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
    rw [run_bind, ProbComp.probability_bind]
    refine congrArg _ (Finset.sum_congr rfl fun _ _ => ?_)
    simp only [run_sample, ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
    rw [run_bind, run_evalTweaksM, pure_bind]
    rfl
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun]
  rw [sum_mul_sum_comm, show (Fintype.card Salt : ℝ)⁻¹ * ∑ a, ∑ H, (O.toPMF H).toReal *
        ∑ xs, (Fintype.card (Fin m → X) : ℝ)⁻¹ *
          Pr[(secHitBody tw a xs (fun i => H (a, tw i, xs i))
            (B (a, xs, fun i => H (a, tw i, xs i)))).run fun q => pure (H q)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card (Fin m → X) : ℝ)⁻¹ *
        ∑ xs, ∑ H, (O.toPMF H).toReal *
          Pr[(secHitBody tw a xs (fun i => H (a, tw i, xs i))
            (B (a, xs, fun i => H (a, tw i, xs i)))).run fun q => pure (H q)] from
    congrArg _ (Finset.sum_congr rfl fun _ _ => sum_mul_sum_comm _ _ _)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ =>
      secPreimage_slice_le O htw B hB a xs) (by positivity)) (by positivity)).trans ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, inv_mul_cancel_left₀ hXm_pos.ne']
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_add, mul_add, inv_mul_cancel_left₀ hS_pos.ne']
  exact add_le_add (add_le_add (avg_exists_tweak_eq_le O tw htw (fun u => u.2.2))
    (avg_exists_tweak_eq_le O tw htw O.vals)) le_rfl

/-- **BF-ROM Salted Tweakable Multi-Target Second-Preimage Bound (without digests).**
Against any `P`-bit-fixing oracle `O` on `Salt × Tweak × X → R` and any injective tuple
`tw : Fin m → Tweak`, every `T`-query adversary given `(a, xs)` wins with probability at most
`P / (|Salt| * |X|) + P / (|Salt| * |R|) + (T + 1) / |R|`, with no `m` factor. -/
public theorem bfrom_saltedTweakMtSecPreimage_le {m P T : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (B : Salt × (Fin m → X) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedTweakMtSecPreimageExperiment tw) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have heq : bfromGame O (saltedTweakMtSecPreimageExperiment tw) B =
      bfromGame O (saltedTweakMtSecPreimageWithDigestsExperiment tw)
        (fun p => B (p.1, p.2.1)) := by
    unfold bfromGame evalAgainstOracle saltedTweakMtSecPreimageExperiment
      saltedTweakMtSecPreimageWithDigestsExperiment
    refine congrArg (O.toPMF.bind ·) (funext fun H => congrArg ProbComp.eval ?_)
    simp only [run_bind, run_sample, run_evalTweaksM, pure_bind]
    refine bind_congr fun a => bind_congr fun xs => bind_congr fun res => ?_
    cases res with
    | none => simp
    | some pair => simp [eq_comm]
  rw [heq]
  exact bfrom_saltedTweakMtSecPreimageWithDigests_le O htw _ fun p => hB (p.1, p.2.1)

end BFROM

end Cslib.Crypto.AIROM.SaltedTweakHash
