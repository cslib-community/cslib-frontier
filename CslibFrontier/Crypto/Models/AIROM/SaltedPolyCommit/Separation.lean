/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Algebra
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.NormNum.Prime

/-!
# Negative Witnesses, Unsalted Preprocessing Attack, and Salted Separation

Provides:

1. **Exact `1 / |F|` negative witnesses for every game** (`polyBatchSoundGame`,
   `polyBatchBindGame`, `polySingleBindGame`, and `polySingleEvalGame`), ruling out vacuous
   unsatisfiability.
2. **Zero-RO-query unsalted (`Salt = Unit`) preprocessing attack**
   (`unsaltedBatchSoundAdversary`): when `2 * |F| <= 2 ^ S`, offline preprocessing scans `2 * |F|`
   distinct bad batch statements `cand (k, b)` (each accepting at challenge `gamma = 1`) and stores
   one with `H ((), cand (k, b)) = 1` in `S` advice bits, winning `polyBatchSoundGame` with
   probability at least `1 - (1 - 1 / |F|) ^ (2 * |F|)` using zero online queries (`T = 0`).
3. **Concrete salted-vs-unsalted separation witness**
   (`salted_vs_unsalted_polyBatchSound_separation`) over `ZMod 31` with `d = 2`, `m = 2`, `S = 6`,
   `T = 0`, and `Salt = BitString 12`: `> 3 / 4` unsalted versus `< 1 / 4` for every (even
   unbounded) `(6, 0)`-`AI-ROM` adversary.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyCommit

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-! ### Negative Witnesses for All Four Games -/

section NegativeWitnesses

variable {F G₁ G₂ Gₜ Salt : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

private theorem prob_uniform_eq_one_div (c : F) :
    Pr[(PMF.uniformOfFintype F).bind fun x => PMF.pure (decide (x = c))] =
      1 / (Fintype.card F : ℝ) := by
  have heq : ((PMF.uniformOfFintype F).bind fun x => PMF.pure (decide (x = c))) true =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [show (fun x : F => PMF.pure (decide (x = c))) = fun x => PMF.pure (decide (c = x)) by
      funext x; congr 1; simp [eq_comm]]
    exact Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true c
  rw [heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

omit [Fintype F] [Fintype G₁] [DecidableEq G₁] in
private theorem eval_const_single_eq (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hgt_inj : Function.Injective fun k : F => k • e g₁ g₂) {d : ℕ} (τ : F) :
    polyVerify e g₁ g₂ (PolyCommitSrs.setup g₁ g₂ d τ) 0 0 0 0 = true ∧
      polyVerify e g₁ g₂ (PolyCommitSrs.setup g₁ g₂ d τ) 0 0 1 (-g₁) = decide (τ = 1) := by
  refine ⟨by simp [polyVerify], ?_⟩
  have hiff : e (0 - (1 : F) • g₁) g₂ = e (-g₁) (τ • g₂ - (0 : F) • g₂) ↔ τ = 1 := by
    rw [zero_sub, one_smul, zero_smul, sub_zero, map_neg, LinearMap.neg_apply,
      LinearMap.neg_apply, map_smul]
    constructor
    · intro h
      have h1 : (1 : F) • e g₁ g₂ = τ • e g₁ g₂ := by simpa only [one_smul] using neg_injective h
      exact (hgt_inj h1).symm
    · intro h; simp [h]
  exact Bool.eq_iff_iff.mpr (by simpa [polyVerify, PolyCommitSrs.setup] using hiff)

omit [Fintype F] [DecidableEq F] [Fintype G₁] [DecidableEq G₁] in
private theorem batch_sound_witness_iff (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hgt : e g₁ g₂ ≠ 0) {d : ℕ} (srs : PolyCommitSrs G₁ G₂ d) (k : F) (b : Bool) (γ : F) :
    let stmt : BatchStatement G₁ F 2 :=
      ⟨![k • g₁, if b then g₁ else 0], ![0, 0], ![k + 1, if b then 0 else -1], ![0, 0]⟩
    batchHasFalse e g₁ g₂ srs stmt = true ∧
      (polyBatchVerify e g₁ g₂ srs stmt γ = true ↔ γ = 1) := by
  intro stmt
  have hΔ0 : batchDiscrepancy e g₁ g₂ srs (stmt.commits 0) (stmt.points 0)
      (stmt.evals 0) (stmt.proofs 0) = -e g₁ g₂ := by
    simp only [batchDiscrepancy, stmt, Matrix.cons_val_zero, map_zero, LinearMap.zero_apply,
      sub_zero, add_smul, one_smul, sub_add_cancel_left, map_neg, LinearMap.neg_apply]
  have hΔ1 : batchDiscrepancy e g₁ g₂ srs (stmt.commits 1) (stmt.points 1)
      (stmt.evals 1) (stmt.proofs 1) = e g₁ g₂ := by
    cases b <;> simp [batchDiscrepancy, stmt]
  have hbad : batchHasFalse e g₁ g₂ srs stmt = true := by
    rw [batchHasFalse, decide_eq_true_eq]
    refine ⟨0, ?_⟩
    cases h : polyVerify e g₁ g₂ srs (stmt.commits 0) (stmt.points 0)
        (stmt.evals 0) (stmt.proofs 0)
    · rfl
    · have h0 := (polyVerify_eq_true_iff_discrepancy_eq_zero _ _ _ _ _ _ _ _).mp h
      rw [hΔ0, neg_eq_zero] at h0
      exact absurd h0 hgt
  have hbv : polyBatchVerify e g₁ g₂ srs stmt γ = true ↔ γ = 1 := by
    rw [polyBatchVerify_eq_true_iff_sum_discrepancy_eq_zero, Fin.sum_univ_two, hΔ0, hΔ1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one]
    constructor
    · intro h
      have h1 : γ • e g₁ g₂ = (1 : F) • e g₁ g₂ := by
        rw [one_smul]
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h)
      by_contra hne
      have hsub : (γ - 1) • e g₁ g₂ = 0 := by rw [sub_smul, h1, sub_self]
      have h0 : e g₁ g₂ = 0 := by
        have := congrArg ((γ - 1)⁻¹ • ·) hsub
        simpa [← mul_smul, sub_ne_zero.mpr hne] using this
      exact hgt h0
    · intro h; simp [h]
  exact ⟨hbad, hbv⟩

/-- Constant-adversary negative witness for `polyBatchSoundGame`: exact success probability
`1 / |F|` for `m = 2` whenever `e g1 g2 != 0`. -/
public theorem succProbability_polyBatchSoundGame_const {d S : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (hgt : e g₁ g₂ ≠ 0)
    (srs : PolyCommitSrs G₁ G₂ d) :
    let stmt0 : BatchStatement G₁ F 2 := ⟨![0, 0], ![0, 0], ![1, -1], ![0, 0]⟩
    (Game.succProbability (polyBatchSoundGame (Salt := Salt) (S := S) e g₁ g₂ srs
      ⟨fun _ _ => false, fun _ _ => pure stmt0⟩) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  intro stmt0
  have hbad := (batch_sound_witness_iff e g₁ g₂ hgt srs 0 false 0).1
  have hbv (γ : F) := (batch_sound_witness_iff e g₁ g₂ hgt srs 0 false γ).2
  have hstmt0 : stmt0 = ⟨![(0 : F) • g₁, if false then g₁ else 0], ![0, 0],
      ![(0 : F) + 1, if false then 0 else -1], ![0, 0]⟩ := by
    ext i <;> fin_cases i <;> simp [stmt0]
  have hgame : polyBatchSoundGame (Salt := Salt) (S := S) e g₁ g₂ srs
      ⟨fun _ _ => false, fun _ _ => pure stmt0⟩ =
      (PMF.uniformOfFintype F).bind fun γ => PMF.pure (decide (γ = 1)) := by
    unfold polyBatchSoundGame airomGame polyBatchSoundExp
    simp_rw [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    refine (Probability.PMF.bind_congr_on_support _ _
      (fun _ => (PMF.uniformOfFintype F).bind fun γ => PMF.pure (decide (γ = 1))) fun a _ =>
        ?_).trans (PMF.bind_const _ _)
    rw [show (uniformOracle (Salt × BatchStatement G₁ F 2) F).bind (fun H =>
          PMF.pure (batchHasFalse e g₁ g₂ srs stmt0 &&
            polyBatchVerify e g₁ g₂ srs stmt0 (H (a, stmt0)))) =
        ((uniformOracle (Salt × BatchStatement G₁ F 2) F).map (fun H => H (a, stmt0))).bind
          fun γ => PMF.pure (batchHasFalse e g₁ g₂ srs stmt0 &&
            polyBatchVerify e g₁ g₂ srs stmt0 γ) by rw [PMF.bind_map]; rfl,
      uniformOracle, Probability.PMF.uniformOfFintype_pi_map_eval]
    refine congrArg (PMF.bind _) (funext fun γ => congrArg PMF.pure ?_)
    rw [hstmt0]
    exact Bool.eq_iff_iff.mpr (by rw [Bool.and_eq_true, decide_eq_true_eq, hbad, hbv γ]; simp)
  rw [Game.coe_succProbability, hgame, prob_uniform_eq_one_div]

/-- Constant-adversary negative witness for `polyBatchBindGame`: exact success probability
`1 / |F|` for `m = 1` whenever `k |-> k * e g1 g2` is injective. -/
public theorem succProbability_polyBatchBindGame_const {d S : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hgt_inj : Function.Injective fun k : F => k • e g₁ g₂) :
    let out0 : BatchBindOutput G₁ F 1 :=
      ⟨⟨![0], ![0], ![0], ![0]⟩, some (0, 1, -g₁)⟩
    (Game.succProbability (polyBatchBindGame (Salt := Salt) (d := d) (S := S) e g₁ g₂
      ⟨fun _ _ => false, fun _ _ => pure out0⟩) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  intro out0
  have hgame : polyBatchBindGame (Salt := Salt) (d := d) (S := S) e g₁ g₂
      ⟨fun _ _ => false, fun _ _ => pure out0⟩ =
      (PMF.uniformOfFintype F).bind fun τ => PMF.pure (decide (τ = 1)) := by
    unfold polyBatchBindGame airomGame polyBatchBindExp
    simp_rw [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun τ => ?_)
    have ⟨_, h1⟩ := eval_const_single_eq (d := d) e g₁ g₂ hgt_inj τ
    have hbv (γ : F) :
        polyBatchVerify e g₁ g₂ (PolyCommitSrs.setup g₁ g₂ d τ) out0.stmt γ = true := by
      simp [polyBatchVerify, polyBatchProof, out0]
    simp [out0, hbv, h1, PMF.bind_const]
  rw [Game.coe_succProbability, hgame, prob_uniform_eq_one_div]

/-- Constant-adversary negative witness for `polySingleBindGame`: exact success probability
`1 / |F|` for `m = 1` and every bit-fixing oracle `O`. -/
public theorem succProbability_polySingleBindGame_const {d P : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hgt_inj : Function.Injective fun k : F => k • e g₁ g₂)
    (O : BitFixingOracle (Salt × BatchStatement G₁ F 1) F P) :
    let out0 : BatchBindOutput G₁ F 1 :=
      ⟨⟨![0], ![0], ![0], ![0]⟩, some (0, 1, -g₁)⟩
    (Game.succProbability (polySingleBindGame (d := d) e g₁ g₂ O (fun _ => pure out0)) : ℝ) =
      1 / (Fintype.card F : ℝ) := by
  intro out0
  have hgame : polySingleBindGame (d := d) e g₁ g₂ O (fun _ => pure out0) =
      (PMF.uniformOfFintype F).bind fun τ => PMF.pure (decide (τ = 1)) := by
    unfold polySingleBindGame bfromGame evalAgainstOracle polySingleBindExp
    simp_rw [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun τ => ?_)
    have ⟨h0, h1⟩ := eval_const_single_eq (d := d) e g₁ g₂ hgt_inj τ
    simp [out0, h0, h1, PMF.bind_const]
  rw [Game.coe_succProbability, hgame, prob_uniform_eq_one_div]

/-- Constant-adversary negative witness for `polySingleEvalGame`: exact success probability
`1 / |F|` whenever `k |-> k * e g1 g2` is injective. -/
public theorem succProbability_polySingleEvalGame_const {d m S : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hgt_inj : Function.Injective fun k : F => k • e g₁ g₂) :
    let out0 : SingleEvalOutput G₁ F := ⟨0, 0, 0, 0, 1, -g₁⟩
    (Game.succProbability (polySingleEvalGame (Salt := Salt) (d := d) (m := m) (S := S) e g₁ g₂
      ⟨fun _ _ => false, fun _ _ => pure out0⟩) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  intro out0
  have hgame : polySingleEvalGame (Salt := Salt) (d := d) (m := m) (S := S) e g₁ g₂
      ⟨fun _ _ => false, fun _ _ => pure out0⟩ =
      (PMF.uniformOfFintype F).bind fun τ => PMF.pure (decide (τ = 1)) := by
    unfold polySingleEvalGame airomGame polySingleEvalExp
    simp_rw [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun τ => ?_)
    have ⟨h0, h1⟩ := eval_const_single_eq (d := d) e g₁ g₂ hgt_inj τ
    simp [isSingleEvalEquivocation, out0, h0, h1, PMF.bind_const]
  rw [Game.coe_succProbability, hgame, prob_uniform_eq_one_div]

end NegativeWitnesses

/-! ### Unsalted Preprocessing Attack and Salted Separation -/

section Separation

variable {F G₁ G₂ Gₜ : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]

private def badCand (g₁ : G₁) (x : F × Bool) : BatchStatement G₁ F 2 :=
  ⟨![x.1 • g₁, if x.2 then g₁ else 0], ![0, 0], ![x.1 + 1, if x.2 then 0 else -1], ![0, 0]⟩

omit [Fintype F] [DecidableEq F] [Fintype G₁] [DecidableEq G₁] in
private theorem badCand_injective {g₁ : G₁}
    (hg₁_inj : Function.Injective fun k : F => k • g₁) :
    Function.Injective (badCand (F := F) g₁) := by
  rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
  have hc0 := congrFun (congrArg BatchStatement.commits h) 0
  have hc1 := congrFun (congrArg BatchStatement.commits h) 1
  simp only [badCand, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  have hk : k₁ = k₂ := hg₁_inj hc0
  have hg_ne : g₁ ≠ 0 := fun h0 => one_ne_zero (hg₁_inj (by simp [h0]))
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc1
      exact absurd hc1.symm hg_ne
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc1
      exact absurd hc1 hg_ne
    · rfl
  exact Prod.ext hk hb

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) KZG batching soundness:
scans `2 * |F|` distinct bad batch statements `badCand g1 x` (each accepted at `gamma = 1`),
stores one with `H ((), badCand g1 x) = 1` in `S` advice bits whenever `2 * |F| <= 2 ^ S`, and
outputs it online with zero random-oracle queries. -/
public noncomputable def unsaltedBatchSoundAdversary (g₁ : G₁) {S : ℕ}
    (hS : Fintype.card (F × Bool) ≤ 2 ^ S) :
    BatchSoundAdversary G₁ F Unit 2 S where
  preprocess H :=
    open scoped Classical in
    let x : F × Bool :=
      if h : ∃ x : F × Bool, H ((), badCand g₁ x) = 1 then h.choose else (0, false)
    BitString.fintypeEncodingOfCardLe (F × Bool) hS x
  online σ _ :=
    let x : F × Bool := Function.invFun (BitString.fintypeEncodingOfCardLe (F × Bool) hS) σ
    pure (badCand g₁ x)

omit [Fintype G₁] [DecidableEq G₁] in
/-- `unsaltedBatchSoundAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedBatchSoundAdversary (g₁ : G₁) {S : ℕ}
    (hS : Fintype.card (F × Bool) ≤ 2 ^ S) :
    (unsaltedBatchSoundAdversary g₁ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_avoid_one_eq (cardF : ℕ) (hF : 1 ≤ cardF) (F' : Type)
    [Fintype F'] [Nonempty F'] [DecidableEq F'] (hcard : Fintype.card F' = cardF) (c : F') :
    Pr[(PMF.uniformOfFintype (F' × Bool → F')).bind fun f =>
      PMF.pure (decide (∀ x : F' × Bool, f x ≠ c))] =
      (1 - 1 / (cardF : ℝ)) ^ (2 * cardF) := by
  have hcard_ne : Fintype.card {y : F' // y ≠ c} = cardF - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
  let eqv : {f : F' × Bool → F' // ∀ x, f x ≠ c} ≃ (F' × Bool → {y : F' // y ≠ c}) :=
    ⟨fun f x => ⟨f.val x, f.property x⟩, fun g => ⟨fun x => (g x).val, fun x => (g x).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcard_sub : (Finset.univ.filter fun f : F' × Bool → F' => ∀ x, f x ≠ c).card =
      (cardF - 1) ^ (2 * cardF) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, hcard_ne,
      Fintype.card_prod, Fintype.card_bool, hcard, mul_comm]
  have hsum : ((PMF.uniformOfFintype (F' × Bool → F')).bind fun f =>
        PMF.pure (decide (∀ x : F' × Bool, f x ≠ c))) true =
      ((cardF - 1 : ℕ) : ℝ≥0∞) ^ (2 * cardF) / (cardF : ℝ≥0∞) ^ (2 * cardF) := by
    rw [PMF.bind_apply, tsum_fintype,
      Finset.sum_congr rfl (g := fun f => if ∀ x : F' × Bool, f x ≠ c then
        (Fintype.card (F' × Bool → F') : ℝ≥0∞)⁻¹ else 0) fun f _ => by
          by_cases hf : ∀ x : F' × Bool, f x ≠ c
          · rw [ite_eq_left hf, show decide (∀ x : F' × Bool, f x ≠ c) = true from
              decide_eq_true hf, PMF.uniformOfFintype_apply, PMF.pure_apply_self, mul_one]
          · rw [ite_eq_right hf, show decide (∀ x : F' × Bool, f x ≠ c) = false from
              decide_eq_false hf, PMF.pure_apply_of_ne false true (by decide), mul_zero]]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hcard_sub, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, hcard, div_eq_mul_inv,
      mul_comm (cardF : ℕ) 2]
    norm_cast
  rw [hsum, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_pow]
  congr 1
  have hFr : (cardF : ℝ) ≠ 0 := by exact_mod_cast (by omega : cardF ≠ 0)
  rw [Nat.cast_sub hF, Nat.cast_one]
  field_simp [hFr]

/-- **Unsalted Batching-Soundness Attack Lower Bound.**
When `Salt = Unit` and `2 * |F| <= 2 ^ S`, `unsaltedBatchSoundAdversary` wins
`polyBatchSoundGame` with probability at least `1 - (1 - 1 / |F|) ^ (2 * |F|)`. -/
public theorem succProbability_unsaltedBatchSoundAdversary_ge {d S : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₁_inj : Function.Injective fun k : F => k • g₁) (hgt : e g₁ g₂ ≠ 0)
    (srs : PolyCommitSrs G₁ G₂ d) (hS : Fintype.card (F × Bool) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card F : ℝ)) ^ (2 * Fintype.card F) ≤
      (Game.succProbability (polyBatchSoundGame e g₁ g₂ srs
        (unsaltedBatchSoundAdversary g₁ hS)) : ℝ) := by
  classical
  let emb : (F × Bool) ↪ (Unit × BatchStatement G₁ F 2) :=
    ⟨fun x => ((), badCand g₁ x), fun _ _ h => badCand_injective hg₁_inj (congrArg Prod.snd h)⟩
  let hit : (F × Bool → F) → Bool := fun f => decide (∃ x : F × Bool, f x = 1)
  have hmono : Pr[(uniformOracle (Unit × BatchStatement G₁ F 2) F).bind fun H =>
        PMF.pure (hit fun x => H (emb x))] ≤
      (Game.succProbability (polyBatchSoundGame e g₁ g₂ srs
        (unsaltedBatchSoundAdversary g₁ hS)) : ℝ) := by
    rw [Game.coe_succProbability]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    unfold polyBatchSoundGame airomGame polyBatchSoundExp unsaltedBatchSoundAdversary
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun H => mul_le_mul_right ?_ _
    by_cases hwin : ∃ x : F × Bool, H ((), badCand g₁ x) = 1
    · have hhit : hit (fun x => H (emb x)) = true := decide_eq_true hwin
      have hspec := hwin.choose_spec
      have ⟨hbad, hbv⟩ := batch_sound_witness_iff e g₁ g₂ hgt srs hwin.choose.1 hwin.choose.2 1
      have hinv := Function.leftInverse_invFun
        (BitString.fintypeEncodingOfCardLe (F × Bool) hS).injective hwin.choose
      simp only [hhit, PMF.pure_apply_self, dite_eq_left hwin, hinv, run_bind, run_sample, run_pure,
        run_query, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      have hbt : (batchHasFalse e g₁ g₂ srs (badCand g₁ hwin.choose) &&
          polyBatchVerify e g₁ g₂ srs (badCand g₁ hwin.choose)
            (H ((), badCand g₁ hwin.choose))) = true := by
        rw [hspec, Bool.and_eq_true]
        exact ⟨hbad, hbv.mpr rfl⟩
      rw [Bool.and_eq_true] at hbt
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ()]
      · simp only [PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
        rw [hbt.1, hbt.2, Bool.and_self, PMF.pure_apply_self]
      · intro u _ hu; exact absurd (Subsingleton.elim u ()) hu
      · intro h; exact absurd (Finset.mem_univ ()) h
    · have hhit : hit (fun x => H (emb x)) = false := decide_eq_false hwin
      simp [hhit]
  have hmap : (uniformOracle (Unit × BatchStatement G₁ F 2) F).bind
        (fun H => PMF.pure (hit fun x => H (emb x))) =
      (PMF.uniformOfFintype (F × Bool → F)).bind fun f => PMF.pure (hit f) := by
    rw [show (uniformOracle (Unit × BatchStatement G₁ F 2) F).bind
          (fun H => PMF.pure (hit fun x => H (emb x))) =
        ((uniformOracle (Unit × BatchStatement G₁ F 2) F).map
          (fun H x => H (emb x))).bind fun f => PMF.pure (hit f) by rw [PMF.bind_map]; rfl,
      uniformOracle, Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb]
  have hcompl := prob_avoid_one_eq (Fintype.card F) Fintype.card_pos F rfl 1
  have hadd : Pr[(PMF.uniformOfFintype (F × Bool → F)).bind fun f => PMF.pure (hit f)] +
      Pr[(PMF.uniformOfFintype (F × Bool → F)).bind fun f =>
        PMF.pure (decide (∀ x : F × Bool, f x ≠ 1))] = 1 := by
    have h1 := Probability.PMF.sum_toReal
      ((PMF.uniformOfFintype (F × Bool → F)).bind fun f => PMF.pure (hit f))
    rw [Fintype.sum_bool] at h1
    have hf : ((PMF.uniformOfFintype (F × Bool → F)).bind fun f => PMF.pure (hit f)) false =
        ((PMF.uniformOfFintype (F × Bool → F)).bind fun f =>
          PMF.pure (decide (∀ x : F × Bool, f x ≠ 1))) true := by
      simp only [PMF.bind_apply]
      refine tsum_congr fun f => congrArg (_ * ·) ?_
      by_cases h : ∃ x : F × Bool, f x = 1
      · have hn : ¬ ∀ x : F × Bool, f x ≠ 1 := fun hall => by
          obtain ⟨x, hx⟩ := h; exact hall x hx
        rw [show hit f = true from decide_eq_true h, decide_eq_false hn]
        simp
      · have ha : ∀ x : F × Bool, f x ≠ 1 := fun x hx => h ⟨x, hx⟩
        rw [show hit f = false from decide_eq_false h, decide_eq_true ha]
        simp
    rw [hf] at h1
    exact h1
  rw [hmap] at hmono
  linarith

/-- **Concrete Unsalted vs Salted Batching-Soundness Separation.**
Over `ZMod 31` with `d = 2`, `m = 2`, `S = 6`, and `T = 0`:
1. Unsalted (`Salt = Unit`): `unsaltedBatchSoundAdversary` wins with probability `> 3 / 4`.
2. Salted (`Salt = BitString 12`): every (even unbounded) `(6, 0)`-`AI-ROM` adversary wins with
   probability `< 1 / 4`. -/
public theorem salted_vs_unsalted_polyBatchSound_separation :
    haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    let srs := PolyCommitSrs.setup (F := ZMod 31) (1 : ZMod 31) (1 : ZMod 31) 2 0
    (∃ A : BatchSoundAdversary (ZMod 31) (ZMod 31) Unit 2 6,
      A.IsQueryBounded 0 ∧
        3 / 4 < (Game.succProbability (polyBatchSoundGame
          (LinearMap.mul (ZMod 31) (ZMod 31)) 1 1 srs A) : ℝ)) ∧
    (∀ A : BatchSoundAdversary (ZMod 31) (ZMod 31) (BitString 12) 2 6,
      A.IsQueryBounded 0 →
        (Game.succProbability (polyBatchSoundGame
          (LinearMap.mul (ZMod 31) (ZMod 31)) 1 1 srs A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  intro srs
  have hS : Fintype.card (ZMod 31 × Bool) ≤ 2 ^ 6 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    norm_num
  constructor
  · refine ⟨unsaltedBatchSoundAdversary 1 hS, isQueryBounded_unsaltedBatchSoundAdversary 1 hS, ?_⟩
    have hge := succProbability_unsaltedBatchSoundAdversary_ge
      (LinearMap.mul (ZMod 31) (ZMod 31)) 1 1 (fun _ _ h => by simpa using h)
      (by simp : LinearMap.mul (ZMod 31) (ZMod 31) 1 1 ≠ 0) srs hS
    simp only [ZMod.card] at hge
    have hnum : (3 : ℝ) / 4 < 1 - (1 - 1 / (31 : ℝ)) ^ (2 * 31) := by norm_num
    linarith
  · intro A hA
    have hbd := airom_polyBatchSound_le_two (P := 10)
      (LinearMap.mul (ZMod 31) (ZMod 31)) 1 1 srs A hA (slack := 4) (by norm_num) (by norm_num)
    refine hbd.trans_lt ?_
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card,
      Real.rpow_neg zero_le_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

end Separation

end Cslib.Crypto.AIROM.SaltedPolyCommit
