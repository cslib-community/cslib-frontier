/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.SliceSandwich
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `(P, T)`-`BF-ROM` Derived-Key Secrecy Bounds for Salted DKG

Proves concrete `(P, T)`-`BF-ROM` derived-session-key secrecy bounds for threshold Feldman/Pedersen
DKG over `(Salt × F × Info → Out)` random oracles against any static corrupt coalition `I ⊆ J`
(`J.card = params.threshold`, `< t` corrupt parties) and any qualified dealer set `Q` containing an
honest dealer `hStar ∈ Q`.

1. **Key-hit slice coupling (`bfrom_saltedDKG_le_hit`):** reusing the two-sided
   `evalNoHit`/`evalFlag` sandwich in `SaltedDKG.SliceSandwich` (no factor-of-2 loss), averaging
   over the unfixed `(a, sk, ·)` slice yields
   `Game.advantage real ideal ≤ P / (|Salt| * |F|) + Pr[saltedDKGHitExp]`.
2. **Exact zero-loss DLog equivalence (`bfrom_saltedDKGHit_eq_dlog`):** when `g ≠ 0`, `I ⊆ J`,
   `J.card = params.threshold`, and `hStar ∈ Q`, `Shamir.uniformOfFintype_map_interpCoeffs` and
   `dkgViewSim_eq_dkgViewOf` identify `saltedDKGHitExp` identically with the trapdoor-free DLog
   target experiment `saltedDKGDLogExp`.
3. **Unconditional `T = 0` bounds (`bfrom_saltedDKG_zero_le`, `bfrom_saltedDKG_zero_le_salt`):**
   for zero-RO-query adversaries, `Pr[saltedDKGHitExp] = 0`, giving
   `≤ P / (|Salt| * |F|) ≤ P / |Salt|` with no hardness assumption.

## Main results

* `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_le_hit`: concrete `(P, T)`-`BF-ROM` bound in terms
  of the blind secret-key-hitting experiment.
* `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKGHit_eq_dlog`: exact equality between the blind
  hitting game and the trapdoor-free DLog target game when `g ≠ 0`.
* `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_le`: concrete `(P, T)`-`BF-ROM` bound in terms of
  the trapdoor-free DLog target game.
* `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_le_salt`: weakened `P / |Salt| + Pr[DLog]` form.
* `Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGHitExp_zero`,
  `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_zero_le_salt`: unconditional `T = 0` bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedDKG

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.AIROM.SaltedDKG.Internal
open scoped Probability

private theorem avg5_sub_eq {α β γ δ ε ζ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (ca cb cc cd ce : ℝ) (f g : α → β → γ → δ → ε → ζ → ℝ) :
    ca * ∑ a, cb * ∑ b, cc * ∑ c, cd * ∑ d, ce * ∑ e, ∑ z, f a b c d e z -
    ca * ∑ a, cb * ∑ b, cc * ∑ c, cd * ∑ d, ce * ∑ e, ∑ z, g a b c d e z =
    ca * ∑ a, cb * ∑ b, cc * ∑ c, cd * ∑ d, ce * ∑ e, ∑ z,
      (f a b c d e z - g a b c d e z) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun e _ => (Finset.sum_sub_distrib ..).symm)

private theorem swap_outer_two {α β γ δ ε : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (ca cb cc cd ce : ℝ) (f : α → β → γ → δ → ε → ℝ) :
    ca * ∑ a : α, cb * ∑ b : β, cc * ∑ c : γ, cd * ∑ d : δ, ce * ∑ e : ε, f a b c d e =
      cc * ∑ c : γ, cd * ∑ d : δ, ce * ∑ e : ε, ca * ∑ a : α, cb * ∑ b : β, f a b c d e := by
  simp_rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <|
    Finset.sum_comm.trans <| (Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans <|
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans <|
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

section MainBFROM

variable {F Party G Salt Info Out State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Info] [DecidableEq Info]
  [Fintype Out] [Nonempty Out]

omit [DecidableEq Party] in
private theorem eval_exp_eq_avg_swapped {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party)
    (body : Salt → F → Shamir.Randomness params → F → Shamir.Randomness params →
      ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool) :
    Pr[evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let sk ← ProbOracleComp.sample ($ᵗ F)
        let r_a ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
        let b₀ ← ProbOracleComp.sample ($ᵗ F)
        let r_b ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
        body a sk r_a b₀ r_b)] =
      (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_a,
        (Fintype.card F : ℝ)⁻¹ * ∑ b₀ : F,
          (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_b,
            (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ sk : F,
              ∑ H, (O.toPMF H).toReal * Pr[(body a sk r_a b₀ r_b).run fun x => pure (H x)] := by
  refine Eq.trans ?_ (swap_outer_two _ _ _ _ _ _)
  rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))))

private theorem abs_avg_le_const_add {α : Type} [Fintype α] [Nonempty α] (d t : α → ℝ) {c : ℝ}
    (hle : ∀ x, |d x| ≤ c + t x) :
    |(Fintype.card α : ℝ)⁻¹ * ∑ x : α, d x| ≤ c + (Fintype.card α : ℝ)⁻¹ * ∑ x : α, t x := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := α)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => hle x)) (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hα, one_mul]

omit [DecidableEq Party] [Nonempty Salt] [AddCommGroup G] [Module F G] in
private theorem bfrom_saltedDKG_term_le {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (bad : Finset F)
    (hfree : sk ∉ bad → ∀ x : Info, (a, sk, x) ∉ O.fixed) :
    |∑ H, (O.toPMF H).toReal *
        (Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (H x)] -
         Pr[(saltedDKGIdealBody params I view B).run fun x => pure (H x)])| ≤
      (if sk ∈ bad then (1 : ℝ) else 0) +
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedDKGLogBody params I view
              (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run fun x => pure (H x)] := by
  by_cases hbad : sk ∈ bad
  · rw [ite_eq_left hbad]
    have h1 : |∑ H, (O.toPMF H).toReal *
        (Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (H x)] -
         Pr[(saltedDKGIdealBody params I view B).run fun x => pure (H x)])| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ = ∑ H, (O.toPMF H).toReal *
                |Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (H x)] -
                 Pr[(saltedDKGIdealBody params I view B).run fun x => pure (H x)]| :=
              Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ H, (O.toPMF H).toReal * 1 := Finset.sum_le_sum fun H _ =>
              mul_le_mul_of_nonneg_left (by
                have h := NNReal.coe_le_one.mpr (Game.advantage_le_one
                  (ProbComp.eval ((saltedDKGRealBody params I a sk view B).run
                    fun x => pure (H x)))
                  (ProbComp.eval ((saltedDKGIdealBody params I view B).run
                    fun x => pure (H x))))
                rwa [Game.coe_advantage, Game.coe_succProbability,
                  Game.coe_succProbability] at h) ENNReal.toReal_nonneg
        _ = 1 := by simp [Probability.PMF.sum_toReal]
    have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal *
        Pr[(saltedDKGLogBody params I view
            (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run fun x => pure (H x)] :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith
  · rw [ite_eq_right hbad, zero_add]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [sum_toReal_plantOracle_eq O a sk (hfree hbad)
          (fun H => Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (H x)]),
        sum_toReal_plantOracle_eq O a sk (hfree hbad)
          (fun H => Pr[(saltedDKGIdealBody params I view B).run fun x => pure (H x)])]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hhit := abs_avg_real_sub_ideal_le_hit params I a sk view B H
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hhit
    exact mul_le_mul_of_nonneg_left hhit ENNReal.toReal_nonneg

private theorem bfrom_saltedDKG_coin_le {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (r_a : Shamir.Randomness params) (b₀ : F) (r_b : Shamir.Randomness params) :
    let view (a : Salt) (sk : F) := dkgViewOf params I Q g h a
      (dkgAllCoins params I hStar corrupt extra
        ⟨sk - dkgRestSecret params I Q hStar corrupt extra, r_a, b₀, r_b⟩)
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ sk : F,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(saltedDKGRealBody params I a sk (view a sk) B).run fun x => pure (H x)] -
           Pr[(saltedDKGIdealBody params I (view a sk) B).run fun x => pure (H x)])| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) +
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ sk : F,
          ∑ H, (O.toPMF H).toReal *
            Pr[(saltedDKGLogBody params I (view a sk)
                (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run fun x => pure (H x)] := by
  intro view
  let bad (a : Salt) : Finset F := (O.fixed.filter fun x => x.1 = a).image fun ⟨_, sk, _⟩ => sk
  have hbad_sum : ∑ a : Salt, (bad a).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hbad_r : ∑ a : Salt, ((bad a).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hbad_sum
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ sk : F,
          ((if sk ∈ bad a then (1 : ℝ) else 0) +
            ∑ H, (O.toPMF H).toReal *
              Pr[(saltedDKGLogBody params I (view a sk)
                  (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run
                  fun x => pure (H x)]) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun sk _ =>
            bfrom_saltedDKG_term_le O params I a sk (view a sk) B (bad a) fun hnot x hx =>
              hnot (Finset.mem_image.mpr ⟨(a, sk, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)))
          (by positivity)
    _ = (∑ a : Salt, ((bad a).card : ℝ)) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) +
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ sk : F,
            ∑ H, (O.toPMF H).toReal *
              Pr[(saltedDKGLogBody params I (view a sk)
                  (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run fun x => pure (H x)] := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, mul_add, ← Finset.mul_sum]
        field_simp [hSalt.ne', hF.ne']
        rw [Finset.mul_sum]
        simp_rw [mul_div_cancel₀ _ hF.ne']
        rw [Finset.sum_add_distrib]
    _ ≤ _ := by gcongr

/-- **BF-ROM Salted DKG Derived-Key Secrecy Bound (hitting form).** Against any `P`-bit-fixing
oracle `O` on `Salt × F × Info → Out`, the distinguishing advantage between real derived key
`H (a, sk, info)` and uniform `u ← $ᵗ Out` is at most `P / (|Salt| * |F|) + Pr[saltedDKGHitExp]`
(no factor-of-2 loss). Valid at all boundaries `P = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedDKG_le_hit {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) +
        (Game.succProbability
          (bfromGame O (saltedDKGHitExp params I Q hStar g h corrupt extra) B) : ℝ) := by
  let view (a : Salt) (sk : F) (r_a : Shamir.Randomness params) (b₀ : F)
      (r_b : Shamir.Randomness params) :=
    dkgViewOf params I Q g h a (dkgAllCoins params I hStar corrupt extra
      ⟨sk - dkgRestSecret params I Q hStar corrupt extra, r_a, b₀, r_b⟩)
  have hLHS : (Game.advantage
      (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) =
      |(Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_a,
        (Fintype.card F : ℝ)⁻¹ * ∑ b₀,
          (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_b,
            (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card F : ℝ)⁻¹ * ∑ sk,
              ∑ H, (O.toPMF H).toReal *
                (Pr[(saltedDKGRealBody params I a sk (view a sk r_a b₀ r_b) B).run
                    fun x => pure (H x)] -
                 Pr[(saltedDKGIdealBody params I (view a sk r_a b₀ r_b) B).run
                    fun x => pure (H x)])| := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      bfromGame, bfromGame]
    unfold saltedDKGRealExp saltedDKGIdealExp
    rw [eval_exp_eq_avg_swapped O params _, eval_exp_eq_avg_swapped O params _]
    refine congrArg abs ((avg5_sub_eq _ _ _ _ _ _ _).trans ?_)
    refine congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
      congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
        congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)))))
  have hRHS : (Game.succProbability
      (bfromGame O (saltedDKGHitExp params I Q hStar g h corrupt extra) B) : ℝ) =
      (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_a,
        (Fintype.card F : ℝ)⁻¹ * ∑ b₀,
          (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_b,
            (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card F : ℝ)⁻¹ * ∑ sk,
              ∑ H, (O.toPMF H).toReal *
                Pr[(saltedDKGLogBody params I (view a sk r_a b₀ r_b)
                    (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run
                    fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame]
    unfold saltedDKGHitExp
    rw [eval_exp_eq_avg_swapped O params _]
  rw [hLHS, hRHS]
  exact abs_avg_le_const_add _ _ fun r_a => abs_avg_le_const_add _ _ fun b₀ =>
    abs_avg_le_const_add _ _ fun r_b =>
      bfrom_saltedDKG_coin_le O params I Q hStar g h corrupt extra B r_a b₀ r_b

/-- **Exact Zero-Loss DLog Equivalence.** When `g ≠ 0`, `I ⊆ J` (`J.card = params.threshold`), and
`hStar ∈ Q`, the blind secret-key-hitting game `saltedDKGHitExp` equals the trapdoor-free DLog
target game `saltedDKGDLogExp` identically in `BF-ROM`. -/
public theorem bfrom_saltedDKGHit_eq_dlog [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {hStar : Party} (hhStarQ : hStar ∈ Q)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    bfromGame O (saltedDKGHitExp params I Q hStar g h corrupt extra) B =
      bfromGame O (saltedDKGDLogExp params I J Q hIJ hStar g h corrupt extra) B := by
  unfold bfromGame evalAgainstOracle
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  unfold saltedDKGHitExp saltedDKGDLogExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun sk => ?_))
  have hmap := Shamir.uniformOfFintype_map_interpCoeffs params hJ
    (sk - dkgRestSecret params I Q hStar corrupt extra)
  rw [← hmap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun σ_J => congrArg (PMF.bind _) (funext fun b₀ =>
    congrArg (PMF.bind _) (funext fun r_b => ?_)))
  have hpred : (fun q : SaltedDKGDomain Salt F Info => match q with
        | ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) =
      (fun q : SaltedDKGDomain Salt F Info => match q with
        | ⟨a', x, _⟩ => decide (a' = a ∧ x • g = sk • g)) :=
    funext fun ⟨_, _, _⟩ => decide_eq_decide.mpr (and_congr_right fun _ => (smul_left_inj hg).symm)
  have hview : dkgViewSim params I J Q hIJ hStar g h a corrupt extra (sk • g) σ_J b₀ r_b =
      dkgViewOf params I Q g h a (dkgAllCoins params I hStar corrupt extra
        ⟨sk - dkgRestSecret params I Q hStar corrupt extra,
          Shamir.interpCoeffs params J hJ.le
            (sk - dkgRestSecret params I Q hStar corrupt extra) σ_J,
          b₀, r_b⟩) := by
    have heq := dkgViewSim_eq_dkgViewOf params I J Q hIJ hJ.ge hhStarQ g h a corrupt extra sk
      (Shamir.interpCoeffs params J hJ.le (sk - dkgRestSecret params I Q hStar corrupt extra) σ_J)
      b₀ r_b
    dsimp only at heq
    have hσ : (fun l : J => Shamir.share params
        (Shamir.interpCoeffs params J hJ.le (sk - dkgRestSecret params I Q hStar corrupt extra) σ_J)
        (sk - dkgRestSecret params I Q hStar corrupt extra) l.val) = σ_J :=
      funext (Shamir.share_interpCoeffs params J hJ.le _ σ_J)
    rwa [hσ] at heq
  rw [hpred, hview]

/-- **Concrete `(P, T)`-`BF-ROM` Salted DKG Derived-Key Secrecy Bound (DLog form).** When `g ≠ 0`,
`I ⊆ J` (`J.card = params.threshold`), and `hStar ∈ Q`, the distinguishing advantage is at most
`P / (|Salt| * |F|) + Pr[saltedDKGDLogExp]`. -/
public theorem bfrom_saltedDKG_le [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {hStar : Party} (hhStarQ : hStar ∈ Q)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) +
        (Game.succProbability
          (bfromGame O (saltedDKGDLogExp params I J Q hIJ hStar g h corrupt extra) B) : ℝ) := by
  rw [← bfrom_saltedDKGHit_eq_dlog O params I J Q hIJ hJ hhStarQ hg h corrupt extra B]
  exact bfrom_saltedDKG_le_hit O params I Q hStar g h corrupt extra B

/-- Weakened `P / |Salt| + Pr[DLog]` form of `bfrom_saltedDKG_le` (independent of `|F|`). -/
public theorem bfrom_saltedDKG_le_salt [DecidableEq G] {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {hStar : Party} (hhStarQ : hStar ∈ Q)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability
          (bfromGame O (saltedDKGDLogExp params I J Q hIJ hStar g h corrupt extra) B) : ℝ) := by
  refine (bfrom_saltedDKG_le O params I J Q hIJ hJ hhStarQ hg h corrupt extra B).trans ?_
  have hF1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hS0 : (0 : ℝ) ≤ (Fintype.card Salt : ℝ) := by positivity
  have hdiv : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Fintype.card_pos (α := Salt))
      (le_mul_of_one_le_right hS0 hF1)
  linarith

/-! ### Unconditional `T = 0` `(P, 0)`-`BF-ROM` Secrecy Bounds -/

/-- For any zero-RO-query adversary (`T = 0`), `saltedDKGHitExp` succeeds with exact probability
`0` against every `P`-bit-fixing oracle `O`. -/
public theorem succProbability_saltedDKGHitExp_zero {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability
      (bfromGame O (saltedDKGHitExp params I Q hStar g h corrupt extra) B) : ℝ) = 0 := by
  rw [Game.coe_succProbability, bfromGame]
  unfold saltedDKGHitExp
  rw [eval_exp_eq_avg_swapped O params _]
  have hzero (a : Salt) (sk : F) (view : DKGView F Party G Salt params I)
      (H : SaltedDKGDomain Salt F Info → Out) :
      Pr[(saltedDKGLogBody params I view (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run
          fun x => pure (H x)] = 0 := by
    let next : SaltedDKGQuery Info State → List (SaltedDKGDomain Salt F Info × Out) →
        ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool
      | .guess _, l => pure (l.any fun (⟨a', sk', _⟩, _) => decide (a' = a ∧ sk' = sk))
      | .derive _ st', l => ProbOracleComp.sample ($ᵗ Out) >>= fun u =>
          (simulateState logHandler (B ⟨view, some (st', u)⟩)).run l >>= fun (_, l₂) =>
            pure (l₂.any fun (⟨a', sk', _⟩, _) => decide (a' = a ∧ sk' = sk))
    have heq : saltedDKGLogBody params I view (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B =
        ((simulateState logHandler (B ⟨view, none⟩)).run [] >>= fun (v, l) => next v l) := by
      unfold saltedDKGLogBody
      exact congrArg (_ >>= ·) (funext fun (v, l) => by cases v <;> rfl)
    rw [heq]
    refine prob_simulateState_log_nil_of_zero (hB ⟨view, none⟩) H next ?_
    rintro (⟨_, st'⟩ | ⟨_⟩)
    · simp only [next, run_bind, run_sample, ProbComp.probability_bind]
      refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
      rw [← run_bind]
      exact prob_simulateState_log_nil_of_zero (hB ⟨view, some (st', u)⟩) H
        (fun _ l => pure (l.any fun (⟨a', sk', _⟩, _) => decide (a' = a ∧ sk' = sk))) fun _ => by
          simp [run_pure]
    · simp [next, run_pure]
  simp_rw [hzero]
  simp

/-- **Unconditional `T = 0` `(P, 0)`-`BF-ROM` Derived-Key Secrecy Bound (tight form).** Any
zero-RO-query adversary achieves distinguishing advantage at most `P / (|Salt| * |F|)` against any
`P`-bit-fixing oracle `O`, with no hardness assumption and no `g ≠ 0` hypothesis. -/
public theorem bfrom_saltedDKG_zero_le {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) := by
  have hb := bfrom_saltedDKG_le_hit O params I Q hStar g h corrupt extra B
  rwa [succProbability_saltedDKGHitExp_zero O params I Q hStar g h corrupt extra hB, add_zero] at hb

/-- **Unconditional `T = 0` `(P, 0)`-`BF-ROM` Derived-Key Secrecy Bound (`P / |Salt|` form).**
Any zero-RO-query adversary achieves distinguishing advantage at most `P / |Salt|` against any
`P`-bit-fixing oracle `O`, with no hardness assumption and no size assumption on `F`, `G`, `Info`,
or `Out`. -/
public theorem bfrom_saltedDKG_zero_le_salt {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  refine (bfrom_saltedDKG_zero_le O params I Q hStar g h corrupt extra hB).trans ?_
  have hF1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hS0 : (0 : ℝ) ≤ (Fintype.card Salt : ℝ) := by positivity
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast Fintype.card_pos (α := Salt)) (le_mul_of_one_le_right hS0 hF1)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedDKG
