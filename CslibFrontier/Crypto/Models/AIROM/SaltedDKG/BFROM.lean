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
DKG over `(Salt x F x Info -> Out)` random oracles against any static corrupt coalition
`I subseteq J` (`J.card = params.threshold`, `< t` corrupt parties) and any qualified dealer set `Q`
containing an honest dealer `hStar in Q`.

1. **Key-hit slice coupling (`bfrom_saltedDKG_le_hit`):** reusing the two-sided latch sandwich in
   `SaltedDKG.SliceSandwich` (no factor-of-2 loss), averaging over the unfixed `(a, sk, .)` slice
   yields `Game.advantage real ideal <= P / (|Salt| * |F|) + Pr[saltedDKGHitExp]`.
2. **Exact zero-loss DLog equivalence (`bfrom_saltedDKGHit_eq_dlog`):** when `g != 0`,
   `I subseteq J`, `J.card = params.threshold`, and `hStar in Q`,
   `Shamir.uniformOfFintype_map_interpCoeffs` and `dkgViewSim_eq_dkgViewOf` identify
   `saltedDKGHitExp` identically with the trapdoor-free DLog target experiment `saltedDKGDLogExp`.
3. **Unconditional `T = 0` bounds (`bfrom_saltedDKG_zero_le`, `bfrom_saltedDKG_zero_le_salt`):**
   for zero-RO-query adversaries, `Pr[saltedDKGHitExp] = 0`, giving
   `<= P / (|Salt| * |F|) <= P / |Salt|` with no hardness assumption.

## Main results

* `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKG_le_hit`: concrete `(P, T)`-`BF-ROM` bound in terms
  of the blind secret-key-hitting experiment.
* `Cslib.Crypto.AIROM.SaltedDKG.bfrom_saltedDKGHit_eq_dlog`: exact equality between the blind
  hitting game and the trapdoor-free DLog target game when `g != 0`.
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
open Cslib.Crypto.Protocols.Threshold.DKG (DealerCoins)
open Cslib.Crypto.AIROM.SaltedDKG.Internal
open scoped Probability

section MainBFROM

variable {F Party G Salt Info Out State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Info] [DecidableEq Info]
  [Fintype Out] [Nonempty Out]

omit [DecidableEq Party] in
private theorem eval_exp_eq_avg {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party)
    (body : Salt → F → Shamir.Randomness params → F → Shamir.Randomness params →
      ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool) :
    Pr[evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let a₀ ← ProbOracleComp.sample ($ᵗ F)
        let r_a ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
        let b₀ ← ProbOracleComp.sample ($ᵗ F)
        let r_b ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
        body a a₀ r_a b₀ r_b)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ a₀ : F,
        (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_a,
          (Fintype.card F : ℝ)⁻¹ * ∑ b₀ : F,
            (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ∑ r_b,
              ∑ H, (O.toPMF H).toReal * Pr[(body a a₀ r_a b₀ r_b).run fun x => pure (H x)] := by
  rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))))

omit [DecidableEq Party] [Nonempty Salt] [AddCommGroup G] [Module F G] in
private theorem bfrom_saltedDKG_term_le {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I : Finset Party) (a : Salt) (sk : F)
    (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I)
    (bad : Prop) [Decidable bad]
    (hfree : ¬ bad → ∀ x : Info, (a, sk, x) ∉ O.fixed) :
    |∑ H, (O.toPMF H).toReal *
        (Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (H x)] -
         Pr[(saltedDKGIdealBody params I view B).run fun x => pure (H x)])| ≤
      (if bad then (1 : ℝ) else 0) +
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedDKGLogBody params I view
              (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run fun x => pure (H x)] := by
  by_cases hbad : bad
  · rw [ite_eq_left hbad]
    have h1 : |∑ H, (O.toPMF H).toReal *
        (Pr[(saltedDKGRealBody params I a sk view B).run fun x => pure (H x)] -
         Pr[(saltedDKGIdealBody params I view B).run fun x => pure (H x)])| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_congr rfl fun _ _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]).trans_le ?_
      refine (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal * 1) fun H _ =>
        mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
          ⟨by linarith [Probability.PMF.toReal_apply_le_one (ProbComp.eval
                ((saltedDKGRealBody params I a sk view B).run fun x => pure (H x))) true,
              ENNReal.toReal_nonneg (a := ProbComp.eval
                ((saltedDKGIdealBody params I view B).run fun x => pure (H x)) true)],
           by linarith [Probability.PMF.toReal_apply_le_one (ProbComp.eval
                ((saltedDKGIdealBody params I view B).run fun x => pure (H x))) true,
              ENNReal.toReal_nonneg (a := ProbComp.eval
                ((saltedDKGRealBody params I a sk view B).run fun x => pure (H x)) true)]⟩)
          ENNReal.toReal_nonneg).trans_eq (by simp [Probability.PMF.sum_toReal])
    linarith [Finset.sum_nonneg (s := Finset.univ) fun H _ =>
      mul_nonneg (ENNReal.toReal_nonneg (a := O.toPMF H))
        (ENNReal.toReal_nonneg (a := ProbComp.eval
          ((saltedDKGLogBody params I view
            (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B).run fun x => pure (H x)) true))]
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
    simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
      mul_sub, Finset.sum_sub_distrib] at hhit ⊢
    exact mul_le_mul_of_nonneg_left hhit ENNReal.toReal_nonneg

/-- **BF-ROM Salted DKG Derived-Key Secrecy Bound (hitting form).** Against any `P`-bit-fixing
oracle `O` on `Salt x F x Info -> Out` and any qualified set `Q` containing honest dealer
`hStar in Q`, the distinguishing advantage between real derived key `H (a, sk, info)` and uniform
`u <- $^t Out` is at most `P / (|Salt| * |F|) + Pr[saltedDKGHitExp]` (no factor-of-2 loss). Valid at
all boundaries `P = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedDKG_le_hit {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) +
        (Game.succProbability
          (bfromGame O (saltedDKGHitExp params I Q hStar g h corrupt extra) B) : ℝ) := by
  let rest := dkgRestSecret params I Q hStar corrupt extra
  let bad (a : Salt) : Finset F :=
    (O.fixed.filter fun x => x.1 = a).image fun ⟨_, sk, _⟩ => sk - rest
  have hbad_sum : ∑ a : Salt, (bad a).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hR : (Fintype.card (Shamir.Randomness params) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Shamir.Randomness params)
  have hbad_r : ∑ a : Salt, ((bad a).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hbad_sum
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, bfromGame, bfromGame, bfromGame]
  unfold saltedDKGRealExp saltedDKGIdealExp saltedDKGHitExp
  rw [eval_exp_eq_avg O params _, eval_exp_eq_avg O params _, eval_exp_eq_avg O params _]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₀ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r_a _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₀ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r_b _ => by
            simp_rw [← Finset.mul_sum, abs_mul, abs_inv, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (bfrom_saltedDKG_term_le O params I a _ _ B (a₀ ∈ bad a) fun hnot x hx => by
                  have hsk := dkgJointSecret_allCoins params I Q hhStarQ corrupt extra
                    ⟨a₀, r_a, b₀, r_b⟩
                  rw [hsk] at hx
                  exact hnot (Finset.mem_image.mpr ⟨(a, a₀ + rest, x),
                    Finset.mem_filter.mpr ⟨hx, rfl⟩, by simp⟩))
                (by positivity)) (by positivity)) (by positivity)) (by positivity))
              (by positivity))))))).trans ?_
  have hconst (c : ℝ) : ∑ _ : Shamir.Randomness params, ∑ _ : F, ∑ _ : Shamir.Randomness params,
      (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card F : ℝ)⁻¹ *
        ((Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * ((Fintype.card F : ℝ)⁻¹ *
          ((Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ * c)))) =
      (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card F : ℝ)⁻¹ * c) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hR, hF.ne']
  simp_rw [mul_add, Finset.sum_add_distrib, hconst, ← Finset.mul_sum]
  refine add_le_add ?_ le_rfl
  simp_rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (show (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card F : ℝ)⁻¹ * ∑ a, ((bad a).card : ℝ)) =
      (∑ a, ((bad a).card : ℝ)) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) by
    field_simp [hSalt.ne', hF.ne']).trans_le (by gcongr)

/-- **Exact Zero-Loss DLog Equivalence.** When `g != 0`, `I subseteq J`
(`J.card = params.threshold`), and `hStar in Q`, the blind secret-key-hitting game `saltedDKGHitExp`
equals the trapdoor-free DLog target game `saltedDKGDLogExp` identically in `BF-ROM`. -/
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
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  let rest := dkgRestSecret params I Q hStar corrupt extra
  have hshift := Probability.PMF.uniformOfFintype_map_equiv (Equiv.subRight rest)
  conv_lhs =>
    arg 1
    rw [← hshift]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sk => ?_)
  dsimp only [Function.comp_def, Equiv.subRight_apply]
  have hmap := Shamir.uniformOfFintype_map_interpCoeffs params hJ (sk - rest)
  rw [← hmap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun σ_J => congrArg (PMF.bind _) (funext fun b₀ =>
    congrArg (PMF.bind _) (funext fun r_b => ?_)))
  have hsec : (∑ j ∈ Q, (dkgAllCoins params I hStar corrupt extra
      ⟨sk - rest, Shamir.interpCoeffs params J hJ.le (sk - rest) σ_J, b₀, r_b⟩ j).secret) = sk := by
    rw [dkgJointSecret_allCoins params I Q hhStarQ]
    simp [rest]
  have hpred : (fun q : SaltedDKGDomain Salt F Info => match q with
        | ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) =
      (fun q : SaltedDKGDomain Salt F Info => match q with
        | ⟨a', x, _⟩ => decide (a' = a ∧ x • g = sk • g)) :=
    funext fun ⟨_, _, _⟩ => decide_eq_decide.mpr (and_congr_right fun _ => (smul_left_inj hg).symm)
  have hview : dkgViewSim params I J Q hIJ hStar g h a corrupt extra (sk • g) σ_J b₀ r_b =
      dkgViewOf params I Q g h a (dkgAllCoins params I hStar corrupt extra
        ⟨sk - rest, Shamir.interpCoeffs params J hJ.le (sk - rest) σ_J, b₀, r_b⟩) := by
    have heq := dkgViewSim_eq_dkgViewOf params I J Q hIJ hJ.ge hhStarQ g h a corrupt extra sk
      (Shamir.interpCoeffs params J hJ.le (sk - rest) σ_J) b₀ r_b
    dsimp only at heq
    have hσ : (fun l : J => Shamir.share params
        (Shamir.interpCoeffs params J hJ.le (sk - rest) σ_J) (sk - rest) l.val) = σ_J :=
      funext (Shamir.share_interpCoeffs params J hJ.le _ σ_J)
    rwa [hσ] at heq
  simp only [Equiv.subRight_apply]
  rw [hsec, hpred, hview]

/-- **Concrete `(P, T)`-`BF-ROM` Salted DKG Derived-Key Secrecy Bound (DLog form).** When
`g != 0`, `I subseteq J` (`J.card = params.threshold`), and `hStar in Q`, the distinguishing
advantage is at most `P / (|Salt| * |F|) + Pr[saltedDKGDLogExp]`. -/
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
  exact bfrom_saltedDKG_le_hit O params I Q hhStarQ g h corrupt extra B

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
  rw [eval_exp_eq_avg O params _]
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
    refine prob_simulateState_log_nil_of_zero (hB ⟨view, none⟩) (fun x => pure (H x)) next ?_
    rintro (⟨_, st'⟩ | ⟨_⟩)
    · simp only [next, run_bind, run_sample, ProbComp.probability_bind]
      refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
      rw [← run_bind]
      exact prob_simulateState_log_nil_of_zero (hB ⟨view, some (st', u)⟩) (fun x => pure (H x))
        (fun _ l => pure (l.any fun (⟨a', sk', _⟩, _) => decide (a' = a ∧ sk' = sk))) fun _ => by
          simp [run_pure]
    · simp [next, run_pure]
  simp_rw [hzero]
  simp

/-- **Unconditional `T = 0` `(P, 0)`-`BF-ROM` Derived-Key Secrecy Bound (tight form).** Any
zero-RO-query adversary against a qualified set `Q` with honest dealer `hStar in Q` achieves
distinguishing advantage at most `P / (|Salt| * |F|)` against any `P`-bit-fixing oracle `O`, with
no hardness assumption and no `g != 0` hypothesis. -/
public theorem bfrom_saltedDKG_zero_le {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) := by
  have hb := bfrom_saltedDKG_le_hit O params I Q hhStarQ g h corrupt extra B
  rwa [succProbability_saltedDKGHitExp_zero O params I Q hStar g h corrupt extra hB, add_zero] at hb

/-- **Unconditional `T = 0` `(P, 0)`-`BF-ROM` Derived-Key Secrecy Bound (`P / |Salt|` form).**
Any zero-RO-query adversary against a qualified set `Q` with honest dealer `hStar in Q` achieves
distinguishing advantage at most `P / |Salt|` against any `P`-bit-fixing oracle `O`, with no
hardness assumption and no size assumption on `F`, `G`, `Info`, or `Out`. -/
public theorem bfrom_saltedDKG_zero_le_salt {P : ℕ}
    (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedDKGRealExp params I Q hStar g h corrupt extra) B)
      (bfromGame O (saltedDKGIdealExp params I Q hStar g h corrupt extra) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  refine (bfrom_saltedDKG_zero_le O params I Q hhStarQ g h corrupt extra hB).trans ?_
  have hF1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hS0 : (0 : ℝ) ≤ (Fintype.card Salt : ℝ) := by positivity
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast Fintype.card_pos (α := Salt)) (le_mul_of_one_le_right hS0 hF1)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedDKG
