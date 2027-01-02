/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.H2Slice
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Pairing-Hitting Reduction for Salted PEKS

Combines the clean-salt `H2`-slice coupling (`CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.H2Slice`)
with salt averaging to reduce adaptive `q`-trapdoor-query `IND$-CKA` and left-vs-right `IND-CKA` of
salted BDOP04 PEKS in the `(P, T)`-`BF-ROM` to `saltedPEKSHitExp`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealSel_le_hit`: general `(forbid, sel)` bound
  `P / |Salt| + Pr[Hit]`.
* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealIdeal_le_hit`: `IND$-CKA` bound
  `P / |Salt| + Pr[Hit]`.
* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSLR_le_hit`: left-vs-right `IND-CKA` bound
  `P / |Salt| + Pr[Hit(left)] + Pr[Hit(right)]` charging `P / |Salt|` once.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

section MainHitBounds

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

omit [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ]
  [DecidableEq Gₜ] [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag] in
private theorem fixed_salts_mass_le {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P) :
    let bad := O.fixed.image Prod.fst
    (((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun t =>
        PMF.pure (decide (t.1 ∈ bad))) true).toReal ≤ (P : ℝ) / (Fintype.card Salt : ℝ) := by
  intro bad
  let k : Salt → PMF Bool := fun a => PMF.pure (decide (a ∈ bad))
  have h1 : ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun t => k t.1) true =
      ((PMF.uniformOfFintype Salt).bind k) true := by
    have hm : (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind (fun t => k t.1) =
        ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).map Prod.fst).bind k :=
      (PMF.bind_map (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)) Prod.fst k).symm
    rw [hm, Probability.PMF.uniformOfFintype_prod_map_fst]
  rw [show (((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun t =>
      PMF.pure (decide (t.1 ∈ bad))) true) = ((PMF.uniformOfFintype Salt).bind k) true from h1,
    Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  have hsum : ∑ a : Salt, (k a true).toReal = (bad.card : ℝ) := by
    have hpt (a : Salt) : (k a true).toReal = if a ∈ bad then 1 else 0 := by
      by_cases ha : a ∈ bad <;> simp [k, ha]
    simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_image_le.trans O.card_le)
    (by positivity)

omit [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem bfrom_sample3_eq {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (loop : Salt → Fˣ → Fˣ →
      ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
      let r ← ProbOracleComp.sample ($ᵗ Fˣ)
      loop a sk r) =
    (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun t =>
      O.toPMF.bind fun H => ProbComp.eval ((loop t.1 t.2.1 t.2.2).run fun d => pure (H d)) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hprod (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) :
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Fˣ).bind fun r =>
          ProbComp.eval ((loop a sk r).run fun d => pure (H d))) =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun t =>
        ProbComp.eval ((loop t.1 t.2.1 t.2.2).run fun d => pure (H d)) := by
    refine (congrArg _ (funext fun a => Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (Fˣ × Fˣ))
      fun p => ProbComp.eval ((loop a p.1 p.2).run fun d => pure (H d)))).trans ?_
    exact Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (Salt × Fˣ × Fˣ))
      fun t => ProbComp.eval ((loop t.1 t.2.1 t.2.2).run fun d => pure (H d))
  exact (congrArg (O.toPMF.bind ·) (funext hprod)).trans (PMF.bind_comm ..)

private noncomputable def peksRealAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (t : Salt × Fˣ × Fˣ) : Game :=
  O.toPMF.bind fun H => ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid
    (peksRealChalTag pair g sel t.1 (t.2.1 : F) (t.2.2 : F)) t.1 (t.2.1 : F) (t.2.2 : F)
    B q [] none).run fun d => pure (H d))

private noncomputable def peksIdealAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (g : G₁) (forbid : Req → W → Bool) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (t : Salt × Fˣ × Fˣ) : Game :=
  O.toPMF.bind fun H => ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid
    (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag) (Req := Req))
    t.1 (t.2.1 : F) (t.2.2 : F) B q [] none).run fun d => pure (H d))

private noncomputable def peksHitAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (t : Salt × Fˣ × Fˣ) : Game :=
  O.toPMF.bind fun H =>
    ProbComp.eval (((simulateState logHandler (saltedPEKSTrackLoop g forbid
      (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag) (Req := Req))
      t.1 (t.2.1 : F) (t.2.2 : F) B q [] none)).run []).run fun d => pure (H d)) >>=
      fun z => match z.1.2 with
        | none => PMF.pure false
        | some req => PMF.pure (z.2.any fun p =>
            decide (p.1 = (t.1, Sum.inr ((t.2.2 : F) •
              pair (peksH1 H t.1 (sel req)) ((t.2.1 : F) • g)))))

private theorem bfrom_hitExp_eq {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    bfromGame O (saltedPEKSHitExp pair g forbid sel q) B =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind (peksHitAt O pair g forbid sel q B) := by
  rw [bfromGame, saltedPEKSHitExp, bfrom_sample3_eq]
  refine congrArg (PMF.bind _) (funext fun t => congrArg (PMF.bind _) (funext fun H => ?_))
  rw [run_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, log⟩ => ?_)
  cases chal with
  | none => simp [run_pure, ProbComp.eval_pure]
  | some req => simp [run_query, ProbComp.eval_pure, peksH1]

private theorem bind_adv_le_bad_add {α : Type} (μ : PMF α) (g₁ g₂ b h : α → Game)
    (hpt : ∀ x, (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞) ≤ b x true + h x true) :
    (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ) ≤
      ((μ.bind b) true).toReal + ((μ.bind h) true).toReal := by
  have hmix : (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ≥0∞) ≤
      (μ.bind b) true + (μ.bind h) true := by
    refine (Game.coe_advantage_bind_le_tsum μ g₁ g₂).trans ?_
    have hstep : ∀ x, μ x * (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞) ≤
        μ x * b x true + μ x * h x true := fun x => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt x) zero_le
    calc ∑' x, μ x * (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞)
        ≤ ∑' x, (μ x * b x true + μ x * h x true) := tsum_le_tsum hstep
      _ = _ := by
          rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
            PMF.bind_apply, PMF.bind_apply]
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hmix
  rwa [ENNReal.coe_toReal, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hr

/-- **BF-ROM Salted PEKS Real-vs-Ideal Pairing-Hitting Bound (general `(forbid, sel)`).**
Holds unconditionally at all boundaries `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedPEKSRealSel_le_hit {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    (Game.advantage
      (bfromGame O (saltedPEKSRealSelExp pair g forbid sel q) B)
      (bfromGame O (saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g forbid q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (bfromGame O (saltedPEKSHitExp pair g forbid sel q) B) : ℝ) := by
  let bad := O.fixed.image Prod.fst
  let μ := PMF.uniformOfFintype (Salt × Fˣ × Fˣ)
  have hbd := bind_adv_le_bad_add μ (peksRealAt O pair g forbid sel q B)
    (peksIdealAt O g forbid q B) (fun t => PMF.pure (decide (t.1 ∈ bad)))
    (peksHitAt O pair g forbid sel q B) fun t => by
      by_cases ht : t.1 ∈ bad
      · simpa only [ht, decide_true, PMF.pure_apply_self] using
          (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
      · simp only [ht, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
        refine (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _)).mp ?_
        rw [ENNReal.coe_toReal, ← Game.coe_succProbability]
        exact bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid sel B t.1
          (t.2.1 : F) (t.2.2 : F) ht
  have hR_eq : bfromGame O (saltedPEKSRealSelExp pair g forbid sel q) B =
      μ.bind (peksRealAt O pair g forbid sel q B) := by
    rw [bfromGame, saltedPEKSRealSelExp, bfrom_sample3_eq]
    rfl
  have hI_eq : bfromGame O (saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g forbid q) B =
      μ.bind (peksIdealAt O g forbid q B) := by
    rw [bfromGame, saltedPEKSIdealForbidExp, bfrom_sample3_eq]
    rfl
  rw [hR_eq, hI_eq, bfrom_hitExp_eq, Game.coe_succProbability]
  exact hbd.trans (add_le_add (fixed_salts_mass_le O) le_rfl)

/-- **BF-ROM Salted PEKS `IND$-CKA` Pairing-Hitting Bound.** -/
public theorem bfrom_saltedPEKSRealIdeal_le_hit {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag W State) :
    (Game.advantage
      (bfromGame O (saltedPEKSRealExp pair g q) B)
      (bfromGame O (saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (bfromGame O
          (saltedPEKSHitExp pair g (fun wStar w => decide (w = wStar)) id q) B) : ℝ) :=
  bfrom_saltedPEKSRealSel_le_hit O pair g (fun wStar w => decide (w = wStar)) id B

private theorem bind_adv_le_bad_add_two {α : Type} (μ : PMF α) (g₁ g₂ b h₁ h₂ : α → Game)
    (hpt : ∀ x, (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞) ≤ b x true + (h₁ x true + h₂ x true)) :
    (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ) ≤
      ((μ.bind b) true).toReal + (((μ.bind h₁) true).toReal + ((μ.bind h₂) true).toReal) := by
  have hmix : (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ≥0∞) ≤
      (μ.bind b) true + ((μ.bind h₁) true + (μ.bind h₂) true) := by
    refine (Game.coe_advantage_bind_le_tsum μ g₁ g₂).trans ?_
    have hstep : ∀ x, μ x * (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞) ≤
        μ x * b x true + (μ x * h₁ x true + μ x * h₂ x true) := fun x => by
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt x) zero_le
    refine (tsum_le_tsum hstep).trans_eq ?_
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      PMF.bind_apply, PMF.bind_apply, PMF.bind_apply]
  have hne := ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top (μ.bind h₁) true,
    PMF.apply_ne_top (μ.bind h₂) true⟩
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top (μ.bind b) true, hne⟩)
    hmix
  rwa [ENNReal.coe_toReal, ENNReal.toReal_add (PMF.apply_ne_top (μ.bind b) true) hne,
    ENNReal.toReal_add (PMF.apply_ne_top (μ.bind h₁) true) (PMF.apply_ne_top (μ.bind h₂) true)]
    at hr

/-- **BF-ROM Salted PEKS Left-vs-Right `IND-CKA` Pairing-Hitting Bound.** Splits fixed salts
before the triangle inequality so `P / |Salt|` is charged once rather than twice. -/
public theorem bfrom_saltedPEKSLR_le_hit {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag (W × W) State) :
    let forbid : (W × W) → W → Bool := fun p w => decide (w = p.1 ∨ w = p.2)
    (Game.advantage
      (bfromGame O (saltedPEKSLRExp pair g false q) B)
      (bfromGame O (saltedPEKSLRExp pair g true q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (bfromGame O (saltedPEKSHitExp pair g forbid Prod.fst q) B) : ℝ) +
        (Game.succProbability (bfromGame O (saltedPEKSHitExp pair g forbid Prod.snd q) B) : ℝ) := by
  intro forbid
  let bad := O.fixed.image Prod.fst
  let μ := PMF.uniformOfFintype (Salt × Fˣ × Fˣ)
  have hbd := bind_adv_le_bad_add_two μ (peksRealAt O pair g forbid Prod.fst q B)
    (peksRealAt O pair g forbid Prod.snd q B) (fun t => PMF.pure (decide (t.1 ∈ bad)))
    (peksHitAt O pair g forbid Prod.fst q B) (peksHitAt O pair g forbid Prod.snd q B) fun t => by
      by_cases ht : t.1 ∈ bad
      · simpa only [ht, decide_true, PMF.pure_apply_self] using
          (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
      · simp only [ht, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
        have htri : (Game.advantage (peksRealAt O pair g forbid Prod.fst q B t)
              (peksRealAt O pair g forbid Prod.snd q B t) : ℝ) ≤
            (Game.advantage (peksRealAt O pair g forbid Prod.fst q B t)
              (peksIdealAt O g forbid q B t) : ℝ) +
            (Game.advantage (peksRealAt O pair g forbid Prod.snd q B t)
              (peksIdealAt O g forbid q B t) : ℝ) := by
          have h := Game.advantage_triangle (peksRealAt O pair g forbid Prod.fst q B t)
            (peksIdealAt O g forbid q B t) (peksRealAt O pair g forbid Prod.snd q B t)
          rw [Game.advantage_comm (peksIdealAt O g forbid q B t)] at h
          exact_mod_cast h
        have hL := bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.fst B t.1
          (t.2.1 : F) (t.2.2 : F) ht
        have hR := bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.snd B t.1
          (t.2.1 : F) (t.2.2 : F) ht
        refine (ENNReal.toReal_le_toReal ENNReal.coe_ne_top
          (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)).mp ?_
        rw [ENNReal.coe_toReal, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ← Game.coe_succProbability, ← Game.coe_succProbability]
        exact htri.trans (add_le_add hL hR)
  have hL_eq : bfromGame O (saltedPEKSLRExp pair g false q) B =
      μ.bind (peksRealAt O pair g forbid Prod.fst q B) := by
    rw [bfromGame, saltedPEKSLRExp, saltedPEKSRealSelExp, bfrom_sample3_eq]
    rfl
  have hR_eq : bfromGame O (saltedPEKSLRExp pair g true q) B =
      μ.bind (peksRealAt O pair g forbid Prod.snd q B) := by
    rw [bfromGame, saltedPEKSLRExp, saltedPEKSRealSelExp, bfrom_sample3_eq]
    rfl
  rw [hL_eq, hR_eq, bfrom_hitExp_eq, bfrom_hitExp_eq, Game.coe_succProbability,
    Game.coe_succProbability]
  dsimp only [μ] at hbd ⊢
  have hmass := fixed_salts_mass_le (F := F) O
  linarith

end MainHitBounds

end Cslib.Crypto.AIROM.SaltedPEKS
