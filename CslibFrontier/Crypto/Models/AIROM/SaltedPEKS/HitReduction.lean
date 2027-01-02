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
import Mathlib.Tactic.Linarith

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
open Cslib.Crypto.AIROM.SaltedPEKS.Internal
open scoped Probability

section MainHitBounds

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

private theorem bfrom_hitExp_eq {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    bfromGame O (saltedPEKSHitExp pair g forbid sel q) B =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun (a, sk, r) =>
        peksHitAt O pair g forbid sel q B a (sk : F) (r : F) := by
  rw [bfromGame, saltedPEKSHitExp, bfrom_sample3_eq]
  refine congrArg (PMF.bind _) (funext fun (a, sk, r) => congrArg (PMF.bind _) (funext fun H => ?_))
  rw [run_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ((_, chal), log) => ?_)
  cases chal with
  | none => simp [run_pure, ProbComp.eval_pure]
  | some req => simp [run_query, ProbComp.eval_pure, peksH1]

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
  have hbd := Game.advantage_bind_le_add_two μ
    (fun (a, sk, r) => peksRealAt O pair g forbid sel q B a (sk : F) (r : F))
    (fun (a, sk, r) => peksIdealAt O g forbid q B a (sk : F) (r : F))
    (fun (a, _, _) => PMF.pure (decide (a ∈ bad)))
    (fun (a, sk, r) => peksHitAt O pair g forbid sel q B a (sk : F) (r : F))
    (fun _ => PMF.pure false) fun (a, sk, r) => by
      by_cases ht : a ∈ bad
      · simpa only [ht, decide_true, Game.succProbability, PMF.pure_apply_self,
          ENNReal.toNNReal_one] using (Game.advantage_le_one _ _).trans le_self_add
      · simp only [ht, decide_false, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, ENNReal.toNNReal_zero, zero_add, add_zero]
        exact NNReal.coe_le_coe.mp (bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid
          sel B a (sk : F) (r : F) ht)
  have hbdR : (Game.advantage _ _ : ℝ) ≤ _ := NNReal.coe_le_coe.mpr hbd
  simp only [PMF.bind_const, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, add_zero, NNReal.coe_add, Game.coe_succProbability] at hbdR
  rw [bfrom_realSelExp_eq_bind, bfrom_idealForbidExp_eq_bind, bfrom_hitExp_eq,
    Game.coe_succProbability]
  exact hbdR.trans (add_le_add (fixed_salts_mass_le O) le_rfl)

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
  have hbd := Game.advantage_bind_le_add_two μ
    (fun (a, sk, r) => peksRealAt O pair g forbid Prod.fst q B a (sk : F) (r : F))
    (fun (a, sk, r) => peksRealAt O pair g forbid Prod.snd q B a (sk : F) (r : F))
    (fun (a, _, _) => PMF.pure (decide (a ∈ bad)))
    (fun (a, sk, r) => peksHitAt O pair g forbid Prod.fst q B a (sk : F) (r : F))
    (fun (a, sk, r) => peksHitAt O pair g forbid Prod.snd q B a (sk : F) (r : F))
    fun (a, sk, r) => by
      by_cases ht : a ∈ bad
      · simpa only [ht, decide_true, Game.succProbability, PMF.pure_apply_self,
          ENNReal.toNNReal_one] using (Game.advantage_le_one _ _).trans le_self_add
      · simp only [ht, decide_false, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, ENNReal.toNNReal_zero, zero_add]
        have htri := advantage_lr_realAt_le (q := q) O pair g forbid Prod.fst Prod.snd B a
          (sk : F) (r : F)
        have hL := bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.fst B a
          (sk : F) (r : F) ht
        have hR := bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.snd B a
          (sk : F) (r : F) ht
        exact NNReal.coe_le_coe.mp (by
          rw [NNReal.coe_add]
          exact htri.trans (add_le_add hL hR))
  have hbdR : (Game.advantage _ _ : ℝ) ≤ _ := NNReal.coe_le_coe.mpr hbd
  rw [NNReal.coe_add, NNReal.coe_add, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability] at hbdR
  rw [show bfromGame O (saltedPEKSLRExp pair g false q) B = _ from
        bfrom_realSelExp_eq_bind O pair g forbid Prod.fst B,
    show bfromGame O (saltedPEKSLRExp pair g true q) B = _ from
        bfrom_realSelExp_eq_bind O pair g forbid Prod.snd B,
    bfrom_hitExp_eq, bfrom_hitExp_eq, Game.coe_succProbability, Game.coe_succProbability]
  dsimp only [μ] at hbdR ⊢
  have hmass := fixed_salts_mass_le (F := F) O
  linarith

end MainHitBounds

end Cslib.Crypto.AIROM.SaltedPEKS
