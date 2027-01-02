/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Internal.Slice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` Opacity Reduction for Salted Verifiably Encrypted Signatures

Proves the concrete `(P, T)`-`BF-ROM` opacity reduction
`Pr[bfromGame O (vesOpacityExp ...) B] <= P / |Salt| + Pr[vesOpacityBDHGame]` for key-only salted
BGLS verifiably encrypted signatures.

**Scope disclosure (intermediate reduction step, `#25914`):** `bfrom_vesOpacity_le` reduces to the
proof-built `@[expose]` target game `vesOpacityBDHGame` without an adversary efficiency class or
reduction efficiency certificate; standalone computational BDH security remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.bfrom_vesOpacity_le`: conditional `(P, T)`-`BF-ROM`
  opacity reduction to `vesOpacityBDHGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEncSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedVerifiableEncSig.Internal
open scoped NNReal Probability

private theorem vesVerifySig_iff_eq_smul {F G₀ G₁ Gₜ : Type}
    [Field F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (skS : F) (h σ : G₀) :
    vesVerifySig pair g₁ (skS • g₁) h σ ↔ σ = skS • h := by
  constructor
  · intro hv
    apply hpair
    dsimp only
    rw [hv, map_smul, ← LinearMap.map_smul₂]
  · intro hs
    subst hs
    rw [vesVerifySig, map_smul, LinearMap.map_smul, LinearMap.smul_apply]

section Opacity

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [Nonempty M] [DecidableEq M]

private noncomputable def opacityWin (g₀ : G₀) (g₁ : G₁)
    (B : VesOpacityOnline G₀ G₁ Salt M) (skS skA : Fˣ) (a : Salt) (m : M) (r : F)
    (y : G₀) (H : Salt × (G₁ × M) → G₀) : ℝ :=
  let pkS := (skS : F) • g₁
  let apk := ((skA : F) • g₀, (skA : F) • g₁)
  let v := vesSign g₀ (skS : F) apk.1 a y r
  Pr[(B (pkS, apk, a, m, v)).run (fun q => pure (H q)) >>= fun σ =>
    pure (decide (σ = (skS : F) • y))]

omit [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [DecidableEq Salt] [DecidableEq M] in
private theorem eval_vesOpacityExp_eq (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (B : VesOpacityOnline G₀ G₁ Salt M) (H : Salt × (G₁ × M) → G₀) :
    Pr[(vesOpacityExp pair g₀ g₁ B).run fun q => pure (H q)] =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
        (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skA : Fˣ,
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
            (Fintype.card M : ℝ)⁻¹ * ∑ m : M,
              (Fintype.card F : ℝ)⁻¹ * ∑ r : F,
                opacityWin g₀ g₁ B skS skA a m r (H (a, ((skS : F) • g₁, m))) H := by
  simp only [vesOpacityExp, opacityWin, run_bind, run_sample, run_query, run_pure, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    vesVerifySig_iff_eq_smul pair g₁ hpair]

omit [Fintype F] [DecidableEq F] [Nonempty Salt] [Nonempty M] in
private theorem opacity_term_le {P : ℕ} (g₀ : G₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (B : VesOpacityOnline G₀ G₁ Salt M)
    (skS skA : Fˣ) (a : Salt) (m : M) (r : F) :
    ∑ H : Salt × (G₁ × M) → G₀,
        (O.toPMF H).toReal * opacityWin g₀ g₁ B skS skA a m r (H (a, ((skS : F) • g₁, m))) H ≤
      (if a ∈ O.fixed.image Prod.fst then (1 : ℝ) else 0) +
        (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, ∑ H : Salt × (G₁ × M) → G₀,
          (O.toPMF H).toReal *
            opacityWin g₀ g₁ B skS skA a m r y (Function.update H (a, ((skS : F) • g₁, m)) y) := by
  by_cases ha : a ∈ O.fixed.image Prod.fst
  · simp only [ha, ↓reduceIte]
    have hle1 := sum_toReal_le_one O.toPMF
      (fun H => opacityWin g₀ g₁ B skS skA a m r (H (a, ((skS : F) • g₁, m))) H)
      fun _ => prob_le_one _
    have hnn : 0 ≤ (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, ∑ H : Salt × (G₁ × M) → G₀,
        (O.toPMF H).toReal *
          opacityWin g₀ g₁ B skS skA a m r y (Function.update H (a, ((skS : F) • g₁, m)) y) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    linarith
  · simp only [ha, ↓reduceIte, zero_add]
    have hfree : (a, ((skS : F) • g₁, m)) ∉ O.fixed := fun hmem =>
      ha (Finset.mem_image_of_mem Prod.fst hmem)
    have h1 := congrArg (fun μ : PMF (Salt × (G₁ × M) → G₀) =>
      ∑ H : Salt × (G₁ × M) → G₀,
        (μ H).toReal * opacityWin g₀ g₁ B skS skA a m r (H (a, ((skS : F) • g₁, m))) H)
      (O.toPMF_bind_update_uniform hfree)
    rw [Probability.PMF.sum_bind_mul] at h1
    simp_rw [Probability.PMF.sum_map_mul, Function.update_self,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] at h1
    rw [← h1, sum_toReal_mul_avg_comm O.toPMF G₀]

/-- Concrete `(P, T)`-`BF-ROM` opacity reduction for salted BGLS VES (intermediate `#25914` step):
bounds `Pr[bfromGame O (vesOpacityExp ...) B]` by `P / |Salt| + Pr[vesOpacityBDHGame]`. Valid for
all `P` and `T` including `T = 0` and `P = 0`. -/
public theorem bfrom_vesOpacity_le {P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P)
    (B : VesOpacityOnline G₀ G₁ Salt M) :
    Pr[bfromGame O (vesOpacityExp pair g₀ g₁) B] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (vesOpacityBDHGame (F := F) g₀ g₁ O B) : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  have hbad : (badSalts.card : ℝ) / (Fintype.card Salt : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le) hS.le
  rw [bfromGame_eq, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [eval_vesOpacityExp_eq pair g₀ g₁ hpair B, sum_toReal_mul_avg_comm O.toPMF]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skS _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skA _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
            opacity_term_le (F := F) g₀ g₁ O B skS skA a m r)
          (by positivity)) (by positivity)) (by positivity)) (by positivity))
    (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, mul_add]
  have hbad_eq : (Fintype.card Fˣ : ℝ)⁻¹ * ∑ _skS : Fˣ,
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ _skA : Fˣ,
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          (Fintype.card M : ℝ)⁻¹ * ∑ _m : M,
            (Fintype.card F : ℝ)⁻¹ * ∑ _r : F, (if a ∈ badSalts then (1 : ℝ) else 0) =
      (badSalts.card : ℝ) / (Fintype.card Salt : ℝ) := by
    simp_rw [avg_const_eq F, avg_const_eq M, avg_const_eq Fˣ]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← div_eq_inv_mul]
  have hbind_eq : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool),
      Pr[(PMF.uniformOfFintype α).bind f] = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, Pr[f x] :=
    fun f => by
      rw [Probability.PMF.bind_apply_toReal,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  have hbdh_eq : (Game.succProbability (vesOpacityBDHGame (F := F) g₀ g₁ O B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
        (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skA : Fˣ,
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
            (Fintype.card M : ℝ)⁻¹ * ∑ m : M,
              (Fintype.card F : ℝ)⁻¹ * ∑ r : F,
                (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, ∑ H : Salt × (G₁ × M) → G₀,
                  (O.toPMF H).toReal * opacityWin g₀ g₁ B skS skA a m r y
                    (Function.update H (a, ((skS : F) • g₁, m)) y) := by
    rw [Game.coe_succProbability, vesOpacityBDHGame]
    dsimp only [Bind.bind, Pure.pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    simp_rw [hbind_eq, Probability.PMF.bind_apply_toReal]
    simp only [opacityWin, ProbComp.eval_bind, ProbComp.eval_pure,
      Probability.PMF.bind_apply_toReal]
    rfl
  rw [hbad_eq, ← hbdh_eq]
  linarith

end Opacity

end Cslib.Crypto.AIROM.SaltedVerifiableEncSig
