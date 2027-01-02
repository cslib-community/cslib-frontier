/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Internal.Coupling
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Internal.Slice
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` Unforgeability Bounds for Salted Verifiably Encrypted Signatures

Proves the conditional `(P, T)`-`BF-ROM` unforgeability reduction
`Pr[bfromGame O (vesUnforgeExp ...) B] <= P / |Salt| + 1 / |G0| + T * Pr[vesUnforgeCDHGame]`
and its unconditional `T = 0` corollary `P / |Salt| + 1 / |G0|` for key-only salted BGLS
verifiably encrypted signatures.

**Scope disclosure (intermediate reduction step, `#25914`):** `bfrom_vesUnforge_le` reduces to
the proof-built `@[expose]` target game `vesUnforgeCDHGame` without an adversary efficiency class
or reduction efficiency certificate; standalone computational co-CDH security remains open. The
`T = 0` corollary `bfrom_vesUnforge_zero_le` is unconditional.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.bfrom_vesUnforge_le`: conditional `(P, T)`-`BF-ROM`
  unforgeability reduction to `vesUnforgeCDHGame`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.bfrom_vesUnforge_zero_le`: unconditional `T = 0`
  `(P, 0)`-`BF-ROM` bound `P / |Salt| + 1 / |G0|`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEncSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedVerifiableEncSig.Internal
open scoped NNReal Probability

private theorem eq_smul_iff_inv_smul_eq {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    (skS : Fˣ) (u h : G₀) :
    u = (skS : F) • h ↔ h = (skS : F)⁻¹ • u :=
  ⟨fun he => by rw [he, ← mul_smul, inv_mul_cancel₀ skS.ne_zero, one_smul],
   fun he => by rw [he, ← mul_smul, mul_inv_cancel₀ skS.ne_zero, one_smul]⟩

section BFROM

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

private noncomputable def unforgeWin (g₀ : G₀) (g₁ : G₁)
    (B : VesUnforgeOnline G₀ G₁ Salt M) (skS skA : Fˣ) (a : Salt)
    (H : Salt × (G₁ × M) → G₀) : ℝ :=
  let pkS := (skS : F) • g₁
  let apk := ((skA : F) • g₀, (skA : F) • g₁)
  Pr[(B (pkS, apk, a)).run (fun q => pure (H q)) >>= fun ⟨m, v⟩ =>
    pure (decide (v.salt = a ∧ vesAdjudicate (skA : F) v = (skS : F) • H (a, (pkS, m))))]

private noncomputable def plantWin (g₀ : G₀) (g₁ : G₁)
    (B : VesUnforgeOnline G₀ G₁ Salt M) (skS skA : Fˣ) (a : Salt)
    (idx : ℕ) (y : G₀) (H : Salt × (G₁ × M) → G₀) : ℝ :=
  let pkS := (skS : F) • g₁
  let apk := ((skA : F) • g₀, (skA : F) • g₁)
  Pr[(ProbOracleComp.runState (B (pkS, apk, a))
      (vesPlantOracle a H idx y)).run ⟨[], 0, none⟩ >>= fun ⟨⟨m, v⟩, sim⟩ =>
    pure (decide (v.salt = a ∧ sim.planted = some (pkS, m) ∧
      vesAdjudicate (skA : F) v = (skS : F) • y))]

omit [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [Fintype M] [DecidableEq M] in
private theorem eval_vesUnforgeExp_eq (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (B : VesUnforgeOnline G₀ G₁ Salt M) (H : Salt × (G₁ × M) → G₀) :
    Pr[(vesUnforgeExp pair g₀ g₁ B).run fun q => pure (H q)] =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
        (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skA : Fˣ,
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, unforgeWin g₀ g₁ B skS skA a H := by
  simp only [vesUnforgeExp, unforgeWin, run_bind, run_sample, run_query, run_pure, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    vesVerify_iff_adjudicate_eq pair g₁ hpair]

omit [Fintype F] [DecidableEq F] [Nonempty Salt] in
private theorem unforge_term_le {P T : ℕ} (g₀ : G₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (B : VesUnforgeOnline G₀ G₁ Salt M)
    (hB : ∀ c, (B c).IsQueryBounded T) (skS skA : Fˣ) (a : Salt) :
    ∑ H : Salt × (G₁ × M) → G₀, (O.toPMF H).toReal * unforgeWin g₀ g₁ B skS skA a H ≤
      (if a ∈ O.fixed.image Prod.fst then (1 : ℝ) else 0) + 1 / (Fintype.card G₀ : ℝ) +
        ∑ idx : Fin T, (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀,
          ∑ H : Salt × (G₁ × M) → G₀,
            (O.toPMF H).toReal * plantWin g₀ g₁ B skS skA a idx.val y H := by
  by_cases ha : a ∈ O.fixed.image Prod.fst
  · simp only [ha, ↓reduceIte]
    have hle1 := sum_toReal_le_one O.toPMF (unforgeWin g₀ g₁ B skS skA a) fun _ => prob_le_one _
    have hnn : 0 ≤ 1 / (Fintype.card G₀ : ℝ) + ∑ idx : Fin T,
        (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, ∑ H : Salt × (G₁ × M) → G₀,
          (O.toPMF H).toReal * plantWin g₀ g₁ B skS skA a idx.val y H :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    linarith
  · simp only [ha, ↓reduceIte, zero_add]
    have hfree : ∀ x : G₁ × M, (a, x) ∉ O.fixed := fun x hm =>
      ha (Finset.mem_image_of_mem Prod.fst hm)
    rw [sum_toReal_plantSlice_eq O a hfree]
    simp_rw [sum_toReal_plantSlice_eq O a hfree (plantWin g₀ g₁ B skS skA a _ _)]
    have hinner (H0 : Salt × (G₁ × M) → G₀) :
        (Fintype.card (G₁ × M → G₀) : ℝ)⁻¹ * ∑ r : G₁ × M → G₀,
          unforgeWin g₀ g₁ B skS skA a (plantSlice a H0 r) ≤
        1 / (Fintype.card G₀ : ℝ) + ∑ idx : Fin T, (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀,
          (Fintype.card (G₁ × M → G₀) : ℝ)⁻¹ * ∑ r : G₁ × M → G₀,
            plantWin g₀ g₁ B skS skA a idx.val y (plantSlice a H0 r) := by
      let pkS := (skS : F) • g₁
      let apk := ((skA : F) • g₀, (skA : F) • g₁)
      have h := avg_plantSlice_unforge_le a H0 (fun mv : M × SaltedVES Salt G₀ => (pkS, mv.1))
        (fun mv => (skS : F)⁻¹ • vesAdjudicate (skA : F) mv.2)
        (fun mv => decide (mv.2.salt = a)) (B (pkS, apk, a)) (hB _)
      simpa only [unforgeWin, plantWin, plantSlice, ↓reduceIte, ← Bool.decide_and,
        ← eq_smul_iff_inv_smul_eq skS, and_assoc] using h
    refine (Finset.sum_le_sum fun H0 _ =>
      mul_le_mul_of_nonneg_left (hinner H0) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun H0 _ =>
      Finset.sum_congr rfl fun r _ => by ring

private theorem sum_plantWin_eq_cdh {P T : ℕ} (g₀ : G₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P) (B : VesUnforgeOnline G₀ G₁ Salt M) :
    (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skA : Fˣ,
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ idx : Fin T, (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀,
            ∑ H : Salt × (G₁ × M) → G₀,
              (O.toPMF H).toReal * plantWin g₀ g₁ B skS skA a idx.val y H =
      (T : ℝ) * (Game.succProbability (vesUnforgeCDHGame (F := F) g₀ g₁ T O B) : ℝ) := by
  cases T with
  | zero => simp
  | succ T' =>
    have hbind_eq : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool),
        Pr[(PMF.uniformOfFintype α).bind f] = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, Pr[f x] :=
      fun f => by
        rw [Probability.PMF.bind_apply_toReal,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    rw [Game.coe_succProbability, vesUnforgeCDHGame]
    dsimp only [Bind.bind, Pure.pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    simp_rw [hbind_eq, Probability.PMF.bind_apply_toReal]
    simp only [Fintype.card_fin]
    have hTne : ((T' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero T')
    simp_rw [mul_left_comm ((T' + 1 : ℕ) : ℝ) (Fintype.card _ : ℝ)⁻¹, Finset.mul_sum,
      mul_left_comm ((T' + 1 : ℕ) : ℝ) (Fintype.card _ : ℝ)⁻¹, mul_inv_cancel_left₀ hTne]
    refine Finset.sum_congr rfl fun skS _ => Finset.sum_congr rfl fun skA _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun idx _ =>
      Finset.sum_congr rfl fun H _ => ?_
    simp only [plantWin, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Concrete `(P, T)`-`BF-ROM` unforgeability reduction for salted BGLS VES (intermediate `#25914`
step): `Pr[bfromGame O (vesUnforgeExp ...) B] <= P / |Salt| + 1 / |G0| + T * Pr[vesUnforgeCDHGame]`.
Valid for all `P` and `T` including `T = 0` and `P = 0`. -/
public theorem bfrom_vesUnforge_le {P T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P)
    (B : VesUnforgeOnline G₀ G₁ Salt M) (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[bfromGame O (vesUnforgeExp pair g₀ g₁) B] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) +
        (T : ℝ) * (Game.succProbability (vesUnforgeCDHGame (F := F) g₀ g₁ T O B) : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hS : (0 : ℝ) < Fintype.card Salt := Nat.cast_pos.mpr Fintype.card_pos
  have hbad : (badSalts.card : ℝ) / (Fintype.card Salt : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le) hS.le
  rw [bfromGame_eq, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [eval_vesUnforgeExp_eq pair g₀ g₁ hpair B, sum_toReal_mul_avg_comm O.toPMF]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skS _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skA _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        unforge_term_le (F := F) g₀ g₁ O B hB skS skA a)
      (by positivity)) (by positivity)) (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, mul_add]
  have hbad_eq : (Fintype.card Fˣ : ℝ)⁻¹ * ∑ _skS : Fˣ,
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ _skA : Fˣ,
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (if a ∈ badSalts then (1 : ℝ) else 0) =
      (badSalts.card : ℝ) / (Fintype.card Salt : ℝ) := by
    simp_rw [avg_const_eq Fˣ]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← div_eq_inv_mul]
  have hg0_eq : (Fintype.card Fˣ : ℝ)⁻¹ * ∑ _skS : Fˣ,
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ _skA : Fˣ,
        (Fintype.card Salt : ℝ)⁻¹ * ∑ _a : Salt, (1 / (Fintype.card G₀ : ℝ)) =
      1 / (Fintype.card G₀ : ℝ) := by
    rw [avg_const_eq Salt, avg_const_eq Fˣ, avg_const_eq Fˣ]
  rw [hbad_eq, hg0_eq, sum_plantWin_eq_cdh (F := F) g₀ g₁ O B]
  linarith

omit [DecidableEq G₀] in
/-- Unconditional `T = 0` `(P, 0)`-`BF-ROM` unforgeability bound for salted BGLS VES:
`Pr[bfromGame O (vesUnforgeExp ...) B] <= P / |Salt| + 1 / |G0|`. -/
public theorem bfrom_vesUnforge_zero_le {P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P)
    (B : VesUnforgeOnline G₀ G₁ Salt M) (hB : ∀ c, (B c).IsQueryBounded 0) :
    Pr[bfromGame O (vesUnforgeExp pair g₀ g₁) B] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  classical
  simpa only [Nat.cast_zero, zero_mul, add_zero] using
    bfrom_vesUnforge_le pair g₀ g₁ hpair O B hB

end BFROM

end Cslib.Crypto.AIROM.SaltedVerifiableEncSig
