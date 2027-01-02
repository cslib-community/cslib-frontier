/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.TargetGame
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHPlanting
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.H2Slice
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.HitReduction
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.ZeroQuery
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Concrete `(P, T)`-`BF-ROM` Reductions for Salted BDOP04 PEKS

Combines the clean-salt `H2`-slice pairing-hitting reduction
(`CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.H2Slice`, `HitReduction`), the zero-RO-query
vanishing theorem (`ZeroQuery`), and the trapdoor-free BDH target-planting reduction
(`BDHPlanting`) to prove concrete `(P, T)`-`BF-ROM` security reductions for adaptive
`q`-trapdoor-query `IND$-CKA` and left-vs-right `IND-CKA` of salted BDOP04 PEKS.

All bounds hold unconditionally at every boundary `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`,
and left-vs-right `IND-CKA` splits fixed vs. clean salts before the triangle inequality so
`P / |Salt|` is charged only once.

## Main results

* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealSel_le`: general `(forbid, sel)` `(P, T)`-
  `BF-ROM` bound `P / |Salt| + ((q + 2) * T + 1) * ((q + 2) * T) * Pr[saltedPEKSBDHGame]`.
* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealIdeal_le`: `IND$-CKA` `(P, T)`-`BF-ROM`
  reduction to `saltedPEKSBDHGame`.
* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSLR_le`: left-vs-right `IND-CKA` `(P, T)`-
  `BF-ROM` reduction `P / |Salt| + 2 * ((q + 2) * T + 1) * ((q + 2) * T) * Pr[saltedPEKSBDHGame]`
  charging `P / |Salt|` once.
* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSRealIdeal_zero_queries_le`,
  `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKSLR_zero_queries_le`: unconditional `T = 0`
  `BF-ROM` bounds `<= P / |Salt|` requiring no bijectivity assumption on `k |-> k * g`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedPEKS.Internal
open scoped Probability

section MainBFROM

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

private theorem saltedPEKSBDHGame_eq_bind_bdhAt {P q T : ℕ} (hT : 0 < T)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    saltedPEKSBDHGame pair g forbid q T O B =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun (a, sk, r) =>
        bdhAt O pair g forbid q T hT B a sk r := by
  have : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  unfold saltedPEKSBDHGame
  rw [dite_eq_left hT]
  have hswap (sk r : Fˣ) :
      ((PMF.uniformOfFintype G₁).bind fun y => (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H0 => (uniformOracle W F).bind fun α =>
          (uniformOracle W Tag).bind fun v1 =>
            (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
              (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
                (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
                  ProbComp.eval do
                    let out ← saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
                      y idx1.val B q [] none ⟨[], 0, none, []⟩
                    return match out with
                      | none => false
                      | some log2 => match log2[idx2.val]? with
                        | none => false
                        | some v => decide (v = (r : F) • pair y ((sk : F) • g))) =
      (PMF.uniformOfFintype Salt).bind fun a => bdhAt O pair g forbid q T hT B a sk r :=
    PMF.bind_comm ..
  refine (congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext fun sk =>
    congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext fun r => hswap sk r))).trans ?_
  have h1 : ((PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Fˣ).bind fun r =>
      (PMF.uniformOfFintype Salt).bind fun a => bdhAt O pair g forbid q T hT B a sk r) =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Fˣ).bind fun r => bdhAt O pair g forbid q T hT B a sk r := by
    have h2 (sk : Fˣ) := PMF.bind_comm (PMF.uniformOfFintype Fˣ) (PMF.uniformOfFintype Salt)
      fun r a => bdhAt O pair g forbid q T hT B a sk r
    refine (congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext h2)).trans ?_
    exact PMF.bind_comm ..
  rw [h1]
  refine (congrArg ((PMF.uniformOfFintype Salt).bind ·) (funext fun a =>
    Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Fˣ × Fˣ))
      fun (sk, r) => bdhAt O pair g forbid q T hT B a sk r)).trans ?_
  exact Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Salt × Fˣ × Fˣ))
    fun (a, sk, r) => bdhAt O pair g forbid q T hT B a sk r

/-- **Unconditional Zero-RO-Query (`T = 0`) `BF-ROM` `IND$-CKA` Bound.** Requires no bijectivity
assumption on `k |-> k * g`. -/
public theorem bfrom_saltedPEKSRealIdeal_zero_queries_le {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag W State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage
      (bfromGame O (saltedPEKSRealExp pair g q) B)
      (bfromGame O (saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  have h1 := bfrom_saltedPEKSRealIdeal_le_hit (q := q) O pair g B
  rw [succProbability_saltedPEKSHit_eq_zero_of_zero_queries O pair g _ id hB, add_zero] at h1
  exact h1

/-- **Unconditional Zero-RO-Query (`T = 0`) `BF-ROM` Left-vs-Right `IND-CKA` Bound.** Charges
`P / |Salt|` once and requires no bijectivity assumption on `k |-> k * g`. -/
public theorem bfrom_saltedPEKSLR_zero_queries_le {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag (W × W) State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage
      (bfromGame O (saltedPEKSLRExp pair g false q) B)
      (bfromGame O (saltedPEKSLRExp pair g true q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  have h1 := bfrom_saltedPEKSLR_le_hit (q := q) O pair g B
  dsimp only at h1
  rw [succProbability_saltedPEKSHit_eq_zero_of_zero_queries O pair g _ Prod.fst hB,
    succProbability_saltedPEKSHit_eq_zero_of_zero_queries O pair g _ Prod.snd hB,
    add_zero, add_zero] at h1
  exact h1

/-- **Concrete `(P, T)`-`BF-ROM` BDOP04 PEKS Reduction (general `(forbid, sel)`).** Valid for all
`P, q, T : Nat` (including `P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`). -/
public theorem bfrom_saltedPEKSRealSel_le {P q T : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (forbid : Req → W → Bool) (sel : Req → W) (hforbid : ∀ req, forbid req (sel req) = true)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedPEKSRealSelExp pair g forbid sel q) B)
      (bfromGame O (saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g forbid q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) *
          (Game.succProbability (saltedPEKSBDHGame pair g forbid q T O B) : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h1 := bfrom_saltedPEKSRealSel_le_hit (q := q) O pair g forbid sel B
    rw [succProbability_saltedPEKSHit_eq_zero_of_zero_queries O pair g forbid sel hB] at h1
    simpa using h1
  · let bad := O.fixed.image Prod.fst
    let μ := PMF.uniformOfFintype (Salt × Fˣ × Fˣ)
    let M := ((q + 2) * T + 1) * ((q + 2) * T)
    have hbd := Game.advantage_bind_le_add_mul μ
      (fun (a, sk, r) => peksRealAt O pair g forbid sel q B a (sk : F) (r : F))
      (fun (a, sk, r) => peksIdealAt O g forbid q B a (sk : F) (r : F))
      (fun (a, _, _) => PMF.pure (decide (a ∈ bad)))
      (fun (a, sk, r) => bdhAt O pair g forbid q T hT B a sk r) M fun (a, sk, r) => by
        by_cases ht : a ∈ bad
        · simpa only [ht, decide_true, Game.succProbability, PMF.pure_apply_self,
            ENNReal.toNNReal_one] using (Game.advantage_le_one _ _).trans le_self_add
        · simp only [ht, decide_false, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
            ↓reduceIte, ENNReal.toNNReal_zero, zero_add]
          have h1 := bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid sel B a
            (sk : F) (r : F) ht
          have h2 := prob_peksHit_clean_salt_le_bdh (q := q) hT O pair hg forbid sel hforbid hB a
            sk r ht
          exact NNReal.coe_le_coe.mp (by
            rw [NNReal.coe_mul, NNReal.coe_natCast]
            exact h1.trans h2)
    have hbdR : (Game.advantage _ _ : ℝ) ≤ _ := NNReal.coe_le_coe.mpr hbd
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Game.coe_succProbability,
      Game.coe_succProbability] at hbdR
    rw [bfrom_realSelExp_eq_bind, bfrom_idealForbidExp_eq_bind,
      saltedPEKSBDHGame_eq_bind_bdhAt hT, Game.coe_succProbability]
    exact hbdR.trans (add_le_add (fixed_salts_mass_le O) le_rfl)

/-- **Concrete `(P, T)`-`BF-ROM` BDOP04 PEKS `IND$-CKA` Reduction.** -/
public theorem bfrom_saltedPEKSRealIdeal_le {P q T : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag W State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedPEKSRealExp pair g q) B)
      (bfromGame O (saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) *
          (Game.succProbability
            (saltedPEKSBDHGame pair g (fun wStar w => decide (w = wStar)) q T O B) : ℝ) :=
  bfrom_saltedPEKSRealSel_le O pair hg (fun wStar w => decide (w = wStar)) id
    (fun _ => by simp) B hB

/-- **Concrete `(P, T)`-`BF-ROM` BDOP04 PEKS Left-vs-Right `IND-CKA` Reduction.** Splits fixed
salts before the triangle inequality so `P / |Salt|` is charged once rather than twice. -/
public theorem bfrom_saltedPEKSLR_le {P q T : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag (W × W) State) (hB : ∀ c, (B c).IsQueryBounded T) :
    let forbid : (W × W) → W → Bool := fun p w => decide (w = p.1 ∨ w = p.2)
    (Game.advantage
      (bfromGame O (saltedPEKSLRExp pair g false q) B)
      (bfromGame O (saltedPEKSLRExp pair g true q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) *
          (Game.succProbability (saltedPEKSBDHGame pair g forbid q T O B) : ℝ) := by
  intro forbid
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa using bfrom_saltedPEKSLR_zero_queries_le O pair g hB
  · let bad := O.fixed.image Prod.fst
    let μ := PMF.uniformOfFintype (Salt × Fˣ × Fˣ)
    let M := 2 * (((q + 2) * T + 1) * ((q + 2) * T))
    have hbd := Game.advantage_bind_le_add_mul μ
      (fun (a, sk, r) => peksRealAt O pair g forbid Prod.fst q B a (sk : F) (r : F))
      (fun (a, sk, r) => peksRealAt O pair g forbid Prod.snd q B a (sk : F) (r : F))
      (fun (a, _, _) => PMF.pure (decide (a ∈ bad)))
      (fun (a, sk, r) => bdhAt O pair g forbid q T hT B a sk r) M fun (a, sk, r) => by
        by_cases ht : a ∈ bad
        · simpa only [ht, decide_true, Game.succProbability, PMF.pure_apply_self,
            ENNReal.toNNReal_one] using (Game.advantage_le_one _ _).trans le_self_add
        · simp only [ht, decide_false, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
            ↓reduceIte, ENNReal.toNNReal_zero, zero_add]
          have htri := advantage_lr_realAt_le (q := q) O pair g forbid Prod.fst Prod.snd B a
            (sk : F) (r : F)
          have hL := (bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.fst B a
            (sk : F) (r : F) ht).trans
            (prob_peksHit_clean_salt_le_bdh hT O pair hg forbid Prod.fst (fun _ => by simp [forbid])
              hB a sk r ht)
          have hR := (bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.snd B a
            (sk : F) (r : F) ht).trans
            (prob_peksHit_clean_salt_le_bdh hT O pair hg forbid Prod.snd (fun _ => by simp [forbid])
              hB a sk r ht)
          exact NNReal.coe_le_coe.mp (by
            rw [NNReal.coe_mul, NNReal.coe_natCast]
            dsimp only [M]
            push_cast at htri hL hR ⊢
            linarith)
    have hbdR : (Game.advantage _ _ : ℝ) ≤ _ := NNReal.coe_le_coe.mpr hbd
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Game.coe_succProbability,
      Game.coe_succProbability] at hbdR
    rw [show bfromGame O (saltedPEKSLRExp pair g false q) B = _ from
          bfrom_realSelExp_eq_bind O pair g forbid Prod.fst B,
      show bfromGame O (saltedPEKSLRExp pair g true q) B = _ from
          bfrom_realSelExp_eq_bind O pair g forbid Prod.snd B,
      saltedPEKSBDHGame_eq_bind_bdhAt hT, Game.coe_succProbability]
    have hmass := fixed_salts_mass_le (F := F) O
    dsimp only [M, μ] at hbdR ⊢
    push_cast at hbdR ⊢
    linarith

end MainBFROM

end Cslib.Crypto.AIROM.SaltedPEKS
