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
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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
open scoped ENNReal NNReal Probability

section MainBFROM

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

private noncomputable def bdhAt {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (q T : ℕ) (hT : 0 < T)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (t : Salt × Fˣ × Fˣ) : Game :=
  haveI : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  (PMF.uniformOfFintype G₁).bind fun y =>
    O.toPMF.bind fun H0 =>
      (uniformOracle W F).bind fun α =>
        (uniformOracle W Tag).bind fun v1 =>
          (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
            (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
              (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
                ProbComp.eval do
                  let out ← saltedPEKSSimLoop g ((t.2.1 : F) • g) ((t.2.2 : F) • g) forbid t.1 H0
                    α v1 f2 y idx1.val B q [] none ⟨[], 0, none, []⟩
                  return match out with
                    | none => false
                    | some log2 => match log2[idx2.val]? with
                      | none => false
                      | some v => decide (v = (t.2.2 : F) • pair y ((t.2.1 : F) • g))

private theorem saltedPEKSBDHGame_eq_bind_bdhAt {P q T : ℕ} (hT : 0 < T)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    saltedPEKSBDHGame pair g forbid q T O B =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind (bdhAt O pair g forbid q T hT B) := by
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
      (PMF.uniformOfFintype Salt).bind fun a => bdhAt O pair g forbid q T hT B (a, sk, r) :=
    PMF.bind_comm ..
  refine (congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext fun sk =>
    congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext fun r => hswap sk r))).trans ?_
  have h1 : ((PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Fˣ).bind fun r =>
      (PMF.uniformOfFintype Salt).bind fun a => bdhAt O pair g forbid q T hT B (a, sk, r)) =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Fˣ).bind fun r => bdhAt O pair g forbid q T hT B (a, sk, r) := by
    have h2 (sk : Fˣ) := PMF.bind_comm (PMF.uniformOfFintype Fˣ) (PMF.uniformOfFintype Salt)
      fun r a => bdhAt O pair g forbid q T hT B (a, sk, r)
    refine (congrArg ((PMF.uniformOfFintype Fˣ).bind ·) (funext h2)).trans ?_
    exact PMF.bind_comm ..
  rw [h1]
  refine (congrArg ((PMF.uniformOfFintype Salt).bind ·) (funext fun a =>
    Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Fˣ × Fˣ))
      fun p => bdhAt O pair g forbid q T hT B (a, p.1, p.2))).trans ?_
  exact Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Salt × Fˣ × Fˣ))
    (bdhAt O pair g forbid q T hT B)

omit [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [AddCommGroup Gₜ] [Module F Gₜ]
  [Fintype Gₜ] [DecidableEq Gₜ] [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag] in
private theorem fixed_salts_mass_le' {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P) :
    let bad := O.fixed.image Prod.fst
    (((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun t =>
        PMF.pure (decide (t.1 ∈ bad))) true).toReal ≤ (P : ℝ) / (Fintype.card Salt : ℝ) := by
  intro bad
  let k : Salt → PMF Bool := fun a => PMF.pure (decide (a ∈ bad))
  have hm : (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind (fun t => k t.1) =
      (PMF.uniformOfFintype Salt).bind k := by
    rw [show (fun t : Salt × Fˣ × Fˣ => k t.1) = k ∘ Prod.fst from rfl,
      ← PMF.bind_map (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)) Prod.fst k,
      Probability.PMF.uniformOfFintype_prod_map_fst]
  rw [show ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun t => PMF.pure (decide (t.1 ∈ bad)))
      true = ((PMF.uniformOfFintype Salt).bind k) true from congrArg (· true) hm,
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
private theorem sample3_bfrom_eq {P : ℕ}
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

private theorem bfrom_mix_le_scaled {α : Type} (μ : PMF α) (g₁ g₂ b d : α → Game) (M : ℕ)
    (hpt : ∀ x, (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞) ≤ b x true + (M : ℝ≥0∞) * d x true) :
    (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ) ≤
      ((μ.bind b) true).toReal + (M : ℝ) * ((μ.bind d) true).toReal := by
  have hmix : (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ≥0∞) ≤
      (μ.bind b) true + (M : ℝ≥0∞) * (μ.bind d) true := by
    refine (Game.coe_advantage_bind_le_tsum μ g₁ g₂).trans ?_
    have hstep : ∀ x, μ x * (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞) ≤
        μ x * b x true + (M : ℝ≥0∞) * (μ x * d x true) := fun x => by
      have h1 := mul_le_mul_of_nonneg_left (hpt x) (zero_le : (0 : ℝ≥0∞) ≤ μ x)
      rw [mul_add, mul_left_comm (μ x)] at h1
      exact h1
    calc ∑' x, μ x * (Game.advantage (g₁ x) (g₂ x) : ℝ≥0∞)
        ≤ ∑' x, (μ x * b x true + (M : ℝ≥0∞) * (μ x * d x true)) := tsum_le_tsum hstep
      _ = _ := by
          rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
            ENNReal.tsum_mul_left, PMF.bind_apply, PMF.bind_apply]
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (PMF.apply_ne_top _ _)⟩) hmix
  rwa [ENNReal.coe_toReal,
    ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr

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
    let realAt (t : Salt × Fˣ × Fˣ) : Game := O.toPMF.bind fun H => ProbComp.eval
      ((Prod.fst <$> saltedPEKSTrackLoop g forbid (peksRealChalTag pair g sel t.1 (t.2.1 : F)
        (t.2.2 : F)) t.1 (t.2.1 : F) (t.2.2 : F) B q [] none).run fun d => pure (H d))
    let idealAt (t : Salt × Fˣ × Fˣ) : Game := O.toPMF.bind fun H => ProbComp.eval
      ((Prod.fst <$> saltedPEKSTrackLoop g forbid (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ)
        (Salt := Salt) (W := W) (Tag := Tag) (Req := Req)) t.1 (t.2.1 : F) (t.2.2 : F)
        B q [] none).run fun d => pure (H d))
    have hbd := bfrom_mix_le_scaled μ realAt idealAt (fun t => PMF.pure (decide (t.1 ∈ bad)))
      (bdhAt O pair g forbid q T hT B) M fun t => by
        by_cases ht : t.1 ∈ bad
        · simpa only [ht, decide_true, PMF.pure_apply_self] using
            (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
        · simp only [ht, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
          have h1 := bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid sel B t.1
            (t.2.1 : F) (t.2.2 : F) ht
          have h2 := prob_peksHit_clean_salt_le_bdh (q := q) hT O pair hg forbid sel hforbid hB t.1
            t.2.1 t.2.2 ht
          refine (ENNReal.toReal_le_toReal ENNReal.coe_ne_top
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (PMF.apply_ne_top _ _))).mp ?_
          rw [ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast,
            ← Game.coe_succProbability]
          exact h1.trans h2
    have hR : bfromGame O (saltedPEKSRealSelExp pair g forbid sel q) B = μ.bind realAt := by
      rw [bfromGame, saltedPEKSRealSelExp, sample3_bfrom_eq]
    have hI : bfromGame O (saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g forbid q) B =
        μ.bind idealAt := by
      rw [bfromGame, saltedPEKSIdealForbidExp, sample3_bfrom_eq]
    rw [hR, hI, saltedPEKSBDHGame_eq_bind_bdhAt hT, Game.coe_succProbability]
    exact hbd.trans (add_le_add (fixed_salts_mass_le' O) le_rfl)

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
    let realAt (sel : (W × W) → W) (t : Salt × Fˣ × Fˣ) : Game := O.toPMF.bind fun H =>
      ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid (peksRealChalTag pair g sel t.1
        (t.2.1 : F) (t.2.2 : F)) t.1 (t.2.1 : F) (t.2.2 : F) B q [] none).run fun d => pure (H d))
    let idealAt (t : Salt × Fˣ × Fˣ) : Game := O.toPMF.bind fun H => ProbComp.eval
      ((Prod.fst <$> saltedPEKSTrackLoop g forbid (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ)
        (Salt := Salt) (W := W) (Tag := Tag) (Req := W × W)) t.1 (t.2.1 : F) (t.2.2 : F)
        B q [] none).run fun d => pure (H d))
    have hbd := bfrom_mix_le_scaled μ (realAt Prod.fst) (realAt Prod.snd)
      (fun t => PMF.pure (decide (t.1 ∈ bad))) (bdhAt O pair g forbid q T hT B) M fun t => by
        by_cases ht : t.1 ∈ bad
        · simpa only [ht, decide_true, PMF.pure_apply_self] using
            (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
        · simp only [ht, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
          have htri : (Game.advantage (realAt Prod.fst t) (realAt Prod.snd t) : ℝ) ≤
              (Game.advantage (realAt Prod.fst t) (idealAt t) : ℝ) +
              (Game.advantage (realAt Prod.snd t) (idealAt t) : ℝ) := by
            have h := Game.advantage_triangle (realAt Prod.fst t) (idealAt t) (realAt Prod.snd t)
            rw [Game.advantage_comm (idealAt t)] at h
            exact_mod_cast h
          have hL := (bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.fst B t.1
            (t.2.1 : F) (t.2.2 : F) ht).trans
            (prob_peksHit_clean_salt_le_bdh hT O pair hg forbid Prod.fst (fun _ => by simp [forbid])
              hB t.1 t.2.1 t.2.2 ht)
          have hR := (bfrom_saltedPEKS_unfixed_salt_le_hit (q := q) O pair g forbid Prod.snd B t.1
            (t.2.1 : F) (t.2.2 : F) ht).trans
            (prob_peksHit_clean_salt_le_bdh hT O pair hg forbid Prod.snd (fun _ => by simp [forbid])
              hB t.1 t.2.1 t.2.2 ht)
          have hL' : (Game.advantage (realAt Prod.fst t) (idealAt t) : ℝ) ≤
              ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) *
                (Game.succProbability (bdhAt O pair g forbid q T hT B t) : ℝ) := hL
          have hR' : (Game.advantage (realAt Prod.snd t) (idealAt t) : ℝ) ≤
              ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) *
                (Game.succProbability (bdhAt O pair g forbid q T hT B t) : ℝ) := hR
          refine (ENNReal.toReal_le_toReal ENNReal.coe_ne_top
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (PMF.apply_ne_top _ _))).mp ?_
          rw [ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast,
            ← Game.coe_succProbability]
          dsimp only [M]
          push_cast at htri hL' hR' ⊢
          linarith
    have hL_eq : bfromGame O (saltedPEKSLRExp pair g false q) B = μ.bind (realAt Prod.fst) := by
      rw [bfromGame, saltedPEKSLRExp, saltedPEKSRealSelExp, sample3_bfrom_eq]
      rfl
    have hR_eq : bfromGame O (saltedPEKSLRExp pair g true q) B = μ.bind (realAt Prod.snd) := by
      rw [bfromGame, saltedPEKSLRExp, saltedPEKSRealSelExp, sample3_bfrom_eq]
      rfl
    rw [hL_eq, hR_eq, saltedPEKSBDHGame_eq_bind_bdhAt hT, Game.coe_succProbability]
    have hmass := fixed_salts_mass_le' (F := F) O
    dsimp only [M, μ] at hbd ⊢
    push_cast at hbd ⊢
    linarith

end MainBFROM

end Cslib.Crypto.AIROM.SaltedPEKS
