/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingTagged

/-!
# Fresh-Salt BDH Planting Bound for Salted Revocable IBE

Internal proof module establishing `eval_idealHit_le_bdh_on_fresh`: on any fresh salt `a`
(`forall tag, (a, tag) not in O.fixed`), whenever `0 < T` and `k |-> k * g2` is bijective,
the pad-hitting probability of `revIbeIdealHitBody` is bounded by `2 * (Q + 1) * Q` times the
conditional acceptance probability of `saltedRevIbeBDHGame` at `(msk, r, a)`, where
`Q = revIbeAdvQueries q1 q2 T`.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

private theorem tsum_move_right2 {α β γ : Type} (f : α → β → γ → ℝ≥0∞) :
    (∑' a, ∑' b, ∑' c, f a b c) = ∑' b, ∑' c, ∑' a, f a b c := by
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_comm

private theorem tsum_move_right4 {α β γ δ ε : Type} (f : α → β → γ → δ → ε → ℝ≥0∞) :
    (∑' a, ∑' b, ∑' c, ∑' d, ∑' e, f a b c d e) =
    ∑' b, ∑' c, ∑' d, ∑' e, ∑' a, f a b c d e := by
  rw [tsum_comm]
  refine tsum_congr fun _ => ?_
  rw [tsum_comm]
  refine tsum_congr fun _ => ?_
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_comm

/-- For any fixed base oracle `H0`, averaging `revIbeIdealHitBody` over uniform `(tId, tEp)` is
bounded by the sum over `(mode, targetIdx, padIdx)` and uniform `(c, tId, tEp)` of
`revIbeBdhSim` outputting the BDH target `(msk * r * c) * pair g1 g2`. -/
public theorem tsum_patchGrp_idealHit_le_bdhSim [Fintype F]
    [Fintype Id] [Fintype Epoch] [DecidableEq G₁] [DecidableEq Gₜ] {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let Q := revIbeAdvQueries q₁ q₂ T
    (∑' tId : Id → F, uniformOracle Id F tId *
      ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp *
        ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ msk r a B
          (revIbePatchGrp g₂ a H0 tId tEp)) true) ≤
    ∑' mode : Bool, ∑' targetIdx : Fin (Q + 1), ∑' padIdx : Fin Q,
      ∑' c : F, PMF.uniformOfFintype F c *
        ∑' tId : Id → F, uniformOracle Id F tId *
          ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp *
            ProbComp.eval (revIbeBdhSim pair mode g₂ (msk • g₁) (msk • g₂)
              (r • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B)
              (some ((msk * r * c) • pair g₁ g₂)) := by
  classical
  intro Q
  have hstep1 :
      (∑' tId : Id → F, uniformOracle Id F tId *
        ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp *
          ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ msk r a B
            (revIbePatchGrp g₂ a H0 tId tEp)) true) ≤
      ∑' mode : Bool, ∑' targetIdx : Fin (Q + 1), ∑' padIdx : Fin Q, ∑' x₀ : Id ⊕ (Id × Epoch),
        ∑' tId : Id → F, uniformOracle Id F tId *
          ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp *
            ∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) ×
              RevIbeTrackState Id Epoch G₁ Gₜ),
              ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
                q₁ q₂ B) w *
              match w with
              | none => 0
              | some (id, ep, sk₂, ku₂, tr₂) =>
                let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
                if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧
                    KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx.val tr₂ ∧
                    tr₂.padLog[padIdx.val]? = some (id, ep, r • g₁, shared) then 1 else 0 := by
    refine (tsum_le_tsum fun tId => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun tEp => mul_le_mul_of_nonneg_left
        (trackExec_hit_split_modes pair g₁ g₂ msk r a H0 tId tEp q₁ q₂ hB) zero_le) zero_le).trans
        (le_of_eq ?_)
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_congr fun tId => tsum_move_right4 (f := fun tEp mode targetIdx padIdx x₀ => _),
      tsum_move_right4]
    convert rfl
    split_ifs <;> rfl
  refine hstep1.trans (tsum_le_tsum fun mode => tsum_le_tsum fun targetIdx =>
    tsum_le_tsum fun padIdx => ?_)
  trans (∑' x₀ : Id ⊕ (Id × Epoch), ∑' c : F, PMF.uniformOfFintype F c *
      ∑' tId : Id → F, uniformOracle Id F tId *
        ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp *
          ProbComp.eval (revIbeBdhSimTagged pair mode g₂ (msk • g₁) (msk • g₂)
            (r • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B)
            (some (x₀, (msk * r * c) • pair g₁ g₂)))
  · refine tsum_le_tsum fun x₀ => ?_
    rw [resample_tables_patch mode x₀]
    refine tsum_le_tsum fun c => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun tId => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun tEp => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) zero_le
    convert eval_trackExec_good_le_bdhSimTagged pair mode g₁ g₂ msk r c a H0
      tId tEp q₁ q₂ targetIdx.val padIdx.val x₀ B
    split_ifs <;> rfl
  · refine le_of_eq ?_
    simp_rw [eval_bdhSim_eq_tsum_tagged, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun c => ?_
    exact tsum_move_right2 _

private theorem bdhSim_eval_rhs_eq [Fintype F] [Fintype Salt] [Fintype Id] [Fintype Epoch]
    [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]
    {P Q : ℕ} (hQ : 0 < Q) [Nonempty (Fin Q)]
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (q₁ q₂ : ℕ) (msk r : Fˣ) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ((2 * (Q + 1) * Q : ℕ) : ℝ≥0∞) *
      ((PMF.uniformOfFintype F).bind fun c => O.toPMF.bind fun H0 =>
        (PMF.uniformOfFintype Bool).bind fun mode => (uniformOracle Id F).bind fun tId =>
        (uniformOracle (Id × Epoch) F).bind fun tEp =>
        (PMF.uniformOfFintype (Fin (Q + 1))).bind fun targetIdx =>
        (PMF.uniformOfFintype (Fin Q)).bind fun padIdx =>
          ProbComp.eval (do
            let out ← revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂)
              ((r : F) • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B
            return decide (out = some (((msk : F) * (r : F) * c) • pair g₁ g₂)))) true =
    ∑' H0, O.toPMF H0 *
      ∑' mode : Bool, ∑' targetIdx : Fin (Q + 1), ∑' padIdx : Fin Q,
        ∑' c : F, PMF.uniformOfFintype F c *
          ∑' tId : Id → F, uniformOracle Id F tId *
            ∑' tEp : Id × Epoch → F, uniformOracle (Id × Epoch) F tEp *
              ProbComp.eval (revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂)
                ((r : F) • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B)
                (some (((msk : F) * (r : F) * c) • pair g₁ g₂)) := by
  classical
  have hcancel : ((2 * (Q + 1) * Q : ℕ) : ℝ≥0∞) *
      ((Fintype.card Bool : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Fin (Q + 1)) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin Q) : ℝ≥0∞)⁻¹)) = 1 := by
    simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hQ1 : ((Q + 1 : ℕ) : ℝ≥0∞) * ((Q + 1 : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Q)) (ENNReal.natCast_ne_top _)
    have hQ0 : (Q : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hQ.ne') (ENNReal.natCast_ne_top _)
    calc ((2 : ℝ≥0∞) * ((Q + 1 : ℕ) : ℝ≥0∞) * (Q : ℝ≥0∞)) *
          ((2 : ℝ≥0∞)⁻¹ * (((Q + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Q : ℝ≥0∞)⁻¹))
        = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (((Q + 1 : ℕ) : ℝ≥0∞) * ((Q + 1 : ℕ) : ℝ≥0∞)⁻¹) *
            ((Q : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹) := by ring
      _ = 1 := by rw [h2, hQ1, hQ0, mul_one, mul_one]
  have hdec (mode : Bool) (c : F) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
      (tId : Id → F) (tEp : Id × Epoch → F) (targetIdx : Fin (Q + 1)) (padIdx : Fin Q) :
      ProbComp.eval (do
        let out ← revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂)
          ((r : F) • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B
        return decide (out = some (((msk : F) * (r : F) * c) • pair g₁ g₂))) true =
      ProbComp.eval (revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂)
        ((r : F) • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B)
        (some (((msk : F) * (r : F) * c) • pair g₁ g₂)) := by
    rw [ProbComp.eval_bind, PMF.bind_apply, tsum_eq_single
      (some (((msk : F) * (r : F) * c) • pair g₁ g₂))]
    · simp [ProbComp.eval_pure]
    · intro w hw
      simp [ProbComp.eval_pure, PMF.pure_apply, hw]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply]
  simp_rw [hdec]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun H0 => ?_
  conv_rhs => rw [← mul_one (O.toPMF H0), ← hcancel]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun mode => ?_
  rw [tsum_congr fun c => tsum_congr fun tId => tsum_move_right2 _,
    tsum_congr fun c => tsum_move_right2 _, tsum_move_right2 _]
  refine tsum_congr fun targetIdx => tsum_congr fun padIdx => tsum_congr fun c =>
    tsum_congr fun tId => tsum_congr fun tEp => by ring

/-- **Fresh-Salt Adaptive BDH Planting Bound.** On any fresh salt `a`
(`forall tag, (a, tag) not in O.fixed`), when `0 < T` and `k |-> k * g2` is bijective, the
pad-hitting probability of `revIbeIdealHitBody` at `(msk, r, a)` is at most `2 * (Q + 1) * Q`
times the conditional acceptance probability of `saltedRevIbeBDHGame` at `(msk, r, a)`, where
`Q = revIbeAdvQueries q1 q2 T`. -/
public theorem eval_idealHit_le_bdh_on_fresh [Fintype F]
    [Fintype Salt] [Fintype Id] [Fintype Epoch] [Fintype G₁] [DecidableEq G₁]
    [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ] {P T : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (q₁ q₂ : ℕ) (hT : 0 < T) (msk r : Fˣ) (a : Salt)
    (hfresh : ∀ tag, (a, tag) ∉ O.fixed)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    have hQ : 0 < revIbeAdvQueries q₁ q₂ T := Nat.mul_pos (by omega) hT
    haveI : Nonempty (Fin (revIbeAdvQueries q₁ q₂ T)) := ⟨⟨0, hQ⟩⟩
    (O.toPMF.bind fun H =>
      ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ (msk : F) (r : F) a B H)) true ≤
    ((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ≥0∞) *
      ((PMF.uniformOfFintype F).bind fun c =>
        O.toPMF.bind fun H0 =>
        (PMF.uniformOfFintype Bool).bind fun mode =>
        (uniformOracle Id F).bind fun tId =>
        (uniformOracle (Id × Epoch) F).bind fun tEp =>
        (PMF.uniformOfFintype (Fin (revIbeAdvQueries q₁ q₂ T + 1))).bind fun targetIdx =>
        (PMF.uniformOfFintype (Fin (revIbeAdvQueries q₁ q₂ T))).bind fun padIdx =>
          ProbComp.eval (do
            let out ← revIbeBdhSim pair mode g₂ ((msk : F) • g₁) ((msk : F) • g₂)
              ((r : F) • g₁) (c • g₂) a H0 tId tEp q₁ q₂ targetIdx.val padIdx.val B
            return decide (out = some (((msk : F) * (r : F) * c) • pair g₁ g₂)))) true := by
  intro hQ
  have : Nonempty (Fin (revIbeAdvQueries q₁ q₂ T)) := ⟨⟨0, hQ⟩⟩
  rw [bdhSim_eval_rhs_eq hQ O pair g₁ g₂ q₁ q₂ msk r a B]
  conv_lhs =>
    rw [toPMF_eq_bind_patchGrp O g₂ hg₂ a hfresh]
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
  exact tsum_le_tsum fun H0 =>
    mul_le_mul_of_nonneg_left (tsum_patchGrp_idealHit_le_bdhSim pair g₁ g₂ q₁ q₂ _ _ a H0 hB)
      zero_le

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
