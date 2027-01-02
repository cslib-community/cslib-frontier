/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingSim
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingInv
import CslibFrontier.Languages.Probabilistic.Expect

/-!
# Tagged BDH Extractor and Mode-Splitting Bounds for Salted Revocable IBE

Internal proof module establishing:
* `revIbeBdhSimTagged` and `eval_bdhSim_eq_tsum_tagged`: tagging `revIbeBdhSim` by the challenge
  target key `x0 : Id (+) (Id x Epoch)`.
* `eval_trackExec_good_le_bdhSimTagged`: fixed-parameter planting inequality from good tracker
  executions to `revIbeBdhSimTagged`.
* `trackExec_hit_split_modes`: splitting pad-hit events across Type 1 (`mode = false`) and Type 2
  (`mode = true`) planting modes and indexing by `(targetIdx, padIdx, x0)`.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

/-! ### Tagged BDH Extractor and Algebraic Extraction Identity -/

/-- Variant of `revIbeBdhSim` that additionally outputs the challenge tag `inl id` (`mode = true`)
or `inr (id, ep)` (`mode = false`). -/
public noncomputable def revIbeBdhSimTagged (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂) (uStar : G₁) (qStar : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbComp (Option ((Id ⊕ (Id × Epoch)) × Gₜ)) := do
  match ← revIbeBdhSimPhase1 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx B
      q₁ [] [] [] none .init ⟨[], 0, none, []⟩ with
  | none => return none
  | some (.halt _, _) => return none
  | some (.challenged id ep _ st' skLog kuLog revLog, sim₁) =>
    let uPad ← $ᵗ BitString mLen
    match ← revIbeBdhSimPhase2 mode g₂ pk₁ pk₂ a H0 tId tEp qStar targetIdx id ep B
        q₂ skLog kuLog revLog (some st') (.challenged ⟨uStar, uPad⟩) sim₁ with
    | none => return none
    | some sim₂ =>
      match sim₂.padLog[padIdx]? with
      | none => return none
      | some (_, _, _, k) =>
        let shift := if mode then tEp (id, ep) • pk₂ else tId id • pk₂
        let tag : Id ⊕ (Id × Epoch) := if mode then .inl id else .inr (id, ep)
        return some (tag, k - pair uStar shift)

private theorem bdhSim_eq_map_tagged (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂) (uStar : G₁) (qStar : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    revIbeBdhSim pair mode g₂ pk₁ pk₂ uStar qStar a H0 tId tEp q₁ q₂ targetIdx padIdx B =
      (Option.map Prod.snd) <$>
        revIbeBdhSimTagged pair mode g₂ pk₁ pk₂ uStar qStar a H0 tId tEp q₁ q₂
          targetIdx padIdx B := by
  unfold revIbeBdhSim revIbeBdhSimTagged
  simp only [map_bind]
  refine congrArg (Bind.bind _) (funext fun r1 => ?_)
  cases r1 with
  | none => simp
  | some p1 =>
    rcases p1 with ⟨out₁, sim₁⟩
    cases out₁ with
    | halt _ => simp
    | challenged _ _ _ _ _ _ _ =>
      simp only [map_bind]
      refine congrArg (Bind.bind _) (funext fun _ => ?_)
      refine congrArg (Bind.bind _) (funext fun r2 => ?_)
      cases r2 with
      | none => simp
      | some sim₂ =>
        dsimp only
        split <;> simp [*]

/-- Summing `revIbeBdhSimTagged` over all target keys `x0` recovers `revIbeBdhSim`. -/
public theorem eval_bdhSim_eq_tsum_tagged (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₂ : G₂) (pk₁ : G₁) (pk₂ : G₂) (uStar : G₁) (qStar : G₂)
    (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) (target : Gₜ) :
    ProbComp.eval (revIbeBdhSim pair mode g₂ pk₁ pk₂ uStar qStar a H0 tId tEp q₁ q₂ targetIdx
        padIdx B) (some target) =
      ∑' x₀ : Id ⊕ (Id × Epoch),
        ProbComp.eval (revIbeBdhSimTagged pair mode g₂ pk₁ pk₂ uStar qStar a H0 tId tEp q₁ q₂
          targetIdx padIdx B) (some (x₀, target)) := by
  classical
  rw [bdhSim_eq_map_tagged, ProbComp.eval_map, PMF.map_apply]
  have hinj : Function.Injective fun x₀ : Id ⊕ (Id × Epoch) => some (x₀, target) :=
    fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1
  have hsupp : Function.support (fun x : Option ((Id ⊕ (Id × Epoch)) × Gₜ) =>
      if some target = Option.map Prod.snd x then
        ProbComp.eval (revIbeBdhSimTagged pair mode g₂ pk₁ pk₂ uStar qStar a H0 tId tEp q₁ q₂
          targetIdx padIdx B) x
      else 0) ⊆ Set.range (fun x₀ : Id ⊕ (Id × Epoch) => some (x₀, target)) := by
    intro x hx
    cases x with
    | none => simp [Function.mem_support] at hx
    | some p =>
      rcases p with ⟨x₀, y⟩
      simp only [Function.mem_support, Option.map_some, Option.some.injEq] at hx
      by_cases hy : target = y
      · exact ⟨x₀, hy ▸ rfl⟩
      · simp [hy] at hx
  simpa using (hinj.tsum_eq hsupp).symm

/-! ### Fixed-Parameters Planting Inequality and Index Existence -/

private noncomputable def trackPhase1Weight (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r c : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₂ targetIdx padIdx : ℕ) (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (out : RevIbePhase1Out Id Epoch State Req) (tr₁ : RevIbeTrackState Id Epoch G₁ Gₜ) : ℝ≥0∞ :=
  open scoped Classical in
  match out with
  | .halt _ => 0
  | .challenged id ep _ st' skLog kuLog revLog =>
    let shared := r • pair (msk • g₁) (patchTId mode x₀ tId c id • g₂ +
      patchTEp mode x₀ tEp c (id, ep) • g₂)
    if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ then
      ∑' uPad : BitString mLen, PMF.uniformOfFintype (BitString mLen) uPad *
        ∑' z : List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ,
          ProbComp.eval (revIbeTrackPhase2 mode g₂ (msk • g₁) (msk • g₂) a H0
            (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) id ep B
            q₂ skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩) tr₁) z *
          match z with
          | (sk, ku, tr₂) =>
            if KeyFree mode x₀ sk ku ∧ GoodTrackState x₀ targetIdx tr₂ then
              if tr₂.padLog[padIdx]? = some (id, ep, r • g₁, shared) then 1 else 0
            else 0
    else 0

private noncomputable def bdhSimPhase1Weight (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r c : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₂ targetIdx padIdx : ℕ) (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (out : RevIbePhase1Out Id Epoch State Req) (sim₁ : RevIbePlantState Id Epoch G₁ Gₜ) : ℝ≥0∞ :=
  open scoped Classical in
  match out with
  | .halt _ => 0
  | .challenged id ep _ st' skLog kuLog revLog =>
    ∑' uPad : BitString mLen, PMF.uniformOfFintype (BitString mLen) uPad *
      ∑' w : Option (RevIbePlantState Id Epoch G₁ Gₜ),
        ProbComp.eval (revIbeBdhSimPhase2 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp (c • g₂)
          targetIdx id ep B q₂ skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩) sim₁) w *
        match w with
        | none => 0
        | some sim₂ =>
          match sim₂.padLog[padIdx]? with
          | none => 0
          | some (_, _, _, k) =>
            let shift := if mode then tEp (id, ep) • (msk • g₂) else tId id • (msk • g₂)
            let tag : Id ⊕ (Id × Epoch) := if mode then .inl id else .inr (id, ep)
            if (some (x₀, (msk * r * c) • pair g₁ g₂) : Option _) =
                some (tag, k - pair (r • g₁) shift) then 1 else 0

private theorem phase1Weight_bounds (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool) (g₁ : G₁)
    (g₂ : G₂) (msk r c : F) (a : Salt) (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₂ targetIdx padIdx : ℕ) (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (out : RevIbePhase1Out Id Epoch State Req) (tr₁ : RevIbeTrackState Id Epoch G₁ Gₜ) :
    let w := trackPhase1Weight pair mode g₁ g₂ msk r c a H0 tId tEp q₂ targetIdx padIdx x₀ B out tr₁
    (w ≠ 0 → ∃ id ep req st' skLog₁ kuLog₁ revLog₁,
      out = .challenged id ep req st' skLog₁ kuLog₁ revLog₁ ∧
      KeyFree mode x₀ skLog₁ kuLog₁ ∧ GoodTrackState x₀ targetIdx tr₁) ∧
    w ≤ bdhSimPhase1Weight pair mode g₁ g₂ msk r c a H0 tId tEp q₂ targetIdx padIdx x₀ B out
      (tr₁.toPlant targetIdx) := by
  classical
  cases out with
  | halt _ => exact ⟨fun h => absurd rfl h, le_rfl⟩
  | challenged id ep req st' skLog kuLog revLog =>
    dsimp only [trackPhase1Weight, bdhSimPhase1Weight]
    by_cases htag : (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀
    · rw [ite_eq_left htag]
      refine ⟨fun hnz => ?_, ?_⟩
      · obtain ⟨uPad, hu⟩ := Classical.not_forall.mp (mt tsum_eq_zero_iff.mpr hnz)
        obtain ⟨⟨sk₂, ku₂, tr₂⟩, hz⟩ :=
          Classical.not_forall.mp (mt tsum_eq_zero_iff.mpr (right_ne_zero_of_mul hu))
        have ⟨hkf, hgood⟩ : KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx tr₂ :=
          by_contra fun h => right_ne_zero_of_mul hz (ite_eq_right h)
        exact ⟨id, ep, req, st', skLog, kuLog, revLog, rfl, good_keyFree_back_phase2 mode g₂
          (msk • g₁) (msk • g₂) a H0 (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) id ep x₀
          targetIdx B q₂ skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩) tr₁ sk₂ ku₂ tr₂
          ((PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul hz)) hkf hgood⟩
      · refine tsum_le_tsum fun uPad => mul_le_mul_of_nonneg_left
          ((tsum_eval_trackPhase2_le_bdhSimPhase2 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp c
            id ep x₀ targetIdx B (fun pad => if pad[padIdx]? = some (id, ep, r • g₁,
              r • pair (msk • g₁) (patchTId mode x₀ tId c id • g₂ +
                patchTEp mode x₀ tEp c (id, ep) • g₂)) then 1 else 0)
            q₂ skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩) tr₁).trans
              (tsum_le_tsum fun | none => le_rfl | some sim₂ => (mul_le_mul_of_nonneg_left ?_
                zero_le))) zero_le
        dsimp only
        split
        · rename_i hget
          subst htag
          simp only [hget, Option.some.injEq, Prod.mk.injEq, true_and]
          refine (le_of_eq (ite_eq_left ?_).symm).trans' le_rfl
          cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte, patchTId, patchTEp,
            Function.update_self, map_smul, LinearMap.smul_apply, ← mul_smul, ← add_smul,
            ← sub_smul] <;> exact congrArg (· • pair g₁ g₂) (by ring)
        · exact zero_le
    · exact ⟨fun h => absurd (ite_eq_right htag) h, (ite_eq_right htag).trans_le zero_le⟩

/-- Fixed-parameter planting inequality from good tracker executions to `revIbeBdhSimTagged`. -/
public theorem eval_trackExec_good_le_bdhSimTagged (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool)
    (g₁ : G₁) (g₂ : G₂) (msk r c : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) (tId : Id → F)
    (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ) (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    (∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
      ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0
        (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) q₁ q₂ B) w * match w with
      | none => 0
      | some (id, ep, sk₂, ku₂, tr₂) =>
        let shared := r • pair (msk • g₁) (patchTId mode x₀ tId c id • g₂ +
          patchTEp mode x₀ tEp c (id, ep) • g₂)
        open scoped Classical in if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧
            KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx tr₂ ∧
            tr₂.padLog[padIdx]? = some (id, ep, r • g₁, shared) then 1 else 0) ≤
      ProbComp.eval (revIbeBdhSimTagged pair mode g₂ (msk • g₁) (msk • g₂) (r • g₁) (c • g₂) a H0
        tId tEp q₁ q₂ targetIdx padIdx B) (some (x₀, (msk * r * c) • pair g₁ g₂)) := by
  classical
  have hwb := phase1Weight_bounds pair mode g₁ g₂ msk r c a H0 tId tEp q₂ targetIdx padIdx x₀ B
  refine (le_of_eq ?_).trans ((tsum_eval_trackPhase1_le_bdhSimPhase1 mode g₂ (msk • g₁) (msk • g₂)
    a H0 tId tEp c x₀ targetIdx B _ _ (fun o t => (hwb o t).1) (fun o t => (hwb o t).2)
    q₁ [] [] [] none .init ⟨[], [], []⟩).trans (le_of_eq ?_))
  · change ProbComp.expect (revIbeTrackExec ..) _ = _
    rw [revIbeTrackExec, ProbComp.expect_bind]
    refine tsum_congr fun
      | (.halt _, _) => by simp [trackPhase1Weight, ProbComp.expect_pure]
      | (.challenged id ep _ st' skLog kuLog revLog, tr₁) => congrArg _ ?_
    simp only [trackPhase1Weight, ProbComp.expect_bind, ProbComp.expect_pure]
    by_cases htag : (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀
    · simp only [htag, ↓reduceIte, ProbComp.expect, ProbComp.eval_uniform, true_and]
      exact tsum_congr fun _ => congrArg _ (tsum_congr fun ⟨_, _, _⟩ => by split_ifs <;> simp_all)
    · simp [htag]
  · symm
    simp only [revIbeBdhSimTagged, ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_congr fun
      | none => by simp [ProbComp.eval_pure, PMF.pure_apply]
      | some (.halt _, _) => by simp [bdhSimPhase1Weight, ProbComp.eval_pure, PMF.pure_apply]
      | some (.challenged id ep _ st' skLog kuLog revLog, sim₁) => congrArg _ ?_
    simp only [bdhSimPhase1Weight, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    refine tsum_congr fun _ => congrArg _ (tsum_congr fun
      | none => by simp [ProbComp.eval_pure, PMF.pure_apply]
      | some sim₂ => congrArg _ (by
          cases h : sim₂.padLog[padIdx]? <;> simp [h, ProbComp.eval_pure, PMF.pure_apply]))

/-! ### Index Existence and Mode-Splitting Pad-Hit Bound -/

private noncomputable def trackHitInd (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool)
    (g₁ : G₁) (g₂ : G₂) (msk r : F) (tId : Id → F) (tEp : Id × Epoch → F) :
    Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ) → ℝ≥0∞
  | none => 0
  | some (id, ep, sk₂, ku₂, tr₂) =>
    let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
    open scoped Classical in
    if (if mode then id ∉ sk₂ else (id, ep) ∉ ku₂) ∧ (id, ep, r • g₁, shared) ∈ tr₂.padLog
    then 1 else 0

private noncomputable def trackIdxInd [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r : F) (tId : Id → F)
    (tEp : Id × Epoch → F) (targetIdx padIdx : ℕ) (x₀ : Id ⊕ (Id × Epoch)) :
    Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ) → ℝ≥0∞
  | none => 0
  | some (id, ep, sk₂, ku₂, tr₂) =>
    let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
    open scoped Classical in
    if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧ KeyFree mode x₀ sk₂ ku₂ ∧
        GoodTrackState x₀ targetIdx tr₂ ∧ tr₂.padLog[padIdx]? = some (id, ep, r • g₁, shared)
    then 1 else 0

private theorem trackExec_mode_le_indexed [DecidableEq G₁] [DecidableEq Gₜ] {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) (tId : Id → F)
    (tEp : Id × Epoch → F) (q₁ q₂ : ℕ) {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let μ := revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp q₁ q₂ B
    ProbComp.expect μ (trackHitInd pair mode g₁ g₂ msk r tId tEp) ≤
      ∑' tIdx : Fin (revIbeAdvQueries q₁ q₂ T + 1), ∑' pIdx : Fin (revIbeAdvQueries q₁ q₂ T),
        ∑' x₀ : Id ⊕ (Id × Epoch), ProbComp.expect μ
          (trackIdxInd pair mode g₁ g₂ msk r tId tEp tIdx.val pIdx.val x₀) := by
  classical
  intro μ
  simp only [ProbComp.expect]
  rw [(tsum_congr fun _ => tsum_congr fun _ => tsum_comm).trans
    ((tsum_congr fun _ => tsum_comm).trans tsum_comm)]
  simp_rw [ENNReal.tsum_mul_left]
  refine ProbComp.expect_mono_on_support fun
    | none, _ => by simp [trackHitInd]
    | some (id, ep, sk₂, ku₂, tr₂), hw => ?_
  dsimp only [trackHitInd]
  by_cases hcond : (if mode then id ∉ sk₂ else (id, ep) ∉ ku₂) ∧
      (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈ tr₂.padLog
  · rw [ite_eq_left hcond]
    obtain ⟨_, ⟨hnodup, _, hseen⟩, hro, hpad⟩ := trackExec_support_invariants mode g₂ (msk • g₁)
      (msk • g₂) (r • g₁) a H0 tId tEp q₁ q₂ hB (ProbComp.support_eval _ ▸ hw)
    let x₀ : Id ⊕ (Id × Epoch) := if mode then .inl id else .inr (id, ep)
    have hkf : KeyFree mode x₀ sk₂ ku₂ := by cases mode <;> simpa [x₀, KeyFree] using hcond.1
    obtain ⟨tIdx, hgood⟩ : ∃ tIdx : Fin (revIbeAdvQueries q₁ q₂ T + 1),
        GoodTrackState x₀ tIdx.val tr₂ := by
      have hsr : x₀ ∈ tr₂.seen → x₀ ∈ tr₂.roOrder := fun hx =>
        (hseen x₀ hx).resolve_right fun h => by cases mode <;> simp_all [x₀, KeyFree]
      by_cases hm : x₀ ∈ tr₂.roOrder
      · have hlt := List.idxOf_lt_length_of_mem hm
        exact ⟨⟨tr₂.roOrder.idxOf x₀, by omega⟩, hsr, fun j hj hg =>
          (hnodup.getElem_inj_iff (hi := hj) (hj := hlt)).mp ((Option.some.inj
            (by rwa [List.getElem?_eq_getElem hj] at hg)).trans (List.getElem_idxOf hlt).symm),
          fun _ => by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]⟩
      · exact ⟨⟨_, Nat.lt_succ_self _⟩, hsr, fun _ _ hg => absurd (List.mem_of_getElem? hg) hm,
          fun h => absurd h (Nat.not_lt.mpr hro)⟩
    rcases List.getElem_of_mem hcond.2 with ⟨j, hj, hgj⟩
    exact (le_tsum _ tIdx).trans' ((le_tsum _ (⟨j, lt_of_lt_of_le hj hpad⟩ : Fin _)).trans'
      ((le_tsum _ x₀).trans' (by simp [trackIdxInd, x₀, hkf, hgood, hj, hgj])))
  · exact (ite_eq_right hcond).trans_le zero_le

/-- Splits pad-hitting on `revIbePatchGrp` across Type 1 (`mode = false`) and Type 2 (`mode = true`)
planting modes and indexes every hit by `(targetIdx, padIdx, x0)`. -/
public theorem trackExec_hit_split_modes [DecidableEq G₁] [DecidableEq Gₜ] {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) (tId : Id → F)
    (tEp : Id × Epoch → F) (q₁ q₂ : ℕ) {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let Q := revIbeAdvQueries q₁ q₂ T
    ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ msk r a B (revIbePatchGrp g₂ a H0 tId tEp))
        true ≤
      ∑' mode : Bool, ∑' targetIdx : Fin (Q + 1), ∑' padIdx : Fin Q, ∑' x₀ : Id ⊕ (Id × Epoch),
        ∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
          ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
            q₁ q₂ B) w * match w with
          | none => 0
          | some (id, ep, sk₂, ku₂, tr₂) =>
            let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
            open scoped Classical in if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧
                KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx.val tr₂ ∧
                tr₂.padLog[padIdx.val]? = some (id, ep, r • g₁, shared) then 1 else 0 := by
  classical
  intro Q
  rw [eval_revIbeIdealHitBody_eq_track pair false g₁ g₂ q₁ q₂ msk r a H0 tId tEp B,
    ProbComp.eval_bind, PMF.bind_apply, tsum_bool]
  refine (ProbComp.expect_mono_on_support (g := fun w => trackHitInd pair false g₁ g₂ msk r tId
      tEp w + trackHitInd pair true g₁ g₂ msk r tId tEp w) fun
    | none, _ => by simp [trackHitInd, ProbComp.eval_pure]
    | some (id, ep, sk₂, ku₂, tr₂), hw => ?_).trans ?_
  · rw [ProbComp.expect_add]
    refine add_le_add (trackExec_mode_le_indexed pair false g₁ g₂ msk r a H0 tId tEp q₁ q₂ hB)
      ((le_of_eq ?_).trans (trackExec_mode_le_indexed pair true g₁ g₂ msk r a H0 tId tEp q₁ q₂ hB))
    have hforget := congrArg (fun μ => (μ.bind fun
      | none => PMF.pure false
      | some (id, ep, sk₂, _, pad) => PMF.pure (decide (id ∉ sk₂ ∧
          (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈ pad))) true)
      (eval_trackExec_forget_ro_eq g₁ g₂ msk r a H0 tId tEp q₁ q₂ B).symm
    simp only [PMF.bind_map, PMF.bind_apply] at hforget
    refine (tsum_congr fun w => ?_).trans (hforget.trans (tsum_congr fun w => ?_)) <;>
      rcases w with _ | ⟨_, _, _, _, _⟩ <;> simp [trackHitInd, PMF.pure_apply]
  · simp only [trackHitInd, ProbComp.eval_pure, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte]
    by_cases hh : (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈
        tr₂.padLog
    · by_cases hku : (id, ep) ∉ ku₂
      · simp only [hh, decide_true, ↓reduceIte, hku, not_false_eq_true, and_true, le_self_add]
      · simp only [hh, decide_true, ↓reduceIte, hku, not_false_eq_true, show id ∉ sk₂ from fun h =>
          (trackExec_support_invariants false g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp q₁ q₂
            hB (ProbComp.support_eval _ ▸ hw)).1 ⟨h, not_not.mp hku⟩, and_true, zero_add, le_rfl]
    · simp only [hh, decide_false, Bool.true_eq_false, ↓reduceIte, and_false, add_zero, le_rfl]

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
