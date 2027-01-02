/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.PlantingSim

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
open scoped ENNReal NNReal Probability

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

omit [DecidableEq Salt] [LE Epoch] [DecidableLE Epoch] in
private theorem bdh_shared_sub_shift (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r c : F)
    (tId : Id → F) (tEp : Id × Epoch → F) (id : Id) (ep : Epoch) :
    let x₀ : Id ⊕ (Id × Epoch) := if mode then .inl id else .inr (id, ep)
    let shared := r • pair (msk • g₁) (patchTId mode x₀ tId c id • g₂ +
      patchTEp mode x₀ tEp c (id, ep) • g₂)
    let shift := if mode then tEp (id, ep) • (msk • g₂) else tId id • (msk • g₂)
    shared - pair (r • g₁) shift = (msk * r * c) • pair g₁ g₂ := by
  cases mode
  · simp only [Bool.false_eq_true, ↓reduceIte, patchTId, patchTEp, Function.update_self,
      map_add, map_smul, LinearMap.smul_apply, smul_add, ← mul_smul]
    rw [show r * (tId id * msk) = tId id * msk * r by ring,
      show r * (c * msk) = msk * r * c by ring, add_sub_cancel_left]
  · simp only [↓reduceIte, patchTId, patchTEp, Function.update_self,
      map_add, map_smul, LinearMap.smul_apply, smul_add, ← mul_smul]
    rw [show r * (tEp (id, ep) * msk) = tEp (id, ep) * msk * r by ring,
      show r * (c * msk) = msk * r * c by ring, add_sub_cancel_right]

/-! ### Fixed-Parameters Planting Inequality and Index Existence -/

/-- Phase 1 continuation weight for `revIbeTrackExec` restricted to `KeyFree` and
`GoodTrackState`. -/
@[expose] public noncomputable def trackPhase1Weight (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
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

/-- Phase 1 continuation weight for `revIbeBdhSimTagged`. -/
@[expose] public noncomputable def bdhSimPhase1Weight (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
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

/-- Nonzero `trackPhase1Weight` implies a `.challenged` outcome with `KeyFree` and
`GoodTrackState`. -/
public theorem trackPhase1Weight_supp (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r c : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₂ targetIdx padIdx : ℕ) (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (out : RevIbePhase1Out Id Epoch State Req) (tr₁ : RevIbeTrackState Id Epoch G₁ Gₜ)
    (hnz : trackPhase1Weight pair mode g₁ g₂ msk r c a H0 tId tEp q₂ targetIdx padIdx x₀ B
      out tr₁ ≠ 0) :
    ∃ id ep req st' skLog₁ kuLog₁ revLog₁,
      out = .challenged id ep req st' skLog₁ kuLog₁ revLog₁ ∧
      KeyFree mode x₀ skLog₁ kuLog₁ ∧ GoodTrackState x₀ targetIdx tr₁ := by
  classical
  cases out with
  | halt _ => exact absurd rfl hnz
  | challenged id ep req st' skLog kuLog revLog =>
    dsimp only [trackPhase1Weight] at hnz
    by_cases htag : (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀
    · rw [ite_eq_left htag] at hnz
      obtain ⟨uPad, hu⟩ := Classical.not_forall.mp (mt tsum_eq_zero_iff.mpr hnz)
      obtain ⟨⟨sk₂, ku₂, tr₂⟩, hz⟩ :=
        Classical.not_forall.mp (mt tsum_eq_zero_iff.mpr (right_ne_zero_of_mul hu))
      have hsupp : (sk₂, ku₂, tr₂) ∈ (ProbComp.eval _).support :=
        (PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul hz)
      have hkg : KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx tr₂ := by
        by_contra hnot
        exact right_ne_zero_of_mul hz (ite_eq_right hnot)
      have hback := good_keyFree_back_phase2 mode g₂ (msk • g₁) (msk • g₂) a H0
        (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) id ep x₀ targetIdx B
        q₂ skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩) tr₁ sk₂ ku₂ tr₂ hsupp
        hkg.1 hkg.2
      exact ⟨id, ep, req, st', skLog, kuLog, revLog, rfl, hback.1, hback.2⟩
    · exact absurd (ite_eq_right htag) hnz

/-- Phase 1 decomposition of `revIbeBdhSimTagged`. -/
public theorem eval_bdhSimTagged_eq_phase1 (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r c : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ) (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbComp.eval (revIbeBdhSimTagged pair mode g₂ (msk • g₁) (msk • g₂) (r • g₁) (c • g₂) a H0
      tId tEp q₁ q₂ targetIdx padIdx B) (some (x₀, (msk * r * c) • pair g₁ g₂)) =
    ∑' w : Option (RevIbePhase1Out Id Epoch State Req × RevIbePlantState Id Epoch G₁ Gₜ),
      ProbComp.eval (revIbeBdhSimPhase1 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp (c • g₂)
        targetIdx B q₁ [] [] [] none .init ⟨[], 0, none, []⟩) w *
      match w with
      | none => 0
      | some (out₁, sim₁) =>
        bdhSimPhase1Weight pair mode g₁ g₂ msk r c a H0 tId tEp q₂ targetIdx padIdx x₀
          B out₁ sim₁ := by
  classical
  unfold revIbeBdhSimTagged
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_congr fun w => ?_
  cases w with
  | none => simp [ProbComp.eval_pure, PMF.pure_apply]
  | some p =>
    rcases p with ⟨out₁, sim₁⟩
    cases out₁ with
    | halt _ => simp [bdhSimPhase1Weight, ProbComp.eval_pure, PMF.pure_apply]
    | challenged id ep _ st' skLog kuLog revLog =>
      congr 1
      simp only [bdhSimPhase1Weight, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
      refine tsum_congr fun _ => congrArg _ (tsum_congr fun w2 => ?_)
      cases w2 with
      | none => simp [ProbComp.eval_pure, PMF.pure_apply]
      | some sim₂ =>
        congr 1
        dsimp only
        split <;> simp [ProbComp.eval_pure, PMF.pure_apply, *]

/-- Phase 1 decomposition of `revIbeTrackExec` weighted by `KeyFree`, `GoodTrackState`, and pad
hit at `padIdx`. -/
public theorem eval_trackExec_eq_phase1
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool) (g₁ : G₁) (g₂ : G₂)
    (msk r c : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ)
    (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    (∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
      ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0
        (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) q₁ q₂ B) w *
      match w with
      | none => 0
      | some (id, ep, sk₂, ku₂, tr₂) =>
        let shared := r • pair (msk • g₁) (patchTId mode x₀ tId c id • g₂ +
          patchTEp mode x₀ tEp c (id, ep) • g₂)
        open scoped Classical in
        if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧
            KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx tr₂ ∧
            tr₂.padLog[padIdx]? = some (id, ep, r • g₁, shared) then 1 else 0) =
    ∑' z : RevIbePhase1Out Id Epoch State Req × RevIbeTrackState Id Epoch G₁ Gₜ,
      ProbComp.eval (revIbeTrackPhase1 mode g₂ (msk • g₁) (msk • g₂) a H0
        (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) B
        q₁ [] [] [] none .init ⟨[], [], []⟩) z *
      trackPhase1Weight pair mode g₁ g₂ msk r c a H0 tId tEp q₂ targetIdx padIdx x₀ B z.1 z.2 := by
  classical
  simp only [revIbeTrackExec, ProbComp.eval_bind, PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  refine tsum_congr fun ⟨out₁, tr₁⟩ => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  cases out₁ with
  | halt _ => simp [trackPhase1Weight, ProbComp.eval_pure, PMF.pure_apply]
  | challenged id ep _ st' skLog kuLog revLog =>
    simp only [trackPhase1Weight, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply]
    simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    by_cases htag : (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀
    · rw [ite_eq_left htag]
      refine tsum_congr fun uPad => congrArg _ ?_
      simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
      rw [tsum_comm]
      refine tsum_congr fun ⟨sk₂, ku₂, tr₂⟩ => ?_
      rw [ENNReal.tsum_mul_left]
      simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq, htag, true_and]
      split_ifs <;> simp_all
    · rw [ite_eq_right htag]
      refine tsum_eq_zero_iff.mpr fun _ => mul_eq_zero_of_right _ ?_
      simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
      rw [tsum_comm]
      simp [PMF.pure_apply, htag]

/-- Fixed-parameter planting inequality from good tracker executions to `revIbeBdhSimTagged`. -/
public theorem eval_trackExec_good_le_bdhSimTagged
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool) (g₁ : G₁) (g₂ : G₂)
    (msk r c : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ targetIdx padIdx : ℕ)
    (x₀ : Id ⊕ (Id × Epoch))
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    (∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
      ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0
        (patchTId mode x₀ tId c) (patchTEp mode x₀ tEp c) q₁ q₂ B) w *
      match w with
      | none => 0
      | some (id, ep, sk₂, ku₂, tr₂) =>
        let shared := r • pair (msk • g₁) (patchTId mode x₀ tId c id • g₂ +
          patchTEp mode x₀ tEp c (id, ep) • g₂)
        open scoped Classical in
        if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧
            KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx tr₂ ∧
            tr₂.padLog[padIdx]? = some (id, ep, r • g₁, shared) then 1 else 0) ≤
      ProbComp.eval (revIbeBdhSimTagged pair mode g₂ (msk • g₁) (msk • g₂) (r • g₁) (c • g₂) a H0
        tId tEp q₁ q₂ targetIdx padIdx B) (some (x₀, (msk * r * c) • pair g₁ g₂)) := by
  classical
  rw [eval_trackExec_eq_phase1, eval_bdhSimTagged_eq_phase1]
  refine tsum_eval_trackPhase1_le_bdhSimPhase1 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp c x₀
    targetIdx B _ _ (trackPhase1Weight_supp pair mode g₁ g₂ msk r c a H0 tId tEp q₂ targetIdx padIdx
      x₀ B) (fun out tr₁ => ?_) q₁ [] [] [] none .init ⟨[], [], []⟩
  cases out with
  | halt _ => exact le_rfl
  | challenged id ep _ st' skLog kuLog revLog =>
    dsimp only [trackPhase1Weight, bdhSimPhase1Weight]
    by_cases htag : (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀
    · rw [ite_eq_left htag]
      refine tsum_le_tsum fun uPad => mul_le_mul_of_nonneg_left
        ((tsum_eval_trackPhase2_le_bdhSimPhase2 mode g₂ (msk • g₁) (msk • g₂) a H0 tId tEp c
          id ep x₀ targetIdx B (fun pad =>
            if pad[padIdx]? = some (id, ep, r • g₁,
              r • pair (msk • g₁) (patchTId mode x₀ tId c id • g₂ +
                patchTEp mode x₀ tEp c (id, ep) • g₂)) then 1 else 0)
          q₂ skLog kuLog revLog (some st') (.challenged ⟨r • g₁, uPad⟩)
          tr₁).trans (tsum_le_tsum fun w => mul_le_mul_of_nonneg_left ?_ zero_le)) zero_le
      rcases w with _ | sim₂
      · exact le_rfl
      · dsimp only
        split
        · rename_i hget
          have hsub := bdh_shared_sub_shift pair mode g₁ g₂ msk r c tId tEp id ep
          simp only [htag] at hsub
          simp only [hget, htag.symm, hsub.symm, ↓reduceIte, le_rfl]
        · exact zero_le
    · exact (ite_eq_right htag).trans_le zero_le

/-! ### Index Existence and Mode-Splitting Pad-Hit Bound -/

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Salt] [DecidableEq Id] [DecidableEq Epoch]
  [LE Epoch] [DecidableLE Epoch] in
/-- Every `KeyFree` tracker execution with `tr2.roOrder.length <= Q` admits a planting index
`targetIdx : Fin (Q + 1)` satisfying `GoodTrackState x0 targetIdx.val tr2`. -/
public theorem good_index_exists {Q : ℕ} (mode : Bool) (x₀ : Id ⊕ (Id × Epoch))
    (skLog₂ : List Id) (kuLog₂ : List (Id × Epoch)) (tr₂ : RevIbeTrackState Id Epoch G₁ Gₜ)
    (hinv : RevIbeTrackInv mode skLog₂ kuLog₂ tr₂) (hkf : KeyFree mode x₀ skLog₂ kuLog₂)
    (hlen : tr₂.roOrder.length ≤ Q) :
    ∃ targetIdx : Fin (Q + 1), GoodTrackState x₀ targetIdx.val tr₂ := by
  classical
  have hseen_ro : x₀ ∈ tr₂.seen → x₀ ∈ tr₂.roOrder := by
    intro hx
    rcases hinv.2.2 x₀ hx with hro | hkey
    · exact hro
    · exfalso
      cases mode with
      | false =>
        cases x₀ with
        | inl _ => cases hkf
        | inr _ =>
          rcases hkey with ⟨p, hp, hmem⟩
          exact hkf (Sum.inr.inj hp ▸ hmem)
      | true =>
        cases x₀ with
        | inl _ =>
          rcases hkey with ⟨i, hi, hmem⟩
          exact hkf (Sum.inl.inj hi ▸ hmem)
        | inr _ => cases hkf
  by_cases hmem : x₀ ∈ tr₂.roOrder
  · have hlt : tr₂.roOrder.idxOf x₀ < tr₂.roOrder.length := List.idxOf_lt_length_of_mem hmem
    refine ⟨⟨tr₂.roOrder.idxOf x₀, by omega⟩, hseen_ro, ?_, ?_⟩
    · intro j hj hget
      rw [List.getElem?_eq_getElem hj] at hget
      exact (hinv.1.getElem_inj_iff (i := j) (j := tr₂.roOrder.idxOf x₀) (hi := hj)
        (hj := hlt)).mp ((Option.some.inj hget).trans (List.getElem_idxOf hlt).symm)
    · intro _
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  · refine ⟨⟨Q, Nat.lt_succ_self Q⟩, hseen_ro, ?_, ?_⟩
    · intro j _ hget
      exact absurd (List.mem_of_getElem? hget) hmem
    · intro hlt
      dsimp only at hlt
      omega

private theorem trackExec_mode_le_indexed {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (mode : Bool) (g₁ : G₁) (g₂ : G₂) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let Q := revIbeAdvQueries q₁ q₂ T
    (∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
      ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
        q₁ q₂ B) w *
      match w with
      | none => 0
      | some (id, ep, sk₂, ku₂, tr₂) =>
        let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
        open scoped Classical in
        if (if mode then id ∉ sk₂ else (id, ep) ∉ ku₂) ∧ (id, ep, r • g₁, shared) ∈ tr₂.padLog
        then 1 else 0) ≤
      ∑' targetIdx : Fin (Q + 1), ∑' padIdx : Fin Q, ∑' x₀ : Id ⊕ (Id × Epoch),
        ∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
          ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
            q₁ q₂ B) w *
          match w with
          | none => 0
          | some (id, ep, sk₂, ku₂, tr₂) =>
            let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
            open scoped Classical in
            if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧
                KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx.val tr₂ ∧
                tr₂.padLog[padIdx.val]? = some (id, ep, r • g₁, shared) then 1 else 0 := by
  classical
  intro Q
  have hcomm {α β γ δ : Type} (f : α → β → γ → δ → ℝ≥0∞) :
      (∑' a, ∑' b, ∑' c, ∑' d, f a b c d) = ∑' d, ∑' a, ∑' b, ∑' c, f a b c d := by
    rw [show (∑' a, ∑' b, ∑' c, ∑' d, f a b c d) = ∑' a, ∑' b, ∑' d, ∑' c, f a b c d from
      tsum_congr fun _ => tsum_congr fun _ => tsum_comm]
    rw [show (∑' a, ∑' b, ∑' d, ∑' c, f a b c d) = ∑' a, ∑' d, ∑' b, ∑' c, f a b c d from
      tsum_congr fun _ => tsum_comm]
    exact tsum_comm
  rw [hcomm]
  simp_rw [ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  cases w with
  | none => simp
  | some p =>
    rcases p with ⟨id, ep, sk₂, ku₂, tr₂⟩
    by_cases hmem : some (id, ep, sk₂, ku₂, tr₂) ∈
        (ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
          q₁ q₂ B)).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      dsimp only
      by_cases hcond : (if mode then id ∉ sk₂ else (id, ep) ∉ ku₂) ∧
          (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈ tr₂.padLog
      · rw [ite_eq_left hcond]
        rcases hcond with ⟨hkf0, hhit⟩
        obtain ⟨_, hinv, hro, hpad⟩ :=
          trackExec_support_invariants mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
            q₁ q₂ hB hmem
        let x₀ : Id ⊕ (Id × Epoch) := if mode then .inl id else .inr (id, ep)
        have hkf : KeyFree mode x₀ sk₂ ku₂ := by cases mode <;> simpa [x₀, KeyFree] using hkf0
        obtain ⟨tIdx, hgood⟩ := good_index_exists mode x₀ sk₂ ku₂ tr₂ hinv hkf hro
        rcases List.getElem_of_mem hhit with ⟨j, hj, hgj⟩
        let pIdx : Fin Q := ⟨j, lt_of_lt_of_le hj hpad⟩
        have hget : tr₂.padLog[pIdx.val]? =
            some (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) := by
          rw [List.getElem?_eq_getElem hj, hgj]
        refine (le_tsum _ tIdx).trans' ((le_tsum _ pIdx).trans'
          ((le_tsum _ x₀).trans' ?_))
        simp [x₀, hkf, hgood, hget]
      · rw [ite_eq_right hcond]
        exact zero_le
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]

/-- Type-2 pad-hitting probability is unchanged when switching tracker `mode` from `false` to
`true`. -/
public theorem trackExec_type2_mode_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (g₂ : G₂) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    (∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
      ProbComp.eval (revIbeTrackExec false g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
        q₁ q₂ B) w *
      match w with
      | none => 0
      | some (id, ep, sk₂, _, tr₂) =>
        open scoped Classical in
        if id ∉ sk₂ ∧ (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈
            tr₂.padLog then 1 else 0) =
    ∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
      ProbComp.eval (revIbeTrackExec true g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
        q₁ q₂ B) w *
      match w with
      | none => 0
      | some (id, ep, sk₂, _, tr₂) =>
        open scoped Classical in
        if id ∉ sk₂ ∧ (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈
            tr₂.padLog then 1 else 0 := by
  classical
  let f (w : Option (Id × Epoch × List Id × List (Id × Epoch) × List (Id × Epoch × G₁ × Gₜ))) :
      PMF Bool :=
    match w with
    | none => PMF.pure false
    | some (id, ep, sk₂, _, pad) =>
      PMF.pure (decide (id ∉ sk₂ ∧
        (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈ pad))
  have heq := congrFun (congrArg (fun μ => μ.bind f)
    (eval_trackExec_forget_ro_eq g₁ g₂ msk r a H0 tId tEp q₁ q₂ B).symm) true
  simp only [PMF.bind_map, PMF.bind_apply, Function.comp_def] at heq
  refine (tsum_congr fun w => ?_).trans (heq.trans (tsum_congr fun w => ?_))
  · cases w with
    | none => simp [f]
    | some p =>
      rcases p with ⟨_, _, _, _, _⟩
      simp [f, PMF.pure_apply]
  · cases w with
    | none => simp [f]
    | some p =>
      rcases p with ⟨_, _, _, _, _⟩
      simp [f, PMF.pure_apply]

/-- Splits pad-hitting on `revIbePatchGrp` across Type 1 (`mode = false`) and Type 2 (`mode = true`)
planting modes and indexes every hit by `(targetIdx, padIdx, x0)`. -/
public theorem trackExec_hit_split_modes [DecidableEq G₁] [DecidableEq Gₜ] {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (msk r : F) (a : Salt)
    (H0 : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (tId : Id → F) (tEp : Id × Epoch → F) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let Q := revIbeAdvQueries q₁ q₂ T
    ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ msk r a B
        (revIbePatchGrp g₂ a H0 tId tEp)) true ≤
      ∑' mode : Bool, ∑' targetIdx : Fin (Q + 1), ∑' padIdx : Fin Q, ∑' x₀ : Id ⊕ (Id × Epoch),
        ∑' w : Option (Id × Epoch × List Id × List (Id × Epoch) × RevIbeTrackState Id Epoch G₁ Gₜ),
          ProbComp.eval (revIbeTrackExec mode g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
            q₁ q₂ B) w *
          match w with
          | none => 0
          | some (id, ep, sk₂, ku₂, tr₂) =>
            let shared := r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)
            open scoped Classical in
            if (if mode then Sum.inl id else Sum.inr (id, ep)) = x₀ ∧
                KeyFree mode x₀ sk₂ ku₂ ∧ GoodTrackState x₀ targetIdx.val tr₂ ∧
                tr₂.padLog[padIdx.val]? = some (id, ep, r • g₁, shared) then 1 else 0 := by
  classical
  intro Q
  rw [eval_revIbeIdealHitBody_eq_track pair false g₁ g₂ q₁ q₂ msk r a H0 tId tEp B,
    ProbComp.eval_bind, PMF.bind_apply, tsum_bool]
  refine le_trans ?_ (add_le_add
    (by
      convert trackExec_mode_le_indexed pair false g₁ g₂ msk r a H0 tId tEp q₁ q₂ hB
      split_ifs <;> rfl)
    (by
      convert trackExec_mode_le_indexed pair true g₁ g₂ msk r a H0 tId tEp q₁ q₂ hB
      split_ifs <;> rfl))
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine le_trans ?_ (add_le_add le_rfl (le_of_eq (by
    convert trackExec_type2_mode_eq pair g₁ g₂ msk r a H0 tId tEp q₁ q₂ B)))
  rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  refine tsum_le_tsum fun w => ?_
  cases w with
  | none => simp [ProbComp.eval_pure]
  | some p =>
    rcases p with ⟨id, ep, sk₂, ku₂, tr₂⟩
    by_cases hmem : some (id, ep, sk₂, ku₂, tr₂) ∈
        (ProbComp.eval (revIbeTrackExec false g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0 tId tEp
          q₁ q₂ B)).support
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hadm := (trackExec_support_invariants false g₂ (msk • g₁) (msk • g₂) (r • g₁) a H0
        tId tEp q₁ q₂ hB hmem).1
      dsimp only
      by_cases hh : (id, ep, r • g₁, r • pair (msk • g₁) (tId id • g₂ + tEp (id, ep) • g₂)) ∈
          tr₂.padLog
      · rw [ProbComp.eval_pure, PMF.pure_apply, decide_eq_true hh]
        simp only [↓reduceIte, hh, and_true]
        by_cases hku : (id, ep) ∉ ku₂
        · simp [hku]
        · have hsk : id ∉ sk₂ := fun h => hadm ⟨h, not_not.mp hku⟩
          simp [hku, hsk]
      · rw [ProbComp.eval_pure, PMF.pure_apply, decide_eq_false hh]
        simp only [Bool.true_eq_false, ↓reduceIte, hh, and_false, add_zero, le_rfl]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
