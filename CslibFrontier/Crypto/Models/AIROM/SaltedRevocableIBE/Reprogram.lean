/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Internal.OracleAux
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Fresh-Salt Pad Reprogramming for Salted Revocable IBE

Internal proof module establishing the adaptive pad-reprogramming hop on any fresh salt `a`
(`forall tag, (a, tag) not in O.fixed`):

* `revIbeTargetCoord`: challenge pad coordinate for fixed `(msk, r, a, H, id, ep)`.
* `revIbeIdealHitBody`: ideal-challenge pad-hitting computation logging all RO queries across
  Phase 1 and Phase 2 and accepting iff `revIbeTargetCoord` appears in the combined log.
* `adv_realBody_randBody_le_idealHit`: on any fresh salt `a`, the distinguishing advantage between
  `saltedRevIbeRealBody` and `saltedRevIbeRandBody` is bounded by the acceptance probability of
  `revIbeIdealHitBody`.
* `eval_revIbeIdealHitBody_eq_zero_of_zero_queries`: when the adversary makes `T = 0` RO queries
  per round, `revIbeIdealHitBody` accepts with probability `0`, yielding an exact `0` advantage on
  every fresh salt.
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Ideal Pad-Hitting Computation and Adaptive Reprogramming Bound -/

section IdealHit

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

omit [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch] in
/-- Challenge pad coordinate `(a, .padHash id ep (r * g1) (r * pair (msk * g1) (Q_id + Q_ep)))`
for fixed `(msk, r, a, H, id, ep)`. -/
@[expose] public def revIbeTargetCoord (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (msk r : F) (a : Salt)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) (id : Id) (ep : Epoch) :
    RevIbeDomain Salt Id Epoch G₁ Gₜ :=
  let u := r • g₁
  let shared := r • pair (msk • g₁) ((H (a, .idHash id)).1 + (H (a, .epHash id ep)).1)
  (a, .padHash id ep u shared)

/-- Ideal-challenge pad-hitting computation for fixed `(msk, r, a, H)`: runs Phase 1 with
`runLog`, draws a uniform random challenge body `uPad` upon an admissible challenge `(id, ep)`,
runs Phase 2 with `runLog`, and accepts iff `revIbeTargetCoord` appears in the combined query log.
-/
@[expose] public noncomputable def revIbeIdealHitBody [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq Gₜ] (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) : ProbComp Bool := do
  let (out₁, log₁) ←
    (revIbePhase1Loop g₁ msk a B q₁ [] [] [] none .init).runLog fun x => pure (H x)
  match out₁ with
  | .halt _ => return false
  | .challenged id ep _ st' skLog kuLog revLog =>
    let uPad ← $ᵗ BitString mLen
    let (_, log₂) ←
      (revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
        (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x)
    let target := revIbeTargetCoord pair g₁ msk r a H id ep
    return (log₁ ++ log₂).any fun p => decide (p.1 = target)

private noncomputable def revIbeRealCont (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) :
    RevIbePhase1Out Id Epoch State Req → PMF Bool
  | .halt b => PMF.pure b
  | .challenged id ep req st' skLog kuLog revLog =>
    ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
      (.challenged ⟨r • g₁, sel req + (H (revIbeTargetCoord pair g₁ msk r a H id ep)).2⟩)).run
      fun x => pure (H x))

private theorem run_realBody_eq_runLog (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) :
    ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ msk r a B).run fun x => pure (H x)) =
      (ProbComp.eval ((revIbePhase1Loop g₁ msk a B q₁ [] [] [] none .init).runLog
        fun x => pure (H x))).bind fun z =>
          revIbeRealCont pair g₁ sel q₂ msk r a B H z.1 := by
  unfold saltedRevIbeRealBody
  rw [run_bind, ProbComp.eval_bind, ← map_fst_eval_runLog, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  dsimp only [Function.comp_def]
  cases z.1 with
  | halt b => simp [revIbeRealCont]
  | challenged id ep req st' skLog kuLog revLog =>
    simp [revIbeRealCont, revIbeTargetCoord]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem run_randBody_eq_runLog (g₁ : G₁) (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) :
    ProbComp.eval ((saltedRevIbeRandBody g₁ q₁ q₂ msk r a B).run fun x => pure (H x)) =
      (ProbComp.eval ((revIbePhase1Loop g₁ msk a B q₁ [] [] [] none .init).runLog
        fun x => pure (H x))).bind fun z =>
          match z.1 with
          | .halt b => PMF.pure b
          | .challenged id ep _ st' skLog kuLog revLog =>
            (PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
              ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
                (.challenged ⟨r • g₁, uPad⟩)).run fun x => pure (H x)) := by
  unfold saltedRevIbeRandBody
  rw [run_bind, ProbComp.eval_bind, ← map_fst_eval_runLog, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  dsimp only [Function.comp_def]
  cases z.1 with
  | halt b => simp
  | challenged id ep _ st' skLog kuLog revLog =>
    simp [ProbComp.eval_bind, ProbComp.eval_uniform]

private theorem adv_phase2_reprogram_le [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    [Fintype G₂]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (id : Id) (ep : Epoch) (req : Req) (st' : State)
    (skLog : List Id) (kuLog revLog : List (Id × Epoch))
    (log₁ : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen)) :
    let x₀ := revIbeTargetCoord pair g₁ msk r a H id ep
    (Game.advantage
      (if log₁.any (fun q => decide (q.1 = x₀)) then
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, sel req + (H x₀).2⟩)).run fun x => pure (H x))
      else
        (PMF.uniformOfFintype (RevIbeRange G₂ mLen)).bind fun y =>
          ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
            (.challenged ⟨r • g₁, sel req + y.2⟩)).run fun x => pure (Function.update H x₀ y x)))
      ((PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).run fun x => pure (H x))) : ℝ≥0∞) ≤
      ProbComp.eval (do
        let uPad ← $ᵗ BitString mLen
        let (_, log₂) ← (revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x)
        return (log₁ ++ log₂).any fun p => decide (p.1 = x₀)) true := by
  intro x₀
  by_cases hhit : log₁.any (fun q => decide (q.1 = x₀))
  · simp only [hhit, ↓reduceIte, List.any_append, Bool.true_or, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const, PMF.pure_apply_self]
    exact ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)
  · simp only [hhit, Bool.false_eq_true, ↓reduceIte, List.any_append, Bool.false_or,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hshift (g : BitString mLen → PMF Bool) :
        ((PMF.uniformOfFintype (BitString mLen)).bind g) =
        (PMF.uniformOfFintype (RevIbeRange G₂ mLen)).bind fun y => g (sel req + y.2) := by
      rw [← Probability.PMF.uniformOfFintype_bind_add_left (sel req),
        ← Probability.PMF.uniformOfFintype_prod_map_snd (α := G₂) (β := BitString mLen),
        PMF.bind_map]
      rfl
    rw [hshift, hshift]
    refine (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
    rw [PMF.bind_apply]
    refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
    have hclose := ProbOracleComp.closeTo_eval_run_of_agree_latch (fun x => pure (H x))
      (fun x => pure (Function.update H x₀ y x)) (fun x _ => decide (x = x₀))
      (revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
        (.challenged ⟨r • g₁, sel req + y.2⟩))
      fun q _ hq => by
        have hne : q ≠ x₀ := by simpa using hq
        simp [hne]
    rwa [Game.closeTo_iff_coe_advantage_le, Game.advantage_comm, PMF.map] at hclose

/-- **Adaptive Pad-Reprogramming Bound on Fresh Salts.** Whenever salt `a` has no fixed coordinate
in `O.fixed`, the `BF-ROM` distinguishing advantage between `saltedRevIbeRealBody` and
`saltedRevIbeRandBody` at `(msk, r, a)` is bounded by the pad-hitting probability of
`revIbeIdealHitBody`. -/
public theorem adv_realBody_randBody_le_idealHit [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq Gₜ] [Fintype Salt] [Fintype Id] [Fintype Epoch]
    [Fintype G₁] [Fintype G₂] [Fintype Gₜ] {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (hfresh : ∀ tag, (a, tag) ∉ O.fixed)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    (Game.advantage
      (O.toPMF.bind fun H =>
        ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ msk r a B).run fun x => pure (H x)))
      (O.toPMF.bind fun H =>
        ProbComp.eval ((saltedRevIbeRandBody g₁ q₁ q₂ msk r a B).run fun x => pure (H x))) :
      ℝ≥0∞) ≤
      (O.toPMF.bind fun H =>
        ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ msk r a B H)) true := by
  let S : Set (RevIbeDomain Salt Id Epoch G₁ Gₜ) :=
    {x | x.1 = a ∧ ∃ id ep u k, x.2 = .padHash id ep u k}
  let p₁ := revIbePhase1Loop g₁ msk a B q₁ [] [] [] none .init
  let f : (RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) →
      RevIbePhase1Out Id Epoch State Req → Option (RevIbeDomain Salt Id Epoch G₁ Gₜ)
    | _, .halt _ => none
    | H, .challenged id ep _ _ _ _ _ => some (revIbeTargetCoord pair g₁ msk r a H id ep)
  have hS : ∀ x ∈ S, x ∉ O.fixed := by
    rintro ⟨_, tag⟩ ⟨rfl, _⟩
    exact hfresh tag
  have hfS : ∀ H out x, f H out = some x → x ∈ S := by
    rintro H (_ | ⟨id, ep, _, _, _, _, _⟩) x hx
    · cases hx
    · cases Option.some.inj hx
      exact ⟨rfl, id, ep, _, _, rfl⟩
  have hf_indep : ∀ H out x y, x ∈ S → f (Function.update H x y) out = f H out := by
    rintro H (_ | ⟨id, ep, _, _, _, _, _⟩) ⟨_, tag⟩ y ⟨_, _, _, _, _, hx2⟩
    · rfl
    · have ht : tag = .padHash _ _ _ _ := hx2
      simp only [f, revIbeTargetCoord, ht]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
  simp_rw [run_realBody_eq_runLog, run_randBody_eq_runLog]
  rw [bind_runLog_resample_unqueried O p₁ S hS f hfS hf_indep
    (fun H out _ => revIbeRealCont pair g₁ sel q₂ msk r a B H out)]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun H => mul_le_mul_of_nonneg_left
    ((Game.coe_advantage_bind_le_tsum _ _ _).trans ?_) zero_le
  rw [revIbeIdealHitBody, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_le_tsum fun z => mul_le_mul_of_nonneg_left ?_ zero_le
  cases hz1 : z.1 with
  | halt b => simp [f, revIbeRealCont]
  | challenged id ep req st' skLog kuLog revLog =>
    have hfx (y : RevIbeRange G₂ mLen) :
        revIbeTargetCoord pair g₁ msk r a
          (Function.update H (revIbeTargetCoord pair g₁ msk r a H id ep) y) id ep =
        revIbeTargetCoord pair g₁ msk r a H id ep :=
      Option.some.inj (hf_indep H (.challenged id ep req st' skLog kuLog revLog)
        (revIbeTargetCoord pair g₁ msk r a H id ep) y ⟨rfl, id, ep, _, _, rfl⟩)
    simpa only [hz1, f, revIbeRealCont, hfx, Function.update_self] using
      adv_phase2_reprogram_le pair g₁ sel q₂ msk r a B H id ep req st' skLog kuLog revLog z.2

/-! ### Zero-Query (`T = 0`) Pad-Hit Vanishing -/

private def revIbePadCost {Salt Id Epoch G₁ Gₜ : Type} :
    RevIbeDomain Salt Id Epoch G₁ Gₜ → ℕ
  | (_, .padHash _ _ _ _) => 1
  | _ => 0

omit [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch] in
private theorem isPadCostBounded_of_zero {α : Type}
    {p : ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α}
    (hp : p.IsQueryBounded 0) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) revIbePadCost) p 0 :=
  hp.of_le fun
    | .inl _ => le_rfl
    | .inr (_, .padHash _ _ _ _) => le_rfl
    | .inr (_, .idHash _) => Nat.zero_le 1
    | .inr (_, .epHash _ _) => Nat.zero_le 1

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem isPadCostBounded_phase1 (g₁ : G₁) (msk : F) (a : Salt)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) revIbePadCost)
        (revIbePhase1Loop g₁ msk a B rem skLog kuLog revLog st rep) 0
  | 0, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase1Loop
    refine (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => ?_
    cases act with
    | challenge _ _ _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ 0
    | _ => exact .pure _ 0
  | rem' + 1, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase1Loop
    refine (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => ?_
    cases act with
    | guess _ => exact .pure _ 0
    | challenge _ _ _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ 0
    | extract id _ =>
      exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
        (Sum.inr (a, RevIbeTag.idHash id))).bind (m := 0) fun _ =>
          isPadCostBounded_phase1 g₁ msk a hB rem' _ _ _ _ _
    | keyUpdate id ep _ =>
      dsimp only
      split_ifs
      · exact isPadCostBounded_phase1 g₁ msk a hB rem' _ _ _ _ _
      · exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
          (Sum.inr (a, RevIbeTag.epHash id ep))).bind (m := 0) fun _ =>
            isPadCostBounded_phase1 g₁ msk a hB rem' _ _ _ _ _
    | revoke _ _ _ => exact isPadCostBounded_phase1 g₁ msk a hB rem' _ _ _ _ _

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem isPadCostBounded_phase2 (g₁ : G₁) (msk : F) (a : Salt)
    (chalId : Id) (chalEp : Epoch)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) revIbePadCost)
        (revIbePhase2Loop g₁ msk a chalId chalEp B rem skLog kuLog revLog st rep) 0
  | 0, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase2Loop
    exact (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => by
      cases act <;> exact .pure _ 0
  | rem' + 1, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase2Loop
    refine (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => ?_
    cases act with
    | guess _ | challenge _ _ _ _ => exact .pure _ 0
    | extract id _ =>
      dsimp only
      split_ifs
      · exact isPadCostBounded_phase2 g₁ msk a chalId chalEp hB rem' _ _ _ _ _
      · exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
          (Sum.inr (a, RevIbeTag.idHash id))).bind (m := 0) fun _ =>
            isPadCostBounded_phase2 g₁ msk a chalId chalEp hB rem' _ _ _ _ _
    | keyUpdate id ep _ =>
      dsimp only
      split_ifs
      · exact isPadCostBounded_phase2 g₁ msk a chalId chalEp hB rem' _ _ _ _ _
      · exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
          (Sum.inr (a, RevIbeTag.epHash id ep))).bind (m := 0) fun _ =>
            isPadCostBounded_phase2 g₁ msk a chalId chalEp hB rem' _ _ _ _ _
    | revoke _ _ _ => exact isPadCostBounded_phase2 g₁ msk a chalId chalEp hB rem' _ _ _ _ _

omit [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch] in
private theorem no_padHash_of_padCost_zero {α : Type}
    {A : ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) α}
    (hA : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) revIbePadCost) A 0)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    {z : α × List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen)}
    (hz : z ∈ (ProbComp.eval (A.runLog fun x => pure (H x))).support) :
    ∀ p ∈ z.2, revIbePadCost p.1 = 0 := by
  have hle := measure_runState_le hA
    (fun q log => (fun r => (r, log ++ [(q, r)])) <$> pure (H q))
    (fun log => (log.map (fun p => revIbePadCost p.1)).sum)
    (fun q log w hw => by
      simp only [StateT.run, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hw
      subst hw
      simp) [] z hz
  simp only [List.map_nil, List.sum_nil, zero_add, Nat.le_zero] at hle
  intro p hp
  exact Nat.eq_zero_of_le_zero (hle ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- At `T = 0` online random-oracle queries per round, `revIbeIdealHitBody` never queries any
`.padHash` coordinate and therefore has exact acceptance probability `0`. -/
public theorem eval_revIbeIdealHitBody_eq_zero_of_zero_queries
    [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) :
    ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ msk r a B H) true = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  unfold revIbeIdealHitBody at hmem
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨out₁, log₁⟩, h1, h2⟩
  cases out₁ with
  | halt _ => simp [ProbComp.eval_pure] at h2
  | challenged id ep _ st' skLog kuLog revLog =>
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
    rcases h2 with ⟨uPad, _, h3⟩
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h3
    rcases h3 with ⟨⟨_, log₂⟩, h4, h5⟩
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Bool.true_eq, List.any_eq_true,
      List.mem_append, decide_eq_true_eq] at h5
    rcases h5 with ⟨p, hp1 | hp2, heq⟩
    · have h0 := no_padHash_of_padCost_zero (isPadCostBounded_phase1 g₁ msk a hB q₁ [] [] [] none
        .init) H h1 p hp1
      simp [heq, revIbeTargetCoord, revIbePadCost] at h0
    · have h0 := no_padHash_of_padCost_zero (isPadCostBounded_phase2 g₁ msk a id ep hB q₂ skLog
        kuLog revLog (some st') _) H h4 p hp2
      simp [heq, revIbeTargetCoord, revIbePadCost] at h0

end IdealHit

end Cslib.Crypto.AIROM.SaltedRevocableIBE.Internal
