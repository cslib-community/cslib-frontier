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
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Fresh-Salt Pad Reprogramming for Salted Revocable IBE

Internal proof module establishing the adaptive pad-reprogramming hop on any fresh salt `a`
(`forall tag, (a, tag) not in O.fixed`):

* `revIbeIdealHitBody`: ideal-challenge pad-hitting computation logging all RO queries across
  Phase 1 and Phase 2 and accepting iff the challenge pad coordinate
  `(a, .padHash id ep (r * g1) (r * pair (msk * g1) (Q_id + Q_ep)))` appears in the combined log.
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

/-! ### Generic Single-Point Reprogramming and Run-Log Helpers -/

section GenericReprogram

private theorem eval_run_update_sub_le {D R : Type} [DecidableEq D]
    (prog : ProbOracleComp (fun _ : D => R) Bool) (H : D → R) (x₀ : D) (y : R) :
    (Game.advantage
      (ProbComp.eval (prog.run fun x => pure (Function.update H x₀ y x)))
      (ProbComp.eval (prog.run fun x => pure (H x))) : ℝ≥0∞) ≤
      ((ProbComp.eval (prog.runLog fun x => pure (H x))).map
        fun z => z.2.any fun p => decide (p.1 = x₀)) true := by
  let bad : D → R → Bool := fun x _ => decide (x = x₀)
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun x => PMF.pure (H x))
    (fun x => PMF.pure (Function.update H x₀ y x)) bad fun x _ hx => by
      have hne : x ≠ x₀ := fun h => by simp [bad, h] at hx
      simp [hne]).closeTo_run prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun x => PMF.pure (H x)) = fun x => ProbComp.eval (pure (H x)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun x => pure (H x)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

variable {D R α : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]

private theorem tsum_split_unqueried {P : ℕ} (O : BitFixingOracle D R P)
    (p : ProbOracleComp (fun _ : D => R) α) (f : (D → R) → α → D)
    (kHit F : (D → R) → α × List (D × R) → ℝ≥0∞) :
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if z.2.any (fun q => decide (q.1 = f H z.1)) then kHit H z else F H z)) =
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if z.2.any (fun q => decide (q.1 = f H z.1)) then kHit H z else 0)) +
    ∑' x₀ : D, ∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if f H z.1 = x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then F H z else 0) := by
  have hpt (H : D → R) (z : α × List (D × R)) :
      (if z.2.any (fun q => decide (q.1 = f H z.1)) then kHit H z else F H z) =
      (if z.2.any (fun q => decide (q.1 = f H z.1)) then kHit H z else 0) +
        ∑' x₀ : D, if f H z.1 = x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then F H z else 0 := by
    rw [tsum_eq_single (f H z.1)]
    · cases z.2.any (fun q => decide (q.1 = f H z.1)) <;> simp
    · intro x₀ hne
      simp [Ne.symm hne]
  have hadd {ι : Type} (u v : ι → ℝ≥0∞) : (∑' i, (u i + v i)) = (∑' i, u i) + ∑' i, v i :=
    CompleteLattice.summable.tsum_add CompleteLattice.summable
  simp_rw [hpt, mul_add, hadd, mul_add, hadd]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  refine (tsum_congr fun H => ?_).trans tsum_comm
  rw [tsum_comm]

private theorem tsum_unqueried_fiber_resample {P : ℕ} (O : BitFixingOracle D R P)
    (p : ProbOracleComp (fun _ : D => R) α) (S : Set D) (hS : ∀ x ∈ S, x ∉ O.fixed)
    (f : (D → R) → α → D) (hf_indep : ∀ H v x y, x ∈ S → f (Function.update H x y) v = f H v)
    (k : (D → R) → α → List (D × R) → PMF Bool) (b : Bool) (x₀ : D) (hx₀ : x₀ ∈ S) :
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if f H z.1 = x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then k H z.1 z.2 b else 0)) =
    (∑' H, O.toPMF H * ∑' z, ProbComp.eval (p.runLog fun x => pure (H x)) z *
      (if f H z.1 = x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then
        ((PMF.uniformOfFintype R).bind fun y => k (Function.update H (f H z.1) y) z.1 z.2) b
      else 0)) := by
  classical
  conv_lhs => rw [← O.toPMF_bind_update_uniform (hS x₀ hx₀)]
  simp only [PMF.bind_apply, PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun H => ?_
  trans (O.toPMF H * ∑' y : R, PMF.uniformOfFintype R y *
      ∑' z, ProbComp.eval (p.runLog fun x => pure (Function.update H x₀ y x)) z *
        if f (Function.update H x₀ y) z.1 = x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀)) then
          k (Function.update H x₀ y) z.1 z.2 b
        else 0)
  · simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    congr 1
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    rw [tsum_eq_single (Function.update H x₀ y)]
    · simp
    · intro H' hne
      simp [hne]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun z => ?_
  by_cases hc : f H z.1 = x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀))
  · rcases hc with ⟨hfx, hnot⟩
    have hagree (y : R) :
        ProbComp.eval (p.runLog fun x => pure (Function.update H x₀ y x)) z =
          ProbComp.eval (p.runLog fun x => pure (H x)) z :=
      ProbOracleComp.eval_runLog_apply_eq_of_agree (bad := fun q => q = x₀)
        (fun q hq => by simp [hq]) p fun q hq heq => by
          simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hnot
          exact hnot q hq heq
    simp only [hf_indep H z.1 x₀ _ hx₀, hfx, hnot, and_self, ↓reduceIte, hagree,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => by ring
  · have hzero (y : R) :
        ¬ (f (Function.update H x₀ y) z.1 = x₀ ∧ !z.2.any (fun q => decide (q.1 = x₀))) := by
      simpa [hf_indep H z.1 x₀ y hx₀] using hc
    simp only [hc, hzero, ↓reduceIte, mul_zero, tsum_zero]

private theorem tsum_bind_unqueried_resample {P : ℕ} (O : BitFixingOracle D R P)
    (p : ProbOracleComp (fun _ : D => R) α) (S : Set D) (hS : ∀ x ∈ S, x ∉ O.fixed)
    (f : (D → R) → α → D) (hfS : ∀ H v, f H v ∈ S)
    (hf_indep : ∀ H v x y, x ∈ S → f (Function.update H x y) v = f H v)
    (k : (D → R) → α → List (D × R) → PMF Bool) :
    (O.toPMF.bind fun H => (ProbComp.eval (p.runLog fun x => pure (H x))).bind fun z =>
      if z.2.any (fun q => decide (q.1 = f H z.1)) then k H z.1 z.2
      else k H z.1 z.2) =
    (O.toPMF.bind fun H => (ProbComp.eval (p.runLog fun x => pure (H x))).bind fun z =>
      if z.2.any (fun q => decide (q.1 = f H z.1)) then k H z.1 z.2
      else (PMF.uniformOfFintype R).bind fun y => k (Function.update H (f H z.1) y) z.1 z.2) := by
  ext b
  simp only [PMF.bind_apply, apply_ite (fun (m : PMF Bool) => m b)]
  rw [tsum_split_unqueried O p f (fun H z => k H z.1 z.2 b) (fun H z => k H z.1 z.2 b),
    tsum_split_unqueried O p f (fun H z => k H z.1 z.2 b)
      (fun H z => ∑' y : R, PMF.uniformOfFintype R y * k (Function.update H (f H z.1) y) z.1 z.2 b)]
  congr 1
  refine tsum_congr fun x₀ => ?_
  by_cases hx₀ : x₀ ∈ S
  · simpa only [PMF.bind_apply] using
      tsum_unqueried_fiber_resample O p S hS f hf_indep k b x₀ hx₀
  · have hzero (H : D → R) (z : α × List (D × R)) : f H z.1 ≠ x₀ := fun h => hx₀ (h ▸ hfS H z.1)
    simp [hzero]

end GenericReprogram

/-! ### Ideal Pad-Hitting Computation and Adaptive Reprogramming Bound -/

section IdealHit

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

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

private theorem run_realBody_eq_runLog (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen) :
    ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ msk r a B).run fun x => pure (H x)) =
      (ProbComp.eval ((revIbePhase1Loop g₁ msk a B q₁ [] [] [] none .init).runLog
        fun x => pure (H x))).bind fun z =>
          match z.1 with
          | .halt b => PMF.pure b
          | .challenged id ep req st' skLog kuLog revLog =>
            let pad := (H (revIbeTargetCoord pair g₁ msk r a H id ep)).2
            ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
              (.challenged ⟨r • g₁, sel req + pad⟩)).run fun x => pure (H x)) := by
  unfold saltedRevIbeRealBody
  rw [run_bind, ProbComp.eval_bind, ← map_fst_eval_runLog, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  dsimp only [Function.comp_def]
  cases z.1 with
  | halt b => simp
  | challenged id ep req st' skLog kuLog revLog =>
    simp [revIbeTargetCoord]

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

/-- Phase 2 pad-reprogramming inequality on an unqueried challenge pad coordinate. -/
public theorem phase2_unqueried_adv_le [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    [Fintype G₂]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (id : Id) (ep : Epoch) (req : Req) (st' : State)
    (skLog : List Id) (kuLog revLog : List (Id × Epoch)) :
    let x₀ := revIbeTargetCoord pair g₁ msk r a H id ep
    (Game.advantage
      ((PMF.uniformOfFintype (RevIbeRange G₂ mLen)).bind fun y =>
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, sel req + y.2⟩)).run fun x => pure (Function.update H x₀ y x)))
      ((PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).run fun x => pure (H x))) : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        (ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x))).map
            fun w => w.2.any fun p => decide (p.1 = x₀)) true := by
  intro x₀
  have hunif :
      ((PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).run fun x => pure (H x))) =
      ((PMF.uniformOfFintype (RevIbeRange G₂ mLen)).bind fun y =>
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, sel req + y.2⟩)).run fun x => pure (H x))) := by
    rw [← Probability.PMF.uniformOfFintype_bind_add_left (sel req),
      ← Probability.PMF.uniformOfFintype_prod_map_snd (α := G₂) (β := BitString mLen),
      PMF.bind_map]
    rfl
  have hhit :
      ((PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        (ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x))).map
            fun w => w.2.any fun p => decide (p.1 = x₀)) =
      ((PMF.uniformOfFintype (RevIbeRange G₂ mLen)).bind fun y =>
        (ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, sel req + y.2⟩)).runLog fun x => pure (H x))).map
            fun w => w.2.any fun p => decide (p.1 = x₀)) := by
    rw [← Probability.PMF.uniformOfFintype_bind_add_left (sel req),
      ← Probability.PMF.uniformOfFintype_prod_map_snd (α := G₂) (β := BitString mLen),
      PMF.bind_map]
    rfl
  rw [hunif, hhit]
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply]
  exact tsum_le_tsum fun y => mul_le_mul_of_nonneg_left
    (eval_run_update_sub_le _ H x₀ y) zero_le

/-- Pointwise Phase-2 reprogramming bound splitting on whether `log1` already queried `x0`. -/
public theorem adv_realBody_randBody_pointwise_le [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq Gₜ] [Fintype G₂]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (id : Id) (ep : Epoch) (req : Req) (st' : State)
    (skLog : List Id) (kuLog revLog : List (Id × Epoch))
    (log₁ : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen)) :
    let x₀ := revIbeTargetCoord pair g₁ msk r a H id ep
    let lhs : Game :=
      if log₁.any (fun q => decide (q.1 = x₀)) then
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, sel req + (H x₀).2⟩)).run fun x => pure (H x))
      else
        (PMF.uniformOfFintype (RevIbeRange G₂ mLen)).bind fun y =>
          ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
            (.challenged ⟨r • g₁, sel req + y.2⟩)).run fun x => pure (Function.update H x₀ y x))
    let rhs : Game :=
      (PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).run fun x => pure (H x))
    (Game.advantage lhs rhs : ℝ≥0∞) ≤
      ProbComp.eval (do
        let uPad ← $ᵗ BitString mLen
        let (_, log₂) ← (revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x)
        return (log₁ ++ log₂).any fun p => decide (p.1 = x₀)) true := by
  intro x₀ lhs rhs
  dsimp only [lhs, rhs]
  by_cases hhit : log₁.any (fun q => decide (q.1 = x₀))
  · rw [ite_eq_left hhit]
    have h1 : ProbComp.eval (do
        let uPad ← $ᵗ BitString mLen
        let (_, log₂) ← (revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x)
        return (log₁ ++ log₂).any fun p => decide (p.1 = x₀)) = PMF.pure true := by
      simp only [List.any_append, hhit, Bool.true_or, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_const]
    rw [h1, PMF.pure_apply_self]
    exact ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)
  · rw [ite_eq_right hhit]
    have hlog2 : ProbComp.eval (do
        let uPad ← $ᵗ BitString mLen
        let (_, log₂) ← (revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x)
        return (log₁ ++ log₂).any fun p => decide (p.1 = x₀)) =
      (PMF.uniformOfFintype (BitString mLen)).bind fun uPad =>
        (ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, uPad⟩)).runLog fun x => pure (H x))).map fun w =>
            w.2.any fun p => decide (p.1 = x₀) := by
      simp only [List.any_append, hhit, Bool.false_or, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map]
      rfl
    rw [hlog2]
    exact phase2_unqueried_adv_le pair g₁ sel q₂ msk r a B H id ep req st' skLog kuLog revLog

/-- Adaptive pad-reprogramming bound on fresh salts when `Id` and `Epoch` are nonempty. -/
public theorem adv_realBody_randBody_le_idealHit_of_nonempty [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq Gₜ] [Fintype Salt] [Fintype Id] [Nonempty Id] [Fintype Epoch] [Nonempty Epoch]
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
      RevIbePhase1Out Id Epoch State Req → RevIbeDomain Salt Id Epoch G₁ Gₜ
    | _, .halt _ => (a, .padHash (Classical.arbitrary Id) (Classical.arbitrary Epoch) 0 0)
    | H, .challenged id ep _ _ _ _ _ => revIbeTargetCoord pair g₁ msk r a H id ep
  let kReal (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
      (out : RevIbePhase1Out Id Epoch State Req)
      (_ : List (RevIbeDomain Salt Id Epoch G₁ Gₜ × RevIbeRange G₂ mLen)) : PMF Bool :=
    match out with
    | .halt b => PMF.pure b
    | .challenged id ep req st' skLog kuLog revLog =>
      ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
        (.challenged ⟨r • g₁, sel req + (H (revIbeTargetCoord pair g₁ msk r a H id ep)).2⟩)).run
        fun x => pure (H x))
  have hS : ∀ x ∈ S, x ∉ O.fixed := fun ⟨a', tag⟩ ⟨hx, _⟩ => by
    have h' : a' = a := hx
    exact h'.symm ▸ hfresh tag
  have hfS : ∀ H out, f H out ∈ S := fun _ out => by cases out <;> exact ⟨rfl, _, _, _, _, rfl⟩
  have hf_indep : ∀ H out x y, x ∈ S → f (Function.update H x y) out = f H out := by
    rintro H (_ | ⟨id, ep, _, _, _, _, _⟩) ⟨_, tag⟩ y ⟨_, _, _, _, _, hx2⟩
    · rfl
    · have ht : tag = .padHash _ _ _ _ := hx2
      simp only [f, revIbeTargetCoord, ht]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
  have hreal : (O.toPMF.bind fun H =>
      ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ msk r a B).run fun x => pure (H x))) =
      O.toPMF.bind fun H => (ProbComp.eval (p₁.runLog fun x => pure (H x))).bind fun z =>
        if z.2.any (fun q => decide (q.1 = f H z.1)) then kReal H z.1 z.2
        else (PMF.uniformOfFintype (RevIbeRange G₂ mLen)).bind fun y =>
          kReal (Function.update H (f H z.1) y) z.1 z.2 := by
    refine (congrArg (PMF.bind O.toPMF) (funext fun H => ?_)).trans
      (tsum_bind_unqueried_resample O p₁ S hS f hfS hf_indep kReal)
    rw [run_realBody_eq_runLog]
    exact congrArg (PMF.bind _) (funext fun z => by simp [kReal])
  rw [hreal]
  simp_rw [run_randBody_eq_runLog]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun H => mul_le_mul_of_nonneg_left
    ((Game.coe_advantage_bind_le_tsum _ _ _).trans ?_) zero_le
  rw [revIbeIdealHitBody, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_le_tsum fun z => mul_le_mul_of_nonneg_left ?_ zero_le
  cases hz1 : z.1 with
  | halt b => simp [kReal, PMF.bind_const]
  | challenged id ep req st' skLog kuLog revLog =>
    have hupd (y : RevIbeRange G₂ mLen) :
        kReal (Function.update H (revIbeTargetCoord pair g₁ msk r a H id ep) y)
          (.challenged id ep req st' skLog kuLog revLog) z.2 =
        ProbComp.eval ((revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
          (.challenged ⟨r • g₁, sel req + y.2⟩)).run fun x =>
            pure (Function.update H (revIbeTargetCoord pair g₁ msk r a H id ep) y x)) := by
      have hfx := hf_indep H (.challenged id ep req st' skLog kuLog revLog)
        (revIbeTargetCoord pair g₁ msk r a H id ep) y ⟨rfl, id, ep, _, _, rfl⟩
      simp only [kReal, f] at hfx ⊢
      rw [hfx, Function.update_self]
    simpa only [f, kReal, hupd, hz1] using
      adv_realBody_randBody_pointwise_le pair g₁ sel q₂ msk r a B H id ep req st' skLog kuLog
        revLog z.2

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
  by_cases hne : Nonempty Id ∧ Nonempty Epoch
  · rcases hne with ⟨hId, hEp⟩
    exact adv_realBody_randBody_le_idealHit_of_nonempty O pair g₁ sel q₁ q₂ msk r a hfresh B
  · have heq : (O.toPMF.bind fun H =>
        ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ msk r a B).run
          fun x => pure (H x))) =
        (O.toPMF.bind fun H =>
          ProbComp.eval ((saltedRevIbeRandBody g₁ q₁ q₂ msk r a B).run
            fun x => pure (H x))) := by
      refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
      rw [run_realBody_eq_runLog, run_randBody_eq_runLog]
      refine congrArg (PMF.bind _) (funext fun z => ?_)
      cases h : z.1 with
      | halt b => rfl
      | challenged id ep _ _ _ _ _ => exact absurd ⟨⟨id⟩, ⟨ep⟩⟩ hne
    rw [heq, Game.advantage_self]
    exact bot_le

/-! ### Zero-Query (`T = 0`) Pad-Hit Vanishing -/

/-- Query cost counting `.padHash` queries only. -/
@[expose] public def revIbePadCost {Salt Id Epoch G₁ Gₜ : Type} :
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
/-- At `T = 0` online queries per round, `revIbePhase1Loop` makes zero `.padHash` queries. -/
public theorem isPadCostBounded_phase1 (g₁ : G₁) (msk : F) (a : Salt)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) revIbePadCost)
        (revIbePhase1Loop g₁ msk a B rem skLog kuLog revLog st rep) 0 := by
  intro rem
  induction rem with
  | zero =>
    intro skLog kuLog revLog st rep
    unfold revIbePhase1Loop
    refine (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => ?_
    cases act with
    | challenge _ _ _ _ => dsimp only; split_ifs <;> exact .pure _ 0
    | _ => exact .pure _ 0
  | succ rem' ih =>
    intro skLog kuLog revLog st rep
    unfold revIbePhase1Loop
    refine (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => ?_
    cases act with
    | guess _ => exact .pure _ 0
    | challenge _ _ _ _ => dsimp only; split_ifs <;> exact .pure _ 0
    | extract id st' =>
      exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
        (Sum.inr (a, RevIbeTag.idHash id))).bind (m := 0) fun _ => ih _ _ _ _ _
    | keyUpdate id ep st' =>
      dsimp only
      split_ifs
      · exact ih _ _ _ _ _
      · exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
          (Sum.inr (a, RevIbeTag.epHash id ep))).bind (m := 0) fun _ => ih _ _ _ _ _
    | revoke _ _ _ => exact ih _ _ _ _ _

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- At `T = 0` online queries per round, `revIbePhase2Loop` makes zero `.padHash` queries. -/
public theorem isPadCostBounded_phase2 (g₁ : G₁) (msk : F) (a : Salt)
    (chalId : Id) (chalEp : Epoch)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) revIbePadCost)
        (revIbePhase2Loop g₁ msk a chalId chalEp B rem skLog kuLog revLog st rep) 0 := by
  intro rem
  induction rem with
  | zero =>
    intro skLog kuLog revLog st rep
    unfold revIbePhase2Loop
    exact (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => by
      cases act <;> exact .pure _ 0
  | succ rem' ih =>
    intro skLog kuLog revLog st rep
    unfold revIbePhase2Loop
    refine (isPadCostBounded_of_zero (hB _)).bind (m := 0) fun act => ?_
    cases act with
    | guess _ | challenge _ _ _ _ => exact .pure _ 0
    | extract id st' =>
      dsimp only
      split_ifs
      · exact ih _ _ _ _ _
      · exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
          (Sum.inr (a, RevIbeTag.idHash id))).bind (m := 0) fun _ => ih _ _ _ _ _
    | keyUpdate id ep st' =>
      dsimp only
      split_ifs
      · exact ih _ _ _ _ _
      · exact (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) revIbePadCost)
          (Sum.inr (a, RevIbeTag.epHash id ep))).bind (m := 0) fun _ => ih _ _ _ _ _
    | revoke _ _ _ => exact ih _ _ _ _ _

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
  have hmem : revIbePadCost p.1 ∈ z.2.map (fun q => revIbePadCost q.1) :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  exact Nat.eq_zero_of_le_zero (hle ▸ List.le_sum_of_mem hmem)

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
