/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.RunState

/-!
# Internal Pre- and Post-Loop Log Helpers for Salted Key-Insulated PKE

Internal proof scaffolding shared by
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.HitOWF`
and not re-exported by the umbrella module. Provides seed-hit and preimage-extraction log
predicates plus update-equivalence lemmas for `kiPreLoop`, `kiPreLoopAt`, and `kiPostLoop`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp

/-- Boolean predicate checking whether a random-oracle log entry queries `(a, _, _, r)`. -/
@[expose] public def kiHitSeed {Salt K Period PKt R : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq R] (a : Salt) (r : R)
    (e : KIDomain Salt K Period PKt R × BitString kLen) : Bool :=
  match e.1 with
  | Sum.inr (a', _, _, r') => decide (a' = a ∧ r' = r)
  | Sum.inl _ => false

/-- `List.any` with an arbitrary `Decidable` instance for `a' = a /\ r' = r` matches `kiHitSeed`. -/
public theorem any_kiHitSeed_eq {Salt K Period PKt R : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq R] (a : Salt) (r : R)
    (d : ∀ (a' : Salt) (r' : R), Decidable (a' = a ∧ r' = r))
    (log : List (KIDomain Salt K Period PKt R × BitString kLen)) :
    (log.any fun e => match e.1 with
      | Sum.inr (a', _, _, r') => @decide (a' = a ∧ r' = r) (d a' r')
      | Sum.inl _ => false) = log.any (kiHitSeed a r) := by
  refine congrArg log.any (funext fun ⟨dom, _⟩ => ?_)
  cases dom with
  | inl _ => rfl
  | inr _ =>
    dsimp only [kiHitSeed]
    congr 1

/-- Log predicate checking whether a random-oracle query under salt `a` inverts `f pkStar` on
`y`. -/
public def kiFindPreimage {Salt K Period PKt R C : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq C] (f : PKt → R → C) (a : Salt) (pkStar : PKt) (y : C)
    (log : List (KIDomain Salt K Period PKt R × BitString kLen)) : Bool :=
  match log.findSome? fun (dom, _) => match dom with
    | Sum.inr (a', _, _, r') => if a' = a ∧ f pkStar r' = y then some r' else none
    | Sum.inl _ => none with
  | some r' => decide (f pkStar r' = y)
  | none => false

/-- Post-challenge preimage-extraction tail running `kiPostLoop` under a logged oracle. -/
@[expose] public noncomputable def kiPostInvertTail {Salt K Period PKt R C State Req : Type}
    {kLen mLen : ℕ}
    [DecidableEq Salt] [DecidableEq Period] [DecidableEq C]
    (g : Period → BitString kLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) (f : PKt → R → C) (t0 : Period) (pkStar : PKt)
    (r : R) (u : BitString mLen) (qRem : ℕ) (st : State) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool :=
  (simulateState logHandler
    (kiPostLoop (fun t => pure (g t)) B a pk t0 qRem
      (some (st, Sum.inr ⟨t0, f pkStar r, u⟩)))).run [] >>= fun (_, log) =>
    match log.findSome? fun (dom, _) => match dom with
      | Sum.inr (a', _, _, r') => if a' = a ∧ f pkStar r' = f pkStar r then some r' else none
      | Sum.inl _ => none with
    | some r' => pure (decide (f pkStar r' = f pkStar r))
    | none => pure false

/-- `kiFindPreimage` is equivalent to `List.any` over matching `(a, f pkStar r' = y)` queries. -/
public theorem kiFindPreimage_eq_any {Salt K Period PKt R C : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq C] (f : PKt → R → C) (a : Salt) (pkStar : PKt) (y : C)
    (log : List (KIDomain Salt K Period PKt R × BitString kLen)) :
    kiFindPreimage f a pkStar y log = log.any fun (dom, _) => match dom with
      | Sum.inr (a', _, _, r') => decide (a' = a ∧ f pkStar r' = y)
      | Sum.inl _ => false := by
  unfold kiFindPreimage
  cases hf : log.findSome? (fun (dom, _) => match dom with
    | Sum.inr (a', _, _, r') => if a' = a ∧ f pkStar r' = y then some r' else none
    | Sum.inl _ => none) with
  | some r' =>
    obtain ⟨_, ⟨dom, val⟩, _, hl, hres, _⟩ := List.findSome?_eq_some_iff.mp hf
    cases dom with
    | inl _ => simp at hres
    | inr p =>
      dsimp only at hres
      split_ifs at hres with hcond
      cases hres
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun _ => ⟨(Sum.inr p, val), by simp [hl], by simpa [decide_eq_true_eq] using hcond⟩,
        fun _ => hcond.2⟩
  | none =>
    symm
    refine List.any_eq_false.mpr fun ⟨dom, val⟩ hp h => ?_
    have hnone := List.findSome?_eq_none_iff.mp hf (dom, val) hp
    cases dom with
    | inl _ => simp at h
    | inr p =>
      obtain ⟨h1, h2⟩ := of_decide_eq_true h
      simp [h1, h2] at hnone

/-- Hitting the exact seed `r` under salt `a` implies `kiFindPreimage` succeeds on `f pkStar r`. -/
public theorem kiFindPreimage_eq_true_of_any_kiHitSeed {Salt K Period PKt R C : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq R] [DecidableEq C]
    (f : PKt → R → C) (a : Salt) (pkStar : PKt) (r : R)
    (log : List (KIDomain Salt K Period PKt R × BitString kLen))
    (hh : log.any (kiHitSeed a r) = true) :
    kiFindPreimage f a pkStar (f pkStar r) log = true := by
  rw [kiFindPreimage_eq_any]
  obtain ⟨⟨dom, val⟩, hmem, hhit⟩ := List.any_eq_true.mp hh
  cases dom with
  | inl _ => simp [kiHitSeed] at hhit
  | inr p =>
    obtain ⟨ha, hr⟩ := of_decide_eq_true hhit
    exact List.any_eq_true.mpr ⟨(Sum.inr p, val), hmem, by simp [ha, hr]⟩

/-- Evaluating the `findSome?` preimage-extraction branch equals `PMF.pure (kiFindPreimage ...)`. -/
public theorem eval_kiFindPreimage_eq {Salt K Period PKt R C : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq C]
    (f : PKt → R → C) (a : Salt) (pkStar : PKt) (y : C)
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (log : List (KIDomain Salt K Period PKt R × BitString kLen))
    {d : ∀ r', Decidable (f pkStar r' = y)}
    {c : ∀ (a' : Salt) (r' : R), Decidable (a' = a ∧ f pkStar r' = y)} :
    ProbComp.eval (((match log.findSome? fun x => match x.1 with
      | Sum.inr (a', _, _, r') => @ite _ (a' = a ∧ f pkStar r' = y) (c a' r') (some r') none
      | Sum.inl _ => none with
      | some r' => pure (@decide (f pkStar r' = y) (d r'))
      | none => pure false) :
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool).run
      fun x => pure (H x)) =
      PMF.pure (kiFindPreimage f a pkStar y log) := by
  unfold kiFindPreimage
  have hopt : ∀ (d₂ : ∀ r', Decidable (f pkStar r' = y)) (o₁ o₂ : Option R), o₁ = o₂ →
      ProbComp.eval (((match o₁ with
        | some r' => pure (@decide (f pkStar r' = y) (d r'))
        | none => pure false) :
        ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool).run
        fun x => pure (H x)) =
      PMF.pure (match o₂ with | some r' => @decide (f pkStar r' = y) (d₂ r') | none => false) := by
    intro d₂ o₁ o₂ ho
    subst ho
    cases o₁ with
    | none => simp [run_pure, ProbComp.eval_pure]
    | some r' =>
      simp only [run_pure, ProbComp.eval_pure]
      exact congrArg PMF.pure
        (congrArg (@decide (f pkStar r' = y)) (Subsingleton.elim (d r') (d₂ r')))
  apply hopt
  refine congrArg (List.findSome? · log) (funext fun ⟨dom, _⟩ => ?_)
  cases dom with
  | inl _ => rfl
  | inr p =>
    dsimp only
    by_cases h : p.1 = a ∧ f pkStar p.2.2.2 = y <;> simp [h]

private theorem eval_kiPreLoopAt_mem_corr
    {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ} [DecidableEq Period]
    (g : Period → BitString kLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) (t0 : Period)
    (H : KIDomain Salt K Period PKt R → BitString kLen) :
    ∀ (n : ℕ) (corr : Finset Period) (_hc : t0 ∈ corr)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      ((ProbComp.eval ((kiPreLoop (fun t => pure (g t)) B a pk n corr last).run
        fun x => pure (H x))).map fun res => match res with
          | Sum.inr (qRem, tStar, req, st) =>
            if tStar = t0 then some (qRem, req, st) else none
          | Sum.inl _ => none) = PMF.pure none := by
  intro n
  induction n with
  | zero =>
    intro corr hc _
    rw [kiPreLoop, run_bind, ProbComp.eval_bind, PMF.map_bind,
      ← PMF.bind_const (ProbComp.eval _) (PMF.pure none)]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | challenge t _ _ =>
      by_cases h1 : t ∈ corr
      · simp [h1, run_pure, ProbComp.eval_pure]
      · simp [h1, show t ≠ t0 from fun he => h1 (he ▸ hc), run_pure, ProbComp.eval_pure]
    | _ => simp [run_pure, ProbComp.eval_pure]
  | succ n' ih =>
    intro corr hc _
    rw [kiPreLoop, run_bind, ProbComp.eval_bind, PMF.map_bind,
      ← PMF.bind_const (ProbComp.eval _) (PMF.pure none)]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | guess _ => simp [run_pure, ProbComp.eval_pure]
    | challenge t _ _ =>
      by_cases h1 : t ∈ corr
      · simp [h1, run_pure, ProbComp.eval_pure]
      · simp [h1, show t ≠ t0 from fun he => h1 (he ▸ hc), run_pure, ProbComp.eval_pure]
    | corrupt t st =>
      simp only [pure_bind]
      exact ih (insert t corr) (Finset.mem_insert_of_mem hc) _

/-- Projecting `kiPreLoop` onto challenges at `t0 not in corr` matches `kiPreLoopAt`. -/
public theorem eval_kiPreLoopAt_not_mem_corr
    {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ} [DecidableEq Period]
    (g : Period → BitString kLen) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) (t0 : Period)
    (H : KIDomain Salt K Period PKt R → BitString kLen) :
    ∀ (n : ℕ) (corr : Finset Period) (_hc : t0 ∉ corr)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      ((ProbComp.eval ((kiPreLoop (fun t => pure (g t)) B a pk n corr last).run
        fun x => pure (H x))).map fun res => match res with
          | Sum.inr (qRem, tStar, req, st) =>
            if tStar = t0 then some (qRem, req, st) else none
          | Sum.inl _ => none) =
      (ProbComp.eval ((kiPreLoopAt g B a pk t0 n last).run fun x => pure (H x))).map
        fun res => match res with | Sum.inr p => some p | Sum.inl _ => none := by
  intro n
  induction n with
  | zero =>
    intro corr hc _
    rw [kiPreLoop, kiPreLoopAt, run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      PMF.map_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | challenge t _ _ =>
      by_cases h1 : t ∈ corr
      · simp [h1, show t ≠ t0 from fun he => hc (he ▸ h1), run_pure, ProbComp.eval_pure]
      · by_cases h2 : t = t0 <;> simp [h1, h2, hc, run_pure, ProbComp.eval_pure]
    | _ => simp [run_pure, ProbComp.eval_pure]
  | succ n' ih =>
    intro corr hc _
    rw [kiPreLoop, kiPreLoopAt, run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      PMF.map_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | guess _ => simp [run_pure, ProbComp.eval_pure]
    | challenge t _ _ =>
      by_cases h1 : t ∈ corr
      · simp [h1, show t ≠ t0 from fun he => hc (he ▸ h1), run_pure, ProbComp.eval_pure]
      · by_cases h2 : t = t0 <;> simp [h1, h2, hc, run_pure, ProbComp.eval_pure]
    | corrupt t st =>
      simp only [pure_bind]
      by_cases ht : t = t0
      · subst ht
        simp only [↓reduceIte, run_pure, ProbComp.eval_pure, PMF.map, PMF.pure_bind]
        exact eval_kiPreLoopAt_mem_corr g B a pk t H n' (insert t corr)
          (Finset.mem_insert_self _ _) _
      · simpa only [ht, ↓reduceIte] using
          ih (insert t corr) (by simp [hc, Ne.symm ht]) _

/-- `kiPreLoopAt` does not depend on the value of `g` at the target period `t0`. -/
public theorem run_kiPreLoopAt_update_eq
    {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ} [DecidableEq Period]
    (g : Period → BitString kLen) (sStar : BitString kLen)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) (t0 : Period)
    (H : KIDomain Salt K Period PKt R → BitString kLen) :
    ∀ (n : ℕ) (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      (kiPreLoopAt g B a pk t0 n last).run (fun x => pure (H x)) =
        (kiPreLoopAt (Function.update g t0 sStar) B a pk t0 n last).run (fun x => pure (H x))
  | 0, _ => by rw [kiPreLoopAt, kiPreLoopAt]
  | n' + 1, _ => by
    rw [kiPreLoopAt, kiPreLoopAt, run_bind, run_bind]
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | guess _ => rfl
    | challenge _ _ _ => rfl
    | corrupt t st =>
      dsimp only
      split_ifs with ht
      · rfl
      · simp [Function.update_of_ne ht, run_kiPreLoopAt_update_eq g sStar B a pk t0 H n']

/-- `kiPostLoop` under a logging handler does not depend on the value of `g` at `t0`. -/
public theorem runState_kiPostLoop_update_eq
    {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ} [DecidableEq Period]
    (g : Period → BitString kLen) (sStar : BitString kLen)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) (t0 : Period)
    (H : KIDomain Salt K Period PKt R → BitString kLen) :
    ∀ (n : ℕ) (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen)))
      (l₀ : List (KIDomain Salt K Period PKt R × BitString kLen)),
      ((kiPostLoop (fun t => pure (g t)) B a pk t0 n last).runState
        fun q seen => (fun reply => (reply, seen ++ [(q, reply)])) <$> pure (H q)).run l₀ =
        ((kiPostLoop (fun t => pure (Function.update g t0 sStar t)) B a pk t0 n last).runState
          fun q seen => (fun reply => (reply, seen ++ [(q, reply)])) <$> pure (H q)).run l₀
  | 0, _, _ => by rw [kiPostLoop, kiPostLoop]
  | n' + 1, _, _ => by
    rw [kiPostLoop, kiPostLoop, runState_bind, runState_bind, StateT.run_bind, StateT.run_bind]
    refine congrArg (_ >>= ·) (funext fun z => ?_)
    cases z.1 with
    | guess _ => rfl
    | challenge _ _ _ => rfl
    | corrupt t st =>
      dsimp only
      split_ifs with ht
      · exact runState_kiPostLoop_update_eq g sStar B a pk t0 H n' _ _
      · rw [Function.update_of_ne ht]
        exact runState_kiPostLoop_update_eq g sStar B a pk t0 H n' _ _

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
