/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Hybrid
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Lazy-Table Nonce-Collision Bound for Salted Updatable Encryption

Internal helper module (imported privately by
`CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndCpa`, not re-exported by the umbrella)
bounding the distinguishing advantage between `ueCpaHybridExp` (with decoupled uniform pads on
`ueComponent tokSet eStar`) and `ueCpaIdealExp` by `q ^ 2 / |N|`.
-/

namespace Cslib.Crypto.AIROM.SaltedUpdatableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-! ### Private Lazy Uniform Table Helpers -/

private noncomputable def evalUnifTable {α : Type} [Fintype α] [DecidableEq α] {mLen : ℕ}
    (tbl : α → Option (BitString mLen)) : PMF (α → BitString mLen) :=
  (PMF.uniformOfFintype (α → BitString mLen)).bind fun g =>
    PMF.pure fun x => (tbl x).getD (g x)

private theorem evalUnifTable_none {α : Type} [Fintype α] [DecidableEq α] {mLen : ℕ} :
    evalUnifTable (mLen := mLen) (fun _ : α => none) =
      PMF.uniformOfFintype (α → BitString mLen) := by
  simp only [evalUnifTable, Option.getD_none]
  exact PMF.bind_pure _

private theorem evalUnifTable_bind_read {α β : Type} [Fintype α] [DecidableEq α] {mLen : ℕ}
    (tbl : α → Option (BitString mLen)) (x₀ : α)
    (k : BitString mLen → (α → BitString mLen) → PMF β) :
    (evalUnifTable tbl).bind (fun f => k (f x₀) f) =
      match tbl x₀ with
      | some v => (evalUnifTable tbl).bind (fun f => k v f)
      | none => (PMF.uniformOfFintype (BitString mLen)).bind fun v =>
          (evalUnifTable (Function.update tbl x₀ (some v))).bind (fun f => k v f) := by
  cases hx : tbl x₀ with
  | some v =>
    simp only [evalUnifTable, PMF.bind_bind]
    exact congrArg _ (funext fun g => by simp [PMF.pure_bind, hx])
  | none =>
    have hsplit := (Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
      (p := fun _ : α → BitString mLen => x₀) (fun _ _ => rfl)
      (fun g => k ((tbl x₀).getD (g x₀)) (fun x => (tbl x).getD (g x)))).symm
    simp only [evalUnifTable, PMF.bind_bind, PMF.pure_bind]
    rw [hsplit, PMF.bind_comm]
    refine congrArg _ (funext fun v => congrArg _ (funext fun g => ?_))
    have hfun : (fun x => (tbl x).getD (Function.update g x₀ v x)) =
        fun x => (Function.update tbl x₀ (some v) x).getD (g x) := by
      funext x
      by_cases hxx : x = x₀
      · subst hxx
        simp [hx]
      · simp [Function.update_of_ne hxx]
    rw [show (tbl x₀).getD (Function.update g x₀ v x₀) = v by simp [hx], hfun]

private theorem evalUnifTable_shift_step {α : Type} [Fintype α] [DecidableEq α] {mLen : ℕ}
    (tbl : α → Option (BitString mLen)) (x₀ : α) (shift : BitString mLen) (hx : tbl x₀ = none)
    (kR : BitString mLen → (α → BitString mLen) → PMF (Bool × Bool))
    (kI : BitString mLen → PMF (Bool × Bool)) (b : Bool)
    (hih : ∀ v : BitString mLen,
      ((evalUnifTable (Function.update tbl x₀ (some v))).bind (kR (shift + v))) (b, false) =
        kI (shift + v) (b, false)) :
    ((evalUnifTable tbl).bind fun f => kR (shift + f x₀) f) (b, false) =
      ((PMF.uniformOfFintype (BitString mLen)).bind kI) (b, false) := by
  rw [evalUnifTable_bind_read tbl x₀ (fun v f => kR (shift + v) f), hx]
  dsimp only
  simp_rw [PMF.bind_apply (p := PMF.uniformOfFintype (BitString mLen)), hih]
  change ((PMF.uniformOfFintype (BitString mLen)).bind fun v => kI (Equiv.addLeft shift v))
      (b, false) = _
  rw [Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft shift), PMF.bind_apply]

private theorem tbl_upd_inv {α N : Type} [DecidableEq α] [DecidableEq N] {mLen : ℕ}
    (t : α × N → Option (BitString mLen)) (s : Finset N)
    (hi : ∀ x, (t x).isSome → x.2 ∈ s) (x₀ : α × N) (v : BitString mLen) :
    ∀ x, (Function.update t x₀ (some v) x).isSome → x.2 ∈ insert x₀.2 s := by
  intro x hx
  by_cases hxx : x = x₀
  · subst hxx
    simp
  · rw [Function.update_of_ne hxx] at hx
    exact Finset.mem_insert_of_mem (hi x hx)

private theorem tbl_none_of {α N : Type} {mLen : ℕ}
    (t : α × N → Option (BitString mLen)) (s : Finset N)
    (hi : ∀ x, (t x).isSome → x.2 ∈ s) (x₀ : α × N) (hn : x₀.2 ∉ s) : t x₀ = none := by
  cases hx : t x₀ with
  | none => rfl
  | some _ => exact absurd (hi x₀ (by simp [hx])) hn

section LazyCollision

variable {Salt K N State : Type} {E mLen : ℕ}
  [Fintype N] [Nonempty N] [DecidableEq N]

private noncomputable def ueCpaRealBadLoop
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (f : Fin E × N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ℕ → Finset N → Bool → Option (State × UECpaReply N mLen) →
      ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) (Bool × Bool)
  | rem, seen, bad, last => do
    match ← B ⟨a, fun e => ks e.val, last⟩ with
    | .guess b => return (b, bad)
    | .query req st =>
      match rem with
      | 0 => return (false, bad)
      | rem' + 1 =>
        match req with
        | .enc e m =>
          let r ← ProbOracleComp.sample ($ᵗ N)
          if e ∈ U then
            ueCpaRealBadLoop corrupt tokSet U a ks f B rem' (insert r seen)
              (bad || decide (r ∈ seen)) (some (st, .enc ⟨r, m + f (e, r)⟩))
          else
            let ct ← ueEncM a (ks e) r m
            ueCpaRealBadLoop corrupt tokSet U a ks f B rem' seen bad (some (st, .enc ct))
        | .upd e₁ e₂ r₁ =>
          if (e₁, e₂) ∈ tokSet then
            let r₂ ← ProbOracleComp.sample ($ᵗ N)
            if e₁ ∈ U then
              let seen₁ := insert r₁ seen
              ueCpaRealBadLoop corrupt tokSet U a ks f B rem' (insert r₂ seen₁)
                (bad || decide (r₂ ∈ seen₁))
                (some (st, .upd (some ⟨r₂, f (e₁, r₁) + f (e₂, r₂)⟩)))
            else
              let tok ← ueTokGenM a (ks e₁) (ks e₂) r₁ r₂
              ueCpaRealBadLoop corrupt tokSet U a ks f B rem' seen bad (some (st, .upd (some tok)))
          else ueCpaRealBadLoop corrupt tokSet U a ks f B rem' seen bad (some (st, .upd none))

private noncomputable def ueCpaIdealBadLoop
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (B : UECpaOnline Salt K E corrupt N State mLen) :
    ℕ → Finset N → Bool → Option (State × UECpaReply N mLen) →
      ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) (Bool × Bool)
  | rem, seen, bad, last => do
    match ← B ⟨a, fun e => ks e.val, last⟩ with
    | .guess b => return (b, bad)
    | .query req st =>
      match rem with
      | 0 => return (false, bad)
      | rem' + 1 =>
        match req with
        | .enc e m =>
          let r ← ProbOracleComp.sample ($ᵗ N)
          if e ∈ U then
            let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
            ueCpaIdealBadLoop corrupt tokSet U a ks B rem' (insert r seen)
              (bad || decide (r ∈ seen)) (some (st, .enc ⟨r, u⟩))
          else
            let ct ← ueEncM a (ks e) r m
            ueCpaIdealBadLoop corrupt tokSet U a ks B rem' seen bad (some (st, .enc ct))
        | .upd e₁ e₂ r₁ =>
          if (e₁, e₂) ∈ tokSet then
            let r₂ ← ProbOracleComp.sample ($ᵗ N)
            if e₁ ∈ U then
              let seen₁ := insert r₁ seen
              let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
              ueCpaIdealBadLoop corrupt tokSet U a ks B rem' (insert r₂ seen₁)
                (bad || decide (r₂ ∈ seen₁)) (some (st, .upd (some ⟨r₂, u⟩)))
            else
              let tok ← ueTokGenM a (ks e₁) (ks e₂) r₁ r₂
              ueCpaIdealBadLoop corrupt tokSet U a ks B rem' seen bad (some (st, .upd (some tok)))
          else ueCpaIdealBadLoop corrupt tokSet U a ks B rem' seen bad (some (st, .upd none))

private theorem realBadLoop_map_fst
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (hClosed : ∀ e₁ e₂, (e₁, e₂) ∈ tokSet → (e₁ ∈ U ↔ e₂ ∈ U))
    (a : Salt) (ks : Fin E → K) (f : Fin E → N → BitString mLen)
    (H : UEDomain Salt K N → BitString mLen) (B : UECpaOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (seen : Finset N) (bad : Bool) (last : Option (State × UECpaReply N mLen)),
      (ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks (Function.uncurry f) B
          rem seen bad last).run fun x => pure (H x))).map Prod.fst =
        ProbComp.eval ((ueCpaHybridLoop corrupt tokSet U a ks f B rem last).run
          fun x => pure (H x))
  | 0, _, _, _ => by
    rw [ueCpaRealBadLoop, ueCpaHybridLoop]
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    exact congrArg _ (funext fun act => by cases act <;> simp [run_pure, ProbComp.eval_pure])
  | rem + 1, _, _, _ => by
    rw [ueCpaRealBadLoop, ueCpaHybridLoop]
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun act => ?_)
    cases act with
    | guess _ => simp [run_pure, ProbComp.eval_pure]
    | query req _ =>
      cases req with
      | enc e _ =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, PMF.map_bind, ueReadPad]
        refine congrArg _ (funext fun _ => ?_)
        by_cases he : e ∈ U
        · simp only [he, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_bind, Function.uncurry]
          exact realBadLoop_map_fst corrupt tokSet U hClosed a ks f H B rem _ _ _
        · simp only [he, ↓reduceIte, ueEncM, run_bind, run_query, run_pure, pure_bind,
            ProbComp.eval_pure, PMF.pure_bind]
          exact realBadLoop_map_fst corrupt tokSet U hClosed a ks f H B rem _ _ _
      | upd e₁ e₂ _ =>
        dsimp only
        by_cases hedge : (e₁, e₂) ∈ tokSet
        · by_cases he₁ : e₁ ∈ U
          · have he₂ : e₂ ∈ U := (hClosed e₁ e₂ hedge).mp he₁
            simp only [hedge, he₁, he₂, ↓reduceIte, ueReadPad, run_bind, run_sample,
              pure_bind, ProbComp.eval_bind, PMF.map_bind, Function.uncurry]
            exact congrArg _ (funext fun _ =>
              realBadLoop_map_fst corrupt tokSet U hClosed a ks f H B rem _ _ _)
          · have he₂ : e₂ ∉ U := fun h => he₁ ((hClosed e₁ e₂ hedge).mpr h)
            simp only [hedge, he₁, he₂, ↓reduceIte, ueReadPad, ueTokGenM, run_bind, run_sample,
              run_query, run_pure, pure_bind, ProbComp.eval_bind, PMF.map_bind]
            exact congrArg _ (funext fun _ =>
              realBadLoop_map_fst corrupt tokSet U hClosed a ks f H B rem _ _ _)
        · simp only [hedge, ↓reduceIte]
          exact realBadLoop_map_fst corrupt tokSet U hClosed a ks f H B rem _ _ _

private theorem idealBadLoop_map_fst
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (seen : Finset N) (bad : Bool) (last : Option (State × UECpaReply N mLen)),
      (ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B
          rem seen bad last).run fun x => pure (H x))).map Prod.fst =
        ProbComp.eval ((ueCpaIdealLoop corrupt tokSet U a ks B rem last).run
          fun x => pure (H x))
  | 0, _, _, _ => by
    rw [ueCpaIdealBadLoop, ueCpaIdealLoop]
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    exact congrArg _ (funext fun act => by cases act <;> simp [run_pure, ProbComp.eval_pure])
  | rem + 1, _, _, _ => by
    rw [ueCpaIdealBadLoop, ueCpaIdealLoop]
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun act => ?_)
    cases act with
    | guess _ => simp [run_pure, ProbComp.eval_pure]
    | query req _ =>
      cases req with
      | enc e _ =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun _ => ?_)
        by_cases he : e ∈ U
        · simp only [he, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind, PMF.map_bind]
          exact congrArg _ (funext fun _ =>
            idealBadLoop_map_fst corrupt tokSet U a ks H B rem _ _ _)
        · simp only [he, ↓reduceIte]
          exact idealBadLoop_map_fst corrupt tokSet U a ks H B rem _ _ _
      | upd e₁ e₂ _ =>
        dsimp only
        by_cases hedge : (e₁, e₂) ∈ tokSet
        · by_cases he₁ : e₁ ∈ U
          · simp only [hedge, he₁, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
              PMF.map_bind]
            exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
              idealBadLoop_map_fst corrupt tokSet U a ks H B rem _ _ _))
          · simp only [hedge, he₁, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
              PMF.map_bind]
            exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
              idealBadLoop_map_fst corrupt tokSet U a ks H B rem _ _ _))
        · simp only [hedge, ↓reduceIte]
          exact idealBadLoop_map_fst corrupt tokSet U a ks H B rem _ _ _

private theorem realBadLoop_true_apply_false
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (f : Fin E × N → BitString mLen)
    (H : UEDomain Salt K N → BitString mLen) (B : UECpaOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (seen : Finset N) (last : Option (State × UECpaReply N mLen)) (b : Bool),
      ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem seen true last).run
        fun x => pure (H x)) (b, false) = 0
  | 0, _, _, _ => by
    rw [ueCpaRealBadLoop, run_bind, ProbComp.eval_bind]
    exact Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun act _ => by
      cases act <;> simp [run_pure, ProbComp.eval_pure]
  | rem + 1, _, _, b => by
    have hih := realBadLoop_true_apply_false corrupt tokSet U a ks f H B rem
    rw [ueCpaRealBadLoop, run_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun act _ => ?_
    cases act with
    | guess _ => simp [run_pure, ProbComp.eval_pure]
    | query req _ =>
      cases req with
      | enc e _ =>
        rw [run_bind, ProbComp.eval_bind]
        refine Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ => ?_
        by_cases he : e ∈ U
        · simp only [he, ↓reduceIte, Bool.true_or]
          exact hih _ _ b
        · simp only [he, ↓reduceIte]
          exact hih _ _ b
      | upd e₁ e₂ _ =>
        dsimp only
        by_cases hedge : (e₁, e₂) ∈ tokSet
        · simp only [hedge, ↓reduceIte, run_bind, ProbComp.eval_bind]
          refine Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ => ?_
          by_cases he₁ : e₁ ∈ U
          · simp only [he₁, ↓reduceIte, Bool.true_or]
            exact hih _ _ b
          · simp only [he₁, ↓reduceIte]
            exact hih _ _ b
        · simp only [hedge, ↓reduceIte]
          exact hih _ _ b

private theorem idealBadLoop_true_apply_false
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (seen : Finset N) (last : Option (State × UECpaReply N mLen)) (b : Bool),
      ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem seen true last).run
        fun x => pure (H x)) (b, false) = 0
  | 0, _, _, _ => by
    rw [ueCpaIdealBadLoop, run_bind, ProbComp.eval_bind]
    exact Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun act _ => by
      cases act <;> simp [run_pure, ProbComp.eval_pure]
  | rem + 1, _, _, b => by
    have hih := idealBadLoop_true_apply_false corrupt tokSet U a ks H B rem
    rw [ueCpaIdealBadLoop, run_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun act _ => ?_
    cases act with
    | guess _ => simp [run_pure, ProbComp.eval_pure]
    | query req _ =>
      cases req with
      | enc e _ =>
        rw [run_bind, ProbComp.eval_bind]
        refine Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ => ?_
        by_cases he : e ∈ U
        · simp only [he, ↓reduceIte, Bool.true_or, run_bind, ProbComp.eval_bind]
          exact Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ => hih _ _ b
        · simp only [he, ↓reduceIte]
          exact hih _ _ b
      | upd e₁ e₂ _ =>
        dsimp only
        by_cases hedge : (e₁, e₂) ∈ tokSet
        · simp only [hedge, ↓reduceIte, run_bind, ProbComp.eval_bind]
          refine Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ => ?_
          by_cases he₁ : e₁ ∈ U
          · simp only [he₁, ↓reduceIte, Bool.true_or, run_bind, ProbComp.eval_bind]
            exact Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ => hih _ _ b
          · simp only [he₁, ↓reduceIte]
            exact hih _ _ b
        · simp only [hedge, ↓reduceIte]
          exact hih _ _ b

private theorem evalUnifTable_upd_branch
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) (rem : ℕ) (st : State)
    (e₂ : Fin E) (seen₁ : Finset N) (b : Bool)
    (tbl₁ : Fin E × N → Option (BitString mLen)) (v₁ : BitString mLen)
    (hinv₁ : ∀ x, (tbl₁ x).isSome → x.2 ∈ seen₁)
    (hih : ∀ (t : Fin E × N → Option (BitString mLen)) (s : Finset N)
        (l : Option (State × UECpaReply N mLen)),
        (∀ x, (t x).isSome → x.2 ∈ s) →
        ((evalUnifTable t).bind fun f =>
          ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem s false l).run
            fun x => pure (H x))) (b, false) =
        ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem s false l).run
          fun x => pure (H x)) (b, false)) :
    ((evalUnifTable tbl₁).bind fun f =>
      (PMF.uniformOfFintype N).bind fun r₂ =>
        ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem (insert r₂ seen₁)
          (decide (r₂ ∈ seen₁)) (some (st, .upd (some ⟨r₂, v₁ + f (e₂, r₂)⟩)))).run
          fun x => pure (H x))) (b, false) =
    ((PMF.uniformOfFintype N).bind fun r₂ =>
      (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
        ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem (insert r₂ seen₁)
          (decide (r₂ ∈ seen₁)) (some (st, .upd (some ⟨r₂, u⟩)))).run
          fun x => pure (H x))) (b, false) := by
  rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun r₂ => congrArg _ ?_
  by_cases hr₂ : r₂ ∈ seen₁
  · simp [hr₂, PMF.bind_apply, realBadLoop_true_apply_false, idealBadLoop_true_apply_false]
  · simp only [hr₂, decide_false]
    exact evalUnifTable_shift_step tbl₁ (e₂, r₂) v₁ (tbl_none_of tbl₁ seen₁ hinv₁ _ hr₂)
      (fun w f => ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem (insert r₂ seen₁)
        false (some (st, .upd (some ⟨r₂, w⟩)))).run fun x => pure (H x)))
      (fun w => ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem (insert r₂ seen₁)
        false (some (st, .upd (some ⟨r₂, w⟩)))).run fun x => pure (H x))) b
      (fun v₂ => hih _ _ _ (tbl_upd_inv tbl₁ seen₁ hinv₁ (e₂, r₂) v₂))

private theorem evalUnifTable_upd_step
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) (rem : ℕ) (st : State)
    (e₁ e₂ : Fin E) (r₁ : N) (seen : Finset N) (b : Bool)
    (tbl : Fin E × N → Option (BitString mLen)) (hinv : ∀ x, (tbl x).isSome → x.2 ∈ seen)
    (hih : ∀ (t : Fin E × N → Option (BitString mLen)) (s : Finset N)
        (l : Option (State × UECpaReply N mLen)),
        (∀ x, (t x).isSome → x.2 ∈ s) →
        ((evalUnifTable t).bind fun f =>
          ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem s false l).run
            fun x => pure (H x))) (b, false) =
        ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem s false l).run
          fun x => pure (H x)) (b, false)) :
    ((evalUnifTable tbl).bind fun f =>
      (PMF.uniformOfFintype N).bind fun r₂ =>
        ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem
          (insert r₂ (insert r₁ seen)) (decide (r₂ ∈ insert r₁ seen))
          (some (st, .upd (some ⟨r₂, f (e₁, r₁) + f (e₂, r₂)⟩)))).run
          fun x => pure (H x))) (b, false) =
    ((PMF.uniformOfFintype N).bind fun r₂ =>
      (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
        ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem
          (insert r₂ (insert r₁ seen)) (decide (r₂ ∈ insert r₁ seen))
          (some (st, .upd (some ⟨r₂, u⟩)))).run
          fun x => pure (H x))) (b, false) := by
  rw [evalUnifTable_bind_read tbl (e₁, r₁) fun v₁ f =>
    (PMF.uniformOfFintype N).bind fun r₂ =>
      ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem
        (insert r₂ (insert r₁ seen)) (decide (r₂ ∈ insert r₁ seen))
        (some (st, .upd (some ⟨r₂, v₁ + f (e₂, r₂)⟩)))).run fun x => pure (H x))]
  cases tbl (e₁, r₁) with
  | some v₁ =>
    exact evalUnifTable_upd_branch corrupt tokSet U a ks H B rem st e₂ (insert r₁ seen) b
      tbl v₁ (fun x hx => Finset.mem_insert_of_mem (hinv x hx)) hih
  | none =>
    rw [PMF.bind_apply]
    simp_rw [fun v₁ => evalUnifTable_upd_branch corrupt tokSet U a ks H B rem st e₂
      (insert r₁ seen) b (Function.update tbl (e₁, r₁) (some v₁)) v₁
      (tbl_upd_inv tbl seen hinv (e₁, r₁) v₁) hih]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem bind_comm_apply_congr {α β : Type} (μ : PMF α) (ν : PMF β)
    (k : α → β → PMF (Bool × Bool)) (k' : β → PMF (Bool × Bool)) (y : Bool × Bool)
    (h : ∀ b, (μ.bind fun a => k a b) y = k' b y) :
    (μ.bind fun a => ν.bind (k a)) y = (ν.bind k') y := by
  rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun b => congrArg _ (h b)

private theorem evalUnifTable_realBad_eq_idealBad_of_false
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) (b : Bool) :
    ∀ (rem : ℕ) (tbl : Fin E × N → Option (BitString mLen)) (seen : Finset N)
      (last : Option (State × UECpaReply N mLen)),
      (∀ x, (tbl x).isSome → x.2 ∈ seen) →
      ((evalUnifTable tbl).bind fun f =>
        ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem seen false last).run
          fun x => pure (H x))) (b, false) =
      ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem seen false last).run
        fun x => pure (H x)) (b, false)
  | 0, _, _, _, _ => by
    conv_lhs =>
      arg 1
      arg 2
      ext f
      rw [ueCpaRealBadLoop]
    rw [ueCpaIdealBadLoop]
    simp only [run_bind, ProbComp.eval_bind]
    exact bind_comm_apply_congr _ _ _ _ _ fun act => by
      cases act <;> simp [run_pure, ProbComp.eval_pure]
  | rem + 1, tbl, seen, last, hinv => by
    have hih (t : Fin E × N → Option (BitString mLen)) (s : Finset N)
        (l : Option (State × UECpaReply N mLen)) (hi : ∀ x, (t x).isSome → x.2 ∈ s) :=
      evalUnifTable_realBad_eq_idealBad_of_false corrupt tokSet U a ks H B b rem t s l hi
    conv_lhs =>
      arg 1
      arg 2
      ext f
      rw [ueCpaRealBadLoop]
    rw [ueCpaIdealBadLoop]
    simp only [run_bind, ProbComp.eval_bind]
    refine bind_comm_apply_congr _ _ _ _ _ fun act => ?_
    cases act with
    | guess _ => simp [run_pure, ProbComp.eval_pure]
    | query req st =>
      cases req with
      | enc e m =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
        refine bind_comm_apply_congr _ _ _ _ _ fun r => ?_
        by_cases he : e ∈ U
        · by_cases hr : r ∈ seen
          · simp [he, hr, PMF.bind_apply, realBadLoop_true_apply_false,
              idealBadLoop_true_apply_false]
          · simp only [he, hr, decide_false, Bool.false_or, ↓reduceIte, run_bind, run_sample,
              ProbComp.eval_bind, ProbComp.eval_uniform]
            exact evalUnifTable_shift_step tbl (e, r) m (tbl_none_of tbl seen hinv _ hr)
              (fun w f => ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B rem
                (insert r seen) false (some (st, .enc ⟨r, w⟩))).run fun x => pure (H x)))
              (fun w => ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem
                (insert r seen) false (some (st, .enc ⟨r, w⟩))).run fun x => pure (H x))) b
              fun v => hih _ _ _ (tbl_upd_inv tbl seen hinv (e, r) v)
        · simp only [he, ↓reduceIte, run_bind, ProbComp.eval_bind]
          exact bind_comm_apply_congr _ _ _ _ _ fun _ => hih tbl seen _ hinv
      | upd e₁ e₂ r₁ =>
        dsimp only
        by_cases hedge : (e₁, e₂) ∈ tokSet
        · by_cases he₁ : e₁ ∈ U
          · simp only [hedge, he₁, ↓reduceIte, Bool.false_or, run_bind, run_sample,
              ProbComp.eval_bind, ProbComp.eval_uniform]
            exact evalUnifTable_upd_step corrupt tokSet U a ks H B rem st e₁ e₂ r₁ seen b tbl
              hinv hih
          · simp only [hedge, he₁, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
              ProbComp.eval_uniform]
            exact bind_comm_apply_congr _ _ _ _ _ fun _ =>
              bind_comm_apply_congr _ _ _ _ _ fun _ => hih tbl seen _ hinv
        · simp only [hedge, ↓reduceIte]
          exact hih tbl seen _ hinv

private theorem pmf_toReal_bind_le {α : Type} (μ : PMF α) (f : α → PMF (Bool × Bool)) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x, ((f x).map Prod.snd true).toReal ≤ c) :
    (((μ >>= f).map Prod.snd) true).toReal ≤ c := by
  change (((μ.bind f).map Prod.snd) true).toReal ≤ c
  rw [PMF.map_bind]
  refine ENNReal.toReal_le_of_le_ofReal hc
    (Probability.PMF.bind_apply_le_on_support μ fun x _ => ?_)
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hf x)

private theorem bad_bound_step_le (rem c : ℕ) :
    ((rem * c + rem * rem : ℕ) : ℝ) ≤
      (((rem + 1) * c + (rem + 1) * (rem + 1) : ℕ) : ℝ) := by
  exact_mod_cast (by nlinarith : rem * c + rem * rem ≤ (rem + 1) * c + (rem + 1) * (rem + 1))

private theorem bad_bound_u_le (rem c s₀ k : ℕ) (hs₀ : s₀ ≤ c + k) (hk : k ≤ 1) :
    (s₀ : ℝ) + ((rem * (c + (k + 1)) + rem * rem : ℕ) : ℝ) ≤
      (((rem + 1) * c + (rem + 1) * (rem + 1) : ℕ) : ℝ) := by
  exact_mod_cast (by nlinarith :
    s₀ + (rem * (c + (k + 1)) + rem * rem) ≤ (rem + 1) * c + (rem + 1) * (rem + 1))

omit [DecidableEq N] in
private theorem prob_idealBad_u_step_le {rem : ℕ} {seen s₀ : Finset N} {cNext : ℕ}
    (hs : (s₀.card : ℝ) + ((rem * cNext + rem * rem : ℕ) : ℝ) ≤
      (((rem + 1) * seen.card + (rem + 1) * (rem + 1) : ℕ) : ℝ))
    (g : N → BitString mLen → ProbComp (Bool × Bool))
    (hMiss : ∀ r ∉ s₀, ∀ u, ((ProbComp.eval (g r u)).map Prod.snd true).toReal ≤
      ((rem * cNext + rem * rem : ℕ) : ℝ) / (Fintype.card N : ℝ)) :
    ((ProbComp.eval (($ᵗ N) >>= fun r => ($ᵗ BitString mLen) >>= g r)).map Prod.snd true).toReal ≤
      (((rem + 1) * seen.card + (rem + 1) * (rem + 1) : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  classical
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  let B0 : ℝ := ((rem * cNext + rem * rem : ℕ) : ℝ) / (Fintype.card N : ℝ)
  have hB0 : 0 ≤ B0 := by positivity
  rw [ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply, ProbComp.eval_uniform]
  have hle : ∑' r : N, PMF.uniformOfFintype N r *
      ((ProbComp.eval (($ᵗ BitString mLen) >>= g r)).map Prod.snd true) ≤
      (s₀.card : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ + ENNReal.ofReal B0 := by
    refine Probability.PMF.tsum_mul_le_card_mul_add _
      (fun r => (PMF.uniformOfFintype_apply r).le) s₀ fun r => ?_
    rw [ProbComp.eval_bind, PMF.map_bind]
    by_cases hr : r ∈ s₀
    · simp only [hr, ↓reduceIte]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp only [hr, ↓reduceIte, zero_add]
      refine Probability.PMF.bind_apply_le_on_support _ fun u _ => ?_
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hMiss r hr u)
  have hbound : (s₀.card : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ + ENNReal.ofReal B0 =
      ENNReal.ofReal ((s₀.card : ℝ) / (Fintype.card N : ℝ) + B0) := by
    rw [ENNReal.ofReal_add (by positivity) hB0]
    congr 1
    rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hle.trans_eq hbound)).trans ?_
  dsimp only [B0]
  rw [← add_div]
  exact div_le_div_of_nonneg_right hs hN.le

omit [DecidableEq N] in
private theorem prob_idealBad_nonu_step_le {α : Type} {rem : ℕ} {seen : Finset N}
    (step : N → ProbComp α) (g : N → α → ProbComp (Bool × Bool))
    (hf : ∀ r x, ((ProbComp.eval (g r x)).map Prod.snd true).toReal ≤
      ((rem * seen.card + rem * rem : ℕ) : ℝ) / (Fintype.card N : ℝ)) :
    ((ProbComp.eval (($ᵗ N) >>= fun r => step r >>= g r)).map Prod.snd true).toReal ≤
      (((rem + 1) * seen.card + (rem + 1) * (rem + 1) : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  rw [ProbComp.eval_bind, PMF.map_bind, Probability.PMF.bind_apply_toReal, ProbComp.eval_uniform]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  let B1 : ℝ := (((rem + 1) * seen.card + (rem + 1) * (rem + 1) : ℕ) : ℝ) / (Fintype.card N : ℝ)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => B1) fun r _ => ?_)
    (by positivity)).trans_eq ?_
  · rw [ProbComp.eval_bind]
    exact pmf_toReal_bind_le _ _ (by positivity) fun x =>
      (hf r x).trans (div_le_div_of_nonneg_right (bad_bound_step_le rem seen.card) hN.le)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN.ne']

private theorem prob_idealBad_snd_le
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (seen : Finset N) (last : Option (State × UECpaReply N mLen)),
      ((ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B rem seen false last).run
        fun x => pure (H x))).map Prod.snd true).toReal ≤
        ((rem * seen.card + rem * rem : ℕ) : ℝ) / (Fintype.card N : ℝ)
  | 0, _, _ => by
    rw [ueCpaIdealBadLoop]
    simp only [run_bind, ProbComp.eval_bind, Nat.zero_mul, Nat.add_zero, Nat.cast_zero, zero_div]
    exact pmf_toReal_bind_le _ _ le_rfl fun act => by
      cases act <;> simp [run_pure, ProbComp.eval_pure]
  | rem + 1, seen, last => by
    have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
    have hih := prob_idealBad_snd_le corrupt tokSet U a ks H B rem
    have hmon {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
        ((rem * c₁ + rem * rem : ℕ) : ℝ) / (Fintype.card N : ℝ) ≤
          ((rem * c₂ + rem * rem : ℕ) : ℝ) / (Fintype.card N : ℝ) := by gcongr
    rw [ueCpaIdealBadLoop, run_bind, ProbComp.eval_bind]
    refine pmf_toReal_bind_le _ _ (by positivity) fun act => ?_
    cases act with
    | guess _ =>
      simp only [run_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, ENNReal.toReal_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      positivity
    | query req st =>
      cases req with
      | enc e m =>
        simp only [run_bind, run_sample]
        by_cases he : e ∈ U
        · simp only [he, ↓reduceIte, Bool.false_or, run_bind, run_sample]
          exact prob_idealBad_u_step_le (s₀ := seen) (cNext := seen.card + 1)
            (bad_bound_u_le rem seen.card seen.card 0 (by omega) (by omega)) _
            (fun r hr _ => by
              simp only [hr, decide_false]
              exact (hih (insert r seen) _).trans (hmon (Finset.card_insert_le r seen)))
        · simp only [he, ↓reduceIte, run_bind]
          exact prob_idealBad_nonu_step_le _ _ fun _ _ => hih seen _
      | upd e₁ e₂ r₁ =>
        dsimp only
        by_cases hedge : (e₁, e₂) ∈ tokSet
        · simp only [hedge, ↓reduceIte, run_bind, run_sample]
          by_cases he₁ : e₁ ∈ U
          · simp only [he₁, ↓reduceIte, Bool.false_or, run_bind, run_sample]
            exact prob_idealBad_u_step_le (s₀ := insert r₁ seen) (cNext := seen.card + 2)
              (bad_bound_u_le rem seen.card (insert r₁ seen).card 1
                (Finset.card_insert_le r₁ seen) le_rfl) _
              (fun r₂ hr₂ _ => by
                simp only [hr₂, decide_false]
                exact (hih (insert r₂ (insert r₁ seen)) _).trans
                  (hmon ((Finset.card_insert_le r₂ _).trans
                    (Nat.succ_le_succ (Finset.card_insert_le r₁ seen)))))
          · simp only [he₁, ↓reduceIte, run_bind]
            exact prob_idealBad_nonu_step_le _ _ fun _ _ => hih seen _
        · simp only [hedge, ↓reduceIte]
          exact (hih seen _).trans
            (div_le_div_of_nonneg_right (bad_bound_step_le rem seen.card) hN.le)

/-- Bound the distance between the decoupled hybrid experiment `ueCpaHybridExp` (on
`U = ueComponent tokSet eStar`) and `ueCpaIdealExp` by `q ^ 2 / |N|`. -/
public theorem ueCpaHybrid_eq_ideal_le
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {q : ℕ}
    (μ : PMF (UEDomain Salt K N → BitString mLen))
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    (Game.advantage
      (evalAgainstOracle μ (ueCpaHybridExp corrupt tokSet (ueComponent tokSet eStar) q B))
      (evalAgainstOracle μ (ueCpaIdealExp corrupt tokSet eStar q B)) : ℝ) ≤
      ((q * q : ℕ) : ℝ) / (Fintype.card N : ℝ) := by
  set U := ueComponent tokSet eStar
  have hClosed : ∀ e₁ e₂, (e₁, e₂) ∈ tokSet → (e₁ ∈ U ↔ e₂ ∈ U) :=
    fun _ _ h => ueComponent_mem_iff_of_mem_tokSet h
  simp only [evalAgainstOracle, ueCpaHybridExp, ueCpaIdealExp, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine Game.advantage_bind_le μ _ _ fun H =>
    Game.advantage_bind_le _ _ _ fun a => Game.advantage_bind_le _ _ _ fun ks => ?_
  let runH := fun x => (pure (H x) : ProbComp (BitString mLen))
  let μ₁ := (PMF.uniformOfFintype (Fin E × N → BitString mLen)).bind fun f =>
    ProbComp.eval ((ueCpaRealBadLoop corrupt tokSet U a ks f B q ∅ false none).run runH)
  let μ₂ := ProbComp.eval ((ueCpaIdealBadLoop corrupt tokSet U a ks B q ∅ false none).run runH)
  have hm₁ : μ₁.map Prod.fst =
      (PMF.uniformOfFintype (Fin E → N → BitString mLen)).bind fun f =>
        ProbComp.eval ((ueCpaHybridLoop corrupt tokSet U a ks f B q none).run runH) := by
    let eC := (Equiv.curry (Fin E) N (BitString mLen)).symm
    dsimp only [μ₁]
    rw [← Probability.PMF.uniformOfFintype_map_equiv eC, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun f =>
      realBadLoop_map_fst corrupt tokSet U hClosed a ks f H B q ∅ false none)
  have hm₂ : μ₂.map Prod.fst =
      ProbComp.eval ((ueCpaIdealLoop corrupt tokSet U a ks B q none).run runH) :=
    idealBadLoop_map_fst corrupt tokSet U a ks H B q ∅ false none
  have heq (b : Bool) : μ₁ (b, false) = μ₂ (b, false) := by
    simpa only [μ₁, μ₂, evalUnifTable_none] using
      evalUnifTable_realBad_eq_idealBad_of_false corrupt tokSet U a ks H B b q
        (fun _ => none) ∅ none (by simp)
  have hbad := prob_idealBad_snd_le corrupt tokSet U a ks H B q ∅ none
  simp only [Finset.card_empty, Nat.mul_zero, Nat.zero_add] at hbad
  rw [← hm₁, ← hm₂, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  have hclose : CloseTo (μ₁.map Prod.fst) (μ₂.map Prod.fst)
      (ENNReal.ofReal ((μ₂.map Prod.snd true).toReal)) := by
    have h := CloseTo.of_le_off_event (μ := μ₂) (ν := μ₁) (Prod.snd ⁻¹' {true})
      fun ⟨b, fl⟩ hfl => by
      cases fl with
      | false => exact (heq b).symm.le
      | true => exact absurd rfl hfl
    rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at h
    exact (h.map Prod.fst).symm
  have hdist := hclose.abs_toReal_sub_le ENNReal.toReal_nonneg {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hdist
  exact hdist.trans hbad

end LazyCollision

end Cslib.Crypto.AIROM.SaltedUpdatableEnc
