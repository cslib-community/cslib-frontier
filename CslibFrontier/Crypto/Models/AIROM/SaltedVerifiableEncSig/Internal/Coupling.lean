/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Internal.Slice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Target-Planting and Query-Tracking Couplings for Salted VES

Internal proof-support module (not re-exported by
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig`) proving the slice-level unqueried-guess
bound (`1 / |G0|`) and target-planting coupling (`avg_plantSlice_unforge_le`) used by
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Unforge`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEncSig.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Couplings

variable {Salt X G₀ : Type}

/-- Tracking RO handler answering slice `a` with `r` while recording `seen`, `roCount`, and the
`targetIdx`-th distinct slice query in `planted`. -/
@[expose] public def vesTrackOracle [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) (targetIdx : ℕ) :
    (Salt × X) → StateT (VesSimState X) ProbComp G₀ :=
  fun (a', x) sim =>
    if a' ≠ a then pure (H0 (a', x), sim)
    else match sim.planted with
      | some xt =>
        let sim' := if x ∈ sim.seen then sim else ⟨x :: sim.seen, sim.roCount + 1, some xt⟩
        pure (r x, sim')
      | none =>
        if x ∈ sim.seen then pure (r x, sim)
        else if sim.roCount = targetIdx then
          pure (r x, ⟨x :: sim.seen, sim.roCount + 1, some x⟩)
        else
          pure (r x, ⟨x :: sim.seen, sim.roCount + 1, none⟩)

/-- Minimal tracking RO handler answering slice `a` with `r` while recording `seen`. -/
@[expose] public def vesSeenOracle [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) :
    (Salt × X) → StateT (List X) ProbComp G₀ :=
  fun (a', x) seen =>
    if a' ≠ a then pure (H0 (a', x), seen)
    else pure (r x, if x ∈ seen then seen else x :: seen)

/-- Once `sim.planted = some xt`, `vesTrackOracle` never alters `planted`. -/
public theorem runState_track_planted_invariant [DecidableEq Salt] [DecidableEq X] {α β : Type}
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) (targetIdx : ℕ) (xt : X)
    (p : ProbOracleComp (fun _ : Salt × X => G₀) α) (f : α → Option X → β) :
    ∀ (s : List X) (c : ℕ),
      (ProbOracleComp.runState p (vesTrackOracle a H0 r targetIdx)).run ⟨s, c, some xt⟩ >>=
        (fun ⟨v, sim⟩ => pure (f v sim.planted)) =
      (ProbOracleComp.runState p (vesTrackOracle a H0 r targetIdx)).run ⟨s, c, some xt⟩ >>=
        (fun ⟨v, _⟩ => pure (f v (some xt))) := by
  induction p with
  | pure v =>
    intro s c
    rfl
  | liftBind q k ih =>
    intro s c
    cases q with
    | inl d =>
      rw [runState_liftBind_inl, bind_assoc, bind_assoc]
      congr 1 with v
      exact ih v s c
    | inr q =>
      rcases q with ⟨qa, qx⟩
      rw [runState_liftBind_inr, bind_assoc, bind_assoc]
      dsimp only [vesTrackOracle, StateT.run]
      by_cases hqa : qa = a
      · subst hqa
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, pure_bind]
        by_cases hm : qx ∈ s
        · simp only [hm, ↓reduceIte]
          exact ih _ s c
        · simp only [hm, ↓reduceIte]
          exact ih _ (qx :: s) (c + 1)
      · simp only [ne_eq, hqa, not_false_eq_true, ↓reduceIte, pure_bind]
        exact ih _ s c

/-- After planting `some xt`, `vesPlantOracle` on `plantSlice a H0 r` equals `vesTrackOracle` on
`Function.update r xt y`. -/
public theorem runState_plant_eq_track_update [DecidableEq Salt] [DecidableEq X] {α : Type}
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) (targetIdx : ℕ) (y : G₀) (xt : X)
    (p : ProbOracleComp (fun _ : Salt × X => G₀) α) :
    ∀ (seen : List X) (rc : ℕ),
      (ProbOracleComp.runState p
          (vesPlantOracle a (plantSlice a H0 r) targetIdx y)).run ⟨seen, rc, some xt⟩ =
        (ProbOracleComp.runState p
          (vesTrackOracle a H0 (Function.update r xt y) targetIdx)).run ⟨seen, rc, some xt⟩ := by
  induction p with
  | pure _ =>
    intro _ _
    rfl
  | liftBind q cont ih =>
    intro seen rc
    cases q with
    | inl d =>
      rw [runState_liftBind_inl, runState_liftBind_inl]
      congr 1 with c
      exact ih c seen rc
    | inr q =>
      rcases q with ⟨a', x⟩
      rw [runState_liftBind_inr, runState_liftBind_inr]
      dsimp only [vesPlantOracle, vesTrackOracle, StateT.run]
      by_cases ha : a' = a
      · subst ha
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, plantSlice, pure_bind]
        have hval : (if x = xt then y else r x) = Function.update r xt y x := by
          by_cases hx : x = xt <;> simp [hx]
        rw [hval]
        by_cases hmem : x ∈ seen <;> simp only [hmem, ↓reduceIte]
        · exact ih _ seen rc
        · exact ih _ (x :: seen) (rc + 1)
      · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, plantSlice, pure_bind]
        exact ih _ seen rc

private noncomputable def trackProb [DecidableEq Salt] [DecidableEq X] {α : Type}
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) (targetIdx : ℕ)
    (win : α → X → G₀ → Bool) (p : ProbOracleComp (fun _ : Salt × X => G₀) α)
    (sim : VesSimState X) : ℝ :=
  Pr[(ProbOracleComp.runState p (vesTrackOracle a H0 r targetIdx)).run sim >>= fun ⟨v, s⟩ =>
    pure (match s.planted with | some x => win v x (r x) | none => false)]

private noncomputable def plantProb [DecidableEq Salt] [DecidableEq X] {α : Type}
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) (targetIdx : ℕ) (y : G₀)
    (win : α → X → G₀ → Bool) (p : ProbOracleComp (fun _ : Salt × X => G₀) α)
    (sim : VesSimState X) : ℝ :=
  Pr[(ProbOracleComp.runState p (vesPlantOracle a (plantSlice a H0 r) targetIdx y)).run sim >>=
    fun ⟨v, s⟩ => pure (match s.planted with | some x => win v x y | none => false)]

private theorem sum_track_eq_plant_hit [Fintype X] [DecidableEq X] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq G₀] {α : Type} (a : Salt) (H0 : Salt × X → G₀) (targetIdx : ℕ)
    (win : α → X → G₀ → Bool) (k : G₀ → ProbOracleComp (fun _ : Salt × X => G₀) α)
    (seen : List X) (r₀ : X → G₀) {x : X} (hmem : x ∉ seen) :
    ∑ r : X → G₀,
      (if sliceAgree seen r₀ r then
        trackProb a H0 r targetIdx win (k (r x)) ⟨x :: seen, targetIdx + 1, some x⟩ else 0) =
    (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, ∑ r : X → G₀,
      (if sliceAgree seen r₀ r then
        plantProb a H0 r targetIdx y win (k y) ⟨x :: seen, targetIdx + 1, some x⟩ else 0) := by
  have hG : (0 : ℝ) < Fintype.card G₀ := Nat.cast_pos.mpr Fintype.card_pos
  let swap : G₀ × (X → G₀) ≃ G₀ × (X → G₀) :=
    { toFun := fun (y, r) => (r x, Function.update r x y)
      invFun := fun (y, r) => (r x, Function.update r x y)
      left_inv := fun (y, r) => by simp [Function.update_idem, Function.update_eq_self]
      right_inv := fun (y, r) => by simp [Function.update_idem, Function.update_eq_self] }
  symm
  rw [← Fintype.sum_prod_type']
  have hrew : ∑ p : G₀ × (X → G₀),
      (if sliceAgree seen r₀ p.2 then
        plantProb a H0 p.2 targetIdx p.1 win (k p.1) ⟨x :: seen, targetIdx + 1, some x⟩ else 0) =
      ∑ p : G₀ × (X → G₀),
        (if sliceAgree seen r₀ (swap p).2 then
          trackProb a H0 (swap p).2 targetIdx win (k ((swap p).2 x))
            ⟨x :: seen, targetIdx + 1, some x⟩ else 0) :=
    Finset.sum_congr rfl fun ⟨y, r⟩ _ => by
      simp only [swap, Equiv.coe_fn_mk, plantProb, trackProb, runState_plant_eq_track_update,
        sliceAgree_update_of_not_mem hmem, Function.update_self]
      by_cases hr : sliceAgree seen r₀ r
      · simp only [hr, ↓reduceIte]
        refine congrArg (fun q => Pr[q]) ((runState_track_planted_invariant a H0
          (Function.update r x y) targetIdx x (k y)
          (fun v o => match o with | some x' => win v x' y | none => false)
          (x :: seen) (targetIdx + 1)).trans ?_)
        have h2 := (runState_track_planted_invariant a H0 (Function.update r x y) targetIdx x (k y)
          (fun v o => match o with | some x' => win v x' (Function.update r x y x') | none => false)
          (x :: seen) (targetIdx + 1)).symm
        dsimp only at h2
        simpa only [Function.update_self] using h2
      · simp [hr]
  rw [hrew, Equiv.sum_comp swap (fun p : G₀ × (X → G₀) =>
    if sliceAgree seen r₀ p.2 then
      trackProb a H0 p.2 targetIdx win (k (p.2 x)) ⟨x :: seen, targetIdx + 1, some x⟩ else 0)]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hG.ne']

/-- Exact coupling between tracking a uniform slice `r` and planting an independent target `y` at
`targetIdx`. -/
public theorem sum_track_eq_plant [Fintype X] [DecidableEq X] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq G₀] {α : Type} (a : Salt) (H0 : Salt × X → G₀) (targetIdx : ℕ)
    (win : α → X → G₀ → Bool) (p : ProbOracleComp (fun _ : Salt × X => G₀) α) :
    ∀ (seen : List X) (rc : ℕ) (r₀ : X → G₀),
      ∑ r : X → G₀, (if sliceAgree seen r₀ r then
        Pr[(ProbOracleComp.runState p (vesTrackOracle a H0 r targetIdx)).run ⟨seen, rc, none⟩ >>=
          fun ⟨v, sim⟩ =>
            pure (match sim.planted with | some x => win v x (r x) | none => false)]
      else 0) =
      (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, ∑ r : X → G₀, (if sliceAgree seen r₀ r then
        Pr[(ProbOracleComp.runState p (vesPlantOracle a (plantSlice a H0 r) targetIdx y)).run
          ⟨seen, rc, none⟩ >>=
          fun ⟨v, sim⟩ => pure (match sim.planted with | some x => win v x y | none => false)]
      else 0) := by
  change ∀ seen rc r₀,
    ∑ r : X → G₀, (if sliceAgree seen r₀ r then
      trackProb a H0 r targetIdx win p ⟨seen, rc, none⟩ else 0) =
    (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, ∑ r : X → G₀, (if sliceAgree seen r₀ r then
      plantProb a H0 r targetIdx y win p ⟨seen, rc, none⟩ else 0)
  induction p with
  | pure _ =>
    intro seen rc r₀
    simp [trackProb, plantProb, ProbComp.eval_pure]
  | liftBind q cont ih =>
    intro seen rc r₀
    cases q with
    | inl d =>
      simp only [trackProb, plantProb, prob_runState_inl,
        sum_ite_mul_sum_comm (sliceAgree seen r₀) ((d + 1 : ℕ) : ℝ)⁻¹]
      rw [Finset.sum_congr rfl fun c _ => by
        simpa only [trackProb, plantProb] using ih c seen rc r₀]
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm, Finset.sum_comm]
    | inr q =>
      rcases q with ⟨a', x⟩
      simp_rw [trackProb, plantProb, runState_liftBind_inr]
      dsimp only [StateT.run, vesTrackOracle, vesPlantOracle]
      by_cases ha : a' = a
      · subst ha
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, plantSlice]
        by_cases hmem : x ∈ seen
        · simp only [hmem, ↓reduceIte, pure_bind]
          have hpr (y : G₀) := sum_sliceAgree_congr (r₀ := r₀) hmem
            (F := fun r v => plantProb a' H0 r targetIdx y win (cont v) ⟨seen, rc, none⟩)
          have hl := sum_sliceAgree_congr (r₀ := r₀) hmem
            (F := fun r v => trackProb a' H0 r targetIdx win (cont v) ⟨seen, rc, none⟩)
          dsimp only [trackProb, plantProb, StateT.run] at hl hpr
          rw [hl]
          simp_rw [hpr]
          exact ih (r₀ x) seen rc r₀
        · simp only [hmem, ↓reduceIte]
          by_cases hrc : rc = targetIdx
          · subst hrc
            simp only [↓reduceIte, pure_bind]
            exact sum_track_eq_plant_hit a' H0 rc win cont seen r₀ hmem
          · simp only [hrc, ↓reduceIte, pure_bind]
            have hl := sum_partition_fresh (r₀ := r₀) hmem
              (f := fun r w => trackProb a' H0 r targetIdx win (cont w) ⟨x :: seen, rc + 1, none⟩)
            have hpr (y : G₀) := sum_partition_fresh (r₀ := r₀) hmem (f := fun r w =>
              plantProb a' H0 r targetIdx y win (cont w) ⟨x :: seen, rc + 1, none⟩)
            dsimp only [trackProb, plantProb, StateT.run] at hl hpr
            rw [hl]
            simp_rw [hpr]
            conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => ih w (x :: seen) (rc + 1) (Function.update r₀ x w)
      · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, plantSlice, pure_bind]
        exact ih (H0 (a', x)) seen rc r₀

/-- Unqueried-guess bound on a uniform slice: hitting `r (key v) = tgt v` without querying
`(a, key v)` occurs on at most a `1 / |G0|` fraction of the `sliceAgree` fiber. -/
public theorem sum_seen_unqueried_le [Fintype X] [DecidableEq X] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq G₀] {α : Type} (a : Salt) (H0 : Salt × X → G₀)
    (key : α → X) (tgt : α → G₀) (ok : α → Bool)
    (p : ProbOracleComp (fun _ : Salt × X => G₀) α) :
    ∀ (seen : List X) (r₀ : X → G₀),
      ∑ r : X → G₀, (if sliceAgree seen r₀ r then
        Pr[(ProbOracleComp.runState p (vesSeenOracle a H0 r)).run seen >>=
          fun ⟨v, s⟩ => pure (ok v && decide (key v ∉ s) && decide (r (key v) = tgt v))]
      else 0) ≤
      (Fintype.card G₀ : ℝ)⁻¹ *
        ((Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r).card : ℝ) := by
  induction p with
  | pure v =>
    intro seen r₀
    simp only [runState_pure_run, pure_bind]
    by_cases hwin : ok v = true ∧ key v ∉ seen
    · rw [show ∑ r : X → G₀, _ =
          ((Finset.univ.filter fun r : X → G₀ =>
            sliceAgree seen r₀ r ∧ r (key v) = tgt v).card : ℝ) from by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : sliceAgree seen r₀ r
        · by_cases ht : r (key v) = tgt v <;>
            simp [hr, hwin.1, hwin.2, ht, ProbComp.eval_pure]
        · simp [hr],
        card_sliceAgree_eq seen r₀ hwin.2 (tgt v)]
    · rw [Finset.sum_eq_zero fun r _ => by
        by_cases hr : sliceAgree seen r₀ r
        · simp [hr, hwin, ProbComp.eval_pure]
        · simp [hr]]
      positivity
  | liftBind q cont ih =>
    intro seen r₀
    cases q with
    | inl d =>
      simp_rw [prob_runState_inl, sum_ite_mul_sum_comm (sliceAgree seen r₀) ((d + 1 : ℕ) : ℝ)⁻¹]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c seen r₀)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      rcases q with ⟨a', x⟩
      simp_rw [runState_liftBind_inr]
      dsimp only [vesSeenOracle, StateT.run]
      by_cases ha : a' = a
      · subst ha
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, pure_bind]
        by_cases hmem : x ∈ seen
        · simp only [hmem, ↓reduceIte]
          have hih := ih (r₀ x) seen r₀
          dsimp only [StateT.run] at hih
          refine (Finset.sum_congr rfl fun r _ => ?_).trans_le hih
          by_cases hr : sliceAgree seen r₀ r
          · simp only [hr, ↓reduceIte, hr x hmem]
          · simp only [hr, ↓reduceIte]
        · simp only [hmem, ↓reduceIte]
          rw [sum_partition_fresh hmem (f := fun r w =>
            Pr[ProbOracleComp.runState (cont w) (vesSeenOracle a' H0 r) (x :: seen) >>=
              fun ⟨v, s⟩ => pure (ok v && decide (key v ∉ s) && decide (r (key v) = tgt v))])]
          refine (Finset.sum_le_sum fun w _ =>
            ih w (x :: seen) (Function.update r₀ x w)).trans_eq ?_
          rw [← Finset.mul_sum]
          congr 1
          have hc := sum_partition_fresh (r₀ := r₀) hmem (fun (_ : X → G₀) (_ : G₀) => (1 : ℝ))
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact_mod_cast hc.symm
      · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, pure_bind]
        exact ih (H0 (a', x)) seen r₀

/-- Forgetting `seen` from `vesSeenOracle` recovers running on `plantSlice a H0 r`. -/
public theorem eval_seen_map_fst [DecidableEq Salt] [DecidableEq X] {α : Type}
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀)
    (p : ProbOracleComp (fun _ : Salt × X => G₀) α) (seen : List X) :
    (ProbComp.eval ((ProbOracleComp.runState p (vesSeenOracle a H0 r)).run seen)).map Prod.fst =
      ProbComp.eval (p.run fun q => pure (plantSlice a H0 r q)) := by
  have hsim := runWith_map_state
    (fun q s => ProbComp.eval (vesSeenOracle a H0 r q s))
    (fun q (_ : Unit) => ProbComp.eval (StateT.lift (pure (plantSlice a H0 r q)) ()))
    (fun _ => ()) (fun ⟨a', x⟩ s => by
      dsimp only [vesSeenOracle, plantSlice, StateT.lift, pure, StateT.pure]
      by_cases ha : a' = a
      · subst ha
        simp [ProbComp.eval_pure, PMF.pure_map]
      · simp [ha, ProbComp.eval_pure, PMF.pure_map]) p seen
  rw [eval_runState, ← show Prod.fst ∘ (fun z : α × List X => (z.1, ())) = Prod.fst from rfl,
    ← PMF.map_comp, hsim, ← eval_runState, runState_lift, ProbComp.eval_map, PMF.map_comp]
  exact PMF.map_id _

/-- Projecting `VesSimState` to `seen` maps `vesTrackOracle` onto `vesSeenOracle`. -/
public theorem eval_track_map_fst [DecidableEq Salt] [DecidableEq X] {α : Type}
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) (targetIdx : ℕ)
    (p : ProbOracleComp (fun _ : Salt × X => G₀) α) (sim : VesSimState X) :
    (ProbComp.eval ((ProbOracleComp.runState p (vesTrackOracle a H0 r targetIdx)).run sim)).map
        (fun ⟨v, s⟩ => (v, s.seen)) =
      ProbComp.eval ((ProbOracleComp.runState p (vesSeenOracle a H0 r)).run sim.seen) := by
  have hsim := runWith_map_state
    (fun q s => ProbComp.eval (vesTrackOracle a H0 r targetIdx q s))
    (fun q s => ProbComp.eval (vesSeenOracle a H0 r q s))
    VesSimState.seen (fun ⟨a', x⟩ s => by
      dsimp only [vesTrackOracle, vesSeenOracle]
      by_cases ha : a' = a
      · subst ha
        cases s.planted with
        | some xt => by_cases hm : x ∈ s.seen <;> simp [hm, ProbComp.eval_pure, PMF.pure_map]
        | none =>
          by_cases hm : x ∈ s.seen
          · simp [hm, ProbComp.eval_pure, PMF.pure_map]
          · by_cases hrc : s.roCount = targetIdx <;>
              simp [hm, hrc, ProbComp.eval_pure, PMF.pure_map]
      · simp [ha, ProbComp.eval_pure, PMF.pure_map]) p sim
  simpa only [eval_runState] using hsim

/-- Any queried winning key `key v in seen_final \ seen` is caught by some `targetIdx < T`. -/
public theorem prob_seen_queried_le_sum_track [DecidableEq Salt] [DecidableEq X] {α : Type}
    (a : Salt) (H0 : Salt × X → G₀) (r : X → G₀) (key : α → X) (win : α → Bool)
    (p : ProbOracleComp (fun _ : Salt × X => G₀) α) :
    ∀ (T : ℕ), p.IsQueryBounded T → ∀ (seen : List X) (rc : ℕ),
      Pr[(ProbOracleComp.runState p (vesSeenOracle a H0 r)).run seen >>=
          fun ⟨v, s⟩ => pure (win v && decide (key v ∈ s) && decide (key v ∉ seen))] ≤
      ∑ idx : Fin T,
        Pr[(ProbOracleComp.runState p (vesTrackOracle a H0 r (rc + idx.val))).run
            ⟨seen, rc, none⟩ >>=
          fun ⟨v, sim⟩ => pure (win v && decide (sim.planted = some (key v)))] := by
  induction p with
  | pure v =>
    intro T _ seen rc
    by_cases hm : key v ∈ seen <;> simp [hm, ProbComp.eval_pure]
  | liftBind q cont ih =>
    intro T hq seen rc
    cases q with
    | inl d =>
      simp_rw [prob_runState_inl, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
        ih c T ((OracleComp.IsCostBounded.liftBind_iff.mp hq).2 c) seen rc) (by positivity)
    | inr q =>
      rcases q with ⟨a', x⟩
      have ⟨hle, hc_raw⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
      simp only [Sum.elim_inr] at hle hc_raw
      cases T with
      | zero => omega
      | succ T' =>
        simp_rw [runState_liftBind_inr]
        dsimp only [vesSeenOracle, vesTrackOracle, StateT.run]
        by_cases ha : a' = a
        · subst ha
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, pure_bind]
          by_cases hmem : x ∈ seen
          · simp only [hmem, ↓reduceIte, Fin.sum_univ_castSucc]
            exact (ih (r x) T' (by simpa using hc_raw (r x)) seen rc).trans
              (le_add_of_nonneg_right ENNReal.toReal_nonneg)
          · simp only [hmem, ↓reduceIte, Fin.sum_univ_succ, Fin.val_zero, add_zero, Fin.val_succ,
              pure_bind,
              show ∀ j : Fin T', rc + (j.val + 1) = (rc + 1) + j.val from fun _ => by omega,
              show ∀ j : Fin T', ¬ rc = rc + 1 + j.val from fun _ => by omega]
            have hsplit := prob_bind_le_add_of_imp
              ((ProbOracleComp.runState (cont (r x)) (vesSeenOracle a' H0 r)).run (x :: seen))
              (fun ⟨v, s⟩ => win v && decide (key v ∈ s) && decide (key v ∉ seen))
              (fun ⟨v, _⟩ => win v && decide (x = key v))
              (fun ⟨v, s⟩ => win v && decide (key v ∈ s) && decide (key v ∉ x :: seen))
              fun ⟨v, s⟩ h => by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
                rcases h with ⟨⟨hw, hms⟩, hns⟩
                exact (em (x = key v)).imp (fun hx => ⟨hw, hx⟩) fun hx =>
                  ⟨⟨hw, hms⟩, fun hm => (List.mem_cons.mp hm).elim (fun e => hx e.symm) hns⟩
            have hhead := (prob_bind_eq_of_eval_map _ _ _
              (eval_track_map_fst a' H0 r rc (cont (r x)) ⟨x :: seen, rc + 1, some x⟩)
              fun ⟨v, _⟩ => win v && decide (x = key v)).symm.trans (congrArg (fun q => Pr[q]) (by
                simpa only [Option.some.injEq] using runState_track_planted_invariant a' H0 r rc x
                  (cont (r x)) (fun v o => win v && decide (o = some (key v)))
                  (x :: seen) (rc + 1))).symm
            have hih := ih (r x) T' (by simpa using hc_raw (r x)) (x :: seen) (rc + 1)
            dsimp only [StateT.run] at hsplit hhead hih
            linarith [hsplit, hhead, hih]
        · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, pure_bind, Fin.sum_univ_castSucc]
          exact (ih (H0 (a', x)) T' (by simpa using hc_raw (H0 (a', x))) seen rc).trans
            (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- Slice-level unforgeability reduction on a uniform slice `r : X -> G0`: decomposes winning into
an unqueried guess (`<= 1 / |G0|`) plus the sum over `T` planted target indices. -/
public theorem avg_plantSlice_unforge_le [Fintype X] [DecidableEq X] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq G₀] {α : Type} {T : ℕ}
    (a : Salt) (H0 : Salt × X → G₀) (key : α → X) (tgt : α → G₀) (ok : α → Bool)
    (p : ProbOracleComp (fun _ : Salt × X => G₀) α) (hp : p.IsQueryBounded T) :
    (Fintype.card (X → G₀) : ℝ)⁻¹ * ∑ r : X → G₀,
      Pr[(p.run fun q => pure (plantSlice a H0 r q)) >>= fun v =>
        pure (ok v && decide (r (key v) = tgt v))] ≤
    (1 : ℝ) / (Fintype.card G₀ : ℝ) +
      ∑ idx : Fin T, (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀,
        (Fintype.card (X → G₀) : ℝ)⁻¹ * ∑ r : X → G₀,
          Pr[(ProbOracleComp.runState p
              (vesPlantOracle a (plantSlice a H0 r) idx.val y)).run ⟨[], 0, none⟩ >>=
            fun ⟨v, sim⟩ =>
              pure (ok v && decide (sim.planted = some (key v)) && decide (y = tgt v))] := by
  have hpart (r : X → G₀) :
      Pr[(p.run fun q => pure (plantSlice a H0 r q)) >>= fun v =>
        pure (ok v && decide (r (key v) = tgt v))] ≤
      Pr[(ProbOracleComp.runState p (vesSeenOracle a H0 r)).run [] >>= fun ⟨v, s⟩ =>
        pure (ok v && decide (key v ∉ s) && decide (r (key v) = tgt v))] +
      ∑ idx : Fin T, trackProb a H0 r idx.val
        (fun v x y => ok v && decide (x = key v) && decide (y = tgt v)) p ⟨[], 0, none⟩ := by
    rw [← prob_bind_eq_of_eval_map _ _ _ (eval_seen_map_fst a H0 r p [])
      fun v => ok v && decide (r (key v) = tgt v)]
    have hsp := prob_bind_le_add_of_imp
      ((ProbOracleComp.runState p (vesSeenOracle a H0 r)).run [])
      (fun ⟨v, _⟩ => ok v && decide (r (key v) = tgt v))
      (fun ⟨v, s⟩ => ok v && decide (key v ∉ s) && decide (r (key v) = tgt v))
      (fun ⟨v, s⟩ => (ok v && decide (r (key v) = tgt v)) && decide (key v ∈ s) &&
        decide (key v ∉ ([] : List X)))
      fun ⟨v, s⟩ h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.not_mem_nil, not_false_eq_true,
          and_true] at h ⊢
        by_cases hm' : key v ∈ s
        · exact Or.inr ⟨h, hm'⟩
        · exact Or.inl ⟨⟨h.1, hm'⟩, h.2⟩
    refine hsp.trans (add_le_add le_rfl ((prob_seen_queried_le_sum_track a H0 r key
      (fun v => ok v && decide (r (key v) = tgt v)) p T hp [] 0).trans_eq ?_))
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [zero_add, trackProb]
    refine congrArg (fun q => Pr[q]) (congrArg (_ >>= ·) (funext fun ⟨v, sim⟩ => ?_))
    cases sim.planted with
    | none => simp
    | some x => by_cases hx : x = key v <;> simp [hx, eq_comm]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun r _ => hpart r
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have hunq := sum_seen_unqueried_le a H0 key tgt ok p [] (fun _ => Classical.arbitrary G₀)
  simp only [sliceAgree, List.not_mem_nil, false_implies, implies_true,
    Finset.filter_true, Finset.card_univ] at hunq
  have htrk (idx : Fin T) := sum_track_eq_plant a H0 idx.val
    (fun v x y => ok v && decide (x = key v) && decide (y = tgt v)) p [] 0
    (fun _ => Classical.arbitrary G₀)
  simp only [sliceAgree, List.not_mem_nil, false_implies, implies_true, ↓reduceIte] at htrk
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hunq (by positivity)).trans_eq ?_) ?_
  · field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X → G₀)),
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G₀))]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ => ?_
    dsimp only [trackProb]
    rw [htrk idx, mul_left_comm, Finset.mul_sum]
    refine (congrArg _ (Finset.sum_congr rfl fun y _ =>
      congrArg _ (Finset.sum_congr rfl fun r _ =>
        congrArg (fun q => Pr[q]) (congrArg (_ >>= ·) (funext fun ⟨v, sim⟩ => ?_))))).le
    congr 1
    cases sim.planted <;> simp

end Couplings

end Cslib.Crypto.AIROM.SaltedVerifiableEncSig.Internal
