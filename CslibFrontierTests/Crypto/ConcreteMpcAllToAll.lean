/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.AllToAllConcrete
import Mathlib.Data.ZMod.Basic

/-!
# Concrete tests for `CslibFrontier.Crypto.Protocols.MPC.AllToAllConcrete`

Standalone concrete sanity tests exercising exact schedule/cost formulas, coalition
non-interference, broadcast characterization, `CloseTo` world stability, and sharp equivocation
and distinct-inbox separations across both `ZMod 7` and `ℕ`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

private abbrev coinSumSpec : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ _ := Unit
  Answer _ _ := Fin 2

private def exactZeroWorld : MultiOracleWorld coinSumSpec :=
  fun _ _ => pure (fun _ => (0 : Fin 2))

private noncomputable def noisyCoinWorld : MultiOracleWorld coinSumSpec :=
  fun _ _ => (fun (k : Fin 8) (_ : Fin 2) => if k = 0 then (1 : Fin 2) else 0) <$>
    ProbComp.unifFin 7

private theorem noisyCoinWorld_closeTo (q : (i : Fin 2) → Unit) :
    CloseTo (ProbComp.eval (noisyCoinWorld () q)) (ProbComp.eval (exactZeroWorld () q))
      ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  rw [exactZeroWorld, noisyCoinWorld, ProbComp.eval_pure, ProbComp.eval_map, ProbComp.eval_unifFin,
    closeTo_pure_iff, PMF.toOuterMeasure_map_apply]
  have hpre :
      ((fun (k : Fin 8) (_ : Fin 2) => if k = 0 then (1 : Fin 2) else 0) ⁻¹'
        ({fun _ : Fin 2 => (0 : Fin 2)}ᶜ)) = {0} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_compl_singleton_iff, Set.mem_singleton_iff,
      ne_eq, funext_iff]
    constructor
    · intro h
      by_contra hk
      exact h fun _ => ite_eq_right hk
    · rintro rfl h
      exact absurd (h 0) (by decide)
  rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_fin]
  norm_num

/-! ### 1. Exact schedule counts, `Received` projection, and cost bounds -/

example : (allPairs 3).length = 9 :=
  (allPairs_length 3).trans (by decide)

example : (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)).length = 9 :=
  (allToAllSchedule_length 3 (spec := noOracleSpec) (ZMod 7)).trans (by decide)

example : ((1 : Fin 3), (2 : Fin 3)) ∈ allPairs 3 :=
  mem_allPairs (1, 2)

example : ((allPairs 3).countP fun p => decide (p.2 = 1)) = 3 :=
  allPairs_receiver_count 3 1

example (inbox₁ inbox₂ : Fin 2 → ZMod 7) (h0 : inbox₁ 0 = inbox₂ 0)
    (h1 : inbox₁ 1 = inbox₂ 1) :
    receivedScheduleOfInbox (spec := noOracleSpec) 0 inbox₁ (allPairs 2) =
      receivedScheduleOfInbox (spec := noOracleSpec) 0 inbox₂ (allPairs 2) := by
  rw [receivedScheduleOfInbox_eq_iff]
  rintro ⟨s, _⟩ - _
  fin_cases s <;> dsimp only <;> first | exact h0 | exact h1

example (inbox : Fin 3 → ZMod 7) :
    receivedAt (spec := noOracleSpec) 1 2 (allPairs 3)
        (receivedScheduleOfInbox (spec := noOracleSpec) 2 inbox (allPairs 3)) =
      some (inbox 1) :=
  receivedAt_receivedScheduleOfInbox 1 2 inbox

example (cost : (ℕ ⊕ Σ op : coinSumSpec.Op, (s : Fin 2) → coinSumSpec.Query op s) → ℕ)
    (send : (i : Fin 2) → Unit → Fin 2 → Fin 2)
    (finish : (i : Fin 2) → Unit → (Fin 2 → Fin 2) → Fin 2)
    (st : (i : Fin 2) → Unit × (Fin 2 → Fin 2)) :
    OracleComp.IsCostBounded cost
      ((msgStepsWith (spec := coinSumSpec) send finish (allPairs 2)).run st) 0 :=
  isCostBounded_msgStepsWith_run cost send finish (allPairs 2) st

example (x : Fin 2 → Unit) :
    OracleComp.IsCostBounded (fun _ => 1)
      ((oracleBroadcastProtocol (spec := coinSumSpec) () (fun i _ => x i) (fun _ _ a => a)
        (fun _ msgs _ => msgs 0 + msgs 1)).run x) 1 :=
  isCostBounded_oracleBroadcastProtocol_run (spec := coinSumSpec) () (fun _ => 1)
    (fun i _ => x i) (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1) x

/-! ### 2. Coalition non-interference and broadcast characterization -/

example (W₁ W₂ : MultiOracleWorld noOracleSpec) :
    ((allToAllStepsWith 2 (spec := noOracleSpec) (fun s () r => s.val + 5 * r.val)
        (fun _ _ _ => ())).evalWith W₁ (fun _ => ())).map
          ({(0 : Fin 2)} : Finset (Fin 2)).restrict =
      ((allToAllStepsWith 2 (spec := noOracleSpec) (fun s () _ => s.val)
        (fun _ _ _ => ())).evalWith W₂ (fun _ => ())).map
          ({(0 : Fin 2)} : Finset (Fin 2)).restrict := by
  refine allToAllStepsWith_restrict_evalWith_eq_of_eq_on _ _ _ _ W₁ W₂ _ {(0 : Fin 2)} ?_
  intro s r hr
  have hr0 : r = 0 := Finset.mem_singleton.mp hr
  subst hr0
  simp only [Fin.val_zero, mul_zero, add_zero]

example (W₁ W₂ : ℕ → MultiOracleWorld noOracleSpec)
    (Within : ℕ → ULift.{1} ℕ →
      (∀ _ : ℕ, ((i : ({(0 : Fin 2)} : Finset (Fin 2))) →
        (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) (fun s () r => κ + s.val + 3 * r.val)
          (fun _ () _ => ())).evalWith (W₁ κ) (fun _ => ())).map
          ({(0 : Fin 2)} : Finset (Fin 2)).restrict).bind (fun r => ProbComp.eval (D κ r)))
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) (fun s () _ => κ + s.val)
          (fun _ () _ => ())).evalWith (W₂ κ) (fun _ => ())).map
          ({(0 : Fin 2)} : Finset (Fin 2)).restrict).bind (fun r => ProbComp.eval (D κ r)))
      Within (fun _ _ => 0) := by
  refine allToAllStepsWith_restrict_indistinguishableWithin _ _ _ _ W₁ W₂ _ {(0 : Fin 2)} ?_
    Within
  intro κ s r hr
  have hr0 : r = 0 := Finset.mem_singleton.mp hr
  subst hr0
  simp only [Fin.val_zero, mul_zero, add_zero]

example (W : MultiOracleWorld noOracleSpec) :
    ∃ payload : (i : Fin 2) → ZMod 7 → ZMod 7,
      (allToAllStepsWith 2 (spec := noOracleSpec) (fun _ x _ => 2 * x)
        (fun _ _ msgs => msgs 0 + msgs 1)).evalWith W (fun i : Fin 2 => (i.val : ZMod 7)) =
        (broadcastSteps 2 payload (fun _ _ msgs => msgs 0 + msgs 1)).evalWith W
          (fun i : Fin 2 => (i.val : ZMod 7)) :=
  (exists_broadcastSteps_evalWith_eq_iff _ _ W (fun i : Fin 2 => (i.val : ZMod 7))).mpr
    fun _ _ _ => rfl

example (W : MultiOracleWorld noOracleSpec) :
    ¬ ∃ payload : (i : Fin 2) → Unit → ZMod 7,
      (allToAllStepsWith 2 (spec := noOracleSpec) (fun _ _ r => (r.val : ZMod 7))
        (fun _ _ _ => ())).evalWith W (fun _ => ()) =
        (broadcastSteps 2 payload (fun _ _ _ => ())).evalWith W (fun _ => ()) := by
  intro h
  have heq := (exists_broadcastSteps_evalWith_eq_iff _ _ W (fun _ => ())).mp h 0 0 1
  exact absurd heq (by decide)

example (W₁ W₂ : ℕ → MultiOracleWorld noOracleSpec)
    (Within : ℕ → ULift.{1} ℕ →
      (∀ _ : ℕ, ((i : Fin 2) →
        (allToAllSchedule 2 (spec := noOracleSpec) (ZMod 7)).Received i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((allToAllStepsWith 2 (spec := noOracleSpec) (fun _ x _ => 2 * x + 1)
          (fun _ _ _ => ())).evalWith (W₁ κ) (fun i : Fin 2 => (i.val : ZMod 7))).bind
          (fun r => ProbComp.eval (D κ r)))
      (fun D κ =>
        ((broadcastSteps 2 (spec := noOracleSpec) (fun _ x => 2 * x + 1)
          (fun _ _ _ => ())).evalWith (W₂ κ) (fun i : Fin 2 => (i.val : ZMod 7))).bind
          (fun r => ProbComp.eval (D κ r)))
      Within (fun _ _ => 0) :=
  allToAllStepsWith_indistinguishableWithin_broadcast _ _ _ _ W₁ W₂ _ (fun _ _ _ => rfl) Within

/-! ### 3. `CloseTo` world stability at `ε = 1 / 8` -/

example (x : Fin 2 → Unit) :
    CloseTo
      ((oracleBroadcastProtocol (spec := coinSumSpec) () (fun i _ => x i)
        (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)).evalWith noisyCoinWorld x)
      ((oracleBroadcastProtocol (spec := coinSumSpec) () (fun i _ => x i)
        (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)).evalWith exactZeroWorld x)
      ((1 / 8 : ℝ≥0) : ℝ≥0∞) :=
  oracleBroadcastProtocol_evalWith_closeTo (spec := coinSumSpec) () (fun i _ => x i)
    (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1) noisyCoinWorld exactZeroWorld x
    (noisyCoinWorld_closeTo _)

example (x : ∀ _ : ℕ, Fin 2 → Unit)
    (Within : ℕ → ULift.{1} ℕ →
      (∀ _ : ℕ, ((i : ({(0 : Fin 2)} : Finset (Fin 2))) →
        PartyView (fun _ => Unit) (fun _ => Unit)
          (.oracle () (Function.Embedding.refl (Fin 2)) ::
            allToAllSchedule 2 (spec := coinSumSpec) (Fin 2)) i) ×
        (Fin 2 → Fin 2) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((oracleBroadcastProtocol (spec := coinSumSpec) () (fun _ _ => ())
          (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)).realJoint
          noisyCoinWorld {(0 : Fin 2)} (x κ)).bind fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((oracleBroadcastProtocol (spec := coinSumSpec) () (fun _ _ => ())
          (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)).realJoint
          exactZeroWorld {(0 : Fin 2)} (x κ)).bind fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => (1 / 8 : ℝ≥0)) :=
  oracleBroadcastProtocol_indistinguishableWithin_of_closeTo (spec := coinSumSpec) ()
    (fun _ _ => ()) (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
    (fun _ => noisyCoinWorld) (fun _ => exactZeroWorld) {(0 : Fin 2)} x
    (ε := fun _ => (1 / 8 : ℝ≥0)) (fun _ => noisyCoinWorld_closeTo _) Within

example (f : Functionality 2 (fun _ => Unit) (fun _ => Fin 2))
    (S : CoalitionSimulator
      (.oracle () (Function.Embedding.refl (Fin 2)) ::
        allToAllSchedule 2 (spec := coinSumSpec) (Fin 2))
      (fun _ => Unit) (fun _ => Unit) (fun _ => Fin 2) {(0 : Fin 2)})
    (x : Fin 2 → Unit)
    (D : ((i : ({(0 : Fin 2)} : Finset (Fin 2))) →
        PartyView (fun _ => Unit) (fun _ => Unit)
          (.oracle () (Function.Embedding.refl (Fin 2)) ::
            allToAllSchedule 2 (spec := coinSumSpec) (Fin 2)) i) ×
        (Fin 2 → Fin 2) → ProbComp Bool) :
    semiHonestAdvantage
        (oracleBroadcastProtocol (spec := coinSumSpec) () (fun _ _ => ())
          (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1))
        exactZeroWorld f {(0 : Fin 2)} S x D ≤
      semiHonestAdvantage
        (oracleBroadcastProtocol (spec := coinSumSpec) () (fun _ _ => ())
          (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1))
        noisyCoinWorld f {(0 : Fin 2)} S x D + (1 / 8 : ℝ≥0) :=
  semiHonestAdvantage_oracleBroadcastProtocol_le_add (spec := coinSumSpec) () (fun _ _ => ())
    (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1) noisyCoinWorld exactZeroWorld f
    {(0 : Fin 2)} S x D (noisyCoinWorld_closeTo _)

/-! ### 4. Sharp equivocation and coalition separations -/

example (v : (i : Fin 3) → (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)).Received i) :
    OracleComp.IsCostBounded (fun _ => 1)
      (equivocateDistinguisher (spec := noOracleSpec) 1 0 2 0 v) 0 :=
  isCostBounded_equivocateDistinguisher (fun _ => 1) 1 0 2 0 v

example (v : (i : ({(1 : Fin 2)} : Finset (Fin 2))) →
      (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) :
    OracleComp.IsCostBounded (fun _ => 1)
      (coalitionDiffDistinguisher (spec := noOracleSpec) {(1 : Fin 2)} 0 1
        (Finset.mem_singleton.mpr rfl) 1 0 v) 0 :=
  isCostBounded_coalitionDiffDistinguisher (fun _ => 1) {(1 : Fin 2)} 0 1
    (Finset.mem_singleton.mpr rfl) 1 0 v

example (payload : (i : Fin 3) → Unit → ZMod 7)
    (finish : (i : Fin 3) → Unit → (Fin 3 → ZMod 7) → Unit) :
    Game.advantage
      (((allToAllStepsWith 3 (spec := noOracleSpec) (fun s _ r => (s.val : ZMod 7) + r.val)
        (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).bind
        (fun r => ProbComp.eval (equivocateDistinguisher (spec := noOracleSpec) 1 0 2 0 r)))
      (((broadcastSteps 3 (spec := noOracleSpec) payload finish).evalWith noOracleWorld
        (fun _ => ())).bind
        (fun r => ProbComp.eval (equivocateDistinguisher (spec := noOracleSpec) 1 0 2 0 r))) = 1 :=
  advantage_allToAllStepsWith_equivocate_eq_one
    (send := fun s _ r => (s.val : ZMod 7) + r.val) (payload := payload)
    (finish₁ := fun _ _ _ => ()) (finish₂ := finish)
    noOracleWorld noOracleWorld (fun _ => ()) 1 0 2 0 (by decide)

example (payload : ∀ _ (_ : Fin 3), Unit → ZMod 7)
    (finish : ∀ _ (_ : Fin 3), Unit → (Fin 3 → ZMod 7) → Unit) (cost : ℕ → ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, ((i : Fin 3) →
          (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)).Received i) → ProbComp Bool) κ =>
        ((allToAllStepsWith 3 (spec := noOracleSpec) (fun s _ r => (s.val : ZMod 7) + r.val)
          (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).bind
          (fun r => ProbComp.eval (D κ r)))
      (fun D κ =>
        ((broadcastSteps 3 (spec := noOracleSpec) (payload κ) (finish κ)).evalWith noOracleWorld
          (fun _ => ())).bind
          (fun r => ProbComp.eval (D κ r)))
      (fun _ (_ : ULift.{1} ℕ) D => ∀ κ v, OracleComp.IsCostBounded cost (D κ v) 0)
      (fun _ _ => (3 / 4 : ℝ≥0)) :=
  not_broadcastSteps_indistinguishableWithin_of_equivocate cost
    (send := fun _ s _ r => (s.val : ZMod 7) + r.val) (payload := payload)
    (finish₁ := fun _ _ _ _ => ()) (finish₂ := finish)
    (fun _ => noOracleWorld) (fun _ => noOracleWorld) (fun _ _ => ())
    0 (ULift.up 0) 1 0 2 (by decide) (fun _ _ => (3 / 4 : ℝ≥0)) (by norm_num)

example :
    Game.advantage
      ((((allToAllStepsWith 2 (spec := noOracleSpec) (fun _ _ r => r.val)
        (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).map
        ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
        (fun r' => ProbComp.eval
          (coalitionDiffDistinguisher (spec := noOracleSpec) {(1 : Fin 2)} 0 1
            (Finset.mem_singleton.mpr rfl) 1 0 r')))
      ((((allToAllStepsWith 2 (spec := noOracleSpec) (fun _ _ r => 2 * r.val)
        (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).map
        ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
        (fun r' => ProbComp.eval
          (coalitionDiffDistinguisher (spec := noOracleSpec) {(1 : Fin 2)} 0 1
            (Finset.mem_singleton.mpr rfl) 1 0 r'))) = 1 :=
  advantage_allToAll_coalition_diff_eq_one
    (send₁ := fun _ _ r => r.val) (send₂ := fun _ _ r => 2 * r.val)
    (finish₁ := fun _ _ _ => ()) (finish₂ := fun _ _ _ => ())
    noOracleWorld noOracleWorld (fun _ => ()) {(1 : Fin 2)} 0 1
    (Finset.mem_singleton.mpr rfl) 0 (by decide)

example (cost : ℕ → ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, ((i : ({(1 : Fin 2)} : Finset (Fin 2))) →
          (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) → ProbComp Bool) κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) (fun _ _ r => r.val)
          (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).map
          ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind (fun r => ProbComp.eval (D κ r)))
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) (fun _ _ r => 2 * r.val)
          (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).map
          ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind (fun r => ProbComp.eval (D κ r)))
      (fun _ (_ : ULift.{1} ℕ) D => ∀ κ v, OracleComp.IsCostBounded cost (D κ v) 0)
      (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_allToAll_coalition_indistinguishableWithin_of_diff cost
    (send₁ := fun _ _ _ r => r.val) (send₂ := fun _ _ _ r => 2 * r.val)
    (finish₁ := fun _ _ _ _ => ()) (finish₂ := fun _ _ _ _ => ())
    (fun _ => noOracleWorld) (fun _ => noOracleWorld) (fun _ _ => ())
    {(1 : Fin 2)} 0 (ULift.up 0) 0 1 (Finset.mem_singleton.mpr rfl) (by decide)
    (fun _ _ => (1 / 4 : ℝ≥0)) (by norm_num)

example (payload : ∀ _ (_ : Fin 2), Unit → ℕ)
    (finish : ∀ _ (_ : Fin 2), Unit → (Fin 2 → ℕ) → Unit) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, ((i : Fin 2) →
          (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) → ProbComp Bool) κ =>
        ((allToAllStepsWith 2 (spec := noOracleSpec) (fun _ _ r => r.val)
          (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).bind
          (fun r => ProbComp.eval (D κ r)))
      (fun D κ =>
        ((broadcastSteps 2 (spec := noOracleSpec) (payload κ) (finish κ)).evalWith noOracleWorld
          (fun _ => ())).bind
          (fun r => ProbComp.eval (D κ r)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  m2_equivocate_not_broadcastSteps payload finish 0 (fun _ _ => (1 / 2 : ℝ≥0)) (by norm_num)
