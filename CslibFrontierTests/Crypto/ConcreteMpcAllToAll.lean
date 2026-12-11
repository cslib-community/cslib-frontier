/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.AllToAllConcrete

/-!
# Usability client for `CslibFrontier.Crypto.Protocols.MPC.AllToAllConcrete`

Temporary end-to-end client module exercising schedule counting, inbox projection, sample/query
cost budgets, coalition non-interference vs distinct-inbox separation, broadcast representability
vs equivocation separation, and noisy-oracle `CloseTo` stability / `semiHonestAdvantage` bounds.
-/

namespace CslibFrontierTests.Crypto.ConcreteMpcAllToAll

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-! ### 1. Schedule counts, `Received` projection, and zero-sample cost budget -/

example :
    (allPairs 3).length = 9 ∧
      (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)).length = 9 ∧
      ((1 : Fin 3), (2 : Fin 3)) ∈ allPairs 3 ∧
      ((allPairs 3).countP fun p => decide (p.2 = 1)) = 3 ∧
      (let inbox₁ : Fin 3 → ZMod 7 := fun s => (s.val : ZMod 7)
       let inbox₂ : Fin 3 → ZMod 7 := fun s => (s.val + 1 : ZMod 7)
       let offTarget : List (Fin 3 × Fin 3) := [(1, 1), (0, 2)]
       receivedScheduleOfInbox (spec := noOracleSpec) 0 inbox₁ offTarget =
         receivedScheduleOfInbox (spec := noOracleSpec) 0 inbox₂ offTarget) ∧
      (let inbox : Fin 3 → ZMod 7 := fun s => (2 * s.val : ZMod 7)
       receivedAt (spec := noOracleSpec) 1 2 (allPairs 3)
           (receivedScheduleOfInbox (spec := noOracleSpec) 2 inbox (allPairs 3)) =
         some (2 : ZMod 7)) ∧
      OracleComp.IsCostBounded (fun _ => 7)
        ((msgStepsWith (spec := noOracleSpec) (fun s (x : ZMod 7) _ => (s.val : ZMod 7) + x)
          (fun _ _ msgs => msgs 0 + msgs 2) (allPairs 3)).run
          (fun i => ((i.val : ZMod 7), fun _ => 0)))
        0 := by
  refine ⟨(allPairs_length 3).trans (by decide),
    (allToAllSchedule_length 3 (spec := noOracleSpec) (ZMod 7)).trans (by decide),
    mem_allPairs (1, 2), allPairs_receiver_count 3 1, ?_, ?_, ?_⟩
  · rw [receivedScheduleOfInbox_eq_iff]
    intro p hp h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact absurd h0 (by decide)
  · exact (receivedAt_receivedScheduleOfInbox 1 2 (fun s => (2 * s.val : ZMod 7))).trans
      (by decide)
  · exact isCostBounded_msgStepsWith_run (fun _ => 7) _ _ (allPairs 3) _

/-! ### 2. Coalition non-interference on `{0}` vs sharp `= 1` separation on `{1}` -/

example (W₁ W₂ : ℕ → MultiOracleWorld noOracleSpec) :
    let send₁ : (i : Fin 2) → Unit → Fin 2 → ℕ := fun s () r => s.val + 5 * r.val
    let send₂ : (i : Fin 2) → Unit → Fin 2 → ℕ := fun s () _ => s.val
    let Within₀ : ℕ → ℕ → (∀ _ : ℕ, ((i : ({(0 : Fin 2)} : Finset (Fin 2))) →
        (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    let Within₁ : ℕ → ℕ → (∀ _ : ℕ, ((i : ({(1 : Fin 2)} : Finset (Fin 2))) →
        (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    (((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith (W₁ 0)
        (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict =
      ((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith (W₂ 0)
        (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict) ∧
    Game.IndistinguishableWithin
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith (W₁ κ)
          (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith (W₂ κ)
          (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      Within₀ (fun _ _ => 0) ∧
    Game.advantage
      ((((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith (W₁ 0)
        (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
          fun r => ProbComp.eval (coalitionDiffDistinguisher (spec := noOracleSpec)
            {(1 : Fin 2)} 0 1 (Finset.mem_singleton.mpr rfl) 5 0 r))
      ((((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith (W₂ 0)
        (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
          fun r => ProbComp.eval (coalitionDiffDistinguisher (spec := noOracleSpec)
            {(1 : Fin 2)} 0 1 (Finset.mem_singleton.mpr rfl) 5 0 r)) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith (W₁ κ)
          (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        (((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith (W₂ κ)
          (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict).bind
            fun r => ProbComp.eval (D κ r))
      Within₁ (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro send₁ send₂ Within₀ Within₁
  have heq : ∀ (_ : ℕ) (s r : Fin 2), r ∈ ({(0 : Fin 2)} : Finset (Fin 2)) →
      send₁ s () r = send₂ s () r := by
    intro _ s r hr
    have hr0 : r = 0 := Finset.mem_singleton.mp hr
    subst hr0
    simp only [send₁, send₂, Fin.val_zero, mul_zero, add_zero]
  have hadv := advantage_allToAll_coalition_diff_eq_one (spec := noOracleSpec)
    (send₁ := send₁) (send₂ := send₂)
    (finish₁ := fun _ _ _ => ()) (finish₂ := fun _ _ _ => ())
    (W₁ 0) (W₂ 0) (fun _ => ()) {(1 : Fin 2)} 0 1 (Finset.mem_singleton.mpr rfl) 0 (by decide)
  rw [show send₁ 0 () 1 = 5 from rfl] at hadv
  refine ⟨allToAllStepsWith_restrict_evalWith_eq_of_eq_on _ _ _ _ (W₁ 0) (W₂ 0) _ _ (heq 0),
    allToAllStepsWith_restrict_indistinguishableWithin _ _ _ _ W₁ W₂ _ _ heq _,
    hadv, ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt 0 0
    (coalitionDiffDistinguisher (spec := noOracleSpec) {(1 : Fin 2)} 0 1
      (Finset.mem_singleton.mpr rfl) 5)
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
    (by rw [hadv]; norm_num)

/-! ### 3. Broadcast representability vs sharp `= 1` equivocation separation (`ZMod 7`) -/

example (W₁ W₂ : ℕ → MultiOracleWorld noOracleSpec)
    (payloadBad : (i : Fin 3) → Unit → ZMod 7)
    (finishBad : (i : Fin 3) → Unit → (Fin 3 → ZMod 7) → Unit) :
    let sendGood : (i : Fin 3) → ZMod 7 → Fin 3 → ZMod 7 := fun _ x _ => 2 * x
    let sendBad : (i : Fin 3) → Unit → Fin 3 → ZMod 7 := fun s () r => (s.val : ZMod 7) + r.val
    let xGood : Fin 3 → ZMod 7 := fun i => (i.val : ZMod 7)
    let Within : ℕ → ℕ → (∀ _ : ℕ, ((i : Fin 3) →
        (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)).Received i) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    (∃ payload,
      (allToAllStepsWith 3 (spec := noOracleSpec) sendGood
          (fun _ _ msgs => msgs 0 + msgs 2)).evalWith (W₁ 0) xGood =
        (broadcastSteps 3 payload (fun _ _ msgs => msgs 0 + msgs 2)).evalWith (W₁ 0) xGood) ∧
    Game.IndistinguishableWithin
      (fun D κ =>
        ((allToAllStepsWith 3 (spec := noOracleSpec) sendGood (fun _ _ _ => ())).evalWith (W₁ κ)
          xGood).bind fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((broadcastSteps 3 (spec := noOracleSpec) (fun _ x => 2 * x)
          (fun _ _ _ => ())).evalWith (W₂ κ) xGood).bind fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) ∧
    (¬ ∃ payload : (i : Fin 3) → Unit → ZMod 7,
      (allToAllStepsWith 3 (spec := noOracleSpec) sendBad (fun _ _ _ => ())).evalWith (W₁ 0)
          (fun _ => ()) =
        (broadcastSteps 3 payload (fun _ _ _ => ())).evalWith (W₁ 0) (fun _ => ())) ∧
    Game.advantage
      (((allToAllStepsWith 3 (spec := noOracleSpec) sendBad (fun _ _ _ => ())).evalWith (W₁ 0)
        (fun _ => ())).bind
          fun r => ProbComp.eval (equivocateDistinguisher (spec := noOracleSpec) 1 0 2 0 r))
      (((broadcastSteps 3 (spec := noOracleSpec) payloadBad finishBad).evalWith (W₂ 0)
        (fun _ => ())).bind
          fun r => ProbComp.eval (equivocateDistinguisher (spec := noOracleSpec) 1 0 2 0 r)) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        ((allToAllStepsWith 3 (spec := noOracleSpec) sendBad (fun _ _ _ => ())).evalWith (W₁ κ)
          (fun _ => ())).bind fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((broadcastSteps 3 (spec := noOracleSpec) payloadBad finishBad).evalWith (W₂ κ)
          (fun _ => ())).bind fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro sendGood sendBad xGood Within
  have hadv := advantage_allToAllStepsWith_equivocate_eq_one (spec := noOracleSpec)
    (send := sendBad) (payload := payloadBad)
    (finish₁ := fun _ _ _ => ()) (finish₂ := finishBad)
    (W₁ 0) (W₂ 0) (fun _ => ()) 1 0 2 0 (by decide)
  refine ⟨(exists_broadcastSteps_evalWith_eq_iff _ _ (W₁ 0) _).mpr fun _ _ _ => rfl,
    allToAllStepsWith_indistinguishableWithin_broadcast _ _ _ _ W₁ W₂ _ (fun _ _ _ => rfl) _,
    ?_, hadv, ?_⟩
  · intro h
    have heq := (exists_broadcastSteps_evalWith_eq_iff _ _ (W₁ 0) (fun _ => ())).mp h 1 0 2
    exact absurd heq (by decide)
  · exact Game.IndistinguishableWithin.not_of_lt 0 0
      (equivocateDistinguisher (spec := noOracleSpec) 1 0 2)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [hadv]; norm_num)

/-! ### 4. `oracleBroadcastProtocol` oracle budget, `CloseTo`, and `semiHonestAdvantage` -/

example :
    let coinSumSpec : MultiOracleSpec :=
      { Op := Unit, arity := fun _ => 2, Query := fun _ _ => Unit, Answer := fun _ _ => Fin 2 }
    let exactZeroWorld : MultiOracleWorld coinSumSpec := fun _ _ => pure (fun _ => (0 : Fin 2))
    let noisyCoinWorld : MultiOracleWorld coinSumSpec :=
      fun _ _ => (fun (k : Fin 8) (_ : Fin 2) => if k = 0 then (1 : Fin 2) else 0) <$>
        ProbComp.unifFin 7
    let proto := oracleBroadcastProtocol (spec := coinSumSpec) () (fun _ _ => ())
      (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
    let f : Functionality 2 (fun _ => Unit) (fun _ => Fin 2) :=
      Functionality.ofDeterministic (fun _ _ => (0 : Fin 2))
    let S : CoalitionSimulator
        (.oracle (spec := coinSumSpec) () (Function.Embedding.refl (Fin 2)) ::
          allToAllSchedule 2 (spec := coinSumSpec) (Fin 2))
        (fun _ => Unit) (fun _ => Unit) (fun _ => Fin 2) {(0 : Fin 2)} :=
      fun _ _ => pure fun i => oracleBroadcastView (spec := coinSumSpec) () i.val () 0 (fun _ => 0)
    let Within : ℕ → ℕ → (∀ _ : ℕ, ((i : ({(0 : Fin 2)} : Finset (Fin 2))) →
        PartyView (fun _ => Unit) (fun _ => Unit)
          (.oracle (spec := coinSumSpec) () (Function.Embedding.refl (Fin 2)) ::
            allToAllSchedule 2 (spec := coinSumSpec) (Fin 2)) i) ×
          (Fin 2 → Fin 2) → ProbComp Bool) → Prop :=
      fun _ b D => ∀ κ v, OracleComp.IsCostBounded (fun _ => 1) (D κ v) b
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 5)) (proto.run (fun _ => ())) 5 ∧
    CloseTo (proto.evalWith noisyCoinWorld (fun _ => ()))
      (proto.evalWith exactZeroWorld (fun _ => ())) ((1 / 8 : ℝ≥0) : ℝ≥0∞) ∧
    Game.IndistinguishableWithin
      (fun D κ => (proto.realJoint noisyCoinWorld {(0 : Fin 2)} (fun _ => ())).bind
        fun r => ProbComp.eval (D κ r))
      (fun D κ => (proto.realJoint exactZeroWorld {(0 : Fin 2)} (fun _ => ())).bind
        fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => (1 / 8 : ℝ≥0)) ∧
    ∀ D, semiHonestAdvantage proto noisyCoinWorld f {(0 : Fin 2)} S (fun _ => ()) D ≤
      (1 / 8 : ℝ≥0) := by
  intro coinSumSpec exactZeroWorld noisyCoinWorld proto f S Within
  have hclose : ∀ q : (i : Fin 2) → Unit,
      CloseTo (ProbComp.eval (noisyCoinWorld () q)) (ProbComp.eval (exactZeroWorld () q))
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
    intro q
    rw [show exactZeroWorld () q = pure (fun _ => (0 : Fin 2)) from rfl,
      show noisyCoinWorld () q =
        (fun (k : Fin 8) (_ : Fin 2) => if k = 0 then (1 : Fin 2) else 0) <$>
          ProbComp.unifFin 7 from rfl,
      ProbComp.eval_pure, ProbComp.eval_map, ProbComp.eval_unifFin, closeTo_pure_iff,
      PMF.toOuterMeasure_map_apply]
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
  refine ⟨isCostBounded_oracleBroadcastProtocol_run (spec := coinSumSpec) ()
      (Sum.elim (fun _ => 1) (fun _ => 5)) (fun _ _ => ()) (fun _ _ a => a)
      (fun _ msgs _ => msgs 0 + msgs 1) (fun _ => ()),
    oracleBroadcastProtocol_evalWith_closeTo (spec := coinSumSpec) () (fun _ _ => ())
      (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1) noisyCoinWorld exactZeroWorld
      (fun _ => ()) (hclose (fun _ => ())),
    oracleBroadcastProtocol_indistinguishableWithin_of_closeTo (spec := coinSumSpec) ()
      (fun _ _ => ()) (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
      (fun _ => noisyCoinWorld) (fun _ => exactZeroWorld) {(0 : Fin 2)} (fun _ _ => ())
      (ε := fun _ => (1 / 8 : ℝ≥0)) (fun _ => hclose (fun _ => ())) _, ?_⟩
  intro D
  have hzero : semiHonestAdvantage proto exactZeroWorld f {(0 : Fin 2)} S (fun _ => ()) D = 0 := by
    simp only [semiHonestAdvantage, proto, Protocol.realJoint, evalWith_oracleBroadcastProtocol,
      exactZeroWorld, Functionality.ofDeterministic, idealJoint, f, S, ProbComp.eval_pure,
      ProbComp.eval_bind, PMF.pure_bind, PMF.pure_map, zero_add]
    exact Game.advantage_self _
  have hle := semiHonestAdvantage_oracleBroadcastProtocol_le_add (spec := coinSumSpec) ()
    (fun _ _ => ()) (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
    exactZeroWorld noisyCoinWorld f {(0 : Fin 2)} S (fun _ => ()) D (hclose (fun _ => ())).symm
  rw [hzero, zero_add] at hle
  exact hle

end CslibFrontierTests.Crypto.ConcreteMpcAllToAll
