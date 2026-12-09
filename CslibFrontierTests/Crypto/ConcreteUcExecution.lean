/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete UC execution tests and sharpness witnesses

Private end-to-end tests exercising all `11` public theorems in
`CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete` together with local sharpness witnesses:

1. Tight `execMachine`, `exec`, and `permuteEnv` budgets plus `0`-external-query invariance with
   private coins.
2. Per-port `execMachine` closeness, handle-level `closeTo_eval_exec_of_adversary`, joint
   protocol-and-adversary composition, `{Resource := ULift ℕ}` and `ucWithinCalls` transfers, a
   non-reflexive `2`-hop heterogeneous-state `Game.IndistinguishableWithin.hybrid` chain, and
   unbounded-query state representation (`eval_exec_eq_of_protocol_represent`) in `< 1` regimes.
3. Exact `= 1` call-budget threshold (`k = 3`, `≤ 2` vs `3`) and `{NetQ NetR}`-polymorphic
   two-sided static-corruption boundary (`0 ∈ {0}` vs `1 ∉ {0}`) separations via
   `Game.IndistinguishableWithin.not_of_lt`.
4. Statistical per-query sharpness (`d = 3, q = 2`: exact `7 / 16` vs upper bound `1 / 2 < 1` and
   direct `Game.IndistinguishableWithin.not_of_lt` refutation of a `1 / 4` query-independent bound).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcExecution

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Local concrete protocols, adversaries, and probe environments -/

private def silentProtocol (n : ℕ) : Protocol n Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => pure none
        | .inr _ => pure () }

private def thresholdProtocol (n k : ℕ) : Protocol n Unit Bool Unit Unit :=
  fun _ _ =>
    { State := ℕ
      init := pure 0
      handle
        | .inl _ => StateT.mk fun s => pure (if k ≤ s + 1 then some true else none, s + 1)
        | .inr _ => pure () }

private def revealProtocol (n : ℕ) : Protocol n Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => pure (some true)
        | .inr _ => pure () }

private def bernoulliProtocol (n d : ℕ) : Protocol n Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => StateT.mk fun s =>
            ProbOracleComp.sample do
              let u ← ProbComp.unifFin d
              pure (if u.val = 0 then some true else none, s)
        | .inr _ => pure () }

private def thresholdProbeEnv {n : ℕ} (i : Fin n) :
    ℕ → Environment n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit)
  | 0 => fun _ _ => pure false
  | 1 => fun _ _ => do
      let o ← queryParty i ()
      pure (o == some true)
  | m + 2 => fun κ z => do
      let _ ← queryParty i ()
      thresholdProbeEnv i (m + 1) κ z

private def honestRevealEnv {n : ℕ} {AdvQ AdvR : Type} (i : Fin n) :
    Environment n Unit Bool AdvQ AdvR :=
  fun _ _ => do
    let o ← queryParty i ()
    pure o.isSome

private def corruptRevealEnv {n : ℕ} {NetQ NetR : Type} (i : Fin n) :
    Environment n Unit Bool (RoutedNetQ n Unit NetQ) (RoutedNetR Bool NetR) :=
  fun _ _ => do
    let r ← queryAdv (.inl (i, ()))
    pure (match r with | .inl o => o.isSome | .inr _ => false)

private def bernoulliProbeEnv {n : ℕ} {AdvQ AdvR : Type} (i : Fin n) :
    ℕ → Environment n Unit Bool AdvQ AdvR
  | 0 => fun _ _ => pure false
  | m + 1 => fun κ z => do
      let o ← queryParty i ()
      let rest ← bernoulliProbeEnv i m κ z
      pure (o.isSome || rest)

private def twiceAdv :
    ExecAdversary 2 Unit Bool Unit Unit (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q => StateT.mk fun s => do
        let _ ← queryNet q
        let r ← queryNet q
        pure (r, s) }

private def privateCoinEnv {AdvQ AdvR : Type} : Environment 2 Unit Bool AdvQ AdvR :=
  fun _ _ => do
    let u ← ProbOracleComp.sample (ProbComp.unifFin 3)
    pure (u.val == 0)

private def taggedBernoulliProtocol : Protocol 2 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | .inl _ => StateT.mk fun b =>
            ProbOracleComp.sample do
              let u ← ProbComp.unifFin 7
              pure (if u.val = 0 then some true else none, !b)
        | .inr _ => StateT.mk fun b => pure ((), !b) }

private def noisyDummyAdv :
    ExecAdversary 2 Unit Bool Unit Unit (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q => StateT.mk fun s => do
        let r ← queryNet q
        let u ← ProbOracleComp.sample (ProbComp.unifFin 15)
        pure (if u = 0 then .inl (some true) else r, s) }

/-! ### Shared local lemmas -/

private theorem bernoulliProtocol_isBounded (n d κ : ℕ) (C : Finset (Fin n)) :
    (bernoulliProtocol n d κ C).IsBounded 1 := by
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | _
  · refine Machine.isQueryBounded_sample ?_
    exact (OracleComp.IsCostBounded.query d).bind fun _ => .pure _ 0
  · exact .pure _ _

private theorem twiceAdv_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (twiceAdv κ C).IsBounded 2 := by
  refine ⟨.pure _ _, fun q s => ?_⟩
  exact ((OracleComp.IsCostBounded.query (Sum.inr q)).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr q)).bind fun _ => .pure _ 0).mono (by omega)

private theorem twiceAdv_isExtQueryBounded (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 Unit Unit) (s : Unit) :
    ProbOracleComp.IsQueryBounded (((twiceAdv κ C).handle q).run s) 2 :=
  ((twiceAdv_isBounded κ C).2 q s).of_le fun r => by cases r <;> simp

private theorem thresholdProbeEnv_isQueryBounded {n : ℕ} (i : Fin n) (k κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (thresholdProbeEnv i k κ z) k := by
  induction k with
  | zero => exact .pure _ _
  | succ m ih =>
    cases m with
    | zero => exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    | succ r =>
      have hq : OracleComp.IsQueryBounded
          (queryParty (n := n) (In := Unit) (Out := Bool)
            (AdvQ := RoutedNetQ n Unit Unit) (AdvR := RoutedNetR Bool Unit) i ()) 1 :=
        OracleComp.IsCostBounded.query _
      exact (hq.bind fun _ => ih).mono (by omega)

private theorem bernoulliProbeEnv_isExtQueryBounded {n : ℕ} {AdvQ AdvR : Type}
    (i : Fin n) (q κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (bernoulliProbeEnv (AdvQ := AdvQ) (AdvR := AdvR) i q κ z) q := by
  induction q with
  | zero => exact .pure _ _
  | succ m ih =>
    have hq : ProbOracleComp.IsQueryBounded
        (queryParty (n := n) (In := Unit) (Out := Bool) (AdvQ := AdvQ) (AdvR := AdvR) i ()) 1 :=
      ProbOracleComp.IsQueryBounded.query _
    exact (hq.bind fun _ => ih.bind fun _ => .pure _ 0).mono (by omega)

private theorem taggedBernoulli_represent_step (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × Unit) ⊕ Unit) (b : Bool) :
    (Machine.closeEval (((taggedBernoulliProtocol κ C).handle q).run b)).map
        (Prod.map _root_.id fun _ : Bool => ()) =
      Machine.closeEval (((bernoulliProtocol 2 7 κ C).handle q).run ()) := by
  rcases q with ⟨_, _⟩ | _
  · change (ProbComp.unifFin 7 >>= fun u =>
        pure (if u.val = 0 then some true else none, !b)).eval.map
          (Prod.map _root_.id fun _ : Bool => ()) =
      (ProbComp.unifFin 7 >>= fun u =>
        pure (if u.val = 0 then some true else none, ())).eval
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map, id_eq]
  · change (PMF.pure ((), !b)).map (Prod.map _root_.id fun _ : Bool => ()) = PMF.pure ((), ())
    rw [PMF.pure_map]

private theorem closeTo_unifFin_decide_zero_false (d : ℕ) :
    CloseTo ((PMF.uniformOfFintype (Fin (d + 1))).map fun u => decide (u = 0)) (PMF.pure false)
      (((1 : ℝ≥0) / ((d : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [closeTo_pure_iff, show ({false}ᶜ : Set Bool) = {true} by ext b; cases b <;> simp,
    PMF.toOuterMeasure_apply_singleton, PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply,
    Fintype.card_fin, ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_add,
    ENNReal.coe_natCast, ENNReal.coe_one, div_eq_mul_inv, one_mul, Nat.cast_add, Nat.cast_one]

private theorem closeTo_bernoulliProtocol_silent (n d κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × Unit) ⊕ Unit) (s : Unit) :
    CloseTo
      ((Machine.closeEval (((bernoulliProtocol n d κ C).handle q).run s)).map
        (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((silentProtocol n κ C).handle q).run s))
      (((1 : ℝ≥0) / ((d : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := by
  simp only [Prod.map_id, PMF.map_id]
  rcases q with ⟨i, u⟩ | _
  · let f : Bool → Option Bool × Unit := fun b => (if b then some true else none, ())
    have hL : (Machine.closeEval (((bernoulliProtocol n d κ C).handle (.inl (i, u))).run s)) =
        ((PMF.uniformOfFintype (Fin (d + 1))).map fun v => decide (v = 0)).map f := by
      change (ProbComp.unifFin d >>= fun v =>
          pure (if v.val = 0 then some true else none, ())).eval = _
      rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.map_comp, PMF.map]
      congr 1; funext v
      simp only [ProbComp.eval_pure, Function.comp_apply, f, decide_eq_true_eq, Fin.ext_iff,
        Fin.val_zero]
    have hR : Machine.closeEval (((silentProtocol n κ C).handle (.inl (i, u))).run s) =
        (PMF.pure false).map f := by
      change PMF.pure (none, ()) = _
      rw [PMF.pure_map]; rfl
    change CloseTo
      (Machine.closeEval (((bernoulliProtocol n d κ C).handle (.inl (i, u))).run s))
      (Machine.closeEval (((silentProtocol n κ C).handle (.inl (i, u))).run s)) _
    erw [hL, hR]
    exact (closeTo_unifFin_decide_zero_false d).map f
  · exact (CloseTo.refl _).mono zero_le

private theorem closeTo_noisyDummy_dummy_step (κ : ℕ) (C : Finset (Fin 2)) {σ : Type}
    (O : (q : RoutedNetQ 2 Unit Unit) → StateT σ PMF (RoutedNetR Bool Unit))
    (a : RoutedNetQ 2 Unit Unit) (sA : Unit) (sσ : σ) :
    CloseTo
      ((ProbOracleComp.runWith O (((noisyDummyAdv κ C).handle a).run sA) sσ).map
        (Prod.map (Prod.map _root_.id _root_.id) _root_.id))
      (ProbOracleComp.runWith O (((dummyAdversary 2 _ _ κ C).handle a).run sA) sσ)
      (((1 : ℝ≥0) / 16 : ℝ≥0) : ℝ≥0∞) := by
  have hA₁ : ((noisyDummyAdv κ C).handle a).run sA =
      queryNet a >>= fun res => ProbOracleComp.sample (ProbComp.unifFin 15) >>= fun u =>
        pure (if u = 0 then .inl (some true) else res, sA) := rfl
  have hA₂ : ((dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) κ C).handle
      a).run sA = (fun res => (res, sA)) <$> queryNet a := rfl
  erw [hA₁, hA₂, queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_bind]
  dsimp only [PMF.map]
  refine CloseTo.bind_right (O a sσ) fun ⟨r, sσ'⟩ _ => ?_
  erw [ProbOracleComp.runWith_sample_bind]
  simp only [Function.comp_def, Prod.map, id_eq]
  let g : Bool → (RoutedNetR Bool Unit × Unit) × σ :=
    fun b => ((if b then .inl (some true) else r, ()), sσ')
  have hL : (((ProbComp.unifFin 15).eval.bind fun u =>
      ProbOracleComp.runWith O (pure (if u = 0 then .inl (some true) else r, sA)) sσ').bind
        fun x => PMF.pure ((x.1.1, x.1.2), x.2)) =
      ((PMF.uniformOfFintype (Fin 16)).map fun u => decide (u = 0)).map g := by
    rw [PMF.bind_bind, ProbComp.eval_unifFin, PMF.map_comp, PMF.map]
    congr 1; funext u
    erw [ProbOracleComp.runWith_pure, PMF.pure_bind]
    simp only [Function.comp_apply, g, decide_eq_true_eq]
  have hR : PMF.pure ((r, ()), sσ') = (PMF.pure false).map g := by
    rw [PMF.pure_map]; rfl
  dsimp only [netSpec, noisyDummyAdv]
  erw [hL, hR]
  simpa only [show ((15 : ℕ) : ℝ≥0) + 1 = 16 by norm_num] using
    (closeTo_unifFin_decide_zero_false 15).map g

/-! ### 1. Tight budgets, permutation budgets, and zero-external-query invariance -/

private theorem test_budgets_permute_and_zero_query :
    (execMachine (bernoulliProtocol 2 1) twiceAdv 0 {0}).IsBounded 3 ∧
      OracleComp.IsQueryBounded
        (exec (bernoulliProtocol 2 1) twiceAdv {0} (thresholdProbeEnv 1 3) 0 []) 9 ∧
      OracleComp.IsQueryBounded
        (permuteEnv (Equiv.swap (0 : Fin 2) 1) (thresholdProbeEnv 0 2) 0 []) 2 ∧
      ProbOracleComp.IsQueryBounded
        (permuteEnv (Equiv.swap (0 : Fin 2) 1)
          (bernoulliProbeEnv (AdvQ := Unit) (AdvR := Unit) 0 2) 0 []) 2 ∧
      (exec (revealProtocol 2) twiceAdv {0} privateCoinEnv 0 []).eval =
        (exec (silentProtocol 2) (dummyAdversary 2 _ _) ∅ privateCoinEnv 0 []).eval := by
  have hP := bernoulliProtocol_isBounded 2 1 0 {0}
  have hA := twiceAdv_isBounded 0 {0}
  have hM : (execMachine (bernoulliProtocol 2 1) twiceAdv 0 {0}).IsBounded 3 := by
    simpa only [show 1 + 2 * max 1 1 = 3 by decide] using isBounded_execMachine hP hA
  have hE : OracleComp.IsQueryBounded
      (exec (bernoulliProtocol 2 1) twiceAdv {0} (thresholdProbeEnv 1 3) 0 []) 9 := by
    simpa only [show 1 + 2 + 3 * max (max 1 1) (2 * max 1 1) = 9 by decide] using
      isQueryBounded_exec hP hA (thresholdProbeEnv_isQueryBounded 1 3 0 [])
  have hPermCalls := isQueryBounded_permuteEnv (Equiv.swap (0 : Fin 2) 1)
    (thresholdProbeEnv_isQueryBounded 0 2 0 [])
  have hPermExt := isExtQueryBounded_permuteEnv (Equiv.swap (0 : Fin 2) 1)
    (bernoulliProbeEnv_isExtQueryBounded (AdvQ := Unit) (AdvR := Unit) 0 2 0 [])
  have hZeroEq : (exec (revealProtocol 2) twiceAdv {0} privateCoinEnv 0 []).eval =
      (exec (silentProtocol 2) (dummyAdversary 2 _ _) ∅ privateCoinEnv 0 []).eval :=
    eval_exec_eq_of_isExtQueryBounded_zero (revealProtocol 2) (silentProtocol 2)
      twiceAdv (dummyAdversary 2 _ _) {0} ∅
      (((ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 3)).bind fun _ =>
        .pure _ 0).mono (by omega))
  exact ⟨hM, hE, hPermCalls, hPermExt, hZeroEq⟩

/-! ### 2. Per-port closeness, adversary handle closeness, `{Resource := ULift ℕ}`, hybrid -/

private theorem test_closeness_and_represent :
    CloseTo
      ((Machine.closeEval (((execMachine (bernoulliProtocol 2 7) twiceAdv 0 {0}).handle
        (.inl (0, ()))).run ((), ()))).map
          (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
      (Machine.closeEval (((execMachine (silentProtocol 2) twiceAdv 0 {0}).handle
        (.inl (0, ()))).run ((), ()))) 0 ∧
    CloseTo
      ((Machine.closeEval (((execMachine (bernoulliProtocol 2 7) twiceAdv 0 {0}).handle
        (.inl (1, ()))).run ((), ()))).map
          (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
      (Machine.closeEval (((execMachine (silentProtocol 2) twiceAdv 0 {0}).handle
        (.inl (1, ()))).run ((), ()))) (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo
      ((Machine.closeEval (((execMachine (bernoulliProtocol 2 7) twiceAdv 0 {0}).handle
        (.inr (.inr ()))).run ((), ()))).map
          (Prod.map _root_.id (Prod.map _root_.id _root_.id)))
      (Machine.closeEval (((execMachine (silentProtocol 2) twiceAdv 0 {0}).handle
        (.inr (.inr ()))).run ((), ()))) (((1 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo
      (exec (bernoulliProtocol 2 7) twiceAdv {0} (bernoulliProbeEnv 1 2) 0 []).eval
      (exec (silentProtocol 2) twiceAdv {0} (bernoulliProbeEnv 1 2) 0 []).eval
      (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo
      (exec (silentProtocol 2) noisyDummyAdv {0} (corruptRevealEnv 0) 0 []).eval
      (exec (silentProtocol 2) (dummyAdversary 2 _ _) {0} (corruptRevealEnv 0) 0 []).eval
      (((1 : ℝ≥0) / 16 : ℝ≥0) : ℝ≥0∞) ∧
    (exec taggedBernoulliProtocol twiceAdv {0} (bernoulliProbeEnv 1 2) 0 []).eval =
      (exec (bernoulliProtocol 2 7) twiceAdv {0} (bernoulliProbeEnv 1 2) 0 []).eval := by
  have hstep8 : ∀ q s, CloseTo
      ((Machine.closeEval (((bernoulliProtocol 2 7 0 {0}).handle q).run s)).map
        (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((silentProtocol 2 0 {0}).handle q).run s))
      (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞) := fun q s => by
    simpa only [show ((7 : ℕ) : ℝ≥0) + 1 = 8 by norm_num] using
      closeTo_bernoulliProtocol_silent 2 7 0 {0} q s
  have hport0 := closeTo_closeEval_execMachine_handle_of_protocol (bernoulliProtocol 2 7)
    (silentProtocol 2) twiceAdv 0 {0} _root_.id (twiceAdv_isExtQueryBounded 0 {0}) hstep8
    (.inl (0, ())) ((), ())
  simp only [Finset.mem_singleton, ↓reduceIte] at hport0
  have hport1 := closeTo_closeEval_execMachine_handle_of_protocol (bernoulliProtocol 2 7)
    (silentProtocol 2) twiceAdv 0 {0} _root_.id (twiceAdv_isExtQueryBounded 0 {0}) hstep8
    (.inl (1, ())) ((), ())
  simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte] at hport1
  have hportAdv := closeTo_closeEval_execMachine_handle_of_protocol (bernoulliProtocol 2 7)
    (silentProtocol 2) twiceAdv 0 {0} _root_.id (twiceAdv_isExtQueryBounded 0 {0}) hstep8
    (.inr (.inr ())) ((), ())
  have hmul : ((2 : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞) =
      (((1 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1; norm_num
  rw [hmul] at hportAdv
  have hinit0 : CloseTo ((bernoulliProtocol 2 7 0 {0}).init.eval.map _root_.id)
      (silentProtocol 2 0 {0}).init.eval ((0 : ℝ≥0) : ℝ≥0∞) := by
    change CloseTo ((PMF.pure ()).map _root_.id) (PMF.pure ()) 0
    rw [PMF.map_id]; exact CloseTo.refl _
  have hexecClose : CloseTo
      (exec (bernoulliProtocol 2 7) twiceAdv {0} (bernoulliProbeEnv 1 2) 0 []).eval
      (exec (silentProtocol 2) twiceAdv {0} (bernoulliProbeEnv 1 2) 0 []).eval
      (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) := by
    convert closeTo_eval_exec_of_protocol (bernoulliProtocol 2 7) (silentProtocol 2) twiceAdv
      {0} (bernoulliProbeEnv 1 2) 0 [] _root_.id hinit0 hstep8
      (twiceAdv_isExtQueryBounded 0 {0}) (bernoulliProbeEnv_isExtQueryBounded 1 2 0 []) using 1
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← ENNReal.coe_add]
    congr 1; norm_num
  have hCorruptAdv1 : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (corruptRevealEnv (n := 2) (NetQ := Unit) (NetR := Unit) 0 0 []) 1 :=
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl (0, ()))))).bind fun _ => .pure _ 0
  have hAdvClose : CloseTo
      (exec (silentProtocol 2) noisyDummyAdv {0} (corruptRevealEnv 0) 0 []).eval
      (exec (silentProtocol 2) (dummyAdversary 2 _ _) {0} (corruptRevealEnv 0) 0 []).eval
      (((1 : ℝ≥0) / 16 : ℝ≥0) : ℝ≥0∞) := by
    have hc := closeTo_eval_exec_of_adversary (silentProtocol 2) noisyDummyAdv
      (dummyAdversary 2 _ _) {0} (corruptRevealEnv 0) 0 [] _root_.id (by
        change CloseTo ((PMF.pure ()).map _root_.id) (PMF.pure ()) 0
        rw [PMF.map_id]; exact CloseTo.refl _)
      (fun O a sA sσ => closeTo_noisyDummy_dummy_step 0 {0} O a sA sσ) hCorruptAdv1
    rwa [Nat.cast_one, one_mul, zero_add] at hc
  have hRepInit : (taggedBernoulliProtocol 0 {0}).init.eval.map (fun _ : Bool => ()) =
      (bernoulliProtocol 2 7 0 {0}).init.eval := by
    change (PMF.pure false).map (fun _ => ()) = PMF.pure ()
    rw [PMF.pure_map]
  have hRepEq := eval_exec_eq_of_protocol_represent taggedBernoulliProtocol (bernoulliProtocol 2 7)
    twiceAdv {0} (bernoulliProbeEnv 1 2) 0 [] (fun _ => ()) hRepInit
    (taggedBernoulli_represent_step 0 {0})
  exact ⟨hport0, hport1, hportAdv, hexecClose, hAdvClose, hRepEq⟩

private theorem test_uc_transfers_and_hybrid_chain :
    Game.advantage
      (ucGame (bernoulliProtocol 2 7) twiceAdv ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
      (ucGame (silentProtocol 2) twiceAdv ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) ≤ 1 / 2 ∧
    Game.advantage
      (ucGame (bernoulliProtocol 2 7) noisyDummyAdv ⟨{0}, corruptRevealEnv 0, []⟩ 0)
      (ucGame (silentProtocol 2) (dummyAdversary 2 _ _) ⟨{0}, corruptRevealEnv 0, []⟩ 0) ≤
        3 / 16 ∧
    Game.advantage
      (ucGame taggedBernoulliProtocol (dummyAdversary 2 _ _) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
      (ucGame (silentProtocol 2) (dummyAdversary 2 _ _) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) ≤
        1 / 4 := by
  have hstep8 : ∀ κ C q s, CloseTo
      ((Machine.closeEval (((bernoulliProtocol 2 7 κ C).handle q).run s)).map
        (Prod.map _root_.id _root_.id))
      (Machine.closeEval (((silentProtocol 2 κ C).handle q).run s))
      (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞) := fun κ C q s => by
    simpa only [show ((7 : ℕ) : ℝ≥0) + 1 = 8 by norm_num] using
      closeTo_bernoulliProtocol_silent 2 7 κ C q s
  have hinit0 : ∀ κ C, CloseTo
      ((bernoulliProtocol 2 7 κ C).init.eval.map _root_.id) (silentProtocol 2 κ C).init.eval
      ((0 : ℝ≥0) : ℝ≥0∞) := fun _ _ => by
    change CloseTo ((PMF.pure ()).map _root_.id) (PMF.pure ()) 0
    rw [PMF.map_id]; exact CloseTo.refl _
  have hULift := ucGame_indistinguishableWithin_of_protocol_closeTo (Resource := ULift.{1} ℕ)
    (π₁ := bernoulliProtocol 2 7) (π₂ := silentProtocol 2) (A := twiceAdv)
    (Within := fun κ r test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) r.down)
    (qZ := fun _ r => r.down) (qA := fun _ => 2) (δ := fun _ => 0) (ε := fun _ => 1 / 8)
    (fun _ _ => _root_.id) hinit0 hstep8 twiceAdv_isExtQueryBounded (fun _ _ _ h => h)
  have hULiftBound : Game.advantage
      (ucGame (bernoulliProtocol 2 7) twiceAdv ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
      (ucGame (silentProtocol 2) twiceAdv ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) ≤ 1 / 2 :=
    (hULift 0 ⟨2⟩ ⟨{0}, bernoulliProbeEnv 1 2, []⟩
      (bernoulliProbeEnv_isExtQueryBounded 1 2 0 [])).trans (by norm_num)
  have hProtNoisy := ucGame_indistinguishableWithin_of_protocol_closeTo (Resource := ULift.{1} ℕ)
    (π₁ := bernoulliProtocol 2 7) (π₂ := silentProtocol 2) (A := noisyDummyAdv)
    (Within := fun κ r test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) r.down)
    (qZ := fun _ r => r.down) (qA := fun _ => 1) (δ := fun _ => 0) (ε := fun _ => 1 / 8)
    (fun _ _ => _root_.id) hinit0 hstep8
    (fun _ _ _ _ => ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 15)).bind fun _ =>
        .pure _ 0).mono (by omega))
    (fun _ _ _ h => h)
  have hAdvTransfer := ucGame_indistinguishableWithin_of_adversary_closeTo
    (Resource := ULift.{1} ℕ) (π := silentProtocol 2)
    (A₁ := noisyDummyAdv) (A₂ := dummyAdversary 2 _ _)
    (Within := fun κ r test =>
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (test.env κ test.aux) r.down)
    (qAdv := fun _ r => r.down) (δA := fun _ => 0) (εA := fun _ => 1 / 16)
    (fun _ _ => _root_.id) (fun _ _ => by
      change CloseTo ((PMF.pure ()).map _root_.id) (PMF.pure ()) 0
      rw [PMF.map_id]; exact CloseTo.refl _)
    closeTo_noisyDummy_dummy_step (fun _ _ _ h => h)
  have hCorruptExt1 : ProbOracleComp.IsQueryBounded
      (corruptRevealEnv (n := 2) (NetQ := Unit) (NetR := Unit) 0 0 []) 1 :=
    (ProbOracleComp.IsQueryBounded.query (Sum.inr (Sum.inl (0, ())))).bind fun _ => .pure _ 0
  have hCorruptAdv1 : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (corruptRevealEnv (n := 2) (NetQ := Unit) (NetR := Unit) 0 0 []) 1 :=
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl (0, ()))))).bind fun _ => .pure _ 0
  have hJointBound : Game.advantage
      (ucGame (bernoulliProtocol 2 7) noisyDummyAdv ⟨{0}, corruptRevealEnv 0, []⟩ 0)
      (ucGame (silentProtocol 2) (dummyAdversary 2 _ _) ⟨{0}, corruptRevealEnv 0, []⟩ 0) ≤
        3 / 16 :=
    ((Game.advantage_triangle _ _ _).trans (add_le_add
      (hProtNoisy 0 ⟨1⟩ ⟨{0}, corruptRevealEnv 0, []⟩ hCorruptExt1)
      (hAdvTransfer 0 ⟨1⟩ ⟨{0}, corruptRevealEnv 0, []⟩ hCorruptAdv1))).trans (by norm_num)
  have hHyb := Game.IndistinguishableWithin.hybrid
    (fun k => match k with
      | 0 => ucGame taggedBernoulliProtocol (dummyAdversary 2 _ _)
      | 1 => ucGame (bernoulliProtocol 2 7) (dummyAdversary 2 _ _)
      | _ => ucGame (silentProtocol 2) (dummyAdversary 2 _ _))
    (fun _ => 2) (Resource := ULift.{1} ℕ)
    (Within := fun κ r test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) r.down)
    (stepErr := fun _ r i => if i = 0 then 0 else (r.down : ℝ≥0) * (1 / 8))
    (fun κ r i hi test hw => by
      have hDummy : ∀ κ C (a : RoutedNetQ 2 Unit Unit) sA,
          ProbOracleComp.IsQueryBounded
            (((dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit) κ C).handle
              a).run sA) 1 :=
        fun _ _ a _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query a)
      match i with
      | 0 =>
        refine (ucGame_indistinguishableWithin_of_protocol_closeTo (Resource := ULift.{1} ℕ)
          (Within := fun κ r test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) r.down)
          (qZ := fun _ r => r.down) (qA := fun _ => 1) (δ := fun _ => 0) (ε := fun _ => 0)
          (fun _ _ _ => ()) (fun _ _ => by
            change CloseTo ((PMF.pure false).map fun _ => ()) (PMF.pure ()) 0
            rw [PMF.pure_map]; exact CloseTo.refl _)
          (fun κ C q s => by
            change CloseTo ((Machine.closeEval (((taggedBernoulliProtocol κ C).handle q).run s)).map
              (Prod.map _root_.id fun _ : Bool => ()))
              (Machine.closeEval (((bernoulliProtocol 2 7 κ C).handle q).run ())) 0
            rw [taggedBernoulli_represent_step κ C q s]; exact CloseTo.refl _)
          hDummy (fun _ _ _ h => h) κ r test hw).trans (by simp)
      | 1 =>
        simpa only [one_ne_zero, ↓reduceIte, Nat.cast_one, max_self, one_mul, zero_add] using
          ucGame_indistinguishableWithin_of_protocol_closeTo (Resource := ULift.{1} ℕ)
            (π₁ := bernoulliProtocol 2 7) (π₂ := silentProtocol 2)
            (Within := fun κ r test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) r.down)
            (qZ := fun _ r => r.down) (qA := fun _ => 1) (δ := fun _ => 0) (ε := fun _ => 1 / 8)
            (fun _ _ => _root_.id) hinit0 hstep8 hDummy (fun _ _ _ h => h) κ r test hw
      | k + 2 => omega)
  have hChainBound : Game.advantage
      (ucGame taggedBernoulliProtocol (dummyAdversary 2 _ _) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
      (ucGame (silentProtocol 2) (dummyAdversary 2 _ _) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) ≤
        1 / 4 :=
    (hHyb 0 ⟨2⟩ ⟨{0}, bernoulliProbeEnv 1 2, []⟩
      (bernoulliProbeEnv_isExtQueryBounded 1 2 0 [])).trans
      (by simp [Finset.sum_range_succ]; norm_num)
  exact ⟨hULiftBound, hJointBound, hChainBound⟩

/-! ### 3. Call-budget threshold and two-sided static-corruption boundaries (`= 1`) -/

private theorem eval_exec_thresholdProtocol_of_lt {n k q κ : ℕ} (C : Finset (Fin n))
    {Z : Environment n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit)} {z : List Bool}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) q) (hqk : q < k) :
    (exec (thresholdProtocol n k) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (silentProtocol n) (dummyAdversary n _ _) C Z κ z).eval := by
  have hstep : ∀ (e : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit) (s : ℕ), s + 1 < k →
      ∃ r s', s' ≤ s + 1 ∧
        Machine.closeEval (((corruptRouter C (thresholdProtocol n k κ C)).handle e).run s) =
          PMF.pure (r, s') ∧
        Machine.closeEval (((corruptRouter C (silentProtocol n κ C)).handle e).run ()) =
          PMF.pure (r, ()) := fun e s hs => by
    have hnot : ¬(k ≤ s + 1) := by omega
    rcases e with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
    · by_cases hi : i ∈ C
      · refine ⟨none, s, by omega, ?_, ?_⟩ <;>
        · erw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, Machine.closeEval_pure]; rfl
      · refine ⟨none, s + 1, le_rfl, ?_, ?_⟩
        · erw [corruptRouter_handle_inl_of_notMem C _ hi]
          change Machine.closeEval (pure (if k ≤ s + 1 then some true else none, s + 1)) = _
          simp only [hnot, ↓reduceIte, Machine.closeEval_pure]
        · erw [corruptRouter_handle_inl_of_notMem C _ hi, StateT.run_pure, Machine.closeEval_pure]
          rfl
    · by_cases hi : i ∈ C
      · refine ⟨.inl none, s + 1, le_rfl, ?_, ?_⟩
        · erw [closeEval_corruptRouter_inr_inl_mem C _ hi]
          change (Machine.closeEval (pure (if k ≤ s + 1 then some true else none, s + 1))).map _ = _
          simp only [hnot, ↓reduceIte]
          erw [Machine.closeEval_pure, PMF.pure_map]; rfl
        · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, StateT.run_pure, Machine.closeEval_pure,
            PMF.pure_map]; rfl
      · refine ⟨.inl none, s, by omega, ?_, ?_⟩ <;>
          exact closeEval_corruptRouter_inr_inl_notMem C _ hi () _
    · refine ⟨.inr (), s, by omega, ?_, ?_⟩ <;>
      · erw [closeEval_corruptRouter_inr_inr, StateT.run_pure, Machine.closeEval_pure, PMF.pure_map]
        rfl
  have haux : ∀ {p : ProbOracleComp (execSpec n Unit Bool (RoutedNetQ n Unit Unit)
        (RoutedNetR Bool Unit)) Bool} {d : ℕ} (_ : ProbOracleComp.IsQueryBounded p d) (s : ℕ),
      s + d < k →
      (Machine.closeEval ((corruptRouter C (thresholdProtocol n k κ C)).runFrom p s)).map Prod.fst =
        (Machine.closeEval ((corruptRouter C (silentProtocol n κ C)).runFrom p ())).map
          Prod.fst := fun {p d} hp => by
    induction hp with
    | pure a _ =>
      intro s _
      erw [Machine.runFrom_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
    | liftBind r cont m _ ih =>
      intro s hlt
      rcases r with c | e
      · erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query_inl,
          Machine.runFrom_query_inl, bind_map_left, bind_map_left]
        simp only [Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
        exact congrArg _ (funext fun a => ih a s (by simpa only [Sum.elim_inl, add_zero] using hlt))
      · obtain ⟨res, s', hs', hT, hS⟩ := hstep e s (by simp only [Sum.elim_inr] at hlt; omega)
        erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.runFrom_query, Machine.closeEval_bind, Machine.closeEval_bind,
          PMF.map_bind, PMF.map_bind, hT, hS, PMF.pure_bind, PMF.pure_bind]
        exact ih res s' (by simp only [Sum.elim_inr] at hlt; omega)
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    Machine.eval_run_eq_bind_closeEval]
  erw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_bind]
  exact haux hZ 0 (by omega)

private theorem test_threshold_sharpness :
    (thresholdProtocol 2 3 0 {0}).IsBounded 0 ∧
      (exec (thresholdProtocol 2 3) (dummyAdversary 2 _ _) {0} (bernoulliProbeEnv 1 2) 0 []).eval =
        (exec (silentProtocol 2) (dummyAdversary 2 _ _) {0} (bernoulliProbeEnv 1 2) 0 []).eval ∧
      Game.IndistinguishableWithin (ucDummyGame (thresholdProtocol 2 3))
        (ucDummyGame (silentProtocol 2))
        (fun κ (_ : ULift ℕ) test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) 2)
        (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame (thresholdProtocol 2 3))
        (ucDummyGame (silentProtocol 2)) ucWithinCalls (fun _ _ => (9 : ℝ≥0) / 10) := by
  have hB : (thresholdProtocol 2 3 0 {0}).IsBounded 0 := by
    refine ⟨.pure _ _, fun q s => ?_⟩
    rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _
  have hLtEq := eval_exec_thresholdProtocol_of_lt (n := 2) (k := 3) {0}
    (bernoulliProbeEnv_isExtQueryBounded 1 2 0 []) (by decide)
  have hLtGame : Game.IndistinguishableWithin (ucDummyGame (thresholdProtocol 2 3))
      (ucDummyGame (silentProtocol 2))
      (fun κ (_ : ULift ℕ) test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) 2)
      (fun _ _ => 0) := fun _ _ test hw => by
    simp only [ucDummyGame, ucGame, eval_exec_thresholdProtocol_of_lt (n := 2) (k := 3)
      test.corrupted hw (by decide), Game.advantage_self, le_refl]
  have hT : ∀ m (s : ℕ), (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
      (thresholdProtocol 2 3 0 {0})).runFrom (thresholdProbeEnv 1 (m + 1) 0 []) s)).map Prod.fst =
      PMF.pure (decide (3 ≤ s + (m + 1))) := fun m => by
    induction m with
    | zero =>
      intro s
      change (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
        (thresholdProtocol 2 3 0 {0})).runFrom
        (queryParty 1 () >>= fun o => pure (o == some true)) s)).map Prod.fst = _
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        corruptRouter_handle_inl_of_notMem ({0} : Finset (Fin 2)) _ (by decide)]
      change (Machine.closeEval (pure (if 3 ≤ s + 1 then some true else none, s + 1) >>= _)).map
        Prod.fst = _
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      by_cases hks : 3 ≤ s + 1 <;> simp [hks]
    | succ r ih =>
      intro s
      change (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
        (thresholdProtocol 2 3 0 {0})).runFrom
        (queryParty 1 () >>= fun _ => thresholdProbeEnv 1 (r + 1) 0 []) s)).map Prod.fst = _
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        corruptRouter_handle_inl_of_notMem ({0} : Finset (Fin 2)) _ (by decide)]
      change (Machine.closeEval (pure (if 3 ≤ s + 1 then some true else none, s + 1) >>= _)).map
        Prod.fst = _
      erw [pure_bind]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (s + 1)
  have hS : ∀ m, (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
      (silentProtocol 2 0 {0})).runFrom (thresholdProbeEnv 1 (m + 1) 0 []) ())).map Prod.fst =
      PMF.pure false := fun m => by
    induction m with
    | zero =>
      change (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
        (silentProtocol 2 0 {0})).runFrom
        (queryParty 1 () >>= fun o => pure (o == some true)) ())).map Prod.fst = _
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        corruptRouter_handle_inl_of_notMem ({0} : Finset (Fin 2)) _ (by decide)]
      change (Machine.closeEval (pure (none, ()) >>= _)).map Prod.fst = _
      erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    | succ r ih =>
      change (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
        (silentProtocol 2 0 {0})).runFrom
        (queryParty 1 () >>= fun _ => thresholdProbeEnv 1 (r + 1) 0 []) ())).map Prod.fst = _
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        corruptRouter_handle_inl_of_notMem ({0} : Finset (Fin 2)) _ (by decide)]
      change (Machine.closeEval (pure (none, ()) >>= _)).map Prod.fst = _
      erw [pure_bind]; exact ih
  have h1 : ucDummyGame (thresholdProtocol 2 3) ⟨{0}, thresholdProbeEnv 1 3, []⟩ 0 =
      PMF.pure true := by
    rw [ucDummyGame, ucGame, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    erw [ProbComp.eval_pure, PMF.pure_bind, hT 2 0]; simp
  have h2 : ucDummyGame (silentProtocol 2) ⟨{0}, thresholdProbeEnv 1 3, []⟩ 0 =
      PMF.pure false := by
    rw [ucDummyGame, ucGame, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    erw [ProbComp.eval_pure, PMF.pure_bind]; exact hS 2
  have hRefute : ¬ Game.IndistinguishableWithin (ucDummyGame (thresholdProtocol 2 3))
      (ucDummyGame (silentProtocol 2)) ucWithinCalls (fun _ _ => (9 : ℝ≥0) / 10) :=
    Game.IndistinguishableWithin.not_of_lt (n := 0) (r := 3)
      (adversary := ⟨{0}, thresholdProbeEnv 1 3, []⟩) (thresholdProbeEnv_isQueryBounded 1 3 0 [])
      (by rw [h1, h2]; simp [Game.advantage, Game.succProbability]; norm_num)
  exact ⟨hB, hLtEq, hLtGame, hRefute⟩

private theorem test_corruption_boundary_separations :
    (exec (revealProtocol 2) (dummyAdversary 2 _ _) {0} (honestRevealEnv 0) 0 []).eval =
      PMF.pure false ∧
    ¬ Game.IndistinguishableWithin (ucDummyGame (revealProtocol 2))
      (ucDummyGame (silentProtocol 2)) ucWithinCalls (fun _ _ => (9 : ℝ≥0) / 10) ∧
    (exec (revealProtocol 2) (dummyAdversary 2 _ _) {0}
      (corruptRevealEnv (NetQ := Unit) (NetR := Unit) 1) 0 []).eval = PMF.pure false ∧
    ¬ Game.IndistinguishableWithin (ucDummyGame (revealProtocol 2))
      (ucDummyGame (silentProtocol 2))
      (fun κ q test => test.corrupted = {0} ∧ ucWithinCalls κ q test)
      (fun _ _ => (9 : ℝ≥0) / 10) := by
  have hHonestBlocked : (exec (revealProtocol 2) (dummyAdversary 2 _ _) {0}
      (honestRevealEnv 0) 0 []).eval = PMF.pure false := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hst : ∀ s, (Machine.closeEval ((execMachine (revealProtocol 2)
        (dummyAdversary 2 _ _) 0 {0}).runFrom (honestRevealEnv 0 0 []) s)).map Prod.fst =
        PMF.pure false := fun s => by
      change (Machine.closeEval ((execMachine (revealProtocol 2)
          (dummyAdversary 2 _ _) 0 {0}).runFrom (queryParty 0 () >>= fun o => pure o.isSome) s)).map
          Prod.fst = _
      rw [Machine.runFrom_bind, Machine.runFrom_query]
      erw [execMachine_handle_inl_of_mem (revealProtocol 2) (dummyAdversary 2 _ _) 0 {0}
        (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))), StateT.run_pure, pure_bind,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    simp only [hst, PMF.bind_const]
  have evalHonest : ∀ (π : Protocol 2 Unit Bool Unit Unit) (o : Option Bool),
      (∀ s, Machine.closeEval (((π 0 {0}).handle (.inl (1, ()))).run s) = PMF.pure (o, s)) →
      ucDummyGame π ⟨{0}, honestRevealEnv 1, []⟩ 0 = PMF.pure o.isSome := fun π o hp => by
    rw [ucDummyGame, ucGame, exec, Machine.eval_run_eq_bind_closeEval]
    have hst : ∀ s, (Machine.closeEval ((execMachine π (dummyAdversary 2 _ _) 0 {0}).runFrom
        (honestRevealEnv 1 0 []) s)).map Prod.fst = PMF.pure o.isSome := fun s => by
      change (Machine.closeEval ((execMachine π (dummyAdversary 2 _ _) 0 {0}).runFrom
        (queryParty 1 () >>= fun r => pure r.isSome) s)).map Prod.fst = _
      rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
      erw [execMachine_handle_inl_of_notMem π (dummyAdversary 2 _ _) 0 {0}
        (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))), Machine.closeEval_map]
      erw [hp, PMF.pure_map, PMF.pure_bind,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp only [hst, PMF.bind_const]
  have hHonest1 : ucWithinCalls 0 1
      ⟨({0} : Finset (Fin 2)), honestRevealEnv (AdvQ := RoutedNetQ 2 Unit Unit)
        (AdvR := RoutedNetR Bool Unit) 1, []⟩ := by
    change OracleComp.IsQueryBounded (honestRevealEnv 1 0 []) 1
    exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (1, ())))).bind fun _ => .pure _ 0
  have hHonestRefute : ¬ Game.IndistinguishableWithin (ucDummyGame (revealProtocol 2))
      (ucDummyGame (silentProtocol 2)) ucWithinCalls (fun _ _ => (9 : ℝ≥0) / 10) :=
    Game.IndistinguishableWithin.not_of_lt (n := 0) (r := 1)
      (adversary := ⟨{0}, honestRevealEnv 1, []⟩) hHonest1 (by
        rw [evalHonest (revealProtocol 2) (some true) (fun _ => Machine.closeEval_pure _),
          evalHonest (silentProtocol 2) none (fun _ => Machine.closeEval_pure _)]
        simp [Game.advantage, Game.succProbability]; norm_num)
  have hCorruptBlocked : (exec (revealProtocol 2) (dummyAdversary 2 _ _) {0}
      (corruptRevealEnv (NetQ := Unit) (NetR := Unit) 1) 0 []).eval = PMF.pure false := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hst : ∀ s, (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
        (revealProtocol 2 0 {0})).runFrom (corruptRevealEnv 1 0 []) s)).map Prod.fst =
        PMF.pure false := fun s => by
      change (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
        (revealProtocol 2 0 {0})).runFrom (queryAdv (.inl (1, ())) >>= fun r =>
          pure (match r with | .inl o => o.isSome | .inr _ => false)) s)).map Prod.fst = _
      rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
      erw [closeEval_corruptRouter_inr_inl_notMem ({0} : Finset (Fin 2)) _
        (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))), PMF.pure_bind,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    simp only [hst, PMF.bind_const]
  have evalCorrupt : ∀ (π : Protocol 2 Unit Bool Unit Unit) (o : Option Bool),
      (∀ s, Machine.closeEval (((π 0 {0}).handle (.inl (0, ()))).run s) = PMF.pure (o, s)) →
      ucDummyGame π ⟨{0}, corruptRevealEnv (NetQ := Unit) (NetR := Unit) 0, []⟩ 0 =
        PMF.pure o.isSome := fun π o hp => by
    rw [ucDummyGame, ucGame, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hst : ∀ s, (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2))
        (π 0 {0})).runFrom
          (corruptRevealEnv (NetQ := Unit) (NetR := Unit) 0 0 []) s)).map Prod.fst =
        PMF.pure o.isSome :=
      fun s => by
        dsimp only [corruptRevealEnv]
        rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
        erw [closeEval_corruptRouter_inr_inl_mem ({0} : Finset (Fin 2)) _
          (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))), hp, PMF.pure_map, PMF.pure_bind,
          Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp only [hst, PMF.bind_const]
  have hCorrupt1 : ucWithinCalls 0 1
      ⟨({0} : Finset (Fin 2)), corruptRevealEnv (NetQ := Unit) (NetR := Unit) 0, []⟩ := by
    change OracleComp.IsQueryBounded (corruptRevealEnv 0 0 []) 1
    exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl (0, ()))))).bind fun _ =>
      .pure _ 0
  have hCorruptRefute : ¬ Game.IndistinguishableWithin (ucDummyGame (revealProtocol 2))
      (ucDummyGame (silentProtocol 2))
      (fun κ q test => test.corrupted = {0} ∧ ucWithinCalls κ q test)
      (fun _ _ => (9 : ℝ≥0) / 10) :=
    Game.IndistinguishableWithin.not_of_lt (n := 0) (r := 1)
      (adversary := ⟨{0}, corruptRevealEnv (NetQ := Unit) (NetR := Unit) 0, []⟩)
      ⟨rfl, hCorrupt1⟩ (by
        rw [evalCorrupt (revealProtocol 2) (some true) (fun _ => Machine.closeEval_pure _),
          evalCorrupt (silentProtocol 2) none (fun _ => Machine.closeEval_pure _)]
        simp [Game.advantage, Game.succProbability]; norm_num)
  exact ⟨hHonestBlocked, hHonestRefute, hCorruptBlocked, hCorruptRefute⟩

/-! ### 4. Statistical `< 1` sharpness and `not_of_lt` refutation (`d = 3, q = 2`) -/

private theorem eval_exec_bernoulliProbe_true {n : ℕ} {AdvQ AdvR : Type}
    (A : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) (d : ℕ) {C : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ C) (q κ : ℕ) (aux : List Bool) :
    (exec (bernoulliProtocol n d) A C (bernoulliProbeEnv i q) κ aux).eval true =
      ((1 - ((d : ℝ≥0) / ((d : ℝ≥0) + 1)) ^ q : ℝ≥0) : ℝ≥0∞) := by
  have hnone : (ProbComp.unifFin d >>= fun u =>
      pure (if u.val = 0 then some true else none, ())).eval (none, ()) =
      (((d : ℝ≥0) / ((d : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) := by
    have hadd := Probability.PMF.toOuterMeasure_add_compl_ennreal
      ((PMF.uniformOfFintype (Fin (d + 1))).map fun u => decide (u = 0)) {true}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.map_decide_eq_apply_true,
      PMF.uniformOfFintype_apply, Fintype.card_fin,
      show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp,
      PMF.toOuterMeasure_apply_singleton] at hadd
    have hmap : ((ProbComp.unifFin d >>= fun u =>
        pure (if u.val = 0 then some true else none, ())).eval (none, ())) =
        ((PMF.uniformOfFintype (Fin (d + 1))).map fun u => decide (u = 0)) false := by
      rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply, PMF.map_apply]
      refine tsum_congr fun u => ?_
      rw [ProbComp.eval_pure, PMF.pure_apply]
      by_cases hu : u.val = 0 <;> simp [hu, Fin.ext_iff]
    have hfalse_eq : ((PMF.uniformOfFintype (Fin (d + 1))).map fun u => decide (u = 0)) false =
        1 - ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.eq_sub_of_add_eq (by simp) (by rw [add_comm]; exact hadd)
    rw [hmap, hfalse_eq, ← ENNReal.coe_natCast (d + 1), ← ENNReal.coe_inv (by positivity),
      ← ENNReal.coe_one, ← ENNReal.coe_sub]
    congr 1; apply NNReal.coe_inj.mp
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_cast; omega))]; push_cast; field_simp; ring
  have hfalse : ∀ m (s : (execMachine (bernoulliProtocol n d) A κ C).State),
      ((Machine.closeEval ((execMachine (bernoulliProtocol n d) A κ C).runFrom
        (bernoulliProbeEnv i m κ aux) s)).map Prod.fst) false =
        ((((d : ℝ≥0) / ((d : ℝ≥0) + 1)) ^ m : ℝ≥0) : ℝ≥0∞) := fun m => by
    induction m with
    | zero =>
      intro s
      simp only [bernoulliProbeEnv, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
        pow_zero, ENNReal.coe_one, PMF.pure_apply_self]
    | succ r ih =>
      intro ⟨sA, ⟨⟩⟩
      change ((Machine.closeEval ((execMachine (bernoulliProtocol n d) A κ C).runFrom
        (queryParty i () >>= fun o => bernoulliProbeEnv i r κ aux >>=
          fun rest => pure (o.isSome || rest)) (sA, ()))).map Prod.fst) false = _
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        execMachine_handle_inl_of_notMem (bernoulliProtocol n d) A κ C hi,
        Machine.closeEval_bind, Machine.closeEval_map, PMF.map_bind, PMF.bind_map, PMF.bind_apply]
      have hstep : Machine.closeEval (((bernoulliProtocol n d κ C).handle (.inl (i, ()))).run ()) =
          (ProbComp.unifFin d >>= fun u =>
            pure (if u.val = 0 then some true else none, ())).eval := Machine.closeEval_sample _
      trans (∑' p : Option Bool × Unit,
        if p = (none, ()) then
          (((d : ℝ≥0) / ((d : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) *
            ((((d : ℝ≥0) / ((d : ℝ≥0) + 1)) ^ r : ℝ≥0) : ℝ≥0∞)
        else 0)
      · refine tsum_congr fun ⟨o, ⟨⟩⟩ => ?_
        erw [hstep]
        cases o with
        | none =>
          change _ * ((Machine.closeEval ((execMachine (bernoulliProtocol n d) A κ C).runFrom
            (bernoulliProbeEnv i r κ aux >>= fun rest => pure (Option.isSome (none : Option Bool) ||
              rest)) (sA, ()))).map Prod.fst) false = _
          simp only [Option.isSome_none, Bool.false_or, bind_pure, ih (sA, ())]
          change (ProbComp.unifFin d >>= fun u =>
            pure (if u.val = 0 then some true else none, ())).eval (none, ()) * _ = _
          rw [hnone]
          split_ifs with heq
          · rfl
          · exact False.elim (heq rfl)
        | some b =>
          change _ * ((Machine.closeEval ((execMachine (bernoulliProtocol n d) A κ C).runFrom
            (bernoulliProbeEnv i r κ aux >>= fun rest => pure (Option.isSome (some b) || rest))
            (sA, ()))).map Prod.fst) false = _
          have h1 : (Machine.closeEval ((execMachine (bernoulliProtocol n d) A κ C).runFrom
              (bernoulliProbeEnv i r κ aux >>= fun _ => pure true) (sA, ()))).map Prod.fst =
              PMF.pure true := by
            erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
            simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.bind_const]
          simp only [Option.isSome_some, Bool.true_or, h1, PMF.pure_apply, Bool.false_eq_true,
            ↓reduceIte, mul_zero]; rfl
      · rw [tsum_ite_eq, ← ENNReal.coe_mul, ← pow_succ']
  have hrun_false : (exec (bernoulliProtocol n d) A C (bernoulliProbeEnv i q) κ aux).eval false =
      ((((d : ℝ≥0) / ((d : ℝ≥0) + 1)) ^ q : ℝ≥0) : ℝ≥0∞) := by
    rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.bind_apply]
    simp only [hfalse q, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hsum := Probability.PMF.apply_true_add_apply_false
    (exec (bernoulliProtocol n d) A C (bernoulliProbeEnv i q) κ aux).eval
  rw [hrun_false] at hsum
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum, ENNReal.coe_sub, ENNReal.coe_one]

private theorem test_bernoulli_statistical_sharpness :
    (bernoulliProtocol 2 3 0 {0}).IsBounded 1 ∧
      (exec (bernoulliProtocol 2 3) (dummyAdversary 2 _ _) {0} (bernoulliProbeEnv 1 2) 0 []).eval
        true = (((7 : ℝ≥0) / 16 : ℝ≥0) : ℝ≥0∞) ∧
      Game.advantage
        (ucDummyGame (bernoulliProtocol 2 3) ⟨{0}, bernoulliProbeEnv 1 1, []⟩ 0)
        (ucDummyGame (silentProtocol 2) ⟨{0}, bernoulliProbeEnv 1 1, []⟩ 0) = 1 / 4 ∧
      Game.advantage
        (ucDummyGame (bernoulliProtocol 2 3) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
        (ucDummyGame (silentProtocol 2) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) = 7 / 16 ∧
      Game.advantage
        (ucDummyGame (bernoulliProtocol 2 3) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
        (ucDummyGame (silentProtocol 2) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) ≤ 1 / 2 ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame (bernoulliProtocol 2 3))
        (ucDummyGame (silentProtocol 2))
        (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
        (fun _ _ => (1 : ℝ≥0) / 4) := by
  have hB := bernoulliProtocol_isBounded 2 3 0 {0}
  have hNotMem : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hProb2 : (exec (bernoulliProtocol 2 3) (dummyAdversary 2 _ _) {0}
      (bernoulliProbeEnv 1 2) 0 []).eval true = (((7 : ℝ≥0) / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [eval_exec_bernoulliProbe_true (dummyAdversary 2 _ _) 3 hNotMem 2 0 []]
    congr 1
    exact NNReal.coe_inj.mp
      (by rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by push_cast; norm_num))]; push_cast; norm_num)
  have hSilent : ∀ q, ucDummyGame (silentProtocol 2) ⟨{0}, bernoulliProbeEnv 1 q, []⟩ 0 =
      PMF.pure false := fun q => by
    have haux : ∀ m (s : (execMachine (silentProtocol 2) (dummyAdversary 2 _ _) 0 {0}).State),
        (Machine.closeEval ((execMachine (silentProtocol 2) (dummyAdversary 2 _ _) 0 {0}).runFrom
          (bernoulliProbeEnv 1 m 0 []) s)).map Prod.fst = PMF.pure false := fun m => by
      induction m with
      | zero =>
        intro s
        simp only [bernoulliProbeEnv, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      | succ r ih =>
        intro s
        change (Machine.closeEval ((execMachine (silentProtocol 2)
          (dummyAdversary 2 _ _) 0 {0}).runFrom (queryParty 1 () >>= fun o =>
            bernoulliProbeEnv 1 r 0 [] >>= fun rest => pure (o.isSome || rest)) s)).map
              Prod.fst = _
        rw [Machine.runFrom_bind, Machine.runFrom_query,
          execMachine_handle_inl_of_notMem (silentProtocol 2) (dummyAdversary 2 _ _) 0 {0} hNotMem]
        change (Machine.closeEval (((fun p : Option Bool × Unit => (p.1, (s.1, p.2))) <$>
          pure (none, s.2)) >>= fun x => (execMachine (silentProtocol 2)
            (dummyAdversary 2 _ _) 0 {0}).runFrom
            (bernoulliProbeEnv 1 r 0 [] >>= fun rest => pure (x.1.isSome || rest)) x.2)).map
              Prod.fst = _
        simp only [map_pure, pure_bind, Option.isSome_none, Bool.false_or, bind_pure]
        exact ih (s.1, s.2)
    rw [ucDummyGame, ucGame, exec, Machine.eval_run_eq_bind_closeEval]
    simp only [haux q, PMF.bind_const]
  have hAdv1 : Game.advantage
      (ucDummyGame (bernoulliProtocol 2 3) ⟨{0}, bernoulliProbeEnv 1 1, []⟩ 0)
      (ucDummyGame (silentProtocol 2) ⟨{0}, bernoulliProbeEnv 1 1, []⟩ 0) = 1 / 4 := by
    rw [hSilent 1, Game.advantage_pure_false, Game.succProbability, ucDummyGame, ucGame,
      eval_exec_bernoulliProbe_true (dummyAdversary 2 _ _) 3 hNotMem 1 0 [], ENNReal.toNNReal_coe]
    exact NNReal.coe_inj.mp
      (by rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by push_cast; norm_num))]; push_cast; norm_num)
  have hAdv2 : Game.advantage
      (ucDummyGame (bernoulliProtocol 2 3) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
      (ucDummyGame (silentProtocol 2) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) = 7 / 16 := by
    rw [hSilent 2, Game.advantage_pure_false, Game.succProbability, ucDummyGame, ucGame,
      eval_exec_bernoulliProbe_true (dummyAdversary 2 _ _) 3 hNotMem 2 0 [], ENNReal.toNNReal_coe]
    exact NNReal.coe_inj.mp
      (by rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by push_cast; norm_num))]; push_cast; norm_num)
  have hUpper := ucGame_indistinguishableWithin_of_protocol_closeTo (Resource := ℕ)
    (π₁ := bernoulliProtocol 2 3) (π₂ := silentProtocol 2) (A := dummyAdversary 2 _ _)
    (Within := fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
    (qZ := fun _ q => q) (qA := fun _ => 1) (δ := fun _ => 0) (ε := fun _ => 1 / 4)
    (fun _ _ => _root_.id) (fun _ _ => by
      change CloseTo ((PMF.pure ()).map _root_.id) (PMF.pure ()) 0
      rw [PMF.map_id]; exact CloseTo.refl _)
    (fun κ C q s => by
      have h := closeTo_bernoulliProtocol_silent 2 3 κ C q s
      rw [show ((3 : ℕ) : ℝ≥0) + 1 = 4 by norm_num] at h; exact h)
    (fun _ _ a _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query a))
    (fun _ _ _ h => h)
  have hUpper2 : Game.advantage
      (ucDummyGame (bernoulliProtocol 2 3) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0)
      (ucDummyGame (silentProtocol 2) ⟨{0}, bernoulliProbeEnv 1 2, []⟩ 0) ≤ 1 / 2 :=
    (hUpper 0 2 ⟨{0}, bernoulliProbeEnv 1 2, []⟩
      (bernoulliProbeEnv_isExtQueryBounded 1 2 0 [])).trans (by norm_num)
  have hRefute : ¬ Game.IndistinguishableWithin (ucDummyGame (bernoulliProtocol 2 3))
      (ucDummyGame (silentProtocol 2))
      (fun κ q test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) q)
      (fun _ _ => (1 : ℝ≥0) / 4) :=
    Game.IndistinguishableWithin.not_of_lt (n := 0) (r := 2)
      (adversary := ⟨{0}, bernoulliProbeEnv 1 2, []⟩) (bernoulliProbeEnv_isExtQueryBounded 1 2 0 [])
      (by rw [hAdv2]; norm_num)
  exact ⟨hB, hProb2, hAdv1, hAdv2, hUpper2, hRefute⟩

end CslibFrontierTests.Crypto.ConcreteUcExecution
